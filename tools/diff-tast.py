#!/usr/bin/env python3
from __future__ import annotations
"""Structural TAST diff tool comparing two corefn.json files (e.g. purs vs iris).

Resolves typeTable indices inline (handling cycles/forward refs), normalizes
local bindingIds in traversal order, and optionally ignores sourceSpan /
builtWith / modulePath differences.
"""

import argparse
import json
import sys
from typing import Any


def resolve_type_table(type_table: list[Any]) -> list[Any]:
    memo: dict[int, Any] = {}
    visiting: set[int] = set()

    def resolve_idx(idx: Any) -> Any:
        if idx is None:
            return None
        if not isinstance(idx, int):
            return resolve_obj(idx)
        if idx in memo:
            return memo[idx]
        if idx in visiting:
            return {"$cycle": idx}
        if idx < 0 or idx >= len(type_table):
            return {"$invalidTypeIndex": idx}
        visiting.add(idx)
        res = resolve_obj(type_table[idx])
        visiting.remove(idx)
        memo[idx] = res
        return res

    def resolve_obj(node: Any) -> Any:
        if not isinstance(node, dict):
            return node
        tag = node.get("type")
        if tag in ("Int", "Number", "String", "Boolean", "Char", "Unit", "Any"):
            return {"type": tag}
        if tag == "TypeLevelString":
            return {"type": "TypeLevelString", "value": node.get("value")}
        if tag == "TypeVar":
            return {"type": "TypeVar", "name": node.get("name")}
        if tag == "Array":
            return {"type": "Array", "element": resolve_idx(node.get("element"))}
        if tag == "Adt":
            return {
                "type": "Adt",
                "fqn": node.get("fqn"),
                "args": [resolve_idx(a) for a in node.get("args", [])],
            }
        if tag == "TypeApp":
            return {
                "type": "TypeApp",
                "constructor": resolve_idx(node.get("constructor")),
                "args": [resolve_idx(a) for a in node.get("args", [])],
            }
        if tag == "Func":
            return {
                "type": "Func",
                "args": [resolve_idx(a) for a in node.get("args", [])],
                "ret": resolve_idx(node.get("ret")),
            }
        if tag == "Row":
            return {
                "type": "Row",
                "fields": [
                    {"label": f.get("label"), "type": resolve_idx(f.get("type"))}
                    for f in node.get("fields", [])
                ],
                "tail": resolve_idx(node.get("tail")),
            }
        if tag == "Record":
            return {"type": "Record", "row": resolve_idx(node.get("row"))}
        if tag == "ForAll":
            return {
                "type": "ForAll",
                "vars": node.get("vars"),
                "body": resolve_idx(node.get("body")),
            }
        if tag == "ConstrainedType":
            return {
                "type": "ConstrainedType",
                "constraints": [
                    {
                        "fqn": c.get("fqn"),
                        "args": [resolve_idx(a) for a in c.get("args", [])],
                    }
                    for c in node.get("constraints", [])
                ],
                "body": resolve_idx(node.get("body")),
            }
        return node

    return [resolve_idx(i) for i in range(len(type_table))]


def normalize_module(
    data: dict[str, Any],
    *,
    keep_spans: bool = False,
    keep_built_with: bool = False,
    keep_module_path: bool = False,
    ignore_usage: bool = False,
) -> dict[str, Any]:
    resolved_types = resolve_type_table(data.get("typeTable", []))
    binding_id_map: dict[int, int] = {}

    def map_binding_id(bid: Any) -> Any:
        if not isinstance(bid, int):
            return bid
        if bid not in binding_id_map:
            binding_id_map[bid] = len(binding_id_map)
        return binding_id_map[bid]

    def resolve_t(idx: Any) -> Any:
        if idx is None:
            return None
        if isinstance(idx, int) and 0 <= idx < len(resolved_types):
            return resolved_types[idx]
        return idx

    def norm_ann(ann: dict[str, Any] | None) -> dict[str, Any] | None:
        if ann is None:
            return None
        out: dict[str, Any] = {
            "type": resolve_t(ann.get("type")),
            "meta": ann.get("meta"),
        }
        if keep_spans:
            out["sourceSpan"] = ann.get("sourceSpan")
        if not ignore_usage:
            if "bindingUsage" in ann and ann["bindingUsage"] is not None:
                bu = ann["bindingUsage"]
                out["bindingUsage"] = {
                    "bindingId": map_binding_id(bu.get("bindingId")),
                    "maxUses": bu.get("maxUses"),
                    "hasEscapingUseContext": bu.get("hasEscapingUseContext"),
                }
            if "variableUse" in ann and ann["variableUse"] is not None:
                vu = ann["variableUse"]
                out["variableUse"] = {
                    "bindingId": map_binding_id(vu.get("bindingId")),
                    "lastLocalUse": vu.get("lastLocalUse"),
                }
        return out

    def norm_literal(lit: dict[str, Any], norm_inner) -> dict[str, Any]:
        lt = lit.get("literalType")
        val = lit.get("value")
        if lt == "ArrayLiteral":
            val = [norm_inner(x) for x in val]
        elif lt == "ObjectLiteral":
            val = [[k, norm_inner(v)] for k, v in val]
        return {"literalType": lt, "value": val}

    def norm_binder(b: dict[str, Any]) -> dict[str, Any]:
        bt = b.get("binderType")
        out: dict[str, Any] = {
            "binderType": bt,
            "annotation": norm_ann(b.get("annotation")),
        }
        if bt == "VarBinder":
            out["identifier"] = b.get("identifier")
        elif bt == "NullBinder":
            pass
        elif bt == "LiteralBinder":
            out["literal"] = norm_literal(b["literal"], norm_binder)
        elif bt == "ConstructorBinder":
            out["typeName"] = b.get("typeName")
            out["name"] = b.get("name")
            out["constructorName"] = b.get("constructorName")
            out["binders"] = [norm_binder(x) for x in b.get("binders", [])]
        elif bt == "NamedBinder":
            out["identifier"] = b.get("identifier")
            out["binder"] = norm_binder(b["binder"])
        return out

    def norm_qual(q: dict[str, Any]) -> dict[str, Any]:
        if not isinstance(q, dict):
            return q
        out = dict(q)
        if not keep_spans and "sourcePos" in out:
            out["sourcePos"] = None
        return out

    def norm_expr(e: dict[str, Any]) -> dict[str, Any]:
        et = e.get("type")
        out: dict[str, Any] = {
            "type": et,
            "annotation": norm_ann(e.get("annotation")),
        }
        if et == "Var":
            out["value"] = norm_qual(e.get("value"))
        elif et == "Literal":
            out["value"] = norm_literal(e["value"], norm_expr)
        elif et == "Constructor":
            out["typeName"] = e.get("typeName")
            out["name"] = e.get("name")
            out["constructorName"] = e.get("constructorName")
            out["fields"] = e.get("fields")
            out["fieldNames"] = e.get("fieldNames")
        elif et == "Accessor":
            out["fieldName"] = e.get("fieldName")
            out["expression"] = norm_expr(e["expression"])
        elif et == "ObjectUpdate":
            out["expression"] = norm_expr(e["expression"])
            out["copy"] = e.get("copy")
            out["updates"] = [[k, norm_expr(v)] for k, v in e.get("updates", [])]
        elif et == "Abs":
            out["argument"] = e.get("argument")
            out["body"] = norm_expr(e["body"])
        elif et == "App":
            out["abstraction"] = norm_expr(e["abstraction"])
            out["argument"] = norm_expr(e["argument"])
        elif et == "TypeApp":
            out["expression"] = norm_expr(e["expression"])
            out["typeArgument"] = resolve_t(e.get("typeArgument"))
        elif et == "Case":
            out["caseExpressions"] = [norm_expr(x) for x in e.get("caseExpressions", [])]
            alts = []
            for alt in e.get("caseAlternatives", []):
                a = {
                    "binders": [norm_binder(x) for x in alt.get("binders", [])],
                    "isGuarded": alt.get("isGuarded"),
                }
                if alt.get("isGuarded"):
                    a["expressions"] = [
                        {
                            "guard": norm_expr(g["guard"]),
                            "expression": norm_expr(g["expression"]),
                        }
                        for g in alt.get("expressions", [])
                    ]
                else:
                    a["expression"] = norm_expr(alt["expression"])
                alts.append(a)
            out["caseAlternatives"] = alts
        elif et == "Let":
            out["binds"] = [norm_bind(b) for b in e.get("binds", [])]
            out["expression"] = norm_expr(e["expression"])
        return out

    def norm_bind(b: dict[str, Any]) -> dict[str, Any]:
        bt = b.get("bindType")
        if bt == "NonRec":
            return {
                "bindType": "NonRec",
                "annotation": norm_ann(b.get("annotation")),
                "identifier": b.get("identifier"),
                "expression": norm_expr(b["expression"]),
            }
        return {
            "bindType": "Rec",
            "binds": [
                {
                    "identifier": item.get("identifier"),
                    "annotation": norm_ann(item.get("annotation")),
                    "expression": norm_expr(item["expression"]),
                }
                for item in b.get("binds", [])
            ],
        }

    out: dict[str, Any] = {
        "moduleName": data.get("moduleName"),
        "imports": sorted(
            [
                {
                    "annotation": norm_ann(imp.get("annotation")),
                    "moduleName": imp.get("moduleName"),
                }
                for imp in data.get("imports", [])
            ],
            key=lambda x: x["moduleName"],
        ),
        "exports": sorted(data.get("exports", [])),
        "reExports": {
            k: sorted(v) for k, v in sorted(data.get("reExports", {}).items())
        },
        "foreign": sorted(data.get("foreign", [])),
        "foreignAnnotations": {
            k: norm_ann(v)
            for k, v in sorted(data.get("foreignAnnotations", {}).items())
        },
        "dataDecls": [
            {
                "name": dd.get("name"),
                "typeName": dd.get("typeName"),
                "vars": dd.get("vars"),
                "typeVars": dd.get("typeVars"),
                "constructors": [
                    {
                        "name": c.get("name"),
                        "constructorName": c.get("constructorName"),
                        "fields": [resolve_t(t) for t in c.get("fields", [])],
                        "fieldTypes": [resolve_t(t) for t in c.get("fieldTypes", [])],
                    }
                    for c in dd.get("constructors", [])
                ],
            }
            for dd in data.get("dataDecls", [])
        ],
        "classDecls": [
            {
                "name": cd.get("name"),
                "vars": cd.get("vars"),
                "superclasses": [
                    {
                        "fqn": sc.get("fqn"),
                        "args": [resolve_t(t) for t in sc.get("args", [])],
                    }
                    for sc in cd.get("superclasses", [])
                ],
                "methods": [
                    {"name": m.get("name"), "type": resolve_t(m.get("type"))}
                    for m in cd.get("methods", [])
                ],
            }
            for cd in data.get("classDecls", [])
        ],
        "decls": [norm_bind(b) for b in data.get("decls", [])],
        "comments": data.get("comments", []),
    }
    if keep_spans:
        out["sourceSpan"] = data.get("sourceSpan")
    if keep_built_with:
        out["builtWith"] = data.get("builtWith")
    if keep_module_path:
        out["modulePath"] = data.get("modulePath")
    return out


def diff_values(a: Any, b: Any, path: str, diffs: list[str], limit: int) -> None:
    if len(diffs) >= limit:
        return
    if type(a) is not type(b):
        diffs.append(f"{path}: type mismatch: {type(a).__name__} ({a!r}) vs {type(b).__name__} ({b!r})")
        return
    if isinstance(a, dict):
        keys = sorted(set(a.keys()) | set(b.keys()))
        for k in keys:
            if len(diffs) >= limit:
                return
            if k not in a:
                diffs.append(f"{path}.{k}: missing on left, right={b[k]!r}")
            elif k not in b:
                diffs.append(f"{path}.{k}: missing on right, left={a[k]!r}")
            else:
                diff_values(a[k], b[k], f"{path}.{k}", diffs, limit)
    elif isinstance(a, list):
        if len(a) != len(b):
            diffs.append(f"{path}: length mismatch: left={len(a)} vs right={len(b)}")
        for i in range(min(len(a), len(b))):
            if len(diffs) >= limit:
                return
            diff_values(a[i], b[i], f"{path}[{i}]", diffs, limit)
    else:
        if a != b:
            diffs.append(f"{path}: {a!r} != {b!r}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Structural diff of two TAST corefn.json files.")
    parser.add_argument("left", help="Reference corefn.json (e.g. purs)")
    parser.add_argument("right", help="Candidate corefn.json (e.g. iris)")
    parser.add_argument("--keep-spans", action="store_true")
    parser.add_argument("--keep-built-with", action="store_true")
    parser.add_argument("--keep-module-path", action="store_true")
    parser.add_argument("--ignore-usage", action="store_true")
    parser.add_argument("--limit", type=int, default=50)
    args = parser.parse_args()

    with open(args.left, "r", encoding="utf-8") as f:
        left_raw = json.load(f)
    with open(args.right, "r", encoding="utf-8") as f:
        right_raw = json.load(f)

    left = normalize_module(
        left_raw,
        keep_spans=args.keep_spans,
        keep_built_with=args.keep_built_with,
        keep_module_path=args.keep_module_path,
        ignore_usage=args.ignore_usage,
    )
    right = normalize_module(
        right_raw,
        keep_spans=args.keep_spans,
        keep_built_with=args.keep_built_with,
        keep_module_path=args.keep_module_path,
        ignore_usage=args.ignore_usage,
    )

    diffs: list[str] = []
    diff_values(left, right, "$", diffs, args.limit)
    if not diffs:
        print("OK: structurally identical TAST")
        return 0
    for d in diffs:
        print(d)
    if len(diffs) >= args.limit:
        print(f"... truncated at {args.limit} diffs")
    return 1


if __name__ == "__main__":
    sys.exit(main())
