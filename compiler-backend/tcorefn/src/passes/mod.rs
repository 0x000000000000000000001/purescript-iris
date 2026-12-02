pub mod cse;
pub mod laziness;
pub mod optimizer;
pub mod regroup;
pub mod renamer;
pub mod usage;

use crate::ast::Module;

pub fn optimize_and_annotate_module(module: Module) -> Module {
    let module = regroup::regroup_top_decls(module);
    let module = optimizer::optimize_data_function_apply(module);
    let module = optimizer::normalize_type_app_spines(module);
    let module = cse::optimize_common_subexpressions(module);
    let module = renamer::rename_in_module(module);
    usage::annotate_usage(module)
}
