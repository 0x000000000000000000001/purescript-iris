use building_types::QueryError;
use files::FileId;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum ConvertError {
    #[error(transparent)]
    Query(#[from] QueryError),
    #[error("module has frontend errors: {file_id:?}")]
    SourceErrors { file_id: FileId },
    #[error("unsupported CoreFn conversion state: {message}")]
    Unsupported { file_id: FileId, message: String },
}
