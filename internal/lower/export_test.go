package lower

// SetMaxSize changes the limit for a test, until it calls undo.
func SetMaxSize(n int) (undo func()) {
	old := maxSize
	maxSize = n
	return func() { maxSize = old }
}
