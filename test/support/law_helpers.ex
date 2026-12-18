defmodule Probably.LawHelpers do
  @moduledoc false
  # What the laws of several sketches say about their inputs.

  def proper_list?([_ | tail]), do: proper_list?(tail)
  def proper_list?([]), do: true
  def proper_list?(_), do: false

  def has?([], _item), do: false
  def has?([item | _], item), do: true
  def has?([_ | items], item), do: has?(items, item)

  def subset?([], _list), do: true
  def subset?([item | items], list), do: has?(list, item) and subset?(items, list)
end
