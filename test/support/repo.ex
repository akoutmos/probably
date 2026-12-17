defmodule Probably.TestRepo do
  use Ecto.Repo, otp_app: :probably, adapter: Ecto.Adapters.Postgres
end

defmodule Probably.DailyStats do
  use Ecto.Schema

  schema "daily_stats" do
    field :day, :date
    field :visitors, Probably.Ecto, sketch: Probably.HLL, precision: 12
    field :seen_events, Probably.Ecto, sketch: Probably.Bloom, items: 10_000
    field :page_views, Probably.Ecto, sketch: Probably.CountMin, error: 0.005
    field :buyers, Probably.Ecto, sketch: Probably.MinHash, slots: 256
    field :top_pages, Probably.Ecto, sketch: Probably.MisraGries, size: 10_000
    timestamps(type: :utc_datetime_usec)
  end
end

defmodule Probably.CreateDailyStats do
  use Ecto.Migration

  def change do
    create table(:daily_stats) do
      add :day, :date, null: false
      add :visitors, :binary
      timestamps(type: :utc_datetime_usec)
    end

    create unique_index(:daily_stats, [:day])
  end
end

# Migrations of their own, as there are test databases from before these sketches.
defmodule Probably.AddSeenEvents do
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :seen_events, :binary
    end
  end
end

defmodule Probably.AddPageViews do
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :page_views, :binary
    end
  end
end

defmodule Probably.AddBuyers do
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :buyers, :binary
    end
  end
end

defmodule Probably.AddTopPages do
  use Ecto.Migration

  def change do
    alter table(:daily_stats) do
      add :top_pages, :binary
    end
  end
end
