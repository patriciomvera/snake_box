import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert013446
namespace Q7.Orbit013446
open Cert013446
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2478474 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 128104447385737) (lf 6376087635) (lf 3211559)) (node (lf 11879587985) (lf 106114751783085) (lf 15772442787) (lf 3539297)) (node (lf 837756402579759250) (lf 68723570860085) (lf 1135037413930401964) (lf 1245251)) (node (lf 8338730055520019054755) (lf 12175328519692063703106) (lf 16980598971) (lf 8338730055520019054755))) (node (node (lf 4630683653) (lf 129205167022243) (lf 15101305051) (lf 3506485)) (node (lf 29139004465157) (lf 12148170915) (lf 13208400242012121219142) (lf 3309935)) (node (lf 4228128799) (lf 11732696719070832476190) (lf 202317522141232) (lf 94569274638376)) (node (lf 99517145063587) (lf 13758931085) (lf 16980590812) (lf 99517145063587))) (node (node (lf 1630343) (lf 8707655931444491223180) (lf 69825498701915) (lf 3350935)) (node (lf 12147990677) (lf 12148162708) (lf 136355080093924) (lf 3391869)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 111830139851395718072385586) (lf 102266795671606)) (node (lf 8412490009117514285188) (lf 6510223377) (lf 3195139) (lf 8412490009117514285188))) (node (node (lf 95118293049477) (lf 11745452199) (lf 8302034753247350751392) (lf 3359063)) (node (lf 119307280507017) (lf 104465887019158) (lf 59930565189677) (lf 11543830572)) (node (lf 106113677893777) (lf 6778560517) (lf 7986667575) (lf 2031683)) (node (lf 127005875314855) (lf 120960776290500) (lf 3244303) (lf 127005875314855)))) (node (node (node (lf 1597573) (lf 1044931881915957384) (lf 14967087323) (lf 3457321)) (node (lf 1812111379) (lf 106114751733905) (lf 13134568224772871192612) (lf 3457381)) (node (lf 18143888236565) (lf 33538661785629) (lf 8523735143) (lf 1245270)) (node (lf 55528088969251) (lf 1925339) (lf 16846250171) (lf 55528088969251))) (node (node (lf 11074117765) (lf 1053944578930204834) (lf 14832853149) (lf 3424567)) (node (lf 10268876947) (lf 12282388627) (lf 128108608643239) (lf 3441009)) (node (lf 6375596059) (lf 106115691405471) (lf 958563) (lf 16644374568)) (node (lf 125906229436579) (lf 647239) (lf 69826438225983) (lf 125906229436579))) (node (node (lf 9740061023700435124228) (lf 4228259887) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 47832446984211) (lf 1499191) (lf 1925227) (lf 3506557)) (node (lf 53328528793629) (lf 106115624206496) (lf 1859795) (lf 16644489270)) (node (lf 30239321546787) (lf 123159329751244) (lf 3285391) (lf 30239321546787))) (node (node (lf 918828892453707908) (lf 16040452263) (lf 1013430876934635680) (lf 3490135)) (node (lf 972865490711134344) (lf 171527639564328) (lf 8389500973) (lf 1597575)) (node (lf 123708011454617) (lf 1026932878448541828) (lf 2056315) (lf 2031702)) (node (lf 8486285992611741450374) (lf 120960776175764) (lf 3358995) (lf 8486285992611741450374)))) (node (node (node (lf 1597587) (lf 32438613270563) (lf 1810525) (lf 3457325)) (node (lf 10403094675) (lf 3557187619) (lf 128108474179749) (lf 3408231)) (node (lf 85837127663781805736280084) (lf 1564735) (lf 140203773485287) (lf 2031768)) (node (lf 55528357437477) (lf 5167947789) (lf 14020088513050675347516) (lf 55528357437477))) (node (node (lf 13221798021) (lf 90673421238059478307651620) (lf 139103322218701) (lf 3227961)) (node (lf 86321931657349) (lf 1482805) (lf 1071984270166999206) (lf 3539313)) (node (lf 86441664369572614550798358) (lf 140200686117047) (lf 974947) (lf 16644407340)) (node (lf 99517145063557) (lf 1695943) (lf 14093884496544365527102) (lf 99517145063557))) (node (node (lf 684626317392527492) (lf 7449468971) (lf 1008928926708908190) (lf 3490121)) (node (lf 100615582834835) (lf 93694038668630720082395158) (lf 16040960235) (lf 3408255)) (node (lf 88521357631641) (lf 680003) (lf 8389566565) (lf 138550948364346)) (node (lf 56628540137507) (lf 1794259) (lf 3449251) (lf 56628540137507))) (node (node (lf 1302663) (lf 3288719405) (lf 6778806307) (lf 3277151)) (node (lf 50031738724379) (lf 138001528610971) (lf 139104127639781) (lf 2031751)) (node (lf 2617548835) (lf 113263053914246) (lf 8389615675) (lf 16644882534)) (node (lf 22542605918217) (lf 103367511432038939215052822) (lf 3326235) (lf 22542605918217)))) (node (node (node (lf 4630585349) (lf 102815948431523) (lf 68725987057741) (lf 3375413)) (node (lf 12013756563) (lf 3959840803) (lf 1044961022799544484) (lf 3441003)) (node (lf 990879889489084556) (lf 69823216705583) (lf 1144045712696787118) (lf 12886179868)) (node (lf 55528894341157) (lf 14832771277) (lf 14020088509751603462204) (lf 55528894341157))) (node (node (lf 581639) (lf 130303739125901) (lf 16980353181) (lf 3506491)) (node (lf 10268876933) (lf 93091568007182266614972436) (lf 136904835916005) (lf 3449251)) (node (lf 14966595743) (lf 105015911309471) (lf 1007667) (lf 13893009460)) (node (lf 125905692565637) (lf 6510223437) (lf 140204511576254) (lf 125905692565637))) (node (node (lf 24740957888517) (lf 11879702699) (lf 12986944728738600517664) (lf 3260747)) (node (lf 88520954929301) (lf 93696104730989123407757334) (lf 1941613) (lf 1245191)) (node (lf 123708011454623) (lf 1728707) (lf 8523800663) (lf 2031808)) (node (lf 100616656707747) (lf 14564352149) (lf 3227913) (lf 100616656707747))) (node (node (lf 1187857) (lf 3288702993) (lf 15772459235) (lf 3440993)) (node (lf 120407194837147) (lf 1126004372998013082) (lf 139104127590573) (lf 12080840756)) (node (lf 12013838499) (lf 1477224662940811272) (lf 8255266875) (lf 12013838499)) (node (lf 10920724719606218145800) (lf 15101272217) (lf 3277089) (lf 10920724719606218145800))))) (node (node (node (node (lf 1106053) (lf 128104984289417) (lf 8255168603) (lf 3227943)) (node (lf 7674638256168252833928) (lf 106114751783081) (lf 1876069) (lf 3375461)) (node (lf 981871590655615122) (lf 33539064438813) (lf 1957999) (lf 1597592)) (node (lf 1351717) (lf 1679555) (lf 17114816747) (lf 1351717))) (node (node (lf 4630814725) (lf 837765199746654370) (lf 139103322218715) (lf 3522869)) (node (lf 1243008891726479364) (lf 12148170899) (lf 13208400242012121219110) (lf 3342703)) (node (lf 6375612447) (lf 11732696719070564040734) (lf 202317387923504) (lf 100066832859176)) (node (lf 125905424130211) (lf 15906611405) (lf 139105000063196) (lf 125905424130211))) (node (node (lf 1122313) (lf 1062946280693907596) (lf 69825498701911) (lf 3547567)) (node (lf 12147925125) (lf 99517749035156) (lf 128108541542568) (lf 3416479)) (node (lf 14966579351) (lf 106115624206496) (lf 2056419) (lf 13087719478)) (node (lf 8412526040113556504708) (lf 663569) (lf 3227907) (lf 8412526040113556504708))) (node (node (lf 112711552966797) (lf 12819226795) (lf 1013431976714764448) (lf 3408215)) (node (lf 720660063086346376) (lf 100617260679318) (lf 8389501029) (lf 12080701492)) (node (lf 123708011454621) (lf 11953940561512599404548) (lf 2040040) (lf 2031811)) (node (lf 127005875298467) (lf 120960776290452) (lf 3260687) (lf 127005875298467)))) (node (node (node (lf 1204359) (lf 1044931881915941000) (lf 14832853147) (lf 3522857)) (node (lf 1812127763) (lf 797232803100295312) (lf 13134604257418382180388) (lf 3506533)) (node (lf 51129505521691) (lf 68723570810925) (lf 7449927727) (lf 15033630816)) (node (lf 29140078338083) (lf 1053962173398220994) (lf 16846119099) (lf 29140078338083))) (node (node (lf 13221601413) (lf 1417261) (lf 15101305037) (lf 3473719)) (node (lf 99516339626131) (lf 12550824099) (lf 131407277777063) (lf 3457393)) (node (lf 4228112407) (lf 140200686117051) (lf 958547) (lf 100067101294636)) (node (lf 99517413531813) (lf 778319) (lf 14093884496544902529118) (lf 99517413531813))) (node (node (lf 84122371432581) (lf 7449485359) (lf 140202833862875) (lf 3375433)) (node (lf 47832447049751) (lf 34638441930791) (lf 7315742763) (lf 3539325)) (node (lf 53328528777233) (lf 12953452704) (lf 1859763) (lf 138550679928886)) (node (lf 56627600613411) (lf 114912791199888) (lf 3293443) (lf 56627600613411))) (node (node (lf 9961593105864873607174) (lf 16040583343) (lf 1859683) (lf 3539287)) (node (lf 972865490711117960) (lf 94905178124558541550665770) (lf 7315497005) (lf 1695879)) (node (lf 123708011454609) (lf 1630279) (lf 8523849851) (lf 16912449622)) (node (lf 8486322024707295297670) (lf 103367511432038939215151174) (lf 3178773) (lf 8486322024707295297670)))) (node (node (node (lf 1597603) (lf 58827831877675) (lf 68725987057755) (lf 3522861)) (node (lf 10403111059) (lf 3557187603) (lf 130307497435301) (lf 3424615)) (node (lf 88521223397525) (lf 34638576148527) (lf 131407411994799) (lf 16912679036)) (node (lf 29139809902597) (lf 7315628109) (lf 14020088513050675216444) (lf 29139809902597))) (node (node (lf 73735) (lf 90673421238059478307602444) (lf 123709890863261) (lf 3277113)) (node (lf 99516339658901) (lf 93089501971846011145191444) (lf 1044962122311188646) (lf 3359091)) (node (lf 10805829787) (lf 140200686117039) (lf 974899) (lf 100067638165556)) (node (lf 125906229469349) (lf 1827023) (lf 14093884494345342271550) (lf 125906229469349))) (node (node (lf 756683911430455428) (lf 7449468967) (lf 1843297) (lf 3539273)) (node (lf 100615985504407) (lf 93696104730989123407855654) (lf 15906726115) (lf 3441023)) (node (lf 106113677910173) (lf 811075) (lf 8389566517) (lf 1597632)) (node (lf 56628540203047) (lf 1728659) (lf 3482023) (lf 56628540203047))) (node (node (lf 1433759) (lf 3288719401) (lf 7181492323) (lf 3318163)) (node (lf 32437673615379) (lf 855786745484361882) (lf 130307900350637) (lf 10470227996)) (node (lf 2886000675) (lf 1035941177349128326) (lf 8523833451) (lf 16913465468)) (node (lf 10920724719606218145828) (lf 1777753) (lf 3522845) (lf 10920724719606218145828)))) (node (node (node (lf 1409392645) (lf 129204227498147) (lf 53332555702301) (lf 3391797)) (node (lf 7748434236364146507923) (lf 3959840787) (lf 1062975421309026468) (lf 3244399)) (node (lf 990879889489035404) (lf 69823216705567) (lf 202317522370640) (lf 13087506460)) (node (lf 55528357404677) (lf 15906513101) (lf 139105067180253) (lf 55528357404677))) (node (node (lf 1122439) (lf 130303739076749) (lf 139103053652125) (lf 3522875)) (node (lf 12147957909) (lf 93091568025196665124454420) (lf 128108608659625) (lf 3187075)) (node (lf 10671579287) (lf 140200551866551) (lf 811091) (lf 12080300084)) (node (lf 125906229436549) (lf 663629) (lf 140203706269886) (lf 125906229436549))) (node (node (lf 42334217805837) (lf 11879702695) (lf 12986944728738600452128) (lf 3293515)) (node (lf 119307280507029) (lf 93696104730988573316399126) (lf 7315742821) (lf 1245319)) (node (lf 88521223381137) (lf 1859779) (lf 8523800631) (lf 16913006716)) (node (lf 127004935774371) (lf 14832787653) (lf 3178765) (lf 127004935774371))) (node (node (lf 5435957261) (lf 3288670225) (lf 15369789603) (lf 3473761)) (node (lf 102814874558611) (lf 1126002723126591642) (lf 130307497500845) (lf 12215058486)) (node (lf 15235063971) (lf 1477229061658427400) (lf 17114833147) (lf 15235063971)) (node (lf 10920724719606218129416) (lf 16711884953) (lf 3359011) (lf 10920724719606218129416))))) (node (node (node (node (lf 1204357) (lf 792726454291169416) (lf 6376087579) (lf 3375401)) (node (lf 1204243) (lf 106114751766697) (lf 13134604257418382426180) (lf 3391845)) (node (lf 981886983952621714) (lf 68723570860077) (lf 7449960551) (lf 1245263)) (node (lf 24741763391523) (lf 1794243) (lf 17114816731) (lf 24741763391523))) (node (node (lf 11074084997) (lf 1053937981860438178) (lf 123709890977949) (lf 3359031)) (node (lf 86321931657363) (lf 12550856883) (lf 13208400238163494748198) (lf 3375473)) (node (lf 2080595991) (lf 106115691405495) (lf 974965) (lf 13087604776)) (node (lf 99517413499043) (lf 14832738445) (lf 16980476124) (lf 99517413499043))) (node (node (lf 2751537157) (lf 1062944631225090188) (lf 53332690001951) (lf 3227973)) (node (lf 6641530511650192507012) (lf 99517749035156) (lf 136355080093864) (lf 3441021)) (node (lf 8191210140627843104918) (lf 12953567408) (lf 2056403) (lf 123157516910646)) (node (lf 8412526040113757855876) (lf 6510223377) (lf 3252619) (lf 8412526040113757855876))) (node (node (lf 918820095555379332) (lf 16040452267) (lf 1013431976714698912) (lf 3424599)) (node (lf 7969714099905612644488) (lf 104465886920854) (lf 7315693613) (lf 12214919222)) (node (lf 106113677861009) (lf 15369609413) (lf 2040024) (lf 2031695)) (node (lf 127005875364007) (lf 118761350267028) (lf 3293455) (lf 127005875364007)))) (node (node (node (lf 1335431) (lf 1400875) (lf 14967070875) (lf 3309867)) (node (lf 82814444134824463330082835) (lf 3691421747) (lf 130307766132933) (lf 3539301)) (node (lf 15944730714125) (lf 68723570810909) (lf 8523735087) (lf 15302066276)) (node (lf 55528357404707) (lf 1679437) (lf 2072701) (lf 55528357404707))) (node (node (lf 11074183301) (lf 26941055131685) (lf 16980386013) (lf 3506487)) (node (lf 10537312403) (lf 12550824083) (lf 128108608413863) (lf 3482023)) (node (lf 6375596055) (lf 106115691372719) (lf 958515) (lf 12886310956)) (node (lf 95119098552453) (lf 909391) (lf 14093884496544902529086) (lf 95119098552453))) (node (node (lf 92919001325701) (lf 3154468903) (lf 140202833862815) (lf 3408201)) (node (lf 10256777031044682629126) (lf 34638441930775) (lf 7449960491) (lf 3359103)) (node (lf 1297054836638056464) (lf 565315) (lf 1728691) (lf 12886425658)) (node (lf 30239724216359) (lf 6107619411) (lf 3326211) (lf 30239724216359))) (node (node (lf 1302673) (lf 8781505959783715651750) (lf 6913040483) (lf 3359067)) (node (lf 32437673631771) (lf 94905178124558541550665754) (lf 68726792429613) (lf 1106006)) (node (lf 8265006124671624741008) (lf 6912925767) (lf 8389615723) (lf 16644833376)) (node (lf 1384489) (lf 103367511432038939215151126) (lf 3277079) (lf 1384489)))) (node (node (node (lf 873787397950718084) (lf 10994736874783114616866) (lf 53332555816989) (lf 3522863)) (node (lf 12013723795) (lf 3959873587) (lf 1062977070778040516) (lf 3457383)) (node (lf 720662262378037388) (lf 34638576148511) (lf 140203773452463) (lf 17046896766)) (node (lf 55528894308389) (lf 100344827939109294114897932) (lf 14020088513050138345532) (lf 55528894308389))) (node (node (lf 188423) (lf 97318390292645) (lf 16980353229) (lf 3359035)) (node (lf 10537345173) (lf 93091568025198314593337380) (lf 1071984270166769830) (lf 3424627)) (node (lf 10805829783) (lf 140200686117023) (lf 1007715) (lf 12886376500)) (node (lf 125905424130181) (lf 1958095) (lf 140204511707358) (lf 125905424130181))) (node (node (lf 756688309476966532) (lf 7449600047) (lf 53332690018385) (lf 3195211)) (node (lf 711652314142883974) (lf 93696104730989123407855638) (lf 16040943787) (lf 3506559)) (node (lf 106113677910169) (lf 1614019) (lf 7852564533) (lf 15033958496)) (node (lf 88859811084653856798556166) (lf 14698569875) (lf 3547567) (lf 88859811084653856798556166))) (node (node (lf 1695903) (lf 26941055115281) (lf 6913024035) (lf 3375457)) (node (lf 10404368998033204142098) (lf 1126004372998078634) (lf 139104127639725) (lf 11275534376)) (node (lf 87650737709102135901454371) (lf 5436399685) (lf 8523833435) (lf 17047683198)) (node (lf 10920688686960707141640) (lf 6510288983) (lf 3440927) (lf 10920688686960707141640)))) (node (node (node (lf 4630618117) (lf 129205167038635) (lf 68725987057693) (lf 3424565)) (node (lf 1220629) (lf 12282405043) (lf 1062977070777794724) (lf 3260783)) (node (lf 1302559) (lf 69823216672815) (lf 202317522370608) (lf 13892812828)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 139105000063196) (lf 88255274378863047984037892))) (node (node (lf 1237127) (lf 792728653582860428) (lf 1826911) (lf 3277119)) (node (lf 99516339626117) (lf 93091568025198314593222676) (lf 136904835915945) (lf 3219847)) (node (lf 12819095707) (lf 140200551866543) (lf 811059) (lf 125356405981236)) (node (lf 6641602578041397330052) (lf 6510223437) (lf 1148555359906676926) (lf 6641602578041397330052))) (node (node (lf 9887797112474236461060) (lf 12819243183) (lf 12986944728738332016672) (lf 3342667)) (node (lf 88520954929289) (lf 105015642742935) (lf 8389501035) (lf 10470088732)) (node (lf 106113677893785) (lf 1613893) (lf 7986798679) (lf 17047224446)) (node (lf 100617059377319) (lf 14832836805) (lf 3162383) (lf 100617059377319))) (node (node (lf 5436219409) (lf 11215841098488869093392) (lf 15772475619) (lf 3490145)) (node (lf 120409073885339) (lf 33539064504365) (lf 139104127393965) (lf 12483493946)) (node (lf 11476983971) (lf 1477229061658411016) (lf 16980599019) (lf 11476983971)) (node (lf 92919941079177) (lf 136904298930329) (lf 3391779) (lf 92919941079177))))) (node (node (node (node (lf 1335429) (lf 1044931881915957412) (lf 104576584825608357357961242) (lf 3408169)) (node (lf 1543675923) (lf 106114751766673) (lf 13134604257418382426148) (lf 3424613)) (node (lf 1286173) (lf 68723570860061) (lf 8523735147) (lf 1695896)) (node (lf 29139809902627) (lf 1925315) (lf 17114816699) (lf 29139809902627))) (node (node (lf 13221568645) (lf 1053944579064430763) (lf 16980353243) (lf 3408183)) (node (lf 99516071190675) (lf 12282388643) (lf 13208400242012120989734) (lf 3408241)) (node (lf 4228112411) (lf 106115691405487) (lf 1007733) (lf 13892911144)) (node (lf 125905692565667) (lf 15906480269) (lf 2089087) (lf 125905692565667))) (node (node (lf 2751602697) (lf 3288719399) (lf 69825498701855) (lf 3342661)) (node (lf 1237015) (lf 12148048020) (lf 136355080077480) (lf 3473789)) (node (lf 1318945) (lf 12953567392) (lf 2056371) (lf 125356540198966)) (node (lf 1368103) (lf 123709085556881) (lf 3260675) (lf 1368103))) (node (node (lf 918828891648401540) (lf 12819226791) (lf 1013431976446263456) (lf 3473751)) (node (lf 972865490711134356) (lf 31339772813353) (lf 8389501005) (lf 1572999)) (node (lf 123705863905425) (lf 15369543813) (lf 16712007896) (lf 2031823)) (node (lf 6715398561535624495238) (lf 120960373522580) (lf 3326223) (lf 6715398561535624495238)))) (node (node (node (lf 1335443) (lf 32438747504683) (lf 9224371956933029675162) (lf 3440941)) (node (lf 10134659219) (lf 3959857203) (lf 130307766132901) (lf 3359079)) (node (lf 51129505521685) (lf 68723570745373) (lf 110621361574202983892762670) (lf 15436284006)) (node (lf 29140078370853) (lf 7315497029) (lf 14020088513050675347548) (lf 29140078370853))) (node (node (lf 13221666949) (lf 90671650296583557193433100) (lf 15101304989) (lf 3522871)) (node (lf 12147925139) (lf 6863008549520194945170) (lf 1071984270166999238) (lf 3506545)) (node (lf 6375858207) (lf 106115691372703) (lf 1007735) (lf 13087637548)) (node (lf 125905692598437) (lf 1712335) (lf 14093884496544902398014) (lf 125905692598437))) (node (node (lf 92919001391241) (lf 4228243499) (lf 140202699612319) (lf 3424585)) (node (lf 87421443301523) (lf 34638307581975) (lf 109412288176133265261609002) (lf 3383707)) (node (lf 1297089471455674384) (lf 581699) (lf 137454121795762) (lf 16644522042)) (node (lf 56628540153895) (lf 5839151123) (lf 3350935) (lf 56628540153895))) (node (node (lf 1433745) (lf 1450033) (lf 7181475939) (lf 3391835)) (node (lf 32437539397651) (lf 94905178115550791936065562) (lf 59930162339885) (lf 2031623)) (node (lf 1335331) (lf 98531217821735768159698950) (lf 8389615707) (lf 16644866148)) (node (lf 26940786663461) (lf 103367511405016791359471638) (lf 3244315) (lf 26940786663461)))) (node (node (node (lf 1409359877) (lf 102816082665643) (lf 68725718605853) (lf 3178801)) (node (lf 14161207443) (lf 3691405331) (lf 1062977070778040484) (lf 3506535)) (node (lf 990879889489084564) (lf 69823216705591) (lf 1076488969238724782) (lf 100066027552796)) (node (lf 29140078338053) (lf 14027432133) (lf 114852565098911132447113276) (lf 29140078338053))) (node (node (lf 319495) (lf 97318390292621) (lf 14832738461) (lf 3440955)) (node (lf 99516071190661) (lf 93091568025198314593337364) (lf 1071983720075411622) (lf 3252619)) (node (lf 12819112095) (lf 105015911309487) (lf 1007699) (lf 13087703092)) (node (lf 99517413499013) (lf 1712209) (lf 140204511707326) (lf 99517413499013))) (node (node (lf 24740957921293) (lf 91277957943850287122169894) (lf 12986944728738600517712) (lf 3244363)) (node (lf 819742003734659206) (lf 93696104703966975552176150) (lf 9224444023324234498218) (lf 3539327)) (node (lf 123705863954585) (lf 1630403) (lf 8523800679) (lf 15302393956)) (node (lf 88859811120685952352403462) (lf 14832836819) (lf 3178761) (lf 88859811120685952352403462))) (node (node (lf 927837191354318982) (lf 3288703017) (lf 15504023779) (lf 3408225)) (node (lf 102815008792731) (lf 1126004372998078618) (lf 139104127590605) (lf 11543969836)) (node (lf 11208532131) (lf 1477229061658427460) (lf 8523833403) (lf 11208532131)) (node (lf 10920724715757726105608) (lf 16711950553) (lf 3178785) (lf 10920724715757726105608)))) (node (node (node (lf 2483200005) (lf 129205167055019) (lf 68725718491165) (lf 3473717)) (node (lf 29139004465171) (lf 12550840499) (lf 1892455) (lf 3285391)) (node (lf 2214846487) (lf 69823216672799) (lf 1657385143260282928) (lf 16644276252)) (node (lf 95119098552483) (lf 15906480325) (lf 16980590828) (lf 95119098552483))) (node (node (lf 1368199) (lf 1062946280693907620) (lf 53332690034775) (lf 3309887)) (node (lf 10537312389) (lf 12148162724) (lf 136904835899561) (lf 3375485)) (node (lf 14966579355) (lf 140200551866527) (lf 679987) (lf 16644472884)) (node (lf 8412526040113757855906) (lf 794705) (lf 3162371) (lf 8412526040113757855906))) (node (node (lf 95118293082253) (lf 16040468655) (lf 12986944727638820388896) (lf 3457357)) (node (lf 119307817394327) (lf 104465887019174) (lf 7315742765) (lf 11275395112)) (node (lf 123705863938201) (lf 6778626117) (lf 7986798647) (lf 1597526)) (node (lf 127005338443943) (lf 14832836757) (lf 3211535) (lf 127005338443943))) (node (node (lf 14026940553) (lf 97318524526761) (lf 15504007331) (lf 3514795)) (node (lf 102815008776339) (lf 33539064504349) (lf 1067481769849749676) (lf 1573016)) (node (lf 12013854883) (lf 876621) (lf 16980599003) (lf 12013854883)) (node (lf 97318121824393) (lf 6241869851) (lf 3178789) (lf 97318121824393))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19fc33445fb8cfe19421cac6ad072917d635686aa8bd31ab434a44078d9e101a0bac6cf02e90236367808c8a831ad42a044cf8d32133a203c66d080d17963378406872b197c1ca43818cb60e0212bc61504ad05d62fd81748bc317f40ba41318bea04c2046c5e9011901ae2f2806a8bbb177403545cb8bc201aa000c5cb0001171e2e380008b9b173400048018aba201a1bac3f506e90cde15283368ba30d4c42645b38aa217421dac3b50b651fa62a9880080eb01d43f447e5854a0b823bbc55f0eed1e4e2a988628a33154c42a450f8aa61e4a19cc2950671075e01b81d683ab00dc0ea4449875a143a1b1c3ab089101261a68362806700cc024436f80720dba066c03501990f2e1da880a80a70a843f2403b8076014a028c03b00a10ebe1d783ca87930ebc1e440d5807a035206bc03d01ad07ae13081ea83d300fc0f44517876a145a0f3c03f03cd0da61aa836888a30ed428c43b3876611421b8c35706e10dce1ab837280ab00ec02a487d8a12128e23684a285f30be4035426d83be09b22e0c5c1000118ee321863a8c6b1b3c31a425d810209722ffc47b030116fe29e8486833b00040ce85bf0d7617fa2f3c6cf0bcd21ee10c82f490f3162417a45ef843606022e1c0f50002170c2f748778a8e16e21d2c3a3074a090a43ac589043a0bd2439c6f5032a1c320bfc17f0a9d0dd622b837507d517de035814d0bba1aec2fb4871839e142425345eb8ad6164a2f1c0c701cd0396063804301c90c8619085eb00d50be634f85e285e70be42a382f290df0a3441045f38be607ca436c21305d51fae17082df01a61faa30ec56b0c3921ae197832d00ed1e6614687988fa30a243e84869809e020a3fec3bf0a45187630e87fd0b25219e0cf82190479219610c818090c70a3c18082ba90c30f3421f83ea8f8b15ac2d746458d6e19122ecc6b70bb119963e2866490bf15c442ec41d0b25197632e8380905f06540fd481d88da2074417848690b713642d14859851a0b5a42bc3c106f5215618087dc90a715341f248518aa214e429e8597109f1a24243484d88e611d43be484b851a206215cc195051a0ae23c9c3010f2518260e382e28be717cc30448498b22211e3d88522908b0584194484386da12923edc3430c2f0a1c140807684fb09f430b806a8d131f6c344484187ee159241fc55109c616422efc5df00d520de2bd87150af620da41ec0bb05811e0e3c182ba90770c441a448398e2a20de3c78774906b04fc08245d38ba61822113c259044d20ce1cd83990b4920c62a381b3057d195e32b8380905f1a1430348278126209a1fec3fd0ac920b625d849681bb0374102482b89fa16920ecc1d905bd19661b2849a8b930e042e486589053073418982d2904f04ec08245d18c3a187c2e885d30d8a1a24412c597104714d4243480f88ee12ec40748218abe073c169481f890e14d42c847df8aa21f7a40ec1cf03e5206e0e781f6902b109c40a46618d9e19820e2c2a5064a0bda0dfc1bf000e071240cc55306160ad231ec16505120d222f5c5e30d3e18f2051c001014616fc35d85ea902f0d941f0481587a20f9a409c1b506ce1262408c0d300ed1e763ce8634901f068c24b480d81720f92405c08104be01da404c46d090d201e16a82d30192074c0e88786900b0f1429148038ad61642400c28f06020aec3ffc7950b211ff635c86c48b67134428c826b04ca0bd22d8c5b30a5e16c23fdc57705d51fe629985390b5d1d5639f81950edd057e0ae815f0ea90ce62ad831705a90cde19b807701ee0ce417b4337842e0cda3fbc5090a35195632a8380866f0cdc17a433f867a0cfc03b47f584320bea194c32706511fce22185ae8fd304cc17b82fb026e1fa21ffc40507fe116a3f8c333066a01da3f7c20902ee082a3f6c32505c11fae0ee80768fd3098c03b47e788ee12523f2c1a5057d1f8e26c84110b391f861cf839d0b391f7e2b584ed0b211f762b885928c2308cc30885908fb71ab436347d983b20a9c17147d7866216da194c32900ed1f560ee832d05c9097612e813700ed1f4e14181dd041117ce2e9861e8bab17542f946118d8e1ab430847d1850601da3e7c6a70d0b1b0c34247cd841608240bb81c28f97068415f4751861e0c0c3a847c985420afa3e3c3d107c51f162e886788f870a8c05382c08f8313e42cf47bf853e0afa343c6b90d0d1ef605d83e88f7716ac36686748f730c5c2d747b780d60e042ef86bd0ca91ed621c85a08f6712e42b1467d8cfe19f2360c6c10d8619da3d8c7910d4d1ebe36686a48f5b0a8c05782c08d271ae4349462f8baa18ba366c6cf0d991eae23b84bb09611ea621c85a28f4f1b4c314c6b90c511e9636987a38d7219923d0c5290a4a073c25146238baa188a3cfc3310b711ace2a085930d661e7636786be8f3702a41e983e28bcf1acc2a042c581820b122e7c06b0b9e179a3ccc18f056907ae0be81ea8f2f065415a47958ef61b123c9c28f056d1e4636186c08f1f0fec2b2478d87aa153a3c5c6830d1f1b3c34746258d9e18923c4c005001e07023c3c00100d6170435e85de8b8b00042e1c5c50b851e1624387838c3e1e0635686888eff0a3415b477d80020e042e186b70cad1dee2e8861c8ef315c42c8461b8d86186a30bc5dd0d76185a1c3c38700291dde0e9850b094514fe1f6853f05a90ef61de841b08bd) (q (ReplayFast.packedGroup 6 0x142435f868f0945242e14a831705b504ee09d80d488ab1b1c2fa86bf0d9a14243fb84550b5512b615381e305c50dce256837290bb16fc15d471d8ad62172320c71d0c81232625e85668ea70db42ac83f50886232429a853b0ea524263b384f109ee1b9a131c26304ce0602483c30305d90abe00982ae87ab0f54048840e920b004400480c4855f0044004838b055e0d6a481c3bf08ad228623788a092030a24141886b00ee23fe06982e48fbf213c3ef48f1882e23c2220c4150882115a1bac43f06e923f628a83330b6d23ee06980e891f3180c2e548f7813e0ada47ac09f0b8123ce0ca848a91db05840a98076901705741a5413586620d1c1a2813507951d3e466874e8d131a24401478786220d120e4c1cd03921e1a333c55f0cd6199c31785e905ae14f42524593890a202c1bb456f8ade2184476859291e315bc2c943938b2616441c984130cad23be34784a691db1e4433146658cca115a475c445087e1eda474c3bf11cf107442348e584ee211a471c5bf056918a627188d8826b04d409c86288bb705840a9886b0bb5211e423859891c3142c290456d89ba15b42c848df8a1a141c3db46c18d82164a46ec4e3109121de1b6837a8da7163c36084568ccb19941f5462990ee0b822edc617068915d61df845c8a6f18b431485fd0da614da02ec5dd0bb601722b9c5730aea1eda46dc53b094123660ca88088a6f0fb429b874291af0db425048d5897a158a469c3bf0a411e5e146879691a315fc467c4270b4123363c786fc9197230c2b148c989421a5c34985fd0da60fac29b88b2918f0a241a547a786da0faa3a6c7a70e6d1cb625f85628e33069c0dc83868bdb11dc25945c78a9a0f8a249c3e70926168a169c7410ae21d2a066c2d705a6171c09585ed0199196e3a683070e6a0c1438c865b0e59231613088c490f70aac43d48c582fa08923f6c2a50fd9230e24f84c29043073c41084a70bd218aa017c02f06d1229604a80d6902321ac16f82e103ca2042270c4e11149230615382a906a920760c8827709ca207245fc54907c922f62d587af8f5e146a45dc80311731ec428e48b78be213b445ac7810d8e1642459c559088616aa458c5910f62146a457c55309c606542c8879505690dae2ac86610d9a0fac1b585aa8cbb1e5428c45f189da201a265c4b3095e03d613481e681170bb404582eb05da132c07a85f10cb922b6274827710911eee3dd84568cbf1c5c05e865e91570a8c15086688cb70a743b182c1005a069432d48a9852a0c5c41087a70f49229e18a83130b952296237880690530a5441448a38a761292450c65708e21712441c6431126220c3db489f8546005244ec1870b811cd6180873491370c5c2d64125824a0bb244cc2a30cbd06262388188912f06140e481f2912b11ec24d46718afe15f438380090ce11826063860891270c7c18e85de8313062424346718e0e15f42bf86709123052c22f488f853a0b021adc35906b6153a446c121024616ba445c3ad075616aa444c35106a6179a443c5770632220e28685ac8e4f1c9c4414885836e0b1a441c009002600441d8488186620d1a41dc83b0e6d21fe21e88798a12155c2d544db89b611bc24348758ab21da2431c57d09e2168a42ac0ef05dd21361a58347065e185a320c0090c810dae1b58503095d202e342864c8e7313dc27887258e721c92403c191090d1fce3e7851c8cb702ac32d4097812e153a3f4c5770e851e962bb87368ec70a7415f475f895e12cc13484508ea716ac3d283ea8e8715643f947378aae14242d646eb8afe1682373c0090dcd1ba63b387310dd61ba2397c441088e1eda0bac21108ea05d213ac27500ae08ca392c0130022002432a471b8c16194a381c55b039a143416987a70b591bb626680010c1a0852375c5a10b4a15f42bf84fd00111ba62d085a50afa15fc27e86e68ce3004c00880148c83004c008864086c719c41b146e78026004433446e5841e1e1a371c2770a451b86036828a8dbf156c16946dd8276024c06b46db80be08f2367c54507c5178e0e385e305ad1b0e19283430c2e034c3f246bd850a0d0a35dc21910f2004a35cc2ad10ea004235bc61b0c4d1ad623c854e8d5b0ab4155838485230a4414985c4874b1aac1d2824307420f9a355c3a3073e0f9a34fc58705e91a7614082870d39026e15683d3019e03fc04d469d865201dc07b82f28d330aac17d46958a8a0f9233fc0d701c519ce2a683e68cdf0a3416a466d851a0b4a03ac5710fd101c60388074802b1b6c00a46698de219ba32fc6e50cd9196e37386688cab1b8c32f46518dda196a320c6dd0ca90ec636f865087531b84320438b8dd60e2a1abc04106ad07ae01f81ea86e30ec41b8437387620dca1b7c3a9069e0dba1c5c6e90715004e009838a801300241c5401180220e2a00ac703002919be3b180148cdb1d0c00a46698ea6005232fc7370029196e3af80148cab1c6c00a46518e4a0052320c72f00290e161c2801486af0d5c00a435986b200521c1c38300290d561aa801486b70d6c00a45cd8c8217322f8c6410be10e06339838080d719cc03540018ce600022e3c69f0b8d193e34f869c8c631adc31846038d6e180a321c6bd0ca9170635e85c08bbb1aec2ee42578c86095a305c6430c15184e32186128a831ae42a046158d72193a2f2c6c30bc9178636185e08bfb) (ReplayFast.packedGroup 6 0x24e180874f0b0e024c15287d705c604d239ac8370f69196e23b81af0931024e2c6865b0e6a0a9419d87e501260bda0f3c17703cd0e961d287d082db0e940b64007874a001a3fac3a512011fce1d28904855f0e9415745db874a176a3f8c3a511d91fae1d288108fb70e944264009874a0022008c3a500211ae61d286b88c2f0e9430b4013874a004a361c3a50d851e661d2886a8f0b0e943f84767874a1faa194c3a5065101de1d280768eb71e1415a4735856215ec2c3874f0e6a1d6a3afc19509c6121a32dc65b0eb51d7601383688eaf109c21a8372805f0f841f187e1005d1d3623b88630ebd187630e82b48e970c04457473d828e24a2383c57d0afe0dca36fc5310a4a139440346db8e3e10e43b946bb8872109c21a86408a6f110c29b469f86da0dda34ec3c511211a66184877e876b06c41da43a5874a1d9a20fc4e7083e04ea32fc4e90b210a4614882b28cb323e40eb45338e9a0b5a1dac0b7058d0e963c7870682fb05f40f3433f831e0aca16cc2950dbd0b5e173886e85a3021c16b42b985ce1e620cfc1a3033e13fa12ec7f31011091616c853305a108ee30f877b0f021b1440f417b83c60b7a0adc2e70e91044e3f9888a80ab16042cf400780aa215c3b982190476097412184d9001a001c32f82ab0fea056c2618113076a0154122873d06221dbc3b087650e7e1d6434f832506521dd43a4807902c215ac2ad82e702f6189c368866d0cde16bc096833f0b1e1b2c36286230d0e0ae44798021010e072219fc411023602d4388417b8c361e4415c858f013a104408d4113801a086402a817b00aa21ec00680070cbe08642a282f30d760e94089833f0eb108ee00680070cbe018c11d86ba8987076c43243b580aa1ca21a0c50912250cfe10c82f301ee00343ed415b8432056c43d800d000e197c35d854500aa0cfc0bd83a4867f0154006821905e603dc08987db0eb10976006821900aa05ee34e875882b708ec1da815b02f604f400680550eb2185c1a5415b801a001c32f82190476091402a825d047a060c4228341067e056c37f434186221d6c1a0875c876b16043da43418ee215ac39b86d10d0a243c3ab405590820152122c1a702da091202ac78f001a001c32f80550d7621ec10c82f30a8a03dc1a086fe8737069c27d86588683185c1d2811306850bc62b5874280ab003402a82190d3a1bfa0bdc219001a001c32f81190d3210dc009416d89e61d2a02ac23b0556086400680070cbe158c36d8055048608f4247817702f6130c1a08013086e05b41cd806f010623b437f416d86520cfc1da82f1023204dc0b643b5876a0cda1a0c4d1066f010425b423b84320034003865f0556018c02f801306520cfc24086990b1204f419b834104c609ac11d84d68db7086400680070cbe0aac0cf88670db6018c00984810d32098c09e807690af0034003865f0b0210e42d184fd09ea004a3fac1a505891d2e27d80128e8f138c24547458b3e0e8c2d0472b808e215a36fc3170dbd1c8e14f82c085230284148465f81fa162c35687f4864f0e9c2d142d3820e1eb4060865f05820a7c1938741036e06ec01881b10e561d1c3398723085e10e43a2874b05a615441828937877e22b234fc32b0d3d1fce28487f28cbf0b1c15f82a10cbd24d61b386729133154427681910c210c9e1508898843f0c9c10f82f48d33162434c47938ae2154c3c987950b2d24ce10b823c92430a84160491d8326061c2e24865855611fc0cf8864921722fc24a48eb906e109c2ce48d9809e038a441c55b110511562ab84548c53154c314488b8aaa23623cbc2e70f2d0ae62aa82b89107222c44145e98ac217a21bac3cd06e923861a6892091bf0eb446f48dd8aa2237245bc3ab11d514fe2b0853e839300dc0e448218abe2082451c551116d1cbe1d5872e8b3315442cc46bb85561aea44ec5531239217e183885e903709cc47047978aaa1e5a2f8c5510be10ae617382b882eb0a640ba46e78ab6242a038c06d00e10dce3b386e6813702a404d403f807e0dca38dc17d03d10dee40d871b06f5199e10e82fa8c5713d42cf4377877e0dda2f4c2d70cce18ac1f785e911450ade15b82b501422272498c06d009e035c074452d872e0eba15ec3f50ed10ace159852d0579236e1b686610d1e236c1f7492f855219a2496c1e10bd924ae05f86688fef0c943e9c2a505bd195605f80ad0ca917b625d85ec8f9f15f4278859e80a31f4c0ee828300a20094103437189ca24943e787f6838b0c942c081c4808301041b8405180de01443e949298cfa15d2493c4350b49071615281c501260b8239dc7530e7524962aa819909ca20223a9c5090ea5248e23f81db09610f061e0845c908711b4421492186be0d843be45e1852a11b42af81d10422063425285e10d21133e2828213099d1e0e27281990f06202201ec03d007e0b9248fc2a901a9247618581990575227e44f87cb12371eb40618014923313642cf491787ee1c2a45ac43d08b50e761f283e3073a0da2171c03d007e0b8a2ccc4e3116a243a2cac207004a08220ecc2a703b104ee2cc85270b29024e049813a913f0b1c16081a10362227a3e5c2a10f95245618b87e89227154427188ba8d131544344491183620b1a344c4e30d12243a39ec5530aa21cf2487c55109c62022486c55b1126177c22385ae90fb155c43e44a38aae))) (q (q (ReplayFast.packedGroup 6 0x1cfa048c091101124f6372834705120ca211ac571046924ee18584e910051e7e2bd879e8ee31b5433e88848e1f1dc438743c5878a09ec29145738d921a2c2c7445d8332201a011c3bf08822214221841b08ba052c0a488df0ae61482010c0490042008c15d40df8a5e037c3ea48e586960d1c143832891b30c2c27488e485e3154c17847718f1e1dc23fcc28f06020ad21d8c3b1022d1ee614782ee8cbf13a437142598aee1ee211ac3050cbd089611a825904491e761a58347065e0e9218dc31b0ff11646176879d0b21228603088a090c7218c1b38815001120d605a811a890b15442718484904b1a143c88824905b11dc4164809881a20d2376c41d11b11b961a5834502ca0ca22d6c57705da1fec07680ef0dc90bc6178830d0da21e4438e42d98176039a0b8c66d0f162022043c251003e0c5c19c82d90ff616b404381710dd90e2e1c58013001200441aa835907c10e46277823307221222494c7b50b4a15142bf857d07ce1aac004836891ef07c447b48078aa2201c149853d0d4107e6023827b03f1226e2bb889a83e7063c0f945e986da17a23d1c5030a3d04c622280ed07e21e8c09848db8b12236a46cc4e9061e04ea2f9c1350b4116be0c7828d05ce073c2f9881882530c6c17681290b5d04d621381348633141446c422184420bd2128c31905d609442d6490589f613cc008486587be15922dfc4f70b4916c615d86870b7d061613b81848ae716ac2d882490ae504162c0857f020906a60dd81a906b105de0bb817905bd04b609683a083571eb40d5482389e62412408c5710e9d1f8627e88648a1f18ac40843778a321e54287434f869e0d341bb458f9046163a3a0c28d051e1d021adc7e109ee1f9a132c4d504ca145a0e5c38b00220d6a0c2c19103e505d60c281cb02e9231649487308ccf13544624299853208443fd400b8b12199a001c00b0006005241fc56b107d1fe62bb80ed088e1fe448347938a8a15f42bf87929267030c05786688fbf06643ef48f38b16153a46dc58b0ebd236623984a0914302fc08d439d87a60e723efc55109da1f7a43ac0a90eb52116421879b0cd1210e1b380b907d100c6018835490030f443af83e901720d641cd80128f271d7c1f041c9808a072235bc7970d6e0b5a381c0b911e50ec621b8429076114e63a98708807300e401b84a486b70024009835a89bf047c446853905a9133e3948711108a1cfa0d8c27703610eae26f84ce827b0eac09e4035806a20022b7c4130add0c7618e870286a70d4c4504137828204da11dc551047515e62ae88da899f15e426747478aa21d1a337c3010f2519b62ae88428cb712ec32d464182ca23621cdc47b07350e86049866e84c3024c336402b874200aa0bec26102f907562be857f0c8105ce0b981d48e430d341a98484876321d42c480108753013c075425d89d2142445d41b18322139412e4125824a1ca20d5c3b1035606840d883a887631c840db81a5076110ee21d893292731f2c16382c1036206ac15183a8926713dc2d1492f8b021682487c4bd03c2081a482c479092d240e27e85a2915f12f423f88ae8393011c0e440a78546029c161485788f2215a47ec41111091b9e06386e691ef05c40ea48458f96203416382c1054604921d6c845058d0eae1d683ab0b6122be0ed84b284ff09fc499461d8aa61872245c2ad0a9d122624485290915221622183f51205040e17a810305f5006e00d80a2873f0e7c27f48818aa61dca09ec8df0ae616b2081c13d020502de05b88848f1b0ab43c64875855a03ec3338010909f06a40dd8668806b00d401b8244805700ac1b440f5896612bc0bb80f48eb702e433442938aaa14e429a875a821f043c2ba429185220a4c47b45f188da17c2426c171094921160d081b10ca11c6e1fd876887830a9417a82df04c21c6a0a5c14b07810a4648e8291056904de036813701c6009401d480d814e02dc33448078aa6201a092c1a1036219a2045c1250115124e2498863115d04d621a8784807b0cc401e81348f0b0024009890e8cb300dc32c477583c20b92292c3671019024e049884d01261c4437888f9108a1dcc427877510ea05940ae81690a5e1e1438f876d0a2a23f42dd85870e9e10f420e81470a4a217c364867d077e116a43ac093109e1dd447c87690ac222043a447f583c21fd2427c09310e92116049884f108921be275805b0465213e04988f910de213a480c3bf0a3d213e04988750ee91f46026839c8d43213c2c8417b8fca05ec334453186ce06e424d452f82ca055403b409391f21e3c480878f0f661c3449786a10fa21c4c2b184bd0dea138c29886870d8a14bc29280930b211f4619885630af61f44482492f8f1e2242495c1b5034619a2494c4fb09e60dca487c01100291a8637d85610e11000622480010d4124162bd85b691f323e43ac46b58d6a1d7a480c7090aba1c3a47cc78f0dfd23ce02580ea917322e42c848ed8e2a156c37d48af8afe1d7a448c7150ab21c22437c6f1026921ae056892a90cb13d41b941358af604d242bc4f1093521363b4855d0ee121163a485610ed1207e0048011002619420dec00903791d7e1b383650716004400983548a6314c4292875e893b0d9427d849c902316843a2842706e5201e11d82b48fcb0a9c4974135826a1f5a2edc5db0fb51f462dc84ab05c70b9416f8143123d) (ReplayFast.packedGroup 6 0xbdc07f80768b6716cc3cb46df812621622d4c42d0b3910c619482f4844b0c143bc407b8862167202ec5090f5e1e9200ec6cd0c6a0c142b584e5032209dc45688a311321b7c27081890722122445d853d0a7601ec443801d0252237c02e85ad0d76105c2d4840680e30a7c1a28347074a01c4099858905e61efc3e582248d7703bc07885d08cb301042574657861a107430e464591820d140b583288c870a742a746098c8a0afa2fbc5c503a915e61b685470d1e15e430484a68bbf1d4c40f40238e0a008a2eec7050cb116b638285ac8ba31c143be41c98e0a07221a9c70506a5173e38285f684fb1c1413e45cb8e0a23822e4c70512190e4e382839280bb1c1402e408b8e0a022a190c705064116fe38288a68b5f1c14449459b8e0a1eda1c0c705070113e638285c8897f1c1432144b98e0a173a17cc70505f112b638285de80d71c14035448f8e0a177215fc7050cad075638285ca836b1c142e840358e0a00d20cfc04111a9036e17080d102f501ce03986e0818b15fc2be85470a861d7c062819f0936036c15f8738833f06d421a84ad033d06d62be857f033e123c062854701b61c942d2875710ca0b020cfc57d0afe1d7c2a184950ac62422062c57d0afe1d7c2bd85450a8606d424a8499102613dc2cd819f036600441f383570e721d3425c80c4836b15f42bf875f0a8a150c25d81b5093613dc2cd8011002600241f384b910621ce4062c0c5020e07520dac4bb097e15f40da81a30e221d5c25cc57d0afe1d7c41b85450f260f9c1fc80a90b5d036e0ea857d0afe1d7c15884f90972036a0eac57d0afe1d7c2a182b103aa13e425c85bf0afa15fc3af86bb0562075427c84ad891e16920eac57d0afe1d7c2a184ad03aa13dc24a84b90e3d12b62be857f0ebe150c2a286bb07ce12b424a849909ee067c396886a895b15f42bf875f0a8a1aec1f38543097212b42dfc909093512b60d1886a81b70ac44348107095a036c39444ad885a16fc1fc879281b715f42bf875f0a8a1c443f9815b0eae1e4c1f380db095a21d23f9c5810e9e15f42bf875f106e15142a182ff0eae24243c983e70936036c04e887503061da425682b30e92186436689148b7f15f42bf875f0a8a10b41f385bf0fe512e615884bf097221a641b857d10d21e3c09a87930a720fda434c57d0afe1d7c26284f98afe15f42a18495093213dc27c81bd802606f2290c50b04e214823b2c1b3014d1c163b2870490a305a40734841885a1682098c149026115ce27185728b2315c42c848258aa62362128c57704a104a62bb81288e9715c43a544df8242137a3efc5511049156618587de8a6f156429b47a78aba1e9a41ac15d10691fe60b288688e17156c44d44538aa61fe212cc55b04b10f2622983c88767114c1d9446788ce1c2a230c4610e151196232870a88c7118c385446988d21c2a0b3c1670e1505ae0b5870a82af055c385415982b21c2a212c4250e15108e211870a88431084385416982d21c2a1e3c3c70e151136226870a8897112c385442b88561c2a219c4330e1510c6218870a885f10bc38543f987f21c2a216c42d0e150fde1fb870a82c7058c38543fd87fa1c2a3ffc8410e151d963c78764820b0c2c3ff4081820a01dc0408118900f138c0ca880683bb21444a140dd8a5e077406e87d4876303ec1d84087851e0c042b880930a320ddc30e86bf0c4a18d43668086858707a416f41a18542068416143a982ca0ea24a6c25b03cd252e0b287b29293151c170494788ee153a4a2c553128923be35f81ef11dd25161808778928716cc15d476d80620f92385c70b0ed90cb62a6852f02ca0cb43b3494188fe0a9c2a7493d851e0bfc15a42f786520bda0f9c27703e524b617f82ba903b0b9c40e470b8f1e1c2a38ec553061a1c72491c8c10dca055430b4869851221a2081c00f0432001c081479d8a5e21a419486bc8007000c3ce48e5800624f206fc00301bd230600188e48bb7000c2ed41a9800606a2018c00300611b9600186e49003000c40047f580061fd2297c0030a5d0e9600183a48fe3000c3f8488d8006230238cc0030e311ece00187b28fb7000c3ed46ad80061ab230bc0030c2d0d560018354870b000c1c2438780060e1a1acc00306b10e0e00183828d87000c361479980061e623b3c0030ecd0f2e00183ca8653000c1944077800601da2d6c3030b590cfe184833e88b3076c25a4447888e223422c482d861a1dfa2d7c7530ca1127e13b85ae84cb127c132470f905a1c3a1adc35b0e1d243e491870e91ab24b438748c9921e1c3a457c8af0e1d0f0624f83c081eb03d438744ad895a1c3a3fac7f50e1d1eae3d5870e8eeb1dd4387417b82f61c3a32dc65b0e1d0cde19b870e8e9b1d34387480f91921c3a261c4c30e1d17b62f6870e8fcf1f9c38747eb91aa1c3a1b5c36b0e1d132e265870e8f671fac387426d84da1c3a378c80f0e1d07960f2870e83bf077c38741db83b61c3a0f1c1e30e1d12ae255870e8a2b145438745118a221c3a289c5130e1d11fe23f870e83c3078438744b989721c3a25dc4bb0e1d12f625e870e83d7127c0f541e9893e07a228bc49f0a2d12de25b870e896b12d438744b189621c3a259c4b30e1d12be257870e895312a4387447d88fa1c3a23bc4770e1d130624f84c0898b127c262400d8f661c3a001c6f1001a1e3c001493f8aa6)) (q (ReplayFast.packedGroup 6 0x90425142438486128a031c06309450be627d84a285c713f425141c38456070a114c22b045108fe11f84a2835b06b425141a5834a128a0dbc1b7094506e60dc84a2850f0a1c25140718dca01c4144832884d709ac28b4297890217ba148c5bf02620752133c46708c60e641d742558c12128a10bc2170945094e38286e4847b094c12a8260825b04bc09641e7847a128a0e2c35507c9064e35d82ee819b0a3406681870569023e074808f01d5033614682b50efe064c066403b8076009c45f8530829b1e441484135802e0a5c05140cd852e033206ec05d0e8a053409a80dd0f9e1e120a6c05d119d04d602e85a081bb00f402e87450b3e1e1426884d30e2215942b1889f07be230c1638041096e079c4a6826706890176388857d026a031438681c509461394360857b0e2a0b8c379803d0df6160437e83170ce20e3447685690a8a1b64380805d0dea064406e848906ba0f8438483f308860532171c1c5010101763f583bf00b9071601e86fb0d8215ec38a867109fa160437e8709122a1b542d2867d11f900f6388803d0dea10ec37f85650ac600341f9870d05f20b8c0e285690afa160433886fd071a1c5436086d90e0204d42a1870911221bcc221814d1056128a0a6c3bf09ca0c0c12888bd0d4a1ac435785070a1a18d436686130cfa0c6c13a814c838b1b04388843b0dfe15942b182e30e2a0efc01e800d05f21c341f986f50db21c0448c85430de61c240e2889108861bf42bb88bd0a0e143422084a304ee0c0c12886a50d621a9c35786350d9a184c342867d063609d41c8814c888318ac2f942e38af61e7c19887d709560b8a06fc3b901bd10ee21d86570e1910ee3888563098200f621d8715007a1bfa21dc71108761b0217cc18310e61d8c37c425189ca1b8a0a6c3bf05f21cbc2cd85f90aea11040a6413d8f320d1206ec303052a1a0c34686350d9a184c483812904a20374078813d04f208ca360c6c10e211b7e1e384688d83245c2b2465f8fd61bd2029c0530945195e2d687cf0269092e291824b0a35053e17c85f9029d114e391874e876314640454007800e21ac45083b10cd1022e22980870826022a28cc28d0cad022e3bd86c50c3218d4312828d0ad60c5c1808519128a0ce420c808a820b13a40828818834f069c251465d909e0b1a1fdc4e906160fec42546558cba114a12ec27704b9182606287c0835f06bc251447389d2197c3d8813a875711cc1d545ff89261cfa2f3c295062e1fea2edc7db0945150e2ed808089ab199422b852b0d81124e3c786f88807138c3fe434d86aa1262024c34d0c1201221e6c661079a179c20187a687ef171406581d485330c0c2bb890705321aea162c5bf04c106a614e854907a60f440d4849709361d7c1b38387008213140f184d50bfd089e311868510b906fe13c8804810323e41fb8227058a06fc39a80b5010210ee29c87ea8103158c15881bf015a02fc3da857d087216b42d284ff118602041c142c58e2202d40df4227844e0fda131c1c70dbd089e1318711044e02d421c8835005619cc41e873e84c71cd40df80c1015a195439d8080844f03143d4843b08721cfc48480c10dc20f4440a88ab09260b120dfc4390b5a24a2040c4390f6a16942be857f00260e9c2a385430b5a24bc3f581bf04c6089c039818104b60202131c34b068a098c3f8477d84121d22355c19909110fde21c816310821c942a2857d0afe1aac0098011071600241fb86688d5710e42d288330d560e9c23280ad101204623b6c58905560882382c70511c904fe206813f0765135626a84b68c07180c0ea476788f60aac2a7474d88ee140424d473180fe11a21cfc8410b4a15142be839f07c11bde1d082d1818e190200bc017003e07da14bc29705a101f628e807d0a3516b606285a08b2b03144a342bf898e196203ec07d04f90a4620f830d11e20a442b682be8b27073c314878b10f9159e0e786de8983120c46144a38dee1e3c39843fb8f2a04ea00ec3050aa220fc35f86cb0d8a184c343801c865f0fe442840dd80b2015c14a80dc824b1ca43d687cb024a24cc163432d8ea61da2172c36d0ed10b7e251883e85bb0b9448f82de8413082438840e18aaa0382104c72900061d62100c0f101da166a0ecc53d0a6a0bb20b3c04f02ce03a20b8c32f11fd0386147874c81bf0d7c277859281b305a41fc80ea805b0a3c49640038006037c2d680d101a60e9401680e101b224ac0b8866909821fba0b8c0d90b5a03440f68003024a1cfc495876f0aaa1da406983a50306037c0d68731098213942ca81c702e103661fd802d840200b40b287990b5a036419680d1000607643b642018006009402782010f32159c3f28766805b03ac2d680d3074a1df416e8209000600b42d680d101be159433481a3098116b63ea852f0b5a03a41fd87d50a5e16b407187d910e916b600181fd009e1e6417240dd853216b2001c0030e0a03723bec34911f60e923bac40907651d3617e878281bf07843fa80df11920814026804f0a5b1f943d940df81be059400140df8f661e642a682a9054e00c43ba87f50692036406f83e480ff0fa4296807f01d51ce61e983588e4b1604420471787f210b43cd43cf879e03241f64705850614ba22cc4770976204c22c83848dc3030c43144f988ee125a1b1c4f906c50b4e169871688bb13b422e40ff855a) (ReplayFast.packedGroup 6 0x147c28183da839307240fd47a1885a16922bfc57f0b3d1e7e21b806302350bde17b80f700ed176e0b0834a827b176c0a9816109e604f23cec16b118d1e66363873f8bea1bca386c73f0e191d2e14483328d6b1b7408a45178ac20cf43a54243848608fc0148064850705a4027833306920e94141844d0b0a145c2bc85b687b70cc42c3436787b60d9c44686b4877302cc163405b8772016a3cac5110af205f425b47938f1e1dca145c58706921454145478d86620d223a5c21705e90e7632d802b02350d66002839c838b1dec343874a80270cac2db40118efe0cfc3be400988420fe405d8009002600441ac81c486670cd4199807681cf039c06780770082077c25a464388ee190a3c5c3310b6d13be2c1857906e511062208772872b1d3c17e85fe82ff11fc0bf405b89de106c02d835f0729088e0f282228f13017c08c4237823208dc17943e387f202d421783e28f0706dc25582968b6706542d9477989b213a40d784968edf1ce42a7466788421f1a32dc0b5085e0fa2097c5090d7e1b1c34786cd0bea1ddc43c812f0e6d0bee10c810301fa0bea30dc4110cb610ba2dec2350dda030422945bb8ac20cec2dc45a788721682005c0fb001509ae23e8511066d041e2da826b0b6d01a6083806880cb041c0324101820e040208ac1150ccd046608c8666886710cc3334425884a199a0a8c1510ccd054e0a9866680bf017c333406180c2199a058c0b10ccd02fe05f8666817b02f4333416182c2199a0aec15d0ccd10e621c8666814b029433340ad815a199a055c0ab0ccd02ce059866680c7018c3334437886e199a07ec0fd0ccd03e607c866681ef03dc33340fb81f6199a228c5a708a116e62de88388b6b16d441c45b78b7220e22c3c5b7107116162dd8838889b113441c45118a2220e2227c44f10710cf619e8838866b0cd441c4333866620e228ac51510710cae195883886630cc441c433b867620e22c1c585107115e62c188388ac3161c41c420186060802148c5610521033617380cc8abb15742bc45ad85ce186a082c553020908ae2d6822a879b15741e6474b8aaa238a0eec55503b9182614286088ae715442b94501851e1d2a1e9c3d30a010e2e062838a8ed7154c41646e38aba235a218c1a7086117be18486e28a3b155428e45578aae21c222ec30b08b9159e2c5878c88f30b9c2b341038556040a1e7c561079d01460018050849b11e42f74173849a05ca05bc1a5016d19161fc87bc812f035c4528096819b024c066444b889620e221ac4350c891d36050809f0ba11cfe3c7876e8e7708944a280b70bfd0a6e0ea859b0b8a084c14d88548e070f441fc842107c502de029880d016e22ac160411b8236199a08bc1170ccd087e10f80fe811715ac2a9808a8bdf0e44298408b831e0412003c5190cce1bbc3b0808b000e1d3a0bec17d09ad1106182874e87cb11042f783e489e30a9447944298852199a1c5c5a909ee13c41c546518006009c297816503ca1ecc2a5854d096614943c784c6804f02e438180eb0f66009c429438186160ae2061c42b102d02be05780c30ca1085623a884c81e30bac176821501e20e02375c80b0ccd108e21186ea84030bac483820f04010e2e21683f907151cce141834284ff024c2ad8732835b06b413f40c18182199a39ac7290c1b1e3c37a43818702183226fc093025a137c2ba415f82be199a38fc04f011e24c238cc7530ed51c5628188b28e0b1864310861f0d9a19f42fa80228c37073c04081f30c0a181c347861b0f420ae20a0c6dd05f60bcc0a088a48dff0a141a5412f825e01f205ac0b50ccd1196273841902750e8608f83a0819b1afc36586250c460332040c3090102199a217c42f0ccd024604884648dfb154c147857102091be6369845f0246173a379c27709d21ff234fc3f50d3d053618685530c360532371c277031e21ba0b1c1630ccd1b8603983428a3b1d3c0ca893c860f0c1c3ee4261860e1de2124c269040908f611e851d048e09241304431912a086415588db08620a1c11f46c3850e0d0a35ec16909a51ae6106823e836315440d846678cce1bca350c55109c61a82338c4d3054a252a333c78f0e3d196e0c884ed061e1f7a2f9c301060a0694249448b8e72122a240c03d0df50b0e00782a9058506de240821b09ad06962f981b7034a1e3c3d680148be71f243c7891b058d17be0db81a50e7115f62be85f289471ce41f24441834a00c2053c5ef014d00ee01d84a2873f11042514007800e128a115c22b073d020611580808caf08ac3a646459206128a315c645094514c629884a280e708ac03946179246128a05bc0b70945040e08184a28c131e7425141bd845606f22fcc65b0945130e26184a28be718ac25145ef84561e222bdc90509450a5e14b84a28a1f143c251427f84fe128a2b4c7e10945150e41184a28017002c251450d8456199a280c8010945127624e84a282db05b425144ff90f6128a1cdc39b094513f638c84a289f71ae425144f58d7a128a279c6170945134e36184a28983219c251446784561f3202fc05f094508e611c84a2846f08dc25142818502128a034c22b00d1087610e84a28437086c251443b845614021ccc4f509450e4627984a2863708ac27f406180c2128a10cc21909450a1614284a2838308ac0e040678456019a145c22b0515088e11582228483)))) (q (q (q (ReplayFast.packedGroup 6 0x1aec18883150b6e0a6c21e8415080d015e47c81930e1a00242ff800f00ae03e42aa82fd09ca09dc079871281f31e3c07c40f38ae203ca07cc8f901f2064a08ec3b30a1a16ea07cc5ff00ae1dcc185870d09da003c2aa80090ae209dc079c3bf1091025e0448406801f1cd42ff800f012e00e43f583090e1a06642aa803900121d8437787730efa13b414686ed0d961b1436386230d0e17d415d80a1013e08f41df84db090e09c428d800188e2000204bc73500721fac00785ff0e221dcc185870d09da1df42aa803911f200240ae80b5077e025c3a7832b068609bc1d2884701ee098a04bc28d061606642aa84ed04760aec37787610ae21cec46e88b10d7e1b1413882790c6a1a1c35584db090e0d8422484710d46028c25c80f3062a0762007c039001e197c04b40e18656035c1534097801e1c4202bc8370b4d003e47c8837001e1d3c19582530dca1e941a380730795003e47c80e10072089401780030fd6003c3a4402f8f1e1ca2007c2c90bfe0a3c184870d09ca00e447c88370332155400487eb0ec21bbc1df802f0ed2003c08c863d0b6e161c2978077087a140c1a4811d04de147c35286b10cc2188c30983cf057608c411980a10422083c02b85f6801f00e447c833506660e940b2804f000a119c007820503b612a443a80970c81003e00280390386003c0bc867f07b203e2002c005017219fa017c8f9106e0e5c02083330232035c2db852f00ee1d5c1a48143005e03a42a481ff040612ca112c00907e6159415e40e191f220dc004815d068e168416c805b866a1dd42da40398e1a002447c80e10072016c38984e50aa217c406f86870e9e1b14112405b80b607420fdc3ab0d260c6202dc4e50e221c0436c87130aca1bb420e83f30d8e1b242fa867d077e016c0df851b0496115c28288b70e11074639a819b05120e941998153068d066e1a2834b02c20cca01cc8f90072038406e418d8e8a16842cf87350f960c6c09287ad0aca0e1c1ef89108073038447c870d0bfe00e40c6419381be1d3a01cc83711f200e4070870d05b20f6c2c383a30df500e607086f50e1a038447c80390bfe063627289250d0e1b1406f874f128a1c4a06fc56106561e942db8347068a04e41e540398bfe0384004870d031a1c442b283f3007a249434585fb069e1bec049846d124a1a0c34780390d1a188c18481990aaa0a3415d80a1013e1c241b683cd0cda0c6406f81d0831b23e441b82d90b0e0cd419983a50bb50386386800903f603840f688cb0ee617c434386a90de5038639a870d001223e407081fb0b660efc2af84e508da01c43a7829505aa1d443c985510ae21bb420e8599109222c435986bf0d8e1e3c0c6819b045a14141a8863500b61bbc0c941fb81c220dc16c8399026f20dc2d0800901760b1c2c385b5026e1dd2070c0090e1a17fc07081ed03f6249413b88c30d0e1aa42b1840283f71c3407081ed0bfe23e40048837119613944928277076a0efc34387490d5207ea070c41711f217fc23f870d124a1a1c34585fb0d061554049800304a61d3c3a080e10756027c2d9870d08da1a3c01c80090b9e15941f985cb0e35173e386846d0d1e00e4386846d00120af43b485cb86da1a7c1e685e10b9516ce3c7877c8807100c3b9447f91f20b5420bc8cb0e510f562d0858d0db50ed62aa881c874717fc188832b072a1ada0a8c0c702a10e6641b859f0b421f2c1d183b50f5a0e1c18d43978006059438f42d582ba0d1c3a586ea847b1c343b983bf0aa2239a0a8c1c705b503e623f854e80170ab400540b182a203e408b40a581620294334412180c219a208fc28d047a173c090811f05a90dd621a859f11a20e6219bc549066d0b861ba85ca823314542c34009801220dc4204091885a046c048811885b3167c3a284d106350a9e02a8745063505ae3a282ae82b305ac1fc871e801323e400482a702b21612080c58308420f4433383d50202103a0acc347068a05641e5417385d60bb4107817301da180a004c00911f211341d28345054f23e4199879d0011098e208811682e3034c0b881e903eb0a9c17040eb89ca06440e282930c6e183c17585ef0426080206bc5790a22161a004c4170ffe1dcc1cb88f90e2200243a480a782d2010e198834680131c441fc88f902d21c3439481910592098c2ff80bb014e03ac02185b30c0e09dc0fa800901ae073c14540d782d20fe416c806d01ad0a2e199828a801302ec1fc857900121b3a2d9c4ed03221a1430d848906ba1912131c70d09da1ca40c88262882f1ffc47c871102d2105c3a483310f1a13cc22680d312921e2a20bc3970ffe1dcc38684e30e5202dc2ff875504c71ca4386830d0f2e187c3c0888b0c3218942a88747090e136c2d9818908d6105c3b4872905ce1bbc38684c70082172c25980c904c5004e2b08012872f23e43ff8711085e058c1fc80b50cb611a406c83970eb916e61998346816f069405b871083a307442e8433d8a0616e2113c66b044e198a124c561067a16e412f824887330e64393408d813e0232004c42b00110cee19d87d28abb10f43c585850a0615723dac44d01ad1ec628a85b88b871b34137883a87ff0ffc2e147af89e60d123c4c15d06960d1c19a84f2846f03dc11b439d885e0fe405a839c85f70aac17d423981fa1e2408c832904720bca3d4c33306911e96195858683f7) (ReplayFast.packedGroup 6 0x942b5870d0aa2008c05780dd077e22b418782d3004a00042b5870d004615441df88ad060a1d3c18780dd11f206c40f6829d05821d8c05e87f703c6070206ec001004a15ac3868551004617fc1858936815f00943868551004602bc2ff87990b7902be173845c804b00743ff8025003a1e3c2408712804b007447c80250bfe1e3c04bc0dd0e25009638680230322007427282e70f1e0efc12887130d5202040e24023803a1ffc39a801d0fd6000401187350ea61f2c3d680af0759008e01187ff0039008e000801d0f1e17fc38683bf06e2197a00ec0010e1a008c04b86ef0ec200743a780f90bfe0a7c01240f980460004386809704ee06c40f6830b0ab2244c2358503057d025e092809700461ca43be80010e1a1544377876111f213942ff871103320c2c14683f90476200c44e86bf0d8a027431a86cd0d0e0364244835d06be0d8432d83e90d2a03e4210842b0e9e0dcc47c83a9065201341ac87d10cd21534110409780461df43778761099e0efc000856b0e1a154427281990616156414688030476237429d846f08e21afc362889d04e209e436686870b9212241af83610e5e12fc2e08413012d008e3b98023085a1b041fc822a8047044c2ff80230e920a74012c83d0e21008e00088f9022617fc3868023032213941df82770a461a9c342848906c20d7c35286cd0c6a07b437787610e2202ec012872301f21d3a089c70d09ca0efc01182770002148c35386850d4a07b426381910aaa044c243846b0a6a14ec3b4844307ea0daa011c77300021c34394877d024a17fc011855503321c4421688f9051a02040b483f904a611a4231874f087a024415d809d00fd024630c86cd04b1019e0b187a107aa1c9438388330121008e000877d0ee61bbc3b0870d09ca17fc2aa81990102019c0118489090e136c1af83610a6a14ec238876908860fd409b841506a61d3411383ce826f0fd400084430e1a06642ad84e50246221433a86790cc2071416683ec80471df4000855b0dde1d84341868b0d0e1b3433e86a90ed20fd401141238ee21d0a033c773087223e410487290e22057405a811702361b74015864101c60f9c0268545064e019a090c55b0b5e1f1208ac5550ef616c2048c3a70121041e134845081f30c0c14a83170bce1c2c2668298801f10a420681168003003c05b800081e701e419940e181c21bd4060893881c306ac1dc40df81be0d1c0a987ae81bf0cd4279819a80b3146c204833c8053112428d40098f221a142a8858e8003038438680590aa2003c47c80090bfe024c0ca80010db2138c014841d061a15cc09d81dd0bfa19f4362809f0d0e1c2426d874703120b82014c13d01be1bec3a782e70a0100062ff80290f1e1c3402c84e300121074186813b0d8a1a1c3148807001e23e40ad86710e9e1bbc38680590aa2138c0ca8009083a0c3409d86c50d0e121c29a86290e42163411e83bf04e6000445840ed850e13cc14080f701fe048408a40e180b20024070841d0e1a154400785ff061a03b436c871109c604ec2b286c70d920fcc1df85f50cfa1a7422b824b108e117c091827c81db00bc00788f901d60164186828f01d90006271866f013e138c2a8866f09b6121c050800081db1e3c02c857111f2003c1428009083a1c34271813b0d9219f436385f50d7e18d42c686ef08060efc125851b0a0603b41a48585028e22d2076c31106660bb403c80ed04f903ae30b874e81c3003c47c878903360a1437a40b388fa1444258408d8f6201da02cc05900e31dcc02dc78f0e2501660078837073e003c41b878f0a1d00e6204810680630a143754029801e1e2447c400f807209dc38684e5001200a42a8800f061e23a2007c02900121c342a8803904ee13940f6800f11f203043d682c108a60b1c2a382a1060a15c401888b90ce6140c0cd85b500e61dd2014c0290e2623e4004883705b2168402d85868053003c01c81ed0f2620dc16c8136804b057405982c10e460b1c15081c1004a00a4071811b022a102c41340398072016439a87eb0e21016600782b111f2002401c80590e6a038417486330c9e18c4046870d09ca1fac03886ef0efa1dcc3a8874f0aa21bb42b882950d7e1b1c31a85f5047a0efc0df88b104e216fc436844881c3023438684e5001e23e439a8059007200243f580710dde1df43b987510e9e154437685710d7e1b1c31286350bea02ec0d0823d077e22c40df826f0a06038406b8349045209b429740e1852a0c44199817305a20912046c1d111f1016600788370319015e2b087a4801f002438685ff0aaa003c02b830901f201643c784e504ee23a43894059801e17fc0a1805905ce120202cc8370bfe015c184800f0e1a06642aa8093007200242728277038a0a4c30785ef04ea08cc118805901c21d3c28e828f0422084c10786190c3e22242e98781030a121c01b853b01e603ac35d85dd03ae04ac300808d0b81050e3c780f98bfe003c02b80f90ee6002438684ed061209dc11e40f98e2200e447c8837001e17fc07c815b06620464297834681f3003c386827709ca20dc37787610bfe015c184819900120714354860f04ea03843a7828f01d60c442c385031201038601c88f9106e0382079c4e50aaa066418482b90c3e1e04243853b0ba606140e684e104ee225c30c828d038a183c11980590bde09d431b829301d6)) (q (ReplayFast.packedGroup 6 0x1e39483bf0326136426e807f06ba0af414686ef0126001c35f86cb0d8a1894311860b0c2a0ad43bf837d030e07c409a400782ba02d4377856b0bd60e4c208800700c21da448e874f01920c5c29b833883c3043c0b9813682a318bc0a841058ad604120d4c58b0351014e006805280030d9c00041dd8ef200020ecc6430001030e061800083af0e2c00041d1849a00020e6c935000107162188000833f067c000403b807600020dcc1b9000106be0d78000838713f400041c184aa00020ddc8c5000106ce298800083631274000416d82da00020d3c1a7000106b62fc8000835724ac00041a98ece00020d2c657000101262ca80008013002402441a383520002062c0c50001068622c8000833b00240ce419b897600020ccc7ab000106563878000832711dc00041918fce00020c6c6f1000106261ad80008043002401041858bda0002006c00d000105e62bd800082e7150c000416b908a00020a3c8430001050e1e980008283215c000413b8a4a000209bc75f000104be1cd80008253242c000412592120002090c72d00010456409800082270e44000410f89320002085c48d0001040e0d1800081f706ec00040f985f20002070c4f7000103761b28000817f124400040bb892a0002056c497000101fe24d800080fb11ec000407188a212da02ec411060e10ba02dc3d109e1014e2ff871100a302ec00087c30cb900fe00080bb08ee12ec40981b30eca06841a64037800211dc25d881307c61ce402081db0bd900ae0008477093613e43af8795007e09aa012c00108ee14c421888db0edd00760b483f9016a10bc08b879b01ba202403f84608013120c000c0bf00120174004870d003a00ac02985ff006e065400080ad0e1a01c41868688801300ac028878f007a000401580510f1e1c3400e80530bfe00dc0ca80ad004a01c4271841d001219dc07040518e1a007400088f90056014c2ff8037032a07b42aa8093015a009437787110ce21d3c17f828f0ed2110c1fa80510576016c36a867d021e221202dc041098e1da4000857711f2009400e88b30fd2140c18882bf096a152c0f287b30a5e1b0a028c02507ea02b43828000806f007400080530bfe024c05680250e1a0144284805d00b615ac20e830d0e3a0d0416f84e30d7e1b1c3648037048e115436685f50cfa111c03e405d8002009400e810311a215f42ef405b804a1c640004051800223e4104878f00a21bd2015c0fb005603e42ff801d00b61e3c02e810b015a000417380250e1a065428c871280bb1e3c00e805d021723442be878502070074171892680bb1c34000802508da02b400e8071020615ac38e84e3025d016e0158001065a0092015c0fb01f217fc00e811300561e3c02d88d10afa042c02e816a821700743c78581073d00ae07c85ff00560b9c00080ad004a1c34085851d0e9e18642bb83170d9a1d0c3b4410b81f217fc00e81130ee61604287402b80561e3c32f402b800203e42ff80ad00561d3c18b82ff0aee0a3401287690886245436b86d50c7619f4176812307ea042c2ba402b81f217fc089802b0f1e1c4c00e85810fd60dd2015c8f9003a03e42ff8113015a00943948773050a130c2c084350e2221d41e4802b102a15a41b9821d02821904121402b91f200740158369035a1822089c001015a009420e871d0d7e1b24366867d02261c4408a874f122a1da208ac8f9003a185a089c001004a1e3c070c8850e1102b647c80ad017f1d843c78700817b10e42d240af80c21e7c2148372815b02bc05e80ad017e009429c8000817f02b43c7801d016e01c407d8113000217fc2c9870c815b02bc056405183c212f40288041096612d423e8450815b02b405ec0bd00ba169a05ec439003a1e3c37440ad8002007405e80e104fe009438680710ad6045438886f5097a138c407804107e61c2445783bf088622f428184af08d6152409080bf015a0052090c70d0aa2138c01280010ad60efc369841107ce0d74015848502361cf43454115803a1e3c089c0310e5102f605e81038dde1e3c36c40bd817a1c243c78768817b009407d83f5017903ee3a4878f0df502f6038801d004a000405b85ff0e1a0b9c14684430ad6155413f84e3063a0efc36988bd0826106428384bf017a04842cd85af0dae1b54065862f0bfa14fa05ec70d004a09ec1e280470d62182c41740af803a04f203cc1690e5213d41428209015e0ca4052805f0d6a1902031c23709e5018608d811700c6018407d80fd06e60344334400b801619a2012c8f90d8205a41ce86c10f1e05a41fc8025003a02f4000856b003a040c2ff830d01261e3c37787610eaa1c3434484e3107e1a8440386bf0d8a14f4238815b0c6a1b3408a84d3004e028404f874f0a5a1714443812900f20752081c0bb0f860f941634053834a223c029893281f3007405b40d18b12040a017c0c907ed0096012802f01f102a605480d1065d037636782fb01b903e601286f4817b02f43b940dd82360fa408b806101f60d52012c02507fa1d64012801d02d21bfa012c01d004a1c4c05ec7ff085a1ba2012c01d00021c3427188f9050a009405e85ff04fe1c4431588cd0e821fac2f989450a120b7c1a086bf0d8e00dc12386350d9a17d4094807c817b069409240af85f613042c5858900c60dca012c7ff0411008e03b821705e5007600e87ff0002) (ReplayFast.packedGroup 6 0x17fc1df87490ec2009406284270ed200c43948277010e216c291408784ee0b9c0c783f508861a9435886af0c4a1984366860b0cfa0f3c26f81c903e500c60208389030a041c0184077800e0164045407189ae088c25b406d800e01640cf8025018a1e2c1d9813900da0a2a02cc0c5001a0f44213894100920aa402c838480b7075c037844b012a055c080815e804f064c013405981720732015c19b07120e140d081db020600aa029c06f03ad009e259817f004d00fe0038025018a00340c9803f0336045412982d5008206242598069095e0f2413487f90a220ccc03b82af089e16da01bc007018a167a015c45104be081a014c19303360454062800d031a168c05d842707ba0d5409b8397055a087a012c1c1000d003e3a7818f0df9001e00388f88017104432a40078016001c00680a70ee6001c005800f004a014c440830b04121d3c2b88936804b0cc40068193054a016c2b0833b0fda034c08e82f4801f1dcc00580070662003433880531102064c3a7876907ea0efc007841d10be1b1c36485f50cfa115c21e8021036613640dd851b0b060cf2010c7e501b5003e006815d001d006e1808571051e107442f814d0caa0ddc35f8677003e061c04f86350d3a117c2e2810902920bbc176824f03a9003e0058007066200340c9800f068606ec14381b30a59002e3ac80070042006c0298881001a0fe4005816900de00943b987490e521d3c22084e902b60e042b8861f0ef6174c36281f30b2e071c208826b08c611a409b8373089a0f1c1f080770a2a0cda012c00d02d21e742dc401b80a60ac4010800b000e23e400d8193001a0fe404a856102d20cac06b85b7023204dc226809b00ee10ac36f402180161dcc3a480530aa600843a782350d7e1b2c31286230eb2014c3b9855307021ca40068093051a001c01880870a2a040c0d5852f10ea01040c281c703fa038c06380cf05b601dc188863c8043002c3b980530e92154c0038037003715840c9819b022a006c043851102061ce42a786ad055a04dc1c1843b0175006e0c986588017001c00d8759001600341fc819302d201bc0dd81b3005600940d380bf10ea128a00dc77300a6220400380590eb21d3c3a487610dde0ac4006819300361ca40ad8021016a0574007879f037613bc15780410f2900861df8301051a024c20e885f029a19541bb86cb0c4e1934353801f030e027c3118829123a0adc2e6869b0c921804323809900e200841bf838f005101c61be837907ea0dba02cc773000e014c038872902b60efc47c80710e5215843b086ef001a064c19584ff10ea01640dd81b3091619a202cc19300b2003c0a686a6801f00340ae80b50b0610a4058800f0236017c199808c8133024c414804711ee0b1202cc561065613fc1e885670a9e0e140d981cd09b2016204ac3d10ace06a409d8384801700341fc8193033604540d780710362078400583d10b06112c2108101081e01b409983af08c101c60c9819b022a06bc0d684c303c2159c1aa406f8896108423140278326132a00dc00d0326066c08a81af050a0784105820707a2160c02781df03b6153c19980770a5e0e1404c8095089e0512003c759000e003437787610ee6082402985530ad601bc185818f00e20fe40548169004e05ec3348311064a05bc3a7828f09d209dc2c880750c220224086801a80e308242b5893680df0034003819301460fe40548169004e1f94296866900de078c0d38297008201c2051c773000e1da402980a30d9204f433e841d1109028e38e813c800f1d84003400d801a1c42045c1250115026e0de81a4811703140cf81a303b1021606283d4806f1ca41c0873f0c3d00960dc81a7035e064c07a835702f202ec09b85790a2205f4059400b87f2064c05a83e3085e1c0c2a685450e72050c0f0816d0f05001e47c87730e22014c44081930e92001c1fc8169004a056c394819b022a077401b830d10061afc366800b010a140c385874f010e040c0d588750e72026c38183a9018601dc2898372810f066c0c98195021e134406e843a810b064c0cd8115121e19a443a83a901cd002e0d7800a804b05a41fc8053051a22040498193004a0c2c274808b020a200c39481830d7e1b2c0cd8037032a1894311810f0d32037404e843b0bc613440cc402587f20a3400e830d004a060c0d3861d082205aa012c30d051a15ac0058729063a009404e88750ed605bc30c877b0c6a1b14401856d083e13640e2874f062e03c2012c3f90dde064c38181bb03c206cc03f8137010a1044043874f01a200941568668810b064c0b585c70d9e086c0c084ab036d002e0c9819b050a0784103870303b621d2003c7490ad61c4402988810326001c0ad87290336077400581af0616200c35f86cd00621c543b4400b8326066c0ca810f01ba002c21d84d10063064c0cd8658801700c4142878705e21da2003c053051a1bbc00381830a3204141d880b502ba069c0dc874f001602ba003c053051a1bbc4408193000e0c2c274808b020a200c394818b032e1b2c364819b022a0654311867d021e1dfc06e843b09a2243c3348085014610744428768800f1bbc003841d010e03aa003c0b502ba00c400383010e9e02bc10e858902260bec076c0ed047d001e39483bf051a1bbc2b58093000e200c42486bf0d961894311860b056a1dfc0c381ef0269))) (q (q (ReplayFast.packedGroup 6 0x18542fa886110ee1a7c2908019001213ac0df8062800b00040e0836d03f60fd41df800b0d5e1484007801106220cd419983a5009e0594002801f002e115c45b838d079201a4041401f819604c2007c0c5001d004600083bf0d5e14840fd80110a06161421e84570aea105420d81490b35004600086af0c721a5c0fd84a1094e146c29a82cb09d60802006c00700b2021401c874f03821c442ff80110a5214ac3b483f500020db43be828f077e024c3b0800d0cea19e431286610d1e18541f583ef0942129443b869f087a11141678503003216140798034801b0004049836d03f61df439483bf0ec21bbc005862d0d2e00342508777094a140c0e3801f087a161419a833300ce0e9402788750206081200fc00106da19940a58017882a106c2cd4011857a00040038059010a17fc01c874f051e07041ca80930ed20db40fd80170cea1a0433c86610c4618544308011056a1a7c04e80a103060d74004881502820e341b9401780021df414780c5077e024c3b086ef001618b43578621001a148400882b50142027c0c585c503aa003e0df87e30d39002e000836d03f60efc2fd85fd10ee1a7c43080190012106c1de869d029200cc2eb85d9091e16fc138820f0a1614840e982570d61001e38883bf0bfe01643b9800f083a001c3768825002d001e0008773001e1074186800711020efc3b086ef001607b40ad82e7057a00fc3a7828f10be15c435f86cb0d8e1b2431a86230bea19f440d845f0d3a052403581d50c7e0c8c17680ef02122474016400b801e1dcc440800b0e9e217c00bc6bf0d8a1b1c364868f0c2a17d433e82bd000210741df80930dde117c22b869d02921da41b688770d3e10fc18c8019001200cc27385d70496123a007c0070ee622041df800f0616005c0f6815b115a00fc408401780021dcc003800f09d20c2c44083bf01261ca43be80550e9e08d42b886bf0d92012442486610cfa142c2828279057a00043b086ef0df2104c20c87690b3622dc1b680cb07e1003e00781ed02b60cc401b400f8e52082402f400791021dcc1df87610dde001c00787490efa0af4001801b007e1d3a007c773000e10741868881077e1d843778017001e1bb427483fb0d7e1b2c3648847032e062c31286230cfa09c413c8011013e17042568149025a116a00bc0010ee622041df87610dde073c0a686270c0e1a9c23c82d703f2206c0958321057a006a007c001083a024c3b086ef00161d3c42f865506ee1afc00f809f0d1e0674172821480171ca414281af065615841a384ff0a5e145c10b82ad047e0bcc33481bb009a103412440078ee6001c1048331000600dc01f800e800f00043b9874900da127c000806d03da13143a4877311021d8437780070e9e1da405a83f500020db418081cf051a024c2f4856f0192002c32586530c9a1a3c311860b0f2212943bf801708ca06d2005c001039e0a342f4836d00620efc43b869f0e5601141ae800b005d00c600083130a162082005c16f030e002c018400782ba0cac00380b5086e10a405784fb038605ca036c749051a1dcc44083bf01261d84377872900be0c2c27480550e9e08d42b886fd0d7e1b2c36386c91092065c0c586250c6a188c2fa867d04f208b43bf87b905d6022408f812707fd01560ae83bf06561584399834304de0e94144884701ee0bdc07f8411022e0aac3ad4039818a01544978039024900de000815d006d019e18886f70665018e01985d70bb2123c065829080bf000414281af02ba13d4199804f00be08140f581e680c30004330868f0f4e14ec371405b80fa069c0564059865a0002024c4e9061622c2020c1550dc100e60008389007100fe00083310ac20f02010c0010ad6058c3a4815b007e14cc3a78311000e10cc2128373037613ec2c4876d043a070c05280ec800f008400381ba807f22a4000403786860a040b884f280630f9c33985490a8a0f4439c81b303a203e40e5402b827e09941794029854602ac1604027818a108c092859e8043018401080a50432069c11f4025818a038403d4023818a2102010c2870652018a006c12d062a0e842ba400781fa08e40b081530652008a000c00d0f1e001c062802700b204942d48027000201b43ac4001800e009c03b8025018a010402c8125077e1da41fa85ff0126064c3ac844300421d3c2bb8029082200043ab87bb024601fc281831102ee01c2014c007018a009c02c81250b3900860038027018a010402c8125001a0a9419280490042168c1eb8650804f001c00681930052009c1fc805b001a001c0148027085a0fe40a385ff0e2e00943a4875902d2019c0eb892f08c6199c020874f087a0274015872905ce024419f402980a20032013c007004e049401b40278052001c2ff83bf0e92009406283d1008200c43948027031e0b9c13b88eb07a200940038081018a00340c984d90216205404e8875056605fc30f84b70bea1e8a018c029007e1d62014c0070bfe0efc01280810e921d8437780c5032600c409280bd00521ca40c782e704ee1da4221808711a6148c281850709d6168c2088757110a135c3408677041a188c309860b045e0ae419f8897021a149c29585e50e9900a60038759024a02f42ff828d0ec21bbc012819b032204dc26487690052110c1fa874f0aee0c5c48a81230dae1b5420d863b0cfa052c1004031800e) (ReplayFast.packedGroup 5 0x484198878d00e60b7412d82c303d203540fa40098012124a003c0030f1e004400387128023000c3c780030926154c00780050022048401f88cd046a1b1c2fa86f30006048437a40118006124c00781210f1e002637a80090df5003e00280de801b0004002832b00ae00ac009400580061e3c00180050ffd001e06285a6800b14e40004003800a000c388816900861c4400185ff000a0004003874902d20fe4007877300121ca4141815901d2023c3da8266800f000400381c10ee60c344408749051a05a41fc806f037600340f6815b039e131402d8875025204dc0b98183056a186430f86250ba611e407281f6801b05a43948159050a1ea2004c49f0001001e0b48010800717fc0028711000e082400180270ee6220400b40038002000c26285090412024c0e086bd0ee622043a78301003202a43b4836d0012027443a805b09b2098445d88ef00e900261fc870301b206ec01d804b00b619a2003c001000a1c440b485ff0e92001c284800d00121dcc2d680050e2205a43a485ff000e003400487730e5200940b483f9085a05641d78468801300042ff83090a121bbc2b5893f127613a402486bf11760f0c1dd86cd04e21cdc18f814f00021bbc2b5893b0d7e1b3439b85af063e024c28485ab0d9617543628309051a1d841fc8009082210ac21083730992220c20084050a82044423a80a111e900360008509000e1d2404987610dde07043b988810ad60c3400e815b039e053429986910da20c7c2ab85ab06da0334006401d83821dcc1868881051a024c0008729035e0a140e087730ad614243b083f9003a1d3c18b870b0dae1b44317863b0f22179c2b6880300ba107c10684d9028e05ac120816f025e03c403281d30dce059a00ec001035e0a140b484f506220ca439b804f02ce1b5c0a88204800f00040b480230ee622042b58509000e24ec18584e90d7e170c45d40078002008c3b9856b11021d240b480210e520a140d784f500f20c443a7873706021b5c368863b0f22179c00388028033008c440877302d20fe421780090039005e000830b04b900461fc80b5085e1cc2007c3f900a50036478856d083e0d8a004c0010a1215ac274830b0092200c1db86bf08c21b3443f400789b21ae2002c0590dde1d842ff83bf0e22001c06281c100721d3c00281ed04ee1da41fa800b0e920cc43c583db008210f41d985030afe018426c8008801700041b6818f051e0b9c0e7837b006207cc2f48045008e18140ba802e80131a9428f4005800e01642ff80390e9e0a3c3888093001a1da400080390e9e07041b681fb07ea1df41048729010a0efc3b086ef000a19d433c867b0cc2)) (q (ReplayFast.packedGroup 3 0x14400040038d82000404b8007001210741df80050005002600080c1124200a416380fb0029001e39a81210e2100161878472800702dc000c0030ffe000c3c78005000200f4389400580061e3c00280010006124c38981c10e021b6438486fb077e0fd4005800d1199001600181210c190006001878f0002000c00280090aca0fcc1988493000e0c3420e855301261c241df836d001a233442f85710d7e157426a400980061e3c0018493000e154c09080930dea0034466874110be15c435f8889077e1b6438486fb07ea0b9c00d400780060484007800700460ff400880090e2500460008003000e0ff40b1800f000a) (ReplayFast.packedGroup 0 0x23e4001878f0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h32 h36 h42 h52 h56 h60 h64 h92 h94 h100 h106 h107 h122 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1012,(R u37 Z2287 37),Z3500⟩,⟨(R u71 Z368 71),Z1210,(R u121 Z2532 121),Z3764⟩,⟨(R Z646 u69 69),Z1507,(R Z2803 u120 120),(R Z3946 u12 12)⟩,⟨Z859,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121),Z859⟩⟩,⟨⟨(R u1 Z44 1),Z1067,(R u106 Z2356 106),Z3569⟩,⟨Z457,(R u121 Z1270 121),(R Z2615 u52 52),Z3824⟩,⟨(R u7 Z713 7),(R Z1577 u32 32),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3980⟩,⟨Z892,(R u101 Z1938 101),(R (R (R Z3207 u94 94) u122 122) u128 128),Z892⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1125,Z2385,Z3613⟩,⟨(R u106 Z485 106),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2694 u100 100) u120 120),Z3874⟩,⟨(R u71 Z748 71),Z1604,(R u57 Z2929 57),Z4034⟩,⟨Z913,(R u36 Z2029 36),Z3319,Z913⟩⟩,⟨⟨Z290,(R u71 Z1167 71),Z2483,Z3716⟩,⟨Z581,(R (R Z1390 u92 92) u123 123),Z2760,Z3902⟩,⟨Z798,(R u36 Z1728 36),(R u57 Z3015 57),(R Z4097 u60 60)⟩,⟨Z952,(R (R u106 Z2164 106) u122 122),Z3385,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1021 u92 92),(R u101 Z2304 101),Z3512⟩,⟨(R u1 Z392 1),Z1225,(R Z2564 u52 52),Z3780⟩,⟨Z653,Z1517,(R u56 Z2811 56),(R (R Z3952 u12 12) u107 107)⟩,⟨Z868,(R u101 Z1901 101),(R u121 Z3149 121),Z868⟩⟩,⟨⟨(R u65 Z67 65),(R Z1074 u69 69),(R u106 Z2362 106),Z3575⟩,⟨(R u106 Z470 106),(R u121 Z1277 121),Z2624,Z3828⟩,⟨(R u7 Z720 7),Z1582,(R u57 Z2916 57),(R Z3996 u60 60)⟩,⟨Z899,(R u37 (R u7 Z1971 7) 37),Z3231,Z899⟩⟩,⟨⟨(R Z162 u12 12),(R u7 Z1137 7),Z2404,Z3644⟩,⟨Z509,Z1341,Z2700,Z3878⟩,⟨Z762,(R (R Z1657 u92 92) u128 128),(R u121 Z2942 121),(R Z4047 u60 60)⟩,⟨Z919,(R (R Z2058 u100 100) u120 120),Z3324,Z919⟩⟩,⟨⟨(R Z298 u69 69),(R u71 Z1174 71),(R Z2487 u128 128),Z3722⟩,⟨(R Z597 u92 92),(R (R (R Z1420 u12 12) u32 32) u60 60),(R u56 Z2768 56),Z3914⟩,⟨Z803,(R Z1761 u100 100),Z3105,(R (R Z4144 u60 60) u107 107)⟩,⟨Z966,(R (R u106 Z2169 106) u122 122),Z3401,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1028,Z2329,Z3531⟩,⟨(R u65 Z418 65),(R u57 Z1244 57),Z2583,Z3786⟩,⟨Z675,Z1553,Z2843,(R (R Z3957 u12 12) u60 60)⟩,⟨Z877,(R u37 Z1912 37),(R Z3180 u64 64),Z877⟩⟩,⟨⟨(R u65 Z71 65),Z1098,Z2369,Z3583⟩,⟨Z477,Z1288,(R Z2642 u123 123),Z3832⟩,⟨Z728,Z1586,(R u57 Z2920 57),(R Z4014 u60 60)⟩,⟨Z904,(R u101 (R u71 Z1997 71) 101),(R Z3235 u64 64),Z904⟩⟩,⟨⟨(R Z189 u100 100),(R u7 Z1145 7),(R Z2430 u107 107),Z3658⟩,⟨Z522,Z1362,(R u101 Z2729 101),Z3882⟩,⟨Z785,(R u37 (R u1 Z1677 1) 37),(R u57 Z2951 57),Z4063⟩,⟨Z932,(R u121 (R u106 Z2096 106) 121),Z3333,Z932⟩⟩,⟨⟨(R u71 Z327 71),(R u56 Z1186 56),(R u57 Z2497 57),Z3754⟩,⟨Z609,Z1489,Z2784,(R Z3934 u60 60)⟩,⟨(R u1 Z814 1),(R (R Z1813 u100 100) u107 107),(R u57 Z3112 57),(R Z4159 u60 60)⟩,⟨Z973,Z2195,Z3449,Z973⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1054,Z2343,Z3563⟩,⟨(R u65 Z430 65),(R u57 Z1253 57),(R Z2591 u122 122),Z3805⟩,⟨(R Z702 u94 94),Z1568,(R Z2856 u120 120),(R Z3965 u32 32)⟩,⟨Z882,(R u101 Z1933 101),(R Z3184 u64 64),Z882⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1112,(R u106 Z2374 106),Z3595⟩,⟨(R u106 Z481 106),Z1312,Z2675,Z3861⟩,⟨(R u71 Z740 71),Z1591,(R u57 Z2925 57),Z4024⟩,⟨Z909,(R u36 Z2022 36),(R (R Z3260 u123 123) u128 128),Z909⟩⟩,⟨⟨Z264,(R u71 Z1158 71),(R Z2458 u64 64),Z3666⟩,⟨Z573,Z1366,Z2753,(R Z3895 u12 12)⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),(R u57 Z3011 57),(R (R Z4076 u32 32) u60 60)⟩,⟨Z945,(R u106 Z2147 106),Z3353,Z945⟩⟩,⟨⟨Z334,(R u56 Z1198 56),(R u121 Z2519 121),Z3760⟩,⟨Z629,(R Z1497 u94 94),Z2797,(R Z3942 u12 12)⟩,⟨(R u65 Z845 65),(R (R u36 Z1841 36) u52 52),(R u57 Z3123 57),(R u65 Z845 65)⟩,⟨(R Z995 u52 52),(R u106 Z2262 106),Z3472,(R Z995 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1015,(R u37 Z2290 37),Z3501⟩,⟨Z386,Z1213,Z2541,Z3775⟩,⟨(R Z647 u69 69),Z1508,Z2806,(R Z3947 u12 12)⟩,⟨Z864,(R u101 Z1890 101),(R u121 Z3142 121),Z864⟩⟩,⟨⟨(R u1 Z45 1),(R Z1070 u69 69),Z2358,Z3570⟩,⟨(R (R Z462 u12 12) u42 42),(R u121 Z1271 121),(R Z2616 u52 52),Z3825⟩,⟨(R u7 Z714 7),(R Z1578 u32 32),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3982⟩,⟨Z894,(R u101 Z1939 101),(R (R Z3209 u94 94) u122 122),Z894⟩⟩,⟨⟨Z141,(R Z1126 u94 94),Z2388,Z3620⟩,⟨(R u106 Z486 106),(R (R Z1338 u92 92) u122 122),(R (R Z2696 u100 100) u120 120),Z3875⟩,⟨(R u71 Z749 71),(R (R Z1653 u92 92) u94 94),(R u121 Z2939 121),Z4037⟩,⟨Z915,(R u56 (R u36 Z2030 36) 56),Z3321,Z915⟩⟩,⟨⟨Z293,(R u71 Z1169 71),(R Z2484 u128 128),Z3718⟩,⟨(R Z593 u92 92),(R (R Z1391 u92 92) u123 123),(R u56 Z2764 56),Z3904⟩,⟨Z800,(R Z1737 u42 42),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4098 u60 60)⟩,⟨Z958,(R (R u106 Z2166 106) u122 122),Z3386,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1022 u92 92),(R u101 Z2311 101),Z3515⟩,⟨(R u1 Z398 1),(R Z1231 u120 120),(R Z2567 u52 52),Z3782⟩,⟨Z656,Z1518,(R u56 Z2813 56),(R Z3953 u12 12)⟩,⟨Z869,(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121),Z869⟩⟩,⟨⟨(R u65 Z68 65),Z1076,(R u106 Z2366 106),Z3577⟩,⟨Z472,(R u121 Z1279 121),Z2627,Z3829⟩,⟨(R u7 Z722 7),Z1583,(R u57 Z2917 57),Z4000⟩,⟨Z901,(R u37 (R u7 Z1973 7) 37),(R Z3232 u64 64),Z901⟩⟩,⟨⟨Z178,(R u7 Z1139 7),Z2411,Z3652⟩,⟨Z512,Z1346,(R u37 Z2710 37),Z3879⟩,⟨Z773,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2943 121),Z4048⟩,⟨Z921,(R (R Z2060 u100 100) u120 120),Z3325,Z921⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1175 71),Z2488,Z3724⟩,⟨(R Z598 u92 92),Z1469,(R u56 Z2769 56),Z3920⟩,⟨Z804,Z1765,(R u57 Z3106 57),(R Z4145 u107 107)⟩,⟨Z969,Z2191,Z3412,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1032,Z2332,Z3534⟩,⟨(R u65 Z424 65),(R u57 Z1245 57),Z2586,Z3787⟩,⟨Z679,Z1564,Z2845,(R Z3958 u12 12)⟩,⟨Z878,(R u37 Z1913 37),(R Z3181 u64 64),Z878⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1102,Z2370,Z3585⟩,⟨Z478,Z1309,(R Z2644 u123 123),Z3833⟩,⟨(R u71 Z733 71),Z1588,(R u57 Z2922 57),Z4017⟩,⟨Z905,(R u101 (R u71 Z1999 71) 101),(R Z3236 u64 64),Z905⟩⟩,⟨⟨(R Z190 u100 100),(R u7 Z1148 7),Z2435,Z3660⟩,⟨Z525,Z1363,(R u101 Z2732 101),Z3883⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),(R u57 Z2953 57),(R Z4066 u32 32)⟩,⟨Z935,(R u121 (R u106 Z2100 106) 121),Z3335,Z935⟩⟩,⟨⟨(R u71 Z330 71),(R u56 Z1189 56),(R u57 Z2499 57),Z3756⟩,⟨Z611,(R Z1494 u94 94),Z2786,(R Z3939 u12 12)⟩,⟨(R u1 Z823 1),(R Z1814 u100 100),(R u57 Z3116 57),(R Z4165 u60 60)⟩,⟨(R Z992 u52 52),Z2223,Z3458,(R Z992 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1056,Z2344,Z3564⟩,⟨Z436,(R u57 Z1254 57),(R Z2592 u122 122),Z3821⟩,⟨(R Z704 u94 94),Z1569,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3967⟩,⟨Z883,(R u101 Z1934 101),Z3192,Z883⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1121,Z2375,Z3596⟩,⟨(R u106 Z482 106),Z1313,Z2677,Z3866⟩,⟨(R u71 Z742 71),Z1592,(R u57 Z2926 57),(R Z4026 u107 107)⟩,⟨Z910,(R u56 (R u36 Z2023 36) 56),(R (R Z3262 u123 123) u128 128),Z910⟩⟩,⟨⟨Z267,(R u71 Z1161 71),(R Z2459 u64 64),Z3668⟩,⟨Z576,Z1367,(R u56 Z2754 56),(R Z3896 u12 12)⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),(R u57 Z3012 57),(R Z4077 u32 32)⟩,⟨Z947,(R u106 Z2148 106),Z3372,Z947⟩⟩,⟨⟨(R u7 Z338 7),(R u56 Z1201 56),(R u121 Z2523 121),Z3761⟩,⟨Z631,(R Z1498 u94 94),Z2798,(R Z3943 u12 12)⟩,⟨(R u65 Z847 65),(R (R u36 Z1843 36) u52 52),(R u121 Z3132 121),(R u65 Z847 65)⟩,⟨(R Z996 u52 52),(R u106 Z2265 106),Z3477,(R Z996 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1017 u92 92),(R u37 Z2291 37),Z3508⟩,⟨Z387,Z1219,(R Z2562 u52 52),Z3776⟩,⟨(R Z651 u69 69),Z1509,(R u56 Z2807 56),(R Z3949 u12 12)⟩,⟨Z865,(R u101 Z1898 101),(R u121 Z3143 121),Z865⟩⟩,⟨⟨(R u65 Z64 65),(R Z1072 u69 69),Z2359,Z3572⟩,⟨Z467,(R u121 Z1274 121),(R Z2618 u52 52),Z3826⟩,⟨(R u7 Z716 7),Z1580,(R u57 Z2914 57),Z3986⟩,⟨Z895,(R u101 Z1940 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z895⟩⟩,⟨⟨(R u36 Z157 36),(R Z1127 u94 94),Z2389,Z3635⟩,⟨Z487,(R (R Z1339 u94 94) u122 122),(R (R Z2698 u100 100) u120 120),Z3876⟩,⟨Z754,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u121 Z2940 121),Z4043⟩,⟨Z916,(R u56 Z2031 56),Z3322,Z916⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1171 71),(R Z2485 u128 128),Z3719⟩,⟨Z594,(R (R Z1392 u92 92) u123 123),(R u56 Z2766 56),Z3906⟩,⟨Z801,(R u106 Z1755 106),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4126 u60 60)⟩,⟨Z961,(R (R u106 Z2167 106) u122 122),Z3388,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1023,(R u101 Z2317 101),Z3524⟩,⟨Z410,(R u57 Z1239 57),Z2579,Z3783⟩,⟨Z657,Z1519,(R u56 Z2815 56),(R Z3954 u12 12)⟩,⟨Z871,Z1905,Z3158,Z871⟩⟩,⟨⟨(R u65 Z69 65),Z1077,(R u106 Z2367 106),Z3578⟩,⟨(R u106 Z473 106),(R u121 Z1280 121),Z2630,Z3830⟩,⟨(R u7 Z723 7),Z1584,(R u57 Z2918 57),(R Z4002 u32 32)⟩,⟨Z902,(R u37 (R u7 Z1974 7) 37),(R Z3233 u64 64),Z902⟩⟩,⟨⟨Z181,(R u7 Z1141 7),Z2418,Z3653⟩,⟨(R Z515 u12 12),Z1347,(R u37 Z2716 37),Z3880⟩,⟨(R (R Z779 u12 12) u32 32),(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),(R Z4050 u32 32)⟩,⟨Z922,(R u57 Z2076 57),Z3327,Z922⟩⟩,⟨⟨(R u71 Z320 71),Z1177,(R u57 Z2490 57),Z3733⟩,⟨Z602,Z1470,Z2771,(R Z3924 u107 107)⟩,⟨Z809,(R u36 Z1773 36),(R u57 Z3110 57),(R Z4150 u60 60)⟩,⟨Z970,Z2193,Z3427,Z970⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1046 u5 5),Z2333,Z3543⟩,⟨(R u65 Z427 65),(R u57 Z1248 57),(R Z2588 u122 122),Z3789⟩,⟨(R Z699 u94 94),Z1565,Z2850,(R Z3959 u12 12)⟩,⟨Z879,Z1931,(R Z3182 u64 64),Z879⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1103,(R u106 Z2372 106),Z3589⟩,⟨(R u106 Z479 106),Z1310,(R Z2645 u123 123),Z3837⟩,⟨(R u71 Z736 71),Z1589,(R u57 Z2923 57),(R Z4019 u32 32)⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),(R (R Z3258 u123 123) u128 128),Z906⟩⟩,⟨⟨(R Z191 u100 100),(R u7 Z1149 7),Z2440,Z3663⟩,⟨(R Z541 u107 107),Z1364,(R u101 Z2742 101),Z3885⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),(R u57 Z2955 57),(R Z4072 u32 32)⟩,⟨Z940,(R u121 Z2109 121),Z3339,Z940⟩⟩,⟨⟨(R u71 Z331 71),Z1194,(R u57 Z2503 57),Z3758⟩,⟨(R Z621 u5 5),(R Z1495 u94 94),Z2788,(R Z3940 u12 12)⟩,⟨Z833,(R u36 Z1819 36),(R u57 Z3117 57),(R Z4166 u60 60)⟩,⟨(R Z993 u52 52),(R u36 Z2228 36),Z3463,(R Z993 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1058,Z2345,Z3566⟩,⟨Z440,(R u121 Z1265 121),(R Z2593 u122 122),Z3822⟩,⟨Z705,Z1571,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3970⟩,⟨Z887,(R u101 Z1936 101),(R (R Z3205 u122 122) u128 128),Z887⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1123 u94 94),Z2382,Z3610⟩,⟨Z483,Z1314,Z2682,Z3868⟩,⟨(R u71 Z745 71),Z1594,(R u57 Z2927 57),Z4028⟩,⟨Z911,(R u56 Z2025 56),(R Z3263 u123 123),Z911⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1163 71),(R Z2460 u64 64),Z3670⟩,⟨Z577,Z1384,(R u56 Z2755 56),Z3898⟩,⟨Z796,Z1712,(R u57 Z3013 57),(R Z4078 u32 32)⟩,⟨Z948,(R u106 Z2154 106),Z3382,Z948⟩⟩,⟨⟨(R u7 Z344 7),(R Z1203 u32 32),(R u121 Z2525 121),Z3762⟩,⟨Z635,Z1505,Z2799,(R Z3944 u12 12)⟩,⟨(R u65 Z849 65),(R (R u36 Z1844 36) u52 52),(R u121 Z3136 121),(R u65 Z849 65)⟩,⟨Z999,Z2268,Z3479,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1018 u92 92),Z2299,Z3509⟩,⟨(R u1 Z389 1),Z1222,(R Z2563 u52 52),Z3778⟩,⟨Z652,Z1510,(R u56 Z2808 56),(R Z3950 u12 12)⟩,⟨Z866,(R u101 Z1899 101),(R u121 Z3144 121),Z866⟩⟩,⟨⟨(R u65 Z65 65),(R Z1073 u69 69),(R u106 Z2361 106),Z3574⟩,⟨Z469,(R u121 Z1276 121),(R Z2619 u52 52),Z3827⟩,⟨(R u7 Z719 7),Z1581,(R u57 Z2915 57),Z3989⟩,⟨Z897,(R u101 Z1941 101),Z3211,Z897⟩⟩,⟨⟨(R u36 Z160 36),(R u7 Z1135 7),Z2392,Z3641⟩,⟨Z493,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2699 u100 100) u120 120),Z3877⟩,⟨Z758,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2941 121),Z4044⟩,⟨Z917,Z2052,Z3323,Z917⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1172 71),(R Z2486 u128 128),Z3721⟩,⟨(R Z595 u92 92),Z1396,(R u56 Z2767 56),(R Z3910 u32 32)⟩,⟨Z802,(R u106 Z1758 106),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4127 u60 60)⟩,⟨Z964,(R (R u106 Z2168 106) u122 122),Z3390,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1025,Z2325,Z3530⟩,⟨(R u65 Z415 65),(R u57 Z1242 57),Z2580,Z3784⟩,⟨Z665,Z1520,Z2832,(R Z3955 u12 12)⟩,⟨Z875,(R u37 Z1911 37),(R Z3179 u64 64),Z875⟩⟩,⟨⟨(R u65 Z70 65),Z1097,(R u106 Z2368 106),Z3579⟩,⟨(R u106 Z476 106),Z1282,(R Z2641 u123 123),Z3831⟩,⟨(R u7 Z725 7),Z1585,(R u57 Z2919 57),Z4004⟩,⟨Z903,(R u101 (R u71 Z1988 71) 101),(R Z3234 u64 64),Z903⟩⟩,⟨⟨Z184,(R u7 Z1143 7),Z2424,Z3654⟩,⟨Z520,Z1358,Z2722,Z3881⟩,⟨(R (R Z783 u12 12) u32 32),(R u37 (R u1 Z1672 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4062 u60 60)⟩,⟨Z926,(R u57 Z2080 57),Z3328,Z926⟩⟩,⟨⟨(R u71 Z321 71),Z1182,(R u57 Z2493 57),Z3735⟩,⟨Z605,Z1472,Z2772,(R Z3933 u60 60)⟩,⟨Z811,Z1791,(R u57 Z3111 57),(R Z4155 u60 60)⟩,⟨Z971,Z2194,Z3445,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1051,Z2339,Z3545⟩,⟨(R u65 Z428 65),(R u57 Z1251 57),(R Z2589 u122 122),Z3791⟩,⟨(R Z701 u94 94),Z1566,(R Z2855 u120 120),Z3963⟩,⟨Z881,(R u101 Z1932 101),Z3183,Z881⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1105,(R u106 Z2373 106),Z3593⟩,⟨Z480,Z1311,(R Z2646 u123 123),Z3854⟩,⟨(R u71 Z739 71),Z1590,(R u57 Z2924 57),Z4021⟩,⟨Z907,Z2011,(R (R Z3259 u123 123) u128 128),Z907⟩⟩,⟨⟨Z261,Z1151,(R Z2456 u64 64),Z3665⟩,⟨(R Z545 u107 107),Z1365,Z2748,Z3886⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),(R u57 Z3010 57),(R Z4073 u32 32)⟩,⟨Z943,(R u106 Z2144 106),Z3351,Z943⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1195 56),(R u121 Z2516 121),Z3759⟩,⟨Z628,(R Z1496 u94 94),Z2796,(R Z3941 u12 12)⟩,⟨(R u65 Z840 65),(R (R u36 Z1839 36) u52 52),(R u57 Z3118 57),(R u65 Z840 65)⟩,⟨(R Z994 u52 52),(R u106 Z2261 106),Z3469,(R Z994 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1064,Z2349,Z3568⟩,⟨Z446,(R u121 Z1268 121),Z2594,Z3823⟩,⟨(R u7 Z710 7),Z1572,(R u56 (R Z2882 u52 52) 56),(R Z3977 u60 60)⟩,⟨Z891,(R u101 Z1937 101),(R (R (R Z3206 u94 94) u122 122) u128 128),Z891⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1124 u94 94),Z2383,Z3611⟩,⟨(R u106 Z484 106),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2688,Z3873⟩,⟨(R u71 Z746 71),Z1595,(R u57 Z2928 57),(R Z4031 u60 60)⟩,⟨Z912,(R u56 (R u36 Z2028 36) 56),Z3317,Z912⟩⟩,⟨⟨Z287,(R u71 Z1165 71),(R Z2461 u64 64),Z3675⟩,⟨Z579,(R (R Z1389 u92 92) u123 123),(R u56 Z2757 56),Z3900⟩,⟨Z797,(R u36 Z1724 36),(R u57 Z3014 57),(R Z4088 u107 107)⟩,⟨Z950,(R u106 Z2156 106),Z3384,Z950⟩⟩,⟨⟨(R u71 Z367 71),Z1209,(R u121 Z2529 121),Z3763⟩,⟨Z637,Z1506,(R Z2802 u120 120),(R (R Z3945 u12 12) u32 32)⟩,⟨(R u65 Z851 65),(R u37 Z1876 37),(R u121 Z3137 121),(R u65 Z851 65)⟩,⟨Z1002,(R u37 Z2285 37),Z3488,Z1002⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
