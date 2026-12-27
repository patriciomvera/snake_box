import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s1890658 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 3959873587) (lf 679955) (lf 572024230805094494)) (node (lf 100615985504407) (lf 101717107875993) (lf 139103053766813) (lf 100066832859176)) (node (lf 14966579355) (lf 1564735) (lf 7047274537) (lf 138553901154406)) (node (lf 128105521160357) (lf 13691822274) (lf 811059) (lf 128105521160357))) (node (node (lf 148439304618014) (lf 4279914870218672078868) (lf 121510599237829) (lf 141304358969537)) (node (lf 119307280490633) (lf 4501284810151336230938) (lf 69825364451359) (lf 128654940913716)) (node (lf 11208532131) (lf 106115691372703) (lf 130307900334251) (lf 11208532131)) (node (lf 129204361715875) (lf 120410416455883) (lf 7852433461) (lf 129204361715875))) (node (node (lf 12013723795) (lf 101717107957927) (lf 1794139) (lf 3211535)) (node (lf 120409073885339) (lf 855786745484361882) (lf 15772475619) (lf 116560715481146)) (node (lf 95119098552483) (lf 9371806279240076607646) (lf 139104127639757) (lf 95119098552483)) (node (lf 12684992677) (lf 14832771277) (lf 141303956185273) (lf 12684992677))) (node (node (lf 99516339658901) (lf 66524816023607) (lf 999920078253801626) (lf 3309935)) (node (lf 14832378013) (lf 103916399665309) (lf 131407277777123) (lf 119860995244116)) (node (lf 127005338443943) (lf 13356277955) (lf 140203773485263) (lf 127005338443943)) (node (lf 8781505959783715651750) (lf 14966972619) (lf 8255266875) (lf 8781505959783715651750)))) (node (node (node (lf 13020446866) (lf 12148170899) (lf 14698569923) (lf 572022031244836926)) (node (lf 100066162573463) (lf 106115288703129) (lf 1135028616763637916) (lf 126455112319016)) (node (lf 8191210140627843104918) (lf 69823350956063) (lf 8121032745) (lf 138554169589866)) (node (lf 8560081976655523119240) (lf 1630279) (lf 1859763) (lf 8560081976655523119240))) (node (node (lf 13825851550) (lf 103916265447589) (lf 990910679573217476) (lf 141304291852480)) (node (lf 7969714099905612644488) (lf 105016045559963) (lf 139652943790286) (lf 139650057355316)) (node (lf 11476983971) (lf 105015911309487) (lf 131407411765419) (lf 11476983971)) (node (lf 1053937981860438178) (lf 129207314784459) (lf 8121147447) (lf 1053937981860438178))) (node (node (lf 7748434236364146507923) (lf 855785096552530086) (lf 122610379350227) (lf 3195157)) (node (lf 120409073868947) (lf 33539064504365) (lf 15772442787) (lf 1523770)) (node (lf 94569275629730) (lf 141300197744829) (lf 130307833036972) (lf 94569275629730)) (node (lf 4228243499) (lf 15906611405) (lf 140754200363192) (lf 4228243499))) (node (node (lf 810733705035423890) (lf 31339638497305) (lf 6241869909) (lf 98966247473176)) (node (lf 8117414157133615939732) (lf 106115557138605) (lf 131407277777063) (lf 136353669906516)) (node (lf 127005875298467) (lf 13624729795) (lf 1076488969238724782) (lf 127005875298467)) (node (lf 97318524526761) (lf 16040845519) (lf 563017031416119356) (lf 97318524526761)))) (node (node (node (lf 1245321) (lf 12550824099) (lf 51132995510293) (lf 141304358756543)) (node (lf 252219172996694036) (lf 136901614280857) (lf 8523604059) (lf 138549740404776)) (node (lf 10625612834976808796184) (lf 69823216705583) (lf 136355080093864) (lf 2080894)) (node (lf 58827831861283) (lf 127007486173379) (lf 991349) (lf 58827831861283))) (node (node (lf 5570207763) (lf 828761849185206420) (lf 990910679573102740) (lf 3219847)) (node (lf 7969822190145161560200) (lf 105015911276715) (lf 6308986960) (lf 119858981978166)) (node (lf 15235113123) (lf 140200551866527) (lf 1071986469458493610) (lf 15235113123)) (node (lf 1417261) (lf 129207314768067) (lf 974951) (lf 1417261))) (node (node (lf 46732801155093) (lf 855784546461073558) (lf 121510733439131) (lf 3277083)) (node (lf 981886983818403986) (lf 35738221977645) (lf 486445940937883684) (lf 116561118134336)) (node (lf 1368103) (lf 141300197728433) (lf 69826438324303) (lf 1368103)) (node (lf 12819243183) (lf 6376005711) (lf 8523849851) (lf 12819243183))) (node (node (lf 1237015) (lf 66524816023593) (lf 68725718605909) (lf 116558433779736)) (node (lf 4228112411) (lf 139101174472861) (lf 1071984270166999206) (lf 128657491050586)) (node (lf 1035927981531652258) (lf 8338874188302428700867) (lf 958563) (lf 1035927981531652258)) (node (lf 97318457409704) (lf 14027440332) (lf 141304224653501) (lf 97318457409704)))) (node (node (node (lf 1679517) (lf 33538930286613) (lf 522464291522641940) (lf 140754602934462)) (node (lf 119307817394327) (lf 136901614182553) (lf 8523603999) (lf 105565196386356)) (node (lf 88521290514584) (lf 106115691405487) (lf 59930564976683) (lf 88521290514584)) (node (lf 102815948431523) (lf 5436399685) (lf 8389566549) (lf 102815948431523))) (node (node (lf 10403094675) (lf 4353710855362368127014) (lf 64877494845462) (lf 3244301)) (node (lf 102815008792731) (lf 855787295844221098) (lf 843875) (lf 136351656640566)) (node (lf 2751766563) (lf 9371810785588751548590) (lf 8389501035) (lf 2751766563)) (node (lf 15906218155) (lf 13758980293) (lf 66528373276776) (lf 15906218155))) (node (node (lf 117108257235091) (lf 31339772813337) (lf 122610245001371) (lf 3178801)) (node (lf 12684861595) (lf 106115557187757) (lf 1892455) (lf 1572928)) (node (lf 56628540203047) (lf 9445602264933595480224) (lf 13503516619794991923246) (lf 56628540203047)) (node (lf 16040452267) (lf 14027448519) (lf 8523833451) (lf 16040452267))) (node (node (lf 3691175955) (lf 136901614297269) (lf 121510733455565) (lf 136349643374616)) (node (lf 12819112095) (lf 9298023808194401697964) (lf 1908841) (lf 139652607492186)) (node (lf 97318121824421) (lf 630853) (lf 974931) (lf 97318121824421)) (node (lf 1466419) (lf 696403) (lf 140754468831420) (lf 1466419))))) (node (node (node (node (lf 1335443) (lf 12282405043) (lf 14698586323) (lf 572024230805094462)) (node (lf 100615985488019) (lf 136901614297257) (lf 139103053717709) (lf 105564391079976)) (node (lf 12819095703) (lf 35738356244535) (lf 991337) (lf 139653412798566)) (node (lf 128104447385737) (lf 14228693186) (lf 679987) (lf 128104447385737))) (node (node (lf 1433759) (lf 101716973740181) (lf 121510599237781) (lf 141304224751809)) (node (lf 119309428007061) (lf 4501275802401721630746) (lf 8523604047) (lf 1474612)) (node (lf 11476967587) (lf 140200686117047) (lf 130307900137643) (lf 11476967587)) (node (lf 129205167055019) (lf 129206509478091) (lf 8523817079) (lf 129205167055019))) (node (node (lf 14161207443) (lf 105015777091751) (lf 4501428942933745877018) (lf 3244303)) (node (lf 102815008776339) (lf 1548349) (lf 15504007363) (lf 119859250413626)) (node (lf 99517145063587) (lf 1581121) (lf 139104127639725) (lf 99517145063587)) (node (lf 15906218149) (lf 15906513101) (lf 141303956054201) (lf 15906218149))) (node (node (lf 117108525703317) (lf 35737953542185) (lf 990912328639266970) (lf 3252619)) (node (lf 12684861589) (lf 139100906021045) (lf 128108608643271) (lf 126458065109076)) (node (lf 127005875314855) (lf 13624713411) (lf 140203773485231) (lf 127005875314855)) (node (lf 1450033) (lf 16040714443) (lf 8255135803) (lf 1450033)))) (node (node (node (lf 1122313) (lf 12550856883) (lf 14698569875) (lf 4686022498755334094910)) (node (lf 100066162565266) (lf 136902151184565) (lf 1135028616360984732) (lf 128654135607336)) (node (lf 1318945) (lf 34638576148527) (lf 136904835915945) (lf 139653681234026)) (node (lf 8560118005452542083208) (lf 581699) (lf 1728691) (lf 8560118005452542083208))) (node (node (lf 1204243) (lf 103915996881045) (lf 990910679573217428) (lf 141304157634752)) (node (lf 7969822190145161576596) (lf 103916399648939) (lf 122610177917086) (lf 102266795671606)) (node (lf 12013854883) (lf 105015911309471) (lf 129207851638955) (lf 12013854883)) (node (lf 1053944579064430763) (lf 120410416439491) (lf 8523800679) (lf 1053944579064430763))) (node (node (lf 1220629) (lf 855785096552530070) (lf 122610379350219) (lf 3227925)) (node (lf 837756402579759250) (lf 68723570860085) (lf 1053968771877191842) (lf 136351925076026)) (node (lf 98967322140834) (lf 141300197744817) (lf 138554371571884) (lf 98967322140834)) (node (lf 7449600047) (lf 8707854109071898132676) (lf 140754200232120) (lf 7449600047))) (node (node (lf 954848893111279762) (lf 66524279119913) (lf 6241869901) (lf 100065759117336)) (node (lf 2214846487) (lf 106115557138589) (lf 128108608413863) (lf 138552693194836)) (node (lf 127005875364007) (lf 14161600707) (lf 1144045712696787118) (lf 127005875364007)) (node (lf 106114751783085) (lf 8781650092566125297862) (lf 563017031415988284) (lf 106114751783085)))) (node (node (node (lf 1376393) (lf 12550824083) (lf 522468140014780484) (lf 140203773386943)) (node (lf 252219172996677640) (lf 106115288604825) (lf 778319) (lf 139649252048936)) (node (lf 106113677910173) (lf 69823216705567) (lf 16644907176) (lf 138555109113976)) (node (lf 10994736874783114616866) (lf 13826056386) (lf 8121131093) (lf 10994736874783114616866))) (node (node (lf 1812127763) (lf 846776247694688404) (lf 64877494943814) (lf 3227907)) (node (lf 1269787) (lf 105015911276699) (lf 6308986912) (lf 126456051843126)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 1062978719843958954) (lf 8338730055520019054755)) (node (lf 11879686315) (lf 981897982156300482) (lf 7986798647) (lf 11879686315))) (node (node (lf 46732801187861) (lf 1515577) (lf 121510733373595) (lf 3211553)) (node (lf 2214830107) (lf 68723839311925) (lf 522474737956847652) (lf 119859653066816)) (node (lf 30239321546787) (lf 7121298999747529801888) (lf 69826438324271) (lf 30239321546787)) (node (lf 16040468655) (lf 7449747535) (lf 8389615723) (lf 16040468655))) (node (node (lf 1677910035) (lf 106115288719541) (lf 8389369941) (lf 119856968712216)) (node (lf 4228112407) (lf 139100905971885) (lf 1044962122311188646) (lf 1785946)) (node (lf 3837174995301750325284) (lf 1613893) (lf 958547) (lf 3837174995301750325284)) (node (lf 105564995961004) (lf 1712334) (lf 141304224522429) (lf 105564995961004)))) (node (node (node (lf 1679533) (lf 4279914871868140961828) (lf 522468140014665748) (lf 140203706269886)) (node (lf 119307280507017) (lf 7084382990303170461848) (lf 8523604059) (lf 116560312827956)) (node (lf 105563922088092) (lf 106115691405471) (lf 131407546245323) (lf 105563922088092)) (node (lf 129204227498147) (lf 57179302821896) (lf 8389566517) (lf 129204227498147))) (node (node (lf 12013707411) (lf 4353710855362368126998) (lf 136903762026649) (lf 3260685)) (node (lf 120407194837147) (lf 855787295844221082) (lf 876643) (lf 138550679928886)) (node (lf 29140078370853) (lf 9371810785588751548574) (lf 7315742765) (lf 29140078370853)) (node (lf 11879686309) (lf 14832738507) (lf 545000433883349048) (lf 11879686309))) (node (node (lf 99516339626131) (lf 66524279136309) (lf 120410684874907) (lf 3309887)) (node (lf 14832345243) (lf 106115557187741) (lf 4353927054535982596166) (lf 136352327729216)) (node (lf 100616656707747) (lf 9445602264933327044768) (lf 140203773485287) (lf 100616656707747)) (node (lf 12819226791) (lf 14966989007) (lf 8523833435) (lf 12819226791))) (node (node (lf 3691241495) (lf 106115288719529) (lf 139103053766869) (lf 138548666662936)) (node (lf 14966595743) (lf 9298023808194401697948) (lf 8121032807) (lf 128658296356966)) (node (lf 128104447402149) (lf 696389) (lf 1007699) (lf 128104447402149)) (node (lf 3691421747) (lf 6107603027) (lf 140754468700348) (lf 3691421747))))) (node (node (node (node (lf 1597587) (lf 12550840499) (lf 14295916739) (lf 572024230804963390)) (node (lf 86871620378770) (lf 136901614297241) (lf 139103053717661) (lf 116559507521576)) (node (lf 14966579351) (lf 69823350956091) (lf 8121032745) (lf 1917034)) (node (lf 128104984289417) (lf 116561924366530) (lf 4501537042519412064306) (lf 128104984289417))) (node (node (lf 1695903) (lf 103915996995733) (lf 119311307415701) (lf 141304291885304)) (node (lf 119307817394313) (lf 105016045559987) (lf 140202699612367) (lf 136351522422836)) (node (lf 12013838499) (lf 140200686117039) (lf 131407411962059) (lf 12013838499)) (node (lf 129205167022243) (lf 120410282221763) (lf 8121147495) (lf 129205167022243))) (node (node (lf 12013756563) (lf 105015642841255) (lf 4501428942933745811482) (lf 3260687)) (node (lf 120407194820755) (lf 35738222026805) (lf 15504007331) (lf 126456320278586)) (node (lf 99517413499043) (lf 292768064666533920) (lf 138554371817676) (lf 99517413499043)) (node (lf 15906349229) (lf 14832738501) (lf 136904835801273) (lf 15906349229))) (node (node (lf 117110136316053) (lf 35737953542169) (lf 999919527894007962) (lf 3187075)) (node (lf 14832345237) (lf 139100906021037) (lf 128108608643239) (lf 128657088397396)) (node (lf 100617059360931) (lf 14161584323) (lf 140203773452495) (lf 100617059360931)) (node (lf 35737416605737) (lf 14966972615) (lf 2072701) (lf 35737416605737)))) (node (node (node (lf 2751668233) (lf 12282388643) (lf 981901281160872082) (lf 141304358887647)) (node (lf 1253401) (lf 101716973658265) (lf 1826911) (lf 1376296)) (node (lf 2214830105) (lf 34638576148511) (lf 16644907238) (lf 2031736)) (node (lf 8560118009301034123400) (lf 647239) (lf 15168323762) (lf 8560118009301034123400))) (node (node (lf 1543675923) (lf 846777897163571364) (lf 972894631594852500) (lf 3162371)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 139652943790238) (lf 105565330604086)) (node (lf 15235080355) (lf 140200551866551) (lf 1071986469458690250) (lf 15235080355)) (node (lf 1053944578930204834) (lf 129206509461699) (lf 1040503) (lf 1053944578930204834))) (node (node (lf 29138736029715) (lf 828762948696850582) (lf 122610379350171) (lf 3277079)) (node (lf 981871590655615122) (lf 68723570860077) (lf 522476937383002180) (lf 138550948364346)) (node (lf 98967590576290) (lf 141300197744801) (lf 1957999) (lf 98967590576290)) (node (lf 11879702699) (lf 1695823) (lf 136904768684216) (lf 11879702699))) (node (node (lf 954862087519248530) (lf 66524279119897) (lf 8389369947) (lf 102264782405656)) (node (lf 4228128799) (lf 139101174472885) (lf 127008828350631) (lf 139652204838996)) (node (lf 819750800968704162) (lf 14161633475) (lf 1144045712428351662) (lf 819750800968704162)) (node (lf 106114751783081) (lf 663631) (lf 563013732344234044) (lf 106114751783081)))) (node (node (node (lf 147339658756124) (lf 6863008549520194945170) (lf 414377900465750036) (lf 140754603065566)) (node (lf 101715094462613) (lf 136902151184553) (lf 1040479) (lf 100067638165556)) (node (lf 106113677910169) (lf 96111964126363120197550110) (lf 1925227) (lf 139654620758136)) (node (lf 102816082665643) (lf 15436669122) (lf 8121131061) (lf 102816082665643))) (node (node (lf 5570224147) (lf 846777897163456660) (lf 64877494943766) (lf 3178765)) (node (lf 10404224882845128286226) (lf 105015911211163) (lf 6308888608) (lf 128655075131446)) (node (lf 1351717) (lf 140200551833759) (lf 1071985919098699946) (lf 1351717)) (node (lf 11611234469) (lf 1053955576194228418) (lf 974903) (lf 11611234469))) (node (node (lf 10182981046451145187346) (lf 35737953558581) (lf 122610245066955) (lf 3277089)) (node (lf 10805813403) (lf 68723570810909) (lf 522476936980103204) (lf 126456722931776)) (node (lf 56628540153895) (lf 9445602264933595545776) (lf 69826438291535) (lf 56628540153895)) (node (lf 11745452199) (lf 7449731143) (lf 8389615707) (lf 11745452199))) (node (node (lf 2080579607) (lf 101717107974313) (lf 8389369933) (lf 128653061865496)) (node (lf 10805829787) (lf 139100905971869) (lf 1071984270166769830) (lf 136354072559706)) (node (lf 3837174991453258285064) (lf 565315) (lf 1007735) (lf 3837174991453258285064)) (node (lf 105564995961000) (lf 1712332) (lf 139104127525053) (lf 105564995961000)))) (node (node (node (lf 13691617436) (lf 4279914871868140961812) (lf 121510330785941) (lf 141304359002361)) (node (lf 119309428007063) (lf 1531963) (lf 6376087583) (lf 119858847760436)) (node (lf 105563922071704) (lf 140200686117051) (lf 131407546245291) (lf 105563922071704)) (node (lf 129205167038635) (lf 57179973926920) (lf 958549) (lf 129205167038635))) (node (node (lf 14161191059) (lf 4353683833214512447510) (lf 14564360344) (lf 3293453)) (node (lf 102814874558611) (lf 855787295844155546) (lf 811043) (lf 139650191573046)) (node (lf 3557105701) (lf 9371810785588751483038) (lf 8389501005) (lf 3557105701)) (node (lf 12685025453) (lf 15906480331) (lf 66528373276728) (lf 12685025453))) (node (node (lf 117108525670547) (lf 35737953558569) (lf 999920078253867210) (lf 3318163)) (node (lf 10805813397) (lf 139101174472891) (lf 4353927054535982596134) (lf 138551351017536)) (node (lf 127004935774371) (lf 9445602263833815416992) (lf 131407411994831) (lf 127004935774371)) (node (lf 16040452263) (lf 16040730831) (lf 8523833403) (lf 16040452263))) (node (node (lf 10256632915856673923090) (lf 106115288719513) (lf 121510733455517) (lf 139648178307096)) (node (lf 10671579287) (lf 9298023808194401632412) (lf 860263) (lf 1884262)) (node (lf 128105521160359) (lf 5704884293) (lf 1007667) (lf 128105521160359)) (node (lf 3959857203) (lf 745555) (lf 139104060407996) (lf 3959857203))))) (node (node (node (node (lf 1597603) (lf 12148170915) (lf 14295916691) (lf 572024230268092478)) (node (lf 100065759912082) (lf 106115288703145) (lf 995415378645057692) (lf 119858042454056)) (node (lf 14966841503) (lf 69823350956087) (lf 860201) (lf 136355146301546)) (node (lf 6789194545579406164104) (lf 14228750533) (lf 1859795) (lf 6789194545579406164104))) (node (node (lf 1695919) (lf 99517816152213) (lf 121510330671253) (lf 141304291885248)) (node (lf 6789122479188201341064) (lf 105016045559979) (lf 140202699612319) (lf 138550545711156)) (node (lf 15235063971) (lf 140200686117023) (lf 131407411962027) (lf 15235063971)) (node (lf 837765199746654370) (lf 129206375243971) (lf 991351) (lf 837765199746654370))) (node (node (lf 14161240211) (lf 105015642742935) (lf 4501428942383386017818) (lf 3293455)) (node (lf 120409073901723) (lf 68723839311931) (lf 15772442819) (lf 128655343566906)) (node (lf 99517413531813) (lf 292766964886405152) (lf 138554371817644) (lf 99517413531813)) (node (lf 8707709976289488486564) (lf 15906480325) (lf 140754200363224) (lf 8707709976289488486564))) (node (node (lf 117110136348821) (lf 66524816023605) (lf 1810525) (lf 3219847)) (node (lf 14832607389) (lf 139100906021021) (lf 131407277777095) (lf 1736788)) (node (lf 127005338427555) (lf 15235326147) (lf 140203773452463) (lf 127005338427555)) (node (lf 1369129474381430828) (lf 16040714439) (lf 563017031416119388) (lf 1369129474381430828)))) (node (node (node (lf 11275534473) (lf 12282388627) (lf 1744981) (lf 141304358887615)) (node (lf 18143619768341) (lf 136901614280873) (lf 778331) (lf 136350717116456)) (node (lf 4362346521) (lf 69823216705591) (lf 15638249640) (lf 2064508)) (node (lf 8560118009301034107016) (lf 843847) (lf 8389599349) (lf 8560118009301034107016))) (node (node (lf 1812111379) (lf 846777897163571348) (lf 990909030104334484) (lf 3195139)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 139652943691934) (lf 116560447045686)) (node (lf 12013887651) (lf 140200551866543) (lf 1071986469458690218) (lf 12013887651)) (node (lf 1053944579064422562) (lf 129207314800843) (lf 8523800631) (lf 1053944579064422562))) (node (node (lf 46732801122323) (lf 855785096552431766) (lf 121510733439179) (lf 3293463)) (node (lf 981886983952629915) (lf 68723570860061) (lf 522476937383002148) (lf 139650460008506)) (node (lf 98967590600869) (lf 141300197728441) (lf 69826438324327) (lf 98967590600869)) (node (lf 11879702695) (lf 5436465223) (lf 1153058409375531192) (lf 11879702695))) (node (node (lf 954862087519273109) (lf 35737953443865) (lf 6241869853) (lf 105563317338136)) (node (lf 6375612447) (lf 139101174472877) (lf 1071984270166999238) (lf 126458467762266)) (node (lf 1035923583082487970) (lf 15235375299) (lf 974965) (lf 1035923583082487970)) (node (lf 106114751766697) (lf 663629) (lf 141304224653533) (lf 106114751766697)))) (node (node (node (lf 1417373) (lf 1482805) (lf 522468140014780436) (lf 140754603065534)) (node (lf 119307280507029) (lf 136902151184537) (lf 778271) (lf 102266661453876)) (node (lf 106113677893785) (lf 106115691405495) (lf 59930565173291) (lf 139654889193596)) (node (lf 129204361732267) (lf 15436726471) (lf 1024117) (lf 129204361732267))) (node (node (lf 10134659219) (lf 34638441930775) (lf 64876689539094) (lf 3195149)) (node (lf 10404368998033204142098) (lf 102816351084699) (lf 1859683) (lf 1490998)) (node (lf 29139809902627) (lf 7084410014100092207262) (lf 1941613) (lf 29139809902627)) (node (lf 12684992683) (lf 14027432139) (lf 2039929) (lf 12684992683))) (node (node (lf 99516071190675) (lf 31339772813353) (lf 122610245066907) (lf 3309867)) (node (lf 10537361557) (lf 106115557187765) (lf 522476937382756388) (lf 128655746220096)) (node (lf 56628540137507) (lf 9445602264933595545760) (lf 69826438291503) (lf 56628540137507)) (node (lf 12819226795) (lf 14027448523) (lf 8389615675) (lf 12819226795))) (node (node (lf 3691192343) (lf 101717107974297) (lf 8389369885) (lf 1245208)) (node (lf 10805829783) (lf 7084401006900703232156) (lf 1071983720075411622) (lf 138553095848026)) (node (lf 3837174995301750308872) (lf 5704818755) (lf 974947) (lf 3837174995301750308872)) (node (lf 105564995944616) (lf 1728595) (lf 140754468831452) (lf 105564995944616)))) (node (node (node (lf 385055) (lf 4279896855820162596884) (lf 117112149942421) (lf 141304359002305)) (node (lf 119307817394325) (lf 4501284810151336230954) (lf 69825364451407) (lf 126455917625396)) (node (lf 6644080675) (lf 106115691372719) (lf 130307900334283) (lf 6644080675)) (node (lf 102816082649251) (lf 1663051) (lf 958517) (lf 102816082649251))) (node (node (lf 10403111059) (lf 4353710855362368028694) (lf 16644776088) (lf 3162383)) (node (lf 120407060603027) (lf 846779546229620890) (lf 7181492323) (lf 105565599039546)) (node (lf 3557138469) (lf 9371810785588483047582) (lf 8389500973) (lf 3557138469)) (node (lf 15906250925) (lf 14027432133) (lf 141303956185305) (lf 15906250925))) (node (node (lf 117110136283283) (lf 35737953558553) (lf 999920078253867162) (lf 3285391)) (node (lf 12684894365) (lf 103916399665325) (lf 4353900032388126785574) (lf 139650862661696)) (node (lf 100617059377319) (lf 3615931174303144902723) (lf 131407411994799) (lf 100617059377319)) (node (lf 16040583343) (lf 13893198023) (lf 8255266907) (lf 16040583343))) (node (node (lf 100615582834835) (lf 136902151184567) (lf 139103053766861) (lf 98967321215016)) (node (lf 12819095707) (lf 9298023808193998979228) (lf 7047274537) (lf 136354877866086)) (node (lf 128104984289445) (lf 117111747289283) (lf 811091) (lf 128104984289445)) (node (lf 3557187619) (lf 680003) (lf 2089087) (lf 3557187619))))))
set_option maxRecDepth 524288 in
private def p1890658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f2476c5d508da179a475c0770ce123a616185e891cf06d415c48e5834a0ae2471c2050571238607a80d50231212e1fe86e08a8f0b0415c80d90c8115162a2801b0a8d011e023884a91bf058c12447338e66180c46ec3050d59236e2da85ad0d7923662d6870291af05a412848d58032005c2a448d3880611ec2fd87ed067711740e280d90eb2007219cc33b00460ce240bc4c5102d234603b8436905b082c2c682b9057e0cac41648cf83b206a2466c485090600721a7c34f06920922465c01900360bda464c1070679231e118822d01c601aa462c3210102092a461c6c7058e1b5a3f8c4b90fe123061818238917f0cbc30b48bd8d821b0c45dc3fb105522e60fe81fb0d5522de003887a916b0ff42c248b388be11841b683b4916312e425d86fa8e53036423146658b6a1ca2267c13d099d18fe332863e915f0d8c1da48ad871e123c45148ab8c36185418e862a9153169c3b048a7804201f4322865f0c9922960fe821a914716c421948a188a2163244fc1fb0e8d22362e9888c913b1744407489b8ba2179a44cc2b70b19225e1fc886e912b082c2c64893821e0d12448c5dd0e65223e31085ca911b14e42f3488b85361732444c5d110a5221e02f822e910b176430148838a560b02440c045019521fe2ad861485270a4c1a9487d8b4e16e243dc2150b1921e624887d690ef08142c648758bb61802439c4910c0121c6182860290df1674415440d8006001c206423b8976133a0acc23b02b208e2321c643004121b61fe843490d7153c3004869861e1812433c61f0fb521962da843490c70ff4247843490270014064881290c30b4c2cd85ec90bf162c1d8873b056e119242ec3fd0e85216e2ea85ea8ff7175c3fd4859880616323c9c5d70f25215e2b6852c90ab081415d485385a6166c2f5485183fa0b1410d484f83f6086a426c05f0465212e419858c8edb167c09e876c9093149c16048478a6e1332422c051043d10561bd8414908707ec2c248418b3a20fe09e821a907b0dec268483b827a134241cc4b90b0920de260852c906b029c21e47f58b621fd2419c003000a132a418c10f096520be2d883f90fe91d0e2da8742905b011c06647f98b421fe2415c37b082520a629c84ce904f0fe420948258816032a411c2830499208623985e6903f0a3c2e4481d8b2e179a40dc3f9082d20660b484f6902f05a4279481587f611a420b4813876a1192408c3050f41136e2a784da901f1254300439b8b2e0e6a406c3f908e6105a20cc37b0831024608780908b4b09e4101822c89f716442d284fb0b71202e2a784dc9013094c2de48078a0a16e21cdc5d3100d0de61bc84cc86eb0dd41c5839a900f14e42f447298bc21ca2402c61d0bed18de31b8020900707ec11d4801858a0d123ffc469082518d631a80148ffb0b0c2f547fb859617aa3fcc3f90fef014420b47f5871e10ca3f9c2d30bd51fc61bd84cc8fdf14e426642fb86c60ee41c242f985f6005c17c47ed8806117a3f5c5d10bd51fa60b1818c8f0f0bc43c347e784f609223f2c3c507091f8e34685010fb21bf23f0c2f10bf51f7e2fb85f905de1cfa049c269001a024a3eec5070d191a2627e85070d111cfe240873e8fb70c8c30c47d98aca00a23ebc5db0c091f562ee86048b5316a42dd47d3891e12ca3e8c30f0f411f3e28285ba8f9b0a442e447cb860e08e23e2c5af0f891f2618387a08f8f0a442e547c5860e18123e1c3050c091e8e1c784da84db09b43d143d38b4616f21e8c3d107a51f0610282d704591efe16582a08f7b0c043d047718b361dc23ddc5890a5d15562d585548f7309e42e647b785c617f23dac0c905811ece17685fa8aab155430047b183b60cf23d7c4b909b5135e25c84de89a313442b884d68f330c5c3cc47ad82c613c23d5c20b065a0aea3d4c5650c291e9e0ed80288f4b09e42e5457382a21dd21e9c3d30c01106e1008238882b10542b9841a8f4716542de47a1892a16b4302479f8762118a3cec2ed04e60d5a3cdc2e305751e66105824a8f2f169c2de4795840609e41254793858e17aa3c8c3af08c91e3e28582950b911e3614585c88f170c7439a4789892218123c3c2ef00391e1631185ca8f070a3c2e647818c461dfe13f85c88efb168410f477b8c3e17da3bcc27f0b951dde1c484328eeb080c13c824c8ee70bb42fc477183fa0b2c10d476f8b3a0dec269476d8972133a3b5c0e709120eec1e485328eb30eec3ac476987ce1d723b3c5670ecb0f9c0144763834a14d23b0c5930b711d7e0ae850b09e51d760ef80288e63166c398475b877a118a3acc3bd0bed1d5e2c582ad08bd1d560ca82bc8ea713142c6415980f601e40abc15702b218be3178000808301042c64751880e16323a7c04b043d1d3607382ba8e970aec083845e8e93032422f474780ee08ea3a2c15504711d0e03b84348e8313042c6473f88fe007239ec2e70e6d19062978535038a0ef400e46378c8218c600a86310c6d1cee26383b10a6518b600080150c5a199431a47398c3a185239bc5430a82007239ac20505ae0aea392c5890e491cce2d7830f0c051cc616985e88e5f16c426d472d87560dc2317c0210c5e199c320472b8c820082394c2010b091c9e1b383630a591c960b184f28e47050c118472180ca10b238fc2670d59096e12d82610d311c76386871b89f61bf238cc5910b71) (q (ReplayFast.packedGroup 6 0x1a0c373433b8bf617dc19d845e8067229c23f848100651a3e39b85f88d070a7431b467987c222ba31bc47b0bf617dc0e2840311a618dc071801d0eb2118c330c039127918de0e2840308f610bc1e38381003a0d8c39445a3841e1632258c39909610fbe1f784b08ab3181443483050d761dfc36e43cf81ce121a079c3f90865034e1f38392802b12a414e801501e6034c35382718e2625ac34840d381a619fc40386a481a7202413883cf01a5141618983110c6d0f462c4824a879f07f445a427189760f3c347868b016a09c42de43cf92ce0f3c4b586da879f12ec4b580b50e0d03ce49c80f30de50df62e5827f050a19ba079c80901e60c041e8830106fa1e84354437d87fa07f42c2837d079e1a4a1bec4bb0f7a0df2221c43b08230a142e540f38d4603cc34643cf89761a2c05a88110d0503ce40480f307a207f41fe83cf0b090f463d08716879f12ec3d0837c86ef10ec2d140f383fa0ff4404858501e61c3a13ec70b016a1b7a079c4bb09720ff44048433086a03cc13e84b1079e0ddc1bec70b016a259c36f43778622180401086610ab109f61fe8435086612ec404846704fa0ddc38586bd114e0c0c36f4377853a25a405a894484fb119c1c484b9096e259c13e88b1016a1b5213ec0710db2235c13f824b0b16083c2fd800906fa1e1a0a9c4bb0b0902d64538485090600ce39b87870bf100560198301016a005436086c308d222f200ac01502a61a1434d896b0dd1054e0a9867f0a0a1a920a9c3d301a71a1c4b586f4802b1b9c18083f907a61a1c34e86f7027a07f439c815312ce034c369841306460ddc00a86b082a712e425d86ef0ab61bc2075c3f91055005612b823902a60052069c4670bee17ec29b82c309aa104411040b5816a24e436789650c0902d649c8809016a181437640b5927220241e986050df100ce13e861912720f4436786c10b5a1b0c1fd896508d210cc21a84b10966181430083cf01d6072c31c8651088603ac01980d301690f461e8890d0cf216b4376490d8b5a1be233cc57908d220aa268c2850b910f46404893909a21aa434e869b07f611a421a84b30c0a21a40758311060a1a541e886790d3120262ee85e30df1134649c88090dda1a14375896709a21b42453c5f70bf60bc439b44d18dc20ff4219843510d20e2403884d10d5d211618888a690130f4c379467984fe023432ac43d0b95168e14b85ca89a309fc12585890b160834107800906fa1e1c2fd890d06ad0df63ac8371078e0f142fb405389a2119c29b85f6802b07f410f88a500a6013c16182c9000217ec00a846706f90f4e23488ba86fb0df4209427d8c3224e44ab896507a61ba434786f50d4a1b2c4b386db03fa04f44a7865504a609f4422867887a7255c2d1893910120f4a4abc71512ae22a437643d392ca0f4c374868f0dea1b2c35289670db619562d6896708d204f43028313062225bc13483d187f611a425884b307a218e432a811101a6110a4b7c4b302160d5c4b6c2c311490f4e1e9868d0b4609ac34d85058a0a1d82138c96d04e2099c33f496d8d0609ac34c496b84d616f24b4c96511b9259e162866292cb17742ed86c292c7177446e4939892a123c37c48dd91ba24e24b0c1970a61257e23686f48a8f06942a3495d80ee10e24adc5390d69256623686f892af1414349495581f604624a9c1d903ba04ca4a8c16709ed253e35c86cb10d21c524a6c02707c2252e29a865d034d25262eb85d30d8d251e0828088928b1b1c43486b487b70f6c1f9480b897e16ac4054943860a0c3c35648dd8c0a21a446e493b9276250629c870a927f21a435b493d8202032a49dc9370e151fbe45887ee92731afc3e286aa926f12ec26649358a721c12434c5af10d124ce1f4856d1263008c25744ad8992081c2c644a9895a0094254492f8bae1744367492d880a131c2c6492b820a0212494c4c309dd249e103858d024e08b2492c22f046a081c0a44923898e13240044921923e1224214491f885a0394214475184121d4241fc479107d24761b1837f12311fc600182090fe1246e00c80ca923314b432e854a8ee304f43b8483f889611f432e801c8fe3017c3a2c231045e07040a4466788060ec41d4844b070210a2331c1fd04c620fa32fc3b106e1197629681b90a69193e2d9825c868f043c137834684bb0804181825d0e89192e2ce87f08c93073448c40218cba0082323c65d0c9d18e632f86388c67197c31940018cc60002322c6630c9518ee33386488043191c01046398c8a008200ac639002918ce31d8014800318cc000476389921d8a0acc5b302b11fc627e87f0901b16644064047808a011a409c40b102523f62cd88fc91a316d4468489d8b5a22723e8c5dd0fa1235e10688d6918b09f446247fb8b361fea3cdc2050f351db627f876c8ebf13143af48f58c4623d23e0c28b0f8122be1dc88ae923306cc0f949178416237a1a2c10f04ca0d1248ac0e70916244e00d82fe92230ebc260855d0a59243e1d783ea921b0384243490b8a46118a484c0d506ad241e2c484f0920b036c15d490382020aea480c19d057118fe31f802091ff06e40d448fd88ee0b542f544998932181231ec0150cba18f247dc49b07fa10ca477c1fb0b6a01dc47748f987ee10ca47bc5d10bd11eee3dd82b891eb0b742fc48f38072035c03648f1825604a415c48ef84b2) (ReplayFast.packedGroup 6 0x21ca0dec1bd03e5265606c80ca93270bb407085fa9323038408c498f81b603324c6c4c10ab613da4c5c22f04660a3c0a4498984f60c5c48b4987864609ec127458180a21602428c4c10abe21421a3c55b0c2d07960f28346930b03f404245818a0e16024c1c07104a12606233885292cf167c4b3477d87fa26022c0c13d0efa16043b74981893610d24bfc6210b9125f6239882692f7188c2e445178a16145a4bcc45d12ef0fa429640ef8ac2129430d40ed81da03bc302497583a207ca4b9c2cb0bd1099e13385ba92e3076c0b7496f8bae17a2238c3fb08e2105a4b6c5db09221f124b5c61d05fd25a60d182c092cb077c19f495f83460cbc16044a383520afa1c6c4a3071a10ca400c255060620024abc0f70115253e28585cc92971754429494580a21df2486c15511dd23f624a872891a7166c2f448d182da13da45ec5510c7d229623d8893880610ba03dc07b0869126618e861886271774189849890e307b40f04851834614ba3e7c5dd10e116562ca87ce908b041c08082bc9013119c2f5477d827a1df2403c1550b6613723fbc2990b950876169821c8fc30ff43fa47d5872613da3e8c31d0c4218623e1c4fd09721cbe1c7872e8e57166423987928e530fe43a1469d8b16046c07a823b08bd1a1e1f084628d0716d43a3423b81f6046a09fc13f0475198e148866180ca08ba26fc5b109bd195e1c788d08a030bcc17a801c89bf0e3c28084de8ca718dc23d85fb0bee0b9417383c70039194606084628927124c4ae421b85a6086a31ec0770cf918ee15d81b7058118ce42a82bf03ae23fa23bc4b70b0e11dc26646318b02086a316c2790eea092401b832b010912f619682b883ff12f40ff85848b7b0cd404245a384f209222acc4c30a331314004438b87fe0e2c21b451782c60a0c0c5449f8b12252a23bc373085111d624f860087df071417b43ed86c20e021eac5dd0f861b62167c477059e17aa1cec36306fb0ee41c0422184421a8a1afc0b7085d088600a871083c70e2c1104031880611ec21540158d1a078c00a87fb08e61b9a00ac1e30bca005401886268623100c49c422187fe10ca018c49503c600c401686f2806300c40f183110bba21a42ac86770876173427c8403059607f4009813d0442012c056842d00e20dcc21a857f09a50c460f1830f84d21dc2162c3050fa90a7e041824a84e3204436c41e383c600c400a830504e21b6213ec101095d09c6311870e826f04dc22e426d896e1372131c40b0b45086610681c9899216320c9c101009104ee05b8462826f040423140f182d613da05bc0d7007201a2026c0d7085d00c6346896b0e1900be1f6838d0739005600a86a2803f0b1c4494015803e0054026803104d2095c00f8015005e02dc01686b1088619ca05bc03104d6005400f895f0ff500c600f8015006201360168686806300541658682805f0864370802d88da1fea00fc263005a1a4c376801f04ae09ac13486bd0e2a110c33e401f84c600b437684030d26110400a80f10dda16f438a82cb03fa0874025829d125e23f43fd85e908ce11d4215843b0cfa013405b83ff04fa18f432b88a5026e07f4150829f005e007c018858481e3098c01680150dda1a4c20185bd0e2a1104165829d125e1fec47e85e908ea119c0fe88a504fa087409b863d0096195c215842f08760dcc33e804d016e0ffc1c5813b054603c4017413b8392064c018851906bd00b600a829d125e013c016868c822311d41f7407d87aa00d621c8433006a01f2016c01504c61dc414e892f092a0c14188831303fa0b2c3fd88fd08ea09a4088863b0c6200b409d82208223194c395811107da12d2018c517032500b602a8031005a10d205bc8a504fa04dc316402f83fa09f410e8633005e194405b4263802a086623987fa802b0054351409388f617dc2fd84030cc20cea027c4950c09005613880150d221c5c027867b01261b7418286c2812709b4389805104d207f410e80510bba0b0c3d08301061e1aec13f83570216024a029c129034d013e348805304ae086404685dd03fa12541fc813d0442013c2198435071a1e8418988448433014c10c83f90831014e2ee805310221b72029c691027a229434885bd00a61c4a0f1c5dd0f4105ce038843480a70b0c2ee84950c0a0a5c1a1808d06020c3c1aa83570d76078c1be877f013213e4127815102e50056138801500a617742f0870b0d2600cc36f826300661b7c16281fd1081014e02986930d3a098c33186de8deb1b7c361c2c506891a9636f83030d791a7634986630dbe04f442846638d260b243ef85370e6e04f43ee823b0e15014e346866300a61a92331c0530b7a1c32029c68d0cc6094c2e483f909f204f41bd80531055198e346813d0d3a1254331896d0bf5198e3318605060221a423385f507f21fdc2ac8357021612ca34ec68d027a229416286d88cc725b42fc4559852e09fc33542c989021f8213ec2c902762292138c01504e217742f086930e2e1bb423d85fb04fa0b0c3314271802a1564138869d0dd225ac342469d8d1a1a74352c26b0e191a76346847b0bf60b0c341c13d1149198617887870eb20f1c2318661085d156600a86830e2e1254375869112ce156412b82690d7619ec21d837c8ab31a4437589670dba1f4435d83770cf609fc006855909f21e84180813d12da0d540f181768d07))) (q (ReplayFast.packedGroup 6 0x2c1e2528211160a100c22e858d07422742582c00707052c0e2da85b10d652c06003850d0706131442c4aff8e62179c23986d095fb169c2da86b895f7100c1c14af985ce007257bc205016d29864e08a6095eb040c07e82c095e703f401f808a95e3166c11049df8812277a577c4030d0e22bc2314a578286295a576c55b0c352bae2c4823095d3144c27a45798af215bc4154ae78202082c1608903036e06a2572c33315c70cd40144ae1885a247c0344097885e025c2144adf826223fa56ec3350102093a56dc31705751d761f481070eb92b66101827511bd2b5e101827505d52b56072806a83e706340c581bb03e52b4e261800895a3231c0358017029107c60dd81f0959f0f641c94acd82d60ccc1244acb8aca159c0144ac9814e035408d4ac7865a186a13ec46304fa1172562c3f90b5a16120e6c3c90c4607341ac835501c20a5c00e81b911c20af20e6c3c9037e00744ce81cd03e12b0e14a835506ae07bc070801c917b154c45e42eb82c60932174c2eb05d2007255fcabf08bd2b0620187ed157f117406083a900391f3628787cc92030b9448047e782c60c8c4c387e70102162439287670f592af60db81aa95770ccc5324ab98c4602d255bc5970bd12ad60a1822c834306840144ab3837217e23c4c3010f112ac62c5814505e608ca557c5670c2d2ab615f80ff01990b6e16d82d900392aae1738aa985ca00724d4c5870ec614bc39e81c51351034e27880d309e52a9e18b8248954b033400e80ff05ca2a8e0cc82b89543094c2dd4a9f8c2e18640ec8a9d87d200a254dc2bf0572263e07f898e953311f423c801c952f019406f80e10cc2162c2154829897620a254ac1c102992a4e28085f91523070c1194a8f894a2a3625380289517185c4a282509513161c1e383c9085d16a638883070db1163e130858f0b512a1e07382fc950b07140e1823495071cdc2974a8185ce0b94154801d0e7e0ea42304a29849a13cc51484f094ff036c5214903820e240a53ec58909e624a453dc1dd02d929e610780030eea09e401b874494ef11e42314a758af612543a146f78dee1c5c2ea86f88def17442ed86f694e71c3c2e8871094e314cc29681d9034d29b62968a6d0a6129be008818694db13240eb81a694d711fc24085010d1d14f629e85f694d3188c01941938b12161c082819294cf142c2784a658ace186a521c0fd1485298e08380ff08bd298606082be94bf24dc3504a5d8206012252dc5af0c012966083824a94af05740c5450786f6141c2664a558ba21802529c3b1072529461c787ae949f174c2f34a4d8d2e080434a4a4b87760ed2524c103066d291e232845d01b6032a522c0170915290e01f80ca9483097c181801e87e304f442743d7833e0ae21dbc3b708ca117406d83c109150ede1eb83b707e128fe17d846508ba036c1e2848a947b057c124409180a209940484a3b81c60bfa51cc283058204a40b74a37820a251251ac3331467158c30b4a318eda1a42517c1df0ad128b64b38690945714dc29689349453040c3b4494583ba00a244fc2691289005610b801490d716ac435462d84be18b23f7c5150fdd14ee12c889e827f14ec09f49638b5612fa49fc0d7003900562ff801490d7176443547478bba24fa316c5ad0e8d1656105862c84d709ac2ca491d86ce24724aec29d12c51cce2ee87328f9716bc3e5489f8b6a227a1c6c5ad071907fe2cf81fe859f175c16744938b6a124a09fc59f027d25361f4894c89b716d44ae44bf897e136a446c597111922162a7888490f316b443c44718b3211c2513c5ad0ef9164e2c9879692a313144a848698bba21a24e2c4c9138912f610584bc80a707540294985807e2612512c0590091288e16e85fa909f09544274a218422163250fc5c501512876105832d0491276e10188c713b6000c4e34a1b8ba21f2250cc40d0b1925ce2eb8972942f019450ac28d0461284e032843e92e7166c4b94a11850e08b2507c12b02d92836095858c941718841bb4a0982460522503c1a50a5d28160ad824894070c7430b4a018a1e17224ffc077047b07ec11e49fd886210ac202838093f7001403449f98b5a125407949f7829208b24fac4b909b927ce0a7813293e3080c2d149ef88d212ca4f6c18f031a04840a649eb8ba218124f4c599104d279e02580a693cb0cfc09482c093c710242c6427b84f6237a3a4c40b0e9127862eb82c70bd11d1e183874693bf0ec422e49dd8a061c624edc231006e231a4ecc0c9057d1fbe2cb87ee93af0d9c1c249d5860e18224e9c0c908c527461b38380939f0d9c4cc49cd91e205b2020c0430081272e05880af006e022a4e4c0650855238e17188e286fb1c9c1be49c7849a25c412548858b5622124e2c1a50a6526fe118822d01c626fa4e1c205045a270616f82e1003926fe0e2801c937b08444ddc213001126e620589b7881200224dac3c901ce00724d9c2050cc114f639b82f50bf50de62cb853d06f126c61938618935f187c4d6c567064a185a4d5c6210f1d26a61de854a934f017c03380cc8d0f100c34387ec934b010c495483983f616d42cf8838847307ec12a82389347162c124824d1343040c042463181c601a22b8c5710c61267e30c892b04a119fe33f869f0d2a1a643278696933b039c06d82bc9337162c217837700d126661e38380915b0ff445649978bb6) (q (ReplayFast.packedGroup 6 0x1b2a140c02902be0924128828115d11b2e5b287608d7309142898b7d10e20dcc27c838316a62bbc24681010702143400c8a4311021b2c35c893a967f051c1164719926e1c1a35cc4f9167e1c6435c4bab83da0d5212dc25b0d452ea617e860090e32df41c18b53094a0e4c54783810a1a159c0b0801b0c2e254431581ad10e12dce5a98aef16e610aa5d3c3e3115d2e963a386c897472d4c577842b094e2ca25d0c6bf060e1aaa5cbc39d026d2dfe264819b0a65203e36f8b35101d293622e8b7308c522e645c8a4c96e7040459446cb8b1a139412846b98d9621a435c4b7182d609424abc0b10fe2255c056493b96ea24ea54ec39d07020f1422e48c388f61f922a7c5eb111a230a17ec6fd0a9e1c12122c24516fe2a742048b7306ce0d8c17e846716e211ec5a08b970d66207640e870e973f0a2c1174b9788122e6c5cb4b93840a2e4a5cec1d703a2071a251c3290416128a54ec36706c610242998b190e4e0ad4232810715391d8637387610e192e6e1978b99894a00a25cbc6db08c92e560ce853296e7041c5b94b938422052a5c8c58909922de2487c4a50ac2243a152c31d065e07d4152858c86fb08141be42a585620a940e34b8f845a08d4104806a960b10245824b8d8b1a12b45c5c20900112c1600283b116092d8636786ed16c21aa25c4c7fb0d452e1e119822d04ee01aa5c1c0e501ce08ca5c0c02517052dbe03b866c963b080c58e424585fa09145c0810708962dbc5bf8a9d0e4d0b2e16582c70d312de60248008968b0f145a28386848b0bf41e283ed09f22dc42018b791702041c257802707d20d044e8858d048a13dc25f4b858bce1c3a5a2c403073a2d141c04b83804e0d025bcc2fd16e211ec2108403078a13e45c081070c22184c2528b250f4e2de401485cb06660e04002800706ce163427b8215051e143a327c6cd0d761b74380864f0d212de6252810700520ccc57e8b7897032dc420182fd16fe00141b18b0496ff0bf45bec3c507012dee106820f00112de65ba8b778b721c325bac5910b2e1c4a5b9c02501fe22bc2324b7185fa2d561e28386968b0014582c46514db036c07f80ca86fb270411942fd86fa2d5417e839d0eba14b42988587056a118a4ebc0ff0012102c22f437d96e22c1417e89d7168a2d4c536800500520fa41be4a6d960a0bf44eb8b4508060e7423180cb0032005c4e88a7086fb0df4536838096e30bf40ef837d16dd275e17d8b2f16de00a44dc845d129a0fa44eb8a6d803629b25b7c1df12c229b25b6c749163611725b5c02907c2274e20589d2909b082442645a196d61bac2d086a696d7166c2cc869a967f169c59f871496d30fd41f549e988e627a25b3c05f00ba0be40e3801c8d871a9c361867a96cb169c3864b3396162cca5b0c5a104411c7e013833685fb1c7c17e8b0515de03241598b6096c71aec380869109bf055426f4b61880616341b3800896370d8c00442fd8e3e2d1420182fd0bfa17dc1a4839d08ba18445ac833c85fb1c7c17e8b1a96bf080c1184b1b96a612341b98b3d060213e42b78b1a96b7165c5ad456f8ade16b449d4b5d8d761a9c29d867a96b7167c3534b59804e12ba592c36107252ba601f808485fb1c7c2018b0515de03fc5aa84a50c261e9c01480ff165213e4199832505fa00141b0837f06ce032c27b80d90a1a27f42c685c5042a1c3c11a84e3826a20a438242fd86e613e4004804505fa10ac02385c50a161d142714a2d8d9a1b7451686a689c72c9435142fd808a2d643a8842b008e138c21f8ae907020bf45ab4b598d461b24387893512e52d5e146822e96ab1c7c5a9c40316a30e7422e4b4f8296071a48dc0c90011234628588d08e3f246c17d838308120d9c23186db8566163212dc25b0d72095436d425b84b61c7a48dcb0505f62cbc48d82fb169b26e42314b4b894a26e422e4b49932a17f25a3c5a70b5a1c52594c03916512cf64a486cd0bc21c2259dc03f010a2ca40584b07926a17a248dc383070e001448d42fd8032006c17e4b05960e2c145a28029167a2cec5838b05168a00a41978aef055217f420188af08ba1234108832906020dcc3a985ab0d6613e458dcb470c0a2c6a2d5c5ab0d7a16cc3814b478c0a1c5a59dcb07160a2d1459d8028921b1bf434686b7121a19da5a2c10701fe1fb25a1c7170b2e24ea269c59f09a52d0649a870e967f169c2d786b896772cec59ec4c916312cee0118b05000e000c57780cb00320e0259cc19f02652cde1978b0d866200a249dc93b0e2d1ace58686b2966b24bc2ee86cc96672c4c3024b1983be075c29746b396321c5a2d5c5ab0b5e1aca598c5970b3a1baa597c10701fe1182596c33300512cae11086c89653035c0654b07804a2c1c582800700060e0400c80cb0d0d2c9e0fe87be964b1c14387868d0a7220ea506ca0d09ed2c8e05680af01ba01b2590c6c90db21a8c3618676963f0fe43734b1d85d209cc11646ff8b4e16c437f4b1b8b2e24ea58cc5d10bb21c22144c2890cc120a62cb88289613169c38c4b0784222c142018753160e2c241f089c5162f13e425f4ab5851e2ad246cc28f045912fe38886fd0e0a2c3c46c84be96132c1420180071612117258ac4950e2d2c4e24a871096231bf44518b0f871e1bf246cc5ab11b12c362e885d30e152c2e2d888d896130e841c0426b8b4e09aa510c4c51441) (ReplayFast.packedGroup 6 0xd8c2048463026e12340d6824516b212943108029155e05f437383f9162105f6310861703b20dfc505850f05b623840be4b5982860d8c204813706ce1fd40d68b59091a102401483e916ed2f7e28584be96ef0d9c44a8b4986ce0d8400388d117c12c5e46884be9543236c5e74a5f96162ea22dcc5b914bd20ee0ca850f0b1a0ab45c981c703a62c5a2dcc93710761a2a150c68b0d421b942c08674835b050c1b18409035a117212dcb4116ea16e20d6c14306c61024002825b035a118c09b8b48835b096c0a1836706c6102412281370fea1c642528029035a18ac557850c835b10241b18137094a00a4003800508c624f400b81ad01aa2654289817d82fa07b4150471996ea13e45a38b7682fb07b41a9817d03c1096e0a183630812118c060871915521edc12285fd05ba1c34373859d0a26143427c85a704b62a8448b425b8b4e096a554c5fd06fe2aa2048c6a10dca1b5c048867497bb073c0e3471982860d8c1b387f50e312f564e082b88e330dcc5ba8b4109f22f542d3871897ab0dcc5ba8b4109f216e62dc871883d70b640f54bcf979218120f5c19503d52d4609e8828962f073c27b4afb82da2f323fac409026e25e45b2802887af1b9c35b87290ced050e57d8a9d07ae2d445e78afb02fe0914246867913a6118c15681430bee18742e0858d00121d4c09682490b5615ee37e8bdf0af61fd2551c6fb0e1629be17e87a2828705fc1eb8afb16a219e423182ad018204dc5e7814317aa1d4c55184a500521634093812d07060e04287801b05fe282c0f6829514dd2a8e0bf8afb07ae2d4433c8463055a2f543a98b1687af2d4457d817f048a17f41eb8b6d17ba084455143d78cf2274c09b8be3094a002410883d700512f8e33c8137091a2f5410888f10572067c098802907ca0fa427b8be196161acc5efcba90e212f5633c8bd296a32bec5a8824502fe2f7c5ea4899913214ca5efc9c508b211da441c58908b2220a472c21111c916ee157853288ef084423b418182b609240c0813284b7096c2dd4bcf979e14325eec45d08be0ee4060801c97af1ad418386d6979f05fc1228bcf122221445eb8211034a2f6e0148bd9818e0b025ebc17f17ab0e745e9c9d300112f46109858c979f2bec0bf838315de03245108008979b0f941f484f69187084426288c302ce00a25e5c58d0e07084400446578e061af432b867c979316a435b48e7976a1b9a23bc1a50581050e0bf8245040a0e0c0a183c5084e2a644e088e706f9050e1c1840302fe08140a18477084a17141ce82310b1a274c09380088f5f0e3c2a687ae942b1d4c004447782fe0e0c1ce84030856017c102858d08ee0022288c38f09b511de3db84f9138a1c3c5a0859708ed050e0bf8383179610941ce89d3028600242018bc88513081416b8288828708142888a150286002250ac511142a10fa5e5c383080610ac0bf850d00be00245e4c2050ea52f1e23986e496731c3c538c71105fa2272461cb39005115b62968b650ad905fe0bf8a71118617dc2fe8623178e232c1c04bc782fe29c446185f70b7e17f428083b90706100c526803094e32eec0bf838314e2142c1ce8381078a2f1c5e285c516b62f2438888db17592f261ce8019078a220420182450496290c53b4bc7873a0e0400c83c51102142c2018bc5084a17143a9874497132e240424931804e24c2538c38317760e741c0801900360f14201845d08c604dc499893d095e000c5388046834f069c2984bc588062f0e526842a978324dc3844bbf82d60922578c7170d9e2bc43544bbd8806293457788af004a2ca242bcb6512f2215a5ddc17f048a2ef41ce8381070600641e28403110229342c6842b09c22eea5dec24502fe0e0c201839d07022a7400c83c514ee129c2528a4d127a00a421580470ac62eee2df861697731b644b386a284bb1a3436c825d0d6d2ede101827916be16340938744921b2434351497d8d9a25f43604bb588e61c3a5d9c233045a0a4403548818b16118c09b8880911324bc2f582cb0d9e1a5c44486be976317ac165869710a61afa5d7cb3d0a9e1c3a38acb3d0a9d0ffe1ff871494230ba450843ff87fe1c5a5d6c6c9002a1a8a5cbc03f00111a9635286ce9713041407e846096fb0fe4376480f901e1f3c580c89d0d992bae06a888092f30ebc4bc41eb83d6071a4bbc3af12ed242610182750459163e06c888087ff1b7c2c786bc861b251412741918af60ffc0c8430b88be118c25288ae833714a40cd846101760072151c0d912110a86306835883230a84151830b061a064431746b98b16254c4dc417f95f605fa314c6d906061ada0d0c1a10d5d0a360148951001105fe35c88c3172e05fc286427b806e00220d0c3030da105fe0d0850d0d72230c5a8848d048a05fc1c185fd15de17dc06c86291102144c13d8ba50e2105fe35c88c316a2091425288af08c629341c185fd006217dc3bd80d9087e183444080290702144c580858d02c2006c46581ad051a07840bf8aea8d732bec35c4b658a5a076429946b98d7206842864ae990d21b22538c531004e069a49dc56312c105060a0813290e317ac2eb86c88d972e2436441a1922213040d0839d07022a742968a770abe040401442fb95da13044888347094e18344c6852f03aa00a20d0c4c112221f941c282fb003614cc09b81a114e11ae635c840309f2)))) (q (q (ReplayFast.packedGroup 6 0x155622e882508c114160ca82b8862704d43b741b1850e051c0c3411190662f42086c88d0df500d62338a9903620e3c2e885550c02181443483130aae18e43268111096600d40868504940b083450242cf84160c5c16d8a08859b0b341674afd880610a229fc2df028e081411642cd8a7e0b3447b4a5d898e0ec432e471584261c5452e802895f329841d4853294c30814530801c95b7031c31d88e08a8f132410885469583084c38a4abf95322b02522ca0912022be2509c5010bf90b3e167850494130aec15c80c11411197e263865e9413067400e48478e7e2afa055c4f906e6211c05549d9836a28224c3c05f1125224636488910d6d1c86201872086bf238454c835e8e4f100c033872692ef082c56d48e195321fb244cc3b513a522265b5874885d30ba45a5483b85660eac23247e586560ca4014476184262762393ca99085d1c66204845f08ba03041d2801c8e2b03243a4863b0576119454c80e70776122a32cc58b0581144e2148a13085d0fb631d8a9883cf18fc32c81e685d30eac0044245875600a20dbc01b148906b642a82bf03ae06a20bfc1c105fd050e0a183c5015605fc0d6838708f6119c122837309f20ba40db8aed0c3218842248b410e2a2f020dbc0ab02fe142c0a183c5070e11f4201839d035a11941748a43084e10841c08005019603d4011802513a2001c1f6847b153209141b985130e4e1cec2a681b703661d5431385cb04a6222446d8bb70ec1144e285856b16910ba6055817f02860f141c3840313a20e740d684650702001c23d8a99084e0fb42858467048a0dcc27c8899112a20ec49d8b4111a227d45ad85650d66179c5e0417f82860f144708245015606b438c8aed0c362e9c27084e90aca18645328143078a1f940bf8005000e102401481af08ca02ec07e801d0b1a18ac28981ef130e08540a382e9038d1f964fa87e5080625da551c0c7005127d620489778052031c232471982861c6423d8b54815702ac5aa81428b2316440b7494392861a9232bc58b08a218ea0becb7d0cad02ae0d68143048a13e4201842108fa109c54c850d02fa186430d85c10a9a25dc5dd800506c611942878a430196009401180f50ad202ac39d8011036606d40c381510dfa16c44fa4977835a050c1e2824508f62a64213840309f224ec5ad8373073a2744232889916822c5a25fc147046105f60d6814308fa100c27c817d02fe00141b1836708ca032c012856d097d05f60a1824509f212fc54c817d033a1cea49dc37d040a06d45ea417d953205f42c484c9123618ea0becb9508a605f22bbc1b70a6511262cb870e861f1a3438786c90d460c3c33b42fb85b60af20d6c143078a23840a183c5070e15dc2528b25048a06b40a18449078a119c1b984f91276142c17d89d104b616343108977167a1c3c2cb854e92ef2d041028b5b0b7124ee2bb81431532109c21081ad094e1294122844d089611242338aa317760014003836700521634287893b15fa0a3c0a3823505861c3c2cb897695fb2d6c10a8283111e2eba551c63b0b122e5431d820516b600a40ca82bd058625de5a085ed8bda1c3a2bbc143078a15dc470c47b070d23765b087df975a1c1e2cf859d0d351bfe31187de8aef050c1e283871262050c1e283ed035a11241b984f9084e2a6437f800706ce1c1c28588dd168623444708bb70aed23760a18a990dfe06b4383850b06ce108412287270e7625dc2a6819d036e06cc25780fb0eaa189c2e582530ec21e9446d8889901e1c423b0c7610e2e1aa434987710d9d1d862d68b5b04422c023aac3590b820d4a383c1431532119c27c8b0b12661c1c458870f111a2a8a37fc143089a091437f47078286112c3938531033a05fa37fc17d02fd18960ec81d509ed096e25284a7155e00a20d6c1ad06c20d9c312825b09f21d82312c6ff168e2bf4078ca8f0ace03c22c8c1d517b9099e172875484b7099c0a1837309f211ec38685a704b50ffe389888d0e0d099e0a183c504ce0e1a1c2c59d0b221ba2133c1ad0286112c1b38b6512ee00a42538b4701f61cec2468467048a13e454c847b033a06dc0d9862506b224b4133820307fe2cd446e426796ea0e1438986a704ce1b721c2cb75111106b60a1824502fe0f141c2844d153205f60be89bb0c7505f610881990581050e0a1800508120d8c1b381ad02fa11725a4c4f90a1e15dc3ca88d091d30a145c4456f81962ca44ca80171315138e5f086a6835b17f423181370b1a0ab44ca417d82860d8c1b387f5035a1024002824502fa15bc25284a700520c2c49e8019094e129427c8387174610ec2df85c50022185c557894503a6143c38784e3030d15be0be814306c60d9c3fa81ad12622cf42468b430ade23a42858a5f0e2123a627c8007000a2d2459883730e1e2d0459e83870aee006400d8203029223a45c3456f86c61024002856e9423051c5084af18b5a08822bbcb5b168215dc5d68af08aef15dc2664b4387d215aa2b7c37309f2118c09b8a4d16e624f44ca85c5002e2f7c5a189250ade2d6c5d6417d82860d8c2048463018204dc1b387f5035a05f45ac84a500522ddc5f188770d452f8e3878be30ba61c125f1c70f16622d0457f4be18dd61a4444f867a96ef0d9c1b0837309f20dfc5a0858d003a081441d8b5b0a162c5e45884cc91c30d9c1b0800709f2225458b417d8286) (q (ReplayFast.packedGroup 6 0x972341c6a30cee227c34646718dce19dc35b8b130e5118a6052800b0c3a1724314853d051609e45af4629814a1874314800b006713440194629814a002c30e85c90c320c04581862914d22c8414c88348c530294005861d0b8e17243148b5e8c972104345462d8cde1a6429d86ac8c530a5c21e425f8606097c33445818502186a0d0c0e10211007e0d086af0da219c412f86d1003e19c2286c2790b91137613485808607095412c866e814b1c3c18180a504a60a2c14a86c909ba11cc36544dd8d361dc434240a596220c0c31080a486072ff4387420184be0c0c1008682864f218434b418189fa1fba0acc2010c5905060e0801c81d7080c205840913462dfc46340d78072035c03540a580161722019c43d0b8d002e286800b0066100c31b847b0b7e10ac3f6842901ae050c39b8bbc80670564005850d16221ce430e861903be153427c850f006602945af833701fe21bc23386a30b3e050407586e282832c0c52840a58a1a002c30e8739014a0cec2fb85fb0b0e162c2058409119607140c08548814b1434005861d0c320cd439c81df08fe1cfc0528a2f0f9a0f8c53684650b0e162c0a089b8814b077c5ff40338a1a143c58881590016187430c87390a9a13e443386ff052a00cc1938b030a6e172c4588a2f087a0f8c3148bd508ce1cfc2fa87cd03de070c536835d08ca02941fb818702a2192c2cf84dd10561b8a325c69f0c961a6a484cc030df921be30e87390bee146c230483597e21b223fcc7f90d451f3602381708f5f20d42e54171800a102c5f9846482b32c44005850d0c3a186439c853d145e0f8c314847f0b6214040ac817112122d7a0acc00b0a1a2c4430e853d0e72186451783e30c5216c43e6815916be09e44ed46298c3a18642fb88d506e916c623f873f0a02070c2fc44cb8d521a4c44f867c88032df44374171851e1bfc31187b3162e05c439f87c701422a121bacb2f0aa9056637f862305160b2417687b30e7e1f3401ac1c3150a00d4116400b80161bf201ac03b00d5002e387897d006a132c20084f90b621ebc35186b709f214344cd86d904aa1b2431481fd0c2a186c2e085bf050214ec40086770216272c0058375005e05624cdc6211416186433b83010a7510062d884cb0d9214344be8b5b09f229445fd85d70806153430a861b0b7e10042148467176100d638780350d922fd438840358a1a25f428782830d9224bc58584cb006a1c4436c8305166500d6364899b0e222c4c01a499b88061fb45c78137064202ec06280fd073a092c21485bf13352ff65fe86c89807192c3734a6f91361c3a40ec3c90a951fe637387f90ced168e581825d0d91132e4be84030a1a143c14784cb14de168c2148b530b7e18622d1c97d0a1e14341478a6f0b462d0459e8467103929be2018c028997143c265897d09f216ac60588b114de1c42605c50d051e100c2d18c03873a2a740a1845d06fe152c2138a848b47143414784030e4e2fdc2d184bf930e082402f84bf15312fde32f80cb072d2d7e30c8615050228ba2d1c4ad0011132e101850d04f225f42018bf70b1a300c2a2883302861c9c60484cb025a049c3ba85a316be0cd403280849813080c2c680cb06de2b9453f87949807080c20184ad125a2a7460185bf180f10b4602c05f0011300e30c8615146a15845714bf7980613e45fb87109807080c13c8403095a22144968a9d0012261c02f8a99028e2d7a588cb1f16262c425fcc27b0e8925f6387897d16822cf45f0cb3110421b9a406c80d0dcd25f65fc8b310a1a2f84360837b12f92f8638885d717c2300631086190c2a0c941938bff8ac200a25fec5d717c32cc44738be097f718843ed4bf98bfe1b9c589882e97ef202c3824bf596261d1a4abc065052210ec4ab4313862608b25bfc1210011221613c84ad04062edc2c689c7098e09ea405c203101622140a883010b452ace201847b067529fe22e8a7f08c905060ad8141157a2aca227c73f089e150c5bf4bf387c60ed25f8c25d0df92fbe23d8b868e3f23542fe4281804a1c7a0cdc3330c35032e01280050756032c23241818ac2060439b851b08c202ec06c82810c1e17ea0c0c5630ac217dc2fe860f119600a4004819b03012fb61f383e306e200225f5c025004615a25f4c1c504652f9e1d7865c97cb18640ef8ae2965b0ebc48c49cb97c62cb44e54be381f2040c0574be18bd61b2416386d897bf0c945eec32700512f5600c83c90aa92f1e19880091583102c5604bc1877611925a9c7ed112603fc5944b4584260fb2580c3af160110065a28b5282af100424b815687db11341f64bbb800a0ed25d7cbc70e112e9e199861697470cbc4b7c54700110b2e165896e971f2d4c5c3c40308be2ca421747f5898e0ec43fa4727802e1c9a32fc4090cbd2dde23d84030bf617dc1718501078e0ef45b5ca4d11252d8639b848116b31cf42fd4b5788562bf405b8aee969306743b04b4788fe2aac2fc4b358762002258ec3a915551f3e39b85fc83631b543e786c482e30a1c176847f0e7e051c0f781b1163a08b4103817103b607541aa85ef038d242e060890b14c12c5e14382ed08f61cfc2408147171d29ae2fe8b5700c21cda29eca6b0a792c0632e8abe94132a1454c48698a7e2a62412ca9908511dbe06e80df045d1bee10882be8c9b075c15d463982860f2a2abc0b71125) (ReplayFast.packedGroup 6 0xb8c60c43c384ce00943a480a5137a002440b808b0afa1d7c00983c309d20f8c23080c111e6046c47486710bf523a617282af13e50f0e13380250e9202944de8009102e022c2be875f002613dc4788aab05ce0e8408d806d07d60f0c2fb86718b7e02a433846938dda1a4c354481782d2206446b824907c623a22bec0a50e92099c004875f00260e0c32c80251842308c277881711e211842a683dd11b6022c16182e305ce200c479811b0be21ebc12987110db21adc183857d0c0519663a4855d13be25ba133c0a504ce2b042ac82670cb22b9c2338b3115e62f6e5a08a6f94de1c42579c0a51826287e42880288d3b13cc27781dd0ad5196632c839306d2102422e465987e6099c5ed85451582189c052814108121c6444a858d08be005c0fc82050d3a031c57988f3005218a400989a30d06287c3d746298a1605842794141814a26f400483830b1a245c2b58659182e18a4060845b05720f2c0a04bdb958202946098bd993be2c5e1c9828d0abe00a2133c0a504ce2916260889708fe204c2ac4897814a1d242ac47578ad62342133c26708ce225c37345bb89e2059c0948bda84cf02942dd874904ce0fcc3ab858b08120e4c1c18009122e15ac32c8c170c52116c40188e317f9245e27b828d02522f623abc0130e92029444a858d0676117c3ab81f9040a16fc0608af30b8201b405686838d061b9a423c47f15561cfc2408737033a2c5a3abc58d08ba117c61489bc8b771d5c2c58a450a820ea42fe85bb08c11d5e2c688470eae150c2fe47718506245a133c0a504ce13042ac881308fe1d22133c0a50a163094240873f0cae22542c682110426002442f87710e7e0da422984ef04ce15aa3b8c0a50a1627d40b084f10a9a1b6446d86b70ee21c4242fc73710bd30962858749184a102422e845f18530da40638c2789e625142774c2587261d7c0044c2387c60f7c2774c2189e20f9c27946938d26137433e4c1f805228f61418a3c983b035c15f4a31874a0f2a4f5cbc913d51c0e32687610e051c063808a310d4d1ed610987b4983727041548271077a118260cc20510aa0ae406080c913b22eca200c4010dd9196660b865908bd05fe011802703b2251416082b9031203040bf4c158d7a30543544c178e92067c0ca871900112eae14a8baa8c97143c2e3457d8afa1764372864b0d41305629d867c982730440638ac108ee0022608c023004a2bfa5d7c025154923de00c80170a9514e61618538839b188c0e68a228c9b193415f46918dd619ec35384dd0d2114e659885eb11ee14e45d741c984220722086c10d0e01303e3ba87a70f2930361b78462981706a415e4a4b88ca292c22f476d88ba0fac23f83f48d171db43454a3d84160ca451e48038bfa0f2c555425584aa200a601c1c1029d2ff60e1814e97e3074c0c64bbd838a0bfa3adc1c50eb52e8e1e3838696c32d8457e4b17962e2e525cdc30113692e4618e862105ba288c23f8ac3958607325a6c3af16992dfe5858600901713fc405480d901a1c3a5b9c32d14092d2600184810e7e05145d94b4785fa1822484c6010ba2242259dc32b01061e52484c6dd12121aea599cb0500512c9e4ec814903821d82485c2e312162d24004490b8e7e1edc2a0890a8eb7152c40e875a9643129c5e34b1788a60af2588c95f01de2c5c01449d58c7606a24cdc20b0491242638b8b1513a916de25383310c310296588899b0b6e029430e8afd0a6e242257ecb470bed266e57e870e92bf266c10980c912bd2c5e063847716092bf657e86e6960b008c2538bc715ff0ec44fa4afd86f627a24cdc5630346266c2638aeb876214d2573c1b71039240e10989030c7628ec0244a398416092c51c82509593092c128828302dd2ad63028601060215342a349e3898e278a4a0c6b30dda1c5c4a08820954b008c063845f08ca0eec48a81b709160afc0728715154a0ed400381a8954b0ec40d2800895271b4437586af14361bb22ebc5d70bba1c5a408c5dd102105ce0b9879494fb080433d40a5814a1bf2519c325146529de33e8a6d8e861af2052c0a50dce123441745b986f616e21a2c3010689297e002800704290296052870c859b165c1664a2f880628ba4dac5ff1665034600180d08beb041c2fa41cd839a23d22c1c4c7136906462c1819094a32ca45644a2f96e610a2485c90b003928962ff8bce8e2b032438a480f8bfe203a4a4c5ff14bd153e4a4854e81a32a940684a0d8b362bfa0d6c2050359277607e8b3a93b7131450649a9834a26a22fac02315cd07362fa81cc93af006c5494633840a18ca49dc01b1275109e2138bbc9397041c4eb49b58b0e2e424d1c00714f9169e2d389dc9337158c5d14993960a277a4bec5d7164d250e0838b9a913f081c55a4819898a2062448c407144921be2018a76869b0d344c9429d853a250a12fc34304bd1ae623d8afc8c53161c35c458f87ca0e4a156c2ad0b1d03d607a8aea84e307144da41b1940a056c19981f2814b02940d8862914d21b242ee827090d71b2436c8b1305891dc624a89d48c5318a4388427184e21b220d8c6290ee20294311871105fa2c2c0d886290e221c14589886a90cf035c22f4841905617f406c82f690570ef42a447cd860a2c823b8c62900161dc428685c905062c2c46e46f58cfa1bd435447718c521ca638882fd1121097637e86c90b56))) (q (q (ReplayFast.packedGroup 6 0x1db40a0848d112a1d6c01180c7020e002446d879f0ad610cc4688369026e119c41d84008f3f211c3cf4433912a05043b688db014a123434e838910762df4219483b944a17643824817963e10ca3eac76d0282029440b858b0812115c41d819f0046041c1608477025215ac3ea419f8052067c16081df0726254241dc9b9102f0294510881689cf00241d8813715ce14b40a184e70cbd1d6e25781408abf21442af81a30a6a11641d8875b0e05205e3b68141095e205c43b8141018e041c42f8009076204dc48a82bb0416123446d8a9310760e24079485f820a041c481483b8762197c410cb55026d205e0a089310d6621dc3b68141091a00a42fa8aa104cd204e4ea82c0839f074c0e784f0900707540ec84f08edb05040528027179a0f941f484ef0a161db42c68895141d1db601380250b1626e422b816913c91da60d487608eaf1a8c37387158cee137434647078422001c0018023063615ac48b44a38192128c3a446db922a22cc189c0191225099e2d089408283029413380270626161c26184c509820024064874908ca0eec0a08539836e122c0d480e70ec1050613383130b0e029426284c30012032423283df07c61d241dd846709821624013802502821cfc555876111fe06d447a8afd067e114428584e50b8229e4126807f0ff1114627a824704860124116804b0e0e0f663738b1f082d0c4e13380a50a72001c10883130db61d5c22783830a8a1b5c38a87c1028a048409182bf14c2116c22883d8889f0ebc22747578a7208443a980a48e2b239c36fcb410d6616845c246db862614e41338027004a0504052833f0d4e2cc422786b316821b9c410870e889f15743b143138a7208442c68313070e114432b4313828214e405282110b1a113c1338027004a0cfc0b48c2109f2142c35386db056a0aa422881330bf617f42e081c3029e1b9c38284bb06251b6e32b84608d4f0f8c1ef88188caf084423f873f155618a60cc82be8a73050413389b90e32163441d800884cf029413385870982195c44b80c909472f044094267828219c413380a50282128c1088007000618a4359872d0e221c3c1c9828d09ee031c0948539057d18a605286290a16128c10880070006099c0a081a50d4e2c5c06382bf135213a409981c1029e306c57c46a78422029443b86db0052230c5fe88508c5305042518211000e099c052868306361b6c31480a50d06031c18d87e504220c040d282bf0d4e2cbc13885328d4f029446d8007075227044d4854d072613cc0a886df0c06174435d86dd04721a9a36dc8771549128e0a084a30ce30c6c18c8028894726e40a086db014a21dc0a086710e2a1cb4133846508be0eec0db8915076a128c1b4876d0ead1c564dc80a504ce050438a80c701920ad458b89df15ce1cea38ac2670282119422f83bb07622b9c2458b1901ca1c54004467184ce050405286830ce21a744dc80c710ee2ebc2328369137919c60638c110012102c3384683984e1e9c3b484f08ce321dc22f8465122a0eec1d8848b00120394109864d0e29099e0528a450282029438c8683000e08443f28753089e1cb4133850b00260e4c14684f7018e040c07c8129057e0b9c1718aab00da11fc23086710eb1099e0a080a50d0608443a9844f0e5a13c43d3831b018e099a396c1df0ad5099e05281410d0608443a9844f0fca236c180815102520afc17182670dbf1b7c35482390d79099e38388db0dce099c2ec84bb0d6e1a8c0fd8ac484cf099c35a444f84222a0422781a50bfa0afc06087368d071c644db87190d06163444a82b308be1194240872d00120da43ab81df0edb076c27b472d90be002238cc40b17a11a0e00484090b1a0f74159848108ca217c1b4869c88332cc420c457d810e047408443dd88ba117c0638c2706d20022122c915057905060528245039a2b0432b814107ba15f434182110dae228415d46d78d660f0c38846838cae02944dc8009147e19661c8872c8caf1564052462987261a721eec3dd014a09140e6814116822cc42338a6e89d718a4446870e87bb05040528245039a304c5738a1e839b07340f5c6230f1d050612280a50e92225c0a0865909d600240f5846101820e1c2a289bd0d661c441c183c311e20ae40cc801d07b30f2c1ee83d909ed0f0e29c870e83d7009c1f18c2307420f7c40c850b05b6273427b4141848a0e1c1e1854503d610243a483f307260502314c9f90dc90f0e0f58245070e1d246098409162e02920f5c2450e92029422e845f018e0f0c0148bcb182e0e1c38c836905b218a415c8b930a8a07aa1e1c45f018e1d245ec80a4870f188c5114245814a09142c484c3098a00240648ac10e9218ec39f42678d421b5c5eb8238848b099c05283c308ce15f41228b3117b509160528027004a11fc39f83870cae16341088213137a2fb41c882450ed915f6488884715cd0f0e13380a50e921964275800907060f0c2a2868310062b3c1ef83cb138215f2401c7110e1e1acc052875f0a723062341c0a504ce19643878b410d66283435144eb804e0094204824508b90f0e05282670cb21d244de800907060f0c56783df1006118427582e30afb227c60c44eb804a235408d83890b1a0fdc479857d0a1613ac00988e90bf616fc2e080b113361a0c35181fb0d6d15f6610816911b62c4c21943c38e920024052875f0786) (ReplayFast.packedGroup 6 0x5c625287a881bf188404989ad0aba00a2049c0930aba188420180df096e05c401384a50fa21f6c30c861500160c042a6856107c61e344bf8b3d08ca0a5405987e316c622e418686c50f7e1a7a186cb030f4505c60b880df0aba18840148a33106505c62ae862108060c3425287d106b5024e3108b910125037e2ae8621080616340b880030422037c01484a506b718541f18a4681bf05c4201858d040e083450580de82e3100c2c6855d0c420d6c02283ab0b421294343861508f205c22d0c55d06b6098c3a88a0b0052037e06f890c8abf15140a143ab946600a4252879086b71574201830d094a00241d587d1148d0c36505835b0aba18845fd832304fe185c495830c86b71574505855f0052037e14a8621064a2eac0f6861906b6037c4aa455f94161884287878d1219157631084a7136114e62ae8b2c8833058c1418a2911bd10066118369184d0f5e5d1814287232b443a242a98d821b1c1bd89368197119422e80db019509160528141048a00942538331018e16dc3e88aed0c3a2b0415482110ea60aec16083f705861b6c091812905c227c42be82910462012c20c86e507361baa154c0c70662129c01180251642204c204820508be1b6c0db8c0a848b050405282a9048a082c19683d70722001406485390f6a0aec2528a9f00521874566895f04f210021ebc32d098a05a45658a1d09e2170430b439182820aa4122832d041602941c885a1094a00a456685c1155d0e461548245028202941c884a50052159c004816b098613c2154c141014a188418e87d1155e2e62122c141014a0aa425282450a16139c1eb8005042603240148b270c9a0cbc4af8aaf0c3a170432b840089cf001c01483930ace25421ebc1410552022c05282450a16004c252848d00520cbc4dc8009155e130c2df85c110ee2c8c1eb424582820aa425280a5089e091400280290ace0cbc3da81d508af0e4c27a444f898a08440148b370ace16ea122c1410552129405282450c3a00a41978aae848b0504154808b094a02940148567065e26e400489290c2e130c1b484f1100621dc0b08013048a113c22b4245848a118a227c0c111e6139c11d855e8553050405284eb0a720aa427c850b0026168410880290aca1ea422787390b7e17045a0808b0dae1c1c05786df0dcd1c1e3b7811a8dbf0844463813510791b5e0098b230ead168605285390ab214e4052814109d600a40a080a50aca26e400486590e7228fa29cc0a5028213ac001840b01921d2401484650aca0ebc1d087390a7113ae1978a6485530e4401480a5098a05042b2861b184204a40908739089e308c10884eb0552118415f84670586168232bc231009620322d0cb41166217b2154c0c105522eca275c3910052029426281410aca022c610815d002604a439c8c230f52084422b84eb018223cc273811b0abf170c05344eb88c2245415f44e7818223cc08d80a888af10f44454391828202942ac82678012067c3418a650051067e2b2839109dd05060528141033e130c26284c104ce031c08381cc88030c4c48a889884cf02940cf84c1098a130c2c4826708020c5c13f8451977e0024064881288030294200850b04ce067c26084c509860504498800911122c9c23387c10dbe1bfc16e88ff0ec1100613380a5033e130426284c30b120504257893100120f941f480c9111213d4409816d052a1e3c4bd8349036e1da2133c0a5033e099c2ac8401028224c4444819f0b1202942608559098a050449884670a16139453c86df0e7e0b943b088ff15fa1704126807f0ead1006052819f0ab2032426084c50b120504498833f10250f0e3ac89d284cf050413383e5095d099e052819f0982131426185890b0e0504133802707d2002427a80c91112204c233833f02c6090c59385c90c4e17cc228426784ce1e9c39684f484cf099c01484f5001207543da4267968607643da8008839b008c00482131025067e0a0819f018e041c1338477137205040cf8107018e099c23b80a5080207341e1858d0426139a1e1c141033e100444a88db04ce029408381cd018e1cd407d8105004a1234275839306d204dc23381b7103a14b42a683c308ad13ae0a0819f0802041c063826708ee02940e687350b42041427786e709d6002410987b5009214a4025813708ce206a275c3b110420dc222bc0130b421c4452a86eb0d22206c14b89e68787262446d87110633295438742678282067c08380c70046100405283191026162c1334319804a001c1c9870684cf02942008141033e041c0e680fb0046099c36b88450eaa06cc0d442678282067c0528023020e031c40989bd0802073401287350d3a0e241b4813708ce13ac133419f828202940cf83190812102c004844f095d0c66200819f14d20504052855f0632113c0144319814a0504200819f14d21d6c2af802914d2157c2858bcd112a05b20cfc401028202940cf81cd070e0c5c18c844d00522d0c32b83e511a210ca0cfc141014a0f0c2c584090816115c004819f179a04a436b82be8787029451080a50eda15140a1850b080205043cf800901921c4435984af12620f0c5e6897702d91e7e32c84ae8edb02940a0875b886612ba38cc6dd060e1aea219c3e507d213ba200c141014a1db438c8401000e08443a98457033e008c08384770ad60e4c48b44018e3226dc05287d50e32)) (q (ReplayFast.packedGroup 6 0xdc0afc4e5049904461968895041613141258acd130a204a06fc0450126100c21d844308b2253c2e6861d0a8a050c214846701be1b2c51640ef957615942748add0051037e0228403065a225410583ed09c2186a041c98504a10116022861d0e1e044404180450c3a037c13c84030506057c077830e810704440af840301be0864022861d01de024c0cb85cd01061294308860d086e0e5c44281b1073a108448e84630012261410789c683630be45ad814b0cbe002410789c7049200dc44984671532164429b81de8107011406f84030c3a0444077815f032e173410c8201036222140ee801b002e0fd45fb8395121e00241078263138e29fc0418525033600a20d8c04501be100c30e80ef02be065c2e68201043206c410184bf053f24b4004420188062a7421089de8363024c06f804508061874077815f032e00440d881dd0036005c1fa8bf7072a243c572820116f60a7c00441978a1e10dc005415f8806011430e80df01de10ec14285cd0a1e002c25284a70c2218343338029178a057c0cb8a9881df0cb44af81c901de2cca0eec40306bd044604980450db2037c30e840316821514088843b08b20a142e6835b0d45044604980450db2037c30e840303ba1a8c1cd8283086e124c563832d041604445f580850495124e02280930c3a1b640ee86a316822cf43984437894a129c308802902be093c124820f12550e6e1698b410dfa0e6c34541dd81be100c10182790b1a20cc21b812d00120dbc0ee815f06ce1c9c5478c0910d211720eec16f03ba25c44e3892b0c3510de13c82030eea16f412440df808a187406f870e87171c1435185d30fe507a61b08a9c82af100c0ab40df8126037c36c4157894a15841d78b0108ca131c48d40df808a187406f815703d2100c0e4838b12be00a42528561075e2c0423280c912450e2e0128b0483d32d0422c81e90d450d6e0a1842908ce21820f4c2d303d21c120abc1570df907a62e988d282af2c0c33b86b7161e01dc27e843708720e2c249815709ad037e1ad81e9001610ec2e682990126037a1adc0450c3a0c2e049853f01260c2c36c42018c36002c10080ef07c611940238a46840300a44a28bf083d3011430e8093094a129c306820108761164387835b0d321afc20187fb08ce10a41ce8bc4832f065c0f481e086b70d6c364843b0cce137a2b7c0590859137e22c843b1606100c41a86a3053217344b985370052050c4b0882486b7116459e86a305a60d6a22cc43b080627240328291141210ec1488721028617321adc43b08922024517430d8616137c366430b8cee1adc52086c8808b0114186835b061628d414185c9151e002a1adc45900890c2e186835b008a024c2018637061615bc30c86150602158c19b80ff08be144423386ca8adf0c341ad82008a231b3436186dc8403123404982010daa19bc28886ac84031b2433b82010d6d14fe36686dd09bf29f435d41df83be135635f89730d310c2e1868045051e207c2e5800b094a129c1cb830b0896185a186c045061a28d426a861901de2a3226aca35066a13545ff861489ab0cd45cc430d808a0c3422ccb61162211644a1861488b3158459b430d81260c3422c843b0c95116614d8a00861b011418686190c2e03bc253844b8ac600a2186c09305020e5c02280930806143c2e3830b0c2a264c2b18a9d066e29245a98b8d01fe108c2c1430b880612b404984a70c260cdc0eb830b061a0c9e1ce810d0a610c3632f898700110c2e54c844b107e108c298858903862fa20efc2cb064d04361ce89cf0a6901160498403008a129430a8ab30a9a0f8c22e84671532077c5a0810d06160c321adc43b0fed0c3636c870f10c21a8a185c28f0a7d0436559810d0d1222c439742278d6e137c34641df808a12945598093080618541f18465016618641808b5f00161434364870f12fa1a8a022c0450ad22a3430a4189866e184c07f846514960014003836f10f5061e2cb854e82ff273c0a140458046024c201817f0c2e0cbc19987a70c6e2cf4022843b0fee1f1c0c3867f084e193c2148467061901160e88333065e100c0c4858d008a024c11380de83130cbc19981d1008a18dc049856f01bd011631b8093080601120bfc18902fd074e32986b8831310ec2e387f70a1d061e2e384030062157c216417f880605fc2c680930046077c4a281d303b20c2c1d5861912560e5c0c3820b0f2a093c14186c916822d6c1658700830f0044201858d07561864049870f06b6089c10282110d4600242a2818902862b841b885c508b2061c54a82bc83130eac5a088b10b3600442018189026a053454a8017057a01a4226842f06e61352113c3ab0e1e00445a085450b2e1684147881f030e050c0a382271532224a1adc0df040a24320bfc02303be25140e981d906160eac2a280930c3216244cf835b00220fcc2b783ed05720b0422c817f103e18e44e0417f83a6077c0bf86310286224a2b7c70f0b2e00445a085890046100c2d0828f030e049c0a380090ade2a6460645a18d921c3c04982ca86b70fcc1ad43ab880611ec5bb85fb0ca618c4217435b8d12162406f870f07da0ae41608545121a270422c83cb06e61fbc382430b8126100c3da8637008b20cc2c68751007601141858467167a1c3c351830d8b362ec2185c4030616224a06fc5a30df9024e310809301be) (ReplayFast.packedGroup 6 0x4342758a9d073a067a086c093094a129c33c844f035d037e3cb83fe8127024c06f84eb158e0cb4105856515b600a206fc09309d6100c06f847b08be11743a480c70052308c26282e881bf00ec04984eb1156159406f831d021a2a8c39a410d812600ec06f840311561594275810d1546117a086c31d0806024c01d88ab0aca128c2758a9908f20b6401480c705f6292c232863b03660da44d1810d087e2b82086c1150525037e01d88ab0aca13ac31581f28127024c06f831d094a129c227803b0806129c4498429087e028c04f8059151e002426184010b1a073c23182ad06a5037e18e8a9908f2113417d8195151d024e04980df0d71024e01d809281bf00ec21f8403012611ec289847b094a129c227803b080610bc02c81b10c1a00a400484c309e20584065c70d0d4609ac3464093894a129c31581b0808b29fc1da8a4b0032290a01dc0450126100c06580df0982156c0ab8187094a129c01d8029164a1894086852e830f156c2608aed0596264c1c9898d09de276c0ed88d08077037c0ab804508061d042ad84c1094a129c41f84e7085e293401d8b3482af0114078c4030e8207244af821302ae00245478afe81bf088c06f80f10196011420181dd030e07a454e8005000e130c2c689a3051e08520c3c0f101be0774111839d0196011404984a5094e2c940c38bc50b8600a42b381968447037c1ce80f1008a100c0ee822309d62a740cfc4c3033e27d2111c0f101be0774201804514420e7425284a7035f2c940c389d3035d07762e081430ca615120d7cad3184d061e23c847b13a215140a18c2681bf037c07880cb008a024c20181870d7210a421685451532077422c829900b20be40d78753025e04940e381f5004e008c27341dd830e1ae406f8266830f037c07880cb008a024c21d85c30b8a05c431b81970ace061c2338029094e2d4c30c419782e2185430b84a7066e076c0cb8682830f061c29f40df8806024c0ee82230d7210a4233825b08b2037a12dc40303ba088c214842d08ce024c35c8b4101e2032c022825b051e2b845ad8ac106022d743168a4f10c21a8212dc29b10ee090602f85588447011427580f10b8609020eec403008a03c4065830b0d7210a4111845903ba250c12d41dd96b611342338b41094e129407880450b8218441f680290b12200c0ee82bc8447100c214844d153210b402280930446142c14785c715c218445a242238536088c16f864d151d0c2e25384a5008a170c0d8c1b10ace2a3a0d8c8bf005103c607880cb01260c2c21d81b1061a172431b855e8363100c078839d008a0c2c2108a2116da2d2c59281b08617172c2e6861d0abd06c6201804514420e7421089d3151e159c197800904b616fc494411186d224a2078c1b101e20444065809306162d4c30c830d8c3a0802185c1110126032c078847b04010b2e2b28580854b130c1c941b181e204440d882670c3a2dda133c0cb0615080618686d88363011425284a70196024c01481b10c6e2abc5a083010a220c3426a41b18196024c30e8b5b16820c3435f82cb0db906be10a80090277130c2c6411181e204440d88045094a129c0d78403144204ec43b87f115a504ee0658947094e12940228093080604ec10980c9005201243268567065e017430b863b12d504ee20180451442052c2538a8f065e2abc004861d0b7e130c2008803039e080409d842e84032d6c2a28b4108ce2a640e381dd858617b20d8c4030b9610a430883ed0426081457041af8a161724306802902c2299c0cbc4f50986163a088c0cb01e2004408881b1080601140cb8403008a2884065809303ba099c30e82010c3a151400b814b035e2b4c15241af89d6186c2b281af0051099e02284eb048305c40f9c5b7005106c602284eb0126100c28585c90c3a07cc0ae8201001206c4261819f08fa0f72100c403000a084c0648bc701121d242118048836300242618267066206be063857c82230114201894f0222065e43b816b8fe21562088c4030852119c35c809301bf2d6c06f40f18126100c21d84590d7210a45ad846701bf1c3c1c586d88197011420183f5019613042ad874104c6225400483b1093e197451a8a990c3a24745b540cb81be01142018111073a05ac06584a5094e2c940788479178a00a42e1835a81e3274407840cb873a07a454e84c301962b942c6861904821704279416b873a100c02283f5112a130c4e8847917a5044613c8283050a0114088816b0b8605c41ad8a8d040201120b5c403008a0fd40a586b9085210b45708479016e083c01b816b094a129c014833316e105ae00280930806292c01381af03ea15145b3411184f20a14022832d041604442e181710b6e10da088c4030d7210a457083ed1581037e201804501be04441fa816b073a109c0cb842115de117409b8b4b130a124c59285c9184e18441e841978b9a00c42af416b8806011406f81110022065c0d884a5094e124c2e486110c1a00a40b58907177d124e25384a50b7e10de014835b86662aba0d8c403008a0fd40498abb06b6172430e854506be07d40d887270fe2302400441b185f20e6c0ee4197808a100c2e6842d0362065c25284a71256303c57043f5841a1d4a1cdc1af169d0d7e0b181f286b701142df820182e22f9430a41b1808a100c2e6891f085a065c5708203181228520cbc20f04c6))))) (q (q (q (ReplayFast.packedGroup 6 0xa4e1018285115a1bf4431807105d509ae5f18706844710ec373837b0b3a11a441342018d561a5c477866c83f3308c1da41ed820a066a0efc18d031607bc0a641b78b12162c1b8419b8956007c25741898bf205c61e4848682c305840f6818c82af218c379408b800a022a0a7c8df02c628a2092c067052210ec54b80b081df081411789c300ce070c00e40d58c1a183c08440c582a213d2049c5a70e1901b63598a248093158c0cd4045865a186201dc5670c29007e01d8125048a011404980a5009201b400f84c115da088c19a83af12222f5429c401f80da00ec598812501260294024855b0c2a18841228aed1326130402280c514920cdc1c980f9131a13bc28585bf0b8223445078013015e000c0948121003e14bc46385371172138c23981de818b00ec12280a502e2188416540bf8a16207a048cb831765012601d812500da01242ae82450d921b645a08b3102ad012602481250076029402280930f5200a2024c03b024a091402280c50c420cdc307806d014a024c024858707ee162c204840b005200240b486a71842299c2df85c10026093404881b703562a1c099814f124a012c2338b31082e0622048c46106ea03544ee4049807604941228045018a188419b860f00da02940498a3f030e0124233845d017e1a9c572404980760494052804500da024c51f8187076e2d0412280c50c420cdc3078b3103f2206405f81b7150e00a45bd83eb00120e84229848b01ca262c0248071048e01fc27a850b0d22293c04840bf8a8a00ec122845f08ba2ca40148009074202fc00e80ef176e0be410040ef80760914052850b01dd08060fa839a83f300ec092824500da02940228093147e061c0628621066e0e4c0ee83df16f62ca4523845d14fe000c0db8a87131607e4092803b014a0934276826283f32d045988253050a0a0c1508a4f0d210626598854f0dd50316092803b014a011404987d90c3501b6100803b024a029404987390ab6187430c81890b1610242058009018a01b439f82f3169101b601d8125014a024c39c855b0c3a186410083350aba06242058409001209ac3af82450d921b64009858701f2040c45c80f1090201b43d78253053602a42e284f302a21adc2da88c08313024c092861d0c32080407f83350aba00ec05287390ab61ea412280450676062452584670e7e12042d8800505e62ecc0fc86e70d9216741fc87050bc212ec2bc858484ef012c20a42018076049405280930c3a1ea4100426b8076049405280930e72156c30e87a90c321d9c07f81dd08120e4a062c5f70bf603145974261818e292a111cae315d90806022802883af13143a240ef8c360cd40cb80ef169504ae10180810255049601d86e70e1a140c0924197898a0574610412591521c32022c093004600ec0cb80a50ace091453281db04c2009c092804507262632092c03b014a008c01384e713710116013803b032e02942b3809314ca076c011824504c201140928a4a82af278438741258046009c2b38a650c2a1ce4199832502ae049400985c114a208020cbc70d04ee065c149407b892e01ea0cbc1d70126065a0ebc70d03ae1c6c454803b0dd209ac0ebc9af0db2024c53282230e1a0ccc0eb4261800a130c13084f683af075c35b426188120da452342238126299419989af00761ba436886af04c20e143cb409381262a3a0ebc2610b25024e152803b0446257c04980a503ae0d1c31082770d921cac36c42a58446024c0eb803b014a0d1c30e870e83af00ec05284c10ac612940eb42938e3a22a20ebc1db03ae2634529853484d700ec135427780761b9a135c4fb0dc5007e360801f0dd5088e252803b0126029411181570fb9088e049803b0dce2c7c38284bb0445099e4b3868c84b716d435b42238b3a0dec20984cd08ce2ed429b8804842b12ec33241578a16055a049c70d01261c3410a84f9094a055c284868c842b21f401d838483e712c440b40f18bf603c42fb41dd83ba11920f4c1a9097905961998165041a09420eec3df06d2292a0cfcbeb033d073e19785048363284c2808a90826304c42c641af919617f20cfc0ff0c350656201855708bd04ae13b824a821b004c05340f191aa0fba023c047132a1c7c49e40c5838a20aa049c71d161100ee01d80930e3a0432050c0c51495024e0508093080603c45768993153a2bb45a9855b0c2a2bb4260803b153211ec5f3819717ba18aa050c03b014211ec23385a707fd049630d82cb024a130c34141258c360cdc16581db08ad03be30d80ef0666058c01483df09e903be19b82cb02ad032e365870e814300ec07780f10126100c22e839d0a26032c0ca87dd012603c4077803b080611741ce85130196117c5a986190c562e1c06285590806224c214858d016e028c3f380a1042a0494095818a8197100c22e839d08be00ec559861f114a2fbc4208039004a006c1da800709860da42c682150e4a032a077c03b01de11ec27c846716ea21f41ff41978ace299430a83250c5503be01d84f901de06565ba887d0e1903be01d840301e211741ce851308be024c55986b9114a187c5c78b53087e00e40518841004a186c00d84e101de22dc1da40f180761294078810d0fba2a3c0abc56702c213c415284f481e300ec0ab409381e2024a0c3c4c30cb200a2049c03b0126055e27c810d96121c32049c4030126) (q (ReplayFast.packedGroup 6 0x39c215441588760a5c2e6438584f203ac01b8bb7070a219a208c025004e0cf2206c39d10ad0df635b86d906fa1bca1e3c2bf057203fc19f437d92da1c42108c211081a1d4a1b5c2db0c462b0a02ec05d00110d664ef874900110d3e3b78118866f069437d430b898a059c4a984f085c70e04603428195f600a2029c4c10ab6014c4c642778e1e1bcc23886e682f713bc0bd84f6848f13bc5f6869c844f13c4610856a8397081c5c540bb8176118a0d8c2db06360d620d6c6210efd05f637986a30e1e11b44a54127873a117409b819b12f20f1c29c4123949a2bdc231405380a614d2077c6010396181206bc49b11450186140861707d2186202fc28b0f0900de171820500c203bc0018005006e101c02f822f1316170c00d83810859016e013833e806f049c18080610246063407780030c3a015c10282e30362035c01e805b006e0afc0d68227003a1cdc3db83bb0782163429384d9127212a4585833702fa2cec607877707d506b610282e3057e06b400b8227803606e424387b6836306340778003040a0b8c4c5801b002e121c0d841b5860221e2091c0610c3a063449c80ef00ae08141718419024e0c0409186f90cfa0ff408781b513de1bb20dac05f045e09e4536418d81de001400180610c3a0504201841b0e92274c4c3890b0cf1049e0778003040a0b8c3cd80391276262a091c939040a06340938279045e048c2ca418d840a017c11782790de619dc42e86b6825719d4378885d0d69048e10288790ce61b8437788fd0d6209e41238ad7045a08bc4ec8c1c81df018430e8057040a0b8c09587b701de0914091822d045e01ac06b801911aa0afc42a85210a3a069429189d9001206341958c1f112a0dac2548b68833321e4379418d860209140bec939066e29dc093c1270dc21abc4758a26824f049c43c86b0824f23f443c867282470184077824502561edc30e862300ae0814171828f04f2170409182331766035c00c801711aa0afc326837d0a3a06940b684f102fa24e42d58bcf0bb61bca091c20505c6070c4ec814911c60afc1a78415000e049c07f801911aa0cfc29a8027076503be0cc812b0f6e06d4077812300c21edc0c68549078e1ae421484110b0e101420b85c10f72034c45882270df9063639b854100ce27f2091c20505c6075409488ff1316019c39b40ef80c2188c3248057040a0b8c2e185bf045a03bc008812313b215040d481d5031906d6030819902561edc30e820505c6238c15f830101fe06d411780ef134e15041de83c70806117435c848d126212bc2df8b4307ca249c004892916162d1c38841b5840a0afc07f85c3036a101420189a7133210c20dac42908560f1c49f419982561edc030820505c6006c00b81b901de10542e184030d7227442c6412b80c218743118057040a0b8c20d8a9b025623340ce81b5033208b4119800904f210742c684c306161c42095c091024606d4095806b1315018617185fb04ee018400f841b88f6050213bc2e30bf217ec1e48205000604ac347801d0c6600e44eb412b802e03944c5406185c617e42fd83c9040a2a6c0dc88cd003a024407281231315015e10282e3052226cc116822f048a018402b8415036a007409585f9079217ea095c20505c60a441178057045a26cc1228061082a048c00481b5003a188c30e812b04ee24e446d841b004606a439b83a7098e14b42a686010846176c183441b840a0334326833f10a9105610282e3082909de30e829105c626cc12286f90dda11a41028277045d04ae30e8711040a0b8c148822f00c208b44d9824500ae106c0da801d0246002430e893913b228f40d484c70e6e29ac1d3852d0a9a04ac42a8301084718242ba86068257263c09580cc8837081417188e3057e0cac06644198c461b6220bc20505c608b411787f113b2019c20acaad11c5104610282e3051e227c59f822f01de017c03385410c66033401180ff0352238a1ffc49105890fbe247882e805f00bc0f1862e82e323540b843dd94f613ca1bec58913820df449f82bf0c9a148456f43d984e2039c26383c506c615dc00e43d187020ede1e2842a8737005c24443718cf61b741b886ba87171d1401b8390870b080c13c8931119227c43ca816917f2001449542eb85d6117c23183e103d90dc638b8b1506b729d43e2434f857e0ae407f8964853b1a9414e8ba08677256c35d423f88362dbc11f43078d620c1c369433787f2212a19ac9390c010cce31d8a3b05750c9651285af0d6d0c363998ba10c0509565e486d90d46095435b430b8b560bf418585d90bb61bc2185cbc90c050be6108862885d301dc2da8862859710ec203856e852710ec31e41738a1617220a7c285091e080c0b98705052609ac373882f0dfa1304285814e84d7080c14286630886019421d8a170b9a05ec0c18249069e09ac058429385261c3c23685d5089205cc382820305960ba43fe866285d31324101844114310b2e149870f08da112410182850e8a012c03283d8852705cc3828203050a123c14982230f8e187431187110db2176c2d68605058a180418086c90a9a151c48082e313ed0a4e0b987050406123c149843b0dce20bc37e82ad89820a86285841885270a143e3894f0c3a2c2c149417382e61c44150861d054b088c20842a18e1e112428a8b4111d905ce2ef83fd091e16b4302830102e5) (ReplayFast.packedGroup 6 0xda413e41678056003c0ac8285014a007c0a085870b161024205800902d20934124808102ba1a9c2088bcd0c460b241ba415d87261cb414640f182b2003c01580a5003e05041fa81210b1a080c0784121850a007c2c484c30ab201fc125824d139613940ed897b067903c60ac802b014a003c142801f0282098c078897b02421174219827c8243048402340f182b200ac05283f504c600242c6800f050a007c0a083d70cb205742df85fb01e21e1c17887591101057659181ed08be03d44ee4159803e00ac09dc141023b00fc064cbf50d9100fe00f8710801f00ac052800f019204ec00281cb007e007c0158141023a1b6201fc40b000a000c00f814104f205641c5803f05d5056600f87950eea272c3d8413b8192003c205802b014a007c0a0813b08ba057421e815902bf0a0c4a7415d891a00ac00f8141053a129c0fb83248277032400f802b0282003c00280a502422fcc1da83df02b2142c27a81630275056646e85ad0d2504ee015801f028207dc14e8c15092a0c92090c3bd035d047638886c90cee056435b40c9801e102c01580a5003e050424586ff0c461e3c46a85fb0f661e1c3ac84631102290c2c6803500d722e418a8b2b0b5e079a01ac27f02be1dfa007c02b014a007c0a0848b001e1bfc311878f0a6e1ecc01a84f90d2616b4034c4a3055100d601580a50ab200d400f8141001e1bfc46a88810b1a102400486230bf60bbc3c787b31806122c3bf830b11b606ac099815104420802007c02b014a156401a801f0282003c03488d50bfa03642308463134a102449880091686232446b88db06062372034c01f0056050400780a50ab200d4440858d00d62e24034840911ba002446d88d7165e0cf2035c02b014a142c00f81411102163403489b9032e05742b58a66801f00d401580a5003e050408e806b1102003c08880c8823b006446a8a12801f00d401580a5003e0504440800f01930024204813a801f00d400f802b0282220403580a5001e17ec11782330b820484069400f805601ac01a8b8900560294003801f028222043a98ab1003a0e0c262800f023a0e1403488db053a2af406483cb0be21adc3d78253045204cc0a8823e81930fcc1ed80250aa901a600f80231262155201ac02b014a007c0a080350bfa1bfc064804700320e94465806b0012072c0348111851e1c8a034c01f00560294064804707420e9400484c5006a17f40a086ff1196072c3a9845b08aa00640fb838511b60ce42be80291006059c03481e0819300d400f86ff005602940a0850b01921a8c38a849e819300d42fb85c10056029428585fd003e1bfc0a081f714260bd41d283a100d600240e581d704621d4c09080eb072613dc46d80698a9a0c3438840358056029400f8537077a011c27c850b0a9223540e285fb0b8200d4311802b003e050424585b9093d011e02381110a3207e2023c3e30ad62fcc0118559080100ae23d8403019200ac4528a4d008e17f41de86b90876062c05b818d00d1062e01586b90876032431b85bf08f6011c2fe8403114a29341de85490386170c00f8987137e249c2d282470e51011e01586b90876004423d84030192229452686370b8616fc311801f0be2011c0c88987142608941d2858d001204b43a9818b092609720c8c47b0806293405b8069119606363438bba808f038c0e0822b05ed00ae064847b15de100c1ce813708ba011c23d84030192109c018839d08ba18dc09b819b07ca0fa4311801f08220f342468aef087626142e185bf016606340fb8433125216244e78519049617f401582c303221c2c3e486b48323007c0fb83250d9e29dc0c886bc831b032420c86368193074c0c6847b0806007c0fb8711070e0f0c2df80c9162601a44528aef073a031c1d5845c870f007c388840303ee2c4c1c38a2112910e1e00f87110b5a2c4c23d8403087610a40188059070e07dc0048367112a28921e1c47b08062d5a064c47b00060322034c0690c621c7a1d5c93103362d0c1f28949144224a400441f783ee007c38285d90e21091e00484c30806007c452824706d2048a064c403003e032410987490d0e24c42578a631025074e00f841b048a074c2fd843b15560f0c1d544ab853205ca01dc6190f5200ec586436b8c3a288c47a831d07920daa0ecc20b065a011430b83e917d615a454581d9097a0b04173803f0199129645d86f28543162c2c382a083ef1bcc2ef870483c3078409981bb03ed112e2b0844a86070574533417181e205c4252425f84be0c0c34c44a78dea1b3a030c4c1068e156c43f8107033601844a683e5103112962fc88cb079d079e34a86810d5e1374335413f827e079a10ac3fd0429127e34d86d1093e1a12251c48b0441127e4b386c08327064c2ac40c58712031224bc617020e185218ac4cb0dd90436086843c81ef142c39240ed8c42280a03ec20304961e7407b834e8043174424a889d0f4203bc07683150cb6191c03e8020892727c44d0877487bb0f742774189831217ea245c59d0dcd121e2488a24890310f43dc445788ae123c3794457803e2c4a1e7c5f7079e17e2229c071144d113e1f4819a889b24e43054441814a1b8445686e2825f1c0c326812f1375034e00384c501a5016e012805a886f081415f44318b0e14bc1f18532884714bc29a83bd076510761e2842c86530ca44b4441780c6))) (q (ReplayFast.packedGroup 6 0x143c50587110016116414486f30d9209ac248874680171a8c0168a0b0e220084050800b019e1bcc201858d124605fc16540cf8d46008437e83fd10710286224870f01422d04379807f88da226a005c0210876282c351802d0b161c3c37e84b909fa29c439788390a9a0ff4379800b0392084c0858008801716240058667107e2202016c70f0042143c5058711052e1bf425c84fd08761adc067807f041a082c10780090d9229c4397802d0a9a1bcc085c91d14ba209203fc6b700fe1632067c407080a00243d08301140901fe3878a0b004201fc4918a7080ff231414b82cb00fe22440bf8799019d02b63888bc910f1018600f846d0de5015e02b82e50e7a23342fb40578bf6121434740218042048c0308b13015a1b9c02b870f0236189a02bc6a30246018438881210c46015c057c3d50d9102b6351808d813e116400986f3029e255a010c123015a0d0c14b8623026610ec010858709861564165805907a1008621d809f0fba004c34685cd004202bc0308b130966042c04640af8e1e119c23686f3080610a4093855e811b04f40308b13024202bc03884350afe134a010c43b013e1a3409e80130e1e166c03081210e220054589808d0282042c01080b103f6095c3a7414186e612cc25a8467073223e42144133824602b4311870f0dce046e4f481230c46239c0308b13024207ca056c21700c21c44090859f02821b9c21d809f175a04cc35b82850416004c056807100fe156444a886308061bca056c24b015e02b45f18063023504ce03086e702661c3c36c809f0d1a1c440a682c302b225b437941598876003c23d803100c61f3a0a6c13d0b3e213a0a0c37b07f2103c2cf86d900c21c440908413162611a43798141058a1b22099c12300c2179431341238246110c373837b026627a43874133824604cc0a786f30a7a003a099c123050a12ac2e58443091601843888121175a074c11186f282470184091813304a60a6414881210e221adc2d486d90d4607ec2cf868d027a086c3878bad03a60662099c6b702461b640308711024204cc245814d0e1e12ac4b686f3001e074c29e8bac829b1adc09186d900c2286c388412386ee1b9c091837b0e1e27a4373412386ee2c7c373848b06f603dc4538a6908ce129207bc00f0ffe1bca030c01f0de6048c3878061052e088c3c2406181ee048c38784ab0026053436c868d003e1bcc03085370bf20b0c0ac86b707e21a8c11187c682b303dc091870f0bf2007c3798285088613441e7814f1196287419684e90c2d018607b801f0de60a9407b84ab002605343ee868d00c21c1425d84cf0d46255c28386e680c313042ad834710fe018424b832f0502066c1f08762829b122c2cf844312ae1a8a0a2c25b10861ada091c1230db203dc14b801f0de6088c2e541238bca112400f86f308da175409182910fe61a8a091c0f7003e04cc09186e6826710ec2e541238de611b445d40f7803e1bcc310861d0db21c3c2ea846d02461124099814f01ed04ce379870f08da175409988530bd61a8c1618291136504ce12d86f30e1e11b424786e703e6209a091c61d0e1e188436c86c9058e007c379870f08da112443841218b5a1c4208ec1070d0503de42986a281a71c44589835a8143143c04cc02b00cf007c0078b3880570264007801f03ee142c04f80a10022034c40f828f14ae2d042a2862702c203dc0c7802b05862adc387402b80560824443402b81ea051c54c8403003e0024015806711260d8422e8b4302f5019e54c840300ce109400e865907e628c207bc403003e07bc1a88a9901ea089c0bc822d109a08d40e5802b024503d62c488870ab103c63f4834b15b1034e04c809f0022142c078829501a6058c04c850b013e0044078829501a6054435180f50d6e096433b40f5803e236c35b89ff0ced034e06981de81e3026404f80110a16003c0fb80f101a601a400f837116821a8c39886d880d3142c141806881e3028404c809f02a2058c007801f03ee03c41b880f50d32286c35440f5803e003c0fb80f501e2236c07b89ff0cdd03de00f81fb047a1f2c14940f584be19ac34a82650d5903c635d833b0d2a1cc435640a18a16171c4a78295001e007c31340478806011c2328b1b15c1027e21d8299129d02660fb800f0e1e2d045f040918a160a0c1fa801100d3145c3f481bb0299011e2058005004a028201ac8db0c0500ae00f83a5008d003e015800f0e7e00d403482f30122051c14788d9046a082456a40918056003c39f806905e6024401a80a5003e050404c806b04f2080c1fa83910b1a139453c4099806a00ac034848102b101ae00f811c80d301a401a801f0056050436c87110f9a1b22034c035001e11fc39f802b014a007c0a0848b0dfe188c3c381bf0f1e01a413f828b00d501a61ae835501f2264201ac00f08fe1cfc01580a5003e050407880f70dfe188c4bd87850f0e2d5429b81b9038606fc25584f906ba0d5404f8099022a2a1401a80690b1603d409083411702297c4988a4a8243162c18f8263041a061c0044069803e1634204840b001205740998169170100d62458589006a236c03440918b1610242058091028a002207bc02b003e050438885ad10d503c600f802b02820a64142829111b62372007c00f0056029400f814102b2059c1fa80f10242004c131858d0a16058c00480f71842) (q (ReplayFast.packedGroup 6 0x3c0b8c12502cf1bcc0aac2e90d6d04d625d815480fb1c44005854d025a1ce4246800f00fa142c37e87e10de501f6096854d0e72187424b8ba700520f940ae832d0d920c8c287881900fa02f40a88bb90d1901f630e800f087a1e940b84061840601f40308321069d04b60c1801f02ce1c140c0850b0d1a060c38784f9032a1b24122812d0d6e286c36c8b5110521a8c09a87c0832b1c140c1801f0242154438784bb09f207dc5898379059a18120c1cb410e1e112408b418185fa1c4400f802c82cf1c2c38b803f12b222320a8c181176d04b604080cb81321a34007870f0e0a007c3888403112a032c06986a3176e060440586fc8197082c00f81210e220c5c13f899b025a032c26184508197054434686fd05fa13fc136408188060864040820b02b2278c23d8a9908f2246c387819d059e0afc06982df0d45020600f81210e22100c364816708ce11ec54c8479030602045bd8b1307aa032c508888483071c3c00f81210e2229742a68b1314a9059e20182190306131c0b3418388062dec2c681830a3e29344498a890701060e2018219032a167c22486a3180a060c452419583062dec2018219003e1c44005842f149a301413d83af032206540cd828314b1060e20180810432007c1ce8381153a006c4998931034d056610589e30806225410c83591236049c23186870052272c4414147828e193422f846307c200a20a3c0c70e95018617680610459048e0c1863f117a11d2069c245003e100c36c81250246225406986b68247179409186d9024a002c2c481af028e05620d7c5e50246260410b800b016e16241228403003e049421780d306ce1adc48d8753043229c20acc245080626043f6868708c610bc0f68583115d051e16982170bca02dc1a28332811f02dc1994015802a007c10b85e50159005636481fd0b36085c36c812504a60484388801502b20a0c35b8147011e2002048c2a1012106ae42c8244833f038c15e419996b606420cbc50b0f5906462ff81211759063e260820b112a214405e89c5034a1a9c3f2802915ea235a0c6c3fd093a01d421a418b92362de20c3c0c70e6906162d688fa81fb1e5c3894005800a03f40014005972e03f4002418389420c243024081898202020bfc279040605a40bf418184060fd42c684c3180905fe1248775020602120bec4ad180905ee21d89fa82cf277c1d8894d02cd05e653a87c882cf04dc0cd41618986131413d415d8c3a185a0adc0bd0b1905662cd821c82ab167c267414f803e07620a6c5ff1211051e0908254828b04040cf40538ab6014a03dc5b500f5050e06181cc828326e45b641338b5a265a075c40301d5049e1058328819b156c41b40bd880a0332004c0bd0011030e061800880b30164004403d807a0022066c407001100e601c80088087010c0044005800a0332043c005010d000e00180cc810b000c0424049804e008c0cd8048824b002c33b411791da1bca088c7190e2d035e3108778815b05f436c40418082021a055c751053d01861ae806106ad02061318219001101962eb892f0d99014e260865d00a501860e881f08043024c005c021001600c6052802d82161bca005c0210dfa01943518061005a1bcc00584b90b3e02aa005c43b01021adc01086fd0b660194351800b0db200b4379801f179200c431382390b9e055414c868c806310ec01686f3080602b400f8061004200c4007847b0e6e0164491840c805b0084085400b805a048c00540ad80c611f421540618876008437e80610e1e1ae437980ad14161c441c783fd01ad02b6030870f015a019435180810876008436c86b70d1a1bf40aa85b3047216a430e864a80c302b42f2812300ca1a8c2cd80810d6e008437e868d02aa16cc00586d90fe608e403085a8815b10ec3fb843b022210a42338081022e1c3c35c80ad0de5045e2f2811702471c3c2ea8a730237007c379411780ca1a8c2cd800b0fe61b62088c299010210ec1fb84030b961bcc05681110e1d02b6311861d0159044603286a30b3e008437e84b9010217540a24065810210ec03280b5022e046c216858b080a0444004411b810202d408b8065052210ec01086fd06e6046c2c582070b9627243c18009078a048c11a85f307b21c3c0c087048247051c0c181250039046e03282910876285c3308111028e00241b2837f082e007208bc43b0006001420382cb13920f1417140b58026255a040c43b00420a142e68081059602d43518065040610b420280090222143a05ac43b050a045c05a878514e6002a05ac1170042020421d84430dfa189c35c80b4822f110c142843b003e187444786f30e1e1b642ea806110a5042e45686fc8103008421d82850b9a110c040861d1626042c37981590be2050a085c7e10df9020601086fd0102033e00f80b5915a1bca040c0210dfa1c4404082fd0f850206010843b050a17342878a730016020436c871108921c3c1ce80cf112a02d2067c92313a201641db40b58d920c143c9887908ce2f0c37940818e22048401086fd09fa162c2038403080a107c3798381001204441c7849b00320c4c0ad882307aa258c04086c90e0a033419b400b8876008414b8a0b02421c4401684150a1e002c00c8063022e27f4058847d01ce061437987890ea9028621d85cc805b282c38880210dfa12e427e8623016a0bf4397400b8042) (ReplayFast.packedGroup 6 0x188413f8045035e1e641f48a3681df074c16e80ee80d30a5428580f100d103f61d9853081f70cb42a34027804e186a011c0230662204a062c0d90009026e28582831576058c0af835f002210ec04d80c50c1e093a060c11b0e210156201847b0f9e0304328819700a9034624188cd08f62aac06882f880e7060c2fc40539802188403980f70a1e014c1a340f78c421e2c24c816101d903be13f8799062e069c4bb40df841600dc260818f02b6150c0b481a513e503260db89bc804f009c011819a80a72f7c1f083e500a5031e2468461127102563118377012902ee4e7842e8147006c1cd409d90f21c4204ac0f70f6606fc4664083865a020c3d5407b8c3a188c388859f00f61a62049cb9d0a0901ee0e0869480f3080c0bf815a80db059c33b40478ef617e42418786800f100c01180c700f6001c03c8047040a204c083846506de1632023c079008e003c049404780f2011c03d8007012a12342fa801f11b601b43884095818e01e400f86b3008e2d6c03d84030fda1194233836f112a06b446d87110e122c5408881b880f301ec2018c110762131c09b8a99033a2e540e28844808f01ec00380c70046100c00f831b030e02ec409858900f2082c3f688e103ba119c23d847905b22d6c17d81b3012a0454023809d06aa10fc00f85bf0132028a04ec253013a0a542e280a387ba2ce204ec6b301bd025618d8187018e01e43f6847905f623840d980bb003e11ec3598b5b004a100c23288af05b2119c03d8007021206c41a98253012a011c2e180de812b027404a842c80f302ec18d818700f6001c063840301f6032409b8141074a10bc214807905b60bec00b81b313f6028c1a940c9803e01ec00380bb0bea03ec18d80c70046204c2c4818708ce11ec54c847916b61acc16c82fb03660d4c12980c9141e0a5406fc1ad01f9032607d8353003e008c06480ef04a62d6c06f40ef8eaa089a064c01f167102ee18d807b018e100c1d8813710de2a640ce82fa80f7031c03d87ed08f6238400f89bd0c760c6c05d819d01920b7c5ad82c308ce1c443f5870e80f702ec4de8403020e04141f6807b026d02ee20189bd004a098408380c7058204c40a1407b818e0aec31d83a908ee02ec00e4079800e008c2018a99035204dc2178845074a2aac07182db05fd015620181468003103c0fd859b116a0ff40f1838d10c601ec03c859b03f61e8407782370c861914000811f0ae2087c16a805483870ff442141798db205e433b41c182f219a20b0c101089d043e101816315b209d456b8a2902c208ba064c023004a043c1e3401589de005406441bb84160ab20dcc5d90c0906be1058aa6835b24d42f341a7854600120cbc3b11379065631380be828326e40a0867908c50636101827301d61d020c2cb590bed02ee4dc80e701c602ec1d88b788303001c264811882ef26e448d8463163a051a09fc13f0c0105d6090860080cb1bdc122806482ab1244379413f8c06126c183413d890a2334172820b033a24b4087882d057e10c42648039085904e64de858c825b1014215842900c61cdc554412380b210aa08ec0ff000502ae10280ab034a190419b41198a5e14cc1f183b2821f1f9415c40f991b6180207bc62305160bb41aa835d01f20d3408c40d3804e008c0cd84ea81931ce408e815c818b057c0cb816300c210f42c4809b1045028613c820302fe05ac0ad407d850a0282030c517032e058c14187e90b1209240dd8974802b0f9439c400d801a0054388807d0a9a018400f86f3024a02b40d6815480fb0054388801f0de6153400680610e1e11b409280730db2043c3e94073851625fa030c61d02ba1ce42e48497003e1bcc0cd817107ca090c27a810a80a31b9c23487f8802b17fc0928121002a1c3c00786f300a21adc03b877c80a3014400a870f024a003c379800d0f021b64248883080a304942ff8121002a1c3c00786f3001a0bf43c086d900a21a8c1ff86c909221c142a981f708de11ac09186050c6a0c04168877103ca1a32028c0150e1e003c37985ff001a1e0436c8121034d005600a86e7024a17fc03086a300a2179409080730fbe026413b4073802a1b9c09280610d46014412284710de5018609280610d6e01dc00a8073048a01d651386f280e717fc0644061801a1ee400a802f801610f200ac00b005e0bf400680150db20a2c03086b702fe02f4008878d01e20542030c1250bfe2c4c09082fd001a153403b84db02ae0e2427789290b12131404c8c050e8900be00682fd024a17fc09080150db22c4c351802f0d6e01842cd8073071210e40c280710de61e6404c8bac80e71c1417e800d0a9a13d40b187dd16a21a32017c54d04b200ba030c1250bfe04842a6825304fe1adc017c077047a031421c40158bfe005435183430bca00343138a1b0a1a1ada00ac3430bca17fc0068217015a189c06980150b910036092807d05fa17fc096800f0de6065407b802f0db2142c346800d0e0a15442a981210c460ddc27c818104fe0184351813d04d205dc0c6813e805f01f42ff8121068604b400786f303ee1244512807d0e0a154c092812d001e1bcc17e850b0d1a00341378a2700ea01cc03884910bfe04840ca84f903ee00bc09c81ff02ea15cc35141a7806e0ffc3644195825a003c1fe86f281ef1b9c245812d06f603da0c1c8d5031101f603e8181825a)))) (q (q (ReplayFast.packedGroup 6 0x1c445ad807e807b00c419b873d002a23dc5de4031800a1bcc1808003006200d449c871111b61f5a018c03d125a0ac42638031000a1bcc001870f0baa011429a854d00460cc438888db027d011601e80050de60c041d68b370006236c388870f0baa013a01ec031002a001418080ad017a04e426086f3028e00d630e8056806300c418e871115721c3c33880050de624b426383ad056214cc29b859700fd00c600186b7000a2ae418d80bd002a26f40188b79006a022421d8381124100d605e80890876107403e403186020164351853b0ced0056102892d002a0b5c5cf8337007a05f200ac0050de600dc38785d50602000c00a8587017a0cdc17080ab0a9a008c19880350e210056102892d0006072443b817d16f2040c00a802300620674153898a806310dc2988a891381008e2258964802b14ac21b89c107760ee421740058806072400284030ce22d341d784791532119416d819d0eba0afc2c48be6800b001c00f800300b60cfc4b280050fda001c0cd4005803e1c4420181c900aa1c3c2e884671532297409785970ff9000e10580150006007c2018711000a24b40ac821908f62a6448d870f0c7617443de40058006032c00a4003841601741968003050628f45b9824b0046204c002801701b207a2011c6f300461c3c02e832d0416000c141824b002a2dcc4968b970f560b0c2cb846d10b5009e2cb85ea8047017419680030ee2005430e80570235000e02e832d002a082c0138003006218740ae813b119a015c1f4802305ca073c0144031802a000c05e802700ba0cb4078820b014600c4073804913e21e5400282c103aa05bc3a0881280630cb410584bd0f56036c002825103aa05bc3a081a88007009c02e832d01e2005410580d1014600c4049804500921eac0a280db0005012607382fe808b0174196820b13e202ec3ca403191ca13240d2876a804f017419680f104160244013804501f6239423b81a50896036457a8795177a00c2022c01500ba082c013892d01220cb407880bd02b601f43a08885011e10bc02489d102de0c4c041402780ba0cb400a820b010a056c02280bd004e2e5c4c28367012d009e160863b1026233c013404580ba0054105815b017a024419680f10f2a092c142808f00ca10bc2e18367008a185c0a1844e810b0174048832d0416024c042825102ca23c451c80d9028a000a042c05d065a082c05d8a1d050a02145f58105158d02ee09480c511e1024e02e86f30e1e17541058169143a0a1404182c30b2e2c1a048c32d002a18740ae813b0282015c2b2844f03da235c2fa405d82621c3c00a805d0de6037c00681330e2101f605e843b024501d604f809080bb04c438786f30e22176c00a820b023e01744668b9b1201017600a81310e1e082c0a4811f125a056c05e80750f9e17f402e80ba80eb005403e81310e1e0524105811f00ae16fc2e1843b00221c4404989c700e201d2049c0ef006e28f40a7407d82621c3c08f801500fa0a0c2e581310e1e0524105815b0de61c442ed8093090617bc4e8813c81270054105892d147a02f4215827b02c101f6098870f0292005405e80ef006e1bcc38885db0416052c287807d023e24b404988cd085602dc13d812702c32e6c564409385ca150c0ce81c7012607d20a4c01502621c3c37987110bb6052406f8a21001a0c440ba41498de61c442ed8b0b12722ad45d441318262165c379846d04fe1e6418b87110bb6005410581ad125a17ac16188e5172e25da098c5e50de61c4400a81550db2189c2368443106219da00ac137002a00340fb82450262046c388893916fd04c600a82450416043c098861d065a185c09d8023089d04ee30e8044821f0914108401582920584087801502761c4200ac4c10ab6005209dc245006e04ec3798163050a1d5a0b1c20b08a6092a087c4c102c20cac3418c210486043a0b0c1610416058c0c284c1048a1bcc0b383470e2206040bb84e91306289a0c0c905031105de555873d0eb214b20b3c2450de60c04196809c82c70914379820b0c3a17043888453036a092a0b0c13b0a1d053e17281bd13d9051e0a38710827704ec0a4c2450059051e2ed89b4828318740c2811a82770a0c12281bb02c62874098c1310e2104de38780210dcd04c600681330de503be31180ee824310a40bd842e823f003c08d8939161615ea08dc61d029d037e0dd80de822b1324503410780ae17bc08341118bfa041e3dd819d1199040616b8205046608bc143814881a3121406840238202008a062c0c50581035e00387f5137a246c1608687034600a202ac05708f601544de817680bf10f402f405588f601542f887f4817f080c3a04065811e10ac21683c50912036c3a64031834a23941898180804300840188043803e05c2010c021081e10f401880d708ae11cc019c12510621b62018c0310066041c2f2840f08e61c4403280bf0332044413f81af09ca13a40b48799048a1bcc2cc889500860db451588ec82231c4420781070bca11cc03280bf033209140564033881e041c2f281110c4e00ca088c107081e09fc087c02f0b9902fe2f2828302e6189c4c486ca80cb041c2f2803100ca02fc0ca8ad90a160d240874065881e1794018810708ae019413c82030e220484005860502fe0c041c587948063103c0184107820e1bcc2cc83d2820f103c09d40f181da) (q (ReplayFast.packedGroup 6 0x1d0c095866903f6054a009c0050dce0084387861d0076123408780d306d6000401b82450de6122c00186b702da01cc173823b002a004c40a804b002e02a405385c50b6a03cc1c483dd09ea064c2274017891a0fec0388864802b08ec14d894700de04342e540058dce008438782450002001431182dd00e5002600081f7090d00060008003048a05c2002c24500060df2000c003002a153400084030de6001455c80350e22236c2ed813e800b001400080bd11ca1c3c20186f30baa0b0c0048537089217a2004c005000202f4387845708061bcc2ea847701660fdc4e2839f088d000600a854d000a072400b8019137a04e4004891b01861304293844b057200043888003160624e400d84830631006e5558488800300540e480170032030c22587110072000c35b807d085e0e0400d8001020205e2000c1c9003201f400b813912360054061844b12721bcc38885db00061304581854d0d6e000455c813e80031c44000870e8033005c002892d098e0adc00c853306c600744ce804c803b005c49682b7098e00642998363074e0e7c0e48023040a02cc09086f308ce122401a87111272176c2224019802e24b415b8205000a14dc00c899d07921cdc5ad870f08ce122444d803e803314dc00c8737125a08145ad81c9002a0124003844f06b1006600a851b002e1534001865101721bcc225871111b624e443a4017802a0014013892d040a005c28e82bd038a09c439e801906fe152a00cc42f0852038c0bd4017800a0054013892d0392005c0148019085a10bc018802500ad00661bf8019003900c601186f30e1e175422b8003125a00542a6842109120e9c06483e7072e156c0224029800a00540138017125a081400589fa8047008c39d40258be623340ce82bc802f001400a8027125a081426381c90006005c07180e500c6037415e80d70bfa01040d18529004a1094018870f08ae1bcc2ea854d008900960028015004e24b406483e7072e00a42ad803c802f001400a8027002e0d8c294899d085d005e0028015004e24b410284c7039214cc01182ab002e009401a80cd089615841cb81b7084203a408980ac804b000c0028015004e131c00b843b0082072429980230de624b41558b65040a1adc46d84a9127200942fe870f0e2210ec000c001144d009621080e1019204243b240178392001400a8027098e14cc01186f3002e24b4102854d000610ac46680e10e1e115c2ea80250062011607c87108063033422580d50b96171c2878295015900964968205098e0054001808b010e00940828031180202b2018c4570a9a00c42e680b10026142c2b6403191b61c4414b814c804f26f44248138803316244de83631729005600a8027055608140028547004600640188111015900c600a8537000a151c01180450062012608b870e8063009c00a852300320adc15580050a8e008c37980030061011600a8027055626f4102800500062d6c02b810700f610ec096403182ba041c063871111b6012200cc015004e0adc4de82050b1200142a38023034602f40018ab901da12a4018843b008201144fd801901ba042401483ad1231011600180270b1200142a380bd002a067401189bd006210ec02080ed09520adc0d18045085e013c29683a7075a00740d08028809f00142a380bd008a10bc00a819d15722072022c027137a2ae448e403195722474214892107920eec2964027800a151c0138031002a000c0ad84c10a56008c3798b03008a057455c8711018e01262ed8a24808b00142a380150046056c260892d006212dc05e804916f205f402283328003175403b80010cd1012622b80050a8e005401186f302b613040388003160621b2013c00500620aec1618547002a008c379819d08ce233438785d5004d0116387800316061bcc00286b70e6a2d6c2ea81c30d4500f6254810880630054002854702b61304295892d0046068c0ce800900720abc061801d131600a401e88cd078200c201ec0050a8e056c26080bd125a00e400a819d00120074157898b0346030c014852b0a42008c2fe842f077e00c61ca83eb095203b40564023834606740038abf153200a41f0868717a60adc4f14015800a151c00a80230b122bac4de4023925a246c1604015800a151c00a8023125a00e41604023804600540028547017a162410289bd0a6a0d8c214843b13f602dc0cf4023802a00144ce803100461cdc24440238a8e1eec29789c115560b6c2c484c700720cca00ac023002a00c61e483bb0a6100560028023133a0052011c0050a8e02f40224015800a151c05e801502722a0c48e8489085d0056002801d0a8e02f42c4890109120112002c003000a0acc15a80ff125a005405e891b007200240188023008a00f401a87370906016c07e403d800a0ad400a80bd056624b401c815b000603fc0188023008a002448d803d09120e8c5448530808b0c9c217403d8062000c00282b3125a005448d870f02b6130459b87110b5605544f54031800a0acc00a892d12361bcc180831d0139005600282b3125a0ad40e484c90806047400c8119002a2ae447b4015800a0ad40e48403056624b4264811d0032046407f80030046108c02d803511ed00161808003000a1bcc01881c9034a005408a84310a9a2cdc38888db0bb6113200ac00500620cdc00a86f30a6e1cf4387803d063a) (ReplayFast.packedGroup 4 0x1bcc002810a800f115c00080050e222c2c0574005800a001c37984570dce11a401940078016001a007c5ad00021b2422b895c800f007c00387110b5a115c00086c900262574075800e8027001400386270ca9003e05f800e800f1c442d6845700021b2413c895c800b001400f87110b5a100c00084570d92001c05f895c800f007c3888001001a003c4074005811a001c2d685b50e221adc046817f017a00140a8400782ae01c40b88ad701410016285828302e6004404d860d00c1000e57887108003000400380990de600140018b030d6e115c0098124800f00143448001001a001c45880030d6e201c34640078dfa001600280070a6e00040fb80030d6e24d4387800f0bf20034379861d0e22124452d40058002001c49a870f0a6e001455584830bee000c35b861d0e2216bc0fb800d001e21cc379401380ee21b2003c00700260004004c7dd0d461c1409a868c800f000c0028205000207dc35b800701ee0b5c145871101ea16bc00681ab0669001e0018013000a02d410280090de6100c00381ab1442090426180890315002600a80030d6e1c442d78008802b004c0018005016a007c001806c802700140008003013e00ac03640058dce008438780050c3a00ec2468013095600843878037048a122c00081f700061adc37983fb0b6a))) (q (q (ReplayFast.packedGroup 3 0x5e0048136802b001c00289ab0012005414b8756802b0014004802f111d00260038005001226ac03a8711001f003c35b4009800a0004351859f03221c4431080151572011c29b8008802b0004005830e801f115c0074007805a001c22b801f0e22029400080811749001e033802c800b00140038710801f00045744005800a003a009c0010d92178c2ee80c0800f010c002c007000a110400286fd000e001405283ef0de500160058007087a057c0028013003e0144379401389160014001c00100061b22003c00700021b2436c8811019e1c42003c0070dfa001403a40078db20014351800104ce1b22002c007003e) (ReplayFast.packedGroup 2 0x3400586f3000a004c310871111b621ca00ac17f002a01a43c7401580060024003808d0141002e00484030006005c101800b002a163200bc00100d500560038009000a000c145809902d5002e0018009000e02340c680048013002c00280030dce008402f870e8007001400b8007001200540f5848b0005)) (q (ReplayFast.packedGroup 1 0x2400080070982000c04680788003000c0048007011a00440028015001a1adc000800b0de61b24009870508920852009c0030012001404a8772801b) (ReplayFast.packedGroup 0 0x169c38680050006001c00080090e2226ac0294009801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1890658 : (runProg 6 (evenMask 217) (s1890658,get4 s1890658 0) p1890658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h56 h64 h100 h107 h112 h114 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u36 := (R (R (R Z4109 u56 56) u100 100) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have u50 := (R (R (R Z4149 u56 56) u114 114) u120 120)
  have u44 := (R u48 (R u43 (R u36 Z2228 36) 43) 48)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s1890658 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z1229 57),(R u57 (R u43 Z2080 43) 57),(R (R Z3232 u64 64) u191 191)⟩,⟨Z506,Z1409,Z2365,Z4033⟩,⟨(R u71 Z727 71),Z1534,(R u36 Z2657 36),Z4156⟩,⟨Z992,(R (R (R Z1742 u66 66) u100 100) u114 114),(R u57 Z2927 57),Z992⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1294 u154 154),Z2154,Z3297⟩,⟨Z568,(R Z1451 u157 157),Z2398,Z4058⟩,⟨(R u65 Z821 65),Z1566,Z2733,(R u65 Z821 65)⟩,⟨Z1043,Z1880,(R u57 Z2956 57),Z1043⟩⟩,⟨⟨(R u65 Z408 65),Z1350,Z2276,Z3384⟩,⟨Z616,(R Z1480 u125 125),(R u121 Z2525 121),Z4079⟩,⟨Z872,Z1586,Z2787,Z872⟩,⟨(R u70 Z1100 70),(R u70 Z1946 70),Z3096,(R u70 Z1100 70)⟩⟩,⟨⟨Z459,Z1382,(R Z2326 u125 125),Z3824⟩,⟨(R u70 Z674 70),Z1513,Z2621,Z4114⟩,⟨Z931,(R u65 Z1670 65),Z2846,Z931⟩,⟨Z1158,(R u71 Z1999 71),(R u57 Z3123 57),Z1158⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z1252 121),(R u121 Z2107 121),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z525 u67 67) u107 107),Z1413,(R Z2379 u112 112),Z4042⟩,⟨Z735,Z1544,(R u36 Z2667 36),Z4160⟩,⟨Z1000,Z1746,(R u121 Z2943 121),Z1000⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1306,(R Z2164 u122 122),(R (R Z3315 u112 112) u120 120)⟩,⟨Z575,Z1457,(R (R Z2429 u107 107) u112 112),Z4062⟩,⟨(R u65 Z830 65),Z1571,Z2742,(R u65 Z830 65)⟩,⟨(R Z1053 u69 69),Z1886,(R u57 Z3003 57),(R Z1053 u69 69)⟩⟩,⟨⟨Z417,(R Z1370 u123 123),Z2303,Z3413⟩,⟨Z625,Z1486,(R u121 Z2532 121),(R (R Z4086 u56 56) u120 120)⟩,⟨(R (R Z894 u66 66) u114 114),Z1617,(R (R Z2802 u114 114) u120 120),(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1124 7),(R u70 Z1951 70),(R (R Z3100 u122 122) u123 123),(R u7 Z1124 7)⟩⟩,⟨⟨(R Z468 u66 66),Z1389,(R u48 Z2330 48),Z4016⟩,⟨Z682,Z1518,Z2627,Z4120⟩,⟨Z939,(R u65 Z1679 65),(R Z2855 u120 120),Z939⟩,⟨Z1190,(R u71 Z2004 71),(R (R Z3180 u64 64) u190 190),Z1190⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u121 Z1260 121),Z2135,Z3247⟩,⟨(R (R Z550 u44 44) u140 140),Z1417,(R u48 Z2385 48),Z4046⟩,⟨(R Z760 u8 8),Z1549,(R (R Z2697 u100 100) u114 114),(R (R Z4164 u56 56) u120 120)⟩,⟨Z1022,Z1784,(R u57 (R u50 Z2948 50) 57),Z1022⟩⟩,⟨⟨(R u1 Z377 1),(R Z1319 u122 122),(R Z2169 u122 122),Z3320⟩,⟨Z579,Z1465,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z4068⟩,⟨(R u65 Z837 65),Z1576,(R Z2750 u125 125),(R u65 Z837 65)⟩,⟨Z1057,Z1895,(R u57 (R u43 Z3013 43) 57),Z1057⟩⟩,⟨⟨Z437,(R Z1374 u123 123),Z2309,Z3446⟩,⟨(R Z631 u69 69),Z1492,(R (R u50 Z2564 50) u178 178),Z4091⟩,⟨Z898,Z1628,Z2820,Z898⟩,⟨(R u71 Z1144 71),(R u7 Z1967 7),(R u57 Z3106 57),(R u71 Z1144 71)⟩⟩,⟨⟨Z474,Z1393,Z2335,Z4021⟩,⟨(R u7 Z700 7),Z1523,(R Z2642 u123 123),Z4135⟩,⟨(R Z950 u67 67),Z1687,(R u57 Z2916 57),(R Z950 u67 67)⟩,⟨(R (R Z1212 u72 72) u120 120),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3199,(R (R Z1212 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1281,(R (R Z2141 u44 44) u170 170),(R (R Z3260 u123 123) u125 125)⟩,⟨Z560,Z1421,(R u48 Z2392 48),Z4050⟩,⟨(R (R Z787 u72 72) u112 112),Z1562,Z2710,(R (R Z787 u72 72) u112 112)⟩,⟨Z1035,(R u36 Z1800 36),(R u57 Z2952 57),Z1035⟩⟩,⟨⟨(R u65 Z399 65),(R Z1344 u155 155),(R (R (R u43 Z2195 43) u44 44) u171 171),Z3375⟩,⟨Z609,(R Z1476 u125 125),(R u57 (R u50 Z2490 50) 57),Z4074⟩,⟨(R u50 Z849 50),Z1582,(R u50 Z2758 50),(R u50 Z849 50)⟩,⟨(R u70 Z1093 70),(R u70 Z1938 70),(R (R (R Z3073 u44 44) u64 64) u188 188),(R u70 Z1093 70)⟩⟩,⟨⟨Z451,Z1378,Z2317,Z3545⟩,⟨(R u70 Z667 70),Z1509,Z2594,(R (R Z4098 u56 56) u120 120)⟩,⟨Z916,Z1637,(R Z2829 u56 56),Z916⟩,⟨(R u71 Z1152 71),(R u71 Z1991 71),(R u57 Z3116 57),(R u71 Z1152 71)⟩⟩,⟨⟨(R u43 Z490 43),Z1405,Z2360,Z4029⟩,⟨(R u71 Z720 71),Z1529,Z2647,Z4139⟩,⟨Z978,(R u50 (R u36 Z1705 36) 50),(R u57 Z2921 57),Z978⟩,⟨Z1216,(R u57 (R u43 Z2067 43) 57),(R (R Z3206 u122 122) u125 125),Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z1246 121),(R u121 Z2096 121),(R (R Z3233 u64 64) u191 191)⟩,⟨Z512,Z1410,Z2372,Z4035⟩,⟨(R u71 Z729 71),Z1535,(R u50 (R u36 Z2661 36) 50),Z4157⟩,⟨Z993,(R (R (R Z1743 u66 66) u100 100) u114 114),(R u57 Z2928 57),Z993⟩⟩,⟨⟨(R u71 Z311 71),Z1298,Z2156,Z3303⟩,⟨Z569,(R Z1453 u157 157),(R u43 Z2399 43),(R (R Z4059 u56 56) u120 120)⟩,⟨(R u65 Z824 65),Z1567,Z2736,(R u65 Z824 65)⟩,⟨Z1045,Z1881,(R u57 Z3000 57),Z1045⟩⟩,⟨⟨(R u65 Z409 65),Z1353,(R Z2299 u173 173),Z3385⟩,⟨Z618,Z1481,(R u121 Z2528 121),Z4081⟩,⟨Z873,Z1587,Z2788,Z873⟩,⟨(R u70 Z1102 70),(R u70 Z1947 70),Z3097,(R u70 Z1102 70)⟩⟩,⟨⟨Z460,Z1386,(R Z2327 u125 125),Z3854⟩,⟨(R u70 Z676 70),Z1514,Z2623,Z4117⟩,⟨Z933,(R u65 Z1673 65),Z2847,Z933⟩,⟨Z1163,(R u71 Z2000 71),(R u57 Z3124 57),Z1163⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z1255 121),(R u121 Z2109 121),(R Z3237 u191 191)⟩,⟨(R (R Z526 u67 67) u107 107),Z1414,(R Z2381 u112 112),Z4043⟩,⟨Z739,Z1545,Z2682,Z4161⟩,⟨Z1001,(R u43 (R u36 Z1748 36) 43),(R u121 Z2944 121),Z1001⟩⟩,⟨⟨Z368,Z1312,(R Z2166 u122 122),(R (R Z3316 u112 112) u120 120)⟩,⟨Z576,Z1459,(R (R Z2430 u107 107) u112 112),Z4063⟩,⟨(R u65 Z832 65),Z1572,Z2745,(R u65 Z832 65)⟩,⟨(R Z1054 u69 69),Z1889,(R u57 Z3010 57),(R Z1054 u69 69)⟩⟩,⟨⟨Z421,(R Z1371 u123 123),Z2304,Z3415⟩,⟨(R Z627 u69 69),Z1488,(R Z2537 u114 114),Z4087⟩,⟨(R (R Z895 u66 66) u114 114),Z1622,(R (R Z2805 u114 114) u120 120),(R (R Z895 u66 66) u114 114)⟩,⟨(R u7 Z1130 7),Z1952,(R (R Z3101 u122 122) u123 123),(R u7 Z1130 7)⟩⟩,⟨⟨(R Z469 u66 66),Z1390,(R u48 Z2331 48),Z4017⟩,⟨(R u7 Z691 7),Z1519,Z2630,Z4121⟩,⟨Z942,(R u65 Z1681 65),(R Z2856 u120 120),Z942⟩,⟨Z1191,Z2005,(R (R Z3181 u64 64) u190 190),Z1191⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u121 Z1261 121),(R (R Z2138 u44 44) u170 170),Z3257⟩,⟨(R (R Z553 u44 44) u140 140),Z1418,(R u48 (R u43 Z2387 43) 48),Z4047⟩,⟨Z768,Z1550,(R (R (R Z2699 u100 100) u114 114) u120 120),Z4165⟩,⟨(R Z1027 u5 5),(R (R (R Z1794 u67 67) u100 100) u107 107),(R u57 Z2949 57),(R Z1027 u5 5)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1320 u122 122),(R (R (R u43 Z2191 43) u44 44) u171 171),Z3321⟩,⟨Z580,Z1466,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z4071⟩,⟨Z840,Z1578,(R Z2751 u125 125),Z840⟩,⟨(R u70 Z1086 70),(R Z1900 u69 69),(R u57 Z3014 57),(R u70 Z1086 70)⟩⟩,⟨⟨Z440,Z1375,Z2311,Z3470⟩,⟨(R u6 Z635 6),Z1494,(R (R u50 Z2565 50) u178 178),Z4093⟩,⟨Z900,Z1634,Z2821,Z900⟩,⟨(R u71 Z1146 71),(R u7 Z1968 7),(R u57 Z3110 57),(R u71 Z1146 71)⟩⟩,⟨⟨(R u43 Z478 43),Z1402,(R u48 Z2341 48),Z4023⟩,⟨(R u7 Z703 7),Z1525,(R Z2644 u123 123),(R (R Z4136 u56 56) u120 120)⟩,⟨(R Z973 u148 148),Z1693,(R u57 Z2917 57),(R Z973 u148 148)⟩,⟨(R (R Z1213 u72 72) u120 120),(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z3200,(R (R Z1213 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1291 u154 154),(R (R Z2143 u44 44) u170 170),(R (R Z3263 u123 123) u125 125)⟩,⟨Z562,Z1422,(R u43 Z2394 43),Z4052⟩,⟨(R (R Z789 u72 72) u112 112),Z1563,Z2729,(R (R Z789 u72 72) u112 112)⟩,⟨Z1037,(R (R (R u36 Z1823 36) u44 44) u164 164),(R u57 Z2953 57),Z1037⟩⟩,⟨⟨(R u65 Z402 65),(R Z1345 u155 155),Z2265,Z3376⟩,⟨Z610,(R Z1477 u125 125),(R u57 (R u50 Z2493 50) 57),Z4075⟩,⟨Z856,Z1583,(R u50 Z2760 50),Z856⟩,⟨(R u70 Z1095 70),(R u70 Z1940 70),(R (R Z3074 u64 64) u188 188),(R u70 Z1095 70)⟩⟩,⟨⟨Z453,Z1379,Z2320,Z3611⟩,⟨(R u70 Z668 70),Z1510,(R Z2615 u179 179),Z4099⟩,⟨Z926,Z1638,Z2843,Z926⟩,⟨(R u71 Z1153 71),(R u71 Z1993 71),(R u57 Z3117 57),(R u71 Z1153 71)⟩⟩,⟨⟨(R u43 Z493 43),Z1406,Z2361,Z4030⟩,⟨(R u71 Z721 71),Z1530,(R u50 Z2649 50),Z4153⟩,⟨Z981,(R u50 (R u36 Z1707 36) 50),(R u57 Z2924 57),Z981⟩,⟨(R u57 Z1220 57),(R u57 Z2070 57),(R (R Z3207 u122 122) u125 125),(R u57 Z1220 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z1249 121),(R u121 Z2098 121),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z522 u67 67) u107 107),Z1411,Z2374,Z4037⟩,⟨(R u71 Z730 71),Z1538,(R u50 Z2662 50),(R (R Z4158 u56 56) u120 120)⟩,⟨Z996,(R (R Z1744 u66 66) u114 114),(R (R u57 Z2929 57) u185 185),Z996⟩⟩,⟨⟨(R u71 Z312 71),Z1301,Z2158,(R (R Z3311 u112 112) u120 120)⟩,⟨Z571,Z1455,Z2422,Z4060⟩,⟨(R u65 Z826 65),Z1569,Z2738,(R u65 Z826 65)⟩,⟨Z1048,Z1883,(R u57 Z3001 57),Z1048⟩⟩,⟨⟨(R u65 Z411 65),Z1359,(R Z2300 u173 173),Z3386⟩,⟨Z619,Z1482,(R u121 Z2529 121),Z4084⟩,⟨Z876,(R (R Z1610 u64 64) u160 160),(R (R Z2800 u114 114) u120 120),Z876⟩,⟨(R u70 Z1103 70),(R u70 Z1949 70),Z3098,(R u70 Z1103 70)⟩⟩,⟨⟨Z463,Z1387,(R Z2328 u125 125),Z3866⟩,⟨(R u70 Z677 70),Z1516,Z2624,Z4118⟩,⟨Z935,(R u65 Z1675 65),Z2849,Z935⟩,⟨Z1174,(R u71 Z2002 71),Z3158,Z1174⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u121 Z1257 121),(R Z2112 u107 107),Z3245⟩,⟨Z527,Z1415,Z2382,(R (R Z4044 u56 56) u120 120)⟩,⟨(R u48 Z752 48),Z1546,(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R Z4162 u56 56) u120 120)⟩,⟨Z1002,(R u43 (R u36 Z1751 36) 43),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1002⟩⟩,⟨⟨(R u1 Z370 1),(R Z1317 u122 122),(R Z2167 u122 122),Z3317⟩,⟨Z577,Z1460,(R (R Z2431 u107 107) u112 112),Z4064⟩,⟨(R u65 Z834 65),Z1573,(R Z2747 u125 125),(R u65 Z834 65)⟩,⟨(R Z1055 u69 69),Z1890,(R u57 (R u43 Z3011 43) 57),(R Z1055 u69 69)⟩⟩,⟨⟨Z424,(R Z1372 u123 123),Z2306,Z3427⟩,⟨(R Z628 u69 69),Z1490,(R (R u50 Z2562 50) u178 178),Z4088⟩,⟨(R (R Z896 u66 66) u114 114),Z1623,Z2806,(R (R Z896 u66 66) u114 114)⟩,⟨(R u71 Z1139 71),Z1958,(R (R Z3102 u122 122) u123 123),(R u71 Z1139 71)⟩⟩,⟨⟨(R Z472 u66 66),Z1391,(R u48 Z2332 48),Z4018⟩,⟨(R u7 Z694 7),Z1520,Z2636,Z4122⟩,⟨(R Z945 u67 67),(R u65 Z1684 65),(R Z2857 u120 120),(R Z945 u67 67)⟩,⟨Z1194,(R u48 (R u36 Z2016 36) 48),(R (R Z3184 u64 64) u190 190),Z1194⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1263,(R (R Z2139 u44 44) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨Z556,Z1419,(R u48 (R u43 Z2388 43) 48),Z4048⟩,⟨Z771,Z1555,Z2700,Z4166⟩,⟨Z1032,(R (R (R Z1796 u67 67) u100 100) u107 107),(R u57 Z2950 57),Z1032⟩⟩,⟨⟨(R u1 Z383 1),(R Z1321 u122 122),(R (R (R u43 Z2193 43) u44 44) u171 171),Z3372⟩,⟨(R Z601 u5 5),Z1468,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z4072⟩,⟨Z845,Z1579,(R Z2752 u125 125),Z845⟩,⟨(R u70 Z1089 70),(R Z1901 u69 69),(R u57 (R u43 Z3015 43) 57),(R u70 Z1089 70)⟩⟩,⟨⟨(R Z443 u2 2),Z1376,Z2313,Z3472⟩,⟨(R u70 Z661 70),Z1500,(R (R u50 Z2566 50) u178 178),Z4096⟩,⟨Z907,Z1635,Z2823,Z907⟩,⟨(R u71 Z1148 71),(R u7 Z1977 7),(R u57 Z3111 57),(R u71 Z1148 71)⟩⟩,⟨⟨(R u43 Z481 43),Z1403,(R u48 Z2343 48),Z4027⟩,⟨(R u71 Z714 71),Z1526,(R Z2645 u123 123),Z4137⟩,⟨(R Z975 u148 148),(R u50 (R u36 Z1696 36) 50),(R u57 Z2919 57),(R Z975 u148 148)⟩,⟨(R (R Z1214 u72 72) u120 120),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z3204,(R (R Z1214 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1292 u154 154),Z2150,Z3291⟩,⟨Z563,Z1428,(R u43 Z2395 43),Z4054⟩,⟨(R (R Z791 u72 72) u112 112),Z1564,Z2730,(R (R Z791 u72 72) u112 112)⟩,⟨Z1039,(R (R (R u36 Z1824 36) u44 44) u164 164),(R u57 (R u50 Z2954 50) 57),Z1039⟩⟩,⟨⟨(R u65 Z403 65),(R Z1346 u155 155),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3378⟩,⟨Z612,(R Z1478 u125 125),(R u57 (R u50 Z2497 50) 57),Z4076⟩,⟨(R u50 Z860 50),Z1584,(R u50 Z2770 50),(R u50 Z860 50)⟩,⟨(R u70 Z1097 70),(R u70 Z1941 70),(R (R (R Z3075 u44 44) u64 64) u188 188),(R u70 Z1097 70)⟩⟩,⟨⟨Z454,Z1380,(R Z2323 u125 125),Z3756⟩,⟨(R u70 Z670 70),Z1511,(R Z2616 u179 179),Z4100⟩,⟨Z928,Z1639,Z2844,Z928⟩,⟨(R u71 Z1155 71),(R u71 Z1994 71),(R u57 Z3118 57),(R u71 Z1155 71)⟩⟩,⟨⟨(R Z495 u3 3),Z1407,Z2362,Z4031⟩,⟨(R u71 Z723 71),Z1531,(R u50 (R u36 Z2650 36) 50),(R (R Z4154 u56 56) u120 120)⟩,⟨Z986,(R u50 Z1710 50),(R u57 Z2925 57),Z986⟩,⟨(R u57 Z1223 57),(R u57 (R u43 Z2076 43) 57),(R (R Z3209 u122 122) u125 125),(R u57 Z1223 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z1251 121),(R u121 Z2100 121),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z524 u67 67) u107 107),Z1412,(R Z2377 u112 112),Z4039⟩,⟨(R u71 Z732 71),Z1541,(R u50 (R u36 Z2663 36) 50),Z4159⟩,⟨Z998,(R (R (R Z1745 u66 66) u100 100) u114 114),(R u121 Z2942 121),Z998⟩⟩,⟨⟨(R u71 Z313 71),Z1303,Z2161,(R (R Z3314 u112 112) u120 120)⟩,⟨Z574,Z1456,Z2424,Z4061⟩,⟨(R u65 Z828 65),Z1570,Z2739,(R u65 Z828 65)⟩,⟨(R Z1051 u69 69),Z1884,(R u57 (R u43 Z3002 43) 57),(R Z1051 u69 69)⟩⟩,⟨⟨(R u65 Z412 65),Z1365,(R Z2302 u173 173),Z3388⟩,⟨Z622,Z1485,(R u121 Z2531 121),Z4085⟩,⟨Z882,(R (R Z1613 u64 64) u160 160),(R (R Z2801 u114 114) u120 120),Z882⟩,⟨Z1105,(R u70 Z1950 70),(R (R Z3099 u122 122) u123 123),Z1105⟩⟩,⟨⟨Z466,Z1388,Z2329,Z3868⟩,⟨(R u70 Z679 70),Z1517,Z2626,(R (R Z4119 u56 56) u120 120)⟩,⟨Z937,(R u65 Z1676 65),Z2850,Z937⟩,⟨(R (R Z1187 u8 8) u56 56),(R u71 Z2003 71),(R (R Z3179 u64 64) u190 190),(R (R Z1187 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z1258 121),Z2117,Z3246⟩,⟨Z528,Z1416,(R u48 (R u43 Z2383 43) 48),Z4045⟩,⟨(R u48 Z758 48),Z1547,(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R Z4163 u56 56) u120 120)⟩,⟨Z1003,(R u43 (R u36 Z1754 36) 43),(R u57 Z2947 57),Z1003⟩⟩,⟨⟨(R u1 Z373 1),(R Z1318 u122 122),(R Z2168 u122 122),Z3319⟩,⟨Z578,Z1462,(R (R Z2433 u107 107) u112 112),Z4066⟩,⟨(R u65 Z835 65),Z1575,(R Z2748 u125 125),(R u65 Z835 65)⟩,⟨(R Z1056 u69 69),Z1892,(R u57 Z3012 57),(R Z1056 u69 69)⟩⟩,⟨⟨Z431,(R Z1373 u123 123),Z2307,Z3428⟩,⟨(R Z630 u69 69),Z1491,(R (R u50 Z2563 50) u178 178),Z4089⟩,⟨(R (R Z897 u66 66) u114 114),Z1626,Z2817,(R (R Z897 u66 66) u114 114)⟩,⟨(R u71 Z1142 71),(R u7 Z1965 7),(R Z3104 u122 122),(R u71 Z1142 71)⟩⟩,⟨⟨(R Z473 u66 66),Z1392,(R u48 Z2333 48),Z4019⟩,⟨(R u7 Z695 7),Z1522,(R Z2641 u123 123),Z4134⟩,⟨(R Z947 u67 67),(R u65 Z1685 65),(R u57 Z2914 57),(R Z947 u67 67)⟩,⟨Z1200,(R u48 (R u36 Z2022 36) 48),Z3198,Z1200⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1269,(R (R Z2140 u44 44) u170 170),(R (R Z3259 u123 123) u125 125)⟩,⟨Z557,Z1420,(R u48 (R u43 Z2389 43) 48),Z4049⟩,⟨Z777,Z1561,Z2707,Z4167⟩,⟨Z1034,(R (R (R Z1797 u67 67) u100 100) u107 107),(R u57 (R u50 Z2951 50) 57),Z1034⟩⟩,⟨⟨(R u65 Z396 65),Z1328,(R (R (R u43 Z2194 43) u44 44) u171 171),Z3373⟩,⟨(R Z602 u5 5),Z1471,Z2488,(R (R Z4073 u56 56) u120 120)⟩,⟨Z847,Z1581,Z2753,Z847⟩,⟨(R u70 Z1091 70),(R u70 Z1935 70),Z3052,(R u70 Z1091 70)⟩⟩,⟨⟨Z450,Z1377,Z2315,Z3524⟩,⟨(R u70 Z664 70),Z1508,(R (R u50 Z2567 50) u178 178),Z4097⟩,⟨Z913,Z1636,Z2824,Z913⟩,⟨(R u71 Z1150 71),(R u71 Z1988 71),(R u57 Z3112 57),(R u71 Z1150 71)⟩⟩,⟨⟨(R u43 Z484 43),Z1404,(R u48 Z2345 48),(R (R Z4028 u56 56) u120 120)⟩,⟨(R u71 Z717 71),Z1528,(R Z2646 u123 123),Z4138⟩,⟨(R Z977 u148 148),(R u50 Z1701 50),(R u57 Z2920 57),(R Z977 u148 148)⟩,⟨(R (R Z1215 u72 72) u120 120),Z2064,(R (R Z3205 u122 122) u125 125),(R (R Z1215 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z1293 u154 154),Z2152,Z3294⟩,⟨Z566,(R Z1450 u157 157),Z2396,Z4057⟩,⟨(R u1 Z802 1),Z1565,Z2732,(R u1 Z802 1)⟩,⟨Z1041,Z1852,(R u57 (R u50 Z2955 50) 57),Z1041⟩⟩,⟨⟨(R u65 Z405 65),(R Z1347 u155 155),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3382⟩,⟨Z613,(R Z1479 u125 125),(R u57 Z2499 57),Z4077⟩,⟨(R u50 Z863 50),Z1585,(R u50 Z2771 50),(R u50 Z863 50)⟩,⟨(R u70 Z1099 70),(R u70 Z1944 70),Z3095,(R u70 Z1099 70)⟩⟩,⟨⟨Z457,Z1381,(R Z2325 u125 125),Z3823⟩,⟨(R u70 Z673 70),Z1512,(R Z2618 u179 179),Z4101⟩,⟨Z929,(R Z1661 u161 161),Z2845,Z929⟩,⟨(R u71 Z1156 71),(R u71 Z1997 71),(R u57 Z3122 57),(R u71 Z1156 71)⟩⟩,⟨⟨Z503,Z1408,Z2363,Z4032⟩,⟨(R u71 Z726 71),Z1533,(R u50 Z2651 50),Z4155⟩,⟨Z990,Z1724,(R u57 Z2926 57),Z990⟩,⟨(R u57 Z1225 57),(R u57 (R u43 Z2078 43) 57),Z3211,(R u57 Z1225 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1890658 ok1890658)
