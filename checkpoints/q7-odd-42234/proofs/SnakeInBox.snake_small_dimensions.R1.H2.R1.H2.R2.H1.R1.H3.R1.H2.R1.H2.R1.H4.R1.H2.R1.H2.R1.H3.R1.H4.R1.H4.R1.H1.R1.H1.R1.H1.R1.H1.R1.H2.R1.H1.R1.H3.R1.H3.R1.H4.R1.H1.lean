import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2472484 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 136905372803241) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 3195163) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 136901614182553) (lf 116560312827956) (lf 136901614182553) (lf 136901614182553)) (lf 5704933443)) (node (node (lf 1302673) (lf 9298240007368016167116) (lf 1302673) (lf 1302673)) (node (lf 101716168319113) (lf 3162443) (lf 101716168319113) (lf 101716168319113)) (lf 1564735) (lf 2040025)) (node (node (lf 87421443301523) (lf 9445818463007429755056) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702699) (lf 3473779) (lf 11879702699) (lf 11879702699)) (lf 14161600707) (lf 778331)) (node (node (lf 85837127663781805736280084) (lf 7449862207) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11363446580124630417428) (lf 14630838362) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314784459) (lf 128108474425541))) (node (node (node (lf 1089541) (lf 13355929156955920744490) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3408169) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399583387) (lf 138550948364346) (lf 103916399583387) (lf 103916399583387)) (lf 48933972369429)) (node (node (lf 1319057) (lf 7449960495) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 3424599) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1581121) (lf 122610379350219)) (node (node (lf 88520954929301) (lf 16712130791) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 1089543) (lf 62126769446957) (lf 62126769446957)) (lf 14295867589) (lf 17248805073)) (node (node (lf 2080595991) (lf 17248952513) (lf 2080595991) (lf 2080595991)) (node (lf 12819308711) (lf 11275477032) (lf 12819308711) (lf 12819308711)) (lf 7315497029) (lf 13208364209916567371814))) (node (node (node (lf 1630343) (lf 62129722712165) (lf 1630343) (lf 1630343)) (node (lf 11342766243) (lf 3391797) (lf 11342766243) (lf 11342766243)) (node (lf 68723570860085) (lf 125358956118106) (lf 68723570860085) (lf 68723570860085)) (lf 117112149942421)) (node (node (lf 14161207443) (lf 1076488969238724782) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 3391845) (lf 3288703019) (lf 3288703019)) (lf 106115691389089) (lf 9224371956933029609626)) (node (node (lf 7969822190145161576596) (lf 1153058410315186360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7084346957107568115856) (lf 14227767301) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15637995717) (lf 7181475939)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515577) (lf 15704662122) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 9076843046387410583718))) (node (node (node (lf 1286277) (lf 132507057873125) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 3350935) (lf 26940786647049) (lf 26940786647049)) (node (lf 139100906021045) (lf 136355146301546) (lf 139100906021045) (lf 139100906021045)) (lf 1540282755513466902)) (node (node (lf 99516339626131) (lf 132507192074417) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 3539307) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545760) (lf 14832853149)) (node (node (lf 102815008776339) (lf 208915598639164) (lf 102815008776339) (lf 102815008776339)) (node (lf 1532083) (lf 139271) (lf 1532083) (lf 1532083)) (lf 1044953874766020744) (lf 15772442819)) (node (node (lf 2617548835) (lf 3490067) (lf 2617548835) (lf 2617548835)) (node (lf 16711622837) (lf 131951596797976) (lf 16711622837) (lf 16711622837)) (lf 8781650092566125297862) (lf 136904835916005)))) (node (node (node (node (lf 548899) (lf 1925227) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3522845) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064487979) (lf 128654940913716) (lf 33539064487979) (lf 33539064487979)) (lf 679955)) (node (node (lf 1433735) (lf 9298226494919463764140) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 3342667) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4362592287) (lf 1794139)) (node (node (lf 711652314142883974) (lf 203416228479026) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11745452199) (lf 3449251) (lf 11745452199) (lf 11745452199)) (lf 1613893) (lf 778319)) (node (node (lf 14832345243) (lf 7382745150) (lf 14832345243) (lf 14832345243)) (node (lf 101716973740197) (lf 15436144742) (lf 101716973740197) (lf 101716973740197)) (lf 129207314768067) (lf 128108474179749))) (node (node (node (lf 565253) (lf 131407546245291) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3162411) (lf 125906229502117) (lf 125906229502117)) (node (lf 9224227824150620029098) (lf 126456722931776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 51133264076869)) (node (node (lf 1812111379) (lf 132507192090855) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 3227993) (lf 102815948431523) (lf 102815948431523)) (lf 35738221944865) (lf 121510733439131)) (node (node (lf 88520954929289) (lf 66527500640313) (lf 88520954929289) (lf 88520954929289)) (node (lf 91882494649641645491191824) (lf 1089553) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8412670172895966150788) (lf 14832836769)) (node (node (lf 6375858207) (lf 3195139) (lf 6375858207) (lf 6375858207)) (node (lf 12819259543) (lf 12483436602) (lf 12819259543) (lf 12819259543)) (lf 14832738507) (lf 128108608643239))) (node (node (node (lf 11342651529) (lf 59930565189677) (lf 11342651529) (lf 11342651529)) (node (lf 15503532199) (lf 3522869) (lf 15503532199) (lf 15503532199)) (node (lf 35738221977629) (lf 136354072559706) (lf 35738221977629) (lf 35738221977629)) (lf 8117540287063797563540)) (node (node (lf 29138736029715) (lf 62129856913457) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 3539301) (lf 3288703013) (lf 3288703013)) (lf 141300197744801) (lf 51133398294605)) (node (node (lf 1269787) (lf 1153058409375531192) (lf 1269787) (lf 1269787)) (node (lf 8855301943827363070096) (lf 15301640197) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15638143175) (lf 6913024067)) (node (node (lf 10625473221738958618640) (lf 3178765) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 31339638497305) (lf 16644186232) (lf 31339638497305) (lf 31339638497305)) (lf 7449731143) (lf 62129454243941))) (node (node (node (lf 1679517) (lf 139104127639781) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 3473729) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115557138589) (lf 138555109113976) (lf 106115557138589) (lf 106115557138589)) (lf 1777753)) (node (node (lf 117108525703317) (lf 132507057856689) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 3162479) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1597507) (lf 139103053766861)) (node (node (lf 837756402579759250) (lf 139105067180221) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824083) (lf 10201653272) (lf 12550824083) (lf 12550824083)) (lf 50032947060803) (lf 57731139264549)) (node (node (lf 6644097059) (lf 3277077) (lf 6644097059) (lf 6644097059)) (node (lf 12416524441) (lf 102265856147496) (lf 12416524441) (lf 12416524441)) (lf 14027448525) (lf 16175145191)))) (node (node (node (node (lf 1597573) (lf 59930565173323) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3211553) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834534455804051482) (lf 105565599039546) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14295916739)) (node (node (lf 1695919) (lf 7584211051) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 3375445) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953575611) (lf 52232909905995)) (node (node (lf 48930482233365) (lf 2023603) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040452263) (lf 3391869) (lf 16040452263) (lf 16040452263)) (lf 11953868503918561476612) (lf 122610177917086)) (node (node (lf 12684861589) (lf 17249050873) (lf 12684861589) (lf 12684861589)) (node (lf 101716973625493) (lf 16107233392) (lf 101716973625493) (lf 101716973625493)) (lf 1679437) (lf 1044961022799544484))) (node (node (node (lf 1613957) (lf 129207851638955) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3309867) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9224227823600260169882) (lf 138551351017536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 12544200349672429731908)) (node (node (lf 3422773267) (lf 132507192058031) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 3490139) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779502624) (lf 122610245066907)) (node (node (lf 88520954912905) (lf 66527433523256) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849709) (lf 11274616837) (lf 132503030849709) (lf 132503030849709)) (lf 12027736546106338197510) (lf 1153043565163249872)) (node (node (lf 12819112095) (lf 3293443) (lf 12819112095) (lf 12819112095)) (node (lf 16577454231) (lf 14228267092) (lf 16577454231) (lf 16577454231)) (lf 14832738501) (lf 135805324288167))) (node (node (node (lf 630801) (lf 62129722662989) (lf 630801) (lf 630801)) (node (lf 15503581351) (lf 3277113) (lf 15503581351) (lf 15503581351)) (node (lf 68723570810925) (lf 131956697071716) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573102740)) (node (node (lf 46731190542357) (lf 13577312605488510795824) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 3457383) (lf 7315365933) (lf 7315365933)) (lf 106115557105825) (lf 68725718605853)) (node (node (lf 10404224882845128286226) (lf 16846250203) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187603) (lf 15704342533) (lf 3557187603) (lf 3557187603)) (lf 14027366537) (lf 106993846205060452603936802)) (node (node (lf 10805829785) (lf 3293453) (lf 10805829785) (lf 10805829785)) (node (lf 66524816023593) (lf 98966247473176) (lf 66524816023593) (lf 66524816023593)) (lf 14966989007) (lf 62129454243881))) (node (node (node (lf 385041) (lf 139104127639725) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 3424579) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139100905971885) (lf 66526426865689)) (node (node (lf 7822122132367603810436) (lf 141303419314385) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228259887) (lf 3408241) (lf 4228259887) (lf 4228259887)) (lf 6644359235) (lf 14832803997)) (node (node (lf 2214830107) (lf 141304224522429) (lf 2214830107) (lf 2214830107)) (node (lf 31339638579221) (lf 12080701492) (lf 31339638579221) (lf 31339638579221)) (lf 12175256455500821782594) (lf 57731139018789)) (node (node (lf 11476967587) (lf 3277079) (lf 11476967587) (lf 11476967587)) (node (lf 106115288703129) (lf 125355600674856) (lf 106115288703129) (lf 106115288703129)) (lf 16174948559) (lf 15638257833)))) (node (node (node (node (lf 1335443) (lf 58830516477995) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3309861) (lf 99517145063587) (lf 99517145063587)) (node (lf 105016045559979) (lf 126456320278586) (lf 105016045559979) (lf 105016045559979)) (lf 981901281160872082)) (node (node (lf 270353) (lf 7449960551) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 3490133) (lf 58827831877675) (lf 58827831877675)) (lf 12953575583) (lf 12765570287955624935450)) (node (node (lf 84628054252200188107210772) (lf 1859795) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62125695688745) (lf 3506557) (lf 62125695688745) (lf 62125695688745)) (lf 15369543875) (lf 14967087265)) (node (node (lf 1302559) (lf 17249050817) (lf 1302559) (lf 1302559)) (node (lf 828761849185206420) (lf 16912539772) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448837) (lf 61029942616163))) (node (node (node (lf 581639) (lf 9224444023324234301610) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 3211569) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738222026781) (lf 128657088397396) (lf 35738222026781) (lf 35738222026781)) (lf 12544200349672429617172)) (node (node (lf 10403094675) (lf 1080995317913796782) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 3318163) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421873) (lf 120410684874907)) (node (node (lf 101715631349897) (lf 141303956185305) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766697) (lf 12482723845) (lf 106114751766697) (lf 106114751766697)) (lf 127007486173379) (lf 1153043564894748832)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (node (lf 1107989974287270038) (lf 15302008932) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1695823) (lf 131407143297191))) (node (node (node (lf 9887797121271134814212) (lf 68726792429645) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727112241189) (lf 3506491) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557187741) (lf 131956831289446) (lf 106115557187741) (lf 106115557187741)) (lf 6376022087)) (node (node (lf 83418980732527781374738436) (lf 141303419363565) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 3359083) (lf 12684992683) (lf 12684992683)) (lf 141300197695649) (lf 12839492372788972978204)) (node (node (lf 120407194837147) (lf 2072701) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482931) (lf 16643981317) (lf 1482931) (lf 1482931)) (lf 1044953874766020804) (lf 15369789603)) (node (node (lf 12953329821) (lf 3244303) (lf 12953329821) (lf 12953329821)) (node (lf 11511308769138242289688) (lf 119856968712216) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16040714443) (lf 66527500738601))) (node (node (node (lf 385055) (lf 139104396091597) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 3227973) (lf 128104984289447) (lf 128104984289447)) (lf 9298023808194401697948) (lf 14564368537)) (node (node (lf 1237015) (lf 9445818464107210014896) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 3539313) (lf 7449468971) (lf 7449468971)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 6241394717) (lf 1153060609606779068) (lf 6241394717) (lf 6241394717)) (node (lf 33538930286613) (lf 12886007872) (lf 33538930286613) (lf 33538930286613)) (lf 120410416455883) (lf 13134550210374361710628)) (node (node (lf 12013854883) (lf 3473689) (lf 12013854883) (lf 12013854883)) (node (lf 136901614280857) (lf 136350717116456) (lf 136901614280857) (lf 136901614280857)) (lf 1974481) (lf 16712016101))))) (node (node (node (node (node (lf 286727) (lf 16175145129) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 3244315) (lf 1351717) (lf 1351717)) (node (lf 9150449853405299277976) (lf 119858847760436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 5704933395)) (node (node (lf 1433745) (lf 9298240007368016167084) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 3195211) (lf 128105521160357) (lf 128105521160357)) (lf 35738356244511) (lf 1777817)) (node (node (lf 10268893331) (lf 811091) (lf 10268893331) (lf 10268893331)) (node (lf 11879702695) (lf 3506547) (lf 11879702695) (lf 11879702695)) (lf 15235342531) (lf 6376087583)) (node (node (lf 10805813403) (lf 901214) (lf 10805813403) (lf 10805813403)) (node (lf 11363464594523139899412) (lf 15301640199) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416439491) (lf 128108474425509))) (node (node (node (lf 73733) (lf 13355938164155175485482) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3424553) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911211163) (lf 116561118134336) (lf 105015911211163) (lf 105015911211163)) (lf 51132995625029)) (node (node (lf 1450129) (lf 7449927759) (lf 1450129) (lf 1450129)) (node (lf 10994736881380318601250) (lf 3473751) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 35738356260913) (lf 138003676373211)) (node (node (lf 84122774184073) (lf 2040055) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 1106053) (lf 62126769446953) (lf 62126769446953)) (lf 15369609413) (lf 14966988961)) (node (node (lf 4228112411) (lf 1157563659344281792) (lf 4228112411) (lf 4228112411)) (node (lf 12819308695) (lf 12080021521) (lf 12819308695) (lf 12819308695)) (lf 7315628109) (lf 13208337187768711561254))) (node (node (node (lf 1122313) (lf 68727060930667) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 3424565) (lf 127004935774371) (lf 127004935774371)) (node (lf 68723570860077) (lf 126458467762266) (lf 68723570860077) (lf 68723570860077)) (lf 119311307415701)) (node (node (lf 14161240211) (lf 1974385) (lf 14161240211) (lf 14161240211)) (node (lf 3020251173) (lf 3424613) (lf 3020251173) (lf 3020251173)) (lf 141300197744825) (lf 9224362949183415074970)) (node (node (lf 7969822186296669536392) (lf 1153058410315055288) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855234388183685070992) (lf 14228168788) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13356277897) (lf 6778806339)) (node (node (lf 1318945) (lf 3178761) (lf 1318945) (lf 1318945)) (node (lf 35737953542185) (lf 16107044881) (lf 35737953542185) (lf 35737953542185)) (lf 6375989323) (lf 9076870068535266164902))) (node (node (node (lf 1417349) (lf 139104396091627) (lf 1417349) (lf 1417349)) (node (lf 57727649128485) (lf 3375425) (lf 57727649128485) (lf 57727649128485)) (node (lf 139100906021037) (lf 138554169589866) (lf 139100906021037) (lf 139100906021037)) (lf 1540279456575832086)) (node (node (lf 117108525670547) (lf 141303419363537) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 3178861) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595480224) (lf 121510733455565)) (node (node (lf 120407194820755) (lf 1711436585126035516) (lf 120407194820755) (lf 120407194820755)) (node (lf 1466531) (lf 1187847) (lf 1466531) (lf 1466531)) (lf 1044953874766004360) (lf 15772442787)) (node (node (lf 2885984291) (lf 3178773) (lf 2885984291) (lf 2885984291)) (node (lf 12953526441) (lf 136349643374616) (lf 12953526441) (lf 12953526441)) (lf 1712209) (lf 15638257893)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030211084387) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3408159) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576115755) (lf 131953475846196) (lf 34638576115755) (lf 34638576115755)) (lf 6107586627)) (node (node (lf 1695879) (lf 9298240007367613317292) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 3178833) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4228341807) (lf 52233044189259)) (node (node (lf 1253401) (lf 2056439) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 3187075) (lf 12819226795) (lf 12819226795)) (lf 55530505150531) (lf 778271)) (node (node (lf 10805813397) (lf 7382745150) (lf 10805813397) (lf 10805813397)) (node (lf 103915996995733) (lf 15704342535) (lf 103915996995733) (lf 103915996995733)) (lf 981897982156300482) (lf 130307497435301))) (node (node (node (lf 1122437) (lf 130307900137643) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3195179) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9224227824150620029082) (lf 128655746220096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 51133264076821)) (node (node (lf 5570207763) (lf 132507192090831) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 3359067) (lf 129204227498147) (lf 129204227498147)) (lf 96716463925156082222497824) (lf 138003542139083)) (node (node (lf 101715631349911) (lf 8121024600) (lf 101715631349911) (lf 101715631349911)) (node (lf 91882494649641645356941328) (lf 1187973) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1630279) (lf 17248788689)) (node (node (lf 86441664369572614550798358) (lf 3219847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12013854871) (lf 12885426193) (lf 12013854871) (lf 12013854871)) (lf 15906480331) (lf 135805726957799))) (node (node (node (lf 6198790635083801870468) (lf 68726792478797) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419427) (lf 3178809) (lf 11745419427) (lf 11745419427)) (node (lf 68723839311925) (lf 138553095848026) (lf 68723839311925) (lf 68723839311925)) (lf 990910679573217428)) (node (node (lf 29139004465171) (lf 13577312605488510992464) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315267629) (lf 3359079) (lf 7315267629) (lf 7315267629)) (lf 106115557171377) (lf 68725718605909)) (node (node (lf 50031738724379) (lf 16980599019) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466419) (lf 15301910628) (lf 1466419) (lf 1466419)) (lf 14564253833) (lf 6913024035)) (node (node (lf 10625612834976808796176) (lf 3195149) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 66524279119913) (lf 16912449553) (lf 66524279119913) (lf 66524279119913)) (lf 7449862223) (lf 66527500755045))) (node (node (node (lf 1679533) (lf 130307900350669) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 3522881) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139101174472885) (lf 8120901717)) (node (node (lf 117110136316053) (lf 141303419347153) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 3285391) (lf 1433647) (lf 1433647)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 981871590655615122) (lf 139105067049149) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 11274616839) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 59930162520133)) (node (node (lf 3422904355) (lf 3162391) (lf 3422904355) (lf 3422904355)) (node (lf 16711622825) (lf 105564391079976) (lf 16711622825) (lf 16711622825)) (lf 132505178595533) (lf 132506789404841)))) (node (node (node (node (lf 1204359) (lf 59930565173291) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3277089) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11584834534455803985946) (lf 116560715481146) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14295916691)) (node (node (lf 927837191354318982) (lf 7584211047) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 3391829) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405487) (lf 52232909905947)) (node (node (lf 48932092846101) (lf 2056419) (lf 48932092846101) (lf 48932092846101)) (node (lf 16040583343) (lf 3416479) (lf 16040583343) (lf 16040583343)) (lf 11953940561512599404548) (lf 14967087321)) (node (node (lf 14832345237) (lf 141304224751809) (lf 14832345237) (lf 14832345237)) (node (lf 103915996881045) (lf 16643981319) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 1062975421309026468))) (node (node (node (lf 73735) (lf 9224444023324234498250) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 3457325) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1548349) (lf 119860995244116) (lf 1548349) (lf 1548349)) (lf 12544200349672429731860)) (node (node (lf 5570256915) (lf 131407411994831) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 3539291) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238511067168) (lf 138003676356811)) (node (node (lf 101715631349909) (lf 66527433523256) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783081) (lf 11275378728) (lf 106114751783081) (lf 106114751783081)) (lf 13893165251) (lf 999920078052524192)) (node (node (lf 14966595743) (lf 3326211) (lf 14966595743) (lf 14966595743)) (node (lf 16577257623) (lf 14630469649) (lf 16577257623) (lf 16577257623)) (lf 15906480325) (lf 128108608413863))) (node (node (node (lf 368669) (lf 62129722662957) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 3359035) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 68723570810909) (lf 136354743648356) (lf 68723570810909) (lf 68723570810909)) (lf 6376071251)) (node (node (lf 46732801155093) (lf 13577312605488242360368) (lf 46732801155093) (lf 46732801155093)) (node (lf 90673421238059478307651620) (lf 3506535) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197728433) (lf 68725718556749)) (node (node (lf 10404368998033204142098) (lf 16846250171) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840803) (lf 15704563818) (lf 3959840803) (lf 3959840803)) (lf 15638143173) (lf 15504023779)) (node (node (lf 12953329823) (lf 3326221) (lf 12953329823) (lf 12953329823)) (node (lf 66524816023577) (lf 102264782405656) (lf 66524816023577) (lf 66524816023577)) (lf 16040730831) (lf 66527500754985))) (node (node (node (lf 647185) (lf 139104396091621) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 3457347) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139100905971869) (lf 1549304248486494232)) (node (node (lf 7822230218758660702340) (lf 141303419314353) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449485359) (lf 3441009) (lf 7449485359) (lf 7449485359)) (lf 6644392003) (lf 16980353229)) (node (node (lf 1946378261) (lf 139104127525053) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 12482723847) (lf 33538661834789) (lf 33538661834789)) (lf 12175328513094859710530) (lf 59930162274341)) (node (node (lf 12013838499) (lf 3375385) (lf 12013838499) (lf 12013838499)) (node (lf 136902151184565) (lf 126455112319016) (lf 136902151184565) (lf 136902151184565)) (lf 1712333) (lf 136905372803301)))) (node (node (node (node (lf 1597587) (lf 13355938164705535475786) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3227943) (lf 125905424130211) (lf 125905424130211)) (node (lf 105016045559963) (lf 128655343566906) (lf 105016045559963) (lf 105016045559963)) (lf 1744981)) (node (node (lf 401425) (lf 61030076833871) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 3539285) (lf 58827831894059) (lf 58827831894059)) (lf 12819325103) (lf 12765561280206010400794)) (node (node (lf 84628054252196339615170568) (lf 1859763) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62126769446959) (lf 3539325) (lf 62126769446959) (lf 62126769446959)) (lf 117111747289283) (lf 14967054545)) (node (node (lf 2214846491) (lf 17249018097) (lf 2214846491) (lf 2214846491)) (node (lf 846776247694688404) (lf 10200743953) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241787981) (lf 57731273482311))) (node (node (node (lf 1122439) (lf 9224435015574619766954) (lf 1122439) (lf 1122439)) (node (lf 10846892702916925472774) (lf 3244337) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 68723839311931) (lf 131955623329876) (lf 68723839311931) (lf 68723839311931)) (lf 119311307530389)) (node (node (lf 12013707411) (lf 8855513644349823500462) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 3514795) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421857) (lf 9224371956933029675210)) (node (node (lf 119309428072601) (lf 141303956185273) (lf 119309428072601) (lf 119309428072601)) (node (lf 132503030833321) (lf 12483338298) (lf 132503030833321) (lf 132503030833321)) (lf 1035941177349128326) (lf 1153042465383121056)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (node (lf 1107986675349635222) (lf 15435874321) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 5436465227) (lf 9076870068535266394310))) (node (node (node (lf 1286289) (lf 68726792429613) (lf 1286289) (lf 1286289)) (node (lf 31339370061863) (lf 3522875) (lf 31339370061863) (lf 31339370061863)) (node (lf 139101174472891) (lf 136354877866086) (lf 139101174472891) (lf 139101174472891)) (lf 6376022039)) (node (node (lf 86321931657363) (lf 132507192107217) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 3391851) (lf 15906218155) (lf 15906218155)) (lf 141300197630113) (lf 14832853205)) (node (node (lf 102814874558611) (lf 68726792364093) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550840499) (lf 16644087928) (lf 12550840499) (lf 12550840499)) (lf 972891882010476680) (lf 15772475619)) (node (node (lf 12953329817) (lf 3260687) (lf 12953329817) (lf 12953329817)) (node (lf 12953526453) (lf 125354526933016) (lf 12953526453) (lf 12953526453)) (lf 14966972615) (lf 66528037642281))) (node (node (node (lf 647199) (lf 139104396091565) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 3342661) (lf 128105521160359) (lf 128105521160359)) (lf 9298023808194401632412) (lf 16711885013)) (node (node (lf 1677910035) (lf 8892402629997261095088) (lf 1677910035) (lf 1677910035)) (node (lf 4228243495) (lf 3359091) (lf 4228243495) (lf 4228243495)) (lf 14161584323) (lf 9298154428528259072156)) (node (node (lf 4093878293) (lf 9445872513899808129212) (lf 4093878293) (lf 4093878293)) (node (lf 31339638464533) (lf 14227767303) (lf 31339638464533) (lf 31339638464533)) (lf 129206509478091) (lf 13134568224772871192612)) (node (node (lf 15235080355) (lf 3490073) (lf 15235080355) (lf 15235080355)) (node (lf 106115288604825) (lf 138549740404776) (lf 106115288604825) (lf 106115288604825)) (lf 1728595) (lf 136904835899561))))) (node (node (node (node (node (lf 286739) (lf 16712016041) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3277083) (lf 29139809902627) (lf 29139809902627)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (lf 745555)) (node (node (lf 1695889) (lf 8855504637150434525356) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 3244363) (lf 128104447385737) (lf 128104447385737)) (lf 4362592315) (lf 16711884953)) (node (node (lf 10671562903) (lf 811059) (lf 10671562903) (lf 10671562903)) (node (lf 12819243183) (lf 3539315) (lf 12819243183) (lf 12819243183)) (lf 14161633475) (lf 6376087631)) (node (node (lf 10537361557) (lf 901182) (lf 10537361557) (lf 10537361557)) (node (lf 11363464596172608667668) (lf 15301927012) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509461699) (lf 130307766132933))) (node (node (node (lf 172037) (lf 138004750246123) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3457321) (lf 125905692598437) (lf 125905692598437)) (node (lf 102816351084699) (lf 119859653066816) (lf 102816351084699) (lf 102816351084699)) (lf 51132995624981)) (node (node (lf 1712273) (lf 7449927727) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 3490135) (lf 102816082665643) (lf 102816082665643)) (lf 35738356228145) (lf 122610379350171)) (node (node (lf 101715094462613) (lf 2023655) (lf 101715094462613) (lf 101715094462613)) (node (lf 91880723694654925561987088) (lf 139269) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15369674949) (lf 17248805025)) (node (node (lf 6375596059) (lf 3162371) (lf 6375596059) (lf 6375596059)) (node (lf 16577454265) (lf 12080783412) (lf 16577454265) (lf 16577454265)) (lf 14027432139) (lf 13208364209916567142438))) (node (node (node (lf 9739988966106397196292) (lf 68726792478821) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745435815) (lf 3473717) (lf 11745435815) (lf 11745435815)) (node (lf 68723570860061) (lf 128657491050586) (lf 68723570860061) (lf 68723570860061)) (lf 121510330671253)) (node (node (lf 7748434236364146507923) (lf 62129856946281) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009387) (lf 3457381) (lf 4094009387) (lf 4094009387)) (lf 106115691323553) (lf 9224371956382669815962)) (node (node (lf 7969822190145161576584) (lf 1121531562716496056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827497320592) (lf 14630469637) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15638077639) (lf 6778806307)) (node (node (lf 35736342749209) (lf 3211529) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953542169) (lf 16107315312) (lf 35737953542169) (lf 35737953542169)) (lf 7449731147) (lf 9076870067985174806694))) (node (node (node (lf 1679493) (lf 132507057873101) (lf 1679493) (lf 1679493)) (node (lf 57728185999397) (lf 3408193) (lf 57728185999397) (lf 57728185999397)) (node (lf 139100906021021) (lf 136355548954736) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755513368598)) (node (node (lf 117110136283283) (lf 141303419347177) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 3309933) (lf 15906218149) (lf 15906218149)) (lf 9445602264933327044768) (lf 139103053766869)) (node (node (lf 120409073901723) (lf 141304224768237) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466515) (lf 1187975) (lf 1466515) (lf 1466515)) (lf 1663051) (lf 8634112179769926238370)) (node (node (lf 6644080675) (lf 3195157) (lf 6644080675) (lf 6644080675)) (node (lf 12953526425) (lf 138548666662936) (lf 12953526425) (lf 12953526425)) (lf 1513254010252525584) (lf 128108608659625)))) (node (node (node (node (lf 1204357) (lf 61030211084363) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3522847) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638576115739) (lf 136351522422836) (lf 34638576115739) (lf 34638576115739)) (lf 6107586579)) (node (node (lf 1433759) (lf 1957999) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 3211601) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4228341791) (lf 52233044189211)) (node (node (lf 48930482233367) (lf 2023651) (lf 48930482233367) (lf 48930482233367)) (node (lf 16040452267) (lf 3219847) (lf 16040452267) (lf 16040452267)) (lf 55531042021443) (lf 14967070927)) (node (node (lf 12684894365) (lf 7382745150) (lf 12684894365) (lf 12684894365)) (node (lf 103916265447589) (lf 15704580202) (lf 103916265447589) (lf 103916265447589)) (lf 1053955576194228418) (lf 1062977070778040516))) (node (node (node (lf 1220741) (lf 131407411962059) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3244331) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9224227824150619963546) (lf 131954281152576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 48933972254741)) (node (node (lf 1812127763) (lf 132507192090799) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 3391835) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568176) (lf 121510733373595)) (node (node (lf 119307817394327) (lf 8121024568) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318524526761) (lf 10200743941) (lf 97318524526761) (lf 97318524526761)) (lf 6912794691) (lf 14832771233)) (node (node (lf 10805829787) (lf 3227907) (lf 10805829787) (lf 10805829787)) (node (lf 12819161239) (lf 12886089792) (lf 12819161239) (lf 12819161239)) (lf 14027432133) (lf 131407277777095))) (node (node (node (lf 237585) (lf 68726792478765) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 3211577) (lf 127005338427555) (lf 127005338427555)) (node (lf 68723839311917) (lf 126459138850916) (lf 68723839311917) (lf 68723839311917)) (lf 972894631594852500)) (node (node (lf 46732801122323) (lf 13577312605488510992432) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 3408231) (lf 4094009381) (lf 4094009381)) (lf 106115557171361) (lf 51133398294557)) (node (node (lf 50031738740763) (lf 16980599003) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959857203) (lf 15435874309) (lf 3959857203) (lf 3959857203)) (lf 14564335813) (lf 7181459523)) (node (node (lf 10805829789) (lf 3244301) (lf 10805829789) (lf 10805829789)) (node (lf 66524279119897) (lf 16912621692) (lf 66524279119897) (lf 66524279119897)) (lf 14027448523) (lf 57731273498665))) (node (node (node (lf 918828892453732484) (lf 130307900350637) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347790445215167578120) (lf 3547567) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 139101174472877) (lf 5973385241)) (node (node (lf 117110136348821) (lf 141303419347121) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 3309935) (lf 3288719403) (lf 3288719403)) (lf 6644342851) (lf 14832804045)) (node (node (lf 981886983818403986) (lf 141304224653533) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538930286643) (lf 11275395112) (lf 33538930286643) (lf 33538930286643)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 6644129827) (lf 3211543) (lf 6644129827) (lf 6644129827)) (node (lf 16711622809) (lf 116559507521576) (lf 16711622809) (lf 16711622809)) (lf 1712335) (lf 16712016103)))) (node (node (node (node (lf 1335431) (lf 59930564976683) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3195173) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11584825526706189451290) (lf 119859250413626) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14698569923)) (node (node (lf 1187857) (lf 7584211023) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 3424597) (lf 1400875) (lf 1400875)) (lf 106115691405471) (lf 12765570287955625001034)) (node (node (lf 84626873552489231146975240) (lf 2056403) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8781505959783715651750) (lf 3441021) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758931139) (lf 14967087313)) (node (node (lf 14832607389) (lf 17249050865) (lf 14832607389) (lf 14832607389)) (node (lf 846777897163571364) (lf 16644104312) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755211) (lf 1062977070777794724))) (node (node (node (lf 188423) (lf 9224444023324234498218) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3522861) (lf 1368103) (lf 1368103)) (node (lf 35738222026805) (lf 125358553464916) (lf 35738222026805) (lf 35738222026805)) (lf 12544182333624451366932)) (node (node (lf 82814444134824463330082835) (lf 131407411994799) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 3277149) (lf 129205167022243) (lf 129205167022243)) (lf 11806208974138999439392) (lf 122610245001371)) (node (node (lf 101715094446217) (lf 141303956300009) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849705) (lf 12080021509) (lf 132503030849705) (lf 132503030849705)) (lf 15503777987) (lf 1153043565163249824)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 855785096216887446) (lf 14630920282) (lf 855785096216887446) (lf 855785096216887446)) (lf 15906611405) (lf 131407143526599))) (node (node (node (lf 630813) (lf 68727060930637) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 3391803) (lf 1384489) (lf 1384489)) (node (lf 106115557187765) (lf 138553766936676) (lf 106115557187765) (lf 106115557187765)) (lf 6376071239)) (node (node (lf 46732801187861) (lf 13577312604388730732592) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 3539303) (lf 11879686315) (lf 11879686315)) (lf 141300197728417) (lf 68725718556701)) (node (node (lf 87421711769747) (lf 16846119099) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840787) (lf 16107044869) (lf 3959840787) (lf 3959840787)) (lf 15637979273) (lf 15772459235)) (node (node (lf 106113677893785) (lf 3162383) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524279021593) (lf 105563317338136) (lf 66524279021593) (lf 66524279021593)) (lf 13893198023) (lf 66528037642341))) (node (node (node (lf 253959) (lf 132507057823949) (lf 253959) (lf 253959)) (node (lf 101716168335525) (lf 3178821) (lf 101716168335525) (lf 101716168335525)) (lf 7084401006900703232156) (lf 1777877)) (node (node (lf 7822230220957683957892) (lf 132506789224625) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3154468903) (lf 3457393) (lf 3154468903) (lf 3154468903)) (lf 97322144410151951708749891) (lf 16980353181)) (node (node (lf 6241361947) (lf 1153060609606910172) (lf 6241361947) (lf 6241361947)) (node (lf 33538661834773) (lf 12483354682) (lf 33538661834773) (lf 33538661834773)) (lf 12175328519692063703115) (lf 13134568226422340206660)) (node (node (lf 15235063971) (lf 3408153) (lf 15235063971) (lf 15235063971)) (node (lf 101716973658265) (lf 128654135607336) (lf 101716973658265) (lf 101716973658265)) (lf 16174948557) (lf 16175145189)))) (node (node (node (node (lf 1597603) (lf 13355938164705535475754) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3309863) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399648939) (lf 131953878499386) (lf 103916399648939) (lf 103916399648939)) (lf 51133264076883)) (node (node (lf 663569) (lf 61030076833839) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 3359063) (lf 58827831861283) (lf 58827831861283)) (lf 12819325087) (lf 12765570287405265141786)) (node (node (lf 84628054252200188107210760) (lf 1728691) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737416605737) (lf 3383707) (lf 35737416605737) (lf 35737416605737)) (lf 125907840311491) (lf 17248805081)) (node (node (lf 4228128799) (lf 141303956250817) (lf 4228128799) (lf 4228128799)) (node (lf 846777897163456660) (lf 10201735192) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 61029942616135))) (node (node (node (lf 1237127) (lf 9224444022773874507946) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 3227955) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 33539064504365) (lf 136353669906516) (lf 33539064504365) (lf 33539064504365)) (lf 121510330785989)) (node (node (lf 14161191059) (lf 1080995317913600174) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 3195235) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744829) (lf 8191345281055680184474)) (node (node (lf 6789122479188201341064) (lf 141303956054201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 12885426181) (lf 132504104607917) (lf 132504104607917)) (lf 14027382981) (lf 1859683)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (node (lf 1107989974287171734) (lf 15436226662) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 6376005711) (lf 9076870068535266394278))) (node (node (node (lf 1417361) (lf 110016382146554406048989228) (lf 1417361) (lf 1417361)) (node (lf 57727112241161) (lf 3244351) (lf 57727112241161) (lf 57727112241161)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (lf 6375923735)) (node (node (lf 99516071190675) (lf 132507192107185) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 3441003) (lf 11879686309) (lf 11879686309)) (lf 7121298999747529801888) (lf 14832853197)) (node (node (lf 120407060603027) (lf 208915598770268) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170915) (lf 16912449541) (lf 12148170915) (lf 12148170915)) (lf 1044949476048404616) (lf 15504007363)) (node (node (lf 7084274890716363292816) (lf 3293455) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12416622761) (lf 126454038577176) (lf 12416622761) (lf 12416622761)) (lf 16040714439) (lf 13282196226605860044840))) (node (node (node (lf 647215) (lf 139104127590605) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 3227975) (lf 101716705222821) (lf 101716705222821)) (lf 9298010295745849426076) (lf 14564368537)) (node (node (lf 2080579607) (lf 9445818464107209818288) (lf 2080579607) (lf 2080579607)) (node (lf 7449468967) (lf 3391859) (lf 7449468967) (lf 7449468967)) (lf 15235326147) (lf 1826911)) (node (node (lf 6241361941) (lf 1139548160517701820) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608782372) (lf 14228185172) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410282221763) (lf 13134568226422339960868)) (node (node (lf 12013887651) (lf 3522841) (lf 12013887651) (lf 12013887651)) (node (lf 136902151184553) (lf 102266661453876) (lf 136902151184553) (lf 136902151184553)) (lf 696403) (lf 15638241449))))) (node (node (node (node (node (lf 548883) (lf 9150666052579048063144) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3490077) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638710399019) (lf 126455917625396) (lf 34638710399019) (lf 34638710399019)) (lf 680003)) (node (node (lf 1302663) (lf 9298240007368015970476) (lf 1302663) (lf 1302663)) (node (lf 101716705222793) (lf 3293515) (lf 101716705222793) (lf 101716705222793)) (lf 4362592303) (lf 16711884953)) (node (node (lf 10671546515) (lf 679987) (lf 10671546515) (lf 10671546515)) (node (lf 16040468655) (lf 3252619) (lf 16040468655) (lf 16040468655)) (lf 8338874188302428700867) (lf 6376087583)) (node (node (lf 12684861595) (lf 770110) (lf 12684861595) (lf 12684861595)) (node (lf 103916265447603) (lf 15435874311) (lf 103916265447603) (lf 103916265447603)) (lf 129207314800843) (lf 130307766132901))) (node (node (node (lf 303109) (lf 131407546245323) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3522857) (lf 125906229469349) (lf 125906229469349)) (node (lf 7010609527555859234970) (lf 125357211287616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 46734814781461)) (node (node (lf 1204243) (lf 110620845065368920025317422) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 3539287) (lf 129204361732267) (lf 129204361732267)) (lf 35738356162593) (lf 121510733439179)) (node (node (lf 119307280507029) (lf 2039929) (lf 119307280507029) (lf 119307280507029)) (node (lf 91882494582086001678942224) (lf 1187845) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 125908377247941) (lf 17248788697)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (node (lf 12416508055) (lf 12482723857) (lf 12416508055) (lf 12416508055)) (lf 13758980293) (lf 13208364209366475784230))) (node (node (node (lf 9740061023700435124228) (lf 59930565189709) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338443943) (lf 3506485) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738221977645) (lf 131956025983066) (lf 35738221977645) (lf 35738221977645)) (lf 990910679573217476)) (node (node (lf 1220629) (lf 62129856946225) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 3506533) (lf 7315234859) (lf 7315234859)) (lf 141300197744817) (lf 1810525)) (node (node (lf 7969822190145161560200) (lf 9445854497302006923448) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855301943827497287824) (lf 14630821978) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027382921) (lf 7181492323)) (node (node (lf 35736342732825) (lf 3227913) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023605) (lf 16643981329) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 1908841))) (node (node (node (lf 1417373) (lf 132507057873069) (lf 1417373) (lf 1417373)) (node (lf 57728186064937) (lf 3440961) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115557138605) (lf 138554572243056) (lf 106115557138605) (lf 106115557138605)) (lf 1540282755110715414)) (node (node (lf 99516339658901) (lf 132507057856721) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 3342701) (lf 15906349229) (lf 15906349229)) (lf 9445602263833815416992) (lf 121510733455517)) (node (node (lf 120409073868947) (lf 139105067180253) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824099) (lf 10200743943) (lf 12550824099) (lf 12550824099)) (lf 50033081294923) (lf 1876069)) (node (node (lf 2886000675) (lf 3227925) (lf 2886000675) (lf 2886000675)) (node (lf 16711688377) (lf 98967321215016) (lf 16711688377) (lf 16711688377)) (lf 14027448525) (lf 136905372803303)))) (node (node (node (node (lf 1335429) (lf 61030211084331) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3178785) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584834534455804051498) (lf 138550545711156) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14698586323)) (node (node (lf 1695903) (lf 62129856929895) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 3342673) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11732417495893935505438) (lf 51133398278171)) (node (node (lf 48932092846103) (lf 2023635) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819226791) (lf 3375485) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 14967070879)) (node (node (lf 14832378013) (lf 141304224751857) (lf 14832378013) (lf 14832378013)) (node (lf 103916265447573) (lf 16107044871) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398212802) (lf 1062977070778040484))) (node (node (node (lf 1351813) (lf 131407411765419) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 3260715) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9224218816401005428890) (lf 136352327729216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 51132995510293)) (node (node (lf 3422740499) (lf 132507192058063) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 3440987) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 122610245066955)) (node (node (lf 101715094462601) (lf 8120893496) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783085) (lf 10201636888) (lf 106114751783085) (lf 106114751783085)) (lf 6912860231) (lf 17248788641)) (node (node (lf 10805829783) (lf 3260675) (lf 10805829783) (lf 10805829783)) (node (lf 16577454247) (lf 14227767313) (lf 16577454247) (lf 16577454247)) (lf 15906513101) (lf 131407277777063))) (node (node (node (lf 368657) (lf 68727060930661) (lf 368657) (lf 368657)) (node (lf 15503515811) (lf 3227961) (lf 15503515811) (lf 15503515811)) (node (lf 68723839311901) (lf 128658162139236) (lf 68723839311901) (lf 68723839311901)) (lf 990909030104334484)) (node (node (lf 29139004497941) (lf 111225344864161882050265136) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 3424615) (lf 7315234853) (lf 7315234853)) (lf 141300197728441) (lf 68725718605901)) (node (node (lf 50031738707987) (lf 16980598971) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557187619) (lf 15436128358) (lf 3557187619) (lf 3557187619)) (lf 15638077637) (lf 7181459491)) (node (node (lf 106113677910169) (lf 3260685) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737953443865) (lf 92369177608216) (lf 35737953443865) (lf 35737953443865)) (lf 14027448519) (lf 66528037642343))) (node (node (node (lf 253969) (lf 139104127639757) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 3391811) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139101174472861) (lf 8120901657)) (node (node (lf 6641530511650192507012) (lf 132507057660081) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719399) (lf 3375473) (lf 3288719399) (lf 3288719399)) (lf 5033746499) (lf 16980353237)) (node (node (lf 1286173) (lf 141304224653501) (lf 1286173) (lf 1286173)) (node (lf 31339638579237) (lf 12080021511) (lf 31339638579237) (lf 31339638579237)) (lf 58829979607107) (lf 59930430971973)) (node (node (lf 11208532131) (lf 3227927) (lf 11208532131) (lf 11208532131)) (node (lf 106115288703145) (lf 119858042454056) (lf 106115288703145) (lf 106115288703145)) (lf 16174948559) (lf 136904835915945)))) (node (node (node (node (lf 1597575) (lf 61030076801067) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3227941) (lf 95119098552483) (lf 95119098552483)) (node (lf 11584834533905444192282) (lf 125356808634426) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14698569875)) (node (node (lf 139273) (lf 7584210991) (lf 139273) (lf 139273)) (node (lf 58827026571307) (lf 3473749) (lf 58827026571307) (lf 58827026571307)) (lf 12953575599) (lf 12765570287955625000986)) (node (node (lf 84628054144109948558278664) (lf 2056371) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1450033) (lf 3473789) (lf 1450033) (lf 1450033)) (lf 14295802051) (lf 17248805085)) (node (node (lf 8117414157133615939732) (lf 141304224686273) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846777897163571348) (lf 16912449543) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497035) (lf 1892455))) (node (node (node (lf 319495) (lf 8781713157805590528170) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3178801) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738222026797) (lf 126458065109076) (lf 35738222026797) (lf 35738222026797)) (lf 12544200348022960848916)) (node (node (lf 10134659219) (lf 1080995317913796814) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 3342685) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 138003676356763)) (node (node (lf 119309428007061) (lf 141303956299961) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607919) (lf 12080685108) (lf 132504104607919) (lf 132504104607919)) (lf 15503843527) (lf 1153043565163184288)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (node (lf 1107989974287270054) (lf 15301640209) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 8707854109071898132676) (lf 127008828350631))) (node (node (node (lf 630829) (lf 68727060930605) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 3440955) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557187757) (lf 128658296356966) (lf 106115557187757) (lf 106115557187757)) (lf 6376071191)) (node (node (lf 83417800140907063963435012) (lf 132507192107241) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 3178857) (lf 11611234469) (lf 11611234469)) (lf 106115288670369) (lf 12839352759550854397980)) (node (node (lf 102815008792731) (lf 1135045110511911098) (lf 102815008792731) (lf 102815008792731)) (node (lf 11289668610479358230546) (lf 16107217008) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 15638143185) (lf 15369789635)) (node (node (lf 10805813401) (lf 3211535) (lf 10805813401) (lf 10805813401)) (node (lf 11511056563710483300376) (lf 116558433779736) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 14966972619) (lf 62129454227497))) (node (node (node (lf 647175) (lf 132507057823917) (lf 647175) (lf 647175)) (node (lf 128104447402149) (lf 3195205) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808194401697964) (lf 16711885013)) (node (node (lf 7822230220957885309060) (lf 9445818464107210014928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243499) (lf 3482023) (lf 4228243499) (lf 4228243499)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 2214830101) (lf 1153060609606910140) (lf 2214830101) (lf 2214830101)) (node (lf 29140480991253) (lf 12885426183) (lf 29140480991253) (lf 29140480991253)) (lf 113813212455107) (lf 13134568226422340206628)) (node (node (lf 11476983971) (lf 3424537) (lf 11476983971) (lf 11476983971)) (node (lf 136901614280873) (lf 131952670539816) (lf 136901614280873) (lf 136901614280873)) (lf 16174948557) (lf 132506789388457)))) (node (node (node (node (lf 873787397950718084) (lf 13355938164705535279146) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3375401) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399648923) (lf 136351925076026) (lf 103916399648923) (lf 103916399648923)) (lf 48933972369477)) (node (node (lf 1187977) (lf 7449960527) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 3408215) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 864796144299262110) (lf 122610379350227)) (node (node (lf 84628054252200188107194376) (lf 1126035161941164210) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62125695672361) (lf 1105925) (lf 62125695672361) (lf 62125695672361)) (lf 125908377182403) (lf 14967054497)) (node (node (lf 6375612447) (lf 17249018049) (lf 6375612447) (lf 6375612447)) (node (lf 12416606375) (lf 11274616849) (lf 12416606375) (lf 12416606375)) (lf 6241755205) (lf 13208364209916567371846))) (node (node (node (lf 1368199) (lf 1941613) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 3375413) (lf 96218610196643) (lf 96218610196643)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (lf 121510330785941)) (node (node (lf 10403111059) (lf 1080995317645164718) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 3375461) (lf 1417261) (lf 1417261)) (lf 106115691389105) (lf 9224371956933029675162)) (node (node (lf 7969714099905612644488) (lf 1153058410315186392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 12885991488) (lf 132504104607913) (lf 132504104607913)) (lf 14564253893) (lf 6913040483)) (node (node (lf 14966841503) (lf 3547567) (lf 14966841503) (lf 14966841503)) (node (lf 1107989973884518550) (lf 15704342545) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 7449747535) (lf 8781695141208057757862))) (node (node (node (lf 1679505) (lf 110016824881924623227781164) (lf 1679505) (lf 1679505)) (node (lf 31339370061861) (lf 3277119) (lf 31339370061861) (lf 31339370061861)) (node (lf 103916399665309) (lf 131957099724906) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755513466950)) (node (node (lf 117108257235091) (lf 141303419363561) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 3457387) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595545776) (lf 16980353243)) (node (node (lf 120409073885339) (lf 208915598770236) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170899) (lf 16912523388) (lf 12148170899) (lf 12148170899)) (lf 1044953874094915720) (lf 15504007331)) (node (node (lf 1335331) (lf 3326223) (lf 1335331) (lf 1335331)) (node (lf 12416622745) (lf 128653061865496) (lf 12416622745) (lf 12416622745)) (lf 16040845519) (lf 132506789404901))) (node (node (node (lf 9961593105864873607174) (lf 139104127590573) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 3342663) (lf 128104984289445) (lf 128104984289445)) (lf 9298023808193998979228) (lf 136903762026649)) (node (node (lf 10256524826167014998022) (lf 9445818464106941382832) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449600047) (lf 3424627) (lf 7449600047) (lf 7449600047)) (lf 13624729795) (lf 6376087631)) (node (node (lf 6241624093) (lf 1153060608667254972) (lf 6241624093) (lf 6241624093)) (node (lf 11363464596172608782356) (lf 14630469639) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206375243971) (lf 130307766132963)) (node (node (lf 15235113123) (lf 3162395) (lf 15235113123) (lf 15235113123)) (node (lf 136902151184537) (lf 105565196386356) (lf 136902151184537) (lf 136902151184537)) (lf 6107603027) (lf 16712081641))))))
set_option maxRecDepth 524288 in
private def p2472484 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xee41df83eb046a36424fcc99b16aa26445ae89230052009c0118d7719e60f844a28481046a1f1c4028b3104de35645108b4d136e1f845608dd4937326445ae899f167a0094011811f13ea27dc4fc89b7137226ec5498a67144a370c59a8dd31bed370e2258dc29bf3246c41a4df79246009c0118d7719e60d641f08481046a251425787c7086609bc1ca8277166137d61f08944821f04340874df390ea01b2513c9bf144d37c637e8dc494472c245114def87d620144a24ded9bc225826e3c3c11b8d37ae01480271a29371e59380211b8e11a449587c70f961f3c5a48b55044e33826f4c5250f19379e43c89009a332c9c01087c70f9e1f2c68c8b551692119c23484b90bde01b46f2c875120136c643c8db09bc737944928de29bcb34dc1248de3969a261444989a116a937866428a429baf321454a4d3f9bae34fc59e4ddf9126377639f879e9bb71cfc3d14d3f8782248c0858dd9166a0f2469f4dd992460d646798d771b7a125c4a088051bb21fb45a64dd9963e00843cb8253003207bc1ca839908d219ec0784dd78782248c1e78d3f9a7e2cc26eacb49109e1df268ec2491a3a2d326e9c6771b0e2d026e8c73f11261f243d04d8d892236326e7c2490f79195e4cf8b3c821f03e401380250cd219bc32b810f16b2248c6e6899f1322266c4c38b3d16ba2d5424084851aee2ce459a836108960ee41c283eb14822cc44db832314ca12d26e6c9230052009c0118943127e0fac1f387c70ffe1fb43fc8b31167a2d545a68b4906461cfc13987791b9736cc5104dc9914a26126e3c92b1a331f1c3e58d189b8b224c4c14dc3804e0094011811f070a36d44fa4dc1861e024a6dfc7e7127d36f61f089429b7736d453245bf8b7e260a6dcc8a3130536de1f989429b6b2c4c5204db396262b026d8c87b00d927ee55d89fa9b5f1ffc49f4dad91321e9a6d5c6ed1b53148432349ff961627fa6d3c9870b962612500cb0d140136961b0845b0855368e6c389430cf62d026d0c0270492089c5a68b491b3f213c3e48ce89b3b1c046cdc481130d366644a89829b2f11ac1ed84e09b2b0cfc2724d938e1a161c3604d9184d22cc26c7c461085536361b083b89b171c044c34d83804e009422583851482360c5214d89912e26126c2c99b16aa248c01380231b0a361c5a08677128a1f1c4028b3104de0c8c51284ad137629a26c3c029004a35e26c2ca93152a360e4db89b914ca2c544c284ad118e257a665c94f164e00846654d81932235fe49183e11afb1a044a14d7b8a4e01b26bcc5fd0c6935de491835907c20ee26bac43b12c135ce4dd8a249ae3242451f8b1d15f535be28d86469adb21fc0364d6b8fde35a61fe89409acf07c415c4d658382358e37e89829ac31bdc4ba4d5f96262c426aec99f127d35661f08d589ab722944c64d599a3a250a6abc3f312813556462895c9aa7253435f4d51900a34926a7c35907b60ee26a6c5f90e71352e11383949a931bf44c34d47867e139a6a2c88d0f7934f63078d3c9a8722344c24d418b121b12649c535192534fe40289409a7b1b6c35f4a49937e292269dc33f052134e6236806c9a6f0d641ee83ba9a6b26f454c4d339326250a698c7791a5f18d4696cac515ee2a5a695ca991a532aec5234d2796262a4a692c3f71289348e3bc8d219976291268ec99b1a39347e3a388990f3d34765aa8d1b9126261268ccb49163e0084113839512360d7c1ae87910a32007a68bc84f1691345639f8778999725e421789770dea16d46654d1386ca0d8c00f4a1b960e286a688c9931a1f0f9c4a04d0d881e294e4e08a529a17197c2e489829a13009c01283809a0f1fd4682c5250ac5340e3f0893e9a0321a44a5897699ff19ec49f4cfd8a5e197c2e5879e99f722344c64cf993b229f65838a7c99ef1d1c48446ff8c0a1bfc297865e99eb0f6c23584e699e70d6449183e1077533c64cd893e945f2bac5174cef869a11041be4ced963a2b2a675c5b100d933a639f877699cf119c0364cc78b52331a672c2ed053d338e27585930ae2144c5408b0b14e933863c8878f0b6621dc0364ccf8bba333a66fc2b5107933763a088411039336e454883c99b3248448f4cd78e82211440d4cd58e822114647881b19a72c3c668cb1d15b1333e1898092999b16ac665c2db00d933261578430998f16ac4ba4cc5923a107c35f4ad195ee2b42645cc8b0015330e06386329983080c3c94cbf82ce1afa65ec50d0ee932ee4dd8ac4997319843198cb199622a7265bc9ab019a32d64d4800a996719a43194cb193822a42657c7930f1a1fec1154c9d8016084464e4cad8c2e185400f4cab8dd201b2654c465192d329e41a883d05ce16ac03649d793ae272e02c89ab1395329644787a0934b26940054ca38ec2162441d4ca181aa327e0058c9d80b2269458589c899371f543bb4c9980fe17944ea8b0b1515325e438886f00d932561ad84550855324e48d891118f932464278c8f8896257a646c5330b06141a645c07f13522c344eb4c8993ae01fa643c95d190b26e458a4c8389fa13e44194c8187d2051263fc7cf125931f612487c098f71f544964c7981d6193263bc7cf125531d6113879098e7301c3e78c0a98e330dc3e78c3a98df14943234c6d98da314c62d87c918c931b66368c4d0f9e3142636c7cb0faa3162635c02d017206140b4808100d9) (ReplayFast.packedGroup 6 0x33b45874ed1963a2bba767c0a5013e1f1c3ec85630a4a2ee2766c0eb028d3b2e05180a11b361392752c0a5013e3a92764ca2704e53b1e44787470f3d3b161b084289d87083c6744ec19baa23f275fcd9b08553af61b0842a9d77029405188ff12da23ea67cccf900fd3ae60698380959f2c245674eb78fda24fa4e0c90915f6270451f8abf070218b43bc4eb587ca0512759c67112613ac64498891177a2f04757c75b10653ab624289869d5719c4754c3d3125d33d605180a119e926ee38989ba9d4f0d642154ea18032006c3b24cb9953e2c4c57e4cb18cbe32c43184a9d8142027c1e083d3028a2e724ddcbb113762f2465c86fd0d8e2a745ce866b0146027c495892f0f8e0f041e683d5174a2e847448293177a089c7378bb8953b19ac2fe80a50142027c0a2813f0782031c7458a9113822a7432f89310a561f1c2b049bb8e2e26ec4db4e3b886625824ddccb917621bf436380a50142027c0428b6500b62cac38b8dbd13762e7409f80f5003638ec49f89210a76158271dc0a5013e02145b2805f16561fe429487ed0a76156a562cb1f1d1526ee6de8ba50bfa19b40698e8b15222a5c4e089bb153a2b1449183eb174224fc71d865e9d3f083c1c24e3b9c761fb45de4e3b8f8e14ac052809f0ff2156c5dc85091a2b083c68a4cb981f22ec437e86c70142027c38b8e3b174a32e45e4866b1d3e031c0698b9d1cd2051a65ccbb10d8e1bf438b8e3b174a03e42fe8ea1173a19b40698cb89d43028404f805b1656040c1f680f5028d38ee7508e3b1b7a2f2271dc0f90bfa19ac3308a9d13822a4431885090cd63a8c00d8103173a029404f808516ca158c2ad87c70a7638ec4984ea58f8e158a751c0a1013e02045b2810907be051a750c0f9018e36f45e4866b1d3d36f64918dbc9d3f17f465c4e9d818605aa74dc08116ca03040844e998646233274bc88d11f53a562fe86309d27028c04f83eb1c3d3a4630b81689d1f1a0c5ce4e8d9742387c5de4e8b8bfa18ca744c0a3013e0f0470f4e87849e1f12742c24f0f813a0e4a686df12f13a063e3855c9cff224473ec485130939ee44889829cf322144be4a6b8b1a1b124dfc9bf14d534be697877a9cef1a045e44e759bae258a739cc851cad39c64b18c85990a2b0a72dc3e11cb539be3e5892a9cdb1f1c4954e6b87b6139a734c3c1125d399e3ec892a9ccb181c4d24e638cd224c2730c99512fd397e3008603193d39760638d909cb70d641ca4e598e82211c28787749caf21144af4e5587c20e62729c94f085139463a088410faa1dd265ac1c7019e04624d4cb0d135126ae4d5850d1969275e4eb807e9c9f19d45d84e4d904620742cb85709c9724ac5e44e49819e0dfa6bcc0d31af1391e44c8bc09c8b22643d04e43878e0d3421a837c9393272402c4e33814a028c3e387d51c65390624089849c7f0f1c4974e3d8bfa034c3194e3b8fe20f545d04e39879a24ba71bc9851c6b120421449a79a5e1dd24d2c9a7134938ce4808bc49c632c6469a86329c5f112c4b04e2d81a60dfa715c775190f321c5614aed80fe229c4ee8ab915d938a614c829d0d2e1a540a5814f0ade15ac64f4989890a2622540cb0b150111e627c85a70a5111de23c806708ed389e30786be9ac3265c7128d3910f23582712c97912ee1be46d84e238e7e1d0462d88a918c137962fb8de49c430f8c70fc249052134e62378d389c3b16bc2d6878c9c3722c412687bc9c330f8c1db4e159c2a385e379887d12e938566b68e109c27076437a87349c2325d44bb86f51a71383e2da806d0dea2222706c5b10a51382e45888fe9c0732ac43e887f1c0538265a78b4b1c0f1d4c3c84e05995621ec43c8e0395b201b4700c46f12f132ae4ba897708da2b663758caa8d23258c58789c115b22bec40d8691121137fe1fd8dfd83b605126fdc6830e7137de23583969bc714dc3dd4dd98dfa375644689829ba714643c84dc7866a23fa6e1c4810771368e480830711ed368626a83949b230d641cc4d85907e1e326c1c0490289356629286509a8f0b8c0364d3f87f2250a68ec75b0f75346634389449a0b34841c24ccb96122a8258fccb10cbd290658e8a9c93bf248c4a044a799da2afa087c0f9021e129c5ac8a4107aa0f341e98b31166a2cf41e089df121a24946e38b4c93bf2c9c58f8d371a9e091412484810932024c5a68de313bd297e03f848f13b62bac52f4a93844e1fdc3c74a41894e2d64087892e944b19d432549f98bf234124efcd19125526f611387f70eaa21843c745bf8b7a16fa4dcc3ef1a8d26d61ad8455072912a603f89b513bd129e07c84a7095234fa4dbc9231285195e2208410895312a46bb8cf30cae12041e78d1d166112a659a83c50cad129e08780f9094e37342548b3d136e2cd41f389231b1a2ce41a68027004a0e0452389bd1532368a4dbc0f9021e129c6e684a9167a0f9c0858dd88953009c0128677168235fc59a8d87152e2a644dd89bd158a291c1c283810866112c21a834b120a2d7459c894f164e00a40138021199625dc4bc8189107e16d4036877b10fe2d22253c0270046267c4c8899b167a2d745aa89b9094e2cd46bb8cf306b20f844fc8481046a19dc5a08d851b0e10cc2548a93152e0e544db89bb14422b141348da11661129e4918027004a008c22583851b0629042408485094e26dc59c8a2106c2)) (q (ReplayFast.packedGroup 6 0x10cc22d8c3f109e257a7b6c84f1ec13b467688aca9ebb0f8c1b083b7048209146c68b7d17622d0c7ae86690cde2f5c08180491e5e076c00f8147012614cc2f6856104f213747b5c45508b203d27b4c60518653d761b083e3076e3d744468249186e224c61d8f67867e200c7b2c9a10bf223fa7aec3e306c20edc1248c3712561f1c63887cb067e30d44c18bb116863d747b1c1d9134217e444189009a970f8c1b084551a953d864668f5f92be357c5784f5d97622d0c37e870118662684270845908ae01b42fb86dd0e6d3d6e61b8bb116861f1c63887cb0fa630d45f6833f09ba116422b888300da3d66291878c9eaf08d407c83b49be710c42148187194d220e43b8df29103220403588829eab1ddc3be87430a213d4e4a888349ea31cfc44987a09e9f09241db4f4d8fae3a627a5c24f077d3d26034806711093d1e30786e512f2389c7a2c6bb05ce061c663806c9e871d4c1dec5370f810ed61de89110769373e4928dce9e831c2c4c34e858ebe24947424e9d86c2247c214842f093a3a7279fc49d199d3cf637c86f700d93cee37986f500d93ce626784bd076d3cde034806b08e93cd60df849e9e671f2c4964f3187320e540c880f09e5f126408283b89e5b00c43c84f2b95fa2422794c21b0f1d370601f8dc09e4f00b4018864c9e4b1fcc3ca4f1f841e3c7c7614f238d7e1b04282858c9e431cfc3a08c5693ab2c2c4ea4f1f9a420df278ec4f90b193c6e3cf84a70ee93c6601681911b6132e64848cb90cbd3c5e01680310c9d3a265de838917922ee445d86db176219ac49587c70fb22e84744892e95d32c2c57449f180fe03fc4ed8aeb13e13c561a6837c9a5b34b43bc43899e220e2275dc84512b92b0e19188d487230e443c84389979a26ec05280a107121a0439c438987122ef4052809f16ca0214363872713362f1475d8bb90e7e213c3e48f0d12ba14ac58a855b1612142456187749d771fe42b185610a3214ea57ac361077d2a5633d8eba87131fb457a875b1176254449089bb014a028404f8b2b00be1b1c36f86db179a2ec42fe86810ac2158c29a87390a1214a44cf8bad128a0e2458a8b09152a18c433683ed17390e265958b6512ba38bc41f8ba507121e3a656cb0915291096212891e95eb1fb43408921127e266c4908bc11e222f345e2884300be017444388bb01062cac5b280850d8e25744cf8b17117a2eb457b889115ea26142428ba91d2625541b08ba1064623343eb8bb90ea61e3c48f87bd03de32b2789cb0915853c4636f88ba87130e241108cad123d27de58489f69e1f1fcc4a24f0d909e377c769895c9e1725445e04f098db62ec2783c0e5072d3c1641884309e07224c4488bbd0eb62f0276cc94d10d23b62780c3e309cd344e5958b651a253bc61b281689d1b1d4c73bc359123d22ee4dd80a50142016c02f8e7711762ec437d8739132a3bc45e28e8d179122ee37788ba9dff197c3cf8ad115453ade4918dae9b7f24846df4e479c8e2ef2758c9211d6d3abe4468eb095431fb44a248bb917639dc5da89bb014a0284363873915423abc5e44ea58fe23882550c8bb177239dc4dd80a501421ce47528a9d178a1f545e686c7176a213c4ae8b1516122a841e0809f0c0a24ac3378b9d028a051c07c86450ab614ac77ec7010ccd2a764d0899b175a2f241e38a9c9d4b26ec0528e7701421ce445d8bb50d8e3abc5e48efd0f8e029473b80a1176a2f3445d8bb9013e1b1c7528c7b0f9619145e28bbd0ac214ac38086051dfe257458a8b091542197c333866f01f204fc5ce4eff814a028c41f884511f622a45e04efd9376029473b80a10e722ed445d86c71d5e24b45e44eaf8c0a2f345dc805d00be266c4cf8bc511162eb4427870112ba2c3c58e8aab0d2a261c4c18e7b0aca1214446889317822ea45de89531d5d3bee12187bc9df312041db4ef78eaa254c48f4caf8fc21ef245dce771176017c02d86fb176a1c0465789829d771fe47654caf9d961f8c3fa8bbd11262f1245dc8bb195e2f143fa8eba995f32bc5e486ef17623a36051809f0cd624ac49787c70f9e1f6c1e08e8c9deb029405087389de72bdc57a4ef193221ce2765c525014a027c2b14caf917632bc5e08ecb178a2ed4773c7011cf532be041805d1656021402f894b10d21d5441a88330b16007427c8505056e1e34657835b08c2247c49a8976917739dc04180851dce22ec5e488bf12421f84775c991127d22ee77388bb01060214775886911793bb60a38b9c9177020c04287550ea622ea775ce77176a029404f86c71dd62ef47768bb10bfe3bbc28487e30ac214ac335870119613bbe3f1878c9ddb1f8c6f44a9d953a2e92775cee7010602143cb88be9dcf39dc4dd80a501423b9a774c7f51bd13b9e4ca87389d9721cc05280a3131e1fcc4804d298ea6089c3f2879095332a64694837e9cef3b2c73b4ee590823b8230cc019003a1862765cbb50e023b2a771c7f512013b863a0877693b3276403f4ecb8cd23b2c4974edf8fbe1e32765c7271d9633d674783d3079a2eb467a8ba49d970f04393805b00be1bec33c8ecb173a0f4c5d64edd87aa3a245d04edb90862572535c01b02ce29aa669ccd310393b6648e8589194610943624ed7907e1e3a751cea317413b5622089609d4738845de4a9d87a62a745ce810301d63a8a4ddc9bb010a020436d87109da7) (ReplayFast.packedGroup 6 0x1f246ef401f96ae007a57fcb4315fd2bee59f8afa95ef2d7c57b4aeb96b62baa55ecb5315792aee59b8aba95732cbc55c4ab1969e2ac2556cb4b15592aae5998aaa95532cec5544aa5968e2a92584c9251e952c1e4a78d8e960b12446d240939656024a530cb2b14c100ee015803a960700bc7be4b0186023f0a025c02b0095011604b8044808f025c023404580660112023c033008d024e5918092802f005c0494015802a024a009c0130125007e5c8801e95ff2df400f4afb96f2007a57bcb99003d2bae5ca801e957b2e3400f4abb96e2007a55ccb69003d2ac65c4801e955b2e1400f4aab96da007a554cb75003d2a965c0801e94c32d9400f40898112007a043c087003d0106020801e807f00fc00f403b8076007a045c08b003d00f601e801e80b3298402c400b94c2002a03fcab900fd26c655c89b0950f2ae454349cf95d6273a4d9caeb136526be57589ae86af2c1c1ab49ad960e26b2541cb071551293e5838a4e942f2c1c50b49ef960e27ba4f3cb0713cd271e58389c68ea32c343a84a73961a2a0a515cb0d145528565868a1493cb2c344f24a29961628a24f5cb0b13d528365848a0c93c32c244f04a7196263caa503cb13140d29be5898aac94ab2c4c52a4a0b963a282a536cb1d15550b4e53682d2835729b40d5418194da060252dca6d14b527f653689fc93a72aec4e940b5957602d251ecabb156128d655d8aa489eb2bdc27a49dd95ee2772484cb05121128ce5818908941b2bfc4844a0b95f62422504cb0112111d4655e875089eb29cc27a4a0794de13d24f0ca7109e90d5e51e835685a728d416949dd94660b4a0d5ca0d0355276e50581aa830328240c049d3940e060205ac9e1016901fe4ee807e939f276c03f405993a601624e6c9cd00b126ce4e78058801726cc00549b19362002a4d7c9af001526b64d6800a9f971f3c5e28b570f8e1f4c5fb82270a4a1e4448c875717221d6400f80e50c9e246c1cd81950f2a0b9c2da806c99bf1d8c4a98cde9e1b1f247864df392a637ca78dc73f1e3529ae30b8a6a9c0b265c7024df992a637e265ac3c5196936b63a38dac9f93253c4bc4f3f80823cfa7a1c7e31e8535a63fd8d689e970d8c7a54fc1924a3f027a7c9251e9d3cbe1f28f2e9b1f0d6c6c74e8d924a3a32761c7cd1d85386e3af8e1a9c2726647094da5929e3692194c09b0651336e3ad8cda864f026c193432b81360caa0e5c0990395072604c81c881b3009406c432581360c92109c02704250856013821481ff00d407f423b806e08ea11ec037047914c601c85308a2700a42894ce38052338a288c0290a21179604e85e4808b008c02240478046011a06bc02501ad331648b8cc49efb0b5c7be4f8393263e0a7e3c3f313693f0e0518fc29d271fbc7494e0d8062383229dc0410a7503be01680ee81e700b407940f1805a03c207ac02d01e90d0e05183428683028c1a0434781460d1a1a4c0a30691077605081dc809700ec0254ce585823392667c041199d042601e810881ef00b407b434581460d12119c02f0465094e01f8252994725446514529806214a2118c02f046108b6017822c845f00bc117422b805e08aa7bfc02d1efd3c762d38f1c88f300c423c4fc58ff625127e1c2d506893f061b08f4e9f7f01ac23f4fbd8e0226327ddc89113093ee62c386ba99ef179c2ad4afd96262bf467b4279892209e27dbc86312ed3ed62ef85d111fd3ece47c85d312013e0e4a78f829f63161c3ad88b310653ebe02485609f5b224c7204adf95ee2b7a7d5c049028d3ea6414878e9f4f1c044c14fa586fa290e5848a429f471c046194adb96262b6a7d0c18309c135ae4908d6a9f3f148c3ca4f9d837210aa7cdc86510ce01b27cccc9712ed3e5e156842893ab275403f4f958af620ca7c9c2db05713e462298960819f033c229837e9f1f05f41bf49d180b22ae44e84f8d8e02181432f4f8b83261cca7c4c91d08553e1e421895e9ebf3d7c4654f8583b2138a4d4c9a9001537e66fc842894f32c1c53c4a77961a29da7c1c45b12ed3e064208c389eff02e40c280f49efb07c41184f7b83f207dc2144f799226246c3aa8759057210a27bbc203046a0a2a7bac0490ac52c462198b131622257a7b9c2d708513dc62f987329ed722644c14f63856a10a27adc5190f190ece2fc890084f32ec45a183e304f224344928923186e30f41d987c718e21f2c7ad833f1ec630d21d9c2790766248c61e8f6b12553dbe4468f669ed730f4334866f17ae251e0248dfe87670f8c13c8923187a249461b83b3128e1f1c63887cb067e30d41488d4b009230045eb8f5d8cde38e24a3c279124630f44a38bd715df19bc4954acb852a33724a3c94707c62d0c081804903b61a0c2708f6b028d251e4a389a11875251e13c83b3124630f44a38c351256352c13c83b3124630f448583e306c22d0c334866f17ae1ff408181db00920a440a384d301ea0614215494784f2249461b83e3124630f4495873f112630f4337899917ae30fc024884f128e377c560c6551305251e5668acb16262c745608aef0eee23341018317051109e61f18f5d187a09e43e38f6f0d02251a7b7cf5d133e30f213cc3e31eba30f44cf8f5104f230ec40089409ea31fec4a0427986c20f8c1db8235049230dc7ae8c3d133e30d47a88acd16262c444a08c3507c60d841db827909be))) (q (q (ReplayFast.packedGroup 6 0x290c52b512b8dae26cc55a5129802a2aaa893c01515d534361a68d0ca24b32144af51238fe6343a40bc9cf102e27a400280d8a2430cf4480511f9132316a88ec9831b72223462d89250fd21d6c47c87bd1ea60c0c19e824f056d446e1058382a21b254461e860f17922d6c629910d0eaa31ac07480df0c8e3d4c5758527055601b24dbc3e7136d44661f3911792462d9288ac8130541444e5bb8b7b16ce248c81351118a4a1e52887c5250c99205e4e78c8913d2429406c80ab0152283440b8414a21b30f4307864aa2171fd43c751098eb61ef2883cf1520ba44161028c9e815b18240568660a207147c3235101869a41741bf89b3015228140a950ff869a2c545878a43141a294c208840f03da205c15080530416054c87ec0cd070543ee6d390f7869a11044e789d5140a43dc76a895f0da61b544e48d0da0ba0b1c6868a3ea1ef0d3458a8b0f1486294c87b8410a1f303541c150f7869a42bc1bf90f5819a054a879c603019a18ca878cad11411342e3848d0aa1df1c246dc508f929a1b944ba89790c1e423c7a250ed92421f12875cc0b1126301a874cc091122302a873cc0b1f763022872c94d12f225dc43f8ad8a1c71d4c3c750e1a1be282c3bc83531355437e3a28743135143761e18435090a0d3451f8a471b6a294c69a8a650822103c4c28987095e12b40d282f90b9605c418e89d51912283c4e48a010392054c069866d0c123a2c2cf86348c03180430189a8a1b714243c850d98eaa1e3a86bc1f7056d407e246901ea1ab42fc64b8caaa1a70e043a08d70a1a3282c55f8776a19f025c04d8272a19b25345ad8bc91c06314a865c7f511f1432685c82a09957253465550c7912630a2862cc2720fa1fcc4498c2ca18731444488c4ea18330ac4488c2ca17f25343758e00a17b232c13188d0a1771a1c75850b98c0242de3a68a0ca16b1d8c1558f52a16717f433050b18bfa2832857c34d087e42b606a837ea15706cc27150a9802e004c01f50a7903a165c41150678f221e340f79066a14b280451582a1082a02a40a9509f8ea6218484f50a38a4a193a850c753213f1f7c3c7509d989e39ec628509b8fb224b284cce7b18c9425e334892ea12b083c3be508f88de34e466385b30d86423c327509398ce224c62e4f45929a25e44ba8f450d7d42467568c229e8f175c78e4f17929a1b944bc897505ce183c78b8f47211a06440368cc70d86423e05c8feca11b183c372867b0c9542263a789a921123222845c8a90f754226245908791422612842c5090c69420e1e5905d869a4172313c3811206189c3bc50818a562c2a83fc6010c06269283ecc270fc230a283dcead17fd183630689aca0f33ab45f55077891a261a83acbbb170e275a839c74d0c1629c2838c239046e322a837c75520db2184774506b8a1241a63c8878d20cf0b94115506590e623da831cbf920963192830c3230959417e1e5892ca0bb10f482dc20b06f90786139827103c208f282cc60d0c1605346455057879624ba82acc391cf630ea829ca57155e38a420750518c6a0e04827c5090406381a826c7f30f1d412e19183c3095941261ff89489a1f248c68750478fc2248468750458ea61f8449087baa0871d4c3c650418ea637a281fc48d0916275a81ec91b077140ee5ad8bc91c22318281cc7e7128140ae491902aa06f3ac461450359246250c1f383ed17a927761068437063a0a644ee5033924619fc8155031829e327a813c67f204d40be1f38b7099f300e424589830b9233e42984e119296408437c86f7192e38425dacbb5002e004c00a8aa4a05b144c0058a7aa0570fb44a15029869a29c2813c3ff128540965368cd11c522072811d01702a1277642489dca043252c4ba897908de325a80fc48b13e140761b182528b8300e42e08531001629fa80dc50f0c6140563a19014a0331a5c3198cad155d405e5008c88a02b1d1464550138c0a1982808d01107a20f1c5f3501197d60f2c5ff4b6d886a2db2807c2a7107140362e885db0ac1402e15a8df2a01303b42348396a00f220c03690058a4e1e4a801c30d06220802800c24d0f893ffe6298e5718c13ff615a8f9b10693fee7cd88329ff302442eb8ff7907a2d1c15b4ff58fd21eea7f9c5db0bae141a7f8c5db0a7539163a38e449fdf223c40d4fed837205a27f5cf21108a1dd27f4c7410ee93f4e7e98c5f108a3142796c02f1e593f9e017802d07313f963b1835d123d3f8e46f88e510653f863088761123d3f7e0de81089fbb14842ad4fdb8a2e156a7ecc75d0f753f5e3eb87db18a53f561cb839d06ba08b27e9c843109e313a7e8cb5b179201b2635c60f0eaa147c2c4864f10662d1c361886b18d53f3e5fc8c1f181a377c6294fcd8ec21d8c00f4fc38062147c6c74f7d8c9a064c3234f4b86be184c48f4f2b86860b8478fc2d510692de600c835f16f1385676a895d109e3012702c7bd0a921f126efc441109e2e046d2cde112bd363e01e803f07692e663618b89172b01a40b44b91805e00b41ce4b8d808200fc3e24b8990662d1c4454b2b83e22caa5c2c7db12592e061078cee96fb0fb45ed4b7981ca2dd61cc839705c608b25b8c67b15412db61a683c3041e0df25b4c5890a0d2d9633d8b5f8ff225125a3c83305b620f2595c2d704552c8e1068ce8963b1f3478f4b1393323852535c95514d52c364a68e049617) (ReplayFast.packedGroup 6 0x2e8481091f0a06f25ec1a6903722d243745cb8bcb18ce30c424284350786451286ec68121ba264437e8405240a4822830c48520c148361e49034a417121468d5209869a1c2c3848701184a2dfc5d98485086a0f0c8308a6714ca290c52a8f1506fe417420891e9130a08140b98c891122429286ec34d171e2d545e18c2d086a4824342867717c230ec8cb870121b948264c886fd080a4814903c701188d481636f894d0e6a25d44bc9203831a0b9c23a5201991244f46c451ff8c1e1b6c32551fd8fae3b92681c9211a0547ee44c8984a06f25ec8fd91730d0240da866c6f512f140de8668ead1322260c4499036a3f745a44bd51f7933e26da772c20f1dc9478e4c18e7b1126315a8b4c99f0d0226da4bdc97b17f62fe45fb91e317d640442428985111a22444498bf517e631ec8b48bf0a3c725ec5fd899917ee2fe48fb91e2a3f32a2c2f251f796662e845fd84050e022fbc8ef908f17e22fb48fac7d523e719ac49551e397ee47c44cc8b331742408681086f523c547c673d8bf4a28b451483051ef997628228f6c033006e2e0c107826ea3d7027404d88d2a3d3122c6c44d6d90fa35b28f3d0cf041e2eda8f2cbd723af076c1f284e0a39f418c6228b5323bd47360c5873aa37f3c4c3bb5063a3ae1d54434802f00621e4a77ad0631de946ee016803116861bbc3285063814202944dd873a92f725ec8dd91d121c247248e791cd20c5438687091bd9d5a30ba870d1d1170a43367568c2c92f746f41a6840521c246fc8dc8c6917922d6c37e870118921b7c4a6908f219a30f410785fd12f61a0c5f183c901a60e0451f8a0b0e824354630497b841e2f245ad8e130e6a1cc40ed85f317c634e41e480d312f60e0464b8a3f18c21d0450551e3a0423e642368f3aa3c317fc1a680cd029e02d27ccc94b1f31477e4a68e02a37f31948df8c6684e709cc13782ef065146fe1e58b57178a1c04623894d1c06426c62850e1a37a46fc8dd90e123722f8c0ed8bc916b6261c4c18e7b090222344498c6107ca138462d894b0eb613942378ca706023caa8eec69d0d2a053c0a586c9193d43e61a6843f21f1475e4a58d0108de2c4a870c98723ae43844c151db8e8247664208774a1c32f1c5c98b5907920d3444688911126225481d8c6118b644f461e916901a6314c7eb820f0702291451f8cbb148219b42fe90b301f643828ebc3c91709475648a864aa3a7149463787530fc6381c834890f03de1ef28dfcc6518ce261c5ab8bc50902471c5f081db0d060f94270846d1a723cec2f9873aa37b46fc8de89a3239247348e891cf20c736d45329062a3a30f2c1e18c2ea39f47248e691cf1309418e5c29062a39f4724446889111262e146178c6118b62db48b48c52a39b12148dc8c2ea28b299c5328a4314aa417478a8411228a103a830c43520c1472e5b68c40a39347245f0868318ca0f2c84d8c5120ae1c043358c47238230ea8e4cc65238f19bc82b51c581a618d28e1c67523831b6c3078c6ea37f46fc4c35063985e10d483151bf890a46f46179011170a30b28dec999237731a463391b987962e128dbc79f1206197a8a6c363229946d622191b390ae257a8d8c7f50eaa37a28d7c0ff0cc146b63f0878ea3571d2c11b87a0a2d31d6c4a588690fc645a441a50418fc641024e3c9c7139946a6063864ea34f183c372864aa293252c8a4514fa29e072288ac1ed22294696521837ea347123424589d515161b4c36a903f10ae0c7c2f288d0a3431c2481f50fd841e43f486f5143869a11048cb86d30daa40fc88d862b019a450a8cfc68716bd44be4e88a3108820d34897519d8882292458d89831daa257c44a86d30daa215c81f4fc38eaa183c4a8864b0c8e247c06f83631f8545166d38985040a069417c8c89112245125ccc60f17ee2ccc4c18e7b111a224c5fa8bf312a21d6c48f836506c62e646c750ff869a2c3c529840f05f2104458a8a43231e01fc4e78c891462281487f86030c02054c10290f8a3371fe43c751999bc23b528cbc3c91c5946566f0837ea30f366481f512f99de44bc8c351938ffe25128c8c25f11a5463e0128027070546363e3918b9246251267cc987091a33e480f8666a313014c1a6817702e20e0c8c3c415040a0a828c2c8590a21460e3028a70a3030ffc8bfc92122e945f62fe865ea2f71fe43c85179820e0ee28bbc3ed22eb1a1c55051739d5a30c2825c485086a412a817c921205d45c67f686c296e324845b8511b869a10f488d516f8cf631ba635c5d50b192e666358589173245468a886baa2db21843c6516b8f262cac41d516996561e3a8b3c61706ca247a8b2c7df0ea621cc3c7516398c21d046294d158c8e31bc2848d1518a545861b1915f8ec6247a8aec14b0d2d456e34b85950d3945662788530a2af14c433351558ae61a728a9d14b0d8545460dc86c2a29f273c509514d84960eda8a5c185017203ba7c7c34d1f1d4526434897c9f1f10fc7c751478b46272a8a2ca2b054139261a6843f1c91450e80f90b2a283105414a8f52a27f110c4af82c7081d44f6246848b19112c8e42d8b22a27719f46375015962a2c3c53686970d2a053c20685c5202a283289ccba50026005c00a8abaa26f15a434a51358a4a381a899cc37112630ea898c73f0f9a1de2897c1a3220144b61a684411daa257c2d18d0d225605d40be841106fe)) (q (ReplayFast.packedGroup 6 0x33bc1bf905d081e10444c28da7040a031c05481a505f2276403f89ad23fe28c462382a10d2642da886cbc316aa43f6380912ca0b31a0488644f38d0213ca823cc35184630dc553c99f208d047608e89fd154d13ce2798986902f179446944f39d5a461c8ce8ead239248742798983112a0d342208b151486463c789848b091a322489b820f0fae213c87e877689e7260c44a88931cf62c5c77984f30792122c2468ead088241643eb884f2226205c04e809b11a9205e58a8f130fae083c3bb874312064254521834d0706463c5878a6d14a6322440b89e514e6405490a859f22a9444e5bb899f2225205e78987d7041e1ddc3a1909514860d341c1918f191229dc86f80cb102e015c288521d8882257c427913789e63ab46e2905992460f241e09035128a267c83e44f3891612347568441069a472490d918709e62c545878a4314a629b4677837f20ba260c73d8205112a322451582a1082a05cc05489cb214a26a43679059226d461e8fb8baa89e711044af884310aa3b548da8ead243647242799186a43747dc59e51c9a3ee2dda279c48b091a0d347c78175148a28fc6b98a53082a260c4498895118e23148e482a1146228b4279807ea39308140f3826aa33b44344c350e187864382886c48521c347dc6164cb785be0d0a278c97b09e247248dc8cb70e0244348dc919d178e2e4c5ac90e1161e3f3c87b50e1a37243848cec441069a467458a8a430cea30f4908d19720f146765e38b9316b243dc8c8c709150543de33a8c3c996f32dc38091c923722f1c5c986fd08820d34624870b0e1243dc5878a53082226140a4889121fe318461e911b92a234f287bcc49178e2e4c5ac84411daa257c8da8855109e314c88d86d521ed450e38387051daa46d436786d121ef272c90050e1978e2e4c5ac912d0e163f468f490fa9f9f11041a68a53082247a46d381a521ed32de8e491b91f9e438458a8a430e0247248dc83c917c643845878a53162e3bcc58a8485185e076c4c08bc717262d6437e8441069a3124384919d228617f45058cb704ce215442b8265a07e43e41329190996f17f45c98bc7227a3124656848b091a2d641a685e30e661b8436e8fd1057e46bc2cc91a10c6e42e43a78cb6a35f122c2468c98a34328041a680550b3218dc06690a502a607b420a42679196099c4685143987a1b6c8a1519d978e2e4c5ac86c72346450e39985e32236314c7eb9141909e232a870cbc717262d642208ed512be46d442791432282314a7e7d1c923722f1c5c98b59080a3f3c8708a4916363b548da9141228731243829218a2832f1c5c98b5922361c24339511ba38230f2870d1b9088233bc10290e1161e1c04529834d06fe031c82e848b091a2f1c5c98b59189247fc61e90af019a1c242fe913d141642943a689a8a1c341745e38b9316b2110476a895f1f1e21548d04cf98cd2415a2b4c40f101e2612278c97b21c213c43348cf9130e46e42b4910d879241e63418be28ad3450433a856899f3415c63244f3943600cc0f044f192f641e48a183cb07922f8c0ed898722860f2c1e48be3178e2e4c5ac8441080a13c4524919d1636260c73d8ed512be46d4446889518c21b1c41f884f2432443462444f1a2860f2c1e48bc717262d6427984f118791d462fe80cd0c5646ba278c5fd069a260c73d8893112a1d44066901f15062c546658a0d0cce13c467c4a839daa46d43394751a27a11041a6911b0706081410786731daa2c546568a0d0c6e13b43a846738daa1b4c81f44f3a2860f2c1e48be3178e2e4c5ac83c108820d3430d921118921814245848d130639ec449889513b22a0c27980c7028203e43398661153e357c76a91b5243113ce89e8441069a446c1c18205041e486476a8b15161e2834536875109e61a5290cc6cf0da240fa908c3cb23fe031c1c1820f2382314a8a1d1412422261c2b4d21b2286181490c8983112a33bc102905d069a11041bf8d09227a2e1461e90af019a1b2c81f89a91daa15a4909cb0f14da1a528a1d21b2432260c44a8e7b09161234677820520ba0d34220837f1a1244f49098a9f170a30f48579143214a3b5490bca5b1635484e1a6844106fe357c52a8ed51f1e42928a0c441069a101451f8a4914a62c6c4c389831cf63b544af91b5170a223444a8c61107e21545ac8b93178e3f3c3aa903f0da205d48a08c48a42311041a6837f018e47fc4c3848b19de081482e834d08820dfc30d8ddf130639ec4498895242648443029217243244f490dcb85172548665c28bc6a42f279451582a1242a105452b8a59141a28f43a884f30d3948560a7814b01b1484e4c1889509161234677820520ba0d34220837f1a12033c06492110c0a484c5878a6d170a2e4c5e389d9207e26b43679136a4270d3406788951126110482e8d091bbe3b544af86cf107e484c5c18bb7207d484e82e848b091a0d34684904120e948465c28c48a0f3319483c8c3b240b19ac82b50798796426c62890790796292458d89831daa24b444686c70fa6474c62c50798796110484d8c51069a33bc1bf8203018e149432689190f2240de3e3892c92f725ec81b8bfb20f21a04902520f8c6a482669a8a32a40b1bf44c8840523e248143808beea3e326444db50dd83b61cd283ccbf721ba41e2716c3c51c5945164c886ef0ca2192c39d890f0a9e24fa86ec9911666) (q (ReplayFast.packedGroup 6 0x312c8e08c5489e324540f6c99512f1032e37786db189501f64bd807717ee01f406584f10d022fe2065c0cb16d62e7c220834d130e07b458a8b0f1486294c207841123d226146d381a5112232245008a2b05820e0c87c80cd0e02054a0f6cb6b16622e7c0f644f38ce238e2160c1e305860a82065cbed08820d344c389850dfa22445fa80cb161e294c20881490e02446c5f740cb96d62cc45cf844112be450c42784f317dd01f62428beb22d22fe403e84f113021bf42428beb091612345fb8b6b16622e7c220834d01960f345e787090e0212a45f78a7f0cb62fb433585fd15062c546568ccb141a24ac3e782c121e63a5480f84ed0a62198a160ca83161e294c58b8ef3162a290c245848d09522a3c89e8a0108820d3436986d50ce6179442b88d105920b04462c38321ea105232dc1db17ee1b6c39985e30cb6257c58b8ef311964704349c7d517e1196e5fb884f09e747045f840cb863e11041a68bed01962fb45b58b31173e110476a895f236a21544278d0d17e21b44279407d97f201f4278c669125e0f343418bce80fb2fe45fb807d09e22c5466589831cf622344498bf517e61d6c492865b23ea2fc232dc7e30f7614ac335917c89e32dac5cf8b311b322a0a0f2c1e5042901f65fc8bf700fa0f04245848d09022dac5988b9f12b210145f684f1162a3c4c4c18e7b111a224c5fa8bf30cb62fc43ea88c50d262fbc30290148d271b6c34948c597ee2fc44278b6b173e260c44a913d14ee2fb42408b3112b21014363869317de486436782111ea91a4e5fb898311262fcc4928b988cb72ccc5d091d320821bc4376886d00d913c65f68bf917ee01f41e68bcf0782110476a895f236a213c4218bf117ea13c44c144f3a3822fba278c6c709022dac5988b9f112622545f99219124a3f0c5f7407d80fa2fb418fc66b125d01f6220834d00fa032e58a8a4306fa24b463f8c7b04061f1c5f9913517e101f6220895f13062314496407792f613c4279869301961a0403b83c32436461c03b83c107860f2403e8441069a472418f8b0f14a610444c28da7034a1c0487f431f80ee0f0c8e483c1079201f40f6ced5236a1b4c36a89cb0e161c24900407d83da0c7c03e41ed96822cf485b8b2c80fb444c220834d23d226146d3807d041e1f5c427895f162a2c3c7898a4314a61ddc1c1840f082207b43a181a50152322a03ec8932192411c4919027218a251203bced713f64164220834d00ee196c4fd90591f9e298c51f906100f93f3e76a86d5236a1b4c4e88a310882257c42186cb069a294c7e7840f23d2000c150407d93f63b5436a8ddf20b21b4c220895f107e1b2c1a6919719de0dfc10186250c5601f48808fd1082200e401a8a571996198a03ec1a50822295c506873d130a40d461390c50f1d01de03d807700fa1c1487d49fba0b23b5c4fd5059869a34246da921b14ca418276bcddf08822edc68d8bbb1a061f844cf8bab20c2299c53287531486357c677895f04063b5a4fdc441069a369c87e865b962a2c3c58d8a4314a626fc677905d081e10448f4898520c208140d28891054228c48e4807e81971a04065426581a6046a065c4f30d2609940654267939616fc54685e484cb0d34220865b162a290c8c78b0f14a62c5c7798b1913f6121424591c9230e099c42a8857108642941328705227a40fc51580d52312052c4e9426593f6196c58a8b171de62c3c52984852392461c133885710aa0d342208a43231e2604384905904c9429624291872392260438491a284cf260413385bf0e024166246848b13b20d342208a43231e26048d1913d195a17f450691af0b32416431b90b90e9e03344d6505980ae46824fdc981090a122c220834d243647248c3865b162a2c5c5878a431de6294c8578cef06fe417410280cd13f642f442a8843207e1c1489749fb891612342df913d135242e438090a48cb712148c391c924364642065c4850d2613cc32d83c901960c7e5d58b9b216e2eba065c4850792444c4c08441069a27ec10787d7109e257c7b08b15162e0c7c7898a431de61ddc84a918f0706099c2df8599227a272c06590de93f712141e491130782260437e8441069a432482c918d221a2c5458b8a431de61c044fd91ff0db6031c1c1825f1ec2234c42185e321c2267c398510d890a416490d86fd08823b544af91b50d8e21544218d0d0da227ec870899f21b943862428481184e30ac4918fc28cb713cc242869308820d346ef90590cb62c54521837f018e47fc38089fba3ee309232dc48520b2461c8e4921b091611041a68ed512be46d43638855108634347c7817d02f205d451f8a4714a627ec20a8709227a28ac15081df03da282c2fd86530cb6192c32381191246432406f9027184e147c57d5027933e409a864cbd5206b267c81a5059a3ee308a686d12b0e0a40fa349c4f3171e2d545e190590d261a1433b8be118760f24686469397862d545c7869321c23436220834d1a1a2c545878a4314a633bc1bf905d081e10444c28da7040a03340d282f913b201fc4d68a3121913436220834d1daa257c36986d51a1a27444e58ae5221a21745c08a3f14a6103c20889851b4e069417c8c88a21b0d342b48a4321720dfc06691068ad3295c2b4469398761a4c1e183c9185a2f8485bc99f20651a4e61d8bc316aa2e3c220834d221a2c545878a4314a6) (ReplayFast.packedGroup 6 0x51a531c07d080a256423b89a11dea11041a685f9215e2c545218cef06fe080c0638a6317ae0f940ed84e50e760b7c0ca847c94c71fd45318525005619443ca86f111052a0e03e84050cb62564091847713423bd4220834d0216012c85b919714922c6c54150b780fa101432d8959024611dc4d08ef50216012c8e38a6318793f0e3828db89507110485b807c8247196c220848500fa0d340918a83217a13cc8cb8fc3185e314c52489a11c472c6c2fc895f107e388a85ec485090233e485e4fc388820d3427984ed81a6465c51f8a47149234d458d8ed512be1b4c41f8485185e26845e38b930ece19a42fc87f511ee17f444686351416260c27685130e1229dc89e4a838246196c242848100fa2a0c7ff8fc31dae42f27e1cc2713423f0a7ffc441090a0d3420284f3232e2d645c98bc7185e314c52489a1163617e476a895f1ffe1b1c36586d30daa20fc42d8731189240fc37e911c9507048c242848100fa2a0c90290bd985e268486950af80fa268477a85f908823b544af86c7107e1cec0ed804b215d2a0e091865b0882121403e834d021613cc8cb8bc9185e292402590bc82472a0c09150c997c63b5c5ed4d0d879219d46864a838cd219d482b8c3c8ce722a43de41238cb61214240807d0ce6474459f8bad185e308c84d8c2715062f543fa8a630a4a048c36386f11daa220c58a87951486080c67741238a4a31bc328890f123a04d409183b89507121484d8c2718462eb4541467380fa268424284810ce634547e190c92136434a68ac07d13423bd432d848102160f240258d0d1a2a43843638b151da934366868c3ca1c30f245218b8118a63fee337892e9a2b17e41e489a11dea110486287310e761bf40ec81d31ff629145248cbb1636260c4af888d107e23dc47e87c70fd20cf44968c5b00da34547ee86111fe13fee37e90c50792042c220834d17020dfc06391ff0ca2192c28b8919122a184c3888fdf155a177c2eb8b091ff642266268f6b189d19ce03e89a10902422433991e4a1a7475c5f150c987820f2c27081db17c5431601680310ca119ce3fa85f913423bd4531802b009619cc0ed89010e760cf437886ed00d9422603e89a11dea042c025908914c62d0a844c07d13423bd4085804b0cb611048448a49217b2c6c85bced512be1b1c41f90af93423bd42fc87f50ac21cec48088f7216e17740e98337067a0054115508980fa268477a810b00960f2432d8441069a33bc8c7837f0406081406490888ce7268477a88830de219ca844c9a11dea123424085f90fea298c2b08baf16f642dc41f8861110619cc857895f18721b840ec86c7162a2c3c6198739141a29b437e874d0d2a260c2e29088a16f428448088f70f1e0cdc2ee8755118142be5bd8baf13423bd42408861110619cc61c86e103b230cc39c860b0dfa26a44c1889f2279196e03e90590cb527ee34089faa0c319dc4db505d8a12191a82cc6811d6f266c75b4d218702348489849fb933626da32dc07d0cb627ec82c8c690cea30fc279868317c941662198485069a33e45ad8bc9185e34e4237887920b230f482e906118a5388e8cb8a3f0bfa282c39f8e2318b642963f488f6a0c32f245ad8995161a40846248c610bfe1d045058a3f2421417661e8bc916b6265433491df20c62c4c6248c61122617fc83c919701a628fc5238a0b1a6a1d1c31a8c5b0a123b7a82cc87917922d6c4ca834d080a19e481d8d61211e2f8c4898c490c0a0f243808f6b18b64164629820f0e8235c478a50598a4e3b7a823c705130527ee33489fb20ae31a24fdc48509020d3467c8c2f0cea27ec61e4fcf8a1246a232dc485090201f41a6865b240a2d6c5e48c69185e26544fd8d390de617dc43c8fce93f726548eb8be301a60f245e48b5b161a40846248c610bfe27ec629820f21a527ee5e489faa06b076c1f284e505be11f40ca901f8bf21cea80ac5f70e753f463e9892c9f9f1cc439d86fd09a23b027e1cc2723ae2f6a5ccc6fd173119ce4d0888303b219ca76bc3cb2135341e3808c4093f71fd44ca887312ee244c4bf8f2d1e760cf4271872d120125ae2ff86968cb71214240807d0cb62d6c5e48c69187a30bc4ca86ef1ac2245448b890b0c9625ac69c846f0bee1cec266897b83b60ee405b80ee92d726544bf897b1b61196e242807d079627ec37e865b187e2ec45a18c23132a384c6d8909b186a2c4c683896b1a7217dc3984d0da13630d2683c995090a308c5a18bb1079612044bf8f3b067a138c39690371201196e37e83cb2136341c380865a9a0f26543778b998bf21cc259ec701189527ee1e58485090201f484d89fb187e2ec45a18c23186a26544399063167a11b42378d391e762c4c2fb891712161cec39884cd09a20edc6f288fd0f5e0c442ef88c0967b26544bf8f3b067a138c3968ec093f70f2c84d8485090201f420289fb167a30c44d08b9917ca076c1f284e505be11f437880e90e761cd48ff81410be204143884b998796426c62a8bcd1507042c5414b3d932a1bbc8dd8ef5167a24544b4864b0322260c446892d0f8e23e447b82df0bee01b259ec9751ac221cc61349fb8796426c2428481238e2cf437789fa967b30c45f289a123ad2a0e0258a6294ff0cf447e4a638bf2341a4fdc99512f246ec77a897f122a21cc6d8864b01d22f6a4bdc18b0ce7138c477873a8cb7))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfc33b91baa4e31b4c4ae44b7873212dc1cd526f89d615c2864c5ff219138263e38031005e1f543e78e08a4db381c5a7512f8fae44ba864c0d3219149ae1c3802d005e11ac1cd52699fce2cda933c455085149961838342a4c71fc46e752618cd62baa918c66b1d15166e2cc859b1d2905de0bd84af02f205dc745417b82fe05ec74550af883a0ada1d5c6830e690e1e008800f001a0e1c57583ab125a003c008800d24622bec1e0838715d60eac016802b06b22aec49583cd165e19a4857525f933225e292ac245092e0ed2796c02d005642ba1d5c011001e00341d5801f070e2bac48d87c70faa3cb2912c031005e4892918c011001e00341c38aeb078e48c25a1c2b310690eae1d58011001e00341c38aeb123a00c401686690c9a19ac5a143ab87560f04008800f001a0e1c929c92f15d53cb67968b4a87570044007800d070e2bac48e835915760eac57f8f270cd2495457d925312554956008800f001a0e1c575891d1e4e19a471f43ab801e0034008835915760eac92a525d83b6139a928c02b005e4942929c011001e00341c38aeb123600ac01787c71e5a2d2c3ec925287570044007800d070e2bac018802b075624bc496866924b71f1c92cc5f90ac50eae008800f001a0e1c575802d005600bc1e583cd16662cbc19f829305121f1c1d5892b0cd2050a92bc1bf037210b292ac011001e00341ac8abb167e0044007800d070e2bac3358011001e00341c38e3f15d5494e5999251867e0a4a6dbc99f1b6d493e402924aa49b1d0c3a289a4a497018c015802f051e0a4c18183449a43083c69052498f8e0044007800d133e266c59f801f04ce213c6478b4f162a1fbc923d15515554916191923b91263d828bdd23b003d0e1e488917b16960e1c5ab923f933648f63ff9242a473070c5c8c73712721cca1c3c00f001a00441ac8abb247e2d0c91e8ab901a60e1c57b8b910696213c91c8da59b4a0dfa91cd239001a003c008838715ee0d6455d891108962bec4cf92438d0224fa91cd239001a004400783872483099c57b523d87da1a14007800d00220d6455d838715ee24444a189451336007c1b08b3b247a01f291fc91d0cee3c9a91cc7ed169d2e461c3891100c601841e09239166e0d6c5c8847b133e1a046db5239878200340078011070e2bdc488802d005648e45978685028e250c4a281db13362cfc00f83c3166648f63fd87ef169648ee1338ab0a47300340078011078a0f2457d8b332467267c4028d0e870f24444c88d7d122e2644919838712f148d610787d70646448c53384ac870f0e1c031806106c20f9c23a523393220044007800d0d8e1bbc5a1923522f62d2c3408eb1156248cc91bc66d07da2cba919c73f0022003c00683ed24662ae291ac991122235f2919c5fd069628cc69a8e3d24630d6459b522f8fda1ef2916c267003d48ae3d180fd20e148a606a92278a1e143464f517b923600c4017917aa44b20fc42787931695488e5058b0ea443264c34389b6a43f175c361521d87aa24ba770c2111dc1486e436886b00d948660758396a42b01a40338888a4231ffc2b152018a02173c29d51ef8a5a14bc64551e588e211cc0364ceb92ee25d4238847319d5351e4bb89750f1e06546a351d788c6119479e806d0b6625d28e9cf170dca25e44ba846308ca16cc03651a385c6468a8e2c5fd0cda47128e4cb1512bd471e2fe866d01a62a6431a51af8bf215828d4c4f70a75468e0c3847ea34319b471e519d85b610ba8c8c90b122210ac21882d908fd463e21582d9086146360d6873285eb0bd40f3829ea3133a9c217830b1f25461e113878ea2ab112c1e1820f2245417639e891920ba1dd28a2c7d70e8222443ba91439e9a44de6d98af0a25f1d048f78ee4a25b113c0e384b4a2473c4c5218777223b24141be51138dde25d44bc82e7222601b42d787310e76133488dc1b303b9444e0c68191228944362c98510a20347bc3ba50ff844e21b443583950732064403650fd8e8a0d3c5064c9d8412327287dcdd121c3261411a8ef8a1171d6c84550d388a23c3642d895e9da31d141a78a7084cf213c39f87c911263b443cf8f1b1e1a2b3456780290b3e36cc6af8af319d2257c8f588cb02fe0b341334ed191262614768848113061f2439f884f21c22bcc5788f13159e357c67487751bd637444ae895f046a167c0bf82cd21a6195432c892b141a2f1c1a583731746248c87bc3e1076d434e01c90d2a1c3224c4c185c70072261476881a90f921cfc42791eb1196275454590e10eea32ec58b895d21eb166c2f250e18b8e16642f250d393963ffa768c8930f92213c17d82f11ba23b4446650c988821b2c1bf90bd9a5618ca85bc3f1136940d63ae875f15793ffe2e38ff783523222711c24907d60a3a6bdc0c906a20dfa68ac99d22453436325864d032a35ea673d00919cd32963fe80490abd298e3a38ca48cb7245c48d8ff689db1bf439841238cb6256403e8405024611dc4d08a6309da343434190c89a1b33e46298441069a0f246868b811492388a276ccf909da41e2541c015002e00f2276c441069a13b487b4a6394c601f4202865b12b2048c23b89a109022a0c81a90c89507298c202865b12b2048c23b807d1ffe3452531c07d080a196c4ac812308ee26842408a8314c640d45f14a63a40a0f2c541865b0246120453150af83b6) (ReplayFast.packedGroup 6 0x2d4e7378aea870f01945a58011001e00341c38923124a2bac7378ab0870f49046be802d0022003c006838724a601945a58011001e0034711928d22f50e1e9208065169635f4016838700c60044007800d15564b1c00f8267169e4b345ad8fe7252a2aec6ef8aa9092236341db82510686267c5a952cd8022003c0068aab00ca2d2c963801f0fae00b4499529da53a094a963cd7d01262d6c962c681251d49ae7f38b36a48335f40168011001e003457b9241259a494a920cd7d001e0034008926b157649045ad87ff100a264c55589430d0e01dc9628aa9258e363294fd29f003d49060169240a59f0c0c27252cb93323a0a94ec311253900be302802ea58f018c007800d02120eb404681af04a613943f38342a58b0e1c00683b7077612640844b53801a252427281af16a54b0e24091faa5030c5c47d4b21964200841a8834f134949ce3ea89329afb003c00680111afa2cea925c5f111ed491e4468f52a4831f1c4994d7d8022003c006892324822bdc4c88d7ca483003c00680111fce2aec59f80651696491c4cd9249003e492c92087d71555491e0328b4b0d024a544a4524180ca2d2c008800f001a099c4278c91169e2c547119246a1f7248c007800d00223f9c55d861b00ca2d2c8dd867715ee49244a24dc381f2370a6c9c48913ad2cee5758093805a24ba017c7010cc100b6008800f001a0f040178aff005a2bac7f38abb01260f1c59f4093801a0044007802f15fe00b457583c11fce2aec1e58b33079a2cbc33c9280805b0f04008800f001a3f9c55d802d15720f241e28b3315f6388c9468ab1003e41840328b4b0022003c0068993248100b6016802b206619fc0a3872f218900be0498b1519962b3c9628b5b005e003c00680110782024c58a92c516b63f9c55d8923159e01945a5838715720f241e28b3315f6388c9468ab1003e224c87d402f9b2649cc007800d00220f047f38abb005a00ac59f83c316662cec0174d93801e003400883c11fce2aec491806516960e1c1dc83b701f208d49398b3f07862ccc7118ab1259637444008b56805f018c015802f05120a3c40092bc8127003c006801107824b0c5ad8fe7157600b4015802f258e024c59f83c3078a2ccc5978805051e2cee1d686850285024e963800f001a00441e092c316b63f9c55d806516960184248849709322cec0b48093259e2bdc2208ed51cae1b1c3658abd154a25446c952cf801e003400883c11fce2aec49189931282201455583c9259d4b1e007800d00220f049618b5b1fce2aec9638aab07860f2457d92cfa4e62cba963d2c316b6248c1e0838700ca2d2c008800f001a3d3c4028ab1258e007c925826715ee4b364c98940a58f0f0496352cb8bfa00c401586630a561a042af4fe7870e3f9a963c92313362502711c02b005e1fbc71152c5878201945a5802b005e39bc5a792c516660924736828ea58b01947338b4aa5870f041c3802d0022003c006802f258e2bec9618ab9079a4b12963c3c1070e00b401792c6a59317f433152c7878e4b161cc8b36a5871a0c79652c18d764afe2ef8832833f06740cf8986a57b0c141a2527d87ca042271ac1dd0e713826187825280cb01947048b5b1c6a4892936cacf1c8948964918e558d023baa71ace090ff22d6a5a9c12d02110196007800d002238245ad8e551576248c1c38063006201940178af716a6007c93e92250f8e1fec3f08aab1562224c03b92bb15522bec1f38491076e08d4129809106220c245888793110e49b477b883d08621ae42c54b118e7a244c3d0842916222b325a9c00d001e004457b8e0916b6395455d838700c60184018802f1a2a3c943f98b3f08fe20fc43087911c0e323c5a9873d12262ac458b889915be39f440e89851c6a2aa295dc32308963d8272ac387005a00bc72a527d80c600c4032802f24f94ae625692b792be49d66af8a64a4db018c0328953129e221a934c3e503b61372704c011001e00347048aab24d249b44965269870e0f041e59268a4a306a452f4e098022003c006927515f64ac4928801f1c1224aa95ac1d30e6549461f187f724a14ace44788cca56319a43379281165d49d6007800d00224ac455d83c7125e49d41f4927b8cde2ae293ac00f001a00449588abb078e24bc3348031005600bc93a927b0fee0a4c4778562a4eb003c006801125622aec93a8ab1078e31fc00f52b1870e00b401783dd07314abe3fe8794a55b0bec17784aca4eb00c40179274a44b0044007800d24494aae230839aa44b210c4279225157a1d545a54f279e4e243c6d752a98d962582953c5ff0d9618ca6dfc99b1b7d416e223905a85930b2425652a5856610c2951ca1704294a865328d5f1c5d4a7e68d8ab0a53b0c2441a529b889612b2882c20b220942b622490aca533253c4be5259806200ac4019258a52f2c544b04e3d8fde251254cc0d30cda2a6471e52958022003c00687ff25271fb48bd5291921a24fa939c68724e54a3e4ce87ff12914a364009250a517224466e5289913e2752936c031005e1f1c3e9926c9c6b0a5471a52878b7e1792942c59f12b94a0e18482b8a36711448d9528187f63cb293fc7550f2549f63ca88870eaa1e4293dc031005e1fdc3ca52799466242469a8a490c6a0e043b88930a4ef183c327525b806200ac92d52758fca381a939c3ff1e5946ee008800f001a)) (q (ReplayFast.packedGroup 6 0x104488891b099e1f0455888eb0cf62bac3348e6e899f23ac33d800d11d6466437784cf122e24745308e2312f2154c3278f190322325c6c74e2395d6466455684cf11ca3f9a475c00d23322ab437784cf122e29844758db1192e363c4bc89911c462baa475c00d123a1bbc3258917008200ec0748191157225e447585610f8e2bbc4c88aea91d7466455684cf11d6007c4c890c515d54666377891d22f719d463750c591863f9e711800d123a1bbc2678a61154a325c55d86750c9603a47ae8ab89b1f0b9c48e88851e9214843238fe70c9d133e377891712ea264448b897d12ea133c57d90c5003e2bac6c786691e5a24aa884c5a70b1542be16c90ae9e5b0034488891b007e01043e387cf1e593f9e1c5867901dd363e0068911123a246c01f80410c960e2c55d83c718fe3f9c49644cf801a12f42678d8ea1f7061c0b450c5922e41863779021932a25d27fbc2d7056d32760068c9c9fcf1f1c796c7c115613c9e48b83969dcb06240b54e559ed62ac271bc5bd1fed388e00f87d5125a003455e8891130a120401f803d1afb0f041da4aa5801a218c00f803f00822a94446889315622d5e3ad89250f892a965ab8aa515f532764468893171a2ac25adc39707360fdc1164b5794c20b4600682d0954b00345308e7d15520d6c230894f16ae21a44388c9716b6262c6c586fd154a057c217882b15b21b025adc00d08c20d6c01f803d09022c1c0c283b507360f741164b57801a02247c98e3696971c2c244898a967f143c2868c9c966f17e43f4855c966703f43858660965f22943d042d1933240820bdc5fd0c6a083c016850d07020e14482835102f61ddc4d682d1139901961f184911f8100b6104834f070100861f183b480231a04758400f90022522006c011001e0034010802d166e01941f083df24f62baa032d26b005b0084334802d078201945ad8b4b165e3cb459f83c3166649649274b4b80ca2d6c008800f001a0f143368afb15fe2a5e4cf906080cb0044007800d078e0f2c57d92b1166500b60108011001e00340169261004219a454b892300ca2d2c008800f001a25144a1899124922bda54bc02d246e0082016c065169600843348011001e003457f90c50d8e2a5c57b802d12ba2c546be8b5b1c460f9c1f58b3f155645543eb925b16ad388e49190fb128535f6006800f002200840328b4b21362ccc6be8c7b003d35f6334925896432004678402d801a00440078aff004219a454b8af700ca2d2c4278b57005a49645994a978cd21bbc8624387a33233ba016c00d0022003c0328b4b005a426c575402d804219a40068011001e2bfc0328b4b23762bdc4278b5713363c9a010c06516960044007800d005a0e1c0108b2f07da0fa454b409392a61d6c45a8b4280631c047564021805a0044007800d070e008459b83e115d601945a583dd0061018642d844d12bd0086590800d0022003c0108aff0216018457b809323762d6a5a9ca41005d2d3e0da810880c7236c39b406189420dac0308b4f070e018c5a98b15191d2d4e1c38061169e0dac2508063005a0044007800d16a62d5c929806516960044007800d1c462aac8aa867b24b52d4e0308b4f005a01945a58011001e00349398b5b1c462aac3eb915480c701945a58011001e003441f884f108a2d5c55e88a90eb6018c59dc7eb1b9d018e3ad88a9124a018c20187e70f7a0944594c3410bf223ea590c00d0022003c0328b4b070e00b4590402180ca2d2c1c3802d0022003c006802116432bec1f383e3152f2bac018caab00571f64499402181a601945a5836b021601845a78387005a00c40158011001e00342508021088e291465d8ef31ae62cec55584030d021fb42b185e30bf2395400f40218942034c0328b4b06d6042c1c3802d165200440078021001a2d4c12a820f08062c8454b8a9b197629245b68381070a2aa448284330892112c57b894f1afa01945a587790ef61f5c41f8b57131e25da590c0d30bfa18d45a984a1070e0dac085825508061a040698065169600b45a9820f00c22d3c49284a1070e0dac08582550806143c28687ed16420e045228cbb1fce2bc451080310056158c2f192cd1cab01945a5820f00c22d3c492802d0022003c00683230fae3b94469826b157a223411a910896432ca4008800f004200344838b210c66272436a8e5515ed3f9e0328b4b165200846938db507020e1448384490c6a35f62878fe696a72ccc59dc011001e00341c383eb167501861c3806516960044007800d00c20fac5a94447888e08441c240619afa2cfc3cb838700ca2d2c008800f001a2aac3e692c707c20fb455d917b15fe19dc8dd90c515ee1b1c7178b1522aa213c03092cd8bf22d5a8bdc387258e0fb48bd52c780ca2d2c008800f001a2d4a241c0f9077d06ae0a68483035545ee0328b4b0022003c006838722f60f845a9517b9afa0e1c2018681005a35f459f8011001e00345558abb1572034c8bd8af1070e100c0328b4b0f9a1e5c963801f064601842f18e359126234a030c061006200ac00885630ab624ec29d8ff1011e38d2963c031005617e4908517b80ca2d2c1078db31b6a3b0c898838507020b44224917a8303071c0688180a52b10d4946c34d163949063688960a2f701945a58b29004216847f3c50d164227226efc707130d35f60328b4b0022003c006838707ce) (ReplayFast.packedGroup 6 0x129c5e480a50146020c04287cf178a22ee4399310827b129c5e480a5013e021409e86c71c663a2497a8bb1262a1d5c29d88bb162a32b474a892b0a123a0245dd3150eb21d5c530813d137622ec489891900be02143aa858d0d8a02e45358ba917821b1c48d80a501463b6c4b0895d1daa35d45e28433107e2e945d6839b13421e0c4805315894e2f2409e8e89177a2ee43e58e3312553a263cb87531d114bd609e8f098db622ea725c167085d38ce45d866b1e1104f605280a11c6604f43994e47908a1dda09ece331232244c0418081010a017c3348e470eaa1d5c3ac858d14c21aec5da8e4b173a04f45d880df214504f65ce86050eae1d6453084a717924bd449780a1013e0f04081813ca5eb1b2c2538bc90e7a020c0408085018e0374953892f22722a4497a836d1415392e72384a71792028c04f8e4b094e425c5e44e4b87820f341ea8ba51742089c3fe82929c8f25647238669094e392a723cbb9094e2f2405280a3013e017c3e387d50f962f145de931511f61ed42ae86751e0538ce2538bc912b24c643348e4717724c6c98a892b0e3a38ca98ec91b121a0f8c1dc531b894e2f2498c86691c8e2ee47378bbc9c8f1bf44c187530eaa391a98cc4a7262f2a745e4531580ba017c3ad8753111138ae4278e2aa6271b2c4ae505da61e2ef2253c6810712129c82e8bc4894f266c2535311918223ea767c7330dfa3b3a987c99104ce2f3282ed1c11d9d3c0e27e85289d9f3c0c4c14ecb8d762ed2752c6fd1cf536be0b386c2894f243449f87f9121a250c1e0893f0f8e0e2448c8913010602040428bb91d4a2f344bc8975086620fc1f09139094e2ec4325905d018e2b244028a491d3e2e82253cbb9010a020c040890d127e250c6d78bc50712244c7528bcd12ea20fc02e805f110a1d6c1f09139177a1d84052809f0c3614a4402855b174214ac76184a716153a966d78bc51772099c7588bbc9b5f24346d74b1d869a0f2458e4a9d953a2ef4765866b0cde2ec45ce8ea50f8e3b3c5d080a3013e09241f48290a61b18448815309907e23ea3e1c90d0f853bb6492891e9d972a745de8ecb0f8e3a92765ca9d1d962ef4052809f00be15842b184f70a523bb449751c1814a028437e87329ddb028c050809f0106020404283c11dba2e740a28147016e03ac530824f22720a441e58ba09d972a745de80a50142027c3f18ecb0ac2158c5d8852b0a1217f48e08a9f1a4e18d449780c707823b7477651c18bfa2a745de80a1013e198c07c892f0782051476e8b9c953b02940508081010a4c243358bb1153a2ee48e0871111761cca984d30912554c2e8f98bb0a6131e5c052809f010a1f1c981530781d6192a982c24305193a9605180a1013e020c0408085125a24ac1e0866b0cde2ec45ce814701d644e41e383cb175a3a945d053038ac246a42b14a9d8f96028404f808301020214496892b07823bd454e8bc504ce19bc5e68b9d1332051c5d680eb078e44e26b3c86b0a3a20cc2ee8506992b12441ed8067260206140c58c95084e13744a983011ace0e52980c3db072d4bfe19f88f8a5fb248c40092fb87d6250297cc46106b610a297bc84110354bd64b08b15195a28343198371125d4bce4df84aca5e30eec70483b8a5df006c07852ed92a60ad441d52e587320e540c892e4a5d70d6c1ca92e988ba117c03652e786ba1d641cc83950f1e1e440c885b325cb0b9c03652e38f8e2ef43aa878f0f22218486a8c5906ba0d7c28c8f2ca5c310bc35a883a9b130bc46c452df8fde3492915c95d12c2215422289c8a36f242c488842b0862065416c806c8ccb33b452091b70cbe199445189030c0e182491551b799da29048db52dd87ee0fe402552db8096157296cc7590f254b5e2da819500d91836305860ca5ab1aec35e8955035a060c0b452d394de1a544b589870b8a068c054817305fe273c4ec8c89140a26b486f815106a629c2968d2cd129e1bd479d8db108c625da811c69d0d2a068c0ba9022a59b253c4bc897508ca36c2963c94b192e11cc4bc52b19e26290c88e8778a4f717e433a8730a4e7091c3de526b867e2402930c9851b4e067c1798c88a4b717e44d0873aa4b300a4013877ca4a72cb45cd89d0a49f24943de87bb0a6a093c020524980b22b9c42e523781ca03b40b5521f8c1e487c713521b81823f7a900cb9d002a005c0098ab8a3cb247448783b7077606ec08451df8ac648042af51d7817a03ca8e9c19101dd46ee1cc80bd1c4533ae19089d6801b00346755199801a474a889c00d23ad339e0068ce6a1ff00348f24a83801a2a0a6b6c00d1ad94396006921a9f3300347cc4e11801a384286ac00d21fd351e0068d469a1b003468650c5801a444a7a2c00d1e8942a600690e4a11f003486a4cab801a32aa805c00d2151401e006908e9ffb00348034fe7801a3ff27cdc00d201502260068088810f0034043403d801a00f2045c00d011500fe006803e808300340204b8d801a2e3279ec00d1e79220e00688829e77003479d4df3801a37ca798c00d23bd38960068f9a9c4700347984e0f801a3892701c00d1c1d36c60068db09ac300346b04d8f801a380a589c00d162534e60068d38961b00345864ad9801a2b62666c00d199933860068ce080db00340364ca7801a329a64bc00d192d32a60068ca891d706540c4842c899f00348cc8aad007e))) (q (q (ReplayFast.packedGroup 6 0x1f2838c03720e1359e2bb8d66a1930d348645075969a41d297bc74125ed4a561e19294a0b70f0c82d521d8cde48722e0c4ef0b813fe62ef8ff896471f345914e37813a38da7ffc0391ffd40063af9000a5db253c97c52558ec64bb27d8c9511f6144561f19254a21b13ac88650d7858e4452857c30921ad07f60fe90ae9fef07c47fb50358eb640d299cc5090ab14cde2af85cf0ac54cd602d80150026005c558533380b60054009801715f5378e6f19330969f02fc5a7533180b6004c00b801517194cbe0de83bea65b2fe41248c5a9b83016c6e0500b802a402a995c8bd249d27f64fe8a9aa33f248c8cf53298d0e462a7e4c45b1f914c9e10193258a121e52241c4830cc54c8e00c82211c454c861b3891ea63f0064077531b86b2388c765801925e14c660f78790a62f248c48f5315888236928cfc3ed233d4c4637e8d9aa61f03ac985c3f507314b86220895ea353089c1f783949a8b08d46a251778fc224844a2465b89fe196a8bac1f104594076230897c9e1b19f43254f0b856a20d2784c44b22aa472277ac241076d3b7605f86be85e312bc25a82f1064d3a6e00c81ef1c45144653d85109d2722944c282fb153935562218f0c9a270fc41ac921899d70f6c1ce4bcd947e0df25e4c01b01dd2f163f687ba977b248c8bb4bb9a42246a42b04bb18912261a5d6ccad254d2e861168394953b1cfc3d04a9587da0422429c35921ed04f642287411cae1ddc2198203072902961db80a183de08b204fc3d12135021642989c881030a4c14881ef0461017e431897480b7016c5d880a119d6029433a87331aaa2a745e480850102017c5e68a951772266c5e28267177a1c44307809f0fda158c28b85091242213c4cf8bad027a3a4c6898ba1123e45147854a9d80b62ec433a8a9c9d2735544cd8bc500b62ec433b8e9307d62ef47e2930f17710bf617e8c889d1f22fc7a94e4f803205a26aac05b176219d477a4ceb80b63c245d84bc1930e2ea60d3866080bb32b458a89831aaa24aa02dc05d0d06016a5cec44f16c71b544b0405b80b64c5a49ec5090c6d016e491805d0d0a186c02d83f91dea266c5e2893d177a4c3c5af8bb880b70fb4050809f00b6051c0a280b701e92c9e1f68944927b0fe48ba431b863633aa1c4c3b9203a0ed2051c7e11281017602e8ef50d0201745e48389178a2e7433680a301423aac497892b175a0f043e384e51eca129e2408d4287132e743368389179224ac3e38edc87130174727409583ee10c2041c615123d01765938bc913362f144cf8bad0102020c042805f179a0e243658bb50da61b5436385fd173a19b44918b63094e2ef47498ba11d1e44e4069844b00fa2ea41b0805d191e2c5458b8b0f1486332c7798d0b070a2ccc105809480bb017c5e6899b010a020c040913900fa2ea44aa899f00b6017423f8bc5027a0294050883f109e2ee43f0930b10861e3c49e8bc116564b843994e8f964e2f244cd8bc5133e2eb42538bbd1d262e84191805f179a2e745b189230102020c04283890d962ed430d813d06b20f84747930b1772213c3eb8f6112be224458d8bc1137e2544256891f09023a6a985c7e11d471a044a244a780be2f345938bc9133e2eb44cd8bc512460204041808507121b2c5da861b0f2e224c13388bf17722e945d087d10646129c1f08ea31ec23a3e219843b1d1e25545d44ea386b22f3409e805d00b620fc4218bc112a220d4747891f08f6106474dce9b0771129e5d08bc5027a020c0408085227201f495d8ba9107e210c4aa83611782247c41a86170c2a129a5d2c92307d61a047e24b638146027c1e083cf078a2e845d28e93177a099c5dc82270ff60a4a593cb9d0cda4c2c1e98bad13422f14751892a812b2d8c04a8b2700b2272c5478c890bca225c6c488d0a6172e7497ac66d125d47060698384a0bb0f8c7a74ea38146027c3e387cf0fb63a8a685ca411a15372630b816712aa1afa1c4cb9d07122f144cd89a117923aac5d64cb1890e37221c4cb9d0cda0e243e3892b17921fe43f6905d17710e262fe8b9d0cda029404f8edd17920e2434091c10ac61584284852b19613b76497892b1dba1f3c5de4d858a123612788cdd7254d3b3e21d895e9d5f03c41cd4cf5889a12b22dec5bd0b96232a02fccf513222f244ca805e9d1f04f402d8359072e247c30b80f09d13162435d4cf59dea393c5e48cf51c9e2f2484b8ef498fb1f9463e4e81864612d2727c6811de929861e491c693771f5449548bb929a25f202fc0a11e22029402f86fd0e6626645d689bb1d1d017e4cc8bad178a04f4042805f11762ee44c384851752253c1b08e7b178221a44c1888d11263abc41a8bbd056a249448f85050b16185c53049bb9d56393a45dcbc5153a1f5474444a7856a298209ed3191d022ef445d8bb90cd2017c4dd8f03094e2f2409e8bcd014a028c04f892b0f8e1f542ae8bc50f6a265447f4ecb873202dc7114e8191762ee42538bc90f9626ec98545038a0614ea13dc3bf04f60ee2719c8411e3526ee33a9318917704f45e687530eaa38cc45d8bc51376129c5e48e811dea3a26334892a9d03129c5e4805f010a1d543ab858d178224644898083010239ec54e86fd0e021c9c76548bb814a028c0418085117538ce3e384a7179224ac2538bc9014a02843348e330fea3b3c5e249bb8ea62ef43aa813d179a) (ReplayFast.packedGroup 6 0x512e1ac83dd285151263ed8bf2868b0a4414782dd0689511e03685270c8d511671180f100ce08b2a21c7bd04a2378aa20c2dd068550fe33c93a70c9550f61108398a87708a49728792a72b1c3c9ca5439915a0cd447d543787f6076c0a054358bfa32e2a19c303068550c62da8967132650c4271818f00da0b6c2168429035a0da436f816aa86316d44b382e100da0624475842b06020d9c1a18863057150be41c883303fe0ada944c8a1251150b61f28d8ca857039c1cb5429849224941dd54278122023c036816b0b0e50941a3888105d1509647988e505d1508e234846700d950862d9806ca4c303a403642cb85961afa8a3c60f1c4e0b2e35d815f0b0201b20bcc44b14ce2c5494d84af191e38bc165926102f2451aa0fc915123220f45a390aea83b185430b8ab0a83712b46ddcdbb06f950661f683eb00953e5e4a984631f2d505e402867b282b0fac4a2541387ba0d64972541197be0f4c615511b8e76446c398540fa3ca5036120803ea81725dc4ba86f721fd0aee16c82baa813086c3c8540787c22dc2a02c2951069500e10c8394a80325e44ba887921fd4ffe5b6873f1ae14ff64498988a7f708843c953f98096156a9fbc2b10029401648e821d08e20e6a31fc63f08e211cc802463f923a24541cd93f30c7e35b44be48f191e21cd29fac49b00294fce48e80ed07354fc622c845700d94fbe3f18de2a7db245448c87930a4e18f49f5c97d27d311949f3c46300d94f962b589d6a00b24640368d6d20094f8e48a891919be20d465482e70b56222a968c99525a14f863a08e57108a334a5e6ca0b17994f7e24883b685930b3416453dd82d601b40db846327b70aa421453d9915622b40094f0d81be3c329ebd3d717e21f4c62653d78f961f645f952d798aa1f645fd405b80b64b5a96ec05b25b946de02d91b6a5cb016c97252eb80b64baa96dc05b25b54b4602d92d0a59b016c96652e780b64b9a168c05b05a1003602d800ca333016c8cc511380b6444a673c05b19cd43fe02d90fe9507016c5414d6d80b635b28e7c05b239d439602d90e49f33016c7cc4e1180b63842831c05b20c5435602d90d49a8f016c6a34d0d80b63432862c05b21893d1602d8f44a153016c8544f1780b63c5a655c05b1955401e02d90069ffb016c7fe4fe780b63f9a7cdc05b1f35005602d80148027016c009401780b6005a79ec05b1e79220e02d88829e7f016c79f4f3b80b63cea6f9c05b1be53cc602d8f309c4b016c7124f1980b63c62707c05b1c1d380e02d8e029b63016c6d84d6180b635826c7c05b1b1d2c4e02d8b129a73016c69c4b0d80b62c3256cc05b15b1333602d8ccc99c3016c670404b80b6012a667c05b199d01b602d806c994f016c6534c9780b6325a654c05b19513b962178429036e3b929eac7e9115e14dc3df53d380b6402c0098017002a01043df53d18e7e1f2c3ba53cf80b61b9c371806ca79b247430886130732086401e53cb878e31fa095c90b122e0edc09583bea76b03ac9da4e478e82391a9e4c2e304614f1e1e28d7aa78b016c87f897727870b941cd512780b6005c89353c192a220ca9dfc9a913960d3c82d53bd80b63cf444353bb8b6616d432753b980b6089c8c387910b664b929dbc90d121e4e6a974c05b25d14ed602d92190732339c9d9c2e3032a11ea9d8c2e705ca0e729d7c0e707e23f524f2c9e514214eb602d87ed0aba1564343804aa757016c64b8834a753016c30a806d15b215f435d406391b2018a894c05b002e44a299fc05b124a0eec3e0933f0f793e760df8f9ca74f016c37686f100d92a9602d8013002e2a929d2c83b10660c3415b53a380b60054009801715514e8641988390ec64e7e18582b6a58f016c9638974a11f016c4c9908ea73b016c4398f591a8d4e6e02d852518de1e343c88f7d0b6a0b940364e3d924238f2007c3fd133a003a9ccc5d509fe162a9cbc01d0b0a0ae29cac05b0b0201b437081590d7d4e4e49087ef0f794e4610d9002a71f006c084534d836a4d329c6c18b03b94e1e0df9386a7171f7c3de53898fc61ef29c3c1b71aa54e160af842ea7070ab441a53818f96301a9bfc30511f54cee401933aa6fb19d42fc8732a6f7113419084aca6f3076c39c5377945227229bac80312014dce19e84e6a6e3016c47c88f7067a17dc79d8d3912fd4dbe0dd80c497732ee4143c05b050e012a4d5c35513554db60808086a6d7099c605536985aa0d029b3c05b0e46076471288fca6cb091470c536384860a3a9b0c2510f794d7e44c8c08a6bb07ac15041a78e16261c0d38666a6b7159441e4aed94da261c4c1869505fe1714576535980b61ffc2fc8681251e1cc41ff83fd009648442b084f71c194d5e2d4858ca6ab488c4ae5353982e083c5f453518d8a1aec0c48168a69f30744278c16a69b02fc0b4534b80b6004c54147c98e7e1e7c3e687c917ed43c68788ec6a69309141db5347832211fa9a2c3eb086207dc129534380b6005400b801315ed4d062af85610b5a14a299fc1bb199d4cf60248292a677012414852f98622402e02d900aa28b00fc01e83be82470dac091407784aa01da7f5c8412289359e3b08d669dc320247f548b990923b823e1c05b030a01b23dfc7c30f7d22de45b8091117147762ff91dc8ea3034c3a8412384aa048a91ac3c324692cfe0138b3ea3df00e48f7407d86d6)) (q (ReplayFast.packedGroup 6 0x53b605c94ecaa57130c23c94caaa4f02fc08494ed028d130e30a861701110ebe1d7830f1216245c48a854f08f212042a98d490985476662a8c6323b2319aa71cfd312bd130e35e87310e6624ec96a80bf07750ebe2a783af0aa6549ca7144c18986130439d552998b6099c63255278902352426454e3929a12046a489a30e610ebe4898541061e0c4c48587c5060a153c24083af2a1e1f1c40194e2aa4b47cc61f43af861e25340468479068e120424b952500d201ac8b883af1216245c0b4934d017234dc116839aaa4b245423c85290036154c2a78d492a374b543995505a3e630d2a5dd1f3187145c6034806b08f50d1e1a391712a320054a8289552976546aa91cf130ee95486613844b1809547e10e82e8aa3b154c983551baa0a0d1c8b889550c1e3c74a655505868e45c4a8c9505002954660df81b71c4e1af44a88f1caa0b54143b189512a21545e1918c26aa0b45c4046855300320d1c78e93112a0954560ec806caa13244ca8455058c1e541435e55079fa6541c62a54bb8ec654428b8c34722e22554a5d87590f12545400a8165037e1af478e82b5106a1f8c3fa88beaa2b0d9c187950d855e0802a5dd171068e142423c8541262252eaa83cc631082319aa5dd25506ce255424094c50d7a1aec0b284231232243c00a8dc10626124c1009001040652ec40287ff29b6537ca8394d917e5541e13391fb18bd536662c8c571fd630a2a5dc7c7284f5374790950d0ef224ac55f8ced130e536432a8c391a3e30da8b8c01d0032509c48989190f0214a423c806922e21aeaa13c3470a9e154ca1387892a0e3c744a8951129760052a88c313061620d2a83c4812a0e3524a88551397f2307c03b8c0caa231af40ac80151b820c2c100891d122e1aeaa13c01d0a5211e4a858069003205a4a13550f934223f2a86cc3529b3536433594dcaa0f541ca85c1bf036e1af635e89150d81541e00a8dc12a0e0c2ca84c9170401541e00c80151b8205a418586c3123a0802a82d4ed0c95540e60b8c1904ce3072a80c9a124f553fe1b194f301da087403654ed830a05a232bc34d0cad0d1e1a38091011e53b42e685d70aa6127c264c73109921ccaa7ec39507360f7c9c654fb90863d82a7cc143028a062c07a54f78e8e1e82a7ac5fd187553b6240870d29d953cea1194f187b60e52a77c5fd182553b62a0854f1a861782a75cd1b18cd530623c942789020ebe1d78d490d810ebe48a8d490d790d1e4aa83672982487c3078423068e1d643c483ae868f0d1c3ff9426a9d33c84a73c7791dc230241078bf4a84f4c44a1344bf898612fc47e54e587e24862a13c3472982255490f841b12fa057c211860f003212043e386bb0af2161c2e6806d0aa61fa440187311342509c10e94e3a9ba5386808892ca9bf318c8fd8c5ca9bb31848fd8c5aa9b7535c4c254d9930a24ac88fd11f18c1535e6278899189953061a387f52981531e4958c5aa9834c44a6054c398c23dac62d54c1803a255423c84a729850d1e2408d4912aa0d9ca6094c70c1e487c20d815f08461aec2bc806d100a0d1c0fa9316868f02441748491068d53563af8cd8a98f53043fc94c6a9a731647b58c5ea98f530400e852908f216b42a087ed2622533a790cf21189e1d1c62643af84020ebc48f54c18e1a531c2a985410a9e1f8ca6094cfa4aa22dc2f054c792aa531c90f94cf0d6a17342a994c18e621ccc26494c0a9a32fdc6288c651dae302aa67c955298e183ca6554c7a622531aa66c2410401531e00e85290aa616b4a6387310e6613244d154cba6221aeaa64c39507360fd407847b18f62247aa63c955298a15e49f554c592aa1b0420d897c8f671ecc10054c38d76183c29485ad0a821782a60c57906ce007400c8955297e1afc211841b02be25f44d189350ff2201448f81f5284d52fe4aa860f0a521fe49f589a2a97b119403654bb8e1e06c43994c9d993a224c4489035156152e61e083baa96f1b6c93d86750bf226848ff94b5a71a1cca916d22d155952ce2da93c0a70b4ba49c254b1837606d4218483998ba1b2c62148379072244c41b54af80d201ac23e4fe792a63f9aa56c20f078609ba9bcc9a126f13a264a886151d1132fe30b8cbea19b210c44787470f9e1e7c40e8adb15992c4e4cc90cd162552ae11c94a9913a1e8280ac9a12029529e2d685b10e7543c63a390f0a94b0ccca51c49709c9528619f87eb0521527e238887b12ed4aae1ad92aaa93b183c90f8f1d0d85526e84b8646a93314542ae85a50a0d525e036942328554d8e10c9362a92b0f1c4964dfb8bf237eaa49c7f7277152460248683028d523e33a9482a91b246c1cc548b84460e72a44c7530fca1ef2818c14b20614fbe3a993eea90f040c201548590864aeaa41c7530fc64e6aa40d1fd1082450aa3fc03f077d51f622092e1242e1042a3dc3e5076951e62208f86a8ef19347be80eea8eb09141da41278c9e049c32354738e3a51ca649c7f1192551ce38b8646a8e304141da546f889612baa36d2f90f8131f63a98c7ca8d70f8ca145469892210aaa33d33f20b9519618288fca8c7159434a5461a2861ddaa2fc4991b820d641ed849726960eeaa2ec8b511664d2aa2dc8af11624d2aa2cc8ff11ee0b841a05457942e2732a2ac88311f5514e2c493a4a5e74bcc58d545186b20f747a7544f86463d82a26c18d03b9) (q (ReplayFast.packedGroup 6 0x3b5460644198c2a254400d85890831363e4c98d8eaacb1b8403640f5a62203d2a79c5fd187d03d6807851901e91aae3558c389d6b0e6c1ca83df01e11aae8fd8c36896f064c0ca839a81eb403c29280f481ef0f746c840f5a01e1e243c083470f8e154c8cd85550a82153c3f187fd0fea1b7c2d884b7032601b4187838b01ea03dc05b81db1d690e2e1ac94f2861f268c39c81b1271a127c187830b060a0ba423b838b01ba13061008088896f22dc2d886e100da130424b84990d5612dc48e86a72af112de24b95652ad212dcac0d5132aff24acabec66b2af7304c03e8c008d57245c3559579896e17849d1807d227113064d187390362077424f956f06160c14260557797f231946069485185d55be1ef8d90a28f177c00b500fa28e25441a3956f0d42403c0df86db0b623834781801d1ff2005aab7d14712a20d1c36d956eaaeb0d64aa05573a42e103aab8c44108762ffaab7c4791c1a006c30a8418aadb305c6ba8c26aad7508c1cb5465862651928a3c3470db6451aab4c36306ca022a7dcd5071f715596ab28f1d0026106620c86c4aacb023c0db8f1d0d89557e6298c691c5631928a3c34708f2383400d86150832451c4a693110d8954be19e952eaa3b24ac62954d9958e34d44958e951879451e2408d49228d532e5f994d91899451e284834708f215042a78e0d0aa61b1c3e391472a3a1ffc40287ed116e532c2f08c5518c6319c5fd80171fd606c4618899f0e71547630a801b08321b14240951d130a22342f08017036212644d18738aa3b12043e387e91006350c00e85e1002e06ec24094dd1216245c97894db878224b28a3c3471c1a18542d8854108f2006c20c86c51216142478186c70f8e0c4c18787c5228e1ffc40294cb18aa318c6338bfb1fd6125c61854cbaa0e12048eccf2123b1451e3e39147284f30fc8f98c68a28f11e41a38e0d0c2a006c20c86c5121616c478183130a820c3c3e28f210a121b1c24087c7228e541c8ecc95d162a3c4c3ba94daa28f11e41a38e0d0c2a006c20c86c5121616c478183130a820c3c3e28305061614242a784810f8e200c47e89a129ba1b1ca1382030dc201b41748e3b162a3c4c49694cb130a0f44a6b8ee117e93ee66d98d5f12ba476220cc189036e05a21d7d14908c6119420c806d0b4e20ea1a3c4811a920ebc4a891470f0254447dc834709023a2465f956301161f8c3fa955f26695466974839aa28f4c44ab295190c1e3ee41d78951068e3a2465f91471c4e0224556808b055a106c4be9343094e3d4c3ad933504ce007c3ff8803224e2aac93d9425045e547490e8ab8aacb3ee41d7848108f2350cab255678ffe1fb445f556592a24f0441b891908461b0a9d0c9510d761af448c842310753ee69d0852526220ebc4a893a10f0254441a387c71d121fe4ab18e0912a2185c7dc8012aac706dc04386170d7d54d60b485530a9e060c39955318c1e54d435f53a1868e0ebc9d095190c1e25442a9864b29da4c447135529933e54c2a85cc532a5231a29d0c95108f2542c80795470d6e1aec7fc85df1e0601ac9d0554788f225445ca80170d8614a448c806b2749403e189900f27414a7e23184650993148c03643af875e14941d787f9068e0ebc94f84c8a983255465f95430d754a7e3e394c12a8e120424d87e30fea146494f95618026175c6d7555f9a36007a6d7c9550c2e36baa60c955197e550ca60555da3e62bfaaadd4ed12165272a3ccc1f18c231a463294791819339e1ac83db19ce0e52a3ec34d28f955661ca839d122e53b436144c9a6221322aabc70d002e004caaac66b15fd54ee45e9330899354ec2a9854f0991554e60c88931839554603e8c0caa9f307c606834d08215536610807d181d54ee988953aaa970d6476583baaa77551c24f80911e3a0d1c261953b0d75551e0478f1d2a1554ee4858917075e1e041a38481093e0244189830f1e3a1af4a9d80bf077615043e287f907821f1caa355498aa6153c3995547925a5372aa2c34d086a1042a9dc49f0a320222a65cc2b23f630a21d7c3af0c1e54ec4aa8347293a059ca6595439e3a13e4045553b875e54ec9889542a6a74d4c5fe55438aa65464a9e8f1d0b9a1322a9ec60f2a7a1af29afd35f180d55061ed8b74aa7f307498a8c0aaa7b53b4325553b875e546424f93112a7554660479518aa770ebc3078091011a3c7435e9535a9da54ce2a9864aaa4f02fc0845235889648d2a62cc17183e31ec60e44c188ee0ba21d7c3af08f2549c26083472a6a531437e950b0e1a54caa9bc22f05d1549e1d783470902549ca9a8d492a6d54e6009801eaa6f255423c8cbf0d761854949caf725262ab2a9ac347075e1ffca93c4812a4d54ce00b80132a572af473d801eaa4f35244aa84790f8e32fca60c6bb0c2a382657f91f315d513061d789552a5512fe49a891e875f0d1c1d784bf098137de1ac8df6898311e4a858481093e13045ca86b71a921aea260c54f08f21b0c487891d0c2a185c01e803f0aa613041dd46b78c2a185c04544bf875e153c2a08479068e53040db86b70aa615545ca85e1122a1adc48581b7093e245c25f88b70f5e13041dd80bf25aa549a5cac01700262e5429444bf9216127c48b87e91006382425f85e111be1cc225fd34b118212fc1dd553189761ceaa97c99711f954b687d897c875f0ebca95c3472a55) (ReplayFast.packedGroup 6 0x29407a897b23b642d409585531b4104ae85a85530256192aa06c223072904ae2a785532b5a503405b89a3007a1cecad5824102563f7aae5c9a30e6e06b40ee540d9216245cad68e19016e5032ac5cc29296e30c4ac4c267185942d6294854f08f201a42a990b50d761b0c8a8934d0e1a562c88a82451346446c1f483b4a16b1fc4294806908f242d2a8dcc3b04ce30da85ad0b529a71bf48f1d1e329a542d635e934d2b5925ee05280f50aa6572c4bd91db1b435624a4e8b790c9525eeae5854f0a82154c4038913122e242c6d091db23fe25ec3e290b52b4e0efc1db80b7024a3f7a4bdc8072a36153c2a995ab0e66268c0ec84d912f554266ea90009b43572c290854f0aa6201c8ed91ff01da03940368da10f5e42d4ad3870d117a0c34044821d2a1142d62ec8f1c9b43242c48b89130a9e15042a98b8d216a087435995ab0e66268c26c8da0ab97201c706852908f201a4ae586c322a257369a68ef10f51572e40395cb0f5e22342948e0d1ac6242c48b806908f21af49a683beab97242c489852900d238342a088070f8a572c387870d04a24cc2ae5c90b122e11e42a785532b561af439989a3269a13641dc551b8e1e1c34128953aa16b242c4898b8d2002546c387870d002902960528951216a5674ae1c99500bd42d60528951216a24643078e0d0a5211e403593c110763f8c9d288ab27ee545638795aaa16b476c85a95150aa656be0e9925aaa8f110420a5515814a2544a8a888d115a22ac00a95471ac654c2a8ac0a50a9e154c85a95af0a42268492d8a7f2a2956f63b193f71ea556be4a8852908f201ac41988370ec656bc15b50b5a3b6200c85a54db92a245442c094870e1e389aa43c15902c656f403653d9877e0edca43803ca16b02942a980f527b2148432590b529b6223446f8d632b5556fe60f95bb9cfa30baa6dc70f2b7d42d605289510aa61fa4add80f527b2192cae285870a42153ca9886fd2b9642d4ae18477121a1d8c41894db045e01b4a1282e90e76446c198812102660e22ae5c8ad2b934e8c7569332ab873d4c85a93f72b8e0a9cae155c780da0adc0718088a16b03b4072806d216a2bec7568aa8ab8b1aec5bc86c2a7b32544294847900d201ac35d86c303723fb4778934d00324f649d28837121a42bc1df55c380265706894912722723b5c55655bf92a21afca9887c3017256f685a8086ab770d641b1836515762aac5568ed715d5536e03485290c9603a407680e3080656a2052c0f50f8e02944878915123a183c30b8e0d0a52153c23c85530fd2536aadcc91d121e0efc1db83df243556de7568c28a9b701a4aad870f0e1a56a4a6d95a315d6449c1f2824b2b6b04241df55a987720edc01e824b2695556e360918d02d155661f88144814b02944a6959d20413b064a6949d234e2de60dc94ec8f53249448f87a9077d108e4a695a8814b03d43e384230aa6153c3f488030dfa530c8ed870f0dfa02942908b791342496c0ec806d1baa29fa5bcc92d078240445bc8359260e04248ff955b077102968ed870f0e1a3c7437e852900d63b04361891712160294aac95b383b6496aaacc06b22e224b41e09011076e0284aac4ec180d601a437e8fed29da562c00c822d2b66268419b8ec0ab6745c4ad8c92d07820e7480840a5922e242c05289a124b63b0426b833726960ee2052c90b122e24b41e09011014a4c6aad7c3372a1d2a0e0098a8320160efaad6c90b122e09ea211d1db08462684ad5c5530a9e1cc2211c0f523b6108cad4c6bb2b1211e2211d1db0845569e35e8733035a54f2211c7c70aa6153c3f488030e66568cad3842329c152de60b8485184d108e32580e5260e4b5421194b6ab4f1f1c48589170a5211e403486bd269a536c1dc55a59842121461855a3983e30bcad0c48529b9567e60d8485185556763728e0cab370cdc47e558b802605a2ac4c6bb2a62108e0478f1c868f0d1c449889118ad0d1e62c889918bd03d607a834709fa108c30a958792aa4c5aa6fc70d0bc10d1e21187f9068d4c5e1b09316868f0d1c8edc5b10db614a28a3c35b2b15108eac4851901ea56248ed84fd09f218544aa883b2a22320c21186c5037e451a8edc3470dbe537a728d4d923b630d461e8c3b1ca230e28edd4d92a3a47cc63091db18c9537e07a9589068e561c27e86c7090214243e395072b36537aaafcc5318c21d04aaf559b8c2a56664aa958eab2f541cac99595986a47cc62955938eea32ec6d98b1715e223346338ebb18bd5646a8394d90eea5472ac3d5890a2e561aac7c3611dd95636156883aab0f1fa407a958909f218544aa87c726221b142118ca30902561aa6fd1d929bd56261a386db2b11562e1b3822eaa330d6ca8c5589868e03d42d884810f8e38343c087e30fea1b8403695852b0f1aaca6e558592aa544415695839ea620ecabcc587117d1aae8f986aaa01f06ec9a54ff995b2118c854441998c22fe462d8c65185e3034421830f911e4aea07ac347201e1e0407a89512a2210643fc830e8833254400e84191ff206fc00b430f81ea254480787812a220d1c2d8830f0d4e4f0441d87e30fea22fc35b82ab2ac90c3e1a386db068e154c07a8951201e1e04a8887890b621f1c2a787e30ffa1fd4ac186e10dbe01b4ac0838b061e55e2ac1c6a12782177c45f55799cee0e946c85573aae255cc76a5569983e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x587c05288052c46153cb10867723fe476c07a955b2c3a586c48b890b0d6652d4ad58733127604841dc555bac3e029440296232c4214842a7867723fe476c30780f512a25734a98922d0cee248cb0c955b229a246cb12c42325e1588eb108521014a19dc8ff80f501da01b4b1183f32846267c6db84df12220b741ca5623814a588433b91ff01ca03b4307961f23b64c1c290854f223624d4b11961d068e52d46b195a6ac472544ae695311fca02249165621814a154c8fb9621014a587c3f688050ffe154c294806908f2153c70680f52c37248cb0c9623122e25441dc934d0d7a1bf495a961b130d588e77883b92bca4d3435e86c30e1a185cad45621814a587c402855301ea14a4035892306b20f8487b8db7014245c41ca561f8ff20292b0ec60f2b8a527478e94ed811e53b2a5acf1d0d66023c2e694b4aab7248caad561b9ed6579ab0cc93b07da446ab0bc6851b6d58566268bf318522db460341f586b20f846c8891f03ea2dd2b09c3231ed958361cd839507f203c2778c91d0d86454477844db9a4e3a52052c0a50fc602943fa84db0b620294b068c5b18ca224c60f87890ffa544c73e838b185d583626d960d014958466108c5d18ce482c618560d8b621e243e385250ffa5832b07cdc518395836abf96090716581ab05d1f31825582649683d12bf5581e8f98c22ac0b2584ab88bfd1c5e30427d0d5711f422ff2b01c35f15d55806082934aabf747cc5f644db814a136c4a695fb12f957fe75695fda18e260aafdc7c70ffa148c3fa90ff1a725384a8955f980fa57de73e8bfe89b702943fa84daabeb1c343984125876e04941df55f38cf24c1aaf7c9872bde567aaf8d00b26960ed2af7c8992bcd57b642188cc95073c745418d630d7954d630b82a6aa2f307403e8c0aa56b306c03e8c08817f02fc01e44dba56a545c05287890aa6153c3f18523116e57b41a389830dfa153c2a0855301ea57bcad586bd0e661784a9a818309b2135426d8013017e01b41da830905d157be2a785531e3a02442eb95ab0e6607640ed84d909aa136c03682e9057a00640fb8109076957b64d194d30e6157ae125900aa56b02943fa92b4abd3243c4859150abcf30642428c28abcb06f40da86bcaa2b1c3caf286bca56b54542a9854f256954564d19514aa2f02943fa9516abcb06b439b52c192a24b02af1c0e90c954b062c392c0abbf0cbc17455dda7ee130295fc9510b0e4afa863d0c71859576e1ac83dd0729545ea8b80a50f121f1c2a9854f0a4a1ff429195db0716544c3fe85230f120e2c29295c12af5576e4d1873b0e621c3cac094fd86b253f2ae7c2df08f9556eaad891eab9b54c44a8870f2b9e1afaa8bd517014a14943fe8523284655eca8995c18f8e47caaadc36306ca2aa403e8abaaa6325442c3870d0d7513067a992f9098222fa93ec91d121e56a493e82a6a56b1c3c95a55179346029423b87890f0203d42a9854f2b561cec387870d031a11ec88d82d92ade0f7c7a9812125f20ed2998c40f0346054a153c91d121e0efc80582a7007d463685a8c3d0cda2f8a85ac66b0cde2f5a800c41508220bdc1504fa188963042760d3bf19112e560c38fa0854f2474487824b077d04ae48e900309850296095894d2b3a0a9c30786170a52153c23c80690aa620c4052497baa2e2fc2052c12b129a0a9c30784792b3a185c294806902d21b044ba854112fa247448780a501ea26643868f3712f6201c5c6c3dd2b5125ee30b890f12321ea497c95b88f534cc48008b8c854f04acace82a70aa6153c387918d1aa50a9e095959d129a029407a82a70f5225f44ba95310e3a1bf438691ff2b8a06442c0806d05b225ec4038dd52b7a4eac21195da92f704acace894d0f5225f4153953112ea1c748ff95c50b0243fc38687f12bbe004c00a95c08f530a9c095959d129a029407a852908f242d4034806b0d761b0c4038ef102d21c3400c93a5121a2a0a211c0b700790a9e095959d129a029407a84230e1a3c7436187a90a522e54153806900d6201c9a6897512fa266423a83dd28e91ea64a68ec10e3a25d2153c52900d25732095c12b12a20a9c48c860f0c2e3834294854f08f201a40358553106620ec9d287a910631c3caad482d87de0e623d4c95102d24fdc2ef86c0854f04ac4a891db054e1c3c35f85530a9e4632153c0a50256476c4a880f52bba1bf438687a9100e48b42a982a7121a246c3b1808912f6148432595c501c620b4418806d065a571e122831492f711e44bd86c2aa3730d4a8d8c3e854f48b48ed89512bc211e4916864b1baa2544af085812b7a3d4c15395c6abc320cc186883a8f5304acaee870d014a476c4a880f5216a1fc42a985212bbe004c9a58015274601f455d83590f51577e3ad88b52b7a3d4c15395c70c95577609591db12a21aeca988478abb7243448d827aabb3085c144522d802648b2aebcdd51ea548b69a19335002a48b2aeac23f0401574e61f8c0f1af22f92ae8c2170401573e04688bf290d56b604688beaa4f307476a8c0a82c7058c0435509909e4b8285ac75b1f622544706852908f201ac41d915127ee4e92095c0a50256245430786171c1a14a42a784790a8201a42a990b50fe2534caad50b58c2e24544878919100e556c37e870f0e1a54eca8484c2950725ec5414da1990a4b824bdc245076e0efc1f495268257) (ReplayFast.packedGroup 6 0x3d43e386bb2a56200c2b282a90852118c22b94e1181a31846348c2f18a6316c44c8cd4abeb07ec09240ef814a04ac07a80950d66537ca6794d301dd0a0e12083b705060802077c80706ce255435d86bf2a5611e40af82a901de243412095d081df154c00c891f0c9607ec09280eeab7331846348e7318a5537e3fa80a512aa04ac3c094cf06ce1e2435980f529be25f4231952b0e1a1c3cadc552b92aa1aec35f85a702be01b2a6fc52329a625541b386bf02be01b4154842908ae268cad554cf8d6604ac05294c10dfa3d1c6becdaf15623dac55e4abb807a00fc6be46b3814a255407a86b31f62024c3f48abb06ce0ad400a94b982ca10c2757c12b014a2554165846312f92aee3f886b30fc602943ad812b12aa025407a855315761bf475789110f561ec47a985a708f21ad4156806d0c9606442154eaf8dfa2554704ccc919a70da448f4cc99992007a55dc955197e2bac55d801f23722aaa664cc9d13051ec66ea93c08d671fa409580a512aa03d4664949d02ce3a943af836712aa52740af852100da0aa421482e30f621aca664c7e3025602944aa80950a5211e403587f11b5e454435d82330dfa54ac3868b8d86ce1ece3af90b7049a0052359c2a9040104ae05280f5121e24743078617199211e40959255228904ae09580a512aa588430b8cc90c1e04ac3f687ff2b9a22dc294806b012a201411980690a8211e42a7891d014a255407a962f29be1acc916847f055e267c21886b12b551ace48e891912aa10ac7bd86b1299e42da26cc84319a63e1a095c0a509b24b44052812b0c1e332423c8617123258a40958cc9100e0294307854108f2153c30b891d121e025407a87b3116e58bca6f86b3002a2c0c13f827784ee0c523d9caeb007e00f4556801f297231ea26cc0f5014a332426c860f0a5201ac04a88030466154c034854108f2153c3d9962f123a2464b1c847f134257d45c647b38c1e185c3e38e0889b304ac3078cc90a8211e42a786171232029407a88072b9a58a445b962f29be48b435982af047e09fc18a412b8c1e3324294806b0a8211e42a78617123a243c0528955012a03d43f487f1046613644be845b0256495401f93d8825758bc30b890f123254ec095870d0f651366664860f0a5201ac04a87f104661fa42a9854108f2153c30b80a501ea1f1cb168617123a243c48c953b1d5e04ac48e890f0e1a537c39987310f5e268c26c83b6aa77022404580872a7533262a98cc88f6758ec48e891912aa1b042f084210f6558ee48e891912aa1ebc2ef820108421b02b1cd62f123a24644aa842b1ef61ac485b873111be537ab19cadb103952fe2258f868d67247448c86b29993185c48e890f01ea45143fa8523123a02944aa80f5297e1c3438786b119920052a5fc54f123a02944aa80f50e661cc4a5f84d503b258cab15c2a900d93a0662f8c2b1d022fd27b9c2b508610256052895501ea0d6c04a962b0b6219149e792e91ee65462b15c5532c5558de1ad845529c958d66138845185558ce9ed806cac57025405280f52c561fa407a80a5012a183c32580e501da0d6c4aa852125d201b421482ad05523a9655e94c11d4a007ab15c60f0c960394076835b12aa1484974806d08520ab41548abd29822ac4acec6fd1ed50256052895501ea02542d88e0d25d23a9c0b3959c812b154c04a46b3802a08fc85b4095814a03d4359962b0a52153c2a0806b012a1ffc40287ed1b5e255480e835b2c5e573492a88b729be48b4157842908aa56561a4824b06293abe3af8955011e02340b295e9117a10c40fb87c4812b58ac04a852900d601a40528955203a03d43598daf06b658bcaca963308aa10a4757808905713abe1ad895508aa10a46d781f11d5d58ce3f887e90a120d244d195ab0e1a58cc5558abd155a007c7f58afaac670d6c4aa875f002a0934157831508621eac358891eab2b029407a86b32c5e36bc1ad8fb10eb649549e0803f0f5658ca739ce731dc12e3600a90b720060c0c47e4095ac5614a403580a512aa407407a86b31b5e0d6c28487c72c5e2e34401962d2b2a025448689190eca1aec0fd870d2c6756a41df95eb87be5862acacf2106b62554101822d014207c4214843308aa0e34aca877919762c5caf586bb0dfa260cb1888991cae3172b18cc611856027c5fa55eb921e0eda04ac0a501ea1accb158529171a153c03485412c5e25546d7835b0f8e025435d870d1c1256e600a824b216d02566d7835b121e3ad48a2895506b657ac35880952b7157aeb1789550d821cc421088df0402537caf5562da4aa38225c6c0a501ea1accb17962b12aa40742a0854f1b5e0d6c40395cd24aa086445b94df2c5a24345c6562f82ca1c3c35e562da16e08fc916550d8cd630da85bd50d002904ae48787a9025654ea757c35b08aa42dc757562b814a03d43598daf2b3958a64aa92550116589e9e09623abc222faacec78906b6255429192e91d4e057c75a46b386b625542d3847925d21e242148ea72a32059c3e182ad0552550a052c0a52c3e1acc4a6959d2c4326444ba561b9122306ab0cd5e502113bc648b8ef0ab9b022404580872459556e1338c168d6702943f686b2a96b01f4602493584a20eda359c0a50ffe0294b108a97014a153cb10867723fe587c8ed80f50d66038c0c5873b0e6624d449d870d0e1e48b48a680888d67)) (q (ReplayFast.packedGroup 6 0x7fc6628feca16f42dc7f48c08a16f3fa484a8bf4a11310a418084de9fdb1bf4757c7ed23c539563c4851d08434fc4210806c9c130cdc2714ceb972a3fb2095c951025533163ff81fe95072544af041ff81de07fc00d84f90c2a4b54aa448f191e21cca0ffc0ef09f2185400d81ff1506253436191512a592a0e0ff80ef01ea33ac704851912a2242c48b86fd09f2006c386870f002e2a0c3f88e5519892a0e4a8890b122e201c1a38a829cab09441df95eb076d382607781ff19d6245c48589510dfa006c07a870d0e1e005c2a9854f0fd22af4387870d13420cdc92d88fd03b64be4ada4d7d9216245c9b24ceb81de13e430a86c303fe006c7f6818309fa04acae2915101ea14647048ceb1346154c2a7873a99d7006c7f6818300ce43ec37e801d1afa08b46758cc49afb1c3400b83331af9382607a80ef03fe13e427e812b0a321854361801b1fda060c033915121f6571400e87c71c121fa4401822d2b62568a704c9a10e1a138c19b80169afb0f8c26e4cc5aa2e39ec95a4abdabde260a0ffc0ef0a2a07fa359cc01041e2fb20ffc0ef12aa13e430a86c302be07fc9f3897c83ff03bc35981fe8f674ba421446b392aa13f430a958e884b42646304421854a577a0ffc1ff01de13e427e89550256534a0ffc0ef09f213f44aa812b0c2a454436181ff0fd2057c21284210a321acc28a92e88d671f1c284843311e6237c07a86b30a2a4fc2359d5b929c21c34ae38016884b03d4359895506b610a428a842500d91ace40186b284ef0a9413b82e88d67146400e822f0a2a01b4a128425854a1c3400b41ff8fd203bc27c861512aa1b0c8a8815f01ea07fc1ad851500da4ba421482a505aa107c00b41ff81de13e430a89550d86454427e812b0a32057c37e80f50a121f1c28a880300da07fc00e822f084a005c152833105d1109620f82d51d89107e2e885df11f907fe21993f1211104ae30a91512582578400b40ef81de04ac0528955012a03d421281ff083e32fc35d94c1198a1acc23c85530c964c5c8e9890d2be91ace3c09316883f03bc05289552c42107a260c781123d107e0528955025603bc0ff84251e8e1b0c20f86b329aa1bf426091e28d673d1c37e86b30f6507fe21280ef025602944aa80f512fa07fca60952b06ce4f6a0ffc9551e8e454437e87ff0f660d9c7bd8429055e07fc00a85db0bbe43b48f147b39e8e36bc37e8abd252636bc3f08e548f633dac5fa46b38fce35f2212c0ef025602944aa84250d6632fc35d86bf05963abc662816508420b8c3ff8587014a1ec43b187b32bb91ec63ff85870112559c7a987811c111ace07780a512aa5884260842501ea0294a6f812b0d661ec46d791471c131d6cae647b18d6603d405294df01de04ac4aa80950b4e175c35a8f0508f24fc42a987ed0c9610740c89191123d1096077812b014a255407a8f6312fa109465f82cb0112022c15695671bf1109626080f5014a25547b180ef02561acc3d88daf0d865734490875b084a20ea3d8c9550d6a10ac3f683692b991ace3fc80ee89831ffc077c0ef0d6604ac052895501ea1304a6f87b11c1242dc7828daf0d8602240458421117e20da704c6b31c121ec407a80a501de1304a6f895529b63c144be8daf2b99536e077812b25821acc3d880f5014a1304a6f8cc88f63200c3d880f5014a03bc26094df1c1204ac04a87c729b5537e4aa92550d6a3dcaa6dd4db121a246c7828daf22893c1648d89550d6a3c12a6dd1470b4e11e48a386b50dfa2554aeb8431055a0acc417806d08b2537ca6d95608f6303bc052895501ea3d8c40187b09ec70d9c7b147b1898203bc052895501ea1f1c3d8891b085210ac7ce82ad0566059c0af8aeb00da1484aab892a8f63154c26080ef014a025407a87c70dfa25543d885a70d6a10ac2168369055a537c03681d924b542de8a385a711c325548a386b51ee64b0437e841d08620ab4159806d03223a3c47095609d1f2ac46e2801e883b0da420e80891d1d332637e89552c4e1ad4215891106d23322704c7f501de42dc09587812582130437e86b3014a255407a96270d6a10ac7b989111c1142de3fa90b6abaf1074aeb514792aa1b0c210883aa16f1e0426080ef0d6604ac05280f50aa6153c29193e925822554b1386b5216e3dce1b38f72a16f1bf44aa8e09122210c4156806d08b206344d1873a91c306f406244c181de1acc09580a512aa03d465f86bb0d7e0b2c7578587055a42dc4708803098210a41b38aeb1562007c55d8c7e89830ab40b28955197e331417184c10ec65732470d0b7012a03bc052895502560b2c15686bf02ca1aec2c386b301ea1f1c403962d085237e48a388e105d158b64aa8cbf198a115c17194df0ec63e6c8018014a9bf538457550b7814a03bc4aa812b05960ab43c08f530f121aec2c386b3216e0ba44708307117d42de07780a512aa04ac35d85870d7e059416582ad0f021e2465f86b3198a1fd426040ef81de200c85b80a512aa58b435980950f8e25f437e845b29c2530aa67cbf311322fd285bc0ef1006537c04a80a512aa04acb168f4722a203bc35994cf06ce03d43e385530a9e58e42148f7b165607fc38690b6ac731bf428484332c72422684494e118c239cc634563992aa3d1c361815f08ae01b437e901509a23754a87562d81de1acc05294cf06ce537c0958955012a) (ReplayFast.packedGroup 6 0x589c2c486b50d5e1a842c08f7311c23322475c32d0eaa1fd4052927f11d6185430b96290b0e1ae455882b51ee63d4ca8888be9563185430b96290b0e24744878089007a2ac400f88bf11263d4c4c28b2b090209ea475c0a50fea0cb493f8755191a3f8cb14947b0b02161c15a821f1ea60b2c03688bf2a2223aa7f1c36902ce4f9c65f86c52b0a54442c0858700da3f8c009547b814a32340458089117e3d4c15693c19d6a0b2a646c5890a0e4f042ee9626865b1fd41968c8d29a60d6c1a3898509024f9c9674c8d8fea534c19680a50f261fd41a38e41191945169e7864e991b08841ad8c8d121e185430b9144991b08841ad93e7191a08a475a86bf0d76057c0b2806d0afa022415c8429071a57c2196c7fd0659509e30a86bf0d76057c2be806ca84b1b1c2b286ba865b1fd4949832d12364b3ca6993e782ce32fc8c78eb4a59f1d643ab891b121a09de13b947e865b1fd4a69832ca3b30a54214432d8fea4a4c05291d902ca1e4c595832d06ce10c2949c3471c81476694987f5259e08ac1b38b2b085210c40c384a300da08ac0f78b2b116e476400a831509a613449edceb50aad476605291d8a59f2cac1a382e31c823b12646cc8d01154a4e052879289ab1cc426a8732a3b3179c2bc8eb50b6d155e39b85570e690cb6595832d045546de1f894969fc706ec7f1514786d22baa7f6c013224d3f8e0c980c49f7322b41598f529d6b1b74ab24e558b0e22ac9e04e51892251ea704c4931c11320e36d86468f57463c9e747a1914a1e7a2aac3090769154e753842f06160ae2260ca7f00d9128e171847e865b0b8c21642778eae1d6401e40f598b6347c63040a5812a1fb405240ef8c2a005c0b286c4814b03bc36f809501de1b1c07a895112aa02943f185170a121f1c3f495072abe509c196929281eb025426080ef01ea09dc25180a50036185427c86c503124d340b481ad0aaa320c3f487ab0a2e1f1c2a785530fe21ce4ac08d4f1345155630a84f90d8a06249a6801b02d206b436385170a121f1c2a785530aaa1fa43f887392abe39444d1957f2ab24632251c0ef0db609dc07785b1012a1b1c28487c708f23c0c3f494270dc201b4ac6955f2526541c196c95d162a3c4c7f4950484ef1f8c04ac0ef0dbe46dc07785b1012a14a413b88050ffe007407a85090f8e0cb43d089171216254436392cf2a0e3c841a389852b4a52dcac5959f2b26128c73947a1865a46dc07785b1012a09dc40285290c2a007400d85530a9e11e426080f50d8a1b849a68169011a06b4129873912760ed2196d1b701de16c404a8277100a1ffc29486150a9e3c0c23c854109821b1c07a85090f8e255436286e102ca01b4ac688b70bc2005c152832d133e3fb472a432d916e541c7908fb9068e532c5668af10f4208d418a83172b2623346284277a36e0254077854f08f2150426086c701ea14243e38277122e242c4a889551e420cb4a858807116e541ca92960b2b2217848ec918d090a24b4ac583c1228d0cb63e38509012a46dc13b895101de1b1c2d885290982200c1968917003a006c2a9854f0dc24de48c680f12a824f6a196c95512a20cb213bc0ef0b6246dc04a85290c2a130437084790d8a006c2aa85530a9e3c0c363850904ee4d340b4808f035a1ce475a8fe32c4d3ad63e38f211d6a201cac889a31bfe463275ac7c710062684196c4212b4509de07785b1236e0254294861509821b8403684790d8a153c78185410d8e03d428487c702ca56347908eb52a16201ca8388b72a4a25748ec85e1068e2c5400b892d2b2e3c4c1968277094a1dd49f88c269d6b03bc2d891b7012a3c0c23c84c10dc201b4ac685530a9e1b1c07a85090f8e200c75a93f126f20cf44d0918d09be0f6c9edd42729b253a4a8e4eb5a36e03bc2d8809510063c0c23c85290dc201b4ac6801b01ea14243e393db25d20d6c21482d71d694f6ea1394e12b724d7e617844b18194b3e4cf83e7136e0edc39492cf04a5025604a85192c3d451e6be8f2f2be11e264b0942688435824b03441992aa2474354918e812b1fe404a41ffa5d20d6cb06409581de1b7c4aa91b7098203bc2d880f50f8e0254036815f032a23ac215891d06ce0da436295430b12161c159808726bd02563fa89550f02130407780f50a82153c28c841d116e02542f086a70d5a451a04ac0f501de1e043fa8519083a02543fe8067236e25543c484c10b621f1c5359427083210849af816503fe021a9afd127002a557220cd4e108314b5639684e2a58330247178c2aa52752ec63047b3aa320d6c16b87b2a36f1b6c077441d92aa563415686ad0b0e07fc8c7841d0859451e36281ff231e0da4aa150fba7e20ab47b1822f067a4fc41744eaf85b220ea541d3f108591a7e4c98caa898343ec260869f01de1a8437e91db09fa43b45418eae8d3f03bc36f869e998b0d6475a469f8d3e331437e80ef0d8e14243e384c121f641548f9955e898303bc2d886e100da1c5438b84c121da0cc46ec88fca1f714642604e8fa6be260a662c4c101de1a8c6ec8c828d3f145c260c0ef01ea02942d886a5236e1a8c34f86fd0db614a426087f50fc60da41b38e8e83ff0d9c154843081df03bc00d861509f207fc66292d50a9e2e42429c92310a543b6386870f002d395672a801d045e14542104fed86b611541f99088998b03bc27c84fd0256))) (q (q (ReplayFast.packedGroup 6 0x1f1c04f892d18520f545ee83592a92532aa96c5c324dd37ae16687c7113254b46f589832abe2c345f588991cfa4b445f4555f8dfa22645fd892b125a0f04aae8acd2ab1557609e891d122e4a1a6f5c92d07a20f546f58b0d17aa47cc8538c229bd70f047b58deb17960d6409e955c9bd737acaaecacd2ab224aa6f5c3d50d1236cc6af8deb125655745f290a72a4955767708b231d76395c2cf862902fe44aaaacc6551a3d04f66d98d5f0279555e1e8892caa5b0cb45f887c72a595526a728c792a87508caa0c5b3012954b644c892d07a20f546138bdb13061bf4a95c9a129ef076c6fd54e788b625fa359c1ad03060772166c2cd161a53da166c7c7059a2fec82f8c0e859b53dc19687c70d660b34a96510d934229ee36d927a859b54ac30d8f210d122264aa082cd159a347c560892a859b36cc6af8adb29ce391c6f58ebb1cae335c2cf82cd02fe443453a8a7b15020164039926eaa832fc482f8c048d671acca96cc4f18123b5c5fa46b38d6654ae5f98c071dae3132359c8991256260c334918d0dfa17e49bc4409908a36cc6af8adb29ce391c75d8e570d6610cc40e8623052a29c41a5837308122ff42488428a3b30d8424891d8aa3b083c72354f78f8e5382a12d0ef19114a1e56d8d5f1d76509466b50cd8c1e34f42fc86750db649ec47888e5035a060c05281dd0ab604c4324432d865a25344aa89510f8e433460f87f50ffa2fe49438c68a1c322644858917162a2b3c87094f6a19b470c196894d0fea1f1ca92895512a24334b0554db98b2391462f547ba8be0ee2a1dc06b2875504ea0991712bb5513ea278beb17aa0f54496544f925a4e1e1e883d3179d3e2660e8e7d18591526072927688434e1ca27432d8a921fd41968f890842316c632889305a256faa27c22915b245229c3c2e310d21d5411090ff0b024e927c4c7fd084215247c4944f0fea0cb4a894f8988420cb460f87f5068e56ea210c32d0a921e147c48359289e10841ee82270732576c23990ff1ada1ba43c9890d12321d5c3ac95c5084615e413d8d37270e3702a27c35907b611ac1ca878704522b644be4421a38610829eccc131cfa308a210c7c708413e263fe8f88a16b57dc5fe4f898a921f1ca708f3193323cc2791c08f0e1e3c8a196c549065a35b423286eb02be1fd4434834713063f8c37e84811f12354a76ec8730dbe4082475c6d50da627222a4c7fd27b21d5485a87f50a92307c03e8c0d06b2316c63288930f0a261473e8983090230bc37e83db28d223aca6093c1045208841db83b51d6a2bac4878edca7b31ff43fa90b518d2152460f8bf90f8e4a1e6328c611086316c3a38893178e2e4c5ac91e3130a47a4877870b238612a461e8a8f0bfa101c5668af1235603d446591ef250e0d543699354880f357c56d84071f0d4e7e21d944e98f319f463c50b58ffa42d286ac2270eaa43543c950b5a8f64f641ac85490fea1e143e3892b125a0f048e190b52a4a43343aa94692982536c11482212a224e7c9d294e9aaf23d4aa6dc75511d653049e08221076a5366081803ca8ff47cc61d50cda386532c7f191e3219a51faa65d1f3186d433649591c32976195432990cd081643c2a60c3590f260e6448687570eb25892a3fd1f3238630eaa3dc7fd0a924f643c287c717d224ac496866907aa2f4c63c960aa8d31e1c43592e4a83b1d243cf4c798c1e31e29fac5bd0b8e2bcc5678d1ea7834a749e0824b2b0533066da8d5f25c233bc41f8cc0a7b315243fa87fd0f8e470cac051458c1e03b48a2524794ae103c4c28295248d4f060fb929ca59f11041a6840ea5070f2c1ea8bd0a4ff1c2c4c650a78c1e1b6caf944078886111420390a7207d3d5e2408f568f0b1e1404a52458b4644aa2a4c7c7065a20fc3c387f50a9221ac872886d02be4a0c1b092bf0ffa3ad493f843329c2316c6328c6917f2491461752bfa7e217aa75fc42f10563afa941c15f06b64ba425b927f885e49f441586fd1d7f1b0c48e8ebea4fb0b2c35e891d105610ba7f1c347130915261968fe30fea0d842488ff9110e16d42d585af116e534c6d7849106c21af435d8165121e185493e85e10d6e152493f84d51ef549fe1df83b707ca58627fcc45705b610a27f1c7f5065a0d1c7f1888700d216ac2da85af13061bf435e89a30e621a0cae54fe3a5260b6c1738ec48bd70d84a34441da79e389a1a4c5eb11f90cb6052832d06921d543c98ab11fc63fe4475841d15b24524232806d0b0236bcb14441d8eaa0b8cac2841d22913fe63aa87f711be2cac7a94fe39ff225d26f8c46315b11ad62b2882286931ff41a487f5065a02943ac8757123624341a386df12ea40744be899908ca118c03685f30b6e3f8c37e86b5131612046f84fe3923232fc6a9841b259d392e24e93f486931ff419680a50f262ac43fa8347116e2cac725821f03de2b644ba897d133211941a4806d0be616dc2bc8e411991392e3c98ab104560b8c36f897c9be310c494193d899930d9c218831502ca0052646c3691c952ac680e822915b123ae30a8c8c91c354440df8fec8d43185c575432d865a1d543fa80a50d421e4c114822111c24f0437e92bf2c4e160435a92e91b363a9a470c6150c2e5074b14801f0b021ae444992e91c823a9a350c32d0eaa1fd447592bf2c4e1a842c488e12a2206fc99a9561002a37c400f48e1a57e) (ReplayFast.packedGroup 6 0x17cc398536f9876099c61f4f199e3225d29b3c3e309220ed2966c0ab01b149769d88094a4a30d9c217514789022632855c1bf21554436185842aa19b0d345054e91866e22b49b346c18d763a443604fff929a1b94707805f12ea36c478c8187293a49da38fc71f03b64fe27cdc87b08da25fa77ad3f10926138a313cdb31b6a189c5384ec1803203c20c1c80303053afe21a83c70959397e1b18ef49b434fc4ac54c8586ee18d258ec8b9190a434a31cc6390c62035472f4a7b8c1e191a4f0c45d04460d6c1ca48f19812110460d48e9a1a62722472c951003a1d84a2948e1934226e246bc3fb24b91e260c9806c8b8f1204218440986d24f9c9b78012859b0d6c9c2806c8307060c470887b15b2218c47282cd259a43320c1c8e111ca0b340c194c30dfa29ec2044183859a171c634832d11c2235c47488e5107e314c62d88671c4a21940c18c1f1d5a30bc5fc8c5b1d6a076492d868317c61e24606844116391e262348e6a830705bc5fc86fd030631a461e86fd183e2f1c5ac9581185e3ee447889e08b8f0b34634832d17f2314c3e38789298610243078da10942171a3c4c2cd18d22384472883f17f20cb46298c5b10ce389443287892a663034ae18ec31f3630ba3c4c32d18b6314c5fc8ec102be1f1c75a8ebf2b863034107878918d13afe4aa835b25d23afa760c6fd02be255475a93db031a49f2470c2cd11c23b047ff90cd983e56845868c2e9fff4b444704ec1aabe2386166832d18a631a447094c30dfa10248868da08b8f530c37e8c5b18c2226439f840512aa4a1c2e34da18c1e1f1ca6186fd18c2316c44c8c2f1cfa307c4aa9287159a03d429590cc881330f41968c5318d231844228bf918b61f1c7608c2f0812307c7ff8c0d1b423b0a7ffc6fd16b22e4c5e38c5b18c2211444c873f0d120f6caae8acd01ea52ac8d591fb1ffe18040d48a7323de449e1aa9101141a143ca968add19ad102661786fd18b62fe463088990e7e10144aa85c708120f6caae45c798c2316c5e38b93159a03d4a5591fb0b8e4942760cc6118b6226473e8ec1183d3e6e6428c8e9d830cb43e3840518b6314c630889918d23ee439f8bc717262d64384870b0bfa53742438c8914563b0414f91ab03d62bf45664ec1908a20749f08add089e3c4cac84db98a5603d2470d5a311c132863b183671f352386470832d059a316c7608ca1181a2fe44c38db90246307a6dcc5f92aca4fc44c18987111a1204a87958129be562c19b90ed228d328619682cd17f2314c606820f18d2316c3e38789985e4d7c8e88fb9187a31a439f8bc717262d642fe87890e7e32846dc951e9943290c95890fd141a0e142868351194143ee1b493e69d831bf4606895117f2314c2fc95651d822684ac0957f111a22ac87d8c1f0246261287dd12721f53b0661e8c0d18d21cfc5e38b9316b21f1c617935f23a21c2438585fd1d821e263699549190a1e22760cfb9041e1cfca8f8a43159e4ac45068385047214341a880d51d81547e58a81792743121c6c948e1814a320c4704cbf914614bc3cf48e1859a0cb46298c5b197e2382893c493092a3fb265fc5f9134232fc387870d1fda22b4acd4cbf8bf25594a1189a12afe560419e88ab115a56147f648e197f230bc89388e11d5a307a646c49d09363fb2470c9510bf2559497495b1197e1c3c3868fed11c20acc3b18761191a2baa893d59718d230f437e8fb9178e2d6465f8c1f13c21b54478c6d3139612145e38b931b4e261445288f09f732c8c642806093c3307c21d88090e7e2f1c5c98b590f8e1a244b08e7d162a2c3c2e588a51e26552438585fd1912282c539835506a615d44d491ef0a1a278265fc95125d256c41ad951f197e3a249d08aeb0b0e1d8c15a8fb9085e0594893551f92a23ad41568ca3191a10bc57586ad24a9239e155951e859b0b34aa195b510ce23944738e25279e56e2ae1c95102be11642f55533a79e183c8a280ed2a6556e633a873b031647faadad5a32a8556c61ad92e92b15568e0528c8291e31c2c64446498132026c25941838c1e254433a86db1a7a49ec47895311d12239446f89a1030606b405290cd03ba56f432480df0081565e2fa9564a253004c89454bdab163e5ca5e5593a1fe25f2ac5c9512b25550eaa182cd2b161f1cb048beb206e0f044d085f92aca260c4c3888d0902565cac081d90e1e1c3427283372be1562eaa182cd0f8e17e4ab2903707820f441ea958b0e1e1c34b0389a10bf2260c4c3888d0902565c37081d924b6139434183372401562e2fc95650f8e24acb0386692b15565e71284c0ab2710ac214815f2af1559643280a52ac95646aa489caaa87550c3e395fa96d31d845b45543aa861bf416687c70bf2027c495892d0cd20f54b0389a12b161b74398558b8bf22684ac093790e7222ac45681d3240156160e98e6a847308e44528a9cab07168c3ba55818bf22684abf886714fd55fe03681d927b555e6156806caacf20fc3bb556590ca1604ab0c6dd0b6d4a166af8db310b24a149e85543865a550aaafc9510dbe570aaa1c7c72a0937ae2c085b699eb0c7467a4b6388a62d8a166c32d0f8e0b346f58c4f29762fd43e39631125a0f041ea8bdf06b231e4aa192189907183c33a8c82a2eb0b5c8ba4d93973a364a664c2a90936255466455498a1e21643ba4deb859a0cb46f58bf3189a)) (q (ReplayFast.packedGroup 6 0x4fa42f985b70aca4bdc56e89f7159e32d432e80f495c311242fe83c518c2316c4498bc716b21bf438586bb0aca4bdc56e8ae1195a290c56790fd137e05dc9e380f52842374269ec73f1a7937ae64b86eb129a32a44bc4d3d99d22cfc3ba46d9a7b6316c0c18c651126025460688bb047e25346f58c970db219d48ff8c8305a2452c0718517185e34f457586fd1cfa262c60f84811ee51b6664b816f107e2f8c5e38b9316b225643e38689187a463417782d1185d0bbe069873f0bfa269c28788930db22a7c5668af11666374446682ef0642272465f89d48db30f140698d271b6a468422386d89bd708fc36f93db18b6060c632894d014a37ac4be82d127d2550461753db917602543e393db292952965398e36a7b71f1c0c1823f012a22ec36f955f2a8625349ed8e6f125a4f2c33483cd17aa2664ac8918ca7b725349ed94a5133219d4ac8d1ff19063f24b0e5543929a550cac2c67523fe320c8a5949caabf060c11f80951176557c3e395851cde24b49e583cd17aa2664708918cab0b1f1ca828be0aabf2f443e382d124ba2ffaa52d4a51875550e6008bd1299719c449554a589e62f82a4acc072a0a2f72a10c2fb23dd49f65fe83cd17a549b66e28c6491770cb40c18807047e22ec752c3fb00921b7c4cc81db0d0637fc2ab870d0e1e52949a548bb83063a9463288bb18c230bc62d8347065a201c0248095047e25343e386df0d0639f47b591fb183e1bf424083e906c249b421493e90be64e144b780a50b6e532c2ad526d852a2c045818cdd05122b7411a926c9d4b1f1c0c18095292a49f40c187c7012a525475280a51906508293ecc29180e3c361e38c7a9d4b0cb40c18683047e1b7c3e38807012a22eca4a8049129a508430791ff1e1a320c49685210a2e58741e088851d4a0b94170908184820a2245dc23f065a060c403908118b63194617927d117555064498ef0a9bf1ba44ba527d80921a0c93e9543192d49f636f8893014a37ac9f48ef091774204617818318ca316c449823f129a1b7c45d8c9710e23bc40eb815f24fa065c386870f01b63fb4159842f123a0d9c3618589011122ee11f86df11754ea617182df051142068408095047e1f1c34193a92a82325a9d4d081012a1f1c0528c832752537aaa1c1d703220fa40a35081812a060c8405541a9be503ca10c0950f8e4ea2a07c0e923fd4ea698593cb2c0d4c2e8f98c00a1031f1ca4a4db9992e25f2166cc29078e301a142c485086a0d349234095847e2a941968183100e025463282cd047e503c6178c5b112642041968183100e576c0c1832d047e25344be8f4912f231946308841100e1f1c1118219050a36e4036871d0b561aec9d486a0859b02546178c5b03063194449823f2abe0b34778508188c23bc673e8c1e9b73316c39f820304461ddc0368abf0be616cc6768db90ab5025611f8095154b11ac965430b84460e2a04ac23f065a060c403830b0cea550c8ff8c8301da0254290955f12de4f9c442430b847e0cb40c188070f8e3bc48c6892a859b253436f80692b2611cc033835b02be52f4166927d06160ad4386870f15493bc63e3868300925604aaf8f21284243fcaa090ff0be61184ac080490d061b7c4a6855b299616dc41f896f21024e147f886151de2571498554cb8af215f429d54218dbe25344be883f2bb6088ca1090818406088c3bb806d157e17cc676855b28fe4204a65555f8dbe253464b80a52abe25f2ac0c68307ea039c0eb8faaaabf253436f92c721fe25bc6f5c5f31bd5503e3748ad921fe4f9e11195daa7b730b45f0925d87a624b263cc60f2be603ac63c925d279d08fe0c1832d047e31446268893130608fc19681832a164f9c3e393db180a503c5ed9505879a24b2a07c68303b61bf43e391f3186a1b6caaf53db847e0cb40c1950b0f8e429ca858aef17b5429e3e390a72a09368661a867117b508fe9f38183065a542c40387c7047e4f6ca07892b125a532c334866f0782183c36d8bdd03b601240a28105130622341a395311b424cd2a07c23f065a060ca8587c71256532c337860f0db657cc5ee53db8f8e1bf449594cb0cd219bc36d958117b908fe0c1823f18ce224c4c18183047e4f9c196950b0f8e1bf49ed86db0cea24ac496940f181e0f345f2958183b6557e399854f1905503e853866f17c91b6602c8ab70db1332630a8617281d08fe9f38183065a542c40387c704ce557c664892b125a260c1e086750db6183c4468347047e54c4387866f17c2429c0ed8049028a4d2c6d0c497048a0ccc18a8b0305113326133873f0f8e1bf4495892d047e332432a86530cde1e7c5f08acd214e357c5388c0b06960d341b68985183a538c2408da099931484641423f878219d436d860f111a0d1c4a895311d1234f435d85810cde2f840ed8049028e05140c287c3036a4d2c211934d067208fc664555f8306099c196950b0f8e51faa99c2b504014f9e0c189a3065a542c3e393e72a661bf4aa194df2abe3714628555f8f8e557cab2cdc518cd557e1339495985a525460555438cea1b6c30790a723fe191c076854f223554ce36d95ab1905537e60394951851530e8f9950aa9570f1c5e853e783060cb4a8593e718b231348fa8c36a8a7319c618920b18414fe60c5818d072d4f9e0c1832d2a161f1ca8293db865a1f1c0c1950b125619ac9b753858dba) (q (ReplayFast.packedGroup 6 0x220ca29c2dd1201361606983c5238e361498a5385944e2be286dd5e11fee20ea687c20321b504e60b481390f0b267c68741398f0a31740b4945313361a044a48139177141264cf868520911e163c29203933e480a8edd4b713091e168ed87852a05349649183e112811e163c2868127091e16340951523b605a43c28b4d170e2eec6148bdd1246579c73e834712a2530460383e11a4a388cac854c188760d34a6047858d02476c0b489230f0a2512a8ad51b23b7266c9ac951502d21a04ab58139933617e46fd8731027248442b084f723b555ae0b48bb9933617e439c8731031e3ad40ee808f011a2ee448088ff10ce2302a8ac99b02d2277aa7cc77307051e161f083eb0f0953061e280d3234b46940bc51e585c601b2711c3590c2e18548f2956b1c4503c605c818501e151a62008944a8771f347234cc38696241c6618396a70b05a44918b26a40705a468750bf982e2fa45fe8c112902306a4dbcc0510823022360ce830dbe253485f8d39198e16bca8a86c082d34e1404a8169129a264436f86811d06155c4db920312e948269048630a70b02546c08168a47330746168aa5868e39f20b4c169154a301c0b48c192b2e025487bc80500f92a9604a8805012a05a460c959718b231745528c57068e210c3e38bf30d024e7c8fb8c28954b0254402816918ba565c62c809528d23134427892312a230643e38bf319ce4e1461495e7087639f41918ecf111a2c5c58d8aa51de626fc56184b10bc648e24d5d34b002653e20b4c0950ff20254402816892732c3c4b14169ab2e05a43c2d5172a9a556c13394b48f07224c633477f912631422a4c08f2b590a0e2da888a82d326ac307809512460f841ac957f0f0a1fec141877f28764f3c03685490c8e24e433f816908f60e5411092f1007a15f4b0c41698c1e0d641f0943b279e191c33f8549050601b43c182210f2616ac0b4478386b20f8449190f68eff1e0c3bf94c0aaff02544d595972afe568e44095a1814a566a87bd2f102120d64491808d0932094c87b559b8c1e1b6c33b8646aaff183c4a888052b2154e600a9538aabb03e497849ab812a1fe44d5532386ba4c8aa34c75512a21fec3c2892307c20d6473b94690c2e18543c993c1044200f4679551188462dd26bfc2dd05be0e6a4d5c9ab2b2e319c04a86811afe318c4918db72b4a3eea6bfd597012a4e14a2949abab2e02544d5955b2a22535c73e8c27133e35faa88c9ab012a565c3e3955c935726ac04a88052b2e31444498c1712a202543e38bf1270a309c9cf883f2a222464ac849ab812a20144d54fef92a201a403585810dba3fbc36049ab812a565c34087c71356556a9c2c68112a2267c1f98db7270a2434488957f28460e5410e82d705ca0b746518f531076137c27395cd0626161c0e980129357254449195911b6e24642fd86170c2a57340ef9511107e099c39f8b55171e2f0c61d8c2d1f123ab476788a511461c2c58a8c891e2628344d58774aa230d644918951278233cc87b81bb2a22127a212c013084939761018e5caab7556c60e555d87c2099caae8c5eab2f1ffc04a55919246339aac2ca3f16d940ae342902aab0728d4519556b83de00faaafc35928be56a2673c3e11fca0d640fa891f25e21d842114169a066339c37186bd2c3205a40db8d76aabb248c44c83592aba2b3472291fb046a120487b554385ba0b8c27154df8cd630ea499c66b126552ce43e94dea94b08941745495869a43c20c1c0d503052a9648c86a7154a2e22a10c87f043e1e4a9edcc091c8630aa93bcc2317fe3ae45ea525d9ada25f43c982e308e9451611380f69aa745246a982e321ab061c03650a78b3e560a803cc19183a306c4218ccc9de3439441386e11de13fbe75a93950d753bc60ac86bc9da7075c3994ea58e92144a72ac2d7194538de1f790d4999b1d1c7f74cb58b0e2d1a36cd0e50db12da67698a9c967f329c16c847a95c30fbcab54aa58b0252ca4d3c33909b922ee3aa8e548f5716a436246d98eaa544441a8ff70f251a961e58b808c0719ac61f4425802a005c556432d8d4a1eaa177c1d90e6d0bb6ab8895e8507019c8a2427b92220e5a11fc61516d1060e0668b3e82333f2480340f58dca183c4a6897912ea118487f85b30b56571493b4095865a060c403823f012a314c6268c510f8e03d45ed81192a0a301208ccaa524ba309a07acea5184e429c9e58c04812b1b6445d8095047e253436f958503064f6c36c8425047e09ec4cc88bb27b62f8c04a8c0d187a034c36f818318ca1b64630884118b6224c39f8b930f8e1a2437e93f50aae070c8c685fd134e143c07a8add15e64bdc66e88cd1196261493782ed294903d662d873f1e2627dc5678a0d19d203d41b7865d023109ee45d93db17c602546068c3d047e1b7c0c1832d0db2180c7a48c6518c2210462d8bc717262d644a68959100e1f1c3448c2f231a0bbc8fd848104f62b847b5427b9232243c48e86150c2e2bac13d8283199a5862301c18327b6319436c88bb012a303411f87c7014a31844208c5b11261cfc5c98b590dbe320c61e8cb5133225fc69c845b0be616dc60f8565069a4bdc56e8adb1e26283485c8af119d2180c8f48983130a232c10489a91c6d32d662d8893185e3bc46178be3190630f436f8c611082316c4498bc717262d644a689590d1246341778f6b12fa) (ReplayFast.packedGroup 6 0x4a449734043827205a462d828500860bf46328c1f0d121cfc6298747239e31a42208c610e961d24250834d187a2e4c5e38b5906d6544c44980770d82042c4f9883f25c22c5452190ef23d22614246913d13b226a452780cd07b20dfa4f9c9f31d12076c1f1868300921ccc7d58dff0bda0414211934b2b7a0d8c9c849f399563ad2360c36b2a260f8c4a88c1f17c633245dc8fef0d8e3a24a9886bf169e445445f8fed290e056487242fd8e7a1cfc629874718c221844d08c1f0d12473c6348441069a30f45c98bc716b20dac17e8a43162a491c877956916c61204091913d0da62fe44e583e3067e0afc26f8de509ca063403642fd8e7a1cfc629874718c221844d08c1f0d12473c6348441069a30f417e88c529ee2f8a17eca91195a294c58a86c080870a1409c804318a63cc409c804318a6307c1a68c3d0bfa316c6348441141624245068b0f147e296c17e89f30eaa257c41f86c099570ce4112933c93e70daca3c42fd827230f460f834d0bfa242452d8a0b147e2c3c506804318a6316c17e875510c21b02462c0d3238a4c9c1c146c1983e11041a68b93178e2d641b5868912be55a45b190ef248e1b4c81f913d091a0b3c1638a0111890bf609c8c3d183e0d342fe8a0b161e316c5c98bc716b23184220895f16c647ec877884d109640fa021c2850272307c0b4804313320bf2350cadf14110bf63608caa80871d9c1a68c5b18d21104a858c3d0bfa29c454f8a0915a2282c4f98a3f15222684a7b85f917c646340699197238a46841bf838317f2143c36386d50782080c3b882fd067e1cdc07d82930386010c08b42858272316c0b4836b050a1b7c83c873f0e8e314c6308edd2a2a45247448f372a26354c10d86a0a0f30a1409c8c1f185e30f462d90792a82319283cc6df086a0d342fe8995141628fc2fc8e2d20f21cc2142c13918b6307c61795a70272316ca12874718c2254439f8c530e961d2439e8c69183e30bc21a834d187a2e4c5e38b5910c256341428a4327ba1b4c36a94dca7bb121473e93dd111a5012ad3d20b18c956364308139183e05a41428a43187a2f1c5ac8b9329822f8c45d834d057e416c4728bf90a763ebe34185f91f5d53764e489cd134a285c066837f07060f0c10a5425827230bc09c8c690272307c21a8c3d0bfa0d345058b0f12be35d42d1883f173a283462d942518a61214a6e8755248d50965c98bc716b2216c4e58e7d1d5a229438594249bcf17d46f3557381aa18ca969c5ff25a548ae8da922a8813255420453dd86d64f721d7c869075d07d649181f482db00640b650c587a22e127c1c991218925ce4b98f82a73b1fd49ce53af88d24ebaa13c955284d527e4aa90faa803230cac6412b8b1204aa743c9251d0d4b1e4a592c6992b117c64a4e17932a527c79d9400962726645898e171a714b4e01292d282f7361c0bd4b1192362c42204c167081120c6b1788309eab49647aa53dd869a55ca1d7c953075d05b69ee816ca5c7089c97150c58cee431238fc7230e3d557e1ed955ea113124c844455386b6154aa18c6db2b4d48b600b922ca7c70ad49f1497392e650c29acc99d26b14f1603593c4a75f019c9d751898f963a4a778c35b231101de1b580769d231c9474846a38e1e3bc2196c6a3065910864a8842084731f3411c40ef92aa03ba3d9c06b0f65565e322961caac706fcab155358c2a54d2165c95305954e564a89394a6e326849b85315869a4c528ccc94d2331503e33c940e996b254465a558d8f2e0d1a095c761025555fe4a9958c926b249449a552f90f654baaa3c34d2a8d017e4a5805e9d0f1d7c74353898ea64e22a96c7cb12614ef62da93bca7231d649c853ab92964eaa64ac3591929444e4a79112a39f26648e74fe78ec63f9a7cdc9971f3550863ac942094f71b9453d54b3929a52ca6bec4971af93b764a68edca87b164ca964d8f929a363a7b1c9531ec53dce4a98f729bef0f6c6fb4c7d924a31f2a0bc35d28794e5e4919416a4df02449cb501d929e4072884c59324dd418e4cc906299fb13e4884405b85ce016a17eccfd178e2e4c5ac82030412083c1088bf91396272419f89a5267a14b45f187a30f3e198c07e82fca67b0fec99e556b8132026c25a551590d243626adc4871ab5540e43989749177218445d4f458152400209cc1690272264436f8f45121e490a994c401265142a64b78f9f21fd3c962d588848a9b263c4a690a910e625d456c82df05c624042a68f24a6730dfc8668a3ea5cf2534a5988731a8d480e11395da9ccb1824732500784424b9a6c9c52b267136162d8878c8273480c09c4bb99daa375c8d049df87fa277a09cc13917725842671c6852a0504e60b48139154b248c1f08ea2827304e43b381690d122ee45938aa517a62ce45d38c1918262dcca778c1117fa30741e2844b19c61d546bc8b1502f238bc8d990ef090e1b4c6c94d7981a619b46568a431af2343c1c24ce38cda307460d8f87162a2c5c5878cad15be342c6bc8ce3200d2a960b4892317722a945ff807d15730fac7514aa5aae205a409c8bb9154a2ae4a8a8c069573248c4a8875522ce2c9c1a6807d07d633244a28941123e1c9c1b18e8915fe361455c4b2792461a145935515a416302a5dcc13902d22ee2a81c4011291530624294c09773266c34085f9127e252439c8731121a2ee40eb8eb519c2))))) (q (q (q (ReplayFast.packedGroup 6 0x9de34087f9233e57bc025907904ee024404693030e4256c213bd19f203e25544ef827721f61c340094277a03e277c49189550d0209dc0848d8f2a6a1acc35486b12be317b439949df8e1e277aaf7c6812bbd57ae92392e6abbf248c6f7501f8dbe407aaeecf851105106e974841b00b616ac35e55d786b62554753842902be059c8ba960cab97244448695c9856637caae3c3bf2b8b2d3c21855c386820b54adec2df085156e61728230a84f3ad4a1355b7811a02444aa830d25f210c4214828d02be128aadad21b2a6956c64918955293e09dc0849534ab5b305c60c8c1d04ce308277ac32f1de9569e3aa82ad21ca20ea80fc9551322407c4bc558da9de1e342d5806caa832f745f0826717b54a3e7448dc90eaa58a494786bca1ef3ad41654a9586c210c415781f71b1e2a5487b4b7d96fa30a2a94c95506c2020c8af95cd02ce43ec362858726790a9e48e95a9054e0fb45a74277a6420d8498b875704ed549e0cf84aea9df1e44172878c9e4703bc0b2949f1ee6021a077c08d011e03ba4efc165011a25541b0849d1b1e10c48c7949f0856041475a94272c32021c4ef81f71e46214c034847e9be325544c886df1d0637c47e4846527d216bc66387370e6258bc34281dca4db541c9368c509c2b3854a9354dd81a60e0aa59c06900ce222aa43cb5117162efc4eb547596922e0c5db89d6910f16d44434973932625cc7e45469866a50961228290a6431d64990510da21a10baa0ec90111ee0c1c1a05405908a30228afc36722bd4ff6310837ea7bb33cc6e08d76868b402c1a24f5187d63d429abc6c526ae1afa9d1cc63181e30c4633948117f51f265678ef30f9230a49d18c5689fb157c27e9340a6930d8424d9348a74731645f9939190823d329b5c97d0b6e4fa24dbc9b718154d161f58fc4a67b126c24e922ca6530b8c119532785ca08ca97dc49b093a402c1dd52e785ce11fa6f5cdeb1be14b2e01e803f077546568ca8960a523161c35b86c2a51f057c872526d989a309c5f88c55189e1f44191888f1ec12b162fe8ac4a48f01a492341ff8f1e1e442d981ff248f019c44351cf8eaa0d6c1109532a37b019c1148ce0a32721d47ac517386b64ba497583970452039c0364ab192aa1d544348ab122db1e4c052878ea287121c8fd5115a31e0ae287bc92321230d841db508f8a5a507283dc7f30e3d407ea5993e89fdf20149944f31a2863b0a750cea122cd37c64aa89751be225da72ccc07180a4dac6074e3b900a51a2077c58901dd363e491836107724d141df4d25930e260c240888d1941020e3b080829a331ffc68c4ceb87da0966343825893bf162415a8086827345a409c89df18322ff467586fd2c1d33ae09c870d0ffe266c34085f912924b749814b0d8d022d7a4efc9df02721bf458695fe96fb56246134b0d933627be3ff8d2493bf04e437e907a8ea3089c3fe8791200e4ee428c96028e3f1d548b6469f953e349c6af8a711c76330a332c23510a50bf637e8eac84b3248c8c9404380861bf40078c3d18b6307c387870d1fda025417e82590e7e1d1c6298c6124da0ff64d0833710c222b447c4259812a0d342fe8c5b17262f1c37e8689205242c45058acd15ba2c5455f8259129a2c4c6298b0d18ca31b44498b0b197e2634296913d14e60ff41688c6087fb4bdc72c857084b31c3c3868fed0dfa31a493684410bfa40a454f834d141628fc56682eb17262f1c5ac89a1066e17e47b28901111a22b441f898d18c2258c40e848d0da61b5414c829d13a2273481f8a1d13de14bc65f87510f4e0e0c12c823a85fb003c0218c1f0dfa46f213ec3e928e9003e02186fd0e1e1c3417e800f18324e8c39f8747182e306c332960e801f1c3413e899f0d02003c03e828587fa20144a4427d8dfa09f436f89912bfe0a1402f8f2084fb1bf4adb86fd21221c3438795ff0d021d1c39e836b13361ffc4a4869f04fa21847568c2a84fb1a044cd87ff129217e46d189010f1e005416e827d04551a7e39f8c55184e2edc5c18b4929822df2332c8611b450bf6021870d0dfa0bf460c95b7133e199462e894d0dbe363c847869f161a4b2c173871e8ccb30dc2fe800f183211041a68a0b161e2eec5a68b8718b24b844c1896116c646cc4c385a3112a40fa17ec0430e1a1c3c37e82fd29de4e8c332800f2c1d1996609836b0cca253436f899112ea25e41738475031a2644798960e8ccb583c3408c1118420bac5d38b3916e6266c6d187ff107e25246478b15161e28341a78351130e2af41f683eb091221845e98be923de305c33687cd0cc90bf602186fd13be253436f899112ea25e417382fd1b1e423c586871f9a723c942d985af0e1a1a0439d9529099a25244a18805121e1c7c361853b003633aa17ec991129a1b7c4ba897908663fbc4c8901f107e17f4340901f069a282c55f8a3f0a9a40ac1a690790ff227cc76182fd17d541e6491893ea03f308c9fe8c3a9fdf26444a686df12f20dac4ba82e708ea0634798c681203d277e021870f0e1a1bf47988fef21ee267c4ef807c9fdf3cc4007c3ff0ffe1a042fc800f00964c0a798d0910bfa0d341b5917314162c3c17695c9107e57fc6d1c99b0ffe17e46d14d53860e24024f9cc271c5a2f6a2a6c9230a991b067618bf687ff0ffc343928e8a9b201497d42fd886a0d347168b6d179d0a164c787f30a9a) (ReplayFast.packedGroup 6 0x303c76b8bfaa48f1d4c1658f1d0f1a491cac6539398ce1f5462a432f88ae0cbc26e533d98c2314c4228c68a65714d42ac528f848e1efa943c35b2a32117416b842ea4e70d8ca6a42bd857a54da936c34d2835490e5a783bea2f345e4043522f87862f3a8e9d52124d946663aa939a9c571f5c7155115ac2a306287dd19914f503d630786e501ea25e48cc91d30c9d43de3fc8cfe99b30d7c66c5035916a49ca80fc24907d63c8e99f8f4e9d43304460e8be918363084a428bfc9c370b2c27f86a89be351145ba4713916a20f201fc041007e02246c787bf0eb622f2358c3f922fd04a64aa800f02521ac43ae875f0eb61c4c0b281bf1ba91c4e00786b10eb61d7c3ae891b12aa2484389849107ce24d4965816715f51c4e00787ed0e251c6e6638dae8e27003c49081290d621c6c389870d0ea61d6c3af875d12362554340893f128a26446f887b500824f4c0b38daf221a3d1c2c6856325ba3efa6f8c5610ab200ec23c8dae9bab0234043836915f5338e70d80148f930b5415c46b182521bf400789210d621f9c3d58ce306ce386c00a81bf1baa1f226b5c83f21411eae2ed85df0f751ac63d5812912aa003c4909587123a1ac46718d6b011a06fc2188f7303ee22f49174d6b9242005415784310fda388a671d587001e24843f68ea0978b25744b0884f2a412bee88a843095ef0c1c18187bc8e371c6c390893e8e2f0c2418687bc8e271c4c38b893e8f57003c49081290bbe176c5e24129801e248409487e71336490a094c00f02521d6c3a9875f0eba246457b899f1ad62bec3d58089010e22f43f693d295f7003c0458dc91c1a338a57bc00f02521d6c3a98df12a0e1d7c3ae891912aa248479187ab206a0224043801f15ee2ab457d88bd193a4f4c94387c70fde2bc474c91289e47003c094875f0eba24644aa808b02ce43ec6e486c50bb217543f689210f7e0e844a08727128904a600787ed02512a569d18c5482532a5400781291242093c1de4ce38bda338a54ac95502521adc98b48319e261dec1bb8a0c8253003c09481ff93361f9c0ff47a9855a219c41a4129801e04a4140c99f002107fe49092428253003c3f687a906ce04a44aa800f124207fc1408b8d011a059445e842f03ee1ef2140c36703de07c43de8deb085107fe00789210f5204a45888681128a00646f8895503fe0a04974845f071a4b7436e85f3171a20c478e8562850300641409329171a0234995428186ce090c9c988bd060e400c6f582812b6d07fe340801d003237c400781ff2bd61e3c3c6821f094614f475a818d0e651ea600787ed0252003c4908ea116221eac29a80408253003c3f6800f02522a543d484a7056a0d9c4aa8921152a388c0b2842f0362337c3dd87bd27c61a9c0f78e070d02334e29e8732952b3c8c54a47a9a03e04a600787ed1be2003c4908ea1025243dc66989551c46527c3d48d8f10da162400b88b51711334e00789211d4225540778cd3010d1eae4aa81670f5637227dfc0691f7d407e1b3895529aa003a535c2a9085d1eae3d58a6a9d43185430b8d8e9c471aa46e08ccf0f79102688684089bd70c4c45e4d8f807e01043e04ce38a6e4eb25c8c5d90baa3a1a3d4d49f1e46024c00b801500821ea2588c7c10f760c4445e4a95994222d400a47a9a8da1ea24efcc3b112230e23e4c9550f7a09340fb94b927a51aa63e092f90f7507fe3f08753124207fc110953a847f14d428c823e859717642ea87ba8273266c4008ce2825301ac36e82ca801f249c094800f0271130e078842e825345a4094441baa822f92094c6811d6e04a220cc74710390a9e3e88e98825357bc09486811b02248c1f089df16be0a9c240933d0bda3f8c38683e112460d6c4aa95910106161c48c86171c461adcb1482b508360e54217839703de1aa467981210e650a9e491868107c225145af8d8106b60edc1dc95d725d2117436e85f301423b2c1cc810302422e44386922d2b520a9c28a857d11025582094c1290902127424d84c30f922a54916870d1fc6127424d922d0902106254ac4c30f921a04aef804b0252126c24e892309021fe458683a11fc60d844aa87551dee020c8b391df152a2c4441f886d1d6a363c3868587251d363e89c9335002a4ccc894801f193a1f4495d4b118eaa1e3cb148b2b29d12a563aa934315ee161c15a82010f164952261c12909361274240919f20562644916870d1fc6106649195290b0e1adc6a18cde84ef5624614412984ee255434089232bbe04a404684c300961f24153834708323a840844419854e541c04680910d02577c1b0892312aa54d41df9317046a0c24281842909fa10cc3e3841924d90a9e046809106c2248c4aa82b3010610c40b382a722be02223e4c9550d02264436f897908ca4fa42f9911a89870d84491895520562c9c1f689910f8e0edc1dc914d046a0c2408195cd098610a404193170866541c936834708334e8c5888c2918b2301c95d8bf282531a04aef83611246255409487c913be48b438685ed293e04246c783bf02be1acc1298f7b08fe1ccc0fd8419262d1f264aa89911be237ac386870f21da56d400a8765262d04a634095df06c2248c4aa902b164e0fb44c883b70772277c129900b1ef6040c54a81fb0e1a17b4219931702be1aa4973873327820294094950724da156c1a3852b2746257c58a87c9162d)) (q (ReplayFast.packedGroup 6 0x19bc6ff920091c70f043348015002e004c01d934b07aa37f490044258cd2005400b8013008200ec3e38425266a238c7f687cf1a75238e21293350cd2005400b801311c6007c3e895df1555238e3348015002e004c02087c7007646ba212c7c70cd2005400b8013008200ec80587bf084a2bac490893f11c624843e380170026005401f44258026005400b80410cd21f1c01d969b0cd6157c00f8aff0faa14942124d3ba35e453a69bc017002a004c01d900b125e24ac1e087c71a764ccc69b83d1078e4cd455591390f960a3c11384249a7724ac3e383c1002e0054009803b20163cb499a8c770fa6453c69d8aaa9e5b0f0400b8015002600ec9a5900b20ae2aaca50801f1e5a50a282bc0170026415c89c89252abd5a6e00a80170026010401d85f90fd2158269bc92f07a20f1c4928d36ad331c046e256978cea1bbc637569580ce0ab49d54fb7932e3eda9c1c86d270510b6303874d14e1109e2168917084d0a265818b0105113dc63768f70ad270d649dc569181a218cab47c50d25a74b4c4c1466589021992b46c04b0ac55a2e981808f201a5a263988739031e0772b43c9231be95a161ac91b6a68b248c9a2489b8ada226c40d4eaf80b606543b085b109f23abc036568380b606543b087930f1e16c427c80a500da1bec16c894b10755a06308851f0c9e016c3c951c9a246472291ac84f246959fe33b91fe886f10e421b567d849e1ef26f8d3d5269502de5ba80b71be1238e4718560acf731046258845188959e62fb941c9ed317f47b4540d98621b2c6114e0b95ee382a9a3c5351fb1469e8c793470855444e4a786ef2225389e4aa8e2694d70d9c5355153a81a01b2428d1a70dca25348a9408590a20212b3bc97910e23ceab3ac6771dd559ce114806cace319342b189190c26238c92791deacdf149433d916f0ca2246406387912cdb080c1c2566b841e1f5c4279122acc7253cb315669929e2644b31c97712ea118c79d51a588964692a05c05b281559862908650a03f1d6c3f7901e9cbb397431a565d85961632a64c291051e0ce41184ccf8ea6373c63e8499199d509629a85190ab933de0368d6d1eb104063418100998b145400b85332cc5251e25d8d4e820304044a345ad988213f61338c4686170c2c03641d583aa3eaa1d8cc6518b6298c630410180920fec34184fd02060d64a1294c901ce04841d8880510061ff43e3810126c50ec623585ad198a108c111827f00da137428a83b128be14cc67b565b8a66156aa64c68329870fec0ed8faaa84b1a0c1fd80eb279a193457085b12be54d8ea61951a8b5b08641ae846b299113f6082868307f6012427e965d0b5a4d2c29981032cb516b61fd804926c513f634183fb0092037407381210b5a108c27e855f0a664d2c9b1c333284916b600e965a89fb108c28a942300da0ce4b3041018d060fec02487f126c6599c080934b0a6e59742b0855f01d6108c2e9851909fa373a080c7f107f601249b18683020206ec0e780871f5614d407385610abe16b4a1189a700d9599e12383330521599629b96638bce1572b30c291075a1372b2fc091011a0ccc1488dc109b959761fd80491f5615842af81d50b5a508ca45806cacb700f4a4cc21904820a3a853c535293122e648b89131e9e092499f43739b66391c10488b91abe1d0475d8e57214e0dcc2298a71139a18348954eef8ea63bbab2cc9750b5e1ceab2bc5d30bbe1ce29dbc7f90cf64edab2ac99112ee25d4b29c6f321fd59464909388a543112c19192a1095907e60fc89171222247448d83bd0f7a22d441391510029593e60f9315181959363aa90e50f2608a411093a50b5201b2b25c99524f539564a6959691cb3954472411993321b7c08c56498cd6308a78fc8671e3e23e2b23c2e105ce138ab22c2290f1d54e62f68f74a29f005ca9c4d37a696402c69b419b833605c48a75643909621344e6564197d60f545ea563f8bca232a938c85524e158f63358c38ac770d3c10a8384aae355c45fe560d896e5832b1cca350cc54d5e0b29356ac5f21dc47d562d8ea61f7c3dd5351859a24ba65ac587121a243c65a883d26a2006415b522b82a6078c20a48eba36a23ac915562982a61052b13c75f16e90b5e16b82b89b0f47ac6c388cd1196166c18d548586b25212b12c249291152160829484a59300e401a92c8ac3f1d7c12183bcab231a4c632959118a11a4e7eb869317f14e2e3a9938aac3b3384b0cc22500d910de21b89ca99731d0465c4d37a27234dc8945615806a27c2b08c4df09ca4fc4a1182e7031a11f2b07ced717d94a3e3f8928eac130c5c25a48ed91da0c0441a560389c604cc26f55f7a7ae24b2afac5ef11f557be7378e3917b557ae12395d780920a32ae7d011125d56de1f4804928d156d65d191e7173d56c60249302ab231f645fb53c380b64f0aac6cc551bba31729a8c08f0b0e4d42a04c7fd281156262f685d50e6604c42ad55878a861f02ab0c7e30ea653ba6c1c3fb1b054b6611092d8aa77319c605844118394f069e08c18aa6f564c87f93c2aa6b14d4283552998161f5460254e98fe20a2aa6ac3011fed52e63aa94eea93f3994538548587be0ee286ec67921b951b619d8223052551163ac821f0f1d4f8e6b6806d12fa0b8c3c753d386760a4c17288faa783301c2208c5ca75b1384ae784e4a227444c4bc53a398aa) (ReplayFast.packedGroup 6 0x535647b88f90be233f4a6a8836addf22ac456801eaddb4e548a84449888e0e04016838506a21124913524f932240aa45ec0191d0a493c2ee88bcadd706c40d783beadd3484c4ae4ab992421fc455c5039924240e2285c9a90a16272ab73c35b085d5b9648a89192dc720d42ec883aa383112c8e056e187c63632b6fc5b10c994a964a9849b254909ae19187d704d55b760478091093d594e96396531fd95b6e2d493989ea3248c7a84ff988563fe40c4806ca20719dca23864b2206038e07180869ca7116c7294e278db6389a6e4ce891b92021ab6cc99b23c61a141b08923130e260c6928481111a0edc1dc8103010e1d846f983091bde094aab2d56518b93dfe7bf91a6adaf3c4498956d592460d641f092f1011a06ec1298852ada71d4c703878f0b664b926a0c6151a8149464a982b524a15b46452848b13090bbe4d082eead9f3d4c9cc8836ad9b12eca2656cb8c26184404389192d931494a0456c78a6a145c2ac56c58cde2f82b60c7e32d81511e9d39446ad8706bc39956c1a31a19a4b5c9482ad7f1e3c3c682290a4e01b2b5ec0ed2d771bc432556b98c261844043822122695ade4488bdead6b2f843388c3aad67517441980930af6007a354c7530fc61aa2116c2e504591aa63d586a881171f9404551bb923a46ea46cc8d918814eee3ad85ab27324eeab58d25916915abe6338c47187639d695386cb1ce95ab61218200ad57125421456a9916622d400f56a7892a007ab52cfa7189109fe13f84e6ad4701b4b50c33911ad5a7e3de83bd11794ee630b8d8f8c2a021a46cc7d5188d022e3a993b881130fbc045882d0b6616ac2da8d8f011211ac46c8394ad3722446324e1b988226ec6234089811620b42d985b51b1e34a41f78089048608643af82011c362204414969b121e5a763f887bcad37191c3f8828f22a7152c3df4e1b8fd60cfc1454d8f81ca184c3274089811620b42d985ab01112b86492945f28a1236610c8089810e1d743089534810f021c044482d87de4024a1191528117246c488835d06be1fc46c785170fe224441af835d1236363c48e8ae101161fc44168d2911020cfc488835f06ba246c6c7891d07de508c29a95350f76386c46c969a81171fc4416891106be0d7448d8d8f122e24741f78d610a2e34a4b4e888505ca022ab4ec91d12362b82045c88506720a2c12385352a6a1eec16588bc8113022c044801ead37139c0d89610905b20b41ae8911123a03943ad8d8f0a2e14d4a9a93bb904e1eea570c5ab2a6920b63ad87f1105a4eec57056778b66193a416c90f123a184c308882d0432363a570c35915c158364a881590d85573643285f711ed557e9f8849509c555560ed86831b05528649282490fd619caa3bcc3d0d963122a2cc8b1115e007a9ffc5f90e6d49fe89e927f19114f764cc8d3909c14f1629b8ff48ce71d6c339534b98821f5c5f7533598aa1f5c5fd533385aa0d0a96ec9150c8e192c29092cb81da01b201dc683009200ea93bc01b28ed48d64398a92a45b382ca2c520181d619e447151cb87ba278479e901ca35f29b4587516b8dde25e217fc98305fe261a8a7c6cb0902068c2708697086628f458c92a89b2b0fec6ca51398ffa37a2894c94f2cc635b437a846512f10e463fc91170a4a4edc87b92dd0ac61cac8b7865112320e426a3c5b11a8d415e1f58bf4a017231c25a4fed929625e437a8f989fbb30948e58bee9ae335c493b4f818b66191a796c3e1072d130e1cb917509852d6e4c88b5a9dcb362c62345018a02157a6fec67b14f534de323864b0b661f0a5adc461129e25e45ad8d371a771b940944b5b88c2253c4bb89790b6a12dc1ad801916b63e640368ef101724f125adc06703262d6a69bc461129e25dc4bc85b5096e0d6c77282db1e7a01b4b06819303e22d6a64ed175072912de1ad8461129e25dc4bc8d011ada21fc0c484b70442154a597c47112ed2bfe7c08c3495eb1f64a8e4aad8da6212c4ae4aa9920a0d3c1a889ad20e22cbc4ec49ab89222bd249dc675235d24de44782a68e6b21a43aa916a802f005cb31403f9a861efa01dc5f91006158200fc0131fda00fc69b4017995259da009d1692666005400980170076007c9a5900b1246327473e8aa906c2155e72083be816b02d45234041869a4ffa01dc015002e004c020803b099f1a0469d44258dde017a01fc03f229e004c00a80170cd21094020803b1a750d1610791c8807f230c4d584250cd2005400b8013008200ec1a284cf0aae24ec2af8eeb0a4a00fc916455791860d142678425135619a400b8015002643dc75895cd0cd226ac21290fb11860d14267893f0e221bbc2ab95ab0c8e194448a81331f05133e4d584250cd2243c48593b7124224dc91690fb0dde238c7c1871102661cd21a2c8c3084a26ac3348b71222e0d1499991f124590d1600b8015002610944d59117155a230c9a5900b09420d14894892319e64b2c1da9139099e120491a9342868b005c00a8013007620141a249ab884a19a400a8017002600ec9a58aff0cda48046fe93dd135537f600a8013002e109457f866d07da480269dc7ff235d2bae07481d7027d2aae2f98fdc91c71bbc32544259fda238c212892c91c719a400a8017002600ec9a583c111c64ccc1e383d3227248040a180eb2aa9238e00a80170026238c5558669002e0054009803b2696))) (q (q (ReplayFast.packedGroup 6 0x161c725418992a243940af8d4106d221b46e48189010e016c0c98617081106266e489550d6e161c362818902ce01b46b3808686d30d9c1b4532b8a324caa55dc1db15755c9e00f88b31bc55b66248894f08b63f244bb818f8b6a138426f818f05c201b20fdc90d12360eec0fd92f0a6df039c6fb5229860a5102819c87d0a4e1bdc2db4fcd81d655ba63cc953262d275e2ff8c3a8207040c25fc68723ed0fe60a689d682071a1caef83f917ee3f345de892307da467c1b0810318f2302c5938c51041e30b41e18bbd18b21f34b6c8c4718a2083c61683c308962ef462c87cd12b22f0c5c78b551f72472441f8fd3097e4dbc2ff92a90d962c546f68a4321fa4ac41a89229070912fe4a9836107da248c5de90331fc212fab6ccc2d0896003cacd80a5107e472264fc6970d2a05cc2758c9e98f32ef41fc83ed12461a1c6fa8c79188e34fc38096d887f3307403e8c0b07f21a1c5de89231bea5c9c6238c7998f2003ab93cc1d006230b27e6d24f18cd040e00c810325e112fe1b089231f9a021c25f82b52dca20d445f8e4b229932a64a7972508c632a479e8974ae4b25e437c8f98ae470fb45b84fd588e63f52b90c07900f6229a051c921014537b66f6837cae3f05e42258fa4ae3b11a426e4e23837e388a695cd2b23415c6e30793cf0c8e192ca4e85210f854bf64cd92fcae334e5cb8b4f07a24a1df269dc91b1e0e34ea9abd4590f7d38f64aa9356880319fc2008e3cae2f2ae400757159846304c4ef8e7ca5bf1a0449092dea11b0fac71e4e5584921efa07ac0f5001e37f64c880109a771d743af80868e3701a47a4959288eb0644171839308e903d607a8dfd1caa423207ac94d132234ec09490fb12f219fc9f4871b01e9586eb0d90beae270f0c648844b2cd62c528d7d1af0d2d2df65be8c30ac270c4c00f5571981655c45f3961318095c4642b844d247548beb868bd5245e2f42b86d70d07920f145f5570d97fe0f3c5f356b38d960e1a8d1d1a3086156ce5e8807d17a556a60ab8430ab0b3bcc50453e58ada4f927c1c6771f06250a7efc3b9076e3f7c00c8252aadb1bcc69c412d825a0ed21c4c01f020a12641c454fb988617fc61b5461988217fc61a4f1997de17fc5f64e0f9c1e1bbc78c88e2a47b4334ac2498f931e248c91e542d811e0234460542797d20d345f35373984a121460a4dc7947e3c52062c0c5010d041ea2c8dc7003d00f6083803c9fd71c046214d479a8e25d2103c09f290230345fe82071806509c2848fea840f52047dd848709122dbc5d187d710823a645788adb19ba4bdc2b68c8914564dcc1068207053d509eacd8128950f170c14f8a31150e01fc383943ca6e71d044209460a37f46fc57952f3984e305ca5b956d08764bca932c1db1342139a8c9c7f523253fe644c8fa689a723ec26988f69fe72fd44228bf094c7147c3c949f18b6a016c7fc430997ce0f3480883c113e226644d08bfb17ee0c244928bf31126298c7d38bee94c72fdc5f9826717e21f3c8e195fa86132f9c80883c1079a27c44cc8bfb13422fdc03e8be926e62f3c1b081db068610cc932845727e21164797942d076e040c11a830902d63fcc5fa8f87162a2b3c73d86fd284e021c1278bf30f9e298a7f9cff306c2020cad44ff39d6a17a43868abb8d061cca184c43103ee0c241298afb1576007c3ad945d0a721eec2bd85e92d661f1c2f085b31fe61844afd526592aa254c5f78ee717e90d0e1b084dd0686019c16a84270852242c4aa8f2f285a040c0b5434386c20d0ca198301076e242c21449f1979e076c5f389f126e61394270831705be0d0c932943308664dcc5fb807d17d20d8422d8935076e2fec5f995cb0f9e224ca7d8bf4a6e712448a7c07d17d127c65e781db294642cc4f88679274e0cf427384e500b6126400f85f1083e1ce24f8cbcf03b642cc87989f117d943ce9b98f3a93e32f3c0ed90b313e213842738481067a3ad46c58bee93e32f3c0ed94a321e6007c2f890b300b627c424084b91a86543a4f8c43317f62f3c0ed8be7173e2dac27282df1d6a2fbc2ff89f10e02453c6c550f3979e42cc0ed8be7173e2dac0cc84992e1a13842728bfb08660b7c75a89f117dd42ce34195b293e31c04302866b0d964aa458a8b0f195a332c68590f321660bfc4f8537388da4dcab87c97f0972107ab86c1db09324f74379887912ea245c4858f2ea9470cdca5149b983b6265c1f8846b1372139c9d7833d1b623cecb83570b83b61a0c39d570997ee2fa473f8bf49cc31bbc7304eed8eb63bb26dcc94b1b71296620b8a590d355c1e2359705933225fab81c88d194d59564468e7ca3374b1c7f6805b2ca91cd639a919aae03147403656ff85ba0d0276fc7531dbd5bf61a088fa86bf0d741af8086ac9b039cb2656fb932a3ceca0e897f0bee43fab26c3df072d12de25b894b10d24b1c680800d032a5932070c0e1010d5be643f9644adef03c41cb56f5ace60e526abc99f1aad41363aa886120995bce27084e7060a0d0a8cdc94b0eaa21a46808975032a01b4171919a8e6b252c4378975198e16c439a5639803a14149d24a59947a29621b4c369010d56e62ed81bd003d53a6b1c8a32a8b709243f58f4f285206ec99f945b0ebe09243f587bf27aa007c19a946929d2151cadc88faa8e30fa4a385275a4ea12d28ccc67b23315bc667e85d91069) (ReplayFast.packedGroup 6 0x1d429a8cc5b18c21d1c6328893257610145ac8b93178e30341a6935118d251e44218441162a2c5c26c8a0d15be0a743008ccd23c63f8c2e1913ca6a32534b5252e59296254463494772ad13c466ff92bb25ca1f1c202894b18d2254461e88b921320fa41ee8fa117c6463460680d31e214b963e392bb18ca318444890992b7537fe3e38dff1226245433a939aa5c700f40aa80c49bff37fc630895118921c043e392bb18ca31b43498ead185e42661f188b89bff1f1c95d840518ca242c48b89151226202444890990dfa1c0433a8c49273647fc64186db18da1a4c29085171cfa597461794312a7a1af441685512bca37fc8a552bb98ca307c4a9895518c23b9c62452a581e6247a64fc025193d101e4488406a3a725648e9510381e6440a950c3c325414a464938122861f1f4418751c186be5442476c3c52381226e3a3889a90a3183c4284307860e23b26eac1611ba93b6676c836899a70d74669522986b25932649c6ef2c95184e1b092a486cb324c07240f38c220d92072c36301e5021e072808682b7056c043415582aa021a0b0c161010d036e06d808681bf037c04340dd81ba021a0b3c167010d02ee05d80868187030c04340bd817a021a1b2c613010d02e605c808681e70d9404340c18182021a053c0a7010d006e00d80f282d7006c0b54019803203ca8dac01902d5042600c8108a3332f5c5ec92a917c9459e5f786cb17d943b6a068c249e23312461e8c691e224aa281ac21b0ffa0a2a7afc1c30e653d2e63f892d0fa62fda6acc0e90de23562744c0e90de219e46ac4dafad323172640c0491901360e5d285989a1f0da477b4cd98b321fecb6591988b3333642cc479b980601f460a4783930657fcaa9459990d20054430859918ba312c3c18fa68b3321a400a872510d6218441f85991816300c60390eb17ce300498989850fa22c5c2408ef3054e23345ff831707ce267cb084599924600544348861107e1d548cf87f91b06343c2cc807d17ee2f846238e8901a60f2436593132dae2c543348cad14862d7c31b83e70a1230b43cd87909a1f53ec6218bf30d6e2f7498980d307922c54b6b8cad148619a431b850923ee1e44614879b840647022ccc7f9233e0054872816f10d2218441f875500fa3a246c783c107ce16643e88bef0f362f3c5f586cb162a034c2258cad14860e1468786368b33224c8cf8daf191e112c95d8b151ec23d7c5cf8b3116d62fbc5e78cad0d96034c31b8fc3130a1664244831a9d1317ec2ff8c79182936be8cf8d8f07ce2f5461280d30cda5b5a6c7c9231619360e8cf89230e4a21ac430883f187630dcabd8bed1126254c3e892bb18460f9c95f8b4f1b19359e0818be09a8330942ff8c2299b3467c3fc867b0a4a012c8ef919899a708841004cb59e963f84043479b97f62fb49898bee8e4b248c1f08b0c8d6f20e461b440989ce48a4270418992a224948b39161010d057681a9726802b470c00a40439d6a2544b76401582ba005404a886910c2062443690e510d620fc3aa84090086319c61d8c6518b23074a7a866b0d6e545c60592e1078e0f341a68b15185a2f846658a0d03b224ac3cd86630d0603e46c146b787821adcb498bf68d6f0f441ea8c2d2d0a2f82021c15d002a02544368eb503124394435804308120f040ae801510d221840c490e510da21ac41f86b7183230dc62e85fd0cd6531c3ed8bf325c631cc9a892e1079a076458a8bdd195a332c3418d831f5603e406386630c6a14ac2848ca48d6f3ad434487cf107e1c9435b95248e4b224c3e78b171de631dc46589830cd246342f186fd1da51ade3e7960b107e25744498e7d236a4b8435b86d3184630041ac8c77236e463235bc7cf02de1c9435b882ba3e62eba392d1f316811ade8f9912a8d4731fc61b4043983e316c0218893181a39f4617942313061bf4744835907b60932204c15d10c210246328617863e30ea204c01502ba102462d8615863e30da204c15d0312102463f8c1e8813057400a8189112639f4872809510da3ad44358c7f185e260c37e8e89008630341ac83db2846093680380e1072d08fe3ed91f283f3086caea401583f208fc2c388270812005412689252711102611f882703f221b475a90e50eaa07343879395121e4e240f787e31c0e1eec158c53d0a7e1cca11fc1f910da3ad40c489510eaa08fc158883d215e1024047870d196a4fba204c0152bd24e22158c1f911661a8c00a423f85621c4a0fcc1f9047e021a0fcc9510eaa24948b3415d90da3ad40c4895121ca21a43aa81f90032185c0ae86bf2206003c4908cd9123e004405d899f0e4a11dc0cb41f990da3ad44a8875503f2021c30a8e890b1243b4881800f12421f8438b871283f321ac0fc840906ba08841f092e483f321b475a818912a2439443587550f860564b3f800f12421f840fc891f0d7220ac459941f077910264368eb521ca1d54204890f0c1e003c3f08d410d7a161c4138caf208a1adc34081ef002a381c0e68cd29a832544387870d0d5e20ae00993f70e2510264368eb512a243943619531272a209c00f86b7001e503c204967e8d6f0934b28440990da3ad48b780f283130624872886b06c21bf40af8951130e349424084092b160654948440982be25441b092a5003e3e7424e8195086220acb068daf1b1d0626872815f03123dcc92881950d7a)) (q (ReplayFast.packedGroup 6 0x2dd4b0188fd0bea508aaf4c4970932007aa3dc35928f553de4f782592a0e0ffcaf485df29ed57a6a8385ef18c620fcaa988f7012a31747fc967a84b327bc1e095072bd22fec12c8c30abd327bc1e095071fe657a412c8c26abd33fcc4f783c12a0e2114615825987a2096499e49ef93de3fccaf283cf2c6a27bcaf28ff307aa4cf44fd9506a80b501460249ef97f62f941ea933d0792303ca8383cf186226744f755e597be21145ed55d59342508c27084df03b256ee19e806caaa71fa4925553daa7a06d48da553d817e06d40b5503d921a40f2a88c33b26e950c643b8ee88efb272404282110ef910964ca8424a6a74cfc1db41cb833e072a9a7c7e501292ec63838bb0a09f076c4d08d949b7f17e44d083e3067e3d9c6f28901111a3904b084bad88964aa2472c33d2c8e2402200c6fd0e710e7e1cf88e5184210048278dbf269e257458a8a43175a2ef45e987ed182624843408011133e37bcb438c1117fa4d4c476504fa09e23964c888e4a09f30848cf8bd3175a1fb41cf8c13080224843408b0d2d0e47dc1e08bfd1f42581460880d3162a46546568a43120e18dc82788ec91cb00445d64189802a0624472878ea76f2644b2952738d0a3baa6dfc6811b7e2eb259cc6771b7d0e7e5d6839f0fc250c45e98b3917fa4edc60883c508022484b3a8c211c5e3e8458a8a430a4a59bcab093a690a35b2c9cd439fa72e50c459c8bad073e30543079273163654f407a81890cf616244285273873e305459c935328622f4c5fe93b718220f14524951118423e841c280c72cfd06263ad8188873f2ce49a9943100962fa45fe8c1717a64edc60883c5175a49cc11a839f144e09ac758899b18390e7e5d6824f01e62ce45f48bfd182e24845648b1b2a7a263c60e91fd18361d6c4a5891f073e2dc2939cb3917fa2eb49398ac9163654f44c78c1d23fa306c3ad9552ab1726447c15553975a24843f687bd2aa322347d3553da76e304459c8bfd080238bc610527396722ff4a188bd3276e30441e28401175a24845249511184249cc7d08c1d070a0df488e87e70ce6031c4838c1b108a258c58a88310cf63ac42849670aa232eb449087ed2ce9357633b8d5ca8635c8c5d65273ae263082881c3e106b224841279102a2330d644909273123e1d740435103876e33cc681c1bb0211100688c8c1308022ce6a038bac88032eb488c8c130cee42345f48b3917fa10045d69119182619dc8468a971b7e307449089911f06340c4a5961a967344646098a9718422eb433b8dbf17fa304460e8b39174e2dccb898c17242e3d0488191c31829440e3a986c712421b443678fa7111a22546578c89049e272c15f9102880344646098a9718222eb433b8dbf183a1004593924f17d21f846109713182d502e7f280869d6319ec75853b7a05e2eb2963c1ef04553b267648ac8a03f0d9480f5119975a44644fec7ed1549046e31a89fd023534fe3428d3ea2332eb43f68bad22320a046085119975a24843408eeb18421b4c5fe8b39174e2dcc5938bd3078a00446f7899b183a446458a817923664e846ccc7091b3144665fe8cad1486471447685090406381c9a94ea18d0241e25d6cbad1d42003c60a969918313a8682c8c1c99b346846eb8e2e975b2eb488c8bad1d4233643aa87f91bd143de07c86669d4330645d689230cee33c460e90f7112626449cb8be90fa20e447504cf18fe633c287bcbad217f4edc87b50bdad2645148038f178eae021a75bd72528164b1a5d6cbad0cf63adc60c955b184242f460a8bad13223c5a85ecc192d3230725d6d1692a2250c40078c19182a304c5e985ff0d0242f44c7899b184236f4365960517fa2c540698baca17b1a04608892317a6305c60e955b112630846f789911b022fa49179353217e2ff4798894b1fda034c41f843312ea0e1436390bcaa2350c45e9866d1825531e5488632a86330640079431182a1c041f689231a321e0aa18c3ff2ab6488461047fb8ff61e3a313c2090c4e3b42a0fc1db07ca1392a07c249124a0d941df45cb8b960bcc4ea53f786be0e6a9cac33f0bf2200c7b3890110c621cc43d8db11c060bbc0ec93518bbe4b96855961309c54aee1128f3a8c7f18fc11080f29e8312247a05217912e121c4c24ccf8fca333c82e490386a203341c046279206241c313450ba1be1ddc3ba82090a15478628b8646a1331d743af84229e2306940d4954e9d6b4b8490b92ce9bff245448985192a69174e3e392bb18ca244c2e98c6d0d26373c84c888d2b75174e3e38c651bfe2fe43e88c5b1e22174c632894b18c2224495d95bb12265be467b847300d2245c1ed838b1bee401c9fc80e1081214644b28eee8ba71f1c6ff8c6517f21f4462d8f112576242c48b89130ba6254462487011d5a30bc1ed90071f4e22343dd93610a6e14d46f1945f22f11aa61148523236d174e3e38dff18ca2fe43e88c5b1e224aec202890b12ae491c95d8c6518c2224473e8c2f1216174c7208d4e8ba7245c1ed96d30452242c75a95e50ba614dc00f945f1269174eaf2890b12261eec58886a90ba61af455d8b4e9e23554495d4dff9bfe30f495d840516b22e4c6328bc71216245c4898f1118b6224c9a88951189217fcadf9395181a4b941a68b151632260c4c28a0d0e0a12043a4874b07c644f41dc89a901f247829cac3ef0ea14d46489935107ba) (q (ReplayFast.packedGroup 6 0xd7a37ccf3d08e21be2531c7591e2d1be637c8f3d1ada08a478c839b1236298c1af4f199e7a08a437c8d6d0c8a1e4ca108f169d0325542184c998ebe247a0cec44b033a3c647c3419d9186112c2508c39188a2fd45df8b8b22ce4aa41e192a106461f4458b8b1b1de626fc740819d28020a9c46992171f86215464c4f19962e2b7c58788430e8e0c3c6668b31173e2dac5f78f190ada15bc90b8a0b17620d441a78c8aa2cf459c3658c47061e3112a53c2672e262fcaa36c6d113990c3e421830ea01f0c4c8075405909e3b3a9e6cc2d17ee010462c537f83a6007a9aec1332cb11cd63658d74896f12dc39a42edaa2e0e7caa694b5109e4d748b482eca6bb0e7ca8b94b500fa2f9c3eb8ba316de2c3c58d8a53137e47a48b493411f4255c424283231e82225425684b113aa3224b86819b1cfe283c515841108260724029935ca68301f45ff4fd38eb60d8463c8953012603cc92a82b51722392c00f94b1161119961ac813d159a391433291fa99d7266c33b8948826f25647e98eab267a04dc67595e493f70e7c4aa949c826f2564755933d1fa6266c4fd89591d564cf409b810b1fa620fc3ff85f90d0224044a48287850e5a2a97dc6050e0603f43304eaba5f653dc33589fb2c6a4beca7b8eab2bca04dc7e9892b125e1f1c9eb83c1078e501499dc049293217e43418faf0ac613dc06e94d902854bee4fd9635026e3f4c9a087c727ae4cec49783c107a60f1caf294050cfa4bea99dd3410cd204dc9eb87c7267619bcaf2533b9fa617e402485630a2e14841f4937f01d2037c036824106764cea9bfcfd31f5e01242fc81371f56075c03693d32b6e4dd62ee88c0a68327ecb1a8fd312b224b449583c104960f4c1e3866910065794a0292fb809203aca368143274e4f34af952f38912549a935c3df243142ee3658701158927ee4ac90bb13f64cf2908c0df028542ee41f8fd3026e26842fc926b12b23fcc125892c9fe7268419f8f029f230f6caea4f038bf24dd272ac6d11f211ede4d081db0dfa366c6ca44cf8bf223da16ac5db0baa1aea15ec6cb158906ce3f58e54826f24947e9883f12b21fa4afa8f03026e023c04888af278a14dc2f78e871fb223ec0d9933d13de256418b80a71236244c1258ff3057a127c908903d280a3fec1ef95e4857b0d0416f82d52b8610bc24081671b1659ea0d9cfd3026e14dcafa82bc826f57d47e981370a6a06cc15ec4cf1b46012a0d9c959267a06ccaf289591fa61fa4afa824b0bf21a0cb6395fe83672564b26933c826f06cc09b95e51fa62564afa824b03fe592a09bcfd30fd23a1407295f5026e03741ef8b74826f3f4c78181370fd23a1407289592bea092c7f98925107e1edc1dc83bf07ca0fb41288477267a007c2fc868303a215642b08135063e426ca7b80f30a4203140dc81550e6601b436382bd062e4bca3dbd5e9217504de0728925026e4bec1dc41378fd23a1407289250f6e0efc128801f02c2375448a80c5026e04d406f93408f6f0e8424e93568367039478189592bea092c7f98fd30fd2249441f81b30bf2368c99e87b707be0f94a0290bb16120efc05382510f72007c47d831706820b5416f921102c2109a908ced72c6a112c6278b8316922edc60b94b725e6212c0bc834d2536290ca0d8a651f1e10b488250bb92b23f4c6d1933d0d0617e4afa87e9107e484424e90baa42351649bf801ea1771204a02895904963fcc0e881bf0e661b1cb02892d130a2c3c3ec8a53189e305c40792ce8f6f25647e980e51b464cf434185f91e0657d41258ff30fd2249441f83b9077657a43dc87b71b8223ec71181d1093a0c5c39986c721364bca6d1c99b217506ceafa804b2bca3f4c41f89590bf2591cb28933d1b461a044cd8b39003e48440d994a70a5159464ac964dabea092c7fd56479fa657d402595e512b2092cb23964b9ff64cf2b23c5f90d02266c59c964a9e072564afa824b1fa61fa441f8f030a6e14d4b2395e500963fec99e8da30d0217e44cd8b392b72592e9088e0d0e61591e492810519c65362781c9592bea092c7818105009625647e987e9099e24ec99e95ff863e53da781cfd30fd23a14afa8925107e51647fa87bf1fb20944a6c801f0096554c2f7855d11f626841a0806b12763c0aafac959107e3f4c2a383eb267a0fa4af283c11ff5151e12493d506ca1fa47a794290376007ca2c830528d24a3c2a388faa8bf23e47d988c093f727ec7e9526b8f8e49ac9eb5343901a1a52925c33d274d27be4d094592496516400f833711f10966426884528e9092ea8383c113de09649a1835904962494797945928be353c49a83b7003e093ca6c875d2789517ea83824b13de09649a18359124a3cbca2c883f28be57d4aa94349a84612e41a455f584b24d0c125892528be541c4f783591e5e516441f84c70fd257d2125c24b2bfe4cf4b0dd3d71255092e1e089ef04b2092c9a195ff267a0d64334866b29ee4864075961388ce508c290960ba74e1942b01c6c721652f063858bc0abff09644f783ff2a0d4d0e12589ef04b2541c7f99343280953de61c88451869092e12c89ef2a0e2fec1258c0f26870f2c1ff933c84970964a8389a12a0e0f044f7825907fe4cf441f94f7049604149a181db2945092eaf492d728f624941da824b011a094c0f78fcd2a49092eaf483b506b24be49a1824b0606) (ReplayFast.packedGroup 6 0x14640ad80a70182184cb938199093a10c421588290866063482281c10a561bf47b4922f23362c7c6078bd1180619b436584da963f3da44c182ff163d466e61d8c23187e2fb45eb832312be2c5458d8ccb137e197c333810d09692c7e58f895f162a332c6bc8b9b17c2199c44a9614963f2f943368b1f238943063aa90c10f1d44b67d38c4aa22717cc2918562a1f7588c41950e98eaa545443490c196561e34b78883aa0d71fe49124def8eaa252ca8a886921b61e3467e85230a3202447fb8deea0af254c1b4891ea05f0d0403596ce9a1b03ac686500b907e258a6a0c92312a631e41b08fe101e60ad46f796e51a8112de4c884b6a007074caaf4fc5836e46d2750c94b233537be41a883b0bb2162a6b8c6810dde58844bf891511c6191c0c8854f223604cc39d4d419f7e35a24ebd0591d421fe43f6839f13ae0f0481586811a8237ba4ebcc4718a2302c4eb93cc9a83482c6a08c2717d62ffc39f820f069a35c245fd003117d3c1687d800e9ad310a424e849b003d32ce03e839e995f1a04806868100224c0a5a9c091011a1c425a8d5f9073d2a960bc898287ef0fdc7e249fb81fa03ec64548f192420c6c9c444dba2fa136c54f431b8cf6520c29280f303de381a151c91b0ebe1d74043962682f30a8c08a911318cd04560bc89df0546359c18d90e901a625641a38921111a0454a8b953b211a589433495072e325aba08ac11507ce05e44ef82a31ace0c6c87480d3068e24840948d8d223203e44788669254e2d4c54848f1868e24847828944822b05e44ef82a31ace0c6c87480d318be22845e18b55171e0d1c86094c108960f1460e812906c244642ff86cb2552465458a8351195a290c31988ed0cd204548468bf68d3f1b2c34f802e918f22349a3431b9e0a2a920bcc34702f240bc860417982f20c6c874417985460d1c490844b111a05e43a98caf049e03cca4742a3868e248478288c7128a0fb415148c78d0e0a8e7828aa50546277c44896b72226318c44a8897068e248487480d313f61b2c6228129073e23c446390c116a2541cb8c931507922fd25a8c99f1ad24ad2463c34d01a60f1471693151b6a299446349fb8546277cb5b90e901a622448898c63068e2484782888d13f609541e48b5121824b042259713162a46548618cad120e1d4c6578637049e41aa5a8cf050f0927ee15189df2d6e22448898c63068e2fd44fd9233218127ee069844b078a38bc8ca8b15120e42346568cb2854722441a389211e0a19dc4a29057112a225c4488b8b177e444c63196b71e0a0d1c4908d5d218219dc4a283c1063643a415192c1163626fc80589cf140a112c58a8a431af62c3c53683232e264a84825912d2186567c4c081510ea60d848b391190c0a1a5a18dcf05068e248433b8df485473c141a389210cee25141f082a285a71d743af808685471b1c78283471242224433b89450782357486096b72226318c5df8b511716225444b90e908964bdc58a8b1b148626fc6bd88c713f64464367900b0da2521c18d807f19124dec518848520ae4efc105800905460b4a805c489038a51ba4fdd59b2cfe031c8a5931513f5231e463885510ae402c89681c5290d4bde448911318c6112c1a38c8f29c620fc820526d8a563e32889cdfd068d047608e802e9f0719dc4c889430dde253c889916b1f0619449ae93e8a233311c4488c449cbb36cc6938e5d0ef106ae07e81aa9b6f19dc6db47818f021932782c7ed068d372633b95a1128907d688c81f48ccb0f843e686648107254449183610106183c4a8892318f245846e481670c261b0c90f801f2ac63c128fbc94b1322005a6f7cc2918b2248c6f78bf30646493c77589911b021fe4603922f189a083c8fb894b1fda005c219839f2bce49b28fbcc59068e520462b50438fc2410a8c8c78d08d24392870c8a91069421e2868778a08f224497b5017923a191a772d5e9003e269c12293a89a471fc470f49d38fa624c2130c46b08120e5212bc487210d04561058bc316aa2e3c08a86cf0da227240e3cbb113aa4a24823411597862d545c7820f18a2082c10183c309421014404895906d638bc58a8b0f16322c6c4fb8acf14da26fc5d88d2302de071c896946f13a6095c130826309020524a6d8115125a46443a980f918ca0efc58487e104a21e3c9738f93084d348e9f2869b0d2a0544382901682f3317c33b91f706d631443a08d2318ce3b9462381792e32545a691c67723ee30b449181032cea1bbc4c887c71f06250c48a894f07d6191c1cf8bf70a122db41078d229dcb1a2462f8c510e82359c33b91f7185a0f1409b8e57162a2c3c7898a431af62ec498b8509282a19340639315070a0e7c10787711dca2fdc1f5908d21c23162a0aca6d0e8217ec8669414a62f248c3bd8775041e4c5aa0acbc316aa2e3c2fd90fd0e02362c7d382ff113e3224811856f13513b964ac836b0206452c1b091a709023b9298bcbf70f8e50520bccc2d089604a40bc8a43262e4e5c5fb53178252183c4aa8d67078a0dac081959b0db659fc063914b070a527498b820f0eaa31420bcc12912aa30b46b383c506d62f0c5aa8b8f020625640bc848106c259fc78bd14b234d343678b82291a1a19341cb851f06bd3c5e1cc8f1707393d1606c80051e89459e4aa81291242183c48f4f2d8e2e4da447d4f1986b23cb278bc91b2d02))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc52a8485259e0a5434685690ece04dc36b8db516da195c0ba85a3227e04ac40086890ff62cc489548019abe38bc647883f14aa121496782950d1a15a43b381370e6a195c25088010ff7248c3fd48018ece36d41a6836b080a3f748b691148ff71a34400899b19fd1cd649087e70eb622a484588372d9e16944cd88f68daf12846da8d5f08820d3430d8e2d25521b5c00789510eb6438236bcdb51abe11044ac8fdd027246622b4c68d1186357c7178a55090a195c0ba8c8f0b4620fc1a6913f025636d44ac85691a1233bc4e8820315ca2174404813721421b5c30d800f23f61ada36bcd5f191e1a34461834d14aa121489f8e2f0b4604ac32b81751b6a15a468489d115ca2174967881300b22adc33fcd5f1c5e2954242865702ea323c2d1834d14e21a3c36b45698d1a12841b583c107861cd42b48bed245e2fc433f89231e1d15a66af8e2f191e1a341e288c314aa121432b81750b464b3c1a6913f025611047f7925316ce2cb457289c910ba0a742b488131cca283239ac4a11b6a11041a68735027227cc4cd8f508e6b0f0c250836b245e2fc4491868519e11a366af8e2f14aa121432b8175191e168c967834d227e04ac6da84410ff6009405489d1139a272450c8a3113ce27fc5178b2519221a3478a83c501b21cd4312815300f2435c538468d83c61a3410a4b25987638b46b3468d9c5e05d41b5840504aa545ca5f82c100f2225c0a9868d131128be6af8c8f1c5e168c52a84850cae05d41a6913f025611046da92cf0ff600944e689e713a228644e480a90c3603641e28cef03c601dc10a81e5109e2e3ca4f47fb86fe0e0c1e183c5004e078c6b389d119224112095cdb51abe11041a68a2f175e04ac5e38b251756323c2428b61107e2f0c64894bf176e2efc6608755018e0dfc1c183c304061fec5cf4b61964a2eac5178baf02562f1c6da8d5f08820d346478485107e2d845cf88011982031c1bf83c119d533066c5967f17652d86242807300e201bc028804d009e2db41e18bb719de080c82690a1290e47ec83a4b25945e2ebc0958a97178d04ae6da8441069a4214063837f079a2e6c1e38bab00a201340388073009e01bc66094750706082410183c10d4a2e7c4938a2f175e2d845928a551abe4b844b08e57107e3aac427876d0d8e2f0c538833f02562ecc347860d145a4002095c12b244a037c120828aa2db1cfc89ac68f14e142166da8051009a01c4039804f00de3304a3a86a5173e28bc5d7908507820f1c1e68bab1736076c33c8faaa10b357c8428bb31b6a0144026807100e6013c0378cc128ea0d3467791830eda4b82883c7eb25fd42165178baf1abe110430789610d8e2892805c0c70706080c8b6879512261d54acb4cc1945e2ebc66091c3176533063028d5f25c20d34538873d145e2ebc41f900b145e2ebc2928cc0a0170f2c89c8b9e945f357c76a861b1b6a1b2c5d98a2f178e003c80580d3177a2e6a805c61b001e01cc038806f00a201340278441069a0dfc1c183c1210a2e6c342917728ea083c80550858792402eb8c8b9e945f17f45178b9f069a11043658d5f25c220fc4938bb30d8e36d46938a71201603341c182030eda2edc9a787950cd64212805c34d14e2357c9708bb300e201bc0268a552016280c516815321ae551a805c34d14e22e7c41f8b61164a013c6da8a1703ca390c5d5900b135a1d3c3a58ed1177e2eec5db812b01ca333a805c4e90e861d240728bb7199e2eea0f2c76d03c928be6af86cb25c2249c038806f009a29546da8441069a0f2c091837f259e195c066862502a629c45028a2f21ad392629286750c9a194448c86c720161e4a6bdc3c908820d346778203232e35ec5c08e49220e2dec5c189310f8e1f4c89a8b869c232664708537b866e26840ed926509ca016ca32535d8a2e2f24326534787d22d3a9a0c3df01e14c5e049801ea5ef0da421752c18fbe0252912c7eb012910fe21f9000a40f0d64a78519b81da35b275bc94b1d6d43063a283531415411650c82149c574ee40ca81912c1a16240624d57924a24d4b0083b896a3037c32649fd929a1b944be483985c6064403645678e86053c81890df0ace322234fc9fd22d206740078e2b0d3e260ca8d88912126224ca7d883917e6310c5a68bbb170e31344278b511aad1a7e5be8ead073e0d6c4c1817912a6546c0078c470bfe3164628873f18ce359c336892307c2339c34f86192ab938ae0078e2b240d321e42c8c872a9138ae0ce800f1a0e3fac3808d7984ce312a27ecd071fd61c0427e8c4a9aaf099c427883912b92d46b748b0f14da2c7e34b884f12ba2c546568983130e0bfc44a81a3191229cc58f85930a1a15ca58fce2b0c6e02a486f46a78502003a0e6c9211aad06760c487f90f0906268cf8725245e41ac3fc818902f2073409486a7033a302c6018ee718111a9e6258c671dce318a0cec19d1f4e311a0cec19d184a3b9c615419d833a1a9c61c8ee718651a9e22586a7162a2c7c7d38bd8963f32b46bc91a10ea620e2353c44b297e4aa462241cd82f22d420c4c9230e4a467c83587f90eaa2c7c007812912a200540c4847722da3bbc8eb93b91656087c86d85231ea601b435c86a7116a065c0e69726963f1c9458f839f268201f40188c02963f41ac3aa8923233e1c943fc8c7906c2254c30c90c120d220fc6c190e50a12) (ReplayFast.packedGroup 6 0xe0c01286a70ece05f40219249107e27cc78a83c1090a0f0c8fd8bf90a8e316a35bc10b1abe11044b092e10b4636d41a68383004a05f40958043139629340f286a70ece49240558f1507b20b1e6af92e10ad229541a68a710246204c96740439b6a0d3422083831abe25840be92e11e2a15a452a82c7227e10540d180a90d6e1b2ca6e81531406293c02184851659010e6da834d08820e0c6af896102fa295497082c7082a02a489f81a30d6e1b2c0a98a0129ba186c42682bf0d4e27cc78a83c1025625641b583cb1c860c243fb89e317be46645ea88bb19920ff4021801e93c71204202904f2b3e2ddca50913d21de579a35bcdb5069a11041c18a551abe4b8416384150152052489f81a30902213405586a712c205f441f89f3018e3c541e0836b164a0f2c72183cd14e20c2406c873d13c627fc0a986890d6e2f5c8278c2296c32684a0f46b78fee101435b878f0f1a086c28f80e5018a536401e8bdf17aa5bbc4d094d4964b15a45928c3c965b048c1ec4b2593e6357c970883f0d4e15a442691b118c123a601e801e81571a9c6da834d08820e0c6af896102fa4b8441f89f31e2a15a40958a550c4a02ac474884d058e44fc20a81a30d1e054c50189e701b20f341e48c61187a31245fc8755244a37a2474c0ab0c4a17ec0be86c70b46031c01289b313d203641e690a318791a9e6da834d08820e0c6af896102fa4b842d189f3004a3c542b4812b14aa04dc3538625015623a406c83cd07922e4c6298bf921a6528462d8a2f082240fc4518fa7225528be347912a91d3357c220896125c2168c0958a55069a278c4f489ff13660b1c89f8415091a1a3c0a946a79b6a0d3422083831abe25840be92e10b46009478a8569025629c435383cd01922e4c629924d11d11a9e1a68a711abe4b8409b88091b6a11041c1896102fa168c4f980251e2a07942b4812b14aa0dac3538c53170649241e582c7227e0c24a508415189a02a43a58749135e26c450289e914622c9450cd2a901b11a9e6af844112c205f497085a3004a04ac52a834d21a63b444d989d1140a27a45188f4520021b2c35349f383ca11046da8f150ad231941e68be11c8630b41a68383080a0daca8b80c70782076ca4846b79232243c48e80f304361adca6641e58ad204ac52a8db51abe11044ac834d06d6101446192e112c23e1c8d9883f0b46213c4f9861b16c21b440f28f15070600944d989d113d228c47a283cd079251e46298b2d17f107965b08a551abe11044618f872366258497085a302561b4401389d1146228bc3478a19069a29c403b81e496c327cc30d8d5f0882258497085a3236604ac6da8c8b16c2009c66083cb1f1e44aa660cc8b16c2357c970884f088225848d98f8714aa3302645c40506d625646af856911864b8441f884f13e651e46299513165b1d5489c49f39abe04ac2b48ceb16b2230c61e88eb145227fc5b189f3088225849708a551b6a0d3403b8c8b165a0e0a675c9f31abe230c970884f236611047c3896114aa2d8403b8cc1991605d4aa38a2f03c64a8c5164c8b804e357c970884f088225842d191b31f0e04ac52a834d1366274439a8a05143228c45388215145e02cc0f193308d4f357c5b1844112c24b8452a834d0c4a0334538815303461a9a5b0cd5f0882258497085a323663e1c0958a551b6a0d3478a8383079a00940be89b313a228144f48a311e8a2cb631280cd14e21a9c592c48b091a435cb1446a7a59e195c35390d693e7357c22085691186258497085a323663e1c0958a551b6a0d3434492a90da251dc5a08b7b136627444e689e9146201dc3c08f1507060f347a247819abe11044b086d125c2168c0958a55069a1e044f94ab785824b3a517c441069a1044aa382f7058127ce39a8a708e8704ac6af844125c2258436887432c8520066af92e10c3621342208e5712c21b1c2d1812b1b6a0d346848cef06fe3e3c89580c72c8641cc3258a170cd219e43a1800316ce35ec10a47438b4604ac52a8441069a1d0c3c08a708e871d3c42687428ff7137ca5796108fe72e4c5ac8c8a8f572bf462d43f98ad22d645c9812b14aa4b3c32b829b02960fe23a1ca5520e6204c3a147818d1e18340f195468e8740c420a4735859e515c0f246d78f56388a35bc29503ee3be4207468d92321e022b4c6d70d6e1a3433b85691abe30b4970884f184e4d1403e46b78d1a19dc2b48db508820d344cd86d70e6a309c3f98949078233bc1bf8203018e1ada39ac68d0ad21b5c4cd86771b6a4bf45f5920d17011b5e54b868c8d6f19dc3f98cf1121a243cb5d8ce08d4f01e40a9468d8d6e1a9c34646b78d1a003c2b48db51abe11041a68c230d6e542461687e713361a044a483c106fe034c5de8bd48d6f003c49087971b6a357c2208c2720fa1d4c970883f0f1e080c78a83c116191a362b48d5f12b21a348768ed48d1b0a042b48db508820d3434686b718663104612899f097e2f648cb8f5117dd1ade346856906d6101435b8c23186a3454919957a8d6f357c22092a88d1b357c22089590d1a2d3461b8b8718861adca7d8963108a216442d812b14aa36d4220834d20523b443a1876d2062400487c93768d1b0d3439f8f6914e115a652a8d5f069a323c2428e2f107e4b3c32b82950d1a15a43b381370dae1cd43fd8c37001e1cfc89a8c328ff70d346af8e2f191e)) (q (ReplayFast.packedGroup 6 0x43a45958fb1106a20ec45488b50b4e01dc00f8ba70dbe1c3c76c83af297916962c2882b178e24846888bab0b4a1a1e1e083cf128a1a1c5cd45a58b0a20ac5e389211a222eac2d28bc30fae026c04c89b316b62e9c1388485096509c62c2875b0136025c5338a6914463bcc1388d4523d526ce2c2882b178e24846888bab0b4a2f0c3eb876712961d6c12a809b013a2e8cada8a211ae6288c6da8a6915e62db4ab588d523d62e9c219883f111a5a544be87bb10662b64b6d482b8b4a2f0c3eb882b175626cc49683d507962e6c5d1936f08d63e624d9c82b13322eaa415c5a517860f4463d47ad924a1ef22d2c58504aa263c5e387d90b4a265caab8baa8f0308d4347c9250ce516963ad88a91296218c41a883311f223dc78f83010b4a0d0469c8fb68b0b26cc4158781078224943f1875b04aa0f441ea83cb17562e6c5d1846b1bee4ebc1ac8395192e3cbc8ba85850d1e1eb49d5482b97961e04027805100de01c4039804d0fc651d43f68bc707aa0f2c5cd8ba31056213c4e8482b8f8e026c04e882b162e3bcc46a89d090570d643e3895f086649ac41549d18fd22f0a3c0c78113671fb45e349b18866396a45dc2d91e7520064c88fec8f03013c028806f00e201cc02687e30edb426ca3a47438c221cd63358bae8d6f145c32646a58cde19ac5d780eb17351a3e3ad87c528ba0eea2c2c75b0f5e093c12880dd003e1614419883712a642bc7fb806b071519fe7d38bb28caf3e9c5bf43259b120c92264c7552c890fe61ac9300858f0d7c416421583a61cb4b77950e83c70fc493241a387de26d2067c33900d902ae33a890f1b5501e603693a71b5101d6284865080873fcc02d80058cea496a001cd5f000609540218b630009000e03c8d5f0882000c4b08db506d6404416386b6808701e46af84410ad2000c4b092e1107e010c0f28a551b6a0d342028255000a05d47c786d10822551c1e683c7184a078c5ea8c2d18462ddc9128679019e0fe4a5b40059abe000c970844112c2168c02182cf004e04ac52a834d13661cd45028a71015612342428b77099201d4002922a8157357c220896100862954967865703c61a3c03a40799abe15a400192e1088225842d18043059e009c0f2812b14aa0d345c98c2f090a4b3c32b81e302ea27444d989c915ca2ad403c8a7120fe19fa03cc2cf0eda204c42e40038ad207940018b930156010c013812b14aa357c22092e112c20b3c2d1807903464b3c0f18215041e49244098043004e357c970844112c2168c167812b13920d343a18a7120fe44aa10acd5f25c211044b085a300860b3c013812b139a15a45c9834d0e6a1e0403a8a708347010c0138d5f25c211044b085a3059e04ac055800300f226cc52889e90ad2042c2508db5069a048c39a83d906fe29c431292cc80f315a40f28c6514aa36d42208959069a0dac202816f02ea3e3c20883c11342076c24093ac800702ac52a8db51abe11041a6836b12c21a9400181751f1e0b1c20883090902413a03ac0431abe4b84167844112c2168c095802713a228c44e68a171366281452a834d042a395c80080b302a601e40d18ab68007010c0138d5f25c211044b085a3059e04ac4d98a0513921a940558a55069a0dac4d081db058e1cd40018a710612365424092cf0cae078c059868f2256054c03a907e8d4b357c970844112c2168c0558043004e0794095834d171e01dc26486a50c362d8c39a94f514e11a960f28c47171e15a4202836b2a2e357c970844112c2168c02182cf107e009c0958a551b6a0d3461d912b0cf205d4aa381e3019e31449a783f9a01647fa067c2cf004e29546af8e570eda40045388a310c12181c4d840ab8086009c0f28569025636d46af8441069a02ac6328b8f17c201dc970896109920f3427980cf059e4912055c5690d4a2f8c05585690882357c0218203041e314c6da834d232e30f41e4837f018e3922055c5690d4a0fe44ac836b080a2fe44d083e301551fee4468f648f5720fc7f946a587f236d46af844112b210144b082c70d4a1ade7c780028d4b26841b583c101560c22001c34d0256010c0138d5f0882258497085a30e6a29c42fd82cf13a228c452a8db506fe189489584c90d1e000c5bd880120010b1e0218d5f25c20b3c22089610b46009c0f2812b14aa36d41a686a525220f2c32b837f1f1e49241638625145d13260218d5f25c20b3c22089610b46009c095878128d90fe64d085f109921eac2b48b930b72023c021802703ca04ac6af844125c2258441f85a3059e1adc62486d1207e0fe463092492dde083c47e833f17f11eae021802703ca15a40958d5f08824b844b085a3059e1adc3d58b6717b21d0c3689249139a083c3c047ab8f8e541235bc83f258202547d88136899317c44d080430406357c22092e112c220fc3638fb311ee0cf445585df026e0bbc26487948d4f03cca1f44158d0605020bec1db00c64992055c33f2bd21fec7f940638be23ecc47f8fb500b6018a021cdb5069a11041c180251e2a07940958a551abe4b844b085a302fa1a9c3b380ab008626cc9248a0513d21adc1e68a711026103c20a81a3015228640a946b7869a15a4055812b03ca357c220896125c2168c6da8383004a1a9c3b3817d008649243d5883f11761adc5f180d3208230f245dc569025607946af844112c24b842d18db5069a) (ReplayFast.packedGroup 6 0x2f1c3248bcb0d3a1a3c5db469d8796083c3ec8af51b96433a347c3af178e07345d183cb170a2f0c3ef8e070a4a20aa324c1cd17460ebc2c28bc68b4f22444674585a3722f0c25fc3cb009e01cc0288071009a01bc8b2876c8957013c039805100e20134037812b290e026c04e87c70fc2233c2559474875f0ebc5e5898f178604ac0e68ba3009e01cc0288071009a01bca43823315e63c4c8fe8bb70fc2381c4c782550a4a06721d7c1cd075e2e8a255d13723f90ebe027807300a201c4026806f0256521c0fe82691756248404d809d03fe2f0c0bc88d115e63c4c65691fd176e1f8470390491aba14245cd91c5175d0e661348bab079212fc5cd426988960f0c12cd2b72ad507f6039807100de0144026883f04b21d4c8d641cd825607345e381fd07320e6c1e083f308662eacab58a691de60eba0fec1cd178e24840fe8b9b04d219a425583f3154112ae09581ff178608cc57c89bf17560f3c4d8956a84d307345e3812b04d20ebe11982d983fe2f0a119c04f00e60144038804d00de521c4618179046509a60fe8b9b018e07345e38921009e01cc0288071009a01bc0959487012e02645798af113ee357c08f811707820f3c07c83951756353c219846b097a2f2c0518e5728e908ce04d809d11a247ac41f88410f8e438c5db41fd839a1ac45e341cd809e0144037807100e601340fe9475039a399a0fec1cd1cda39a4b6941cd839a0f043528398839b249c49687c70fb22edcb6083df2da504ae2c2812b03fa08cc0e68bc7125619a45e3835904d21a943378b9b04e30fc4b09921884d31cd45e3423383fa04ac2c28233039a2f1a119c1fd0b0a04ac3ad87db0fb22f0c5db886106b2464c77790a10992508c03685190442038498041fd8eb62eac0fe8bc707a208cc5db8b8517862184774882a846707f45e3809f175507f60958921175616140ff8bc30d0e07f43eb8725176d07f609581ff178624845d58585075e2f2c3ad82712ad61924219843b09022e9c7b1835912a632d478c8b2701e23a9a095c3af1796026c039807100de0144026809d009e07f45e1823328ea213c3eb88d5075e2f2c5d181fd1786013c028806f00e201cc026823328ea083c8dc8bc712421f5c42785850eb6026c04b8af315e2288c8aa812b23ce09b45d58ba7078208d41de95e9212108ce11983af17962e8c2c2875b01360264347826908661a745e385a70f1e12ac16c883f21ca1ef485784591756257c1e192748d3b07f45e191b917451a3e0fe8bc317462484347426983fa2f0c5d182690b4e1a3e8dc8bc68b4f07f45e18233075e2f2c5d185850eb6026c04e85a70f1e223441f8015176623445788d5f191e4c4c5d58d5d175d169e0fe8233174616143ad82550f1e00549dd89b3107909a60fe8bc317460ebc5e585850eb6095404d809909561ef41348bab08960f0c25a82710fb62f1c4788188895708cc2c2875b1f5109a63ad85850e2e08cc0fb826912a60ab42f584ab116620a497c879502c2055cb8044ab8eb61eec25590e502b6055c29c801e8957254c3ca883309ee169c0b3939884d307dc15b886d0f1d07f611981fd213e2eda0fec1fd174609a44908ed7178d09a61d78bcb0b0a19cc11a82690d1e2eac22584aa8d1f0ebc5e585850ce608d41348a2102562e9c1b089530eb612442f58ed7178e459c1f3899d1b1a16965ca953c895735cc53483c32ad507f62558233174616143ad807300e201bc028804d009e427ca3a89250b4a1c5c0fe45a585b216144928673215e16141d78bcb08662494339823504d228846af875b1dae2f1c8b38bb312be4aa441f8fd3175d12ae4548ba3075e2f2c2c2875b00e601c40378051009a013c41294750d1e1694255878104d112ae219809b013228846b9812b14d22e9c4a98df3194e120422c8bab078612aa347c04f00a201bc0388073009a16144129475075e2f2c4888917211619cc66d84ff046a0da41348ba7000628822d2c04f00a201bc0388073009a1614412947511522e8c1d78bcb0eb6169411a8269144229bc0958ba712a610bc66d81490aca20d4712815f17661814380869c84d3083c04d809704d20f0c1e583c917562f1c1ff8b9a8b4b16143474233974616143ad825500e601c40378051009a013c59585a528ea08bc119932903e607bc03582e513a22f0c45496cf0f7d27461d78bcb0b0a1d6c04d809d109e1f5c8dc8bc712421ef41de888d116a233c0098af315e245542b48bab174e254cb5545a584aa2cac10183af17962e8c2c2875b0136025c04c85a51756112c1e18825178646e425a8bc714ce29944908a23148615a4134837d174e08d41a589530f7a0ef43e08d691e7e468a412c861096e1c7a2d2c25516562e8c2c285a5104a1c7c5e148259746095459585a5075e2f2c2c2875b013602748dc8bc7124241a4821906703e620fc3de83bd111a22d4412801311a22bc46af856912be2e9c21996aa8b4b1e2c2c284b7178646e45e389210eb609544e88ca30b4a183c0ce45a5a0ae16924e8c75b136620d441d88b319f926ce4a985a580fa2e9a25bc75b115220d47a988371216169c9cc908a875f16945db83af20c62eaa210d05f17450ebe2d28bb70b0a21a412a84b7178e0f441d78421203a1be4415c31f175d1086a8a8def156210821d7c2550b0a16945db875b10d21e34a8a894b1746))) (q (q (ReplayFast.packedGroup 6 0x2e6c1e683d317462eac25583ae8b0b21f4b8344ab81362e7c039807100de0144026804f067e2684255892b0f8e140483a87cb176e089c6f2838a8a0322bc57044bf8fee3792255c09b1ece2e7a210cf3b03b236c4b83423f83ca0f041198ba3078e2eac11f83af97860e4449543998eb6092449287c500ca417472f865b01c90e4604d8b9f0faa1f3c5db8bbb05b30d94667423f878207941198ba3078e2eac04d8b9f067e268482795e91cda05f2119c09b173e0d64493807300e201bc028804d009e08fc12c82330d060b6440187f1178641d404a969917650b66024949901ba13ec28042698ffa5a4a12cd30f043203ca11fc92b01362e7c3e3933b17861f3c3ea8bbb176e22e47464233975e026c5cf956f0446086434180492b02050c03694d90be61454ae08562845f03ac9878223287d079604d8b9f03ca2eac1e983c717362e8c1ac81fd8cd61a945d7930f0432088c35341e58cd20f0404d8b9f0cde19ac5cd8baf0092076caaa814701d204140f281fd0e8608bc9d38ee50bda596a117c09b173e0124aaa81db028e03a40f2812683fb0794211824103fa01b47b885f31556158c3f88ff083fb0ce4aec41e58a42145c036842306720904aec40a381ca145c80b409d81362e7c039807100de0144026804f1a724fc4036883917962e9c19c93a903ca0a4c6918235159a1ff483a8dd128e9026e04d8bc7013a0b641e583d107aa2e8c5d58b9b014619a433586a504e22eba051c09b178e01bc038804f00e6013402880a320ea1f4c49541f386c24f7a0e6c4811f7904ae1ac846b29e1027604d8bc700de01c40278073009a01440518fd120e9026e340809b179626440518f05176601bc038804f00e601340289075131e5a645e1409b80de01c40278073009a0144051907504aa256482c8bc301362e8c340869f04ce0e445db409b8d0241645e1812b176e1fe40378071009e01cc0268051014641d43e881cd0406026c57c89bf12462d7c1e083e71756112cab5409b9786026c04e88d511a620fc86c8178839b41645e1812b176e1fe40378071009e01cc0268051014641d43e8809b013a07345118af31c69073686783c1231504ae0378071009e01cc0268051014641d43e8809b013a083c4278d9f226e2352051c07300e201bc028804d009e04aca4381cd0696028c11f8ba307322eac1178bc703e6263c5e5844b04d255ac0fe8a6704063e920f9c12b045e2f1c1cc8bab047e2e8c0e689171236013c039805100e20134037948704aa2f0c0bc948104662edc0f987e120d21e2c12c8bcb1322351a12cc12b07322eac11f8ba3009e01cc0288071009a01bca43884304d108ce1178bc702562f0c1cc8bab047e2e8c05181cd122e247448d823315f226fcab58435075d08be1cc823f04aa08bc5e187db29c108be11f8ba307322eac051822f084216148508bcb107e112c12c4421847e2e8c1cc8bab014607341a5820308422f2c2258dbb2ad5108611f8255039a07cc11787df123641a43c58917132a351a1d7d58f174d08be11f8ba3039a013c039805100e20134037812b290e09541174399847e2e8c0e6804f00e60144038804d00de04aca43825505022f1c1cc8bc3075e08bea3a869d179612fc0f9822e875f0e645e1823f05022f1c0e6891b04aa1f7c1d781f320d2146407243af847e2e8c7038525240a2eba1ccc281178e028c5c2431b933a40e211fc3590399028e0e6823f039a0b645e3804f00e60144038804d00de04aca4383c31756028c4c9899d17962f0c42183988147073416c8bc707822444027807300a201c4026806f0256521c4a080a3207251d45e18179108212aa16cc3cb047f0d645d141cd809e01cc0288071009a01bc0959487013602740e68203047e51d43a082d9178e1f6418d8bc31082326c6d98af10b4d0c6e027805100de01c4039804d047e51d416c8bc70fb2108418d8bcb047e0b645e3804f00a201bc0388073009a51d43ec892d07a20f545d589b917350c6e027805100de01c4039804d047e51d416c8bc70fb20734101812b290e026c04b8e471592289c867826d078208d449283b70d1e12047dd93d517850b66095804f00a201bc0388073009a08fca3a81cd04060c6c1d787d705b10ebe027807300a201c4026806f290e026c04e90cf1442288c6d98af31c8e2f2c4c78bc302f22104467431b809e01cc0288071009a01bc0959487047e51d43a081cd0406026c04e831b0f8e1f9c5e18179108246fc467431b878224844a08687133e2eaa11fc925047e073418d81ff0ea61f8c3e08ff5111a07bc5e39193075d1926aa1822a875f260c3808bb32772247c4aa8ba7130a39f4240929117563e445d1431b8fc61d4c1018255075e2f1c49087c1063606721d7cbc30fc61d4c3ed89250136025c3e087bb046a2234136938523d508fe12a83af178619245d7819d047e2f1a324c3af0fc61d4c0958525208253bc9de8649178e05e48b7860f0cfd1926820883f075e2f0c29b81cd0406026c04e87db0c921a3c5118af311a91a3e04d8097219e09b41e083d1046a2eacaf483b68c93243ca4743af924a0ebc0ff8bc6875f0ebc0e686752906183c0798bb303de55449c543af975e1d4c0e691930a6a48145d18229044201b4070831f07820f441cb846917550736027807300a201c4026806f0256521c0e68ba3075e) (ReplayFast.packedGroup 6 0x2dac5c1875510c2461c7748b6f16f609bc5cb8073132e0c7c1e38b7684df19ac365892f254e0de44b04139802a195c01c8037002a2dfc30280350e02199c5518ad11b5a2e2c08c80330f2e22344498b8f133609bc5c187cd16d61a042fc8139050a252414388fe84df266c3aa8d8320f6413447b94d50be2254c67e8832823300545bf860500661e5c01b8035007204645c987010cce2a8c5688ddb0f461e945c18747111a2e2c6c18893171e266c2674119802a2dfc3028035007247cc5bd892b0f7a19a401980370072376c3d18b830e7a1494137939a802b1e045c98033002a19a408c87cf0fa61f2c3f38b8f16d62e0c3418b67125e0f4c6df8b76823300543c08b9323e619d45bd40158f022e4c00a8b970fce00dc01c8845171e224c3d291f3159a2dec6d991c314f604645c1850916ee4f4404f93cb1cfa20fc5b58b6f23962dca422c781172600545cb87e70dbe00dc01c8edd132a17e45c18fff0e62376c5bd86fd15a619ac51a917c8fcf1f3c3e58b8f1dba2e0a00ac781172600cc01b80390fce2e3c4a08b7b0cd647cc964892f0fa61f2c5518b6b17062b446d68b8b002a1d547f991871089250636d860f128222645c595310fce2e3c3c08b9300661e5c8e185f917064c0c3e5892b0cde2d9caf9804916de3b5c5b549418db6183c3f38b8f0f022e4c8e185f917061f2c799892b130619bc37e8b6726f257cc422cb77078e2dba3f3c78117261f3c13391f31706470c5bd478180661e5c007860f0cee1b6c3c08b8f10562e5c13387e69057003c33b89911e091f9e6378b828f03003c33b899b20f100ce3c08b9300661ffc5c74033807200dc3e3882b1706376c5698a3500662dbc3c08b93006a099c5cb93b701ea1f9a415c7810ff22e4a019c78117261f1c01b80391706376c5668ad51b66289c40280328fcf2dfc3028efc80671ffc5c78b830f8e00dc0198b6b295a47b476183c916ee213c5b39221172d1e063e38797006e00d401c8927012a2dfc30287811706376c3decad3146a3bf23c0c7bd0f022dba3dece6d0f2e249c04a8b7f0c0a1f1c01b8035007219a4335866f16f62d9c3de8b831bb62b4c51a86670dfa1f144038b6b0bf24de404f8b768f8b0d6411747bd8cd62dec3378b670cd21ff429287bd0f891e063fe87c70f011f5e48c87590eae2d423e2c0eb0c9a1a34328891d0f264f0c9d347bd8f8e1e045b7822101d603cc3264781a0be2daa137c90f12321e5c3348b8323be1e343c8826f01e62dec335866d17262d9c9398cf11c761a7c834426f84062e0c110821b16de2dac025826f233e2e4a137c669006e00cc01c866b07961f4c5bd826f1ab2287c44190e519da2e3c7638b8a8edb19a43f1866b0cde2dec5b39041291e356470396cb01e6220c5b58221171e46e45b7451389d629dc5398513108a15ca3a1c6691a9905ee026865f158a2a7c3648db31a4e36d40bd473586b20924a2883dd28964cfc84c83968e4b29bc4b546a78f8e1e34636409b856a0ab40b081570afe01b204bc08f1ad101ce4a58755273901c6235897680df311c4c78c4880a34e645c4404f8da6406a011c04d0046271c023404d812e2f1c353804d1766013c007404d812e2f1c04d8b9f009a4bf45e1404f81364e5c5cf404d80de01c40278073009a0144353969920e91a9e04d8b9f012e2ae45e346a5a74e1a760ec80048d1f17c47da87308d0f1bb480a467f8df2193c293851f21fe4fda32dd6cb2905169e0e8873a87235b2c63742338ffa089c1ca891b1ba60d7a118cff3272a21e469c403f8fe214dc01f41fd82b601b20f2c90b1222266422d966313e225e204bc1e5012e24ba04ec3b7268e0efa04bc1e501362e7c337866b17362ebc1f480971232243c48e80f30482397c49687c7013a4cfc5dd411d85b634da04bc09b173e19bc5cd804907d219ac5d7809703ca24b43e3809d17760924a478e1f051e0b74118875f06ca3c8a04ec7c701362e7c3378b9b009219ac5d78669013a2eac04b8ba30f964f2c5db89f91785027611981e5126201bc038804f00e60134028809b173e027416c90750ffa0f8c1c8811d17860cfc4d08de51fe607f4b0844ab83b60f8c34187fd2aaa01247d58cab020a444c03681910326597c00f85ed201a2aea119c09d01362e7c334866f0cd62e6c5d78d592d961ff4655944683fb027404d8b9f090257a468d8bc323f61fdc19f89a11f6621845df411d813a026c5cf8391178621cc7f9409d83ca01cc038806f00a201340279475023a0274498809b173e1f2c1b28bba813b025c48e80e503fa026c5cf809d075255520fec669173619c45d7851724ed027633480e5123a026c5cf83e3012e2e8c337866b17362ebc0ed904f0092145c0518fab17863df49d386ed013a269a08ec04f00a201bc0388073009a51d40f2811d1e6641d208ec09703ca026c5cf811d17860e44496411d87c6516a04bc09b173e0f740fe8233012e2ebc0f2831e812f2e6c0fe809b173e0794039807100de0144026804f013251d404b944b0239025e027805100de01c4039804d01362e7c04c947503fa079404b811daa5a41d204cc3dd0ffa42f204bc0f90cea0d6404d8b9f07ba025c04c824928a21fc499f9099023a47fc5d941fd83fa19bc5cd41fd86b2026c0fe8b9e845f096411743af844e04aa11fc24927aa2b820f2c1e5047e)) (q (ReplayFast.packedGroup 6 0x1bf493d47f3921e4e9c7c0806c82f72fcc1338bf0802b00540bd404d809a1fca5bbc04d2491159e00a804d0acd27ee00a804d13f51df6026877c838f005402681c696e7013400a93e48a17013400a850a8b97013400a85ca94bf00540268a5e96df00540268c9e96d7013400a971e950f00540268a86886f013421b4085809a02125b3c04d002a49fa5afc04d002a4412224c04d002a11225a8c015009a4b4a554c04d002a2aa2597c015009a489a596c015009a46921b9c04d002a0dca0cdc015009a066a593c0151b0d23ae02688ea964b0134b0a4b1f802a40b258cc015009a53020c1c04d002a060a57cc04d002a34f257ac015009a547a576c015009a4e82203c04d002a101a31cc04d002a18e2572c015009a40c256cc01524992b5600a804d25112ade00a804d15d92ad600a804d20452ac600a804d2049183600a860c9547005402691dc954301348f74601802a180253dc01521bd294600a804d2279293e0268015207d28be026912a8017005400549af802a26ba4d4c0151351289e026801520a526b600a89ac934b00544d24a1f802a013464449d9802a01344ec49d5809a00544ea44a9802a013425449cf802a01344e7407f802a013403f4059809a01624e6c04d1399272e02689ca939301344e44a19809a41c2501c015009a38a24fccbf317e2099c5fb49f3809a005487787010d963e9c4c38f6b05fe2ec42548a8913e62b148be84db2d1e2a7a4f9c04d002a1cfc38086cb0f3a14b464385732dd21a5442d8a3d16324e824f1c8370b525b3a4e8cbf918a6316ca1d8c60938f1a0c96d49b38776340c1db49b1a74e4b2c5124993a74e19d496e494999e6214c8158d029283200c2ac4921983e211618f8c1282bb1fc43ad815c8fcf3b043ded2ef08451e461f782328f031f4c62c46a586be1a9235bd42b00d9098623582612de600e448b8b2e8d4b03741cb465786024cca138c92712621a4c5fb802b18a108fe18f892d17da1f6c61d4139809a005436585ff109e5ba44ae8b0f14da39ec58f40439b36138201ac35f123a19f401a403989ce0b84b79403581d61ada00ac0390cae08fc02183c1006a2e4c09c8b77002a2e1c1388b6707aa2dac04482d90a8e2e0c4dd8b8e84e3195c1ac803902722ddc33e80eb04e1195e02183c102722ddc01a8b93002a2e1c5b783cb079a2dac5b387f100920d9416c824920ba133ca64423f80860f0409c8b77006a2e4c00a8b870cd219bc5b381db047e2dbc1e58b6b0fe255547d5892506ca092484c933f024908fe01a8b930cde2d9c334813916ee00e4075835904e1010e01a8b93007200545c386570d4a2dac0218b8f0faa08fc4974043807219d409c8b77002a2e1c19f89a10bf23d9ca2c81d300861db685587388d4b195c3e38035172600e400a8b870fb21f6c5c18b8f0ea637a4a18888302722ddc35280388caf00d44968b92849b0d7c126437981c605540cb423f970614943b64139806a2e4c09c8b6b07a200545c38925047e0de40158b8286f300e400a8b870ea619d43f1852523861e445bf9551007200545c39483271207bc079423f806a2e4c09c8b6b07a200545c38925007219a411f888d06f21d4c3f194830a4a4e2498c80f286f300d41bc8b92847f00d45c983d1047e0de684d8b82847f00e48e18656827304e400a8b87124a58944468753007239f432b8b730c1e566209ccb83002a2e1c12487f106ca04e429b8535047e0de45b383e91aae5364267c75f267d0de601a8b9307a63fea11fc015170e0d9401a8b93289650a45b783e91eba2d9a09cc015170e1fc412489250f823a143df875d111a04e4720940e827300d45c98015170e00f4a6c945916ce2e3c1e98c7a807300d45c98b7b02722d9c33880391d522dda01cc03916d600545c3823f17061f941bc423f847e2e3c5bd803523ea2e4a11fcb7b006a2e4c09c8b6700722dac00a8b8709e608fc5b74379802a2e1c3a98b7b006a2e4c09c8b670ce200e45b584f3125e2dbc1e09692827300e45b58b7b006a2e4c00a8b8702722e3c8f9831f0faa2e0c1bc82d916ed0de600a8b870ea60f0401a8b93078e09a45b74139802a2e1c01c8b6b0fd62dec01a8b9300920c7c09c8b77067e388209cc015170e1fac01a8b93078e2dbc124944b2b6e4f54b00403996f600d45c980390f8e1f643ed8b83171e04e418f4287867a3cea142c9251e5e09bea2c944282331d4c08c4139802a2e1c3a9803517260f541e583d116ce2dbc5bb811986b2464c8de91b680732dec01a91f3172500d600a8b870fda24843408eeb172e00d459c8d5d171e2ddc01c8b83027204645b54039802a2e1c01a87ed238623c44468656806b00545c3868104de290401a803916f617f496486670cda1c045b38b7f0d6204a45b78b73211a368c03e426f802a2e1c3f6826f0f0a2dda137cb0f002a2e1c3f6892104de1a047759687211a2e5c5b79059033a323c5c7884f170509be00a8b870fda4e5c33d968716de00545c38b7107822dac51f8b0f0fda41646fe8b8f172e5c4c2258e2f17061b1cb374139802a42345c34119ae265a1c5b740738f221e5448d87590eae220c070839a806f0fbc11987f7044e508c019c8751f3d0036113800d0f29005608c801516fe18140198037006a00e43808667153e2a8c6938d5f15a236b45c5813917261f3c3e987cb171e) (q (ReplayFast.packedGroup 6 0x904a6c92108ccb0a3c16e82908b7714842f385628a9b0fa47d543ff90064cea09ecc3300de47cc624406f9452230c491813d0b7636dc037413d827a15343cd406f8cca2f64037813d073e15345f787e1188230949b983cf1f76311440083fe8ccb230c037813d0a9a1f846208923204e4dcc7dd8c451002312c133879b0d62310a2ddc8c3027a15343cd88c300de04f42a691690d3e4dcc4008dbe87ff312c21d83f280df248c2dd806f0cca16ec4cf854d0fc2300c3428c4707fe012c54b87ff0bf232bc9ac4685827a0e7c2a688c300f901be2dd8433027a0e7c2a68bef0fc23104491892700de11ac1688c03188a083c8fe8ac914923c541e083c91a661a145ec45bb886604f42a687e1129211dc44585bb10a60b8c0504949827a4dcc612839f0a9a2fbc3f08c41124e01bc4c78991249e0c8c5ec83cf095a299c5348a431de62db46018ea1188a05e49c8488b827a5b746128433073e15343f0847722e20d641f085bb22ea11d41718b7501420074679858b201e222c4cd894891171f846208c4b0a9a2fbc623888b2696213c41b8179273d16ee1f08c25189604f49b9854d17de1f846208d9112e6311c1f983cf17b203ac2dd497387c2248c4cd81ff136634fc98d45a5aa1e17c42fb9003003d04f682c813c8987248c1f38d8d092216942f5413d8a9a2fbc4b98c4b0fc2310409e8c03188e5c4c612899f04ce004462143f3909e0c8c95c413d87c21f842a6813d12a60fcc612835b188225cc6258bef1246130c33b8943128a266c3e38c47109e099c1918c430eb634f454083972dce025c91b4a8192a610cc22f97031ec1130e3f0854d027a254c1ad8923098636ac5ba44c38fc2153409e89530986117c4b98c4b1882248c1c985bb25de46ec82b875b1886099c514d059188d16ee2a689231a7e266c34f44c386b60e5c1ca91752dce025c0788185236a05ac06e43f386b6248c1f984551f8e585c6db84c2827b25cc49185bb180604f461286659b6e2e1a09ec5bb18060d6c3f08c41188a25ccb3d8c4b0a9a2fbc3328c4303fe311c0bc934b1e9a2bc41f0813c8b7725cc3f0967b188a312c2a68bef188216ec6238a292a3a32ec58b8a81191e3092540c7e1188225cc625854d17de16ec6238a292a3a2afc676892303fe310c722823507ce07ca514c54d17de1f8462087cd03fe310a2ddc7e1188225cc62584050a9a2fbc5a2934b112247f458e8abf197636cc6688b1715e233748238edb1f0e57b48a0859508a60c642dd89c914522a0414f80090ae125ce202854d124e01bc5ad91f71b96309424889728ccb15345f787e10cca31026f7c895143d372e461854d17de1f846208c4502f2081a2a6c54d0d02372c62587e11882099c97e8c469b974234621454d932215323f0cdcb0fc2267c61241fb8eb21d4c0fd47e1a33e2e946e584a100961f846e9c99b03121fe433d85028fc32e946e5899b033a410441f867722ee1f845d28bef1b962f641e7804b20d6312c1f08c030896323c58a8a430a4a59bc39585628b331d542cc8d409b973d4482c8dca9a1f03046874dcba17e06726dfcfbb188936ee1ad92669b5718647f24da393b2286c11d4d9f83a24db409f4d958fbe20926c3ce370a4e20b26bdcd392e0935de43c897e96e70a6c14c8b729ab319ec48a89130ff24e6a6a6c1af09b91fbe1f587ef117126ce33b899b1b790d8e1b189b28b9f57146bb45038a4a157c2b185cf0a06477c9cd4d45a2ea20f269ec92306b60ad49524d1595022722688c9232b15127e2a4849e9933049432841fb8eae53640fd435d86ba3262686c21901ed34261ac926a9a070fd4a454cfd810e192a66dc75b19b533ae0758d0d282e03ca0fac1f5220603ca66dc8b3107933364b695e3192d3326235925e998319443268f3d284203ca653c75d2a69096648e82589947248c33b8cf0874f03941d380c4993f019cb1782dd19c123c6a41860f189655444784c8b8fee32261ee90bc98df59cc1c54bcb80b6193a5e3c91927f603ca5cbc2270ffa4442465c7f522210b166048ee71815096e2d9878b071500063e7800102ff224c9fa898280031f3c4498bc71cf6000456f8adb162e2bc44ae90f5119500063e78b971a3606a44ec8a1b09522a2450f8893199a10640008b15162e2b3c7798e45125a23340f3825b047500064af895d02fe0b142ca868b139600042b84bc78f9e2e5c4498a8b130627540d491fa972f1d1c4498fbb1b120bdc5cb95ec975705e45d54bc38eae1d6406e4bbf911a0d1c5ddc9252c492ebe1b08baf003d00ce11383dd00664baa0d1c21903452ede3378bdc976719bc5ed432d82fe28ba077cbb3065a183c4aa80ef0b121d848a893cf055a55fc173925697670cb400e8165011a25541b08baf893a2bea20ec13712b90cb60b2832d12aa10741b48ba3893a463a196cbaf06d2183c4aa81bf037a0cb45d19150975f183c4aa8369011e38f40df832d22a2163403481651d0237540fb949d1f3a06f43278647175e0e3c1da4baf8cfa4c7a5d5d69b18c12e9e6348e5718a52e8e4aa81650856463c2c08f731c5601b25cfc60f12aa147c687949c8b9b183c38686790d7617343994b9b909a212c4e44b97ac662bc25c9cdc5188d2e3e488890f260e58dc07596df27692e2e1c9838f05252e1e1f99233258a1a7a5c1c9a513912dfe4ea89c896f7) (ReplayFast.packedGroup 6 0x27a4846954093d321544ac89fc90ab0d3458c83c50052471a008c9590c361a044eb817b133e48cc659801082f745a40bd4011802239620bdc9590c361a0482c89d7025201bc365892302f621545e28b15195a2a3471d89e900dd2a364ac908d1cb127f68468b7c93d31b2c38091a1154a407caa048559816040c5f08cd9185905ee4ac861b20b21a044eb812900de1b2c4f48e5916fa05ec081885493d3256430d90590d02275c094806f0d962ef442a836113d121569178c0b10aa30b24f4c61b025201bc36585ff12b22f145878a6d0e02362c7d38aa50d2a1a5c240888d12a61d6c2b28149106610aca5992e693af248c6a8869e90ab38bc2258b15195a46846b38bcf2cd62f6a261c92307ce124426183b9076e1164a9e8f730c26094a0bdce2f162e3bcc0bd8323294e4a84626877f0912121c3e882a71f862754469885523f126be0a580d7135e27a24c8cf63056a3f14217498f94da25aa4bdcf6b17bd250e0a485ea919f02a40b9815082a7054c5008a1e846708cc6948523284520162228a4e8533206c40e856d0ade15ac14d829d053220ac5058a91100a272c3669690900b2944402482b86aa102c4d48805931a1c1c50f43eb8ade15ac14c8b8285eb2a4451f9050814b0054927801512461a0477588051bfa20ac037898f014a2fdcb4c8bf2814b1a0400a91f11b02248c77588050ff226444a18dfd1056263c0528c5118b230b460582f5073e275c94a883f1ae10bd64c78d81014a302c34091f1185a37f462c8d6707d6317c4918eeb0ff231440bc8f211322250c1e08dcd0f8e20ac03784052cd23e0c41f8c3b1d8617fc0698abf159233b46688a0b1492536c8d5881b103a0d4422382f50ade26b451640a5931e0fac0bc868123e236044918eeb100a1fe46fe80a518ae30ac6278c09256a3cc441f966887d71a048f88d8112463bac4028991128637f441591f7129634444eb40a59322248c3408943078237348f88d811dd620143fc87c71bfa20ac037898f1012224479083eb014a0d3c1a8834d073e59a441f88cf12f63134466817f1cf62bcc5788707159e2b6c554879f09de206a467c89123fa2afc6d98cd115e2411c66e856d0ade15ac4d489ad151a28b42f28ce5119d0fae448880921ce30145ff8485040d0296491868123e23bac40287f91bfa20ac037898f00a2309c65989230d023bac3fc8dfd10123c8444887c7105659a47c1883f28c2561474c40518c0a44ba00ad059014a00541f581292e2e1a7c176401580a248cc00a466d953e349c74a86330a1a2d4200acb3d2aca029434f8c0f187e2a9c5f280d317f60fac62a806f29e6319c99a866d167a0f2400a852b0fda27f48964aa780a2319c03791811b5d014659e8c3100de02941f589231d5a3e9c4c38c21111a424c0bc8481203e0d8469289530fda1d6c34f89fd26c214d40288de31f7e2a560b0842a93fb248c4468d1d02f124fe5d882ff143d1e1649f81c8814b4164052428195aa2722052c0a505021e1249fc9cf14251e1649f80a5280e1e1249fc677211a029662e80a518ce5a6403748f18bca016454740a587d6424c491959b272e23c444080a51b9235741f08a9491e34e5cacd85170db659fc307892312a2502c041954c8f0b0fac49182ed13fa0d847e989530eb652cc97392a522ce0ad474e43eb8f0a1fe41f5867b11e10fae6c783eb0f0a2a9c82c81888f0b1fe43c287f912462c3434083eb2832374c49f4a81a28a4bc2514c1ef04a527f60bc8a9492cb32dc27044d998d231846328c5b0e8e223c26c44f98eae13e43c6491190ea3612320c06d2846064c79346119456287a2a7c0cd01aa2e0a29dc52729350b56104837c83ab03a40ea416d87c60d94124946680ef01dc0b686ef124e39844fe897d12fe252c4a78999298a0b546168031188d0b5663d8c4f1dce31020b6c0770dde19a4540899912ca26540b68c83202e191c48c890f01e6184416a8f490a76341c84e453b8a9e03ac334892718f65344024824107d20a24ae881251d3a01b495e96dd1556348c29d45cd849e1204092454f8cde28a216ac66f192e03a40c28bd517b249443808ead17a505b6540899500ee05b464b80e9163905b628b85b30c822a044ca896500ee19a44938f49163a221490080df05c20b9416d854f02da531449687c72a5231b403e8049260905b606f86ef124e29ac1b4816d1ad21c3416a85cd0d7604c45c880950ac1153e28b89950dde153c2f6853d0e423c7435d891114d60da40b64911924e5314496952918da1d7c58889112d5a01f2540c0770dde19a44938e831fda25e44898915122e242c4a7864715022d142a785ed0a7a2c44636892c968b2c74334873b0e622d4cb85813302423cd41dc4b1d976631ecb624a818bf247346d8407780ee0644b4b8d6d1232190481b878c94d343ac7d340778dde19a403b9697122a25f43378d6d01d20e445e7407780ee5a5c37791491232245430786410f2607b43378d6d01d228a65ec8bdf1dce5b1203bc6ef2d2e245448e80f30c7e25f40f6866f03e235b4074818517a210bc03b8bd28a231b1c0638074801724141a783510ef2002c28847d78a4a1f5c7744973a3aa35824a4c9190c9507561fd81d4911722346ee480187d253641dd46b181e6192a2f7c5370bde1582342c105190116ee02483e90b7601b499b85170cca))))) (q (q (q (ReplayFast.packedGroup 6 0x90408483b4968b03cc6b78ce48d6308641c986b08d0f0d64416833f09be0e54af48219083e03cc7c045ad83b619e434394231a2504f60378c4907a20f4c5f787c517b104660be806f18920d642d68b87168a310408c83d517de333c621803718ee311a08ccbd902fa16b45c38b451882186c2558119027923ae8f489d511d52e1e037866b18912d162d6817d00de31245a283d517de2e1c62389a1067e2c7468e87c70f9623fc2808c429a3b01bc4958c48970f01bc4dd8c48968b01bc6248b451cce2fba5a2cbd90b5a04040be45ad82fa0f040378c49184a0f441e98bef17b219ac34285ad18811a161138b871cda5a4a2d6cd1d07fe311a08ccbef00de0464624417d82fa300a1ccc67d10062d120e7c1cf0d0905f60378c49078e30941e083cb17de0f345ec817d0b5a2d4c1cc45ad9aa2310c255952b0b593546124867903b601243f881d51ee2199403643998dfa260c4c3888d0902413c623911911260e64621417d986601bc624866b079a2f641e58bef078e30941e0817d188e24ac63b88d916db0b64621417d80de3124827833f134257a4ae0817c90a30cfc93247d78ffa089c5c3969285f301bc6248bef243a2f6417c83c107a20f2c6128c0316da30cc8f981198f8e1f6c3e98c470232310a17cc06f05f231220d2c06f189206945f783d105f30c7c4968c330fa618ec62141a580de31243fa81a5063e3fec0cf8c3317b221dc3eb41a580de31241e383d318062f641138b3d2289067e0378c49125e0c7c3348c33274e0e420b9d1bd2839054e3fe875510a102a6054806f18920f1c63d93cb02a502a60378c49080a12849b98e7d086a0f1c7568da7015212bc497892d033e3b5c3e98153863e3104621863b186502a621a834d14ce29945218a5506fe103caa282f9034a02a40b98152833f01bc624840509424dcc6d38ead1cfa10d41e3819f1aa2299425685cb05e6283c51b83270cde014c0e44d51886a0d346da8a5506fe103caa2811105f2066a167c8d3119a0b3c2ce89ca9a8328dc1934d3f9d5a3052699c7f52649135e26884d7073934a63e58c409a3b01bc8fa8c4886cf0d9ca994bcb884e10ac4858bca9a2351649f74d07a8b24e2a5e5c717057118eea4785252ac218ec33a960a8c77243cb6585252ac21f8c70396b9258e4e247a1891d0ea637a431d8d07179603a409290e51bd52f2e48e87e30ea637a4b65890f0a4a558470396b9258e4e2431d8d0717962cac30780f3122a4c7c8a58191085e22346888fa700dd34461e09513125e19bcad94d078a4a220c46d80e92d192f2e3f18753124a4d4c29295610fc6381c3a98de90492093c96380f31d1a4e6c33e804b179603b404390a700d92f2e5e58f26875b0eb499f4cfd924a120424c8497130a22349f74549907620d42a485d925f11fbe3ac96c885db1d6c4d189230cee03cc32580bb254a35644d1875b124619dc079864b01764a9482b8ce50fde0bb2679c8a911f533c60de96c281c703cc323864b0a42038c0364ce581e633f266cc049051a57ac121801f01be367a3d0c73f1bb61e846d14a0191061f5a2e2ce2f1bc2112c6f68387070a241c1a786970d2a260c0b985c5140133061a7835114864ac45368b6f070932de1ac8eec8faf19f43eb4a27941a289a657c88314fd328e43991650fbe08a4b7d4c8387825a4c640d3872c8131e636989ca978b2d3c21348258ea620944548f2c973f076c1ef8455092213844d08342970f2f0ca464b6d8cfa33aa08ac11501492d963fa85250cea17e45a88563044a012a5adcd6d01d233025a8c7f50a4a19d42fc93a707225a325a2c5bb2b6e007a59ec0e717863382590d3e922924aeca8a46c98ad61b2434a4b1d87b617dc2f895e92ba92c36a978f3a95930cfc46b497383b61bbc33c86871f3649844b94aa993421fdc19f95dd25fd1ec63d88bf2940338bc5878a6d130e122417f844b127e2764500860d0d2e233e467919506a20542360c225222105ee4ac817b022a41645be85998cee4d144918b65217e50646e94115a0b21b042cc807d073e254c08a817b06d6248c4ac8aa91232183c0798d41056a52cc9738e9c955305ec360859900fa0e7c586817b0cee04542cc807d073e1b044a9892306c23f848af8c79159225640b384fd15512b261b0895306d62564713861309fa2b2432580df01c6469c24e801f03ba57c2586cc791246254c8af83611fc219dc1b589590dfa2aa4564864b1b36469a564d3a71b36463a554c14902ce02e403789490c0a1b1c8d78e2e8fc3248c59046c182f64e5c3f08115026e323c58a8f1306d641648e982670d811f8608a8c4d0b32529c82c8c588b334e5c0bd411582f619dc9a2817b194601f41cf895906d62aa42cc8ca3022a01f41cf8aa91f4e1f82554c67712461b6cacd89550c1e2e7c986932102cd2a9e4a995a6954b416461d4a8d97623f0c4ea417b802225640bd876720b2546a0bdc011124630d4340817a93fb26b454249e98ebe1d7406e962693af0c84b8845c78566171a3b5c06b2cf105160e88105028906761c08a3f148e282c69a876b0c6d004630d89230d0200440bdccf12bbe0672008c923247e256430d868113ae05ec1cf892300223e844f48e59180a302c5ff87ed090a251475683c10e020fcc037971717cd27a64ac861b0d02275c0bd80111f420e7c4918cb31c76) (ReplayFast.packedGroup 6 0x4640378c490c76207a0d2c53b0e86032c0d28c2491df03cc8f08ce4834b04640378c49125a069469448db9ff62f623cdc3c107a20f1c1e98bef18060ffc5ec47439896032c612853b0dfa4b4469f458585661d546f9453b8a76310c37e8b928a7701bc62480cb184a311c9888dd90b0a14ec3a1879b103f0c7c619479b921e246407982432d391d0e0658c25262216140378b87189115ee1ef8b0701e24aaa29dc53b189615ec623458580de31241e883c717de5144601457b8196309437e8ead1cf63054622875b129e563a29dc06f1892311c08c831f125a2e1463f8c3311b22fbc62196cb291d13ce47c872111f512fe60180a9182905f670b89132469032e0be8dd901950eae3048a7083fb0f941b08d568197032c2bd8c4a81970eac25f8c4700de31240658c03133216140ed8bd9079a1d0c6bd84f3186625d40fe89150a751d0e0378c490196300c2c281db17b20f3437792f5186516164cc83ab097e032c2c296630f3516164cc817d111a161479d846d06723904271458593320eac6bd85f30e6d0eae0378c490196300c2bd8c4b13321d0c1e583cd17de2f640ed858507551d0e2bd8c4b097e01bc624892d125e23643348e131ad915ee25f8c4700de312426987db0f9e23645b68bee897f05f425f87430af6312a3a1c8db11ba268443c8db11a721bd40ec84e30e6e0c4c0df85df003d15ee08c817d097e236c46e89a100de3124496892f0cd215ec39d96570e72016c972457b897e05f40378c4903b2074c44194591ab912fe4d0817d0196300c0378c491fe62fbc1e584bf0fa6310ca2c81d30af61d0c497457b9bb205f225fc06f1892032c6018ff320be2fba1a2c33f097d0be62fc87f511ed067e0d48a5e82fb05f40cf8c47068a15ec55482f88e47312c08c892c8af731040cf8c471ece2fbc0658c0300de3b5c62444d3823201bc4968c48868b067c62385f90866134c6258119033e311c4d0806f189215ec41f805b068a310444181d9212e1cea1a2c19f188e0d147b38bee868b134c625811900de31240658c030fb20d122bdc19f188e134c6258119134201bc624903711ed134e0cf8c4709a6310443987f526e1134e0be819f188e196c4d084d3103e15ec39188ef09c5207e269819f188e26840be806f18922c344bf8db103b21384271873b07820cfc334802b17dd134e0cf8c47134201bc62480cb180634e437985f710f2134c47e87c7067e13445f7873b0796398a32dc9a10cb634e437985f710f21cdc26888fc8cb7268416e857b1b6223bc7c2457b8bee26849b88d7b11ea4b5216ec9a1161a25fc1778db0833f01bc624819f189615ec4a78b1318820b7463d457b8af60b760cf8c4b13320b740658c0300de31241e583cd17de2f642c2970a8af7305446180cb180601f40fe806f18922eec63f8c4283fb01bc67c8c4881370acc156809b003e15ec93781fc8ae3207440f874d0b2a170c68a857085bb0b740cf8c4a862b094418a419f80de312408c88c318fe067a16ec06f1892032c60182dd17b20f345c3817d07c617cc067c9991a724f7426f81d9019d0b760be83e503b617cc9ee417d80de31240658c0305ba05f41e583cd18962fbc5ec89992bd216142f6970a8b0b266437a8f3b0de611b4b5142dd85ba161424088c30cb50b76688848105ba32aa688c481134232ae623865b9a36067e6218c4700de31244968b85125e1f1c46c8bef0cd2067c32d8cab23190b760378c4905ba40dc47f4cfd8be634e22c2c5f9188d131e24996a685bb0b742fc8c47098e0b742fc806f1892236449642dd80de312416e8c470b0a33e663d8c408b0b0b7462384c7860a12040658d1b18861d4c2638d1b1776310a263c79b130a44644a98f2a85bb4c4419f8bef098a131c0378c490196300c67c87388197032c08c806f18920b7449645018ea60f6c67e91932ba90b7616e8c47163a0f6c4d0806f18921f1c2808bef0fa61f646218c410ea624948c98e0b1a221264aea450185ba311c0378c49067e16142808c43006e34a26aecc410f96310a6acc06f18921f4c3ec8c430c7631026a8c33f07de137a68ec859139516163e382dd1eca311a16ec0cb00de31242c28c43023224b4461806f18920b7446c4b87970a2fba2c2c0cb00de312408c8c7e884303c42f542dd80de31243ed8bef04670fbc11940cb989604ac625858518822664235806f189201c448b890b084225fc0658f3b18660b74111821d170e26ec62389b907b62c7405b952f12020eec3d792f088431614038891518820b440378c4912ce0b942108c47110a26ec2d98669170e191c619442185ca1614038890b13721084470c22d01420f6c1b1407193320b440388cc905ca380a210c46b11c2088c2104585933211ac0958229044e3cec199970703b221cc1ed8408866701b479d8584834703ac09ec6792cc104664ac806f18920f040be8119186604f461281a317de0f545ec80eb0cf233ac5c78fcd06b20fe417180a128464e9c79c82bb8be65c2a0d1cd5102fa0464619813d184a0f041ac882d0dda2d140d18d0d043209041ca8d1d1b0e298c81a8cd306660aea68ec17d06b201bc6248119186608bc5ec8d1d11b22bba6a8c1190cea30ca68ec17d023230cc09e8c25078201bc62485ad17b20f545f786750d0f0d6441686ed163a16b44d090150e62074c34384bb168a)) (q (ReplayFast.packedGroup 6 0x183c48f867b00261d4c3fc85028027040c07a801507c20fb44aa867b2e36019c009931f2cfd004e07a83e107da005433d81030c1e2554b8d806726ba50641b08923123e03bc3b281670fda463c24d83a30026031490f8645266d03d608180f5002a248c88b867b128a1ffcad142ed832a11fa0fac76306cd062669291e28207040c052412986c2254c7764103802a2a5c0818129167207d4a038c5100de09dc4a9818884ef31447738c4e83eb18ec00a41799656128c2134129802a2a5c2cc8015152e05ec081806f180a31344d9969918a1040e081806f20b2254c0bc8fa682071d9c00a8a9712b201bc1b08923124e04a413b831b02062ce45de8b5517ee07d491787011816083c1f38f09191e261c5408b0f090229b47d385c5111a2eac3638ca11fc20bb21f3c015107e3f4c09b410392b204a43b38015152e045408190591cb1040e4ac827706361d9c00a89b3020613f48f183e10ece00541b0892319ce24640798d3d06c6173c2a481ef0902262ca59970307290c6e9cb801484ef00549cb8267118604a43b38015152e25640378923124e09dc08a8feb1f4e39645d58ce71a4a03ca13bc84f0ece005454b867706c2248c0c48df503ea1f1c9358fcd01d610cc22e82031e0e4e9c03a418991862564037801506c2249c7d38bab1fa63bb4a5980f325ce2642094c015152e01bc0c4899b185a09dc00a8677211a2a5c3808129123203cc127831b17fe366c429431b849e1d9c00a836b1cf630ac7e9932706cd062600a8a970cee36f45ff8eb102f504a61b08eed1cf630aa00acb53002a004418d81890252130c600412983120f9c4918129176a254c5c98b8306c20f84b6a8743271e343c05b44c3802a12840bd418996a60c6c5c181ff094200540088bed1876130c1f08c012e26062461a44c38fda248c75143e787da45fc1f68b530636248c5c18d19002a004425081892a350c6e4918129176a254c5c98b53002a00445c1836118460f9c0f98d8d063653643b0899f09864a744ce8d832a35267e5a980150022308c1f3917f0637248c5a980150022308c1f38d8d03e612440948bb512a62e4c5c18361169e184c21882531dda0c6c0608657271e06bc4cf84e4976b04a45a9801500223e8c0088923247e41525d2d699186d2e4e30c916097072d4c97e8b82970f3f0c49f4b83974a00540088ab92a352db6012802707092d4e4ac80a49503248c3e38cfe91b70e7c60f48d98ade15ac5c1481f9e7a038a3cdc83b106a17646b4474386b20eec74d92f08cff193c33f85270f16564a360c7631e150eae5508351075508ee11d81e700123932346c3df06b243fc91496f48d0b1fd447d453b8eb21d4c4868bc329b20f7c54044d386a226b2267c2fb14bd12fe1ed8359076d0ef615a96e4834b325c4b793f281970ab479d409f8406088c64d8f3b107e4072037c06f1892027c33581a51186032c70d412188e24f9a065c3bd180601bc624809f0cd6032c612812107820f441e98bef0d0a2f621dec06f1892027c0658c2507230f1c18f430f9fee42820d2c121019601bc6238c490f363092090c06f18920c7c04f41198cf20f7c67540a9a74e038a04fc09f188630cc0658c2500de31240548c470f9e0c3c09081190dde06940378c49182a40741de41a58196482c61241219882311c09081a510e235e20d2c1211882311c6bc93a700de31240658c250cea21bc64b80e3034a43145f740e381e6478407141a580de31240d28d0d077906963e1819101da494425f412180de31246238675034a032c61288811e921bbc0518391110a1fcc7b885210c8e194486280f317de0904b7581dd07d204841dd439181960b9c16d839126e6346a1c8c94f1f5a10a2187c09f188601bc62480a9188e30cc187883f072221fc4368c4b000231121c8cc33013e02a46238c4300de31240658c250cea4e9c1c8917b17de03cc1e884cf09a6300c7e688da89a701bc9e58c48899f01bc62484cf18850c3e2928c4300de31240658c25061e4e9c8bd891901e61e4c267c22107790c3e2928c430cea032c0378379061e133c3c9890d12361d643ab868d08462aa497844cf819630940378c4904520ef69e58c02861f0de45f78525019630946f49111297224641148c452d2e300c1878c4a86f31ff436040a9986619d42fc80a918821fd4292856306f235645f7839100924e9c5b2887722210de60d28c930233134c62540a9834a30cc6498c4b023201bc624809f1e66310a04fcc330cea06940378c490c76027c2fc8c930fd25b1c62580e5023202a47fd8bd90f8a0fa4a2d40a9813e06946198c9318960464037863b1882312484d8bee813f30cc31d8c41019630940378c490a7602a404f8bee815319d437780a3019630943f8824906f230540548c0311de51441ee84ce86f309243f886750dde028c49281a501960de49f48f710a4217ccb758f7528990de63f88723129e032c0d286ef077a0de44be43bd84921fc433a80a3124a023c2f6961f077a1cccb638801271a25221bcc2490fe219d405189250c7606940658d6916020b6c58195d70e863dc4442806d02ba3f8415a83788e875bac359910d17691c8e23087348a7701bc624863b11b21c8a0d2c0cb184a01bc62493110a762d4c3a18119034a310c3f4881f18823fec04f8bd917de3ebcadc940e9553037c0438402903f) (ReplayFast.packedGroup 6 0xa249f48c6886571c043364325864a0caa0ffc14d03fd20163ef8824868712441a141c58bae20120d5c1c5035519fe0359536875318fc33f43a387460ea2000c84300012a9e48a8ce492af246c659453b8eae14ea388c067154d1a26344871092ab1a244ab46fb8d121bea361c689236905ae344816a8c331a2430c458b8d12162a2c7c6890b1d01be361806e8d771aec03746bf8d7e01ba0b1c16300dd059e0b3806e8b07160c03746e38dc601ba373c6e700dd1bae375806e8d5b1ab4037415982b201ba0afc15f00dd05960b2806e8d731ae403746af8d5e01ba372c6e500dd15f62be806e8dd31ba4037470f8e1e01ba386c70d00dd1b86370806e8dbf1b7c03746dd8dba01ba36dc6db00dd161e2c3806e8af315e403745898b1201ba2c0c58100dd25469dc806e8c1f183c037494d929a01ba45ec95500dd21564a8806e8cdb1814336479b92a61e6a412c86110490b3e21a8854804f009c167450ba4b2142a1a1c3e5068511263af88bc805300a422442079122081a54bc5b5152d201634195888e07110c402468787de1a1a2ddc67d0b7506ae38181aa99f3101470a42858fd20a121a4c4bd069133ae1f18ee487130f941c44b8f932e5c3a4fdc9951c1d1be69d1869e8d93253c9b540798cea01e233fc6f90cfd0eb62ff86c887530ea41d6449f8626127a2a7c3f1171d0096012854e9003039440040338fea00ca2d0c0e525c5144e2d08512938f271c2ac410f821e27ea1ffc3df07fd339e3ad972699cb2464b1c4b5f804e2d7a669c99921e52cbe0148b2e99671d4cb134cab8d0654e2646c06b250d2c7e0148b1e98e74f6c3f04c71aa4a1a7a636c49726c914ee1af853a83fb57a40fe41d58cfa07522f7c7e90bdd05b63f8816c84d30f741344c6986c235a2632c3db28f53186457955285471d4c151418f80b6063a62dc7e3265507e63ac81f8846326641184c53924a4d82625c8af278931261ee9692988f19d47b8401792a6005a622c7e328492aae33a8aaa95d719e45754c438eb25022197c493065d31060358ef48e271d6c38947a992a61ea2360c9530d811f5e1fa87d681370ad404d4bb3976617d25dbcbb70c21132643684c8987b1d646694c33ad6a1d92617d6490fd90b361668610984b4e4c34f4c1fa4fa236a301c6030d3d3056a0887e0981b4b5c34f430998e21a02148cc730cf505ee0d896cc824f0c243ff4095a0222ffc1e68bd5185a30343418c03059a02540728c2d0f9e305428b9606812b40445ff83cd17aa30b460682450d06012460182cd0f9e0f0404a83b5076e243448791f31846054c5be82890dde238c09380e90a2e01e4ae894d8812b12041828291012a05ea60acc2d0f9e581c0a990170dde2df2606cc03059a30ac3a382eb0f9e2ffc6068ec7159a31dc8fd8f6b21de06a4329902914bd303660182cd18ee30ac60182cd0caa3daa601cbff079a2f5480883c117df0124341814517dd2fe6a2c8bb497df09240248be2977b01243f88bbc8d7b1af40374be386ca1fc4a148bbd28d237c2362c6c500dd2f6612083b49787200cadb8049028a17e47d78995003e17742ed88f720ca4f4c39888631c052ef612483651a46199495e8f4e976b1fac12489252912373c5d3c91b28b52e4e607869f078e30c25c1c6111ed61f82007c00f223d2aa60078aa896e7003cac84b71801e2e9a26cc00f09b10136007804c9243003c49046a7801e1a9a4e8c00f13a12d66007916296a7003c78845d3801e174a59cc00f2b7d2ae600796c08763003c1d84aa5801e593a54bc00f26c51a4e0078692952b003c99e4751801e1d42540c00f19190256007809493d3003c9af49b3801e542a4d1c00f2a9d267e0079478933b003c8c6499b801e58c24c8c00f2ad125960079512928b003c9964927801e4742091c00f0245248e0078fd690a7003c81d4403801e100a403c00f13451ffe0078bf88ff3003c5ac47ed801e30ba3f0c00f18c11d960078c648d3f003c6344681801e30f233dc00f181919de0078be28c23003c62d45f5801e314a2e7c00f100d16d60078c6c8b331f2c8f940af925e39bc1e38c04815b404c30280af015a28cc51e86968ad34f5ca7045678c0a4d52281c8032b6113f640180490d064c0a261c14b13910fde0078c6918c2314c9af8e7287db003c6348c6127c2314a1f3c5f30ab90f86007957718c10e7e1a888d886cf0da454a414f801e2d6460f8c61029e052c46c431b8bea587216bc67d0a050a7e124892506ca1d4c9a9427f92ca1392007d169001d07fe3a2856682d3019c0738fd4822b20745b9881a814b246c4f4401392963bb2008c14d0825003e052801102d2003c0098c0125be1a04052801112b2248c3f083f72a35004e00780a5002205a46118ab90229003e052801102d2004c1cf8c2317da003c600856914ca412c552400f814a05a44ac800f03fe1a7a007c169014a00446118013073e1214007817a82d3248c91f939702d105ee6c5806e82d309fc33b8013073e02944ac892302f62dc44a28b7d090a261c37e816909f905ee1f0827f014a004c1cf8fa12a2e05ec5b883c119662f9c5ff8c05090a0fca0bdc0a512b205ec72c427f8c761662081c1f105ad03d613f840881df184414f40838c0a560c33040158b6a16a441b4013802a040c00986db0105004e07a941902060d844aa80151246))) (q (q (ReplayFast.packedGroup 6 0xecc33b894f11b6253448589170bea268430284cb2bd233fc34487ff03a606f46cb83b90cf60f041a690cd041e28fc1be8eb90866398434044cb8cee253c46d89a10be2107c2ef833f161a1ffcb83897f0cf610cc866820f0792371a1d9c94f11b6253448589170dfa26844dc81db07ca3cbc33d8cd329460d346bd801f202a2e3c33483b901f2020a143cb13122626842fc87f5232624041438d7a80431fd441f89a1099a0084265801f066e0eca266c5f10bbe23da265c9a1285a0be2010c9a10ea627bc49286d703a606f46a78b09004219243c74021849200821a2c9a11bb100664d0883f06c212446b88a95003222f41a28dcd0bd610a40af84cb00da0cf415282a90b4a007c4a885df0bb21aea265c49106c222f41a284290bd6268403585f70c860ae46368f7b24850d1645e849106c24fc4636879308622d3c2fb89a107720efc26584cd1bfa23d439b422b93420d1200cc83f1ae22a5400c93f1045631b6486919284570d844d0822b199e1fdc19f8c6d28bd37f619b831111f908ae9f889a104560cdc3fa8de484574fc42fb89a11bfa1cdc0e984d1045537f69f8849106c2268447a84cb1b1a3f7c0de8df18fbe27ba47ac5f71bca23f420f87df11811e4e9f885f708ae12441b089a10c860ae40fb8363077e133408481bd0e6d190e19b830d11f9006641f8d71152a37c42488361003217ac2148643067e0cf419b8b2b1ef2442a321c4911342138c26f81d903a60f8c3618b2b0c8624348854019907e35c454a84911342242c00c84e303b2074c32186c3084e0aa46fe46438922268427181d303b208ac865809106c24be418683bf084e05ac05f422b9342007c3fa8fb28033242c41f8d71152a37c42488361067e0cf419b801904560ae4850842704a6490a00cce0703b20cdc4898df10922382400f8157084e065c08180190f1e1e4c32188f49c1326842f882ef0bbe0be2703c33d1bfb244c6fad19300d937c6248836113420f6c22a8c95136a138426f8397045208840e98337057236ec21388bd02d602e26f0c6dd0dc256ec6f04de981e23b042a94de193423ecc48084c725a9376e4d0870f1bb3074c9ff4dd38be21c3439b4dcd917a05943878c6b8856247435f4a598dbe407240ace09003d20462fc8ee28d37056435e44ff89fe31aa02cc5ff00b21b340a5881114ae2abc20b88150d3520462ff90b9141a1d3c409881115ca2962208ca5708211c164a686df12e91046208840f029a052c407829b1392263438289d491eb268419e88f5274e3ff40ec873a9b97464c8de949690bf0da445e801f19c61c5c42f4dc992a21aea6e0c92504925a7a458c7531675091e3f287531162091c19a87bf11f614f43c6431b8fee22f4480945f11f20c4c18684270852057c48d831a9b7f0cecb174dbda846093463741f1a1421f7ca2281f119c601b40ab84269b6f1d6479440ef85ee03ba28fc7570a3e1e326d7c60f2b1d1bae57691fa8dd31bac3744dab9cfa236a573d3e92531217e0b3843080b30164573885e9b5325345bc4d8f8dfa2e0a6c3c5650d7536165369342931f263c54847c9892210a40f9908909be3dec3e446e98dd201b26c1d6e7221a040a6c0c08d0206025a583c46125da2c1c078839707360f748ba4d7988060eda56acad5130935c64cb94e69adf25344bb89750dd234e26b4c91712e9359e1e486769abb39f43f64d598a4243fa69fc4850fc247ec3084b798d762de40374d3d9e8e3c74a7686be9a531d7c3ae80de9a4719f46d44d198cf60f044938bb50ffd1a6644f88a1101a1a640a68d1582962dfa008c80f00222b52688cead11b5343e296850d09b521063f08765108217d257fcaff18752d961b180c107752d463af875d06b20f7ca6c94290149210e3f088430ec9280609b8ece91971d1c95694a890ef21dc7448a0090ef2d945a888771195341e3c687930ffa2caa67fc3e3067e35f49bf84e499cb0dac1e68c1f00062f92659c5ff24464aa2601cdc11a0d27ee1a69338814b1d4c05245478fd20d645e1892507760edc9ea83a303761d4c3ae9099003e47041cb849b0a8e27ec43c9170978724943af824f26a51676466859d11a527ee1ee94a1053e151c9d8806d111211cc39a42178fda19a4617866f0bf22f5402485630a42085c03681d701d2153210bc03b0a6e01242fc96c706763364172821711f6037c6cf94588cdb253470b4095a022300c6148bff079a2f5404a866d0782200c024803b0d0617e42b193030bba14cc7f88bc327a6142465989fb19ca16ec9d38ed299cb30bc611940d09b527ee341804913f6158a659cbd50bf21a0c02488030ac61c044fdc9fb185e3294036892b0a461f2c6134ca583ae1b8439949fb8d0616ec36d8ed2904b253433c860f13f519b6295803a812b2ffc1e68bd52022300c1e0866d012a1a0c0248145003e30a461687cf194a142465988250a4a581a412cc29185a1f3c6138ce5104a5a643864ce5ad32161ca008e33185532ce2848c29185a1f3c2fd86052c0e1b6c3868525184e431c5be8f1b129a210435d8587185532962f68c29185a1f3c2ad85630a6617547f887fd104a17ec30296070db6191a412cc29184e1cfc61687cf16fa2c2c5669029182224acb4c894f185e183c36d86ba8cdb300c616866d0caa57f2336cc0318ee30a2144c6830092156c65285f30bda) (ReplayFast.packedGroup 6 0x1cc54a8011027e0b8c43b86810d3e023408183311d1a088419ac951033b1b2c0ce4331811e11dc23f8361150256a209fcedf05c61f7c3a9892504de023c78e813f0a3a13dc0368c7d0f82061c96392e912aa1c3c35e413f85c63b7c1378917122a1f7c3a985f9232620e4036818d0b4208847428db7178614fc2a1840319e204fa18ac38d077109be3ef8753036324941374073802220fc4ca897f00e61a0483081b103f311c44c941b1907e01cc3409061129a0064008899512fe4b4430287ed11b6121421988770cf60d343f087f90bea2d644238849141a1042039c011107e265403985ff035f25344ba4073802220fc4ca897f003201cc23182e308e20b7c46d91650cf617d45ac813b1e061ffa09dd23d0fd901ce2fc883f002226546b4892500e623f448094590f5e5bac39b81bf265d01ce41f8019132a00444bf807302760cd400f81af037e06f4a0741af8e6e06bc0d8940e827720fc00c89950fd25072096c7370e62513409d812c80e702442f888af11fa23dc16f87eb0681004641f801100e6265463080730dbe00643f6800f0e0226240f2d2d111b501ce00885f1003220fc54a8073012222bc3a987df177623ec64f834080e7006454a8011001e0794393872f0fc218443a3800f0d3e212c4268019152a00442f885b90d8e1fb43fc883f10ee1fd43408b39038e0d8465681f90dba16c445e80730cf6261424084891efe0c542a691a10ced0c5645e85b901221fb43fc883f04ae570c4ea88fb0bfa2e6c2ee80d5127a1562039c6c70452117403995190a12031c2fe863683f31b1c59c86810fea16e404880590bfe28340fc8033068223ec2ee85610ab2012c29182dd87be45ca0fcc69f0fda39f433d8e2f06a20d3c4c18985162e1c1c2438adf01de01342b7882283cb17c4048883f16720d843fa8fb31f4e16c445e95111c82570a0e3cb150dd506ae3ef9453214106763f0868100321fb40bd869e80b301ac03386fa8023116c00880590d3e1a0436380190fda1f840bd86dd0b62067471789611aea19ec219835911b608a454088bd2a320e549a0918e833b00643f687e10d3e05ec0ce87090e1617f458a8b0f195a06ac46d8b391016003c86687530fbe46f433d41ab8bfa1fe441f8361150222f48c78165003e0bac15289d518d22e6c17192e90cf603546998636833b3ab446d8361150222f48c78165003e0a941988983111a0c54007417b8bfa1fe438080d7089e2e6c0a8c2ff038d035e3808fa712c2361458740598ece1a042fe86c700321fb446187e10ff225644ca86df1e761bd489482bf11b61c0424280d70cf610d41a6805902a20eb44098ab314b6103a06bce170452244c3fa8ce08023116c34085fd0d8e00643f687e10ff22a542fa8b590dbe3cec42388490e02054496888db090a0d341aa8353131a203c450889f0d322abc5598cad14b6035c20980110985035e2fe8439086e27345978a1f13ce18dc0d580d682a3283455786970d2a0524406898d0902121446d8361129e463a05fc8c105f1008661e81f90805006638a8021134202fc9ff817b107e268405f897f152a074c0ed801911b637c40a88497098a1fd4a2f415183b6076430d81510cf60f6c1ac839518de08841fc92ef084640f48c941518fc218443a381db0cee26844bf869f08823fcc3ff85fd076502fe0bd8021134220fc36381510dbe3cec37a85ff067a169432d81d303b61cb433b82dd28b21c6426f83c107c60f6c3ff867b01a61fd42fa820f033a0d2c1a688db160a394c0f286c302d60a9412980bf13551c6644681cc8cb7054479d833d0dbe17fc363817b004226843f084e31cd6139c24895e90cf60f9446d85f10e3219dc39c861101a619a43a390cd298d16964d089011f661cb42d241518d8e05ec30d89a1107e2a5434f81510e321d4c3ef89ef2bd2074c27184e1067a0f041f283db0b6219dc33d80d3133a1c048d090c9158a2a4446d852b14da0d84742896b02922f2a2d8c6dd0dc201b20a8c611152a186c01089a10fc220fc2fc87f505f254ac4808337133a2304a958677111a20fc7f985f90e8e1a7c425884d0d8e1fe42dc85dd138e16c4284816f0dc23a545cd89cb0e022a444ff8a4114da263497d80ad12d629440a844cb8ac2177498143b381a60f244fd417b8042268441f83b30be21e4c2658737152a54ac0bd84d11a72379c32d95ab0bb216da3c9c83f076606542d887f52ada2a522d8c5f113423ecc47b833f067a177403685b1138d1c662f889a1107e22bc58688f70fbe2a521d9c0210fc220fc1d9873d16b21d1c3088719032a1f7c850891123c91c663ef89a11bb227ba1d9c7150bfa0eca38ac6810e2a116e377845a8e2b1a0401095008c87074ca2c445b90ee2a521d9c021107e0ecc33d846b163a508c54a845b0997268439b84d11dc5116e4d085b11dbe1fd46f288f7066e23021d9c433004220fc1d988db27e2116c54a822b0ffe54ac33b801901a60f2436385b123422a6c3fa8a492cda1e521d9c36b086657a401089a1107e10141a690cd152228fc1d98a95099619dc0ed83e5283e528c19e801f08fa04145ca81c0899723148cb87f70ffd0ece21989a11a7217dc379873703b63fcc33b91970ffd00864d0883f00422a545ac83b3099626844bf8f3b0e321c54586833d26a11696af484e2899734e437989748767)) (q (ReplayFast.packedGroup 6 0x13ee44b8dee881f1d6c459840e89f31bf435d44c3898620ca26dc99911ae25fc19c8f3a898b215441987a90987160403644978092200c04082e505250c560ed83151101104e4fe9108862b266420988850b5e0c5223bc15f24a2065c4a880db0b1201ba217c9510d7d104e19c82e711ad104602487fd0bda1a0c7d5900d1f15103e2c38832877316c44a883798b0e0cd638686ba866311bc67b431593323cec39d431182be01ba182c7d10f9e1ffa181cfa706031b6c307917a85b70dac1e58126838f5a5c48a8b1281735b2cb4b80b92d9645ea05cc7fd2d9619d49cd96cb0cea443c06387ef1226246c3ab80b9060a4e9c1bc82db05ce20fc2178301060618ec6338c591816071ca9f4301862224b43e7830086231f843b28e7b0e021b6a182c3c10fde1d5cb658675221e108c48d890d0c764a4c1dc42d792560a4471c82d717b90c0e3fe96cb0a4a2e5c63a891b14c6193c9e18886860318ec10f82df976e24ba16bc3cd18ee2f8210fc7fd0c76012416b41c7869a236c0d7cc7f18390046008884110861a7c0d7868117565a5c7d3860e836b042458441af8fc20044421869f036a18440d78ff9129906be008884110861a7c3f08765035e06d40e38a8111b62c4c10f87ec838f20fc008884110861a7c3f08765035e06d458987ed116e071c36f897d043e236c9f48a5908c609d629185f30b6e15f413a8d0712321d64a69817a84eb0d84218816502ce007c6219594843f18444478e7c838f00443f08765036a18444478fa6836b20fc008884110861a7c0d78753124a1f8c7778b110f1e14242918519175614ac07281b5038e087c4a68951123d087e30d870116722664af48d7b0d8e3cec26d954303b626720e3cdb7044225920dac0e5129e563c54093e912fa10ac6c086df0dea1b0c06141af80222eac42088430d3e06bc2f681b51f4e1b7a0dac8db107e4a649f485230d923e9c2bc41af80222eac421869f108206bc5898d5c835f3e9c4a6419d8e02478a0acc6cd0296263c31840d78dbe25346e44073879e0f243f697070cf50086ace87e0802301cc6c780730fc220fc00c80110042035c0ac87ed001e067443b86810ffe39f430887470bf21fd40da852b0a5e271c28c91fb11b61a7c42687f9090e12244ea8b9b035e3e9c0ef817a836b1fe4308869f109a212c0e38dad046e06d48fd41c7959e43bc0e341b58912121c34f884d0e8e1fe40d78b9b21de27520d7c48911b61a7c5ce8fa713062c5c45e870915be1aec07786b4833b20fc59c87f71f4e22f435d8db709f205ee45e81670d7d05ce54985f90fea05ca0acc7ed132a44a44ba88db001e2534097c4851f79035e0088019107e2a544ca897f01ae0244097812d8bbe04b2097c5f1011e265439b87310d06513206bc073107e006454a8995002225fc06b88c1025b17e447e88f705be200c1a040d7952a20fc0088019011a26544bf85f928ca04b447e831101ad04b64ca85f928ca02344bf830301af04b43448995035d0086008883f017e2a54010883f1232442c41f8019002201cc3f080bf0d3e213442580d7001e18440978fa712a104be10187ed03be086c11087ff0cf627a4493812f027f21dc340412f8b721d1c3fc81c714862b3c1c2879f0a5a009206bc5f10b72024405f869f001e1f8448c86110fda1fe43e3878f0f1a080c27d80d7018251146db8221068219ec47d85df10ee464c340806d038e290c47686770d063b4a06bc9190f8e1e3c048891d121e035c51481ef04ea25446ce83b881af24744878556817f2454810402180e6003c00c883f017e2654010801f1c821fd448e8915121e24643c781031aba236c6c094b105c60c54198402180420c1418985f90d09008648e890f123217e43fa878d09f6035c47d830106060efc1db80c100421a0c097930281af2474487830d06220efc1db80c100421a0c09784ca817f01cc41f80bf0bf21fd46a982f880e700643f08073152a1a7c3a987df082205648de821f13d204fc2fd80f312a21a0436580d6827f01cc54a841102b2087c11287530fbe46f4033883f0032104c047869f00223b7c78e81b50d0204fc0ce870e827f20fc00c801100e62a543ef84110ea6104c0ac8067237a089410f869f027e0234081808f1dbe3c740da86810ffe19ec493820302f631a435d96b311b505ee41f8019002201cc54a87df08221d4c209815900ce46f4112821f0fda1a7c0478edf1e3a06d43ff867b124e080c3f0817b11b625542428cef0d7a28fc0a48a532a8906d60478753124a147c072803d123e06d419a80c50d7a2aa44aa8a8107710cd60b1816112a906d638781b90dae05e44aa415980e62a5443b883f00e62a5400c87530fbe104420984371dbe17e4492801102b224740da87b92dd614fc20786d70e6506d63408073152a1f7c34f8e850669056641f801900e62a543a987df0822104c04787ed0d3e04fc0468103086e3b7c78e892500221f840da8c7d0f823a149638e8d02f6255438786bd02b25c040b1417b8d0222f4365817a836b023c78e89250f7213dc072891f08b612740da842688b7255438786bd02b24d340db83be886f1d4c3ef8413011a2cec5944413a8b22cec629801f0be25bfc47d441180e635ac54a41b5836a0efa09fc073152a20fc09f90a0881f249429e87b9077e14fc678413f80e62a54137883f0032) (q (ReplayFast.packedGroup 6 0x4c47448b5b24ba01b49f685f303de40cc09281c51c9504c633a86ef023a1494328863b01d203cc03b931f0322452409841b58fda1d94308920b11b504c60ce860e823b0474074860f0e021fb4688811d01d203cc437860e823b03a4079860f121e2464377811d026219d438085830f061c04051824f130622345ab87ad1b16150443c413181d201dc079890f026204ca08ec0e9023a03cc307890f12321bbc3808d25036907761f48bbc836b1c0433a91e3049e028c2e68fa70ca22234278411d81d203cc30786ef0cea028c03b87011a4a0472099c13318f62ecc497411d823a478a098c3c10dca404208ec01d121e24641278b6508061fc46e0808d093606d2074c077023a1bbc33a86470a2e238c051813101d2037c03c81dd1296004c6dc8c970ec60aac23a854904010776377867500ee04740ee44f19d0e15043d641318262160c00983eb8e021e0a099cc0b17c25b1471c413191c601dc8a586ef129a1bdc35f8eed0dfa1e0a08ec6ef0cea191c28b852111c65a5c051894f27d225f440f84f101d2037c424883907d6047404b82e505c217b438686bb0e6613fc09981310ac242042e7481f8c8e145c290881f229620e243cc481193121be3808fa71a4a2eaa426c7532b1d212e0af8d6c8b9b1c048f185cd1b152126694958e823b253c4be811d18d10f1e1e3809489e332a44a58d23199a4faa0eec58303b9062e2fc911b0e76062c0c684f10c9520e64a793e906d20fac8ce897c904703cc3808d24903f452c411819108c64c7c40f48239b724944033881e8def1bbc4a6860f0c8e238c8a5863e8b1f3eec3f044718c7e193a0d2c0ef19b901de03b90ff0dee068c0d2438f841a3d520fbc3dd117106961ac807721fe1bdc23984710a4219d403c80ab132606945a2865112323f8470b886f071e2d9412781f70a910ea62428c1c83bb183c1d4864a834b43fc37b847308e2148433a80790be62d14307911b003a25bc2db858f0bae023c0ee8c4680ef1bbc03b8db901da252c4be886322920694411867511de343438dcb7312590aa65c88cda80ef01dc154463f80de3d1c35f42a98dde19d431f88ef0c96194448a90050a42385c73c4097929e0aa453580970d8501de377867500ee0ea441c858287532534307812196f234f432340778dde03b40d28823129e407496883a900ee048413845838b0630ac7738c2c8b071c046c58ead2b3e3b9c60e4425803a3bc40b5808d1f26025a19ac58306690ea68cd83a8834b1c6c0d290ff1d6e25c40d1852108c225bc239847112960d64212867500f202ac477865112322a9c1c78b65215e093c2a441a58e36252c75b86ef084a19d44be8db922921d9447796bd10de03b400e87631a1a183c0d291751f4e5a644468611107a2e442c5471b8dde1fb40fc871b08e211cc03c860f108f2eac7d3471b8eca1f8431f871b1cfe236a38dc5f517561f843b2894f0e3604843ff93911f76146e578848115b62b2c9764121929e0d641ee81212bb608641cb835f0aa636040b5851a90832d14036463f8c7e5a5a0fcce1703f220e670b89151cc221ec43c89b090573f84a05839a87470d647a7942905a61fc41d1482390561bbc0d1882b00d601a441183c11902204c03c482b90460d641e090ff1a120e5c1ca80ed00da088c6404813921e204a411c7ed10461ffc1e786771f9a03ac684867d05c643fc79e966090470d641e081211e7a20ac487882290570f040908f3d06b2204c411c82301da01e2411c3971ab2193a409c0f304b21b9612083628a3703b430786e5129a11844f08a5912f20d7c03685ab0a3651cc35d480fa166492ca0f480d83522ea2405c24f06c51036035807887d722140368f3d0c9606444be4313920e103434b430d901200443fc881b07d62072174c6810bfe202400887f9141228344c68adf155e123440e81150d9a280a039c0730c221fa42fc82e911b63cec43d86df132a240447b833d111a04bc3f642e99e7621ec4ca966280e71b7c3cb889900e64b443f6812f11b501ce30887ef0cee202400885f905d201cc6d8959d05dd01ce11887ff132a5c1c4bf8d71050e01cc33d843311b64a342fa42e98c221fbc118804b0ffe17e44ca8899101200443a387f90dbe1bbc79d956d161a1bd4340833d10f650b42ff8901050e1f1c2fa880b0e52203446082eb06260c34174820319d22afc6768cd11416347c8d5881b0832226c1a584ef1056394c46d480d8bea1a042ff8899101200443a387f90b7217742ad85091c1a3fa488084e902d62afc6768cd1047246ac20c882b160a236a405c1cd09c51fbe85981db07ca334a3d7c9990de60aea3c9c517194d1d664a6897512f20b9c35d86bf198e4352397c5870d751c9e00e8fe719be01a42c547198eaa1d8c5d047158dba16c4a11833d10ce0854273428b90060a2a1afc35f2806021a375d4e5123a57ca364c8550b0220ea35ac8bd08aa103c04984c7003e059475346ad82be1a647f381668d3321542c4876110651a1642d82110eed196e3af8efa82a7054c05c44db9332136cab68cfd2e1517ee156957f098e1ab454145a58b0e131a10dc21b048607d219cc33908ae0ab4a5245598eaa076c28f84c70aae115c4d3455792a6076c2d8853f0b024fc423b806c8a7f254caf09255003e254438786ba8a3f254c2c3871124aa0ee228ed3f106cd) (ReplayFast.packedGroup 6 0x38142a2873303865baca7e84b30406299c511826a810b005c03b80851092476c03b93d91cfa47d460e4085813e01dc0428c350efe31343ad8c4d111a0a248f9408580ee02142bd8c2c810b02142da807723e644ca042c09f0eb622340428289a4c62dca042c07728fe47cc042427d81d20774808411b9296325c261806b2b25021603b8c7b07a20f4c5f681dd17ad005e00b811b084a02120f0c6810bfa26742e641458fda0f1449381e10ced021633d80770d0217f42fa87650fda1fe404f8fa708ca16d4308873f010a0f041e289270cee1ffc3418049028a0a242dc8709197e14bc540801f15a609f451a90f68513027c7d383c10d0601240a282eb124e11942da86df1696252c03b83ab159a37746e8852b046a368c14481df08f2254406b806f06221c340b38c970ec243ea1d5cb4b1f4e20241d542eb8d061b7c4a582eb1ab6007c37e85ed0b0e329439780d7192e0ef21d5d217075502167d384650c221fe4404873f16963e9c2fe8983242e36644ea89d907562b345788ddd211e19542698a0b152228fc85680848757287c53989d90e7e17f46d98ed114e20eac269850d140e1dd42cb8574884b14c408dc0170eca027c4468893112a225c308875b08ca5a5479d811a8787249c93187fe83c307743ff411b8e0218443ad80770d0217f42fa87650fda2ec46c5893f00fe27542408a1d13860d84437892524c619ec5b987ff0646083c1e1811b144207841358045046a042c6bc411b8ff236cc6da8ed1120629ec843804c802f109400b867f084a47d408d45418b0216da212c11b00ee30d42128017802e14c62a0809e802f046c00b853123ea19fa298c077186a109660083c718f5005e08d8893013e01dc29880170b06109462645838236027c298835b0b06407479d8d9d1f2d160e03b8c9708c20d6c63d83c1072e039c6c58481160d10963ad80cb12da362c240886e823701dc61d866b0236109460545419f4e14c6230894b0dbe29642988db91052057cb73411b80ee30ec8f987c7023616d2298c46106b6252c36f8a591b7221c40af8825221a3e74386801e813f027c03b85830d5614c437b85408a6352eca3f85990a61160e04f8583068e2ce41a38f890e463f8caf3866b18ed1c8e1a3807727b1160e04f85830d571fb45d58daa8b07027c03b85830d561bde3ea8c27218639f460b46aba9761666448892d2c0e0f441e995fb1cfa07745e94583813e01dc6168c3b183a0ea48f987c716e659542c1458f985a0f041e98bef17c1160e6e787352896261c2c18913123211cc9a686fd0dbe1afa11dc7411935046e3918b72813f027c03b811b002226dc1e38aff063e0042103c70102a1046e202811b1e4216d429887ed0fc21d9434085f50cf6081c3f085fd0eca2eac308817f0ff23e9c5a59217143e01fc4ec8a73143a163c56683b11b4608ec87e8adc8b1f36cc5388fe90a1a134a298c5b50b1d046e20285990fda1f843b28681175617d45ac867b040e1ffc08d81dd133900a63f68cad1486077433b80d3078a47143b8802882371ffc2fe87650fda1fe47dd92171b322d2c24089d51f82503c0ee853113860f0407c86770a1a011c069811a8a631e5c7dd92171b3212044ec940f14fa134c07c853129d116662a08599186a19fe28d8c048b331f542c7d1f30ded150661d8c0b0a3719ac212c3c7125d027e03b8425013e1fb400887e10eca2eac2fa86110a361ffc2a08fa714b115067a480970a81146e7dd851b126d15067a485411e4a163c10c91e31f4e1e0a2c7c46106b6253c2c7454188c20d6c4a782e50a8219fa2c7d2ab0a830e541fa8540813f10942da80772c0e163c1a385b51e42166424092ed052a47cc2308c39186a221c66e95db013e2b722ccc5b50d55027e789809e8b1f30ec628859918b11096230835b00ee20e43b2858f09024bb4a288424907301dc41c8849985a309c2bdcc2f137510968ba857b0729025e230835b129e3cec36f93c3012e109406e8540907301dc424883916e647cc443d0c517d9212603b8c3b107220f65b991f290731fc439140cb86b6118480e80cb0f3511963ad894b0dbe212441c870f0e1a5a54261801f08ca057c159910d107a16241b4487982be01b2437c36108c22c1c9148db8907322d4459884b107102160428b2690971c3c00f48498dbe1d6c41c9695104920e645a88b3003e059435e8581104e2b9a261c94b192e130a412c6df104a16042c493e900da05ec0af9250904b337c06b481f8eaa21a428f86df0f2614fc2c093e88f27253436f897c8f071bf406b46f798021ab61e3892c8c1b253c6b6896f02be31aa2e7c94f109a25441b086df225235b44b7815f0856392c3868b910d79173659986768b7b212c52c45618baa1af20d2ce7b1f7622442de81a90349152661c8ee71875150676080f11de105ee4a8817a8367223429581b289e3121421a834d28360c5c67d88fa89a70d3c26941158ff200443f0888f022910fe1a6860d15ca28b421f89cc89df14ac44544758b121e4a155cab5113e206a0e2c00709de2ad20c5c58100de04c635681652ddd04b631f8646823b452c5e492f680ef01dc08e88250cf226543778c930bf21cec0eb81d11b621a2473080910259047603b89950dde19d40c540e9812a0f4ca5540778dde01dc33a80a301d22464487891501e6047429286512842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393202fcbc312a101064a7846112ed003603b800d012a1fb434080bf00be17d4175809f1296385c33d88db090a184443189950bfa01043ff81df036902fe04a87ed001a26543f08073017e19a4083800f013e236c5cc8988820f02fc04a800d0fc201cc03b8669132a26742fc87e90e7607440eb94591b6223da05fc095001a01dc34087ed013e236c05f800f025e1f840078073002219b433d834d0c221d1c24290b114ae2b744c6954510361bf40a485650d7902fe04a809f11b61f84083813b012a1fb403b86810bfe12140068073132a1c0405f85f510e645944bf82e319f610da05fc34d0fda121405f8cb9131a06cc3ff413b812a003433d8e1703ee027c08388db0fc201cc4ca813b12fe43fc3f4876a82771c0470b81f7122605f45ac80770d0224943f684850fc226546d8816f02762a7c2598f8c827717fc56d8a7106a60d5418685f90fd222349164107812a236c04a800d132a1f84039894d2a0617d45ac866d0cf601dc34081070bfa04ec3ff40bf8e8204ea057cdb31a4e29c4642877a812b003405f829f0cd6003405f805f1296385c16680af184e30a404a952c815f003405f82cd00be252c70b80ae859b003417580be853f017c4a58e1700ee30041e38c35053e3ccc61b429f80ee017c61a894b1c2e3004a50960e80bf218c4ca805f0e0909d66da93fd14e1032e1a88b2f190a1de205fc00d132a02fc439870501964b4413a41ab87a23f42065c07703561f7c4ca88730ea63b7c6a3817d122e0fac49740bf813e02fc06582758e022af20f6d4d71f4d05a62ff86cd2ae502fe04f80cb017d02be49780af059902fe00689950dbe19b414f894d157a1bf43ac8951017e07b400e8db1030e063435e8dd30b19032e00680cb25a201dc0b483ab184630ac6138bff1822025461785ff0e820d34380802b24f232e45f580d30a5609d21d5c0cb25a20eac212831f07822fbc07443ab80ee0eaa0b4c00d0196249403b83591c2e244c0fb84631856309c6178beb02d2120401583c11902312c6ab4169984e003470b81f717d61f64380874100ee308c2ff8913124a265401583c1190205a46d8849f1cba2a7c23944b388ca263224fc5090bf21fa42a388f70f72271a239c98d08ca197a231c07725a2385c0fb8463090a2fa41e8892088cb14ac4468ff488c7362c06541f78fd607da065c66d00ee041c80880cb17d6309c617802a81974b4408380cb0cda1096808831e820f1fac2fc8106819719b44ca8077186a304c6008ead1dae4f6437e8bed111a032a1f5c3c101d24044a14810517f10ef6aa88b3a83bf1c044c6888d0bf2200c47b405f9296385c431899500ee4b443aa8d0112ea017c79b81df1e750bae4a5886311521d6c41a805f932a017c45d8fec85631d043b48c7318350a7e79b8d7684eb00ec5ea423da70230120efc2e32dc620ecb41858a836b265436f805e82fb05f465141ab90e62654334899d0bf20be40d594591e76169a083c995129a1b7c4bc89751b6206346e987370e1e041a0adc1650e1e1afa065c7eb0dbe1d64487865b12a1027e968800c802f15bc02640138d863dca006c01703be027c0658013036a005c04f81df0196004c00683c721d642d2006c0130eaa21a44a583c1001a320434680690de617cc29192d90b6e4a742bf94d9076a127c36c40cb8d56032c0ad83c7068e42d20adc0cb00ee0034640853b0d1a21f429186a72c0e0f44b84400d8ffa4514113920304d2064485489131ada0032065c3c10fc61d4c14f901119025be4346806919ed027e0ef8017013e21a43aa82b10196049c80889270cf5027e00b809f03be005c0ad88b7047a0b341e38c0b1b8a1c0413a423d86c2253c1e0846105d60e5c1ca8c8101ce360c1108d810d4a05ac2de415b86c20f043f1829f17864044640815b0be60b720efc017047a1fb43b281df11b61aac009920b0c21077e11e8765002e0ef440f81df07875a6430843bd847a005c04fcbab013e22dc7d38274813f3e9c04f415b8ea61f8c4a784612df2154c67b815b2452012c6224013877a004a158c75510d21ff47ac8b208513166c478423d802e0a2411e82b107d60ef63aa886912961f8c4928eef2a2a148c28c90db0596162a1d5c03118250ac611e8017051221a403b86df0f2609ac87f8617063e0eaa009c6df10d209ac3c9875512961f8c777951527c6146486d818d01ca004c4a886af05623a121d5c86900ee308c609957b090a1ff46db8d1b12a230dc1b28012847b005c144875510d2207c065955104790a261448077063e5c52144c017063e0a22175c461240509d604f86df2252253c8f18fe30dfa1204306901d0f26118c9f485f30a4609d42bc85b6851301dc61c8c3b05123b9c04f42898d4630ea04fc5cf013d09ae2f985230a8108f63aa886912965a5441a8f3b1a0e4a7c8a441df802e1d5443480cb0fc63bbca8a85230a324fa4590836916561e6a04fc793253e3bba042c1a9099d005e00b80850fda236c04f8e7c82371d6c49287f104920d949a9409f810a005c04f8765112618443ad888d0fda236c2428d8b0dbe077c1e1867b023611cc93192290ffe0f3c33b41df8eca225c44a87ed1e82276450d88db1d5a1bf42428d8b1126223436f809f0c221d6c2fa87650fda252c492926312ca1ffc65b835902360c8c4a8847303be3a1c127823d0f5a) (ReplayFast.packedGroup 6 0x1ffc006802b162625342ff89992252236c83187e112fe10cc1d987470c220034236802b1626244c3f18330808300340158873050d00ae0158041001a11ac4cc916b12161bbcb8386eb00e204ac1ed82e501ad01060158271025e1a042ff80510082236c00689992ca62eac0388b7316b21f8400885f50ff204ac1ed820304c21ddc0ed8abf0cee33444ce829880a30144015412f8056025c028c1f900a20034b838f9b1c2e242c4dc807111c204aa06bc22d01420d8a028c6f51c2e242c48b800d137201c406b8df707b62c74af48ec125de470458688af25e100ae006899900e200ac3778e111f9205a43ff867b0bea214c5ac88db069a077c3b28051025d077e00689990dde3f2446d80710ffe083c70880111ac225cc21b89150cee0f24302834d121243345248abf07023f3c3bd41698056025c00686ef02d200346b089150dde3e6c4cc897f08de01e20b4c69d1b6100ae00682d10055041e6958eb8805700ac04b85f50d0219ec5ac80970eca01c43ff87e123fa2afc6688bab19ba0a542fe80710ffe47f455f912f219a0d2c18688da80570034168802a80e70854271402b805617d45ac84370fc21a0433d80710ffe003403981690792041a0b4c7e10bfe01c43ff800d00e607940acc20f069a433451f8eb9020f42cc33b402b886e00ac3f7800c805701c416b802b17e22fd45f38bed179e1d042ff867101a649e49689426805701c416b802b189e30e45ef87d91d6500ae968807105ae00ac5eb8bd117b62f4c1a6810680574b4403882d7009600ac5a48c05186a305c2ff867101a60d340ef870102d22a7c7c690130a5603ec59b85090c6a05645488a9b14da433452483ad0e9a2d7c1c0402b80e20b5c4ce802a819f033c3f041dfa7ae24c2083c5ff041e1f643a089c11261035e00683db025611ac4cb8071097e137c19e80a0819f1844007874705d101c60068231012e01c400683e3019e18443f288b91625033e04b800d00e20ebc33d81df17561f84067874701ae1c044cc912911b60d3417440d7801a01c44a68b12819f0eac038c09703be01c400683e30bea035c308873f0b6a095409786050e022664b6c88db019e19ec235881306b24f9c8048078819f1f8400887650c22224c1a6902921e2041c4c68acd0a5e0a7414d848d057501c604b86810bea1d9406b86111126077c00887e10bfa00341f1873f0b6a09544cc80cf2db2236c03886df04e25c2c33d834d205252540838a9f159a14bc14e829b03c20aee6d183b080e31a042fe800d07c617d438082e906960d3433d81010256267403882bb12162a7c17540d7812e00341f1892504921fc40b6811b06ca1d7c5d58e19090257a429b87bf0bb2177c7de80d681071c04041427f84fe3022230c1d30932139221bc00d132e25346b7887b1b621ba4700442d898e138a212c6750ac50eae1d580b8882f1d542fd85870e210eae3aa886922710cce27f8310862b57a46ab430d801a1244729427f879a2f7a13bcbd7079a30020d9c3e3023505f62c486c48277183c23a4097827605f40d98097027605f400684ab133905f60e3800c82770034168813b02fa06ce04b800d133226740ed83e504c25b64abe417d82fa025a067c00d07c617b42f980ce8277025c334800d13321bbc09782770276076c1f290dd0e761744af48689011a09fa09dc13b001a26643778fc9025e06ccb6242d7a506049a13bc09704ee0d1c7d3812e819f57a406742778dde19a40da800c82fb19a400682771339025e006809720c605f4589894d133244a416682d7036631646058bf705b6274a16bc2cd001a24bc25582d685d71c040178dc313190b360068b13122e0b34006846b235105f600680971626253448b89992252418c0be86050a92333c16682eb03660b6c3cb890b12262d5462f8c1d17ee1c041a68169153e3e3401789310a561f1c58887bb1d0a16e4165888d1bfe2634053880d09162c944ec80d314fa0bd48ac90cc82d30d343808d271b6a29545379029085a05a484183ad0e9e2a8c4e58ae50ada2064528841685d706cc60542cd801a2664235812b07b608a420481d906650b1631a877d019a2b6215dcd271b6600342358a710696330c1ca86c70406559cb834041801a26640208fc8812f025c14fc5b5125509de18a84da84e300344a686df1991025e00682d104e209dc04b892f137600344cc8c0b053e0b6c1e6956d1e765a845f04271812e1b7c49783c103be0aec60282db079a09241388bda857724bc36f809713760a7e1e08c0b05b60f341248be104e300344cc87f10576012426d8665110907de73d90470dfa361a0efc2d10019025e0be800d133211ac4928df702560f6c1ac8071122605b420481d903b63b04977804b045a02dcb838c650e521cb470685370ab5010637a800d05a2266404b804082fb00340e3817c83673b9c95a417d825e0034708819d027604bc0068e1113321bbc7e4817d0cea06d40d982c4836b028c0b6946b213225220d9c07d1376305a0bec13b025e003470889990dde3f246288c5f183a302c3a0834d0e02020c07c8675014651ac16d8270827700343778cc92e0e04ac1728992825f00344cc86ef1f9238444a6860f1ade2c4c8b582e71e4a34e46d49676820f1a8440e40bf80224acc3f0409f9d921dda04ac35907ba022a03bc52d154226b414d889d150a)) (q (ReplayFast.packedGroup 6 0x5bbc2d581c30fc2223425088bd00f627dc08b80f92dc24d9c48792f90bbe1aea03dc85b15ba335c20c9109287a0a5c03d848f1319032e00686110f9a1ffc2fc873f0d3e1fe4065883f002221643b78ff30c6a1fb465690ef078a2c54576867713e638bc4c386830076140c09886c70dfa1582065c0cb162a258c36a8b2f1a5d032e7898cad0ef6041c31940af801a0db41b8836f06a20d3c483873f0d021a7c69880af165e216c8928af8815f0034483837103ca1a7a011c00d0082053c2fa86110e7e1a0433d869f015e008c42d845104220df45228a3f148632ec5058b150ef6188c4b14023815e053c02085f50d02008c06541c7867e0fec24b40238c221f34340867b001a1a7c11e86110e7e1fe485885fd21de29c450589f5153e2b345488bc1009e272c0118af5143e1fb445282ff130a1bf417d952b0f4e19dc32e8264815f00340a780410c2217d434080cb0f9a1ffc3e385f90e7e19ec34f80af10b6114410890d3162a3c4c521877b070a142406986770d063dd2057c14f0cf6010430885f50d02032c3e687c7001a1fe434f85f50d02071c30890ef015d071e1a7890700aa2d8c36a80d5038e07e2057c00d06a20d3c48387ff0bea184439f86810d3e1fe459780af0fda098431a8cad162a2bd43698e2e84c3003448385f90d021a7c3fc80c701a619dc34180490076140c1f481430ac614ac29980f90a52198c2c88ccb15e902be006834f06a22cbc1a688db120e1ffc4d08ff3067e12441f1883f283e584427280af0cee16440e189f501a6008c08f40cb8cf6032c2fa42578da6321a11ec4530daa03548ca41c788a61b540e386328463114410891c883f3375c31c41e596c61b5471841c7953632b45248b15070a1dcc4b140cb801a17f4308873f0d3e1fe487780cb153e2b345e08e9313aa071c8588a0b162a2afc8698b632a9227220e3c5fd0e7e1fe41a783511542013433187a10a1a2c941078d2d2389032e6d98d271abe189c53890d316c6032a0a7c14f186a010461b8f331802071c13b415582be3894098414f8082053c0aa8c4d0cd607940e3892e83cb19acaf74155829e05540e3831e83bf070c4df9608838f0f1c16d87b72a5505560a78041133a24ac3e58f5d17b9053e020823d23e5010600681550d02071c3f485fd0d3e01043cb88c3124a053c404875b115205a48458c530d961c0429a8de301ca066479789e925522adc587414f801a055433d85f5008205643ff820f0d021a7c0088b59029e079446d81f913d2257c58a8f1314861dec3168e9e838f00340ef81550d0217d40e3869e845b17f4a1a8d932411071e0b481c70d960caa0efc1550d0217f433d804100222d640ef814f801a0f0434f814f0ffe249c85981f90d8e236c2208215a19a24e20efc15516b21f8400886810cf617d40ef8040840b0fa41248bf9176a129ca3841df82b2003434f85fd0ffe079446d85f90fd2077c54f81f90fda003410785fd0d3e2f0412b8c8f162a2c3c7898a4321fa342c3bd89030a1a01320fcc9a121660f940fe8491031e31820f2d0cd147e2e020efc00d0d3e357c00180af191e236c28487ed138e14dc0fe415582aa30040208c351dae05645f641c7924a22a43ad816924da3fd20b4c92510aa22a43ad87e91fea19cc29a824f01ca254477641558cd6055449783c7012e0b6a0acc3e9029d05563358041180a24bc73383c117ce053e0158bee825f338c0b3412b812e1ffa08ac4590859035e42a89a111521d6c3f485f91eca573478f833700da16c40ec82ef1ba6212a020c00d133a010406b87f90fda1a7c2fa867b0d0219dc2258b19078a034c46d8115107e0044a5088a902521ffc3608e9f12a2291c69a92a6822b034c1e2844b191e369458a834f06a232b452191a1238a111c083c6d5165d035e4ce80e9125d01c60068c2718aa04dc6474041801a24944ce89a100821a7c33d86810cee034c04b80710eb622a46258ff50fd217e4af4852b0a6a19cc62988f7049e339c712803d02aa074c0e086fd057a1c3a04bc9a1067e0f8c2308bf880e300345ac87e10d0217f433b80d30bea1a7c3fc89a1133a012c3ff83c90fd217e403888ff11ee0cf419b8e03111205642d983e711b6599429583610922007c85d805080e326844ce8797111a516424c81d300e21c3c9ff88e50b6101c606983c9041e1c0495386cb1522041c5628cd1069e0d442e08cd680a322f40b28ddb231e16c2020c02b05ae00e64ce892e80571fa44d0833f049205b41f18f6708c21ed49ab400d8056003402082cc801b003401581c70082025c33d8039001a00ac58989672ada253404b89992252236c1a690631756244c038805103b60f94204878f0e021f8c06740519e760afc363800d00562c4c4a689992252418c03887ff0cee0f2446d834d0d021f843fc8701020e4684174820515221d345368aa3029e25aa01cc041012e19ec006805103b60f9401c87af1af500e6006802b16262664038896900710146006802b1626253404b86810bfe266489488db069a418c3f0876500a235b40b780d70c22033c3a38707141a2b7408a40d7801a00ac04b80511ada076443f8b1312d2025c340867701a601c43ff83c9001a00ac589894d0bfe266489488db069a418c5d5890b122e1f8c4ce870105ea29044c6802f090203e41df943309c50146340867700e2) (ReplayFast.packedGroup 6 0x4c690b92f3022d020630080810daa035411e863706a214344d4408198f2272c285850f019a18da012c00d008a17d433d868100461d94083807b161e294c58a80250cd21a7c427813101022a944b280c701a6530c33b4131801a17fc0a7869f0cf6213c0988a431e2643f40a1414f801a1a7c427867b08a60354b358aa500ca1ffa0a1c00d09422bc434f884f0cf6050c3ff806511b62a9422091e9018e034c06686770a1650dc508811701f2072c5a9848d029a276a0a1c20f212a240c597407b801a1a7c427931300f504c622882112245045e50f84fb0b7e4502012c00d0d3e19ec42780250ff201ec58a8cad1486020446d8aa519de045c0c18e9481030034789869f00ca02043ff84332cd5045e36a86d3148632b4789884f19de4c540c18625058a20c203dc00d0d3e213ca84895f11b610cc45e849106c2020403d8429157e1f8414a8cd1251500962ff86cb26265b5c58a8f13195a013c318850d0306448c3bb84510e8a0092083c00d008a17d434f80230eca213c340867b1b66357c0018c9112be4c4c46d87ed08660206006869f00ca01ec3ff951d0fc101160068023008a546c0228c351802008c61d8f0d1846011c63d4045808a19fc0118045010200342da86ad1cb10206022851b0101032e619892e8103011404083c101d22fbc8084081804631ec605407b917a04a44a88f63056a0aa47254045801a008c54b804500460c7c023c3c105b60f34492816d06ca092408d875f0eba4174400848117c25adc4c240458046302c8fa8c0480870f8c5d3816c808300340328c208047003402280230cd2053c2fa80410c221cfc340867b0d3e1fe42fc804700861fb44f48927078a1ffc33b8803009200ec85885030ac6295c58a85b9201a14cc2ea8cb316e2434c7178c8f1c1a1af43f086d3107e05240988aed1345010e02380450046053c340867b0bea010406587ff13420f04308873f041e1f341e486772a56076c37e85fd14162afc51f87790c5a0e0c2198042808f17e402283c1004619a40a785f50082184439f86810cf60d341b7836d11b601ec3f68927078a1ffc33b8803009200ec2818563099614cc2ea850927a614a42d980af008e0202057c00d0d3e44943bd4081801a17d4308873f0d3e0fdc3bc895324aa32ec1dc8b17255101ee0a7867b008a008c3408041015e00341a688db092226841b6837106de241c2fc83c10bea184439f869f0ffe1f341e486772e1654ac0ed86c726f6063c270807b27e214242d4808124aa004473889d08103094c0f98e51121a243cadc850729b101160208023029e17d4308873f0d0201140408107001a19ec34f87ed13d2045c1bf9195147e187450541178c5618849118e2e820f053c02086110bea1f343ff80cb804602be065899c8103003402285f9029e010401186690bea184439f86810cf61a7c04085090c3e18b43148a7114162b345878a3f1c5e0e043f6820f0ffe3d9c27789408103003402285f90082008c334814f0bea184439f86810cf61a7c04080af0ffe200c024803b0196158c29589e908f213dc65983f704ea38342948855159a01ac2d9879f28722234a1786c112a2062a065c1c71fe502be39f820f2262348455f8621141502064ce8022808b00340a780410c2217d401180450f9a1ffc3e3867b0bf219a434f8047133a012401d83e90a06158c265900d0a663d9c9e98e0d0fda27a44af80810e66077c58d409f934212447f98f67067e0f8c70c818f08c21a3c97c40478c221f343ff87c7069a236c2fc8669107e00444a9899d009200ec1f48503099614cc2ea86c127a620cca6c83b91b3a40f2022c00d0cf60d441a785f90cd2184439f86810d3e1fe402385090a1a26944e180af133a042c022809f0fda3c243ff8803020d027e1a688db13421244827941f0ffe0c5c107809e815f00341a783510ff21a0428689a51386134c51d86290c5a1a7c461883f10b61dcc5978453070a29145218d73162a38bc3f68ff30ffe09cc022810b1339011e006867b120e184439f86810d3e011c0578775158e32ec69a8b170c6e323c36387ed21662672057c00d0cf61a04308873f008e241c334869f107e216c42c899d00f61fb44f480af1a0a1de2057c00d0bf2184439f869f0ff2080c10787ff1006012401d83e9051e140c29582350b721e8c5678af480f742cc7f986c70ffe18dc1078d2c808f003434f862b06ee0dd49589296804701040a786110d0219ec2fa8023008e17f400683c10e7e1a0433d869f14162afc057868500f502be006873f141628fc587869f0f9a1ffc057920f0ede1dc464783830fda10cc22089a1067e137c24888da815f031c06986770d06012401d81430a5603e4a74407b801a1a7c340873f14162a440278a3f161e2afc5388acd144219ec461807b241e18cc36380af13d253e44af40af87821cfc859867707921ffc4018ff31ece0cfc41f888d0eee3ddc54e407b801a1cfc34f87f901aa034c066837b13961de44e28a39149a18bc59780451c5e0f6411c8237065209b2023c00d0bf2184439f86810d3e1fe4483834d069e0d441b7837106da236c05787c70f9a1ffc065885b1a5e143426989a514ba2a144e18a4b1cea1424023807b0fda0f1433b8683020f32ac281407b801a0afc2d887ff11b60f0434f84a1134212447f98f67067e376c1ec961109ca))) (q (q (ReplayFast.packedGroup 6 0x176c2ea820b0e021814333839901f22baa105c60f0db6215435d4207801a04740ae8c2718aa00b460280231abe000c7178c8f182e1b1c41f8953125a15a449787c70cd22ecc2fc803b0092140c26585330baa1b0441981f981be2522088cb2d022251ba0aec11d005a05740f6802d004624b40e393d682bb268408e802d189a008c36d892d27ae057493d959d189d079645e860f02aa07942d2806e83cb254c0c5815527e22a0c21582ad06d201b42c486e700dd062e45e86e310ca062a08ec02d023a16d4496411d9e6604720efc8bd02b6055435f806f0dfa1c342c48987003e0da42e3411d805a24b43e3892f023a008c2fc8669176e012428185bb201a1bc476941cb9f4e1f1c3fd41c783961b6c0aec6751ece56bcb77404593425bbc47b88f90be201120a7c9a10c1e1b6c0ad927b000a1c34748801e82772684a959311101d04ce30286070c121b6c4d4927b14a23522090d52b2166203c9d395e910ce0cf420f411d805a57da03dc6750fd217e403d81c7274e0b9c17088ff28b2074c3b64053801a008c09d867510aa1d6c36d860f02b60484b54815d296602ac3f98a2517120b9c15682e105ca04742c38cd8805b014c01688c3026607940ee40ff917a03fa029c02d0d2624b2016c02d00a5048642a815b01ff103c98b405380a6053c07f892e805b053c016812d0242008a0b4c6db0c1e1ccc35986bf0d7a244c485885505963c7432341218fd619d42fc96c70db6183c4928249294203940b481df28b22cec090894883bf1c3cb75873282d3003412493d50fd619d42fc96c701ca5284492891324c6191ca2c8f1d08b504b601194a10fd619d42fc96c70c1e1b6c0ad9459117a249432d81670259056e45e815a829f0034029802d0272008c0b48c5518a22fc4613814f191e24bc58a8b1b0cd2290c4df892d0f8e077c09ac60f0bf25b1c09483690db622f43078925040e04d20efcc27182e52dc75f82631c85053e006814f18a905a638d8053005a04e401181df029e1b6c30787e90bf219d4b6380a3026a05a4284892503f222f4103c63f02ca059ca2c875f2cf907e6ae78fa112be2c545878f13148642dc76b82b117d62fa486686531d59053e41f813710aa00963ad88a9106a1fa42fc802511f60c1c9b441358fd219d42fc96c70306194402581351786037a029c053005a053c0f2c92d02661f1c0f2414f80461b6c0a74053804600b436d807b0e3500b6029802d125e2ecc0ac8c50839755447b3402d83f224bc029802d01ff0774b62402d83f224bc334892d0f8e03fc02982550272008c10b844b0396323c58a8f131486098401694a10cde05645ef402d991e2c3c5d8844b162a290c5b68b1b137e29b458b8adf0e82081c5078a37046e0bc402a856b0392335c41081111142227c98a802d064e03bc94d41cb81fe072c02941f980a624b43e380430266079601183fb03aa55540249667020a16ec00f41cba94204da07fc00d00a6319c497800d0cde05645f240d986ce007a029c00d0272008c0e58c5517e207940fc9521001a31546138c8f162a24b43e38b0f17622c6c4df8a6d1996290c497866918a21e5c30d85f92d8e1814380921d00a603fc36796e90ad62ada029c05304160c7482d8385096a0d440e489e501b103fe006892d184e31545a486050e02362c90e94b701fe1b442e2869704c605c425a40ff9f4e223438082ff0c0a2ec45a489cb139251d44f682070b721724627872701fd07e6628892d0f8e07e20f2c00d18a231545a48797004620fc09b880903ca1f1c3028701038e17e4613826504a6168c2cb92131c5d09966798c2717e20afc105834109e2024c60b42538e0218145bb885d1caa1b445718b0f1f4e2ba4b908ab683cb417c5f841cb8272008c0e581e5125a1f1c5b987d9166217e433a81f92d8e2fac2258c8f162a2c3c58d8f131486332c53689bf1762094c5078a3704c20bc411b80551eba0722130c2bf0422111c9d3911d018e01d43bd425397d62ec43cb89eb15d2081c4cd88a90c0a1c047d38d8b1ff63ab417f88a709022fa42e48ca101ff199c05380fe846f28dc4e482f10da205c430287010d2d07e603d93a7067a55447b241e5801a1be20e5c023107e072c0ef81370eb624b43e38b730fb222a449287ad2116093c29a892f1ff619a45e7810701be12dc4f1865083bf0034606892c8397008c496883f16e6071e4d087e900f617e489093a683071fa42fc8424829f00143218f66828717c40ec81148273301463d8c05181624b43ec8be702b23fec5e841078bf21fa4796407b8fd219d485995af009651642f78f65008b0cdc00f40258bf24292011c00d004601144d9800d004a24941e080450d0219ec011807b16e609240a2811b03e6053c4cf407b804a01ec0228023028a19ea03dc0450bea008c3b286810cf601ec58a8b0f1e26041c0a1800d124a0f0433d869f0ffe2594a8e88bd03e60d843f08eed049e2542083c0450bea19ec34080230eca01ec58785ff020e00343b2869f0ff202063ff80298e0204e2012c023008a1d940128b730d0219ec2fa8081162a00a42fa876516e602040a7cb0f028717f4083c06502da236c39e90cc8103003434f8c912a12236c03287ec804b003402285f50d3e008c3b2884f0d0219ec3fc810714ca2bc401287ed13d232448e48b15041208447898cad0102) (ReplayFast.packedGroup 6 0x2c5c7798131145602d446d8adf034a1f84b8987ff06c2254c58a8a430ff2077433b93c714f601d438087f100a502d690b84851d6a3eec1504017816a01c43fc828f0bea19ec00287ed13d2230c04d88db002e1ffc784883f0022254c012401780e2008c00287f9051e17d433d87ed13d2230c04d88db016a186ca5080110fc22d6464791c906e62c5458b8b0f041229945218adf14da4bcc1028677278e04b438086051b163e9c17f889f002e0aaa05ac071000a1fe414785f50cf61fb44f488c3013602d4308873f11b6008c07d87010c0a069c0ba87ff041e3c247dc885902121b4408e8b8682eb008c33a8174834f236c14786c7274e25844c18867055a2c54587888d1146229441b8a0d14da15941a88ab5130d05d603880230ff20a3c2fa867b0fda27a4461809b11b602d407d870106c2254c308873f02ea038c03acc8f130e2c542408f1307b201d43ba40e38bf203ec1b08953107e038c047849d19e20f6432885170a42162c92a80f302c20312071c8030bf220fcb7786c111f60cec07141758256008a0a7c76103f104ae2fc88030092140c2dd900d1da504264b08ded162a330458740fb8c1e1b6c0ef40b580e2184414789e90fda19ec2fa87f90046186c00887e1001e0fdc11891c906e633541f6820914ca2b34465844a81370d34001848514ca261c94d898516d64bcc2e582f3041e08446a04073867e0f8caf4941f05160ed426f846102124f22002c4a100e219ec2fa828f0ff2008c30d800500221f84118837315e201cc3b28bab1dce39ec6cc88cd0c1e1b6c3858d8913aa28dc192825523fa259455f88bd19a207da039c0710cf61fe42fa828f0fc200441188b5901361c043028d8b1f4e0bfc007889f00e6010c3ff820f2a3a47248688abf08a60d3c1a88a6d11b22ad204dc9a10046186c038867b0ff217d414787e1002208c45ac86db013602d446d88bd00861ffc107951d23922afc65d843319a22c5c75d832d0b2a476441040c989223b1205ac9a116f601ca04dc7e10c222dec7b5400580e219ec011800505c204ac02c828f0bea1d9442780650ffe083c8e4843312a610143ad87f909220d842f5842902920ab432b809b24d219dc05a8591056201b40ab96a8816b213c8e484530c0a08c44e589c9139a053c8688ad901f6032405a8380829f1814380884f120a134c3bb8abf1b6629045368af11b32362c17f8117038a069a0a1ca411b32455a02cc9530eb6183c36d815b01ae5aa400f84c72b960162095c071000a0b840d9896481af21541bc400580e2008c4d0800501ae1c0403988db00f622a44d0833f0fd6441c47f81431c4901ce33d8987024604aa002c9a100e219ec2fa828f0046184439f800500e6236c0a787010c0a05d4367895d2dd22c542c9952282eb01c401185f50cf62684308800500e6236c0a78605051e08c439f84a10ff205d43ff820f1d86472455f845319da290450589cd1b1643bc74984d314be14b40d3417580e2008c2fa867b13421844002807311b604ce19f8ff31c4a076422c8f0080e70a3c39f87f9069a000c22092e1159a472458a8cbf041204cc506400580e217d4308873f101219ec1478023107e216c42c81750e0218140f2895303ce3fcc3ff820f000a28cc6f68a3d0866250c34b40058ffe083c3028701051e1fe41a78351092201cc00284d3139a114c72a8b15161e290c9588a6d16de3a7a039c9a1274e0cf422b807283cf1814147885910b620fc308873f0ff21b1c4ad86d1139a3fcc3ff820f000a134c5e6400589d2268433a927b0bf20014ad790b31fe20764b77804b155613020f2c7010e7e0a3c3fc88db087e260c3688d8b1146293a0bac071051e17d442c885b0e7e19ec011861b0db6079446d834d00062b3465f8e930f561ffc1078b8102460e1c51f898702ea282c32c87a282eb0a3c33d88db08820d343fc8a2f1f1e05d451f8a531416551c4d186070c12079c246804c887f19ec14787f911b626441a68387162a2c3c1048a0d14a6182c21f445b8f2e230c12a87dc88972a1c7b5405985661c4c2c49056801b003402c4447801a255221bc00d0df510b60068ce4884b00345c9441b801a56b21fbc00d07ed0fb600683ec85db00341764179801a05e21ecc00d1e2d0ece00694b2876300342a743af801a1362125c00d04950eb600693b2875700348494399801a106a1c2c00d29d50df60068b7c86f700347bf4377801a53ca1bac00d27810dc6006953a86c70034b084341801a5632198c00d248d0ca60068c24864f003454a431d801a3962141c00d05050c36006951a85eb003430142ef801a2cfa174c00d09450b9e0068c7085cb0034a0942e1801a26ca168c00d2a0d0b3600695d285970034ad242c5801a45c215ec00d18190aee0069214856300345c4429d801a2d7214dc00d100d0a5e0068c62851f003434f4287801a30c213ac00d181d09ce0068be484e3003461f426d801a319a132c00d18b9098e006847c84a7003423f4237801a11ea10bc00d18a9081e006888083db00345fd415d801a308208ec85b1a3901c608e802d189a01c463f8c5080e30034016811d189a301462a802302ba309c10394d71e42313c09b80711cfa2c5c60b8adf103607b47b585650c1e1b6c45e84f8840f04740ae802d0046081c54f8569125e19a45d985f900760124281852b011e)) (q (ReplayFast.packedGroup 6 0x21dc054827501de011408640ef82ba0d3438082f504e2099401c82970d061d1c11640a9802e21dc08a801710ee1fd42fc8019023e24bc42280a901dd047e43b87f5008a00e4a95892f0dfa1a24b1e85df1ece3dac4c387b102463062054c10b0ce202a2028c01710ee045408f801710ee00640288038821b0b2c6c540518d06042c00b88770fea17e4077805102b903be00b892f021a21147d08c2f14ca03bc242929b10c25bbc940411f802e21dc088d0b3007102a60018a65069a308c5a08bd7090a0442028c34d10ee1fd42fc8265050e0b2c13884350bfe014475f84af062e070c39986fd1ed60a5c43096ef09e501465338a0d125a1e6473e4019802e006408f80a9117a01440fc808f02ca0d84540918f0b620812054c11f0cf6005c00c820f051e236c0018a6508820d343ef85f90c761a0409686c70b622a6433b80a90fda2ce4242929b111a0c5cb17412d8c761a04387828f025a19dc16783450fd9083e00b826f0031079e4929442825b17e4147800314ca02a434187ed090a3ab4a3786fd1ebd047e00b8019025a079c08f420582ca1c3c45e87df0ea6056c35e890f12a214148c9965d10c2086c01241f983ce51643ef87530bf2083c0fc8204841f243c625820e840b17e4a2c88bd0fbe1d4c118804b188a464c04d8c9f00da057c18882050d7d08c6a2c88bd0462007c123928f10c2220c43a8332846322f49ea870d066a090c0bd41e783ce07440b2870f117a17e43418c5b0e660da45d185b0841f243c671895083f3327c2d841e7a8b222f43ef87530bf21a0c62d81f903ce243c8c98c9f013616c40368ca506220816386858c83cf1d4c62581e683f35164458405183f212541b0805083f326843ef945903f2076410241f993421f7ca2c81f9040b220c47b88f90bee56ea0fcc9a10dc211646e9881483ef268411593f11591079e3ef87531806217a098c63b0229047e00b81098c7600e2077c845000629944978c2f2c7a121475f84af1cfa22846d3831703362234984947c815317e44d0952b21661c3c37085b128b232ba042c7df1b2a21841fe830e8033005c06c8131080a22f4084828f0cf6184434080190fda0d8404287e10022003c3a38c8f162a2c5c8588adf069e10647a090ef130a03bc14a8481057e10a4218815f04a502161b088bd0eaa21840aa851f036a2a0400f918f1ee616c44a8815a8033036408486110cf604c400b8085001e02a434087ff0bfa02143f0874700321d9c2fc87f5034e19dc4ce804b01a607144fa8a9f159a07942ae852b0cbe1bf408f8d1e83cb22f4291851927e24afc064815f2c56059a08fc49106c2069c4ce87f5134222f433187a701f208d412e83bf023e24340e1919327fe4fc44f88de0838b17f43a38d2715b62bf48e291a110360d3c1a8859f09d62c7a084c0d9002e042430a831f184624bc0d58669133a2fb42fc87f5036600ec024870d0bba444c6528dbf00d906d64568b42836717e427e4109802e036408441a7934254ac0ed90b30e1a1c3c2d88c41003d06967e88bec810b22f43aa886102aa147c26380851ee65bbc4a8815b0dba05d620b85b0815308ac3fb80a927e21b844418de08263036400b812d0cf6184434088db026204d20a8c9a10fee0cfc2308044826b0a3c0018a6508820d343fc87ed047a2c642428e7d25e612bc6d388a50f0904c61478441069a184407d87e1003217f43a390b113f62c5406989632c0619da096c0d9002e17e43fa812d02620c7c1384131822a3e8400b8845000629944978669133a30bc2428ead1cfa12b437e888d062e3294a2a412d8212005a08ac31f180104360018844821326842fc892f133a54ac85986fd0dc216c44c18883111a29fa07dc9a10fea17e43aa8861008a1e3c0e9870f0932550c2d8873681c7304460c81ab17d1036643b8016816b4fc403682a518d102a619f822b13424fc418d888303b2374c08a409f9342374caf484e4808b2184022409b9b2a2cac84f408582aa3dcc4a988351066131434c82b30b0e116406c4075a3f63dac0428e44808719d41f18365036a3d3c6ce86da802f005c46180050f8e01c433d85f5051e1fe401180430fda27a404d88db00ea1ffc1078675026a1c0404f801116b2323c58a8b0f1e26290c536877b1d3e14442e2409f8cea24943ad88a90ce61ea412780a880eb01c43fc828f0bea19ec02187ed118627a404d88db294204b43f0870102a22b5c22d40438046010c4d0807a80e74be40394017804601c400285f50c2219d43e687ff0f8e19ec147801711b6014c3f689e900ea00443f0800f07da323c66a8b1516363c4c52189bf04c24bcc4c191fb0b8603bc1a782d480eb0a3c4f487ed0cf61ffc33a801711b6184439f88c30ff203ec3028701034e04ac33b80e3191e261c58a8b1b090e12247898a43199643f44df8a8d04c24f1c51b8aa105e2199c0868f8c80a70d8433a89a11fe60cfc1f18491013e02ac1b140178bf2230c14787f90882026c3f689a11ece3fcc1f1888d1306261437e8481031e1cc2002c071000a005c170802300e217d433d87ed051e27a43b2884f239208246488b1b137e2c5c77981310cea08c456f8a2b016a06943f0875b11b6014c4a986c70db64e9c7d387010c0a5ba4156888d26b5014e0388023051e19ec3f687650bea213c11889e9239208246488b1b137e) (q (ReplayFast.packedGroup 6 0x24a45aa80bd0c0a030caad8491002629c41b7836d0015004e302870101f22a7c33391e3031214ac4a98423155605ac95f400b8046186c00b8db31abe4a14a71800b09d2004ca6c40c38c0a1c0439f834d1306362c50688a314a22c549708e55023902f600b8c0b012e0f345f081db0cd212ac011854d018e07540e7804912520f0405e8491117a030c37e8c4727e2269c01d40c3812e1244334801718160f345f084ab00461b6c05181cf01831b6c30791e30312260c06b814f111a572400f40bd802e3164628873f0046186c605841b06e20d340018acd197e462405489d914f202f400482090706291465d8777230a1de205ec6db0c1e095462c87a11b4614aca6d8aab01ae33ac03640a98e1641da04bc01700e201cc10f94de80e719a40a98c3280c7054c13c40458d9646bc4ae403b90f24afa00bc01700761e5c02280630cf61fb468c8927078a2234a2c87ff128a19dca38849d1b55018e00b804500760fac1b29010808b00ec00b8097024e0114029d2831ace19ea022c03b012e2684054807b004500ee00b83c1018219ec01d867707920f143ff87ed067e011411587f71fe62684441836303b257a403184e6808b030401d86110bea1cfc011867b002e19dc1e287ed13420f243ff833f0ff20a3c1e081c71ece3fcc33a880300a61f8460f834d0882011434786c70db6063c30287010902289a022c0170782268419f846100e500ee060867b002e011449387ff0076030433d8017008a249c08a87fe808b005c1e080bd018607ec06086110cf60a3c43b90b30d021b1c2fe80d311b6110402287e100221d1c10a40458fea1a0c859887703b6011407d8105001a05048c9878881a7030c43b80c101a6069a061c0c100462684407952b01b6120437e800f1319030600b83c10182301c08882d701d20cfc4d080d9002e044407489a105ae0304603802301863dac0e38c088223005c08890110076005c0889011022b008c33c81b3100616ec378812a822303046038017017a049c3e9811110ee4c2a088c9a10046044437e87010db64372088c0c100463a3c06dc9a10241030600b83cd05b60f1c05e8bdd002e0b6c1e380bd13420cfc1e080c101b30544115827f23f612041b18ff28183005c16d83c71342008c06080c38dfa1c0436d927a81833dbc4c140bd93420cfc8278ac903b657a403185f10fee008c33c96570e76016ca87409b92261d5c5bc86bf0846175caf4931c810b22f42148afb27e20594662816680a31114920401990c25bbc47d401780a2006400b8085013602f4060840300960d843ef8bc3124a1d4c2fc81b1188a12748bc40c18ea60ef205ec09b010a014400b87df014e0d8449287530bf2312c341880518b606c4082849d16120efc6ab8dd502c224541d380db02f23382053c7531b9e31f41f48f3f1f81026e04280d90032026c4ce81110219026e00c80d9010a01440ac80170d0617e462d80e5124a201422387df0ea6247c30c80bd0182030c834826f03a2367c0a085430f821eec1d0888d1ac9021600b8051134202a413781d3012e012c2fc8c4501ca021404d8499011e24943ef87532326557c9f8833d00da055c5e5824f03e223749c440858bf2005c02880970152012c62280e501b209bc24c81d3124a00640428447022a05bc2fc8017009631143ef8753133a247c30c80c10186029c83481c10a121bf40918111925e044446d4123933a181414e827502ba09c414b81ed04e60b341a68a611522282c21e8a6d0e9a1d3c46c8aa2822b005c02889a10ea6220c408833d1be9044633d867721921a02054c9a103b60f94a5180a9011e1264082846109c2105419e819103fa098a054c9250fbe1d4ca2c801f0f5a58b42f8824f0a7223dca6c888301b61052028c019002e0144054828f0cf604443f689e9022a1d5443089530e02181443b86810d963e9c5d6888d161e20cc5369462822b18443fc828f0fc200440078747191e2c5c56f84191136206c5d88f6b23f60bdc2b7868b13b2134c34841118152014400c801701b2034e14786810d961c044d0867b0fea045433b899d01a646840888a9110c201145368ff303a625ac0a4812c822b1fd42fc89a1216654ac0ed81f7024612540dc812d285a045447b412d892a1fd443089531ee619243ca85230a321472091d52b21661fd438089a1008a1a2400784cd131a120408ac3e5031d044614792a7152233442ff86110ff21f84008800f0e8e39d4505881b08a2114c1a7839e815302a400b8877022a21dc0778111072230da088c8770222047e18f80ef03562fb2088c877007200ee3fa85f90d0606cc01d804907d2177488993d300da075c20840ef985e24ba054c01700a221dc30a8877063e09e40d24051802e02a433d861111b6014409a813e80a302a4028801903a6268446d828f0cf611041a6801710ee1a043658a990cee42cca95800d037a06fc1f2841509c2064c13140a9815203bc00c892f002e21dc3808ead185d03be07780d9022903be0288019002e02a443b811f04e209942fc87f502221b1c07788611fe607b43e98932823f24bc3348441069a074c4d085f92b5e1ce4363899d037a465406383e5028102a606c884480a3014446d8017003219ec1478441069a18443fa88770d021b2c09a80450fc2004400780cf0e8e1a42028c0510d8e006400b85f90fea) (ReplayFast.packedGroup 6 0x366450f401b8156001e00380170006006c1e382912615006e0038017125a0c7c1844007802e000c003842507560c0c0384007802e001c18e8c0b180e0004604875521d6000c5ff8d1b1306120424286fd17fa0d844a98a690c1e1b6c10580d701a63bdc35f85892b960acc0af817b104e22fc174879a800f000c1e38007012e000c1e380171e963162003c003078e01c400b80c28007000c00d80070042010c02982d90ffd010e0108007002e000c16c8965010a01fa010c0070006006c011802100a6010c3ff40218046005c00d8003124a0f0400381db004202cc4b240218046010c001c007004219dc33d801b00a61ffc0318681133a184400b8765112601d43b3800311b6037c7d38046800718442fe90ef11261fe4147834d00062ee454f86d3178226144758a51162a29dc65690b11d4a4712010c1db000e184400b8765112601d434184ab12ca0d0c9f88fa70be6001c30880750dba02ec010873280eb001c00b82e0803701d405e801b01b6021600380170eca3b9c3f08701080a128449283610922260c4468897112a16146c58a5f03324fba02cc9532705006e05f8075017a005c00d80590fc622f43a9892506c2124403f804b010a094438b95c6810b079424883610fc61d4c22480851f261e3205fc075017a019402cc017000e02fa00dc0bd00ea215406d8059016a4fc400d851f01fe131c0ba8dcc803702d49f8885510da43942d881d902be065c23b801a81b7001c05e8075002e02fe16c8964817b001c00b8765000a1a4c011804300eb005c00387650c225a6403a40b58dba1d5443585810a3e14fa03ac0070cf6005c3b280b50d02036c308889305c2128405e87e101be1ffc1828d991306261403a870b14be2b3c18c8af3017d037e00387e1002e0a3c42186810eca184444987670cf61fe425084ab0cee26740e290ef153e2bc40f0898514be362417b88d1075e1064229845115ba32b414440bd800e19ec00b8765016a1a0406d88db05c202ec01dd3f1117a00ec15680c881771b7406f4047917a02f402385b101be4fc403681d902be065c00dd25123ae006c05d910d01a5037e435826a81b718443fc828f069a110405491e91b3223ac58a8a4321620dfc3a4874b019a013205ac0070157184400b82e10eca028eb4c830080c7001c00b80c305c1011e4368338801739040c74007800e005c0318275008e002a031c00b002e018c60580ab024e1f6c98580070c76301416b81db024e005c6058b35000e24941e080a317fa02ce6c681f303fa0d0c12793f101e653642908577194d028e00383c101661c04302884f0c361f6c8f480a315e236640548d8b022e29dc05a8b15161e3c4c536805701830304368915c80af015c1c740c193961b3c8ad831326aa07fc34a40b5802e33e44af86cf0e05028e00383c1016619e400b8d5f1aaa33e436386d10d9e028c18a85b9149e362a059c6790db6028c18a870d0bda2aea055c00701560b6401140ab8086001a031c063001500b62468dde8017005c005802d047d01fe1f2892503b636340fe8343117a07cc9f8824f0dba53644a88334805b001c31d802c80c7005c0238006802722f43a98dae8017001c16c802c800f001c13a800b04e60f3400b826d18fe0992005c017000e09b413a800b05b6025a005c4ab000e005c136802304ea01c400983ab0016085c1fd82650f9e07547378063159a2b041a040638e7e008c00b8db314e20dbc3bb82d12d3202aa009c00702ba12ac0038265042e1cfc13a801704da1f3c1d5800b1b8a24ac8148655159a2c2a005c21704ca39bc3298982800f018c06d8c0705b60f345ee84ab00c6036c60382db079a2f741e0800b002e008c2da8c4d109e001c03f84910cf2186c0ed8c07169a005caaa80490a9a07540e780131abe0dcc4af8c570866254c7b185eb02d6037a03fc49106c219e40ed84a10c1e1b6c03f80d301ae4d24309832f121a34dc2ab407f8c1e1b6c0ad8405109e19e430d8b4d18ae0d1c1b98af1119a36640608fe31b12067a003c00b00c6313442780db180e0f345ee80230cf2005c2da82db03b60f2c2508c1906ea0d34001950915e22c545878d9923d202a47898a4314a6275403f89d9143e55542a68a37151628c453e80f9018e0e0c1088209064a235446685e51122015480082c10a1602cc96780071302050a031c063002e0c7400580db016a0b5c08a8a69002e044418e41158f9e4c2a088c60f0db644ea05ac7cf002e12ac06191f304ed018e005969900c502ae36d860f117a034c06b9349015602d2031c0db02220f3416d800b0f9e0f0400b800104ce045449591f30cd2018a08ac8bd00462f6c627860f0db6076c069832f269202ac01d411181b60f2c00587cf002e224c08a8dc50e161c24495865502422b343d2879f130a0bec088412185b612ac216411591261f3caad8003159a24ac4c196d10152366432a87a50f3e04460f48da281d346cc9388b631395036e005809700e2002c63f892f01b312ac5db4097970a31fc5f9400b802e3164605800b012d034e0ad80d7003d002e00b8c0b01a60f345f084ab002e002c14f40d3801624ba061c67502a502f645e83fb03b6156443690e50b62116423b400b802e3164605800b012f0b6c7a5400b802e025c60583cd17c212ac01181d503b619a42a681cf2aaa012462c8c510e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc33a807924361cc2053c1190005025ea49800280b311144b14053814e014c13282cb070a02cc02980a70219014e001805900a6032c62c892f012e1f5c06180de8197000c02c80a700a603540d784851a3624b47e587d317ee1f5c06540d598fe30b202cc0db014e0164af38d8a80b3029c02980e901de03ec02c892d125e06ac3e380d50006089c8a28b3d13390166001805301de304c0718227228a1fdc59e8059125d03ee0018c23125a1f4c5f587d725ea2f52077c87700a503a600180a700a626f4074811e81c7029c07140e9a0de014a06fcc370ce22f7206dc05301b60c0430a40db8166029c06d80df1a3648e206fd59f00020ea461640db8166014c3aa892d01b3000c3e387d30f9e31245fb40b38166185449687d30166029c029801901b2000c1ff80388033000c2fc87f50eaa215443080bb0e3e13240b9878f0a3201b411080e112a20ee42d0801f060e006206ccbeb17d20356a678e7c819b000c42a80bb284631bc1c583f90dc20614110842e81670c0402940a78166029c02980cd125e24b411f80d90f9e537a066c00307b60d648048c6f033a000c293806b10d62f1c03c40638dba01a403140b38006029c02983db060202cc034806703b211a4370922907f2480c99187c301c2254405fc0bf10aa16245bc40bf8006019c1ed91e31fc61bf424086bf2e3a242ca1984be8167000c02980a7016631ba031c75510aa018c2c080bd21ca43ea05ec08f0e1a393c35e40b38be602ec36e830123c61bf455d80388157000c11392ae814f014c04ec003163a0f6c01b87f500fa012c04e806908d20934aea85192bd214cc2ae409d800600dc03e804b0fea2c744d0888318de0be44088523066e157438f937480ff01fc042c00313420f6c03481d90dc257546e995e880ff000c01b807d009603ec3fa8b1d1342220c637881105f21b74291833707ce16dc2ea88c080fb000c1ed87f506b214ec6e540758f022fda038c00307b60d64033846927f2480cb79406380d61d5442a90e50b024e9202cc67117a5015600195f3009217e433a80790ec6239c88d930311be0bba029c00300a624b49eb892f063e2ecc3e28c3480a73ccc49693d70c2a000c3e282de8093000c33a88ee808f19d43434027881a20b2011c003163a26841ed8461107e04dcb7788fc802f161c2f040078006088c10c93a7108100161b58003802e000c00380470cf6051400180470fda0a3c4f48017004e174c0038005004618ec34087650ffe0c8c4b2867b0ff23d046cc9217143e03a458a8b0f163632b453689bf253612d424081c300921c0436591a1033625aa024c0170006011c3b2867b0ff20a3c3f692171e82366450f80e9162e3bcc58a8cad09522a3c1b0829b000e01244c186fd00a6210c46885e30bca1ce4334859a80a70d843a980532d5205940e08f73086200f44a8882f0a32329a024c0070ea6011c00b888d00a62eaa013c003008e1fb414789e9000a008c031801712ca012434087650ffe0c8c33d807d0ff23d046cc92170952287c54780e9162e2c3c58d8ef314da26fc94d84b50902015438086cb004e05c44b5405586c2000c02387ed002e1d9419180070ea6014c446859d102d014e02c8585194216c4021c95101a5008e0038753008e005c3b280030fda19ec3fc828f0fca373c446802311b6029c0248681133a17f402a8a9f1abe010a011c003008e3572002c047002e1d9400289230f8e174c5b9805311b6000c0238017004619d414d80070f2e07744a2807109022a0424e8d8b0e1a17b4b444071800e0d9400b800303ba249401183d9013a10ac218918f05da2c0458189490ca2561c14640538006011c3f680170eca19ec14785f519222c6c4df8005090a014c73e4027802e000c023828f13d24aa45878a6d162a290c36585ff0eca1fb433d89cf143e281450980710d2e26040e4802711d901c6023828f000627a4467867a80c7011c1478003002e2eac1f04047800e005c001827d008e001c098813880ab0d844928bbb049231f479f852b0905014e464929a808f000c1e3801700a608fc03180470f8e014c003805500060f1c03880a7133a38fa031c04700a6000c003801700c61f6c03a81dd00060f1c01c4075802e453a031c003078e005c30b405580060f1c03880070c7603ba029c003078e01c4024c63b000d011e00186ac8037208c0944007800e005c3b2861111260b8400187ed0cf6011c1e08927078a1ffc33b801b00a61f1c2e980490d06444c73e898511b612041b0837b028e075c036822505262c04ade4053800e006c3408047002e1d94308889300061fb40298b171de6485c5a589851b3212944ea859d23f2234a023c007002e1d943088893051e099c170800313d21fb433d87f900361a0409a88db06c23e9c45e80630f8e1f441828047162a2c5c58d8cad14863bcc4df9217169626146cc8021090227541bd8a0f151601d42c880550da6468433b81c900920fa434184b5028e0c5c0eb9619052501d62f2807510ae0c844684075942a272c85680d52c75011e00386110cf6000c34080170eca224c14780470fd9018e00380170eca1844449828f000627a43f6867b0ff2014c58a8a43159e423c90b8b4b1b32276426990b106fe1d2c06689ac80a7001c14780030fda184400b8765112619ec023c7f9008703a4010d2171696) (ReplayFast.packedGroup 6 0xd6401b8053045e322c07c809f0f9604b65ed83d3184d027e0018053006e0d6411780f91256000c02983c11916204c1ac822f0cd22ecc096809f000e200c2fc80790d8e0e54172833b08660a2c47d8961046a22345b440f997ba0f4c614407d8006204c33a88ef2d7a090410c807d00f1027e00188130cd204b44778079000e090403ec33b051501deb778e2511f900de001809f04ca014c03e827307aa07b401b82170e7e1f2c19f815d053a0f044d084611fe63d9c41f888d2dde0a5c02382710ce20ddc03b870102b62a7c56680f9005d056e56d829880ef1cfc0ac87090e1602b45668ddd153a08d4145820321a233a41aa8353157e334403b40ad9b6632f405641598e7e3bfc297852d015a2a7c566866101f32a747ab898c815b36cc56d8a710eea206c1aa8353082501f604f815d00a60f04001810b04ca0a74080807d03da085c39f85ad03b654ac859815104e20bd41bb86fd0d8e343c0ac8a9f159a1bfc056802f047203e459284150342031c80c4159800a349c5378a71246225ac1aa8353135d027e029809f02b6012c1e0809d02b205860018b1d0cea05849d386ed08ce57541c583f92bd20874322965b010d058600189a124f6012400e8ff11556508ca7f83f882b7056c04f816082db42cc0ed89a11bf6528c2309265003e016c20f4161800616b4859800d0d8e01f49eb81db134237ec37e80530782528c302816102de24ac4ae96e9020e2c54587856514da261c240831309c2063c506816d1e4105be00185ad001a26841e081db29460d6441f824b02d216a40b684e109325bbc64e883682db000c25c8983111a50bc41b890b215e12fa0b4c0030b5a00341ac94232baa10dc32087192bd2039cb719175073905866cd8b6082b7014c04f83c102a202740a98159933a586a0abc00302a202141ac89a1066e0cf40a585b100da4ffc6ed84d1003e15e4b7b86bc82a7000c36d860f0cea0124323864b0a4253fa0a8c003163a26840ed94a302961cdc36e85b128460cf40f1414b8e1a212a04fc09f028e0cfc023899d039624aa023c0470005027e02983c10296002e4d08f671fe6223400580031ece22347f98157026226840a885ab013e3544af4870d02a6242c35d409f867e027c0ab8131134212ec4c186fd0d76242c0a98cfe82a302140a8414b80a60f040a5415780060cfc0ed8851013e1b74a1141538006021419f809f02a215e435e80f1269a251c1fc41518616000a0a7c0032bd20e24632914d29b1052e0018359105a1b8c409833f10061484327864702960e4c5c5828b0a960904043857d0a0e244c5bc414b8006204c1ac882d0dc61484327835f0afa2de4489890b1afa141c2998c652bd2353400f41478202000a0a2c7f51eb5050e3078122827327245278ad480f7268403d412d800619a4b5e40598da20162090c003124a39da077cd172d6102ce00183db06b204b4090831480a7014c059863b01de08fc001805301661f5c09c413f80061f8c3a9892502462544127822127123ea461e413583ba00e2059c135016600e208dc00307ba046a059c053026a03bc05981dd047d04d602980ef01661c6c093c00306b20f743f883a31e9e03dca25824902361cd4b6e8deb03762f8c1d691530d61048e09180028167000c02981270166096c09a8139957224ba09ac0032ac20f6c11987e306b21d4c18a91b70a6e38744e3412780a603bc0598127040d017e02f8e8c824f1d6c0b6871a8247215465b40b3824600e4093812300a604d42238003124a0d641ed9009025203cc48f875d054634ec163905d28d6119c25e80b2826b014c31d80ef0e36000c1ac8ae1105a15e429085e70dc616da098c00312a208648dd41278246049c01c412d80060f6c1ac892510aa0484af48c65097e24d45a7824f0257007c4a8803d037a05f2093c00300a61d6c0b6804b07b603bc31d80f58cea049c09480492aea4e9c37680870c8a119c1c585350ab61cac39680f4825324944054127800619d431d83db06b22f0c0249575010e191429a855e8247000c029835916a2048c00187e31dde1aa43c74123800603bc080871a82432154207411f80061d4c8de408d8122023434441078cd6304a012c5f90fd21d6c454802519e6242c845810715ee40ba088c003274e068c03640ef81de014c07481110071045e2d8870f0d35031600189250fd219cc127875b0362422c29a803d021a0d6442a89510e1e058c01286bf018a064c71241118006014c1ac89250fd22d4434183df01ff06c45e181d1290a0414240814101ba14d46a18fd881d3000c0868359124a17e43f4867501d203fc0258183127617bc0888447022a4e9c31e86451afe4f0c48f87b511f50456001867506b224942fc87e900921d7c1278ce32dd633c439986d71611044633a85f90fd21b6c0b480490e1e338a086c00304920f742a340ff800617e43f486752d8e0d64492875b0ce606c4127804901e6021c2d093a71c4a35fc67940e9800618ec1ac87e902b203a2044c7e928b227bc7b282bb066e0cf4036801f0b66599203dc00300f602247f940ef81de014a07dc501000503be4d0802b00f6036c01c40e981d60f7c5e18b7481c71cd400140df80061fa41ac83db178624943ad908b189606c429a803d18c9036e001835916a20a1206ac14b0d9a10e40c040cb80060f7437240b38dda)) (q (ReplayFast.packedGroup 6 0x3f3400141e1ad7a000a0efd6bf00050776b73800283b32ae400141d79e4e000a05bc0b7000507564ab800283a7451400141cfa90a000a0e5cd7f000507269e18002838f323400141c58ea2000a0e0d1cf000506fe13d8002837b278400141bb8f66000a0dccd91000503de07b8002836b57cc00141b3aa32000a0d7c38b000506aea258002834f508c00141a5a8a2000a0d1d323000506869748002833f3b2c001419b992a000a0ccd2eb0005065e8038002800b00141ab4195a012000a0c9cb75000506466a58002831b3a340014189936a000a0c2c3db000503b6076800281d703ac00140e781ce000a0c0c359000505f61ca800282f3001410941758736000a0b9c39d000505c61cb800282df0d6c001414788ba000a0a0c45f000504f622a8002824f0e3400141238452000a08cc2210005042e1138002820f0fbc001410187ba000a07fc3df000503d61fa800281e70fc4001405f80060f7c02f40ef8006254c4308755036a1324b7e4091804e0244060c0030a76464c16e40bf80ba009a04fc0030db6183caf9409182b6009c02b805d27ae00b4495816f2bed01760018fcd1a120b8c22f8110804b20fc012813680af015c0014037806e25440ef40578fd224945a881b1093a5212029c003117a03ac307867d2be6193437386e30a2e01b4a8c821d02ce323201bc00302aa0ad4928876325d22194364402d8006051c5cf8027813e02440298027005a02fc02b803700ba05bc49587db17d61214b848d8b027d027e016802700a630441e88be88123000c0298027005a320405f853b00ae00dc02e8091013d02fe0298037004e00b45b98057013f05bc49540638232308a02ecc2d07a22fda02bc00300a6009c0168c811a123f341718237031a0eb4075803705360f0433e8ecd0ca2154439d402d8006014c016805700ba0f0411383591d9600dc1348755207a2efc720405780a6009c016803700ae01744ce812d1376163a02ec0030132014c013802d006e049c02bc37d07a60e62016c027006e077400187d7005a00dc2da8035a3e60c32016c7c50005009e001803700a60f040138035005a018c04f8057264602fc0608753157224ac3e387db01b21c043658ee700ba3a2c74a8bf5018e14248c883f881b3000c3a989510242048c49283590fc60cc46ff80d9017a57a4632893511d103666de80028183014c01b802700c6015c06080c38f9e5122060c063006a057205fcbed07aa2f5a033c00312a231bca11806703b21b841fc87c3017e0382031c035004e00dc03181ed04da1f6c1734063800600b40508359004e014c1e08063062a02f62f487e30a6e148c4e340b38dba1c342bc86bc80c7000c016853b004e00dc059809100c624aa052c5f30149018e01b802d0166028401a950d000258f4b4c80628167000c01680350a7600dc62c94df01b224aa052c0630dba0d1c6b18aba8143000c1ac8c6f00ce46da048c0d9289100b601a8027006e2dcc016815c80af2f841ea8bf6805b009c01b8b73006a00b4173403f816621542c3805107660a0c05e83b8805b00dc0138b731256000c00280a100a60f041ac83150b72009c05281db021600dc5b980350942537c083803f162a2c5c5878f131de629b48f48091005a275450f8a4b14ea0f5c335860523d203bc61a884f00ae1c040608d8a812317b4a6f86690122052c39985b100a219ac5b98bed186a213c61c89df2bda097c11d4051916621542c38b46807f000c050805307820d6418a80350bda041c01b94df0cd216e404881db018619ac5a0805123d200b44758a1f186a047401f40c382961ccc363841d12ba20fc05940a1806a009c01b883d061900d6001802700a60f0401a804b06b240240508c6f00061bb433a863b0be62aac024930d1fe2088426a92068143000c0138053006a012c01b83c101ea0282053c00301e60d648048675009201e43768467071614d47ed872b0e5a1022050c09f2a820f544fc4035804e014c1e0800301d6029c33e8d13006a3f341d8942308ce028409e83b71b3a1b8a01fcd5512ba014436789ca804f00fc001803700a60f041ac8027044e030c07f8265070a12ac2408ecb263a09a207fc0030186009c8a280c72406508c2198227006e014c1e0810104d2148c8dd899d122602ac41f85ab00b624ac5bc8e750611030e01380370185009e01b85b5028e0e6401394cb0619009e001805306b20f044099009004d00fe001945109022b84124803e81bb000c0ed95d500da403c0738414811f000c06e936d028100de029808f006e0434640800316a20d6449283c10fd21a0c07f408f806e03ec01b8053078200ac0b880898252012c001892501be0224047849918ca575401e85150a6a2cda0b8c0db006d027e0f683d504e500de01b80530782027c640808d02de000c029817119020d641e0961b03f624ac3e387d3237a17e4341919317d62fa403686b703ae065417e873282e32fcc1e88c2882df19ac617811987a22fb2046c00306b203ac6848fcd0cf204645ba82c505c60eb40f7943f00da243c30781d70bf20edc399808d1e69027e001803700a6027c14383d307fe09ca04fc00306b200dc02983c1013e056c07c815d0f8e1f2c2fc812d012e480c4de8227228a24341628ecb2a960644036903d048a0cecb1796dd118105764ce892a82b70ffc001409f8006) (ReplayFast.packedGroup 6 0x43e38007002600d413683290fb607643a981ed032208844974035805a004c1398035050e0f4c0038109006a001c0098001021a0af201ac007006a18ec0b24035804e001c0098001080a010415e4013800e00b4009803903b201cc01c800702ca00d401cc013005a00e44ce8073002600e4013800700021f1c016816f124a06146c68bc3016d00e6009802d00de320401c813700022dcc0258007004e05bc33a81830bde1424290811503421b1c322895d125e05d458a8bb304063c4c4cd87410ef501be009800116e601ec0034039802600b401c899d00de01ce640892e80df022c01cc0f5000d004e01c8012806b18ec00340138026001c0378035026a0004016812d0faa0264616406f8002001c3e38027020208d407181bd028201e201cc095000d004e0098035804e01940034013821a001e0098001004e001c13287cf0fa609b401981ec800f004c0008035000e01d4184803900de01cc58a92a9086608da039ccad254e031c0e9406f800e004c0008075004e01bc36e807280df009c0378073834208da037c027117a00043e38523043e310c05589190eae059c2d5806e8073000403a8013005a54343e78072800f001c0618035005a320401c40c3802600cc0134007802600d400340b98eae051201ac013000200d406180b900e9030e43b801280c7183c031409781da07dc44181de806b004c00087c70eaa07948368074802700d404b8013125d00d601a800101861f2ca86409780024f5c2da8027027a12444d082268117009c4a980d2806b00049eb80350b69004e000802d025a1f2c07c4001800200b413980130241017e7d3888d0fea17e40774007805a009c09e81850336034c10481a325de242c2118d8c8003001c016802702de24b41e080130002022c0b28c808003004c4968007005a017c07c8c81012e000400387550409025e00383c1004e05bc0168c810216067c04b822b207a4b0c60a4001982a049c000809987a62f8202fc3c1005a068c013816f027a06440b8819b01a64bbc48584230459004e49683c1000e00b4013816f0246004c02f808b190203d40b0405f925a001c0168099125a004c0918007004e064402f819c8027001c013816b0026040a0b5c007005a026604c8c808207009c45e83c1005a04f40c88189092217ac064805f169e15540814165804e04f40168925030a066c10481a30f7a36320b0c16f199e04f449281850922066c10481fb00d6363449a81192882108c15c84dd084e06b40b5415d812a24943a987df1152201438f853d0f7505564a9818d12a2093c0e041338342254c0b78ebd0852057cabc4127985230ac0008c2c824721dc003406b80d6048c0cc40d3804e04f401684210411018e0d9864e80bf009c0318953027a00b40fd8185092217ac5148b4f076901463ad806312a605bc02f824101a627c42d88051098d0486a65827081ef268409940cb809606140b040498e0234940244007805a001c0ae405f827a254c4a882b524a23d8c35c8cdb098d001e02f800701ee249406540f7800e00b4a2740cb805a009c09e818503f612446c691751789001e02f802d004e05bc080892503560694065849d271e021c07b8171028224ac334800681eb009c0b789530eb600b4492822f056a093c09482a903ea049c63440bfa212206a048c60f117a24940908215042e1d740b3847080d305943f493d526ae2e3429a816680bf24ac02f8091005a2edc016866f0e0225ea02fc05f005a513c01388bd00be01a201bc95302aa00dc05f85b0818700b46d040bf828e0ab40ee40918122017c0168c812bed02f64a9816f0c1e062c0aa81a103ba10ac8ba817d074a08ea048c05f004e254c034c13d019245d40fd405f805a017c0ae406392a6124c159820a80bf00b401a8aef073100d60138101037a4e9c03e402d80be1f1c01a8091005a009c0b780ff046224940318069044607fc0e780950b5e1e2c4e381e7017a3cfc6ab406980be1f1c01a8091005a009c11880631eb208ca031c0ff17de2dca02fc027006a24940e780bf0462017c0488063046601a48f987011306277c87280f480c702fc125802d23e630d4061806318f503d64a980932d523e5400f405f806a0244013816f117a030c07a87c700be2dca07ad1f30186027c016809100c608fa061c03501ea00b45f74035818602fc01a8253049900d6013803504661b7405a802d01220a6c1a389830d0617cc27640358186024405f803484a747cc061c091018616d2126cba504970244a3f40c3844a01d6061807483671b8c37381b3024601b20e7c49d039d09260b788bd0c1e247a001cde90005025604a8002848f1c640014243a5b2000a120c6b5000508f638a8002847720ac0014237a406000a11ac813000508ce16e800284632d44001422f996a000a116c743000508ae4de80028453135c00142279aa2000a112c7d70005088eb6980028443320c001421f98ea000a045c08b0005087658e800284372e7c001421984b6000a10bc2d3000508561ae800284271904001421198de000a107cd030005082e6dd800284130fe400142078f22000a019c0330005081613480028133026400141ffa2e6000a0fec22f000507ee903800283f3096400141f794c6000a0f8cd09000507be1a4800283d3319400141e59912000a070c0e10005021e043800283c7))) (q (q (ReplayFast.packedGroup 6 0xb456a802f162a2c6c65689bf02ee013c67a89c8805f001c0098061173a2ab44e4402d8002008c5ac8011001e007400587ff0fda00244ce86810bfa3d042fa8487003e2c545878f13195a342c3bd8e95143e083401c401f8002001c00984810012003c3f68005003a267433b86811e82002c3ff83cf0046009c46d88bd00221f842fa806112be10745568aed08661b1c2dc8c691d7a37348ba806904a2007a013c001000e004c3f086810bfa17d450084851cfa2c5458b8b1b113e32b44ee89bf02ee013c09c4023801e0314002401d8002003c3f68015800200143f481810d06249407f823100ae2f0c0d888db03a2023c4638e7c801f00140c2815100560222004c0050c760074007801502de002400287e9021a17e433a804b0bde158c3808115274e19144c181cb03923a5a00ec015000a0066492860f117a050c12482150122085c3ae86e30dce059c0e3806c802b003c0748004801f01ec002400b821a0012004c05d0016002407f808c8017000400381f9013e00540fe81b500222d641a586c70acd002606d800580020014004800f00161c045c1822b00bd003e000800911b6002c006c0310fd9002e04e8004801300040028009001600dc00780330182003472081a1117a3af40af80f1037601b2006c5f90fea21d436e85230172090c4e38ff102f5002e00480050fea149404b80628013000446d80090fda003400c8004801301fc002c001000e18442fa873f00161fb40118405003a1c040168681004e202401787ff0f9a3ee465882571f86001c00980010d961c0430286111e82362c5c389d915da29cc58a8b0f216229b44b58695016215cc0048004805f00747d38001000e17d4005801d0e0200b434086cb004e202430287ed0c221cfc45188a502b619dc4ce8f410656343c2548f8d15121e7412b85731b165ba442d802e805b00743808023004e3e9c4468049274e051c43382ad1b3a37e200ec001000e008c00587ed0c2217d400e8681006e1f8400780410ffe1f347dc8cb1005a009c20e870b0e122c5450f8acf2ab200d2016c039005a3daa020c0010c22002c00e87ed004600dc3f0800f02b626747a090ef006a450c50f40358002001c34090ef00221f842fa873f14e600d401c841d162a2c5c6568adf017e3a5201cc00700261b4c36a89ca806b001c00080110fc21fb42fa873f00c2113458b83ed15be0b0c40d8f6b287a02ba00ec001004622f4005861100a6007405e87e12b3a1b6c30786bf0d664df2017c013000e122436585ff15da287c58a8b0f023a32b453680d10c6e144c34a40238002002c3f688db090a362c0008023006a012c3ff800b0fda236c00685f510aa00bc340860f0db6035c2fc867526060784712911b11e6015201ac00100461ffc46d800b0fda17d407f808d0d0200c4017c007002600042fe86110f9a1cfc12b87ed1962236c0068809005e2ce47568d7511461c2c58a8b17161e12a485890c115120d54550804d0aea143427a402f8002001c00986110f9a1cfc12b8cb11f721b544e58ead005b1c2c3848a1e8047000430885f500160954011815b0cee00b43f688db001a3ab437e80010bf2200c01785b11672219c19d8e96805f200c2fc81010262060442a80d70d761afc2c480f1169e00bc00f824528720eec7128187037d00be08081b717b2058a016c0070026000434087ed11b6121421d873f19661b2c2ff92a906aa0d4c59c8ead162a2c6c45188a50e0e32b44df80d513b2287c0268a17023a143405786310c6e05e408982c88047000400587ed11b600c400ec6db020201f200ac0eb03f207f433c81b5287e245c072864d1d5e083a006c0011a7d002e000800b1342003400a802d0e02008c007802f027a06140cd801d1216075c3f38d8c805f04f407981db228e1382011c9a112a6007609e81850922086c06485eb09be13848ba80f104510056000813d134203dc113800f03990036000800b11b600b401187ff0e020074006800700021c0430885f50f9a1a042ff86cb0e7e19dc4ce8d0f005e3bfc2978035002a28240418ad12356043a01ac48b131500be00080070026184438085f50d96343c2ff873f1146229400a90b11416020c9048aaf157e03f4287896b1646345200ac00700021c04365835506a6043c026802f029a1c9454f400d830a17e44d0970b02da54ac0068014803b000400980070c2217d43e686810bfe1b2c39f87e10022033c0078ab106aa0d4c55f8b0f16463b8402c8b2e802b06140c080152dde22ac46e8f2f020a126406e890d12160ed42d490af107500560c28181134200547128865031e016c07382132bd2091c0b985d71a8900564d0818503b6528c0c08169002a16a415b8ff7215e50bc00e890b029e06e40be81ef0249008e0008013000e002c01686810bfe1b2c46d89a10c2217d439f8107067e1c04011846102b63d9c4ce888d2dde343c3f080cf15620d541a98a91161e26b4027896300b2110c4e6402d808e04ec065402780022e0a005c153001600dc45e813d02de26840c285eb02a21f2407881be8017004c000800711b6054c34086110bea1cfc0c28151004e1f84008800f00161ffc3e6899d0bfa05643858709015a2b3411c8e45211e2d9c50c8a73224d002e0c2800a804f061410e8085134208f46ed815700ed004e00087f8800f0a3c000c027005a) (ReplayFast.packedGroup 5 0x1c46d85f5109e002c5b987ff0fda0a6c242940508760c8c58b8b1b07e63bcc4df83cf158612c433b85e303863ab43418400801f001400188550eb606044928185007e57a418a81e9126a04a45a7812a801b000446d800f001a000c002800b030206140ca80110252012c0c980a7010d00460f181f105c60442007c1430005002e08d80038002002400580030fda1844449800f0d02004473e88db002a1ffc19182a715e2357c18280070026002400080030c22224c93887ed13ae48ec22789cb0041005600080070d02040408581d3046e071411287fd032e066406380f1086624344898755133a4d245d78e75016500460028001000e002430888930016000c41f884300223e9c00080b50a3e2a04099401180022ce2007c00900021844051800b800a00041704003800200241e18001000a002c1708301030a0054007813d117a066c03580030411003e0008005000e004c00482e10602061400a81a3001e002c3f0861100220c140bf87471126236c8f48fe300ce02a425484070b222a3c578963e802b000400282e10022086c05280a0802306141808191021608940e98205026206bc0d180f10dba026a005c00500020b8400280bb034e081c18080cd042202840d7800b00e2012c3c382190e3a1c842b1400f800a001c00082e1060220fc42180bb0017069c42a8755030a082410880a1035e00ec0d190db0b120382004c00500021d92002c001001e1fb400480150e023ab446d800b000a004401180c113390016007800b02ba001200ac001001600143ef811f0ea6464c036800f0fda0254492815d0362312c08b801509fe3c740258b36801f001407d800b803a003c005801f0047001c0008005021a1fa400486810d96257458a8cad19963a5428485f924da271a00fc001001e1fb40048015133900760038001001e001419394a10049003e007800b000e000400486810d96257458a8ccb030a0014492818101b62674b6b80c700563e3417581d508c9003e000800501be0c9a005c001000e004c01187e1003a19dc00787ed00161ffc1e78009133a1a047a085f5005a143c00f8027162a2c6c65689bf02ee261467a8280804f00040038009001e1fb4002801d133a19dc7a0800b0ffe0f3c011802711b617e43f4802d0a12271c29b8a810a6a22f4008892512be107421986c71d7a3734097401f8002003c00e800b0bf200143f4802d0a12271c29585f500121a04286802316b200443f085fd133a19dc3f68487003e2c5458b8b0f1996283456f8d0b0cbe198c4c0810f03d62072016c001000e004c004800f0fda00744ce86770d0217f47a0800b0ffe0f3c01187e10bea)) (q (ReplayFast.packedGroup 4 0x113c3848b7e802f002c002800300022eac72081a4802b00240078ee7000600144928185002207cc1278491033604f40328019117a03242f5865722ea059c93492ef02e50046008800f1dce0022008c00b0002001446d8bab1aba00440018005030a02543f1819701b10046005800111b62d640088681000a002c0008009000e004c007800d175617f46cc80a91f7623ac58a8b17141a2b7c205881c80230004002800b11b62eac0a98d5c801f002c00087e0801b002c00380050002210a005c001000e00443028701001a254c005800f0d02005441f886b1b1601140d0848102923af200ac003001e004400689530016213430c8003001a024c492895300161f8c7778ce70a46146424e81a106cd0046001800d02aa002a007c0030c76002a006c00111b60004001800b0eb61f8c09f87011d5a1fb40c281972aa2000c49287bb03ce14dc29a803d03d1002e00080090026001c0068681001e17d40058080801b000c007801b0019003e000800d001e1fb400880010006126c540814b0a6e22cc2f680168023001400080030012001c00587ff06462dcc2fa81330dba004444696a91eda10cc6e64011800604cc36e816f0eb637cc65082b30085003e0018051001b00040048013000e003434085f500161ffc0088029001d004600280090002) (q (ReplayFast.packedGroup 2 0x444928181175622f442689510232093c1008295055e5a7c3e380170fda0c8c74c8f611cf62bc4226844f1abe2b6c2b88eda802f000c492818503e50056002800b0002211c0058003000200140078009000e004c00a87ed16b217d40088bab00321a0400b87ff16e60c8c7dd82571eda39ec24381a9089a) (ReplayFast.packedGroup 0 0x3c0048ee70016000c0028001000e0024009800f001a005404a87ff0ea6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472484 : (runProg 6 (evenMask 217) (s2472484,get4 s2472484 0) p2472484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h58 h59 h61 h63 h64 h91 h100 h107 h112 h122 h127 h188 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472484 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z840,Z3443,Z840,Z840⟩,⟨Z1421,Z4052,Z1421,Z1421⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z301 71),Z2800,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z991,Z3661,Z991,Z991⟩,Z1534,(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨Z501,Z2911,Z501,Z501⟩,⟨(R u71 Z1139 71),Z3839,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1681 65),(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z656,(R u63 Z3231 63),Z656,Z656⟩,⟨(R Z1293 u58 58),Z3962,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1886,Z2570⟩⟩,⟨⟨⟨Z35,(R Z2725 u61 61),Z35,Z35⟩,⟨Z880,Z3509,Z880,Z880⟩,⟨Z1462,Z4088,Z1462,Z1462⟩,Z2121⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u63 Z2821 63),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z3719,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1587,Z2304⟩,⟨⟨Z554,(R u121 Z3027 121),Z554,Z554⟩,⟨Z1178,Z3897,Z1178,Z1178⟩,(R u100 Z1730 100),(R u112 Z2469 112)⟩,⟨⟨(R u7 Z697 7),(R u112 Z3310 112),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1353 91),Z3982,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u6 Z1924 6),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z926 91),Z3564,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨Z1488,Z4133,Z1488,Z1488⟩,Z2152⟩,⟨⟨(R u65 Z409 65),(R Z2858 u127 127),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1060 6),Z3776,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1619,Z2326⟩,⟨⟨Z576,(R Z3100 u122 122),Z576,Z576⟩,⟨Z1210,Z3917,Z1210,Z1210⟩,(R u100 Z1828 100),(R u57 Z2493 57)⟩,⟨⟨Z735,Z3341,Z735,Z735⟩,⟨Z1375,Z4006,Z1375,Z1375⟩,(R u7 Z1971 7),Z2644⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2780,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z3613,Z963,Z963⟩,⟨Z1514,Z4159,Z1514,Z1514⟩,(R (R u43 Z2193 43) u59 59)⟩,⟨⟨Z453,Z2892,Z453,Z453⟩,⟨(R u70 Z1099 70),Z3809,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1636,(R u112 Z2359 112)⟩,⟨⟨Z618,(R (R (R Z3181 u58 58) u61 61) u64 64),Z618,Z618⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3939,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u100 Z1850 100),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z795 1),Z3408,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u91 Z1405 91),Z4028,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2005,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2700,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3458,Z854,Z854⟩,⟨Z1433,Z4058,Z1433,Z1433⟩,(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨(R u71 Z309 71),Z2804,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3670,Z998,Z998⟩,(R u63 Z1544 63),Z2276⟩,⟨⟨(R Z522 u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1148 71),Z3861,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1693,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R u70 Z668 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1297,Z3968,Z1297,Z1297⟩,Z1895,Z2583⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2730,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3517,Z889,Z889⟩,⟨Z1476,Z4096,Z1476,Z1476⟩,Z2128⟩,⟨⟨(R u1 Z373 1),Z2833,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3727,Z1035,Z1035⟩,Z1601,Z2309⟩,⟨⟨Z558,Z3072,Z558,Z558⟩,⟨Z1187,Z3901,Z1187,Z1187⟩,Z1744,(R u112 Z2474 112)⟩,⟨⟨(R u7 Z706 7),Z3319,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1360 91),Z3988,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u70 Z1940 70),Z2624⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2760,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u91 Z933 91),Z3570,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨Z1493,Z4137,Z1493,Z1493⟩,Z2165⟩,⟨⟨Z424,Z2866,Z424,Z424⟩,⟨(R u6 Z1069 6),Z3783,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1623,Z2334⟩,⟨⟨Z580,(R Z3104 u122 122),Z580,Z580⟩,⟨Z1215,Z3925,Z1215,Z1215⟩,(R u100 Z1833 100),(R u57 Z2502 57)⟩,⟨⟨(R Z761 u48 48),Z3372,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1389,Z4010,Z1389,Z1389⟩,(R u7 Z1977 7),Z2648⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2784,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3617,Z972,Z972⟩,⟨Z1519,Z4165,Z1519,Z1519⟩,Z2223⟩,⟨⟨Z460,Z2898,Z460,Z460⟩,⟨Z1105,Z3818,Z1105,Z1105⟩,Z1640,Z2363⟩,⟨⟨(R Z627 u69 69),Z3193,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1261 121),Z3944,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1857,Z2545⟩,⟨⟨(R u1 Z808 1),Z3417,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u91 Z1409 91),Z4034,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u112 Z2039 112),(R u100 Z2679 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2706,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3470,Z863,Z863⟩,⟨(R Z1451 u61 61),Z4077,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2098 121)⟩,⟨⟨(R u71 Z313 71),(R u63 Z2808 63),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3707,Z1002,Z1002⟩,(R u91 Z1561 91),Z2287⟩,⟨⟨Z540,(R u121 Z2938 121),Z540,Z540⟩,⟨(R u71 Z1155 71),Z3874,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1715 u36 36),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u70 Z676 70),(R u112 Z3302 112),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1309,Z3972,Z1309,Z1309⟩,Z1905,(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2745,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3524,Z896,Z896⟩,⟨Z1480,Z4100,Z1480,Z1480⟩,(R Z2138 u58 58)⟩,⟨⟨(R u1 Z385 1),Z2839,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z3739,Z1043,Z1043⟩,(R Z1611 u64 64),Z2315⟩,⟨⟨Z564,(R (R (R Z3076 u58 58) u59 59) u188 188),Z564,Z564⟩,⟨Z1193,Z3905,Z1193,Z1193⟩,(R Z1769 u36 36),(R u112 Z2482 112)⟩,⟨⟨(R u71 Z720 71),Z3325,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1367 91),Z3994,(R u91 Z1367 91),(R u91 Z1367 91)⟩,(R u70 Z1949 70),Z2629⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2765,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z942 91),Z3585,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨Z1499,Z4149,Z1499,Z1499⟩,(R Z2169 u122 122)⟩,⟨⟨Z434,(R Z2883 u64 64),Z434,Z434⟩,⟨(R u6 Z1077 6),Z3789,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1627,Z2339⟩,⟨⟨(R Z601 u5 5),(R u121 Z3148 121),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1226 57),Z3929,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1838 100),Z2511⟩,⟨⟨(R u112 Z772 112),Z3378,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1393,Z4016,Z1393,Z1393⟩,(R u71 Z1993 71),Z2654⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2788,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z3625,Z976,Z976⟩,Z1525,Z2239⟩,⟨⟨Z469,Z2902,Z469,Z469⟩,⟨(R u7 Z1118 7),Z3827,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1656 1),(R u112 Z2368 112)⟩,⟨⟨(R u6 Z635 6),Z3200,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1272,Z3948,Z1272,Z1272⟩,(R Z1874 u5 5),Z2557⟩,⟨⟨(R u65 Z824 65),Z3427,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1413,Z4041,Z1413,Z1413⟩,(R u112 Z2045 112),(R u100 Z2683 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3495,Z873,Z873⟩,⟨Z1456,Z4084,Z1456,Z1456⟩,(R Z2112 u107 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u63 Z2817 63),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z3713,Z1013,Z1013⟩,(R u91 Z1566 91),(R Z2300 u61 61)⟩,⟨⟨Z550,(R u121 Z2942 121),Z550,Z550⟩,⟨Z1170,Z3878,Z1170,Z1170⟩,(R u100 Z1722 100),(R u112 Z2465 112)⟩,⟨⟨Z686,(R u112 Z3306 112),Z686,Z686⟩,⟨(R Z1319 u122 122),Z3976,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1918 6),Z2595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2750,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3546,Z905,Z905⟩,⟨Z1484,Z4118,Z1484,Z1484⟩,(R Z2143 u58 58)⟩,⟨⟨(R u65 Z399 65),(R Z2854 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3756,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1615,Z2320⟩,⟨⟨Z570,Z3095,Z570,Z570⟩,⟨Z1200,Z3911,Z1200,Z1200⟩,Z1784,(R u112 Z2486 112)⟩,⟨⟨(R u71 Z727 71),Z3333,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u91 Z1371 91),Z4002,(R u91 Z1371 91),(R u91 Z1371 91)⟩,Z1958,Z2639⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2770,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z955,Z3595,Z955,Z955⟩,⟨Z1510,Z4154,Z1510,Z1510⟩,(R u43 Z2181 43)⟩,⟨⟨Z443,Z2887,Z443,Z443⟩,⟨(R u70 Z1091 70),Z3801,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1632,(R Z2353 u48 48)⟩,⟨⟨Z610,Z3158,Z610,Z610⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3933,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u100 Z1846 100),(R u121 Z2523 121)⟩,⟨⟨(R u112 Z781 112),Z3385,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨(R Z1400 u27 27),Z4023,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z2000 71),Z2662⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2793,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,Z3635,Z984,Z984⟩,Z1530,(R u112 Z2262 112)⟩,⟨⟨Z474,Z2907,Z474,Z474⟩,⟨(R u7 Z1126 7),Z3832,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨(R u6 Z648 6),(R Z3207 u122 122),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1281,Z3954,Z1281,Z1281⟩,Z1880,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z832 65),Z3436,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1417,Z4045,Z1417,Z1417⟩,(R u112 (R u100 Z2054 100) 112),(R u100 Z2687 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u100 Z2692 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3445,Z845,Z845⟩,⟨Z1427,Z4054,Z1427,Z1427⟩,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z302 71),Z2801,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3663,Z992,Z992⟩,Z1537,(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨(R u91 Z503 91),(R u57 Z2926 57),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1142 71),Z3840,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1682 65),(R u43 Z2395 43)⟩,⟨⟨(R u70 Z661 70),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1294 u58 58),Z3965,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1889,Z2571⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2726 u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3510,Z882,Z882⟩,⟨Z1468,Z4091,Z1468,Z1468⟩,Z2122⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u63 Z2823 63),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1030 u5 5),Z3721,(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1589,Z2305⟩,⟨⟨Z555,(R u121 (R u91 Z3029 91) 121),Z555,Z555⟩,⟨Z1181,Z3898,Z1181,Z1181⟩,(R u100 Z1731 100),(R u112 Z2470 112)⟩,⟨⟨(R u7 Z700 7),(R Z3312 u127 127),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1354 91),Z3983,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u6 Z1925 6),(R Z2618 u59 59)⟩⟩,⟨⟨⟨Z141,Z2755,Z141,Z141⟩,⟨Z928,Z3566,Z928,Z928⟩,⟨Z1490,Z4134,Z1490,Z1490⟩,Z2158⟩,⟨⟨(R u65 Z412 65),Z2859,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1063 6),Z3778,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1620,Z2327⟩,⟨⟨Z577,(R Z3101 u122 122),Z577,Z577⟩,⟨Z1212,Z3918,Z1212,Z1212⟩,(R u100 Z1829 100),(R u57 Z2496 57)⟩,⟨⟨Z739,Z3351,Z739,Z739⟩,⟨Z1386,Z4007,Z1386,Z1386⟩,(R u7 Z1973 7),Z2645⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2781,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z964,Z3614,Z964,Z964⟩,⟨Z1516,Z4160,Z1516,Z1516⟩,(R (R u43 Z2194 43) u59 59)⟩,⟨⟨Z454,Z2893,Z454,Z454⟩,⟨(R u70 Z1100 70),Z3810,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1637,Z2360⟩,⟨⟨Z619,(R (R Z3183 u58 58) u61 61),Z619,Z619⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3940,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u100 Z1851 100),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z798 1),Z3412,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u91 Z1406 91),Z4029,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2011,(R u100 Z2676 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2701,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3462,Z856,Z856⟩,⟨Z1439,Z4059,Z1439,Z1439⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z310 71),Z2805,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3689,Z999,Z999⟩,(R u63 Z1549 63),Z2278⟩,⟨⟨Z527,(R u121 Z2935 121),Z527,Z527⟩,⟨(R u71 Z1150 71),Z3866,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1699,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R u70 Z670 70),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1301,Z3969,Z1301,Z1301⟩,(R Z1900 u69 69),Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2736,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3519,Z892,Z892⟩,⟨Z1477,Z4097,Z1477,Z1477⟩,Z2130⟩,⟨⟨(R u1 Z377 1),Z2835,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3733,Z1037,Z1037⟩,Z1608,Z2310⟩,⟨⟨Z559,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z559,Z559⟩,⟨Z1189,Z3902,Z1189,Z1189⟩,Z1746,(R u112 Z2475 112)⟩,⟨⟨Z709,Z3320,Z709,Z709⟩,⟨(R u91 Z1362 91),Z3989,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u70 Z1941 70),Z2625⟩⟩,⟨⟨⟨Z188,Z2761,Z188,Z188⟩,⟨(R u91 Z935 91),Z3581,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨Z1494,Z4138,Z1494,Z1494⟩,(R Z2166 u122 122)⟩,⟨⟨Z427,(R Z2880 u64 64),Z427,Z427⟩,⟨(R u6 Z1073 6),Z3784,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1624,Z2335⟩,⟨⟨Z590,(R u121 Z3136 121),Z590,Z590⟩,⟨Z1216,Z3926,Z1216,Z1216⟩,(R u100 Z1834 100),(R u57 Z2503 57)⟩,⟨⟨(R Z763 u48 48),Z3373,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1390,Z4011,Z1390,Z1390⟩,(R u7 Z1978 7),Z2649⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2785,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3619,Z973,Z973⟩,Z1520,(R u43 Z2226 43)⟩,⟨⟨Z463,Z2899,Z463,Z463⟩,⟨Z1110,Z3823,Z1110,Z1110⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨(R Z628 u69 69),Z3194,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z3945,Z1269,Z1269⟩,Z1860,Z2547⟩,⟨⟨(R u1 Z809 1),Z3422,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u91 Z1410 91),Z4035,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2040,Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3472,Z866,Z866⟩,⟨(R Z1452 u61 61),Z4079,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u63 Z2811 63),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3708,Z1003,Z1003⟩,Z1562,Z2289⟩,⟨⟨Z543,(R u121 Z2939 121),Z543,Z543⟩,⟨(R u71 Z1156 71),Z3875,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1716 u36 36),(R u112 Z2462 112)⟩,⟨⟨(R u70 Z677 70),Z3303,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1312,Z3973,Z1312,Z1312⟩,(R u6 Z1912 6),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2747,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3531,Z897,Z897⟩,⟨Z1481,Z4114,Z1481,Z1481⟩,(R Z2140 u58 58)⟩,⟨⟨(R u1 Z386 1),Z2844,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,Z3741,Z1045,Z1045⟩,(R Z1612 u64 64),Z2316⟩,⟨⟨Z565,(R (R (R Z3078 u58 58) u64 64) u188 188),Z565,Z565⟩,⟨Z1194,Z3906,Z1194,Z1194⟩,(R u100 Z1773 100),(R u112 Z2483 112)⟩,⟨⟨(R u71 Z721 71),Z3327,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1368 91),Z3997,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u70 Z1950 70),Z2630⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2766,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z3589,Z947,Z947⟩,⟨Z1500,Z4150,Z1500,Z1500⟩,(R u43 Z2171 43)⟩,⟨⟨Z437,(R Z2884 u64 64),Z437,Z437⟩,⟨Z1079,Z3791,Z1079,Z1079⟩,Z1628,Z2346⟩,⟨⟨(R Z602 u5 5),(R u121 Z3149 121),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1234 57),Z3930,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1839 100),(R u121 Z2516 121)⟩,⟨⟨(R u112 Z775 112),Z3380,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1394,Z4018,Z1394,Z1394⟩,(R u71 Z1994 71),Z2656⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2790,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z3627,Z977,Z977⟩,Z1526,(R (R Z2249 u36 36) u48 48)⟩,⟨⟨Z471,Z2903,Z471,Z471⟩,⟨(R u7 Z1120 7),Z3828,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1659 1),(R u112 Z2369 112)⟩,⟨⟨(R u6 Z638 6),Z3204,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,Z3951,Z1274,Z1274⟩,(R Z1875 u5 5),Z2560⟩,⟨⟨(R u65 Z826 65),Z3432,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1414,Z4042,Z1414,Z1414⟩,(R u112 (R u100 Z2048 100) 112),Z2684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2721 u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3501,Z875,Z875⟩,⟨Z1457,Z4085,Z1457,Z1457⟩,Z2117⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2818,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z3715,Z1019,Z1019⟩,(R u91 Z1571 91),(R Z2301 u61 61)⟩,⟨⟨Z551,(R u121 Z2943 121),Z551,Z551⟩,⟨Z1172,Z3879,Z1172,Z1172⟩,Z1724,(R u112 Z2466 112)⟩,⟨⟨(R u7 Z688 7),(R u112 Z3307 112),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1320 u122 122),Z3979,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1920 6),Z2597⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2751,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z919 u27 27),Z3547,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨Z1485,Z4119,Z1485,Z1485⟩,Z2147⟩,⟨⟨(R u65 Z402 65),Z2855,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1054 u69 69),Z3763,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1616,Z2323⟩,⟨⟨Z572,Z3096,Z572,Z572⟩,⟨Z1202,Z3912,Z1202,Z1202⟩,(R Z1798 u107 107),(R u112 Z2487 112)⟩,⟨⟨(R u71 Z729 71),Z3335,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u91 Z1372 91),Z4003,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u7 Z1962 7),Z2641⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2771,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z956,Z3596,Z956,Z956⟩,⟨Z1511,Z4155,Z1511,Z1511⟩,(R u43 Z2183 43)⟩,⟨⟨Z448,Z2888,Z448,Z448⟩,⟨(R u70 Z1093 70),Z3803,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1633,(R u112 Z2356 112)⟩,⟨⟨Z612,Z3178,Z612,Z612⟩,⟨(R u121 Z1249 121),Z3934,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1847 100),(R u121 Z2525 121)⟩,⟨⟨(R u112 Z784 112),Z3386,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨(R u91 Z1402 91),Z4025,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z2002 71),Z2665⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2794,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3641,Z986,Z986⟩,Z1531,(R u100 Z2263 100)⟩,⟨⟨(R u43 Z478 43),Z2908,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1127 7),Z3833,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1675 65),Z2380⟩,⟨⟨(R u6 Z650 6),Z3208,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1283,Z3957,Z1283,Z1283⟩,Z1881,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z834 65),Z3437,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1418,Z4046,Z1418,Z1418⟩,Z2064,Z2688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u100 Z2693 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3446,Z847,Z847⟩,⟨Z1428,Z4056,Z1428,Z1428⟩,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨(R u71 Z303 71),Z2802,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z993,Z3665,Z993,Z993⟩,(R u63 Z1538 63),(R u112 Z2268 112)⟩,⟨⟨(R u91 Z506 91),(R u57 Z2927 57),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1144 71),Z3841,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u65 Z1684 65),(R u63 Z2396 63)⟩,⟨⟨(R u70 Z664 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1295 u58 58),Z3966,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1890,Z2579⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2728,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3512,Z884,Z884⟩,⟨Z1471,Z4093,Z1471,Z1471⟩,Z2124⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u63 Z2824 63),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z3722,Z1032,Z1032⟩,Z1592,Z2306⟩,⟨⟨Z556,(R u121 (R u91 Z3040 91) 121),Z556,Z556⟩,⟨Z1184,Z3899,Z1184,Z1184⟩,(R u100 Z1733 100),(R u112 Z2471 112)⟩,⟨⟨(R u7 Z701 7),Z3317,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1355 91),Z3984,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R u70 Z1935 70),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2758,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u91 Z929 91),Z3568,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1491,Z4135,Z1491,Z1491⟩,Z2161⟩,⟨⟨Z417,Z2860,Z417,Z417⟩,⟨(R u6 Z1065 6),Z3780,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1621,Z2328⟩,⟨⟨Z578,(R Z3102 u122 122),Z578,Z578⟩,⟨Z1213,Z3921,Z1213,Z1213⟩,(R u100 Z1831 100),(R u57 Z2497 57)⟩,⟨⟨Z745,Z3352,Z745,Z745⟩,⟨Z1387,Z4008,Z1387,Z1387⟩,(R u7 Z1974 7),Z2646⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2782,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z966,Z3615,Z966,Z966⟩,⟨Z1517,Z4162,Z1517,Z1517⟩,(R (R u43 Z2195 43) u59 59)⟩,⟨⟨Z457,Z2896,Z457,Z457⟩,⟨(R u70 Z1102 70),Z3816,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1638,Z2361⟩,⟨⟨Z622,Z3186,Z622,Z622⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3942,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1852,Z2537⟩,⟨⟨(R u1 Z802 1),Z3413,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u91 Z1407 91),Z4030,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R (R Z2033 u36 36) u48 48),Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3467,Z858,Z858⟩,⟨Z1440,Z4060,Z1440,Z1440⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z311 71),Z2806,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3690,Z1000,Z1000⟩,(R u63 Z1550 63),Z2280⟩,⟨⟨Z534,(R u121 Z2936 121),Z534,Z534⟩,⟨(R u71 Z1152 71),Z3868,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1701,(R u112 Z2410 112)⟩,⟨⟨(R u70 Z673 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1306,Z3970,Z1306,Z1306⟩,(R Z1901 u69 69),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2738,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3521,Z894,Z894⟩,⟨Z1478,Z4098,Z1478,Z1478⟩,Z2132⟩,⟨⟨(R u1 Z379 1),Z2836,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z3735,Z1039,Z1039⟩,(R Z1609 u64 64),Z2311⟩,⟨⟨Z560,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z560,Z560⟩,⟨Z1190,Z3903,Z1190,Z1190⟩,(R u43 Z1760 43),(R u112 Z2476 112)⟩,⟨⟨(R u71 Z714 71),Z3321,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1365 91),Z3990,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u70 Z1944 70),Z2626⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2762,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3582,Z937,Z937⟩,⟨Z1496,Z4147,Z1496,Z1496⟩,(R Z2167 u122 122)⟩,⟨⟨Z431,(R Z2881 u64 64),Z431,Z431⟩,⟨(R u6 Z1074 6),Z3786,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1625,Z2336⟩,⟨⟨Z596,(R u121 Z3137 121),Z596,Z596⟩,⟨(R u57 Z1223 57),Z3927,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1836 100),(R u57 Z2505 57)⟩,⟨⟨(R u112 Z769 112),Z3375,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1391,Z4012,Z1391,Z1391⟩,(R u71 Z1988 71),Z2651⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2786,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z974,Z3620,Z974,Z974⟩,Z1522,(R u43 Z2227 43)⟩,⟨⟨Z466,Z2900,Z466,Z466⟩,⟨(R u7 Z1113 7),Z3824,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1650 1),(R u112 Z2366 112)⟩,⟨⟨(R Z631 u69 69),Z3198,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1270,Z3946,Z1270,Z1270⟩,Z1866,Z2548⟩,⟨⟨(R u1 Z811 1),Z3424,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u91 Z1411 91),Z4037,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u112 (R u100 Z2042 100) 112),(R u100 Z2681 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3489,Z868,Z868⟩,⟨(R Z1453 u61 61),Z4081,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2107 121)⟩,⟨⟨Z315,(R u63 Z2814 63),Z315,Z315⟩,⟨Z1004,Z3710,Z1004,Z1004⟩,Z1563,(R Z2297 u61 61)⟩,⟨⟨Z548,(R u121 Z2940 121),Z548,Z548⟩,⟨Z1158,Z3876,Z1158,Z1158⟩,(R u100 Z1720 100),(R u112 Z2463 112)⟩,⟨⟨(R u70 Z679 70),(R u112 Z3304 112),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1317 u122 122),Z3974,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1914 6),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2748,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3534,Z898,Z898⟩,⟨Z1482,Z4116,Z1482,Z1482⟩,(R Z2141 u58 58)⟩,⟨⟨Z391,Z2845,Z391,Z391⟩,⟨Z1048,Z3746,Z1048,Z1048⟩,(R Z1613 u64 64),Z2317⟩,⟨⟨Z567,Z3083,Z567,Z567⟩,⟨Z1196,Z3907,Z1196,Z1196⟩,(R u100 Z1775 100),(R u112 Z2484 112)⟩,⟨⟨(R u71 Z723 71),Z3328,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1369 91),Z3998,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u70 Z1951 70),Z2632⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2767,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3591,Z951,Z951⟩,⟨Z1508,Z4151,Z1508,Z1508⟩,(R u43 Z2175 43)⟩,⟨⟨Z440,(R Z2885 u64 64),Z440,Z440⟩,⟨(R u70 Z1086 70),Z3792,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1629,Z2348⟩,⟨⟨Z607,(R u121 Z3150 121),Z607,Z607⟩,⟨(R u57 Z1235 57),Z3931,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1841 100),(R u121 Z2519 121)⟩,⟨⟨Z777,Z3382,Z777,Z777⟩,⟨Z1395,Z4019,Z1395,Z1395⟩,(R u71 Z1997 71),Z2658⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2791,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z979,Z3632,Z979,Z979⟩,Z1528,(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨Z472,Z2904,Z472,Z472⟩,⟨(R u7 Z1122 7),Z3829,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1661,(R u112 Z2371 112)⟩,⟨⟨(R u6 Z642 6),(R Z3205 u122 122),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1275,Z3952,Z1275,Z1275⟩,(R Z1876 u5 5),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z828 65),Z3433,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1415,Z4043,Z1415,Z1415⟩,(R u100 Z2049 100),(R u100 Z2685 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2722 u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3505,Z876,Z876⟩,⟨Z1459,Z4086,Z1459,Z1459⟩,Z2118⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2819,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z3716,Z1022,Z1022⟩,(R u91 Z1572 91),(R Z2302 u61 61)⟩,⟨⟨Z552,(R u121 Z2944 121),Z552,Z552⟩,⟨Z1174,Z3881,Z1174,Z1174⟩,Z1725,(R u112 Z2467 112)⟩,⟨⟨(R u7 Z694 7),Z3308,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1321 u122 122),Z3980,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),Z2600⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2752,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z924 u27 27),Z3557,(R Z924 u27 27),(R Z924 u27 27)⟩,⟨Z1486,Z4120,Z1486,Z1486⟩,Z2148⟩,⟨⟨(R u65 Z403 65),(R Z2856 u127 127),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z3767,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1617,Z2324⟩,⟨⟨Z574,Z3097,Z574,Z574⟩,⟨Z1204,Z3913,Z1204,Z1204⟩,(R u100 Z1826 100),Z2488⟩,⟨⟨(R u71 Z730 71),Z3337,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u91 Z1373 91),Z4004,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u7 Z1967 7),Z2642⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2776,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z961,Z3609,Z961,Z961⟩,⟨Z1512,Z4156,Z1512,Z1512⟩,(R u43 Z2188 43)⟩,⟨⟨Z450,Z2889,Z450,Z450⟩,⟨(R u70 Z1095 70),Z3805,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1634,(R u112 Z2357 112)⟩,⟨⟨Z613,(R (R (R Z3179 u58 58) u61 61) u64 64),Z613,Z613⟩,⟨(R u121 Z1251 121),Z3935,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1848 100),(R u121 Z2528 121)⟩,⟨⟨Z786,Z3388,Z786,Z786⟩,⟨(R u91 Z1403 91),Z4026,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z2003 71),(R Z2672 u36 36)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2796,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z3645,Z988,Z988⟩,Z1532,(R u100 Z2264 100)⟩,⟨⟨(R u43 Z481 43),Z2909,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u7 Z1129 7),Z3835,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1676 65),Z2382⟩,⟨⟨(R u6 Z651 6),(R Z3209 u122 122),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1291 u58 58),Z3958,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1883,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z835 65),Z3439,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1419,Z4049,Z1419,Z1419⟩,(R u57 (R u43 Z2067 43) 57),(R u100 Z2689 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2695,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3456,Z849,Z849⟩,⟨Z1430,Z4057,Z1430,Z1430⟩,(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨(R u71 Z308 71),Z2803,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z994,Z3668,Z994,Z994⟩,(R u63 Z1543 63),(R u100 Z2269 100)⟩,⟨⟨(R u91 Z512 91),(R u57 Z2928 57),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1146 71),Z3854,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1687,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z667 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1296,Z3967,Z1296,Z1296⟩,Z1892,Z2580⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2729,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3515,Z886,Z886⟩,⟨Z1475,Z4095,Z1475,Z1475⟩,Z2126⟩,⟨⟨Z368,Z2829,Z368,Z368⟩,⟨Z1034,Z3724,Z1034,Z1034⟩,Z1595,Z2307⟩,⟨⟨Z557,Z3052,Z557,Z557⟩,⟨Z1186,Z3900,Z1186,Z1186⟩,Z1736,(R u112 Z2473 112)⟩,⟨⟨(R u7 Z703 7),Z3318,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1356 91),Z3987,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u70 Z1938 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2759,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z931,Z3569,Z931,Z931⟩,⟨Z1492,Z4136,Z1492,Z1492⟩,(R Z2164 u122 122)⟩,⟨⟨Z421,Z2863,Z421,Z421⟩,⟨(R u6 Z1067 6),Z3782,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1622,Z2329⟩,⟨⟨Z579,Z3103,Z579,Z579⟩,⟨Z1214,Z3922,Z1214,Z1214⟩,(R u100 Z1832 100),(R u57 Z2499 57)⟩,⟨⟨Z751,Z3353,Z751,Z751⟩,⟨Z1388,Z4009,Z1388,Z1388⟩,(R u7 Z1976 7),Z2647⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2783,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z969,Z3616,Z969,Z969⟩,⟨Z1518,Z4163,Z1518,Z1518⟩,(R (R u43 Z2196 43) u59 59)⟩,⟨⟨Z459,Z2897,Z459,Z459⟩,⟨(R u70 Z1103 70),Z3817,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1639,Z2362⟩,⟨⟨Z625,Z3192,Z625,Z625⟩,⟨(R u121 Z1260 121),Z3943,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1854,Z2541⟩,⟨⟨(R u1 Z804 1),Z3415,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u91 Z1408 91),Z4032,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u100 Z2038 100),Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2704,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3469,Z860,Z860⟩,⟨(R Z1450 u61 61),Z4061,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 Z312 71),Z2807,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3696,Z1001,Z1001⟩,(R Z1555 u27 27),Z2283⟩,⟨⟨Z537,(R u121 Z2937 121),Z537,Z537⟩,⟨(R u71 Z1153 71),Z3873,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,(R u112 Z2412 112)⟩,⟨⟨(R u70 Z674 70),Z3301,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1307,Z3971,Z1307,Z1307⟩,(R Z1904 u69 69),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2742,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3522,Z895,Z895⟩,⟨Z1479,Z4099,Z1479,Z1479⟩,Z2135⟩,⟨⟨(R u1 Z382 1),Z2838,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z3737,Z1041,Z1041⟩,(R Z1610 u64 64),Z2313⟩,⟨⟨Z561,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z561,Z561⟩,⟨Z1191,Z3904,Z1191,Z1191⟩,(R u43 Z1763 43),(R u112 Z2477 112)⟩,⟨⟨(R u71 Z717 71),Z3323,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1366 91),Z3993,(R u91 Z1366 91),(R u91 Z1366 91)⟩,(R u70 Z1947 70),Z2627⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2764,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z939 91),Z3583,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨Z1497,Z4148,Z1497,Z1497⟩,(R Z2168 u122 122)⟩,⟨⟨Z433,Z2882,Z433,Z433⟩,⟨(R u6 Z1076 6),Z3787,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1626,Z2337⟩,⟨⟨Z599,(R u121 Z3138 121),Z599,Z599⟩,⟨(R u57 Z1225 57),Z3928,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1837 100),(R u57 Z2506 57)⟩,⟨⟨Z771,Z3376,Z771,Z771⟩,⟨Z1392,Z4015,Z1392,Z1392⟩,(R u71 Z1991 71),Z2652⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2787,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3623,Z975,Z975⟩,Z1523,(R u43 Z2233 43)⟩,⟨⟨Z468,Z2901,Z468,Z468⟩,⟨(R u7 Z1116 7),Z3826,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1653 1),(R u112 Z2367 112)⟩,⟨⟨Z633,Z3199,Z633,Z633⟩,⟨Z1271,Z3947,Z1271,Z1271⟩,Z1869,Z2553⟩,⟨⟨(R u65 Z821 65),Z3425,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1412,Z4039,Z1412,Z1412⟩,(R u100 Z2043 100),Z2682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3491,Z872,Z872⟩,⟨(R Z1454 u61 61),Z4083,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2109 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u63 Z2815 63),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1008,Z3712,Z1008,Z1008⟩,(R u91 Z1565 91),(R Z2299 u61 61)⟩,⟨⟨Z549,(R u121 Z2941 121),Z549,Z549⟩,⟨Z1163,Z3877,Z1163,Z1163⟩,(R u100 Z1721 100),(R u112 Z2464 112)⟩,⟨⟨Z682,Z3305,Z682,Z682⟩,⟨(R Z1318 u122 122),Z3975,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1915 6),Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2749,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3545,Z902,Z902⟩,⟨Z1483,Z4117,Z1483,Z1483⟩,(R Z2142 u58 58)⟩,⟨⟨(R u65 Z396 65),(R Z2853 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3749,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2318⟩,⟨⟨Z569,Z3085,Z569,Z569⟩,⟨Z1198,Z3908,Z1198,Z1198⟩,(R u100 Z1778 100),(R u112 Z2485 112)⟩,⟨⟨(R u71 Z726 71),Z3331,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1370 91),Z4001,(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z1952,Z2636⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2768,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3593,Z952,Z952⟩,⟨Z1509,Z4153,Z1509,Z1509⟩,(R u43 Z2177 43)⟩,⟨⟨Z442,Z2886,Z442,Z442⟩,⟨(R u70 Z1089 70),Z3793,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1630,(R Z2351 u48 48)⟩,⟨⟨Z609,(R Z3155 u127 127),Z609,Z609⟩,⟨(R Z1237 u27 27),Z3932,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u100 Z1842 100),(R u121 Z2522 121)⟩,⟨⟨(R u112 Z778 112),Z3384,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨(R Z1396 u27 27),Z4021,(R Z1396 u27 27),(R Z1396 u27 27)⟩,(R u71 Z1999 71),Z2660⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2792,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z981,Z3633,Z981,Z981⟩,Z1529,(R u112 Z2261 112)⟩,⟨⟨Z473,Z2906,Z473,Z473⟩,⟨(R u7 Z1124 7),Z3830,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨(R u6 Z644 6),(R Z3206 u122 122),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1277,Z3953,Z1277,Z1277⟩,Z1879,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z830 65),Z3434,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1416,Z4044,Z1416,Z1416⟩,(R u112 Z2051 112),Z2686⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2724 u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3508,Z878,Z878⟩,⟨Z1460,Z4087,Z1460,Z1460⟩,Z2119⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u63 Z2820 63),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z3718,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1584 u127 127),Z2303⟩,⟨⟨Z553,(R (R u121 Z2945 121) u122 122),Z553,Z553⟩,⟨Z1176,Z3896,Z1176,Z1176⟩,Z1727,(R u112 Z2468 112)⟩,⟨⟨(R u7 Z695 7),(R u112 Z3309 112),(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1350 91),Z3981,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u6 Z1923 6),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2753,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3563,Z925,Z925⟩,⟨Z1487,Z4121,Z1487,Z1487⟩,Z2150⟩,⟨⟨(R u65 Z405 65),(R Z2857 u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3775,Z1057,Z1057⟩,Z1618,Z2325⟩,⟨⟨Z575,(R Z3099 u122 122),Z575,Z575⟩,⟨Z1207,Z3914,Z1207,Z1207⟩,(R u100 Z1827 100),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z732 71),Z3339,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u91 Z1374 91),Z4005,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u7 Z1968 7),Z2643⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2779,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z962,Z3610,Z962,Z962⟩,⟨Z1513,Z4158,Z1513,Z1513⟩,(R (R u43 Z2191 43) u59 59)⟩,⟨⟨Z451,Z2890,Z451,Z451⟩,⟨(R u70 Z1097 70),Z3806,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1635,(R u112 Z2358 112)⟩,⟨⟨Z616,(R (R (R Z3180 u58 58) u61 61) u64 64),Z616,Z616⟩,⟨(R u121 Z1252 121),Z3936,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1849 100),(R u121 Z2529 121)⟩,⟨⟨Z792,Z3390,Z792,Z792⟩,⟨(R u91 Z1404 91),Z4027,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z2004 71),Z2674⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2797,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z3651,Z990,Z990⟩,Z1533,Z2265⟩,⟨⟨(R Z495 u27 27),Z2910,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u7 Z1130 7),Z3837,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1679 65),(R u43 Z2393 43)⟩,⟨⟨(R u6 Z653 6),(R Z3210 u122 122),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1292 u58 58),Z3961,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1884,Z2568⟩,⟨⟨(R u65 Z837 65),Z3441,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1420,Z4050,Z1420,Z1420⟩,(R u57 Z2070 57),(R u100 Z2690 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472484 ok2472484)
