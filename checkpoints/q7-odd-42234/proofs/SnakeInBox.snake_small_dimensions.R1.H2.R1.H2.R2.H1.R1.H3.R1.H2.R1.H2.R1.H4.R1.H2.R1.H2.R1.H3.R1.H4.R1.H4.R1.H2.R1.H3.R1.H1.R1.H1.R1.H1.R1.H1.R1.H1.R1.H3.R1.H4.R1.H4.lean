import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12617949332) (lf 8265136760400524181660) (lf 3391803)) (node (lf 1543675923) (lf 5033730115) (lf 1612349146651181094) (lf 3424627)) (node (lf 10805829783) (lf 8560262142083443753096) (lf 1135037413930598572) (lf 12483354682)) (node (lf 1044931881915941000) (lf 1794263) (lf 1720444884026638398) (lf 16912679036))) (node (node (node (lf 73735) (lf 16644866148) (lf 73735) (lf 73735)) (lf 105016045559979) (lf 123710025195679) (lf 3244363)) (node (lf 7822230220957683957892) (lf 125907571876035) (lf 136904835915977) (lf 3383707)) (node (lf 725166411895472272) (lf 6241787981) (lf 69826438291503) (lf 15704580202)) (node (lf 1053944579064430763) (lf 14564384967) (lf 141304157634784) (lf 13423247432))) (node (node (lf 630801) (lf 103916399665325) (lf 141302345490641) (lf 3277151)) (node (lf 32437539397651) (lf 127007486189767) (lf 13355938164155175485482) (lf 12483338298)) (node (lf 95119098552483) (lf 5302214727) (lf 202317522141232) (lf 13422960712)) (node (lf 15906250925) (lf 8265118743802991411352) (lf 3178761) (lf 125356808634426))) (node (node (lf 1302663) (lf 8523341883) (lf 6913024035) (lf 3424615)) (node (lf 12684861595) (lf 119310502125765) (lf 68726792478797) (lf 15704563818)) (node (lf 6912598055) (lf 6510223439) (lf 1711436585126035516) (lf 2031761)) (node (lf 12819226791) (lf 68725987057693) (lf 3277077) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 15705260138) (lf 1335443) (lf 1335443)) (lf 417815) (lf 53332690001999) (lf 3547567)) (node (lf 10134659219) (lf 13624713411) (lf 131407277777063) (lf 3252619)) (node (lf 12819095707) (lf 120410282221763) (lf 1957999) (lf 14228185172)) (node (lf 58827831861283) (lf 1794195) (lf 140203773386943) (lf 13423149128))) (node (node (node (lf 1122439) (lf 16644882534) (lf 1122439) (lf 1122439)) (lf 104466222637226) (lf 140202699612367) (lf 3375445)) (node (lf 7895918115861830975622) (lf 8412634141899923931268) (lf 136904835899561) (lf 3506559)) (node (lf 1335331) (lf 13758980293) (lf 140203773485263) (lf 16912539772)) (node (lf 7315234859) (lf 136904298930391) (lf 3219847) (lf 15033860192))) (node (node (lf 1679505) (lf 139100906021021) (lf 9445746397716005191888) (lf 3408225)) (node (lf 120407194820755) (lf 127008023109831) (lf 131407411765419) (lf 14228168788)) (node (lf 125905692565667) (lf 14027448523) (lf 141303956185305) (lf 14362484822)) (node (lf 1433647) (lf 14832853195) (lf 3195149) (lf 138550948364346))) (node (node (lf 1695903) (lf 8523341855) (lf 1603340847750594596) (lf 3391851)) (node (lf 14832378013) (lf 119310502125705) (lf 7315693613) (lf 16912523388)) (node (lf 127005338443943) (lf 6510223433) (lf 139104127525053) (lf 17046839422)) (node (lf 1450033) (lf 12839492374438441746460) (lf 3277089) (lf 126458065109076)))) (node (node (node (node (lf 73733) (lf 125359358771296) (lf 73733) (lf 73733)) (lf 1396149972701069334) (lf 69825498701855) (lf 3342663)) (node (lf 1220629) (lf 1613893) (lf 130857454854310) (lf 3375485)) (node (lf 8191210140627843104918) (lf 129207314768067) (lf 8523735143) (lf 1785991)) (node (lf 129204227498147) (lf 186922681532436) (lf 140203706269886) (lf 15033761888))) (node (node (node (lf 1122313) (lf 138554169589866) (lf 1122313) (lf 1122313)) (lf 104466155389082) (lf 9371954918370892693662) (lf 3490133)) (node (lf 119307817394325) (lf 1630279) (lf 1117020816129425576) (lf 1187973)) (node (lf 6644129827) (lf 15906513101) (lf 1144045712696983758) (lf 1245329)) (node (lf 7315234853) (lf 136904298930389) (lf 3326211) (lf 2031796))) (node (node (lf 918828892453732484) (lf 1135011022429847708) (lf 9445746397715736690848) (lf 3514795)) (node (lf 981871590655615122) (lf 1646665) (lf 130857655943338) (lf 1785989)) (node (lf 125906229469349) (lf 13893198023) (lf 16712007896) (lf 15033573472)) (node (lf 7449468967) (lf 14967070875) (lf 3326221) (lf 14631370824))) (node (node (lf 139273) (lf 139650796044462) (lf 130307766132901) (lf 3375473)) (node (lf 8117414157133615939732) (lf 128106595131529) (lf 139104127639781) (lf 1187975)) (node (lf 1035923583082487942) (lf 123709085556937) (lf 139104060407996) (lf 14228324436)) (node (lf 97318323159184) (lf 123709890977949) (lf 3326245) (lf 139652204838996)))) (node (node (node (node (lf 1122437) (lf 138553498501216) (lf 1122437) (lf 1122437)) (lf 94902964506261946789871642) (lf 12913288357932668928030) (lf 3457353)) (node (lf 99516339658901) (lf 55530505183301) (lf 130857387475110) (lf 3473789)) (node (lf 10625756950164884652048) (lf 5167996997) (lf 8523735087) (lf 15301927012)) (node (lf 129205167055019) (lf 52232641372183) (lf 141304224751841) (lf 2031784))) (node (node (node (lf 7379382255801213173892) (lf 139654889193596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 68723570860077) (lf 1585320401457348688) (lf 3473751)) (node (lf 972861642219094152) (lf 56630687883331) (lf 59930565173291) (lf 1376389)) (node (lf 93469629776035) (lf 8707854109071898132676) (lf 1144045712428351662) (lf 1474705)) (node (lf 12684992683) (lf 123709622395033) (lf 3482023) (lf 116560715481146))) (node (node (lf 9961593105864873607174) (lf 8523341883) (lf 6778806339) (lf 3457381)) (node (lf 6241361941) (lf 1477220814650114056) (lf 7315742797) (lf 15301910628)) (node (lf 8412526040113757855876) (lf 16040845519) (lf 208915598770268) (lf 15436226662)) (node (lf 16040468655) (lf 53332555767885) (lf 3260687) (lf 128656283091016))) (node (node (lf 1187977) (lf 4228259873) (lf 127558718357668) (lf 3482023)) (node (lf 6375596059) (lf 7969930299079227113608) (lf 139104127639725) (lf 1376391)) (node (lf 1044931881915957412) (lf 1761493) (lf 210015244632126) (lf 15302066276)) (node (lf 3959840803) (lf 139103322218701) (lf 3309867) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 15034171488) (lf 1204359) (lf 1204359)) (lf 12148048020) (lf 9298167940976811278492) (lf 3522875)) (node (lf 1812111379) (lf 5033746499) (lf 1612345298024710182) (lf 3473779)) (node (lf 12819112095) (lf 1663051) (lf 1067481769849749676) (lf 13422362631)) (node (lf 1400875) (lf 1761475) (lf 141304358887647) (lf 17046896766))) (node (node (node (lf 188423) (lf 138553766936676) (lf 188423) (lf 188423)) (lf 105016045559963) (lf 140202833862863) (lf 3342667)) (node (lf 1237015) (lf 125907840311491) (lf 136904835915945) (lf 3408255)) (node (lf 1008894837821505680) (lf 6241755205) (lf 140203773485287) (lf 2031623)) (node (lf 1417261) (lf 122610110881991) (lf 3162371) (lf 14228553812))) (node (node (lf 9887797121271134814212) (lf 103916399665309) (lf 141302345490593) (lf 3318163)) (node (lf 1270031589472165906) (lf 127008023060679) (lf 131407546245323) (lf 13422362629)) (node (lf 99517145063587) (lf 6375989319) (lf 202317387923504) (lf 14227767313)) (node (lf 12684992677) (lf 9150562459341049888920) (lf 3211529) (lf 126456320278586))) (node (node (lf 1433735) (lf 69823216705583) (lf 7181459523) (lf 3457383)) (node (lf 14832345243) (lf 128106595147973) (lf 68726792478765) (lf 2031621)) (node (lf 10847144907794593103878) (lf 53331750395977) (lf 141304224653533) (lf 16912449553)) (node (lf 16040452263) (lf 68725718556749) (lf 3162395) (lf 14631469140)))) (node (node (node (node (lf 1597603) (lf 2031834) (lf 1597603) (lf 1597603)) (lf 319511) (lf 69825498701911) (lf 3178821)) (node (lf 10403094675) (lf 13624729795) (lf 128108608413863) (lf 3449251)) (node (lf 12819095703) (lf 129206375243971) (lf 7449960551) (lf 14362001415)) (node (lf 10994520702001000833058) (lf 1744981) (lf 140754603065566) (lf 14228455508))) (node (node (node (lf 1237127) (lf 138553901154406) (lf 1237127) (lf 1237127)) (lf 104466222637210) (lf 140202699612319) (lf 3391829)) (node (lf 963853893275631750) (lf 8412670170696942895236) (lf 128108474212521) (lf 1105925)) (node (lf 2617548835) (lf 14832738507) (lf 140203773485231) (lf 17046683655)) (node (lf 4094042157) (lf 123709622509721) (lf 3227907) (lf 15302295652))) (node (node (lf 1417373) (lf 139100905971885) (lf 8302034753247350751392) (lf 3440993)) (node (lf 120409073901723) (lf 7896134315035445444742) (lf 130857723322570) (lf 14362001413)) (node (lf 125906229436579) (lf 14027448519) (lf 140754200363224) (lf 1785873)) (node (lf 3288719403) (lf 14832853147) (lf 3244301) (lf 139650460008506))) (node (node (lf 1695919) (lf 140200551866543) (lf 1603336999258325028) (lf 3441003)) (node (lf 12684861589) (lf 119311039013061) (lf 8389501005) (lf 17046683653)) (node (lf 127005338427555) (lf 101553310987325458780586000) (lf 140754468831452) (lf 1376408)) (node (lf 401455) (lf 123709890978005) (lf 3178789) (lf 128657088397396)))) (node (node (node (node (lf 172037) (lf 126458870415456) (lf 172037) (lf 172037)) (lf 1531963) (lf 69825364418639) (lf 3375433)) (node (lf 46731190509587) (lf 46734143692867) (lf 1071984270166769830) (lf 3391869)) (node (lf 1318945) (lf 981897982156300482) (lf 7449927759) (lf 15033171975)) (node (lf 129205167038635) (lf 1531274456545656852) (lf 141304359002361) (lf 15302197348))) (node (node (node (lf 1188959098322862084) (lf 139653681234026) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1548349) (lf 1843297) (lf 3359063)) (node (lf 119307280490633) (lf 47833655337027) (lf 1049465172316979368) (lf 1245189)) (node (lf 11208532131) (lf 14832738501) (lf 1144045712696983726) (lf 1376273)) (node (lf 7315365933) (lf 136903762026697) (lf 3350935) (lf 16912908412))) (node (node (lf 253969) (lf 1135011022027194524) (lf 9445746396616225063072) (lf 3375461)) (node (lf 1286173) (lf 44535120453701) (lf 1941613) (lf 15033171973)) (node (lf 125906229502117) (lf 16040714443) (lf 140754200363224) (lf 15301640209)) (node (lf 11879702699) (lf 14698504347) (lf 3162383) (lf 123158724870216))) (node (node (lf 270353) (lf 139650796044446) (lf 128108474179749) (lf 3408241)) (node (lf 1302559) (lf 128107668971721) (lf 130307900350669) (lf 1245191)) (node (lf 1035923583015338118) (lf 941365585509941392) (lf 2089087) (lf 14362542166)) (node (lf 483379) (lf 139103053766869) (lf 3227943) (lf 14631485526)))) (node (node (node (node (lf 1220741) (lf 139653010145376) (lf 1220741) (lf 1220741)) (lf 11584834534455804051498) (lf 123710025195735) (lf 3490121)) (node (lf 117110136316053) (lf 55531042054213) (lf 136904835916005) (lf 3506557)) (node (lf 123705863954589) (lf 6241755211) (lf 69826438324327) (lf 15435874311)) (node (lf 129205167022243) (lf 188022797295686) (lf 141304291885304) (lf 16912810108))) (node (node (lf 7379454313395251101828) (lf 68723570860061) (lf 1585320401457348640) (lf 3490135)) (node (lf 972865490711134344) (lf 56630687948871) (lf 13355938164705535475786) (lf 1474565)) (node (lf 1351717) (lf 1695823) (lf 202317522370640) (lf 12482723857)) (node (lf 15906218155) (lf 136904298930329) (lf 3514795) (lf 117660227125306))) (node (node (lf 1302673) (lf 1040447) (lf 6778806307) (lf 3506533)) (node (lf 6241624093) (lf 1477224663142154248) (lf 7315742765) (lf 15435874309)) (node (lf 1368103) (lf 8781650092566125297862) (lf 208915598770236) (lf 15704342545)) (node (lf 11745452199) (lf 68725987057749) (lf 3326223) (lf 16644636744))) (node (node (lf 1319057) (lf 401441) (lf 129757741613220) (lf 3506545)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 139104127590605) (lf 1474567)) (node (lf 8560081976655523119240) (lf 1794261) (lf 210015244501054) (lf 15436284006)) (node (lf 3959840787) (lf 139103322218653) (lf 3359031) (lf 128657222615126))))) (node (node (node (node (node (lf 1335431) (lf 15302606948) (lf 1335431) (lf 1335431)) (lf 103366241058964) (lf 9298167940976408625308) (lf 3350935)) (node (lf 1812127763) (lf 6644359235) (lf 1612349146650951718) (lf 3506547)) (node (lf 14966595743) (lf 1486230763086635074) (lf 1135037413930401964) (lf 13422878792)) (node (lf 58827831877675) (lf 1761427) (lf 141304358887615) (lf 1474728))) (node (node (node (lf 319495) (lf 139653278580836) (lf 319495) (lf 319495)) (lf 103916399583387) (lf 122610245099727) (lf 3178833)) (node (lf 5838659603) (lf 125907840344261) (lf 128108608430249) (lf 3441023)) (node (lf 1008894837821472912) (lf 7315497029) (lf 131407411994831) (lf 2031751)) (node (lf 3288703019) (lf 999917878962077846) (lf 3187075) (lf 14362771542))) (node (node (lf 1286289) (lf 139100906021045) (lf 141302345474265) (lf 3342687)) (node (lf 120407194837147) (lf 127007486173379) (lf 131407546245291) (lf 13422862408)) (node (lf 125905424130211) (lf 7449731143) (lf 811059) (lf 14228267092)) (node (lf 15906218149) (lf 14967087323) (lf 3227913) (lf 128655343566906))) (node (node (lf 1695879) (lf 69823216705567) (lf 1876069) (lf 3506535)) (node (lf 10805813397) (lf 110514274869385) (lf 8389501029) (lf 2031749)) (node (lf 96218610196643) (lf 5436448841) (lf 141304224653501) (lf 16912621692)) (node (lf 16040583343) (lf 68725718556701) (lf 3244315) (lf 123159530176596)))) (node (node (node (node (lf 873787397950718084) (lf 16913219708) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228276263) (lf 53332690001951) (lf 3342661)) (node (lf 1220755) (lf 1630403) (lf 131407143297191) (lf 3187075)) (node (lf 14966579351) (lf 129207314784459) (lf 8523735147) (lf 14362402902)) (node (lf 10994736874783114616866) (lf 186923151433796) (lf 140754603065534) (lf 14362673238))) (node (node (node (lf 1368199) (lf 139653412798566) (lf 1368199) (lf 1368199)) (lf 855787295844155546) (lf 8265145767599913156766) (lf 3424597)) (node (lf 963857191810515078) (lf 8412670172895966150788) (lf 136904835670185) (lf 1187845)) (node (lf 2885984291) (lf 15906480331) (lf 140203773452495) (lf 17046757502)) (node (lf 7315267629) (lf 136903762043081) (lf 3260675) (lf 15436513382))) (node (node (lf 1679517) (lf 139100905971869) (lf 9445746397716005191840) (lf 3473761)) (node (lf 120409073868947) (lf 8486466154191170060422) (lf 130857723322538) (lf 14362386518)) (node (lf 99517413531813) (lf 14966989007) (lf 17181909224) (lf 1786001)) (node (lf 4228259887) (lf 121510733373595) (lf 3260685) (lf 116561655005256))) (node (node (lf 927837191354318982) (lf 140200551866527) (lf 1603340847750348836) (lf 3457387)) (node (lf 14832345237) (lf 128107132035269) (lf 8389500973) (lf 17046741118)) (node (lf 783718705347707014) (lf 114912858317001) (lf 140754468831420) (lf 1474712)) (node (lf 401453) (lf 123709890977997) (lf 3227941) (lf 16644735060)))) (node (node (node (node (lf 303109) (lf 128657893703776) (lf 303109) (lf 303109)) (lf 34638710399019) (lf 69825364418591) (lf 3408201)) (node (lf 1243008891726479364) (lf 55531042021443) (lf 127558852591782) (lf 3416479)) (node (lf 6509830175) (lf 1053955576194228418) (lf 7449927727) (lf 15033491552)) (node (lf 102816082649251) (lf 121510599237829) (lf 141304359002337) (lf 15436415078))) (node (node (node (lf 110512261243017) (lf 16913465468) (lf 110512261243017) (lf 110512261243017)) (lf 4094124077) (lf 53332690051153) (lf 3408215)) (node (lf 720660063086346376) (lf 47834058006599) (lf 1117020816129196200) (lf 1245317)) (node (lf 11476967587) (lf 15906480325) (lf 1076488969238724782) (lf 1376401)) (node (lf 11879686315) (lf 136903762026649) (lf 3416479) (lf 17047126142))) (node (node (lf 385041) (lf 1564735) (lf 6913040483) (lf 3391845)) (node (lf 2214830107) (lf 1477224663142154308) (lf 7315742821) (lf 15033475168)) (node (lf 6641602578041397330052) (lf 14966972615) (lf 140754200363224) (lf 15302008932)) (node (lf 11879702695) (lf 999920078253801626) (lf 3211535) (lf 125357748158536))) (node (node (lf 401425) (lf 139650795946142) (lf 129757943210180) (lf 3441009)) (node (lf 2214846491) (lf 128107132035209) (lf 130307900350637) (lf 1245319)) (node (lf 128104447385737) (lf 1008921229322190992) (lf 69826438225983) (lf 1786008)) (node (lf 417827) (lf 139103053766861) (lf 3162411) (lf 123159664394326)))) (node (node (node (node (lf 1351813) (lf 126459138850916) (lf 1351813) (lf 1351813)) (lf 11584834534455804051482) (lf 123710025195727) (lf 3162443)) (node (lf 117110136348821) (lf 55531042086981) (lf 128108608659657) (lf 3539325)) (node (lf 123705863954585) (lf 7315497035) (lf 61030076833839) (lf 15436144742)) (node (lf 837765199746654370) (lf 188022797295638) (lf 141304291885280) (lf 17047027838))) (node (node (lf 237585) (lf 8389107757) (lf 1585320401457250336) (lf 3277149)) (node (lf 972865490711117960) (lf 98530627489893313900199942) (lf 13355938164705535475754) (lf 1474693)) (node (lf 55528357404707) (lf 5436465227) (lf 202317522370608) (lf 12483436602)) (node (lf 11879686309) (lf 136903761928345) (lf 3547567) (lf 14631256122))) (node (node (lf 1433745) (lf 8523341871) (lf 7181492323) (lf 3359079)) (node (lf 10805813403) (lf 1477224663142137864) (lf 68726792478821) (lf 15436128358)) (node (lf 56628003266595) (lf 1712209) (lf 208915598639164) (lf 15704662122)) (node (lf 12819226795) (lf 53332555767837) (lf 3522835) (lf 138551887888456))) (node (node (lf 1450129) (lf 1441185969645944864) (lf 1892455) (lf 3359091)) (node (lf 6375858207) (lf 8560262138234951729288) (lf 139104127590573) (lf 1474695)) (node (lf 1044928033423917192) (lf 1745091) (lf 1720444884026638398) (lf 15704719466)) (node (lf 103915996881045) (lf 139103053717709) (lf 3424567) (lf 16644751446))))) (node (node (node (node (node (lf 1597575) (lf 15436824678) (lf 1597575) (lf 1597575)) (lf 103366241058964) (lf 1826911) (lf 3522881)) (node (lf 10109040946669330530323) (lf 13356277955) (lf 131407277777095) (lf 3539315)) (node (lf 10671579287) (lf 120410416455883) (lf 1135037413527748780) (lf 14227767303)) (node (lf 58827831894059) (lf 1794243) (lf 141304358756543) (lf 12483625018))) (node (node (node (lf 581639) (lf 128658296356966) (lf 581639) (lf 581639)) (lf 105015911211163) (lf 140202699612375) (lf 3342673)) (node (lf 5838725143) (lf 7822338331541218279556) (lf 136904835899593) (lf 3473791)) (node (lf 1008894837687255184) (lf 14027432139) (lf 131407411994799) (lf 16912449543)) (node (lf 3020251173) (lf 136903762043093) (lf 3195139) (lf 1786036))) (node (node (lf 1417361) (lf 139100906021037) (lf 123709890961569) (lf 3375457)) (node (lf 120409073885339) (lf 127008023044291) (lf 130307900137643) (lf 14227767301)) (node (lf 99517413499043) (lf 7449862223) (lf 24831082546) (lf 14362001425)) (node (lf 15906349229) (lf 122610379350171) (lf 3178765) (lf 16644522042))) (node (node (lf 1433759) (lf 8523341871) (lf 1603340847750594628) (lf 3359083)) (node (lf 12684894365) (lf 119311039013063) (lf 7315693645) (lf 16912449541)) (node (lf 127004935774371) (lf 6510223437) (lf 141304224522429) (lf 17046683665)) (node (lf 8781505959783715651750) (lf 12839366271999003951132) (lf 3277083) (lf 125358553464916)))) (node (node (node (node (lf 1089541) (lf 17047437438) (lf 1089541) (lf 1089541)) (lf 4228177943) (lf 69825498701903) (lf 3211591)) (node (lf 10403111059) (lf 1663171) (lf 130857454854342) (lf 3219847)) (node (lf 14966841503) (lf 129207314800843) (lf 7449960495) (lf 1785863)) (node (lf 102815948431523) (lf 186923151433748) (lf 140754602934462) (lf 1786024))) (node (node (node (lf 1630343) (lf 16644915306) (lf 1630343) (lf 1630343)) (lf 103366643761306) (lf 9371954918371161129118) (lf 3473749)) (node (lf 88520954912905) (lf 8412670172896167501956) (lf 1117020816129425608) (lf 1089553)) (node (lf 3422855203) (lf 14027432133) (lf 140203773452463) (lf 1245201)) (node (lf 4094009381) (lf 136903762043033) (lf 3285391) (lf 15704948842))) (node (node (lf 1679533) (lf 851282596235411612) (lf 9445746397716005126304) (lf 3490145)) (node (lf 837756402579759250) (lf 8486466157489704943750) (lf 129758144315562) (lf 1785861)) (node (lf 125905692598437) (lf 16040730831) (lf 17181909208) (lf 15033171985)) (node (lf 4228243495) (lf 14967070923) (lf 3293453) (lf 117661166649416))) (node (node (lf 1187857) (lf 105015844126878) (lf 130307766132933) (lf 3285391)) (node (lf 14832607389) (lf 128107668906181) (lf 68726792429613) (lf 1105937)) (node (lf 1035920284480454790) (lf 123709085573325) (lf 140754468700348) (lf 12483493946)) (node (lf 97318457409680) (lf 139103322218715) (lf 3309861) (lf 138552693194836)))) (node (node (node (node (lf 565253) (lf 16644833376) (lf 565253) (lf 565253)) (lf 33539064487979) (lf 12913153249393488019486) (lf 3424585)) (node (lf 99516071190675) (lf 46734412161093) (lf 1071984270166769830) (lf 3441021)) (node (lf 6509830173) (lf 1679437) (lf 8523735119) (lf 15301640199)) (node (lf 129204361715875) (lf 1761367) (lf 141304358969569) (lf 15704850538))) (node (node (node (lf 6198790635083801870468) (lf 17047683198) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8389107771) (lf 53332690051105) (lf 3424599)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 1925227) (lf 1376261)) (node (lf 11476983971) (lf 15906611405) (lf 1144045712696787118) (lf 1474577)) (node (lf 11611234469) (lf 136904298930377) (lf 3449251) (lf 109963645616186))) (node (node (lf 647185) (lf 516155) (lf 7181475939) (lf 3424613)) (node (lf 1946378261) (lf 12101424440460528091144) (lf 8389501035) (lf 15301640197)) (node (lf 8412490009117514285188) (lf 16040714439) (lf 2072701) (lf 15435874321)) (node (lf 12819243183) (lf 1810525) (lf 3244303) (lf 126457259802696))) (node (node (lf 663569) (lf 4228358193) (lf 129757943210148) (lf 3457393)) (node (lf 2080595991) (lf 8560262142083443769540) (lf 139104127639757) (lf 1376263)) (node (lf 792726454291169416) (lf 1008921229322158224) (lf 210015244632158) (lf 15033630816)) (node (lf 417811) (lf 139103053766813) (lf 3244331) (lf 125358687682646)))) (node (node (node (node (lf 1613957) (lf 128658162139236) (lf 1613957) (lf 1613957)) (lf 11584834534455803985946) (lf 140202833862875) (lf 3195211)) (node (lf 7822122132367603810436) (lf 97926681079912863791333380) (lf 128108608659625) (lf 3359103)) (node (lf 123705863938201) (lf 5436448837) (lf 69826438291535) (lf 15704342535)) (node (lf 1053937981860438178) (lf 188022327394326) (lf 141304291852512) (lf 12483723322))) (node (node (lf 368657) (lf 8389107741) (lf 1585320401323032608) (lf 3211615)) (node (lf 1269787) (lf 127007083520195) (lf 13355938164705535279146) (lf 12482723845)) (node (lf 1315075282931302404) (lf 6376005711) (lf 1657385143260282928) (lf 13422362641)) (node (lf 12685025453) (lf 9150593986187843240136) (lf 3383707) (lf 123157785346106))) (node (node (lf 1695889) (lf 8523341855) (lf 6913024067) (lf 3408231)) (node (lf 10537361557) (lf 114912455614661) (lf 59930565189709) (lf 15704342533)) (node (lf 6912532515) (lf 5436465225) (lf 1711436585126035516) (lf 2031633)) (node (lf 16040452267) (lf 68725987057741) (lf 3195157) (lf 139651399532616))) (node (node (lf 1712273) (lf 4765294659) (lf 1612349146651181126) (lf 3391859)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 1135037413930598604) (lf 12482723847)) (node (lf 1044931881915957384) (lf 1745043) (lf 1720444884026638398) (lf 2031768)) (node (lf 12617949348) (lf 139103053717661) (lf 3359035) (lf 138552827412566))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xebc2a7494984b615fa4a3c49b0a71251603f807905fe24fe256873492770da421c48b1916219fa2fec68b0bf9247e35289138d161982473c2b706d20e6c31985bf0c8e10e2432c6350d2a19fa32ac2b7053616e61cd8865071916de119855c878b0f143a645a580ba016c122826e874f0e9c3a8840187761cc21d3c7690eba0e9c2d243ad874e1d742008769075a1d442d2c40b11cd0eb61d68549074e1d7422b84650092011c1db83b10e821d1414d888f0cb216e4317838d0a060f5c2b543ad88021da43ae8549074e115c03f807b0eca137423486530caa195c2df85b50b6e1a7c3398697075a1d4428685770ab2101c1eb844e88030e9c3ae845708021d9426e84690cae16dc34b85a50e820ecc1db891f0e8916963ae8457074e10043b284dd08d219642dc862f0a9201fc03d893f0e8a0a6c1c683d707b616943a84867883e113a200c3a70eba115c49d86590b7218bc2a484650092011c281856b07ae10043a883b707621d0443387448803152402384650092140c2b5843312260f5c32c85b90c5e152402f805d009201141c5838d08020a6c3a084a10a6a0f142c54943877a1cc24a0c50d0aed239e22b84d50a1a239c234493f876a1cc21d6c3ad0ed124f620385090b1524ee26a846892730fbc2b748a991520e9c3ae845708d122a626a875c8c0f243c14d88a88b7b16f430349378d3e16fc3298468926b146c23f49338a1a24b2498c769125b102c2bb455f87b6157c1c743a78eba115c09d83a70b6a197c3b0892d0e69157e46e855e8cfb16fc33e492f908224721d6c4d50a1a14ec2bb836908161d041d68748925b01f403c81770302056c25188570eb124ae2af88419082195a494c751124f0da429d492586d2150a491c2b70905248628d8480874f0e9c39a467d83e619f248fc75107b61562318c25b0c61137e22b84df053a119a48ec4dd0ab5246e2c9856a923315ac3b243a7827601f403c83a70eb21d842518180922f1424247491188ae135423345a78d1e169a2e4c5c900b10e9e3ae845709aa142c32a813b08ce1d84148847d12221d0414d8745074e0ec43a48751109f0adc1b4853b0ce21a84427491180fe01f403c805f00ba1bc41d684ad02f6244417d491586f61d12489c74507e61d32488c17300160b3a2e3c5c70085243e14d84668b4b113c20f874c8b4716942d1490d88361d32485c2b70735210e421862c9213119c4218656920f0bec3a049058536119c453838c91f70a3c47d83c90ad515f612c857c8c3b1a3430e490385120ca415649018aba23fe34885bf0d3e212a47ec16b092923ee195831291f30ccc15348f786660ab242dc3f710b523d6160848e91e7054410146198cf21862478c4d308e923be13088d0918f070c02846b384b615e2104c6e304121acc2a780170022231a46ac5bf0c660e6a457c5590d6f228434842d7875e1542104c6e305ae082435b84a909461b5c45786da85af1acc2a883af05ae1b2a463c3bd0776235436186d30c5616d430a88c691ab0ed446a48ed881623ae12d857a9193102c468889991320e6a430c68b0c6d1b1e350863287330da431688c908710b5e359801700222184375888b0b261b4c3738551076a0ef436386c311760f6c1b4862b0b6a185432482d7073210e2430c6b304b615441da83bb0d8e1b4c45d886111a123a644886528c830dbc19c45db88ba16ce15b847e8727005c00983928b5f01642d985da882f17642d78641082d239e470857691cb1974350861291c709142b8451f8a3e15da470c8a10ca5237e454888e913f005c00a889e91bb210431648db8a22236622a847e91af115424148d591761b1a469c4550a221202468c40b0af5233e296858a919b228432348cb83c201b2464c5b70c952186430869e918f0da416e48c58d2a195244bc8970af1178e34685e2918712b42a848c189ca22321a2c39b068a15da45fc5170aed22f6122822a9177005c0098390917308dc2ae48b789fa01421c9c3db072522d634a869291670e9c2a748b18b6a197a457c455115d18c634f85788b7716ec31848af802e005423588ad8ca622ae2df867d8cfa151a454c391114f196433c862e914b1854451c6950c552286350869e913f115423545f38d1217ca2ffc5bf0bfd227624d854a8c3716ec30d489b89e215b244cc637112f1a2c3524895856e0b62449c4a109292246350865c911f0a6c235488d88aa11a2445c59710e30eec2a7432b865621c2444c1cb0315221e1408319060a0a7c30e868d0c15221623c8477066a0a9a43cc35710f1220e0cd84d09103115c26a84bc90ff059c251849490fb115c26e84ba90f71a44333c6a10ccd21e60f2806c90ef056c09c4875832a08c2439c50b102521c6196856a90df029c052886e8cc719e4331486f82be0584423c847000121b633a853a90d702441c748698b721962433c29b07192196430863290c70cdc26548618b7e18a242fc47b08ea12a40aa485d87120e1c006485b87ea014242cc2491099175626684d1038e0cb402845c98baa16a602185a90b91215e28584808b47168c00048558002010c2d1868d0b8d17ee35085fa90a7164c2c548518b261632427c65d08fd213627c84f700a1212e130857890930a6c3e9484780b2169c34785d4908b175402c48438ab221062db8696907f059c24a483d8286080a41dc15108f1) (ReplayFast.packedGroup 6 0x14ea4d0c30f0a4a132a466c30f06b519e6466843c8cdb19e4336426784ce15e24cfc035017926760a784768cd31a54334499b89e6132c1948474933321342b64997832608a22e9c5d300b126560dd819e8c870ca423d4417882e01622e7c0430c86173a4c9c4d70ab5263614882d4931307a40c048e991d214ea4c3c6b712d1169e2d38000930b12b42a64983895a154e1de85529303022c06f80a092e304dc11449678a120ac42474965806a0ef405d49618d6e156a4afc3bd0aa1256e291859082bf057c230848092b3066c114494588d214f4240813b128707a40ad8176927f12a42a6493189ca156a483c4e511dd241629d865d92b61972477c53d11d3156c45a8672919708c411480e10ba9140602c85d30b8113fe27f804f0a0122c60f98261043909ce026804b0a0509c6139806704e109a613484150af522a62a289810af1225e2428661912e1982442c3ff07fa0142432c3f907f6014242ec04d009e093a3aec3690a16135c29d473d840607fc075809e8e2308dc3e246f1910a007c23c46b188aa241233fc67f0a8d1a860a284768d3f00b4465469385361f4232cc71100d9195e1cb89828cab1c94036428f87aa0a3c18a463788aa115c413462b856e151c458847e8ba71a342e945bf85120c522d2c80b07661f42222c47f11d2119a1cac54710ca0e6a180c37b10190b3e1c688a708d501161ca8759059e1d5422a830113061d3402283f30e8a0fbc3a883d7088a1da420585110caa25fc3a082b1128911162c9854e859f0c044c1874d008a0fbc3a883950eb20e5c03f80790de2017c1eb82cf0e820adc22287690eba102c4b04445860201141ca83c500ba017c429853512e21692201c29b05aa22941c64301808a11143a683d707e61d14180865f0d2a18ac2df8755071a0a6c201462d827607fa180c045088a164c1e28983060218bc33c85bf0cb21d54454840286031d3402284450b260f141ca875906020f5c4c183f30c5a1d12319c13b111918b603f80790b7e1d5422a847f071a0ac415b82910e8224fc17d45bf8b26153425487348ad3102c4af444593060e543ac80450e9a0fcc3a2876907de1d44205851107ae252403d80790d4a1a2c3168637071e0e7404880a3016a1cc2201c9430e810eb626e8558841f1a8434f88ec808b1a4c3b283c500fe01ec02280490e8a1014107840108a10c0628485110b161da2107c983072a1d641cb807f00f21bc402f83d7088a165c3b4820f0e820b3c3aa845509ca16fc2ac82b10d2e0be434582910cae119a167c4a706020bfc15082ce841f0e543ac87690a22260c3a683d7056e16fc3aa820f0d4218a4348838d0ab20a44269847507922562107c6330cba1a7c1cf8485041e15e21cac395078a100c4b383950e9a100c35886f110ba0f241e585690e7a0eb41f98049070e0ab44c287511306261c1eb8769081623bc03f80790d4a1a7c34586a10c6e191c1cd893b0562241a2b4c19b099e15a41174403930a100a1d6c395130e26143a8874d13061ac437883d712ca1d941f984f10e8a11d423b8291071a18a4350869f075a14242918930875b0eb42484965930a1d3402280490aae25924c2c9870e9a01fc03c86b100920f5c1f783eb0eca1d144c48741076e0bfc18082bf05220ab44c889849313260c1e283950e9a26243b483ef0eca0fac3a28987072e1bc402f83d705a22634284898b0eaa18c44c2c6b10de215642698477130a1ce24c5c4e51315264646e838c931f1a2c316498d891e0e1c16549898b2e24524c3c74d07ae126c25087550e82261c3b284e513121d441f5874513170a6c421c843071926264c380490e9a011421989648b6b14ec2da8672930f12843a0849b0eaa0e544c1874d078a0f5c1f783f30ea21d1414d838d0c561a54324875d12cf164c48ac5230b151d763b4840b12750e563a683d70eba0e5424d84a10eaa1d0422b84d5122a0fcc4828744922b135422b87650e9a0f5c2ac86970d16195c233829b12290e561ca8550875b04cc42e439593060eb44c3854d12ce0e521d3c68b0cad0e560248047130e14144c1805d008a017c29b848f131210141ca83a69313260c1cb86f100be0edc1658287074f11d41d346318d221a8431843a7874e1d524c3c9830e9a0eb41f787510eba017402f89870b261da429b840b0a1a123c2bb82b11131261e4c183ad0a9926160a5885c875b126c1d6875493071d341c087489303260435345bf89ca16fc46d46178d16185a4c0c66308fd243e22a84e5121d25fe1cd847f12fb198c31c497b91b6247c2bd4979923e15da4bbc167092125d624d84908cef19e433b4973856e23ee1b482d48b4b011c022805f0b2615b42c785a5049e088447d84ce92e3017402f856309e2227429a496192c20e6a4b7c151093e11e2454c58b0a1222a43ac88d9856e2362454c523115125b628882b712d722642bb45d78bae0162327c6510c9d259e3a6896312cd25a626b855892cf0124022896586f6101243dc87b0979258e2cb876088070124022840506f6100a4abc07b00f20ed44ab469386f61d322dac5b50d2615624b0c6c70c8d16fe32e85bf0d2215624afc5110aed257629d869f12b71a84338495980be017426984e509ae1d543ae849b0a72132a4abc09b0179255635b855c92a715644a8c6b70aed253e45a8648929b142c22e847e9297)) (q (ReplayFast.packedGroup 6 0x19dc4468467113e234c2ac855b13ea06bc095832301b6073e2e785ef027d06ae288845509ca06ac2bb86a50d4e0e9c33b89a308cd06ae15b81ab0e8e0e043a541ab8a2213940e7853d0356227c329886911421a642bc82770ab5073e013851108aa139433a86730ce20e9c45a88a1111a119c44f85590ab615e40d7829901b607342d489d68357009c288845509ca14ec29e836505a6119c329886911421a642bc85590ab607344eb80db035616a20e6c51109ca073c0e688d30cba14f250cc52d0b21275e1a180fd1089215e255803505f91d3622e88568da30fbc3a686d090cb01dc03889d68da31b44432496b8a2e0ad44b546038c061a7250bc5bb0bb128560e3824e942715dc4a08511104d284648888e11281283e10a857893eb01dc4fa426384c614642bc48b789f622da229c29b12210f16507807b00fe0f142294a0f80f601fc2284a0d804e008c1cf4a0b8a1a15e2313c45d0c11010e04a80430c4d28261868372940f0f8411d855c940b08e4501c4ed0ab528064a7855893ff13a429e418d831a086a4fec7f113e70dec40744b98b8a172a192c9f305a904661b383250a75016602c8118826304c425c49fb877a1a3a4fcc3690f1127de23b847b094e0a9a4fac0750a811bd603b86f493e71b1c30949f1893615424f7c0b90176039409149ed85620e6a307c60f05791a561de869493d7055426745e9905e115c41044d986ca136429d405980b217a24f4c4f10ae1279e4d8884493cb060c26649e38472156c0d4821a93c3021445847398e72000c00380050cdd03de1ed88b881870f6c3f1408581ee021406143e787ce16c431e49df800a074a4eec0050d09276e34d864f08752766040839c897312e40c649d785ba1cfa44cc6630b990d1620983448a3f104c44c851e93ab115c3d749d38a221eb24e8c50d0f5d273e2b7856d09fa216a30fc3050c3e21124e6c40b0739272e286881493931a944c78391052211e24e3c137033927161c386f093770ef44dd49c3873a1d224e0c29b08d926fe1c087f6937b143440f49bb894e152a4dcc3bd0e29118e23185d0936f0f7408b843a8983001c001802c863b12f418e84c0936b13d423d49b38a22204a4d8c3dd07b216a24d7c511109526b609a847a86c70f641b149ab86d2143429d49218a36212a47cc35d08710d8e1b1843891970da43ec461d8c3a171a439c64f08711cb64b687dc8e53117415b897e8e4b117428d86090d4615da390c35705951c7624d848e8bc3099413185c88b5b16b42f0471983e61c2238ac4a10a951c3603b80730879196622a84570f86148c3e2460d8e9a1962000c29f00021832384c6090d451c161ec829d07191c062d586208bbf21142ef80128dfb203c401840b0fe50d361a6835505fd1be60cd88ca8deb0d9c1b085c88ddf077c0f181388ddb05ac24c46e9869a0dda372c45d12411b6636c86e19066137441246dd8a1612ea36cc8330d92209236ac63709ba119a366c23712391b2622b84668d8b09842bd46c186b214e400ec0670861006e00e801b04051ae64398814807701e401d46b589ae139440f46af805e00b424c46ab89961a342834155826a055234ac4a10aa11a3e25385508d1b132c0dd84d082ab06dc0aa400d8d9a0032345c6c90d551a2637486948d0f1b5434746858dca1a32341c6ed0d151a0637086888cff1b14343466f8d7a1a12328c6b50d0518ee36e86808c0b1b6433f41d38d7219ba0dac6c10ca100a6357863a80330064014400f801e1812036c1d3036900ee00c803a806f006401b4039803200e2019c071004200ca003c00700d90016002806c8007000c036400d8e1a0032355c70900191a56394800c8d1f1c54006468d8e4a0032345c72d00191a26390800c8d0f1c1400646858dfa0032341c6f500191a0638e800c8cff1c64006466f8df20032328c701001918ee377800c80c7018c006406180c20032017c02f001900b6016800c805300a400646058d560032032c065001900ae015800c8087181402140018c0a00022f8c6050be1016633780588b6319bc2d845ad8cde16b22d5c6890b5517b634485ec8b8b1a242e2461f8d1e187a2efc68f0bbd17d634685f48ba31a2c2e846098d2a19fa300c6950c01021e30480868c07182430145dd8ca218ea2a3c6870a8d176634285468ba31a042a345cd8d06151a043c5dd010d01662ec80588087174402145cb8b96010a2d8c5cd008500062d880008b5b16b400045ab8b560002222c455088921be011886e910f142c2ed411980e6046209fc015027d058e0128162857b009c15e429f802e0a7a1b5c017110d025603b836a806700440194013802602520dac07d0369007e00f88f891ef007c47b437780fe0dda165c02f05950b3601782cc8557007c155403b805200ea1bac07f06e90dce03f8372813f006c04f40a1803602820f8c07d03e1048603d8120824b01ec0924037805200da093c07b024d00e60148038911306944444879805e21e2054c02b015102ae01580aa82e300b40b8416d805a05b2056c02b01590a9e00f82a683df01f40f74159803a0562091c07b024505be016816e82e700b40b942ad803e0ab2154c01f05510abe00f82ae82af00740ab4155803a05524c0c01b130116fe19485be9207007c48149a9895215420dac1b503dd269e0778405134b013c12949a385a6) (q (ReplayFast.packedGroup 6 0x56c0f48178913322644a641258246049407280350171255e15b829b06d20c94485493583ca14d248cc79b0fba24164c1878091eb0edc25682f68ed30114002800700061a223b2ca73103d1d860eb817e8dab078c260c045098112de25b86d48a67011406f80508a6314c403585328c23009c308475988ae298a3aac45d126906a62918498826306a4098475183b6271a3a2c135149d1d0602280050006001c31d473591ea1cc60228003000e0014357469f808a1a7a260c00509811ab6204839a878b00240a5873c80fb13842e4407b8b26153203cc3690a162414443405f8a2a279a022c9630ec2011439a405d89520172022c0450eaa12a403e807900bd01be165883e80bf05440c0405d876a154202dc13302d9011602e805b00be1cc43b0804512ae1ce2022c3c50ed21d8402285930eca01bc48c807b0ea21d142a88735095a128c3a0875909731154538404580be017402d80450e7101be3b0873100f61d441da83bd0e8a1d04023c3db13150116022876512321d84398807b0ea2255c2a6854f0e8a0ef41ed87410d621d642518734808b017402d805f0e721d8448c873100f61d4403786ad12ae153c3a283bd0e820a6c1b48045040604ec4e0865b118a16ec30d8673071a0b7449283d907ba00cc0f684b8808b1d841e28769008a15ac2b781fd008e1cd248cc761008a134c54684e512312a363b083c50ed2164c2728764951704d40ab4a8991460e32023c07d00f21534023817694db0a6c4e1c3db1211243611e855a8257116c09584688e931154240465782b204e2316c4dd08ae247423482330c590f161e287348b8713a42e343c58ec2195c39883c50e8a01ec3a887490816096c03786ad14da0ef43a083690536243431486470ce2184c1c6843d05ba09ec01984e91362170a486c07b0ea2102c45086c70afe242c1cd85090eb20ac4251848e878b0de439883b514d90ece1d988c2852f08fc1f2855c80ff0f8c14b838c80f71d841e2876904b601ec39883bb00f20f143b4804500fe112c20380bb014615ec3528861121a270a4b1c05d00b6017c39c490d80f6011403f87310776243422543c592c60f122f7c1eb0bdd2a1e27681ed0a792a1624d854c95070adc46a8612950309d409b823084cf146413343458d8e22841a24a7f870e0a9a1a3c6a50d46263c45a88f107190cfe19f83470a750f161e287608803067426843c588020f1253ec387059529ee1c0860c84f709ec4924a7989ba11a2484c4e5121129de1ed884389ae210a53ac3db12d129ce3ae83db0ce622d44b4420d86d20a6c29d820d08cd29c61ed829b121129be462863494db01ec03c805b011129ae422823d0b5129a6165848e91e30a444788558811302ec05e80890159299e363890a94cb09141144a6389aa12ea530c19b099d296610181ff01d6296252fc1ff14bb0904121805094b7080c0ff847708f203ac19a8a59838e014252bc5590aba13ac11d85c694ab0cdc077805094872134126856e947b05a42484017802e005423646518e62001400380030ca124a61b383d91495012628587ae808f056c254875509461d6425687411252011c02484a90a06141c251805d00be214c0b9800b026e28f4268492989a6115428484810cbe244c462867508ce0a6c3a28a43125117be0f685c884ff09fc1cd401b803617ba45bc01b116d22b600d88ac9333006c4cc41ab803606aa21ac01b0869273e00d89ce8983006c26046f980361be2031c01b00c5018600d80608057006c015406580360192016c01b005900be00d802e8d5f006c35748858036221239ec01b0e79216e00d885a90bf006c42f4051803601422eac01b0ba9213600d884c90b3006c42c47298a161ca2529c329062506fe0df81ee94a303840674a4f836e0672526c0e301a1097e20a825f0afd292e2058438949316542b54715876e1c52510c5271441291e291858c948b146c2bc4a438762165c2a74a4187b60e3251fc5290852164251ec3cf06251af60fb86088037006c35e485584d608a224bc169092d069e0d38854947712e40194a398be6058a51bc1e504e918f60cc826b04610fa62d8863d07d128d6251855094670a542d54a3183be08c2517c50d110128b61a8849894570f8c2ac428185020c12514c0a70739289e2ca858a86430c7c190838c92d7104c4b54a25883e163a511c2370ab507460e881b10b9128860cc84cc943f028c08980b4943b1c244254a1b88b2116c2d14a0182fa06040ea81ee93af113c2a4844a820302f405c81010245268e248849909420b2a4caca01127525f64558690918f042413748ad89ea13cc028462581360802241c39f12fa120a308c2b90576211a2f7c24b049a014221ac56d0ad611dc07788c685a70ac415b82d286cb095c3e542d385fa1f7a15ec22b037208c214cc22b045e07744ca427782a211da106c8c50ce5010e2ad8559047e08f41908042839b22b423341ab82a213d427981ff040603ac02840fd8ea200140018686812b139422a8511053215e404a847f0cbe244c45a86750ab609dc29e40958a220a642bc8455012a19d448988d3041a174204ac511053215dc1a181ab004e15e40e680fd08aa13944fa853b0ba616bc3128611057a119c43486990ab20c8421a8094857b0d0c13f831f057a102c04a42998a22115427286a50d461a9c1d38913116a) (ReplayFast.packedGroup 6 0x20b437084b910351b6636c8838855f0bb419782ae966f0134027825095f70b8c14382aa84e30dec13848678d6a2cdc411427195f6002c138886708e6248c59d80050196043c1ea85bf061a066c15384cd093a14e259dc1e115ff065409c492384d609b4002486784e22bec005825505220ab448182ab009e29841718923021e001434f819504d62bfc43384ad1676238c32b4b3b880e18dc3ce87930af61a941d384670d6a2cde26a883090cf043c002826b10ce238c3d8486794c209544334aff89422bde25287989247298412a8aff07aa032c11380050d3e079413581390dda04ec43384ad0f3a11ae31b879308d6161c3298831124620aa2c3c0950f2909c657d8b3b05da0bbc2c38473093a12ac15284a7166e16fc591800515ee043c59f8270968315ec2bc851116352cfe5918171027213242c585a10ae2006c3c24b2383ca0774266458795f62cec17682e300160a4415689031672013459b804f000a0794265858704e1219e59188368b0f002406783d5000a07942c3841f0dda048c2b5886702b212b43d84867828618dc43387c9104620c459ec4d51679219e31b86b510ce2cf43c3486790ce1f9a59ec1f303992cee00582ab054e11cc1948b37966e2ce6087810907a92cde002869f03ba04e259ac0df019d2cce3d687a50f521ed42b48b3092472284522475d900220b449187de8cbb221c32e875c96631eb43d287af110e1e8257dcafb165f01ac034826e965b02e405d80e501412cae22e848096531fac22e87e895fb2bf43f34b2788520f52592c81f0fee20743ea82b70ea92c8e4178821105220d452288e1096d2c8640f851b10392c7e2bd86a5131e1fb45208816962f2c5c3ee4b1d90721ffc205881896072c0c3fb4b1b9026102c3fc4b19856e1fea58acb1510012c5e41c87ff106220644158569110d2c563ef88330e5220b2589c8390ffe20c4411881909aa119c47089328c6f18dc40f845d10392c460b88138961f20d441787ed14ee205a586ca610a620d6a57dcafb16112c2e3fe840b102d2c26035806904e92c1e2cf856a9607102c4084afd87b6204257dc06b001610a45818afb15fa129c239849b095205c41bd8139054e089c19483d495fb0dec005842916062bec48182ab15fa0bbc2c2854e90cf219c4218796960b1fd43f08a770ff52c0e57f8307157d2bfe1ea82230ae12bee1bd8afb08e610a40358aff119e2c0c25581710272089c1ea83530b152c0e239800b054e0ca41ea8223160307fc3d84aff88e610a403585850b420e0457f82ef05da127425582a5089605c409c8221031e0144072811f040a1db257fc47300160a9c194832f07aa0d6c11382cd091604e257dc42915fe088c57d83d495ff10a457f88cf09622b443d84aff8852002c2c28afb15fb0dec15682ab065e0b8c1ad4afb86f6240a57cc24900a12bde210810308950bae175832f054d2bd604a8604953b297454e4af383c209d2047c107011e02b2578c4d508ae0732571c00515c5226622e88988c3f050c30f4aef893e2bb60a286f095d705341034a3b822e28ea574c49f09212b9e14d89908c07180c10e4ae58daa1252571c003000e1a0a570c007000600140064adf8b42163a56ec0ed013d06f60bf817d037a07ba56dc34b05952b660a5820295af1344346875095ab0e1c1c4863a95a715342a783bd0965265e123899687fb15b42b583fd003525e60a284788dcb146c4bc86e495a3050c0ff472189221c8424a4acf8d4a1a8c33485d1042e12f2566c19700092b2e0a3824b04092b2609b81a100d61bbc563c499092212741654ac58a5e1632561c22f02120342560c49d0e692afe2b88abd8492091c0284abb8ade15ac12488b69573220c2668859038e0cb42834a5588ae247426e887a9433108c50c4045808a295252cc04514b1297e0228a5e94b7011452d401b808a006a45bc045116d22b602288ac933301144cc41ab808a06aa21ac0450869273e02289ce8df3011437c4005808a0012001c0450005001e0228006910b0114442485b808a216a01bc045006d00e6022803890f3011443c4051808a01422eac0450ba92136022884c90b3011442c4a4d845e08a40848a4c892701142608003000e00140178492956f039c3124a7988ae29e255ac045003615b40e2820493bb011400389dc8cab0114214842b0ca92ace022815104ee11e419a8a5894bb011452e4ab181de0942557c3db0759276e08a840d13b52ab602284a105f60bdc1de80369557011442684cc9553011412482470446014442d830d07a9277e022800713bd219e1ed878f10ce1e42553c1e302d90c96192839e833b133c26581df033927fe0f689fe954b01141fa83f700362662521c045148615aa2b4c6630d4e15a2551c40b12d903061a8828b0625024e2518490810f16a42d380930182021a550c52f0b212a7e24e8490953b031c11745ad83261332009c5ad0025084613081f304212a6e215873895132a243244a9990961adc511461f82ce05f20e5c3db075a1a64336888110fa19dc34b83a709ba115c48484df0a7614f414a83610396187a54bca23152b1adc3624a9386220b2a548c29b088b0adc2224a8f83e61e7a546c97d0ab129c6085826e94c7012c2024a4f89ca1f0247dc29b11f5271e3d187ad121e1e824b1c45508cd012602487ac8187030c40141e98276)))) (q (q (ReplayFast.packedGroup 6 0xccc239840501de1ec21f5c19105220fac3f688350f8e0f5c4c888b891c315742ac84d70e2106460ed8ac9032223840ed8b6f0ae22edc5884bbb87021ff2588c83707022c425dcc40b12152ede152801b0f61248640989210f7d033e1ea8389019d2e76418881514821faa5c5c57b1716146c5d94a67905a1fc43ef88010722299c3144b6f91c206445b7441b89ae14f21d5c59b08360f5422483ab1739250636289410f892dbe41b87c7105e20d413084d70a1a2dbc511467b8c3619ea5dac7c90f7e0f6c3dc4bb384b21f0a083c10d020d2e6e585883696b31f2c41c8b5914452da641a8b1989ae288a588c7c704c22d6a083c10707a923860ed88e11593127c3cc40ff88420f5407f844e91c30644470837b05d923865c181da8e53077c4ee458388161eea176cb5f054e2da426584cf03be01340048bab00d214e210cc8270fb2232c58c82d48323076c176856b0ae209c41c083890322086452884c9080e10a42c182e3163e2e0c41787db10521ca43fe44c98b222e6c1ea421986f6076c2398271147e2384255821909960f3c2c8421987122cf44ef419183b60bb4524838106f60e242b8823304e20a442158ac900c216444ad819116be133c1ea8183017e1f1c3ed881710521ff40f98369056e095c16a82190bfe184a0c8c06708e606420d6c541035a14ea176c1db08e609c4176806708562b244ad837b07121644030819103b611cc1538b371601064625582a5162213240c883d5018a0142452c369056e290445282d497331e8c52087a8959310ac033806908e60dec1c083890b22018429a849d09120a9c09c804f15910bb61bd81db08e609c45cc841f0712164459e82ed07aa2d7c1a984ab13bd0bb6067804d01ba0a9c17782ed08952e661388389176228fc4ee852b17322d0a5d8c291161d2cf63778b42960f1fd41ed87e091c32d7c5b481df0009076e4708b8906f60e242b582ad05560abc481804d05de2c1c5d7859f160e019c470837b12062cf426787450712018409b8b8905560bc42b88afb04e2076c25881bf02ed2cf614887c7104220bc22b8b3c960f0dec156804f009a240c1c488e117122c1c26584cf17560672583c8e106f6240c5c48389055a013406783d505560bc4177856b160e110c1c080890efd2c1e4708b89160e23841bd890317120e24156804d019e0f542b58afb052210a42c18b1f0c6e1f1c4108b3d105d2c7e39886ed0d5d2386138829111c20dec1c488f7055a0aac1578903009a013c17784cb099e077c0ce8bab163e2ebe2108ba2963f01a458f853908562b7a5d6c3db10252c7e1c0837b0a4620dc3e388351616098458f4bab819e2b341ac83d483bf132c0ef84ce9753212c3e04af580061da43a0800515ea2b8a5d3c0670a7103260648060974b198c5a241db92b62684523842b0b0606a426681db0e612386148837b11ee0ab415582af1206013417788e097470f5422580ff019d23861c4837b1746101c587841f11c220da5d1c3d5019e03fc2258b0e974314bc0b48498973f05340ff4b9d8b36113c07f812097370d4c2df4b99959a13325cbc191099d2e5659a820497271ffc415890b0fb92e463fd881517162342470c7c7104220bc41a84dd0d8a23843644b8f85de0bb42244b8d84b21f025c5c2590f892e261f988f6875b2d3c2ae83ad0e212e1e288850d104d251e20e835a9223251c4108911105d2336214852911992e1600f8b8389561e625c0cb2303261334267830f0a712dfe0c983c9099d2df65308b5496f7063c3424b7981761daa5bbc3f100a109c61c3827096e325a43d74b6f8d2222842bc883681df03b4077820484e30dec138458990621f743ff8887105509c62c4847304e2007c255833313ee1e625a9c45512112d3e45c87c08b130dec2c44b4790ce156434b83a708ce1e4a2c4c58904e1251e32d85bb071a1fb22c4c38711ed09c61bd8b4704e20e242c484a705421a122c4cb4f021e2d4c5a38b230b1209c45af84cb06b2001c4a38b6e969f2d4c5a38b2308e62d3c138838707122dc45b68b768b132d4c5bc8589079e132a5bccb4f04da2d4c5a38b2308e609c41c3838916e22dde032830d13ee27725baca5d04092dce250853896e30f5411384ce96df000c3424b6d871201825b4cb5f16d20a9a5b5c821106e20d404a882896d3013c0ce4b5384e22d1c5a18b5316d212a45b5491f923e29125b5c3891692277a5b4c271169e2d0c5b48b5304e92da61358b5316cf0e245a489dc96cb15741ed89930fd52d8e41988390fe21f7c4168a7310352d763f6882f16ba20d25b0c5370e6127464e887b496bf0ca414482a696bb1f6c40b8a7310512d6e41b882f0fb61ff44148a45056e247c3aa4b5989ae20ca5abc38707121a24340868b14ee1a1a5aac38707121a125a9c0690b7e2ce2384c45d0e1229125a8c7ad0f421ea43d78a730f452d3e138838707122d0c030826e968f0dec5a34b4d8b7e0a2403249ab8faa207c4d5881096970e9c489846716490b8e1718287850e0b2a5a3c271168e240c59c8b49000e000c15589dd095a277a36cc8330db2200441687df0ca622444434b49870e0e240324b13904620c422b8b1294db20943f888330fbe20e440d845714d92d1e1388b42966b022c59a4b458d32288a5a1c3870712018a59fc6b50ab521064208a228dc320943f887df1072) (q (ReplayFast.packedGroup 6 0x129c5af821914c2074a10cc1e706f60e0417184a7015e08642b585930b322cca10cc1e706f611cc4fb832f009e01341c082e3094e0b345af84a9032202bc138829105d60bbc298838106f60efc5b18b1705522e1c56284c905da0864065822b046208cc25a44c98fb22a8c40a4219878608cc1bd8381162e2b1410c8b62896b060c1d5421984321a5c4c943c3845625c41e88b0d15fd0efe5a3894715fe094c4b842ef86f6129c1c0829103b62d4417743ab89ae21ec4c942ef92e623942c442ed9652117444b882a85d70e2433742e38936128415542cf80c601940308b6085532c143ff41e7815e1ec2058c19b046102be1bd819104e202bc19988f7003e2974253822b019a0b3a057c27103220aa44718389015e0bbc17582ab0702079c24d849f077e0f0c5a38a190b36074c058844f083a299a058c0b115b1079e0c88271055202bc17782ab070211cc471829103ce0efc25481ff075608cc5ab84c90d6d079e05782ef055611cc1c481e703e30eec39e41e784e2064415480af05de0aac1538473009e0bac1c083c311c60b341c484b503fe080c05981e70d0a2d1c0f88531128e00140b28afe83e308cc20f83d5044a20bc09c815b05d9079e53081df005a07bc0bb40af832209c4154838911c60a4405782ad05560abc57d804f05c612b425081e703e229844e182330c6e219c3c9846710d21a6459f879a938708a409a81fe85e30f6c3f541f18d1618ec302868913861a1a0f3c38911c6076c5a38b8514c218dc298894715ea065411482330f3a07c45c3879503ce056c240879b0cbe22d459f42e3832209c4154838911c60a4417182f0925f04dc24c42e3815e0aac17184a50322238c13882a907122d1c50c84a50b362e3c20e8a6703a51ca649784b685c70b8c0c888e304e20aa41c4829105e31a145308b0e85c7064413882a9168e02bc15582f1055a013c4718afb055e0e2414884b105c62e1453081430a62251c3944b47819610841ea472995fe059457a42e38712238c20f83d5019616441718729028623365a18b490a691ca631b88670a122cf40f7817702b62084233865311221d2441442e3919a1ca2057c19104e20aa41c488e3052211cc057849b0952129c4fb804f065e07fc11982e3168e264435bc381162e2c1458b8b63170e1e4449686b716c92d1e471829107020eac5ab84c989922d3409c44c9844a06542648b27168d2d360b881370dde08c41e88590958b1fa44138897944a210a1d5c38914c2133c345867f0c761a24343800d044a0f6c1ea840711cd0b8e1c488e303b626441c082cd03b614c44a38233075610841e8823105c6056c57f8b43033d0eae11981db07020e241ea822505c6056c09c81d285c71e745c382e30d661a943518913116a264c2c442e38fb2209c3fd82b7112d02be0c882710552238c14880af093a127c153804d065e2b141718b7d17610b8e239859b093e0e241d5844901fe10741718b4d16b52bfe57f800496b72c7c59e8b60969b077c4ef4ac594321684523858d0b1e2b145ab852d168f10ac0024a198712107c50c83d51542032c4ef4a67800a06541e882308a67096c5ad40af8322238c239827105520e2414882cf054e013419781ff046602bc2998b5d13232984032846a8a67166c1d58449080e1074101809114ce11ac5c385770d4a1a8c48988b50b12264c417446b8996077c29c40af832209c4154838911c60b3c153804d065e013c1c082cd015e2d7446681df14c201844ee40af84e20aa425a847303fe08cc471841f07aa112c0658225024216442678203167a02bc0f7817702b620bc176c83513261a5c489874d10510b3e23982a514ba2dd4114822b16f614ca154c32912062974239822904562dd406685330326063c5a6419183220bb42358b890ae20b3c42e899105510b3e1bd846b05da2e240c88571049a006c194824b0ad6166416782ab094212b43ce8381168e18dc5d589410d4a17440f9878697572e8c3c840a9820e02a25d1c40b0f190076035801c970b018c032806115e92d4e04a87c088d70dec2354b4783be132c0ce84cf07122dcc0348baa88d711ac0c882ed05562646256878488d7064417682ab094212b415682cf13220a44481846a938711544e1446b809e2cdc0ff813b02ae04d426786370f3a1e6c2358b4704c22ed24c8c19105da0aac25084ad05de0abc167827111ee240c156804f009a2cdc0f881ff02ae04d40998009099e2ebc5d18531083a079c57a42ed86f626440c884a70952126c1678291003e0bb42b5859907021e743c38b8710961a943ca82198c2e244c3c882190eaa1e2415b878c912f096c44b48e18d4622d4470499186f62e121f5c4a90f090b3e0c883eb059e126c250837b05550fae0c8859306f615ac2b6833311ee216c0e189f6859f0dec138819105222e1415682ab120612b45e082cf07d61f9c3f78b530fd10fae3cd899116210b3e5e0804f07d604ec0ab8135099e18dc5a38823059e1fba5e0c1db177f1e2c5dec791176f0f6c3cd48a58f6e1f243df87c30f7222943dd4bad944a1fa25c2c19108e627dc25483eb0f092c1e58387fe944b2eb441543eb966e07fa0edc597144906460ed819107d60fcc5c24a95952a22e25b7c7c7080b23fc45c43eb8322076c1f5837b080925ce41587ff103225cc3ee4b118aba2b2611b879e880b) (ReplayFast.packedGroup 6 0x50c5ef884c981b20a44108455106a13946064c0f83e6302a606c7c7106a12de25b8a2290c70f2443186aa98170f6c546460383e608dc51182570c0511c62c58b0d0b220544597847b09f61594238828e961b216c2b18b0c98130d4c18a44718ae222dc23880df040929462ca83ef144e2fec1c489390b1e294460489348dcb050c3724c0986a60f52603c50b0ff130160e180e100a1300e2618a4898032ec418684ca97ff1eac22a87ac97fb216c1e4868c8dcb1b9459e83d506a614d25fdc06900ce14d25fcc8ad09860fc406283d497ef05145b64bf589a622b42618559018a0f5c1ea4bf38296018236ec45d0db92fc606e80ce84a30c3c35541b98baa06e41284bef8206042c05d4bed89ca288a5f5c5590aba08dc5274863861a218a5f4c04d066e033a4f2cb23123b13343a2847a8cfb1f1c11b881707b6157425bc67d0d210f9e0f985d0825f08dc45a86011446086c26989e481b722d4462891d09ba29e425b801701b501c63ab80710e7d036e19181af01b604bc1f34be78fc21fd455787fe97cb0014003860485e30bc44184be38fd21f8446c87cc97c319f43e446cd875a2ed457e86cd05e12f6e13586f900c52f1e3ee8b77178d2e7e5118bb4960b1ffc58388b90f7506d61c48689178606d21a1c26d1246001c001868a85f320dc1a1882105f21ec242cc84d07ee21642b74877830621da4cfc3f5157a15b2469c86f11a5251615c886e92430fd42b54371909a15c217cc77f068612bc25880351052144422a8bdb124220bc26a899f05f209143e3884b0d4a1a9c1d389130cee251217cc82f09aa00d42b785710b3e09cc1dc81ff1052115409d814d08d201443298371066a224458282f8933f0d0c2588bdb07ea216c00d8b9e924317b42cf811f133d160e425858312412f7e12681fe933f0fbc42680af17be15c208fc3b90132047c4cf4bdf87de290c00d856506e22e8a552c24511c6080404c884c8bdb2a94521412f916a156c14b8609047a172c09785ed027d2f760cd813897b70d0c5b549af935e1f22072c0e501ce08025ecc3890e792f5e04a87ee97ab02543ff4bd382ae04d45e0486583ba08aa07ec00701f91d0e3a1829b10c92f463e7840b0fa52f3e03b8073087d2f36362879e80e301dc0388747056e0b6a5e5c3810f752f2645c87c2978f22e43db41b5917206d25e2c30d14c12f0e34583db0d0d2f0654e830d099d2a7654e805097572db413a4b0585622c124efc00313bd2be65d5899715f12ec600d8570975f29745d5c22b0452031c5d5490d932e216a277c4ef12192eae0c9805097470c3419c4a8b836e2a2a4d8c9b1022e10fa30ec61d05012e662058790972b231445a862c959f0374090444d8d462b3c2264343868620da5c1cb8302a6216c4f44b83838613c40a5801b061a06725a8c815119614ea299c06908420a3a1a1c34316a213c43cc84ab0a65296633686a686870d0c41b45e187ca0f8c2e34215916a19a410a8992868720a42888b830f8e20d4237884b0d4622d43cc87b102a211ec2698a22835705440d5847a863b11c42798a58840f0264103423b88be11fa11cc33f068619d44898754842b08e411d8215063a1782237c46f015d2e0e5a88b83171f13cc45687b1018e29741c48387045e066c3424b83970620dc299c3810a652e2e5c3857896fb1a944898b3096f7096c41b4b778fba2dd63e683db0fa52dbe206890a96bb238c0a9885a96b70f3c2354b5794c2066c09c830f099a078c29c48af915e15e25a8c799015e11ec0a28b54969b02bc23d444d916a264a179c44f05e611324eec00313b92d2e1c38b6c96670fb45bb4a63809e298a594c22b045e07740cf45f78b5617da589c1c304a52c360a9847a960b20a43aa882e93571a5c34c83a70cee1b244d543a5874e192a057c0af06660dec1d2838705592bee13083649387006c0ff447396de20da1d2c47306f602bc19989c3074929fe42d8a6787960af250cc7e506d21f324e1c38713ed0e965c1837b015e0ccc53f42ef8a620b341ad8ae3000a1d0407e8ae1170e19fc340845d05dd00ae017802b0749254620587fa92371edc3df88e70f8502be1c380ae8787219c1e148e58c6e2d2a44bc3590a6d0f0e41887dd0fde208c1e1881885e30bc440a487b90ce1a941d387ab0d931b243d746e594a22e5235bc3db152912d65c585768787115c286820c877f1fdc4128b250ad22042177c5690b650bb611284ce85d720bc41a872910410abe5c386b284e3032c118421986aa0d6424c41e795fe05ac0024191831e04e2057c191015e0dec1c482191206079c530866e83cf08641bd82ad009e02bc0f382ab095a0564171838105da09c42b5859905d61e743d78793170e1e54157815b0f2204e45d181830aee1a8c3348880855f1b945d187a884e30a441c0837b03ce086415582ed05de2c4c1c482e3170a219c05782ad009e12b40ac8afb12060abc0c88271077e032c11583d50466101c3ce855b170e25421dfc37b078608cc2ad8697131e2e62177c2ed071208641bd81e705c60aac5c282ad009e02bc2568159009a2bec48182af032209c45a3825307850bb60f3837b04320aac25682ad009e01341718191015e09c4148891b03b618dc1bd886704a61e4c114822b08ce060c1e886530cb6164433385bb0a1222045ce421986f6079c1c481910952))) (q (ReplayFast.packedGroup 6 0x184c448820b0eb906c628881b10f761edc4a187be92e7102c4ab495397462ec24a1c56911b124ce0e281fe92431e1c1f5c79d0f2606c6288884b08aa1c62089c37b01a6044c1f580d30362044c40e8921095a1f5c499888b0ef524ce3f4882b175a262a490c1130f2906c608980d303620fae25487948363044c0d883810ff106c608987e9103a034c3e1882b0f2a12b43eb829b09ca07cc41687570e361b6c0e6896b08b2116c54c8603152e288c28c80f90d2e175c4c785ab01060e42089c11301a60fac0d8491d8cf60b6a0d8c37b0361181600186048c37186c3dc486d85360732342c68510491b9e373876310da208a483c511104923760348ba690db1f7441c87ff0a2203ea388c9c70f551b6619b85068cbb262c3ef411386f6044a0adc15b0f190c7636c858e835b2e1c28588328227034c0d884a90f36237406981b1035a0e0443680d30952129c08941b58fd619743e641ad91ba034c0d8846f035a076c2cb858b0a560e1c1378bf908f60e245f941ad870223740d8831d0a12034c23784a9094e1e2c3c387910f120e1c1b483db0b6a134c23d814b03e606d434b898f0c2e218448980710f1a0adc47381ad0812117c45d839f10de121218ec46f0b220c744f241138076044c3c4865d14e61e4232ec7e50cba1f82089c7d90fd61fec38882f1102a0adc5b288cb0d2e1a6c4c788610c9e0e3c1cf843f0122028c08980b50ef923761c080d3036212a43cd88dd01a606c425484a70f3a1e243c38b87123a1e344838796923b135c3cb490788ba221c32f8663116a19a43538993141e12f246fc4c90ff5237606981b109521e6c06981b109521e74069846f0bb6134c254878711af144454c48cd97a22dd44a945db88f6054c0a5819d061e2d0c29c891c88a321843f28bb90fc1111613082f4842f1fc410ac29b0fbd06c61c080d3036210cc10a86e70ec6208c3f787ff088a165c2c58509042d111641187630dce10cc06988390a22085e07d87dd095a1e6a07dc29b11b2111432f84e909ce03ea10ac1b101a6114431b88cd0cca176c36b87170ea6207c3fb8825042e1e4c25687d5164a0adc32f896b1132085445448cd81a621b60ed85970db3162c59789348bb7114406985db095a0254342c7f10fbe0a6c36c44518362034c228868511161de2342c7f701a620942888793095a1f5415b8ba90d4a2184489839f04161212228c1b101a61144256868503b6165c2c585090a5609bc07984e50dca18fc3dd8a910f6d18fe272863f0d861c0c39f87cf010e08dc420c1ed120d18fe272863e8dcb13943dc8ba517c51a160698451095a199e33284e5012a1fc431f87de88a306c406984b3076e176c0ed85970b161424295826f02060bcc22883d706ba13942da466596a61f2a2edc0950f3906c606985db10461fbc02f84ad0cc9017e40c87ff08aa1d8c39386e70fba0a6c15b836912ae25cc2018409081a185430988c51122223c23388d90362017a332c79b0bb7034c2ed84ad0b661ee43db87c1053622922d9c5b30faa1f9c4088afd0fee0adc1b48b4f0d2e1a6c4c7861710c2193c1c782db073e10fc04880310146044c05a87788cc3000c5f2464589ca12da25cc7f50f9e1f8427284b88c7f2104487461b8fca1f341b484e5056e288c34b8699074e185c489867711820b6c46b8925027600c44a145db8f0e1e4c2d9c4e51446136634b84b188aa0f9a257c81f10222bf43fb898712650be604a82f888e30e3446e8bc888330fc405043ab853608040ff80910276237a19fc13300590be657e8b0315290bd615b88c881f7228c1c680fb07210bae33085b2853b200428d87fa842f2c84412415b9226056a0d6c5cd0cc6056e2d98788810f07cc22a85cd0a8e0734331829d052a11fc240815f0576058443780871089050627d892081f703641f440d38282034c3e3882f01f61e6425587db070220d426b88290a1611743fe85db056e197c45a8669097a20d44c98217113103ee069814108de0be452888170f3212ac3ed836902b603ea0bbc3691052142c22e875f0e461b8c3fe85db056e1994489897f0c36193c33a840d08120b6c2a084d9035a28ec0f589e7087d056e414882f0a160e0446687fd028a176c23d891309a621b207dc1410f320be4069846f08e21ec2069c14108de034c278847b17061ec2069c799070e0e2434283810ffa20d40a0846f10520be425581450fb611ec15b80d30a1214a429584c513ba04e45fa815b0d2e244c24240d3828211bc1c383890d0a051423d88ad01a6134c25587db07021ff41bd87ed0f8e20a417c85730b160adc41a875f0e461b8c5a285a1144619dc2198697131e218403f890b073e03ec19f84190c7e19142d485af0a2a2a1a0a0c66709621f1c17c817717f60bac1c488cd02821b943d8414190b60eac0a0858f167a09ba0bbc667095e12c417c852b181a0e1c1c4868510ee1ec40a18bdf109a07fc0578bb1037e0c345d184cf05ea04dc0bb487790b60f2427c8b968ccf2084608882f1052142c3e3845509620e1c1c486850f62050c0f986090b9a197c336848110ee22021d5c85b0ace0504580433d8cce19c2175c821105e1354414850b08aa20d45118237120e1a5c34c82eb075607b41d386770cda0624460853b0dba0c7c19e82810be3188c2f8813e982312c4606838707122ff434287b11802) (q (ReplayFast.packedGroup 6 0x26bc03882f70b32044c1a482d3170e056c3e1884b03e61a8c2648a1715a9132631b860882b726bc26489fb0992044c038807b05ee16644d7834905a627140a8815a8bcf11444fd87cc8993044c038807b05ee16644d78b4506910b4e1698ab30f390b4e3e581f3105a20cc22e8801104a1e7426a81cd0362226414883bd006a0b4a1a4c07105ee166403d8a8f0f6a27ac3d6807b0f6a2e1c42586a3151e0d2431387fa86930bdc0388599135e01ec3da8b8710961a9454783490bce27ec26449af87021dbc3b9807b00e20bdc2cc878303e626bc3bd49eb8f861efc4f587ba969f0cb42814b4592be06c259bc15308ed25163bd8779128a1d22592c7f912e61fda50ecb250fe10d265c38637151e2872127c3ef01fe24e42b581c710ba0d241274b25904a2004416881b08061f7a567c4d5041901ee038811300f501c61c080709313262413e4a5b865a11d250bc14b14b526be3bb89af0ef927ae3e289af88161c92372cb250f01069e559878680e3044c0d380710dca2acc592876a914b11c44528b8710962a6435284d303e609dc48348a590662d640f98a168dcb01c40898b250ed911c64168827170e135c54c4445889e2b3c1ea43c596be27aa038c113034e01c41e28ab30f350f163d98071834e044c03887e9175a11c414887ad10761e520cec47508ee2d7c0a78145033901fe3f287e10fe211143e64071878a069c08989af00e22294148847902a21e1a038c9af0dca0f140d3811300e22acc3c84071822601c4559878c80e30f6c45c86970d321a6c4c786170cee193c1c98a41052211e423a815109a61e2415b836900fe0b6c2a1843f00e22c460f68a3a949f0f042a84a1788ba25f24d7c6e5078a069c08987a907b62c4434b898f14820a4423a84d316221a6c32786990cee1e841b4827b087d241e2e8845d0f2d1b960d386e50f4522c60a586f08dcb044c559878a8d1f2d7c333c1df0e8a133a31fc59d0a99179e22e85d085e71ddc3b9878307b60bca2d9c9fb0edd0f160d383c50d1d16c61ed879089732cbc2c843c5834e044c1de876d07120e1c1e28ab303a510164fd877085ef044c2a641a7834e20ac41184550f920bdc41c8719135d0bde25c81130b2e15320d3c38109720bdc0d3840507761de2202c81d0f8208dc3a986d7097216cc2cb8825120e2e342bc8a99080a1a9435184eb09da0f9430085b10b9e179c2fc80858bfa07cc45885d10436021409881610421069e17b84b90226069c3e18a4f0cca1eec2cb858b0a122a443db83b70f86285c33241a785ee1b9431f86db0e361d5c3eb84e50536262c51183e507c61a5c1d3898f1382119c1c8854508b2116c51186910bfe08dc12b86030436020c0d3463f8dca12e431f85970ccd2c961dd85508c7f1b9417b84b9022618fc1dd85548c7f02543c181db0b1614240f2863f01e609ba580c3b70aa1285e2cb854a8dcb12e41db81130aa116ce089854a85ef12e408987b90fd21f9c5eb845509ca1fc411b85970b16156c28486970d321b941d389130cee0edc233847f0a760a44158835d05ed12e625c88230fde044c2a8878100bf20ac1d783bd00bd136626c8bea8973044c2a884b9103a1f043bc83af077a16ca25ccb250226154425c87e50f7e204c2728a230d2e0e9c48788c10fa604ec1de8bd88973044c2a88a17075e0ef459b83db16020f6c22a84b90806139460787b6966f044c2a883bd075e1fa43f0861b0f15285e3bd876f03e61dc41ed8a1717d52c963d481130f460f6c5888697074e1c44590c551077a1db2586c8191022204c04a881a9603262c3eb4a1f97ae1f9a18ecbad0639285e22a897c93cf24d41008203166e30124f2c1c300a126d638c86c4926b022c06f809e90d721ac10048df8f4a0bcc3d9431d8f8620ac4168b1b15290bce2058a9482270dec069c11301a60bcc46f831d0b2605044e7858f10a615ac1c384f1116e302449a80e1164d0c7606988df05e6044c2c989cf08de216c0e189b50639237e069811305e6164c46f89e707de24e452481c7049e294407089e493cf237c08980d305e6214c2c9858f03ca279c2568381063a09bc08489e507ae1eb43d187ab0f4a1e843d48403856e0da42014a0f8f5a1e8c3d586b10f41279e46f878493cb164c429856b09860f524e3c54f016a0f0246fc11301a60bcc2c985ed0639176e1fa885b003607142b642f381a6044c17985db0b320fbc49c81410ad613c445b834981c2039c14783d50692113a2edc11301a60bcc1c0858389521e1425384a908de176c3ce879502b72e1c46f845d02b61a942c188ea8bb713c42ed4987961a0efe4e7814100350bce0698113077e261c2cc83ef127215ac0e3885d049e140c07080e707aa113c18782f306e5261e1c083bf01a6261c256820b0f59261e1df87849243263c30b88610c9e0e4449082dc92e714444c389c70f4a25cc3d049c78da61d3c3e980fb0fe9261e3f087e50ad22f8a4a1ca1707190efe08980d301fe0efc256838103621f0c3f4882d103a204c3eb87f91636098414d836911a21a94354898f0c2e2184327839105ba1dec490c9cd087a02440188a1e83630c940d843bf92421e5207fc59907de24e42b5801b065a0cc407f8be8836306c41df43258bda1664105c1b10faa2094581896d0fed06c622a81b110021f7c3f8881b05360adc1b488fb064a) (ReplayFast.packedGroup 6 0x15dc3db84a705a61f245da834680ff01c420380f707ae2ed42c98a4280f7004422e84550a8a01c420381ab021a01ec03f858305a620cc25a86a5037e241a03fc7f7104a2e3440882f50faa08243c9407b80e21b04203807f03f6115403d859d08ba15141a482d51036205440c86c5025e1a8a16ac0010e5a129c2a98780821b01c43d185e70f0a2ffc3d7858305ee04343b641ab80e2101c214842b05e606ac105c5930bda0efc31b41ab80e210ac2148455080e06ac3fa87f7160e2c1434d864f0f1a24ec4d488df0f9d06ae10583eb08ba15140d5881501fa2064295888f0eed06ae22e800110621e044fd8b930fba18e415b83690c320b5414881ab0f350006230845f08aa08dc1ed855d0d2e1a6c4c788610c9e290445d838f121628341ce843901020c8400043eb869a10143f7420b88aa1f9c41187530dae204410581c90cc10bce22e86bb0e6e1e943d187a917fe1ebc39c81c904161ecc2c989208417118411b83db0aba1a5c34d898f10c2193c1c7839d07360744040861083f71cac3ff407b9046209435b8810802301c420380110f8601ec4da882c80f71fa440987c300e2101c3fc87ad03e607ec3bd882b0b2617b41df854f104e20741de84d510da1f5a008c0110f761efc39d86bf00e2101c03d87cb0a22096c2bf86a510c2244c4e6839b05760ae40d8c86f090101ee03884070f0e1efc3dd807b127e164c5da80f78b66246a03dc7bb0f721f044ab87b711860ef43b7401188a2004403880f700f61e94400878d037e082c08681b080f701ec3c8807b08a200441a482f30f3a0bd43c482f993f61daa179c07b08a200441f5407b80e21144008807b01ee0bcc0dfc071003a160c0a88a1702e605e40df81fe85e701c4228801100f603dc0d88209821a08243c1407b880e01ea07bc01100e2101c2ce82f30c3604341de879d0aaa129c17c879a802301c420380f70b2600443d287f50bda0efc3fd87f711ce1f3c4c2878c8023155c00886d30e9e1ea42f683bf0d72204407d8791130a1f4a008c4d90bda0efc0088ad30ed500462a684ad00221cfc36187d903e62264304870d0576140631a865f073a21bc3a644d98f0a1db44c1893f0f42255c3d540f780e210ac214840701ed09fe45188b50b6e21aa0fdc3db11721a5c34d898f10c2174432788bb14820e3c506827f03f607e44db801281ef03dc3ff88190ec61c9c3b481c90f3613645c987dd0c72218415b83690c32192c4bf82db087a144c01981150a01136646183bd0f0103de07b84d90fea2c1c3e78b05129e24ea26cc1f311560e5434882b7178d03de3ae85b101ee27ec26c879291bf0ef43b9475d91860ef407bc1f311561ddc34880f680f71ed403d8bcc8c370d2430d87ff128a206230dc72b03e6257a179c2f30f01179e3da87a90f660f6c46f445180e2101c3d1861b0fe21b1435284510fce179c3b844518fe2101c23286c50d4a11443e6820b021a1e2a03fc0710ee21e2c086807e8c3701c4203861b0fde164c2f683bf0fd61f9c3ae854d095a1e2a3aec7e10f9a286415b875c8c3701c42158429069a186c3f38405880a14ac3f082570f1628740f984a902a21f3450c812f08f20adc30a898c880b10140da461b8fc21e2c30d8a1d8ee21e2c4f5c3bd1185137e3ac84df060926be1f7859909e215aa098c5cf0bf204c24b9c443011101ee03d86a492bf176430485dd0d46242c36287de8e5b1cb441c494590720bd43ee492189e214ac591858c911f095c4fd812f0fa618d4485434d8006001c447410d877a00d4256834d08620434082896491cf142c56740119216218432586390c3219dc15b895706d2239c3a983d707b215ac16d843d09a6004449248d58006001c002867e911f0014345475d8a16135429d88d50ce11cae2ab8b07152a2002386c2b9072902161308084889b135c226468f940a295a211c0730d1d030629185970b16107c211858d021e1a7c24c873103ba1344591832d018100460088b10808701dc021451f8576147a375c00715e91a3e0088a3a8b53066c55c4521809e2ad2264c42117f112c60058aee887714ac5ed41ad88fa06b21a4c21315f50c6620f8a2685030c6414042898512294a022c1c7008905762d485c7108a05742d1432586c210e212ec4f108ed074620681150875057628a815d0901058612e85210afd056e28e8161165501ee54785d080e3044c038815b03a20e0403d41d18b320fbc07f89390ad6217442680e101ce152c1ea844f076e0676187837280f701c40ad8113033a074417b807b0f861fa440987f917662c6c3eb881d09620da45a0829b0d4a2484354407b80e2056c03d819d03a2044c2ab82f7064a0d22258c07102b606740e8811305ee082a1a4c7ad164a25cc581896d0fa90bde27884750d1e11da0e8c11312be044c038815b03a20b4c0ce876f04171dec104c51110961a9410484b10fed0826288884b0d52193c352877710c2244c288840b139a1c341cd8209057625120e8c1131641067603d815b00e2044c40087f1105a1bac395876710360674169882508aa082c50e87df07ba0f6415b8957053623ec204840d0c2a184c4628891111e119c3ae81d111b1082e089895f04150b4e2788b8308ed082e03d8782833b01ec038815b02261e143c1895f041613c40ce420b80f6044c3c1895f041620b20adc38100f6))))) (q (q (q (ReplayFast.packedGroup 6 0x6d21f5c04d07d50efe0a58ad903fe02441198791077e157c03cc7dd00f220c2202c47708f20cd452f43eb809614121e6c389070e074a0dac7e9036a1fba1dfc55f10550d26066838702ba0e240b881d3068f052c5ee434394ba01440638b2885eb0adc454870885d70bd4000804904f20bac0ae876a85d716744dd8b1716c60bac0da87e885d72e1c1a18813102a1f4c22e825b05d50d0e5c3892d07b609fc35142f58092000413c82f305e90c7652e8a5f0402054c04c805085eb0e1c1c48ad50d161a1c3448683178623b4205896d068e129c33f42f38296066c5ab84f509e62a7213cc3bf048a09e411682f30ac62d740ff42f3848a238c45b84fb09fa031c54e88bd0532065413a810f00d20a3a116c4f116ba02be23d80af08ed012602487a4830b03340c2826d031a2b820c2c0cd147e06fc5704125879a08b2024c7ad0092049400085090a161ebc066818508522a6a0c2c0cd0b2209b439c830f0309049602485110f69012602487a8822f0af40cf40498f46049435286750c96012400087370df61aec18e87a105ea09e43d9836907b614ec21f81d1127613ac08b82f2863b01244fd876c85eb24b43da42f388120b561b485ef0a81049602482d50f6a1e1443087a90816242c3d084a707360ac44e680a30eda00d41de896510ae0bfc09282a500d20dd211dc2b904750b563d1804900021e144c782790f661ea4520829107b612a43b689fb0f420da423a84d30b690b4e215826d0b1d0a162fb818a84f3164c0b0c9cf02822af2024c0490e6e1bec35d87ad0f4a1e8c3d487ab17fe1ed44e9840b12fe09e432589b702c109e615c82bb0d761cdc430891311a627320f5c64b0cea15040f582350822103c42289b10bdd08d635286750c9608d421e425f822a10f211ac57f04f215020fec8bb114e227a024c7ab03fa00042c9820910b2134c3d287a30f0a1eb40248a91130a1e82105c1eb0a7900960138023004a120a104c99f0ad507f600087ad0f4a1e8c3d487ab0f6602543da81fd019a06340d5873883fb0f6c37d87370f5e2dc402489db039507ee0c680cd0ed206ae13681be834f06340d581bf0cc203360d380cd0c7906fe06580b1169506ae135892304da001c30241a78a56066421d831109a106361878529030b220c5a4417d84d60d0a0b0c45512fe0aec32586750d4a24a40b0825f0ba627fc2e3417786d61b720b9ca630db104c6188819b00c1034e5ea87f6810b01c420f80850f861e7c3e580d3080e1eec28885770d4a218448587b7094e069a069c071083e1f2c3dc87c30f76101c3e080d307de16642b5856f09a6144400d825b15220cd4198897b0f0e1edc15888f481a71f0c33287c8810b01c420f841d080e034c0428173026220b44158a9709a611c41c3846b061a27dc0a8879482e716641df413182fa01c42038173083e1b143518601116a151420e8421069205dc0c287470d961ffc57088b9144608dc14b89e303920f8c098821a830b101c20f86c50d4a218422e841d121606140d586e5080e1b140c686a28357129c2548788831b22d451184d316b506163ec8831094e22920bec071080e26d40b941778ee21e2c1dd89a882e701c420f879d02bb12a4559408581a601c420f8407010a20b40ae882b07de166452186371369057640e8071083e20b420384e5152d02160698071083e101c04283ef0b32290c31b815d170e0d2438c858082bb166458a879d027b260c3c1408580e2107c09e840702ba151422a8823104a1d4c36b8237152a2a5c12c86c507c60f9435286a3116a18044f185c70bc617d4042415d80e2107c20389b510721914412413d80e2107c20387e10fe21f9c12c813d0b3225ec15b878b0f9a260c3b8413d80e2107c086ca1f0fe1034e038841f083a108420386bb0e6e1eb43d187390f6a072412c80d30a8a11742308bff0f5e26bc3d989d3046e2a5454b857d09da0f8c1f286a30b8e18042fa818c81a701c420f87b5080e26d203fc3db114622d44788a4080f712ac559401182a2285c07b400180221ec441487fd00f6115422e8821105e00042788b83169a0b4a000c82908aa208440b87c70fda20d41ed80011172101c34b80d3131e2904148883b0f3101ee00887b10fda01ec41a807f102e0434089846f0f3212ac3ed86e9130e05dc41784f112a50436169882f0f321dfc0a88a1701ee00d40bb87da81ef06040be81d502e501fe00887b10fda01ec41a8821102e1ff403f840701a610343e388290e461d7c37181f304ae17642a385cd0b7616f433687990efe043441780f7012202641c78391109a0f5c21b829b0ae21f6c11981fd006a2622086c50b09aa22040c2808680ff00443f687c71042205c41487230ebe1b8c03f87fc81ef080c0a18b5480ff07cc2ec85cd0e1a0e542dd85dd0c9e21a433182bb0e0a0e744db80a7014a21bc0ae874909d21454446813d0c2101ee008867d0fd900460388407002201ec38d88130fd21b6c3ab87f90f861eb403f882d063a1b1435286a30d522184300864f139a0e6c49489b7050a0294040881d037e1e52040c45b143616ac2e385e5046a278203fc7ad080e10a421587410392082c40987570e3628944158bc90d2e1a6c4c788610c9e0e3c1ce89b703a210e404083610bbd01ee0088071080e115422e807b0f761e7c3dc87c10f8a01fc3e5851112da) (q (ReplayFast.packedGroup 6 0x251a182c38704660c141298b13011e013c4fb430582ba052c4e2846f08f6134c3ce879b05de156a0fec3d5057a08c45af8195026a001423d83070a090716340867f0c76003434182b703f90666012819907e22ccc4568b7e83330e241c38199018e0f4c4568990833300940248387054e041c09083d5061e0dcc0e2825515e628dc13a819916462d0c14e8139115a0514073844b07760cba0e2c0b1175e0af411884c710bd04c623c81c508e9041e0128121019610cc083810d023a04c435a8685170e0bbc59f855904660f5c1c48b470a660c24030822b045e04d412a81ff0af20bfe35283a70e210bbe34888a1055d082606582ef168d04c6083806900ce14e40128121037e218c1c380cb07122ce45b681310b5208ba0a7c10300d22ce4504844a823b1b9c4154107804a04840658107023a0bfc1b382550206053c3ce8b870af21a943518913116a16241828b390a66082419389d686cf032c1c480ab0222111c5a3853316be0c241968061068726b411842ff804a0484083806900ce14e4065838705fe06fc12a8b6d065f1e740cd82f3099a08bc26982330f02156c34888a113a615e217fc38709522fdc378411d804a048408380cb023a053c3ce8b8705fe095408185790d4a1a8c48988b50b120c141778b38860b0f5c1f88b330aba0e2404f8b310466054c10242ff81960e24055811102360e1c11882bd00c22ccc0288135168e0cb4321414f89520824599814f138908260658b470a662d7c52d411d80d2019c29c80490412046c45685ad00a1041e01283bb023a08244d4803b17de00941dd811d0196044415e8b33020e0bbe22583270a65082603480670a7201241b9844b07e22ccc45685ac824316641f789390412092455e83310656113c2248b4707760482175c6df0e3e1d6c2e442a38dae1c5c3a985c8853b219411742958aba156c17884dd15f909fe17f82fd065e0dd2008c4a9002109e626081bc804b0e0401241fd84b607a648f8754839715c419c8abc836b11d42b882a31579069e1fb885b116e26720c2c1c302b1055e0e28158827b255447540d383b205fa047c1c704a5017e42c820880930124279830d169211aa024c4f3178900960008049004a1f843fc87f500be023c3fb8455030a1fec0ab8867180e2c1c3ff8be70b6a1a5c34c890906ce0d841d386770cda0a544608a870dba2204182812d0be1017e01287f50ff21f84400805f0ff60a7406987ff011e1fdc3188aae81a700943fc805f0ff6117440080010092091413c87f709aa096c0ff8a45027624da02fc02510021fe4024800100be023c06940db931e17441c681f703ea28ca047c025009205743c6405f845a0efc116843a804b00943c5802500be0bac0008049027a055c3ca879110ce1e4c5db879b011e08cc0ff82010276024446088a7071d023e3c9879b011e1584048869704060e9c319408f8f222edc1c7898f0d2e15843cd40799022157c41140258092023c03c802515a1023e024805f000204f40ab81b511860ef43b840798092017c1758001027a055c31b802503fe080409d814d06862ca402680cb011e24d40918965034e08040488079071e18a4317898f112221a434b858912d22304413407987562dda012c05f05d60004024813d02ae219c31b82130466297418b827f01b6009436987130d72205440c8a8d1212295447781f703ea0a542fb8888804b0004024805f05d618dc09e815710ce08cc52e831704fe036c012882b158a0a6c3eb88c3077a1dea012c02500f212b446183bd0396142c3be41cb8f02158434b8699074e244c33b88c10e9207a429e40798d6201e439f87d9172a142c32481d10395036e51282f10a162a445bb88c3077a07f401282ef0e9e20642ad88ef01b60f94394869703da197c14a85d10b96057c0fb85aa85df0f6c3c0427f834e230c1de8778834f207440888230eca1f520abc2450b2615bc2ed81fe827b017c1758049027a055c0008049048a2b440fd81a70f3907ee42d814703fd069e1758157009200041228ad10f22017c3c9863711c6134c0ff813b026a299412a8937034d055e02f82eb0092055c09ec867161a043409e879b07b6156434888a111da1e7209ec10d161a16740fd827f11da04f4370427f8b3a1a8c13f878113062c5a0fdc10d161a16744338a2507b6241403c41a788160bba0abc38900020124122805f05d6069c0fd81ff02ae07141e588e285df2e1c2bf41fb965208bc0278a8b14bd069e000824503fe08040a6885b06862ca4471832d126a0cc400080cb070e2d0c1e889eb05dd017e000805f031a069c0668005124606fa0d3c05f009200041c482eb086e069c0fd8387019a2b5400c802d0d161a1c5e184030cfe074c25681bc886f164c2f6405f85d600040248437001210ec2ce845116ae043426981ff0466080c39e809100be153a086c10d0fd1017e586855f00be208a228c00100920bac21b843b161a066c09d8143028e2f4c54e84d30db20cb444185090d820f540658a3712b208cc3cd855b0d2e1a441d388a1125a20b444688248877066c1228a6515a208bc063884d03fe2e045e94437800201241df838707122e121dfc24503fe0efc0ab81c51702265a1dfc245029a080442d8aa5126a22f41a4c38716862eaa175c00100920bac1a4827902ba0f340a58405094e11bc23d84d3077e) (ReplayFast.packedGroup 6 0x29b41e184af09fe219c1c382ab071201941238adb06a20ce41ea80c700a2063c114823316260a540c8869102ce22844d588eb17a20a6c3c5424794da003443f89d1048d0cc64e087d8848f219c1e184af119a1e2c14d825b10f615e20e5c00d02ae0c141c4805f00ca0aac1988adb06a2072c1ea8247048a0dbe568811c848f01a4139812313020dbc251848b0076091c2b78549017a1daa1b7c07112e20d6e2b2854c86630e240ab806500be003443f8331048a0472198c15700d20e240068065015a0dbc43f803b00be0cc4244835307aa031c4c08123048e0efc2b74247848e089432b433182ae01a41c4800d00ca02b41b7887f007612644b88abd04920c1c09180a106b60cc42b583bf8a9202dc3b5436f801a0e240ab806510fe00ec02f82ab00d201c4092848f12e20f541a780ad048a09240e5898102460d9e2b289c6860b0e2429283870df201920abc1570712017c006830502e60d9c250836f065e0afc1678271079628c429b436f871206fc5108007000a00bc17a436780be055c182817307120d9c53e800d070e0b3c17683cb10ea14da1b3c38900be00340df8a21000e0bba182c1570b3a0034182835789421532197c495091e078c29b430594fa0ddc0ab805f060a13fc1c48387064f003416782ab05da14dc0448011167a031c1e9822906722792182c38900be00340df838705de128417a802f05ff1be4293800485eb2b9458f42ef85962c7c293834d11aa03f43b480470cc1055e53f8156859b14343f541b59396206a0abc1b500be00341c482cd02ae12841c382cf04e214dc0088b3d0452091c532815884e312440b5813704e2124a0abc00d059a0e240da805f06ee0e1c16582ab059e0bb429b808900222cf41e981cb14ca055a176c499163e04dc13841b594fe00340da84a307120b341c382cf10fe059c248853703b21544174817e859b2be427b830d0ae20bb41ea41b5836a0032157c45704190a1e47d87d8836b0e241c3804882fb125436a848e8093128c165887f0091017e1c0800d0936017c31f4155893610140a582ce82a7003424d8387010b0b2c0be86f080bf003424d805f00d201ac038808505822b041a78153155a0a945a48abd12e1054e0b38b48824b0d4c1a8848e810b0e241c3833f138901c624883570929017e006849b00e2054c042822d00bd021624d8a7f020e031c45b8475010a15c202fc05f09e209740da856702aa04942674153834e06d408380cb02a62d820dac4f113d211d4042c2a5157901c6006849b00e229fc0da822d010906d61c48107018e22dc23b8475036a0a1c0bec33f0929041e1ea828f0652296a042c4f104ba0f1423a4071801a126c2588389070e0126165802d0929003600680250b2e01241db854e80930094006841f00e2048402485970b1614240ed826d070221c4042817d0a520d4c1a7863710ce111408383d707da2ccc52f813b029a0abc1d384690f250abe34b89690f2d05f6136826b11aa05f433087410ed22b842728a90810b107c2c5826d010a14a41a9834f10ce11141eb8a0e80930abc0068025083e01c40ed826d04d6165c2c5888b0ca20d4c1a7804908890abe012800d083e01c409081db04da165c2c582af077602142948353069e1114599838716920f2c00f8149031e11ec047822e855f107c0ed826b0b2e162c2a584a902e202141a7844916662d240a48190810b09b41358738801b0e040128085004a0abc166800d05de1e6c3ce85870f250bbe2cc83ef048a15ba006c2cd055e0bbc00642f388ba12f2177c4a7079a052c20242cd804a066400642098842040c10442af801a1e140128199876e230a0a9c38900ce01ac1c3806302ca051457f408f87d6023a09eca5d0446011419683d4823b08a454581fe821b25842bd41078ffe1fbc415882315221f72044c011046101261f68153166500461c48195070e018a006c025010a00940068421083a101c219804907ae0f1c1f780110dd6043408e82ef027a08cc14e4049804a003420e8421080e00440448b15020e1bac433804904660f4414e4107801a101c0448b15004a16642b78245055d02260068407002200940838433021a047417782cd03320eec21083870556153c22084430aa20224259817503fe297c1198ba309a60122177c82d10021f7c412890b14de243a166c2ff11d5041e2cc805e809323ac35286a310c222d42ad8b92802300940068421080e0b3401c8049162a041c008878d0ef625b43c44107820e2c52157cb7d1425012602482af05e62ebc5a18274859b00940068421077626a401d89730a9d0abe1c3838907a20f3c3378883146e02c20fec13108ea0cb402841998ef602543bc415382a6297a083cb7d055d00360838025024210cc0cc810d023a0b34433868505de2cfc119838904b607f45c586a5001a2b443c4879305362392166c433021a04741c38389170a066c1668a3704ea13442d483d305390b361c4838701621be44ac83d30a1208cc4c884d3059a18c42ad42cd905a20043ef8a9110490666083802503322ccc16682751686052459d42cd804a06640e2ca67166506660cc81070712071412a800d04ea2cec0a587b503fb2e1c5be8578801b0e1c56a86810cfe003434181ad05e907161c382cd071206642988107004a04840e281fd018e0f4c1828229031e0654028800506de))) (q (ReplayFast.packedGroup 6 0x3960058005059614bc37640bb802e023c00680ad094610a45a189de815b005c0478429001a02ec1c480ac81770014491852f04e102b600b808f085200345a180070059023e0908017001a02d41c4808f0946126c250803b031e002c00282e30a5a233c08688530a92219c27f8381015a06440ca80e501761e4c0d1878a81cb039409141a3801a043400b852d0e7a04ec0998135028e12641178a9d06960d4411983390f360f5c49582ee832b00ec596876a832300ec063812316f1063e00684a1093604841c4800d002e02d45a4800701fa1cc41a6866111aa142429181858d02055622b8ace816b09ac550408f801a055400b80050a5a01c439a8133138a04840aa8005001a005c296848f0e6a0ac42c88071026e04cc0b38853021a049443380b5030a0f5411783d70466080c048808f00f21f9a047c78b10ce091c317898f10d2186434b808f0ac2114c3ee4185844607fa05ac155000a003400b852d091e0b24056807102ce1cd401d813710a604940908a4f030a031c4c08123016906161ea89a7045d055600b800d005a053c17a8aa1000d053e29682c5091d048600b800d0b2e107c0ed88cf04d6048425189de8243005c0ed800d083e165c467826b1246001c001802c823b019c08b40b186aa0d64247408f83221faa00bc08f002e00341c3838107a20a1c08e8067021e08c405881370a6e268a08ec005032a08c417a81e509420b2c3764117822e08c205bc1d903aa1242047c017001a0864035806916920f44540405f8d461aca00bc1f10016003402f80b703ce01ac0348121011e128c24d82e309fe053c00b815514ba09d408e4155860e190200bc00d00be02dc034806b03e2053c09081e7011e126c27f800b05c61284251833b04ea005c0aa8185027208941ea835106a612620aac2290456063c06383d30c82014200bc13712e208c40638016829f2ccc13a8a66811f07c40058009001a017c05b81e700d601a40908071024a059c099813704ea08c44b880c70796053c0aa808f08ed053e19d84ff16020aac00b864114b9005e11988670f36156c34888a10d2e0e9c12981a3064e06fc00b813d029e085c36440178ab61a6433686770d2e0e9c3c582cf13ea0f941f18793002e187436441bf8ab61a444508209037e04f2104c2ff0f161e4c4c5825b0fbd07c65a480b683cf04345a440b787020a1c00580b7001a0cc425082cb03e208240f38067019614dc497822e841304cc09a836f093107c61c082870016003419884a1059602dc02f81210936128c0048233060a079c033853705da09543cd832714ba07c41f68208864f274417f430584660e04143800b001a0cc425082cb00be048405b849b09fe219c25180090266070c24c8b330a120c14193835d11d21e6a1b7c30504510cc6006805f07020a1c00580b7065e2c0416542ef94f20cc2167c2ff0f2621f412d8832848314343ec41bf829e19743f8414f8aea23aa09ec9bd104902de00682870012002c0a784a107020b2c05b80050a4e2c7a05bc00d00be0a1c0a783810942126c2518121037e066c0058009019608bc11985a90a12122405b8139027a09045e9414f801a017c0908287037e066c1c082f5019608bc11982cf0a120bbc0a7813d178a29720a7c00d05ea002c0048b01016f040c0858255001a012401d836f0776053c20c80b686df1e0417fc7b50af21a8c45a855b09ca1eaa177c00d037e0bd408183810016002404284c9076e298423b8475079204cc22582df09290b3e0cd81bf05ea032c11781030702002c441848f092216a41e482cb026611e41db829585be112a0dfc1bf05fd0a1e006836f09460f320abc9a7051e01344d2410d861e1494441405f80be2c24143800d059e126c25084a300be055c005800904aa0bbc182886714da0f0c1c082cb095e1e2c58f8499019604dc1178233052a043434b8bd1074e263c14d845317390bbe00682cf0942126c251815700160024143805f03360e0417780cb045e16a424481390386056409e8bc0859f0a1c31f4157801a055c1c38389059d055e143838707120e04030815686df00341a4c387071200b217ac17d0d3e21e4248428780be00341c4834900160e04143830505ea128c250803b05962c7c24c80cb0216040c09b822f0492091455e80a107ea0f541df832a85eb017c0068349050e0c14248869f01960bd2182c1e50a6d0bd6006805f0692059c09b822f048a1e12156c50d09aa115c154c4bb14b215e2143caa910ee066c2b8822f018e2132123c079071e0e4414d8b76839702ac0938110805b00b4017849483232054143881e82af0e1c0068b43005e1abc17a8b7309360bba02fc38102ae01ac034805f001a064425082c10e6a0d3c0e58b49001621fc47b8aac8397055c006806b00d206442508735069e149403882c100be0e241c3806512e221fc1198aad05220ab419a878511c6072c3f8881b106629dc41c41cb8552219c12d879b173204320c8c15700be00340c883d7039629fc4338a6d0786156425786990d2219b445083cb0462060c4758bd1131628bc3f541cb934224340b9419182ae017c0068389060a0e1c03282ab039613fc0c8824715b60d4419c8a5d06dd091e53683c309fe219c006887f023a08cc52e8295060e0ce434c869106ba19dc45088eb0a7606d428689508323017c0068157060a) (q (ReplayFast.packedGroup 6 0xdec00987ed0022047440b87fd042e18d441482bb105e197c324883507b61d7c39186e30106119403e86970d32263c33680d70719036e190847881af29cc26b817680fb0f6c14b815b00f9020e417845d106a0f6c39186e310420774557851d0d2e1a644c780db0cda0e34310828110f9004e044837b023a205c41a882f0fda0f6c56f8255059e1f1c11b88b90d2e1a444c785ff071e1c8c37181f3043a086c23180d7010606240094217906a0dec3f683db114622d41c7855d0ab222e404887b10466085c3e3820503a2052c5b3432182962d220e8c0cb04da08aa03ec55d0ab2074411e807c863f052c1a442cf823a1684044858b00220b4c167411d823a0dec000801101120c7c3d88799048a07fc0a18b48863f14d418f89dc85770aec35641ed83da136c29e430793ea22ec29e853b064217ba08ec089002204740f2830713ba1ec43cc849f034e09dc08380c5116d0c1e1bd811d0fda20bc41087c703e6115c2e6886908a61dfc3ed87b10f3200d4252861f0691054e0a987c483df12940b0c97706910476008811d04da07bc0b085850e621ec41228b49029607fa0f7c11d04da0044167811d04da07bc3cc8011094a1cd2176c00301c90af621182dc83df0dec3d887ed048a20bc3ed882108ae0eaa0eac16700e1047617683890112164400882cf0196047415e8231045607bc09a81370492075457b83070f310bb61c4838701121644296858f00220dec176808508de2774065811d046208ac09a856508f50bb604485910a120dec3f68817105e1f6c0aa8820859f14b44ee42b58fb60a6c41041858fca212440840e5869a03f4003800511aa06143304011870202241bd8011001a2a840f0837b001a14bc033806b1686124425080e4844b08943df401180222eea112c819102a204426e8602837f1e8447d87aa82a71edc22987c0802307241bd83970022054c4148001019a06fa0eec835105e11741ed875f0e461b8c4108217155e302c34b81f703ea218406d81690bae184435641bf906a20bc3f688170ebe1c8c1cb82b5161e29d426b8409081a1a642d7866d0c460a0436e4169881a28a2008c37b072e054c00087b1048a00420a9c089072e2a840f0852f00d612641c382cb059e1e62044c37b080e10a42158089069a06fc260800301fa001400c802f03ba00340d4868102fa19840a98769178625a44c588430d362354148864f094205a20bec49b02f9054e0ee8593011206fc215842900060014260802f06f600340d48681011e0d3421380fd04de16343288509137223540a981550cc10776044865482d323e417d4089811205a41bd800d02ae109c3c6832706f6101c21384290856072404480cd0a5605a400681dd148e164c176822506f600340ab879107b622e434b869b131e21843278a41127610e4148878906ba27b455642258f7e1bfc39d87bb176a0cc4158839b0c6a218445188b50c960c9411243318e3a05f43e084a10f6e0a6c544893a864f02240b4837b001a055c0ee8a470b261e6a176c37b02d20034044878b02af128c0ab41dd86f60034295842b0852109c0f081dd05ea06a426884a1152505a61bd8427011203340b48000844b22ec3df87c9176a26dc52081d108720bb437a8225140505a6044881706f61fb4213852b080e0c9c309879917420ac40ab816915d2129441088fb0fb50c9e36387fd07360ac45d08798856b20bc41a87ed0ffa205c53a88b5075908961ed89b703a229aa044c089044a0dec006852f09360dbc248422581120ad41bd800d044a1e5a15ac08906f6003404782b5064e1a543b5808906f6003429782ce864f08943c3879308ae07cc3c484d510d90ad61bd8089001a1e2c112c4a30449022615a842706f6022400042b5856a109c297842b08520c9a15ac37b084e02243e3882f1042115c3fe852f080e0ad43ed81f3072a0ac419e8798856b20bc41084d50fda1ff440b875f0e461b8c16884530662194c32d88c507b20f74363864f0ce60e6c129c369056a2494129843c864f0e9419343ad8a1611744bf82b905761d7c3718500874b2a7c1b7c16b16850cf6252849686631f6c417881710421fb449d83a508a50c9e0728b42849f15bc127856a811309ac1e880888647019c03582f512b50c7e1368590860f00d40bd430589ca1e6a17fc4ab12f100460088854857b09b406582bc85db0c8c18f8438859f129451e42c59062115c41142878f5e264c3d941ab83562772138c7f511b220420a4c14908ed070e45b80510ae2070c23b4253822a17ba127c2731429091e0e38b4e84870cf429d41fd824a16fc23a83eb03f901be0378060844b14bc51e421996ce03940b3852d1459085e417882109ba20d2104c28b091d07c61d686990cee19b45a8887d0f25079e4fc853a83cb14b425c41d58196072a0dfc4290856001a069c2790daa034a0d1cb2f04de1a7c3b04191876a153a0c7c429119d055e2938a3c824716642a541218b32093a086c125051605f205dc4d308ea219a056c52709a1023e0068017011e01a4215826d01960b4c2c8895b03b6164c2848389015a002c1158231070208cc0ab8183026a04dc12181cb0d2a01241658203092a024424d80790fd61fbc52a87e680f3219c03c82470c5e263c43486770d2e2d44316879a815b032c136811c811f005c006808f084e10a405684a10176) (ReplayFast.packedGroup 6 0x1ff4414804303ea07dc109872301ea0dec0098079010620bc3f68835031e084c3fe88290ebe1c8c371807c8107063c000841f0106294203cc3810f321b8c3af837b0fda20bc00980010b2a20d43fe80791052010c3d881f30f8e07d40fb850b09ae0cec39180b50d2e1a641d389130cda221c36e87db01aa0394410815103fe297415280da81eb135c28586990cda0bcc33b8697122608ec0ad8a87050903964b1823b0e020a0206ac8870fb6142c39186e3095608ec410870109bd02d6371875f06f61fb441780130002165441a87fd00f220a402181f303ea07dc391807d9326040c14b823d0b8e17d42d182b90a16135c4a6865f122619a433a82f31112106a021c50b08ba135c19d80010866189c2e88a8d0cbe19cc335869707ca0f8c44382f31326288c021823d169214fc2e381290bea222202cc0f501aa016203cc01300f201f40ea879880fb2d2400940798f32000420f80130a5a1644597837b0fda165441a849f094a20843ed898b07ae03943d840138026277403c82d30f8e07cc03e882f016a20a422e85d10d2e2da205ac37b0fda004c4ee807905a61f1c0f9807d106a20bc11b84d70ab61a5c08b85d108ae20843d88ab30f3101e641780010b2a20d426b80790f8e288c34b80b5105211741f340b580f21f1c0008595106a20bc26b837b14461a5c3f681f30f6217443cc84571042045c03d8151138901e60008595106a004c4ee882f016a1a64336841f04da032c2c8850900f2208444081830461045e34b83a70f32127c252882108a61f6a088c34f06a601a4000841f164e2fc4227410389d628aa072c01300d22d242968001083e16440ea81670286129409c8219044e2c9a05ac99304660742041c001083e163c1f7831906a62c9c111893880fb000420f858f07de042459c832b0a6501e6000841f038a01f2009c001083e004c044808300f220bc41487c708ba07cc45586911631020e03c808310690226297858a8107000420f83190a5e294203cc0130002107c135858e80270e0400980010b2a20bc414883508ba135c03c84b70f8d01e61c480790f321ec41c3806302862cf203cc26b0002107c2c8401380021654035841f016a14bc55081e1070e2b1c433882f0f8e20d4410801183e6288c22b897c80030e04000801306f6003424d80790a461c74044838701060b2c248801101ca05b4099847901d30b842a840e586f6000400680790a46004c047808912b60e1c008826f0936124406bc16716d9004e1c0837b0002023c0088089001a01e44ad8523002609bc1c380d7094212440728b3916da0c340b381370266133428381c702b1039653181730ea2133206bc37b0002022400680790a46162c047895b070e00440418a7104de0b2c081848f0946152401d8b7880f30e041bd8001001a004c03c849b01ae0d2417c8167028a0bfc23b8139066a06ec28240d781120004041837b0002003403c849b070e0e24042408386f6023c0f2800c80f30e04000837b001a01e41ab837b0002004c072808900f2163c006858b10ce1424034808307ae2ce41818387071204640248bbc81070dec000800d011201e42c5801310ce03942c78509011e03cc0348177022e04741c38389009205041818b3914c62ac43c281ff0276020c36686970d321a6c1d3898f0cee19b432782ef071a2d445e787170faa0a4c06b40ab8946153203cc37b0002023c00980e5071205f42c2800d00f20224074869513ce02aa074c37b0002023c00980e5071205f42c28079001a02245478189017e1a54055c0690156072c088804d01d20a3a0c4c867031227ac3d986030f0d062611287710312180c3c041898f821f2432c8c0a82fb00041bd800d00f212840f783870712124419f87850d2a1cf2085c1f308ae2a3203cc01300020394034837b001a0044044810b070e0e2403082cb00922efc284808f10ce05dc08b800d023a05f40a080bf06060f5453181a1156201e424a833f02b307fc3c240798a12122409c81590402024403c82370f35061e14582ca82fb219c3018083810620c20bbc7ef143216d20a0c86703e21e6a085c00101ca01a41bd800d01121644085838707120124165803b0932123c19f854917de1cf40ca40e581ca00041bd808f002209ba08bc7c10f92262c3db40e580020dec006801101121644284852d05da000c003800501431284016401386f6000400680890b26214c2c788cf0a46039408480a10702004a050c49b139e050408380450869004e072811706f60004006808910a6148c2c988cf0b1e0e1c1c4806110fe004c1fa817717120dd455680a082ef216c12581fa81430dec000800d0112214c29185930b1e03941c4838700c2045c43f808f0076040c085824f07ee02844e3411d83e62054408818508ae250a08cc7eb0fce2864121875881cb045c1bd8001001a022442985230a12164c4678011000613040be889301c9045e1bd80010112164c0068853090e1532009c56b0ade091c59c4001870202240098117023a004c08b808906f60004291858b002216844ad89dd0212040c2918119061a1ec400d8bfd1802213407880990efd055650285e10d1d047629484b882332ff459c4117802600440c681aa81af135c2da811906c20da414f836b0c1612fc0c385d281071f740aa882280fb041c1ea828f08de0cb41a181168027)))) (q (q (ReplayFast.packedGroup 6 0x3fc2698407083a1084165800f163e040c3c18b3d0a121de409d8581032624da01bc37b001a002c00080171596014406182e309420e0401b8127019e0d9c19c40cf86ee1ba403480ce81870dec0068001002e002c06182ab01d201a405880ce81d303a419740678002019c00e80ce81870d6c1bd800d00020e0401b8159067215441e082e701860cba086c37b001a000400b810d0ae206c4072804d0612217404f8061107a1daa0d8c37b001a128c3b5410d86f60034000832d01ca128c24d8503038e24cc3c240e5821a0824072410d86a614dc6048067021906ae1bd808e835307840b841a38b32153a0d0c4a915d9067e0b38092831b06343d5419586f600320c9c4570f2d063e4ea87aa805b00b42b5418d8f42114c3d1404580021e3a015ca4300560114066411d823a1b120c4c7a50f4e102c00087b482fb00e40bcc151008606040e08151140105de00588b082e7095445e416d82da092c12688b702e505b62ca816c82e71b44524416d8ada15bc27e86d082c713f459b4161877627c20adc4a305ad05662cc856a8283115422d8162826b15e435188b512622012097c4cd06a6133a084c38507060182079c9fd071603cc34a878281fb04bc40240d58a220da414d8455041a13a427380d5071903be1178229021209d2076c19b045d034e0de806701a5038e239883481a305ac3778490814314343be408b893e2aca044c06b0a4a1002032c38900c70e1c030c06100ca018c007402f8002202a016c333086900ae2b783fb13310026004802b0ee90026004859301110026122856f001200bc00083f3002d0026122856d0ade0cdc004802d1332014414c808b0a4100be122856d0ade0cdc52681bb00a200b607682008057091431281ff0402023c04c8097005a06dc028802b0ada0cdc2b7402b848a080404b81ff0c4a023c04c802d026a038c0db80510b32164c050802b0dfa0344033819f109a0c2c265850912921a944c7824504020264312808f012e00b40ff8135036e164c0688067033e213447183d7012200ba068c0d1053a09d411540e380ca018c03080028057080404b8625011e0ebc1c1806500c210bc015402d848a00b2050c593048a189405a402f871e1f8a016cac314c900a6122856d0ade226c45b84fd01c603bc0a58b2880331c841468494801f000c4ee400786ee2e8a001c0050006001c00780fd00321a242cc80290156277a014c007000a000c00780fd00321a242cc80290a9d00662ab89df02b2001c0028003003209e425484a3170900a600780fd07620502007c159005a23540028003000e2b8c05087410a22000c0028007005a2354050874114f62b84571840b0aee1a944898a7b15c208ec205802d000a000c0038029001e15dc28f86a510c20e740d888d5086600140038003005e006422a8661094e09fc1de8650805b29ec570802d0e8205645518ae2805b0014001800703a6128c0164159800218320a0c00d0c19012e0258193155504e62ce854e826f0adc2b488da82631fc41ed8838825f1f8c40680bd131504a638e8aa7092904863a580010ecd047643986a8823300043ba4117841204945344111870e0e2401681670e41040e12d836481eb139c2e140f3801a203a075c04507f90396092831481b7203440380951009035e21680010861030e160836d05f502f6061880c813b02741da8ab70179035631788a30c32192416e8423087d03362cc856d0ad60fe400d40c1946a003205ac08f101d02261bd80168107126c0388ac680fb00043de406f909a254a018c001084a0e8c19740138fe208544124011856a1fb2000c37b002600340008597031e107c044808f0182076c46380cd00fa0334000801303b60dec047841f0b2e0034044826f0062020c0c780c102420e044338011070e0e242a583b700de02d2008c001083e004c1bd800d011e0304090886703b6165c044826f0062020c3f580110fcd03361bd800100260034060808f083e04842cb81db011209bc01880830946126c3c58867094202d651186970f2e1e4c3c48087874e114a041c01306f6003404780010b2e01e40c78381070e0e242a583b700de1e1a03cc4a30f0d00c6000801303b6107c2cb837b001a022404788c7031e030409087c903e600c403c807d913a041c1db83ed16660e1c153813080f31fbc41882c510462f843298453123100c63f7849b0942219c162882310da1f72009c01300f200c4000841f002624541c087fd06f61fb42c5858f0a562774136807d0f8e044c41a87b1010e1e62018c381000216540418835016a1e6420f8113006227743e3837b0fda004c3fe87b1010e0e1c5b6814303fe080c07581b8810f03cc11b8509019a20844208086819b132413b408790521d7c39186e31042139404340b58702004c2918799006227740b08013070e129416580d7035100c6000859501061f1c0f98257106a0dec009841f00ce14ac2c8812f0d3e075c30a8799016a044c1c088290fda1ff43d8877f02f2068c0a88031006a0ad444a87da816b00040098799083e0e1c1918ba1094a0e041654083802603340d5407d80020fbc18c8c03167101e6035818d00d209bc51f4043893e09da009c381002601e40c7882f010620d426b882908ba000420f80430f8e07cc54683d70222162a021c6e30ebe0dec3f6882f002601e40418835031e) (q (ReplayFast.packedGroup 6 0x27606e849b013a030c28680dd09461e5a04ec0dd09461e3a033c3b5013a019a06ecb8701be000406e40df835a20b206ec807019f142c40440c38002005c3ce40878936021a060c49b08e900961bc83a9004a26a40b0800d0f1d009606082d709460094047878e8183009404783a90a9e020440780c1100a023c057c095100d009604080af001a203c02680af0752153c006802501831664406402584b208dc0128134815f0b5c04084a30f3a0b5c1d4854f09461664026839708661e4c39986f70f360c143018a97153203e428b8519082d02062cb854f0776046203ec83f021101e62cc8714809b020403c876f009a020416b854d0d2a1eec2a887b707761efc1b4807d0b261f2c525820f0c8d01f603e859c80ff01fc324404d809a02bc3dc404d81021afc39d86ff0716030421983d907ba0f6c5da87bd0002004c3e580c30f6e03143e0804d0ca6196c46283a70c9e19cc0678bca81a3104412f40cd86d217bc16a85430a320332067c6c706d2102c1a2839b046a10f41298519022a03362e980f4818b126c17b40c381021a543b740c181021efc0608695076e28d43b540c181021efc3cf8787146a128c1dd80390c3e01943de40b7882622fa048c09101d6290a057c37b0f7902b633380ae810306543de404d8f3e0f5c3de81530f920e2c2f6808109a60e1c155804d0b321f1a040c1530f921ef42f683d70f6e1f044e0813b0f8e16643df838707160aac2f68433009a21342b2820501321dba026cbb112a6013418680ce8047008c04040a98aae2e7a04fc45711cd002e00581a0812f0e04088408d90ee0192030c09700c1020e046806080e30dfc04f40258a22201a001c00300e2020c1bd8024810701c424d800109e2000c31f40718152000400180b709a60e0441b87c716162a5a002c59d1371000e0018001000a13c405b84d3106a20dc3e388d7105100160328071061e130c0418381000a05ac056408380e2130c187837b00ca002c00184f51666000445684f309e2046c2108381158e04cc04186f108f2123c16f82e10895020e24e8373018101c603284f10002000c27a8b33016e22b41c08071010613443a880ad083a0f5406e8499069603062cd844e815b002c563408380ca1494264800480e3065c056406381820012001c38900c6020c05b88ad018a0dec006849b07a6000c2928ad700e1020e27a8b33115a0dec1c0800d0936030c1ea830f0986045c4ba871d01060edc099800508f2046c14a40c3884210741e780038006030656680ac8107002c0b58082816f06ac5c740a989e220d204fc37d00c102462b783ff1331021e00582c70251021608782f480cf026c080404984b61ed200bc37b002d00de1da8a34802f003400b8695006300341c08086803b1134425401787120e1c00680130062000400b806110fe00dc02482c3003a2b243c040498002003425181d502ce124429b81d9007205fa01bc381001a128c03081d500920edc0604031801a128c0008a350712019c01b80b100620cbc1e082e9057e187c0304037871200dc04883d515ba030a01bc00d094600040728037009a027c0424091871224d40614085907a0182033c00d146a128c1db83a9022100de000830901c90076433801d1066206c3e58825107204c4085401d90ce00744a086a3116a2cfc3c0401d963a156c34888a1003a102c0da884b0f7d00763fd87bb160e14344804013803a216c01b8067002500de00e885b06f6003424d84fd02920d22009c01306f6000400b8085151e00da042c0010f0500de00e83ef00020dec00b8103070200dc351818f0c11004e00e885b0026019e1258387071207fc0a38060802700741f7806706f6003400080170f0a056c25181a70026000408180910206282c35283a70319007600e80850b3221c2042c3810109024638f875b0dbe20543e2881f0fd61f644658b910ff6102c464829b0d4a1a8c4da811d0566263c430860107ba0f641c8839d13b20202009c8330f9607cc0094085803a0dec006808500ce021e2518110810b000400e806706f6003400b8091010e126c0428784810f1e4c3c58103006e1e2435280870f2d0246000801d00ce0dec00b88330f9607cc0488013904a004c57840918f0a003424d808582ee0d22033c37b0d2a003200ec389003900de5058b90803b0dec0068001002e00dc24d801d116e070c2b88477063e217200ec37b001a00dc24d810d00ce02a4005801d016201c41ea833f01be03841028784803b0e041bd8037001a02a424d8067003a041c062800f01a2052c3c2401d821a0dec00680370152002c042849b016e03340008017080e035c00e8105018a225c078808302061e0c3b88091067e27242bd40cd80160dec006849b000203842b283d508ee00740998897010502de1bd800d150a00da042c00d09360e042cc8715010902a624d834880cf0dec006849b00020d2424d800b15da05140ea816710fe0bfc04982e50a6e02dc0bd403786f600340868001002e00dc127859900ce09cc2b880e107aa0e041c3801d00c2225c0cf878480cf00041bd8017006e093c2cc810d0f0a0dec00684a30002005c1c08067069207540b38537012500de1bd80a9013e00dc061c83d00c502a60268273176100de031837b013e08041bd809f001a04340008017159601441c080a90016030c2508037019a) (ReplayFast.packedGroup 6 0x9c440940218f1e027c04d8071100600cc04887e300ce0f5c01c88050042164c01e80951012011415740218066128c03e803101221f8c038880306d200e4402806707b20f7401984a30d9e1fcc37e825b013a191c33880d112d6008204ec8a10d8e15fc4b3839a8067026c2ab80910fc600e44038033013a10cc0408123076e0ea401880a10fa10276401809d013f02c43e8409d813600cc01c8805100e027c2c98031026e1fcc03ec2d70ee900ce04d8039100a201c22a80910fc6019c36784ad0fa20a6c04e880306d20f741ec809f0b2600c4288820d09d203a403e86170b8a00cc16e409d900e027425687d10136155c04887e30072152404f880301020ea401880a18fe61444061409f813600e440280910fc6019c1eb809f1012290c3d3409b8122019c03880bc812300e44028775032200dc4038091100602042cc80a1006102463ba8037100e024401c8805013600c409b810081371dd401c8805006e201c22a80910322164c40684e50136213c080409b8eea00e440281910b262034272806707c20f7c0488369006e201c36785150a26026c1bc87f3056e02ac206808901ca17044928033123902ae1b482b7087a2a0c16d811500661714054409b8072201427286cf0c9619344308677124a03941bc8b6f0fe5025601c880509a613942b5880c80cf019c3d340918fa216944614067812202cc3f18039100a019c04083b10b320254018406781661f8c05585510eea019c04d8175040502ae05987e3076a1dd2048c0b30fc60ecc3e88039100a22cc055854f0fe6201c1d884551006035440680911012011426a884e81ab00e44028803026e00c422a84e5132a24f442740b38eea02cc4f587d0816701c4059838b007203f2059c07110061dd401c880513d61f4414d80b30b2600c406a880702b60e3437e839881ab00e406a880481671dd44f587d100e2200c01c88050156252c40384030fe501c60388774813b068c3ba808100620eec01c8805012b203404a8a35100d01c60408031077600e44028871146a166404e403980721f444fd877480731e9c01c80710ee900e616887a70f1e002e0058151135203dc01c80b3040504061bc87f281ef0544254817901ed02b600180ac80e3026c56c807081ff026c47940fb979a1ed207ac45d0a2208e42bb86a50d46244c334847f06821b7206fc0450a1a20ba066c559140e138c2708076805f00bc5cd40c38d9e037c40240098012030a010c0210012033202cc02100120162079c009039d03c6010830681d700240aa40238012008a074c009004207aa072c021001217ba06fc00901f5037600483e881b70024010841681a7008437a40cf8042169a054c0210012175a044c0090042174a042c0090b9d01f600485ca80ef00242e34075801221ba039c0a90ab1015e0f987c6804300843914027894a0b0c03e402180421c0c03a871b0d2a1bca010c05700ee1c2c01080270e0e02140398716810b1bec03a871b0dee020e24d8ab280e70a6c03982d880ef0e0438740758e1e1c8c23e819480e7184c3638a0c80af0dec38740558a3607a414182a880a706243d44041891e09440c386aa807f1234069403d807a046425185230922059c2478695011100f608c84a30a46055c2488167021200dc01e800101021a5401f899b063a1e9a01fc001017a1fcc00087e30a4612440b3848f0562000401f8407100a256c136800f024a053c268822101060804349838d0c5e18640df87a8807f0e6c2dc8861030a192c49d87d0807b123c067808480131d2c1bd800901be1d7a004c1210ae61ccc3af84a3001215342ce875f0e661cdc251855100121d8c03a805700aa014c020803d00ee00fc1dd83b702fa0a8c27280dd0cf6150a004c1210e661d7c25180db0e9e1cdc004873b04b201cc3a3815b0e5d01ce039807701ca19e446840e58816048206fc00d0e9501ae12e80df02c613c423a866700d60ca45af88851761037e1168b8281bb1cfc1d887428113042414682cb06a21a3404440db8b321532018c9f301e6203c018879c81af13943f340c38e461b8c42340b588b607e445540af815e1a543b540af85f21e7400680da81430254406409d815e203203fc261115d01ae12e84f10cce11d414482a5054201ac3a284cd099e0d4c1894045802e011404080a10aae030c05a80450102005c06187f1013a01fc41987b50d2e0e9c3ce8a3507760edc3ef817d08a604f2061c045013a0ec42a840b5816a2d62050c017008a020406b4045813a02842ab863f0186011400080b193d61dd2022c0170089028600b80b10141035e40780b18002004c41c40a18a12027403f80a1101a02c4061801701e50216429808510a1030e284809d00fe028406180b10002203406180010fa2142403f80c30002027405080b101ba202406b80bd0f1e1f8c421898b052220144b787a681bb046406140d7806e1e3a058c85310a2043c05880d68187037400b80c300fe005c536859d1509037600b89f2819f0d544294045808a1e72050c07f013a142424783a10aa101fe00b80df0002201c00b80df0002033a00bcb870a1a028400b82cd006e1e5a00bc50d0f2e005c1c080dc802f14343fd807f1352005c404407f8716028428680e5106215cc04e83bd077609040da82f106d2262c525807f1379039600980dd8a1a2022061c013101d))) (q (ReplayFast.packedGroup 6 0x29400382b7014605cc0f440a5848a012405184fd165212c402640a38146012204bc04100b300140148031004a008c034801f0032004422980df012e284402c865b118a181c20a80d90b7619cc07840a3810622da050c083045d027e03584ce813b059c5ee409b94c20192038c52500e10266265806b00a10056233846d08b606bc00a4009814e0294004409786be145c4ae80b68127020c076806480e301c4265408f80e615c2044c0d901b900a60148012805b17d40e4818a8053134c014802d0126012603988e2805b004c044803904ae015c014803109a6021c015816d0046282c351804d0086189c0034029809201340478005005215cc269849f010e00ac23a8033005900a60148031000e018c04a407f80fe2aea04ac0010e49024e043802a80ff15b403f8abc805301240438013011e15cc015800500ae00cc014408f89aa00c2046c063003d022601884d50009021e26b8030801b0fdc0064083818e0032040c0cb001901fe1fa800c80fb10840064079883a0032039c3ef001901c6187800c80df0c44006406b861a0032032c0650019005600a80f2805f0f540064001800200ba02bc00100ad0026000800880d300042f440678002038a008c0010021017600082b480b700045bd405980022442029c00116d5013600087988077000440b403780021b8a019c0010b3d00c6000882e8057000441a402580021f6a00fc0010ff9006600087ec802700043d84007800220a2002c0011041000e3bf8001800e0004038876d002627ac3d584a900ba1e8c001800505ee0282009c001013e1e940128053000e00ac038876d13d61e841b48045006203ec09b86a50d4e1aa43d686170cee193c01b843d0f4609ec14d836309d20af2003c7850003027403180010f1a000401986950ee500060068041000200c4038804d004a00ac03386c50d4622d400380050b3a000c0398a8501ad001e0158067000200c4038804d004a1b1435386770d4a21840208397003e1a5400985ed018a0194046838707360e7415582b1014621fc01d80070a9227bc05c806901320ddc037400780ca21fc009808d0d2a0094015801911fa245c247805b03ce14944e184d3000d007e00080310056019c038804d0d8a1aa432786a30c021a94430898f00820004018802b00ce01c40268771000622ec1ce8929136e00144da80a5003e004c3bc849b00d500ae012877700b227ac01580338946025c006402b804a01e43fa802b0eee01644f587d300e201344098045056e00c412c89b3168207a43528815122600cc254805d05ed01e602c80250eee056c04d40638702003202fc5ed001901660128790805700943bb800500061f941da80450271009601580030aae02040188071009a010402c87a3012a020c51a87e707520edc2728a990a12037c01287e280b300ac00180410f150126011804580020032020c37b001900e602687c6804700c441b40218a1e082a00fc4590045005e131808901d50036010880a8017054445b801b040d000e04f80030716007c00583bb0042003451a838b003e0204047804d02061e3401c803108661e4c27281f3046e2fb454b8a990c061a5c348869d0826105428c8059074e17fc05a85bd0112086c13e87890bd6069409f89c08017008400f808100060e2c018808f009a002c35a80171531002e1c5808f009a003400180390aae002c284876b004b128c049807d0081002e00f808100622a642728778800700e403180030716002c00f81610ed5000e3b680030f56007c040838b09ca00c402480390f421aec21980250f4a1e9c4c5896b011e0f941f1804d1592288c54c8a970c061a7428c841500b216f4072827c800700841c5808f003e2b2401c8003010200c4022805f0aae22d414340398aae0e2c00f8081076e00e201ec16f02e206a40f186f88073230c057401f80720e2c05580ad00f20084001808f009a003424d803107b6155c022801f017601fa00fc38b015602b403c802100060114047804d00620f6c00f88ff16e1007e03c8031016200f4203838b015602b40108003008a003424d855703fa023c026815d02ee021c09482a7003e0b2418b83d50192003c0e4884b0822103c04483db0d4a1a8c4c788b5072615642ae8a07019a06cc17540b1871602ac05680790042000c047803107b623844a0400380060032056c0ab00f200c41c580b10042023c08188d1016602b44df40b387021f3a056c07907b6008457380ac81630f6c35188b5004202b61c5808f17d502ae1c580ab0aae02ba055c5570b3a2612001c08f000602b45af80c080f31ea403c806301061e4203cc0390716204401884e50042023c1c0804d007a2a5a031c38b012900ae002807900e200ac010859907de0654009893902b2217442680e101ce018c227819d07a9018e032841d08420f3c031402b8b3200ac050c013004101e60028079013b06540104005800a0c0401c809d015e066404e4005860200840068039013a00143c0409d813a1e6a04fc3810041027604e84a3012e203204ec3010129026e1bc8095801a0082048c0cf0c1d00f6010803d0aae00042ce407d861a2b5a038c1ab004100f601e854c80cf102c01c8030807b00f401c803108161bf420380670226128c3c6403d807a00e4033c1ab0df900f620380390dfa044c25187908073000401040338fa6) (q (ReplayFast.packedGroup 5 0x22bc38486a307c60f940fa88b50cd2156c25e8233047a060c03b802d01dd012e013802300522e1c54c403d80ca01540cd803d02ca018402580ee80c313cc04f403380ca00cc04e40138116004a02fc0ff00250176575801280b3018400940438086004a02ac3470025014e08f801280a3080c009404f8c3e004a025ca5d0025012652f80128077054400940338286004a00bc033002d00ae022802a80671054132857a8017002c033402b8016014a013c00b005500860058506803f01bc268400f800a00440e6400d815204ac51c400b808a004c006800b0066017a006c01f000e00a4005802301be00cc018800f00421a9c33b86a30d4a244c006839708ba00ec01b805b0d7a117449380f5129a01540af80908043212c025400d806202540068056803f002c01180df007601243538677003e00a4493804d004e009200fc0490d52193c35386770d4a218400580230062037c0148041003200ec00f8001136e00dc0f680210a7605a4069404b801a00e2024c02301be006e02d8578801b2aec03f800d116d002e00d800b002601ec026403f89561a84032401b8046003c005801b0072012442586a5000a010402b8013000601342e8804b077200d422a884d000e129402784cd099e240c17e812f007d013e036817f030205343a84049801e1424005807300260124025c003023e0132024c84d012e013c5d8401b8026003c12280730092006c1b884c50141006e02484f900a1003e011800f01be01a401c884b0d4a015c2e8400f80260134007824503fd003e0a180648017006c011800f001602340038511004a00dc15b8059007225ac12c884b11521a9431588611226117c1cf80750909006e005800f0082016417b849f0099003e031805b00820064012801f000a017401180370866155c00780070a222364548865f09d2139c451838d01120e42007c00b0046004c039804b0072290c03c82330aca006c126824b00e201ac04f809703be060c284800f109601f4351802f0c0202fc10f407980e60104012801900ba001400f804b011e0dc4269896b00ae0734040865300f22702040c45908b600e445085fb04d2099c05480090be6050410840798276081c001404b80e602040258093012e01f403c824901060a7400740818a4e1494040807d001d024e03980930103149c292800f010200bc03584c3157d025e42680988127012c028c09700d62af40498050812f220c032405989e2023c04d806b1579002e018802300c6025c02c804d004a007c286803910961a944898887000e127c009883b0086000c19a800a80b301040318058812f018c00980970082008c00f80250062) (ReplayFast.packedGroup 4 0x8a001c0008013009900060008027006e0024001802301be0014034800b0072016c00d88af055a1a8c18d88b50cd213bc59f8881046608fc0c1808501de17e40e4818b025a24da005c001004e0024034802301be0072004c0010061000e0148001809a01140038013000e00cc0138001004a0014011802b0072015c02080190022011c00485190a2e000c54b860301f2036a004c02704c2001401588af10960f8c1f286a50d460e9c45a80150ab5000e00585170a320064002802b001e005c22c845b074e17f44308009073a084420a800c8003001c011805b0066009c0038063094a0014015803900ae2fb411b8a99152e1a4428480010bfe086c0018183006a014c268801f0baa1334027806b00b201740104017804e00dc34b86a5002d00ae013800709a613940218004801711f4003c02d008a017c0268045004e015401f802b09a6021c01d847b16be132c23588dd06b200fc02a8b5f005600ec003802f007a2cd40284007800e008c28883d706660124005403f807e00b60228027000e00c4285808700aa012c0168038807f0134015803f09a6011402fc0270056001c0118511153200f401c4055809a00ac02f8002805b009c01b845d0032084c011805b0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h45 h52 h56 h58 h59 h61 h64 h91 h105 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2377,Z3591⟩,⟨(R u1 Z370 1),(R u1 Z1647 1),(R (R Z2616 u52 52) u59 59),Z3837⟩,⟨(R u71 Z717 71),Z1851,(R Z2801 u120 120),Z3952⟩,⟨(R Z1003 u92 92),(R u121 (R u105 Z2102 105) 121),(R (R Z3237 u59 59) u61 61),(R Z4030 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1456,Z2412,Z3665⟩,⟨Z472,Z1722,Z2681,Z3881⟩,⟨(R Z786 u96 96),(R u6 Z1920 6),Z2824,Z3970⟩,⟨(R Z1054 u69 69),(R u105 Z2198 105),(R (R Z3316 u96 96) u120 120),(R Z4051 u26 26)⟩⟩,⟨⟨(R u6 Z257 6),Z1512,Z2469,Z3754⟩,⟨Z586,Z1778,(R Z2726 u61 61),Z3912⟩,⟨Z872,(R u7 Z1971 7),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3992⟩,⟨(R u70 Z1099 70),Z2271,Z3351,Z4083⟩⟩,⟨⟨(R u71 Z308 71),(R u27 Z1547 27),(R u57 Z2503 57),Z3787⟩,⟨(R u70 Z667 70),Z1827,Z2761,Z3930⟩,⟨(R u27 Z916 27),(R u56 Z2019 56),(R (R Z3184 u58 58) u64 64),(R Z4010 u60 60)⟩,⟨(R u71 Z1153 71),Z2345,Z3417,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4135 u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 (R u27 Z1325 27) 28),Z2387,Z3620⟩,⟨(R u65 Z396 65),(R u65 Z1673 65),Z2627,Z3854⟩,⟨(R u71 Z726 71),Z1883,Z2806,Z3958⟩,⟨Z1022,(R u121 (R u105 Z2109 105) 121),Z3257,(R Z4036 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4155 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1476 u89 89) u125 125),Z2422,Z3707⟩,⟨Z522,Z1742,Z2688,Z3885⟩,⟨Z792,(R u70 Z1938 70),Z2846,Z3976⟩,⟨(R u6 Z1067 6),Z2255,Z3320,(R Z4055 u26 26)⟩⟩,⟨⟨(R u70 Z273 70),Z1517,Z2482,Z3759⟩,⟨Z619,Z1789,Z2742,Z3918⟩,⟨Z878,(R u71 Z1988 71),Z3095,Z3996⟩,⟨Z1110,(R u105 Z2307 105),Z3373,Z4088⟩⟩,⟨⟨(R u71 Z312 71),(R u27 Z1553 27),(R (R Z2563 u52 52) u58 58),Z3803⟩,⟨(R u70 Z674 70),Z1834,(R u56 Z2766 56),Z3936⟩,⟨Z931,(R u56 Z2028 56),Z3204,Z4014⟩,⟨Z1163,(R Z2353 u45 45),Z3472,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4140,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R u27 Z1348 27) u59 59),Z2392,Z3651⟩,⟨Z421,Z1693,(R (R Z2642 u113 113) u123 123),Z3873⟩,⟨Z735,Z1895,(R u56 Z2811 56),(R Z3962 u45 45)⟩,⟨Z1037,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3263 u123 123) u125 125),(R Z4040 u20 20)⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,(R (R Z1480 u89 89) u125 125),Z2433,Z3713⟩,⟨Z566,Z1746,(R Z2695 u120 120),Z3902⟩,⟨(R u1 Z811 1),(R u70 Z1947 70),(R Z2853 u120 120),(R Z3980 u12 12)⟩,⟨(R u6 Z1076 6),Z2261,Z3327,(R (R Z4060 u26 26) u60 60)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1531 u96 96),Z2486,Z3763⟩,⟨(R Z628 u69 69),Z1799,(R (R Z2752 u113 113) u125 125),(R Z3922 u45 45)⟩,⟨Z886,(R u71 Z1997 71),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4000⟩,⟨(R u7 Z1129 7),(R u105 Z2315 105),Z3380,(R Z4104 u45 45)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1582 u91 91) u96 96),Z2580,Z3826⟩,⟨Z682,Z1841,Z2784,Z3942⟩,⟨(R Z949 u91 91),Z2048,(R (R Z3209 u122 122) u125 125),(R Z4021 u12 12)⟩,⟨(R (R Z1215 u96 96) u120 120),Z2359,Z3496,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4145,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1449,(R Z2406 u45 45),Z3656⟩,⟨Z459,Z1705,(R (R Z2646 u113 113) u123 123),Z3877⟩,⟨(R Z761 u12 12),(R u6 Z1912 6),(R u56 Z2815 56),Z3966⟩,⟨Z1045,Z2188,Z3302,(R (R Z4045 u20 20) u60 60)⟩⟩,⟨⟨⟨Z189,Z4167,Z189,Z189⟩,Z1490,(R (R Z2456 u44 44) u64 64),Z3721⟩,⟨(R Z577 u92 92),Z1760,Z2707,(R Z3906 u20 20)⟩,⟨(R (R Z840 u89 89) u113 113),Z1952,(R Z2857 u120 120),(R Z3984 u26 26)⟩,⟨(R u70 Z1091 70),Z2267,Z3335,Z4079⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u32 Z1538 32),(R u57 Z2496 57),Z3780⟩,⟨(R u6 Z651 6),(R (R Z1823 u44 44) u52 52),(R u56 Z2756 56),Z3926⟩,⟨Z897,(R u71 Z2004 71),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4004⟩,⟨(R u71 Z1146 71),Z2340,Z3386,Z4108⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1595 32),(R (R Z2591 u113 113) u122 122),Z3830⟩,⟨(R u7 Z701 7),Z1847,Z2788,(R Z3946 u20 20)⟩,⟨(R Z999 u92 92),(R u121 (R u105 Z2093 105) 121),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4025 u12 12)⟩,⟨(R u57 Z1234 57),Z2369,Z3524,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4132 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2379,Z3596⟩,⟨(R u1 Z373 1),(R u1 Z1653 1),(R (R Z2618 u52 52) u59 59),Z3839⟩,⟨(R u71 Z720 71),Z1852,(R Z2802 u120 120),Z3955⟩,⟨Z1004,(R u121 (R u105 Z2104 105) 121),Z3245,(R Z4031 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4151,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1457,Z2416,Z3670⟩,⟨Z474,Z1725,Z2682,Z3882⟩,⟨(R Z789 u96 96),(R u6 Z1923 6),Z2843,(R Z3973 u60 60)⟩,⟨Z1057,Z2201,Z3317,(R Z4052 u26 26)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1513,Z2471,Z3756⟩,⟨(R (R Z602 u5 5) u45 45),Z1780,Z2729,Z3915⟩,⟨Z873,(R u7 Z1976 7),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3993⟩,⟨(R u70 Z1100 70),Z2273,Z3352,Z4084⟩⟩,⟨⟨(R u71 Z309 71),Z1549,(R u57 Z2505 57),Z3789⟩,⟨(R u70 Z668 70),Z1828,Z2762,(R Z3933 u60 60)⟩,⟨(R Z921 u20 20),Z2022,Z3198,Z4011⟩,⟨(R u71 Z1155 71),Z2346,Z3441,(R Z4114 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4137 u45 45) u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u28 (R u27 Z1330 27) 28),Z2388,Z3632⟩,⟨(R u65 Z399 65),(R u65 Z1679 65),Z2630,Z3861⟩,⟨(R u71 Z729 71),Z1884,(R u56 Z2807 56),Z3959⟩,⟨(R Z1025 u5 5),Z2117,(R (R Z3258 u123 123) u125 125),(R Z4037 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4156,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1477 u89 89) u125 125),Z2424,Z3708⟩,⟨(R Z524 u91 91),Z1743,Z2689,Z3896⟩,⟨(R u1 Z795 1),(R u70 Z1940 70),Z2847,Z3977⟩,⟨(R u6 Z1071 6),Z2256,Z3321,(R Z4056 u26 26)⟩⟩,⟨⟨(R u70 Z277 70),Z1525,Z2483,Z3760⟩,⟨Z622,Z1794,(R (R Z2747 u113 113) u125 125),Z3919⟩,⟨Z880,(R u71 Z1991 71),(R (R Z3099 u122 122) u123 123),(R Z3997 u45 45)⟩,⟨(R u7 Z1113 7),(R u105 Z2309 105),Z3375,Z4089⟩⟩,⟨⟨(R u71 Z313 71),Z1575,(R (R Z2565 u52 52) u58 58),Z3805⟩,⟨(R u70 Z676 70),Z1836,(R u56 Z2767 56),Z3937⟩,⟨Z937,Z2033,(R (R Z3205 u122 122) u125 125),(R (R Z4015 u12 12) u20 20)⟩,⟨(R u56 (R u32 Z1172 32) 56),Z2356,Z3488,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4141,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1428,Z2399,Z3652⟩,⟨Z428,Z1695,(R Z2643 u113 113),Z3874⟩,⟨Z739,(R Z1900 u69 69),(R u56 Z2812 56),Z3963⟩,⟨Z1039,(R (R Z2143 u44 44) u58 58),Z3291,(R Z4041 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4161,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1481,Z2435,Z3716⟩,⟨Z568,Z1748,(R Z2696 u120 120),(R Z3903 u12 12)⟩,⟨(R u65 Z821 65),(R u70 Z1949 70),(R Z2854 u120 120),(R Z3981 u20 20)⟩,⟨(R u6 Z1077 6),Z2263,Z3328,(R Z4061 u26 26)⟩⟩,⟨⟨(R u7 Z285 7),(R Z1533 u96 96),Z2487,Z3775⟩,⟨Z633,Z1800,Z2753,Z3923⟩,⟨Z889,(R u71 Z2000 71),(R (R Z3103 u92 92) u123 123),Z4001⟩,⟨(R u71 Z1139 71),(R u105 Z2320 105),Z3382,Z4105⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1583 u91 91) u96 96),Z2583,Z3827⟩,⟨Z686,Z1842,Z2785,(R Z3943 u12 12)⟩,⟨(R Z950 u91 91),(R Z2060 u120 120),Z3211,(R Z4022 u12 12)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2361,Z3501,(R Z4123 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4146,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1450 u61 61),Z2409,Z3658⟩,⟨Z463,Z1707,Z2675,Z3878⟩,⟨Z769,(R u6 Z1914 6),Z2817,Z3967⟩,⟨Z1048,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3312 u96 96) u120 120),(R Z4046 u20 20)⟩⟩,⟨⟨Z190,Z1491,(R (R Z2458 u44 44) u64 64),Z3722⟩,⟨(R Z578 u92 92),Z1763,(R Z2721 u61 61),(R Z3907 u26 26)⟩,⟨Z845,Z1958,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3987⟩,⟨(R u70 Z1093 70),Z2268,Z3337,Z4080⟩⟩,⟨⟨(R u71 Z301 71),(R u32 (R u27 Z1541 27) 32),(R u57 Z2497 57),Z3782⟩,⟨(R u6 Z653 6),(R (R Z1824 u44 44) u52 52),(R u56 Z2757 56),Z3927⟩,⟨Z898,Z2005,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4005⟩,⟨(R u71 Z1148 71),Z2341,Z3390,(R Z4110 u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 (R u28 Z1604 28) 32),(R (R Z2592 u113 113) u122 122),Z3831⟩,⟨(R u7 Z704 7),Z1848,Z2796,(R Z3947 u26 26)⟩,⟨Z1000,(R u121 (R u105 Z2096 105) 121),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4026 u12 12)⟩,⟨(R u57 Z1235 57),Z2371,Z3572,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4133 u45 45),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1320 u89 89) u122 122),Z2381,Z3613⟩,⟨(R u1 Z379 1),(R u1 Z1656 1),(R (R Z2619 u52 52) u59 59),Z3840⟩,⟨(R u71 Z721 71),(R (R Z1874 u5 5) u45 45),(R Z2803 u120 120),Z3956⟩,⟨Z1013,(R u121 (R u105 Z2106 105) 121),Z3246,(R (R Z4032 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4152,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1462,Z2419,Z3689⟩,⟨(R u27 Z490 27),Z1731,Z2683,Z3883⟩,⟨(R Z790 u96 96),(R u6 Z1924 6),Z2844,(R Z3974 u60 60)⟩,⟨(R u6 Z1060 6),(R Z2221 u123 123),Z3318,(R Z4053 u26 26)⟩⟩,⟨⟨(R u70 Z271 70),Z1514,Z2473,Z3757⟩,⟨Z610,Z1784,Z2730,Z3916⟩,⟨Z875,(R u7 Z1977 7),(R u57 Z2927 57),Z3994⟩,⟨(R u70 Z1102 70),(R u105 Z2303 105),Z3353,Z4085⟩⟩,⟨⟨(R u71 Z310 71),Z1550,Z2541,Z3791⟩,⟨(R u70 Z670 70),Z1829,(R u56 Z2764 56),(R Z3934 u60 60)⟩,⟨Z925,(R u56 Z2023 56),Z3199,Z4012⟩,⟨(R u71 Z1156 71),Z2348,Z3445,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4138 u45 45),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z1333 27),Z2389,Z3641⟩,⟨(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z1681 65) 105),Z2639,Z3866⟩,⟨(R u71 Z730 71),Z1886,(R u56 Z2808 56),Z3960⟩,⟨(R Z1027 u5 5),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3259 u123 123) u125 125),(R Z4038 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4157,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1478 u125 125),Z2430,Z3710⟩,⟨(R Z526 u91 91),Z1744,Z2693,Z3900⟩,⟨(R u1 Z798 1),(R u70 Z1941 70),Z2849,Z3978⟩,⟨(R u6 Z1073 6),Z2257,Z3323,(R Z4057 u26 26)⟩⟩,⟨⟨(R u70 Z278 70),Z1526,Z2484,Z3761⟩,⟨Z625,Z1796,(R (R Z2748 u113 113) u125 125),Z3920⟩,⟨Z882,(R u71 Z1993 71),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3998 u45 45)⟩,⟨(R u7 Z1118 7),Z2311,Z3376,Z4102⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1576,(R (R Z2567 u52 52) u58 58),Z3806⟩,⟨(R u70 Z677 70),Z1837,(R u56 Z2768 56),Z3938⟩,⟨(R Z945 u91 91),Z2038,(R (R Z3206 u122 122) u125 125),(R (R Z4016 u12 12) u26 26)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z2357,Z3491,(R Z4120 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4142,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1430,Z2401,Z3653⟩,⟨(R (R Z442 u12 12) u26 26),Z1701,(R (R Z2644 u113 113) u123 123),Z3875⟩,⟨(R u32 Z749 32),(R Z1901 u69 69),(R u56 Z2813 56),Z3964⟩,⟨Z1041,Z2154,Z3293,(R Z4042 u20 20)⟩⟩,⟨⟨⟨Z187,(R Z4165 u60 60),Z187,Z187⟩,(R u32 Z1483 32),Z2437,Z3718⟩,⟨(R Z574 u92 92),Z1751,(R Z2698 u120 120),(R Z3904 u12 12)⟩,⟨(R u65 Z824 65),(R u70 Z1950 70),(R Z2855 u120 120),(R Z3982 u20 20)⟩,⟨(R u70 Z1086 70),Z2265,Z3331,(R Z4062 u26 26)⟩⟩,⟨⟨(R u7 Z286 7),Z1534,(R u57 Z2490 57),Z3776⟩,⟨(R u6 Z635 6),(R (R Z1820 u44 44) u52 52),(R u56 Z2754 56),Z3924⟩,⟨Z892,(R u71 Z2002 71),(R (R Z3104 u92 92) u122 122),Z4002⟩,⟨(R u71 Z1142 71),(R Z2326 u125 125),Z3384,Z4106⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1585 u91 91) u96 96),(R (R Z2588 u113 113) u122 122),Z3828⟩,⟨(R u7 Z688 7),Z1844,Z2786,(R Z3944 u12 12)⟩,⟨Z993,(R Z2061 u120 120),Z3231,(R (R Z4023 u12 12) u45 45)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2363,Z3517,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4147,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1451 u61 61),Z2410,Z3661⟩,⟨Z466,Z1710,Z2676,Z3879⟩,⟨Z772,(R u6 Z1915 6),Z2819,Z3968⟩,⟨(R Z1051 u69 69),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3314 u96 96) u120 120),(R Z4047 u20 20)⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1496 32),(R (R Z2460 u44 44) u64 64),Z3746⟩,⟨(R Z579 u92 92),Z1768,(R Z2722 u61 61),(R Z3908 u26 26)⟩,⟨Z852,(R u7 Z1962 7),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3988⟩,⟨(R u70 Z1095 70),Z2269,Z3339,(R Z4081 u45 45)⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1543 32),(R u57 Z2499 57),Z3784⟩,⟨(R u70 Z661 70),(R (R Z1825 u44 44) u52 52),Z2758,Z3928⟩,⟨Z911,Z2011,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4006⟩,⟨(R u71 Z1150 71),Z2342,Z3410,Z4111⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R u32 Z1611 32) u64 64),Z2594,Z3833⟩,⟨(R u7 Z706 7),Z1849,Z2797,(R Z3948 u26 26)⟩,⟨(R Z1001 u92 92),(R u121 (R u105 Z2098 105) 121),(R (R Z3235 u61 61) u64 64),(R Z4027 u12 12)⟩,⟨Z1312,Z2372,Z3575,(R Z4129 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4134 u45 45),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1321 u92 92) u122 122),Z2382,Z3619⟩,⟨(R Z391 u41 41),(R u65 Z1670 65),Z2626,Z3841⟩,⟨(R u71 Z723 71),Z1880,(R Z2805 u120 120),Z3957⟩,⟨Z1019,(R u121 (R u105 Z2107 105) 121),Z3247,(R Z4034 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1468,Z2420,Z3696⟩,⟨(R u27 Z493 27),Z1741,Z2687,Z3884⟩,⟨(R Z791 u96 96),(R u70 Z1935 70),Z2845,Z3975⟩,⟨(R u6 Z1063 6),Z2252,Z3319,(R (R Z4054 u26 26) u45 45)⟩⟩,⟨⟨(R u70 Z272 70),Z1516,Z2474,Z3758⟩,⟨Z616,Z1786,Z2736,Z3917⟩,⟨Z876,(R u7 Z1978 7),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3995⟩,⟨(R u70 Z1103 70),Z2306,Z3372,(R Z4087 u60 60)⟩⟩,⟨⟨(R u71 Z311 71),(R u27 Z1552 27),(R (R Z2562 u52 52) u58 58),Z3801⟩,⟨(R u70 Z673 70),Z1830,(R u56 Z2765 56),Z3935⟩,⟨Z928,(R u56 Z2025 56),Z3200,Z4013⟩,⟨Z1158,(R Z2351 u45 45),Z3446,Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4139 u45 45),Z35,Z35⟩,(R u27 Z1339 27),Z2390,Z3644⟩,⟨(R u65 Z405 65),(R u105 (R u65 Z1684 65) 105),(R (R Z2641 u113 113) u123 123),Z3868⟩,⟨(R u71 Z732 71),Z1892,(R u56 Z2810 56),(R Z3961 u45 45)⟩,⟨Z1035,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3260 u123 123) u125 125),(R (R Z4039 u20 20) u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4159 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1479 u89 89) u125 125),Z2432,Z3712⟩,⟨Z564,Z1745,(R Z2694 u120 120),Z3901⟩,⟨(R u1 Z800 1),(R u70 Z1944 70),Z2850,(R Z3979 u12 12)⟩,⟨(R u6 Z1074 6),Z2259,Z3324,(R Z4058 u26 26)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1528 u96 96),Z2485,Z3762⟩,⟨(R Z627 u69 69),Z1798,(R (R Z2751 u113 113) u125 125),(R Z3921 u45 45)⟩,⟨Z884,(R u71 Z1994 71),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3999⟩,⟨(R u7 Z1127 7),(R u105 Z2313 105),Z3378,Z4103⟩⟩,⟨⟨Z315,(R (R Z1581 u91 91) u96 96),Z2579,Z3823⟩,⟨(R u70 Z679 70),Z1839,Z2771,Z3941⟩,⟨(R Z948 u91 91),Z2039,(R (R Z3207 u122 122) u125 125),(R Z4018 u12 12)⟩,⟨(R (R Z1213 u96 96) u120 120),Z2358,Z3495,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4144 u60 60),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1433,(R Z2404 u45 45),Z3654⟩,⟨Z450,Z1704,(R Z2645 u123 123),Z3876⟩,⟨(R u32 Z755 32),Z1905,(R u56 Z2814 56),Z3965⟩,⟨Z1043,Z2170,Z3296,(R Z4043 u20 20)⟩⟩,⟨⟨⟨Z188,(R Z4166 u60 60),Z188,Z188⟩,(R u32 Z1485 32),Z2439,Z3719⟩,⟨Z575,Z1754,Z2700,(R Z3905 u20 20)⟩,⟨(R u65 Z830 65),(R u70 Z1951 70),(R Z2856 u120 120),(R Z3983 u26 26)⟩,⟨(R u70 Z1089 70),Z2266,Z3333,Z4078⟩⟩,⟨⟨(R u7 Z287 7),(R u32 (R u27 Z1535 27) 32),(R u57 Z2493 57),Z3778⟩,⟨(R u6 Z638 6),(R Z1821 u44 44),(R u56 Z2755 56),Z3925⟩,⟨Z894,(R u71 Z2003 71),Z3158,Z4003⟩,⟨(R u71 Z1144 71),Z2329,Z3385,Z4107⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1589 32),(R (R Z2589 u113 113) u122 122),Z3829⟩,⟨(R u7 Z697 7),Z1846,Z2787,(R Z3945 u20 20)⟩,⟨(R Z998 u92 92),(R Z2062 u120 120),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4024 u12 12)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2365,Z3521,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4148,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1452 u61 61),Z2411,Z3663⟩,⟨Z469,Z1716,Z2677,Z3880⟩,⟨Z778,(R u6 Z1918 6),Z2823,Z3969⟩,⟨(R Z1053 u69 69),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3315 u96 96) u120 120),(R Z4049 u26 26)⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1497 32),(R (R Z2461 u44 44) u64 64),Z3752⟩,⟨Z580,Z1775,(R Z2724 u61 61),Z3911⟩,⟨(R (R Z866 u20 20) u26 26),(R u7 Z1967 7),(R (R u56 Z2883 56) u64 64),Z3991⟩,⟨(R u70 Z1097 70),Z2270,Z3341,Z4082⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1544 32),(R u57 Z2502 57),Z3786⟩,⟨(R u70 Z664 70),Z1826,Z2759,Z3929⟩,⟨(R u27 Z913 27),(R u56 Z2017 56),(R (R Z3183 u58 58) u61 61),(R Z4009 u60 60)⟩,⟨(R u71 Z1152 71),Z2343,Z3413,Z4112⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u1 Z1644 1),(R (R Z2615 u52 52) u59 59),Z3835⟩,⟨(R u71 Z714 71),Z1850,(R Z2800 u120 120),Z3951⟩,⟨(R Z1002 u92 92),(R u121 (R u105 Z2100 105) 121),(R (R Z3236 u59 59) u64 64),(R (R Z4029 u12 12) u60 60)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z2374,Z3589,Z4130⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
