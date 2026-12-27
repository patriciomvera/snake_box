import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1720444884026638398) (lf 548869) (lf 548869)) (node (lf 10920724719606218145828) (lf 10201735192) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691323553) (lf 17248805085)) (node (node (lf 1433735) (lf 3277079) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 125356405981236) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 128108608413863)) (node (node (lf 101715631349911) (lf 3277149) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363446580124630417428) (lf 126459138850916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1695823) (lf 62129722662989)) (node (node (lf 12953329817) (lf 10200743941) (lf 12953329817) (lf 12953329817)) (lf 102816351084699) (lf 122060220809366) (lf 9372022478413690945710))) (node (node (node (lf 73733) (lf 17249067249) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 7181475939)) (node (node (lf 5570207763) (lf 3522857) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 128107132035271) (lf 136904835915977)) (node (node (lf 120409073885339) (lf 3359079) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465954128022) (lf 138554572243056) (lf 104465954128022) (lf 104465954128022)) (lf 16040714443) (lf 139104127639725)) (node (node (lf 15235080355) (lf 1785861) (lf 15235080355) (lf 15235080355)) (lf 106115557187757) (lf 122610379350219) (lf 132507057856721))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 12886147096) (lf 129204361715875) (lf 129204361715875)) (lf 14161633475) (lf 15772442819)) (node (node (lf 46732801122323) (lf 3522869) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 14631370824) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 9150634525732254580904)) (node (node (lf 14832345243) (lf 3482023) (lf 14832345243) (lf 14832345243)) (lf 16711688377) (lf 16174948557) (lf 69826572574827)) (node (node (lf 125905692565667) (lf 1187975) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 68725718556749) (lf 203416228479026))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 7315234853) (lf 11274977320) (lf 7315234853) (lf 7315234853)) (lf 1026932878448541828) (lf 128108474179749)) (node (node (lf 10268893331) (lf 3211591) (lf 10268893331) (lf 10268893331)) (node (lf 12148170915) (lf 17046683732) (lf 12148170915) (lf 12148170915)) (lf 6241787981) (lf 129207851638955)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (lf 34638710399027) (lf 51132995624981) (lf 132507192058063)) (node (node (lf 96218610196643) (lf 1785991) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 14967070927) (lf 208915598770268)))) (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 10920724719606218129416) (lf 12080783412) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557171361) (lf 17248805025)) (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 136351522422836) (lf 7449468971) (lf 7449468971)) (lf 8486430125394151096454) (lf 1071984270166999238)) (node (node (lf 828746454143238280) (lf 3277151) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447589) (lf 138553766936676) (lf 103916265447589) (lf 103916265447589)) (lf 7449747535) (lf 68726792429645)) (node (node (lf 2885984291) (lf 12080021509) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 5839167561) (lf 1657386792662171696))) (node (node (node (lf 1122437) (lf 17249050873) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 15704342545) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 6913024067)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 1572948) (lf 62125695688745) (lf 62125695688745)) (lf 128106595131529) (lf 132506789388489)) (node (node (lf 120409073868947) (lf 3359083) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 121510733373595) (lf 141303419314385))) (node (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981860438178) (lf 14630977560) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042021443) (lf 59930162520101)) (node (node (lf 83418980732527781374738436) (lf 3391803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497320592) (lf 131954818023496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509461699) (lf 61030211084331)) (node (node (lf 12684861589) (lf 3424627) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 5839167571) (lf 69826572574799)) (node (node (lf 125906229469349) (lf 11275395112) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808193998979228) (lf 16980353243) (lf 15168323762))) (node (node (node (lf 385041) (lf 3293453) (lf 385041) (lf 385041)) (node (lf 12684992683) (lf 126455112319016) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 1044961022799544484)) (node (node (lf 14429659287) (lf 3244363) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 128657222615126) (lf 1466515) (lf 1466515)) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 5704818709) (lf 140203773485287)) (node (node (lf 127005338443943) (lf 15436144742) (lf 127005338443943) (lf 127005338443943)) (lf 17114325179) (lf 17114587351) (lf 141304224653501)))) (node (node (node (node (lf 1597573) (lf 140754602934462) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 13422362641) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728417) (lf 140752388325584)) (node (node (lf 401425) (lf 3309861) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 109963645616186) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 1071983720075411622)) (node (node (lf 32437539397651) (lf 3162467) (lf 32437539397651) (lf 32437539397651)) (node (lf 846776247694688404) (lf 136354877866086) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731143) (lf 132507057873125)) (node (node (lf 6644097059) (lf 1572869) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 5839069209) (lf 1657386792527724592))) (node (node (node (lf 73735) (lf 17249050817) (lf 73735) (lf 73735)) (node (lf 10994520702001000833058) (lf 16644186232) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 106993846205060452603936802)) (node (node (lf 10403111059) (lf 3244337) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 15436611686) (lf 97318524526761) (lf 97318524526761)) (lf 1044945627757707400) (lf 128108474212521)) (node (node (lf 1946378261) (lf 3178861) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 12396576851988690042896) (lf 9298240007368016167116)) (node (node (lf 55528357437477) (lf 16107044869) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138605) (lf 120410684874907) (lf 9445818464107210014896))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 1603340847750594596)) (node (node (lf 99516339658901) (lf 3162431) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 14362001492) (lf 3959857203) (lf 3959857203)) (lf 1053955576194228418) (lf 13355938164705535475754)) (node (node (lf 1302559) (lf 3375481) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 14430134467) (lf 61030076833839)) (node (node (lf 8412526037914533249156) (lf 1572999) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1432179320012783646) (lf 16980353229) (lf 17181909224))) (node (node (node (lf 385055) (lf 3244303) (lf 385055) (lf 385055)) (node (lf 15906250925) (lf 138549740404776) (lf 15906250925) (lf 15906250925)) (lf 98531217785703672605851654) (lf 1612349146651181126)) (node (node (lf 14429708439) (lf 3211601) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286643) (lf 139652339056726) (lf 33538930286643) (lf 33538930286643)) (lf 15906480331) (lf 68727060930667)) (node (node (lf 106113677910173) (lf 3383707) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559979) (lf 6376054867) (lf 140203773485231)) (node (node (lf 15503515811) (lf 16107233392) (lf 15503515811) (lf 15503515811)) (lf 17114325151) (lf 122610245099727) (lf 1153060608667254972)))) (node (node (node (node (lf 1335443) (lf 141304359002305) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 14362001425) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 140752388227232)) (node (node (lf 1450129) (lf 3309863) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (lf 5436416069) (lf 128108608659625)) (node (node (lf 102815008792731) (lf 3424613) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308711) (lf 136355146301546) (lf 12819308711) (lf 12819308711)) (lf 14966989007) (lf 139104127639781)) (node (node (lf 12013838499) (lf 688133) (lf 12013838499) (lf 12013838499)) (lf 68723570810925) (lf 8120868889) (lf 141303419363561))) (node (node (node (lf 1237127) (lf 17248952513) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 17046839422) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 15369789603)) (node (node (lf 7748434236364146507923) (lf 3375413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849705) (lf 16913006716) (lf 132503030849705) (lf 132503030849705)) (lf 1486230763086635074) (lf 136904835670185)) (node (node (lf 85837127663781805736280084) (lf 3375473) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622745) (lf 132505178595529) (lf 9298226494919463764140)) (node (node (lf 95119098552483) (lf 16912449541) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 999920078253801626) (lf 9445818463007429755056))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234859) (lf 98967321215016) (lf 7315234859) (lf 7315234859)) (lf 125907840344261) (lf 128108474425541)) (node (node (lf 810733705035423876) (lf 3350935) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3959840787) (lf 15704342612) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 130307900334283)) (node (node (lf 6375858207) (lf 3473785) (lf 6375858207) (lf 6375858207)) (lf 136902151184537) (lf 6241820755) (lf 140203907735787)) (node (node (lf 56627600613411) (lf 1106004) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 69825364418639) (lf 140754200363192))) (node (node (node (lf 1302673) (lf 3490067) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 109963242962996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393167559) (lf 128108608643271)) (node (node (lf 84626873552489231146975240) (lf 3473749) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 29140480991253) (lf 16107913328) (lf 29140480991253) (lf 29140480991253)) (lf 14832738501) (lf 59930565189677)) (node (node (lf 12953329823) (lf 3506559) (lf 12953329823) (lf 12953329823)) (lf 103916399583387) (lf 12617996332616565440534) (lf 9372026984762366017710)) (node (node (lf 26940786663461) (lf 16912539772) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 140202699612319) (lf 69826438225983))))) (node (node (node (node (node (lf 286727) (lf 1720444884026638398) (lf 286727) (lf 286727)) (node (lf 10920688686960707141640) (lf 11274616849) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197744817) (lf 14967087265)) (node (node (lf 1695879) (lf 3490073) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 131407143526599)) (node (node (lf 6789122479188201341064) (lf 3342685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 128658162139236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436465227) (lf 62129722662957)) (node (node (lf 7084274890716363292816) (lf 10201636888) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844221098) (lf 118211594469526) (lf 1974385))) (node (node (node (lf 172037) (lf 141304358904001) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 15302008932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 6778806339)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 3408231) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167016493206) (lf 139654083887216) (lf 101167016493206) (lf 101167016493206)) (lf 14966972615) (lf 139104396091621)) (node (node (lf 15235113123) (lf 1785989) (lf 15235113123) (lf 15235113123)) (lf 106115557187741) (lf 122610379350171) (lf 141303419347153))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 109961363914776) (lf 129205167055019) (lf 129205167055019)) (lf 15235375299) (lf 15772442787)) (node (node (lf 29139004497941) (lf 3227961) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607913) (lf 125357748158536) (lf 132504104607913) (lf 132504104607913)) (lf 129206375243971) (lf 9150666052579047833768)) (node (node (lf 10805813397) (lf 3539313) (lf 10805813397) (lf 10805813397)) (lf 12416524441) (lf 16174948553) (lf 69826572574823)) (node (node (lf 125906229436579) (lf 10200743943) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 68725718556701) (lf 1859795))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 1026932878649892996) (lf 130307497435301)) (node (node (lf 118207768879251) (lf 3227975) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 14631485526) (lf 12148170899) (lf 12148170899)) (lf 7315529805) (lf 1071986469458690250)) (node (node (lf 10671579287) (lf 3375485) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 46734814781461) (lf 132507192058031)) (node (node (lf 11342766243) (lf 15301640199) (lf 11342766243) (lf 11342766243)) (lf 140200686117023) (lf 17114587355) (lf 208915598770236)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773386943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 12482723857) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728441) (lf 17248788689)) (node (node (lf 927837191354318982) (lf 3277083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 138550545711156) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 1071984270166999206)) (node (node (lf 828750302635278472) (lf 3318163) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846777897163571364) (lf 139653278580836) (lf 846777897163571364) (lf 846777897163571364)) (lf 5302214727) (lf 68726792429613)) (node (node (lf 6644080675) (lf 12080685108) (lf 6644080675) (lf 6644080675)) (lf 855786745484361882) (lf 8120885333) (lf 13577312605488510795824))) (node (node (node (lf 1220741) (lf 141304224751809) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 16107044881) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 6913024035)) (node (node (lf 10403094675) (lf 3326251) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 14362869846) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476249747652) (lf 132506789388457)) (node (node (lf 837756402579759250) (lf 3391851) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 1712209) (lf 139104396091565)) (node (node (lf 55528088969251) (lf 15436128358) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021045) (lf 122610245066955) (lf 141303419314353))) (node (node (node (lf 7379454313395251101828) (lf 3293443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944579064430763) (lf 125354526933016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505183301) (lf 55531981545509)) (node (node (lf 86321931657363) (lf 3440955) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827497287824) (lf 136352864600136) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 14832345237) (lf 3473779) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 5704933443) (lf 69826572574767)) (node (node (lf 125906229502117) (lf 12080701492) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 14832853149) (lf 2039929))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 15906218155) (lf 128654135607336) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 1062975421309026468)) (node (node (lf 10671546515) (lf 3293515) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 14966579351) (lf 3473789) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 51132995510293) (lf 131407411994831)) (node (node (lf 15503532199) (lf 15704342535) (lf 15503532199) (lf 15503532199)) (lf 140200551866543) (lf 14967038111) (lf 140754468831452)))) (node (node (node (node (lf 1204359) (lf 1153061708313116862) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 13422960712) (lf 101716705222821) (lf 101716705222821)) (lf 106115288670369) (lf 122060556337312)) (node (node (lf 663569) (lf 3162407) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 12482936890) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 32437673615379) (lf 3195235) (lf 32437673615379) (lf 32437673615379)) (node (lf 846777897163456660) (lf 138553901154406) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 139104396091627)) (node (node (lf 6644129827) (lf 1572997) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 8120885273) (lf 141303419363565))) (node (node (node (lf 319495) (lf 17249018097) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 16912449553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 15504023779)) (node (node (lf 14161207443) (lf 3309873) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 15705047146) (lf 106114751783085) (lf 106114751783085)) (lf 1044949476249747592) (lf 136905372803273)) (node (node (lf 6241361947) (lf 3309933) (lf 6241361947) (lf 6241361947)) (lf 1405189058262794264) (lf 114912858317001) (lf 9298240007368016167084)) (node (node (lf 55528894308389) (lf 16107217008) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 999920078253867210) (lf 8892402629997261095088))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (node (lf 3288703019) (lf 136349643374616) (lf 3288703019) (lf 3288703019)) (lf 112713432342723) (lf 1603336999258325028)) (node (node (lf 702645114753925252) (lf 3211583) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3557187619) (lf 1785940) (lf 3557187619) (lf 3557187619)) (lf 1053962173398221003) (lf 13355938164705535279146)) (node (node (lf 2080595991) (lf 3408249) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 14430134419) (lf 69826438291535)) (node (node (lf 8412526040113556504708) (lf 13422362631) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953575611) (lf 16980353181) (lf 140754200363192))) (node (node (node (lf 647199) (lf 3260687) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 113812943986883) (lf 1612349146651181094)) (node (node (lf 7895918115861830975622) (lf 3342673) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579237) (lf 15302606948) (lf 31339638579237) (lf 31339638579237)) (lf 14027432133) (lf 62129722712141)) (node (node (lf 10805829789) (lf 3408255) (lf 10805829789) (lf 10805829789)) (lf 105016045559963) (lf 6376054855) (lf 140203773452495)) (node (node (lf 15503581351) (lf 16643981319) (lf 15503581351) (lf 15503581351)) (lf 9371810785588751483038) (lf 140202699612375) (lf 139104060407996)))) (node (node (node (node (lf 1597587) (lf 141304358969585) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 14362484822) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545776) (lf 140752254009504)) (node (node (lf 1712273) (lf 3408169) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (lf 44535120437257) (lf 136905372803303)) (node (node (lf 120407194837147) (lf 3457381) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819259543) (lf 138554169589866) (lf 12819259543) (lf 12819259543)) (lf 16040730831) (lf 130307900350669)) (node (node (lf 15235063971) (lf 1089620) (lf 15235063971) (lf 15235063971)) (lf 68723570810909) (lf 8120770585) (lf 132507192074449))) (node (node (node (lf 1368199) (lf 9482770506747171700928) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 92369177608216) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 15772475619)) (node (node (lf 1220629) (lf 3391797) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 17047224446) (lf 132504104607919) (lf 132504104607919)) (lf 113813212455107) (lf 9150666052579048063176)) (node (node (lf 10805813403) (lf 3408241) (lf 10805813403) (lf 10805813403)) (lf 16711622837) (lf 16174948559) (lf 9298240007367613317292)) (node (node (lf 99517145063587) (lf 16912523388) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 990912328639266970) (lf 811091))) (node (node (node (lf 1286289) (lf 3178761) (lf 1286289) (lf 1286289)) (node (lf 4094042157) (lf 102265856147496) (lf 4094042157) (lf 4094042157)) (lf 918844288368394372) (lf 128108474425509)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 11289668610479358230546) (lf 16107044948) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 6241755211) (lf 130307900137643)) (node (node (lf 10805829787) (lf 3506553) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 5704933445) (lf 132507192090831)) (node (node (lf 56628003282983) (lf 14362001415) (lf 56628003282983) (lf 56628003282983)) (lf 12953575599) (lf 69825364418591) (lf 140754200363192))) (node (node (node (lf 1433745) (lf 3178773) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 12080283700) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 128108608643239)) (node (node (lf 88520954929301) (lf 3490133) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286629) (lf 16644784248) (lf 33538930286629) (lf 33538930286629)) (lf 15906480325) (lf 68726792478797)) (node (node (lf 106113677893785) (lf 3539327) (lf 106113677893785) (lf 106113677893785)) (lf 105015911276715) (lf 122609976631447) (lf 8855513644349823500462)) (node (node (lf 31338833174565) (lf 17046683655) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744829) (lf 140202699579599) (lf 210015244632158))))) (node (node (node (node (node (lf 286739) (lf 141304358887647) (lf 286739) (lf 286739)) (node (lf 10920724715757726105608) (lf 11275477032) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197744801) (lf 17248805073)) (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 128654940913716) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 127008828350631)) (node (node (lf 720660063086346376) (lf 3162463) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464596172608667668) (lf 131956697071716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465223) (lf 68727060930637)) (node (node (lf 1335331) (lf 11274616837) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 122060220711062) (lf 62129856946225))) (node (node (node (lf 303109) (lf 17249067201) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 15435874321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 6778806307)) (node (node (lf 5570256915) (lf 3195179) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147913) (lf 128108608430249)) (node (node (lf 120407194820755) (lf 3424615) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954029718) (lf 138555109113976) (lf 104465954029718) (lf 104465954029718)) (lf 16040714439) (lf 132507057823949)) (node (node (lf 8338730055520019054755) (lf 15301640197) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472891) (lf 121510733439179) (lf 141303419347121))) (node (node (node (lf 110512261243017) (lf 3227907) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022243) (lf 10201235480) (lf 129205167022243) (lf 129205167022243)) (lf 8338874188302428700867) (lf 8634112179769926238370)) (node (node (lf 46732801155093) (lf 3277113) (lf 46732801155093) (lf 46732801155093)) (node (lf 7084346957107568115856) (lf 126457259802696) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314784459) (lf 9150666052578913616040)) (node (node (lf 12684894365) (lf 3359091) (lf 12684894365) (lf 12684894365)) (lf 16711622825) (lf 8855378520966094717072) (lf 62129856897103)) (node (node (lf 99517413531813) (lf 10201653272) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401632412) (lf 1567303803253391388) (lf 1859763))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 14631108648) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 1062977070778040516)) (node (node (lf 10671562903) (lf 3162443) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 125358687682646) (lf 1532083) (lf 1532083)) (lf 6241755205) (lf 1071986469458690218)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (lf 33539064487979) (lf 6241820741) (lf 140203907735759)) (node (node (lf 127004935774371) (lf 15301927012) (lf 127004935774371) (lf 127004935774371)) (lf 12819325103) (lf 14967070879) (lf 208915598639164)))) (node (node (node (node (lf 1204357) (lf 140754603065566) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 1572881) (lf 128104984289447) (lf 128104984289447)) (lf 106115557105825) (lf 14832771233)) (node (node (lf 139273) (lf 3440925) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 139650057355316) (lf 7449468967) (lf 7449468967)) (lf 8486466157489772093574) (lf 1044962122311188646)) (node (node (lf 828750302635262088) (lf 3342687) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846777897163571348) (lf 128658296356966) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989323) (lf 110016382146554406048989228)) (node (node (lf 2886000675) (lf 12482723845) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 5839167513) (lf 13577312605488510795824))) (node (node (node (lf 1351813) (lf 17249050865) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 16107315312) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 7181459523)) (node (node (lf 12013707411) (lf 3178801) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 1786048) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 936859236700815496) (lf 136904835899593)) (node (node (lf 981871590655615122) (lf 3441003) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 62127843434569) (lf 139104127590605)) (node (node (lf 55528894275619) (lf 15704342533) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 122610245066907) (lf 132506789224625))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (node (lf 1053944578930204834) (lf 126454038577176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042054213) (lf 59930162274341)) (node (node (lf 99516071190675) (lf 3522875) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827363070096) (lf 138551887888456) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129207314768067) (lf 61030076801067)) (node (node (lf 14832607389) (lf 3539315) (lf 14832607389) (lf 14832607389)) (lf 136902151184565) (lf 5704933395) (lf 69826438324327)) (node (node (lf 6641602578041397330052) (lf 12483354682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705583) (lf 139103053766861) (lf 25233924152))) (node (node (node (lf 253959) (lf 3162383) (lf 253959) (lf 253959)) (node (lf 11879686309) (lf 131952670539816) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 1062977070777794724)) (node (node (lf 118208171532435) (lf 3342667) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 136353804124246) (lf 12550824083) (lf 12550824083)) (lf 13758980293) (lf 1941613)) (node (node (lf 14966841503) (lf 3539325) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 12544200348022960848916) (lf 131407411994799)) (node (node (lf 11745419427) (lf 15704580202) (lf 11745419427) (lf 11745419427)) (lf 140200551866527) (lf 17114587343) (lf 140754468831420)))) (node (node (node (node (lf 1335431) (lf 140203706269886) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 688145) (lf 128104984289445) (lf 128104984289445)) (lf 141300197695649) (lf 140752388325536)) (node (node (lf 1187977) (lf 3211559) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (lf 4899528773) (lf 136904835916005)) (node (node (lf 1270031589472165906) (lf 3375461) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12416606375) (lf 139653412798566) (lf 12416606375) (lf 12416606375)) (lf 14027448523) (lf 132507057873101)) (node (node (lf 11208532131) (lf 13422362629) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 8120868937) (lf 132507192107217))) (node (node (node (lf 581639) (lf 141303956250817) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 16912621692) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 15772459235)) (node (node (lf 12013756563) (lf 3326257) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 16107700336) (lf 132503030849709) (lf 132503030849709)) (lf 1044949476249731208) (lf 136905372803241)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (lf 12953526453) (lf 14027448525) (lf 8855504637150434525356)) (node (node (lf 55528894341157) (lf 16643981317) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 8191345281055680184474) (lf 9445818464107209818288))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (node (lf 3020251173) (lf 138548666662936) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 1603340847750348836)) (node (node (lf 810731505810817156) (lf 3277119) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187603) (lf 15301640276) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 13355938164155175485482)) (node (node (lf 4228112411) (lf 3424633) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 14698569923) (lf 69826438291503)) (node (node (lf 8412526040113757855876) (lf 13422878792) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405487) (lf 1135028616763637916) (lf 17181909176))) (node (node (node (lf 647215) (lf 3293455) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 102266661453876) (lf 15906218149) (lf 15906218149)) (lf 118210990497987) (lf 1612345298024710182)) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (node (lf 33538661834789) (lf 15436824678) (lf 33538661834789) (lf 33538661834789)) (lf 14832771277) (lf 68726792478821)) (node (node (lf 106113677910169) (lf 3441023) (lf 106113677910169) (lf 106113677910169)) (lf 103916399648939) (lf 5839052823) (lf 140203773452463)) (node (node (lf 8486285992611741450374) (lf 16644104312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421881) (lf 122610245099679) (lf 1153060608667254972)))) (node (node (node (node (lf 1597603) (lf 17249067257) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 1785873) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 1859683)) (node (node (lf 1204243) (lf 3424553) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 132506789404873)) (node (node (lf 102814874558611) (lf 3506533) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819161239) (lf 139653681234026) (lf 12819161239) (lf 12819161239)) (lf 13893198023) (lf 130307900350637)) (node (node (lf 11476983971) (lf 14362001413) (lf 11476983971) (lf 11476983971)) (lf 11658617006051033448476) (lf 1549304248150851608) (lf 132507192074417))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 98966247473176) (lf 129205167038635) (lf 129205167038635)) (lf 14161600707) (lf 15504007363)) (node (node (lf 29138736029715) (lf 3424565) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766697) (lf 13422461000) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 9150666052579048063144)) (node (node (lf 10537361557) (lf 3441009) (lf 10537361557) (lf 10537361557)) (lf 12953526441) (lf 14027432137) (lf 1957999)) (node (node (lf 125905424130211) (lf 17046683653) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 999919527894007962) (lf 811059))) (node (node (node (lf 1679505) (lf 3211529) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 12886278184) (lf 7315267629) (lf 7315267629)) (lf 8412634141899923931268) (lf 130307766132933)) (node (node (lf 10256524826167014998022) (lf 3195205) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482931) (lf 16643981396) (lf 1482931) (lf 1482931)) (lf 7315497035) (lf 131407411962059)) (node (node (lf 10805829783) (lf 3539321) (lf 10805829783) (lf 10805829783)) (lf 9150449853405299277976) (lf 5704933397) (lf 132507192090799)) (node (node (lf 10846892702916925472774) (lf 14362402902) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12953575583) (lf 1576312102153994270) (lf 2072701))) (node (node (node (lf 1695889) (lf 3227925) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 117659824472116) (lf 3288719403) (lf 3288719403)) (lf 127008023060679) (lf 131407277777095)) (node (node (lf 101715094462613) (lf 3424599) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782372) (lf 16913219708) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906611405) (lf 68726792478765)) (node (node (lf 10805813401) (lf 57349) (lf 10805813401) (lf 10805813401)) (lf 105015911276699) (lf 122609976533143) (lf 9372026984762365821102)) (node (node (lf 31339370061863) (lf 17046757502) (lf 31339370061863) (lf 31339370061863)) (lf 106115691389089) (lf 140202699579551) (lf 210015244632126))))) (node (node (node (node (node (lf 548883) (lf 141304358887615) (lf 548883) (lf 548883)) (node (lf 10920724719606218145800) (lf 12080021521) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115557171377) (lf 14966988961)) (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 131953475846196) (lf 4228243499) (lf 4228243499)) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 828750302635278484) (lf 3211615) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103915996995733) (lf 136354743648356) (lf 103915996995733) (lf 103915996995733)) (lf 6376005711) (lf 68727060930605)) (node (node (lf 2617548835) (lf 11275378728) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 999917328870719638) (lf 1657386792662171728))) (node (node (node (lf 565253) (lf 141304224751857) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 7181492323)) (node (node (lf 82814444134824463330082835) (lf 3244331) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 13423345736) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 136905372803301)) (node (node (lf 120409073901723) (lf 3457383) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465551376534) (lf 139654620758136) (lf 104465551376534) (lf 104465551376534)) (lf 16040845519) (lf 132507057823917)) (node (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 121510733439131) (lf 132507057660081))) (node (node (node (lf 6198790635083801870468) (lf 3260675) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837765199746654370) (lf 117657945423896) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 1876069)) (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 128656283091016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 1925227)) (node (node (lf 14832378013) (lf 3391859) (lf 14832378013) (lf 14832378013)) (lf 16711622809) (lf 1728595) (lf 62129856897071)) (node (node (lf 125905692598437) (lf 11274616839) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 14832853197) (lf 1728691))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 1062977070778040484)) (node (node (lf 118208171548823) (lf 3195211) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466531) (lf 126458199326806) (lf 1466531) (lf 1466531)) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (lf 34638576115755) (lf 6241820693) (lf 140203907735727)) (node (node (lf 11745435815) (lf 15435874311) (lf 11745435815) (lf 11745435815)) (lf 12819325087) (lf 14967038159) (lf 1711436585126035516)))) (node (node (node (node (lf 1335429) (lf 140754603065534) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 1573009) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728433) (lf 17248788641)) (node (node (lf 270353) (lf 3227941) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 12886425658) (lf 7449600047) (lf 7449600047)) (lf 8486466157489704943750) (lf 1071984270166769830)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 131956831289446) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989319) (lf 110016824881924623630434348)) (node (node (lf 3422871587) (lf 12483338298) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 8120885321) (lf 1657386792661942320))) (node (node (node (lf 1613957) (lf 141304224686273) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 16643981329) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 7181459491)) (node (node (lf 14161191059) (lf 3211569) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 15302393956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8560226109437932765320) (lf 136904835899561)) (node (node (lf 1286173) (lf 3457387) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 62127843418185) (lf 139104127590573)) (node (node (lf 29140078370853) (lf 15704563818) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 122610245001371) (lf 9445818464107210014928))) (node (node (node (lf 368657) (lf 3416479) (lf 368657) (lf 368657)) (node (lf 1053944579064422562) (lf 128653061865496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042086981) (lf 1603340847750594628)) (node (node (lf 99516339626131) (lf 3277117) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 13355938164705535475786)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 14698602707) (lf 61030076833871)) (node (node (lf 8412490009117514285188) (lf 1572871) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 139103053766813) (lf 141303956185273))) (node (node (node (lf 647175) (lf 3211535) (lf 647175) (lf 647175)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 1892455)) (node (node (lf 14429642899) (lf 3178833) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 14832738507) (lf 62129722712165)) (node (node (lf 8191210140627843104918) (lf 3359103) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 1761367) (lf 140203773485263)) (node (node (lf 127005338427555) (lf 16107044871) (lf 127005338427555) (lf 127005338427555)) (lf 17114325167) (lf 17114587295) (lf 140754468700348)))) (node (node (node (node (lf 1597575) (lf 17249067261) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 1187924) (lf 101716168319113) (lf 101716168319113)) (lf 141300197630113) (lf 1153043565163184288)) (node (node (lf 1319057) (lf 3227943) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 14631256122) (lf 16040468655) (lf 16040468655)) (lf 5436416071) (lf 128108608659657)) (node (node (lf 87421711769747) (lf 3391845) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416606359) (lf 131957099724906) (lf 12416606359) (lf 12416606359)) (lf 14027448519) (lf 132507057873069)) (node (node (lf 11476967587) (lf 13422862408) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 5704851481) (lf 132507192107185))) (node (node (node (lf 1122439) (lf 17249018049) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 17046683665) (lf 129204361732267) (lf 129204361732267)) (lf 14161584323) (lf 15369789635)) (node (node (lf 14161240211) (lf 3195187) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 16644571256) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 132506789159081)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 14027448521) (lf 9298240007368015970476)) (node (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 999920078253867162) (lf 9445818464106941382832))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 4094009387) (lf 139648178307096) (lf 4094009387) (lf 4094009387)) (lf 125907840311491) (lf 130307766132963)) (node (node (lf 810733704834072708) (lf 3309887) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959840803) (lf 15435874388) (lf 3959840803) (lf 3959840803)) (lf 5436448843) (lf 131407546245323)) (node (node (lf 6375596059) (lf 3449251) (lf 6375596059) (lf 6375596059)) (lf 136902151184553) (lf 14698569875) (lf 132507192090855)) (node (node (lf 1368103) (lf 688135) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 1826911) (lf 16712007864))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 12886376500) (lf 15906349229) (lf 15906349229)) (lf 127007083520195) (lf 1612349146650951718)) (node (node (lf 2214797321) (lf 3424597) (lf 2214797321) (lf 2214797321)) (node (lf 33538661834773) (lf 15705260138) (lf 33538661834773) (lf 33538661834773)) (lf 15906513101) (lf 59930565189709)) (node (node (lf 10805829785) (lf 3473791) (lf 10805829785) (lf 10805829785)) (lf 103916399648923) (lf 52232641470535) (lf 9372026984762366017742)) (node (node (lf 1384489) (lf 16912449543) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 140202699612367) (lf 2089087)))) (node (node (node (node (lf 873787397950718084) (lf 141304358969537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 1786001) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 6913040483)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 128106595147973) (lf 132506789404841)) (node (node (lf 120407060603027) (lf 3539301) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954128038) (lf 136355548954736) (lf 104465954128038) (lf 104465954128038)) (lf 14966972619) (lf 139104127639757)) (node (node (lf 12013854883) (lf 14362386518) (lf 12013854883) (lf 12013854883)) (lf 106115557187765) (lf 122610379350227) (lf 141303419347177))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 102264782405656) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 15504007331)) (node (node (lf 29139004465171) (lf 3473717) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833321) (lf 117661166649416) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 8855486620552901755048)) (node (node (lf 12684861595) (lf 3457393) (lf 12684861595) (lf 12684861595)) (lf 12953526425) (lf 132505178579145) (lf 62129856929895)) (node (node (lf 99517413499043) (lf 17046741118) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 1810525) (lf 679987))) (node (node (node (lf 1417373) (lf 3227913) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 1026930679425286276) (lf 130307766132901)) (node (node (lf 87421443301523) (lf 3162439) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550840499) (lf 16912449620) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 131407411765419)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 51132995625029) (lf 140203907735783)) (node (node (lf 10847144907794593103878) (lf 1785863) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17114341567) (lf 14967070935) (lf 68726792364093))) (node (node (node (lf 1302663) (lf 3277077) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 14631206964) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 131407277777063)) (node (node (lf 88520954929289) (lf 3293529) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363464596172608782356) (lf 17047437438) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 12953329821) (lf 1187973) (lf 12953329821) (lf 12953329821)) (lf 105015911211163) (lf 122060220809414) (lf 9372026984762097385646)) (node (node (lf 31339370061861) (lf 10200743953) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744825) (lf 14967087313) (lf 210015244501054))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcfc0854ce78c761b8a670c0e90215336e00c801b0c89336616e89c18c661f2202eca171436336450b809519b6025c02e810b1402163450d497f871a1f9202eccdb1436285c04b809500b625fc3008ce10b1a280408280d700361f4450b8a1b0136025403e89c100ba25fc67384610b12284c350848f0959339e3568ce58b12284a671c1b3176533861a98cde99bb11942564cdb942e286c66c8a170c02336c50d8cdd19bf16345004cdd812e025402d897f01c20d1c06b810c99b7286c6078cd98b1628c266bc7410ff533561a2832299a70d443e94cd196da1942667c1f10d2133360f8868c999717243f74cc98c421942663c4d10b7933163a68670998707e43c44cc18fce2cd659a8918997f0cec16e830a997b1d343394cbb866a108a65cc73d0ce532de225864e996b20b43f54cb38c421bdc227864e99631bd43f14b598c422d46377864e908325844204843908611245ac48ab96a201da426c8ab097221344764caf8daa1b4426e84b8966f030c17f486190c201624aacb3712a932b6226864e907f0b5441ec83f107932ae1e5838d083d32a62ef8a1e994f031417f4ca58c9e2cdc48c48e592be23921e1c43509da11821e0c3c300be0f02651c30106060ca41c68422984f15046134ca183d608925e4c3b91791327e27b84f30cc917562a785d4993b1d8c0f7868a99370cf418f4c97992e32662e8872d0fd5325e5f18c92992b05fc2e9861499271fac3f685d3179122ee24288ba992313f403285d30e71323e27c845a991b154424186890b0e1d8c3b080f10115322e27c84609913025c04d8618990731fc396872f1905321e3198668990b31fc395872919072d5c0328c8187721fba63fc7eb0fda0edc5abc5cf16ad31f61ef881098f70d540c0810a98f30ed41864c7788f61a2263ac9590f9931ce22a866898e31ee414b87ae98df162c4cc4c6d83c60c8a635c7c7064131a62f38c6788f2161245dc7610d11213e45d884f18cb254c3e64c638e7a3022630c1f10645317e304810a98bb1d0c6224859922a1d0c42c896f1005316e19487d498b331543f04c5786521f5a62acbbd12c523f64ab88fc98a70d4c3ea4c51972a2452627c07707a221cc49b88d4989b14ac30b4c4b83921aac3334c498a6a13fa623c627188b11a43384c438c6a1f22284c5070a112f361a48bcc920b257c4824c41856e106261fc2df073e0c2a43bc077109a21da424c873109224242ee4c3d87260daa61dc7c50dc930e609485bc980f153c6034c37935230a44d24c3586761f5a619c3ab0fe530c6094838a985f1c9403248a1876a1fba42bc857114130b63a987fa913b255c44e4c2b977a2452614c027004a2eca613c7250f7130163948c04984b2cd445e4c238e86308630f8670983f187c3a18672913f0f4c44f4c1d83d61a2a60dc917113530663b9880c982f11f43444c15853e022a609c69b0fa130462328670981f0cec3ea45098a121fea606c34d0fa9302e4b388ba98132fdc3fd4c078bbe160248bc967122d301639580649107243c4414c038f9a1d0c5e04c018e861ff25ffc5e910212ff635987d097f711f42c2485190a225525fccbf70ffd22164af888497ef25bc42c8bf592a21f325f9c85112aa1f325e3c6b9178d2fc63ff85130ff92fbe1c687ee97db0b7c1c2488792c2221a5f4c2e517d12fae37f8b8e97d30e941c24bbf977e1ffa5f3c7490ff52f961618420913f0b94190485390a6227a5f1c72f00c92f863518bdf86ae1f4a5eec4830b0d2f6e4a98bd992ce25925ebc8370fa12f562f5858097a70d343e94bd185ba0cd41904bb19762227a5e7c5f50b0d2f361618422979713342de48c190ae23025e4c3b700c923ee16e83370645215642a88fa9237246c4a088f891eb259c47a4bc786a21f5a5e2cb61117d2f0e41687230fd92f063fe8bbf92a22ef64b8896e97772e544a84bb992aa255c49e4bb78be6161a5dac4670ce12ece30f8652976325044ac4897929e225a5d7c3410fa52eb61b488c790b2231a5d5c2d117530094011830097470d043ea486f80ee2e8c4374ba78d2a1f425d2c7190fd92e8e421888702292e8623e868c973f21c4471c94f11c52dae5b588ba973b0b7419d832297371a6c5ccc8330fa12e5e168839305f92e564b88920972713e40324b91889a194a5c7c61f0ca12dd62778b74971b09f41184b8b8cd2199c27d872700c92e26334866709f6116a5bec52516f92e1e12286ea970b188437786d097071d5c3754b818c421bd43674b7f92c624a64b8892896fb0a8c0454b7b8c421b525bcc4f104d601925bbc23f07152dd627887ea96e71f1c1bb85b696e318fc3e44b6f8c721f225b6c91716d7259c4a949279282249a59dcb3b00152da635c87d096cf069c3354b65825216da5b1c3d707092d86429891a96bf13f43714b5d8c761f225adc84301822d66420800a968f002c0da8b4696af17340324b55875e1c7a5a9c6e50dd609dc278806496a321bc431c0591086218a5a7c73f0ce52d3641f80c1107b20f40054b4b8c8213343744b4980162d1e02c883d12be218238fc7210e3e01925a2c4cb0bee16ca5a1c2df073e0e125a0c7c516552cfe23e857e967b131c2224b3b80ee21044b0886e967321bc03b4b378fc22cd64288968966710e421a86e2966315442a9801e965f07943464b2d81d2160a595c1eb0d19) (q (ReplayFast.packedGroup 6 0x236402c48b591b222d203bc90b00ed002e485800a91cf242c47f48db921623aa433c93710cd212e49b884a908f24dc4234845929e2112461c94f1185223e4a7888e90fb253c43e485f929e217a318c9610c610b6e4b082da91a3258447348a592c22292435c95f10d523364af88d09147257c451489392be224a43cc95710f123264b38946916f259c464487592e221d2446c8db1199029e48780a68f8325343e0487992921f0243ac9450f8121ce4a587c08c63244c318486b922218c216dc8b705b504e64468138814f21e4053407790ea01da433c87300ed0166435805890cb219402c484b90ce0162005c84b0015211e423800a908b21140054b878c862e1a440c61f1101323600b8c8c816f02d405b4cc78aae331a68fc5571a3d32164178c849b4f1cfc6234d7f86b6362a5efc6af17bd35b61738d7e993b0cfc6b64c958c7e32725c1c83119290abe04882ae8a6318ec5c140c980460322156c091055906de01281b683bb00cc0ee41df8066077a237c03508dd11c601a847088a3009c2284043812614c2010c0210085365e35687d6991f099c6d34c8b8692365a5c6c02f191d15160178c8a891f00f42474487807a121a245c03d0915123601e848c891300f4244445f805e117a025c03700950b1e04d854481ab00ac06a40d38056034a06bc02b01ad026604c82c6858b026416242cb81320b2a166c0990599060e04b8182808f00dc0234049806e0122129c25317192df601e8b7c81e700e4079445b805e116a06cc02b01b10b2604c82c883ab00b40ea41f5807607d2230c02f08c11176017845c88c700bc23141d3805a074a0e7c02d039d074601681d0839b00b40e64da9805636a2628c4ed18a10f0e01783c29bf30b946c04df780c60f226fac4cb0b6537ce26586e89be314cc2564921906a24826f7c4850d2137b60c0861a92df25bc3fe4deb8e261fb26f4c4cb0dc5379e29385190f6d37963d8851b0f71124e24987869bc736fc55e4de189c21e1a6efc4cb0c761dac3714ddd8d461f5a106c3d30419376e02284b29bb3132c2944dd788f225062a7857e925f25044974dd5808a04326e9c1c7044d22f64ab88bc9257259c4954dd1827610726e7c4590cd937360b383849b971c5438b80649b931c7c3f64dc7847a0e0a436c86d00ed371613582489b87030c1cd82fe9b8304d417f4849909201da434c059121621a26dfc58f15a136f60a586129b771f1c1c24db98dda19aa6dbc6f10fc536d641b83570fa936ce66b8db198aa34826d7c6af0fad36b60bf841e9b570b0c35b8d86908321040054c3b98760e0a46ec96111b936a6055813d01ad369e0cb81d29b4b067c0ce83829b4725bc3c44da1808a042a4b2c38d12ce25943f14d9f8ed220526cec74d0ff5366e12283829b330b7c1c14d97839230fa6cac38d0835364e2eb857e9b2311d42bf4d8f8a9e1f22598c465166136360228c7a9b13163c55e4d1195a2164c5224b318a5612b2106c2e5067a227c6c4820d15b9248635a87d28fb33444490420d867a0c7c0f181e716622b446c68a45106e06043ec820d084136362c88abd106e362e35c87d89b130cf4172831f03c6079c44f89d9142e266c5988ad10b1e164c55e8a4501c201146b68181003e043404584730a6e12cc1068419073e0e8c06b4b3193b2285c4cd8b3101e203bc045801f08fe179c2bf4d879072150c3db4d858f121f8c5ec893a9b0711643324cfb87160e0c09f8b52985f1bb43c847338e4e30ba398c73100c61cca05bc0b719f5237e4af88de9b0307ac18f4d7f83e20c9a6bec06100be1cd26bdc5b304ee04fc5ba8064999b18fc6664d498f7a35243fe4d7996d60bf26bbc5d10ba601926bac06100c60efa6b9c16d07e535c637887869adf0c3c185814901a535b61ee80e506412e265c48d6b805e19a24a3c9470f8135a60b48580982b00ec60a4d678d4e1f426b2c9e10115358e1f888109ac30fa44074d5f82d2161a220c5b70b7211042684d5d8c3e1884586486d92be21b2628c43509a122063388c510c9d037603b80dd10e624dc4404d5b85a20bf248dc91b0ca535661f483269aaf1bd43f04d1b8c3e346a47bc95711ed35561c087c89233255c48c4d499a9225da6a9c8351825354641a8c0c9a97352c5188d4f80ba322441b8a0e9a9b1bfc6118d150fc1352e50d8a1f0a9e01742c080e91402166450b4d49924e19c2663c01b0162331a6a3c6e10715347638c8d1c9a8b0cf42114d4385d204aa6a0c2dd0f9134fe30f86ff195934f617287c89a771cf43724d3983660c0269bccef0ff534d60f2868a9a670fec1854d3187960c7a697c6950d1534b64bb878f127f250449f4d2b85c61f22694c4691841349e3778cc89a4b1aa43dc487190e201da691c73d0f69206640c8c7c9a431bc43f04d1f803604a46634b7f96fe1b4268ec7c7099a2d2c1c085bc9a371bfc3274d1987261f9268bc6b50fa125563e686ff12a934565ca89629a271fec3c3896f92de34464b889389a1f1dfc3714d0d98aa1f92685cc550ff534264aa87cc9a0f1f94682cbf312d1340e42b82089a030b9c3e44cff8e7e189c3384cfd85ca0e0a67dccdb0f9133e60d98b8e99ef113467987b499eb1a543bf4cf38dda193a5cfcb9f00ed33c623e86a109650176654805c99df25d4492c957124933b60d982fd178a2e42675c0e919d3) (ReplayFast.packedGroup 6 0x3c7634b8c169e370cfc635c0e918d63992437c2d105fe0dac1b480c102ae21ba78cc7190fe537061c88dc09e2f2ce445282329e2b06a41804b3785a20e4459b4f1386da08a43724f119da6294a787c3950fc609641b44f0d879e0f3459c4f0b8e1625c2504ca090026005c00a89129e132e7c5244f0781d231ac7584f0594962b945618eb116013c0e62a87fe82a71d0c56d40a382a6028c08a4f0182aa3b725d6c2d1072634643f184e9175a3bfc099813506d60bfc45e88ca9dff171442589009dfb04d477dc84f05fd3be627485c5120601644278e589def005447f4ef580e208ca779c01512912eb61688bac9de318d433546cd90ce1b3443f800501913bbe3a68b109ddb1fec616873d16221a7431d87b10d161b9414982c103e2091a775c1af06053ba61a08d969dcf1b2c1194e37939e38dc4e14ee58f9a28ba366c867167221fc74280c90142027c43c86cd06d93b8e6ad8e591dc306a45a44edf8322077a76ec2d11cb20bfc425809f1116045276dc2d112d2258c45e8879118e0dac1b481930d9a08cc02981af022a3b6606083029da30b441c98ed717e225d44b988bd17b222dc7458e591a320dac2e08ed1110a218276bc2d10726219c436888b1dae34643f185c10b8621845d6ce5904b22eb445c4ed785a225a44b188bd118e3b441b54ed5818e0c0a769c54f1cc93b461688e8b05fe3b3e06081149d9b249c4394ecb8f9a0cb4168839312a625445ec8c0b116e34643f18e731ab63a2c17f84e9035203042b0886110ca211443a8885114618b408a823306d93b26543874315053b1e5428741150d3b163f787ed0e5e2d5a421cec310ea194c16b88429d87189431188409d8318940ef4ebf8a9615344204ebd854e108275dc6350ccd3ae60ce824681bb0f3c06e4eb78a922bc275ac2e705d2251a758c0e91d613ace2a78eaf03e2161c2f88e869d6311f42c14eaf83e212147434ead806200cc1024eab811a0244104428d821e16da141c283051a0802754c9b71462320c5834ea78fe216dc1c6810f06d53a9631d86e49d47113432a4ea18e862ac274fcaaf1cd61a9c3a18ab49d3b2acc3a08ab49d3718845744e99990635ec2a78ae49d2f075c65e4e958b9e3202749c54f1af53a462a5862d10f13a3e321823b0dc93a362a488789d170b441c880c705fd3a260b0841e9d0f005c009803a89bb1b4426e86d49cbf19a433281951cbd3a1644388a504660db4741c09f022939f631987111cf93a0631a871d0cd539fe3198e7d8d26199a73dc1b3109e356a73cc1b30ca921be144886e9af71fbc3f58d7b0b6d324e71a85cd0b9e324a73bc51f18a125ee4bd836a9ceb1d5c344497b911a25ea739c32d1cb30b4472c4e718602158e3dd85630ca539be2328c229cdb152c2a6883c9cd72abc34a8ab09cd303a40834e67944a279c4554e6581d21602731c1db03b22cea730c6690cca397e13a81cc9cbb0cfc72dc0e9064139661c781af05f9061e1048207030e077a72bc8e510c1395635687d09ca71a543568ac49ca30d643ed4e4f822a032443e88889c9b11a45604e4b8c4e1d344648e4992e61fea723c525090d391631986950d11390e31986649c830f3c1e688aa9c7f1f141904e3d865a1f3271dc7d506820d1c5204b9f868e1f52288c6a10fa111c601a83cd0ff614445cf847099271c7c6494d65943e359271cc2d1119138de1ac87d49c6b1fac3f783b90e3d03761e680dc9c670b9c0fa4e31919225ca717c84511d138b652e832d14ed38ae11b86e69c5317ec2fe80169c4f146429184b29c4b091467d4e23853a0a840d24e2183de1a4270fcb0719622c6270ec2451b961b9270dcdcb0dc53866044851f0dd6263c1234e178d3a1a2270ac03d0072160a709c523091d32f63138cbc9c133824708cb1d0dea2c2a707cb1d16462c54706c73f0d9d382e0b3812a9c132c747008b0a9c0f3574702c6f50c9d380e4a2890b1c0318843274c8d991a2c5c37a8b049ad700b46b54dff8c860b843e44dfd8f321e7c3714dfb82d603ca64bc63d0d11323e04a804a991b1bc437f8b0297d326dc518806493fb29bc5508a8913d22c1a4fac9f5152d27e6077832093eb1f8c1c98a7e93e3026413889ed84ca1b924f4c3930dfe272c61287e293cb00e401d832493c3018409549dd807a00ec34849d98dc6263c39d49d59292067418f49d18dca2736335898b832e262a4e5c1b3172d2726187830d04e6073a4e2c6a10fad26fe17382e9126d26ee2668444931f1b8c13586ea9317099c0e6497183622e3a4b3c63d191925864188c96803f26cc00f4957933e255a4a7c99b129d25364c9894c929726ec4a54949936e25224a3c9bf128d25164d78944926f265c49b49139316244a488c9831221243e4d5890e9217269c48548ff930e23fa475c98f11d523664d188d892bf0f4c5f44037805200da045c02d191d012e014804a808f00a4023404980520122010c08d0062008200bc0170115005600a808a8027004c045401f93e2007a4abc9dd003d253e4ec801e929b274400f494b93f2007a4a4c9f5003d251e4fe801e928b27b400f493793aa007a489c9cb003d24464e2801e921f27a400f490b93ca007a47fc9c9003d23ae4e6801e91b3278400f40818102007a03fc07f003d00f601e801e807700ec00f4037806e007a041c083003d00e601c801e80b3))) (q (ReplayFast.packedGroup 6 0x26ac1688add0a92294c24889171816232472e897512ee227449f8ca31dbf191c76f4f05808601644794ca394a6060451789f3146226dc4da82d1160e06cc311861f0c4a3ab45a683291daa3c14431886110ba2254478883d004203046518303054e0e34101841d03be0f2c03a80431a593c1612882ab0e0635dc3c8852b0c353b5616883911da92d361688e591d160c045a688609d5b113c3808e789cbb060451789f3136a0b443ff87fb19ae0f2c1e783cd0e7a1d0c3a48b19067e2ce4588841d1ed20e3476c8b0693571244168832d0f9a254c4ac8951122e302c4298bbd17521ffc3fd8cd707961cf43a187491eca162c4d58e5d03663aac180856301823ab44218f0c9cbb292c7828ae50f8e39724d5cf851e3a26ac5138b0d174b2e941dc89609ecb0cb45228f8303022b5419f8e7b071a1072088c2d106563d940888f750ffd04467b2832b05a204443fd8f7592ea22f456e80c5060206cc76fcea915f504461e683cf145e27cc4da832b05a21cf43a087430e922c645888f0d10e22b7431d8f69114a225c0628b0703660c0445f88b916c2214c4638edf0b1a2bb423e869103ae08043c28e790ca2113c3128ec31c8208cc088839106d93d9619582d10f9a254c4ac8951122e302c4298bbd0ffe1fec66b873d0e861d2459b85931eca166456a4f659f063e146538f1d071a2e945864b3786562cdc1688ba91cb206cc7558301018a275c7868f751c812fbe5f78e7a97f32c7c590832d17f226cc51683cb1eca29440c0833f083a0edc5e48d770a7a186a7bec32d18c93c763198f1c9ecb166456d4ec19d823df441d8a0f941e3d9455b85d7154e29042c78f8795563b4c5564f659f0e2ada507cf8106be2ad455b8993141e2a9c3e68f8712a229045de87ff0ff6335c1e5873d0e862acc558863b1eca163c55580e9090635b47a089dd064e154c0f985810bd63aba7b2c63b0d221a240f981f10d8a1c64372898b048e19ac0318f649f0f166c5534f7d906233865668b25191e166c52a8181067e3df46708aee9efb2b342c78b249d833b047be8f7b1f030cb455b4f7b956a3e047c585d71f1a3e1c3a18a4115623dec5554f878ffa25d44288f869f1b3e2455b4f8b8bae0f2c3fc8ab714820cb43e68959124e3e245558e6501d21f1c193858503ae119423e867715613e262c58aa89f0f1f3455b4f8595d23da45734f8395b23da456b4f81956e3dfe2cc8aa89efb175c4188b2516421bcc4a9895912a2302c5de84370ffa1cf43a0874316362c4c31d8d3914aa3cfc5778f7b88fa03a42c24f79831a08ca69cc32d05a2164c5778f1d15be2c240628d38886f175c1e5843714aa0cfc79f8c6b15dd3cfe2c58ade886f1fe41e683cf1816249c49f8917065a28d451989f705a203d4023843716263cfc43b890d0b26177279fc5090a1e1e3c33b81f90602031456f4437865a2cdc73989b9146627dc2eb82d11e7e3c347208f7516121a5c2c98aef08fa15fc2588ccd0aa610dc4a54f3f8bae176457e8f3f15dd3b0676087ff12ea214437988311c7a2ada760cec112ea21443798831156e3dde71687cc9d830f341e7849105a21fec39e8f7715722adc7168ab5132228344e78cd70e861d243e68ab315623c34438895312b23da442f8897122e302c4298aaf1ce606cc73d83911c823dd438080210ca23b041024f778ff61cf41e683cf07961244168883113ee28cc5928b21065a335c3a187490f9a2c6c5898f0d10e2254c4ac863b10be225c60588531e7a29540108181067e061c1538419071a39ec17f8b0901761a5c083868b0d1203840f8847712953cf66058917065a26e451989f705a23cf47ba8b090b263c745774f7583661c041808651017a3b0a696c74b055234b278fc2e71e3d3dce1ca8f718e0e1f8a661cc1f0dfe330c5c74f6f855e09741ca87e29a5b34b43fe4f6d8d2a199a7b5c62b03b219ca76fc2ab0e0606c41008edf0ca13da631d87190d2e3ccc3724f67886a13b422e4f659666116a7b1c62d10893d864b98bd917593d7e0ab82889daf055c76b4f5d911622a431a8b4b0dd213147ab81a7060603042b0811510f201c4773c1931dcd3d6e5ec88b71a321f8c787836b0e0a04cc77f4f4f8b82170c7a78e409db306cc76c8ec29eb317042e18e410ace3baa780c86911520e4c1688f009db70e4c45c88c1177a25b43fd8d190fc61d242e085c30e0e39026e1cdc31dfd0a261688963118e0da4144836b12d222f47a6807710ce2ce4454888b1db6153475f811503523b527abc6670cd61ab422d4c25984a346277ac8691dba22a477a4ca78656329a7aacc2505fd3d267868e851d222102780cb971e023d227a9c005013e3bac1194f5183fe1e3a7a7c2ab0e0e1e227a6c023004a0c0a7a5c0910f1d11c63ff83cf08e203742bc4ea584521cf43a58233115221a45148ea514493d261b681a904653d1e34a87d69e8b0d1c3eb4f438d42305a7a0c2e905ce253279fc54f167d3cf61958b371cb2218a608c61d18213cee70585ba9dd70b441c78eea9e7314742684f259e4a16ca79bc7110cc93cd64c586e89e67262c3334f318aae3cbe17487c89e5b1a4c31987230ccd3cae58c8621160d1bce71e8b248a5f14bc37987869e530b9c793c6430f912dbe1738b6e9e4b059c2dd4f2385d20b9c266894c9e4307cc3484f1f83da0c7a6e0c2d11b81) (q (ReplayFast.packedGroup 6 0x2f643e68d190ace2b727acc3cd1cb20b445d483931eb23e164ba897310a22f6445b87cd1a321f8c5178add0b8617047bdc6f11e013d661e683cf1ef61fec66b8f590e863da27bdc9f30b16275a7b4cb97035239645178f690f9a077c4a98f7b11293d663fd874919ae0f341e78b9703523964168839305fe2ea47868f7b12a61f3456e8e8b1eb23a1468c8f83911a25b27bdc2d107260bfc5ec88b71a3237047424f1387260b441af88b91182231c5de896d12ba1ffc3fd8cd71a321f8c7b987cd0e7a1d2458c86ed0e0a26d44f98a2f13fa18d472081331e253dd63e68afa9ed302340488a2f0f9a2ec41034edf963e0cb43798aeb15b6213c196839305a20bfc65380bb14a239a60c08e35867e39a2017c02f1c6a3b7c5384f658302185276fca5d10522e8a71ac02f1c6a261c55c88290bae0d7c76f8aac9e7b18a44644edf8b9218543f587ef028a3b0613b83be9d33127c219845c9a5b2ce47868d2c9c6b00bc71a8e9915713aa621d851d090d3a664148e991c753a9e2e987ee9d332ad474c8aaf03660b441958ea712ea22f418080c515513a9e19581b310521fec3a18ab10a222a9c0208aa9018a113418088bf16c2214c73c878504113a6641486471d3225d445e805d05a2264c71d8aa9194e0e347628aac9d331fec74f87d09c6b261c0174d278366349a507c837174d28163fd8cd70e862c324c3c837174500be0178a5d005e261c5378a5f191e2814531885d0b3628ea502ca6f0b1e297a4c3c02f14e220c45378987140a283c2eb811114c627bc5324b4d91de010a507ca6d05a204445318a61141e299c5a68a6b19ae18844ba8973119224642ad8b58969b20c45a687fb12ea21443e6832f147606047b28a6499c338d42e98e98969b20c44c38a050e7a1d0c534847d0c761a440f981f1166e2e0c74c4b378bd6179c7434a0f9062261c5028c8314c926ae5ac89979856335a088c58b14c100be088802f141e2ae2017c1111d8226ac6708c8f05a22cdc0178acb132e2bb469c8add1dbe2c1c0d98b4d16321d043108b9119da24544948bbd170a2fe61b187fc969b28c44db8c9315f5267e5b08872932f28c44db85d715f617247548add0a9218442958e3516321d0431086ef10e61fc649f8786805f323c5f7832d0f9a256442989971b12254c5a6899f0b2a0cb43e68951177a1ff44a98c0b12b2214c49f891715aa00bc5698e7b0a1217241c687f10f0d267e19687cd12a622dc48b87f90bae0b445fc899f134e266c4d1854f089a172475386ed1cf13ab6018803313c606cc1024bf98bae165479e8ad113de2b4a5a6c2d118162ea448b89d315862af40d98ead0602158c5a688c8932f175c79e832d0f9a254c60582d1132e2fe479f85c919061fbc4cd885d071a329c4c149978bae3cf44cb8c8315813d2e0498f4a9e7f16545694f3d812e026c6a586169d7b0f34749c74b0ff92f8e3968be29cbb11345ac4d899d5606cc5104ceb948a328e0c0833f08391fc637687f0935f162c55e402d805a2bdc4d78c82966f2cdc6518aed19d62b7269cc32b10ba294a675cacb191e21742cb8a5299472cdc644cacb0b122b7259bcc8f065a1f344a9895912a2245c6058853177a1ffc3fd874917de3224647805d005a39cc19682d1175200bc7458ba503662cdc7568eab1c82270c42e89da974b1654561402f95a22b5459b885d148900b65d286350e3200b4017866a99130cb43e68951177a335c5638ae910ba166c5274bef8b16362202ecc89012e026c02e861a969b188c3128b4c93572c7c5648c8f086e2bac42e859b14a121760c08cea886f2b242c78b1e8223044455c8f811ef62adc7c08ab50f9a264450689cf12a6254448b8c0b177a39cc3ff87fb19ae1cf43a1874915662ac47b48aaf1cf60e447208ead1551044676082d10222175c4d58437136e28c4592885d15da2bec4f7c5c91d2521762eb8afb0b923aa456e8549036628c44db8b830c2a18440c0853d14a62f2419580c50fe20c0438f88b91632188443a44378bae0cb43e6895312b225446058bbd10ba10dc3fe873d0e821d0c58d8b130c7634e452a8f3f03022bbc30c8f1d08fa14dc29e857f0a9e154426789d890bb0cb43e68953181639cc1688ba912b2214c48b849117de27bc7458ca31cba06cc7568eab0602218c062856310ba232401086230c4a08140198b4c9cbb175c4d38a231cba2bca74cce351b920edc6bb4e5d8b923a62651c5d706be2fe472e8c89194539765c1800d134617242a78f650b6e05e40954ca3970625825fcc99f1436320c57149ef865a1f344a989170bae27bc0d98e7b071a285c4cd8b831b92349c56c49ef93de2b525f7c58b065a27bc5698ad50b922fba4f7ca171336320c56949ab8bae2c7c590832d18ca0cb44d889ef09220b4448b8c0b1ce62b6c4d58b0503660c043e680c50ac603044ac89511086214c42e88af004226ce104820504fe0aba4d5cb83136628b44b0485f8c4e2322379c58b15b504462488ec117f204444fb8a33164a1bcc196895312b225444298bbd0ffe1fec66b83cb079e0f3439e87430e922c6c4388b391626217c44b863b1e7a29540108181067e3af40c34111822226ac52981811cba25cc6518aed15f63d962e485df0c29397651889b70ffe1fec66b83cb0e7a1d0c58c833f083a2c4431d842107722d4c14889f09947) (ReplayFast.packedGroup 6 0x153c3e48f230b6534b65068b5b826227fa4fec8370c2125ee41b8f6491cf261c556484f94821b3641b8e3a8d93261c554452d919625d43644131906e2e7a018c39305a2061401887ff12ea25cc45e892517b222dc7a68d190fc63dcc1b4836b0e0a1bfc37881330f0a212c434886310c2222c45488f1030e04c4296859d046639b4038874b050a21e408a800710d619dc69684970085167645e81a903260c0c2b088788a5b01cc03a8f53022904c609987851dfd00c63c28030817f1bfc3c84031830a061c29680bf12c62ef43fd874905a20e4c4b488bd1e9a24641e683cf167200c40d986ff1db21942018c52d12c62ef43fd8743026200c205fc963177a1fec3a4874312d624fc018832b079a0f3c1c981310dfe126c05f809301221e4205fc96912c6231c4b5893f017d126e4e788371c6d02fe48c81b30ca2188c3128e79117a0b441818f4d113a2ce443888dd1d86225c05f81df0d9a015c15584510f22126c101452d87261f8c37f87850512061c37887051ee6346401883cd079e14b42e18f8b1db6212c434888b11521d243fd8977127e25cc45b8975124a0b440988f6b04660db408a80c1060607ec0ff86770a0a1e3a296c7850512061c1688eff026a04cc09887430ff625d44b988bd124a22dc1818f6b06da14b478b413186560ca40988e3a8a5b07fc0d4832b0f960b443a487fb12e625dc45b893f06da1e3c119852d1152239c2ce41318fae20dc7354031879a0f3c1c982d1030e1e14018896912c622f44638bbd172e0bfc72c87fb19ae06a43a48b39114a08cc1b681311d091e164c38a0c80630e4c3f186f10e0a34647b98289030e0f340188e410e921fec4ba8973117a22dc7804289930e26420c3c987139d00c61e683cf05a2370409988bf1172214c4638bbd06da1fec3a187490f0a061c11988a9114e00c403b4187835206341004185930e2ad2051c02f014606144bd8187109e0cac5298a2f13e6175c1c98afb1da62bb42ed85d913fa258c5de87fd05122b724fecf810656294c0c08a2f13e626d41c98d190fc63dcc2df87050c2614ac56e85c310c634b24bdc185030e213c51789f3136a25ec4b1890115b925ee0c3884f145e27cc4da839305a234643f18bad0e0a170c48088b9156e0bfc65380bb14a606044bd85db1c6a2bb24bdc39305a23b4476e897b1d7924061c982d1118e2ef41b58ebd17e23b5a0c2c187109e06141958a53120225a445e8187109e0cac529890112c6231c4b5893f12d22adc0c087f9145e27cc4da85d707260b4457d8ed315da17644fe8add0a9221d45ad87870e0a1c1c5f4ce411ea23b525adc54913e628bc7868afb11ee0f341e789b505a214ac30985cb0b8e2fa41288ea509be34e42b68e910c5e2d6a752c3cd079e21b44778589008534e644382d100aa137c2b680c11d0a04540c9836c93fb28bc4f989b51e9e2b72480cd191ee62bec51789f3136a175c56e8f8b0bb23b4c5764185830e213c1c982d1120222e446088c712da34643f18f730e0a1bc457d85bf079a28bc4f989b7136a175c56e85c31f1621842ec88a315da153c603857f0b6616dc077843b021e00e41b68185046524064278393172e06a44808963118e0b4417f80bb1cb22adc1e683cf145e27cc4da8add194e3a2c0608a53030238d457685d90a923c3443a8e850c5a2102480ce59145e27cc4da85d707260b4468c87e31b821c144258e41120217642e28afb15da329c788484f87260b4419687cd12a625644a88bd9181622dc49f8bbd1a321f8c7b98f4d05fa3af46e086ed0e0a1bc40d4884f06d21ff43a18ea4909f370416883931e9a1fe47a58f008d930da436487fc830f061c58f447185a20e4c218c56705fd061e196884f156a0cb41c982d105fe02ec56d8ca714a2060471a80dd8b162baa051c02f01463e0455a8f13156e28343e68951177a1ffc06e87fa814700bc1c982d11dbe028c0c387ff12ea25cc45e885117b222dc68c87e31ee60da41b587050de210c4196832b15da294c0748c0715f510c609982d107263d345cb87cd035228bc77a41878796061c194832d065626dc5188aed14a634e4074804b06420c943e382e705d2160c23a803a830f0f341c982d11e262ea472c8f85030d10ae3828f7a830f3c4c1e683cf0ff6335c3a18f690e861cf4168839305fe0d7c06e89fd15da2c4478e8c8f10ba294c0628adc81bb1d243a18e5905a22ea41e683930f9a254c4ac8bd910a634643f18dc10e0a1e144328e410063225c0188186814700bc76f839305a23d64196832b136a28bc529818101ba1ffc4ba897311fa2f6445b8d190fc63dcc1b4836b0dda1c1437f86f1045204cc4308b071632221445186351dfe028c37285490af21ba429088790862064c43582330cde09ec3bf40dd9eb20cb451789f3136a037476d8adc81bb0f347ac832d0656294c51789f3146226d4194839305a22b742a480dd12ea25cc4bb88fd17b222dc49f8d190fc63dcc31885c30b821bc43a4884b10d2222c454856706060b440d481ff04661e3c1b68505014615e206ec54905a21fec66b87430e9210ac05d80c1021a037402584910c6225a447e88790af210c423846319a323dcc7c5442b9e1a0e4c1688eeb060606a40d98f8b1a3225a447b88790ada10ac3184f8b8b8617047204f5987260b4478982ff1eb21ffc4ba897310a2)))) (q (q (ReplayFast.packedGroup 6 0x3d42cc8ca714622adc460804712da34643f185bf0dda1b2447bc597159522b622d866c912b294c525886b865a39ea421c7570d1519562748efe841318c41c982091f02283455b89910f9a254c5ec8c0b1a321f8c6e08ef8841300bc41c863107260f2c32a82050ac6210c73d884e840b18c41c9832b10d50106195839305a222fc45c88c110a6231c4b6895d1a321f8c27487cd136a28bc5658b07008206cc658870b040a08247b788ad115e228c43181331ef20db2435cadd1cf62b5232ac02f10720f2c32a8cea909f328c529484386520cb420e818114a51e166518a428cab266c017883900ba03d4023863107261954460896d1a321f8c2df86ed0d921e123f8c59b0b222bb2364c83900ba150c35484b30c361ee43d786c90a4a05e415d82c1002a073232ac02f1072017407a8047065618c45cb81a70caa1e1656e86cd8b362af232ac83900ba0f2c2a186a909661954364ce7f0f721ebc33382bb0a4a18d43c046558e660a242e58ad28c6300bc01586c910660b446098431156238ec3e8832b018a1a9c3598aaf154e06cc226859d86022f145d9443190662e8a0efc3b70fd600c62e48a1f134635da015c02f006200ac5928ab7146226dc6428afa80570f2c1af81df0b3200ac51a8ab914aa20e4025c181067e108413783c7029a052430d810d0a86012a015c32d071a166473d8431105a017455789a714960edc01581811aee126e2a0861a886320b402e8599086217442e48aad00572f24014802b1306060419f810c88631c8c65a41df865a0f2c0ef8e7b0b3210c4416849b0ac72abc6518a4a893720b402e859907961c8c24d87f483bf0f2c0ef859908610a2641c82890e65077e3c183cd071e077c2ce428982fe0a220efc32d05a2191c0d987cd12a625644a889171816214c5d483011d5a03042b188431192225445786250c3e077a2cec82d00ba2f0c55789a7190a2bca24dc5c9105a2ab44d18a491aee0604238c2c1083d00c6017803115bd10c655c8a551072328a215c2c10f690a2620f87a70c3509562ef89ee83bf077c15782008063285c4cd8aa9190a2b4a017c02f000629b401889c714060e4c1688a6104aa29bc14487ff1d7a1ff45f8873d0e821d0c5358a69086225a44b188bd118e0da41b58157085510c631d83930fc61bb437f8a670dca1a547994289930a280c1c982d112ea25cc45e8bd9116e34643f18f7306d20dac2e085c30dda1bfc378822914ca212c4348a671eba29aa12aca61138e280c1c982d104aa0a244b48963117a231c5de836906d63af43fe8bf102ae1d04215cb39110e229402b83031daa3b3a144c5d7138e2614501839305a234647b985c10b8629944318289117a10c41978a3b1da6162c5314289919625d41b58ebd17e2055c59c425594c21ffc4ba885114ca1f341978a3b0b16064a02bc18904aa08ca018ca5d130e29bc02b85d7079629b40188329065e28ec63581118222298a0c2c3031d9e0db2039c7f112d500c62eb8a5d07960e4c168803100e625a445e82ff018a162c51d8f1b14c501ce2eb89c7130a280c31885d914ca298c7698599147500c6682898514060e4c68c87e31ee61c140188efe80af29bc52e83cb14da015c194832f147629840c28963177a01cc3fd874314d2162c7838a62830b271c50189851db628ec1c982d11a321f8c7b986310b82170c37f874914ca21a43fd889112ea06140c9ca630317177c76941858a92159c43c83030147062c0db4073991e297c42e806f8b1e298a02bcd05138e261450183931a321f8c7b98c090e0a1d2472080318f9a2dac6e04003805e028c018818500ae0a243c2800306520cac037839305a201cc0d986ff0fc625a448c88bd0caa15a4181407380060ca4195806f07260b440c3807312c6231c5de836b0ffa2fc47af40738006061c194832b00de175c1c982d11a321f8c7b985c10b861bc4425805910c6218444588f30d9a176c2ec854916721d2c1548ebd12ea25cc4bb892510f222dc49f836906d616741428115000e21ac3c7867708d2010a037c0731a5a01ba039c99102622602037c49b07260b4403989731d7a1ff45f8806f03661bfc3f1896912c6246445e88c70ca20c0c1b4836b0326188c0ab809f167501be037884e80e70e4c1688f5a80df04c474f87d680072434215828907260b4403788f708560a2400188b900e5000e68c85c31ee6170443488a907261f8c37882d1118e2ef448083691d7a000c1194073885611c468c406f80e601bc03a8ed088570a24215890d93d228844868a25174e25be41b8a0c921b1d0c4b78f4a88570e4c168842b175a23de4b48963117a231c5de8b971cb20da41b58ebd0ffa06a40ab8741046622a40c3807688573d845f8405780620614364842b1c6a25a44b5893f12c6231c5de81870f0a23dc383870505a20e4c45e8f4d06561fe42eb86cd0bb2015c5f446cd909e1b347c348f78ff21e1c2848057879e0f3443b890d10e20b441c988bd1e9a1fe47a78f0d11ee17742a488791d4a137c02b856d1d2218bc060884480af015c69c4e3587261f8c37f8e3488571fe41e6839305a227a414481870f0a38d44b4896b12c622f449f88c7177a3a2c5cb82ff1cb206a40608e3708561e1a71bc3cd079e14247a44e358f0a061c14485d7072634643f186310b7e1bc42ec8987155e2acc5568aab0c6a) (q (ReplayFast.packedGroup 6 0x5340a083869f6b13b42674f11827e04aa735c267048d33860068ce091b320c41da88d89bf3050c20f4d799af21f32318c5070c613566194832499c31cf43a189dd121d25c631d869092bb0034670425d902e1faa0d8c44f089225720d5c61f036206ac141825c83572e3c4b881aa84bb398c59c820104ba218a141c1db050619ca670c83119c106c60d881ab83562d224c9c33d07a637e24c1c00d007600e416782d11ab223aa014c1ad05a60c02008c33d0649003e0788320801b0044007800d1cd6252478885991306162c4ab802910ba264a612cc25172d3ece31d876d1d853ec63b4880e9f5f058c0794fad8f2a185a7d5c4890b0d030e1cd80c306093ea62ec8c2c9f4f112c00f4f539ea607d27d2c17908413d4e1508f529f471d343fe4fa18a761eba2b1c6a30ac53e7e314862b10893e762d98f9b8a4e1b8a7ccc29505913e5e40a879910213e5619f8f9381d2227a7c8c33f01e53e3e04280f29f1b0a7c0fa4f8b90521f424b2c61d0ce60e0c4b289229f0f0cfc0c084189f0b0b544644f7b8b16253a7bcc159189d3dc62df87e09edf05e43094f6987be203a7b2c73f0f113d861d583109ebf0fac1c14f5d84860e2a7adc88f036d3d6628786709ea70a643724f5184860fac1c54ee184920e220d7c1af1dc13d3e3a087fc9e9b20a43f74f49906a1acc3ed4f339eaa1f8a791c74117093c6e28480429e2f1c2473c8f1389ca1f82788c011001e00344a74f0785320922780c3991ee1233e2e087e090df21bc77f43f5861e0fd41884429885212e21cec84b119e0e7277cc5f90b653bd61f188250bde2042776c7cd10ea2542775c3a507053b7e3c384970ce13b761cf83829db70a5c04c4ed99062332a76bc81710193b561ec88251da3178c4084ecf90621fba765c1e707b60c92761c2430dc93ab646884b89d4b15ac1804e9f865a06cc3108651122a247c43a88c10aba0c02748c18108453a160d98cd199a21f3273dc867121218962c585dc8c47188c312883c8b3b06cc2ce4e7586b61f5246cc8d90fdd303641b8c0c9cd700340078011130e253246cc5c911b1396634586910d42121a71bc81f129938d62278e1f88922d226b5c87512c535360da8cc89a731c7438d80648e73018402f87389a5b11ac2368b3a99d70eec1de806497271fb43f583bb077a2e4a661c1210b75328e2c88a5698d7163452b4c1392d21f8a5f4c54309652f16219848e9787150c30d4bad870a09a41c54b6b8f0e2d3e5dc87cc968f056c3094285850a06341184a1f97da0e2414d8dc493df0724333499f8c42267c69349e989c23bfa4e7c919117a271e32889b78f7a0bf20b0c1610305269e19d8b9d063e02a41f380f29347267c327499b83921c7438d830b061e0524032496d8c4a0b4c43c495d835a2d1a49cc1d71a61126631d8e74892b0e6438587e28927189416988c888971bfc30f87430926112c33888811a9a248c492802709ca245c5ec893d171e1f8c7a58787026e097c02c850911e61264021444b8e86124c3fd861f0dfe112c2878495127a24ec48c8bd90c9e1f84213893911c215cc237493989ca23742b28450921b0cec18f47d9806a243224ac74309261fec287844b006a1ff43ec81590c3e1bfc7a5878710da23bc24a864f16c225ac3f088af89c2010a24ac50f09be010a249c7430c3e1bfc4ba897312ee24644928bd9127e2e3c3278c29183e330c3f087e31e961e2412f84e504fe04dc43188af0559112e3a1861f0dfe112c3fd897512ee246449f84930c9d112e3a1861f0dfe112c7a5893d12321254327444b8e861bfc22584970f0d112e01a87430c3e1bfc49e893b127224645ec8bbd171e193c61487e10fc61ff412f844b026e1f64486c8630d911f663a186ff05160a0460f87d90f1124061a58c3e912b1dcc40a47858c7a18fc4a246c98a1e18c60ac8b388ac707ac1a2822285131ac402284b08413189c5a742058cbe198427f404b802a005c01c4041851200bc1af86310fba08241e0883900ba0e4c1e5804100962252020c2890c6200bc0208204851300bc1af86310fba08241e0883900ba0f2c14485630096294a2b1c289005e0d7c31887dd04120f0441c83cb0ac61e1464785950d92290a3c2c32d06be1f741e08d051219158e144802f06be18c43ee8209078220e41e58563191e1e12427c18102191e161e08a450d930cfc0c08421021a09bc0a483c68ac700bc1af87dd078220e42a18a45067e0604210861b04de05341e34289805e0d7c31887dd04120f0441c805d07260b4407a80470ac6166465388c112da0a2447b456395ba0d7c31887dd04120f04366802f1072017407a804706563414144c393005e34643f185bf0dda1b22104c2090c620e4c1e5802f051201042b1886b0f09158e55788390ac501061c983cd0f060b441af8599194e26d44f98a2f156e2c1c45c88c1008220e45de896d0a8634643f18e1f0b7e17042e186ed0e16184472085d71dd90a2610483cb005e24041448785956e20e44274289879600bc1448595154e20e43c242898c620f341e782891322273c506832d1d950a26196863107260f2c01782d1121a25a445e8b9705fe157443c861d034e20e402e86a90cce35ac1448733028e172c20e833f14912436017883900ba150c1c98d190fc616fc376861b0302011c3644901841218c41c9802f05a2) (ReplayFast.packedGroup 6 0x429e02d80150026005c4754d7780b63f3485383bb1aed42ae37186e70c8642a614d8246a14f016c7e685d31b913f3602d8fcd0fd5324e02d882b192524861ab892089a7022412184d2a14b00742648248a147016c26280650b96046c2db50a18d461a2a5d0c6a51741427e0778326a13b06f4711509b803603ca84cc7751029418e0b190628f4718543d186129fa3121429d8fd0a12f050c0c150958de22a12846c16d2119424e349868aa12311e42bf503d8d6e40f2847c55b0ca542360b285b6a0d705b4835508b83021862844c7651019421e35b87b8a10b011425650838582108a840c05b0f621ebc16085411aee2f243fa507f82d202e283ec0df00fd41ee1638610a0f3112c543507780b6181c0bf8dcb0f6941d60f38c9aa0e707941115071889a2202837c1f30d15342e6858d56a0db148c60a506b8bc22822702c6211c0941a622684691101419e27784d09ad735ac3f050658b7a16cc0a0812aa0c702c4095506180b62044820880ca0bf2a1c53d8a831a7e29e282ec05b0026012a82dc61f0c9d416607180d70219415e7668cfea0ab079c18f5053868a0e2c0ce81f4a0a30fbc825504f8bf641363b7880ca0971dc4407504985461dea823c05b002a005c009894aa08b12c425984f308c1410e37686e3191941060b48b7ca07f0114113503d808a089281dc2a11d0d40e607885809d0f016c7434fed807600e4193402b85de00aa020c2ef0081000e0fb8002805f1fdc01744bb8c8212ea703c6c71c0d353637c8d4c93f30ba44fc477980b604f403247778eee02243bc402b8fee00aa466c39b119901060fb804080071fdc00141b1804a06c2696c0351a5900be177802e9cc700cc73144bb89763fb24d3c2e5134d3a161968e849ccf26a47334fe78c423f9a70cc5271c3133163138cc48c63024c31846c9806a1b22710c63f1c413f863218fe092e31da44b84ecb867a3b2a773c2591dcd3ae614c8eb8812f147404b4e6b832e39aa3c2c63b0f0940de02d80150026005c487503580b600540098017129931de63b90329f5f02c47d7503380b6004c00b801513b9305602d8c149d0f00547435031868e365a817c3a50fdd40b619d8d96a05700640e18d6ea0530bac3e4502790561f42812c2e507d20c7a811c2dd01d20ce4191502181d20cfc719501f85ba35bc80280191fc9407600d812a9e670e4c799501b8d5e405280cc34f061d405e1c987e2a02b0d6c3eb5009832e073a5dbc54f176d3fce5b08c749a9f078c18f4d4b8032035a4e3c9171816271a686c019032a35ba672c7550ffa0a2c51a4cdf906a2ff2654cd0d0ff928d630f867294630d1c0794a2d85ba2432513c54f1ac9288e37a8621196219441c681a70615286e0ca81ce942f0b946c74a138e06218204dc227044a06540e940978876122204ac7130fd5016e02d8a1680fb0b7c3e4407b8efe1b9203cc019025501762e187e480b7016c518807b00f201f47f98d4b2011016e66f805b06a601744198a2d0136286c6548a270b1228d45098d971445016e1a38097012a016c086810b0152035a654c353138a339204dc0971a9e026c65486129c670c847198324a027199433582190d85401e0ce838a99bf337c80350118aaa1f22807c33d1b012d962ab8b64a00f026c04b807b00f201f450d8d4b200d403606983108a27141c2898786a01713342d94b2b8d322caa804cd650136025c30985df1fe6286a803cca50c25401618780a91add400e21f8488a00310fc2474fff864e083c1904ffd82520e227fdc6f50ca13fe63e2833d064132962ef8d6494731bfc6524a359052207451a844b14713fde21c84609feb04a42dd4f1585a63c527f9c58b142d3fc62598bc509693fbe03b889903b93fb638d84570dc614942224b4387a63fac09e8b429fd70cd41864fe985861ec21dcc3b90e3d3f9e37786ce9fcb0c8c7c683209fc7006c0694fe1848a1ba27ecc30f061605247ec4fdf85be0c2c7eec3a7075201927edc2e10c720c3c18586670cd2052427d8fd984ee0192749c2811d253f5e3f087e50e0a0e5c430435186a20d4c0234fd58c7219aa7e9c4fd029a01927e8c7610bce14a27e7cfcf0ba635dc60283ad0fd93f3e3f787eb075e30127e6c71f077a1fba4dbc919117a26dc3294fcb8a8618427e4c1e90d1532de3848cb6919b0e4c1cc83d1119a21827e3c3e310213f163ba8fc387c2203a7e0c5431072186a4c0c98113fe21a27dfc68b0d1211dc0f8803c9f7b016449a870c9f771f345b68b58816702cc6fd4a019402005400b801312213ee63e3831f064605a407940af815e03525c9c30f015e35ba006c00d172533ae0068cea966f003459b404b801a012a5f1c00d17c534e60068d389b9300346e44255801a09524cdc00d133535ee0068d7a9d8b00347624c93801a324a63fc00d18fd3abe0068eae9d0f00347434eb3801a3aca70ec00d1c3938960068e24810300340404e1b801a386a03fc00d00fd00e6006803893cb00344f24083801a020a01dc00d007538560068e14807b003401e49dd801a2772399c00d0e6535de0068d7699f7003467d4dcb801a372a6b7c00d1add32460068c90980b00346024c83801a320a4b0c00d12c12f260068bc8990b00346424b57801a2d5a5bcc00d16f12e2e0068b8a80cb00340324b53801a2d4a38fc00d0e3d2d560068b549f6f))) (q (ReplayFast.packedGroup 6 0x30ac7035199a3261ff2777ceef1631464e581874d160146462f0919123260074354845b09e646b48d79198a327178400e9191078611842799193235f1e6430851a196522c9c5398b0b1c223a145465191a322468435685e1235d328e6518af0a36b2c8c58790d7162d46ce58784691591328e6518acea34346441f4801d08c20f0c22f84f3093e1a842f091b09abb35745818627160146462f091a107d246bc24f84a70d2e46448d8cfe10eee14a28d7d1ad0cc218e41f482eb003a116c8cc84ed1fc216e43bb837f0cfe06928d6c63905d6363a8c8c6110c2610148c851ab962e29b45828b1f150e188474251a18bc20fa400e846109e646843088613080a20ea8d4c5e10b65469e1858311069e034a8d2cb2116522c6c4d58b08a3472b545708ad913562b6a5accae515d62d6457451a1a33e12f4862519f8b720dcc3f9519d94fa2a242c78a78a337166452051998cc218e4175801d08b613b427985b90a520dfc24591978d0206928cac4a70c21464e230845f09e6127c2945191897a00748c7c4610d5a431441d518d875e0192670c5e502be184a3c2cce10e861d043c2890ea3170ca4191518984b63bfa7d3cfa71215461e03284c51c3546160b481630715460e0308063078d460641c908aa2ff28d45dd87cca2fb0bb41c5517b8b16177c578500b8aaa402a8bcc6f10e7e189c33891778da23a9e495892292c320c47538960a2631f0c31985830b02148c801475183b61d443394bcd907206041a5913108462f3415d82c122ee185430c916d0a82323c032814b021945de2f585e7225d44c61a58181107243b41d88541093618647e985eb0bce44bc15d842122621ed2897c015225d126e41c849aa0af189c82b5175856e45ce1ed84209ec30b7c7b051718eb61d7482e50f980ca43b487c516f837641ca8b6c5430c3145ae16c8874a2d31f2417082e30079459e3e2830ea28718cc0f29142a2cb071418951638d221a3c31986c4a2c318cc34c868aa18f18cc863515f81c20d728aec3f10bde20528adc03b064d3e0e1c990171f060daa8acc2e700fd455e074833f064945561c98db6a2a7012410e515187de0fc400b514f8d4a11dc5a0514d8bda3b5a714c01708fe38a28a5c0e506494526241803ca21303c488451478b3216545215131a25a44c28a2d03b0d192cae3198b2aa2871a64346514181e20f74193511d890a0f741ed911ca27f120c348513d87a60e1289dc1eb067a1a7c89a5139858e186a89bcbc90fe944d6820900ea2670a543da513182da149c151912f8026005c4a3512d8a4e05b41518014a25703bc2a98586a2530f7460a82dd066a0f6c82e8322a23b005488e5127a21e1a42892c76d0ed64172891c7610ec64172890c88f10c9447e16e83371b0144762418485002600f288dc1450305446600b8013002a255a88bc2dd066e43da146c5bf0519445616e833720a9444e030814322230b1c309510f8c7e18f401c510d9ade034c02f81ce98ef1a2c0f98c76a217145c24351098ee61dd482e5107991e042a714ce290aa2161a882c3e91029428e2f290a2a2070d54880c181020d43fe17182e1128d43f61498098a1f70d5c20d841d057a051c03250f981a20c3287bc1eb064543d63e6858b065216545728ac3155e43ce16e902301d2396c64e8c69182943c6022885ca1df1f342c5832f15ca062c52547ab8f561e7c13c50ed87660ec403250eb83ae408a874c4fb00c9439e2db85b30242131403250e58f861bac4c78eb8a1c715542ab890ea1c30d1c1a280469b8f0eb46e350df8d7243761a287d6a1b70cdc16e8fd882c3186c0b08610a1b33ee40f1803aa1af1d3469b8cbca1ab1fbc3f5872919d5391e3458e470d19434e4ba8973125621e41b286d0a1a3090400a50cf8f8e06fc1dd83109ddb189c77650cd8d221a2c34b8486a1971ea430a50c987460e8403250c78d2e31da862c7f321870ebc1d680649f9f20b47e750c18f861dcc40a85230d2122562f68894a17f0f4c18f50bd84720e0a77bc75b0eba004a1dcc3b90c82190c47f43b98dc61ba414e875b1ded016e02d83b89fa7016c7e9435180b60d427ecc05b1fb13f7e02d8fde9f9f016c7e74fdb80b63f6a4aec05b12b9003602d800c99d7016c6754b3780b62cda025c05b00952f8e02d8be2805b016c0164d3980b634e26e4c05b1b91095602d82549337016c4cd4d7b80b635ea762c05b1d8931fe02d8c7e9d5f016c7574eb380b63aca70ec05b1c39389602d8e249c37016c70d401580b60052009c05b0025005e02d80169c53016c714473380b61cca67dc05b19f5372e02d8dca92cf016c4b34c9180b63242602c05b1809320e02d8c8292c3016c4b04bc980b62f22642c05b19092d5e02d8b5696f3016c5bc4b8b80b62e2a023c05b008d012602d804896fb016c5be406580b601925a9c05b16a51c7e02d871e96ab016c5aa4263836a2e3c13182fca1771a743b0847b0d1d42e602d8e870026005c00a803d0d1d3fee3108ffaa16f0d0c72d50b58c6e18e44a44ef380b6005c77949ef80b607244f7866909f63f627eec58b15e113d630a861909ea0b1a5fec83317f93eb602d8fdc8f271e4c7d64ef780b6005c77b504180b60c8c34690410d1542ce29090b18a9e16f45db85b30282418a6e6c16d1b9942be1748019173a0cec05489c8a15b1ba4371829d048d) (q (ReplayFast.packedGroup 6 0x4986567858915e1497692b85d7248e48f41f9829f054602241fd865907964974930922b0d22490c92287ff12ea21443e68e2d0d62497a930c5df24ad497691e8ce124ba0fea92fd1f11551497632c924707e6496e90f8d40a4b30b748028322a4af491c91e83f301123144670921f0b6549565938b1915962bb458892539f4611a46778cc4a4a32a743788a9ea49f2c743788b22a47b178c91e524d95a22af4925c591148949265558aa71562369c55a5247810e31448f4524595ba2a8458c8aed16222a2416885491c63189c7188fa2a48748245704bab97562632920cab3247f3e8c558523d87f6198432c8ce107e248ec3e385550aae00ec01b803924720c8c2dc91e30256018409f813b08b63d5c18886b1020a0d7291dc7c90b6e16cc05a923998a210d4041523795e22b3c2c78b26a46b0b74187523396162a9452b8a730656272a918c5f1002e004c70a522f81de11fc01e522b893e10cc2435221816203ca8cfcb1b23271d345894809878209e21fdd1930fd620a41fd83c32326467c3f588090bae48846708447245e468c8cf87eb1012175c8f485df0bc248ac9045193a4420fec670922f2325489e2f08016a3270fa491382e5246215548c9523188be1a843228d3d0aae438c4a58fa7128d48be67083fb2442489c1e186b308be155421c85bb245b0df43e45227878647a41e99226a457005c0098945121626ac00f52298072252401d89451216007c19183291f75489e91385e12069489e1e18b650b6615542a789e1244b253c911c9490b164462910c3fb0786338490f85bb02520df48c98080a3e72c745918e0915e22c545678915172a369a8f8c58b235f165455f43fda3e238243ff897510a21f348d743fb99c20fec1fe51ed85ba31e21fec3c323d247b41f983fd07fe27848d443fda4220f0c2dd87c70aaa155c01c803b07fa0c8a8f6c3c316a20ffc8f64b518bee16cc4f0c5550aae020a1ffc0170026278423043fb87fe2d4463f83fb0fe5449e41787b496a30f0c670921f0b760ffc042921316a21a8405b8c2b9e221fca5a8c0850786338490f85bb07fe16cc61591e32426175c14a829f054648441e5844723e6468c89385df1aba48243ff897512322d642c58b0716322d4458f520995e2162c59351dd827e418a893c4472346482c35291270d221f147fb87f31aea272419491f123ba2d628f9c82d0f6930ae40487ea87ff0f0c670921f0b7616cc61583db23e50ff61ff83fca3c702ac8f151278b0602c489351f38786487c2dd85b30bc6021490985d7053e0a8c1e5844723e61a846ae92010ffe25d448c9209243947ce1e185bb242612a42d985d72422482c1e584471076469430d813b030604ac83180ab02120d0c35e86910c3a48228c9c4390f9130ae042921309520a541519211088e1ed434e86b70d6647dc1e588091856175c8c98abb23e60b743ff85df0c12069c4ba88510f9a0ca4910810b139202ac6b75221816203cc8f1810ca43f15542ab808087fb0ff430d521d96122c6c5a88b20a43732343f1521988962c7a90bcadf0b162bba90acac70b2a2b62704ce091651464e6158d5d1c5a46843e6895312a2245c5de87fd232646f455c521388be118c00d89e0a423129c2798462a41f162c56c520d80c2018c1e2520b893e10cc22f5209991a2aec3ff89751232193c5575207959a48162c78aeea4030f6c55d51ff959e47ae2c78af0a32332348ff8b0899c3464400e8ce123d618e43309201240a0054093816d0b723144262824508b61b9434b86a90efd4816175829f240708fc0d2520187d60fb400a51eb99c246441e191eb02da479a8ffcb1b0dde2c828fecaed0b1a294a8f7c7c30fe60dcc2dd51eb8b72049c8f3c3e500293cee41d861099c3007400c8ce10f86196423083c300c23cec2d94ce1a32247ac25391ef0cc2479c62891f919c200528fdc599147d47e6151829b0dc9479e8f391f902da005460a829b05ce06928fcc5b90236005460a829b034a1f1c2d951efa32247ac24f801d088e11841e191e900c2479c0d38019002a04ac15185b90dc6175c8f78e211aba0f2c1ed8abb0ffe25d448c8653155d47de41c87b4a3eb175c3298915177a1ffc8bdd17b15c130ae6158b26a3e735742eb85df23e6194c48a8bbd0ffe2aea8f9cad515ca2c2c2c58c2aa3e324545b08bbd12b21ffc3e68b26a3df006409591ed8bc616e28f5c01d08be116c31c866100c213b48f3d1e723d305b40b285b8a3cf006400a8c1502560a6c2dd87c7034947961f883ef0029478e09e812aa3c32ef47d151c985a230f28dfca8314fa2a146d38a78a32346440448087003a46fc31c8661239212f428e85150a3e3d5c8f083f30c22101430951e1928218448efc82523b147762c58ab6a3b70c2c1888339212d47665548ab723af162c55540dd81ba2c7a8eac1090216050c06b51d38c4e19ca8e8cadb0a922baa8e7cad90c4e2b5a8e4d1910bc247228e6cbc90fe5472e876833506154726043801d003247142dc45b5803a00642a785b50256018422d91c7893e15fa8e2c12b00c204ec22d91c3894e184a8dfd191010e0f0c00c801d08c2018409591bea38317dc2dc51bf8bc216e28decd5d236d46ee5818ae516022b0c8dcc469198946de3298e07150a06cc53551af96322c1c7028b24a35b1bd47424c2b96322c1c5888b251f46) (ReplayFast.packedGroup 6 0x1ac435485e30b9205b42eb83cb258a48f495592750b161f348bd8e2d24d249ec1ed85f100294b162cf8d40a52f0b841718e14a403020494b430786f60c1c00d855524014b0e955926124d21624548802f14f14abe56c92af15c14ac692a92b12566499c960cd19257f2a1c6908a84a57b49d48ff92b324d200bc53d92bb8b1229e295cc31106160ce406952b795ba2bb495ac58915954ace5498a910b122a52956d255255a034c19c830b256225fc93352b192c62ef4930921523e24abe7d18ad6a55b48d418883290f9a254c4a88bd9177a25fc58d8b131f462ca2953c14b029a0c4294ec3372469472e8df8a8699d32c6c5668aef1626369c59048099a8616f2183c8590cc219641bd84f9171a3d5c254849f094e1a5c35886a9253a172427c880902960194183909701ae0364054818119d1425e16e91ca860f20ec30c815f212e0fcc14f829b052a09e41e08307019a449e0d2808090131ddc27c85cb00ca20241ed83dd224e1f1c2d292a6a24f0f6c89352ab95262b840178a7aa55316642c58a46a54f0fd429490a7141200bc8974809907618640af818307e64a8c14d829510114a7627c8f572539422e412908aa54b47f456e529d92824a72951c33924694a761ef91d8a24f449c8d287c8a3d3149c00b485990b20dec8f485a11c5605b427c85451fee007470c80169be708ec00a86431be54a6e0b4816500fe0ba405c5299872629da51cc61f147144ce1519132a4fb43b47f552238b0a418c2de5201886a0fea8fac0b70255469617382e901050ffe8c883fea24f3c0c628801307f70fec2de4f03810e059462885bc99eb2c1c5928a39163d21661bd85c910b13386160912690b30dec27c84630a8a48441e1844719c247a40b692270bae16fc1e583fd0d661a849008d5d19ea2c8490e8859162533d68c88cf487fb175c1e58f0316122c6c5948b25234a188434e86b7162629c486b83fd03f647d2781c2950546175c2df83cb0bbe18043da919123461f847819208a3d30dec1e1854500360fec2aa85bc99eb0f2c6ae8cf4a3332b7c577858b164933d63f0896912c624645de8e090c9e4662670c01b07f615542f185bc87ff245c5ec87e124390fee0a0816502550dc678c83ad075e0dc403284ed0dd10dee1fd91e90cb247e41ff8ce106f6488c0b6928d19ea1a5c35686a908aa020c3bf929d250e16ac94d4cf5a44605b41ff83fb23d219648fc928d06f6338493b929d0a4e005c49b8cf52529488e1fd91e90cb247e433083ff19c2402c5b292992526253c0418039007a13147ab8ef30b0a49f21bdd1e90cb20ffc1fd922310164a7437285ab06f6310a911c3ff07da0fec8f4865923f21984670900b16ca4a644a78083007200f42628bb71eae488a950cfad06214a6e9468e14a3d30ffc1fd8ce1078647a47fa929925364a744058527002e117c041929f0bbe4a1a94fc6b30d421dfa94ec6e30dce1f0c1bf85baa5370a8c5998080a53316cc2dc87c306fe1ba294ac0130ab148c64b987fc99eb1a9c67a43ff87f60ffc32c91f919c24a540b68e19002e491c356816d0026005c9189286a52f004c77985f325114a561fd83ff0cb247e4670900b248e127c35692931bea00e42c292869beb155c6fa8012a527059403f85570b6d491e93b924708b5495e2d985b724ee04ac25392198276184a1ffcce107fe0fea855cb07164e2c9490c8b1087ff0f0c8f48e2b07fe27842d98e190a4e3fdc03190aa87ff0f0c1ff80170b7611843e1924780c642b2715c2a31c5642aa2acc0831292163c2ef911887f733841fd85590cb2491c35692771fea495a948ccef1f45495e17283d30f9215544a6524799c20fec330855924ae491c9489293251a489c9435293a5222d949478555250d4a462a785df251f2d9491c85b2a4af022414d8295243e31447fa85bb01020dcc090845724ad4a36009851f1feb155c7fa5281a502255a945c54f250f252493fc94f24fb162c4ab515595422c645928b1f22aa2a2293ccfa315360b441c9852d202d49b66db8ada9f070b447c1523d92a625445ec8bbd0ffe41ae552926d165116465658aed0b22294a2acc559130e15641ed923d248e0fec32c8ce1079649e493d927d24fe4a1c83586b124aa4a262f0801700263dee7bd9118a0d71784835912f005e429a943c5e1250b1df4819527f87f6156493c8ce1248e49ec32c86a924fe15542ab928392ae2524940c58f126d49fe93b83db248e1f2417485bb02560184913845aa4fb1784894527b87b648c62a79230a4f3156467092790f8e15542ab8949129e00ec01c83230b320cfc488527987f61964670923a9bc747c46f14405880a1842937d26f154549869308ae09d8f3b1c546527789da10d422d522f8b0248bc4a0527595422c9c0178a88a4e7254c4a88bd9177a1ff4552926d963a2c8c8aa8a8ca47b0f7c2acd24707f61964670923d07e6022490f8c510ab21fcc2dd813f1e5f3cbc095525d95422a24168836aa4af09e40324559a4ae175c923923d07e60a7c1fd86610796497435386950d5e1ab42ef855924d949c65518b2924df00bc545526d95524984934926b8b122a9a934ca95005e29f22accb9d06760b7406d830b071a1564933cadf24c72bbc2c48acc8ab32aa493087ff12ea25cc47e8bd90fca1f8c2ac92630de24996563858915d1498e57591b30af1))))) (q (q (q (ReplayFast.packedGroup 6 0x16da8fad1f50a8a02d418384610786482403085b30b761af46a193038bc2177c02552fb815200e28fac545060e4be42f08c510b7611848fa846100c24c0a05bc0b725f61f0c2ab854508c248441e1806100c61b8c37490ad26464c962f29308a64704ac86885270b714bee2a292fb0bca4bdc2db84a7168d4bee05a80b72646151418392fb0bc2177c99286bd1f4e4ca43e283c3263216ea994cfa707864c9e371829d0dd14c9690480b6a64715142f192f89f4f004c8239037002a3e9c8974d1b8026411c81b80151216346c00f41b983720692704c0850efe3822990c0850efd4c763b882370dc928e65838b25162228e458f515985d245627d8c6ff202d25c66cf863b1bbe3ec42fc880512e21b9414c9032a41318ec6ef854508c20f0c03186e91e4a434485640b7816a0c1c2239191016e153c2ab854508c2117c90883c324160184031931d0d4a357498485d70bc6482298fc15b02554c762ab854f0f8e1f0c35e93090bc617942f09285243e38840f78e231b2a0752025d31900954c6e59a9016a633079c18f832706864882986c815262e16ca05bd30d0a8a02da974c44b156902de230845f0786018435285b30b7602dc7055209a34648248e587fb12ea24645ac864f25d1268e2a489a2a61b02d4183930ca62f1484628530d8d7a151423083c300c216ec7929303a0c6350c981440b861e0c44906840b0812186a0b3c82d012902d605a81670f861514230845f0786018c37186e91bfa42b43ad930d21a14c561c9836ca627190c86886e482cf15140b353118c8608ec3744e09823604947048064a61f058c0928327033a01fa8afc327063e457c01c4167816a0c1c0b3530d8bca46525b6cb6d17654bd62c187c901de190c01c4ef78b664c142dd4ce79ece1b043ab8ce682cf11841e1806100c616cc2dd81671c16350c8318ef70dce3ae419351939046203a704ce8f00fd348e8f18310816b0c1c22392f5016a1f1c2a785570a8a118422f921107861a7435b8cb51a4536563e38327063e0ce40594d2380c24c242eb8d950bca17849858d23156e2524779833f03da03cc1934d238652382460488391f82464c691530b86420c7c01c81ed20b936562f285e11b294c262dc8b4702554c1e1a5810a816b151497c845f08c20f0c2dd80611c161a7466d80b50f9145ee8bd8b26a60b059c8f153038f9219ec19353019c120ca41898e2ca327104c15d905d064138263e68ab3155e254c4a88917177a381c8c987fa9b2b35748978e0916c225ac5948b1d1616468455d8cb1066a20e415d8d94a5ff291c2c78a428097004c0258e87064d4bf65858b1d1652382459a8d56a5f7151497cc3c30b654bde7b3845d09f216ca97ac3070bc63e5a979c1b315154bc615d87b4a5b7004c09551f580c247d295fcaaf1aae2aca8e5d1cb0e861d045865227961e2b245758c47162d472e587874d162d0dee8e58d15257d0c1e183837b23d310e4781c5551a790df62f0852886f70dec27c837d1e0619643308f569e0715141bd485985be4b6a1fec6a70d6611721bec85907fa1984183855523d23c0c21c843506f613e42e580650f920df41b785bd244e0a6c14a8278a5df162457652ed95b21664527522d8de22ad2770c3e505ca3b821fec30710b20ff48f4c439086a155437491f916660dfc2de816d23d10ff61bd85c9060e21642aa8f0306f613e42319211087210d422383fd245933d65838b190c4233d2916c55524594bae56a8ae525d3162c58352e78c9e2d8448b896b12761e245908d57162d0ff61fe83eb0bee005a972c23d0dd148b691685bca5c714a400b43fd82da17841fe8016a5c31aac35b845c9e0705b478152df8f920bb41758e149d373a6c57252dd8cb21f2296dc2eb03a14b6658c8acb16222c7c5768b251a4234546d352d78be64b345be880ca59f17dc3b78dd8a59b17cc4a052a185be4a8242cc37b060e13e42a28b8d0cb2198434b86b10d5221642e5806525aa4b3c3e38557259a3eb495c52d5a3f208f4969c6e50dd24b46265877ea59f01f4966c3cb07a6285c55b8e2d0f9a25445de91d7255d38660b4905c9be72d5c1d68ec490b30fa4183c37b09f2216432c8661060e47e470c8f571be5386600e83fb1c3205b400b4df39be60c1c42c865923f20dec27c92cd0b4a2e3437186e90d2e1aa43bf89e104764b12966c37b1be60c1c42c865923f22e3424f86970d621aa495692cca4d3162c93452cd92823504965d2ab24ea4b262c592c7a4d22bc2956c5a10dc6149c3bf4df3860e216432c866106f613e495683fb1eae37ca956c5a110161b8a6f9c30710b219641bd84f9255a0fec2e580651be6155c2d286e904764a1a6f9cdf300c94b0e5508d1915114b060098a010b1a253a6f9d1f907e237cc3e491a505d248921fdc55507f54ab6183837b0a9e49ec1fdc01b099a0fea93dcb8d247b127c4a0430790b20dec183923d08aa49ec95686a70d5e177c3008c0f25854ac64158c82a55b49ec42c923d08aa0c1c1bd866125824b1c2e4801b0b7e0f2c96492ad25614b260b685e10c0217fc8998016a55b16fc16e92a725594b1e2ef8306a58349ec42c923d08aa10cc1bd83070cb21a4c34c92c1257a167c66c52c58b960192960c16d0be2305400b82a30d2149ee2f18306a4a34b0492887e0a47b0c1c1bd88590cc2196427c8b8d1eae) (q (ReplayFast.packedGroup 6 0x1ac499e9358a6b748b43f25359a4f6425c9a4535586264c761a592a4a5932424549527ba5924aaa916d299151d3be64048ce8882b08dc05a86610cb20c1c2f18b8d24f6129c35886a9082a178c47a8ab68dbf039482e441589f2172c03285e3082a20442df92170b96178c41286df10123be45f9c9691c5a2fca404c7e1245a2aca36fd31d059609e411d8f531df220548af86df0f8e45644044ef985ba35042ab92b8882b178c20a881091eb422c952441589f2172c0328269071a178c2df8447104a0f0420a8d410a8e1f1c40a92010ef627840d281d71a224a8c05d88f512462acc55a8209156123d647a8bd90ada1f9456f44158dd216946a04237816a3be411b87eb0fe61054418927725ff2adc977925ea3bb418c08351c59522163c54a5153882e1fea20ac49f0d6211643548ceb1792477493a92ab082a2d1e2da89098b162a522dac02f14ed10567ee92aa846f02d420a86930d561aa45a38307046e177c2da48d585ba396c80f45b588b6018493b854f0b6a16e48318d430b0e0c9c244808903e9219e3a68627198a32f43fd80350516143c0ac8867121223542ee83d1188a297c0208a7881fb0c7c07e83268fe34bfc3f88593157d102e2dc9153025508de05a84150d52116c27992771df21a4c3558b47046e198432c83070816460c8e288390c22175c2f0926126aa2a84537925526af0104544535590724d4c15d91f708361cf41948c08a6a700549a8c013250147169309277156e38b48e285d718124c3e9878ab28817102c8f185b90bc24d3416e8335269e0aec8fb903b1c464bec192534f9d0e4174192534da4be2ada9a0c33925494c3e3a68ab088170b7420552ef8a9e177c2d9526d8de21e2291dc83b0bbe18428edcce923e249b28e2c5b9238a454e2ab85b29a034bbc56e49bf8a9e129c24f85df0c2616140bf90630b6d10565a382371df202d432c8307082a454c8ed86c30a9e34047ff82e705d226fc987923aa3b7153c32c830723b634060778d010071476e9a08eb3250a469419351c78b2a2b3a8a9c54f0bbe471a20ac0b5060e198477c8237168e476c20a869922a54d2e54e8cbd1535454e245877724ee116c03084f323b24d2c831837d22a63e442dd534b89e649dc765801106fa3a1a9a4cf8915554d1e2ab9328a68b2a7c0178a86a3131bc46db8d210e821e243c3813709c246229a1ca9d005e2a1220ac0b5060e19643308ef9046e2d1c8ed8414a2c702c401c5095a12a2a1a20ad34508b613cc03092770d86458c9a0934317a24a1475a85e10642105430953459076116c279806124ee1b0c9a19163a0c616e42f0922b250a07cc8b192010b754d0e9a092850bc218429a0cd6d03e602041748326a3b73be45a380b50cc20c1c25386b108b2476c84b92caa3b720ec308861b0bc24b2c8ed814502c24a8c07d8339019a0c9401d929583da3a1a5a3c237016a4a54354808718a2116c2798b46979f153c5e74b478bca2d1c2dc5295846e3be494a533982d6058c2dc5295810e314494a934308b53ade75b8ae0a52b129c99c84a7010e31449a05247802637f694a8936846f02d411b86a90cb249dc22d92470dc61ba46fe84f30eb64cec868534389e64ce49a0c83b267717942dc815b0c2d4c3e04085589f3b132c7ce528b856609e292bc2e3259547d62ab928a9f37434489342379df202d432c8237264608dc05a8659060e377c93b924723ea1ba41738d6d261e05ac2dc4ea189963e6a20bcea115690ec616e8337061508de1d88ef9016a198425386b108b24cec84b92750d6211643309097255608dc2ef92c8846f129c99c8459093e198418391951282184c0bf841700ca09e411b823b1bea020c7c89256a67720ec30d86110bca177c96591db85ba476a99bc26f078d4c8e93b845b248e1b8c374932700c2006499180870efd47762ef854f0b6e47742c24e098a9e021c70485f50b6d0ec605a8659060e4cdc1d88697268243b416e833509da0c7c33f86e287634cdc05a8659060e4cec36183b12683460c22d5153867a004c0f38ecb056e03848a9533fa352179470485b6876343b41d882dd09da1ba4856819d19354cee77c9337016a127c358845921da4aac93a933b267b177c4a0533b8d62116487692c89d6b3ad417382e911d600bc48951a9899646a2893c6e52076449c3bf4f918f8e4c2c7c89328a67317947b75337a41a3be441d80b508b60f043308659060e129c8ca861b0bca17840a283c502c209a495183390dca03ec81d8324a66b0da4999c15502294ca63e383271d0e4ca401d4f2f902a4c5c2dc4ef99e5e17e477c854f0aae4ccc253861302ee4a969528d11a5523442119c36d06d60a1c119533388b649dc03084f326494cc61638616a38711a433b4ef99e5e17e42db8ef902b6470c93b532f85d24cb619e89e49ba304fc6e84f2f816a198432c83070bc63cbc3e38557102a48048e285b90a4240ec82e83269e5f178c05a86590b6616dc93b84a70c2604ec79753298f8e07b419352018f8e388c90f4df9829237e28fad277248e4c9c00a40b78bee480205ac54523ea155c90883c308c2018499280b723ea0f0c2a2855708c2018409585b90fd6482c3f987c7016a0c1c41885e11aea4ca435e932b866e4c2a994c54f0aae1f0c904903b1b2948268198e2113b947d62a291f51e4a3d9c25385e5168e) (ReplayFast.packedGroup 6 0x225499585570f8e1f0c9159225270e153c2f086130c22465c41d522b8102020c03f9284912b1a041e180b5060e178c44a882510212dde41c86108d03155c2a78b770d2e4d845bb86810d2e116c27992770d2619842ab854f0f8e02d41838fe121824bac91d922b0bc2184c8cbc1812549463e8c787c70f8616e42948379232d463e3e387c30cfe149c0d2917786f216e2860c7c70f863cbc8bb8da52182480a340c5570d2e153c9b080b50fe61a5c22d84f324ee1a4c33085570f8e1f0c1838fe122ee4bac91585e10b720de40d286810cfe0df28bbc7c70f864e041c581a50b5a19fc40a4b778cc2155c2a78b77231e45dc9b0c94f126e16244ab5177816a49dc975845b09e6018c030854f09161f1c3e18d95060e45dc900d361079220e430885e124014d8697587c70f860e146d285ad240618443cc837ca2ef49dc05a8fe125d6365422d84f300c601842a7848b0f8e0c1c36190c50bc20df430891b10e7a20941e483830452497c5928acb15da2c4458f8b190c4e369c3789176a50724ac368518f96ee116c279854f091649dc33085570f8602d47e7825d25d61b0c9b9877706fa4a0c862c7c70f864d825bbc0b508b243142a78557250e1aa422c86b10f8e198432c8d95016a0c1c9c9918f0bc217942d68b770029463e25387c7016a0c1c3098611231e10440bf936ca72b08e403253938a9e1f1c2f18811102a209439e93931fc216e4090806504720e0c0d2838d03ae466455b8e2d0f9a254c4ac8bd9124e2acc6db91d3161d4e4e3e393170b624e46122838aa7070b7c96e5371955e1bd4559536f8b1e44629b6d0bd00c9365605a83071b2a13e42a28b8d1f5a2fb4094936ea6c300540f092029b2b02d4183936d26c2118422f92112416018c6ca86b30d721a849b84f2f824e17e479753719fea30cc16f823725d64dac7f0877706fa3e9c11f8383073e0b340f682a4a44b18fc0438085024e1df41c5819d0d2136569b0845f1b2a11840318061016a30cc908830726da3fd416f92eb244a4dc49c1839f07064e440408248a7230b7c1cf83831fea065c80653838d3a20ec8ca85e1129a0b7c31f9382a6e3178c30888251129489605a830726da4bac9778ff51bbe3f847d99224a52b381c59a8cb0a40300549018e2305261ed26cad36108c2018c05a845f060e4db47fa82df25de4bac90086b726564a546ca87c30c8a16cc0d085e126160c9c19c9338a52b0b7c0e78a1b032e0e0c184831e9b2b02d4183936d26c21184900921100c2482c97592ef1fea0b7c6ca85b30bc24a1c00a81ed240536567fa82df257236547f6500799ca22aa6cad2ef05be4a542d690071b294a5697585b90c220de43cc81a506fa4a52995cfe1250d480605a830726da4bac9b0845f0952118403180611866482c9088ff505be111c35e920126d63f843bb837d26554bae09385e50b7148069778ff51866178c2d985b90c2618443e18127104a20540c19371240206ec90f8b510ef548066ae9191069e1cf43e19201059208740eb92eb0c9e24545ca8a3516224e3e56b938d8b162b9a9c5cad5270b162c5725371a59e4c9c7f09224a6c302d4183936d0cb219849b886a70d2a1ab47ab84f326c14e061bc823f1e5e47049c053619fea08dc9b98d3d25de122c11b877706fa3fd416f93850bca4d829c4d21f04914e1611b92ef09161ddc1be8ff505be16e430881270f9e4c2a68acd151b6d4dc633080b5060e4db47fa8c3305be4dc434b845b00c213cc8068895247548ae2a786610cb248ac9c3523b8cc239fc41d8659016a3fd491d8611267617849159385270e1f22901d20300294e1e904920125094e169939034a70317e400a48958bc622542dc9099024e40d29b8c0b505be0c1c9b693711fea1984354845b00c213cc32c92ef270217842f292832707005411f838b0b5a1f229c0d2ef09163fd480685b30b72184c308812703061e641be92a301f64d1a9bfcac50b1e2b9a806c2df073e2404806537b8eb2461a9b8c0b51866198432c830726da3fd416f936f0d86116c645806109e6469c1c6937b26e14dce7f0808326f94dc641d923b0c22175c2f0926126fa472c3fd897512e624945ec8ce926e636dc9b8537d8dc64c9c3bf537b816a0c1c9b68ff526de116c03084f3060e4db4361866105be322c2f185b90c26049c0c1901901f63ffa9bccb2526ef2b7c9bac59515994dce5648b1f0b1e2baa9b8d21516314dbe33082df08b23eb45f6812125714db616f84ed07863eb4330838317da4a840948779047a08e491c5339a67203ca9b5c081010601fc7d3536988962a629b3c02f15014d960f9831ea6bf4bec7f240b5816a261c05a930908c201841e192110a8a0c1c9b1841506424ce483185b90b7617842ab930aa64720a43f54d0fa64e3e746875309816a1ab434a86a70cc219649af83071eae2e349919308a6c71f3c1a38160a61313cc3569277171a196403084150f92105435386950eee1ab42a7855709160df4984932526c34c2c994834701654d7e183823701694d7636e87c8a46b0b7419d92350f92066c4e44ed186220c2c1a980d2882b1f1c2dd8f251a8508de40e8ed0816b08dc2e48237016a105434b8b8c882b08dc05a84150d522e329acccbd1631105620a823709f202d49ac8b8d0cc21ac493a9097156d4d6620a8237016a2e3427c8661093e))) (q (ReplayFast.packedGroup 6 0x464e7f085af224d3fb68c987c51a8e3fd47f64d478f8a16bc6a3519387861e121dcc79d0bae2dfc04580b5060e21641dc92e100c2018c2768ff51e4a252401d80390102020c6ac87cd12a22ef45b6cb6d1b371f141934b6da6f6461c897873d0ff521661758d9a87731e745bf808b016a0c1c1dc87c507060e146e682430252252470a92888773117405b86c10f3a2dfc04580b51b2a0c1c22383b90eb221648c98b6c8773175c22383b909da16bc1c2838705da08f45b68065241705fc7e040b78f3a2dfc22e808b016a0c1c32c86611f3a02dc355920b25f31e1427685e31fe71e142d791271f3a175c1ba838b047a090c032814924763fcc946523b9292243c00f89471ab21d0c604437585da0dd403dc08100f5482e91d867f8bc615662eb937d0b5e0e141768949003e251c6ac867e816f198432c879d16fe022c05a8d95060e482c05b86a90ab248ee17582451b4a06922acc5e30bae0ee42d78385070e0bb4121807f0ab224da1dccff51e4a1b8c1dc89491226251c39e918ea41719645bf808b016a02dc35492770f0b16ec1bc86e8816f198432c879d16fe11740458d95016a0c1c7ce80b726fa16bc3c2912785d64e427f9c16b017102de2fc8859016e0bac91d48598bf20bb40948f5125191e765bf845d011602d4183844716ca16cc2db90e7218213b42658127047a482c74c879d25c23fcc1c182eb129202046ac88589fe708f40938b6516e609cc7f991270c864daa7f9c127259a012a42ccff31a351e769058d9516fe02d404590e7047a16dc09385b30996117418384470d7a4be41c18c3b10b21e7413c52f996ca2dcc1d0827316da190c91dce251c4600525b6c9491226242c48788ff1eee06cc5b6520b811616cc90586b124ed482e05a8b7f0116439c11e86590dca19842d984cb08ba482c13c879d052e1dfc76a82caa4172dfc05a808b16e6310a5bfd303016a3f3c04580b525f239dc792920b05d60c1c9c9930327324b84279806324761adc5bf8d95016a022c97c8e770b7604842eb845d060e111c1c683c905864cac977939b107247dc39e8c09065210840c087f0a7372c2c58e929516514e6691d8d95016a022c97c8e771e4a4c0c22e920b05d60c1c9cc83831b4a262c0d185e124054e66223838d27362abc9cc8b19252a2c929cdce770b76048479282eb0742019400c85e10936102498552f9a476022c97c53999eee254c48b8d5d155e46dc4c18652a60702d4045830708ba48ec90592f91cee16ec79286bd05d64c0a9cbc1e3063e08640d2539387064e1e11f85e100294e068e587faa6db1d9c41192f096ff022c1838b7ea6572c645929295160d4c3657092f38b32295a942cae90b1e2b1a91dc0b501161964814920aa45316cc2db84ed02420192912ce2d1811482e22e808b016a0c1c94785d71cee3fd44a4890f128a35642f1894724031d346044d59807200ec6ac51f5824e0e2a673c69d0d3e339a860c08b016a430487347858bae1e148d8c2ed0f911e164a48913003e251c47f8785231f0cb4604445d8116117405a89fd8c7634f233fc7851811117604589fd016a19fc34e92f71ece3c946ca869f1fea46c422e806303aa463a8d8c4471292244c485894511fe18840d9832d1fe6194a8caccd70e82368a44ac5230a4e1a4233fc9fd011602d46ca844708c2117c1e1920b00c61a947fa8f250b6607542eb867f112a463e2f0918b85d645de31f9203218b07bc00a48959216007c4a289ab128d19fe2fb867f0f8a225233fd2290c7e480c33f9208a1830eb43f94f2f847206925bfc5e3261927f634b80b50116196434992771fea3c942d988950f920bac91548958f920bac05b408b816a0c1c3e38557112a0f0c0458fe11fd9022e045932316fe155c44a808b03c2117c359936b0eee11840318d950d720754030920b078648443e380b5060e4bac1be89fd1f4e0f2411f8837071616b48ca4b7f81160c1c11b48958116155c2a780b50d5a49dc44a8fe126c1225604593230f86022c3308f5709e6018c030854f03c21ab424592770d4e02d46ca8307059208dc3bb889493fb1f1c3e183851b4a16b48d89202912b1f1c3e192eb06fa0054901823f1b4a0e2c1e485ad13f91a063788b7f1b6d0b262ab87c71fd9078634a86a108bd022e05a81e11f9e02d40f087f30fd6225434083c30aae1f0c04586e30dd24dcc40291768117225434086bd016a482c1e192110aae1f1c6ca8307088e48a4164877725d60df4862801501160854776c20b05490b2612e81e1860e02d434081e108c2018c6ca845f0d6e0754030920b078648448fa92eb0591260e9798a7085931f1c3e1920083c32254340845f0952482c1e192110aae1f0c6ca80b5060e1af4164936b26e61ddc975837d1f4e431411f81e1042a0a92164c54f0786155c995846100c6018479789711306431404485f71022184c412818307920b246d283430439260e3e3808b0706178c1e488250c2125c62ab87c70a8e2524489803b0072438c4c1894523163bb244ac68108c2018c90583c32422117c2ab87c7016a3654183869d0d4a075444a87f3074a25c48608fe10076457a860d2eb0aae1f0c91593870bc2463a4b8c46100c6365422f86a503aa482c1e18557016a0c1c4b890c112992256340846100c6365422f86a503aa1a7490583c32422155c2a780b5060e) (q (ReplayFast.packedGroup 6 0x1acc231497f9592165456d467f85322db222ec2dd1b1d093604585c90499115e16e92b8862b2b142ca8ad6849b115c2eb808b0b7e111c2f185df062a09348d18cf525fa162c5748aeb13562b92126c08b0bbe178c18a84f90b9601943018601049a491422b85d7060e115495b867f08ba1a6495e9349056643b420f445da4c21b0c8e58c0905620ca42109348862b022c27c85cb00ca180c2ff8601049a491422b85bf060e111c15a87b50e7a11742f185df0bca175c8cc92fd0ff625cc5ec92bf0fca0e3418a467f811613e42e580650b460c1c1728bac88bb0934922808b0c0217fc27c85cb00ca0ad43da8763053a115c2f185df0c06175c2df83070cc21154355827908ba26fc8cc8d5512c625fa22ec08b09f2172c032824d248a0ad430085ff0f6a0a7433082790d5611543b1873d08ae178c2ef85d721820e9c22e923688af093421c808b0b424c9c922424d81160c1c05a84f90b3e175c230845b25ba1aa434b82ed05d63fb2107c2eb04720e2a045c08b0036155421a8439049a083c2d94377868e4ce2126c7f30b763c943e483771e21083e1078307046e19fc7cd808b086a10e405b820f060e491421a85550036111c126921108ae1ae435085d70b763bdc9458abb270248d48f44457810a3d9a126d245087210d42aa801d0036115422b8089058e1abc2ef869524c24a7c2eb938112ea24943bb85bb1c16017c12682cd054a075c8da934b1a8200bc8df529f8b764a2e41b8e0b0276186a924c5270ef949162f085e5002d48ee9248ab2a4531a84647521da18200740e886bf08a62cd2909cadb15d61634528517785be0e7c1a69176a3d346444ba8919155e47a47008a84a3d3380473c8a6aa2ef0e0c148841aa1972ba471b8ad8a183198422b8b35a1922cd403250bd8576107a7cdc08b041e19fc21a85550bca1acc3538f67a42616ea776ce37157e165c5234e378b121634521420f811610d42aa820f0b6538167888d229c072abc7028ab89857432c309420f811610d42aa801b0cfe083c2dd8f25185535565de8b7f24c126fe41c85e10bca005c15d85df0bae0c5421090ed065249844df8c09242a1d349bf49bf954249149ab8a6e841f178c04584350aaa16ec33f801b1c1604ec0308439016e3bdc7928307041e35544df883b1c06129c30d4e039076346e2f09138937f006c705813b00be3c4400e8e030d8a073c4df8d1a9c07178400b82b7067a10626aac307011619fc21a8439016e083c2aa85bb0036382c09d805f1e4a3c4477b85d7003a111c18a8d550d3a1adc55d81cf26022ada6aac307011619fc2aa8435087202dc2dd801b1c16083c0308462862b20e42f0841f0576005a107c01d003610d42aa85bb1c16017c126813b00c23c947888455062a083c34c92ef19b24b2a68dd3552595083e3bb86c30bc2005c163820f1076186a107c2b70832083c152431588aa007400d84350aaa16ec705805f049a04ec7928f110bc2005c18a92fe96ff4c3c3fd43158576107c20c8799054a0c5496e4b7394f606cc530499796322c1c58f86ef132d2db61498278932f2c645838b1f132e380259ac2352515252e11a8eed04f11e160d98a6e8cff47a404545198a32149c3da445f8b162b8222ed2250ff62c645658b1107732bb44ba8627124a311205bc5551e4a3e7499380168117022c05a80b70b6611741e140b7816e4c8c05a878501160ee473b85bb06ee048405b8d9508be4b7433f481b900a2b6233fc46100c60f2440f8ba288bf02d404580b70f0a0ee473b85bb06ee0c1c1c6867f16e2175c223845f25ba35749cd91cb0ff625d44b9891917b2486c90e480595d21634527479d951a2a0c86b8a848cff39dc7fa8447128a020c4a5867f0be6255c3ce801f1036486c3788b351c0519fe33f88048f0b0ee405b808b016a0c1c3f98785251e48a417590bc8f0b08dc3c2481b81021a543bd8e37101d1e7635386b30d36206c4858937121e203c37a84690e7a22023c2ce771e4a1e743c288059cee3fd422e81e126d51e7673b8f250cfe1e1617593928cff1a6c35383fd8c8a34f21dcc0b7011602d418383b90cfe2d942d985b721ce43045b9812706f209cc1fe935d10290ff627683fd099602d43c2864322ee3e6a3c2c4ed07fa132c040879d0dca19645b6467f816e4c8c183845f077202dc11b8307016a464c045867f100a3fd43c28b6d8c764daa402c67f060e02d48c980b70116147c6a38f670d420dd43e4467f860e02d48c980b70116196434a8f9d06ea310a22fc0b70d4e1acc22f43b9816e022c05a830710b20ee43f9867f16ca16cc8738081010608f461d82370f3b1dfc94f86951ecd19fe18380b7046e0ee418380b510b202dc045867f0f3a3fd42dd936b0c763554374479d8b5e3d9c1c286a105da4daa33fc0b50116117632c8d3c87730c1c05a8859016e1a9c05a86b31ece3fd448586b511fe1a6c48784471b2a244c0d98bb3122a2ef40418081007200ec04592f70bae3c941fe806300c20c1c5b640b796fe117404580b5060e111c3ce80b723260ee433f92f91a8e3fd42dd8f251292020404183791ab21f3437389530efe245c40287eb1a3519fe22e83b9060e02d45bf879d2326175c33f8d471fea3fb62f1923a8cff2dfc0458f9d08ba0ee418380b50f3a464c33f43b987720c1c05a8b7f0f3a464c05b808b1fd9) (ReplayFast.packedGroup 6 0x214427c8f77162211a45654529870608e4127915e88ff1aa42e385cb00ca153c23f8fad05be072c3e483110c6e18e497d8587012e30e401e447f8d561aa42e385cb00ca16fc4a08465012e13e44ba8ab308fe09361e5824c88ff11fc23284f912d21f941c68cfc88ff153c2de8129047208d401e847f059513e649288511eee02d4593449f84e60e1a183c6370c7200e2126d23f157502d65888cc51631022e08180b5011613e46aa40b5811617241838103049a02d46cf8815262e1dcc33e88111f2e426404585bf093e14a48588447095233d2294c2cb0a89127e1838103049a02d46cf8815262e1dcc33e88112132022c34b849f21624adc254c8252691127e34b8b8d0597155400b81270b7902d604585c90206093404584f9060e0b2c74c849f016a006c2aa84350b7a0504831812b00ca056c5e784a91696339c13482652422118c3528619259620ec98e8418895313e474c8555086a16f40a09063003604ac5e7815b0b7e111c908846309521a74352861919ea20ec93d93072549127e165808b09f23a64081824d0b7e111c1e18ff708c6118434e85550afe46642e5806525ca33d45f991910fc225a448c8b591c020ffe2c58ad48597040c34986990d2e1964126808b09f249dc22d801b0aaa10cc2de81411e06418c0958bcf19b24af2081c08b0b92040a107cb1114de2c1c6718a8882070c1c10782370596022c27c810308c6083c35c84610aaa007400d92110786093418385bd0b96418c095808502b607d430c87cf06490b2e04584f90206118c10786b9135611842aa92111fee0f0c74c824d0b7e0c1c22385bd0b96049c03292e50eee14a400b8235059620dc8bb921c85971ddc8c88d5d25fa0ffc8e58ab1124624ec33981d7054a0a9c97387891609083e081808b09f211842aa801b24220f0c74c824d0b7e111c2de85cb041e4b34165812b02b618644108825269228e2165c08b09f2040c23085551fee34f2107c08b09f2040c2308555049a172c1e185bd0036118c25492111d32083c831812b2446056c30c82cb0d7a20ec63d92a4859720e48ec420f811613e408184610aaa09342e58065078616f49088ff71d3216fc1838447024e4b946ae820f059642ac35e91910eee485c3f0852912d2005c48c82b11296193c8648aae8597083c081824d24220b2c8c092a485974764107c08b09f2040c7fb8a168207022c2e48103060e08dc107424f8cfe07d2107c08b09f20934330820f2612155421a8455020626ac357801d003619642de814120c604ac0328087010a056c9be81f5049e0b2c41b84f485970b2c13c8b9d0781040e04585c9041e4c2422a8433086a155400d824d011613e418385bd028204ac0328087010a056c08190b1093e36545a5826904ca4d34412841e9b2b1dec40a449f841e4c2421a824d020615542de801b01160504095815b060e208470588128207083c98484350aaa09342de801b01160504095815b010a021c27c806520c61154219801d0cc219642df83071b2a1b0c9be824f093e4b649a482bd04f243b406b8011067a084408192a49b2b083c98484350aaa093400d808b08660c1c6ca4e0b8f3618626cac5bd028204ac0ad84f900ca127c8ec88390582108419f92a4893f05048318584841f0c1c1078237093d1ea63e385a71759127e24f85c90115127e10787a9093e4b3476a91d88f53083c3d48659049a022c27c85bf060e49dc22d86c30aaa10cc2de814100ca4b949668d95104a432415e8fec9b2b4d2496c4bf3a5162ba2107c6610cb2022c27c820f1e063d5a59acae9135f162456c44a79f5a0b7c768420f81161724126808b09f20c1c1078065024205347db83850f8e0bac17685bd2472133426582431c2a01fc7bd420f8f521964126808b060e26bc24f84a708aa0dd43bb820f0a5216942d48e0a841f0c1c04586590f5226bc22a83751b2a1ac402f8661049a13e42df8d1f247a46645f98b351ef6049c107807e9ef73bcc644c0151ef52fce55b8bf3101126be04584f90f521964126830724ee116c36192e50aaa1ddc7058127135e4d3432c8a16935f10cc02f84f92192430415e80170a52182c3d5c60d083d1ea612683070d4e3e5c330824d011613e4354927708b6155421985bd0282049c0329383135e0eb476287a90f323e6c3d549af8cb2285c32c86a924ee022c27c824d08b615542de814100ca4b943558661060e46648cb91a30e7a4a7c4d78b110b162b5a4d7c9af124e25647bb8c88a53f2bb48d7d1af15a126be9458c47135e2b2a945d20f163146fe8e9867708d22b1a8d1c08b09f209342aa85bd0282019409384330b7e0c1c8d191b5002e08d4152827903ae0e343f28969124a21447bb8b1126b22c9a8dac53b06f9468e3d682b525c5465e27c806510720b048648feda32e107a1bad2e5047a16a4265820f175a0dd41c34f9b846a4b8a7b3c03d0072161277cc0970afd382e2de820f175a0bb491c4d558d2a1a84231424d8bbe0932612ca6d16422c1454f8a8714a206cc1958c24937f43241c3424d849a0c1c11b808b0b9226fa5b6c82b18fd26fe5b689bf049a022c2d085d709f216fc22385450872491423193270d424bf46ae938107fe25ca5b6c24d0d5a1a5432c89bf011616842eb85bf0bc218049be9261270225d44b9892517b22e8c77c49bf849a022c27c89ab8d4e)))) (q (q (ReplayFast.packedGroup 6 0x24ac49f8c3f136a27cc5888b1f164a2c6485a80b521ae1bc404e86cf0da21e1c28184d7085a12e40c68e2e987f175c9c0897317b225d4492865b0c7218dc16f91cb18120ca4187830b25f60e3461f86b1242a44c48ed4c3f8c6e18e497d83291fc9198616f91cb0cc236c2426cc590ff9198632d86390c6e1f0c16f8661065230fc7ef8063247a2532330d1cb0f9a25445de87fd0796456c8604253881e09348e5835f011619ac0e486610bae4e044ba897312ee2494495893f24822c445378b1f164a2c6405a8f6b0de2189c8ca86cf0da21e1c129850309ae10b44265241811619ac0e1807d0aaa153c2ab921f00fe4a224a5c0e125491986207808b0cd6070c0e582df049a461c58f8b2516321bc4330855712951986592923d1292463c91e894905be16fc33085a90fc211144b48465124a02d28c3c1c90d86070c0e59187247f15542a7855724fd461e8c3923d85be04a43308b64a30f3b542db85b30242019426084eb007a00dc2564fab88ea1112207c24d081e1ac47d5921d0f8a472c8c38db1963e2c9458c90b522b62d941e585bf1b621ff28c3c7c50f86472c183812922b62d942de83cb0b7e025c3fe897512e624945ec857f19d247c41068808860f18e431b87c3060e020c01e807f010224dc2c3936e9f57103c358824d2396022c90e8fab07961ff44b98bd91256461c5888b1f164a2c6492a86270de234842a786810d9d461e8c3866b037a3b545b2923d0aaa153c940523d9daa2d942db85b30242049c03284c1097a3d9c0408f7aa473062c520521d8bae4e044ba8925243a48865888acb163e2c646d385df15d948762ef934923e208327d5c40f0d6209340458fab0f8e0bac176866b038e0854105921d12923b548c7521d8f8e487476a85b6a43b0bb417587c70eee0484093838100ca0a9490e9220a44715548c7c5b70b66048426080649f57103c8c78fab037a488c1c583830252048427c8065265a155490e52238492487c3e45221926e020c74c936ea43b13048d1ced50b65465e58d8cff1641463e207808b230f071c33546818b7e12dc2d9440f849a472c2cf840f0c3a1f1431c90c10252456c1c58bad070a175c1148249071a0a648c38b1f164a1a0458c518798120ca418f515b82522d945d68ed4a18318e431b87c51fef0c1c8ad440f849a1b0c045840f0cd6262c2cf8ff7039a0bac1c583830242168c2d784f9219214f427f440f8b3e022c20781270cd6262c24f82eb0715167e2cf83d3156d103e7d5824d1fee0734175898b07060e2c09f84f9081e01924e6c8a50d91103e0e6819513161b0c3bb89cd002a0a94207840d217b3b5430a49cd811627327fbc98b04e63fdc55b909987a633f27fbc59f19f93eae045866a99eb2f646db44118c22104430949cd8a6612f476a84fe8b3f0f2c1e98a38849b022c355824d0b3e18d469b8ec3225e3eac31a8d371d8644bc09383e7224e3fda2cfc24d0c6a3b0c69b86ab011633d44e68ef3024e05b4893909905be2fb45d6859ea13305b47fbc66b093f262c24f81cc939b33d412686350d521aac04589cd05be19ac0e581c31fee37342cfc3a91f5a461c262879b09fe167c3e44ff78c6a3b0c69b8017248d3fb61a590f8939b18d47618d37139a2d2c37286e90e7a16bc504816d05ca0e2a504c5d7002a004c504918f11fd33d612686351d8634dc355808b19ea3bcc7f68fab85be19ac0e18faa9df305a477c4fed8c6a34dc7618ef30cd6049c4c58b4b1fda07341f391269fdb09cc0e083891f370bb44a44ef380263bca67ac24d0c6a1aa40458cf50cd6072c0e182df0c6a3b0c69b8f9b1ef63eae62185550aae01fa7cdc54f1e053be60a580b899eb093431a8ec31a6e1aa4355808b1df233d27bdc015002e4d4267ac6350cd633d46ca4f039daa439a67ac98b0dca1ba439e8bc107963c0c67a81270f8e0e2a67ac98b19ea3c0e4c58015039a09cc67e4ef98c6a1aa4355808b139a153c69b8b4b091215fa761c75d1d853b562e392c49d33005c82e8faa9a6f132c3ad86e299eb049c24f90a2849b33d4354824d0bbe48da67ac24d0bae1aa467a8de31a6d382e1ea90bc9a6f2c445658b1915da1d3469b8c469aab4adc6ca89511aaa4dfa6cac1110f9a47c41968a7a9aab2ef43fd874d242933d62ef824c987344ac61c4ce7898e020a671c4c7002d30e6183858694733ddc4a88bbd248119862de84ef1f5a14a65f6838905360922126c24d0d5628e43308b770a8214ec22081210a520192433c8671f452fce2158064947309345b286a90d56198433f82df0d52022c92f894ba16a1f2433585550386252233fc67f07960b9491b92b71eee2564493894b03ae4dfc65e921492970c7c193835d020230aa33fd2551c5a1f344a88bbd2482498233ec3070f911986126854f0d52196677c92ee89f309cc1e4424d8b8e172c03286ab049a13e4294c3d3058220e4864841f05ca3e1c0bc8bad0706488411c8267049e0c9a27cc54f0d5211fe2bf8c07012e16f40948307142d0936354937901161aac35485c70b96019423f84f9049a122c1728555087e1f2227ccfad05be072c7ef83110cd60ca431b863925f6093c27c83cb24aa1f344a88bbd255e162c5788ae71f462ba227cc2df064d09362df929f09f225a44ba87e515660e34172824d0f522eb41c185a904ce14a431b844489f3) (q (ReplayFast.packedGroup 6 0x20ec90381210dda252c2eb879d071a1f8c4b18bbd0ff647c40a9937e929704842dc866109960514998491382420b7c7d692a70f3b0e2436d8ff50b761f1c2aa854f071209149434661a1ce16e43e386db07110b260a2861684fb0eb404e865f0dda09f4164806109e213f427b8ff505be403495c838d15763cec2eb938112e6167e5ec87e315710b2639b8fad25423f7c02f826b0672094c06942aba3961ff213ec3ad013a195c376859f05921ac41728a1707a60dfc39b84d509e213f427b827d136a27cc5178b11163e2c9c5928b1914de2a2456e8aed0a9219842eb8a05232a435c725897512e60aac0ec82d5124a2f6405a8d2108d6170c5a446619fea0f4c17285b30aaa1984489894884fb0274164859f0cae0eb435882e507a60dfc39b84fd09e213dc50b86ed06be252c2eb827d23964e046048977127e04441968a870f3a07f43c4494b9fea0f4c17285b90b66049c2aa8f9113c21984489c4111b491986193831f067e4ce21bfc3a104d60e0a164c59f075a027432b86c3142e0f4c33092370e6e13c427e84f7243a0b941bf85b30aaa4e5c16445af8bae2c7c5938b1919ae25d449292208b3f0eb404e86570b3e1ac450b92370cc21cdc03084f109fa13dc1e485af06fe175c3d0d3810f3325d433fc92524750dfe17287770b7216cc093855506fe122c1be804a8cc309ac13b85ae84fb2ca413e8a8c8b5f0b9450b8383246e0f2c8e592550ffa25d44b98977124a2f6449f91f119d22b6c50a899923122b622cfcabb2396167c39b84fd09ee2adc7168c090bae3cea2cfcabb0b3e09ac13b8cfc875b027432f86570e221aac35487270e4a1ccc09083ad0b4343242acc2e522790ee676a8610875b04841d683b905be3eb42948dcd270e0e221dcc5d7142e355493043ad8f421e7c1d682df25424a9c0a18616875b048476a85b70a9e19fa1bad28d16c90dbe6738b50859b17dc84442058eca1ed204ec08b013a081431a866b049a0b341b788ff06ea2d5c78c83af00ca13147fa937286eb18d413992d506ea3c621b7c6350d561e644c586e4859b37cc3f54205840a0b343588acf164e165457042cd859a18e41028637128e04a43e2809d0b921fac61987f316ca20c41d685e10bca168448942cd840a0b343588a17246d0816504809d239608143e286370c720dbc5888b1f163242d42ac86b1159617245b285d70bbe0ee466b455996322c442e48c330b921fac5b288310bae17842f290d70026075c1f2915e86df0dbc35882050c6e1f0c04e85c90fe60ebc1d680650ab20dcc8f7908d0b6e12f42ef83e526a5156635887c50ab22d942ef894b1ffd156631c86371ab219842eb830686df0814504809d01161b0c31c86370f8a472c2e487eb18661fcc41883af075a3ddc03289510a7a2ef427f836f0bae16bc40083cb12250dbe3e18b650b6e0dcc8604205813a022c335836f059a1ac40de81c715962d5c3f587f3075e0194102894916ca177c68042cd813a022c3358a090eee1b0c126898b0b921fac3f98831075e0eb41668065039a14f40ca84ff097a156462cc3e723cd0dbe04e808b0cd631640de81c7041608645ab87eb0fe620c41d78065040a37f41b78e2f0bbe4d22717cb6500720c8a6fec9e505da36c62ab87c8840b15548c784c10c0a081262cc09d011619ac1268a0923961ddc361898b18b207040ca8b570fd61fcc41883af1c5a0b3403287cd0a7a254427f8bbd097a15641e587fc98b319ac12681cd04e630fe2e487f294133f3c04e491387163c1c8af4661928a480448745a187ca44ba2acc2eb07160a94093801484a70bb47fe424d9866072c5ab409d8116093404e863504a619842d088ff128e155c61f8ea10ab247e40b6912e91ff155426b46618cc23a842ac91f902da3bca129c63505d63f841228253098a132c37281c100ca1dfc09091f9224d198633085550aae2522330c4d7187e25222d0c09d0c6a022c2d082df0cd6070c91f8c428b43027431a824d0cc23a849be85a1099a15648fc816d206e4a3400a801f0e8628243588dfc8ab33a849be84cd0b5e16ac2d084c5224e3fcc2ac46618cc2027431a824d0f9a244c2aa855726e6132c2d88db111fd244e12687cd013a18d404584d7187e4dcc2658ef111fe070478148ff922601fc0408f67065a3dec35888fe8cc3027431a824d011625445de8ef10cc215542ab9373099616c462c8db1848a449c37291f90efd31662aa855726e6132c3e380810072243c00f877f0e861b943fe898b07963ffa330c08b049a0274778863509ae30fc9b98661098a132c12281c10dca439c032877f23f23eda61fc2ed0252456c5b285bd25aa47e426284cb00ca3be400946618116135c04180810efe1b9411e8f0289af133422286e30a4a4df2129cfe1048a069426586e505421dfa04ec09d22f602741af824d164e2ca413e8a8d09ae1f0c31b86390cb6094c4a38953247a1f3403183291fbd135e04e835f049a2c9c594827d151a022c8c3866a84fb2c7458a8b230e7e189c92789bd146e103c5ec892b1a4236dc7808e0f0da204dc26d8869115222cc1428209124e24944ac893d0f9a1e24196827d0559103e491893b12a619c43c387cd092e0cb456786b114e5094e58a8b1d0c4e493c5918bd9125634843408e0e813b09348e5840f04a6187433085d7270225d44b98977124a) (ReplayFast.packedGroup 6 0x18d44a88bbd03261ff43fd83cb079a0f3c4d884e10dda23fc33581cb038642b42658b4893630b7455a83351be618d416e89d1063d25f64a88bbd12b2249c4a991cb05564e041e683cf0bae25f44dc8a33162629c458d8c111ed6189c6628aef0aee34b416c88c892fb25445de93810bae0f3c1e691cb12b2249c49f849113623d2c27086f1161a304461c44e192a62f647b98959127e3d2c4a88bbd0fc61f843c38513072e138478d88ef11e221b44be88629873254c5ec8f73079e0f344a88bbd0e0a1bc44f589ad15d23ea44368e411fae170c56c4c118a9e11746088c389363472c4ac892712a628ac4d88a6d161e2c5c55a8f6b198a0cd43ce8aeb0aee34b416c885e91d7054c47586b11522163c6aa8a9491d7054c551806f0056296c47587cd06521e7496448eb95362a7c3a1819312a625644a88bd91256249c5de87fd0ff6175c6fe88eb0cbe1c6c84b8a8e91d718d447f866b0396070c8568ed511d613142ab8e2f940a01926feca9b0e86282c9a58a9d03b6189c3788cc51a421b3c3648db1085a136c7564df38cbe1c6c7ec4dcd8c5219c26d8c5130a1e24f44928cc492232a442ca8a9280df054c015806f0c6a36c43588911259527467a989d103da4b4a6d8c1531b2b35546f14d7985ce4cbc7a04b6798162f6480b8b970dda2d9a037c153005601bc3588de302a600ac0378d598d6235562ef8d3b8a9e25042c0809719d316cc2de85cb20c501be938806f005e4aac965818b16a3166451e49118a9e177c4a087c908ea3ad2037d343268a1bc48e5898d14162a6c52d8a750c4e0cb43e68b6b1812254c4ac927317b2249c0ac8db71a421d4427088cc8057054c0c9802b0c6a1c4403789110cd6072c0e190ad099a43fc6d8894692232ca455286ab0e2218d40c98a8d05a20e4c3358b2714e62a3419681a71af10e568c08a5680df00ac388863502a6064c037866b0396070c85684cd12220e544a44911832601bc01587110c6a19ac0a986ab08ba04440e1863503961c4485684c5099a0b745a88329066224442ab8ce78c6a3502488c94d21f224425a8c63503961c440e187cd16a22f0439e86e524b639aa5a8c6350e2242b42668d3707962d261ca8a0980fe25340408335269d281608f85b6872b155c695406f82a600ac38886a90d561e0c0c9806f164a2b2c5448aa105a20e4c5378b110c6a1b1c32380410cba22f44928a0515da11a4504839515122a841688393145e26d43fe867712e607ec5ec88b706064b0c78787e3026a13a47de4a09917a2d9c5cb4a058316294c437cca715b91976465897506d21ff41148d3a80df054c01587110c6a34dc35486ab032619748e2886f00de297a437cd950c6a0e5443749d1833a3d4a4a5c39305a20da2437cbc1008229e42c78a7c8cbb153c31a865d0bbe062c4a5886f0e7a1b8c26680972256161c07893130071252e51d859914c121be48987cd12a22ef43fe804110de29e2489c32d066228f2437c04110cf166c51e465d9522062c2cd8a3e872b1cf44e8402b80561aa41ca8b2723fe1aa456786ab0f3a0ce41d6c59b14ad0e5601586a90d560e545928acd075a1e7490243ad8672166c52a43958056054c35486ab075a26d44f98a2f16222c645658aa10e9a189c32e925515da311c491892717b224ac4bb8fa906c62a8451789f3136a1f943f184e90dfa39042e18adc86c70e541cb836309ba390232ec79d0cab0cd455b43ad8d521aac1d687cd06521e746f143ad8d521aac4ac8951124e2ef432a8a6914d6297c3a68cc50ff6311c23285d7075a298a32ac6a90d56195432e937f0f3b0b742a78d410c6e18e432d935f22cd197619a8ab08cab19544a88bbd12b2249c4a9865d158e1e742c78ae88f3b153c6a086370c72251407791308cbb1d343138cc5197a3e8c3a887fb006a119428783cf0bae0eb432e8c470aee11ac4ca8a1110be0b64731465d879e2864424465592a22ef44ac892715222a6c54e874d198a311c3fd8465152a175c1d6c54f1872350213ec467079e21220c9c65d020500ae0a986ab0d5200ac51b89bd162a2c9c5528b29163a29cc54682d107260cb477d87cd12a62f64605885f1a32405c73985611b821952015c02b14662c4c5928b1b14e22a2c196827d0f9900ae015819316222c645378a89154201041c992551f46153c2ef89730b6e22dc087925c8327064c5038a85150629e452c827d0f9a0cc42c78a3d031629f213ec95912a2249c5de8866832709f43e6832d065e297c51d858f032509f64a9895912a221445ec8c0b116e249c5de83ad1a32405c274827d0f3a280c4338a6a8f3b0e4c16880411ce60cb47d187fd0ffe2fc45d48dc1145227ac43743ad92b2249c5488a9b14b62a74196874d198a302462384650bae250454a427d94d20eb4586402b8b7e00ac5938aa5165229cc5468d19065a3412015c27d16262c945518b1b14e22a2c015832d17ee3e8a13ec5bf04fa2c4458c92c314de2a2455089630082478213ec5bf04fa1f342cf832d14be1654530459f94f2165453d427d92a625644a8885117b2249c5de87e504fa29a45868a8315360eb6020927884fb09f45038867150909f61c98a0b10ce2a720a9c09d0dda195c32f83ad04fa1c6c69c871d0242244c17285a102a61ac476a879d071a2adc7bb859f12a5054e09085a1142e0b9476a8ab723fe))) (q (ReplayFast.packedGroup 6 0x23fc36044278f9a25445de8959124e302433887fd0d92109c46e8450937b3e8c28781590082313a47fcd5d11fe28a44f58b03161a2a145358ad9065a3a140d987cd0dda256442989270506257c2c58ae892bf15bc4cd873d12bd266e41c85430bbe10ac1dc495f8f9a25445de8959124e302433887fd0a1e056442448ff9aba23fc5348a83235a2c024a4c92312a625cc65e87cd1f46075c1948d3091ff1d346ae88ff27160bd44b987fb254a175c1b2c54323010bd637a891717b224ac8db8ffb1aae32c45b9838d0da2157c11488c9059e0bd41b28a7507a60e0a47fc74d0a9e23fc4918973198a1fec2328d9291ff153c3a685df0afe1a042328a8115aa33145dd90ee90d706cc7fd485f90be2ae237bc6c90ca61bdc45288d1084e0a1425c8b7a8d0324ac5ec8d570d022e0242fc02b10be4a645578a5d10d629da42fc02b1eee254c5598ab111fe2f6448b82cf05ca217c95f8e030abe2a4a47fc02b14720f2c36091d90a9e177c0c587c9180e15fc1ae8cdb087e03c423c930a8de725cc8698cf48d9b03bc23a803c8caf451c3668a448b5f177c4be440f866a29c490b833121e629521decb0f197a2c5a10dd1290641027686d920d076100ae015840f013a2aea0a9c5af0de5027601583bd013a257455b409d832600ac1de87190c6a19ac04e81530d6206f40e3821b043242b45ab84c51e3201940a481451aaa04349524153832600ac1de87190c6a19ac0a9809d12ba195a379c1cb16ae3c6232bc7190c6a30fc13985af039a4aac1738d8f168d16be13987190c6a070c67584c521590ef6015840f156e027401581930b5e0b743798657066e072418783b1077a33ac5f185cd0cd61f0c31b86391dee4bec25e8fff11f6423460a46f385ba0cd41da830b0cbe072c5ab87f28caf16bc32b897510a223aa32bc5af05ba00ac37986570e5a197c6c793411fb11bce04e815305562acc5bf86c30b5e472c0158193187e33ac2e6853d09fe12dc55886f311d71f34194879d26911bce31381590bae254c4ac892b124e1b3c36a8c11198a32f412c8287031a143c4d8857711920d9c50589cd046116be015840f0b5e02743588aa71aaa16546df45af82a60274015840f0b5d19561738d8e8b5f16d4547440f9062320a04ec02b013a195c5f1865f081e3d84068845d2549135e04385e50881103e015809d17c60ebc2e7812102a61c6439786570dda135c35882e5142e0e241c2822905360f2c1f38ee124aa00542f085b9096e472c207897312561b4c4be440f8556103c9c044d7805602745f183af0242054c38c91cb0dda135c5888b190c4e0b941c4838504520f2c3688fa30ae324bc4bb44d7a3960b944af83851c5a105e1e58bc10f99103e2eb83cb1b7616da0a9c02b00df1c8c2e48cb4805701bc01586b1159e2c9c8f581531ab200ae037815300562c9c58a840f082e18d422e845f88be2bc220bca7316522a945918b2713f626f451b8a8d05a20cb41c98efb0f9a4aac4a980c701822f6460587e31a321c142b08f3d1dc5103e5398b29154a2c8c58a8b1d249e103c39f82dd15760cd420b8bd91b6e34841c685bf09ae0c3220bc73f1246105c8e944d78c4e24ac36786d1096e0d9477b854710bd105e49d895324da07f43e6440f963a189c591873f1652493c546906b17b2103a13ec5c30b822182037c19304fa15c403782dd066e105a037c06f0ae21ac456585af09ae34022d7c33d156d135e2a7806f151209f431a815315422c94015819309ae25cc5ec901725861bb42df88ff1a1e3e742628e091de647e478f89f913c9135e2a7857104fa18d40378b1100562c7c3a181930ffa1fec1e58ab70bae27e426b8d7913aa4e5c99644d78c6a133426b900b0b7a050469c457182a601bc550802b005e2a2432a806f0056054c550802f15120b7413e8635032637cc47f86f30396070c8568949098a0194067830d07662ada13ec06f162200ac58f8743164a054c58c85710d622b2c2d7827d03920b7419b830b071a34546d38c1115d909f65658b1916222c7c3a18aa1145e27cc8aa896912c624945de80b51b4e4e043fe8ebd04f915c6015806f164a054c550802f15120b7453786c3163e2c643788b110c4e1d0c55b83350f3a15c44b98bd9125634846db86cf0b7e0e3486984b7061a151c77b457195da124458f8b190de22c443138743145e27cc4da93810ffa3af47d485db10ee2b74479854906c6248c49d8f6b016a1e1c6968f1b05b217046b5436397b224ac1b18db680df054c03786b11b29105e0e48635133619aa037c8eb00de0b740a9802b03261b0c20b87cd06521e740888d11242e15c431a8df30de628140e581c323f242a48568b49a5a21b92502c63511fe1bcc4e881c3064a26e607080388ae34e3c27087430f9a15c44be897512ee1bc4492893f0f1207f465e4571a71e0aac9c084e1079e0f344be86f11b6226c42b9857122f20d9c82b49b19432276c424497da41e2ba2379c2dd0cd60c3c31b863926bd13863798aea882f12444be863508ba485c31a8951177a0b740c984e10e7a105c47f866b0dca1b8c0e581c31cd6131403289b10102454c067927c936318d433581cb0e7a1b8c2628065038623fc2eb89b10e863b548718a05121d105e32f871b212e105a4d8c63511fe19ac37286e30396070c73584c51daa007c90f8e2e89c3) (q (ReplayFast.packedGroup 6 0x14e2eb802b000e1b042a180530f9a0cc414188390206171c3084283955248e48eb41038a8620e438491810c321d6c3ae81791401014e01586c10a861b2430f85d7000e254c4ac891710a6040c029842709ba0a0c42f487382f232ea0edc1db0eaa28d242fcadf0e1f1c3c90b47f989d2193a387c18b050b166452a42838a86109c142828289bb150c26e8331141a46044ff44dd9d56069c84b8a0c850b25445de84dd0ffa1cf42c585d70e120a1455547098a8620e437c871708551be6032817f2179139e11e8064850b175c142883e884f1c5426282d98b8e13fa141c95303b225445de8959124e339448b8f0b1852187c1418951177a1ff439e8bf1142a256449386750a860b6456885db1672218c0978dcb155220e42158ed50df10b664a88bbd0ffa1cf42eb828515510a0e50a861f12b2249c33a8953122e30a43fc81591ed619c4287884900ee34b42bb88d711920b641e841d997b2245c3848f1320b5014e30f8959124e19d44a989171852214c60585d70d8e1e0c38781d915162b7c4c1832d10be3a1414186530e7a1d4c55c84e708920a1402985db15dd076630f8959124e19d40ec84268ceb00d4019867483b325445de84dd0ffa1cf45f885d70922162c0048a7d050a38b40ec40098c3e254c48b80291e1630a44ac892717b206cc02e865310c62184432844911c200247368f85108907664a88bbd12b2249c67289530c3e076441fc18b2335137630f8951177a25644938ce50ff2056451a867100661372387ca07065a3622213c951177a25644938ce512a6245c4298c0b17b2150c30f85d7092229ec5b98a15065a3a144e58f170ca61bb454984270e7a2aa441c828523ee10ac1538ed5217a08048738b650302104c0eb8fb88d9300ac36441678b92059a364c5d715aa162c2cc8ae51da6292a1ffcad507fe1b2237cc0650dab131427f46c995ca062c2d7c599149513762878e7a80bb0e6c02e42859072150c4cd86110e2e3b52003c0070509040e2238cf30205103e1339008850b2b642d7897d0b32153c7328a4e83b3177c41c854317b2257c3768f710c21002600481d908de19d2014c44f0e12193a003c02900561b040038a6916020a1426e840f0df22c4a26ec95312e61f343ff832906620f2c52682dd1cb64e3a207c91717b2381c6ab856515ad0a16580840f12a60a1458984518b9220b486a440f8bae1f341988a4d1da64e3a142c5d717b2355c2df8ab10a862dda0fdc50d0851001e014802b0d821d3400381fb130a280c14287fb12ea2494662842f081e29c2217c7fb12e624ac5ec89751232342c7fd8e0719622e04272825f026e142c72b8428850b0a14207cc8514b90a162eb8a03130a1d3453882850f9a0ca41b08923198a11942b9894114c50d861b087c70d010a164a9895912a2245c5ec8927177a3fec7038d57196233146728fa304be139409b87d883f735742488285066207ec6428a41081e435c0eb90232691103e2eb8ed3269107ee19481fb085e114451941fb8e9a1fec86b897503f624647fd840f157110be194874d1aba124436484dd124625cc6628fa30e1e24545b08929085d137619486c9122e2f64614840f1c0e3c2c6ab8cb109ca159409b8efe885f143c2b9842f050e2dec26e842d08de12e446888e0885f143c01a815900ee21c446b88e307a210bc2378873085a0d9c36a470f997a07ec7fd840e8d932ae4228c2dd12920d8648b8bd914450a163a687cd22fe30244a9895912a2245c4938bbd185233141428c85141a3e8c3a68360850b1f344a88bbd12b2249c66289530e9a45fc0ed8c09050a11421b0c1590a1e24ac0ed803300ee21c446b88e307a210bc1b088c8885f143c2bb842f08dd0a167d181590a1e245c6148bd903b2076c3a68cb3050a1b2451982dd066a288a364c1590a1e24ac0ec81db00661b2403b8ebf11ae23241e8836185b20d9c731842d16f50a1601982ef050a283459c428592562f640198ebf11920a141b08cb115710a1646888a5050911463e6895317b2245c3a68adf142a381c6ab84e5084d001e0158a670052001c36041ab89f6040a003c49115aa001c1988a4b035632f4875938484a306048b641ab924e256487a400793c628844d2874d1aba1f34604895912a2249c5de8cc50ea23dac7d1850f02b221c447180071a5a2122003cad5000e162c2374029805635743c184510fba00a451489eb135a2c0c5428a6b1d0a06cc19686ed0f9a254c48b8c0b0ca6139c56c8449156620bc0d582511ce62d5c54e8263874a1fd20d5c32d0e1e24c44998869018e3c5441f830080a70cb443689310e1e014c13182d50355217e0d9832d0f9a254c48b865308922564493885305060cb43e68959124e3dac338867312a22ef44a98c090ffa143c0ac86c91cc63afc7c2402988a200a437ccc8515611bde0ad82db8276060a014c451190a00ac7bb8959124e32f44a88bbd1f461d349128cc510a6254c4958c0b122e38b46ae885f185200a453b428585b6001c25c86cf0daa1be414240298516056428780331a9a1bdc5018a6110da01dc65988611132031c01481dc8def3534145850f1b12010474281b30ded217e7bb8959124e3314232874d244a175c4a0938a88a300ac22889f714662c4c5848b1b14e2467c545832d0f9a30248bf895912a2076c4938bbd137a3312228c85f0056) (ReplayFast.packedGroup 6 0x318c27f86ed0fd230e44dd8e130aaa105477b901898c712f4260848e987f17243f986ed076207148748c39834e07143288065122a14f45ca84ad09c239bc9c749418b921c7c04589410fe528e61a780d102fa37524a0c5c91f9a33ac3f487218a7a1b520cdc70f0056001c35d86bd0a9e177c51c85c925de0f0c0c587211b1e0cdc4a08cdb087e19140cd8d6e8e43153c2ef8a390b9216dc9778053098a33ac08187210e3e1de408f831103763d9a5c0cb8115b51c3e003870f005642ac22f802b0e1e001c855818b261928262cc8ae0907f14ac3c7470f8e1e00ac00386bd0d7642ac41f8a09271530462d78ad49413177c5808b050e862824540818b14960cbc3e68951177a1ff41e5894108ea0cf44fc84e726d5282656a8a0912ea214487a85ae94130d242ef8b01160a1d0c3fe83cb128227e423c847509ce2822387c02b000e1c3c5f890aa97e729342c98ae697e34e3c56b8599031629325e6c18b14aa166456f4bbb87b64c62387c007177600ac855870f11c12f062aa855721b1063e3fe88c90516063c7f74bbb800e2384225802b215613842cc818b14a12e062cc8a5096f709140d24b738012184241fcab100562abc00388e1005642ac41f858b0729050e0a18145061920fe00388e1005620fc8554a399b224a5a4ddc5c70a7a1842470cadb08962b7a1cacaeb08962bba17ac0a10191001e003917b1472321417a800715c228e40158b2716f620e47e586c085eb001c57082f5154a2ca40158b0b162a187c5938395151a0e4c16889bb17011c26736916b10790e560038a39164e20e42e38ed521da0b041ca86b70e110e5651c800715c200ac59383950d810bd60038a3900562c2c58a861f16e60bd44708bbb15c123865b288e1201643244a38715085d2eee5938b7b23410bd60038ae114720bd41d08ed4970329cc5bdc6b7238d0bd600382f514712dce51c8007164e2b842c5859915e22f3452b42f580562c9c2df8b0b05ea4bf42268acf072b150c2cc839496af0bac79748e196ca402c4a3824505d621641c481650242372c4704a39800e2aea17ac5cb1daa372c51c823d05ea1d6c3ae8253225e251c0938b4785d60e2251cc23d05ea3a3c129894694470f3c4014a0582da3a224eac29b070927361688874937b0aec3ae9076937706cc19682fd117e22e45b0908f10e9266e86483d5083d261648b8c0b1ce223224b6c01901a5257e66d91b092930cf427389f92659139e1738d4e884f432427340b58a82109a003c0b515ba001c35b8acb0b2e1624529818b15d902d600386b7016a378a49cc08309a124c624a886091c3190c69b88dd802a1d7498947098cae19861aa8e908a7f1904266898e85931c5c6e581211daa0b24330442f898a3f821b0c2ed22b641fc00942f58c82133469b8ec30595059e3e185a525c902d60c58656800f02d400382f4816b001c0158b07164a02d4003802b02ce1b0438b8dcb156e3b549054167800e059c17acc85156d059e003802b160e2c940b380b585ea2c4458c874d145e26d421787fb19de02d217ac02b160e2c9458c86f514de2c4455b82f515420d84544931b19f10d862eb8b1116321d3419a82dd06c2248c4b98cbd12723e8a17acab70bae2c445378b190e9a187c1af853f05ea0cd41b0453f96322c4451789f3124625cc05a87511f46143c7bc420f8c860bac712416782ce00ac3608007162223844988add15122c94583861f14de14fc57685490e1225d448c8f0b0052083a384c7ff0e120104550420f95122c1c588861f145e27cc4da897512e624644b6887917b2083c16a805d1c3d1c262a1842721921fec3ff873d079647dc384919309ce0aec9228f9a8a7f20e42a185df133614fc46e4931800e2ada47fcfe110b2131486448e385da456a470c5d70a86109c55b88390e121d6c46ec75d1de605e430c48738ea611b43384167800e00ac3608167156d1be616e8335063d19d60eb831e8a7f1d6c29c84791bb1059e2a1883902ce17942f08ef30eba4bc20b3c543084e43b441c86f90e120b043ad875d10e63bca029c641099a3eaa004c4a11281001e003802b0d820024029853f084d014e5588ad700a64e3a004c00702ce002226ec5050ce10ffe2738dc72319040e67587f2801300ac1ff802b000e1b040048a610a86109c52e811100a716642ef8102801300ac00386c10a86109c0048329065a0cc433a80530bbe17942f084dc8ceb2aa453d8a45107243b40c08fc108460b0476a44dda3ae20e42c592a514fa44640c083db21da1072029c543084e040c1414009800e00ac3608543084e187c02984910f9a254c4ac8951122e249c5de8c290cea13742ef85e50bc2235c6048c2d0ffe002439e8adf15520764785883911ba04bc7208a930242168246ecdcb17e500263e68959124e187c33a8951177a302461687ff0e7a0f2c2c58aab223220e415d9077083e2bbc00490ed14f9235e50a879f8b16286226ec02b000e1b042a1842700a613745548c630e1113762a1842718121cf438484dd23ad139e1c283830242139a029c00702ce00ac00386c100a61e7a213c7150116109a3cfc5d709ba4e3a029c02b000e1b0402985d7022213762a18c0701e245c426e87170f3e0ee2452ced314a9217e19a82dd08f211d489489f926151b2632089ba89bb153c4a0858108f211d407793131ecd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6543748ed5098a16c40328173217a209440383c1029e03f405742678c6a1f245f8871d1d02099c5a591588d77005c0098c88820b001c0258635035623d43618cf322ba1aec08288148d77001c0258635035623d43618cf30326203440a882512821aec60a86ed0cbe172c8058d151a821f1c2ab8e050b721b6c0d2894c9a2b3ddc4a98bd904aa2a3a679c76f09961af476a8c3e98531dbc6f44bf19daa428c2d948f5800e012c31a819317e21ac476a900b11ea12249668c290aae33cc3b88f7b00fe06f43358d390dae344608d85b899e7001c025819317e21ac476a81ab11ea20544a086bb0e36331e1638657190705f43094c29800e012c0c98bf10d623b540d588f50b6616dc26282c72432019247ac193010e02243b791a9099623d46fa87c70a9e16e440a86ed0cbe043c1e58e05242e4b247c18c38983f149485940b18162331c2de84ef0b6d0c463e187c50cb616f42d991e30b7e1f941c6831124a103b66a185bd012e4b32029c6350a9e014c2c087c920ba058c07680390b7a066436b866a97e3071c7404b4588f24b3247ac63511e922963138e0c8d7b132c4c746bb9a722502025c00703561aec02586bd114a12945a28c7d10220a8c1f89034968b1dbc28d85250e62022c60f48a5800e012c40644a5894a2042364c4cb13b11296151854f0d9216045be90b320b9012e0258adf242e16644524105a2ba0fbc823404b820a06ac6799191000e06ac35e86bb104a012c3e683291aba2fc45a288150e7a1dec14b82a1094a4b349a444a588ca1294338821d1246069c48b8ab517d62aba5a2c007104a30a2025cd5d17e2254c5ec8b45101212dc2df92ef0b6616e43e38c8320921dec042804a99e7001c412810519e61dc468093489a174d3c07282dd1ffd34062a7858119eb03c482e4cf3800e20940828815185330a49a44cdd82be05a40854c83902a0fc41f790349853001c2a786c90b020fbc82e49bb93760ab25afc4c516bd091e15e8418820b001c0d586bb1bae14dc41281050e62022c35e9217048e30a461fc537010e470490c840a9853147460fd08525492d164958ab30d9e1cfc55a42478b7e4afc4b4892509c225f49c792a519fe011466e4105800e132c3b781ab010e091c37389d90d7614dc96784a508f20412373c06109fa102a082c08709961f0c5a285bd0b96183c83191e30209091e0d584cb000e1dbc04480870d761b8c37387c30c86091c5a285bd00be182c83191e306fa183c2c084a5020b04149524c118ece0f844094b8387e23bca5b9c3ed11c601fa5aac5b702b7185c09dc15b02764b6a51cc4ef0b79265e3e1865b1a4616da4a0c63523f223d63728e6b0cd506ae0d580070bc620847cb82cd87e20fbc1668ef28e430fbc77941ab800e06ac41185e30e42378c2a188f491270cb44e547218be6153c390470f957a2afc53c854913990a0e56b8ad11a522af20d5c1ab000e1c3c555859305051c3e2a7870f17fd1d1e1f7880e8e433e5c387d2d70d9317cc6b4456b8ad6194a2bbc17f0c2d0fae1f5820f0101095694c87e2816f190426680b684131b943e2838a83572084003419b8aaa1b220c7c0e30071016e7b380e30b010156493893f0e8e28d413f8788805703040d84007805600240038b270e1e1aec35e8055190620c452b82550b262bc202acabb00131c3c01580070d761af40048b0716022c143a189e3144207dc02a8d5d1606066c525818f15020cbc3e68c0912a625644a88927177a33141048fa30a1e0564145805a831f06ac557405b831e15dc424405596022c143a180551502066c525832f0f9a256449f8aaf10621c84376871f00b61e240bf82a71a891c8641885c901161c8489b419b99062aba02ac94114723042004c00700aa2c7c0048b190dde2c443a1819b151200ac35e81f715ba224c4cb90d71b3a4654227897512e625dc13f8919125624fc6a68fe70f0e0ab428184291377236c45948938e1e224c4188c3f0bae4a942e4854f1af5224e02a8ab68b9f1c7c2e78b550fdd14162a782e901de16042d180b88013015461f870f00121c7c95285df17062ada02ac055187e1b5202ac00700561aec387819b187e1af424889bb0b9233d48e58cf30dda07dc5c080550f9a0cbc5208831254a177c5b9405592a625646148917127e249c02a8b8f0f121e1c6118c1f035a09fc282804311de224c0ee4cf5800e00ac35d870f033630fc4dd86ed0e3e04bc6798491170230a43e6832f14822e0c2ef92a498531d0c4a98959122e24fc4938c29171e416c7a58787184606d426f85051e091b5636a8a4c937730fc38789bb106231fa679cb5114f526ee7bf8a408dab166456b4009987e4a944dd808b0e1e00ac00386bb0a9e014c00491cd098a1b5468784a10f8a4bd2004c02b000e1aec4dd8c3f0116153c02987210bbe4cfc2db82db0012184a677ca75065e28fa129c23d04a517362e690c30fd930fe387802b000e1aec35e8c83187d32ee71c8e48996b04a40414c8386aa01142e48831030231ec30a85e10bca45d482e4c3f987e2ada631c5cd0fd530fe0c59348987329ec5cac58b14f92cc630f8743171e245448b8b95127619c4598878683371c3c0d5819b156d26ee2e4870e83570ed476c419b8e1e066c01580070d761af49528045147225046ae8c3f19d606ac675853d075628e402285c9095a) (q (ReplayFast.packedGroup 6 0x4d6c03989690e8622f49198a8c891f2c2459489831661093e1278e2b064d0fee2b587c905ce0ba49b5819b099a12842de931f0c310c1e2b586bf08ce012c76a85c70faa20dc3058307034b155c2aa85a5034a4dac13a9310860f0c1c3e286410c863f949b580e119d2011c26584ad01de123a183c7c905ce0ba49b583fb099a33a44ec8325054238ca0d2c5bf0f861f1c2ab8555060e4dac39e823b034a075c9388cc726b625a44928a350b6a2c2a095c19b025612323ced1cb0e7e2c72233c46719da012a233c04b19121abc233833b0f39119e0258c890d5a499c69b804b19121abc356856b08cd14be27582c688cf498416e91cb19e6119c4ca89d314222af45488abf158e152431386f10de61ff47d483cb06c624344918e9688cf33cc8e58b35135e2a544ce89db15a2298c5748627136225d44b989770de62494495893f0a9a152c6628f6b114a14bc422846711d212e24d8c7fb0ffa3af46d883cf136126be4d78589152526be4d78bf98c4e369c491892717b224ac4bb8db717f21b4259ac6f1166934de2b58c891a5a012a698c2e1205534b631a86af03260cec16e8d411be6155c2aa866b13a2070c01c8b9c9a4711345674c899912012c6068ab89a2b2b84567844d23e53226644804b181a2aba688ca9520d22a42679caeb15b616245644bf180c2018c26285c717e2102a644c04b191233b640e8c0e80e701cc3f04c89809615ac6444cc7987e2a92644cc0d156a318e2258aba903f207c63e4c3fa6d22a7a2b5c04b0ad61acc5628c3d95ae2d7e69d858915cd15ae2b58adf00961a9c584861f0d662b3455186b5106634ec5778549181e2a2c4c182d116bd15ae02586b31a761a9c2b58c2b95862b545b3c58915c915ae02586b31a7615ac3598aa71552162455549e59066303a2b5c04b0d6634ec959861f00961acc69d86b5181a279452f8abd0e1e29e448a896311720b441c981b31a3215ac18149e58c3e1ad44f2899714c62b445238a7d05a20e4c1958cec96bf21d448a8b9093cb0d0435986b5191e0604085810d185603842e580d6932f16249254971832a00ea47dc589152123d616e9129261523ae19d8dff05ba48d43e48fe50c824bea465c44d237920262c48ac48ff3261c025477b958e1d34567472195b21d34570465ba23200540098017126e16244a7465984da09cc20f44e58e5a318a222c825156d0dbe6748c0686230c6c55b404b80960c6c003404b80962ada015c0c700550c1e3e185a516be2762146c3e107c63bca133d15d0e42205212ece8d15d906ae29084d081db072494e404b800e06ac02580ed102e172476b826b04ce155c66588111e22097482442678b92205c6bd425d8a4216e2125c54915c904ee1f788148257021c00d84c7025616f2082c13f00c903b60258007102e172430a8ed70ede1dc409d85b90dae0972058c0390b01014e27287f88097001c025831b1571012e02581ab0162014c00380ed020a0c6c12585570a9e15543e3826b11d6254c5ec88090b7e099c824930b268e0ce407942678aae1f1c29089e10b72070c702424b84d60b746a088eb0c6e254c5ec8809062216fc2908997241a1342082c0ed009606ac05880530326001c082831b1c5a3ddc12589530f862f645b3909504a9092e1358f7712a62f6492882550b7e1bb42d985b70a42412481d824b0f9219ac1738d4300be0732125c7c50c6e18e48af40ed809606ac05886c300a6001c4068825102a03b48ae88eb07de254c5ec892b101216fc5598ab50de22ac481a88a5096e30fa076c193020a03b43e1880d104a4a647168f7712a62f645b3824a81db04144068815104a0f2c94c8f7712a62f64076824b950a36dc543410586362a3a076c2d117b222dc928828d187902c602586b126ee06ac029804b0d62064c00380b10a9e47143e1831b01da072404e866a81db153c2aa87c312e2099c0de8db8816306ac029824b04d602c43e480ed0209082e2928521088a020a082c1ab00a6012c3588007032647146a082e705d20c6c33f919d020a099c4b48d1907961bb42df866b202616cc2db836f04160c944f284c1198e418a076c0070356014c125826b01621f2402586b101d909ae04380850ef502c602581ab00a61ac4183865b0f8a092c058929d066e02a48f183210b7a148482440b1800e0c6c02581ab00a61ac4125830704d647143e2867f020a25a41e583111ffe1484058431b904a31f2135cc1f0162400c2c3424b80961ac49bb8007101a20548ae824a84cf19fc4b482548497012c35880070496099c0298c1504d61f1c18d829b243e06f40d2431b8aaa305482e801511f625c2135c04b0d62001c412824b00a606ac1f7826a81db19642e580ec84d730541e5905d214e3a6447d810484cf012c02987c30c6e18e4183826702ca4a4c2de85c709a1099e00383ef0025092e003804b03260f2c41286b100a606ac044826706361f1c4f081bd03c619ac0d2826b04950c6e043808907961f246a091a5063638a408291c484cf001c412804b0d62014c0d587c30c72196c183922f238a041494e80cd2549041633f919d2532232c4b487e5051a472207ec8251f8d014e00381050ee2012c31a81ab11ea1b0c679819300a61aec13385550aae01fc5a5866b038603f25a5cd390dae172c68840fd8aaa155c03f87c70ee218d43358e6b0382) (ReplayFast.packedGroup 6 0x318c41c8279059931fe631827915423224418840b881631fa644c2d115da2b742a48b25072621d448a896319122c7c37f864f0aca1f9a644cadd15da20e42c48acb04a24a92635c5431bb5250638888210eb2204c3d786e31282150c93b4c6384f22ada166c2cd102130f63a18cba8e071c0c0da8b8e8de71bc43794c2b9ee63f5a600d11518010dc638c83708883153c220479d8f061e72612c2e9213d26be1d489ae92c320c44b08c99179125963e2896486c304a41b04c11a5d64c92600c34f1a152fe61a0936280831fdc02048f5866a23d2294c2df0a512fc600b8fa697d7052c8894a1f85be287a001c2ef000526f630489bc969717945a54bc187aa45da5ddc555268d2d9e17592028ea3189c3a84b5f867243ca5aac5f321612d0e41c9080966b0b447994b3183e63aca1f5c77107d51e76337879c947f1cac6704a3585a24c524e9c63f199d26c631c909c935f0b745a1402d906200b24c1c1f31d5d250e3218e1c89b3208c60841fb89b207ea486c33523d91fc63e587f08af70224852442989b210a2059c57b0165242e21a8fb491d309dc7e9481f86aa40fa3fcc7191d751b8604f823285631b843334279856220a413c47e98fd2373c675467d89e21cd20dcc5810d9a15fa039c5c90372332c3f58277081635d403983be894b209c3e8431785fe273445c42b1894a0ac402587d70a9e160418b80ef0cf908be1178cae869b0d343eb47d383920ec2307c1c31fb5129630784a48ad71f4c3fc44a5809630d40258f451556129451f858d152512962b5804b1e8a2aac252881f14f6163451e481f9e8a207c470cc6b15c1207e86e802e85b7185c16d85b88ff318d438886650cce49dc79a47d38c6a1c44332866724ee071c0de90ac8e1f49dc33246e790ae250a370d2770dbb4c9c73586e88ad7012c2b546d9906e3942158c2b10c1f20dc0258bae8b4b0cec3e942b1956212940258279103a1f5c1a2833b056115ae40e87d08a0b38dc57344f58b1a28fa252c83304f112864708ad4891f38e44b9444185ba155c2aa8fb912e235ba055c0ab027a034a13cc04b0fa101ce09f8145088216e428a86168097012c03982791052172466587eb04ee102c1df8467828a1852205cccb0b923a545e48b7509ee4cec205427980e6012c0dcc8290b92332c3f58ceb09e213dc99d86e681fb20a4607407380e6012c07e86ad187a394a0c9c58d149903f60398a9b1626064c541839304f2012c56b856b160208dc40e880d01fa1ae4562844d03721dbc94a8b0c8373207440682a3037240da07ec279009608dc40e880d054601cc2b58b0f16022a6c0c98a8305a22b5c53484a515ce2ac42a480fd206e267c3b78b0c84f301cc56b8193150601cc58a8073153615ac025802f0d722d7c56241f99c821ff20c9c0730096303455840738ad6012c03986ad03f234ec2338193103a2e7c40f921304f229dc5478aa905a22aac55385490b1a11a482b8a4e84f32074406823707e22df4151876f033644648f292c08477417400991d483f3012c0fc80730d5a34ea0fcc56b08ce012c03986ad0d5e4aac96392bb11f61abc356802f24c106e60af84f480e701cc02584670ad6207c11d8237103a20340dc86b915721cf45578aa9156a2a3c555854925321bfc30f82551b0a25a448c892510f22fac33982d103f229620dcd26707e20fbc0dc8b0515aa2a645618a8115ca11a4168854920ae2c0c3b7915123ca004c48541b98e7a2aa413c86ff0372344213cc61f153e2bac8e88ac9150e34a41688ecc8477012c2a78d3b0b0203bc078857f08f211d4830905d1ece1f3c1f78f1e83731bfc30f825512d2258c48c8d3f0e1d01ce02582790d72119c2b580731aba46440dc854f0afe11944c3823b16122b7c566824f20e108ee663825512d224645578c630c9e2b6c2268ac88373499c2478cc680e709e42b5823b00e606e476a448fa322092c8e5837b16062c145618bf915c90dee1ca844b11c22b248d9907080e7012c13c86b904762fc42318072860f258c3f3423ba016012c35c856b04760c1c1bd926719e6318c61543fb96ce2b0a1bdc345106e2e7c5e08bf10b6e46a41638b55010a2eea183d00b0a9e16cc3e480970c86161c895803884f315ac23387f9056104969a28b2280e701cc092424b9a2a2c2a092c5bf0ad646446ae8467009609e435c8d3b130e2aa49318cc706f60b446b58125049509e61838b9f17462aec13c8c24860f20dc158cabb268a09e69378cc708964d9a127cb210e862ca2095cb050e862c2a092c61f18c647446b540d9810e4c82039c04b00e61ae42df84670ad60d1413c8ed51a76172c0dc812b04761f2430e864326d60c1c06c8125099616a436e86e1017203ac7d381e705620a941e59267198e4d6c4b4896312322ef412782d110f247446008eb6824b33a42de8321064604940f383f2860f0d140708b9f0646183c108810a84770b9c174936a83731f0c3e385570aaa4dac0f1823b037109e60258db500e5093e82f8a80834b13f439d407380960c1c3e7856b0d7e16fc23390e106820d1c76a85cb0782309406c81a507f618743e286410c8607449b58505255601cc26586d90dc2400413c84ad054e14ac9388cc726b64b1c4b4896b0a9221e449f82d10f1e3b24546407383a20f0467485bd024a0b6c30c852b0a6e004c12786ed091e))) (q (ReplayFast.packedGroup 6 0x285c2f890030b0520267aa87e4885f10bc40448d1824234e2404c6350e36131440489e126f910be38d842e9003472c40043fb87f62b5a461c7251b052236030888c894f199c33484fb094e223602f873690e7017c0e58b8a908311a46a48e30901318d438d84c5264e4df468792ad097616f40949372900b0b7c7d68fdf061a072c0688064849b18d438c824d100719ac04586668f832eb4124470f85ca0c7a235c46b1b99139627290c28b9b0b9466a45a599b63cc22b5c5cd0fd50fb61f6856a87d70fac17681291ea115ae0939127010a17e45b982cb899a0b2a1f5c77104860fac32084cd0dd513d6172832120a60c9a250c6412021123e266824500fd0e561ca8ae487f71284570404b930e29dc0258ab104f2178c247862709ea0cec6cb856b154e16241fd8ae88ad70cec6cb8ad1157a473c6968f45132d123e24782790bae13d48a98975124a0cec6cb894115a22b6c62e8abc89eb20cc35385a4891f09e42f1833b1b2e49821fdcd2d19ce3d14220404b956229dc07e89e500962ae40c9d2e9155d012e13c85e3157500b631a8f3680130bbc02585d7012a2b745888aa105a217942f085e31de62c9c004819307f6187c3138b07163200b45928393091e2c7c3a1802f0ff60adc19e897512e6079c10f88bd17b2069c27a92c2891f20e415d87110eba1ec21fdc5e3164e00241688aed0a922c444f98a2f0bae38e412e8875124625cc4968969122a0fec4b08b07190a2c7c3a18c2310e6200c2358f0d11a2123c4ae8b18891f3f9c65984b887f7178c59385e50bc23bcc2a485d7164a0fec61e8b1e87f70e4c2a48e390b122b2c4b9892313e628bc4da88390576150c6c387b90e7a1d74376880316321f9c36885c10b8608ac4398e4083272adc04ac04b032602541dfc987151d06162e488290e321faa04ac5e30bc217942eb8095030a2b5c5738809077e2c520c2c8410c3a0bbc30f8627118606141df848f07f6498c1c9802f0d5e1b6490988050e861fec4b98bd90fc61bb4387937c87f7187c1fd448f85de1f041fd86a70ad620121dfc83705de2484017821386ae362a0c2c61f106e2c2c72a9260812b178c2f082ef042617244148ccb0fd609dc6ba83bf028a025455888290c3e189c446848f227102560c280951ab9123e247882917862abc38c802f1afe2012446d1cf0e322b52247cb0b0e322c72109cab10bae178c55487bd0c3a0bbc30f86270426123c930802f07f61abc931915312e62f644ba88bd05de0e4c68c82550dda199c0d384f58ace0c0a247c3fb0d4e15ac93242138c3e175c2f182ef07821ef430e85e10bca084c27a9153005e25d44b986b9117a2f645b486090c0218142478ab905de0e4c12a86ed0cca199c22c8bc508aa069c0e381bd09660c0c03280370176047c0a744f595e22c2c81888e08427189c30e82ef091e084c3888ab2842720cc35987db0a8622343dc8667002a09b410981cc891f187c55741938096178c2f085e50bae123c5588837032623ec589419395ae2b9c2a482ef09ea1f040c944f595360e4c58a82d110ea258c71c8973144a26a44f38b0f202e32ec3f2805d1e021ffc27487491c81123e02585e30bae123c54a898709e923ee2e48b6d18c63b6227acaa515260bbc27a85c910521fac3f78277077e051447d86ed10522a945e1861b153e14ac3a18d1289eb23ec5518c29187e1ab47a284f4985320cc35987db068e13d2247c04b0bc2123c2e488290fd61fbc6148c63979213dc30d84090fa930a641485c90fd61fbc13b82ef1aea0efc0a28c29227220a455486ed18c615245554c6385a221d448a8b690fa21ab45578cf914b930a641485c90fde0bbc3f58277077e05145548bc3128349ac555448f8096178c2f085e50bae261c24749218f821acc2a18921008e3fc23e0c8370db206041ac87c10d6a323c086810b01c2417406b82bb07b637e2461c28d15c220dc46184a117be4aaa461c2bb106e337c926818106b245ca247caa91556152416882ef157221d44b1858904aa40d43768aa7111a123c55d488d90661acc2a18c7090834ac46498d5c903f0f8482547c186b23d22146c013002e0a32247c48f22a519760098017002a24da166d051149d0a3600a894e830b209c6b3404b84f2012c5888c63030a0b3458f8aa10c3e2c1c313802d164a0e4c58c862b0c5218741688aed15ba27cc51789b505de0a3459392750e86000c8fe80f50cba1bb480b896912c622f45de8fa91d7a1ff41e78f0d10e2210446180c106660bfa32ec65d256a402c0c0833d008a184c6ea8c7b0a6e039497d905d26260b9c4d8465d9daa0af40e3881f25690a3641292a50302185441285cb1daa34e4614828d0cb2199a166c61f160e189c58c883915da2b74177858d14a609442b5418598c609e463f8b0712c209e463f8b0718c62a841688aed15ba15245888b25072621d43e0887912c622e444682cd0cba18d418d8b270fc61bb40c24887857a071c40f465d85de4552166c27915ba2a841688aed0a921f0444688751172258c43c8c7f160e2c4402582cd0c6a1c444a08b27030b25d4550839305a227cc51789b505de1f8c961805d1f5219742e08e411e1a0f3c1308259110e0612166c27915ba2a841688aed0a9221e44ba887512c62c444f98a2f136a2c641668b2707261f8c02e8fa31f521bf437d8e40859b) (q (ReplayFast.packedGroup 6 0x2d60c183e50169068e1c687ff18aa1f8a05ac28303060224246801f0a8e20cc3e880b50a8e175c0c180850112007c41982e5173e13944af8dfb064e075c65190cb21ae068a05ac243016a118c4d5820902520b22231c7151b96118c090917d0591110e1728b9f05b70c9c7d7838a8507060c1f2877f03060224246801f0a8e238c16d92110592007c7e7854711c6060c04280890d4e20cc1728b9f0f3203cc5dd83271a7a075c14c81ed0c8a110c1c185b3071a16fc930848b0fca25a4492865b23762b5c39082828cb7246449288cb2375122e5628abf0ef62b1c56191bf0d02248a16dc8330c223b5411a82b50f6a23a467e42c9841e066c0404183803e20cc607801f1f9e196c3bf82c90f3620cc5cf848f051a148416d85cb03061862164c01f0a8e1a9c32d8fcf10660b945cf848f051a14ec16487b5058a09bc02f826509150b2629d8fcf091e20cc5cf82e505921ce43ce89210917060c1c486130b52169c8da8d3d087e122a3cecdc516f2007400a848b2369196e2f085e50cb51e6656f8acd0b2e2952146ca010cba165c146477f9732007a364c27503a508860428089053a40ec1c583830442048427c46a7803e19fe4198d168b9b2d9411f8235244602022d1c5410c21151e00f85058d4e2e62272c0b317750256471816701e62eea00fc7cb003e012e04a804a85672a6454d8aa5153e112c551401f930e007a080c2b3133501ee3789212803f007c2f0807b0b46172476a810105ca265c5d6437b8c6a08f469c86e880f7007c2eb807b06f510be17283450b9a3054190407b85ca040400f85e1094210bc4cb807b1a8e190c7fa936a885f20a42e74101803e04042eb837b8f424982125c82909ca1fba080c63500f7007c2f285e105ca34f479884a10b5a318a00fc56b003e20dc03d810107f646441259263239610bc2df85c721921f844b48963124a2ef415583cb21f61afc8dd86d906f61412217c56b02020fec03d824b003e25ec71b8394884f19a433284f100c90ef61ac91008203007c1e98547003e0f4c00f807b0eee04020d1cae71c6e2b5a080cb6505ca0d040b381010e1e227c2aa807f033a461203dc01f0ad6068c1de83fb24c616fc2e38ed52192094c21383d707aa2fc421787c30c8601ea217c3cb07f64b5436486ed0e7a21343bf44279daa094c42c87a900f50ef62b581a307f6498c00f883716ca402c9b58643077a0f5c1ea8bf109964dcc5c386ed0e7a146c3bf861703020e042c68395872a2b9a1decb6520164dac175842711fe216427b841087032934528844b1495068e00f8837085e068c10584cb20f5082e8058b650c6a4dcc46885b8834710bc31a85cb1daa34e411e92d525ca16a44df407ba6d61904266900b0b8e118c4ec819b0416123200fc56b003e0fec9318c5d00f61ddc8c8824b034615542ab936b0702155c22d85b10b4e0ef222dc2e5071608fc0ce84f514621c3a1dec5550916155c3e191cb05ca16e40908c7f06fa14ac29a806504720e0c1c6827324362d5c4b4896b03ae249449f87870779068e03d856b003e092c0d183818796116a0d1cd3d00f6007c4af856b05ca0fec931838126d6068c0d0838b064e31ec3874381a322110c2d985bf0fc219fc4b4407b85ca15ac00f83fb24c6128403d87c30aae4dac1228381132e132c9b986eb0dda1cf40c9877f962a2bc456790691615064e0c98ab08703155c9b587c3224e216409085b126e62484516833b03c6110435f8f4480f70b942508b7326d604a447185bd0996265a00fc07b0f3a0f2c1c08ed50b8e0b943bf87c30aaa155c2d3801f047207041c488e91ead1dfe3ce83cb0ad601ec6118d3d0c3a18dc3bf81290b7a12dc3cc82ab162a2bc45678b23163a2ca49278e0f1d4e369a3cec3810a8f3b5447187a902cd0e0603d838107962aec22dd1cb0f321ff200fc5550a8e438c4a28937003e255c4a3879d10810e06638807b0eee3174080c55509161f1c5b28101024216c41c08c7f06fa14d4032845b047207041c182771fa931fe3e3930b265231ee1a38fae870315544f0838082031f1c5b285b9175a0e2c9c4823f033a005427a870f0a2a03cc080861298e32d9403d8c231a7a059c31b83cb0eff251449b890f12ae494c4a3416798460b9469e86371fed01ee31a807b0b963b5469c816725ca08f496a8c23099616a4266820911c602043bf407b8c6a2d94805807b18e204842d88d3926e531c603d900b16ca31742dc84cb18c531b60a2861298c7318c62c894c98c7449c1c0c039265101ee8058b650c6a46a42db90e71846310c1c0871d00f519a633482750cc931762b5848e89af0b2c09388e3224e01fa165c085010e0b2a247c127010a0b941f384f507162eb4471838501ca3b54911933900fe123c0ce84d7145a01841e4456b90521724665856b218613dc30849eb8c6e35024d6ca83151a2a2c83c8a808e77018402f873a915726b44f58a29115530fe4d289e3144222aa470c0e9068e238472d4c3d857230a60f382248d6b1ad480a4c238c7240a24eac9d507112f163dc87af052e0b125e1c6f515092dce1758f2696d311944d44a258b7a419c2db49e7924a30845584439896210e482249e585ca0f9482a49a9a52233124cbc3e507ce2fc24a0c27303a9248613b83c891f703a463645cf8b9e15aa470cc15064517c62a78ed301d2) (ReplayFast.packedGroup 6 0x18f43e180830252238c2de83cb0a42147418c86a30d4219ec85783748097007c02581970d3620cc3b0853b0f6e1ebc13883b8832f007c02581970ad6070400e824b037e2f5c34a81e10e620f4c165837721920c22165c7a91da906fe12581c105d6007400f804b032e15ac165869503c21cc416c830f06ee3eb427a833b0b720c2c18681bf0ef10dde25e8c48861f007c02581c104960b6416586a10d2a1a8c2a781970ad613d42dc8121061e0f2c1bacabb15523a7455d87fd155e47a42268aa6861f07c417580190e1e0ddc28b8bf886130bac1c18385047204842d88c4900c90b661758ed50b4e08e41c4827303e22d5a165c1c1003e012c0f8820a849715c40e0422186ea2b6a10bc3d311c5070602589e11a79065e2a384cb0ed61af44f091a28097007c5cd804a80fb08f438b86e48097007c025807d003a0b2c2a781c1106e2f843e886950d42121c10b801523162f044a08196842f0bac00e8019010a0f5c3be830e832f0bac0ca8197042e1a420e0c2cb0a9e01f400e801f03821a84243804b0442462c042877d13a50886165854f00fa007400f81c10d42121c02582eb00320654348848d05b1070603e82eb0096007c0e0822123160214093877d07120674345422185d606540cb868b042f12341c141c18596007c2a7807d003a012c1e484870fae00642b581c1042e3eb41d4830906a2171c29e918b1822314425a4217803a0f242438019042e25048c580850efa3efa10bc2eb03ca42843be82971c46123410b82208383007400c856b003e092c23186670cca070427c849d1daa31b2165c57100f90a367fd83fc80fb012c00f84a71a79012e00f804b18b201f2129c49d0c2501f626b83ae8097007c1be86a1009615542ab854f26c1012e00f837d0d421a542b5804b1e0601f402f82cb04a6035c2e785f10eda44941de828c84a72d94129801311d23eca2f8c5cf0eda40d22e7c9dd099a27621bec56b003e12840258f030b9e123c471837d00761c7426680170eda27622e7c01f09420b2e16591b100fd139609484e516c916960308df686331a3c18c87d68a8f132c2a3457185d62dc400f45478ed62e1a27ac5210a3a274a272ca391a3d129e2aa8557245512862aa85570075123e13c8c1516fa1a2a1b0c9d506c11236151877c88ff1b3c2b887fc807700ec01e868c88b7120459e40b1802e00540584443890a15fa217c63d0c7e02c21fecea3158d0dde0f889d31ada0c7c290837686fb238c26b8fb3002e005401e837c87931a3434482a10ef90ebe107876d00290df68a2920886eb1d0456c430f8d2248240ce91f485b307c44e98d6d063e1df41a38f8e84f31a3481d868884971a5431984a7038648aa0cdc47708aa066a104c633090e08245c442378a421474344420b8d161494346420992e21a3200fc01f0bc609e40dcc3e9046d060e0c1905d085d068639e8ca883070d144f2404b80c6171c873401f930e007c2ef82790096177c2a7857f17fa025c2de8833142e17c480186f70a761862025c01f0bbe09e42b581670a9e177c61181b90a9e177c23f401f8f96012c4c3801e81ff0a441c1407b8702295200fc01f17fa01ea04ac6270da101ee04a807b003e03f419d848f1b2e060c1e583e5132e178429b81a10eee464407f8ab915760cec16f82ab12e62f6490d87e1071a16fc185830d06ea184c4b889a701f62e720d0c5e106760b7c47584a109961f0c2ab844113c24dcc122820906160e2418681950b4e2e7407d86128307007c19d8d9701fa0b7c18f832103063eb41d385c70a7a286c802830f01c203ec30985e117e24c2c1d7845309821cc416c409580f62f1c00f407b803e06841258167003e068412590df008e02541f283e707961ab4105837d1576011c155897317b201ec3f085bf206a178429b84b30c26147437b85b880f701ec40d437d96262ca458d90470a6e2da4259420b85ca18d42508f3106fa1c7476a90350bc2132c105437d8c6a199c9b9898b1691068600f9031173e20a40b3419383262ae20b3cab903262aea07fc53708e6338c1be4095812a007c07f80850342092c1d78abb2396059c2d280f282cf0ebc8c8808501120b945dd83271a7a075c14c8166875f021404482e5048612841c5812918fe2dcc040424b905217243f783af218614f40b041a185ca2e7c1a38829063e0c8478f81d7053203849b5921f094234f48c88abb2396059e55c8965156103fe86f82e501fe059c2478bf10bc214dc47180f309ea0c9c09086f703ea36941e4861303421ea469e4167905215ac2e785e10bca4914272801507f903fe86f82e5173e3d141a38829063e0c8424781f51d0e3694070845b0342178429b838d1a7a04842d389210c26274404580ff23222abc55d84ad2396119455c87e313ce25a204ac01f0d5a110c24680470fa2059c04480851fe2181404a41678886007c125848f02ce238c2f0801282cf092c247816701e613d45dd86f70b4e16b429b8612891f1794247448da1be007a245c3790101118e4468920888740c400f43739daa13441b9437985da30c2125c5c90495007e3e5804b130e007a1b9c23f06f24e242dd42c99b5a1cca141c5e10bca0a3205ac17f0c35007e00f8833181e02d2104cfad06e623a427885b883070b7c5f68383024204a42078ed0816b060c00f8833016a0a7415182a10885)))) (q (q (ReplayFast.packedGroup 6 0x5ec06880fb038a1ae435b86b101be12c484583df0bda30020e2c3b503d2115c97d81c5042a019420c8453225211cc6f8417b86aa05ea003c0b1000d12c61fd90ab08c7162c1ca44398a7a12b42a2861283d306ec17083b5234d05d6072835502ea05ee0c08dd482eb0d5402280cd01a203ec0bd92fb02ea12c4239905d056e30a20bdc01d08c505d697d845321da019415e85e281bf0d5402286a522de07a406f905d08f605ec25984b125f6146c22a84391839037e3528355008a45bc06f816902ea01fc6ea847701a212cc25884f30bf343b4123806483d307a415b82248a6714cc25745e3844a0c7420c453f8112021415b8225182a10620bdc355008a375425984b102f613cc876916500c90e561ca8af088c700e4222c1bb03c6088a1f6c9171a9a2f643108d571962014c23143eb8c661a5c33243e98a36149c30c437390521fb43f585d119d50dbe1a28ddd003d0c46319869504161a9a0cfc19f0f8e1f14105868b0eda1b5c792801484d72a8459a8a8884cf2b846918b0a82771c8456e40b18162178c40e801f06e61dd42fc40b18bc602c41b7813b0ede1114406413b86de04ec2f180b1101a20443b88b8282770dbc1f480b10bc6099c135813b0622201c77980091512145c95243e986de02c41f583ec86df02c42f1836f209a0fa2254c71713da1ec21f8c27104ee107a1f4c0b106de0fa21f7c1cb0ccd0fa682885f886df02c41f484cb07de12a42f1854f06dd0fbe265876f0bc62e1c4f08f030b7a14fc65a43e9816212a4188c5e31a0204ee3b8813a84d7367c1f783f0816302c42f1831083db08a404a416592761e42058c5e304d60fa40588165183e20320b2c5e306362aac7c485e3063502c613581ed0bc618042a78bff02ca02c22fcc5e3063617e481a460184d607b42fc86ba87d309ac1f445718df61bf443243e98bc60fa4408426b895207b4300826a86eb1654553426b8ae2153c41085e306ea09ac05885e3168a34ea1bac5710a9e178c1ba80b102c6301a300c4a90bc607b42a78571024e1804058481794ba0cc4520481580861e1a3ebc705119d18062f1860083db178c0f683ef10211f462c78a908eeb1dd440647c1808616b615688b511e507b641281ed156d15c62a785e30b5907b68ef854f010a178c1f7813b054230940f691df031620845c0881723be178c09d82a1204a0ca41728bcd03164bb468285708f5318cc8b445718bc634846db85bf071a15c22fcc5f91ac51e963b387468f431a8c66944878876121a393c7270f650dd6043854f090a0dd425e8b548ed318cc34986888c03153c88285250afd05962a7816902ca18045db40b1802602c213ecf7304fa30aa1f8cd9f0ed218ec1f890328f3b04541b6477f8c7e27223bdc1c30941145e16e85168eef07ac8b0451781ca145a39cc58b13b51af635e8ab28e432b2c2268b068b5b16f42d6857e83db41940f6843b0afd1c56319909283db02241dc81ed01011af65538e5d155d071e5c581c700c91a9e31990cc8d07106c21090c921da09dc0a283c68d030d1c4e2467b9a4e2aba1d7c6a5075d129e3f784a70fd5196e5688adb157a369c56b46458f4a0a4437246018b5a16f20f6c3ef03da0b9c19345f78686011461e45f3940e362450145f1808a3fc22e7cb0918422c4a2e6c1c7043d16b628e843b144909ae13581651029169e1aa8da08b4b070c7ea45718b9a3d7a2b5c63d0c7e02022a3c6a5043d0fb61f68ef28a474ccc1b6451786720c8227cc2bd1ba509ce5f180650fe609cc33344e5857e089c13a87b289af107499b8420894f35f476043758be60224242912b06e9127631e863f00fd122e5ec92bf1571116e31e845b002d118e1cd8efe885f2c6458386f516490ff60f49160878743241c143bd88ee12aa1dccce909a228940309062875f07a434743a98876325a1bec4870d110de631e87c886eb0dd483243778cf60c8a1bacce309ea24e21b9c5f718310d463b68fc88633121c13c430f83d60d148208d8086131d049324073905201ca16cc237087609e214cc6a321b9078688689c8837f1db437541b9837200f20cbc353138900f600f804b032e18f431f863b007a049c0b682d8807b007c5cd8987003e065c01e867b0d4618cc31d863d0f8a012c2f081bf0252004c4ea8129002642bc0f083e50b4a0de45d6837283c320a42e490c316ea3fd20dfc63f0c7a253201ec01f032e18ec31f863d0096177c2f0803d090e06fc60a848d0d1d06fe0df90b90d1e020414c8378837f492414e848a807b007c025819703c206fc2f086330c7618fc31e87c50fa21f5c41483090d0600f485c81291fea275473b84d1096a0d442d24309896612ac01b83c31fe90b66042807f05da092a149cc950029065e4c3804b003e065c34d823f052632542f28014847f148c2938688832f065c025801f1a7a1f1c2aa854f0b5a0a4c11f808502da0e2c893819d0efa396211fc015047e0e2c24782a30d420b2e2438e20852734f40cb804b243e179481a424b8f820e2a10bc29705261a2a0f0c6050fa1070614c829d0d1506fe30087d0832f012c00f88951a7a07c44f0404b803e2e6c00f804b0c7618fc31e87c3032e06fc272842f010201fc4a791190efa42e435085890cb906fe10b8082832f007c025863b0c7e18f43e1819709ca25320cbc56b003e012c31d86330c7e) (q (ReplayFast.packedGroup 6 0x29ac52f91b914c502e605c807e8cbb203c0b6880c81d72a941688a8c807303ac01c443995a6197452442318d4211f459f8527087107ee11888a911b607ea513c1811072108a512c2dd204603a464e8b3091871aa446147a58f4a206250dc2710061285e15d83e10841284e53586f514cd0dfe27e88e906fd068652c8e2d06520cbc0d08839104a29cc0178a5b142628ec1728e5b022103fe172841901fe09941c140ff85ca03fc04c41a19476060452c81a11426108420e8a1304de3b6c87e8a17101e29ca50bca13005e1c3c52d4a1387be0f4c539802f14b5068651d81811426068450b8030834328ec0c08a130342108c1608a1a834329c451d81811402289c009853b142616fc1c688e9144a0f2c1ef83f714e606848fb4a25947606045124a279476284c0c083dd083a2896210826f14373b545324a1383022804509801301ca06047e091069427060429d8a130c2d285e1db9082942717845324a01857645ca40ccc7d1dea28022f6c3df10323bd440785ed052e004a500c5ed002527be7e6808311d20dca3d4c4cd00fd0b8e24187a885c30b84171807e93db034419c830c93cf033c03f472f8e5e0fba2a3c5ed0a8d27761a98f4693b713cc18545ef883a108c14a80988a8f17bc00942ed85da01fa272c1eb0d3e360487b81692082448c887863f0d1e03bc07085472216012427281d30445151e0f5869f0d1e42ec00982b9187a151c25186c90f6527661a1914a93a3242c29086e4939f1d6c3ae8012938300646668fbf0a4a1df23a2c9a7138113763a284dd0f0d272616f83888bc7178c567479391d21e4a4e2c6e50a421ba24d5c76b1bdd269e2a9855100fd266e1f28f5c932f021c04483f291ef2d0487b48f595922b34561844b15890dfe1c2837f028201923f8d00b16ca01fa3b7c55517951d561228b468d1b1d541e687fc8aef20e42bb459187f2446a2a2c5eb1edd123631e848308c315fc2f384398b061dbc2bf44058fe21642059d2a511ee195c4cb87c30aa2154c03f899b01661a5c0e18d3122863c743338329008e1cf437684b30a561e545b58b8081674a9447b8657132e154c2a887c70f8602cc2c28c690bd6004c904903b05460c9a059d2a5132e15442a9807f03e202ca0aeca570e82293a059c99701664a9447b865713361f0c2a8855300fe1a3434e8b81134e1a9402387c70d2226ac0ae88f5066a14dc18f84ad08c21514202843882bb449439e804702ba14ac28d89c500261234194936482bb12b42a2815d1e7527165598b6b13631bbc55749ab81e24a924d3c65711ee4a944cb87c30aa2154c03f85e917f607c488486909337153c57d468da08a1a340f2804682bb11842a284fb08721fcc0ae911a932f195c95288f70b0615fc2eb816b0bbe179c2f489970026443c16e82791e421a7439e876d091a4d941948afb0f9a25445de8a490b321fec570499791ee4a940778582839f09d40e74279847e09e24bdc7c7172523de952847d0caf195c52988f715b925c64b88add17de4bbc568497192e22fbc2ca92ef157d25c6565858925de2bb24b2c3d70705257e3b5876d002524e61eb8012921b034448640fb906203ea0bdd1490d22253460a40fb869224e40bd83b505ba07ac88b911f121a0ec407d9041042a108a4abc065057a19820bdc7c50c7a18fc0bd8c78928f1a2c105877c9273251c952834905ba07ac88b911f121a447449c80ef1036443c06986910ed644ec6be494f8aae155403f494d82da357a4a3c6a310562f4a4a2c741163d24e6894911e926f43241eb841e924307ac34f88428ec71d8c3b0801291ff2cdc2c348eb90622f2420e48e388f6385a421c63b108523660588af891a302c457d48cf904a3f12465c2650131225619c8e5a802f011400b481b8eee00ec0f58b2b16fa05a4191848322b117f62fe85fb00250a3e3fd828f0ffd1aee1aa8be48cbb165c56040838fde174c6e4408186760c3203fc083010201fc00943bb9c8e10f4346423b962a02c457a419787761fb201bcc2d0ea6143c33b40178a861adc25940138d76005400b8013006e253c40d91190b12163432e8a01119608ec0cb88949197005400980170d76253c40d91190b1a0d1c5004895803e3592446c6b317d1206e00b8013002a206a35dc88d144e1aea446c0150026005c70a86bb8d763bca420c5430959206e6528f669023150c34e84b2900f20bc6f5477585ba27ba3b8c0e701c60a4c01c476f8afa05ac13c43c988fa33c47a1851b079100ee595848303d61a64319820b0eee309401d82e71ada26c467a472185ba3fb2109c83704251c3650e80b1146d1c064e78c128d7302c4556449da17641721bec3a903c208dc1be41e18c7e12742b58083217102a64e480a903c119be7088b288c5f2bcc57e86f515ed178e57085e30b2a2c9a300c7011425178e48c85e30c5e1804594462f95c2165c2fc8a568bc72b842cb8a570bc62aec58a869b0db11806248826716162c8c37f8e7914e60dbc57f45f990522e7a2f1c66f003e2bfa299c0e923a913ce0e5806489a307ac5d044b183661bfc4e744738c4618b4386445789260b4c386862f1191114e31d86a3061d07a611b84d0838b18cc60e8b2b07ba2df20bdc0cd11b105d6229801708e614ca06fcd8d01d20d54072817b01a203ec06f85370a7a41741ed85f881bf01141aa817501c2) (ReplayFast.packedGroup 6 0x4a9429585d7190500d696486ed0fc23dcc80b80350b822aa453d82dd1fda4a9201ac12f006a31bc067819b8b162852067c58b1dfd00d65688aab14fa1c8495440338282046c05880150e321c440258d39025e1bb401a803301ba033c0cd8aef133a2bc450c8aed15ce2a543e6874312a625644a88c0917b224fc5de85130fae3dcc0fc40cf95ba2a4c56f8ae1133228540678ad683371bb438887191a7204bc058804b023600540a080dd000e1c7476a871b0a92162c5928b27136a28bc5508b1100121d0c5448ab702fe43b40b987fb12ea25cc4bb88fd17b224fc2c487d71ee6218c4788787008611b42bc92a501b603441a5810682e7175c80582dd066a067a01ac14102361c4401a80dd81ba2b6a0a0c71d1daa34e42a792ef0bbe05042db84cd023f047c03f4035802a046c38e8ed51a7200d45888ad70b162b9c2a792ef0bbe05042db84cd023e243a01ac7190162046c0258d39025e1bb401a8add15262b7c5708999142a033e3e6874312a62dac5ec87e11ee627a201ac11b01621c640258d39025e1bb401a898d14162a845518aa50f9a1d0c4a9895912a230245ec893f124e2ef43f187d70f1219dc3fe825b1d261f6201ac6ed0e221c6469c80b10096046c00a80070e3a3b5438d8173006a2c9c3e6895317b21f8c80b838d1576033c54640358dda1c4438c80b10096046c00a81731a72001c38e8ed50e361d0c01a87fd12ea25cc4288bd90f9a1f8c80b8ab7071a2a24067c2dd066a3fb4307830d0882033c3d48ef6806b046c05880150dda1c4438c804b02e61d0c69c80070e3a3b5438d8635079e0f3401a89f3145e2adc0cd896912c624945de87fb0bae402c01b88490ade002454482dd066a43b40cfc60f13ce0c320cdc7e3202e0e3454482dd08ba27b49524035879a0f3c3a187cd12b230245b5893f124e144c0498677006a39ea0b9cb2913ee28cc592824f0f9a25644a88c09127e2ef428987fd1d7a0f3c73d41418c6a195200ac7110e3a3b5469c871b0282066c26586d702e600542a785df167e16dc1639218802b00540f781a282e7066c36b84cb0282007438e8ed51a721c6c388863502e61794851854f0d4e06540cf8b89190e094c344419f8d2e44420cdc14102361c7476a804b0c6a4bbc0cd819f0dd63ae40d18087218e25c20d1c01d0d4d067e0a0876b169600520cdc241037d050608d871d1daa050403f84cd033625c20a0c71d1daa155c8d48d39023e046c2dd86d70e22012c31a811f1daa155c2db85e50bbe004c05885570f920ff492b411b8e3a3b540258d390e3218d408d801b0aae047c2db91a90bbe179400f86951a560c643e48511015a20dc30483c1029d046e38e8ed50c6a046c03f900b099a491400f8695038206fa08dc1410e3a3b540258d390c6a046c00f8695033e1f242d881a30ed6439410541418e3a3b5469c863516de153c00f8695059616e426586d706fa34bc7228141032a0054643817304a50b2e2f285e10b56068e00990d1037d050600e81ef0621012e0dc804b0162177c921804b0bca178469c81210e3a3b5400981a30bbe1c642eb81412331068e0d1921f0b75068e893912d170d050637684cd0db60a0c1c583890796068a025cd39024205043aa814d01621c64388804b0e36432441d8466828334e4090876f05061c743f8814100fe23a40a5855706c105063f889e1099616f40a0812900ca12ec03f428385d60bb2139c455077908fe0c0861284630f4c1d2902f01f61fb20a3c7bb0fc2157c32740fb89fa107420d814704e20192070c3b501f61fb2039c0e501c201ca0b0c1e102c1082646c8b2283c305ec5758adb0b121a0456441d38d421f6a071c0e3221d05ee1a380e902f61f1c63089a682f70d1c7328b2d090a074c0b6817b0f8a23820e9c9f903a505ee59684851cca05b44708b7d05ce0ba40bd41d3a29215f46b641ab82da123a0b0c01f15f1040e3518345020504fe1188c168207158c650826d03a5034e5cd801e80e7116c03f403d8b92129400f80b1007a01cc4148ba70faa314c1ac84a680e720a4039801f01a618cc79840d3894a007c058807301a600f425387a10aae1fac3f782770cfa3bdc91a40d380e6155c252801f016200f49588b6d105635f43f78bc916ea16ec20a90630f920d041bb8bae80e7129400f80b1007a06ac081807325622db44158be11afa1fbc450841512821f242aa807f01a61a843e485551b1e102c14185e11c460b2a069d02700e7007c08181ab016200f4069869500e62f8c20a82730fe6199c3e4877b1ae901ce00f80d30d2a040c058803d027e08fc039413f803e06ac069813f003a007c34a92ef10521444104413f8d2a040c25085bb027e20a476240d3894a02c401e80d31052129a081c63d0c7e01fa069c4a501a601846be810281a706ac00f80b1007a1054069807f0aaa0de2069c0d3003e06ac058803d082a2dc4867806506e620a427b816083574c8c252801f016213c40d586950e6a09dc7a641ab83560ea40f081e885b3120c64b41ab8a421df40d580850ad60b622a9c58d15c514ce21c8533134e1f1c1ad88fa8a67323c2a983470a65209e151801280f701ec52b45fb8bf6422221cc54f087107960f28ba0894b12945168ad28d6717445e444a5945a12943598ac1145a209c2cb8f08945b129434d801e91b7021c0428780901b))) (q (ReplayFast.packedGroup 6 0x10e62ca8a78882f0efc4c385b4868f18f407741fb850e07ea0d5c1ab26e1042602284450a8631ac25a8433019a26e408442b98bd640e20d5c7dd03561552102c0b115ed074e41c82c303a506ae0d584fd0b3215f20e9c543210d06ae2be81ab0fba18bc2ef858b0b5506ae646883904a216542bc41698a760812039c07302d216aa039c1d30356120c06a8073191a1f741a38983064e1544074869b057213f21a3c1d301e235b44d38bd483a706ac88e9370835706ac4e989a703a6160c18ec9d301de0c7431e869083a706ac4e989a7068e161c0e983af8bce17ac0094347991a06ac3ee89d301e203bc31e8f2100263f44263862e85b31a7c0f5868e8573166c21741d383e6366c79041ab83a605a42d5848301aa06aa0e9cc8d0ec605a42d587dd01e2074a0d5c7dd191a1d7c33781ab085e1d8c0b485ab01e21cf43438323064e0ca420b41d3979e18ba0d5cc8d0ec605a42d580f100e612440bd843917a905a66468b9b0fba10bc2c78073991a1bb42bc869d00e6021c2a9937080e715e40b48c8d00e611dc0d5888d03a6011a0d5c7dd085e0ae430485aa80e715e40d58169075e323416c80d50fba05a403984b306420c9c19f834703e610bc009854302ee31943ee848b0b7e184c2f2862e896715d49b841ab8af212cc0d5833f26e106ae3ee8c8d01aa074c217854305b205a4039869d06420c8c2ba81f10d0a30540d5817707ce184c08385bf019a48b468341d390660d1c0e944b38af2323427e82b90b561f7429c42d9857216ac3ee8c8d0d3a0b6423d8477096613f429cc593173610ba259c0e5052626e216cc16905b203941d7c0471022323216ccc8d0d3a33340b487630d1e325c0f989b90026011c29c84b28573323434e847d199a0ae407882d88573323434e847d199a269c2c14169991a1bb40f58173057205a42d580f109a211f419387c3129905a664687dd0dda05a41a2842f0686164c27e42b983d642ec34e80130ec60ae42a187b282d307ac85d81730d3a360487b816900261d8c14a8c3d075e128c3d94205904608122abc7b11bca1e022a9c8390ec63e842a942d98ec60b6407745538ec6004c15d87b08aa3120c24280f1052603ba13cc5510b05038e2a885830afe039c07182788aa31f0c59789a68863120c242877081171bf437a8c3e80e7464437683290aa2155c2a982dd0ac632743b1843117a24d9418f801303e226e42408c970c5e022c03944318ac615442ab85530ad61bb48c885570aa6158c2a8855f086210bc16e8c9d0ec644a4322812d0af2163c2d546458aae20e48c845638aa610c416e85570aa20ca48c886ed0c8a067c8118f8d032a34cc811819f1f1a06542b180e905ba192c1fb830a8c97379428c8c670d8119162af85ab0abe10c421786098b1615f22d5cae90dea2b92218c4310aad154e2af85572322284c2a9832d085e20d462d457d95b21bd456a4579958e1bd4561455f8aae0ca48c88a710abe2a2c196842f106a1f522afc557232220e48c883290aa2155c2af821b01ca411c0c08a008aeb0f6c1ee801284370b7410d4563a252067a2afc5630aa2155c8c8855f0aea149c1284575a32214e4376812d0f5e001c317456b944a18ba2b1cc8f0aa2155c42e91910aa2155c2af8acd240a10ba2afc835173d155e9b88ab88aa315449b88551142613f41988555885e10c621891908aa72f0c5404551a32229c452a832b06622a2c55c8d51085d13f652786f51495137641c90ed083a106c0bf84bb858201920b1c547102504b634e85390f5d00660968163003104b68b181630259129e8c0936d0a8d128661687531eb1123e820831e891b060441c86ba88a7192c752430f905235da081c6a3061e114c7a282e705ba012408144738d423e2a236c16901e5119e681891e88a705cc229445b8bb22f9a220c47d2679105606a8c4286e706b41b984928817060419f842087fb03543e443c1934e408c73281e7166d0ef62938a05104e107a1d4c5eb01ce2fea1bec1d9200d0de634c81c5201d0dde16a80c106010dce3dd87bf13090d8e33c900282af055c0ac925c86c3072c22c8fec822f05ac89240b98072045c05c43198e820d8a188c00108e50bb630f84dc80e7253c03942e9934e23fa165c7cb0081096e14b864484a70b9c47d4241929e4a3a0fccd1d050507be16e89ec837f154424641a385ca266a0cfc2dd112906160c2803c82e7453c06a411d992600f206ac2e701a901fe08e807e822f045c03f4123824601fa077c0ef00fd032e065807e819b033403f4129825201fa056c0ad00fd0356174807e8037006c06a40d78036035a096c01b0259006600c812c81e7006407941418a6e11e4255411b904a414440c411395a6154c52440dd94fe00bc54b40a78012239a025c16114a100d60788e3280670f2c20e401593f2139c03f40098282046c38880dd00660ca40a0811b0162005400387190e3a3b540258d39025e1c6c3768635006a2c944f98b27136a28bc5508add16222bb400487430a922a2455b90ed0eea29bc06781730ff625cc4bb897917b224fc7b9878903fa249c3eb87e110ca19dc339856708d63dac431884508da15d43de8b390226029a067cebd0552368a01ac1410236005438c804b1a721c7438d938f1daa00d4058845e806b1bb40678035242d033e3a1896b12c624fc5de87870ff6) (q (ReplayFast.packedGroup 6 0x125477f416197b20e4c3f2901709d208140f088b705a221ec43f88851096125412c8f0f161602f61b683cf0229002e60582d107260c0c5ec87e5026a405c27480231ab60d5c0f088c900160cbc05e89f3160e188c498400b85a223245ec901703561b1c605839306061f9409a84e9086e008c6ad80b7040a0d5c0f088b705de058458389e316163ef419682591e1e0684490836d1602027c3158629108e002c44588a907c105865ec83930fca04d480b84e90046078445b82d1092a124c4258869111621fc454816104aa08ca21bc0b70726302c6ad8357163e0cbc5288ab505a20c0c102835f05de049405d8329030239a45758dd506ae02dc21b42cd8c6a200a05bcbd903c20d5c05b89b5040a1e0c56e827d1146221402e8b2707261f9480b88b718160b44001845706061584060825511920f841b540b797b208143c190170dfe3c041c98db70fca22dc05b857115c2000c22b8133146a0b340c48f5b114d115e0128bd9202e1bfc1c987e509d23c046db81e1116e0b4442588690146222c44888a9119206dc16680a508ad15c605b802517b2405c37f83930fca13a47808db703c222dc60582d100ba09f4434888511462244166825505fe0cb40db800508af062499a425597b201741c987e5202e22dc16885610182232408a815504a902de5ec8393040a1f743c187e50b7e405c27486ed1e0236dc0f088b718160b44177835f1ab60c0c194832d065e008c09a81a1109621a4432888b10fe22a40b085610182232412a83cb07c227ec8358aff016e03546c08f9f16290f861e683cf1dce1e7212ac94b23920954773420581620814556405780ae252a166c39305a20dac51a828700ad0816058835715f605a60b480b108ae0b341f082050b8a15c457c45c5904a413c77a80128ae3302c1688ba917b23c040f083930fca405c2748dc100b2240c05885c50b162b8a102c45704090f8622b80b115ee209440f42cd904a0bbc194832d065e068418d854707c20adc21081810599115e058816907262f646db8af882d302c40f08c0b17b20e4c1688783202e1f9437684e90d72197436386fd035619bc0b48ba905fe37042b88059126a115c4ef82d115a6158406086859ec6232222bc6fd09d2115c2b08ad282d320841778329065a068416186ab02d21ec43b3801307c63e92340ca170a8d19fe2b08efe8cf3106c8c186828cdf0d5c468466993e626d459d465d81622bdc41087591ed118be2c78ae28147098489080a286af18bc1ab853915fd18be1ab862e8b6b0da41b681551d050d5e2da88370cba1f541ab802e8b6b19746058bd907262ad480b8db70dfe1bb45598aaf0c6a16d41948daf005d16d61778b97034e199c35785b48cbb261c32e8505155d19764c38833181619fc52e89cb065638ea32dc63b06c50956038811483c328546058a1d0e1a196c517801f0cba02ec06289ff03c22884282901b005d07866058bd905de078450189cb06522834427922917ad078635186b50db2078437f82548cbb007c035806900ce0144026804f07260b4417f830306523d1c61f81b306de280a081c63b0205196e2cc89ff0c9328740c5879e814719240514655857620e40c08a27084223a4899464b934e3ac2322c2dd20463e3472d462f816212ca304cfb3002517e62598a73065a2c9a120c94f048239dc2dd45e38d26001a2d5c12716c515f634f800687932ee43c842d78cca19a439b429b85ae21d2108d3650dbe0c8209fc9a70571044e08986a11869044e00f8af9014e12cc00f8af304222bf2053cee90d5a40b4089829b0c6a029c09f847d199a269a14dc1132062011c1e4829a822740c4816857d0372044a2bec4b30b6a0efa1e4c6ad0c660f222bcc53d08b212d2267c3a90ed64512053c6350d5a029c00f86670cca262c22c8455099d15ae31a87f90e32262c33289d10dd1158e31a87f90e321b74332890b08b211540448e6b099d157e4a787c88a6705e449b44cf8dca1ba429084ce809714e402584b286131f0c4d386890d161214862404b809614cc2af934506de2be2025c30900963d12184c04b186a0c222afc1b904110c2611087410fee05741848b1b1d8e031457b81b9077e3a742af919106de2cd41958a6a8abf20dc5ef93428a67012c61a4309807a082657c874115ed012e29980b109660c243a082091592012c2cb8220861314cc0588209162e2c74110855f149e04c4184455f8b2e2b1a299caf90a722bdc3a08afe84131a848e582090d42472c2998205163914ce35091cb0e7e08ea259c9871575093e1278b12889b1134700445d8d2a390a1e0c63b08b90d8e3ab86e486b71d047f3417b8d4a328204cc3df067e0604205841d04de026476d874682c3032400286e081030b74040413182c204c40bd89dd0537007c556421188962bd20bdc53902f6007c57f817b02c2314c41481310325060e12983c082c317e4299856b02c20ae473285e7030505860988ab9077e158c29c8f45026215ac35189ad06b639d42998161057203a45968e650abe025c2eb85e704220d8c009832507962df414d90430dd60954259896912e620042f1456b9e8a158c0bd86be8ac73d1480d8c8f0a662e7c3e780e90abf317c2c0455592d21f922a8c2a31c3114e640e80b117462ab227ed14d0cba1d1c00944b3922e1af4554448b8cb62b62222c59714f5) (ReplayFast.packedGroup 6 0x1c64001872f023a00c4619411d8ff2047438c86650dba158c93b411d849a054a001c1f7017e045c510863b0e3219943fc8a070ad6262c6ef86e50dd21c343ab876d09da000c0098a0b0b9217940fc837107fd045e08e8a2f022e283208ec11d1456191c0fb8091012628340db82050f9a256449f88530f2217cc37681550fd90816198832d13fe281c48683b51b9106de4188a0c823b02fc0fb811d105e28320d7c1d71085047631d87570e261b9437187b10f5e12a414884eb058a2f244034117823a287205fc0bf022e28bc0c4c33113fe192450a4117817e0ca44b787d4822b303450640bf809e0144033806900d6013408a8c3f0122024c08b8a2f0d3628ac05f830f14661bfc3c8893d127622745ec8eab0fc6069c1c68cbe817f07dc08b8a2f0d3628ac027805100ce01a4035804d022a30fc31d85f3113a24f405f8a33031202440498f4b0f221cf437686e5264609a401841899052020a05fc091012602fa08bc7cd12b2214c048808d040e075c08a81f70be618ec0c487c705c2066c50c84830d2215fc08b8582831318ec0cd8a191b1e28720aac3b5141904d634b81338192284208ac69714221a5451780c98b2a285205ec7fd0ff6056405e89df143a2ce205ec5d915c5029674982ac8143295c2598a09164d01b631a83ee80af00147be404185ba3faa012c1790c1a273c8fb400b8696289a003c2bd00c900166058205000e00142fc800b1d162b82005cc0b07260814003800506ae2c9c5398893161602dc591800b034e2f6457f802500821f9c2e08ae080831bec12a8b1c804b08140038c0b06ae2c9c0028a73016e0e4c16885f905fe002c73989fb03c22f6402087e715c20094434893310c206a473680c111920c440d7404180160094605820506ae001c593800514e639cc0f0884b111621a4454886111262c2c05b8b2315fe178c020839305a217e417f81a913f622dc77f8e6d018223240d781350c522c741198b15001204540a88552808308140038aba800b01040fb800b004a078445b8bd907260b4480b87e504c213a442580a3111623240368057000a0624291407183a623a47e04041840a02dc0038b2306ae2c9c45b8c0b17b20e4c16887e5026637041b5832f15760f2c2468a56800f2f6400381f701420174038400780822f641c980070fca302c1778e2d01920f82050c007155101c65ec901707261f94274800b04c200940f088b705a2212c051888b00e101b600588b71296062402b404186ae2adc003c357016e01b44f98007001600940f088b717b20e4c80b87e504c213a405080411296062405281b31f7a1b2c005802517b2405c1c987e509d209840f0886105a223247368efe814b2f6480b83930fca13a4005802503c20b44051805711910106005802517b2405c1c987e509d209840f0800700da028442588c510fe0d5c07a8c0b05a20104051833305fe23242b082f481430d5c05b8b1f116e302c1c987dd05a20bbc1af812f026637041b58329107206041e584d680db001c45b8c0b17b20e4c16882ef0fca028403681331b8203241b581a107961232038c8c900ae00140c480bd06d1015e0058bd9202e09841c987e509d20784012886911522194447884b111622dc16881b7196208cc052811500e2055402b406d801600945ec901707261f94274826103c2212c44588610142001c45b82d105de20e40c080c901460b2c46481a10d760f2c4a591c90312029477f811500da39b2050cbd9202e0e4c3f284e9000e002c01280b703c20b440018af90142017405188c903164742050c0b715b5001e05b8357000e2c7c12c8a50800f0d5c1b68a530142001a12ac711059902861ab839318160b44437400786ae0db412a80070fba0bbc1af8a6f10720cf4050436d84aa001c6058bd907261f741af87e501920db41f0cdc105950db641c82ef065202840d042cb85a20784005802517b20e4c3f2901709d2028c4648261181619fc17f40c980162f6480b826107261f942748025016e078460582d111260cb417f8dc11f7a19fc06442558016009405b81e118162f641c982d104aa405c3f284e904c20db444982cb065a37043e68fbd10a214b21b6c35704b228ec2be8a4884b316641b6425580160d5c12a400780160d5c12c800704ab2bec2f1857d0f0a2c1a003c35717b2405c003825486db002c5ec901704c20e4c3f284e9004a078460582d1065e370a003c6ed0bc6001c6ef81aa84b314ec41c8bd90726405c3f286ed0b7e1ebc293861084ab002c5ec901704c20e4c3f284e9004a078460582d114920cbc2cc8dc2826b008c2e085610d0a2192050c2c30aea108433c817903a6004c0248c3c813f14ec6f287b71bce1e4a005cc0b05a20e4c1818023016e078445b8bd9202e1f9427481350016191c050809f10963ef444588c90d9616d2064cbd9202e0d5c45b82d111920104365894a813f302c168839306062f643f2856718160b441c98303116e2f6480b825906da027c78781550fca04d46ad80c9065e393a0b0c839081503261ab8adc8143302c168839306062f643f28135202e356c1ab81e1116e1584050816104b23c3c1b68155022a222443e80c882c302842b0813509d2008c425887f019303241978adc8017302c168839306062f643f28135202e13a40118d5b06ae0784005856101420584064832f160e))))) (q (q (q (ReplayFast.packedGroup 6 0x2440468009145e022c0378a330f9a2564429820703ae07dc0478335140e17cc02b87110c6a282c17283d3041e33ec3719141064e03bc12184c90025023e04989ff012202340048a2f011601bc51987cd12b2214c10381d712b6220c08b81a7011e04545058057140e0b7418f832301b603e405d83f4822b0b9485f4093812202340048a2f011601bc51987cd12b2214c10381d7141a0cfc0498a1920463e4c50380571415024e3868009145e022c3e68951177a024c3ff85d70239024e048808d001228bc3e6895910a6081c0eb83cb0126235a05fc009145e1c340458c090bae02fc08a89ff023b283441c825117dd04560048a2f0b2602fe3868009145e1f344a88bbd0ffa0f2c048808d12b2214c10381d714322854049859913fd024e8ab8a0c81171c340338069009e01ac02680510006399c0048a2f14561d0c5a78f4a80df01bc5038451143901be0fb82ef0116256442985f300de2872045cee50013000c00f8a1c800728340498a070012013c035805100d201340338003115607dc05f8a2f022a28ac0458c3f026a28cc0cd819903a1022e08a8a2b0126281c05f8a2f00121f1c3e2808b0e4628cc02b8d3d1415022e08a8a2b017e28bc0458152822b024c50380bf145e022c027806b00a201a40268067000622ac0aa811d12c228ca05fc093140e022c027806b00a201a40268067000622ac6a98a2b141e0552049c2dd0011022e004808b0012024c08a8a2e81270cb4045c2dd140d0026027806b00a201a40268067000622ac04880930012069c0458c3f0c4202fc51586ef0ca2245c0b240c98b32285205fc0bf146628346428a1c817f013c028806700d201ac026808b187e03245178009034e000c4558091011a04d47fd8a07122a247c5de88571d56080c194833103ae28344ff831f204602fc1e583df143228dc7a7858f145642ec50840c98006013c028806700d201ac026808b187e00240d380c9009e01ac0288069009a019c455809101263aac44d889d122e24f47fd8a33094a28ac02586ef0f150326027806b00a201a40268067000622ac0458c3f0012069c048809318ae1a6c515804b0dde1e2c49e89191ff604cc519408b8012069c001808b145e1a540db8a2b0096032462b8eaa836f022c51786951731022e0048633034e045c1968a070386022c6a041af8cb20732064c6e71e9502fe048808d1d56080c19481d7141a15d418f408b929e2872004c04f00d60144034804d00ce000c45580bf140e022c5178009146604d40648a20826b0cb40d9886b18363aaa064c04f00d60144034804d00ce000c455808b145e02fc503832d001228cc08e8a2b0c661a4c5c58e7f190e022c51780bf140e0cb463a86ed0c66013c035805100d2013403380031156022c51780bf140e0cb40048a33023a28ac048808d10a6081c0eb80c9142242ec3e6895303c2282c5ec8d090fc616fc506838d143a16ac0908b670481047604880930de20472004c08b145e02fc503832d0012066c515804f00d60144034804d00ce000c455813502a900260048a2b03370cb4027806b00a201a402680671e5a30fc0d9811680130cb4027806b00a201a40268067000622ac004815580d601a40338051009a013c61f8d891836349a004c6330011022e0458a33000604ce01e8a1c8117000c05f8a07009e01ac0288069009a019c455808b141a354c0018091012628ac025878d127607840aa8a0a822b28341958b5a811701ac034806700a20134376808b0c663db205fc0bf022a28ba05fc19b1432032450884411439000e05f8003141a0d345178133145e18ec50a80b30b16286423e84cf182d054e73f81a7022d00260488093022e1f340d389590cce24fc6174003800628cc048806b00d2019c028804d0126013c0a98a2b001230fc37f8791000628cc503804f00a2019c034806b009a002461f81b3017e18ec048808d127a24ec44e81e11b12080c5068a0b0652075c10585750e1d04761e487cc8013047405f863b0cce002450e4153823a054c73e8a2082a7054c5038a0d000628cc05f884303ae06dc44d81e11416214c4ac83d30ab238f451781b9068220d444f8dd10031054e0a9811d140e01ac034806700a201340278e7d187e09a405f88431d7202fc42181d7036e214c4ac8e3d145e05560dc8a1c82a71d5c5038003146602fc31d806b00d2019c028804d009e055461f81f902a608140d781b6840b226c0f08a0b16a60e8c50641f9809e0144033806900d6013405f8155187e000c5198499108614c421d81d7050606dc50580051135054e027805100ce01a4035804d02aa30fc3ab8a07000628cc31d815303ae06dc44d81e114160e243728dcb024228720dbc1b3012202341014153817e210a08eca070c7607dc035806900ce0144026804f034e262c0a98c3f03a207544a08199032a09d408e8363145504760018a33017e18ec04880930dfe0474517868b04161cf43b6878b002624ec1ab8a0d12ca282a0a9c15314190556388865a82a707dc4c58a07017e054c0aa802d1455055650381f71316054c0d38003146602fc31d8091012604745178e6108ba397c0cc86ed0d16082c39e876d00261e3449d8bd906ae1f8c505838d12c9054e0d386630cb60474517863b03ee287405886e9014e49da08ec32d022f1f345d88eaa8007045c510863b017e) (q (ReplayFast.packedGroup 6 0xa364738afb0b322b4a11bc18106720e7c1e9841d107203fa109c47d0d3a33340df89a701de160a0dcc953016e29fa0c9c37922cd01de03b88b2830b01a44d34155866a150429d857509b9044e51f803081a70b0c33040a790721aac16182c91fd1020611b8486803f044c06980a706a602043e288e7003e0dbc098c63f0c7a03343bf40a7814e020422088e7037218f431d87c31dda055460385df0771044e0408633088102064c3846d01a6029c08981850262239c00f8c070bbe153c2bf84430782120c1708aaf032625a490d838d01de02045f5896c832706ac06980a712320a340d3833b2009061655580a724d5044e069811313ba1102089c0d311ce0cec69882dd0abd042e0bb80e50215035e06b818e81a7239c06985390966115c22e8416814f14e4089850521be029a089cbfd0fba14e4089818514ee14e422e8185063a14e425987dd0532064a0c2c7dd0a72044c22e88370426061418ec3bf005e12ca0c2c5390a2226b2089cbc70225040e18e858681fb262c1c3403d88a211bc081882901fa00f453c40fd86b203f42228a3c807b27bc01e410388a2040c0c288e682071174228803d0a7212cc1df84a50882040c017403d807a239a1acc8e710521f541ac8c53094a172401e81b919964c8c6ba871f02fa346c30a446f88a211cc220445188a211b65cd844088bb06e4473445786de239a228c8e70a722ca422881b906de044c20b412382460e12228cab9106e2e7c3cc42c5858a194a02cc04300b223ca220c01f11cd10d60768fe4832b06540fa43478c6e10d433240c78182031c1a343ad875a2b3a21bc33d02e607ac89a442d96162c747dd8b2287ff164c524426d8e7a3082112c34313720c8a111c22304da08921fac3431ba9042635b8108819f1d2c06743ef83ea04521f6d1f70a761504299801287c318cc69e43c985be3b72128c251112e0772173c16d20d9074617381d0877703540778fe4876b239410243b1879626a21cec63b0ed61baa1c4c3b51d9d0d360f880f8855b017c393826d171509fe279909684af09345a6418d91761d8c8378012809f13ec3319096800302543138743009e063466b8001125a24ac492893b1dbd06364ba8977124a24fc76f40958c4e1d0c6d887fb12ea25cc492892b0ce2142c452404f8e86013c1568cd7000224bc495896b12761f844578786800309fc1a6815904a2225c12088ed04a61d0c4528095000225a44b5892510a224fc65e87cd0f1206340fe81dc80031f8c3f0813704ae136c103800109710ab64b9897717b224ac49f87e1114a1e1c26d8042809f09fc3a188ef11e6013c45a87fb1812435c8ca897303fa2f6449582ad0fc6095c04a434d84fe189c3a187fd109a26a4601847f12ea25cc4bb84db0a1624945ec892b127e32f43f180950f121e1c12b81fd092e1f02027c62711be09340ac85db1352013c237427f8c4e1d0c13f89771e9e3a4c143834d24d909fe3a1893f124e1e2413f8cbc86fb1d0c4ac8951127e2ef41b1ce930f11012e025836286f318dc31c80cc86e3022419e857518810db612f836b826e09821b4c1ab0fc10d8e4a28b1886af208c1ef8812869b4a0c49d4349838624021a3c25504090d16864841a8007000c33440a38006028a033c0670006313a1a0c00300ce0df2199c0030c010c6603380031c690c4600183ec84fb000c13e430f80ce1c22015c00300ce00aa17ac00307390b36001806710910b2e001806706310b1603386228523000c46641b180ce000c0d8427180ce18c2134c00300ce3902130c0031dfd0966033884484ab019c41e425380ce000c59c425180ce000c438424d8006019c436424180ce000c43b407780ce000c03b405980060162119c00310c9081e0018862840b000c43042038006398a0fcca6914ce112c536407380e634220f0cb071ff62c620e8c32308da0c7a0cbc6b7095503261a480c8830706040c18fc082a7208c2fd8152806700cc3ff4187876a17bc0c38196836f0a44465419b98122bfa0ccc58b15a5062e6cc82910831062641281810d0209420c3c42304e217ba0c1c543230219541d7416583023f02038c2c31072150c6d5876302f201c4502861882ab179c221415389b2004a0a5c47d0d4a0cf426888f7199a0d1a09ac33d1035023e64e806b8ec631da033c9d7030e27cc39c89d700d6019c4e1406b830e16644f940698686094a033c18b13bd01460e483b106921aac0e482c3044e183c87683b30e4a2e2c336863722ce11640668048801b0724006866c809f1d344d4842d08fd0136122823d0246046426180648007000c501808f145e0d140a5808f145e019c034804f00d6013402881351cce000c5018539105220cc51b8a33145636bc2258c3e8297023c3ea8a2e826b000c501808f053228ba099c95312a22f645de87e319561ff208ec53b1bce184208bc53b002503e63e183ba81b71bbc5b540bf858602fa064c6b103920c2c3e28c7305c102fe1aa903c80ff01fc032408f91ae023c0c58a1c8127060419e86b11b1a01146ea888701ca15e40328149029614fc00985371c4e08fa048c479200a15fc0dd89a6811f03244ff408d866e060a045c6ab184d01be0b9837880131ac43ba4003801228bc0c48a0d012627fc0048a2f0006164c50c40038e1a019c034804f00d6013402880031cce02fc3a68a290e7a) (ReplayFast.packedGroup 6 0x2be46d58543107206640bf81791b96004c3da842b025a104c03281f5097e386c3e2831e81b720e415d8e0b08ba47da05ac44114fe239c71e8afa810700ac57e800715f2110453f80830a82432454b800512a604fa041c38d000e2be441c80830dda23a406d8af3016a1cca06dc00715f206644738afb01b629942468dab08a2292206dc02b15fa11142208a7f03661c02041c38d000e2be40158afd088a20e44738afb0f6a1034683807f8b7e186a015c199000e2be401588390106036c03f86070f4e107a06dc083000e2be441c811307f21fd2041c00715f220e45e485d10a821ca43da840d0c3500ae41c802b179217442a087290c2e10343da402b907200ac03f8c050f4e36b203fc54110722d0c8e687ad0f5500ae41c81130fea15dc602400791ce2bec2208a7f0f0601fc57e883102362bdc003835f074a25847b48af315fe18843778209005633447dd87cd181206b40da895312a224ac0418fe703f62e12003c007005701fc57e883101ba110453f88e715f60cb41978a6514920f5c6f6400782362bdc03f8afd11ce2bec2208a7f000e29943e6895312c2245c6938af2800f0cf42208a7f152e0b4408d8af700fe2bf441887830332239c57d89a1000e13540a8820902d22bcc01580db18120e341c783910a0e09a4200416980fe0d62015caf711ce2bec57986210dde3eec77d8cd100562b4a0a8c07f15fa0664418880f15fd046e03f895d15f901fe2208a7f02362bfc09f895317b20544780807e82a30174569411b823605a203fc16901ba0664220813f12a625644a881b917b224fc5de8a97041e09c437686ff15e618d437186e50486054405e87e5071a01341c28283068e132459980130cd605e424f8219042a1062026c243047a013400984bf0af601fa05ec9a10e0a0814482820711ce2bec2df8261017a01d4312828e817b094c28087490026151405e4151848608f40a88013097e15ec03f85a084e32f643f187e104ca1d0c57a838d0f060b944c98383036e0f7a132c8e715f611144d087fb0ffa37841b1827082d3239c57d84450f06110453f89a115ee1bc40b4813f0412254c4ac895117b224ac49f8bbd1e0236dc6908f4f19ae0e6c13282871bc209c6103827116d5099636886d30c5a136c28683b5097105a60cc8aff104a203a06ec7830a56037457e816915fe04fc4ac893f052a14ac22080dd15fa05a409f8959127e06640dc8a97058e09943c882a712a62f643f1838d07bf3e1c14642c791ce2bec57f84450a562bd4225874315e62dac37686f115ee18d437186e50a2a13ac11e84d321920ade03280130232156214acaf7041235c2132c63b0f061bb437f86e315e61454275890b07d60b1a0b4c8e715f6037457e844114fe209409f895302d2358454b413f888a0ee206ec8310a561e0c0cc88e715f6110453f813f14920cbc14a8a6509fa2bfc3e680dd12a60e94172891712c20f8c57982651a4e107c57b817f1b8e019214ac13f1492066419e8295000f20c45e488eb083605fc003429591ce2bec29e8450827f20c43c1819911ce2bec2208a7f067e0604205841d11d617b41d285350a7a2bfc54b8ac1005e0adc00989d903c604fc31741998882066414a43d79062174c01885d1076e255a14ac29507ae2be429d857487af0f5c1ef429587ae0a5457c83df87722bf422081b907a62a5a14ac8e715f60f5c57e8295088247dc376848687af0a5441883d707be2be48fb811307f302d460243df87ae0f7c57f83cb07f2239c57d8bf5010720c4041440191ce2bec03085d10fea1c7c57b8bf71e9d0fe64188bc907f2174430d43d787be2bfc1e583d70ae90f8e2e884f70fe90f661ea893887af20c44738afb0a7614d457c8bc908e50a564738afb088229fc201829507ee10041eb83d907c62a5c009853b15f211fc57e80b7816e31921ebcaff11ce2bec20083d715f211b414a83cb08dd0f5e14a844114fe239c1eb8afa88db100429583f7052a100c4738afb088229fc13283d7858614ec3d687a714ca004c5a183d715fa015c54b426595e60a9c4738afb15f21f344ac893f0f221e3c37686ff0e86082457e8af50fea18ec3728265006110061fb840311ce2bec220846d15f21004579847f15fa1bfc243c7cd12a62f641e989f488ff1fbc50d87ec88e71f344a88083977a3d3c0418af68803100414a840308e6151c30c447391ce2bec2368af9052a0f2c57f846f98062bd4319846f11ce2bec601877715e911be4738afb0f9a25445de87fd13e20822236c29507960b0c532846d0bae151c57f88e715f6110453f8bbf1c7911b620084030c310db631088e715f611143e68953122e2bcc65b8bd913422bdc0d5836919623fec656836c88bb05fc6e54457904a3da44678ef50ee6004a146c28d149111062208ad288a3166c560444595a606642208aac8887323c42e427d9d7a093413e444191ce2bec2c585950b322b8c5608b5f14910d0630f84a1068106660cc8a7e85f7194417d87e28333239c57d832f14920cb45328aad0332105e03480e9134e3b2c1d78e6487830b0c51341938d6207240c987748773239c7ba436f90e62f120cccae311ce066457d435992c22bf2175c2eb16f50d4e3b1871486770f6c20f41bd837a1a64839431d85ba2d72164c73308550a66626878681472b4c2e185c117b2268446480a30fc5))) (q (ReplayFast.packedGroup 6 0x4854147436da6fe07ea192c15f0b2106860d082948513162c148410b88aa0a22053c0450216029a16cc76305b1029e0f58045064901a60748069134e029a0bdc0450d4a05ea1b1c5b3000d0d762dc8006864b05cc35290f702f630f424e40a783d643dc19287c501aa120c89f80a70b0d088e2de800682f707ac0b9817b04463e646c042d98d3e07ac16c9161183a10fc3e284e486b303a41a18322827f18dc31c80ee803f007c09f4347803e3bba001c01f0005078600f81e0863f007c7954157803e055a18dc01f08090bf600f86568167007c059426b803e09aa09dc01f02750bb600f91aa85d7007c217425d803e0972163c01f21550ade00f92a48533007c93a4297803e3e0214ac01f14dd0a4600f89b4851f007c58c428d803e2c7a143c01f164909c600f8aca84cb007c5764259803e2b7210cc01f1511085600f8a528413007c36141fb803e2c420fbc01f160d07d600f86c48103020434441b98d6e17c20dac01f156d06a629e84ae82470a0c09141a38346004a098d199003f261c00f403d8f8a04c200fc03d003e2aa20cdc0b102a5066652e867b156502c60588006830b330c00341298252001a0b6c64305d505a61df8aa082a712cc593415185ba0c8c6868fe4827f07dc1ae86751979046e19c82dd19d607bc4ed41198c7218cc1bc89b9067210d207ec2d504b102f66e28664816b18ec0f589ab0aea403c00880d501e2449489f40a58516019a045c823011617f43b38fc28117208c7e38152810706147324077848618d467d40198f6218143d94007955a239c57d80070e7a00642eb807715fe111460440778032239c57d85e915c60ffc00380190a8e0a5c4058825081501563e68953122e1c0c4ac8927127e24ac69386ef1f761b3c3c482ed00aa26ec214401980320c6c57f40198882001c04180a515fa2be404586ff15e61bc457b80b5088a03f4146870500ee00648648119017a2bd208cc44501062be44738afb000e1cf46018c091a0e020c4738afb088229fc22287cd12b2249c0ac8181000e1cf44d0833f1f2603fc1488ae301260a2c7268676803301dc0528afd01160a340c08441000e020c57c84450de22bdc05a80fd00c204fc4a98bd90fca0e3419f855901fe36a400c9102817b1dac051c33f05ca084203bc077014a2bf4045828d03021104003808315f211143788af70e7a02d407e870715a6170c09f895912a224fc5de87fd0ff6056408c80a3219210641538297107e02f2051c0610145046619f828c8147020c57c87050e0e268456985c3040a1f7c2208a7f000e11143788af70e7a02d407e895312a2302c5de87fd0ff6056408c82ff0ac22b4c2208a7f088a302c17f80c101760bf40c080071342232405181a904aa1094314810715ea0064892912720f90466003873d0ffa26840418af90e0e1c1410388d308821bfc57986f115ee18d405a835f0fee0b3c1e8827b017a146c275821126f903f64738afb07960f64601876b15e902d62228af911ce2bec54b81b90f99029603b88310fd620c403b8031076e1fb203bc8e715f6110453f86ed01162bf4418807707720cb41978a65149206041eb861480ef1bb40458afd01062be4003873d088229fc4a9895912a202d448b893f177a05fc38f8be315ee2bcc6938cd71e9e35343c4851302b20a0403b80a4816b1bb40458afd1062020c57c80070e7a25644a8893f177a0a64418808315f2174c018871f07e22bdc1e58f4e8117020c57c80070e7a110453f844511ce2bec68487cd12a625644a88bd9127e2ef478087e307360992041c0071072020c3ca80b515fa022c2df8611000e175c07e8aff0ece151a07ec007088a1cf44738c0915f502d63ca879710721ca46028bc90ba605fc20f8617014f0a8c0b685270025022e22280830dda239c6848afa81070a344738afb088229fc0418ac103a629941968543000e1cf41b284a70bae066a041c8e71e7e2bea03fc2c3011501360ac802b85160b32003c44114fe06640038af900562bf404180b5014e01fc57b87110c6a04fc4a98005152e216461d86e3131601341c28283166619aa03fc07f027d036e2a186a90f5d01fe03f80db15ea06640038af9010602d40538a6500562bf441c844114fe254c4ac8951000a249c5de8a9701ba2bfc409816326da181c70540dd8ea2189c2508fa31b3a056403340db8332001c57c8083016a029c532802b15fa20e42208a7f11ce2bec34985530f5e1ec42a082c100ca015c54b811901fa39fa03fc8e715f600ac57e8199000e2be441c8083016a1ccc0bf841f0f4e1bb4222807f1a1102d60158afd15e602d456080db06da2bda06dc44114fe00ac57e8199000e2be457980b5027e254c0028a9712b2214c04184451072036c61d80dd048608f429d8541056d037661d885915e6239c3d787b5054e0b0c53286c10366080431d81d70dc601341c2828308761a4206dc44114fe06640038af900562bf405a8ac1027e254c5ec8083092a245c41c89a10dda372c3f187e102fe107c1618a6503663c5c751836a816b020c0038af900562bf422288390332110453f89a10a8636ac53281b3016a254c4ac891717b2302c002885310d62a5c57b88591e2e125406d80dd083e0a9c100811b0dda271c3288e790fc21ef4229836a8237075c42c8c3b05ca156402686e30c82458c19340dd800e) (q (ReplayFast.packedGroup 6 0xcb40d040b7962e02dc54e424984ca0cbc52342398832130a117c4cd04c9077e9b281de8107020c24e82870dda131c0da41df99ea0c820d7c1c9066e49620c6cc4b0a861aa41b741638bd6184a0b0c29b061d044e2c2843d0911020e0da803584b2058c41c80350c2a00d40b188390c22060410a85430b2e09c201ac419006a20e437682eb0106044c34985530aea05e40b7841e81070bac01a88390dda020c138808b077e05840b787b90aae183419d416f858205320b0c6ab045d055e2c68214829b104c212806481171624132408385d620e437685430d52036c3dc82bb010602c43c040838dda1094124403582c620e4376816f006a1acc17580830a861aa43dc840d0c31020e0a6822f01060cf435581d300fe012427c8064806b05bc0b188390dda077c11c8035042618cc0c683dd02f203c401d861717a235b44b38541035e22b201ac23902de058c41c86ed077e022c01a8083067a0b0c079c1d3009230f42ab408b87b60fdc2ab4035847205bc41c86ed01161ebc3d8853b0576101c01a801281171bb40b781df06360bbc14a83bf02a60d1c11c838d1072236c07982bb054205843dc8c27093608542a191cd02d20314195828705a20bfc00288b9011625cc4638157144503ce0b781630dda004c81080f304c508e60ef816f0d561aa4117cc8f10ba0bf2045c29505a2329c45f892f124e0a3c0fd862704e208e42a6854b0116124c3a88153068e08ba18dc83904320cd40aa88d50df2135c0ca42639072022429d85770c2e0c94204840d1c6647dc831852106b908e6062832b062d077e0b1883905d6168c5e4416f82c605bc29d8b770dda058c0b7808703be0d5c0a98265029a044c0fd8347049208e435982ea849320e46f282c10826019211cc5490d5209c462289230826432487681691c720862089c53b10721bb43b081130f5e1a4c17541df851e0c7c313824903f505be12c816302de08640aa90ed08262dda0b7c16302de05a486484cb082603ca0b7c2ef04ca15d40b1883906be077c2c6821503020cfc2058a010582004c1e380e51ba205ba0efc839179215042e8861082c720e4376816305d6077c41c87f50062180c2ff811305820ef211ac575083d058e41c86ed0966058c354819d08520f6c15d81610635067621a842f0025058e41c828f0dda06740fd82350aea08e439e874d0032054c15d816284731bb441c82350aea0a3c143819d03f6189c21a8013057605843dc854302aa17fc138821901e605a40028923188a10a413242358a76149c3d7419d886a154a079c8390dda0b941e9826305d603cc1c28559070604840ce8065058208d411c83ed00260fe4293852106c506761e982e501e60e0c1c288390a820a74009842f0c2103ce05883d305ca20e4864854101e60e2c093819d1f5e10a41f8849b06c6135c2018012833b150441c8321064e101c20484d7033a185a03fc83900fd135e15d82a10f69126e86481150812126a124c6930aa506762a08c270f6a1464349878081e743242a083a107a60b9441c829d0492135c0ce81d1064e1024079816b0c2d0a7615d829d0f69135e1d08249075e067430b8409022912ee20984250976135a26cc0ab12da14a226bc8391bca1ee41ec87aa884f49dc21344d38a7610bc30b4385824e10d41c287c708a5134620c8c32899f150c69244cd8b1209c2265c541230110ee21d8f388993175c22944c7906212ca262c8c310e643e20f4c22308a613bc0f444bf8506004c14981c1097d10de4b384370319130e1fc8362870f07ac4a340c78d561ee42ab87b105460a741c3838302421f1464f80c6857f0afc393422f8482000c476822e8983048403244bf82520e2a25eccd913d60eea25cc4b706c5098e417826287bf447c88b869f03d6265c078855105260f7c07744b383be1fb2257c32b042912ae1b19305000d12a631f92de894f2ad44d88ab2894b129457541639042058a252cae90de22bba24fc63f0c7a0b7419c89b921ee00f224ec28f0de20a3224bc47d199a192a249c6270e9e2ed2243c6b10cd90d5e3b28356874b0bbc19783a5000a29521a9cc1506a50c5e1688316807b18cc01e447f8c7e07c424744738f12138c3c74091875e0244009429fa0460a7c0cf445d94ee38b41978a4108ba2aac237c429010505f60be84250c2511b61d7808288bb15bc1da40ff87a603fa000c6f10001046631b811886f7017c1bd40078b76001a229c5b7000d047e08f800688a3131c00344458b52001a090c121000d049e0938006888316c4003443f8982001a21bc5f5000d10d62f28006885f178400344298bbe001a212c5cb000d10662e480068827171c00344058996001a201c4bd000d1006266800687ff131400343f9929e001a1f8c54f000d03fe19f80fe838f18fc4e0408f8d3a023a063c6ab038d008e01180c6844b035411240b981aa02e218cc3390c890266412809882130ce40844027804e0c62170c3db20e904661708118814715d405143e38d4a10da004c33700110f7e31e913e84370cd410d412d8ec204b207dc8e901f509ce34b827287af1d8447143bf90461e920e2c69903890d4635b85f68203018c080434f8c760d42034c34300d1064e1a7819287732fcc0fd406d8e3a01b20f2c63f03c90ede5c0828c876b4d240da43a599de05a21c8cc6f05210e3e488816886f3) (ReplayFast.packedGroup 6 0x16a118c7570c761a7470b884308ee07c406a83f916b9038e006810d028a165411880a7159a2b0c1bc81ab0c423a140718a5e846300342c58de312fa04c45728e9b0dea3a140b68a6281c71a7c07181d5886206fe21483f10b01066e22e803104c505b61a18070828b04342c5859514fa29e4053c3a90d3a3ac43b1830880e301c4053410d856e03ae12b82fc80fb1d5c31d892113fa01f44d381d503e205b201dc3a306a100c641c82c3067a0d6416c400d801a25840a281bf006203ac0fb825904320c7c0cd80eb051a00ec14a828f1a4e2454494804b06b62e1425b8229021a15242228264821b00ec14a8d27122a267c4e682cf05da05a201dc03b006300c4006403b8076258400640e19bda0ada01dc0eb007609940df808303ee0a3407081fb051e1cfc12c906904e2043401d82b681c300340f580e10d4a0f8c0b9863f193615d423d868f0a42149c11c40e181d6038410c800d10620cf4118816905a200ec13281bf01060c7c0fb82590276268a14dc29b15090d660bc83dd084100c641784b30e5630140188c8086a30f6420f40e1801a20c4070403b801a20c401d40eb816203aa199c3f11cc90c6631a838b080a0dea0cac29f032a408a187c30f042315d4108430f8c76103c4e2831b039d0bb600683d31dd50a6e1978a4e84a729141978a7a830f0fc41d781868407100411141878812114c093801281d700344b08187164600345858ae10b32162c2ca8a5715e22b3c5af8a8d1f2a2174075804512ba29cc58e86ef1d3d0436006829b12ba04320c3c00d12c200344ae820304a6003441882b703020cfc0c38231051349a4955427992260682101c20304a700344188419088a10a4115861109d610ea101c00d1bc6080c15b410b86aa042a101c10d053506fe4ae800c828b10641c4800d81620032092c0831eca0a3a08dc4670ca1041623f83f880870a244ce400d801a06d2015cae7149a0d44236400d80560034416803b88320fc421481048057378c015800c805f2b643108ad4805710642a1882d0fde1fac60281450c35007e093843508a500360da83b5008610541c38043076a00ec00682530056049455d8e2d23964d0c55887cd180630244ac83cb0bae249c67f8a7708ca00bc2c2857f14b603a43e3801e80771a5c0df80d5040500ae00683b5070e010c16e8203156a00ec40b930d239600ac558403b82360c6439684590b4900361da8043070e003420a803b04f22b842cc846f14ad09e622e8ab1156a472c015c56f18061f346048ab302b225644a88627124e2ef433984a10055095e23e822a84a7010c09f83b4849b0b9485b83e508d904fe1f884291a7a04fc2c042038d2e11f4666874483cb080c339400d8d6203b40e487d302921fa45f1800c80ab14f422c80548087010c0f283b4814b0564052422d88ca08ae1f884290afd07961f88429088a16042008f2901dd06b631d86a503d605cc247405988e601620ccc253049a081c199844f20b501561ff84fe80870e1c02a83b5036a2aec0cc8aaf092226445548e9d15662ad4253845d14ee2a3c3108cd116d61f346048fbb035a141c4a884df0892010c18788ee83332abc2488aa91d3a2acc55a84a7151e06644ba897312ee2464428892b127e32cc66487cd06b62e143c387890a0608b4115804303fe16b20ccc4911e9e3af416e83cb079e067c12b8329102e0c8488a80f10121015655d84a7070e0ed41d581e5033206d45598d5d155e472c02a425796d63eec284844f04ad06660cc91cb051a2c14587845d22fe075c1728359076d07960f284a703330bb40da8f7712a6245c0cc8a7683cb11f40f286a5037e03bc13c43ab89a20ed46be83ab04ea19f422243ab87560b7c7b0830b067210f202acab108ba015453b441587e21114200841480b301643c744839bc6114621483f11cca0bf21c3c451036900ee31986990eee00ec151838688a30dd45544445885210641f88362885b0564166426784ce10b21fbc3f704c910f64b680ab143d03f616980fc84db1194136418f8afe160424184a9031d0f6e1ed8127139d10364338a7882f70d0c0bd431b89ea0e7213bc451063507460f881d0820b1fac3f7827706c6114c5ba8104881310141b1440784e20fde2c48258843f104c0a690ed05821c5c0128422843b087410f86b700910fb61cf82a11f660f64009812717d90f6e09083bf128604a21dfc4010c821b8a1dec63f1a690e8602290590b4d0a6e418829b0d6637b429e8bc8871708f497283d9088a26fa1b7c40507b1016e1d789a7037e016a123c63503020d1c1ec836f0742091a1b7c181029a0d5c1ff90c9000e01921abd3271fc2004c1fc843506c50d1e202837b1fc20c9a17dc0750bb90a8631d876b05410af63f083f1085216fc2bf83630c261214297410b8302042a14dc8310cc21fd415e8030844f1b8c03e83ff00c9035e1a380d68137011435b809b04ea089a086c181021a1cc20dec91717b20bea086c83106ae1cd427b829a800f04843aa814f07f2032c2008006821701146ea85a7037a4bec23b810a81cf0fe422940d7808a169c073810d0026035c0a4853e81cf039c2d34357857a09dc3304347808a1ac429b8dd51c4e36f219dc0650242114a193c14d07f20c96202831b885e0d8a175c3ff06c5035e6a580d685431014371429b906200c430d426385de)))) (q (q (ReplayFast.packedGroup 6 0xe34258402b801a0a1c37f8fb10fc605a41c683d305ca00cc0158383122a0a3c11489291e4500ce0068287132600ac14a886b051d009e0068021004e00cc05883fa8067009c56a8a7b00422b6c554809b04a6098c0348ad10b1e2af422b80328137003456f8a7b15521bfc4cc89550f9a254c48b8bd9000a12543f18a93073608345308f1704c1009e0108027013602c4061c00d02cd026e0138595154e095c1da402b93fa0fe442c824506363162013c0b101862e9400680c30056009c0108de30136098c197841700f5030e00680210056009c24880c30f9a026c4a9895912a226945848b0516162c045ec893f177a001402e8f010fae04ac60182070ff6056446983d100eb01d4749805881870034010802b004e098c197807b21e2118a04dc00d0f9a254c04d80050b32162c159807b1f2a0e5204dc00d0f9a254c48b8c3712a22ef44ac89271816093c5908b2916261ff42e787fb0e0633940ac850f03323a2c033402b80562e9401580270136098c8f8806905f9026e010802b0f9a254c5ec8de300e225fc17e86ff03020af2015c027004200cc015858b04ae2b92019c00d0652098c197899307c605cc0f581ad0c7e18f480782250796295c1d28a5102ba48c2015c257001a162c013802102620adc270899d0f9a255411c89530aca298c48b8b5906aa06b2013c00d004226b421c825717290086015825900420ca4013827105fa162413281b5005f20e40c0885d140211b46474027805606d40138021065200ac12c821903ee00bc04d8295065600cc0c48214813720e401083290d6e026c0e98dab05860adc01f83590d9209d44e784e7192204742ba403382a620e419481fb0c3e06cc195821506ca06040c185d704ca09742a4897510ea245445c86530ad20c0c1c68032804f00ac0da802b04320b440b482cf004200bc06186b7004d030e00682d102d20f4c41c82f105e6150c1948287052a0cac10a8ded030216fc32a80fb083a432427783ef1fc2020c66081e0804302c40158259004209c417e858900b6099201fc2c31b5620e419e8359043a079c0f1903b075e269c84840218042150c015802f03ee07ec30f8259043200fc223855b0ad2232443a892311720c040da81b3052a36ac1368196807f0084017802b03ee07ec12c8219007e030c14a81b50137026c0e940c38c3e06cc5d9859d122a157443a403f804200ac01781f703f6096410c82b7042a03142ce8295036a074c6d586ed0e7a08b44404021805e00ac01081f6804f20e41e981d31b560b0c19e8c9b01f60d6408e903a8043086416a82d30922054c0fd861f04b20a44071844904aa216c01f802701ea00840da82d102d220e41e9848d08160a5415381b30235009e00681fb02a600fc12c8569050e0adc10a802701ee06d2013c2d505a62e3c48f88c1060a030c1cc802681ef111c16a82cf036606c414a812f0d6e074c6d582e10282372c3c0403f801a0b4c16a829104b2112412a885b01fa22c42b28569088e0b440b482cf0a86124414387830dda020c385864d004e0e6c18288bf117a214c49381b503a60a540ed89b3055e00fc0108201095a03d407b81d7056e04e48a08479021e068a071c2190f7e07ec30f82590336038c327891d10aa15b42df81b502ca02fc15b40e3843209640fd861f03361efc37680e3036a05940e985bf052a15b40d9891a81c71efc12c82b7017e15b447c8b610ca6038c0da419b801a0a1c2b382f905ee26dc2aa40e381061bb40d381b301c60a5204dc2c306aa026a05fc5bf08520ccc0a2402b890600ac53d80bf15aa003456f87cd1332254c1888ad9000a2a4c0cd800d15be1f344a98005152626641888ad9056e06f46848d0715521bb41c683db0ab106f62df81651551066e1f8822b037e2dcc36640bf94f602fc129417187363bf4683402b816200aa0b6c1211b960f6a015c02b0b162b942cc805b149505161f884290a863f2c309845310721bda015c02b090501c60069374805700ac02d8071005602fc0178145026502fe22e826306ca005c05f82e7091905162a187cd12a6245c61b82390b160ed45318839030236ac1f481b882670034098402b80e200bc15b92f30ade04b42a181330652117413c832f1072074c1618dab00561bb439e861f037a25cc3fe87fb0796175c20d80fb082104ce3e6895312b2254448b8bd906e6249c5de8c37092a017411c8599149a28ec30f81d919ca260444c8a4103ba32e46d5412d801a0a1208bc5431f96186c4de83ae81c720e4161833d06b208744e781e7022e47da038c071172901f641c81d3058636ac3768dcb0e7a273c0b8813280e3016c5a8402f821a00bc02dc0e9037d00be017825904ca1624138854904620034017821903ee04340b68295050e020c18f807100b605a403e81b480e30034194828700e20a5414b816500fa16fc0b48393014f2734183407d9072059419f80a307a603ec096405b939a22e44e5402f801a016c4cc8a7b15aa2b7c0cd802f0f9a254c188800515b201f4549402f80b629ec0868de3046200346f18adf15aa00bc0d58e8502da298202dc00d021a038c0a2819b0b2a0b14053805b159a2b0c4ca823914bd0b16006858b028a066c071813115ca267411c892114c508e60d98e3d12a6245c5ec8c0b06e6125402e8f1706ee081401382c480b71d5c34f834f077a) (q (ReplayFast.packedGroup 6 0x6d410c8019065220e40178215065600fc14a404980320ca422e8839005e09e401fc2c306b20084355807f007e012461e84f9075e004c032853b084a15da01fc54303a6020401f8663032d00be0c1802e81431c444e787b2810311d423c85751291006605880188067087453d402b9072060419f8a010056021c1ee80e506b2107408382c10292028c08d402b8d2618cc3b180130d161da429d81f109021ebc4dc87330196041a007c3e7001d009604385eb057203c40894019803200840128033005609c412c808b07e20ae2015c25704ca09642c6802b042900ce00c8021004a1a4c0198081084a1ccc2a981b4810300943b180210d2618cc837801300421a4c319853b117610bc345877701021a240f8835d0902047c15681cd171500ce3b186930c6631da015c16f0369006601080250056006401080c7056d006606386930c66006421a8127006606e400f8223084a109a019c177024e10d42a182730c260a0c0a683e7175900663498763014207540098033003210940a68733056a1ec430587b280670a4c1fc40198ec618cc3498013018e05f401986930c661ccc10b801883ab031c34986330a7610bc0dc817d055a05320dcc34d07f105f6319845306c6048421340a18a8609cc31983d70141031e349863308520fc445d84370142049c00f81e9084a1d5c388822681431a4c3198353097d00ae050845f0142008401286930c66095c01583ac814300940508c3900421a4c319825700561032050c0a1004a031c1da40a181420092015c3f10055031e05080c7026505be2a1883906ca059421a8425029a1d8c16441578b1e048a063c0a10042031c0b78de2818f0894050c0210c661a4c1f8825705fa00ae0ea8460804b00ac0da802b04b2009401080a104ca133412c80a104ca04040ab404588b2115486485a1213204849ca812880772f6449587e10d9e16fc25c402b804a00840158abb15c202847ee402b8056031c1da40178a861aa401d8017008a10bc292857902fa0afc03240dd885216641998a4c818f008409f80248077150c0dc402b804a00840158ad701424e32015c021004a00ac01d80c7045a0d7c3e6895912a2249c5de880d01ba4a12116c025018e0adc080c83906ca06040b2842f086a05340808012805718d4388816d068e0f640159127139e0fe400f841301c70c640a640c7804a0084050c0c701420bf201dc07f0d5600ec86484250e6612ea050c429107206048c086150a8214ec0a690c907b211c2012c02515c2054c01ac0a10b16016c57840258042009410c825902d206d40718271006a022a013c8390d560b0c1ac8026806b09641f88429004208640b480e302ce0e4c1688e65042a031413588090dda00d42df815a81c7059c1c982d103f6031c05f8265051e00d42a4862704ba0c5c4b480c50fce038c10a4025804a378c01283b5045a04ca05fc8390d52150c3888027099e05e421a82c1017d08b6010816f1872089600292c882df20e42a18973056e0d940b285d7084a05343fd87330e7a10aa05fc14d0c2d009605f80250b3e02fc0128224817f0fc4214813b0b3239940a04025804a1f344a98bd9017e4d6a012c021018e167c01080c700e200840638025085205bc3e6822992a625644a88005124e2ef454d8a5b01ba2a720b7c02102de1ccc212817f0f4505be16180210d5620e47f485570546123417e40c7907210a47e580c7084a1cca012c0210e22031c114814b0f9a254c5ec802502dd056e1f88429064a0d8c04b84010b0e03c446e80ee804b1c44063863510720fc40ad87c90b7e053406a87e505820efc1c680250eb608d2114c0210e22031c114807180e204ea114c0210e22031c112c7cd12a600141c7415b8d561c4431a83f108520c941b1845324ee19ac4c586e50eba1e6c0ad416f8e2218d4158802c818f20e42148fcb02de133a01dc2c300fe20e486480c70e6605fc269803a804f1c44013421d82760014549402b82da449c37286e3044e0efc1218405074600aa052cfa31b3a029465e42018e7a1ff2006c00d074907de00684a483c7003415941e1801a1cea0eec00d05ad076e006824e80f7003403d41bd801a23d20d9c00d072906c60069196835b003434141a5801a06920d1c00d07f50276006809c833700341634199801a48320c4c00d24e1061e0069182830b00342ea4173801a2c6a0b3c00d050d05760068ab8829700345454141801a295209dc00d15bd04e60068b2082630034589412f801a2ca2091c00d159904760068aee823700341e3410f801a0f1207dc00d161103de006873081eb003453840e38b7e059205dc18706c6090c1ea840107fe0a0c1e140b58e161f8c12f8650804f20e44e787af0f6214ec013409b85421822019c081030900ae0918012804f0aec0094021801a0084013802b01620b1a015c033016200ac01381b480570034013815303ee0a1c010828d0dfe096410c802b12d2258c48c80bb01361eec2a4864f01c6099204dc99302d20b4412c809b10ea09c418f80b5011502ee006832904320a1c14a829910d60454172828f16ba07c41fc4033816200ca04dc99307c605a430e89cc8067009c0da800d004e07dc10c825900420a3404d8969050e1bfc019826b053202ec0628215030239a41fa822e81c7052c09d409b8056054a019c00d12320a1c4c98033052a) (ReplayFast.packedGroup 6 0x22f44928bd91ed611ac780805d0fae008c11980fd05fe16341c68215030203fa00dc755015e006c05689d5010500ee38d8054800709940fd829102ce0b44002839312e6015c75e845b04fa25a445e825d05fe18a431580c10005005600b800d03f600540a9819b06be005c006828d0e86059c1f8842900ea12741478627012a00ea03ac03100ea0dbc1bd403b8076248c4b980a480630fc4214814d00620cea00ac00d04b2054c00b828d03f61d0c10c8167053205a400289730ff61ff420b833d0bae0f2c10a801509ce03144d3807704d616fc24e840106c501de168839310110036058800c807f10bc29b823e801b00fc15b800d007e117a006c01700ee003401f828901030cfc0c0889f014603fc08a90c903e2104c4dc83f904ed01de03b803f056d004634c863303d601bc0e28b2b1c8e004407c8ea91f5e426c21a822280ef00fc00680210216378a021c6990c66005c4c981eb0eee071459589d91c8e082c219895f002607740c38370807f0034019c02101d604d42218697092d00360588077001a005c09c814b0066050419787cd12a22ef401081db025e30243fe8159007e047422d8042807f00340978017029600cc0a0832f0f9a076c6048077004204bc4a88bbd03b61ff41e5815912b2249c0988075007e010a03bc00d00ee005c0588188808704bc1af8951177a25644938139008604c203fc599027501de058800d029600cc0a0832f002e1f344a88bbd03b604bc60480770b26047203bc7fd0796175c4a4801d134e01dc2cd812280ef02042bf4033816201dc1af8017001a04e40a5803304c61f344a88bbd12b2249c010813103b604bc60487fd02b23e5408e845b008702940214077802e00340198099031100ce0068417023a00cc010404380ee05ca01fc50f036100ce0498156801b00340218a8304c60cbc5268417014e0082006c00d18720034021805b04f21034013c08104550036021832f04c602c4006802714ae0934010809324c1009e021800d065e098c0138017000200cc010803f0b16083201fc249007e2ba2019c3d301623e54527807500f500360588043065e003452b805b08bd00360588043065a009c00b874300fe02ec06980330bb617642b9800d124625cc33b86710ffa0a2c05b400d84c6001400680930fa100ce3a187fb0b1600cc4b940d384c6092404991ae81771d0c66381b3000a248c4b987fb0d1a015c22d85730cee19c405bc19104a101fe13183f10852399402cc22b01020bf2021c0431506009c0588a8d1806005c7648c0902b21f340008a8500b2008405b85d900ef18d44a88bbd07960d7c172807f00ce0df43768076816f300c1e58001150a008453e807585ca02ec0a6841306fe0c62021c0430476016405880d315ce0d7c0108027002e0b941e980750f9a25644a8893f177a302422d87fd0bb6019c140827b0f1249b43768b0d0c6a01de1a3937d00260ffc09385a080eb1cf48e5820f00ee18d41fc8cfb010608f40a640438162010c069845e8087010c01387cd01a60164601835f022201d404fc391133901d64a88bbd0e861fec0ac8959124e254c5ec807500ba05c456887bd05aa3ea423581e480eb25445de87430ff605644a98bd91e022564493893f00ea02dc1038ad10e0a3ea41be806680eb1d0c3fd815911a6027c1e8828b238601d2021c0b1004e0164069845f0f9a300c4a88bbd0e861fec4a98bd906be083402180b70b16027a069c059019704fc01040bb88520fc405d40b79e021f5c02e8206813f0564469890705f60f4202cc027002e01644c480b115062a3453a87cd1d92300c4a9895118120f3c5ec8bbd013e29f42ec827d14f5027e0108059004e2a0c0588a8d00022a1431a80171d9230243e68959127e29d460183cd079e15bc1f882cd0a02144c376937d08020ff202cc027013e1f344a98005153602c402c40a786da024c1dc40598f9a254c4ac895117b2302c002893f124e2ef47808bab152a2a9422d8743180630242ed80671d260a2c33986770f7a11a40b88058813f029c3e68021002e10a41f880b112a6001455282290c6a1f2404f80d4814f10a41f88e650daa10a41f880b10042009c00b87cd12a600145528001180602dc1e586351292027e200836304460534212901d01b2263a041c01f064a004a03fc35f04f601dc0338200807f0d540c082470e3a34e40a683a3000d009e00b83b7002e2a1c01f80271f2a138202bc5db079e1ffa01fc0170042138400b83b706aa06044bf86b101ae0e82018c3f105d5009e54f805714d9006626085a0802f005c0da801908ba005e00b801900620684013802b922612bc10c4027802e00ac01040178162006419480cb0432005c10a832b052a06d416188390042009c03f86ab01e620e439981ad02fe15d404f8422802f00fc0658265043200640418297052a008400b8406810700fc0658265080e008401f80cb04ca07ec10c816702ca09642df8549020205a41c980bf051e020c31380a68197032c01f8c38819700fc00c832f04c611740658a4d14ae0064197826308ba032c523883905860ca4010802700fe0a6c3a680d3001a248c4b98c471f46290c1e581ad03a5034e1e98344819720e4161848d01a606042ba853b07d2186c47491f6818f18dc255845325f6147c2ba8ff880930e0c12590c9024e05d4094403f8092))) (q (ReplayFast.packedGroup 6 0x2140bb851701ca35cc0838613019a16fc23b8273093206ac684401b800e006c10982b68037000c16e849f011d001e0588006801b1f345ed921a800f001c006815c800f003455d800d1562007400680071566000455a4007803a003400380110f9a254c4a88bd9177a027c554890900362ad45558c030fae3dcc22d8268803b007401a8ae0803b007456b80dd27190076014800d000e00740168de2803b1f344a88bbd12b2249c006801d15662dfc2b98cc4805b000c2a186a90c6a1c4401d802d00da0634333845500ca070c4f383f9064e02e4009825b014100a6003856f0022007600687cd12b225444938bbd16fe2acc3138cbd1f461284026400d801a04bc00380290f9a25445de801d026500be001803b21da09fc84b8041084a04f40e180e68053001c01780291bc500461f88635002100360068ae11fba010e00b8450806f000c19a805b1a6210a400b82dd039203b417081af212e401405582e90826025c1ae402188260184010400d800600dc0038335001a018402f83b3084a07bc0208d310ef2279c3e683f912a22ef4013c027080212aa013c4c9270100360018007001a009c01b827f09aa104c02187cd12a625644a88bd9127e249c04f8045004318d401083ff009234e49be4049810e10bc03c835c808b2ef48e5922709164e041558f73003609a42c581f70a25010e29e803b08262fdc9c085d7047e0ada019c0030392121a017c033005d00de00187cd12a22ef4003883902aa00cc399827f08262ddc2eb842f086a1fec2ba80130e7a0aec26b829d054900ce0018839066a01840bf842509ba134c2ba402f800601440178047017e1aa40aa88390e6609fc26780db0826116415d81a909fe14743c0402f80060cd435482dd02321312015c00316be105c22140278f9a25445de80070056007600183f1066a016c698801d07661f4c25e401d8006016c19a8d31002e0b74214827f0826007415583cb0642009c077402b800e00a6001805108520cd402d815502a2407c69883bb039605342bb827f004f418c21f835c803b34e400e402380060cd416e805f0766050c3e985ee8043018c31a8d3907fe42b200ec00300c60fc431a83ff264e42b41d7801d0b4a2e341b1400d801a4b22008cd410005003600b838e800f001c099800708be0034557800d15620034003861f0f9a254c4ac8951122e2f644938bbd186e02d49648aab00ae0d0400d8aa8801b00340038132801b001c9c58007271e001c22f87cd12a6245c61b800d000e112c27080030f9a254c0ec801103560cd441c8155043e038200dc5c3072e1f92006d2c9000f001c09d800d02b9005602d8015028a10946e5400d800603ec09887cd12a22ef4097800d03b645fc3fe81d707961be2006c003066a00bc0964007800e2abc0038abb000e2ac4003844b0f9a254c48b81d9186e003402d801103560edc55487cd12a6076400886ed06ea00561f882b9045606fc4e7847908ea4c4c077400d9526016c8fd4007800615bc0038b0116162a6456a87cd12b225444938bbd0d1a0054582812b18061fec1e583cf001a1be200ac003066a00bc2d7400d859a075c01b4007800e005c18a40078f9a254c48b8c37000e2b8455280150dfe003459140158c3e1f344a9891700520042003c7cd12a6245c61b844b03b2001c00a805b002200341db401780060fc415c885f0455003600181ab066a20e4006821f022d0056001861f066a078c549802f02a2407c02380f1034e2e445d98a91088e217c42040078f9a254c0ec8917186e001c0138011001a068c2ca81bc80231f344a989170c3e2f6405a89511a121f8c82d839706d61124102814702c100360018839066a1bb40d5821f02b5001e0018951177a187c4ac89270942254c48b833503c62a4c052883902aa0b0c54e835900fa273c67b8a90800b0bbc001c011000e003400183b5000611743e68953000a032c5474011800606d2006c00302b9001e53b8003800e115c0038003001a005401080170056004414a40178042003400a8017000e060400d80810531006e0378042802b00cc003c0b1000e0adc0068003000e00ac02c8294800f003400a827107ee005c0068417000d00560c0800d002e00540498295053203fc1c690c90a7a00340fd8017051a054c3a180150006059c209803b0c26127414785d71b0a07f486b4015801a005c058819a800f3e5414c40038162003400d826504b21334011801b0006008400b8007002a1a5c31982e507a60204023804503e6070416d4045808a0f4c17286970c66071c05e80488047003400d82650006008412c84cd02160ada00dc0330005005600b800d053204d403780110302010a003c0210006005401190c9000e0d1c04d83d901c60e12003c02321921c7469c814d02fe04840a780070035005600680150042000c00b82990eee07140f5801113b2257a00ac0210006005c0068075026a0a62001c00d04b2005413280030999008e20986350e360ffc1a383568007003410c8017051a054c12c8015000609940fd874303360154147805d00460a5422d87fb0ffa02942ed8067124a0aa449e812480bb024c15b4055801a086400b828d02a6096400a800302d2066c01d8019a192006411e90988077104c01d4023802e003414681fb052a08640a98259002a000c0b482650e860a440b3897512e6) (q (ReplayFast.packedGroup 6 0x3c0038015033600240fd8019051e189c12c801704ca15240a98743011200f40b486f30041002602e805f0036023403b8009006a01cc03780ab0826031a00cc00f0002066c007803b00e202040178087007a01cc00c8023008e197c02786050969007e00780070002066c376849d00760066038863500ba0104043803d00e6006403786dd080201ea00ac00f00020a32009c0010369003e00081b500ba0142005c0010521001e0b380018002002c15b4001800204fc003400d80c6007c03440018016000403f8140800b18ec0428055000a0244041837f029a01ac1ec400180160434000400580560fe4122875510b211041ce83d8800302c4007800706be004c0d58d5d002a0004012800d1a121f3409b8953122e2f6461b80b500a60012012c00b004a013200ac0130356003c00582fd056e05142df8d09002e205a009c00b0072002c15b800702da00c4019823d00f1003e00582b7000e00544f28055001e004c005804505f902161ea8243010900065828b0116160004581400389b2000a048c3ed0005023e25e8002811b064c0014089846e000a027c04f0005021e13f8002810b0f2400140418082000a040c0c900050026004800280fb086c001407b93ce000a03cc9c9000501de0768002800b001417a40759be6000a039d097000501c6876800280df34c4001406d935e000a034cfdf00050196307800280bf322c001405d866a000a02dc2dd00050166189800280ab0b7c0014033874e000a015c39f0005007e0e58002803707240014015866e000a005c00b00b60ed2005c0030696001c16f839f00160c341a480cd100a0fe40c08413003e09dc1ec818b0025002e0018007046e02c40018007041a037c0058de30b2a10a41f8818f00c9002e0018007046e000c003834b073e0f02003c0b1002a0ed400a805900360bf40018007002a006c00587d301da0524087826f01560ca40e4897b05ba401404e80090d6200cc31a8e3f0b9a265c0f38c511ae6088a005c003002a006c00580b30185006e00a800b003601a40bd8de28037000c00d819300b9006e001800b034602342c581b2802b005400d82b6804f000c1fc827f21da017c21280410ef2009c4f3401b8036005600a802b026500560018015007a018416e8007065201541088c9d0302019e0338413085e100c1ae4067a3c6477202ac02b00aa117a010c53d0042104c9c085d7047d0156005801500aa00f4015938f000200844be40558056002c270403d80060b7413f805f1fd9005600180150016001c01e804d0166009201ec02b08be00ac01e8132809300b4202806b03c206940248326807b000c02a800706520b74108802b002a00f40c0800b09c24b24033896912d6258c48c893f177a3af46f1853709c21404044819d0c2616fc0a6806b00da25f42c58db3085a3d3a036ca6115aa1bfc56c822124da07fc664406b8ed610144c7406780060154003832905ba08440158de30a6e02240c0819d0c2616fc1b487e10dda00b202ac00b00aa00ac0d940558b16068a012c02507020cc40fc40158006015400a80b280cb06f456740558006019402a80ed0fa643b40e480070652378c06f845912f600cc27888e90955019601b80558016005401cc07b0b32068a00ac00301be00ac6f1400b80160ed4001800b05ba0054003832900aa205c72d829f2046265c6b981f1134e03a45ee803880ab0f7c001400b8006005400580b2804b03d41988140802b01540038329002a205c1da800305ba065414f819f01d24a8c18583af07e6057c66e85810b0a03440cc8025094606140b1405d811a378a00ac015056e000c00a81091bc5005602a8abb000e2ac400183f1011a0b7419482fd057206fc11580150122119455983b1222901660018007102e0a7c0cf8d730665002e003832900150156003832900a3002c02182b68017000c0aa8839030228040ce86170826053487682c100150136539833114ad0116001809118d1006e00b82fc800f006c038801b000e095c099401b808a001c026801b1bc5013600183f105c608aa022c0b1008a006c3e6895300aa0144022801b0f9a25446f1800304ce2ef4003842907e20b7419a802b009a07d423f80a900060cd416e832317a2161c1ee8982809b000c88f83cb04020132028c0450036014463280558356245c5598aa7155e113455440518036378c003804500e616fc001842910720fc416e833502aa185c0bc8763009a077c26e84031fa1013688e8102808b006c003863b1bc6000c1f88d408073000c0cf902303e23054066929a805b000c19a82dd005a0a84108401d87e2007200dc03900360ed201cc257000d007618e80028037007400d80070072000c07b869705ba00fa01cc003003a001c01c871d0e360b747f680b2807f000c19a810519b100e6001801b003a0784003863b0dda0cd41f187cd1a12254c2df8bd90fc60e3401c825703a2073c1fc83131fc612ac97d8405043500e6001833505ba0c3c185401d8006001c00e80b2806b000c1fc81bb12f500b6001833505ba0a842ba821b0df24d940ef8faf03e200a600983f9007205ac101401d8006001c1a582dd093e084400e802900061a5c1f583610ccd00a6001800706960b7410881ab1a1216fc01f401d8542001a00dc0b10006001c0598003000e006c16e85430d3a127c19c806b08fe) (ReplayFast.packedGroup 4 0x2c40018001000e00141f083f903e206d402e8114800f00040da8003001e0174002811503e20f4c036802b132642642ac81b7081e04a47c38fe300b1001600081b5000a010c15b800300ba016c01e8c9d042206040308066800b00140008169063e096400380430369001e007800500020054003800b001a00240a9804b04ca1524379845b00ae3d3c13e896912d621e449783670da100360028001051d00260028007001e000424e4005800206d4001805d00b600140168075007d001600081b5000600140008259001209c4045801d000500260098009001e000c31d805b00ba01242ba821100fa4d940e88faf0051002612b8003800206d40588007001e00540008009051e1274001827103f6054c3a1801104ca369c006892302d224ac01581ed2131004600780010336000c008820900ba01941fc808e8023003c00081fb000609c400481530336017c0b4800d006e0992006c00f0002001c00a800b093a0a3c04a862708d2369c4d482cb1245002600780010336000c138801107ed000e000800f0032066c02e801b001200ac036800d00060102004c001001e001c00580150336017400d806f02a6007c00c828f03f6002404a82950c4e096400b82650a9212443a181690de6033c155802700ae090416584d511e624ec40a401b8002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h61 h64 h91 h106 h112 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3236 u59 59) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z973 u52 52),Z3980,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1621,(R u112 Z2464 112)⟩,⟨⟨(R u71 Z309 71),Z3427,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1118 7),Z4056,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2630⟩,⟨⟨Z559,Z3746,Z559,Z559⟩,⟨(R Z1293 u58 58),Z4147,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1958,Z2765⟩,⟨⟨(R u112 Z784 112),Z3903,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1471,(R (R Z2219 u108 108) u123 123),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u112 Z3298 112),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4001,Z1000,Z1000⟩,Z1638,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z377 1),Z3515,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1831,Z2681⟩,⟨⟨Z616,Z3784,Z616,Z616⟩,⟨(R (R u91 Z1371 91) u123 123),Z4163,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u71 Z2000 71),Z2788⟩,⟨⟨(R u65 Z834 65),(R Z3921 u45 45),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1509,Z2304,Z2897⟩⟩,⟨⟨⟨Z161,Z3319,Z161,Z161⟩,⟨Z1043,(R Z4019 u32 32),Z1043,Z1043⟩,(R u65 Z1684 65),(R u121 Z2531 121)⟩,⟨⟨Z431,Z3570,Z431,Z431⟩,⟨Z1204,(R Z4104 u45 45),Z1204,Z1204⟩,Z1883,Z2697⟩,⟨⟨(R u70 Z668 70),Z3830,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1408 91),(R u112 Z2051 112),Z2808⟩,⟨⟨Z878,Z3942,Z878,Z878⟩,Z1529,Z2346,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1076 6),(R Z4037 u106 106),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1744 u106 106),Z2583⟩,⟨⟨(R u91 Z503 91),Z3644,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u121 Z1251 121),(R Z4122 u106 106),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1920 6),Z2745⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1429,Z2124,Z2838⟩,⟨⟨Z925,(R Z3962 u45 45),Z925,Z925⟩,Z1569,(R u112 Z2410 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z977 u52 52),Z3984,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1625,(R u112 Z2471 112)⟩,⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1126 7),Z4060,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1795,(R Z2641 u123 123)⟩,⟨⟨(R Z577 u108 108),Z3754,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1306,Z4151,Z1306,Z1306⟩,(R u7 Z1968 7),Z2770⟩,⟨⟨(R u1 Z798 1),Z3907,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),(R u44 Z2225 44),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u112 Z3302 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4005,Z1004,Z1004⟩,(R u1 Z1647 1),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1170,(R (R Z4091 u32 32) u106 106),Z1170,Z1170⟩,Z1841,Z2685⟩,⟨⟨Z625,Z3801,Z625,Z625⟩,⟨Z1375,Z4167,Z1375,Z1375⟩,Z2005,Z2793⟩,⟨⟨Z847,Z3927,Z847,Z847⟩,Z1513,Z2311,Z2902⟩⟩,⟨⟨⟨Z189,Z3324,Z189,Z189⟩,⟨(R Z1053 u69 69),(R Z4023 u45 45),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1701,Z2548⟩,⟨⟨Z443,Z3591,Z443,Z443⟩,⟨Z1213,Z4109,Z1213,Z1213⟩,Z1890,Z2704⟩,⟨⟨(R u70 Z676 70),Z3837,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R u57 Z2067 57),Z2814⟩,⟨⟨Z886,Z3946,Z886,Z886⟩,Z1533,(R u112 Z2358 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3378,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1091 70),Z4042,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,(R Z2591 u122 122)⟩,⟨⟨(R u91 Z510 91),Z3665,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4127,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),(R u44 Z2132 44),Z2843⟩,⟨⟨Z931,Z3968,Z931,Z931⟩,(R u91 Z1573 91),(R u112 Z2414 112),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z987,Z3991,Z987,Z987⟩,Z1629,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3495,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),Z4078,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,(R Z2646 u123 123)⟩,⟨⟨Z586,Z3765,Z586,Z586⟩,⟨(R Z1320 u122 122),Z4155,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1977 7),Z2780⟩,⟨⟨(R u1 Z808 1),(R Z3913 u32 32),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,(R u44 Z2232 44),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u112 Z3306 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1025 u5 5),Z4010,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2511⟩,⟨⟨(R u65 Z405 65),Z3547,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1190,(R Z4096 u32 32),Z1190,Z1190⟩,(R Z1849 u108 108),Z2689⟩,⟨⟨(R u6 Z638 6),Z3810,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,(R Z2033 u48 48),Z2800⟩,⟨⟨Z858,Z3931,Z858,Z858⟩,Z1518,Z2320,Z2907⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3333,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1057,Z4028,Z1057,Z1057⟩,Z1715,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z459,Z3606,Z459,Z459⟩,⟨(R u57 Z1223 57),(R Z4113 u106 106),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1901 u69 69),(R Z2722 u61 61)⟩,⟨⟨Z686,Z3858,Z686,Z686⟩,Z1416,(R u121 Z2104 121),Z2819⟩,⟨⟨Z895,(R Z3954 u32 32),Z895,Z895⟩,(R (R Z1555 u27 27) u32 32),(R u112 Z2369 112),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3385,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1099 70),Z4046,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1769,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u91 Z519 91),Z3690,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1270,Z4131,Z1270,Z1270⟩,(R u70 Z1941 70),Z2755⟩,⟨⟨Z768,Z3881,Z768,Z768⟩,Z1456,(R u44 Z2171 44),Z2847⟩,⟨⟨(R u91 Z939 91),Z3972,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1579 91),Z2419,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3294,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z3995,Z992,Z992⟩,Z1634,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3505,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4083,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1810 44),Z2677⟩,⟨⟨Z609,Z3778,Z609,Z609⟩,⟨(R u91 Z1353 91),Z4159,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u71 Z1993 71),Z2784⟩,⟨⟨(R u65 Z826 65),(R Z3917 u106 106),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1499,(R u44 Z2239 44),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u112 Z3310 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,Z4014,Z1035,Z1035⟩,(R u65 Z1676 65),(R u121 Z2523 121)⟩,⟨⟨Z417,Z3563,Z417,Z417⟩,⟨Z1196,(R Z4100 u32 32),Z1196,Z1196⟩,(R (R Z1874 u5 5) u45 45),Z2693⟩,⟨⟨Z656,Z3826,Z656,Z656⟩,(R u91 Z1404 91),Z2043,Z2804⟩,⟨⟨Z872,Z3935,Z872,Z872⟩,Z1523,(R Z2326 u125 125),Z2911⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1067 6),Z4032,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1731,Z2570⟩,⟨⟨(R Z473 u106 106),Z3613,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u57 Z1235 57),(R Z4118 u106 106),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),Z2732⟩,⟨⟨(R u7 Z706 7),Z3862,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1420,(R u44 Z2118 44),Z2834⟩,⟨⟨Z902,(R Z3958 u106 106),Z902,Z902⟩,Z1564,Z2399,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3408,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z4051,Z1105,Z1105⟩,Z1777,Z2623⟩,⟨⟨Z548,Z3712,Z548,Z548⟩,⟨Z1277,(R Z4136 u45 45),Z1277,Z1277⟩,(R u70 Z1949 70),Z2760⟩,⟨⟨(R u112 Z775 112),Z3885,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1462,(R Z2196 u59 59),Z2854⟩,⟨⟨Z952,Z3976,Z952,Z952⟩,Z1616,Z2424,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3237 u59 59) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z974 u52 52),Z3981,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1622,(R u112 Z2465 112)⟩,⟨⟨(R u71 Z310 71),Z3437,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1120 7),Z4057,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2632⟩,⟨⟨Z574,Z3749,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4148,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1962 7),Z2766⟩,⟨⟨Z786,Z3904,Z786,Z786⟩,(R Z1476 u125 125),(R (R Z2220 u108 108) u123 123),Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3299,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,Z4002,Z1001,Z1001⟩,Z1639,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,Z2682⟩,⟨⟨Z618,Z3786,Z618,Z618⟩,⟨(R (R u91 Z1372 91) u123 123),Z4164,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u71 Z2002 71),Z2790⟩,⟨⟨(R u65 Z837 65),(R Z3922 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1510,Z2306,Z2899⟩⟩,⟨⟨⟨Z163,Z3320,Z163,Z163⟩,⟨Z1045,Z4020,Z1045,Z1045⟩,(R u65 Z1685 65),(R u121 Z2532 121)⟩,⟨⟨Z433,Z3583,Z433,Z433⟩,⟨Z1207,Z4106,Z1207,Z1207⟩,Z1884,Z2698⟩,⟨⟨(R u70 Z670 70),Z3832,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1409 91),(R u112 Z2054 112),Z2811⟩,⟨⟨Z880,Z3943,Z880,Z880⟩,Z1530,Z2348,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1745 u106 106),Z2586⟩,⟨⟨Z504,Z3645,Z504,Z504⟩,⟨(R u121 Z1252 121),(R Z4123 u45 45),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1921 6),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3873,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,Z2126,Z2839⟩,⟨⟨(R u91 Z926 91),Z3965,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1570,(R u112 Z2411 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3257,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z981,Z3987,Z981,Z981⟩,Z1626,(R u112 Z2475 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3446,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1127 7),Z4061,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,(R Z2642 u123 123)⟩,⟨⟨(R Z578 u108 108),Z3756,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1317 u122 122),Z4152,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1971 7),Z2771⟩,⟨⟨(R u1 Z802 1),Z3908,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1480 u125 125),(R u44 Z2226 44),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3303,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1013,Z4007,Z1013,Z1013⟩,(R u1 Z1650 1),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z399 65),Z3525,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1176,(R Z4092 u32 32),Z1176,Z1176⟩,(R Z1846 u108 108),Z2686⟩,⟨⟨(R Z627 u69 69),Z3803,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,Z2011,Z2794⟩,⟨⟨Z849,Z3928,Z849,Z849⟩,Z1514,Z2313,Z2903⟩⟩,⟨⟨⟨Z190,Z3325,Z190,Z190⟩,⟨(R Z1054 u69 69),Z4025,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1705,Z2551⟩,⟨⟨Z448,Z3593,Z448,Z448⟩,⟨Z1214,Z4110,Z1214,Z1214⟩,Z1892,Z2707⟩,⟨⟨(R u70 Z677 70),Z3839,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,(R u57 Z2072 57),Z2815⟩,⟨⟨Z889,Z3948,Z889,Z889⟩,Z1534,(R u112 Z2359 112),Z3052⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1093 70),Z4043,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,(R Z2592 u122 122)⟩,⟨⟨(R u91 Z512 91),Z3668,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 Z1260 121),Z4128,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3877,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),Z2135,Z2844⟩,⟨⟨(R u91 Z933 91),Z3969,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1575,(R u112 Z2415 112),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z3992,Z988,Z988⟩,Z1630,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3498,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),(R Z4079 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,Z2674⟩,⟨⟨Z592,Z3767,Z592,Z592⟩,⟨(R Z1321 u122 122),Z4156,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),Z2781⟩,⟨⟨(R u1 Z811 1),(R Z3914 u32 32),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R u44 Z2233 44),Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u112 Z3307 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1027 u5 5),Z4011,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z409 65),Z3550,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1191,(R Z4097 u32 32),Z1191,Z1191⟩,(R Z1850 u108 108),Z2690⟩,⟨⟨(R u6 Z642 6),Z3816,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1400 u27 27) u32 32),Z2038,Z2801⟩,⟨⟨Z860,Z3932,Z860,Z860⟩,Z1519,(R Z2323 u125 125),Z2908⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3335,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1060 6),Z4029,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1720,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z469 u106 106),Z3608,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u57 Z1225 57),(R (R Z4114 u45 45) u106 106),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1902 u69 69),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z697 7),Z3859,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,(R u121 Z2106 121),Z2823⟩,⟨⟨Z896,Z3955,Z896,Z896⟩,(R u91 Z1561 91),(R u112 Z2371 112),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3386,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1773,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z522,Z3696,Z522,Z522⟩,⟨Z1271,(R Z4133 u45 45),Z1271,Z1271⟩,(R u70 Z1944 70),Z2756⟩,⟨⟨(R u112 Z769 112),Z3882,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1457,(R u44 Z2175 44),Z2849⟩,⟨⟨(R u91 Z942 91),Z3973,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1584,Z2420,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3295,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,Z3996,Z993,Z993⟩,Z1635,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3509,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4084,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1812,Z2678⟩,⟨⟨Z610,Z3780,Z610,Z610⟩,⟨(R u91 Z1360 91),Z4160,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u71 Z1994 71),Z2785⟩,⟨⟨(R u65 Z828 65),(R Z3918 u106 106),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1500,(R u44 Z2243 44),Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3312,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z4015,Z1037,Z1037⟩,(R u65 Z1679 65),(R u121 Z2525 121)⟩,⟨⟨Z421,Z3564,Z421,Z421⟩,⟨Z1198,(R Z4101 u32 32),Z1198,Z1198⟩,Z1879,Z2694⟩,⟨⟨(R u70 Z661 70),Z3827,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1405 91),(R u112 Z2045 112),Z2805⟩,⟨⟨Z873,Z3936,Z873,Z873⟩,Z1525,(R Z2327 u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3351,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1071 6),Z4034,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1741 u106 106),Z2571⟩,⟨⟨Z474,Z3620,Z474,Z474⟩,⟨(R Z1237 u27 27),(R Z4119 u106 106),(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1914 6),Z2736⟩,⟨⟨(R u71 Z714 71),Z3863,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u44 Z2119 44),Z2835⟩,⟨⟨Z905,Z3959,Z905,Z905⟩,(R u91 Z1565 91),Z2401,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3412,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,(R Z4052 u106 106),Z1110,Z1110⟩,Z1778,Z2624⟩,⟨⟨Z554,Z3713,Z554,Z554⟩,⟨Z1280,(R Z4137 u45 45),Z1280,Z1280⟩,(R u70 Z1950 70),Z2761⟩,⟨⟨Z777,Z3886,Z777,Z777⟩,Z1465,Z2209,Z2855⟩,⟨⟨Z953,Z3977,Z953,Z953⟩,Z1617,Z2425,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z975 u52 52),Z3982,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1623,(R u112 Z2469 112)⟩,⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),Z4058,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,Z2636⟩,⟨⟨(R Z575 u108 108),Z3750,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1295 u58 58),Z4149,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1965 7),Z2767⟩,⟨⟨Z792,Z3905,Z792,Z792⟩,(R Z1477 u125 125),(R (R Z2221 u108 108) u123 123),Z2863⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u112 Z3300 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4003,Z1002,Z1002⟩,Z1640,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z386 1),Z3519,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1158,Z4089,Z1158,Z1158⟩,Z1835,Z2683⟩,⟨⟨Z619,Z3787,Z619,Z619⟩,⟨(R (R u91 Z1373 91) u123 123),Z4165,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z2003 71),Z2791⟩,⟨⟨Z840,Z3925,Z840,Z840⟩,Z1511,Z2307,Z2900⟩⟩,⟨⟨⟨Z187,Z3321,Z187,Z187⟩,⟨Z1048,(R Z4021 u106 106),Z1048,Z1048⟩,Z1687,Z2537⟩,⟨⟨Z437,Z3585,Z437,Z437⟩,⟨Z1210,Z4107,Z1210,Z1210⟩,Z1886,Z2699⟩,⟨⟨(R u70 Z673 70),Z3833,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1410 91),Z2060,Z2812⟩,⟨⟨Z882,Z3944,Z882,Z882⟩,Z1531,(R (R Z2351 u45 45) u48 48),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),(R Z4039 u45 45),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,(R Z2588 u122 122)⟩,⟨⟨(R u91 Z506 91),Z3661,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4125,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u6 Z1923 6),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1433,(R u44 Z2128 44),Z2840⟩,⟨⟨Z928,Z3966,Z928,Z928⟩,(R u91 Z1571 91),(R u112 Z2412 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,(R Z3989 u32 32),Z984,Z984⟩,Z1627,(R u112 Z2476 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3454,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z4062,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1797,(R Z2644 u123 123)⟩,⟨⟨(R Z579 u108 108),Z3757,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1318 u122 122),Z4153,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1973 7),Z2776⟩,⟨⟨(R u1 Z804 1),Z3911,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R u44 Z2227 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u112 Z3304 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4008,Z1019,Z1019⟩,(R u1 Z1653 1),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z402 65),Z3545,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1184 u32 32),(R (R Z4093 u32 32) u45 45),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1847 u108 108),Z2687⟩,⟨⟨(R Z628 u69 69),Z3805,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,Z2017,Z2796⟩,⟨⟨Z854,Z3929,Z854,Z854⟩,Z1516,Z2315,Z2904⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3328,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1055 u69 69),Z4026,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1707,Z2560⟩,⟨⟨Z450,Z3596,Z450,Z450⟩,⟨Z1215,Z4111,Z1215,Z1215⟩,Z1895,Z2713⟩,⟨⟨(R u70 Z679 70),Z3841,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1414,(R u57 Z2074 57),Z2817⟩,⟨⟨Z892,Z3952,Z892,Z892⟩,Z1549,Z2363,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3382,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1095 70),Z4044,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,(R Z2593 u122 122)⟩,⟨⟨Z513,Z3670,Z513,Z513⟩,⟨(R u121 Z1261 121),Z4129,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1938 70),Z2753⟩,⟨⟨(R u71 Z732 71),Z3879,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R Z2142 u58 58),Z2845⟩,⟨⟨(R u91 Z935 91),Z3970,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1576,(R u112 Z2416 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3263 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R Z3993 u106 106),Z990,Z990⟩,Z1632,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3500,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4080,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u44 Z1801 44),Z2675⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3775,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u91 Z1350 91),Z4157,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u71 Z1988 71),Z2782⟩,⟨⟨(R u65 Z821 65),Z3915,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,(R u44 Z2237 44),Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3308,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4012,Z1032,Z1032⟩,(R u65 Z1673 65),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z411 65),Z3551,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1193,(R Z4098 u32 32),Z1193,Z1193⟩,(R Z1851 u108 108),Z2691⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1402 91),(R u112 Z2039 112),Z2802⟩,⟨⟨Z863,Z3933,Z863,Z863⟩,Z1520,Z2324,Z2909⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1063 6),Z4030,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z471 u106 106),Z3610,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u57 Z1226 57),(R Z4116 u106 106),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,(R Z2726 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3860,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R u121 Z2107 121),Z2824⟩,⟨⟨Z897,Z3956,Z897,Z897⟩,Z1562,(R Z2380 u106 106),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3388,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4049,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1774,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z527,Z3708,Z527,Z527⟩,⟨Z1274,(R Z4134 u45 45),Z1274,Z1274⟩,(R u70 Z1946 70),Z2758⟩,⟨⟨Z771,Z3883,Z771,Z771⟩,Z1459,(R u44 Z2179 44),Z2850⟩,⟨⟨Z947,Z3974,Z947,Z947⟩,Z1614,Z2421,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u112 Z3296 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,(R Z3997 u45 45),Z998,Z998⟩,Z1636,Z2488⟩,⟨⟨Z368,Z3510,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,Z2679⟩,⟨⟨Z612,Z3782,Z612,Z612⟩,⟨(R u91 Z1365 91),Z4161,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u71 Z1997 71),Z2786⟩,⟨⟨(R u65 Z830 65),Z3919,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1502 u32 32),(R (R u44 Z2249 44) u48 48),Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1039,Z4016,Z1039,Z1039⟩,(R u65 Z1681 65),(R u121 Z2528 121)⟩,⟨⟨Z424,Z3566,Z424,Z424⟩,⟨Z1200,(R Z4102 u106 106),Z1200,Z1200⟩,Z1880,Z2695⟩,⟨⟨(R u70 Z664 70),Z3828,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1406 91),(R u112 Z2048 112),Z2806⟩,⟨⟨Z875,Z3937,Z875,Z875⟩,Z1526,(R Z2328 u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3352,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),(R Z4035 u32 32),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1742,Z2579⟩,⟨⟨(R Z495 u27 27),Z3633,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z4120 u106 106),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1915 6),Z2738⟩,⟨⟨(R u71 Z717 71),Z3864,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1427,(R u44 Z2121 44),Z2836⟩,⟨⟨(R Z919 u27 27),Z3960,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1566 91),(R (R Z2404 u45 45) u48 48),Z3158⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3415,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1113 7),Z4053,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1780,Z2626⟩,⟨⟨Z556,Z3719,Z556,Z556⟩,⟨(R Z1291 u58 58),(R Z4138 u45 45),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1951 70),Z2762⟩,⟨⟨(R u112 Z778 112),Z3895,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1466,Z2214,Z2856⟩,⟨⟨Z956,Z3978,Z956,Z956⟩,Z1619,Z2427,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z976 u52 52),Z3983,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1624,(R u112 Z2470 112)⟩,⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),Z4059,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1794,Z2639⟩,⟨⟨(R Z576 u108 108),Z3752,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1301,Z4150,Z1301,Z1301⟩,(R u7 Z1967 7),Z2768⟩,⟨⟨(R u1 Z795 1),Z3906,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R Z2222 u123 123),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3301,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,(R u1 Z1644 1),(R u57 Z2499 57)⟩,⟨⟨Z391,Z3521,Z391,Z391⟩,⟨Z1163,(R Z4090 u32 32),Z1163,Z1163⟩,Z1837,Z2684⟩,⟨⟨Z622,Z3789,Z622,Z622⟩,⟨(R (R u91 Z1374 91) u123 123),Z4166,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u71 Z2004 71),Z2792⟩,⟨⟨Z845,Z3926,Z845,Z845⟩,Z1512,Z2309,Z2901⟩⟩,⟨⟨⟨Z188,Z3323,Z188,Z188⟩,⟨(R Z1051 u69 69),Z4022,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2541⟩,⟨⟨Z440,Z3589,Z440,Z440⟩,⟨Z1212,Z4108,Z1212,Z1212⟩,Z1889,Z2700⟩,⟨⟨(R u70 Z674 70),Z3835,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1411 91),Z2064,Z2813⟩,⟨⟨Z884,Z3945,Z884,Z884⟩,Z1532,(R u112 Z2357 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,(R Z2589 u122 122)⟩,⟨⟨Z507,Z3663,Z507,Z507⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4126,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1439,(R u44 Z2130 44),Z2841⟩,⟨⟨(R u91 Z929 91),Z3967,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1572 91),(R u112 Z2413 112),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3259 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R Z3990 u32 32),Z986,Z986⟩,Z1628,(R u112 Z2477 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3491,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),(R Z4077 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1798,(R Z2645 u123 123)⟩,⟨⟨Z580,Z3763,Z580,Z580⟩,⟨(R Z1319 u122 122),Z4154,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1976 7),Z2777⟩,⟨⟨(R u1 Z806 1),Z3912,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,(R u44 Z2231 44),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3305,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z4009,Z1022,Z1022⟩,(R u1 Z1655 1),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z403 65),Z3546,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1187 u32 32),(R Z4095 u32 32),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1848,Z2688⟩,⟨⟨Z633,Z3806,Z633,Z633⟩,Z1391,Z2023,Z2797⟩,⟨⟨Z856,Z3930,Z856,Z856⟩,Z1517,Z2317,Z2906⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3331,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1056 u69 69),Z4027,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1710,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z453,Z3602,Z453,Z453⟩,⟨Z1216,Z4112,Z1216,Z1216⟩,(R Z1900 u69 69),(R Z2721 u61 61)⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,Z1415,(R u121 Z2102 121),Z2818⟩,⟨⟨Z894,(R Z3953 u32 32),Z894,Z894⟩,Z1550,Z2365,Z3096⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3384,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,Z2594⟩,⟨⟨(R u91 Z516 91),Z3689,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,(R u70 Z1940 70),Z2754⟩,⟨⟨Z735,Z3880,Z735,Z735⟩,Z1455,Z2170,Z2846⟩,⟨⟨Z937,Z3971,Z937,Z937⟩,(R u91 Z1578 91),(R u112 Z2418 112),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 Z3293 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,(R Z3994 u106 106),Z991,Z991⟩,Z1633,(R u112 Z2485 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3501,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),(R Z4081 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1804 44),Z2676⟩,⟨⟨Z607,Z3776,Z607,Z607⟩,⟨(R u91 Z1351 91),Z4158,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u71 Z1991 71),Z2783⟩,⟨⟨(R u65 Z824 65),Z3916,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,(R u44 Z2238 44),Z2889⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u112 Z3309 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,Z4013,Z1034,Z1034⟩,(R u65 Z1675 65),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z412 65),Z3555,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1194,(R Z4099 u32 32),Z1194,Z1194⟩,Z1852,Z2692⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1403 91),(R u112 Z2042 112),Z2803⟩,⟨⟨Z868,Z3934,Z868,Z868⟩,Z1522,(R Z2325 u125 125),Z2910⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3339,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1065 6),Z4031,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1725,Z2568⟩,⟨⟨(R Z472 u106 106),Z3611,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u57 Z1234 57),(R Z4117 u106 106),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1909 6),Z2729⟩,⟨⟨(R u7 Z701 7),Z3861,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1419,(R u121 Z2109 121),Z2833⟩,⟨⟨Z898,(R Z3957 u106 106),Z898,Z898⟩,Z1563,Z2382,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),(R Z4050 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1775,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u44 Z545 44),Z3710,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨Z1275,(R Z4135 u45 45),Z1275,Z1275⟩,(R u70 Z1947 70),Z2759⟩,⟨⟨(R u112 Z772 112),Z3884,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1460,Z2181,Z2853⟩,⟨⟨Z951,Z3975,Z951,Z951⟩,Z1615,Z2422,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3297,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,(R Z3998 u45 45),Z999,Z999⟩,Z1637,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1828,Z2680⟩,⟨⟨Z613,Z3783,Z613,Z613⟩,⟨(R (R u91 Z1370 91) u123 123),Z4162,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u71 Z1999 71),Z2787⟩,⟨⟨(R u65 Z832 65),Z3920,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1508,Z2303,Z2896⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨Z1041,Z4018,Z1041,Z1041⟩,(R u65 Z1682 65),(R u121 Z2529 121)⟩,⟨⟨Z427,Z3568,Z427,Z427⟩,⟨Z1202,Z4103,Z1202,Z1202⟩,Z1881,Z2696⟩,⟨⟨(R u70 Z667 70),Z3829,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1407 91),Z2049,Z2807⟩,⟨⟨Z876,Z3938,Z876,Z876⟩,Z1528,Z2329,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3353,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1743 u106 106),Z2580⟩,⟨⟨Z501,Z3642,Z501,Z501⟩,⟨(R u121 Z1249 121),(R Z4121 u106 106),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),Z2742⟩,⟨⟨(R u71 Z720 71),Z3866,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,Z2122,Z2837⟩,⟨⟨(R Z924 u27 27),(R Z3961 u45 45),(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1567 91),(R u112 Z2409 112),Z3178⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3417,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),(R Z4054 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,Z2627⟩,⟨⟨Z558,Z3730,Z558,Z558⟩,⟨(R Z1292 u58 58),(R Z4139 u45 45),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1952,Z2764⟩,⟨⟨(R u112 Z781 112),Z3902,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1468,(R (R Z2217 u108 108) u123 123),Z2857⟩,⟨⟨Z962,Z3979,Z962,Z962⟩,Z1620,(R u112 Z2463 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
