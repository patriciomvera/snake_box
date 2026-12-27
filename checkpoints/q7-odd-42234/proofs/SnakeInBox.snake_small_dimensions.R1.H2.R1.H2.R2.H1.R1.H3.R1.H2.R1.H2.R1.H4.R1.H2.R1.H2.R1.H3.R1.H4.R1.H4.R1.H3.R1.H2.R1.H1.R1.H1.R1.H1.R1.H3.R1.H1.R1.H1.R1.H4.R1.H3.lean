import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2477276 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162391) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 17046839422) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 139103322218701)) (node (node (lf 1695889) (lf 3162439) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 125358553464916) (lf 3288703019) (lf 3288703019)) (lf 1477224663142154308) (lf 1603340847750348836)) (node (node (lf 84022336846697872777953286) (lf 3408241) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363446580124630417428) (lf 8707854109071898132676) (lf 8389500973)) (node (node (lf 6241394717) (lf 17046683653) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 1540282755446259734) (lf 1711436585126035516))) (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 102266661453876) (lf 56628540137507) (lf 56628540137507)) (lf 55531042021443) (lf 69825364418591)) (node (node (lf 1712273) (lf 3440975) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 126458467762266) (lf 15906218149) (lf 15906218149)) (lf 128106595131529) (lf 13208364209366475784230)) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (lf 30239992635415) (lf 13893198023) (lf 7449960551)) (node (node (lf 2214846491) (lf 14228185172) (lf 2214846491) (lf 2214846491)) (lf 95509714816837451367415836) (lf 136904298930389) (lf 140203706269886))) (node (node (node (lf 1368199) (lf 3457327) (lf 1368199) (lf 1368199)) (node (lf 15637733541) (lf 119858981978166) (lf 15637733541) (lf 15637733541)) (lf 7822338331541218279556) (lf 140202699612319)) (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 16712016101)) (node (node (lf 7969822186296669536392) (lf 139269) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655861) (lf 1008921229322190992) (lf 131407411994799)) (node (node (lf 14966579355) (lf 16912539772) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 52232909840411) (lf 3285391))) (node (node (node (lf 1286289) (lf 3391803) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 16644522042) (lf 58827831877675) (lf 58827831877675)) (lf 127007083520195) (lf 7181475939)) (node (node (lf 99516339658901) (lf 3391845) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 7315497035) (lf 130857723322570)) (node (node (lf 120409073885339) (lf 14362001413) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399003) (lf 186922681532436) (lf 1657385143260282928)) (node (node (lf 1335331) (lf 14362484822) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 68725718605901) (lf 3244301)))) (node (node (node (node (lf 548899) (lf 3375385) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 109961363914776) (lf 12148056227) (lf 12148056227)) (lf 6644392003) (lf 9298167940976811344076)) (node (node (lf 1433759) (lf 3375433) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 138552693194836) (lf 4094042157) (lf 4094042157)) (lf 114912455614661) (lf 129757943210180)) (node (node (lf 100615582834835) (lf 3506545) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 6376005711) (lf 130307900350669)) (node (node (lf 10805813403) (lf 1187975) (lf 10805813403) (lf 10805813403)) (lf 8389107771) (lf 14967038103) (lf 139104060407996))) (node (node (node (lf 565253) (lf 3227941) (lf 565253) (lf 565253)) (node (lf 11745419427) (lf 119858847760436) (lf 11745419427) (lf 11745419427)) (lf 55531042086981) (lf 123710025195735)) (node (node (lf 3422724115) (lf 3244369) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (lf 8560226109437932765320) (lf 130857454854342)) (node (node (lf 10330428900450345598996) (lf 3506557) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835947542) (lf 16040845519) (lf 8523735143)) (node (node (lf 2080595991) (lf 14630838362) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 136903762026649) (lf 16980582625))) (node (node (node (lf 9740205138888510980100) (lf 3424565) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 128655075131446) (lf 12416491657) (lf 12416491657)) (lf 8412670172896167501956) (lf 9371954918371161129118)) (node (node (lf 46732801122323) (lf 3440987) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 16644915306) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 1925227)) (node (node (lf 32437673631771) (lf 10200743941) (lf 32437673631771) (lf 32437673631771)) (lf 1405154423445291032) (lf 1745091) (lf 140203773452463)) (node (node (lf 8191210140627843104918) (lf 10201735192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341879) (lf 1558297154224209946) (lf 3416479))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 117661166649416) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393151171) (lf 6913024067)) (node (node (lf 6641530511650192507012) (lf 3359079) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405331) (lf 6241755205) (lf 1941613)) (node (node (lf 120409073868947) (lf 1835013) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 14832804037) (lf 24831082546)) (node (node (lf 6644080675) (lf 1835153) (lf 6644080675) (lf 6644080675)) (lf 1144019321196298414) (lf 12839352759550854397980) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 15033630744) (lf 125906229436579) (lf 125906229436579)) (lf 1614019) (lf 9298167940976408625308)) (node (node (lf 1187857) (lf 3490121) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 125358687682646) (lf 11879686315) (lf 11879686315)) (lf 114912455614601) (lf 1062977070777794724)) (node (node (lf 100615985488019) (lf 3473779) (lf 100615985488019) (lf 100615985488019)) (lf 101167217803412) (lf 6375989319) (lf 139104127590605)) (node (node (lf 10805813397) (lf 12080701492) (lf 10805813397) (lf 10805813397)) (lf 68723570860061) (lf 136903762043093) (lf 210015244501054))) (node (node (node (lf 1613957) (lf 3211559) (lf 1613957) (lf 1613957)) (node (lf 15503581351) (lf 128654940913716) (lf 15503581351) (lf 15503581351)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 10109040946669330530323) (lf 3424597) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 3154468903) (lf 2031840) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 130857387475110)) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091735) (lf 5436465225) (lf 8523735087)) (node (node (lf 6375858207) (lf 15301927012) (lf 6375858207) (lf 6375858207)) (lf 851282596235411612) (lf 136903761928345) (lf 17047683296))) (node (node (node (lf 368657) (lf 3359031) (lf 368657) (lf 368657)) (node (lf 828759099600830600) (lf 109963645616186) (lf 828759099600830600) (lf 828759099600830600)) (lf 47834058006599) (lf 15101321433)) (node (node (lf 46732801187861) (lf 3342685) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 17047683198) (lf 16040583343) (lf 16040583343)) (lf 981897982156300482) (lf 13355938164705535475786)) (node (node (lf 50031738740763) (lf 12214255621) (lf 50031738740763) (lf 50031738740763)) (lf 12416639129) (lf 1761427) (lf 1144045712696787118)) (node (node (lf 10625473221738958618640) (lf 12215001142) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705583) (lf 14967070923) (lf 3547567))) (node (node (node (lf 253969) (lf 3522881) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 126457259802696) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 1876069)) (node (node (lf 1237015) (lf 3506535) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 13758980293) (lf 7315742765)) (node (node (lf 981886983952621714) (lf 15435874309) (lf 981886983952621714) (lf 981886983952621714)) (lf 105016045559979) (lf 990910679573102740) (lf 136904835801273)) (node (node (lf 3422904355) (lf 15436226662) (lf 3422904355) (lf 3422904355)) (lf 4228358193) (lf 139103322218715) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 16644243480) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 52232909938719)) (node (node (lf 663569) (lf 3293515) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 138552827412566) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 1612349146651181126)) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772796967) (lf 14027448523) (lf 1067481769849749676)) (node (node (lf 14832345237) (lf 12483354682) (lf 14832345237) (lf 14832345237)) (lf 8389107757) (lf 136903762043081) (lf 17114718431))) (node (node (node (lf 319495) (lf 3162411) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 102266795671606) (lf 127005875298467) (lf 127005875298467)) (lf 117111747322053) (lf 140202833862815)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 58829979607107) (lf 136904835915977)) (node (node (lf 88520954912905) (lf 3539327) (lf 88520954912905) (lf 88520954912905)) (lf 101167352037526) (lf 123709085573325) (lf 69826438291535)) (node (node (lf 12819112095) (lf 15704580202) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 1794139) (lf 3195139))) (node (node (node (lf 630789) (lf 3522871) (lf 630789) (lf 630789)) (node (lf 1044936280432230536) (lf 15033909306) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 56630687948871) (lf 15101304993)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (lf 401453) (lf 1679437) (lf 13355938164155175485482)) (node (node (lf 102815008792731) (lf 13422362629) (lf 102815008792731) (lf 102815008792731)) (lf 16711622837) (lf 1744981) (lf 7449747505)) (node (node (lf 725166411895472272) (lf 13422960712) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911309487) (lf 1810525) (lf 3227913))) (node (node (node (lf 647215) (lf 3195205) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 139651399532616) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 1603340847750594628)) (node (node (lf 47832447000599) (lf 3457387) (lf 47832447000599) (lf 47832447000599)) (lf 29140480991253) (lf 15906513101) (lf 8389501029)) (node (node (lf 4093878299) (lf 2031621) (lf 4093878299) (lf 4093878299)) (lf 104466222637226) (lf 1540282755446259734) (lf 208915598770268)) (node (node (lf 11476983971) (lf 2031761) (lf 11476983971) (lf 11476983971)) (lf 1441185969646010400) (lf 139103053766813) (lf 3522835))))) (node (node (node (node (node (lf 286725) (lf 3211543) (lf 286725) (lf 286725)) (node (lf 10773132750418740527108) (lf 98966247473176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 1302663) (lf 3211591) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 126458065109076) (lf 3020251173) (lf 3020251173)) (lf 12101424440460528091144) (lf 130307766132933)) (node (node (lf 84023517438318590189256710) (lf 3441009) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464594523139899412) (lf 1695823) (lf 68726792429645)) (node (node (lf 4093878293) (lf 17046741118) (lf 4093878293) (lf 4093878293)) (lf 4094124085) (lf 14564384967) (lf 16980484317))) (node (node (node (lf 73733) (lf 3277089) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 109963242962996) (lf 56628540203047) (lf 56628540203047)) (lf 46734412161093) (lf 12913148743045081579550)) (node (node (lf 1204243) (lf 3457359) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 128657491050586) (lf 15906349229) (lf 15906349229)) (lf 119311039013001) (lf 131407277777063)) (node (node (lf 31337759301653) (lf 3416479) (lf 31337759301653) (lf 31337759301653)) (lf 34638307581975) (lf 16040714443) (lf 8523735147)) (node (node (lf 2214846487) (lf 14362001415) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 123709622493337) (lf 17114833145))) (node (node (node (lf 1630343) (lf 3277107) (lf 1630343) (lf 1630343)) (node (lf 15637880999) (lf 15033876534) (lf 15637880999) (lf 15637880999)) (lf 8412634141899923931268) (lf 140202699579599)) (node (node (lf 46730922074131) (lf 3539287) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 16644882534) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 15638241481)) (node (node (lf 7969822190145161576584) (lf 1187845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813337) (lf 1008921229322158224) (lf 140203773485263)) (node (node (lf 12819095703) (lf 17046683655) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 1558297154291458122) (lf 3293443))) (node (node (node (lf 1417361) (lf 3440955) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 138550948364346) (lf 58827831894059) (lf 58827831894059)) (lf 118211393167559) (lf 6778806339)) (node (node (lf 117108525703317) (lf 3424613) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 5436448837) (lf 130857723322538)) (node (node (lf 102815008776339) (lf 14362386518) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487979) (lf 1531274456545656852) (lf 202317522141232)) (node (node (lf 2617548835) (lf 14630469649) (lf 2617548835) (lf 2617548835)) (lf 140200551833775) (lf 68725718605853) (lf 3260685)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369281699) (lf 116558433779736) (lf 15369281699) (lf 15369281699)) (lf 11880144576919061954627) (lf 9298167940976811344028)) (node (node (lf 1695903) (lf 3408201) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 139652204838996) (lf 7315267629) (lf 7315267629)) (lf 119310502125765) (lf 129757943210148)) (node (node (lf 100615985504407) (lf 3359091) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 7449747535) (lf 130307900350637)) (node (node (lf 10537361557) (lf 10200743943) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 122609976533143) (lf 2089087))) (node (node (node (lf 1122437) (lf 3309861) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 15033860148) (lf 12282290339) (lf 12282290339)) (lf 97926090784102505085681668) (lf 123710025195727)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 15302656100) (lf 3288719399) (lf 3288719399)) (lf 8560262138234951729288) (lf 130857454854310)) (node (node (lf 10330428896601853558792) (lf 3539325) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437233557518980268054) (lf 8781650092566125297862) (lf 7449927759)) (node (node (lf 4228112411) (lf 1835015) (lf 4228112411) (lf 4228112411)) (lf 139100906021021) (lf 136904298930377) (lf 139654890193120))) (node (node (node (lf 13490135177) (lf 3473717) (lf 13490135177) (lf 13490135177)) (node (lf 15637880997) (lf 16644489270) (lf 15637880997) (lf 15637880997)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 29139004497941) (lf 3490139) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 138554169589866) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 59930565173291)) (node (node (lf 50029859676187) (lf 10201636888) (lf 50029859676187) (lf 50029859676187)) (lf 12416639157) (lf 1745043) (lf 1144045712696983758)) (node (node (lf 1318945) (lf 12080021521) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 14832853195) (lf 3449251))) (node (node (node (lf 1679517) (lf 3375425) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 119860189937736) (lf 102815948431523) (lf 102815948431523)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 7822122132367603810436) (lf 3408231) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 7315628109) (lf 7315742821)) (node (node (lf 837756402579759250) (lf 1835141) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 14832803989) (lf 16712016089)) (node (node (lf 2886000675) (lf 15301640209) (lf 2886000675) (lf 2886000675)) (lf 1144019321196298398) (lf 12839492372788972978204) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 125354526933016) (lf 12148121765) (lf 12148121765)) (lf 13624729795) (lf 1826911)) (node (node (lf 139273) (lf 3162443) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 126458199326806) (lf 11611234469) (lf 11611234469)) (lf 128107668906183) (lf 1892455)) (node (node (lf 118209782145171) (lf 3506547) (lf 118209782145171) (lf 118209782145171)) (lf 103366241058964) (lf 7449731143) (lf 139104127590573)) (node (node (lf 12684894365) (lf 12214255623) (lf 12684894365) (lf 12684894365)) (lf 4094074925) (lf 123709622509769) (lf 1720444884026638398))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 16644472884) (lf 15503646887) (lf 15503646887)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 16913268860) (lf 4228243499) (lf 4228243499)) (lf 50033081294923) (lf 136904835916005)) (node (node (lf 101715631349911) (lf 3441023) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 5436448841) (lf 69826438324327)) (node (node (lf 86441664369572614550798358) (lf 15435874311) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1135011022429913260) (lf 9150593986187843240136) (lf 16913465568))) (node (node (node (lf 630801) (lf 3408183) (lf 630801) (lf 630801)) (node (lf 1044936280432230564) (lf 116560715481146) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 56630151028807) (lf 15101321425)) (node (node (lf 83417800140907063963435012) (lf 3162463) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053955576194228418) (lf 13355938164705535475754)) (node (node (lf 50031738707987) (lf 12214902838) (lf 50031738707987) (lf 50031738707987)) (lf 16711622839) (lf 1794243) (lf 1144045712428351662)) (node (node (lf 123705863954589) (lf 12482723857) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705567) (lf 14967070875) (lf 3383707))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 128656283091016) (lf 129204361715875) (lf 129204361715875)) (lf 8486430125394151096454) (lf 59930162520101)) (node (node (lf 47830433718291) (lf 3359083) (lf 47830433718291) (lf 47830433718291)) (lf 31339638579237) (lf 14832738507) (lf 68726792478821)) (node (node (lf 1286173) (lf 15436128358) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 1761367) (lf 136904768684216)) (node (node (lf 6644129827) (lf 15704342545) (lf 6644129827) (lf 6644129827)) (lf 4228259873) (lf 123709890977949) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 138548666662936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734143692867) (lf 69825364451407)) (node (node (lf 1187977) (lf 3342667) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 139652339056726) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 1612349146651181094)) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772796951) (lf 14027448519) (lf 1135037413930401964)) (node (node (lf 14832607389) (lf 13422362631) (lf 14832607389) (lf 14832607389)) (lf 8389107741) (lf 119311441666201) (lf 17114718399))) (node (node (node (lf 581639) (lf 3195179) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 1237139) (lf 3408215) (lf 1237139) (lf 1237139)) (node (lf 7449600047) (lf 16644866148) (lf 7449600047) (lf 7449600047)) (lf 12175256455500821782594) (lf 16712016103)) (node (node (lf 119307280490633) (lf 57349) (lf 119307280490633) (lf 119307280490633)) (lf 855785096552431766) (lf 123709085573321) (lf 69826438291503)) (node (node (lf 14966595743) (lf 2031623) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 52233044189259) (lf 3219847))) (node (node (node (lf 368669) (lf 3178809) (lf 368669) (lf 368669)) (node (lf 1044936280432214152) (lf 125356808634426) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 98530627489893313900199942) (lf 15101206689)) (node (node (lf 99516071190675) (lf 3342687) (lf 99516071190675) (lf 99516071190675)) (lf 97318457409680) (lf 5436448843) (lf 131407546245323)) (node (node (lf 120407194837147) (lf 13422862408) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 51132995510293) (lf 7315529777)) (node (node (lf 1008894837821505680) (lf 14227767313) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911309471) (lf 51133398294605) (lf 3293449))) (node (node (node (lf 9961593105864873607174) (lf 3227973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 117661971955796) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453701) (lf 1603340847750594596)) (node (node (lf 30238650327059) (lf 3506539) (lf 30238650327059) (lf 30238650327059)) (lf 31339638464533) (lf 14832738501) (lf 7315693645)) (node (node (lf 6241361947) (lf 2031749) (lf 6241361947) (lf 6241361947)) (lf 104466222637210) (lf 188022797295638) (lf 208915598770236)) (node (node (lf 93469629776035) (lf 16912449553) (lf 93469629776035) (lf 93469629776035)) (lf 1441185969645944864) (lf 123709890928845) (lf 3178773))))) (node (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 100065759117336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6644342851) (lf 139103053717709)) (node (node (lf 1433735) (lf 3227975) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 128657088397396) (lf 7315234859) (lf 7315234859)) (lf 1477220814650114056) (lf 128108474179749)) (node (node (lf 84023517546404981246148614) (lf 3457393) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 11363464596172608667668) (lf 5436465227) (lf 68726792429613)) (node (node (lf 6241361941) (lf 1187847) (lf 6241361941) (lf 6241361941)) (lf 4094124077) (lf 14564384919) (lf 16980484285))) (node (node (node (lf 172037) (lf 3178789) (lf 172037) (lf 172037)) (node (lf 10846928735012479320070) (lf 116560312827956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 55530505183301) (lf 12913288357382577569822)) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 16644784218) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 31338296188951) (lf 3441021) (lf 31338296188951) (lf 31338296188951)) (lf 93694038668630720082395158) (lf 14966972615) (lf 7449960527)) (node (node (lf 4228128799) (lf 14362402902) (lf 4228128799) (lf 4228128799)) (lf 103916399665309) (lf 136903762026697) (lf 17114833121))) (node (node (node (lf 1122313) (lf 3375413) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 125356540198966) (lf 15637733513) (lf 15637733513)) (lf 8412670170696942895236) (lf 140202699579551)) (node (node (lf 29139004465171) (lf 3359067) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 16712016073)) (node (node (lf 7969822190145161560200) (lf 1089553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655833) (lf 1761493) (lf 140203773485231)) (node (node (lf 14966579351) (lf 17046757502) (lf 14966579351) (lf 14966579351)) (lf 4228309039) (lf 1558297154291458074) (lf 3326211))) (node (node (node (lf 1679505) (lf 3522875) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 139650460008506) (lf 58827831861283) (lf 58827831861283)) (lf 127007486189767) (lf 6778806307)) (node (node (lf 117110136316053) (lf 3457381) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 6241787981) (lf 129758144315562)) (node (node (lf 120407194820755) (lf 14630469637) (lf 120407194820755) (lf 120407194820755)) (lf 94902964506261946789871642) (lf 14564368581) (lf 202317387923504)) (node (node (lf 2885984291) (lf 14630920282) (lf 2885984291) (lf 2885984291)) (lf 140200551833759) (lf 68725718556749) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 117657945423896) (lf 99517413499043) (lf 99517413499043)) (lf 13356277955) (lf 9298167940976811278492)) (node (node (lf 1695919) (lf 3424585) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 119861129461846) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 127558718357668)) (node (node (lf 118208171548823) (lf 3391859) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524836) (lf 5302214727) (lf 139104127639757)) (node (node (lf 12684861595) (lf 10201653272) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 999917878962077846) (lf 210015244632158))) (node (node (node (lf 1220741) (lf 3326245) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 125356405981236) (lf 15503515811) (lf 15503515811)) (lf 97926681079912863791333380) (lf 140202833862875)) (node (node (lf 3422740499) (lf 3375445) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 15436873830) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 10330428900450345598984) (lf 3359103) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579666835849238) (lf 1712209) (lf 7449927727)) (node (node (lf 6375596059) (lf 1835143) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 123709622395033) (lf 17047716088))) (node (node (node (lf 7379382255801213173892) (lf 3506485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637717129) (lf 138550679928886) (lf 15637717129) (lf 15637717129)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 46731190542357) (lf 3178845) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (lf 129207314800843) (lf 61030076801099)) (node (node (lf 32437539397651) (lf 12080021509) (lf 32437539397651) (lf 32437539397651)) (lf 101717107974297) (lf 1794263) (lf 1144045712696983726)) (node (node (lf 2214846489) (lf 12080783412) (lf 2214846489) (lf 2214846489)) (lf 8523341855) (lf 14832853147) (lf 3482023))) (node (node (node (lf 1679533) (lf 3408193) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 15034024008) (lf 129204227498147) (lf 129204227498147)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 7822230218758660702340) (lf 3424615) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959840787) (lf 100344827939109294114947140) (lf 8389501035)) (node (node (lf 981871590655615122) (lf 15301640197) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 14295802005) (lf 16712016057)) (node (node (lf 3422871587) (lf 15302008932) (lf 3422871587) (lf 3422871587)) (lf 1144019321196232862) (lf 123709890978005) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 126454038577176) (lf 15369347237) (lf 15369347237)) (lf 1630403) (lf 52232909938767)) (node (node (lf 270353) (lf 3195211) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 128657222615126) (lf 12684992683) (lf 12684992683)) (lf 119310502125705) (lf 61029808365639)) (node (node (lf 118209782210711) (lf 3539315) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163456660) (lf 7449862223) (lf 1135037413930598604)) (node (node (lf 14832378013) (lf 12214919222) (lf 14832378013) (lf 14832378013)) (lf 4094074909) (lf 136904298930391) (lf 1720444884026638398))) (node (node (node (lf 73735) (lf 3260711) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 138550545711156) (lf 100617059360931) (lf 100617059360931)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 17047486590) (lf 7449468971) (lf 7449468971)) (lf 58829979623499) (lf 128108608659657)) (node (node (lf 119307280507017) (lf 3473791) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168998) (lf 12396576851988690042896) (lf 61030076833871)) (node (node (lf 10805829787) (lf 15436144742) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913244) (lf 8265118743802991411352) (lf 3162371))) (node (node (node (lf 237573) (lf 3424567) (lf 237573) (lf 237573)) (node (lf 1044931881714614408) (lf 117660227125306) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 56630687899719) (lf 15101321377)) (node (node (lf 83418980732527781374738436) (lf 3211615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450033) (lf 1053962173263995074) (lf 13355938164705535279146)) (node (node (lf 10404224882845128286226) (lf 12482723845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 1794195) (lf 7449976913)) (node (node (lf 123705863954585) (lf 12483436602) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672815) (lf 14698504347) (lf 3178761))) (node (node (node (lf 647185) (lf 3391811) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 16644636744) (lf 129205167055019) (lf 129205167055019)) (lf 8486466154191170060422) (lf 55531981545509)) (node (node (lf 30238650343447) (lf 3391851) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834789) (lf 15906480331) (lf 59930565189709)) (node (node (lf 2214830107) (lf 15704342533) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 52232641372183) (lf 2072701)) (node (node (lf 11208532131) (lf 15704662122) (lf 11208532131) (lf 11208532131)) (lf 4094042145) (lf 139103053766869) (lf 3424531)))) (node (node (node (node (lf 1597603) (lf 3522847) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 69825364451359)) (node (node (lf 1319057) (lf 3375437) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 15034171482) (lf 15906250925) (lf 15906250925)) (lf 128107668906181) (lf 1612345298024710182)) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772698647) (lf 14966989007) (lf 1135037413527748780)) (node (node (lf 8117414157133615939732) (lf 13422878792) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 136903762043033) (lf 17114587327))) (node (node (node (lf 1122439) (lf 3244331) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 1269907) (lf 3424599) (lf 1269907) (lf 1269907)) (node (lf 91277957943850287122169894) (lf 138553766936676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175328513094859710530) (lf 15638257865)) (node (node (lf 7969714099905612644488) (lf 1105925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465886920854) (lf 123709085556937) (lf 140203773485287)) (node (node (lf 10671579287) (lf 2031751) (lf 10671579287) (lf 10671579287)) (lf 4228341815) (lf 52233044189211) (lf 3227907))) (node (node (node (lf 630829) (lf 3227961) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (lf 98531217785703672605851654) (lf 8302034753247350751392)) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 5167996997) (lf 131407546245291)) (node (node (lf 102814874558611) (lf 14227767301) (lf 102814874558611) (lf 102814874558611)) (lf 16711622809) (lf 186923151433796) (lf 202317522370640)) (node (node (lf 1008894837821472912) (lf 14228267092) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 140200551866551) (lf 68725718605909) (lf 3178765))) (node (node (node (lf 1302673) (lf 3293509) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 119860995244116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 40136939708425) (lf 1603336999258325028)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782372) (lf 15906480325) (lf 7315693613)) (node (node (lf 2214830101) (lf 16912449541) (lf 2214830101) (lf 2214830101)) (lf 103366643761306) (lf 188022327394326) (lf 208915598639164)) (node (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 1441185969377509408) (lf 139103322218709) (lf 3227925))))) (node (node (node (node (node (lf 548883) (lf 3277079) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 102264782405656) (lf 11611185315) (lf 11611185315)) (lf 5033746499) (lf 139103053717661)) (node (node (lf 1695879) (lf 3342663) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 16644735060) (lf 3288703013) (lf 3288703013)) (lf 1477224663142137864) (lf 130307497435301)) (node (node (lf 84023517546408279781031942) (lf 3482023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103916265447589) (lf 5436465223) (lf 139104127639781)) (node (node (lf 6241624093) (lf 1105937) (lf 6241624093) (lf 6241624093)) (lf 4094124061) (lf 14967038151) (lf 16980353213))) (node (node (node (lf 303109) (lf 3195173) (lf 303109) (lf 303109)) (node (lf 10847144907794593103878) (lf 117659824472116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55531042054213) (lf 12913288357382309134366)) (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 138553095848026) (lf 1433647) (lf 1433647)) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 84626873552489231146975240) (lf 3473789) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437260579666835947558) (lf 16040714439) (lf 7449960495)) (node (node (lf 6375612447) (lf 14630469639) (lf 6375612447) (lf 6375612447)) (lf 139100906021045) (lf 119311307448473) (lf 17114800353))) (node (node (node (lf 9739988966106397196292) (lf 3391797) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 126456051843126) (lf 15637815461) (lf 15637815461)) (lf 8412670172895966150788) (lf 8265145767599913156766)) (node (node (lf 46731190509587) (lf 3391835) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 1117020816129425608)) (node (node (lf 1269787) (lf 1187973) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 1794261) (lf 140203773452495)) (node (node (lf 14966841503) (lf 10200743953) (lf 14966841503) (lf 14966841503)) (lf 4228309023) (lf 1558296054712582170) (lf 3350935))) (node (node (node (lf 1417349) (lf 3277117) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 116561655005256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023060679) (lf 7181492323)) (node (node (lf 117110136348821) (lf 3506533) (lf 117110136348821) (lf 117110136348821)) (lf 3691405347) (lf 7315529805) (lf 130857655943338)) (node (node (lf 120409073901723) (lf 14630821978) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 14564368533) (lf 811059)) (node (node (lf 3422855203) (lf 1835025) (lf 3422855203) (lf 3422855203)) (lf 860289795624386718) (lf 68725718556701) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 119856968712216) (lf 125905692565667) (lf 125905692565667)) (lf 13624713411) (lf 9298154428528259072156)) (node (node (lf 927837191354318982) (lf 3457353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 15034138710) (lf 7315234853) (lf 7315234853)) (lf 110514274869385) (lf 129757741613220)) (node (node (lf 118209782161559) (lf 3424627) (lf 118209782161559) (lf 118209782161559)) (lf 103366442524820) (lf 6375989323) (lf 139104127639725)) (node (node (lf 14832345243) (lf 12080021511) (lf 14832345243) (lf 14832345243)) (lf 68723570860077) (lf 123709622509781) (lf 210015244632126))) (node (node (node (lf 1351813) (lf 3162407) (lf 1351813) (lf 1351813)) (node (lf 12282355879) (lf 126455917625396) (lf 12282355879) (lf 12282355879)) (lf 112713432342723) (lf 123710025195679)) (node (node (lf 3422773267) (lf 3391829) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 15705309290) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 10330428900450345582600) (lf 3383707) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579116744491030) (lf 5436465229) (lf 8523735119)) (node (node (lf 6375596055) (lf 15301640199) (lf 6375596055) (lf 6375596055)) (lf 139100905971869) (lf 136904298930329) (lf 17047716064))) (node (node (node (lf 237585) (lf 3522869) (lf 237585) (lf 237585)) (node (lf 15637881009) (lf 139650191573046) (lf 15637881009) (lf 15637881009)) (lf 56629748359235) (lf 15101321437)) (node (node (lf 46732801155093) (lf 3277149) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 16913465468) (lf 16040452263) (lf 16040452263)) (lf 129207314768067) (lf 61030076801067)) (node (node (lf 50031738724379) (lf 12080685108) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297269) (lf 1761475) (lf 1076488969238724782)) (node (node (lf 2214830105) (lf 12214255633) (lf 2214830105) (lf 2214830105)) (lf 69823216705591) (lf 121510733373595) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 3440961) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 125357748158536) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 7181459491)) (node (node (lf 7822230220957683957892) (lf 3457383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 92484965266054652776169490) (lf 14027432139) (lf 7315742797)) (node (node (lf 981886983818403986) (lf 15301910628) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584834533905444192282) (lf 119311307415701) (lf 16711884985)) (node (node (lf 6644097059) (lf 15435874321) (lf 6644097059) (lf 6644097059)) (lf 1144019320927797406) (lf 123709890977997) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 128653061865496) (lf 15369412773) (lf 15369412773)) (lf 1663171) (lf 69825364451415)) (node (node (lf 401425) (lf 3244363) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 16644751446) (lf 15906218155) (lf 15906218155)) (lf 119311039013061) (lf 61029808365607)) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 100949364644900102929465414) (lf 1135037413930598572)) (node (node (lf 12684861589) (lf 12482723847) (lf 12684861589) (lf 12684861589)) (lf 8389107765) (lf 123709622509721) (lf 1720444884026638398))) (node (node (node (lf 188423) (lf 3309863) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 139650057355316) (lf 127005338427555) (lf 127005338427555)) (lf 125908377182403) (lf 140202833862863)) (node (node (lf 1220755) (lf 3539285) (lf 1220755) (lf 1220755)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (lf 58829979639883) (lf 15638257893)) (node (node (lf 119309428007063) (lf 3506559) (lf 119309428007063) (lf 119309428007063)) (lf 104465954168982) (lf 114912858317001) (lf 61030076833839)) (node (node (lf 10805829783) (lf 15704342535) (lf 10805829783) (lf 10805829783)) (lf 1135011022429847708) (lf 9150562459341049888920) (lf 3187075))) (node (node (node (lf 368645) (lf 3506487) (lf 368645) (lf 368645)) (node (lf 1044936279761125512) (lf 119859250413626) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 56630687883331) (lf 15101305049)) (node (node (lf 83418980840616371454885892) (lf 3277151) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 401455) (lf 1053962173398212802) (lf 13355929156955920744490)) (node (node (lf 10404368998033204142098) (lf 12483338298) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622745) (lf 981902380739608722) (lf 7449976881)) (node (node (lf 123705863938201) (lf 13422362641) (lf 123705863938201) (lf 123705863938201)) (lf 69823216672799) (lf 999920078253801626) (lf 3211529))) (node (node (node (lf 385055) (lf 3178821) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 138551887888456) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489704943750) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 3441003) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834773) (lf 14027432133) (lf 59930565189677)) (node (node (lf 1946378261) (lf 15704563818) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 188022797295686) (lf 68726792364093)) (node (node (lf 11476967587) (lf 2031633) (lf 11476967587) (lf 11476967587)) (lf 1441185969646010416) (lf 139103053766861) (lf 3490067)))) (node (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 100067638165556) (lf 56628003266595) (lf 56628003266595)) (lf 55530505150531) (lf 69825364418639)) (node (node (lf 1450129) (lf 3391821) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 125358956118106) (lf 12684992677) (lf 12684992677)) (lf 119310502109321) (lf 1612349146650951718)) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (lf 34638307680295) (lf 16040730831) (lf 1957999)) (node (node (lf 1302559) (lf 14227767303) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 123709622493385) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 117659958689846) (lf 12416508069) (lf 12416508069)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 136904835899593)) (node (node (lf 7969822190145161576596) (lf 1089543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 941365585509941392) (lf 131407411994831)) (node (node (lf 12819095707) (lf 16912449543) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 51133398212635) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3359035) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438747504683) (lf 128655343566906) (lf 32438747504683) (lf 32438747504683)) (lf 113812943986883) (lf 6913040483)) (node (node (lf 117110136283283) (lf 3375461) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 6241755211) (lf 130307900137643)) (node (node (lf 120407060603027) (lf 14228168788) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 186923151433748) (lf 202317522370608)) (node (node (lf 1008894837687255184) (lf 14362001425) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 140200551866543) (lf 51133398294557) (lf 3195149))) (node (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 15034122324) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 13134568224772871192612)) (node (node (lf 47832447049751) (lf 3375473) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782356) (lf 15906611405) (lf 8389501005)) (node (node (lf 4093911069) (lf 16912523388) (lf 4093911069) (lf 4093911069)) (lf 104466155389082) (lf 1540282755446259734) (lf 1711436585126035516)) (node (node (lf 55528894275619) (lf 17046683665) (lf 55528894275619) (lf 55528894275619)) (lf 1441184869865881632) (lf 123709890928797) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p2477276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4bc47bb8dd21dea1b0c029004e2d7a02ac43d0d11000e00187bb01f22544078805507762e2c1b0894c90172b8c42443618776051c1a3880b07020d845ca405580aa2d125a8cba508aa2d444784bab95c622c202ac0f10352000c3dd80f900aa25425d4c729174f197c34c4ba5843a08cc36286c112e225644b68455172f197c34e405580aa0d1c4a68b3f046625c45bc894d125a1f4c456821d12d22e3c5b485a116fe25725bbc65f16e31ca434d4055804a008c0978809101a1f4c3e5892d10de01524a0c2330d551fae1ee837a80ab051c1fc83fd00aa26043d1897d172e0e241ee895480ab01544a0800112761e443c7861f0c2e0abc3f548af88ce1aa240ac23316ed1eee02a81a9000224ec4578317020e200c3dd881502aa000c078897916e20eec1b08b8b129a0d1c405c027004a008c0978305108e202a5b8c97900aa06a4000893b115e0c5c08388030f7620540aa8961000603c45b84ba3859a023a5b8cba3068e2dc44a64b45968a2602585cb0b12592e8e0128023025e20343e5886f07f20e245d0c97d0f5225a25cfc84710d9142e285878c908f248c42348e192462382407c8dd101d22be4578960973b119c2c6485190a224bc43548139236204a5cdc6c516d122be4a883450006009401188af025d2e660e383ee96831e4428a878e915f202c3e488af16812e5e1c08389172b0dec4aa47eb80f6055c3f58b93923a20525c3c0270466085c4b8896d10bf1be459945138aee144c3c643f58e5e1e32001c85f01f2254407883f500051f3e1d3837a87eb0eec4bc812586a60cda001c7cf12d2217c07c8951000604940d480f112f21ea44be89690f4e26045ab83f512992d5e0138025072e0c144228847170e21221fac7a71302051c02a8941000224ec59f834f17220e041c483f512aa05545ab837d102a140c12e87bb0fd601ec398878f057a24d4483884097231e9c4c08b8d16fe25742d08773171f1e9c4c082330d821b144b8896d12b22de422a865f126a23bc34e4b8d915a22bc4588b878fa61f243e5892d10da24943c783f70eae1dea466c2170d861a2a3e7c85f01e2049407c895112d22e1c4c081a900b201544a08029004e009449d8979171625343d4897d072e0c144228847109221343e987c90f961f3c496886d124a22d43c7879107ee1df430f8617055e158403d85e90fd2246c4664b8b869e0cda5c4c3890ef92e1e3d3897896bb1c4c037485f90be25e44b48b5d03520154000893b07860f240aa8107102a24744014b85924624825becb631089217e4b08979000604940d480f100aa000449d885f12a2041c40187bb102a2df40aa4b838b221dca5bec35316fa25c45c0c23306712dfe01480250ac12df65a28981004e00945b8894d16fa0b7c1804b7d908a2dee3e9892d16f31ca43c74b71927a00845adcb3f04562b7a5a2c7a712d1217e5ad894d10be25c435d8b4496b7009c01282dd06020c9c5aacaf510892d165b4859512d1217e4b48029004e16543d3898110be1d9c16e894d16d21b044b6867d0e52238434d87c911d5217e0138025064e21443e98845060225345b486c116e225b2001c0f1000603e44a8821d12f2213e1a98338906b1f4442747c18fa624b43c74003843a04940d480f100aa000c000893b168a25440838803100e1eec3e08815106a055411282b705622ddc4a682df16aa21143e9885f16b52dde1a58338968b258410e812506420c8c4bc8b4516eb1b0435d896d12e22dc632f8b7096e71f3c45a4b718052009c33e88df12171f4c4854b6f8ac22db6472890711652dae46e884c96cb248c4574b4592d216545b28971167a25645b4894d0052009c01280230602211c3e4888b16892da61ac877296cf2c4c4254b6592d216543b983590f521e9c4a6897d13020e5c3948b310f1d2d8e497892c968b2d142424b6188a61a625afc65f0cf9242e485876896bb1e9c4c04833922e20ca5adc38306cd2d663e9885e96af250c49e83db07b2023a5aac2df16a7009c012830096a31214448c7cf11212d3e22c85770a2a1a625a6c8bd123224ca5a5c4670d59221648b8884969311542424b478c2a11642bb4b4588961ab25a1c44b0d312d0601480250a8a15844ae4b3f869e0ce259ec4670d721ab259dc2df071a0bf259cc845166f24bc4744b35884e19f2599c65f0cf52cc616e892d12661f4c3e5884510d6215417f83f902420ca2597c2a904cd21de20184dd097610b4449891b10ed2cb6346868b09fa1102590c52716412cae3a48527011d2ca613b86e6964f198437586d2964b08b435d86ac9647247c479c92f11e52c86168808e963f13d414b806e963b1c845564b1b81fe03f45754b199422033c51548ef920e23ba58bc0bf0abd2c560fe868e96271f344724b1181f20ca2587c4270ab92c3645c8b0b8fa622b2584c6c10d112bde005820115ed2c1e2aa8553003d17de2fb806e960b0eac5794b038dc61b9c15184f500dd2c063f587df80be1eec3ef4aff8e421a6a57ec7b500152bee06480d115f3002c57bc05f0f6a246c3ee4af5925e2142579c70f0e1a01ba578c3cf0f1d2bbe37c8aed872e1dea575c22104462ba6005807b0f7224743f54ae78fd601ea572c77915c71f2c4924ae1881e1b8256fc54f0aa2007a56ec22d0d592b6e11986ac95b3012c12b4ad784120c4256ac2170d19) (ReplayFast.packedGroup 6 0x106464c89cc993f1be464f4ca797561572652c9191161328e354855308e1328603185d90d661ae44f689d918f627f437c89e90bda277464fc427193b157457288b08f931d743e48900993724644714c998d1a2c1e1088b06992f0d544e8480d92322032644cc89126932561e48c9385ba2f041a08c8c9923033c4948bc0991f2464458855e98a71be45d48c530ef1223648c888c990b32144f04c8d924a2154194485990e62162645c91912661e3a644c8ef0d31321e2f689e89793197c37c8bc8990b15340314c838df21de2640c71f0dc531fe499880098fb0eec3c74c7b80c617c44f44c798f5227e263bc45518eb15dc34c8c4b91de22fa60fc6bb0c1f08b4355406398ea0184032860f0a8a018a306c6b30d55018e030806518ea18340318c1b98be2802031c9e500c2019463a860f0bb2018c60f47d398e227c2031c38113c2185c3c589fd00c601843be891f125e231449685c50f22051c1dd89f907721f4c6258c1b1715307e4f089e50c2e1e2c030806518ea183c4fe85d9183e24c44918921118e17140a387d3178227344fc834f0ad60c3a60fcc1f0f2131d663a89f8983f0eec1e189d5183e0dea482c907120931d63d489e896d7085c35b868c916b22d45b582fe98e70f0c3c74c718e521154637cbb30f1931b607c8345183a0f2461183288aaf006400e855698d7198433d4c698d6e1a22633c32916360c9a3f6c7ed00f5319622a857c98c71bb43bc4c6196461b4a3e4c7c912421de262fc7a713f1312e04e809b06b616a46254c5d83fa19ea5cacb9505f9316e374868a98b30e343be4c5781e215ea62ac3810ef9314e59b891e98a324ac41a82fc989f1d74626c92d187f24bc47f49f5810201fc37486f90dda27b44fa86b30ea61b823e9c9d1140201fc03e83ef176a24b43e9891f0efa0e041c48c3e989703940a24c49863a1df2623c09d0136043c622c3550285310e39086670d31310616e82fc987f0dec4ea4c3d8e521e323e5c8ed0f9624cc3c64c3b8d661d4a61cc6e90cf130de59b88ac986b1f4c4968bb49867028404d84670d7216642564c318b321dca617c0cf060130b61e48bb5064e30ae499885592322152614c933184f24644764c2587060da2611c8c111ba215a610c8bb12462432586c577161a157260fc07d00c202f40b64c1d81f215ea60dc07d131202ec08c4c15982a0bfa60cc09f0136305e1a98bb6982b2de44224c138e461e32608c55502d5303e11c86b0981b08e43564c0b9792109c5b7487192720fe43e8c7d110e130263998698980f1c8c3c74c0585ca0ca2571cae311c5300e1a7830c9803115434e4bff8e661a6a5fec4250cf12fee07c8bf9877a0ca25fbc6f30ef51bd633086f5085219e25fac0bf06212fce172876897e30e041864bef8e3e1aa25f6c66117d71bac33c447d8afa11f40954be9839e032c0944be7801620c43dcc91d0f712c06580807a97cb0a345f1c28707ed2f86225857c97bf03e42be4bdd851a0a1c1ff4bdb85ba0ca25ecc6d90da6138425d4bd78e6620025eac0cf0ac12f4e1c183f897a30b7c1c182fc979f1bac5e44bcd84660cf23eec7dd00bd2f2e067855e9793109c33c4bc785c61eda5e2c7c912422bb257ecb6f0cf11ede3db8afc978711542bb492992522dcc2af4bc1872e1df25dfc0cf05fd2ef613082650b8a170c0a78153097212d457c4bbb87861e4a449c91b11250ed620784f1088d0ece1da806907652ee63be891f0fa624b45784bb7846609625d0c4fb08812e465c78a6d0b2a29a25c7c5990b562a3a5c6c4fb088d17de2fc85f68eff1dfc5bac90b123d2d5e23286a896a308ac19c488f920e223a5a2c6e90d112566025814090030f243c74001968a25e400088010d821aec4b6897106c2238c3e5892515de2e8249dc31d0ef1200619f8003171e252218ecb63123d04162ce8772800325345a2897900022e443b580f1020a254459f876b16a1041618e86c10d762e6c4b6897112b2197c22a836111ca1a72000c979168a25345c88003000224ec5ab810510021edc42d834896af0c6c5ba4b4592f22d144a680f1176e25a43d487a712fa26045ab83bb17192ede001835d12912ed61e4879097672d342bb4bad923222f25bcc92f11712d165a28b791723000c4a4835b171f1dcc2d7896896f303c45c7895117160eec5bc48e5966e237a3e6c8e50f1e1f3449a4b8f87922de636086bb12da25c41b08ba516f1000e001897896b7199c585c4550d31142e284850a91a7246c46947f391b61f1e03d87c70fe5000e00180f912a203c45858b5a970f0e341b44b0b971e2e1c5c58b3f077608cc4b889690f4e16844c0895d16f22c2c5bf4b87970e2e3e1a3894c970f0cfc3b98b3f16a300a40118b9b0d7625645a8897096b7000c07c80f112a225a43d487a712fa26045c7894d17162cfc1a78b5b077608742d0895d17222dfc1c088b3061a1f344728b86971f2d5c1dd812496b72e2c59f834f0ee60eec10e8b8e800725840788003127a00841a2834712a22d6c4a64b8d87920cdc4a84003968a000c1dd80f1079204944a84adf8e721e32001cb4512c2000c5d6895d12d21ea44be8b7f115a1f4c49688c5127a00845c6878f07121c7c391895512ea153456f8965165217745d8c4b10b8d2ebe1a78772975b15144b04ba596c6237a5cac80b0ef92d7e5b78b348007)) (q (ReplayFast.packedGroup 6 0x269400f49159342007a489c995003d24464e0801e921f26b400f490d937a007a483c9c5003d23f64dc801e91bb267400f48d99322007a465c98d003d231e4da801e918b26c400f48c19332007a451c9a9003d22864c4801e913f261c00f4085810a007a041c083003d010e021801e8083010400f403d807a007a019c033003d21a649e801e810f021c00f403f807e007a02fc86900bd002e434800a905b21a4416407b91b201ea3e1c8d90f85226646c88988fb723643ed47e391fa1f8a3e2c8fd0f891efe47e87be8f7b245c3de485d922e2172414c9171051201648b88048ffb245c3fe47d9922e1f6244ac91d112920ee48e883a904f24744134839923620e2417c91b105d206e48c881a81632464058489d924624323fac9230fe9102e491840a90eb248c463486192462182439c92f118906ce43981b28fdf21cc3f7486590e62192408c87310211fc646e87f08fcf23743f3484391ba232a420c8dd1181145e4838516857b241c15e4769922a1da240ec9130ed1206e48787688ff324443b445179146145a3fbc8a10a2d13b644e84ec8feb227c276440b90ea102a177c84305dd0af642082bc836720740d947f1903606ca058c7f501611fbe3fc80b08fcf1fdc058407b8fe201ea3f1c7ef00f5017e3f3805e8fc31f8402f47c58fc6017a005c7c500151f0e3e1800a8f7f1efc00547bd8f7a002a691c66119312cc61a18b3091cb197c4724b1b806e2c6a575c03915d51ed601387b497d30d1c5f44d1b8e422d6a303c0430c0d33661ae8cd89657010c5954103806e040a0e8c09503a1035601280d481af009406b4203804e080a102c0270409041e01b8106820300dc08042278072089a112c0390449116e01d845a88bb00ec22e442d805210b243bc02910ed10ae014842a8a6b026429a40478046011a024c0230091034e01280d299bf0a4c66f4c47813e346a60cc59d188d2e860188ba0971b1aec60c4b2f80622e322a1c0a10a8511de021847688e3010c2384475808611d2239c04308e5111601884448a8302842a0453f814214fa074c02d01d103b601680ec81d700b407540ef805a03ba0ecc09d03b1077604e81dc83bf02740ef404d807a0132140c281165d2c860218b20822f00fc08b4119807e046208dc03f0235047601f811c888300c422042db813e0b6a0edc09d03b508f6020823c888f00c422344438062110a224c0310891086e017821a98a713c462943b580620ed2690c6c10ee52f86196821d17c21aba68fc209042609ea3dac65f0cd219ac00582050f6a246c4124d1d8ece0b9c101867a9a370a4416d4d198e121a2a68bc19b0c22345603683b89a2711bc3584d11899a1b82687c47b0eb93436356821d1a170c9c615878e9a13133439f86e09a0f133429548f9920e23e2682c4670b261292681c3d50f1d3406025814499ff0bf4424c919109133f630b8a7c91eb248c47a4cfb88761a4267cc7090dc213c43444cf783820dea67ac26f06f11fa63f4807a99e70a5c13d4cf1873e1df215dc2bb05720c9a677c0cb073e0bfa676c18505fd33ae0fb83788fcb017c46c87e499d3185c2bb4ce78dda1dea672c2dd01f20d0c1958c230afd1ee63dc800a90fb236443e487b922e21ea671c2ad05560c9a670c27506f121e648e8878917b246445e857a99bf07dc10d4cdd83f20de266dc44b0d513136626875e99b3012c2d8814299af03e45054cd5969a3072669c31d0ef5248649189210ef53346110866b0d35333e399878c999b09dc1bc4ccb883219f2664c4310d11331e33d875f0d3607f416a821d04a130fe37c877a91d330fc4744cc58ebe1dec5c28900998710ec3444cc186fe0de40c68b028e2f1c1c37147158e2a01b438b48819236220265fc233066923b648c88ed0d3532f617283cf06d11c6611c833c87d701ac034871887d30fac04483e899770f5c65cc6210f2132de6278af099131d9c644878e99171a7c64588ec8c0f0f6c59046058c0e18140374cb58c02180c0374cb38496092425743b180d601b41d84cb1838e0fb2657c311061a065c0754cad8712297a596cb2d00621a32655c2e519530ef4193490d921a1da2651c20b0d152e8e0208ba299430b7c16e8a389933109c64bc7690cf22c4c4884c87937a023a63dc5d7082e134a610c65f0cc22b025f9cbf3184230723f4c91b0fd1314e20784d291cb1a64472867895cb1da4610857693eb01ec08087ef11fa201a496c2df05f9238e2ae8b6d0cf90c8e63d832291730b7458848b18de61de2191c063190e0c8a32bc67915ca238a191c9fd00c201944ee8611190a22c44f885730142026c4c480810bb2195c3d38a010646276445c89ed0cbe1be462987790896249425389190832238c33c48b98d7e12bc256843108ed0c8e45889f114021ca464280630bb2115462989ed064624bc456891f0aba1de420c86e90d12172c4fa4323917223a4496857d0d3e1e3c078821d06460eec19e89d0960f22b407c892f117215f2458c9e91942018c050809b128e01942ec85f10bda27f44ee88b113b216ac25684af08c210642238ca7160d22c664280630f4e28042f889fd0bda27746508573131202042ec847919461c7c64f89ed0cae1dcc5838925123e246449788b1125a32643c789c90792325a583c94713121de45e086e9139a2c1c3454c99928e26242af855d019e) (q (ReplayFast.packedGroup 6 0xf6c08c4e3787ba0de2215c4dd085538d610b870b0e120c34188819700dd38ce4f480150026243a687c66505c2206a57bc1ff15ed23a61ce87050ef50c7e33282e111390a2637c865f0e52343c3c782890d3223ac6138b8512061dec1f8875e85131ca4687878f11d20eec3c6865f0df20a2448189011936309c5c28b330cf20d845bb87790ef608742748187051a38bc40d89f7063e0bd44e789cb1c630d3c19a4e2f807638c2144c7291a1e1e34288828900761e3c47481b10cbe1be46fa875d0fd2229471786791626249c3bc84e50a6938be28884e30a69343e394865f0df224cc49889351936309c5c28905166619e41b08b770ef21dec6fa828d03c613a40c387e510562bb410142898e52197c37c82890f1a24cc49a8c9b120a343c33c428988aa1ca471787290df238cc3af828906c2237c5898b63124e1e3c1f8877a9c6700ec394865f0df2240c48088ff19362e145b18b330cf20d843bc877b0f1e0a34212818711d238c63ef8e249c5f37d44ef890319362f24716c54513b50a2601d87290cbe1be43ae875f0a6611ec33c88df16262d8c493878f0ef21dec4748e25030e0a243ef48e98e521be415b82ad16ee23a43af4e2b871a17746bc4e298c861d1c3d04e27837a045a712c51103622b9a711c329056e0caa710c44d0af9387e119835304ad387606082e305fd1c0e1cb83471092326c18282fd019603043b382e10cf619f43818705083a2be270dc6c3009612aa57fc66715fd386600a8017007d385e30d8ade81270264049848713ad385630b8a909c270794141826898df1cbc2288c6e9c2307a410247c18f82247a707c17b0bd1316e0fe8c5a9c1b03243de4e0b8cd2206a704c6f90eb922f645e89329bc703246f14e0790ca24aa702c153029e0352701c5611c032dcc40e4bbf85ae0fda3f9c347177d188e3f986229bff104c6fec52108e137ee5d68bc29bf31e346098729158137de5f68ba5182537d604c80970ec537ce1e88df18e621e3a5aec71116b937be01d80370af937b629a805f115537ae2e485c302a6053c2ed8af89b1f0b7c1c58d8e9bd31dd43d74de7871e3796380877a9bc704042bd4de185da0da26efc40f09e2110a6eec26906cd376e35f843d0d1937266e484809bb310642ae4dd78cda1ef26dbcdb703a136560f98d949bab212417f4dd38a6a1d826e8c5b11239373e5c288529b9b1a2c34786bf0881202e4058c589b97202c17f4dc996f222226e3c6b30ee5371635c88ae925f16c44974c45821e16746224dc39592198455d4dc18a661bbc3ae4dbf8a8e15146924dbd8b8a137c2e44dbb820216026dcc8750b9136de3f188229b6b08ec3584db3846a0cd26d8c18b016a03a2676c2df19d936be35a88ae9b5b1c1c3c44ced871633b26d5c4eb0fbd36a6383868e9b4f09743714da5871e1dec14283669b470f4c1e88ae69a930b946a44da1939a004c00b801511b1367e18e8790919f06a405581568bd317a43e288ce9b3b00544864d9b95c61dea6ccc0a50af5365e3998ac29b2b1b2c1344003804a008c001812a9b2702ac2bd4d9181920c0a6c7c0d106053636064855e9b1723bc3fc45138c3e144a6c4c61f17662b7a6c3c729145d36163918a309b07199433187b89b031c8c5574d7f9a8211b45964d7d83f209e26bdc3bd149d35e645a855e9a67242c46f867a82070ca415d8d33020535de21386809aeb1c8c55c4d738cda206a6b8cb9f05fd35be16f838b1adb034417f4d6b802e004c0204d698e161a3a695c5db1a55359e43289389acb1ca45564d638e522bc26b0c1f70d1d357e4f789b316013576336889c9ab70b7c6acc6671139355e0fe868a9aab043c19b4d53883235460fe868c9a9f2d343c64d4d8fa224e26a5c66718ed35261e783289a8f199c3998d45913a24c43c64d438a4e11c26a0c6b30d5134fe06a87bf0ffd34f60a98af89a771ee4401810093cb279400b8013002a228a43fc42d001621fa69cc2df113934de43988f3177a1b4a693cd2702a934d63de88169a6720143f64d31934a34be44e89309a5b00ec286845d0016221a695c4290ab934a63de88969a4f2e4c5734d25956a2a7430b8a8e9a3b0b941934cdf8c86191400b451d8a3a14942564c4784ee33025ffc43f0d1d2c7616582cf03f52b8611b86b0938b149423b49c18cce2ffa4d6c9ad137b0f0c3c849b5936a2b343798abe93731c8436849b5959a26a455f49b198421bcc33c49ad976a28e24d4c6610cf126961e787909343297452382e5079e0d9a4cec0890c9526660e28118932b2c7455749918dda1be455c498d941e03e4520498982260cda219c40f0866255a4c3cc590ef225fe37c8a2c92ef202c3bd49678086010435849578dc2246c38e4947949624340fc8334927b1694497c6b90ee5248e2d2891d8d7e1dca48dc6e1052e1b9a48ccae1087e1344370491785ba347200fc963003d24564af89149227254c489491192fe2442487c96b121d24364bd890c920f260c48348fd92ee23f246ec95b11b923664a788d89197252c46548c792e6231a462c96f118923064ab88c09147259c45148a1928e228244fc945113d00f6015803c806724fc0194869804221a215fc02f19bd023e15f8c46809b00ac02640478126011a024c0930091011e01a8046809300d40244017802e023a00ac015011d004e009808e803f) (ReplayFast.packedGroup 6 0x177461989ed0bba3cb44e686c10ee60d3c4e88bb51dff24cc4988ca5170a3bfc2ae4b4588322d12796c5dd019e3cae5e08f29975600b2619cc7913fa3c244f88c331e4f327c4ec4f258aa203ac1894f23842e0c32790c5090a2a1d7278fc3c916213c7613c86e695b71adc56d4f1b8d62090c3544f1986960c3278bc311016632ba78ac33d04860cda789cb8517113c460b4837c9e1f1bcc33d46578df2195a786c6ed19393c2e2ee87789e131ea43d389fd05122802783c8e111753c16697802a8f7f1cc41e5879485df1efc1774f0388e21aa2780c145028602cc08e4eff88322d143bc4efd81420274309865d13d13bee33e876706013be62568e4b095d3bde41b82249deb0e9c1bc4ef38dd61b42778c2770dc937c6188830d032e37c2777c30d1ddb0e8c1d2806e9dd70c44186868b0d1a065c27e8df1854601ba156c2ad1be13ba635d8b6887231de43be86ff07221f72773c4ff033601ba693c5c90b8606ac0bd8d269dcb08c43554ee393a20054009801712250abe3c78b411d5e0abc5734ee18052009c3404e3b8ce638ea4ccc0bb1331232e4e48015002e004c4654edf85ba0d041934edd866a0ce40e1811881db02dc0764e5385b22c02006c00d1ca538660068e1896bb00345ae4e5d801a397271ac00d1c6935ae0068d6a988f00346234085801a0212041c00d010500fe006803e810f00340434041801a0102021c00d0085259e00689668c0b00343024cb5801a32d2660c00d198132be0068cae8bef00342fb4b1f801a2c7a037c00d00dd2c0e0068b0295e700345794b05801a2c1276dc4fd08853b663908d4a9daf185c3c64ed589e2134214dc29b05b53b4e0c6816a9da30a4c13c4ecb801a3b2a767c18f02d93b3639e86b09d8f3b1c4864ecb8e3e1ca44b388c69d930d641874ec78f52243a762c1eb044d3b0e31083cd0f291e061cb878095ef10a42108af69d8315f4288857a9d7f07fc1708300825303e40944ebd822a0cda405c80b16753aee38283990ef53ae60de81189d6f185c6094983924a2bb24b9c39304020c124b7c0f1067925ae07b896a836705441e081b292d718642bd40cb822a0cf2033c39f01960c12010c7330f1d004616a83f6801f185c2bd400d8022003c006890d0022003c006896b1d2e25ac3d3898300ce25bc144802112e53ad607883bb066d00be1e68b008057185c3c84021804200ac0178e1f8d76387a759c233197e3ab41284eb18e8618fc3d04eaf834a069c3c84ead85860b6a4bdc7d1116d019e4bd802106a61b040334eab85c62272754c34b06213a964188224856f0adc7524ea783da078c17e4ea585560fda751c2e911390086008800f001a00844864e8b814a2be25f1c41b15f12f8642a8bad17c1257e1d38312929f17743be402d8bba157a010c021129e00b401783590621254e1ef837892972f9c113494587262f8c17e4021804225aa49fc27506fd04f641482048063144434c4021801a003c008802113061e9c4864021801a003c0088ea312220e5c018894b12be007c2cb895305ba0d044a2893f005a00ac1e48021065203c409e81cb07f221bc435884916c60bfc3c78b411d1602940814021872e251449f802110a621545c2884710de24cc5768bc105fa3a6c1fc87910f1e2d0414784eb03020abc0d38b009d470034008800f0f522432750c833044d3a7e16883ee9d3b09d41ef837e9d2b177430b8d9f1781257e018894b1d2a15cc2d7835d12bd3a6e1cb83f69d2b0044007800d1219389616e8341078e03fc1944d6d872a35b25e9c61f08a215da4b1c341077a2f4a4afc02d005600340a08145036e04724adc6bb0ee5228e3c88b410c4511f63dc8e24806300340078011121a25ac3d489531146258c07c82dd06820044007800d12220e5c01885a10b56257c4ad80cf1c9e0bfc422884d16f2203c23e4031801a003c008891112a6228c4b180f90062176474a8c92916b033c45a8bca80630e5c4a988a312c603e416e8341006200b42b8895f019e0bfc4228af506523a561e487a71305228e2a2895f1d2a0044007800d0a9a228c74cc5dd1d2f1ea44884e95801a003c00887a912220e5c4a98e9385ba0d040678e9185fe21244928bc09d1f1c8c5934e8d8a421ac2745c3d7065206bc3c84e89814e05526f2c39d1bc93a1e3c885c507763a160a3837a90cf1f144334e838c2e215c4208c1c9d0317943bc4e7f86522d565aa82fe9cfb0ac43f44e7b880612ea715c0cf1c5539e61dd86130f4139de397861f0f2905fe1fe817f07ed39d627184e50ab939ce73983f9030205f42af4e73830e060c2af42bb85ae0aec3af4c6f8c3e31ba738c3890ef539be1e483268ab7156c1804e6d8cc619943db406780ce00ac0178e6b84ae096c16082da9cd3198c3328af89ccf1dac32e497792ee0bfa732c9250ef530560678c151839398e35586b10d7211c2730c6c50ee5397e214842115f131ae1008c6a9cbb1c2c384806e9cb70d6c72cc0e5061d395e2be8c4b0d39395622b845915d1394e1d683af00dd394642c87689c9f033c726c8b50ac1392e20684769c930dec14a837e9c8f0ac40f582669c8b0dec1be82c919e5390e10b868a991b0f2416e8c8d15d939061cd81cf07fd38fe1948e23078e1fa26f6c77b0ef20e6c1cc84e51bd938f664d88490cf638ee3b382fc9c730d3c59f83350166)))) (q (q (ReplayFast.packedGroup 6 0x3ea60308d6b0026005c00a80430d5d3e7e1a680e51f3d3c3e3308f0e9f4f06340b64fa5868e38726cec061002e3672643c0610c7e19046434fa380c2085c7754fa187920ca2776c0611dd93e7e72c8311053e066c1db4f9d80c22bcc3714f9b80c20eac1d4837300de17dc26485d69e7f018419c86ad1e7e1aaa6e4c217062133de0e38cf68bff37242be45fb80c217ec2ff806e9f3330a410d4f978e5227364e68b769f2b0f243ca4f9380c2004c00b8ec684f31b9437082cb04f1230603080150026005c4604c4b859209e22bfc4551a36312c2bf4f918a42104c26847ef8d761aaa0a6c7df0f72031c0a687ee96971af45a54f8f82260cf27c6c20b16393e2e3a487a09f131bb45184f878186360a7c2c16106f93e0e0258f009f030e244a7482f905e20927bfc22104053df61cc82d907ed1096299842509013a262e385c3035a3a22197c3cf05ca0cba5c6cb8d0ef13dee05781549ef30a245174f7798e63dd618e8e709ee708b412b4f7196c631ca7b7c23b0d553db605187b69ed739c47b4c31d13793d9e4de8a209ecb109c7b1c45511c93d8651082e5143d2fe61a08bf89ebf2dd43bc4f5d80d218427adc6f914b53d6637c8bc114593d5e5128a2f1792288a7aac061002638627a9c65f0cf13d4653f85dd15393d3e24784910a013d3616a82529e97109c32b4f499b16310a7a3c22f066925660ed81dd032225625aacb5516213d160308015002e004c4884f43895612b427b84469e830b0c12c4f3f83862c82792c04b04b13c7e1678d6b80c235aa66fc0610c8a337c00a80131dc6010401f833c9aff15147924c6b868a3c7a60ac2dd182926c63598d7e91731b244d8474d868622e237bc6f718d51d2e030818b00dd182e3a5808d0e991826304806b0c15378e0678de29cab1be46624af7804e2bda715c03b1ca936be16f8e2a991b0d046464c15868630526bfcdaf1afd357e4b88d5e9de719847794d2d880e34b2604c66718112f3e3308bce8857100c2154d95850a36526bec2c71af93b460fb8ed09c4f02e47134f3d80c200540098017118d3cee64f8a3a96af2d5c79c4eb981723ae279cc0610026005c00a89669e6f08cc5614ba380c22e8a6b5c0151ad53cd61aa8dd09e6707f420c869098fb31f419a4f31879e34724b7c96f0af93cbe00c8211195d3c261cb8c4186823102742c4110a8a1102729c59d1c5f0d6c3b94c7987ba0cd262fc10f069a0ce2074c01901d130d61c689769867033c1a182fe98371b0459c4c1981ca30161ab831097cf0e5c6284b8d986a247a5a1c38d0ef52ce62d48a0186ba1dca4fec3c91dbd219e1d387888743219c1d049f99686129a4f8c2770dc527b6115833493d30ef460249e185ba0caa4eec66503c619ea4eccbe70449275644e88ba93a315c42a48442939b30a43ca48a198921e3a030c06113d119361e687908437197c34d40a186aa046204ec6f30cc22fdc33d838103fa0c32040c6fd0fb901f612d825903ea086a031cdfb1265018660d89f9010201f403089dd013a018c05085a10cba1e2c45085730a8e19324e4c397130b0b7417f48a193c201842a289dc8867185c5e14323830a17a20a2c4370865018e03089dd0bda018a059c39b0137179c3be407f8bca108c2ae406198f2317c03087ac80cb10642b1406198be280403285590142027404d807d01020c8c2d7865d00c20d6c0a280db00fe0eec1e483c313a2275460c83350c9a174c2a9837f03f2228203fc09d00ca16bc04d855918be280419180a10cba184c030835b028603c43c8893312622eb403f857b13c101fe43a8b8500fd01861ae809d013601840a28143016603ba3e9c3550ee501fe04e8323014201942d7865d0c26317c63c89fd00fe01f40408c190c520fbc4f285dd129e2e242e283811d0a2752196c2d71ca5027e38082d90ebd02461f781f906fd019661989c918f227f42ac807f00fa018404080650bce17742f289e513f21e9c500809f13a20fbc4a189cd01220e041c489d506f60de40b480eb062607dc2a988a0812302445c2877b0dd21be44f68e430fa61afc4ec409187920d1407c885310da22ec498832d07ee30742be8ec10f1e0adc16c87290121250e1a280cf072e0b745aa8f1e813f27e404f8b8d13e1027e63c89fd139227e43d38a0112861ca414489ed1866272463c89fd013e026c03f807d01020d4c3608d2104b609642d581fd042e08744ec8da108aa033c1cb869f16720c124a1c09f01360cfc1a389cd171a27c414489ed042e1b0412d4091812226144a187dd1c7e0b9c3f288371c5e089c1964d038e62340a77ec0cf0609321607b86210af5144e5bc8b630a25019660d806513b232144fc86bf0d7227b478489f0990b30cc050809b13f20c8c2d58efd095e12b420c844b1619019603e807f010232144f28c33139231e44fe855908f2327c4fc89ed0fa601943bc8925194a15745e5841915aa2732032c0650dd21a24793c55308811f4e191876b0d663bf43e94c85983602742dc8063014230cc2b9808100fa1e2c326865d18f227f464289ed13f216ac7934c8598f230cc04e85b900c602842b9808100fa1e2c326865d0c2e1eb4619857318f227f404085ab0ed6276463889f11dfe1e3438f8d41082a11c2619c9c918f227f4050809d00fe01f404089e1190a27e42ca865d0f4e184c3148a0113ca) (q (ReplayFast.packedGroup 6 0x184c6cb867d11be2d8c3c88ad09b2f365c55f504f803205ac3ce85d6a09b007422284410d0a13c4824d0492097071c0df85d6a09300545d182c903f5411e045808d07d940f60c5816a98032a6c5638c0114f118ee2a3863a970f0b7c5c3503b945e289c5188d1b144518ee00e903b0c76130481e50458282050c0c880eea087199c34d5041950a199c541463b8c76023404583ed207618ec045801d003240e481fc16b00d640f63618440a07718ec046808b003a006422383b500d605ac1f690398c7e175a816cab915222adc537845518112e965648abb15862b3c0108ba51171365e81a902d1b2e2b22816c78f1266326c33e8aba8c77151c31d502986b23f2a352c359061918ee8169029003a0eec81c86bf0d0a1acc22086a509e2184c31d862b1de21ebc3c4837103f608745568ed90e521e544998c2713821a7c539845515293b6654d8a79159a3b645635039a05a007481bc6c5088940d66108ab90cce2ada819c289145940c6305852a8d4b15343429029003a110435284f11de2175c30583770d4607ea816d029206240a481687aca06318ac3d8502f861a0c4c1ab80eaa05b40ac2608fbaa057175c1b98788a053151c814863f0f36153436186a58d0a007422084f109ee175c295837708ea1a940fd50298c7e00743cd90290a8e111c22284f7091a14aa814c5470769409e1d5806e892f125c812c4f70881408e0b0819706f92bae5758326a0430a24462501f89fe1b827c2ceed1f0940760e181bd06fd406e16683eea03306f405c811ca02f1bac3308c96a02b2b142ee8aa0a0271b4c47a88ea9fdf00547f74f498cce3d22808c8bb18393dce1048f72a01f0bb4485500d8e7a1e82805c6b70d51402635b900784162cb27fcc905111e1d745a284809fef084c18a4d3d8d6e1aaa66fc14f1a79162e1f286390f4108ee7fc86430f3a1e6466f823b067a3fdc2c58ae09ff3154480387a11ff21c642a780410679401e1f183e50f363f8479c854f010d40161c68b432007381c1b45001871a339a7ffc22f06753fee1a88ffa9ffb1af4357c7470d5d3fee1f2810b06753fe608a8fd09fef032c19e8f8f1fa23fc401f40cb87ca032a7fac39707f13fce35b86ac9fe311b43584fef8026005c4834fed8a52071c16880149fd71d0439f8f549fd320a43f04fe7822a0f9438c854f0aa2020a7f2c4cf04f13f8e1a58cbe9fc308e400a87471a253f7e0c981d89fbb005c0098015003d3f6e12c825705320b6a7ecc7430f413f5e1a58f469fab064c0cd853f0cb9146e28d84709fa708441884fd18e8e1d247aa4fcd88c616327e4c3dd0f4120be0f182b1050620ba6a5c7331a953a6e2ee85c69bfb0e5c15b82fd128a20be113882f040936ae1e486970cd237f2145c39710de24944998e9b07f22bb45e0828b055e06046d54c6790aa206c3348c669f8b1b9c48d8d7c9eeb154c2aa88c6973f0fdc5cf82fc99eb0ea467a4f138d8a1694745c3530ee5396e76e822b008137f61cb834105ba1e3c49989311272212442a8b850fa20c9c1948bc115da251417f8ea7030a13ac745496187c63e2a49ec1d507ca042c0e446cb84161a32142c3c305090ad639987cb13810a162a28547152e152c2a4801f1f922a641c48fcd050a1e3c38f82b50e461ca44b08a9515260b9416f86cb147e289c11c834f1dba24f472d80e51db60a8c030857092c31ba454687910c3a1e3c38f8b4113be268c4b08df30e461ca45738a9515261b2c548877b1f8a24941b4881b02a6360a365c7090d6635043558f9103f21b9a15ac5450a8e2a34142878f1f922a641c482b50f1e2d0438f89df134625843918fc5152a369c1b342b58e3e151454b854b0a92007c17282df147e289c1a787230e522a5454986e1047224f46fe86b0850b151c2a28fc915320e245468fcd152e152c2a4801f03c2277c4d18961126624c46138b8510c23dd43748f130efa1b2c30e861b0bc2178c2de876705ca0b7c1b58a3f144e0a141a787df15ce0ad415886f90d362a446e38a929e2715142a38fc9153224c47898389152e152c2a4801f03c23dac36582e505be28fc513834f0df22a44108868f0ada0c42365ca8d0bc617844988861170a24cc4ef89a312c20d9c1b4881b1b4a09740a986cb0fc22a543de86e50dc6198c334852315222a4c76a8fcf8d661a227e6c545152e16845474fcb84120c327e4c545152e1ea45474d438d56350c3564fc784221a3a7b8cf71123d3f164308865126224ac6f987911bce1df430e85e10bc62c02139c27300293f0e12e81fa84fb07e413e808d163a3f0635886ab0d6a11c25ffcfc1075a0ebc5ff4fc186263ef42b58b5d0f113efe1be81bf02d93ef607383129f771e247dcc3ab075201ba7dbc4b516012ffe0378b5d17fd3ed61e48a3e9f672ca43718b05054613d438e4fb1883215c27d7c66117ee1bcc6304ee78e461f32030c0611dcd37c60308df09ddf01847774eeb80c23baa006c061001938660308e1896bb01845ae4e5d80c2397271ac0611c69311e0308c46802b018400a401380c2004a00bc061002d181603086048c0f01843034cb580c232d2660c061198117de03085f6965701845954b1f80c22c7a026c06100992c860308b2080df01840374b0380c22c0a579c06115e52c160308b049f5b0df41bc8ecf837e3b3a357c4650d5d3eae553802b15a5) (ReplayFast.packedGroup 6 0x26ec4fb8a6114ea2b0c54b8a4b1466431c22a83bd20d6218c4468c670a62120213ec6410112022c34285470a9a15543d080830e9e1ad4351844103f601b413e416b8a8e05aa84ecb531299126651d8bc3148d05ae18387b30c5a15540b5909d0bad05ae0b5806b0312110424e84990cb908d611a833ca0e303e45084967950629ec5e18a6686cb2c748324307a1ae42e42a38555088e111422483b500d6127418390710f620c1c04490d70a8e0ed44b386e51da2155404181f904ba42e4223844509421e241c0854d0c7619042eb83b10536051c0b28251067e0d5c5308a971432292c17283bd06ca2c4442a8862990f3fa41014beb877a28f24b3d0d7217215542a38449076a111c0358445093a0c1c83887b10112022c31d86410f421af43a743078a8e111c036806b076a155486b90b9060e1b8437290ed04f10c1e86b8547076a42e42aa844700d605ac2eb8613088a128424e848d0f1218ec20c8c870c5a195431583b1060e40d45f5834b21850c1e2a686130aaa259c8448f1f20ca2c7486283071e0243ba643c7b121ae151c1da90b90aaa111c035816b0bae1e24246863b083218fc3cc83b112ce40d45308abb1592321c3758fd7192e43ce1728a4a92cf3ce45708966a1e3088c07e8e2aa1df29845688a97149628641728c6c97d72b445f590ef079e296c6fb8a5ea1df29146fb8a48a1af435c2a38555165e111c2228449076a01ac036849d0dc21b9413c90ed0f6641c63179070a1db05ac13985290bad43ae37082cb0dc943a652d8af1148940860098f451e7a00548108feea1cf08a40fd50e5951228d45ea8a1aa1c7081c0fd50e181121d4a86fc6f91685435e20c90490a8e15545978447088a11241da806b093a1af481a8ab120e2184c31690d6a0e3175c32e81b502d5386670c822f845e0cd419e835120e143763a482310d61436e109830ca1b30a2452250d795a242dc3c68933193619e455d50d58a46314a869c3c9147143461c6836ca19f09b43724165837a059419e81f90105433681e8312a1972a6456290c9978629da863c36d06de0e241de8a4c9ec332847b050c5867a0cd41a68998a1870cdc19a803f046a3d5270cc0131c3235ac19e50c194c60f3c52650bf8786296a85ec3c314b942ee1e18a62a17317d459750b78e521c8c56050b58c5614aa31dc5530c7530ee3bc8ab297db30ec55d8bed159142ce13786e4a1632a6451a8a4d0e9a286a31dc5470c75341e31f87431a0d42be827826f0dc61b942668752a15b2e145e090a08c7718ec59790ab8d862e82854c26f0b961b92853c26b121942965308c591465428e2f9806ea143318c518509f86260c341a680eaa13306640cd8312a12f295407c8a06a0cf2b2c53b8a991a362b12815c7ad0be21ec2703c34d0621352e70383669877239c5b9855d150d18ee2a3863a8f3f36b41d483ab06e201bc27886e48c77419c31d85550f3e1afc218890c8f3f40ac0e38d4b20ce413c3cf863b210e1b8429480171876425a3cfcd4b20561e7c2e886e0a05740ac6a59067213242763619086a1373bb418950998bae0ddc372509780262432815c5471a9640ac31d85530d8640fa84ac555010540fe843903f088140ae31d8d4b0a8e40aa847cdd5126541ee55d8ad1159e0a24561502b876a412c8159069076a005c223903f80da09e2815c2d10dc1352e31d906720f640fc832908f0f120ea41d5806f09e210ec21a902b0c261e746a5508fa0ce1b04847509398520082847c63b207e423c3d64d4b8a9a15540439089120e007c47e88dd1a96231a848c0171c65423e1ef907b211b15548348d9ca1173a9c6fe500194c22b245679001146542263a88f389b0b361451b508789e2103c220503fa0f618ec81f906507d942165308a3305be0da2841cf17067142065688ac914ea2a5c561802108aa41fe6148c088007000c4a4507d8dda2b3281fc5470f3a40fa2bfca8514f628f45338a830afe282a83dc08b18a6412a612c2df184941e63338d2f004140fe31d903f0aa61554832808307cd41de04683e6a07f419c31d83e50aa6155483a903f0bad419e2a39066a0eb314c2078086a0e71034238507181720462836c357061d419e833863b20d941be2aa8f7512224084483506d876a412c8348017002611143628d9ca0d70d0452549b5959a26d454d8ac714f2237c59b8d1aa0d3154c2aa8086a0cf18ec8324beb95a21e444998c9b15762fac564503d816a40f2832c5530aaa0212831cab305122ab2830c9910ef526d64da8ad28893126427b8448a0bf01ac03683b6891b12342068444a0bb0e5c5164bc5978a24c231dc5470c75416e53b8acb158a2a6450d857f149941665618a751592292c54b8a190aff03e42bf5057962641364938e70a09326448268abc974b326c787463b8c7600748248ba50d0a365c82a801502ce071c2eb8c53099209dc22086e30d6a1d4a82ac2cd20a709c40fd4d9787be0f8400a4ba5a09218ec00e8419076a11142468ba50d7a1b146cb504d8dd62b2a6cbc1c7002a0f7c1388ba307763bc46cb81fd03f52e9677883bb2056175c0b3801505a20f7c57086c51749412631d904d0d864122828cd650f1d413e16882c90dc5412631d904d091a007420c8447076a412c0359049002a0b44370904f15c21b14828878904120ec2828c3bb174b2e945684d97a06a))) (q (ReplayFast.packedGroup 6 0x7660da818903b142068408ad0a26745148aa50818f5a1a0c84087072265455610c85f71b59451614f8707042200342648278a103420453083c32289454e2fb8788a28b1b0c8a25135811618bc63d50818f5a44d45ae83ab02c21c1c361854d06f60eec840515191f224d28a7c5e70bca1f7271ac2171c6a1a3a8a6c109007d452e56284478e52111a8a4c0e10629451e33486988a233c842888903184e302258ac847170a2d0c59d86e916293206431893306ce1e3c12e8c80825b06bc09641a7871a0b7c1b3412d834e04b2341c68301dd45162a69080a287175c36f837ca2831e443c68729202544fe85b878ea27b24cc4988c27170a419c89dcaed2075341e6838ad0a13f01a472483a302d2427a89cc45514d944de53b84551531173e14f90af0b9e36b289ac0ef22671a3c898c20b225f154c880512d87b60f6400a512b90ce08642fb51299de209dc0fd84cd0dc60b3c3a9493b92761e3a893c899107d44960b090ba9b3b004c6ce51238aa64252670d04f19c1428e2f790a2a2431ccc63a44cb8996005a7aec06d1eb9447e1bd837d059209ea88ec7bd107942ee14f83b89e4f2b0c6048ac8888f42ec3c740ef81de13ec2a38f270aa6111a88dc397146544661e18d7aa22f17dc88ac5cd1c91444e77683069e4f1b0c2a380ef09f63c9a888cbc11461443e30584750a5638ca859c65f1615173e85985cf1c91442e021803f0b19441e6318aae81df154c0775063956a418c55550cd99ce2aba862c5290ea1429e4928ca502d53b4e76990cca06f2ed45224c6196c62ed45244c4d9266199c6138b0a8ee3292454a8c15142d1a161ba86e48c7708ac19a824b03f512765648acf15c62aea246c3c9149111260b3837e85a7304c3918c4c848f149429486b082cb09ac0fd40ef8a8e03bc81b86c101dd04e63768c6119cd03be0b2910f0f12429c2a38685076a155407786e10dca44143cc877081df429c34281650a8e12341da84490aaa04e431d890d01de1ec4305910d216a442c00a82bf048e090416940ef883204e42aa868502ca443c48687890702151c223806b01de111424e83b50c761e9488390c503b6444c0fd824b18f24442889c243045644466808a3320d62a1c50c8a4b05ba393a887d0a70d0a04e40b28547076a15548878ef11219443e20c8acf157628cc564839715c544062aa890ca14f151c34286bd088941d60428087010642226ebcdd70fd9404e1e48a468d0b1adc342477186ea175a342c6850aaa1b0c3b88ab1121a151c84381651de2443409c844109ee01b4035854d08ea18ec88590b50e3e0ee41bc825d159e29d454b8ac31592199c68d86ed20252cbe1cb8ce68ee3151c361844109ee153423a90870d0a15540b28ab10f4a4434882860b216a442c48645b384ee0dfa09cc547027112861048497845a414a09cc1650c7604e427d8b2f17423bb434286bf06f20dec1898169214e1d2a09cc139093a111435b8139093a11142a684970d8216ca24bc139093a11143428555092e1dc42d78cae892f18ec0b2907502721274222844100d61a1403684970a9a16dc43384750aaa40bc1ab8c0502761284486910d2202182c85a910b802a08a48295101870218b42eb8375159207ec10e910089433bc4875804105b6094209cc139088a1b1425050c582ce190486244a18272111435e84a095c722e45718bf6894312840b288670f65341e1e48a4a8943059431d9075221a04e422284a1088e01b40358867091a11242aa84191a0e43fc77882090c1642d4885510d82ce18bc2eb510ba0a608a48104d078aaa219c31685d70cba059c3d081d91a0e442c104906520d21d3a885d03520920d5c38f836505b6094410e8abb0cf2237c59b821b1585341e68390eb1b3904e63608138a20f0dd413890c52072441a884d06504f504e635b8138a0a7414c00a51078c82005209cc16510ce04e43d651059de2021c881c6e121d61d4a09cc1650d86110403584f700da2ac431d90750aaa1a14817838110ce18b42eb865d02ce0dd40ec87a10dca0d5c602836502720b6c128821d159244065678ce7124a309c57f8ac2a0eb13c41da8eed0d0a0de41bd909b02d21d2c137826b20e943b68768118933b02344ce50ff810a021c0419020a1f30a2452d45ed95c619e20b2c54702ca17b481b50ab8aba29fa2f6c6c102c90c1e189830d06b603aa0b2c30702ca17b42fa90aa9ed33da45c44f7194c218467b88b888bdb059418385ed0a8e1842852c77d07122f04510503f87120e5c510461189f6176434284190c222b3c543855d194a249484c90a48bdb059418385ed215532b63be87790dda32b20b2c3070d6e059481f83070d862b442a690f8a07f0c1c35b830702ca1b0c2a3903ea1fb35ac7aa833aa1f71e3c52183cf14b12426376875e817302e401f4891912224226bdcd7b14c943e653083c3210143b60e290eca0fb2994569907d1ce143b60de85d699db33b42f4503fa10e110481f86e10dca43ac035801921da022c3a950f7904a43d641c90b8a1af2ab45858a6ca1ab2a4c60e8a14a18f0cf46b58235008143163d090d50bad05960b2827d8f4a2ac20b5ca7f14562f545084165860e18ec0b5864104fa40342a3854d0aaa1b0c0b250b986da0da4159826882cb0c1c342863b08321104843806b20be1b942eb902f04ba051c0b28f6112f2) (q (ReplayFast.packedGroup 6 0xbac8b3414994c221c42dc8403029112762fb85cb0e1e433a201c6c7080621c43a287431b3a2b0c55d865f14c22b3c37c8e71124a46ec1f2919710360b7c519449381a227e2201c87114c216e4249814984fa2aec56486eb15861c8432f89f7137625e45678e71071239544928927093a04e48dc82d91936241447c826510be1d744dc84e30806141473d889b105a017c3e3800b04060f040a482e3200939fe07e80c91cfd124e24986c784fa21c2249cac31576197c3638871159e1be45308acf0f6639c42498925203f162c8dd50038b96407c4ab45e985ca0e2473883bd2005162e3d9858b0bd21e828ddca4b05ca206a8dcc2d70e5a39528dbc52309a546d610b8ea8a35b0eb48d65077811641da8d9c3e30f41465e2a6834b232e396a8d8ca3d143e2f2c50251af877a3b8a8d6c2131e3146ae1a68118a353022c044874ea34f249473851a5a0ca468e10581faa343397436d85f32341124e3a184cd233a428c2494d118e8634428d0c15b0bad467e0eb865c9ad308546b449b98cce26e28cec4cd1235466e72e8da6a33313344ab5197a1fa042c78a429596060a541db5195a326050c78083e31ea9464e0dc81c30285464637c8e70a31f1de43be83891eb5407e264901e892714ec045852b2072304424981890cb9462603584ff182146165448bcb146945ae5368a8f17862ab26d3d04f0dc63b4434748b987122e144308e7106ce1ba46d345e987c636720c3cb8511c22fdc3798f0f11723b84274828d030e46142f448c5802a005c462512f8e3e3f22847caed145542065418a7b2166299a793c3df188e021258fca6d084e2aaa155c8ef120a1cb410d82ab0ebd27e60648af690e30374568463b8a9a2a6a0d1c1a303a115d6499885518d5037606e9081157503763d8854713f2286406e8a33150e1eb42f89081225e15d41f58ac90dd62b0c4fb89bb12f21dd42dc83470a9a2a5c8b58395039e21c41dd8d070aa615544868f150c762c7c876487190e200822bad0810d8e1eb44fc80dd146644bc07787b11432151c54380cf15861ca41a3857514c20b7c1c1908f18e515d62a68a190a8e2a1c06785f115921bac56187290cbe27dc4dd89790eea16e454b916b15fa0e5421091890f123ee429e850109623bcc47b880d184e2fa42ba8f26a3130ad41698d47182a0aac17082e313b1461e32f8b3315ee19e2897c7b11586037451989f90f5a44bc2a68547152e2bcc0b986e9143227dc4dd89790eea16e4543916b819e197c57e84290e5245ac45d88eb120232145bb875f05560b643ee91690fd145ae1a380cf16ca211c5e589730bd544be3d685f11586037484086c701de461c3c48fb9225d30e616381f9047927e65588c3915921bac56190b721021b1c02580dd0f5a17c42d689f918e6008453083bb1a0e15341a8916b06f23ee429e878501de14048c684a6a2d7097404782bf164e094447b821d184e270261cc0dd0f5a42043638ac3146630e48b587b0a25f1ca432f912f146545ae3c285f10e52197c07791871f7244be53090ef85be40ae6978c7298731ec4561872921021b1c02587ad0be216b461c86e915e640ac5308c7313f324cc49a8c9b184e24144fc502b82c2450c315862f1b3a09d41be4c398f5a17c43c449f98eba14b432f8729187227e2763cc73100228e2663caf30f1132061e1838305be3202283c54d1cb503762dc82f1198e286406e850706961eb456486eb15861ca432f8ec7074e29846398933193619ec2a381fd1f2715546574ec79d8e3c62283cac90dd62b0c394865f1496341c1a28021126624c449a89391936309c47a89050fa219e433d8f2719a21b443ae84e317ca141c1018e7b113220aa763c209225d03766638ac30e52197c3d690810d8e1ec42f8918900d63e4c8b08a610dd231cc4998c9b0cf615340fe80dc998f4204363804b06ae2b0c394865f0f5a3b1c56486eb205643bc1d38a6118e624cc49a8c9b184e241466350ef95921bac02583570f121ec41f585ad061a2b0c32f81fd042619ec03788df0a7a13f459b916b094d3b1e3d8918b231103761d78f1921de184c2a9806b22c20ebc1868313048603740c58ec70bae1b7c0fd4f938be201ac8b083af00d205848138f8522860b2413b862b0c5e3e4a8c6c4c1098a11da8c4c5f115e603bc8c48788a31716b41ab80e103ae34028c4c5f1001a1e148c3c53d22ad1f5e3eb878891a70e9c43387d7a0da0384579412d8fba1f7c46987d70c4a01240965185970a1dec059889d07321f840f388290405234617c867c8bd7017c46885ea9cb7154c2aa8e5aa30709dc0fd502f8322064c1875023a05e408c189518185122a228bfc2891531403e80787b6a2fb0b241bd4c119822175a8bdc01901d5024e4ed84270125121e3eb8486a2f3296416f8a2aa2ef0d5c50c517585f215821d1c3a321b545ce518838d14bd3f9600e8fe4a2e30b7c48542a5840e09b41524487808e121a8b7c4c91de13e167c2806ea2db17642ae516b88963c9a017c92505160f2c01751698e72116434c515d9dda45728b3c2ed1c55459604a809707f9458e2838698a04f457467a9026a2c300343c4515d86f60de40b0915ca2bf33d42fb515d84de01ba8adc03b00721a728acc3cb0f1d455e264850081370e7c04d4c39883230e4077402f816600ba8aac50f1cf545164708b850139) (ReplayFast.packedGroup 6 0x319c3ad91a6a41b206c905c667155d48264928aed0dd21a24903d087240b43ac76886e49ff30b7c1c48b2d03fa2cec5cf884b10923fe4492875715d906560ca87ae9c5f16c471752038b622802853c667103538ce1ad8dd0832b296473e885d032a38cc1c48f350aaa154c8538edda00a0d4c76e50a78d1a1a2c20c86e9214e1dea8fcc7f3142138ce1a78dd1195d065673e8a7f1c6624741ac835d032946be65390a4a19b41dc3d04e339cfa29fc42e85b10ede3e8c0cac85d071215542a9811b219a38cc1dd87a11d621d148d7808304161a2c72e86db02b6175c0ca81c89c670e2486680ed0aa615548fc8f6107660d9c1b4825d028e480c3d08eb10e8a38cc7b091f907120da40a3811b10ba072404181df032a175c36d8ca2a4071e6c37386e30b9639740ce81b903b943367b090cd124a212440d866714561fcc50b51f990c6215454791f5948647b65fd8a109f270d746e84e7d8a9a39f45448ac5157a197c5318f9310ba16e48f68ad3088e24c48e58d390b562da451a51ed8f4e3e4a73ec54d1cf946f6172834123d939f67c991f5237a2adc54891f90b5629bc22a87a71cfa2afa8fccab714b60e244f5896d1f2621742dc87a7157e473485f878f1eee184449989310dfe1c042f388610f8a1f9440c883f23f23a2c52251f990aa0b9465e881b06ce233c6ca8223065d46f67c991bd14ba1e9c8dd51bda3ea3e4c8fc91bd152629c437c8389084e327c73885e70bca249448f8c9b16c62d646bb86790ece1e9c5638c6f217a37cc7b583670c420a0c6af52018ee616bc65751bda3f23e4c3d391bca3ff16bc50051f9a3f23e4c2d5885d140147e67c991f523f225c44d989ef1526285437c83890ef6249442a8bfb148e1e9c56390bd23f628bc8fec34f195d47ee1c482df23d52fee172834517f547e67c985ab10ba3a2c32f8f930b5621745b48f6123ef206c4929190a3eb3e4c8c0ca83150246043d38a8aa3a70f0c8f54e0f9b4a383c1b44f939566474c1ac8aab23a621743b98a7f14b22ab437c8e71124a326c5e4885f14da07f42d88f92a3a72aac8e98aaca3e7197c5ba8aeea3e3460454051ef90360a2a8f6c28b10aa2fe28f5c347019e37566ea828aa3d326f469c8930995f15542a98edd200a32ba8f3c0b5031603aa8f2c59d1401478e58b830ea3bf197c2138e0090bb151c0a4c14910ba1e8c0a486c123bd478663983831661477e0a4885d0f52153455581490d8a2ab442e87750b722ad48eec72914fe476e4b489e714da1b1c5474e019c021572880c7a915562ad452c87290cbe31cc8808932a103471c5558aaf156a296463989331936309c8408f87979e29b27b1c7a9156921762a3885c9cd31e9c556485d90ba05243d38f8690bb3d8c541885d145e3d8c0a48e690d822ada734cf63158a29744f789b312e2052437c8b43124a326c65286c514e2109c6bb86790402327c03f85610bce0324734485d82921b047b1885d0a9a2a4a42ecf6315062adc0a48a5d158a217452386c514e2109c37c82e5158e27bc4d98971192e31bc33186651eee17a47b58e710e6206b449287ed194a1ef405385609f0f3d8c556485d85e23d8c5628ac7150629744f789b312e2052418b86c1156e1be42a68a930d8a29c485e8427193e3ddc7b58e710bce179463787310c4224944958d5f0fda2b9c64d8ca50fa23df442e86790ac23e1c1a44d8b9b162c2a8ecc92515dd472637c865f1ce224948e48a2aa3af1e9c55951d58f4e29628e9ca590df239c4492865f23a345e440d49b5936a2afa8e5c97d13f6472c55e51cf8e522b4a8e6c729157d438604590e0a39729dc5698a990e521b1a8e4c2df10353d5e7ab8a2ca30b461450d44ff89fe1c727b1c5471ec5471e85b872115993d8e0a486c11ec5471628c84ef0a7d470e3948f76a37f00fc59f4f638a9a3d8a8cbc42714f13d8e0a49197237e2a2454c87a7157a27ec4be81490b722b4c39486c70d8a29da363c42721663d8c47586fd0df61b1a4daca8b14f2109c4da51bfa32e05248df8a810f4e2a440a48abf0d8a29bc22a8e7d98e231bc310872914b627ac4d7896d217e0e247bb8c730c22322438086ff126624c42f38c2710c21f7434f8e7d06cd46fe8cb81490f4e46fa72ac2d91ca947067aa8b3ea37f052436291bda376415e37c82891516415c53c51bba1f229928cbcab302921b1452c91971555231600988c4a32f29fc37c8a6d20af415c5e45101a0fe206a5fac1fd17e9433e3c587aea0ff0b945214b5f884e0c3c18680bf03fa2d7a802c1f500812ae65378ab908aa2a4255ccab920fe2ae485f80208d8f2d942ae86c70ac13f9654d8733152935a65428733151527e6045806b0bde1304608490d85ca197c3fc8769192e23bc21484210d321a6c668845904462c6c0a68ae68d8f06142f54149829224345308ac90d8e1b0c53a854d159e1bb456187210cce2a5c5ad845511d62e1447a86d3159e339c1b18f48921b0524341890d0e0e1a3c6b4820b1fca4402486c1490d06154c2aa890d04161a3c72e81730dd21b0c53a854d152e151c5438a61158621c43c585b908aa2b3c4fb89bb12f241347388905124a32945d6807f178615f40d78f210c4a235446d87df0f8e1cb404f4101814a0e243be8925194a247c16f8bcb01a2242c33587bd0f72205c3f0880302ae1c042f481008807))))) (q (q (q (ReplayFast.packedGroup 6 0x212440c88390f6e2d645bc89252172233c6c98ec1240521962f3855e8d431f743f087b7105203241028302885b04fc5438a61159e0b7c54b889d11761fe4477876910ca242c48f881b07062b0c4dd89f712f20bc42dc877b171202cc37484eb165e2bbc6f290010fbe1f143ee87e11006206441c887b190210b490184590a2a3b0435088cf21a207ac85c442d85be227445d8bc30859480e1c1877b171213ac16f9203035a378e1e08c24885b0b7c44e88bb0ed2219448588ad15ca15ec22b88cf085a30942b083c1077a378a901c62511aa236c3ef87c7077e3692900c6fd04022cca8f5c13f1561471e5678fe5157546861cb91ea8723379c1c8479f8e0e1e7a0cac2dd032932be2a68cae95d70ca407f80fd15d537b604c8dec9b5700e46d542af812e0aba6c4c4591b11245e7708916845f02241175021802e40827d9c2771f65087e335821ea2ab18bc8d05009803a402261ac2df18692fe616e8bf89e4f1d1479351198d26471a868c2df21a124f631c893c9cf70d7c88c44dd89ba45524ccc4dd1cf516262c489989dab103c76a4061854601828fec095012e0ffa8eec7070d15429e4f6822b07c63f6a10fc72d043e1a6a821c72d056e1a6a775c72b15cd38be1e5873b0f291cde39b82232085268605390b8827f04fc3d4854d027e26847758e2f0b7221743ba8fe5155a42068ee8aaa9fcb1c1c34492070d1538be42e8fe51c5e3f9477591fd14b23fe65568a8f0e523fe27f2ceeb027e268442e8fe524063b7652c8d650e0e1a2434581fd0862106484085551db9420653f8c73126632944248a2b17aa28141c18c409fcb3bac5568aab14b21ca432f90ef14553bae7758ab495731c1c899868a93431534853813f0f523bac42e89a106aa1dcc2d88ab923a242045564ab99dd604fc3d490a713420d5442e87730b622ad485b8a2b1572297416f8c73126247d47f24ab9a14e26841aa813f10ba1dcc2d887a91dd62ad43ba85b923ea2ae26b3c3c318e6359c61251f58aaa154c8de9005041600fc19c4ab9a3ba2ae24d0c13f0f5226845564fe5a06a22724d0d0a713420d6c7f28dd11fca21744d091d1842e46f62a98b2c9fcb04fc7759100934304fc3d48a591dd604fc3d48ab5216e3f9488c8c730ce224cc498884910aa21848de8a2f148e0e0c76f8c41105e26828dec13f0f523bac55a90b718e624cc7b0920ca14f153409f87a9214e47f452c813f0f5246f48e8920b155947461e1905123a224ca8deceeb1ec604fa853c13f0f52296409f87a9151e3bac09f87a92232429c828893310aa47b43d48a4299f71e1467d800ca14f2a6c5638a1d159a293c33390a6a1ab435452350a785ca39445fd502b84321a2a7fccc73126621548fa4fe5a16e40d47b0902a9edb08543454eeb8f4604fa66bccd714f504fe2a6813e9cfb13d43444e5b842e3c625f5c2111dd52d5662c8bab1795111e27485ea832b033c1a18b54827f21740ca813f14c62b1454c84470f4e2b4c8e78c731266215472d8beb1499396e5fd8a1b0b5e2da2223c13f158a2a645448a63032a217451a82df0706396c3088a1b0fe621145b187a7088e2b4a72dca63146a0e0c16f8a89158a26fc52687a7077a0d0473f8ad3088e24cc49c884910361f4449689450f692fae1a79200827f217473e8beb027d33b62d58b9a97d7085c1ac8eea9773033c652884917aa354c182402f872e0bfc4bb884510921bfc3808513005d04fe42e8195027e18441a98e5a94bf0b7c5458b45143918462d787d2827f48440ca8e7d1ec2297c09f895513a629744cb8a65144228e41e48bea827f2174308813e973f1a2c0fe8c40827f0e247b08971136627bc5418a2f158e291c8fd90bd068228548de828b0b5e0d74078884918820bfc0fe80bf0d1604fc0eb8e5c8c233d8442e85b9173e2ee44a6898f139628dc3948c731eee184449986e90dfe1c042f3881b0d16154c3ee86690cd6082c7b688d8977316e45cf83891ec221745a2894997720f0c8ff8a051292262c4e38beb86820a2c42a881b1b563b7a5dcd1ff14392e7e1c4895d13b6267c5458a25147a2fac3948bb906820a2c7bb84eb10921c046764a5f9ec248445cf895513a629744cb8a65144228e452f83c906823fe25cfd211032a48245cf8a9b1fca429c54a4b9f90ba47fc5cf5209958e2b0485b90a78dda3dda5cfd0a7173e25c44d989ef241148463d38194a41328bc56391fb1429429e85391d3147a25444e789931472293c50f8a0523f70f0c8fd51d386820d1450150a79ec2429c5298a65144246be51c8943140d429e1c48b9f214e25444e78993149e287c8e98a04a14f0ef48538bfb10a6211c6ac87f31461429e5018a1d1292262c4e38a171ff3429c1454b9f92ba276c4cf8a8b144a28f45f58a0b01f246f20cacab3155a39f442e8b9f032a0d3c7d1419594b2217473e8195173e0c5c53f838912d226ac5479179145629b422a8f49155e2d142a98b2d03fa482469dc45510922eb440d8303178615f4334866b019206bc69d410188aa42948d789250846106c6528bad0abe2f0c2be81af02012d1606783471c9e2d1461a4b9f973e39f442e8ff9241f0d6c7d14ff9973e065442e85b516d12e7e5cf8a5898cf199c5ba4b9f832a39f442e83891ec225a44d589e7151e28ac5218a6d06820ef422a8553165a3fe40fe8531173e) (ReplayFast.packedGroup 6 0x1ea45624bbb956e04fc3168ac70c261be47b549c588061ea409f862d138a2a6c572d17f1521271609f862d0c2627143b3865f206a2af455f83891ed60f0c4de86e9126221841b3825d0ba21b924e2c13f0c5a18ac317861315ca27145dd4beb8ec61bec29a49c5937a24cc5d6834f204227141668c57167d2eee09f862d15a62afc676905695cb2b9455c8b45a1b22932572cad3157e293c1c486f905ca2dd43bd4403827e18b4315862f0c2625344e58a2f144a368451b82a70786100c3b386670cd61ea451a8d8707123da47b58bbb0e0217942f389310fba218441c8ddc880704fc3168a370c5e18ac6d082a7144e28bc3098ae5139625347b38ab91266287c5d68bc314463cd42018a0295cb04fc3168a37145e28b414487a91469100e5d6881b0aee32142014ab985ca34c2476c6c31f4506ee0dd8ab0917b085c5f584bb84b6095c160823c83772ab452c81bb0cce197c06e84bb14561ebc55586c115722aba25dca2b0f4604fc320863f0c262a3c25d88bd069e15542a990c317460f8c8e048bd8cce1d9c5218aaf21222acc1de8745117234fc42991ec8977197c55541bb955a296409f861301ba12ec4ce8cb1037622f45138a9b1c6226f4394821d11da24ca45ec4bb027e2674658861314562e2c0788ab5117a26f20ddc0dd09762b940dd8a27168a44020ddc0dd027e12ec3098ab514863fe417281bb1b252d161ac813f133a1b0410b8beb047a094c14d830c95cb12ec3d74a5f983a308c5fd44bb827e184c25d813f0c8218fc515834f21220f8c4e2cdb320c9261e5b28b8518aa478a460c7fb01a51a561a9879d1e8e43f225dc4bb151e41fc89c8ae489772a3c5158b9b0b62290c5f98a1082933bcc37a84ba81bb04040a488c10c5a2b4406e8a6105be2a1c56186130706261c32f86670cd219ac55d8ac914be1dd438391c70aa627143288653190212b4652884900961a5450c4a5f95a20f0c1c182df137627dc4bc8acf1ed63da44de84eb0bce24cc4988849170a21846d286a0930f47a456848c182022ac20afc3511ffd04060a48613020218b4460876702be297432f86690cd61ea45318a6514a6274c4aa89970e521e34499893110922e144a4c39715da02cc5e08de509d61a8228ec65f152231c4537415f8f52057a284cabf0e0e2b320afc7670c5a18ac31786130b7214740af897113de3cf45638ac5054e42f47b48f6b0f2217942f38931170a21846d281a70fca20fc6ca415f8b72184c316862b0cbe199c0af8509137a252449986c1175a261c8648a98930f26f44988b851ce21ba4344908722062a546388a728a13147454d89c3130227fc5698a791786142445d8b850165252685f8a9114de018c3c8415f8cbe16e4309862d0a3a0bc41d987670c5618bc2d58949137a24cc49886c510922e1443086550c9e194c4c3815f07061fcc50d8f3506ba3e0a0afc38d1ce21ba4344868b0876392c21881fd042a082c256830300de00f405f815f0339261e33586690cbe1d9c1788abd217e27ac4d7896d130e0e3404d8da50bca1a824a4cad3157e0e0c35f8a5f168a3cd44a448d59b5639ba460c149020218b430988c114ba47a456348c182920404316862b0c5e184c46a8a551182299452985b90f520a9c4e98955132e298c6e88a5108aa2f0c5728d8911762eb417082e316ca24cc03f8791199e0f343e38ae711361ee425f841b08153746531839705e216ac87c87290d7e1e34499881b1ec2184448e8a07067e2ee246ac1010f5223526c9c81d113a21044988bc31b2523560a481010c5a184c16f85b90a3a235454d8d2f13792e7e3f98a1c91ab0b7c46a838d103a242c44e8841123e21144988bc31ce21ba46c991e90df21fcc55f8a1d1e6a1afc5cf8a4e9b2726f453c451d85be276c4ae8a8b15120e0c7b483c31ed626f42758931170a21847074101829214745568a8f0202199c32f86130b721ebc3ba8d93037637443608fe5155d37468408abe9b270bc455a8aab0d8231c45368edd155d2d5655a8c7114d904063d18a7f0c8218fc3098a59151e16e45aa90911566199c32f876705e216e44d5896913ce2aac55787451a7e3cd453685090bce040269fca4306ba0ef46e888b914da22ec5e14b5595662a3c4d5896913ce284428485e716a9147628e8aac92532f2c50e487b863a2692312c013002e24a228eca5910f618920ddc5b100961b1428e864b038a06ec66c46258c4a2ad2612c013002e005446e487b829221ec3d18ab296f70d1c5024929802a245246dc34118820bfc0ff8d3e91ab47a4569487b94b2184c53f887b11aa2a3c16f889d11762f0c7c98a6c91ab0b7c4858aab123e2bba43dc38905be242c42291f88d2b033c5ea8f33060510b647c87f8829304fc5618149085a1a5432f866715762b2489891dc8d2b47ac216813f14c22b0c3d28ad10c4b34e43948515926231ca216c13f085a2b3c09f8ac314c22a5c54389bb13ee25e42dc850901a2179c49480b28a1319ac33486670cbe21ec38082d91bce2494493891f175a24145ac86950afa15dc28491c30c49142628a85090ec118960d7862511aa236c5c987c7119e0efc61246958d2a027a43dc38305be364c2f286a110f621141e18b7a9b270e0c16f8bc1124a247c6528bad16b236343de8817107a42e44678157035a15ea43dc38305be1a843e287dd108a)) (q (ReplayFast.packedGroup 6 0x3974882501b91a6154c2208555098a175c266917f2396406c1f7827523493abe75783f8a3970dfc36f8b08a2ff45fc896835316d945fe2d990ed807e431a801c68d05421a22262c1870f5243b40b385b922fe100c8e391c12006264481a89b5216e451c8308779070217642aa910d226a1314035808306f60df40fb83bb060e1e3c4998c9b10360b747ab5147923e2d8c400d0b71001412e0b391472219400e8bf808b01121d4c0c387a910ca400c2a981670aaa412c84a8c811f660df28e3ca4f168a291a8e1c2dd06823a428e0d1cb158935866b0837ea37f28f45dc8a04a2ff154c3608b2d041642528bec18722a716bc89c51478cba13bc89a513986ba3482876c16707b604941bf8e490aaa0dec08590a30aa643b40418c8103f244d4718806b077144c65178a37206628d2895c06b00d21c726b4cd69150544a64ba89b713e62c024b6c96d135e27ac5804343946a293416e8a35149a286c1a18c2e9cc316647305123958a2af432f8b34a23b45f41be510f822a3d522a0c4ad095613dc2a051019266212487eca5914fe284451583830fe543e636291e4a1e3282c1a28a3c917b1b041ac88bca1b335ac7ed50c986a6398285fcab3155e2cbc5154f8795562abc7c38a7ea13f0f248494f4787b23d1a849d093181141be52183c920dd41fe3c485011f7141be5158bdb86822f6a80cc2dd14553db6837901320de333c24645f98bf217dc5ae8f6c830f15340c34f8387b20f6c8104c4998924502799c2c504b1386615183b8998b043c5a84b6d807e010419c4b5f8cbe2d7a4e6c3bb1399234e4698b6c98cb058472e4b6d8e121324834910291a71c248b74187830e2a3a283c2170d49061e632850703760d6453f88d32052061c571c3dd13d9234e283835911a641fc0dd8c65206a38640c386a5061e084c7c1911f00d6059c80c91e703b633645558b5f14d9061e469907f0376141c63287a3209240d41af85b907023bb426c8aab030e25a44d58995155e290c5598f5f0cae3ebc66282e905ce108488e8280830f0bc45568aaf0e422db479989e714862acc3bd8cc5030e179c571892505b223ac210881b0fc233447b4c2e90f7938660dd83dd1fae386413d8293213d38660dd83dd17160dfc80e90691c3131963d78f690a0e31940dd4f698f5e141c4698f68a0df42dc3ca4f6983760e9c1ac86a5061e084c2fb8f83223e219c27a91e709f206ec0b3855320ca174c76e910e91a706ec46989831c963da2469d07f0376141c4698c650f5d100e2018a8298cb0e9c81448d38376141c469855320dd234e85f83a711a6257c186835b18c9234e85f83a706b2084c18785f711a631968f387cf0aa6419463250bf8aaa154c02091bea10301ac034871aa0ff2fcc2834f858422460a7c1ceed00de058488f4e0d88aa322483c4c65a12a0fba487ceed1dde0c3c10c80e100dd1a56108827722521c2c3848f848a131c1c89580ef8d1e03bc3454507951e2ab453f86950376141c2848a2b0e522ad4559839713ce26ac4b4871f1f061cb4395899515da249448f884910aa319452183dd0aaa154c623890e98cb0b741a08e2512160bfc3f686690cd638322e7c0fd0af914263d1871f0ce21c8439491190a12173c37090871611173e38387a30d7e4774344843b0b9e3ee48a9450798ca24cc4928695145606ec2838ab50f462acc7c18aec8a0f1e3c1e4850714853d9e0688d788a0f1b041a98f670a0d415e724827a9ebb0f1416b83fc98cb28ac7ae8695156a279c4b48c271ffe2eb442a905708aa31945e9869f01e22bac10e884f1485415e55a89e712d2215482b8a431b122baa82bca6d1e6a141a7ffc457228d3d7651587a31eba2aca7fcc0fd13c13d760dd86951eba29fa7c1c6e90dda2abc4c18d111ed33ac48484f5d872e309c44686c11eba0d747c98a6d08aa346c34f8aaf043a260c63c8fdb148601147b4841909093da64248d5118813d9e79a91f491ab0b741a088d51b253d7650883970d8f0d1c5dc450786a6141a34aca2b15562a3c5568a7f1eba1a5455a87750b721ca48ed896913ce1b1c3628f67126641441e48a4306a61dcc2d885069ecf1b144d589690cbe2034613881b1a1e2ea45bb82e305ba115c10e87b714861f541a9884f00921dcc07885b11422033c1a3812a96db2dfc5b6836095d70b741e4834115d53d763d186949e7b0b5c3af4f33807600dc01c8e568d2b28ac3d7869515653ac61f088648d2b1a5455549839d6205a474e486582ce16cc89146958d2a2ab437c89830df2326c32f867910be32944d589e71036124c171886515ed3b762d88a018d8a280234ac1bb15061a545404eb18e8a09d479384cf0dcd392e2668743165241a234ac65f15de24946138ddd147a0f741a98c79043a1a6c57f871f150a3f2475886410d29383e7ae84fe9bbb0b7440d4dd1868221545d68e251dbe0ca487885769b3f1e443c683bb0e3e311a6c9c2dd07920d048f74d3f9b3e2bb2698c2dd1ebd32c61e487c09903133c13b8082880747c4545413f827e18b4309840314aa29745108a6519021ca43c68933175a2f0c5288cb1069e308a658c61314aa1ca43c68933175a2f0c52886bf147230749078a06990304fc31689c58f5229748dd8a628807100c5f989c498af1b047214c558d822da2611c5ab12392fce1ac8bbb8d823e8a4e2c9c51776) (q (ReplayFast.packedGroup 6 0x25f456989fb149a28d450d81690e9a0e541c9885316ca461422390e4823b16ac025835d23260fbc04684748203231c0808187003e132c3d491c70806117c15384790b7204b4296865b206a236426283c901f244fc4998931194a21545d6881b170a3a8c5bf874d190a3b042be8def05ce04744e58ae708ae1ee246cca351002212e16e8d2e8cb7040446384cb030e007c3d485b908f2100c8e3865b025b2b1c54d898113fe2afc5698a37143a474c37c839705ba393c45a8519182a10a42f3884b109a2c4c482880f24023c84096465b830e132c3d4845f04ea231c080865507020de232ac52d238e100c0b484c5079206548198a2e8997117c044808d118e007c0c384758b561b14025835d1df2196c780445f803e1b140c3801f11b21ea446381010b5619543058475204218ac29d855508be43fc265837b06f2076413590a30cb9132e8249035238e0e047ef865d0bb2132c5698d31146d132e8e390b702d20f244504169879205a222fc53b08be132c85a44758b56022c31781670aaa046c0e486590cb6175c89a8c5308e919560c387a90202219481084cd0aaa154c87f8ccd0b66195477848d9803e061c2d58a00918f061c00f84a58b564322080c101047b1554044808d0aa60214114820b20a504765178b2f1581040600f81870b56432408e87a90d7e08f4252810120d223641059081118e1a3466e843b02ca01ba46ccca320d1231e8408e18894b1afc2d5862f02ce155408d81c90cb2196c89a910d087611d68c684a4847b2194080862b0479047608e801e847b133423a85f3013a428a08ecf350d7e061c2d5804b06ba08f40448555023a411211ecfdb047a082c66e829b04b50dce776837300c213d42eb477199a61e4234ac275198119560b08e188c4b059c2aa910d226a3204371457f99ae323228ec089011a0b2c78f837f06f2449412a420f95162a6c527857f146d05a654c8a89146a04fe0ca8a1a824b15541388553010904067a28fdd0c4a3fbc77188cb1286368200fc187003e0286080813e803f061c00f864f014102761378e5d0dc9007e0c380a10c5618bc309801f013a147476c88d9204241248e381250a5a3db434a820f12660e045d6911d183a05840b484c5060e0d6c2d787730caa0934780451d8142184c00f809d030e1ea42dc840323821dc428e852d238e45044998bad183a13141ad85af0c5e154c22286530caa1dcc780824d0d4a3bbc1c091570dd2083a3b8cac7153629e455f8bc31e0e2f2228ed1c7228224cc4988c9b170a3d5c16e881b0a3a2bbc55b409d803e028430985b9118e3b6446c8403209214b48e08df90d2a24cc498834f19362eb46138b850ee2027481648d98f52061a3b8cac1178629ca2bfc1951439083e8a0893312622eb45c2877b2195007e0c387a9014218bc309917d009a236400f88bd1db237e44988b8520b615fc10786951f121ddc67387708d2b37e44998931184e2e1489d401f91a6007c34a915d20ca0fba46cc18701420d4c3288d20803f154c2aa85d30ba2007c5948e9f0b65231e0c380a10c5e18ac2aa85530ba645fa2f7d0030d1213d4037452d95ca2a4a28cc2dd1865131650a8289142511d62a98555220a31942eb420f824a415489f9013091a3924631412595322b145698a771596427c526401f91b2244448988dd10d200cc463801f113e241c39484550792364c6d58c8a814313140c387a90b72083c20191c10142471c0929049136a451c83083810aaa0f24706902911f904968e385b9080647042a9855521fe09dc0928e9f07de1b9c7d985d5223904962aa85530b66311c66685d50e3e0e0488286e91b9a32c43bd40a18b72061c3d4820f0806470426285190c1641244da90b70aa6155487f80a1077638343c78931170a3dd483040a18aaa02842ea85cd08e902861bf81f9024a028419a44758aa611d42aa90b70bae058486190b50a5a14e4037826b06f20e048308927120a1d7228cc5b9030e1ea410784032382154c2aa90ff04ee14641dd8f83099a441437386e90e3e37343c785ef12622e143bd8f75870240a26e6cac7153629e47b28abe8bdf1e3c499893119362e145768f568a33155487f85b3199a05842ea91051c3208ac718420f830e406c7ba83bb0a32428c2f785530aaa173447e826b041e0df40308dcca0ab24cc4988c27170a419c5e0903a9eeb061c28c8e67a22a428a724c925228e309c51f8d1b1475146680d84c50aaa39241dd88fd0a320fbc10590548a33061c2aa83bb11fa154c23a860b225a14640b085d5216a14e4220806f0d82400a706d0b7227a1e3a28cc5550f52175c843851909823834034826b041e0df46e691131c313836037871b0d121a3c73381f703260df247ec5531eea23f446e801f120e44647064e498aa611d42aa901b0c1613140c387a921da42a472481610baa44241bc826b04e201bc00a8539216944262a98bf3077242ec70c806d1b9939262eb8e4906fe421c13881f7002a1a3c260871aa1db154c23a8555030e44240b085d521da430c85a853900de1104135820f06f20a8c34750c3a186431c1aa8eb8a1db154c83490eca21315540c385d71c920dfc884827103ee07e400a8125237a0cd428c81190266399a854c8fd11ba231c00f89071226427e22a909ea037061c80d85f321463974854501b8aaa154c80d81610baa) (ReplayFast.packedGroup 6 0x8c400f4a5f94b22a3c5218a5f142108c63a482310fdd3a367468a588af303c42bc4f578abe29fa0efc089011a077c8064ef99df22982357c2330d5d3d1e13d8e36846b0f8c11a4f418712296279acabd174e2b12799d06b14651b2e36186ca92a746a47994125824a254a591c6d116464182518ca3119ce28d2758ceb11b393cce0df87a09e4b2a3c8598aaa9e0f0d3419b4ef994962fec8bb429f96ba01bc3c4829f0d153b961ab8fa29d1b32ac5214ae1a11a2b8411687471d193b661188d3c9cc7398c5214e8f88261aa273ec747219936066c08ab29cc728ac706c2dd072e3832724c2331fb538c675c833c9c1f0e5c8e14dcb872e1e0416e83411b9538366e587809b9f436478f8f329b9b41dc1f38ba31e8136ae5c290109b271be45554d81951e290c52c8a1117f635d61c489219242214a68bc6ed155d34565478a4314b2284485f8dcf17f516962d28b9a99a73d84492884919a628aa1d1c3590745214619488511fe9334e1cb82fc996311545ef4c8b8e823b92640c73f233130ce119835316f73cfc65f4a73944246bc52949298e46327c539463d8a4e104c32d44498e821b9a08dc01f01221124045864107c2059c80687a70f46155431e801d06f60dfc2a68c3303f20e94718811b18ca061a31ec16707c2174a224c091003e2dec31e863f08921ae44948ae1803a0054238874915c111260488b7b0c7e007c224892898cb0d6c4974449802a365c3a48448925324a40488b7b0c7e41948484b7b8122007c62985550d762dea0edd02f03b5314e1ef8f8a96f72dec00a851d003d2dee048801f094225fc0ef8f8b002d25fe3a3846b0d5124a63d3809090cb21545ed45d381121892292c3c91499071e29285290d5102460488041003e154c2a685d318a6219404481c706fe16cc0fc87511cc5219600a827106fe077c16886b908e22b82312d05706fd172e16282c10d55091e16382cb0d550246020801f048e023404590690ba608e40484447953628dc527874d1439010600f86bb088e007c020851d845a11d2223d0690081092664d867f05f2206a096c9291515010600f86bb003e01042a68c53003a04b446e84710b561dcc3d48359045a1fbc3a882c5163a23f4124851c86e735d455f412d803e1aec00f80410f52314c43282770a9a077c1ed816706fa0e04632871f0b9604b41b9916f1dd904b600f81df0372070c1dd801d003216e431285ab0ee60cfc1168cd903f604b40fe84470f1e24cc4988849170a1dec4bf82fd0df22dea312c187003d172e00f886503be06e42a6801d003218948aa85ab1de21a2c34485cb03ea197424486ac98cb09dc43281df02ce0df40dc854d003a2ca435486ab1f66172c23881f50d1a16ac46cc4890cb9219643288d898a7007c35d85cd003d30ce68b8c7b182b01ac68a416982d2290a488ca43124a21540b4cedf145501064888041011a022c0b4801f07de08e435d847495cb148c2908c0e936b09ac1be4911a0d2010602087ae8b9b154c2aa84a083bf196c5d18b210d55010600f86bb02d2007c02081df11fa173435548fd85a21d422e6c01f02d208b4020451b8e461bac330849d8da245443c741df9f36127413b878906fa058457940418aaa146c2a99065007e010404183ef0eda0ce208dc11b03be072228dc5530943010402186ac82d315340b4423da3a612820b4c169003e08f423285550aa62c94043423d82d208f400f851b0bb223f488b9049156a2acc3bc8aab124e23e42e6837f04ba29b464f8e8f150923f6684915f1c1d146e0b4823d003e155447e8553010e11144da871515ca244428d85210a023bb48144ae5847a007c0b488fd0e2a154c2228555010e244428d85210a02175c0b0806f04d60de485d822d02c926d600f81690aaa08f40438445136a146c290907f0d762b925bdca2d05ba2912572c4750f0a33724dac55502d2021c488cb25003d23f62aa873f0aa6311c043416982d21eba46ec6ad0d520b3c3a848d9988e1d0400a48d38e462a12342cd81156912861e48d0a88931aac11b81f908923ea20b4d117003e231c36f86bb0aaa1a142a99075045a1aac3a88089024a0b14250837902d20e0453f8ab5151e28ac5218a1107920652342d0270e1a13243c486850bad231e1a98cbe8dbf007c2aa8553030d196e3568f1f0d51061e35d8471164a061a11ec54d047a1eba312c4710c4a2cb211ec01f0d6608f423a822d20d1149e29185210d5111d635585270d5908f600f86b308ea17e432d84cb02ce08f4844465b8e0e36b4344865588763ee2312d0050d59132e2eb8c7b09e239f223ac01f08bf1acc80485550aa6061e23880410d59007e00f87a7030d083e8e98b7a82d31b141ae8f2481430d4c7a3401f8a9a061c00f80a0823b131450d41018cce1b4a00fc101030e33b400f4101803e061c08088c7023a05a446381010776061c2dc87a9025a111c32a905d072e3de20b4c1870f52007c4638101077616ac2dc811d025a05a4223820f0bb2117c11e83ee88bf18bc0dc904a888f2a2c54d8a4f146e28741cb8194841f44fc856893082d308f446985b9030e04041dd88c70f52007c08e812d0d7e0fbc045862f02ce154c3a981690dd21c2c851910d212a450c36f820b0702308c0fd833f043a083c3bd8925123e21545b1878f1b0e3b7c8df4169a15e428c312412d9532)))) (q (q (ReplayFast.packedGroup 6 0x21740228d9d14c2292c17283bd0a8e2a1c0928a9701ba28cc12988b90aa6214c5fd8ef914324254104830d180a065c14a4253833e0e2438f863f15763954129463fa2aa390a129cac313ee26ec4bc8abb0df224320efc54d024a1cf40228d9d202604942a986bd08e23194766404584621e942328a6114960b941de8acf0a8e049431680890e8a1e8445c8ba30586214c44581df10ba15345618a4b14c22a1c54b80dd17f628cc50c8ef904a6373410b80450096400c5a48a7483bf08c4092862d0aa6077c86e86bd0a9a11c2232c12513063ac21f3c46507cd132e8cc8e4b04621d0c266808b1a22467483a85550d0e428c6fe4465a04e1c6a14bc7452365068680683e31ac1052635b8e42824b15340a48a4b12f227dc2a38a871592049411887a5159e2a5c0d08ac3052e1c843768503137616e42328925124e326c61388f91a3626e40808a7503e218fc53080dd05da28cc265834b11da2aea31fc97913ee151c5438ac9024a08c43d28acf152e068456182970dda1c840a48a4b08ca249c47c810103e2097449289b91936140c2dc835f0c7e2aec834822b234518fe4828f530556027c4cc912704cd119611887a5159e2b243768125165e39c45198a61069618fa0a4c97913ee151c5438ac9024a08c43d28acf152e0684561829705ba28cc1728a6105ce0ba439086ed0a0626ec2dc8465124a249c64d8c2711f2346c4dc810114ea09740a484cb1576085c6408eed087641d2640c5471e22408a265cf531ffe34a44cc41499a3629d439089bb12f21b0c7ff8abb1a520522232c97913ee151c5438ac9024a08c43d28acf152e0684561829705ca0b9c17489bb19ce1b7c05983990fba20e43db84570e421bb462188eb184e23d448181010502242214bc7210cce1bb42818d5910363d7c475890111ee24942f385e51a3604046738e711bda0e6483487610fba078441c828083432b2411887a5159e1bb42a38125150e18b43a387a1052e0f745308e71124a326c3a38ffd204e32020bac1a102ea36da14bc125052e14748348124852f292c118862d024a1d1c3d090770a8e2a1c56487a5159e1bb435b86bd1576400c53a8661193e325c2ec82dd099628ca092c54d159208c43d28acf0dda0494316829714c239c4492846515861d3c333901e88cb08c43d28acf15921bb42a3829714c239c4492884907122a1c0928d9d08ca0f941198ffb1fc628645198ca985be1fca232c69304621e945678ac90dda151c738892b0fa2247c492885510922a1c54b8a4b19520b945fd8a33103628641ab86611576345447691d0852f08c43d28acf024a36745648465124e23e431683e102ce1e8438f829715762c9c12e837e9a2b249464d86b70d7a320655d8bcf14e92b8629a875c8dbf1bfc740463f95c641a2265c125011641a43a382310c5a1e8428e822d04121af40fd8ae106ee40e2232cce70702419a14bc2310c5a399c26541258a9a151c14b812508ca18fc06e8a328c7f08c431691b3059e0f8c0448f9a88cb08c4316812523660b2c1f1822f06fd049614b82310f4a2b245258ac3159e199c376812514c20b941b2cb751ce1049614b8ac3159208c43d28acf0cce292c2aa8465024a249440d82dd1466154c042820906c911961ef82310c5a1e82092cce70702049214bc2310f4a02343168c530e923e2c8d982cd0aa63f048248ac9149629845678abb05ca39c43308b748463151c31f82311562007c14b873d0dbe35042328d611901342652990f110162892232c547003e119468a4c818a8e2ac400f82970e7a1b7c08d863f201a154c11883e70d66320236fc54d0a8e2ac408d82310c7e007c14b900d0e7a406c38d83e70aa61b7c35c8c818d56319611690948e3740346b083e5099a34248c48c808dbf151c558863f003e0a5c39e855318ca11c422fc6bb0d510a5e2a685471562007c80d86df0d66117c2e6822d04161b2c34581fb09fa0a5c38d445f8dbe2ac422f8d158a8e007c359897f08ea2cb42aa900488bf151c558801f08be1b7a632c547023639f400f46df8a9a2ac42a3801f0dbe1ae461986df20362ac482485470236007c6328edd1a2931966328d80860f42641834413882611c236fcab11e72022c2a386de9e73151c558811b046240441f3879b003e154c2aa8f39010e08e43f75033993e2942808cab10a8e007c118863f20221e8280dc7a3156139465478a43155e284455582e517f619847284de7908215f2129c35704a508ee18b823a8723379c8a783909da71cb48194e2395ea05a26feced320713586806873d07ca3ce263dc7e10fba1ef480d80fd1c451a0e0ab836c8997132c2eb8c7b0d0613d46b0862499530b7c525906b22e232a41de86610cde37f2844c01316d941d6346821120d1419e0b383e106f541761318224a0b7085c67d8f18a0af0a4c13d5055842e0d5c186504b85b21bc43af4b7f9bea2dfc3af875d1cea0cb2819c223043540be56d8233204e3fec5955027846634f2783c10b1e0d408601d80370afa268a7fec2331ff9406e3f487b701fa3b02809c60f0b9940463a390908fef11443fb500394ea109c55d4b1f963e29fa7d9ca59077a290a7d4ca51179e296a0ddc54703753e6e2aa833523560cf2320d165065a1f7c1c283f68c7f18fc320823121213e0e01b89f49ef31aec6454f759ce2294a118cab10a8e) (q (ReplayFast.packedGroup 6 0xd3c1874199874e03ac0cc80b7061d066621a87a90f4603ac1498d25156a0d3c0cc83bb017a1f3a149c7a30a8e02420ccca9d1422399c52140eb8f461ea421a83a70332219c149811b11960d6418780eb23ce0fac1be837b0dba09dc1dd889f0b16153c71c821d04662ab46928ab51f2e2aaa2c5c11b0bea1dac2a784150d52162a2fac95b0a9e162e5478d251422290c66a8ba28ad729f451e8cd70e5212b214bc933175a45aa149c19910ce151c14b41998f4610d41d3858b1f5a066430282930ad60c4a0ccc1990be9192620886888beb03ac764458b8bea02420ccc1991d9110d61d3835b061e036c1868e59023603842c581f7113e0a4c03787a90f4610d43ca86491a4a244c044827b15e6131c370871f0f1a0e9c1ad830f01c2396408d80db0b160c340fb82930f4610d4489808904f62bcc43385d90f5202fc462491382da44741f7837a913f021c0428083002519261ad830f01b6396408d859d0a9e021c04186492215162e1d3858a8f2b1ea43d18ab4886b1e8c3d48ab5074e0d6c18780e1061a396408d80db12260a4c03781f716da1ea43d1889f1a4a10d4050827b15e61f5c26386e10e3e24541bd83bb0f2924567678f0702d9244e1d38ef506fa0f6c0b648cb874e141a21ac35b074e396408d87a9061a0c3c06d889f0f4634940708933175a232c4878e3304222d745b684350d121acc8b548cb9266326c3d4835b074e396418780e1017e23142ec886715e63b747c348c5926632947ab489f86b62d2462f4869a3260fba3f3cc8f1265162e7df8ef4852f0e9c1ac902921b60c3c2c580df01ce1c34722816d011206fc13d8ef4848b350c20a86ac83b7394c0ed824518bd0a4636f87de80870a7416d403d8c2e349c2bb8407097900ce1488254802f3674009c0150026005c8488e970eea00cc6d087e7002e0054009803d06b2436436086bb21fd00ce0218fdd0fce3fbc8488017002a004c44f803d10d200cc7aa87a91e8a231477182dd13320a5c05f88cb06ba16bc0a048c586a6408a3f3c7a721211e4e16f815301e6030470e87e7109912b600786171a9d128630b8c708087010c2ca90908087005400b801300863d542c684a10c664242250c017002600547f78ecb00863d542c686131ad612b448990c706720eec3c9876d094112b600a8013002e3fbc76580431eaa16343098f95095a128600b8013002a15344f280431eaa16343248545122a12843d48f4521fe177477f44ad895a30947f78013002a005c76580431eaa16343098f95126632942a686491d321b044624e99802e004c00a854d13ca151448a84271d321572256c0150026005c0218f550b1a15343248545007a12b43628f42895b12b4611503985ba0a5a811c017002a42224ccc3c906820b744cc46538c2e30b2256c76d0ca612b280fc06904de3e725cec59317393e3615f808f04a131166ea855c97572eac5e041db86b631146aa81b903b511b656d846d04661adc23a90271f1e128438c8f8d221d40463ee8e3f05ba0b9c6434ffd86a6348239ac4b70e6a1b42003c007014e3a6c2e2850f09793fee71e8e649f9b08fc4d84fc1939e25444c98a05143e28f48fd80cf14e600b408d8a409f3707e41f78cdd06fe0e940b64f39923e2d8c4d64f1182362aa2781ca4314222fec52c4ef99d1e149c7814eb18aa6173411c8d429d03154c2aa84a1045a350a73ec01d1a8539467288a589cf729fc58f855c9ccf30745d689330055040e42a81029cab0df41bc81bf1d3d392e1dd83791af5390e51e8a7b1516335c53e800f169a1e3a6bdcd7b1cf6434a6fec98d151937b601685611bab29dc2138abc9b9b177449d4db78792290268ece7b1a3935c616e8d709b030e5c4bb4865976a0f2443289329ae30e0c6b889629ac33ee41bd4afb95f62b42040c6fb01012bee23c812515162afc6528c9b13fe270c4c08ab50f522b4c03f86f90cf21a04332866304022bec2b04cb1975a32c2694c21d13c1345676e8a1c9a2307f41824c819092329408f8a8b0fe60b7c532809115522ad43d48ad30bba04b2632c44f08a62ba261ecb330ebe27741438c8697472ab461e8ab49693153c802830c95ff3d445594af98c623f324fcc66f113926661cb8dd493071aec619490d92b608cc5c086bb026a3f6a483cbf50ac122e629384d28c9701bc5ae8cc28c8f191c022864a916b2b0c57f8ac890e30114438488b8a5a2a6a42ec6f91b36217a416c6b50d11060e054818315f11c6e2a4854b120d1a1e2d08ab48c7f18b431dc95b003d18b61a9862d012235ec1ac8a37149e2a2c1ae8a1d14ca0e0c0ca863a8c5b0d6451b8a8b06a6293c1ae8a1d019e2aa455a87a915a60e5c2ee91c28b170c3c77780e7054201ba265c6b308ea3f02232c7a714c90f9e1a383970bba22d214bc347079231ac14ac8550515094e5308c35146508c629a8203034320b445541259516465c55f40dda0062a1a022c2310f4e08c43168547024a01143a18e4b0f4a27e42a681a110ba03742658a32834304940228e4b04621d0c3d2862d011a1e8404583e6808b08c43d2846514c22b3c2a381250c5a01142c581a1052e153438f885d1b3a03740cf8a330c7e2a5c561838913ee25e455d865f0df246e4826877b162623bc492885f0d32206c0f39166808b153402241df868a2862022c2310f4a119456781df0c5a) (ReplayFast.packedGroup 6 0x9c473085990c9610ec374878504aa1e8c31684d5091e126c30590b719ee005c29586131bf224c447a8aad02022aba67bc15919ee0dec0e1858c969740241168b4aa13342645928ba2a133119c2a28fb7a0122e8a6dac4b71f6d0b261648db50826112284ac18f06f5348e5578a6d1a4629fa088ca6505be28da01fc111007d424654986171541385670a8a9ea11b1ea452c450f94462f3c51244dd8a1e099c41f889900f6187426e42fb85f61582844c66b113a07b434e41998332282a83bc35722914136026864986b2085c0a4825b053a1922735d04d0ee5192610b8e6a821304243248082a0eb085c0a48b5d0f0a4522834c5d90b8940ae1dd87cea04b03841a6830e8c731c4c81544898912409231bc6370c71419e1ad85af1b8d41362ca87aea08b16ac3d3859514ce2a2c2508a7a8aeb15d43c750238d764792808c01d082e09e231cc639002d17be35985ee9bcf379c40e4f3f86963cfc7f1471b94ca151438d8a9b1836082c50e91dd0d161a3456986e90aca0e348088ffd124a293c42a8bfaa0231dec5694fef84ee1a2469a8ed51de13f760c685b292430cfc55f8c1b06a6287452785450e362a6c13b820b01f2477434581fb15a61ba410e8397124227827dfc5ab0f5d3eb639591630eb93e5e32f8665044d0a4643789251efa02cc1484ec1868a1be44998931193621545d68b8516223b0405986df1d761d9c17382e91cbe404433f4f7181f2328277ec78f114224c42ee8b85187e2a7a21ac08b08693a1e5148a37143e289c51286170bba2e324c6c98d191a29026aac7b9083e1f7a69ac6e30a461b92689c73f1a2532be2a7854d187b1b8c37384f509a12f1e1bc837d07de06fc71380170c861d0c3b7858d0a421b9a5dec84b17692e8e2a8854f010525661cb8efc927f0f6449f4541869e32ba23bc5b100961b148228cd90036256404584770a81225e32f8421085200a46138b770e522ea440d915b0f1a07b4498893510ea23d448285c50b8637d4057850d0f7a20f444b84bd0dd60b4c5938bbd05012dc60f6865f0bb6177c5d087e11cbe20cc33e8c8705ea2dc25d0d2010dfa30f25c8c2e305da28ac0758a5896e307b464382dd05e6410c1124b219556197c40d8c27194a326c4d589690ab22c7c5368f530cfa1bf437d8b211cf52d1610e80f1167d2c860f385df13ce2ad464387e117520b8c22787bc921b256c21386710f4e1ea4569888b12fa27ec4df8a1b158a1ca432f8b211266326c613881b0cf219f479a81e70dfa1bec227890d0bbe02045e38c86921b109c3388e87121a44c2590c78f07760f246aa8b44921b326c652867d0ac607f405f8c048fcf29dc537828914e111f608d860901d628ac486811b0c121e8c2ec8a7f1a6a284406787e708f925ee730804c88fb29fc2ec811b0c121e8c4868d351422033c590847d12f6157a590cab50ae629b45c890c914860f243c7871f0e523714556447d94fe176408d86090f4624345d18d351422033c1a38ab50f0e1e0c0758479009a157c45688b3116e2cdc7aa8b13106a290c0508b2108fa10645848b1e96430d4c08d8767185e153c2a881fd1742020c7d6868f04563e3223ec3531c0211f455586c116423f6c556821d16e111f617082e313ce25a44d58b3505ea260c55687291752410c3c7844f08f934d655a835d21f216745368d2112b62aac58f8aad0e52197c74389330f1e0eec1e48d5514852e8e53f811b0c121e8c48685d91a6a0d7487c859d14da34844ad8aab163e2ab432f8ba312663a1e64d8ca510362cd417c85629a6b29fc50880cf02362a7430487a3156a1e1c2ec855f115a2d8c4398e86921b046c30487a301d617644868a2b14fe34941af8d3514222f2c4568b6313062e8a486c11b0c1203ac4868a2a87df0df41bc81bf07dd2d565a68432921b046c30487a31ee2028476e8b5506ba24325aacd25155a2d545474f958e523b5a7b8ca7f023618243d185d906be34d669289ab12d22a745218a8f156a219416e83410ca63d541e48f05176a03fc07e81ef108a24c46b688750b8a170c0aa84091a690f7e1f083df002d3d561e48b6315ea1e3c76f871f0e5208743f78aac96db37cc5a08c0706d20d9c0d6828316da2b9a7a2c01f155228741cb894f190224927a1cf291e153c7621b868c97c700b42ae807f019a030c5f14f0784ee0df2771cfdb1b9f02246e742078a961524041843d0d9500ce103803321c53b3e5678f7115a13b2e11b8b1d0d5506de0db865c9d331a2c3448219087e01ba32dca1d0e46285a0e3c1c70cb53a5e35b8fa29ccf023439f8f1c9c731de45694da18e7e1d0400b4d9d8d5611d43a840878aaa02162a980838106021c042801690f71de430b887a9aeb13bc3704d1d9aea34726b5ca870bba2a926a7c617154d30ae615802a9a1b0d346aa4cd58e3e3432650c02b169a003a5d9c617176600aa647c0e1076d1abe1f183e50d5e005a63bc6c31dc92c86813846d04662b6c59081c30671312e0228c770dc61b84625806d1f2131de02287090e163e4462586e6984b00dc01c89e113252db641d87b902a642e202ac6c300a9292630b8c7693cb185c8904915949e3b5c51f491386b2248a465cca11d8e2df417e48c586a6292244fc75707fd17d61f280168b1705c40ee819c886b02341f74199884e2822075c0eb0aa21ea40cc8a8e8527))) (q (ReplayFast.packedGroup 6 0x84c3524307876217c42a3801f008a024435d859d060e30cc7b04307876217c40228547012229641d885f1060e01142a380910786143a2e6ca6d179e2d9c87e450fa202172a183c3b10bee143c1d685470aa61554183820d0105143e1d885f11dba17642a3801f008a0244287854d0b9a1acc75845cd94fe2abc5558a6d0cc2109c8bc8e008a1f0ec42f88edd0a8e007c349804501221aec2fc85cd008a2abc7b08d7b180e24cc64d850f0c7a3ea4529463d9af6290c603893310aa3b7c498886110920e0c62083670c7a20ba1d8c54d076118f66bd86611a5e172a2e6cacd14ca293c17285cc87630ec42a3801f1dba182635d8e808b9b2afc0929016876315541d845cb980e2aba2a0c35312b50ec61d88547003e1acc02285cd0d660074803820b0a3a08b459286cb0fde123c3a885cb04a90ec62a3801f076201143d4854107d61e240c685d70a9a154c4ce8083218a307a2a0c7a90762151c00f86bb008a02442a685410b9a147411687510fdd17be03583eb22c115060228089133a30421d8c547003e011431e860900d613c42f783b089eb0d6456b43b1808a151c00f863d0c1213d43d4878901220ec42a685411ca118f62a386bb003d13d62a3801f008a13d435d86098c123a3c45c46098a461d448db80890c7916760228ab48b0f03b45d183551989040e081869301da161c2a2854f1746091c1ae8cc514861ea43d391c68b0f040c2a2854d0a9e2e8c2c382470f521e8c53f8a9d156a2c843948c7e8b0f040c2a28ba30a9a153c2c38a7f14da28ac57f8ab31782249464d8bc9048e2aaa2c3cba30a9e151434981e1048e1e9c89884030b0e2b4c53c8afb23b22afa2c3c2dd0e520d041e4878f1a1624cc49889350072212440d8b85120a427432f86691bea252455e410381da167408f85450a9a153c5d18573048e408c1ae8ab7145e2ab45508a8314e225c44f789b30f4e33143d4890d158e291c80a839718922bbc1e4899905ba0d04450861b0c3a249406481028a8710d4657430597462c942c1895a848f1b0480340ed806628ac019854d0a8a03b453f8a9d156a284406781dd15660d1c0268ba309362aac58f8561115a22cc45b8f55162620d45218efb06a608ac0fe8f8d03f507767a88f2a838f0dfc7d383788067165401985870c6a091c3d481c70ee615142a78ba3200e0d4c0ee4247806618c431a80170b122e8c35d86c10452213c2a14033848e00cc18286c10a871ea40eec0ed0a8a100c89881dd1e8a2b4a0eed1c7023a44c42a284030a9a0772123c0ed060a00cc2ca85450a9a153c5d187a90ee6401c3168403226204748e381dd83ba0f2412382bf974644fc3c782770e3e32bc21a8cc083bb100c08e9131019e471c6bd824722960e5c0ee91c2848f033c4998b31194a0e5c6f68aa680670c142ca80ed0a8a15342a88ba30a861aec3d48773067e402411687ef0c5a1c7c01988fd0ea2091c76581fd0c120de415f403397460c142ca86bb0ee608b43f7871f0a8a03b4316804d0066402419f87a90aa2150c2a68f7905b609540fe81f70c122f1c15fce4b057e286c51a8a6323c22932304cc151faa42ea15fcf610e9e0afc3b785dd0c111dbe4b289a713c64684514474f944a0e5c4654609a14a3424492891f057e326c6528b63179643a451186f91aed150e045897a860b260c2ca80ed009a15142a68ba30f520d4c1158ffd1f1a07ec201913103fa0474067830514ee37545b79122860b44c4201811d019e3d143f38397068e0c144268b730ac200b42138a9e823b047450e42bf941e280c50385dd101507762ee8965134e278c5148aa923f6295a0b8c65f1931045e8e9820f143d03b65d185510a9a151407682bf022e1e8c3d3876f0f4e2ab43d1860915fe1e6c1dd8ca50a861d3c1ee83e5076605c40ee819d145629fc2af855d019e10640cc919b14251d3e6528aff2362474c51588551092329457f82dd17b630943a7839718820bfc5e080a5103624ac3da87d117c91d3e50d8bcb1511150e65287a7155a1e8c57f8aaf0cce28ac2a18ddd2361150e3d387a3009a0d4c853876b194a2bfc7fe8e7a822f0afc2a2854d0a86045c3218fd90f461e9c57f876f194a1d3c8d8476f95fe24945158bc115651d3e5568aaf0cce377451541178a860afc2a2854d0aa2153c5d1847319ee1e843d187a715fe1d3c2c680f1022e389c8d485b3156642944928ca510aa46c45158bf914b11d3e026876f0ed636cc3a78ee3200a07e412d804305b61b9403684d09b671dac3b7804d1b9d33de2a186330a8a15343d18aff156628ac53f8a111486334e1cb8e92995b2e8c1398cae8a8733dc1a98334888b1d0c3a28016857f36cc3d385450a9a1e8c3048aff1c52150c026854f17461aec8048b25045a30cc01984450b06161c3f7895b1f164034595833f05b6135c38a82550a0207f415f806f195a05641bf4cad9566334c6564db397461e6c60f497b88de045c2c6450f8a1e28b224dc54f093625ec67bc22b174525ee36087a92132126c10e91e509aa290c51582dd0aa21e8c8028ab523ba42dc11e449b8a8a426436091e50f52126c4bd84d51ec243f45158a43108a3d543ca497ba3ca0d4c730804d04b23f6c1618db31f1e020a26ac6c123ca22f41ac897a8937151484c801f0d821ea42a88083041607ec0b291dd0d1a2cb4345825d011e) (q (ReplayFast.packedGroup 6 0x3eb20c1c02503051d4633389e48e6b0d046b8470b8382254a322d17921f918fe16e8e7e848f007412345d3803a401a2cdc34712b1162e33387348aff011431f416f8a9a3ac20b6c54d1d01058e0b185d281bf1cf4370408381be020a0aec15d0105058e0b180828227044c04140d981b2020a06dc0db010502f605e8082816f02dc04140b5816a020a05dc0bb0105028e05180828037006c0b64019803205ba2a8c01902d9046600c811889973ca44a741c79746071c5a8446388c6166c2c6427d899634d20e3c585174615140878f2f0afe04542a7855114322a1c51981c704fa29820e3c045062e0f744a381c684fb0d1c0228aa51b5e09f4567457f923a161a2b6c58d0c8a190c656456b868a033c706456995a6473c292878e89971c1c0968ace87cf08445d142af842e0c4a11ec12d0e0e1eca096c0151cba1c1c3748bf3076608f415782bf025a28d45628aa715322b4c8e786171dae24cc5d68bc314ee16ac7fe8525149a21945b780f103ae3362096c6c1025a184474383e703fa1a3420c84cb15522a2c2ee878089971eac3948aed123e2d8c3c783c9122a36da1f3c2b90f561ca45768925123e21245b18f09122a290215ccaa9149e2a2c2ee82dd06821d42096c12d0b563ff474382b909962aa45278a1d05ba0f9a265c7ab0e522bb4492891f194a2d8c3c783c91f8228fa15cca8b0afe28f2096c6c105723ff40968a83208a29f2096c4cb025a28745048a150942283a096c4cb0ad617742b48779146e2494652812c8ad728a41cb8aed068e2ee449245698bba185c7a18eff019e361c3c644cb944e2a345f38a0c8573132c15c8e870f562fe43948a0d147e0f241cb854b96621e3a265ca8b150615ac53d42b9958e2aa454d85dd05710afe3748707002a2fcc1d9823d0f4e0aba15cca37149e29e450e812d08aa2c1a157ca7f15fe1b045598779124a2e146528849055e047c7c9855f0aba009420c868d03fa2a3c54e89ab1456279c5568a6d1e120e5c15c8d3a855f2c642af423d97e61c1c11e8ab3055e3ff42cc8586855f1b048f286e90e0e00545f983b3047a29fc08b8aff164108f636091e507662fcc00a8e5d0e0e1ba433887a70b2a39ac7fe833f0c5a2e8c0f0820b047a132c157827716922f1415f42af89963d846bd903f0ef6061c492891f1256212442a8b630fa2251461283f907ee081441382ae847b28d45628a4d239e286c29282dd047a1e3c10e8b3103f60e0c13b8a62899717dc5b343b3840e1b045f980150e16397438386e90a96152460d808304161a342b2856d0ad23ff4690833f09961e9c5598a2b009a24441d9903f0b161dec044892505b6215412a821d1d19244656b82770e8633040fd83bb043a244457644cb8d82152c2a4808304161a342b28d211ffa306c2a2820717e6005438386e90ce217542658a370e37248438d44cb97f2289c51f83c909952fe65fc8617131a28a25fcd14112662eb424c4189832606247834be7819e3d0a5e3c0bf00592dbe5538a4d2162286c7418a9896cf28a46c38dcd1449132e5768397123e1dc45b1878f0a8a132a292c52515a517de2fb8a1e96930eec7ee8e4a964b06e40ce4b21945628440678e6295af006400e8f270026365c56b4781994e1e0257cc3dd188d2b5e0ac85b28933435424c857b178603e4504499d9b561de24c4c54b0a92020a46cc6171f691eae5628a47150640548488b8c8bab2b4c54c8ac5154e128453b4555a02a2a0a265c729212108de645899c802b1c1c02280150f5d056e23a8ee2810b26244f680828083082c87340158e0e01143d68555010a00540208e5d02b6151c00f86b30baa132c39f8fc508e9005638590a31cba151c2a6801f0d661eac2eb84cd0db63be43068d41046e16ac0fa80150d1a074c46c47ab8c5e18ac2e884cb802611261398448846f007411b84ca8e371c6c51b40418082151c08d4041808239740b087ab0c5e18ac00b85d114e241923d5c0450e0e1eaa538c5b31fda2ca2020c0450e0e151c02087ac93eb0e04688499d802e1cfc5ab497b8b262be2190c5c91b7a12f215cc76708aa22ec4758bc3168e15f4585869d0c3202b419082b913e92526309854f17462524239858d021a005c6568209163925265d1835b129225ec13681f704ee0c44647830c92f708240fd4949811a022c2a88ba30a9e007c80281f91f362d24123905f07023bf46f88d35216d018e30b80630055232e0728e06828b377c0a28edb0dc112ce2598e88852b0a5476f48b98a8e007a450c0f1001d21361d7830e8edf0a2c1cb8cfe8ea32f9c5e0474f8d72119c66a88ae8c7b119c6068ba28c130f2469f45f99b361a022fbc3c9146d02462a380908b9b16a42cec35d12b5024600f809106ba24bc2ce455386ba154a2cec01f0a9a18222a9c5af12b5143e2d58ab481231554048420f808a1eba0c3caed072e083c62840918aa6007c18390490b3a1aec0228091010614741168b250d561d4447e8089030e173423381190e32143c7a08ab28b9b011400f86bb0b3a02446198f6114fe2aac2e68aae830f153400f86bb010608b4355871f0a3a01140488187023216ac38c863f1af61e3c499893110aa2e148588e7114e629522cec307008a1ebc00f8ee90d7616ac2ca8e808a1f2ad48248ab30ef6247c5b1868521f50ec62d5804c860f0ec42fb8307075a) (ReplayFast.packedGroup 6 0x1c8c5ff8c91159518363918aaf0f16196c5ff8acb13e625d44db8bf90b421dcc19f860d191e3614888892b0fa223141e489991926329e0908ff4991f2fe43918aaf18ff16845b4460d97f21c8c55785a10ee60d645fc8723155e16843b9833f0f16196c5ff8acb0e5e1cc46c2860d12561f442a38c0f0bc231442f191291efa0f244624c51879a07347fa4c498eae1bfc380889f1c820734894460d8e462ffc5658397216e2fe438f8aed20c21ba4306823f0d15307e2258ce8981f1c8c551490791c22d94483867c97ff1e2c5ff41b381ee06ca5ffc7a90d092fe635d8995932a42dc5fc4995932a44625fccac7132b1e9c4ca4be7a39e2b125dbc0bf176d2f8e2ca85910a9a3d425dbc38105252e863918ef2971b1af45db49a18eea083a002c0d5000a26825b6c6150c321fb25b3cf9518522dda5a8c6bd12812b7e21b868e95bb046c0ad4a5b8bba327a486c4790205155610a825482e315142ca91390206394c35d81708a872e8c13b8543188d05c60b8811b020616543d4835b023e1e9c2018b51238e04943f383c9121a155455b91cd1dfa25261c09029174515561e4811b05121be42aa893b171a252485b412595a62afc56381251552197c4f7c5dd0cad05c608187a906b61e9c0ad8add08062d448e382e513de2b4c55f8a79158e1be40b849ef82b61e9c56e81030f520d6c5a891c705ca100c00f811f0fce0f0c486838915be3bf43948ab7136625c44f78aa114b6155421386f90cca198c48f8c490bf22d8c5ac8b6c96a333145d1490d8f5216542b98abd121a2a9a56fc3c307123bf43948ab70aaa3d2a56ec1030d76394a539c18b0171298e3968eea94b72a847c08a8294b317745f14a55941e033c53e4a5384ba0df2528cd2d0b0128e635d89408eef1ddc2ae4a21879a3aba503c34d1cb127e62f18cf0932f303c5d1416387b6058a4aac2e713f121c656e8ba2817302e40de8550817302e40de801a8e732a147858aa289cb1f7404082010d0100c656f87390061121e02e84eb09ca2564243464d8d6e21c22b5c1e70405156e30e864c8a0f197c4708b85113a217c17a877a894b0e5c4a744658cea156a124c5350ec9056e52c8249147212940ad41dd819e0772148c5631aa6166a0adca5914e6294c52882491472141c23287a914c6327c52d86b30c2201341a9823302b62502124ca5916a211941248a7314a61ae452886b314b6141c64f4249a11a092453182910ad64754735846514ca0c5c5398a530a0e3bfc763871f1f9a18322b5ca0714e6294c2838a5b1eb615ac5108b6720650a4652c87a714e6294c1248a0714aa425c18b908d14c60d14283895513a6265c5328d7b05223b0477f8a5a84930924510835b17421dca124cbe705ba0bc418b8a7314a6141c232869312aa274c4cb8bf914b63d6c81f834115de372c5ca8925124e032424981ff10aa24141248a591b061e9c15d8831044e2ffa5fcc2dd05e229cc5298507207e0d043be8b95124a07f46528dd90d192e862d78a5894e72e845038a73144211944aa89d3132e42345318a590b421e9c2a08a65147240e45fc4ba18b9a11925c1c1fd1bb52c661e381cd07f929ce539846495b3070c08c450788ca141c5298a590b42150452c850714a611944aa89d3132e28e43d487a714c629946bd8ad914420d04145854510aa2f6c2e6909695b311942838a5314e7296452ec5a11dd1295e3598fe48a0f119452c850714ae16ac7744291947211944aa89d3132e2c1c56b8ec71cee2b9c38f8be10521295e2328a590a0e3ba41ac86bb0b5e1ea40268a631ee617740438a56938b0a445734575924e24d475d8b188a0f119435d8a590a0e15d40818a548aeb15d42d7850716a2156423285dd14ae0114532816f14e515d62838573144211944aa89d3132e1ea453185dd0bce179452b804514ca15d43088a391af63d845ff834105161dbc10e81e3109221545d686ab1a86389438f840118f61e3c6a689448aeb1ea453185591d1629ca283c5ab0f52298c864850687eb187c1fa45078bba295c0228a65144225544e98997147235ec7b08341052a1dbc8d0821d03fa281c1ae8ad888cb15d4529801f14ae141c52c89c508ca1afc2d58b69174111962ba801f14ae294c23285078bba2f9a232ca590aea007c52b8a5308ca141c1c0894f16a1141e5d0850713891196232891f16c62e0c2ba801f14ae271452e8f9514aa30462ca8ffc974315d45298a21211a298c5e08925194a2f2c5d08a06970729645d089c5009a22f45038a5d14421ea43d38b83207e298a5ffca65147225544e989971af60a522bac57517f3151452a4b83947229946bd854b8e52152a2bacbf917060d647b0835d140e297451c8a590f4e29946bd87290ae92e0e4e286c1170629544918a5114ba2fe451c8a590f4e2e845328a070e523b1c658893297f327147fe85a114b1271652c91d513892f9e8468a62978b48140774bb98b521dca5d0ca5d0f4e2d442d7835d1a4246ea5b3c59917352d463d48a629693085465a4b2397fe08444c44b218c6a04345ce4b1995ae2c04583c3cd19712b5e398915893cb20dc11349599b0619ec33c81ff1aa9254e72e8e988daf1b5436b87270e4a375a4a3c9b90b761de2490c47b0ab9244602e8ba0852b0d0414a418785e2061a428c6c916451eae16e8850893315cc24c47818cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c243d38687170a364c5a1428f851e3fa43394b098d0e03545c28b08973f2e7c06a8b85071a2ee4554894f15152ee65cf8b850eea1e9c5dc4b9f8d0e03545c280451613437c55f46879612011406a8c0f108e0e3416f868715162ad42d78b9e98931e9c54e4b09981e03545c2838d16122aa455a894f0b422a2a584cc0f170a0e343ba87a716861df43748aff0aca2c22607c847170a1b043b9833f1686316c59d4c0180ee055a5dccaff18b103565c28bc110c20f0c5c3817b15da13ac0d382df1b4a276c423838d1772009405387e50fc21f74415883f0ffa204c5778c01125a0d1c06a8f8102ae01dc6ca889c980307941024bb98606009c0f287e515de2ee24edc38d012a025c60089db13ee303c4ff8c3b8f4e279a607c3c307f621ac5b1854513be00ac2a389e298032e1462c85dd13ce278c4fb8c01019e271c2d78c0f227227aa607cb85232130062ac801f012a260c39a89ce8ce719cc7084bff9306007a5fcc3511d712fde3328be185d6242a5dcc82b04092ede00e8738974b3ce48c749c5934e36dc5208dfd17c225944f189c4969b0f2401548d98f1a23643c74add943614945268a990f1e03e449984ad10aa2a9c5fd8adc968b222c70a90910c2e2c761448aa6961737dc44b8932863b0c7478548d991b236da257c53d087612ba57dccfd14f52b367df8bae954705741bd49f3a3ba1c1c90286891daa10ec218808d1da21ce24dbca7915362b1c22a8b3716f230045a2857c93632bec4924995871a3a424a5c94f176e00b2494ca37157e1acc38d8dc689972a2c08d80cf09962aa2486ca8b0236296c55448d384ee2622408c1bf0aa11f064c4827716063c1a39cc6e30dca148c26846d7963a1d4a166c3791caa0fbc16686aa8d9f0de41edc3db07b2005a363d11d002d143e1e487c1165d04a67b1850f146e04a44928c27159a2b4c3d786cf15361b5c545873915f6346c56386b3072e18b46e385af0d8e287239cca790dae04a4492850f146e2b4c1cb8c811a291b5e3d7850f146e2b4c5668129124a21242d086d714f20e5c8648a4f05ba31040fe8ddb0e711b5e3678a9b159a04a44928c271a362b1c3d785a10a1e28dc5698bad10aa21242a08a4f05ba1b5c39ccabf0cc2206a36bca37072e293c62082dd158e2a6c4c089c31b8e0cfc89c8a1d088e387407c832b078a38840f1894a8d9f15143d7850f025224944868a790d9e165450046cf95a628dc50e839719011b366ee8a4e8a1f2b340948925184e143c62a8ab50d8216ac2d78595209a29e454d8d1b158d143e1ac8129124a326c5668abf0a1e398453c8bcf0a8a2a2a287cacd02522afc4928c271936143c3668f6315a51b3677487750d9a29e45e7868715151b367df8ee88a1f2a6c5638d1b14f2143c5cd41298d9e1b347b18ad3159a2afc330812915162ad42d080d70b4a0d647748a790a8a45145638a9b11d62c2a367cf6315a61b3c56646cd956a1ea45668ad30d9a1b3e5978a368d9b04a45458ab506e7168462a41f581ee03cc5744129956a04a456686ed0eea15641b940d7820a035c3d38acd0b9e1dd43768739151607d41b9c6cd1c7107d606b87a7020a1ce4545871f17f226540fa8acd0e4e1c942e786cf0dae28dc4928c9b1dd216bc2d58a79209a2f3c1b947f5924a07f45d24739820a035c3d3871f17f226540fa8acd0e4e1c942e786cf0dae31fc51b46d78f4e2a6c4ff898113862cbc16e8341124a21547128ae7103619b433786ab0f7208747fc46cf81ae1e9c0828739149d1b3683e85dd1e211a162d085408b9f041406b87a702531ea456940d781ae07d454740d78b9e035c4ca8bf90d0a04a4357c6af118d04a6022871f1dba28445578a43068a03e40948a2b0b4a3d4463186cd124904a655789ab12d2279c09446cd975a234a323c08d0112191c629465b8d5e3f8a2e7c65b156510965348a9914f6327c54840d783ea2a3c34287a31566265434280450e722fe43d180d713ce25a44d58aaf148604a4515835b17722bfc53f8f0d08322dac58f41298dda1c7c30682dd124a249c40d8855175a23e433786cd0d9e389435486d70896173a06bc685008a1ce438f8bf9132a1e8c55980d712522bfc88340d78ab21a140228a9d0e721a1438f8bf9132a29b4494860d145601344f3896913562abc5218a110e4e1c944d888bb117e230c447881110b2336c094864915562fdc1cd839901ad04a637684b50a6617843fa842508322dac55540d781f20d143f087dd0ffa1fa471f81cd05d2035c09449b1935625a44f38bdf12d6112c3f48d4115562fdc458839b073217843ee4929924a2eb45218a11068a03e4469c57b1cf22f8239cc71f147226520fac99517f21c7c0fa86a90b061dca0fac99517f21c7c32d8739008a1e9c2a28aff17461aac6e281f51362412473d8ca5124a30ea39cc545020a18b232dc7a90f461a12306cb2f155d041685b860d020a173446941058c1a2fe41ae81050c1a15643918bff159642dc54a865b0a8244e482480910e72303c48f861718c1196e306878b0b5e1a12306c72317fe2b2c85b878b17f22abc30688d30cb63ba42d5904d06e6024449485dd181d25d65838b4d1909196e30688d30e461e2c32d8bff15961cbc3988d8512ea1774551811b02b645cc16f80cf068e1fcc61a884710da31224bac78b1b0a1834469878b0cb6) (ReplayFast.packedGroup 6 0xeec1f080170a4e25fc3738371016e41b458f855d1c4622b2039cb1f161901c679d8a4480a71e8c3d38ab30f4e1cf451c8a4300a60d1435d873d0d5608b45d187a7151e014c07c86a9089608743d180450afa22ec461885913c228ac4c4835915fe261c53f40538f4e2842028c0c1226216943f34023809e008c01a8b00809f013c4f189f7012622e2027c9e700e201cc0288075009e014c0498d5f012e277c4fb87a713fe02542d584a113ad02564fb87a713fe05ec4fd807100e6014403a804f00a6024c6af8099139e3ff404a40998132025c4ef89f70f4e27fc07c83c9194102660bd89fb00e201cc0288075009e014c0498d5f13ee271c1ae84f113fe279c2d782891a4227aa04bc9f7034e27dc04b835913960d4c4e782dd06ba271c19f8397064621bc42487f31c59025e4f389f700e201cc0288075009e014c0498d5f0f4e1ea42ca89ff13f6348404ac28912d9024e27f878b02f61ebc4fb809513961aec5b4817b13f6025c03a807300e2014c027809900a216bc2d5904d12da1be404988910ec902564fb86bb012a273c1a985410466279c2d785ab009a305c1628fda812b13fc28489df02f627ec4fb809507920d047fa852110da21ac07c80d516c6271c4e9802b0b9a0ae2284ce2d02f627ec28485dd0a9a278a290c3410f5514264fb86bb13ce16545b489cb0a82273c0bd89fb2046334c4e342c5858a28e227fc9ff09e330ec4fb44eb8c9e15c2265c33517f20cf2223c2030cf90f4e78b820917450f461a588ec87473064104898886470e5c8fe42b98236278a0d5d1dd035618e43838689240a27cc27890870c0a45820d5c509226505ee0bd89f68127275c2d08092834f27ec0bdc7a913cd055e08a8fea825319dc2b041259746105423885211236399a088caa719d22a62060cab5022216ac0608f6315a604941cb8a8b0afe2aa44a789251902280450e40c1956a04447b18ad3024a0e5c17885ab1302270c7898a4f040e0b741a08abf0df2280450e8aed12ee249406088550a8a2a6c22380f910360f141958d8310623e5a092c111156a16ac5cd8a36822304940888bf3146d04460928ab50252055c360862d1ec62b4c0888a1d0b5e18442bf895b057204b46ab4111824a3d8c569839705e2055c54580cf068e132c53281111b5e30d47278aa90dd210647e7801e824b055c3168ab50f522b4c0ab8abf0df205ec0268a1d024a04a44c18a4f1ef21aec53c8fdb068a08744868d1d14c905ee092815714f22ad42d78ee9146e26c4576412582ae007c5458ab50f52049209ec13d0d15055e55a87a915a604a42d0817b16d21dcc51b815715de1c6c55f4157956a16840bd877306a6293c5b48a370f522b4c0948157124a212478481fd0d162ad43d48ad30b4205ec3b9835d143a2da451b833f06a6293c16e8925109233bc1cb8e1d1e12249c4828855193626044e189ff157e151437c820112b22a6c15d883101f21b347cb89e082f72ad43d48ad314f21b0435d8abf0a8a2b1c37c8a9b034e28dc0d5892502f6326c50e885f01ca07f460241ab8df21dec1c090290a92020c764417b956a1b042a28a9b14f21ea45698abf0df21aec56381a7146e197c492891f196226dc527415782f629e40ab8ab50a8a2a6c0d58a37158e197c3748323149e1ea456989b706db237c48f867b0ef607f41c086a48647055c32f84550ce21ba455a85a106460b9453287a907462b4c27f871d09fa15c44c480e5205228741c08cb11cc90c8e485881d11be210433d8bdf03fa306450e41ab82ae2b1c37481a78cbe115455a898113861ea4569850715da0e5c475892523722e5c64d881b1a1e19e416e82e3083a27620bdcab50a8a2a6c37485a10b9a1aec2a0895b1dd2322c3d48a1d009a293c19f8a3700862b4c07c82dd15da061c49281fd10aa34a412a4157956a168455f8129025a2fcc494413d84162622002c36d0ce6276c4308847170a0e3416f8b430efa339c6f286e909d61be40ab855902f616e42f1813d125a0c0c01287df0f8a1f943ff883f000a048c4dd8ad1157601545dc8a75152e31bc6d18ca0827b2e145a186f9071a1df46f28ce710c204f20bdcb850ce62d0c37486f9071a1df40ab855909d637944ed884705be25e45528abb0c9a1a2c0fe83230605055e5c289db0ce625e41b68a87072220e4409809b15a21a1c1c68b4310c2211c16f81a7060603240ab889d07a20da209ec1a702f643442de81e5027a20f20d3c027170a2d0c1c685bf0ef9055e5c2809b1686218416f80c9113a055c0d581a687a30f441e98d950d05069e0d38b8718023652343cb85071a19cc3be85b91ad516fe27589db05be1d122dec38d05be0da486882b31c250db649e8b85071a1dd4339877d168613ac4bc8045154a178c4ed8de50fbe1a1c1e089bb077e2b9c2818d6b0df22aec178835f20021f9441f8b2f0dd2218442382df16762c54709843d1daa24641b68bb914ea037c38f85bf0b7a2a5c2988ac31bf61fda49ec673170a0e343be8045154a178c5a184eb13b625e46f287e5107e1f143ff8b2f129e218442382df068e00141818745851e2272343cb850eea19cc0228b430df22aec178835f20021ba43438861034e2e1c12e81470dc61b943a187451daa005c58a834720d624f450c4bb98a8a35aa584ca810bba2a7a574c9bb12f22ba2343cab10ce7)) (q (ReplayFast.packedGroup 6 0x327c54f49bf992226ee4d98aa6936f1dbc6418a9e8583091c10b8c550582013409d8c0490b31b0402983b3876604f23b7c02f09773124060402f805e2fcc51442c1842e1b041ac825704b60b04324829b180612ea017c02f227216bc54e402f90b229f43b78a6b0d8226cc553878b12ca283c0268a55068e21fc52083531cd62a3401787dd0ece056c0508e491fb62a8410e872908aa395c75a8c8890b321647fe85a1153921663b78c1b009a26cc5538859145215bc45e4859941e29044b282f110b203b4546476f93662a9c4b28edd141e26ec5148347136e29046db82dd10fe1dbc5c18a54936f0d4c4db49bb86b226de6118a9c93671ea454e42bd83da07c415e49a38d0a20cc112475188aa1d4249bc26304c223b23f8c35b1345136e87083ec81ef1ca430b8ed7126624d449b8c271752101c28689050e521d7c155875d05b2136c29a88a5114e2204341862d08b6052c0e683cd01ee1fc24d8c3bb212526be1048ea893570d5c7fb49a787ba38c43f549a381ca3f4c4c4499f8e7e1b9a4cdca11151e290c07c906e933326242a282390489264e07283571b9115564c98988853b0a742aa4993845a39f22b7c2171dd20d645b5856f062117d61f185f4931f3f1c4c445a78b4e15c2288c6670e5214443c689331262309c47a86990a1a26e24c3c0d7130d262e4c88778930f1c8c564498186720cdc10e89cc92ff1cb479e495989e2242a4a1c6a70d0911de0608d25228224cc5d68a8f0af603c48b5835d08ed24f664f8ab685170d0414588550fbd24be35286049253335c6504919879203e44a18ca1145124464ae8a0b10b228923e5c8d516ed0dc656280df17ce44dc3e58f34806b00d41b8404f809e2ba2147c04f051d243e01a804f16d9121e01a804f090d07d601a804f03e9139602784e4914700d402788a2921b00d40278a628aeb00d4027857491db013c01a8db491c7013c01a8958852b00d402782948edf013c01a876e89bb00d402784dc91b7013c48848d5806a013c5b84081809e0202467c04f006a3552461c035009e319245cc035009e29620c1c035009e060a01ec04f006a00f2448c035009e397a43fc035009e266242cc04f006a40e20bac035009e05d2404c04f190d1ffe01a804f18f5190601a86408fef00d45bf4391809e0e423f6c04f1f051fa60278dd08d4300d402786a08fcb00d446d47e3806a21fa3f0c04f15d500be01a804f005d1f7e01a804f11a90cb601a804f06591f7601a804f23f51f1e01a900e8927013c01a84928bd7013c2f547c5809e00d48c34623809e00d431147c3806a013c66f428b809e00d414547bd806a39b20a6c035009e05321d0c04f07411ee601a804f1a4d1ede01a804f1a6d1ed601a804f15ed1c0e01a804f0e051eae02780351c7d1df601a804f1bd51d160278e2a8e6700d46c1471b806a1f0a005c03500151b3601a87b88d4f00d43de46a5806a1eda343c035009e2b9a342c035009e1fb2341c04f006a1fa233ec035009e1f1a33bc035009e1f8a03dc035009e01ea326c04f0fc9017e027805e8c73013c3f0462d809e1f7a302c04f0fb916fe01a87b48b7b013c58d4521985242ca177c03505dd13ce77884f3176d142619c8ad9066913fe55e8a891baa238a278d0f314c108de35e823682f30d9c1b78179119d104e3188635002d00d601a89ba807718cc5ce8961174604547f040398d7a00de2338870806b26ac01b8993006a266c27887a70b56270c01c8b9b131d00e601c89fd10ae21048104037882626cc01a899b135616ac2a04035806a104c4d980370b9a262a01bc4ff138600d427889a3006e185c2a389a6806f00dc4c789ab006a104c52e89b2806f00ec27889a3006a104c4d9803919ca264c34289aa806b13c44d180350076267c01b8521135d00de01b898b22a626aa095c6b31dc900de23c84131366047c02680370a121acc1a3812a8a1316f44d7403788f2047c02684f11346267c20989b30b7a26bc3598037025719244c74037806a00dc067812b0a1220222dec4f11346267c01a803b0a43109c24288890a132de46f744f1935613c44d787a70f5216544e189bf0df2104c4d980370a823ba44c98c8d131d13c620989b30d661424278863d069e161a278c4f10a9a269c284833f0a42263c6128853170a12942a2899e8a13104c4d985091b8d15fe1a88cc4882726ec20989af09fe270c14484f1937e1ea44d544138826268c278898f0a433154284c595135513c620989a3093626fc27f89c30d2615144cf801f134e177424d89bf006e32544d58c111325104e27889a7007200dc01d89bb0826160445f88ef0d3e13fc39489c289ff1e9c4d544f193761a4c45c44139356185c3d380c086e30b9c7b442c9a08e0fb416882c8864708cc79f42c58e66424c203849c85731e9480d41a78112022c36783ee82f70d4419b41258bba2a345208a0f068a25d44e240df9a9e2a6204cc6a92332104c4ab407180e2293204bc09515de2c2204acf590ef1024e46c811b1d8d01ce3538ee280a701cc029835d0d761cf4355822d0d5224bc09240738f461e9c55986bb008a1e9c39e8a391ef21aac1168ba300a617343d18aff06ba24bc0398cf9121e1aa47c880df0dd21de44928849148628ac78481fd00eb10545964073808a2bfc2128a7f0e7a1aac116821d0d52112c0398613201a) (q (ReplayFast.packedGroup 6 0x742019c033081f05bc54491d7003e04940178abd158a197c5698a4d12fa2f9c2b48933126224d449c8c9b194a309c40d8ea3120a1f443e58c44806700cc7748a348067475c5268a1b0a4a2b4c0b78a89019e00cc2dc811b02b60e0c0ca8b3115ae1cd40e688a280670bc48eb852515662b4c0198b6e86e305bc544802f157a2b1432f8e0282df15140b742478cee208a0b7c3430b422a64123816f1436475c7748541146a2934292874d10aa24cc2a38faa80bf14d402f88aa848f475c0178abd158a197c12384791e260144526884b0ad1091e2a391d70a8a17520b7d1d70f5e00bc2e691d71dba2b4c0b8854706e104f621a8c3c805f00bc60d82471532286c2078ab3005e16846e386b323ae2b4c09e83530ade293429290b101f221546508933154e301c00a8aca805f103c359802f083e05bc2b582470aca103a2b5d1531565107e20f82471532103c3598ab323ae2b4c06f8fab126621545d6857708961ab46a0821d0e3e15ac5268add1dbe419c51a456b848e2a648eb8ad301be107c7d58933175a15dc2258adb081d107e20791d70776231c292440fa3ae091c017840f003e1752207c247005e475c2a385d48687475c3d74247805e15141238ba2805f103c2a291d7081e1afc618833f0ce22b4c4be8a891f260d4c1ac8a4d0a4a28d416e854d005e15ac2ef85db083e21ac4228945068618e4414820503c22e8a2b5c6bf081e30c48eb835306b228d45448f931436033c20f88ad108a158c6a98342883f2b4c2928b630ad21e3c562871f115d103e103841f081e3e4c2b2ca1b151229348eb8ad31532149409d8a3516de065408d838302b5103e207841f95660d4c611440f9dba293454c8a1b01f2475c5698be715ba244c2a38a3501be21921dbc5b10fa504e65678ac91586199c39081388623103c34442bf802a2f12124c83b0d0d02d64d081251a4a02d4556824915561b0454782bf14560d6410b832b155e0e6c6528c271a3629b41888923017e3d447ab439b8dda23dc4928946857f2684692812504922aac15f89250c1a129442c8a7e857f0e5c05a8aad1342092455586c11a4a329442482bf14860b74620881b03fa199c1958aae857f0e5c17889a11a4a02d4556824915561b041a98ffd057e035c557860d0cce04e448f890b04ba45e41ee8e3706fe0cdc1b0c18d01710afe15f8689083215947a890aa86570afc3454249816a2ab44d081250cbe092451586f915de0e5c49289272372326c482885f06c23c840ff8a8f184e18646ee881b13460b8c3a2869c849302d455689a11a4a0cac0fe824914862174149c38107120a4c0ad83dd0fd629cc5c54249865607f405a8aad1342049454786190c2a25a437c885f0492237c589839907362cdc4938ed30ef21a0c2f0860486570d6405a8aad134204946928613151e186430a89690656290c5f882498df2197c3bd91b9124a249c34286831936206c4828829006a22947a9885f122e107420f828704910cae37c82f10cbe300c754836d0702065c485877b23722494493868519362414414885f0ad61dd413f809f225e0eda0c5c69b013e3dfa05ac32b027602d4555413b842e192205ac9a1024a02d42dd86bb06562da41ac86131a4a0cec5218053155e035c33886f311621704492815b194a191c0c5830d06220a6c58b825b027601342d28a7e831726846928053155e049405a85bb0fea22c205ac32b0c262684692833b1486014c55780d7024a1dd433682090426085c55590490b8219840ad88510c8e0e0468f8ec9223e0de40c580b507c2006a336c32b06b226846928053155e035c3ba8649155641243308bf110a1192635d8b690c921a342b7849f05810cae30989a11a4a0cec5218053155e035c35d869314561bb41cb860d124a249c424885511f20d0478489c905ba2d4c3bf8ef30da21b54417866d0cde0a0c1958205014a1a94412477f83fa2abc4d081250eea12dc2dd84b90efe19843378aab0d1a1a2c84084fd00de09fc10288250d4a02943d5496181920344497433b8d760d4c4b082330a821abc724804d026a28e43cd833a931b24cc42a899a92cb1c6c4f245c187122aac33085e90b8221423dac4c91f89166e5368f2515590a6605f8fb084af095c14c82588aeb0d4468044bb8e5e1a1a092c9b3154e1dbc54f86f9131a12ec57f87a7136e2a8435d80c114fa179c2f289650b3628a44e38ee9141e2f8c2d58a8d14d601344ba8c6f065a15d458989051aee1d7c0fe871f0e62387c092459b931a12ec57f89b715421aec8ff876f153e2a9c4c684bb15de24944248ca5072e29f42f38a0f1f4a166c3da8bd4936f263425d8aff0f4e0304553876f05122a7a4c6c76f153e03d450785cd15422a743d387a9163a030207ac11f0ede2a7c54e87a70b4203043d48aa70df20a245508ee90a8228a45208db7072e26346468b3101ea2b5c45144bb93761dbc4e58a29137e29f454f89650df212ec55085cd141e26dc49587d1153a1e9c2d080c10a820d1c5208db710fe329c64644bb8ede2a7c14484ba93970d644df8a7d0ede2a7c54e87a70b421ea44e580c0937f2a743d489bf141e1e9c06085af06ba1dbc54f89cb954e0a244ad8aa0938f1e9c06085af0ede2a7c77487a9163a2a824dfc9bf1375270e3d18d24937f26fc51489c314d62e6c2d58a9c938b3e643c749c38ede) (ReplayFast.packedGroup 6 0x30406b85150ab21dd45c28b9f146100562ac80530f4e03042d58037123a432476e8b9b023a049400f811b0a9a056c00a8093126624c442a8b9f144e280c5fd8a1e802b1c7c0828d3d002a08fc077411d80a616ac3d38037173643240608edd0d7e16e42ee8095023a42943bc8c630dd2083c888411d80a61e9c06080370d7e16ac8648b9b0b72177476e8095023a07d41e480530f4e16ac01b8edd018243245cd80950d7e16e42ee811d124a21246528a05019e0a420fac91f16c62494424878f0e5200e45238a15072e146208ec5f7023a247c5b1878f0072361a08ed0a50ef24284374820e812b16e404a8a271406246450f40959e5a283450283c91d2900de04a803700a607d42a681250eea1e9c2d58b9b207e253c49288490072047201bc05303ea1dd43d385ab173600dc89841f58eea156402987a70b562e6c04a815b018207d48988a2d144e1ae437c91910ee63ddc7b58925067e1c7c30b8855024a1aac5ff821d1e62287a0fac0530b562e6c04a903f02b628042ac8b9f126221b402987a7018207d42628a130a821be41e18117140a37cc2f48b4102ea3fd20fac0530f4e030416f87dd068e00a472740958ab2014c2d581f51736046c09285dd012a249448f8ca510922d8c15f8a010526049215fc0530f4e15643ba9131145a150437c8e868527014c3d38775072e0a4c4458a0d0a82146451f42938bba014c3d380c10c2e2f2c5da84c5130628120fac7750ab2014c676811b024a17742d587a7006e44c45e08397124a212408ed0c921f2471c28c811c806f1b1401b4065817e01920eed1e71e0d05de43985c482df15b43cc858c8223007c08d816e814f029c0bb815480a737a40fa8a2b00a604442ac8045024a3e4c0ee8a1083eb37a402285591ea2044402986bf03ea290c7198c55042e04ec2cc8b8f0656345c15f41f580a6044435f8775159a15640298045024a3d44149894f124a32947ab80bf2369014e08886c5155615643ba8053003e2ab48318f5103ea290c32f86f9022211e44b487790cae3d7c4928927084210a417382e9006a326c61389050d4a22a43c088250a6a1d9416c891683eb049432f85591ea21be4088896905ea0d3c5d783b718622e3c50887790cae02d414989250842206c8dc8c9b175a217c5a3857b03ce07d217ac11114560bd42cc90c885eb197c37c8969016a2bbc1cb8f5f0cae141c492891f23720b84171842111d6240464d88730d4e1f143c085c502961a12029caab0df215644d08f510222014c2cc8b8f0b620afc52187750d5e1eba15fca11016a2672029c7750f5e04443578aab0ab226847a886f91486014c55786611dd234c4515420f9fde2e8a0b7c015057e421c7e74111822237a4022816f024904463ba8a2b02222aac577892519360bd43d741118eea0c6c088820f0edd0c6e5158559003e04942528925175a040c05a916a82230af455a816f145612944928c9b05ea212465281110bba1acc817855d148610646a88f0885eb29b42ac8aab1f0e2f240298aac82df1774536816f05e715641604111857a044455a42bd8eea433a0b7cc9f155504fe556812394da128454741119422011454e85591ea229b464f8aab15620b040ee8a2a81bf1ea4008402f8bb6108c29984b509d9004600880df0b32432401740318cbe227448588eb126221140188b7715ae156c75f89a2805f004406f8599173628d48eb802f157a2b4c526852505ba0d04088874f1589044632f8d2f0ad1037e1a1816f01be2a645ff816f0236475c56990c1149a00442d5815b15122e6c76e8a35070604fa06fd1d715a6037c54c811123ae04945698bb51dae29344c18be682232a648eb8ad312662eb408881230e5e1164562801102de475c56989831dba2b72091c02f157a05bc5448a9923ae04944998ca51a562b4c06f8241175a04442258935120a326c008847912fa048c31686fd05b20af456286b905e6117444088a517de374a179cc9b02de2a2401782f31579048e0178abd02de2a2454c91d7024a24cc6528d2b15a6037c1208bad022224d44828c9b002211e444181230dfa0af422e82f38842198c33c42bd95a625f48e788db16cd09064988875126632942ef855f02ee1712091ca9923ae04945698933175a003c07889390fa224d406f816f151200bc55e897d0c0a048c50d8241149a149407e80ff0f7a0cb455c881b177a0e8418d83f682471814652897501e60cb434387bd0e620f2c40d82bd11221584091812107f909068eb8011005e2af41aa85b104821504562424195a6473c4c040338ab61efc3434011806600448eb840f024a29dc0178abd15a6260c562865f17ce2acc5248171153100460b78a8923ae00cc0178dd514ee2af45698a1b009a090451a80cf0ac222b445988b7166e2c4c3e88983158a0dc489181fd05ea0bcc008821d16ed00461a9833504a20eec008441f8456460a120c033130600cc1a78a7702de2a248eb840f024a00bc6ea8abd15a62b1432f8b5f120e22ec2198a9904823aa40cb917b174509068eb840f024a2b4c53b816f15122b14019802f157a0d3c6ea865f120e22ec2198a99126207f427f8aff0b2a2ebc1208be718f9103e0b78bff00672acc20786bb083e00cc2ca856502da2a9a2b2ca1b149a2a6407c91d715a61494650441f806616bc5594033806616742074247848e)))) (q (q (ReplayFast.packedGroup 6 0xc6e31b87b285eb3a8434242f393ba0b9c19341a193ba089a0c5c65f1c12062c27181a10a690b3e7ff85bf0d361a640f187450d9a389475242bf85960b3c49f837906c20cf2149c36106f10a462108675006a242a126c045024b0494552423f8dca1b8c87085231e3d071688d8138836f07140db418791a61b8a033ca43007b037c00a8a3d0a8a08fc06f8015147a16847748a1f0f4e293c1268a0512b60cfc1488a4515de24ac3e88c51123e2d8c51f8ad707ea1a1c06f823f002a28f42d08ee9143e0a445228aef123e2d8c3d38a4f147e0fd406f823f002a28f42d08ee9143e0e5c1268a0505222914577892510923e944a88733112a21e43d38a4f123e2d8c56b8a3f12b60cfc49587d118a20a4c23c8873124e23e45d68c9b0df21a143ec8049057e061c033867f16760b84467842b0a8e01747be8ba1007a290215fc0df047e005451e85a11dd2287c1cb824d140a0a445228aef124a21247d289510e66203464d86f912b60cfc100881b05f204bc0e788e28527037c1cb824d140a2914577892510923e9448f8b6319361be400a8a3d0f4e293c4a88a3b0a8a28fc3818ad703fe144c34386cd0e66107433c429181be005451e8545047e1aec06f8015147a0a2e1038554847f08fc52180df0f4e16843ba91c718aa00cc50f424d8516093450f428b847e039427a8988849b09343b6823f0b52256c07a8a42849b2ce411fca3d002a037c521420f842e2d74006907683eb088c1e28326834b179431641999de22e8a08ec757121a04461fb81a507fd03d601980de819b3ee46d68b4923b9028e25a85db0b8501c62bf8ba280a709dc6668c15176d00ce02987a7018201fc07a8ab70066291c37c85470c121514848403381ea1e9c06080530a8e0494019815b217a19cc498802b00e100ce029807f019a151c09280f512e22adc1cb87a701821dd41af854906a6151437c8aef168a14b4492891f0ee22eb46878b6310e60eec1e58d9f0f1a0cdc051872f01e21ee40198581080e1b3207ac7a7018201fc1cb80530b421dd407a90c91dba471c26283c90a9503d602987a7018201fc3ba87e70a8a14b42a381251f2a2d5409240cd80fe014c3ba899115da247c5b1809181221e9c0608df90a8a2d1203fc3970f4e030402985a118363ff469080f5020a01fc066850f148d03d636083b2819b1e9c060839700a6306c2d08ffd1a4201fc333810505e2045c3768b2f0a1e2494493891f12562544502884911f22d8c3e88fa518a2151c4dc8f6d15ae03d425c84b70b761a1c7af82e10d9901fe462848d142e2cc489f40718a8a2a4a029c015003e2a0c029801514fa1e9c0608071147a41147fe4071802a25741e4828a80a700543ba9180806f156c70b8682802b01c400a854d0249005601b801500a601c40b88595023a1dd43d380c102222494493891f194a24145b1819914de284c6f6807f019a3ba455b91cd1c2e156c56b809f12d9066600a803700a61e9c06085dd1dd21dd458787e6822300dc0388949129d01c608e8037002a01c41a78111152229a40cc86f9084e049478585dd124a326c6528d7717ea158a088c03700e20d3c0fa83bb066e03c408881990249044602987a70182003c08888ba83eb01c402987a701820664092802b022224c20ccc0710ab22ffa077c31d005501c608e80370ab2014c03885af06b618ec02985af006e0d6c3d3877501de256c4454143814a0ca2077c1250bba014c2d7803706b61dcc3d380150182185c5d28143126203bc0158c9f079228ea0a1c5dd170a21d44a785c50702051c186911d06f60934434407180a61e9c08e80150eea15640608143024a177421280710c2e0f243c88ca1126603e46528a13033215720a1c0530f4e04742ac80c10236056c0a18991020a3dda0a1c0530f4e156408d815b003e005408e87750182050c52286f903ea3dda0a1c5590236056c00f811d002a1dd40a181f58e3e026635d87ef0f6a02620a1c2e500a61e9c2ac80c101263ddc49986f910aa284c6358a90823b00541798036822300dc5b28b85129503be70a9036812b07540858142806f00540778095006e014c3d380c10ab21dd45ff8983024a131489885dd019e2eac6f640ef812a00dc00a87750ab2014c3d380c10b5e05c45ff8541024a1f9c29685dd094224f204ac0ef006e00543ba855900a61e9c06080950b5e05c4088811b012e247c1ae8b6312b62d148a04111802a014c01b80ef012a05c42d787750ab21e9c060815b173e0d74498895b135a007c5a2409580a61e9c2ac80c1022e025400f811b02b63d846bd8b9f10a624c408e832702222bc208eca45140a1be40678d80812b005402987a701820494081809481df00dc00a87750ab2014c3d38a2d1446287c89886f901de045c08e815b0236296c092411d80a61e9c0608f771a3a044638f821d0fdd03be01b8a2d00a61e9c2ac86f90182287c2fb80151446253408f8171144e3a1c64f8c6f0236179c2f2815b207e39c47bb8f6b0bd224ac398862102ea1f4419683fa806f005408180ef006e049402987a70182454c04a40ef8d82005408180530c220c5c01b8125002a1e9c06080ef00a600543d380c11446289c2508c33145d03be2ee84a5124a247c6528bad16c6156c5e585dd141a282474a8bd3001e36341e587ec806f156408d8053207e056c00a81110f4e) (q (ReplayFast.packedGroup 6 0x2ae3d1806b0026014c08d81250086019c1af80c100fb0b741a08bb510ca2ef46168933126200040f7884910ea17142e180ab035210243538817014e14940aa406b81d628aa009c0530236270a001c7a3160a010c00186dd1ca9000e0308b0515e62e8c3d180eb00a6046c0218013086a000c55140138f062bcc582806100a601ac13a801302b201f41bd80b7164901f63d180eb0236010c5d1800388020304092806700fa4064001407d80ce117c2258a8f07922eca001cd250182019c23b9141022e24cc4068855175a2ab40018a8f1cde15ec6c485bc80d7014c08d8c3d082e1b9a030c0530236010c00e827700c22c145798ccd1e0e05643d1807d02790186029811b0aae09dc075804300ce2edc77889f11a6a3b5427787a3018228ac08182dd07920d042cc874f0dae32cc7304053808601ac11e871f0a8a151c0928989199a16cc0c68147036a014c3d18af3018236fc77888d9096236e4498405380d626242a3805300d6262466681b50a8a00442d9818d070208f438f80610dd239743d7873d03822e6c13e877a838307044c440619312004403081c18ace13d2030c06b131216cc0a38547024a06d42a280b51de212c42e488c9184e33340c6855101163b540308397047a1c7c2b8830906161dcc8c186a31736166a0dac06b131216cc2a38ccd031a15440da8061038216843d4865d00a63bb427c84ef1de1014e2d98ccd031a014a14bc5290a3e1972144c0c11a4a26343c6427d8ade249211ec06b06c106264ea857a80d726240c483770a8e1524408806b0e7206fc021807d187a10d43d1829683130eec2a3823d131209dc783854500c206245db8ef113e2413c69a84ef0e3e3fb400b8d970372030413e8d250ea61e5c49988550a8a010c2e6899a831326247838b050dd20e042a2823d077638640c48289052f21648954289802202d43b880c0831326247838b05047a38640c48c150a8e018400e80430f4e10d42688a7104fa44ac103853e80c309dc03084f2847b151c07580110776010c4c488d31e0e0e0477683a50f821c7c7f6807d03720f84060878f12622e1411e84f31de20e5c277827d187e2aaa13ec5a10cb908f63dd801080fb111474f40438086151c03e419b80d206347a3407d80fa0d4c0218ae3131104d60cd83b880a73864029412383f20d5466e407d80862624091801101be010c11e8dbf0a8a04d4103828904ee09f403e87168513037c2e780c11bf224cc6138aaf155a2a3c33390d6847b010c0918011024a3c4c2ce41239bd2010c2d08541024504d635982071331048e02185a11ffa010c01981230eea04d4092407d80fa1d4a09acab7018201442a284a10a59048e09180c10ce2010c2d0877505121be42a080f5212244c409a90351bf204fe5b1836c826b2624104841e824715140214109806629fa050c7a714fd01fe0198a2480fb0f6415f404382360d4c050807f0eea03ac06f847d13061e8c091813f0ed6042424d8e6123ca013409a8cc70f1201a4021807c826b0ea414d807c821301fc3ba80df1306046c3d18123027e1dac0848135052e155c11e8cc901750a5e03f81091dba04d475c80f10eea037c23e898302361e8c091813f0ed603ac0508353024a0b041dd89ed19ea0dec16d807d1f722c1424f84a3052e41fc00984c7007d0b060608ca1151d04d603f877501be11f44c187a30236048c09f876b01820d4c4278337043a0eec8288933184e2ab409a8b7715550a5e3c483a91f720a6c03e85370986127c83f410980fe1dd406f89830f46046c6928123027e1dac06080eb01420d4c2da8109052d04d611e879f0d11042609a8fdb04560ccc67a82db00fa08f4084413f80fe1dd406f89830f46046c060812521920b0409f429786a60cdc1dd829720a10b060758586856b1dd40b5c0df14fd01fe03f8011002a02841a9816b0f4e100c2a086bb1c9218441d8416b8022005453f407f802200540508a7f1ffa004400a85ab00fe0b04512407f8d823ff41a986110b5601fc0268e4882470494060877501d6037c15a8671093634946fc893110ea24cc5d68ca50eea037c5158aad155e29fc4b48123151e356405184791dba15dc5c882e102d6115c3f142b58eea173c06f80eb06a604940608aab14562ab45578a7f12d21bac15a8d250c3a39847c38b1f14da348c46f88e517220b845b18ad711850ad63ba80df12d2333c15a8df71a8e24cc49a8939112e2e4464d8c27120a1f4446a459d8f4615ac3ba80df0b72260c2a28d251aca1e34499856f984e166a074c0e9131115b60ad8a608ad703045684569897212d4497456583fa36a2291cce10dca1b8c1f785230d9d152e3938f3c8a4b0e5417f41eb9d561d12004c22503d600245ec4143872a2fa47d28106815302a40a145199e2e3c52231cd0d0bea043c32184628a270d341ee90250fd602e419b44ff85c61a9a276c17d05fd05e67628178898b19dc46b448d9746109e13b8d34838333342d981c1084b06342a844238e521d9c17082e315ae230c34c440f974608e413b8d130d9d0fee4f88ba2878f14c4395875c876f10ec36186888767151435b8554872f3bb421f898e87231adc4cc437195ca267a071c06b0b46038c4e84361988e26221adc6cf06ab0d841bf434f872e0a5416e908a86870eec603432b89f235d2193cdf30d060e4218ec3c70d0d) (ReplayFast.packedGroup 6 0x1445088edd14da00040ad8aad0f46115406083c31aca41448498933155e309c2cd86c118363f92035c05100262844000815b2046126c55687a31556030432f8d6518e624cc40d82e522f2076c033405390de24cc0bf83fd1682156c123405180262844008801514fe0e8c009801514fe306c55585cd155a00048e4815a807b197c8fb40338a8a29fa009c0df002a1dd43d380c10002056c00983c3071200cc512803d02763ba454085950b561be47bb87710e3e261c04c8afa807b037c00a87a70182007c5418125007a16542d58a7b00c6299a01ec0df002a1dd43d38c55080500ce06f80150026257407a80330aa6282a019c0df0002056c3d380c101aa21b442986bb07120f0c08f834707ee0fe416a8033007a15041d88c1680670d1c6a4812110fd004e01985470002056c06f87a7018216840098c551dd2169409283c3005624c45c28933175a1dd43f3843323222ada009c5a10f4e030406f800102b6014c009898312b617340338d7b1ec20cfc02840538b421e9c06080df0002056c7fe8c1b00ce35ec7b0811700a3151c092802b126624c442a80d51622280a021c0f91942024a019c00102b61e9c14280c08027037c3ba87a7006644c2001c1f720ad000603580130006000400a80df155d004e00080150022014c33880ec8003000415a80010026014c33880a10805000603580530ce2004c055800301ae00043d380df0f5200cc048888b0a420142000c0ab151e014c03580030002035c0098c21008602ac03380eb002202d408285a506da2de41d18498820b423c49289271936309c6fd881b120a2ccc7a982dd0f02062a075c053000601ac00080d700263084021806706be03ac5578a2b05ba206c44e87f91e9223dc481885311d60aac22c81012096389466881038492099a000c0530ce2000c82487a900d602ac3758a9500021e52035c013155a014c001801315821bac61086710086019c3d380df0f5200cc0608801027e44c2029c01300d615ac734806b0ad61e9c0558a8f00d615ac3d380531556000c009804300ce306c103804d117a29b422a8a2b05ba3d24557405380d615ac029801500c1014e029806b8206037c0358013155901ae02180670006040c008801301be0f24828893100d60b746ac8aae800303ac5158003060e02ac009804300ce0f24828893310aa1e2c69282dd1dbe2f6c11080010fd1040e02180670792040c4998939109221543e881050212046c16e834116a61f7c1a7411b80063e22084c04300ce0f24081893310aa2eb408281090b4a010c03383c9020624cc42a8bad020a042400189910fe2004c02688bc8213000c4c880150086019c1e4878b0156004c08d895d15062bec3ef8a2512ce000c0098d69023602ac0218e331c85041602180670792040c4988b851266309c00a80130156000c0828109023629f44ae8a85150629ec82087790ef63c14668849d0bc60e6417485688213000c02180670792040c4988b8515da24cc61380ab0026042451685a52059042602180670792040c4988003170a2bb44998c27002602ac15e8373040e40ea082c0030209040e0098003227d02ae2a280ab0026040c08487a701be1dd4201410994fe040e001801501be2abc00a80df00262ab400a8011015603b63d1804300ce000c0099035018203b416e889d12622f5a076c0150022037c03540ab8a8a004c021849b09aa004400a81091449025e16e87e48127151c092407f816a3074547401380261aec03f8ee90b4a16442aa407f8026151400986bb0516010c04987a70182000c00980d7012e23644988b8500fe00444c8877b07021aec4c482cd045a09c46ce40978a8e004a049c0930086019c00985cd00fe00440018991211e02ac10e8925175a02d435d8a8f0d5a112c04b85808157000c0218067002226448478925022e28ac42a89e1012f41c4547409380261aec145407f802617340218003060e1ea42a280d70f460a22009c013002a00443d1804300ce03040018013002a004406b80eb01be046c092807f0936024c69289331262040c42a813d0bb6177c5478aaf12d228ac83780fd12aa0b741c98d73125d01fe00980150022010c033800301ae03ac06f83c90f1e24cc64d88551f0e05a476e821d167a266a009c01302d501863d180108027028453f804300ce030408d81250026010c0338003150a035c2878ee91449014e050856a8007014c001806100fe037c00a87a70182046c092804300ce0f240098dc7067e025c5cd8f93144a244416e874f14f5025e029800300c201fc359809702e2153c59683e701d9025e030807f0086019c029811b024a000c0098dc7067e1e9c06083c901be1a4c338801512ba29ec0158933127221243e8834f06b22892009c7a701820f2406f80150b2a004a03fc061025a000c06f801500a6315c03f40618006037c00a87a90f4e014c201804300ce000c3d380c101be005402983c912ba046c0308a25052a08743f7871f0f1e24c45c2809680c3000c06f801500a6010c03387a701820f2408d812506b23ba418280138b5e24a453d40038006004400a805314fd000e0308ba3000603ac029811b0086004c05585d90f120e043d1813d8182019c5da89390fa224cc42a8849079228ac4cd816918820d0423b835d043a07f41fb86bb1e99040e08d81250086019c1af807d1455))) (q (ReplayFast.packedGroup 6 0x5b460389331092048c42a834f06a610fc49c87d11262218449a898700aa046c07a800113fa2f6c09586e900661e942b585fd0de2024c4c485450f12078408b83811f7203e430b83f907ee0adc09e875b02ea0184228851686a715c405f8b230d1e1e2407a800113e90d3e2fe858f0b46045c0758bfb0e9a15b443380f480ab0b543748054807f1adc651902704662b6c3448747081a2cac2fa803f06790d161198d9c85670e041c18e5b01e9040e159810286770b742b6809902450cce37886ef0c090c6e56f808282ef05dc456400386fa4474001430b8112000c0d34307874e1f3c8f3834b061d04a60678347025230ba182c0f5024600044c242db90ea0b6c25c85c285b721d444e85c505d61f0a16ac12b0dd60352166c50901760ce2165c6ed02550b1e4c88e708583322c03342bf8d06020210fc45b1106221c366821f0cf90af65ba894e84fb1d7c273876283af075c13e865c856b2ea46148f94847b16b402584a71c3614f429d8f8d1f721b3a02cc0590479015e02d805683671d9c232409d839a06ca034c069013900662dc8018853716e42a8401b8b72006a14bc5b90aad0a562dc84d082c316e426b412582c204920b3c16702490a4e2e88124851f18bc092428b8c560492144c629024909f62f9812484f717c4092425f899a049212bc4c10249094e2678124849313240924087810e0492123c54d024908f6274848680af015c46d42359dc2238a003c5dd000d06ce30c81b2808b0114289402f8dde00ba110c2d109b50096012896083f30d1458c41f786ae41d2014c0291121009e013880883bf00a43f141db8d7a196a0ecc34113910716013828e8383103424441bd8e363bda0dbc04b036d06ee2eb8124836f1af41198b8d04ae3ab465f400180023cca0dac00112b104e6000813883530004278404f8002013a0cdc0011b85063e0008ece8317000445a417b8002094a06ec00101b905c6000900282db0004683416b8002446a0b4c00120d5056e0008bec827f000483d413d8002421209dc001200104de0009058826b000479b4133800225e2096c0010f6104ae0008ac882470004525411b800229d208bc001152d042600085b6820b000454340f5800228ca075c0011431037e0008ac281ab000455d40b98b86171c0d68f7a816b198c3e140ab8002077c52540a18002309c45a409987ba011404c808901420cf411a82c706f202ac1bf40a18132011404683dd01aa0d6a04cc04507ba037c05a804501321fac07580b881330f744f683510b123f2438f80450142097404c838101db00045678ac91f5e2aea075c00107ba27b41a885891f92011409180a103ee06f426581d9031e414c2c282970f6502d631280b50525037e1ee8045067a08cc11586250e1602f40cd801a81af14f4254409987ba026419e80d719ba38dc3f582c719e6000c34784110179035e1ee8099067a035c0fc82c706ea1892055c18d0155035e1ee837f031a026419e8045046608ac38580aa81330f74022809906aa0de204cc04507ba026405a80d585960b1c63c8fc906a21622060c4110d1d02d6312827b00d202e204cc3dd008a02841388098814340740504099808a0f740918c79069602d431b8fc904d601141ee812318f203040858133026e026400b40c184ba02d431b808f1f9207dc1358091018201141ee8123003a3f443a38fe71fe61adc4d3847104aa04d42488495036d030600081c4816b00043d940ab803602f2050c379084a0dfa04cc297026a42542a887ea81230004567407f821605ea035c00106361e82033c00106364032030c00112f229845648153029e15a2028c23316f500ce0008ab0803f00043d6401581c22132009c6d3126e1b42008c2e5197a0d9c0f986a70f86097c3424001802601840358015018200442a28e61060a29fc000815b155625a4556801f1aca197c0928c73126624d449c8c9b194a309c40d89050fa239ec5bb82ed11a900563d1801300660182008c015002201443c5879480a3014408f83590002004c03085450c8a2114515835300ce3d54060401580260054030406b80c2004c24d80338022005600a803280c3004c0358aad00fe02440308353151e00040ad8015016a29fc7898a6d178622ec5c28005232228ac5dd8aaa8123004c3d7806b0002004c04881bb02490246035800102b6030400983c320a224cc613884900fe0d4c5568a8f00a2047c2508a6d0d8a3c4c3228ca101e22cfc10e8b7715563c8c10b8cfa80ff01ac0098a8f00a2047c0008fb31e062154499807f20a2030203fc051023e00040098a8f1e06215c420806700fe0182035c06b0f46004c00880b500d6014408f800114be0cec3cc8a3880d7004c54780c10002056c1e186bb00a2047c4c18f0310aa24cc0158c73024a1c7c8094051802600040ad8a1100a23b740358a8f01221aec3d180c107860264499802b02da049204cc0510026284476e80910b9a026458f8aab00d62a3c3d18a7f0d760d744b48ca510aa2eb42ae8561030a05b4060800102b60f0c35d81251a4a2ecc6508d99089603c45c086ad00ce087455c89fd0f7a230204cc01300d6014450880910f460304000815b07863b742e68a7f12d219c452b812b060e2abc2e59179145604946928933126209041c18d39109235cc430887506ce19bc05182610d410246009806b151e) (q (ReplayFast.packedGroup 6 0xcc1858b23033603541d3856d075a046c02685450f4a045c010856b130e31cc4998c9b184e0d2c33d831d03fa3aca185cb23033603543d2856b130e0084185856d18e60ff4499430b8bde1e941a591ad1e32082418783b9223e0c2c00d809287fb326c62e8f1880870e8c02143ed812630ac635404381d600cc3d2816d02461e942b585450086045a128c20904a10f9e1e18ca087ab10e42d343398a8a26241d1822b0a110b0e2a2811684a308ac4f6833904a2070c16183ec878b1c6c41b431da16e42cc06f429d8cbe1cac5b04263839e0cb2030c3c50639004e2b6812b00421b4c13186d10266004c25b8061070e3784027408381ce052435b8b6b087e10dc0378083045a0a721dccfcb01050ec612486e4875317747af43a587aa1cec11189c4872f382c353437f84160dd6116918286db3bc4043434f8e6212ea03bc73f00ed0cce370824900dd0c460d686871146054c399881a85b719e43408665051a009a16acd13045a2e8a156c449002d09c607f80fd009d097e298872f189e0fd2062c1330d06013c062860484af0b7444e890b0ff2325c480893111be23e43af8c1315e219ec37b86d317420ab40ff84dc82ef197c3948d4482ab0494783808682331d2476c410989f214fa05ec46f10e101de12f86e080ab1a9404040218dd200cc02a82d50596024401081050f4a15ac03b854501be261c0958117040e024c08d8c4d1dad01de2a282070d2604d435b8475011900fe08c871880431ba4019805505aa0b2c048812b0de2008408b803f00ee1e942b580df0e42199c18b8133017a0f6c2b6834f02121e2205ec6e90066015416a82cb012204ac010811700ee1e942b580df0e42199c18b80bd04f61e24084856d1f7205d407a83b70236346c22a8c6f010b31c447590931b1602143108b6507960b841718bd50836013a084c0df0e42199c08b813318e624cc4988c27103623d469c8d1b05da0bac07a811b001a10ec29e850113823ffc258871b0db220dc82e40bd8dd200cc16a82cb012204ac3788021022e00fc03b87a50ad6037c39086670266185c76b8d47126624c45d68c2710ea2f0c08d80bd0f1204242b682db05da0bac2ef8271066504267dc843b0a7a14040b086c3062102f609985d90c020b6c2e2856d028e358203bc6e90066015416a82cb0122008401f8077011b2b6c35b90730d1101de3d286b5105a2374345843b0862112c03b8ca3010e1e942b6856b022e0f0c5d9407787b63ee43c4837b061609ec301829b017900fe16a80550dd2023401f81770ad6261c095802102120b5416580910066037c305836d0a76045c03b85d904f6193c30b8ed7126624c45d688750b8612c460f852a80ef15b433386f102661ba43c488671f7203d421d907f0962095c30b8ed71a8e24c417082e310ea23d42e185c90db2177c19988131072055403b826686db04ac06f866702ee15ac4c380210066042429d81170de20b2c04882d502661ba41b68c73126624c4613881b10ea34e417580f522c210ec2808fff0962095c30b877c86db04ac06f866702ee15ac4c38021022e1bc41658091006604cc1a7c5d904f6185c16d417785960ae404841098dd2015416a82cb011a00cc18b8091004200fc08441438bbe053c0bb855c807f00fc35b83448213045c08d85030116156409580df0cce1c8468d845511e223bc63a8841126a184c3d2856b0866021413d811f0f1204247ef8c730cba15b429c8fb8810b1c84333845518ea346c47888410afa06bc47789351e9202b456b87ec8043156416a82cb01220154019812b0dd200840428adb06e618c45d1820b0d1e421c74284f70f4a40c2042c44b08de11a406f87a50ad626c406f85030ad63024477893511e2203c47588470ae60c5c099807101d602141a580f515ae424c1e686830d0a0ccc402814280430b54165809100aa00cc374802106da0dd4236834e86eb112c3d2812b08ce037c361856b0d161a2421d9093078615b47dc8ceb17450db61ba80210066015416580910f4a15ac4c382d502561e942b5807115b6037c2ac836d126631cc2b68ba30082174c00b81151e290db607585591092309c4e0821d06ee03d4159856d067a0454020801685670acc65440218066015416580910f4a15ac2ac812b05aa0eec1ed88fd0ada0db44cb80df004224cc4248c27138201c4159821d01d60ddc65480f486ef085c1a5908286eb0b5437483738d86328c5d1436d88961e941dd856b2126409c06f42719ffe1a92020cba304e201021b0c6350b0619721aec0050a290d6e0c285ea85b70f0c3cb893110ea028c16d4359826621d416d85c50ada051c1be435597c21f1a1a7c41508e50c0641c82a704cd05d613d886680ab05d402a8105024600cc09586e90596024416a87a50ad605b46038933194a0c0407a821990ce176465a860104322c5c84d4301980e24c44aa893310921bbc37882dd02d222746ae8d6d004a07141804175835215b402a8105024600cc0958133077a05d407a800107060b54165867101221bc437787a50ad6261c6038d0b126621246b98d6f1d4e1a820bac2d5024615b41de81a9006604ac37482cb01221e942b58c07126205246ac80de80ab0b54091803302561ba416580910f4a17f42b5816d180e24cc4248855069e0d4c21f916105aa1ba41658091006617f409587a50ad6) (ReplayFast.packedGroup 6 0xfc1e1900902062b6c2258bb3010d040e35b87230ada31cc4998855007e04140d4812304be31ac56a814901d613f41074085805e00fc010856b0ada04140b880d507863b9c4d4402f807e0214010812b0ad6261c0818247025e03d4095856b130e046c0108133005e0b4c481890111fe309c5b1878f0ab60eec23680df08463562169c987023604ac0108dc10eba1d7c8258fb705a60bfe1a382fd80e203aa169c0df023614c4082812b130e0b4c4998931194a309c0508d59188607b4227847b004a1582169c105023604cc3c7855b07760fc4196846d0bbe034406f8d790abe30dc211402f81ea04142b58133000205b40918c0705ba24cc498893512722d8c6ac8d0b109221544aa89050fa200bc6b6894505763a8431c412f874e00fc72d81050ad6046c099816d180e24cc49a8b63194a2034482802f0eba1d7c2989055015603ac15781bf017e04bc23f8560820715ac4c3803f020a04ac010835f02e203540cd89a911c2240482582d301ea26a4470890111be23cc5b18c9705c2040a169c12b01aa15ac4c38021007e04140b889a911be23cc593825d16c60d0c77a41a78dd207f46bb41858f1232d430181a682b734341834085807e056c0c280210256046c2b58117020a31bc12f808509423adc06f8933175a0b4c674425f8ad61c8c07a8133000205b4091878f05ba24cc498893512723574652884910aa2eb44aa89050fa239cc4a28e2517b61ffc1388e7519c61d82042c56b0236045c0958c6f0042061407a808500020bf2042c56b0236045c01f8105025631bc391818501ea0c5c12f80df0cce2d6c22a808485fb15ac391816d02461e3c16e8933126224d46ae885512aa24145ed82bb04e10b4e2258ada84bf00fc12f815a812f2d743c2809684bf402404341f7810e09ec5ae8785024a0dec896828b15ca06ea0c2c15b007e15ac08b8987023604ac0c280df0ea211540be902b2125061608d8105025631bc0108133030a3b5c30b893316c609041698bad005e0cb40fb81b1990a03aa0bec17d02e906161d381750e262d740929009223d056e01f815a8207304c60387231e4206c4081415b81aa0084095811b0ad6066c08b810501ba2f3c4c3825f1bee056c47388e1181618840c28b7312021fda179c209010d0b368bd91e71c8900fe01f803285730b7c1c584ec856b07f48ee42ad85c213fa142c1511bc5098e1df8bbe848b022407541b78cc625920cec4c50c4d03de19f8001026a31e2074c6fb17f9025e092837a80870d444f6403f8f4a151412282071312024c1228097008615ac07a811701aa185c01f80e90ada0b7c044817701bd03a606a8043012e098c4998c9b01d2022406f82b516ce197c225821d23060d4411e81fd199503a649888f51266326c06a80210256066c4c38b2704ba08ac62e81fa807f045c049856b0c2e035402180f5026626240f080eb068e00fc2b682df07060f0c4de87931e0a24cc49889390cc2198c42488610fa21a9c17e836707ee20f416b8e12807f035408b856b0086262400e80930bfa025c122859f04c624cc64d803f01d209dc2b8841908723ee43c48cc70dd206747a980de807f045c2b58263126223d407580d5026611e4010812b007e2e8407b80de81130d440db403f8d7a0d1404483d9007d091604b80430ab204cc2b580f5022e024c4c48617048a15b416f8383078626f4499893110922184115813d06ce054c12e81fb03fa082c06a8f05125a0c0c3de83470ff63812122c0970496045c08d80970722091406f424b8126045c08d80d504960a1406f845505690a16049898904c624cc5d6835111422e02131c6171dae367c4c3424b9312007408b80930c2e046c25080df133208e4166824b083e07ec010812b0336261c12e86d322a2304a122c4a1012505f60928b5c81c7042c16440978f4a151404b8207008603d409182dd022e15ac0b680970002035404986170ca605dc10e80df1766112c35e86ac812f098c0218001024605b42b580f5048a025c2b68285008603d4131816d0ad600040918245012e15b41c182dd01c6024c4c4802b0ca624c410e886106ce082c7e140e381ea15b41c182dd0266035404989890056194c30b8f0503c224cc49a886502ee198c4248855120a03f44b28e3b0575025e16181230b46010c00085fd012e36b43838fb9012610fc0158b7d06a5025e2fe80f505ba04cc08f855901aa038c6638381012600ac30b8f05126624e4432866310921f4407e809705fe05f41fc424585ba15140958c07126621541948c27130e342c10e89310042046c08b8d5d1a36037c1228c07126a241449988551936046c06a825f0a960bcc13842458d6e0912131c043024605b42b582c301ea0b741f680ea832f00ac04940e99b62098c0cb80e884c73c1c4c441d3999a2622081c103164d07361fb83f9037f0734131419d86e20a5415681d3033a3ae40df871884d719ec33c8203105621f421585c2847f0d2c19c41a784d626d40d3829a8087010c185831d074e0ee415c800d0f0e0f542a28439074e1e141d680330b3e26242b8901106120b346be8239047d0f5607283d487730ae42b6856b0786151408b811b0126328425080f1102a037a18ec30b008600cc2fe8cc71312039c4d7430b861617f4019430b874600cc021830b001a0c742cf84390ae20c2419c431d8086))))) (q (q (q (ReplayFast.packedGroup 6 0x15f434f83670b7a0ac44d14019805e004401f8019068600fc0129087068900963838198803300bc0088707007e00640b68c69210e1b8439f808c8033041408d81170ad60d0c38380bd0056185c5d989330482112c2268ca504320ccc2ae85db15b603d401589390fa224cc5d688551092328430b81330246000416e8bbd1dbe03fc4a281ef0ffd004601f81050ad6046c099802f02e203540088019077605b41e683c3079615b467a8cb5048e0b4c07a805301be1ca4012872900c605dc8ef861b0bbe0afa031c65f05c20b8c4618ba711d623845b28076804b197c4728c9908a6113c17082e3009d006600880d5007e04140b8856b023604cc00c80df004a03d4123865f0e521e3c49989351272326c6528c27103624143e88b3504360b8c17c88d50ac5009606a801901be197c2b58729002200fc0828171023604cc01780250ada1e3c49989391936309c3e88f53166a03a410d8ba9053a1bf40fe81e3043a113c40d81a905da317c84186a701d60cfc31c8387039900961d3802500b3219c65a826f0a45009639486e90f9a3d4a00cc01101aa00fc08281710d2601642b6801901ea0b7c1c1824701ea009403880eb019e0d1c726401980b2004406a803f020a05c408d802f00c600645d1823918be02941d7917b135d02965d18789196a180c1068d7e8033091c2b6856b007e041409981a902460fa4052878922c20e041d783ad015202ac16a80e30e82104c00b81d5021a2e8c00c81c881c71b8c1958d7d0d6232b40ea836081531a4c071871f1a163b1c4998939194a215440d87d10ac21994331826301522592071c6e304ba35f41b386b110c62184225888d10da24c424083f70eb21e3a052c5d9196a157470088ad0cca198c5b188730f1e2d0456b855b0e3e013c48d81531761018e01780110e1e2bcc3868cb5075e2e8c11682091a2607ec1898df102121b74139819106c23c6a02cc02f0d26004406a803f020a05c41448059004a014e0298063060e0fea029c3db0e7e11bc4cb402581ea15ac099812300020b740128c97177a1da440e881b1c021bec30e861b106a2dcc49985df02520cb456b8052804b0b7433280a50cc61994456886b108a15846958945004902965b18af516822b5c2ad82f513f901661d383390a862e8c13b8e548023035401f810502e215ac08d8133005e045c00883bb02da0f341e183cb0ada33d465a82d301ea016406f87290cbe42cc47588e116ca227403bd175166901660b3861718de1a0c03180771dae1c7c3708dff00b101de49982411936329469584e480c72bcc5828ccd06f60de40ac815d0dba09d400b846b00b33c6c65f4011807e041408d811701aa05c42b581330eea004406f872900c642cc7b288eb0dfa1bec5b2855d06b61582008c03f020a046c08b80d502e215ac099802f025e15b4637805900560f9c30b8bb31266050c2268c9b194a158469580a5002203d468781a6802315b408b810507ce00ac4998ca50ac2029405f855d0bb2035469589390fa2326c5d9844d01e201dc3c48381102a00ac49888610ada04cc0d481231e0a03fc008407785e21ba43c286791aee19940fe8027062a0cfc5f24059807e00bc08d856b020a05c406a8117025e01dc07a80e3028e1bec37e803f023615ac0828117025e15b407a838305be04cc3ba8e4d00b203442f58e00828f00fc08d856b020a045c097856d01ea0b7c64b80e300b300fc08d856b020a045c097805881c70cfc1a38169170232fc07180ea80b315b407a838305be046c08b856b1c9e393407580d100b208cc1a88b8101c60cd202cc6630cca15b407a838318de04cc0918001032a0c7431f88df115a2224352855d00b2139203bc27b007e046c082817101aa045c097856d05160e043c2800d075e0eb403b82490762083c875825d0e3e005c639828f126206ec430814706d50a2e13d803f023604140b880d5022e04bc0428cc70dd20a2c1798f18851731bc2b681a90246325c332831d11be21ac6bb81fd051641dc0558be4863b198c332856d16c62bd45838ad70d0a09c44198f97065d0a2e0b982f103fa009c10190770a66209c0758cb712ea0d3a097c133025e03d40b3802b0c2e2ecc4998241089a326c6528bad1a1e15846958d99034f1a94272416784f6059a097c3a7025e00ac4998c9b194a15742b085d9017e1e240d38312825f0e9c13d812f198e0a3c145831c868b1c1c63443438d6e3f92199c707083231a2144c289025d059e0b3833286730e9c2074333a03e04bc107828f05160eac18ec1250d8d0c2e1a582170a310c1e3a0873f002e04545e642d3874e0c1c8128cc682cf1d0439f82d302cd0c2604087f685a70a3c00b42d18fee0cb437e805f80be1d8a097c27b025e059e3a0873f002e059c0dd82490db63eea164c0810a6a0cb43b2425f9fc620540e182c8841f2bcc19941558e660d3a097d01f0207040c1248fb902aa01ba020c48d174601043a989f082072ca404340bd8e0e02141b682491f7100be095802f0ad5021613d8788805f040c01780850e4600fc2b68c73126624c44248c270ada02f409780df0316356410e82df00e20ddc07a412f8d6e409c23682d1068902f62b681a91ab2037c05e81fd042e03d40008bd0817b1adc05e807511b9040e01780850042046c08b8c6f0236045c391856d18e624cc6138d1b01be) (ReplayFast.packedGroup 6 0x80a012c12303520c74485401595e6083c0369160801f000c008813301aa045c00a802501ea00bc4998931126a24e464d8855184e24143e8800f01be197c5d38b771ffe45a4225821d0fc2048c02080f501aa00fc19f834701d6012c11e8f8d08320ed433c86e90dc9010607a8479008102960d88116808304cc613811701be197c8b480771ffe21543f08b77063e206c17181bc801f045c00a8025005e03d401f80d5000600440b3811712620c7c046800f0c2e1a4c4998855008201e404480a4801f045c30b8933175a2124652810501d6003c12080cf17aa03cc4b98028814b04cc0b6812317b63b7c5de80fd036d02361a3824502d101064998bad10aa045c0208e2512d60914091404188f204cc08b86170082041203bc3cb05ae05fc3af86fd00bd010649a890512663294695824105a100be07a803f020a0354099800300223b5c0b380df0cbe010419f834702d203ac2d6804b012a00bc281861f22d211641ed801711e2057c4208578805f00440018ed7067e05a42d6804b012a01dc1a08ec3005e23ac5bb89a303c2021a017cec31dae1b2401740778b5a0a9c71780170c2614ec0eb808715e6109a017cad7005d010636481331dae059c02080de80bf09f402f40598d0e1a0c316808108523d4a020c65f1d863b5c56b83f50d061a1401788eb12023ffc156890b115a21146b68308805f1a1c44a86850cbe238418f889d03d60ab4210840b0cf2138425f4025802a00fc08b80d502660d7c001801105e20e9c012802f0c2e24cc49889351272326c5d68c2710ea24143e8804101be2ddc7ff817700ae07b402c831905de02b4007405996ee045c30b817703da197c8b48fff174e0bc409986c90eea01dc02c819f12d603ac046812305de40940579069198d02362d683170fae0d5c02586591e0101de1e582d7208605fc13e83a080b31d1434380af112a0c82020c117004a185c1d3801100a61e0c3eb86bd064601da00ac03f022e03541af800300221c7c39480df02ce010400a805880c72d440b44059822e24cc07a88550e52037c38f80591c4a2d440914059926a241449888751266329408b8617020a04cc23c824100b100560088003022e1c7c39480df02ce407c65a8041126a2414498887512662eb442a8ca51936185c01f810501aa04cc1af8479074e014c66386e902e60164031896b067e0054075407781d63074091406382e60e9c30b813306be01641e6896b01d64094070812312be03fc0fe83290ece19ea02cc7310e5e0d3c3418b93003210a42ed8dbd014e158a020c0df00562d440b6403184921402017c0250f1e0eec1e48cf5122a32d41694025874e09ec0ba8025198e1b74092837c804b05d438781028007000c2b58987033615b401290ef01e9009601f8011000615ac2b6819b01aa261c082812b004211e417883c318e6146c4998931126a326c47a89050dea19ec593875d209614140f2823080130bac17681bc800715ac01080110006002401c903501aa03d4012834705fa05a2012c12b01be00fc0828133004a24cc4988935193602846ac831f055619e416e82e3044a10841e240258256037c2888133216e15cc3c78c1315ae05b41e683c90c461a1403880eb005e033c475803103160b844d1400980060e9c004803f0022000c01290b7206a15cc1af84790256037c2888041180e424c1628933126224d422d8c2711ea2414441818b0da6412c41d8e46808300fc1dd815b02d900961d3802507d601044af830d059a04c4590897b092e2e8a020c02507d60a84037853d09fa1af468240098dd20022012c3a7001305d40c28ba28007000c01f8011004211e40129035026604ac2b58105130e035408b80df01ea14440048933126224d464d802f120a1bd44548ae0801304ac4c3825701be14440998ed71d862b5c343807b0d0a225441b802f11d6062c4d180091a1e23da017c8e1113a26a421082ac804b0d7c095856b130e03540cd80f5022e04140998257024602240758975019e2bf42108025126624c449a881b1a1e23d448282ad164e1d7c41e8280804b1a4c23c8c0715ae0fd41dd8685179a221415680f108ba379a001c03f00060084095856b020a261c06a811701be009443381750bb2185c5858ed6804b0fac01281fd04122ccc46f8b631dae021a012c3a70049000e1d3803f0006219c0ba85d9196a09fc095856b020a261c06a819b022e3adc30b893110ea23d40518b2704ba0d62001c0110ad6261c06a819b00060eec7f1816c8007045c09581330d260e9c23c8c070a3624cc4988bad103623d435e8003164e0c8c07581f1024603e47518d2d0af900964af830d06ae0b3200cc8a50591000e35e835720da012c1868f7300060a8406d874b08c210bc06b4011807e00bc2b5810500221c1c00c80df0e52009408b80410ada0f0c639893312622124430805901ea0b7c1c187f306ce03ac12e80710dca048c84385651881016600c856b01be1ca4020856d18e624c44308933194a0f0c008803f005e3f9401281170e0e041410b8da90832421c370822100b245b46d640598e0e1b9412e856d07020eb41b38279035215fc1854041805e15ac0088019004a045c383804080a70e9c02c402581be1ca408d87070266128422a80bd010a15b41c08c6f18e20f0c6398621191224cc4988d8b175a309c43090890cd2)) (q (ReplayFast.packedGroup 6 0x212400a805901ea356c06f40158d86416a007c0030022015c1af800d0012000c0088479007e04cc2b58105022e00840958987001e037c01580f5068e03ac2d6804b0d8612bc7dc80151f2a185c49889351a8e21d447a890505c2028c4dc81010b1612e402a4015802a02144988b5d11ea04945298100801b00240018011007e15ac017856d0786017c01880df0e5231cc4998931127221243e8800d07a203d41c182df125a34e46b3894502a616fa006c7070ada09ec04280250702003402880f480bf15ac2b683c3022e04cc010812b130e301c4998931127223d43e8805f01be199c0808d39103603d41b18c771cb60fdc1fc80eb001a362426c81be80bf15ac2b683c30256301c4998849007e04141e880598ada03d41598244805f000c008805706be00fc08281170ad604cc0048003002211e4010812b130e003c06f802f0c2e3b5c6a38931126a21d447a89050056028c4dc81010b1603d425c81f100ab0b8c352871b114a20fc29a82810ec100be095803f001e037c3338021022e04143388775002a24cc4988939194a206c47a87d1137200ac07a813308f2362443b8bd50aba158407584df017e034417b85ad0aea17ac0e582d907fd003e35a802f001d00c602a803080af1c1c3618cc3019900be14b805715b6181c01740579ede1aa45ab846102c5015638386b5105a477421d8431240a149c14a4051925a1b0c15a403184f61c1c01280850d6a20b48ee829f240a064c0438293181a122c0e0865c805f2b6c5e6829708c202ea015c3a71cb50056007913f0776025c04283b71f71003e0fb800e8013000c0088009000231dc0554009800619c4008856b022e05b409180090ada06a400a812b005e00ac30b86531e0a24cc498893918da212442a88610fa203ac4f480fd18ee03d41c18945125a0d9c2df882e805f000c38380110d86328c04340258a7a10ec01840158266301c00a893301ea21545fd802e801300fc082812302da15ac099800306be002438380bd004a014c015861701be03d4499893910ca01f45de866b0cd20b7442487d101fa177c2ed8945125d0026091816d0ad604cc00180110256301c4998bad002a03d40048617183a00be63b80ea802b301c49c87d112622554499885505ba2f6c4fe874d1aba206c07e86a50e36199c40f883700290096001870700221ad4416843b019900560128226801309ec1d3817d02ea0dec88e80091c89003e0428655105900263888b99086a007426981ba8007004423c803f000600242b981330ad6041406a800f005e0c5c02880df0e52197c17f80f5048e01542b6806d18e5003e06a803f020a15ac0998011000600242b98479005e0c5c02880df0e52197c007856d18e624cc49a8c9b184e24145bb8057048e206c176872918e624cc6138b77175224e43e88935120a24c443a8c9b11aa017a007c0d500a2037c32f8105026611e4123805501ea003c40d81771216240c499861b0c3a237c4228ad71ada0052007c2e305c20c5c099807101d6033c0078b7711d623bc61388e116ca24d4481855b1c2e2b5c00a804f0bbe0162007c2e305c21ca40398933126224d449c8c9b194a309c43a89050fa248045d488d500c6158c00789a30c3a225a039c55b1c2e2b5c4d14055874e056c1ed897b021e0cc45d181dd061d00be091816d01aa00fc082856b02660044004857308f2091c039878f126624c449a89391936309c43a89050fa200bc06f865f074a2ea45bb8cd110363a8c46a805705ba018c03b861d0b86171444b84070296015433c40778cbe1a0c10f88250842111a039c56b0e5200e406f406d926624c449a89391936309c40d8875120a1f445d48b7705da235402b805f80c6017c30e81510b89018e30d850d0b85017e17682eb1346087c16b840700be053c2e3405180a2018c3a0841280c701440ab8b9c80b310842b1405188ce265a017c01100720026004856a802b1a0c02c805d0031003e16b82b7072a017a004c0030022003c08b856d002a31cc4998009067e00bc18b8c73126a24144998c27193624c406a813308f2010406f865f16ee3ffc02b9169113a34e417582ed0d4a1c6c41288a5106e080c1128b3305ae2faa020c6bd00a100be19f80d5007e06a400080ab103601b42d6804b0cbe2bcc06f86bd005e1b8c37283b5095634d4039402f811e096412d82131af90026007856d002a31cc49c87d1126a241408b803f01aa04cc00884790082002403c807680130c5c63989390fa224cc6138931022e0354099802f01be197c5bb8fff00122272017cbad194a326c1e18117020a04cc35e823301121ab4052844b0aee187c3438683005d01062b68c7312721f444998855078604cc0d481231a16206c7d08c6b03de197c33180fd0e6620844b2802585ae3d740bf81a2802b045c06a800f0006004438f87290e5e1cc406f8015126600945a8806301ea0cfc42a856d0352048c055806d1036012c35e8f9d0cca198c047827104b208741974025822e03545a888550352048c40d8fa10cca010200ac0030e52037c38f856d07860044015827b004a018c07a801516a201b68c580aa804b1ca438f80d5004a037c5a88010804b1cc43978b070d060d3c01f8025020901063318270804b15b41e18133004a237c456886b005f209c73980810c82017421486790ac21a0433287330192) (q (ReplayFast.packedGroup 6 0xcdc035810b0889010e00f80f500d20d1c07580590d920934015811701be02440b581330ada0b7c002803d12020354103811b017a249448f881b16b221cc334866b050a010c04f810701c61f0c85c85c50b8e20fc30a88990979010e2b6809102d61cb4395804f02a604f41dd8042817b007c07a8069068e03ac048856d01be0b7c01e80d5040e00cc2d1805915da2f0437485d91312010c115820b0f3a1e6c6d381fb0dc210fc13691c5233e01ba034c0590122007c07a824d00d2041425285dd124a32945e580eb017a15b41ee80ed00fe1112076c69500d502f600f824d01221774015811701ea12944928ca5179624ac3e8891f16b22eb406f816b02660c5c16f80e1050a098c15e80c90cd219ac1cb87450d9a243c4018dba80b3007c06f80f50256016404c8c67014d01a600f802b022e037c048816b026603d405e83dd00d2035432f86f915de46e4283892510a623ac040881b1c7a017c03582e30e3e0b3a05ec09101be007c126856d01ea0b7c01e80d502d60014436826312021b2409980bd124a247c424881b16b22cec334866b050a032c04f80ed020f17842f186050f8643d2065c0910e562434027883b02a6384c86840bd8122037c015801f049a045c07a82df000a23ac436816b026637945768bc113f21bfc07986051ffe262441c81e10f8642e443188491036071459d402b803e1514014802b067e071a015c091003e03d41268545020a129449388f9120a037c0b5813300560b2c0958059013202f40bd87211372412c02b856d04ca03242b4402b803e00cc319809101ea09342a28105094a2494613884901be05ac083856d1f921c7c22280cb022a087434d869f0ece112c3f9802b02dd041e048801f01ea09342a28105094a2494424816b05be1fcc17e406981320f74126854913122be466685b30e8602dc0c6829500d1040e56b8ec307ea1a1a079c89f023a0604316404380862622076c09101ea15b41c682df0ce2037c852880b124a247c40d8b590cd616fc102815321ed03a608b896b01d5038e37f85330f91038616f899481b309fc10085fb06060a64340409b9bca1b7c04d862c80d301a403740d782a6250a068c1ad0b85000e00182c08133000c04c40cd800603b2035c00300d5019e00180668183000c89540bd800604e205dc003028902e6001818e816f000c60a40af80064202056c0031f3d02a6001813e814f000c09d40a58006417a051c00312ad007e001801e8123000c048409780061c72044c0030e2902162a2802881030f741178e9c80fb1c143bd828d0cf501e61198c7906a2269a031c0030d7a08dc1f082c0805b094c373402980060354014813f00060244082824d0bba037c32f86f901ea195c3bc89251936329442f849300060244126802d020900a6014800301aa024437c810501ea05ac0468aef01ba24942fc8ca505f500a6001809101aa03d437c8105005209342ee8779124a017c48f8873124e241442a8849194a326c34981331a1e018c418806d0e7a05ac03b8123060a0b7415d80d101920ea411387bd0cc632ac76f86050d4e018440b84b280ef000c048824d0bba2d44039cc9f023501b60cd8059121500a6001856b01aa024437c810501ea04cc014886d120224c40b58aef1ff624940ff8201193632940318ad7144200da031c0630bce034402b856305c610843664063834a18b411a84290192158a02fc39d040238f201bc687069e142c704402980060354048810501ea04cc5c286df0df21de404d88e1108e2d9401481b3006d016600182df0675015e1cf85e71ecd00a64708b65170a0c7c44e88e901360b8c01488d10ac1015606a80dd192d014e6b18f311a920b941e7817880a31af445740498d0a2774750403f8e6619e201bc56109ca03243de4031885a1b4a017c20107263102015c59701d5000e0018032804b46d410b80c1016d00661a58e96802b2d2c5d14011884200a435282d9070a044400c40038f4a000c096400f82da1e3a006c42100521a9c3e185df121e1712004c33f1f460002001c03f0022000c004856b001a00c401580df08f2005407a8025001e15b2012c3c305be00ba007c12b00421ca418b8105026615cc1af824700e203ac00783cd0796014417082e3004a24c447a89b90b1612e4027402587960f343948e17006e19dc34287d5114a20644038049004901461a3866710361da447b8835020226e46b68c2f050623b2012c0cf068e0b8c1568107097226e447b88fb11ea20344218901024e0fcc0e787610172176c29a400f868e04ac33380210e5204cc0178c07093a0b841718939096e12d43e881cd072a0e4c2b4400d8ad6000c008816d0246003c06f8729001a03d400082dd0d8600bc383878f23ba009449981fd070233fa017d079025500360018011001a1c1c029802e801b003c06f816d0ad600440048593000604ac60389311ab200340d440318e0e0dca017c6c3035500ae35a863c804b1e245a4868a801f004401c8008801b0e9c01f86c318ee085c15791e70f9e0df488e84351732023c61c801704aa070c2c6848f0d96391434840098006004401f8009001a0cfc00780250e0e00c42b581050ada037c1e187290f1e24cc424801501ea1b0c1598ca323ba1a240758215086216b4025864b229a03640a04025807e15ac082812b130e15b463989331262) (ReplayFast.packedGroup 6 0x5a00dc24d003602b401740298a8a005e04880d5020a03744f740118122035437c877b0702074a006c0910152093406f80d50cbe1be40198029022e0034075806d020a17741d487790cae24944938421193632945d68c2705562ccc2af896b169e079c061804e801b024409980a9049a00cc014811701ce029c23c80df01aa197c37c8317023e006c02b804b0b5a15b403c8105012a0e2405d803d124e247c49580172372108421482ed05d6241443983550fa2140c006885b00b602f4008402981ce029c014806d011a0f9475e40e787c6039a089c5dd193903f6048819b0ada06a45ba82c681b302441c483c102a20da2007c0910266199c082835f0ad6048c0b6800f127641e449885e50bce0b9c5c288f50ef61b4c1c0839904ba181418083ee817702442f68e70804302442b58021216e3dda046c08d002d0006000870901b2044a052c01501b1021e04380fd04ee08a405280d907dd029638483b080ff01fc0434045849a011439e89890182311c3e083e1053501fe057837480d718741eb8790808b1cf40c3401b814a02641ee833700fe111457c806b229a24fc022818d0035009600380ba800300940004005800a0b6a08ac00504d5044e72d800082230abc0004045808a0002087cc770001043656a8000821726ac000410992a60002083c8cb0001036e06d8000804f00140134103a36a000207ecf85000103de8c58000815b02b400040f59c6a0002079cc05000103c684d800081db3ef400040e79fae0002072cf730001038e40a800081c33f8c00040d99dda0002069ceef0001033e5b580008197039c00040c9861a0002062c005040502f600283488177001406940b78422000205ac217000102be1048000814f0d2c00040a5869a0002051c3570001026e18d8000811b00041e9897a80330064000407183b60002026c001069608cc40a80711fe20134128811280f301e43bc4083800205245b58993015e13f4026806f01060a8c157408582920002040c25f00010106000834b008101e62ee8f7480db08fc000405f9326000202bc3a3000100be00085a301ca281c2b880a50822110a015c8cd000100a62318000802b000421f8709131d0016178800180561a4c07a8015000202341a380eb00e2001407b856b0136092c01440058ada00ac07a8015011a00141268001068e03ac0388091205e035437c803300520b7c57789251092326c0b585a301b2247c5ac8693026a04cc40d8d0f00da198c39e8ecd1bfe028c37384d904ba1f0c868400581ea02440028931002a00041a380eb00e2045c2b5809b0786065c0144015812201a42b5824d00f204140b580f500be048c16e82bd129e249465285dd002a10142ae401581ea017c09182dd012205ac034856b049a01e408285dd172a005415e81e9129e249442a81171c4a383c06480cf12561f4402b802f0ce204cc36686a5104220940e88bdd0409005603c802f002a00aa03cc02b013e00be07a805f02460b7401580690ad602440b580290066035437c8aef12ee249448f892b017e212442a87d11e1207fc017856d010a045c036881b0e7a018c05d866300f21e841dd83df07ee2f6c28182d704e100be034856b049a024406a86f900be048c2f4815301ea2bbc492884912561f444b182b902d6098c48f8b59050a0ef4017885519360b744bb802b0d2608d4410883103a20684090832480bf01a42b5805f010200aa02fc05f00d215ac126809101ea00ac2b680a7020a177407080cf205e03aa053c0910ada03d402f802b00d215ac05e80b5014e24944248b3b03fa081c35b82331e3a350a05ac05f005601a42b5873d204d01e632884ea80bf03d404880d515de247c5ac892500561a4c09a86f900d215ac1268133018a01b4687873d1d9a2d446ff805f01461b9c26c80b704ba01e42b682df21a202d440d40c580d215ac05ec23b0055026e015811701ea04cc04886b712821c7c062856d0196041405e88bb175a2e14499809b0205032e01586b712821c7c062856d04662b6c303833d01e2045c2568092818b03d41ae8090817b409c1198adb0c0e112c4b7409f840e0eca040c3dd01321cf407640698f16007a02cc37f010d011e126801e8057007c12680f500560004048813302d6037c09182dd008e00a40828671094a177415e89271256383c5ca86690cd624143e880c90d4a1b34412866b040a3df404f872b00c1011e07a802b02460b7406f80910002151408b91f301aa0164492892710922154446881b120a3c240ec81f51c4a19a433581fd00d2046c22a8cb1008e0f1c3428271105227841028697013d011e08d81fd01aa024437486ff0e021a3c10280c5083220ac29887db008e120a034c43d0d861a3202cc01f01ea00ac04880df02460b741268545022e47cc0b58133000237945768bc113f21bfc31c86051052016408d845500d219a433586a701fa0814620884515ea2de43d586150b0101a640d8d8b10de03ca02cc09101ea00ac06f812305ba47cc10380d480871c8437681010e6e3344133402b803e03d4015805900d20cfc1a380eb010215b416f86c901be02440b5824d0086041415e84a50bba19a43358925123e32944248b59050a02f46c68091000a240404f866b0cd204cc35285bf1b1e181437f897f0f9214bc02740bd85be1cb439580cb1b22013a040c3dd0102)))) (q (q (ReplayFast.packedGroup 6 0x3fc00788df16f2242c2c0844d0069003e001800d000a04cc08b811b033603544d4841d006a0622004c0010e3e262435e860e800f000c00f800100e203f2002c12b00070004002873d00061adc067811919f2402c3078067081a312c03189890881000e0488001000a093406a8003008a04142ee807300020014031800381220354002824d001a15b400381050bba1de4492885500e60004002873d00ee048c35e8051046e1aac08b808b043a000c0198bfb195606e4075833f009616b48ca400781220354036812300ae03ac8c8892510aa2fec16140058002024400680050d6e021405a8d191cba001c02c80f1017e032c7a18104800f02440008005003205b405a86b70ad600342b68007001204147bb80ef0e3e045c354803900e90026000809f0009001e0008091000a15b41c4801902461adc2b5800d0ef63ddc2f48f6b124a247c398872f035a21545b18b590cee01ec40c88370012014a002c133012215ac00686c901aa0014008800f0246005408285dd1e162494493891f193632944828b6310e6340c0358021023603746bb8017006e158c3328827112a00fc062805d000d008604880010ad600140068015020a3c2c48f8b630022003c0918b4d0072045a00ac56b000a004400781230a8a045c02b80eb02da3dc2007c00101220034070823300da003c1dd81051a2603bc08b40118266024400280d50ad60034364856d002204142ee8f0b124a247c5b18b59002a048c0d483cf10f6340c57889a517ee01ac5a0834f062220ec65e836f071e09a200ac091000204140208072802315b400280d50ad600340368123035202440998f770bd205440a9815506c9003e00083db01c10016000807f012200442b5800d0ada005409181a90126041406e80050e621cbc0078f6b0bd206b4311400581220f3c06a800d12762bc42f285e7126624c464d8b85000a1dea007c00b0e5e1cc408280d5001a015400786630cca326c42a8bad04e215ec197862100910056000801101c603840e18da1009a0202008c0010ad601040b6807f012200040208247022e048c35e80d5001a15b40d4919107123ddc492891f0e3e00cc42a8b5918d60d9c075825d0096028c07b86e7005a2c0c37180e50492036c0858096801f02440998925126632ec193400d8122000437486f9010a0352005c69300030004048802101be005408d800d020a04ac0078721049a17743bc87c9124a3294613892118850006048800b016a00840068105002209342ee8779124a329400080a301e6019407a40018122004412680230042003408285dd0ef22494652800b016a005408d80010246037c0758cb10aba045c20c8ba301ea043412191828047024409980df002a046c010800d020a17743bc8927120a25fc1e3891f16b20004091856d0352008c0da85e901b207cc33480d680230044010c0910266002c16586e901be005408d800d020a000409180b50d1e10648438021049a177437286e104ba1c7c0118ef11746045c22a855d161a22b430a8b3716f215f47ff85bd0d3d008e0488001024615b40d48389077a352c5c440218266024400586e9016a1a3c20c86ff0e021bb406f8015023600340828001024615ac0b687290f1e24cc4988ca5184e2e1443a8cd10166181431c88930ffa00842ee88b9004a158a010c1330122003408280df0ad61ca400a800102da1e3c49986ff12721f44652800b0dd20b2c05a868f210e1064370910321c2140c294802101d602ac3bb81cc804300540069087001602d400080a3004206ec043903d01e5008606f856b0e52176427d80d3017100560488133001a041400586710002048c06f8479002a0b2c0958667021e03ac055800f049a17741d4877905d20b9c49289271256329447c87d10b1626e425c84b50d9a077c03085631efa060c0e6400f8122037c0958721059600340008021001e15b200ac0910016003408286c30056043437484190022044c12640118122002c00681050002037c2b5816d0e5224ec7bb85dd010e15b2006c0910016000409180df001a04ac103805f023603ac00f824d0a8a00bc08b400d801a002c05a805f01d6081c08d8545022e00442b680a5022203240658109002a3974037824f054a026a008c09101be00040918cb1234d003604886ff0e021ba400580010246037c05a805f00561a3c07580ab023610642a2811701f211546588bdf0bfe21bc45f875b0eaa14c444788ef03f23904242869f0446008a005c1330122000409180df01aa02a437c865f049a00341af8011020a17741d486570ef20ba4173842108522494493891f0e36002c613890511f20aac439883f11361e04027803d097a1c848258042807b02442ee80d11d3500be09b8cb10735004604880d50df2037c008812b0e4226240f080af005e249449380a111f208747e18100805f024409980a9049a151408b80d50df2000409180df002204ac390865f116241842f185e1073218e4013867b1a66237c01a8b371ffd004600680df01aa197c0548989015e460c10e802f0e3e1d0c34d83df11d62e14008402f9312093462389f107c2030414d87c0801b024406a800101be15b40d4803c8003003400f802f0132016c000402f812215b400f824d00da04140178f8080b702dc20f402f924a32940068bc70205003606f80d50152197c126800d00da) (q (ReplayFast.packedGroup 4 0xc0038009011217644c4801d0d7a08b4057851d03f61ab40b2816104ba023c066825507023d3c076806e8017011c001819b0052003404880050006007c09980470012066c06a8545020a17744c587c90cae249449384e30842326c48288f91e1e24245938ef305520a1c00581e5096e0d7c04c8267024620fc41e803500f6193438d80fb0296031c058400b80060244023800d000a01a400f8001026603542a281050bba262c4928c9b1e1e0024493890512120a1c47c8b270552066c32b84210f92138c495891f08f215cc2b687b71e4209940198535033a229c0d7803b03520532004c005001a0244001801f008e04cc00580d5001204140cd85dd0cae10844c5892519363c3c5e7811b123e21cc5d687270e4a0ea40f3800f022e004404c812305220ba41388685121e294401e4011803e000403881a8801f011c04880050006000400481050bba262c4928c9b01aa2f3c01c811a8013024400680050006007c09980470e4e1c940cd80d50012046c2a28117001e249464d8bad10363c3c4d481fd03ce10740088099024600d4138890f0af500460028003008e1c9c392856d01fa0bb408380e9009d003e00280910006007c02381330012151408b811b0e4e1c940cd80d5232222c4830856d0bc617841cc80990c0a18e409186830c32) (ReplayFast.packedGroup 3 0x3bcc2dd8c1c801f000c07e801f012200340008005008e000c2b680070336005c00580330236045c00480d500360e248c880bb01d60334493891f12561074070826104ca23e45ac809d0776004a003c04701220014001801f026600240cd80d5001e04142ee898b0cae2494493891f1936241447c8f0f12122c9c0f2800706be02641408123052220f2007c003001a011c04880050012066c06a800f00623d7c69982830bc61784008c1e5004d003e00f80030122001400680470016001c04c81230ab211e408b800903360354173800f13162494493891f193624144398f0f2096152c08a80c51052243a007c001008e))) (q (ReplayFast.packedGroup 2 0x48c008898b0f92195c7af8925124e11ec20e8bad120a15dc01a854b121d00460018047012200340028009033603542f185e1002600c469982830021004e00f8003008e001404885e10bc6003c04c8123000e066c00b800b022e002406a82e700ae03ac00988df123e01f40138f0e8027001402388f316f2) (q (ReplayFast.packedGroup 1 0x20c003400b808e00140488001000e081c004c1050bba3c3420c80ce800f007c001809102660014006804701aa066c004800b022e001c08d800f0132) (ReplayFast.packedGroup 0 0xa02440008047000e002400080030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477276 : (runProg 6 (evenMask 217) (s2477276,get4 s2477276 0) p2477276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h84 h105 h122 h123 h125 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2477276 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z863,Z4014,Z863,Z863⟩,Z1640,Z2369⟩,⟨⟨(R u71 Z303 71),Z3642,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z4116,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z495,Z3827,Z495,Z495⟩,(R Z1293 u58 58),Z1952,(R u56 Z2768 56)⟩,⟨⟨(R u6 Z648 6),Z3937,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,(R (R Z2196 u41 41) u59 59),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨Z913,Z4049,Z913,Z913⟩,Z1701,Z2401⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3683,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4134,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1841,(R Z2620 u59 59)⟩,⟨⟨Z528,Z3874,Z528,Z528⟩,Z1336,(R u71 Z1997 71),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z688 7),Z3958,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1506,Z2261,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3540,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z981 84),Z4068,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1741,Z2424⟩,⟨⟨Z424,Z3722,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,(R u84 Z2688 84)⟩,⟨⟨Z577,Z3899,Z577,Z577⟩,(R u32 Z1376 32),(R Z2061 u120 120),Z2845⟩,⟨⟨(R u71 Z727 71),Z3976,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1537 32),Z2291,Z3324⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3591,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,(R Z4087 u60 60),Z1013,Z1013⟩,Z1775,(R u57 Z2493 57)⟩,⟨⟨Z459,Z3776,Z459,Z459⟩,(R u57 Z1225 57),(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z616,Z3919,Z616,Z616⟩,Z1431,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z792,Z3996,Z792,Z792⟩,Z1576,Z2337,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3432,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z873 84),Z4020,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u1 Z1659 1),Z2376⟩,⟨⟨(R u71 Z311 71),Z3652,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4121,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1826,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z503,Z3831,Z503,Z503⟩,Z1307,(R u7 Z1967 7),Z2785⟩,⟨⟨(R u70 Z661 70),Z3942,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1485 32),(R u105 Z2209 105),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3491,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z925 84),Z4054,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1710,Z2409⟩,⟨⟨(R u1 Z376 1),Z3691,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),Z4139,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1848,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z550 u44 44),Z3878,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1345 u59 59),(R u71 Z2004 71),(R u56 Z2811 56)⟩,⟨⟨(R u7 Z697 7),Z3962,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1516,Z2265,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3566,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z991 84),Z4072,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1745,Z2432⟩,⟨⟨Z431,Z3737,Z431,Z431⟩,⟨(R u71 Z1150 71),(R Z4159 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,Z2700⟩,⟨⟨Z583,Z3903,Z583,Z583⟩,(R (R Z1399 u20 20) u60 60),(R u121 (R u105 Z2098 105) 121),Z2850⟩,⟨⟨Z735,Z3980,Z735,Z735⟩,(R u32 Z1541 32),(R (R Z2302 u41 41) u61 61),Z3331⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4103,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1783,(R u57 Z2502 57)⟩,⟨⟨Z468,Z3784,Z468,Z468⟩,(R u57 Z1232 57),(R u6 Z1923 6),Z2753⟩,⟨⟨Z625,(R Z3923 u48 48),Z625,Z625⟩,(R Z1451 u61 61),(R u105 Z2148 105),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z802 1),(R Z4000 u48 48),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1582 u96 96),(R Z2351 u48 48),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,(R Z4024 u48 48),Z880,Z880⟩,(R u105 (R u65 Z1675 65) 105),Z2381⟩,⟨⟨Z315,Z3658,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4125,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1832,(R Z2593 u122 122)⟩,⟨⟨Z512,Z3839,Z512,Z512⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1976 7),Z2796⟩,⟨⟨(R u70 Z670 70),Z3948,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1491,Z2252,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3500,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z931 84),Z4058,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1722,Z2413⟩,⟨⟨(R Z391 u41 41),Z3710,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1122 7),(R (R Z4144 u48 48) u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,Z1354,(R u56 Z2017 56),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z706 7),Z3966,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1528 u96 96),Z2269,(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3572,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z998 84),Z4078,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1751,(R u128 Z2467 128)⟩,⟨⟨Z440,Z3749,Z440,Z440⟩,⟨(R u71 Z1156 71),(R Z4166 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1900 u69 69),(R Z2721 u61 61)⟩,⟨⟨Z596,Z3909,Z596,Z596⟩,(R u84 Z1409 84),(R u121 (R u105 Z2106 105) 121),(R Z2856 u120 120)⟩,⟨⟨(R Z761 u48 48),Z3986,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1549,(R u105 Z2313 105),Z3339⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3619,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z4107,Z1041,Z1041⟩,Z1794,Z2541⟩,⟨⟨Z474,Z3791,Z474,Z474⟩,Z1269,(R u70 Z1938 70),(R u56 Z2757 56)⟩,⟨⟨(R Z632 u69 69),Z3927,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1456,(R Z2169 u122 122),Z3098⟩,⟨⟨(R u1 Z809 1),Z4004,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1589 32),Z2358,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,(R Z4029 u60 60),Z889,Z889⟩,Z1693,Z2395⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3668,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4130,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z522,Z3861,Z522,Z522⟩,Z1324,(R u71 Z1988 71),(R Z2802 u120 120)⟩,⟨⟨(R u70 Z677 70),Z3952,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1496 32),Z2257,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3517,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z939,Z4063,Z939,Z939⟩,Z1730,Z2418⟩,⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1869,Z2681⟩,⟨⟨Z564,Z3886,Z564,Z564⟩,(R (R Z1372 u89 89) u123 123),Z2039,Z2823⟩,⟨⟨(R u71 Z720 71),Z3970,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1533 u96 96),Z2276,Z3319⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3579,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z1002 84),(R Z4082 u48 48),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1763,(R u128 Z2477 128)⟩,⟨⟨Z448,Z3756,Z448,Z448⟩,(R u56 (R u32 Z1178 32) 56),Z1905,(R Z2726 u61 61)⟩,⟨⟨Z609,Z3915,Z609,Z609⟩,(R u84 Z1416 84),Z2117,(R u56 Z2869 56)⟩,⟨⟨(R Z786 u96 96),Z3992,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1571,Z2329,Z3353⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3633,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4112,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z484,Z3806,Z484,Z484⟩,Z1277,(R u70 Z1947 70),(R u56 Z2764 56)⟩,⟨⟨(R u6 Z641 6),(R Z3933 u60 60),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2192 u41 41) u44 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4010 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1610 32) u64 64),Z2365,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z866 u20 20),Z4016,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨(R u71 Z308 71),Z3644,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z4117,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1822 u52 52),Z2579⟩,⟨⟨Z496,Z3828,Z496,Z496⟩,(R Z1294 u58 58),Z1958,Z2770⟩,⟨⟨(R u6 Z650 6),Z3938,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1482 32),(R u105 Z2198 105),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3472,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z4051,Z916,Z916⟩,Z1704,(R Z2404 u48 48)⟩,⟨⟨Z368,Z3684,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4135,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1843,Z2627⟩,⟨⟨Z530,Z3875,Z530,Z530⟩,Z1339,(R u71 Z2000 71),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z691 7),Z3959,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1512,Z2262,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3559,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z986 84),(R Z4069 u48 48),(R u84 Z986 84),(R u84 Z986 84)⟩,Z1742,Z2425⟩,⟨⟨Z425,Z3724,Z425,Z425⟩,⟨(R u71 Z1144 71),(R Z4155 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,(R u84 Z2689 84)⟩,⟨⟨Z578,Z3900,Z578,Z578⟩,Z1378,(R Z2062 u120 120),Z2846⟩,⟨⟨(R u71 Z729 71),Z3977,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1538 32),(R (R Z2297 u41 41) u61 61),Z3325⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3593,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,Z4088,Z1019,Z1019⟩,Z1777,(R u57 Z2496 57)⟩,⟨⟨Z460,Z3778,Z460,Z460⟩,(R u57 Z1226 57),(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z618,Z3920,Z618,Z618⟩,Z1433,(R (R Z2142 u41 41) u58 58),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3997,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1578,Z2339,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3433,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z875 84),Z4021,(R u84 Z875 84),(R u84 Z875 84)⟩,(R Z1661 u41 41),Z2378⟩,⟨⟨(R u71 Z312 71),Z3653,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z4122,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1827,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z506,Z3833,Z506,Z506⟩,Z1312,(R u7 Z1968 7),Z2786⟩,⟨⟨(R u70 Z664 70),Z3943,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,Z2214,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3495,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z926 84),(R Z4055 u48 48),(R u84 Z926 84),(R u84 Z926 84)⟩,Z1715,Z2410⟩,⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),(R Z4140 u48 48),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1849,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z551 u44 44),Z3879,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1346 u59 59),Z2005,(R u56 Z2812 56)⟩,⟨⟨(R u7 Z700 7),(R Z3963 u48 48),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1517,Z2266,(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3568,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z992 84),(R Z4074 u60 60),(R u84 Z992 84),(R u84 Z992 84)⟩,Z1746,Z2433⟩,⟨⟨Z433,Z3739,Z433,Z433⟩,⟨(R u71 Z1152 71),Z4160,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,Z2707⟩,⟨⟨Z584,Z3904,Z584,Z584⟩,(R u84 Z1403 84),(R u121 (R u105 Z2100 105) 121),(R Z2853 u120 120)⟩,⟨⟨Z739,Z3983,Z739,Z739⟩,(R u32 Z1543 32),(R u105 Z2307 105),Z3333⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3614,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4104,Z1035,Z1035⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z469,Z3786,Z469,Z469⟩,(R u57 Z1234 57),(R u6 Z1925 6),(R u56 Z2754 56)⟩,⟨⟨(R Z627 u69 69),(R Z3924 u48 48),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u61 61),(R u105 Z2150 105),(R u128 Z3095 128)⟩,⟨⟨(R u1 Z804 1),Z4001,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1583 u96 96),(R Z2353 u48 48),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z882 84),Z4025,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3661,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4126,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1833,Z2594⟩,⟨⟨Z516,Z3840,Z516,Z516⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),Z2797⟩,⟨⟨(R u70 Z673 70),Z3949,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1492 32),Z2254,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨(R u84 Z933 84),(R Z4060 u60 60),(R u84 Z933 84),(R u84 Z933 84)⟩,Z1724,Z2414⟩,⟨⟨(R u65 Z396 65),Z3712,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),(R Z4145 u48 48),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1854,Z2675⟩,⟨⟨Z559,Z3883,Z559,Z559⟩,Z1365,(R u56 Z2023 56),Z2817⟩,⟨⟨Z709,Z3967,Z709,Z709⟩,(R Z1529 u96 96),Z2270,(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3574,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z999 84),Z4079,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1752,(R u128 Z2469 128)⟩,⟨⟨Z442,Z3750,Z442,Z442⟩,⟨Z1158,Z4167,Z1158,Z1158⟩,(R Z1901 u69 69),(R Z2722 u61 61)⟩,⟨⟨Z599,Z3910,Z599,Z599⟩,(R u84 Z1410 84),(R u121 (R u105 Z2107 105) 121),(R Z2857 u120 120)⟩,⟨⟨Z769,Z3987,Z769,Z769⟩,Z1550,(R u105 Z2315 105),Z3341⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,Z4108,Z1043,Z1043⟩,Z1795,Z2548⟩,⟨⟨Z478,Z3801,Z478,Z478⟩,Z1271,(R u70 Z1940 70),Z2758⟩,⟨⟨Z633,Z3928,Z633,Z633⟩,Z1457,Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z4005,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1595 32),Z2359,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z4030,Z896,Z896⟩,Z1695,Z2396⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3670,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4131,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1838,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z524,Z3866,Z524,Z524⟩,Z1325,(R u71 Z1991 71),(R Z2803 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3955,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1497 32),Z2258,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3519,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z4065,Z942,Z942⟩,Z1731,Z2419⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3718,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u7 Z1130 7),(R Z4150 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1874 u5 5),(R u84 Z2682 84)⟩,⟨⟨Z568,Z3895,Z568,Z568⟩,(R Z1373 u123 123),Z2042,Z2824⟩,⟨⟨(R u71 Z721 71),(R Z3973 u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,Z2278,Z3320⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3581,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z1003 84),Z4083,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1768,(R u128 Z2481 128)⟩,⟨⟨Z450,Z3757,Z450,Z450⟩,(R (R Z1213 u96 96) u120 120),(R u6 Z1909 6),Z2729⟩,⟨⟨Z610,Z3916,Z610,Z610⟩,Z1417,Z2135,(R u56 Z2875 56)⟩,⟨⟨(R Z789 u96 96),Z3993,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1572,Z2334,Z3357⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3635,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4113,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1800,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z486,Z3808,Z486,Z486⟩,Z1283,(R u70 Z1949 70),(R u56 Z2765 56)⟩,⟨⟨(R u6 Z642 6),(R Z3934 u60 60),(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4011,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R u32 Z1611 32) u64 64),Z2366,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z868 u20 20),Z4017,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u1 Z1650 1),Z2372⟩,⟨⟨(R u71 Z309 71),Z3645,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z4118,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1823 u44 44) u52 52),Z2583⟩,⟨⟨Z498,Z3829,Z498,Z498⟩,(R Z1295 u58 58),(R u7 Z1962 7),Z2771⟩,⟨⟨(R u6 Z651 6),Z3940,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1483 32),(R u105 Z2200 105),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3488,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z919 u20 20),Z4052,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1705,(R Z2406 u48 48)⟩,⟨⟨(R u1 Z370 1),Z3689,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,(R Z4137 u60 60),Z1105,Z1105⟩,Z1846,Z2630⟩,⟨⟨Z533,Z3876,Z533,Z533⟩,Z1343,(R u71 Z2002 71),(R u56 Z2809 56)⟩,⟨⟨(R u7 Z694 7),Z3960,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1513,Z2263,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z141,Z3563,Z141,Z141⟩,⟨(R u84 Z987 84),Z4070,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1743,Z2427⟩,⟨⟨Z427,Z3733,Z427,Z427⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,(R u84 Z2693 84)⟩,⟨⟨Z579,Z3901,Z579,Z579⟩,(R u32 Z1381 32),(R u121 (R u105 Z2093 105) 121),Z2847⟩,⟨⟨(R u71 Z730 71),Z3978,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1539 32),(R (R Z2299 u41 41) u61 61),Z3327⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3596,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,Z4089,Z1022,Z1022⟩,Z1778,(R u57 Z2497 57)⟩,⟨⟨Z463,Z3780,Z463,Z463⟩,(R u57 Z1229 57),(R u6 Z1920 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z619,Z3921,Z619,Z619⟩,Z1449,(R u105 Z2145 105),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3998,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1579,Z2346,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z4022,Z876,Z876⟩,(R u65 Z1670 65),Z2379⟩,⟨⟨(R u71 Z313 71),Z3654,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4123,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z507,Z3835,Z507,Z507⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1971 7),Z2787⟩,⟨⟨(R u70 Z667 70),Z3944,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,(R Z2221 u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3496,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z928 84),Z4056,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1716,Z2411⟩,⟨⟨(R u1 Z382 1),Z3707,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),(R Z4141 u48 48),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z552 u44 44),Z3880,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1347 u59 59),Z2011,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z701 7),(R Z3964 u48 48),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1525,Z2267,(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨Z189,Z3569,Z189,Z189⟩,⟨(R u84 Z993 84),Z4075,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1748,Z2434⟩,⟨⟨Z434,Z3742,Z434,Z434⟩,⟨(R u71 Z1153 71),Z4161,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1892,Z2712⟩,⟨⟨Z586,Z3907,Z586,Z586⟩,Z1404,(R u121 (R u105 Z2102 105) 121),(R Z2854 u120 120)⟩,⟨⟨(R u32 Z745 32),Z3984,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1544 32),(R u105 Z2309 105),Z3335⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3615,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,(R Z4105 u48 48),Z1037,Z1037⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨Z471,Z3787,Z471,Z471⟩,(R u57 Z1235 57),Z1926,(R u56 Z2755 56)⟩,⟨⟨(R Z628 u69 69),Z3925,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),(R u105 Z2152 105),(R u128 Z3096 128)⟩,⟨⟨(R u1 Z806 1),Z4002,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1584 u96 96),Z2356,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z884 84),Z4026,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u105 (R u65 Z1681 65) 105),Z2393⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3663,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4127,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1834,Z2606⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,(R Z1321 u122 122),(R u7 Z1978 7),(R Z2800 u120 120)⟩,⟨⟨(R u70 Z674 70),Z3950,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1493 32),Z2255,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3503,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z4061,Z935,Z935⟩,Z1725,Z2415⟩,⟨⟨(R u65 Z399 65),Z3713,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),(R Z4146 u48 48),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1860,Z2676⟩,⟨⟨Z562,Z3884,Z562,Z562⟩,(R (R Z1370 u89 89) u123 123),(R Z2033 u48 48),Z2818⟩,⟨⟨(R u71 Z714 71),Z3968,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1530 u96 96),Z2271,Z3317⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3575,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z1000 84),Z4080,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1754,(R u128 Z2471 128)⟩,⟨⟨Z443,Z3752,Z443,Z443⟩,Z1163,(R Z1903 u69 69),(R Z2724 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3911,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,(R u121 (R u105 Z2109 105) 121),(R u56 Z2862 56)⟩,⟨⟨Z772,Z3988,Z772,Z772⟩,Z1552,(R u105 Z2320 105),Z3351⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3623,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,(R Z4110 u60 60),Z1045,Z1045⟩,Z1796,Z2551⟩,⟨⟨Z480,Z3803,Z480,Z480⟩,Z1274,(R u70 Z1941 70),Z2759⟩,⟨⟨(R u6 Z635 6),Z3929,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,Z2188,Z3158⟩,⟨⟨(R u65 Z821 65),Z4006,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1601 32),Z2361,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3467,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4031,Z898,Z898⟩,Z1696,Z2398⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3671,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4132 u48 48),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1839,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z526,Z3868,Z526,Z526⟩,Z1330,(R u71 Z1993 71),(R Z2805 u120 120)⟩,⟨⟨Z682,Z3956,Z682,Z682⟩,Z1499,Z2259,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3521,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z4066,Z950,Z950⟩,Z1733,Z2420⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3719,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1132,Z4151,Z1132,Z1132⟩,(R Z1875 u5 5),(R u84 Z2683 84)⟩,⟨⟨Z575,Z3896,Z575,Z575⟩,(R (R Z1374 u89 89) u123 123),Z2048,Z2843⟩,⟨⟨(R u71 Z723 71),(R Z3974 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1535 32),Z2280,Z3321⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3583,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4084,Z1004,Z1004⟩,Z1769,Z2483⟩,⟨⟨Z453,Z3763,Z453,Z453⟩,(R u57 Z1220 57),(R u6 Z1912 6),Z2730⟩,⟨⟨Z612,Z3917,Z612,Z612⟩,(R u84 Z1421 84),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R Z790 u96 96),Z3994,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1573,Z2335,Z3372⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3639,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4114,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1803,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z490,Z3823,Z490,Z490⟩,(R Z1291 u58 58),(R u70 Z1950 70),(R u56 Z2766 56)⟩,⟨⟨(R u6 Z644 6),Z3935,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4012,Z845,Z845⟩,(R (R u32 Z1612 32) u64 64),Z2367,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z872 84),Z4018,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u1 Z1653 1),Z2374⟩,⟨⟨(R u71 Z310 71),Z3651,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),(R Z4120 u60 60),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1825 u44 44) u52 52),Z2586⟩,⟨⟨Z500,Z3830,Z500,Z500⟩,Z1306,(R u7 Z1965 7),Z2784⟩,⟨⟨(R u6 Z653 6),Z3941,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1484 32),(R u105 Z2207 105),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3489,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z921 u20 20),Z4053,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1707,(R Z2407 u48 48)⟩,⟨⟨(R u1 Z373 1),Z3690,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4138,Z1110,Z1110⟩,Z1847,Z2639⟩,⟨⟨Z548,Z3877,Z548,Z548⟩,(R Z1344 u59 59),(R u71 Z2003 71),(R u56 Z2810 56)⟩,⟨⟨(R u7 Z695 7),Z3961,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1514,Z2264,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3564,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z990 84),Z4071,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1744,Z2430⟩,⟨⟨Z428,Z3735,Z428,Z428⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,(R Z2694 u120 120)⟩,⟨⟨Z580,Z3902,Z580,Z580⟩,(R u32 Z1387 32),(R u121 (R u105 Z2096 105) 121),Z2849⟩,⟨⟨(R u71 Z732 71),Z3979,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1540 32),(R (R Z2301 u41 41) u61 61),Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3602,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z4102,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1780,(R u57 Z2499 57)⟩,⟨⟨Z466,Z3782,Z466,Z466⟩,(R u57 Z1231 57),(R u6 Z1921 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z622,Z3922,Z622,Z622⟩,(R Z1450 u61 61),(R u105 Z2147 105),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z800 1),(R Z3999 u48 48),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1581 u96 96),Z2348,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4023,Z878,Z878⟩,(R u65 Z1673 65),Z2380⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3656,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),(R Z4124 u48 48),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1829,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z510,Z3837,Z510,Z510⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1973 7),Z2788⟩,⟨⟨(R u70 Z668 70),Z3947,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1490,Z2250,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3498,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z929 84),Z4057,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1720,Z2412⟩,⟨⟨(R u1 Z385 1),Z3708,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),(R Z4142 u48 48),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1851,(R Z2645 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3881,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1348 u59 59),(R u56 Z2014 56),(R u56 Z2814 56)⟩,⟨⟨(R u7 Z704 7),Z3965,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1526,Z2268,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3570,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z995 84),Z4076,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1749,(R u128 Z2464 128)⟩,⟨⟨Z437,Z3746,Z437,Z437⟩,⟨(R u71 Z1155 71),(R Z4165 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1895,Z2713⟩,⟨⟨Z590,Z3908,Z590,Z590⟩,Z1405,(R u121 (R u105 Z2104 105) 121),(R Z2855 u120 120)⟩,⟨⟨(R u32 Z751 32),Z3985,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1547,Z2311,Z3337⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3616,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z4106,Z1039,Z1039⟩,Z1789,(R u57 Z2506 57)⟩,⟨⟨Z472,Z3789,Z472,Z472⟩,Z1237,(R u70 Z1935 70),(R u56 Z2756 56)⟩,⟨⟨(R Z631 u69 69),Z3926,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1454 u61 61),Z2158,(R u128 Z3097 128)⟩,⟨⟨(R u1 Z808 1),Z4003,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1585 u96 96),Z2357,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z886 84),Z4027,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u105 (R u65 Z1684 65) 105),Z2394⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3665,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),(R Z4129 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1836,Z2607⟩,⟨⟨Z521,Z3854,Z521,Z521⟩,Z1322,Z1979,(R Z2801 u120 120)⟩,⟨⟨(R u70 Z676 70),Z3951,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1494 32),Z2256,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3505,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z4062,Z937,Z937⟩,Z1727,Z2416⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3715,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1127 7),Z4147,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1866,(R u84 Z2677 84)⟩,⟨⟨Z563,Z3885,Z563,Z563⟩,(R (R Z1371 u89 89) u123 123),Z2038,Z2819⟩,⟨⟨(R u71 Z717 71),Z3969,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1531 u96 96),Z2273,Z3318⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3578,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z1001 84),Z4081,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1760,(R u128 Z2473 128)⟩,⟨⟨Z446,Z3754,Z446,Z446⟩,(R u56 (R u32 Z1172 32) 56),(R Z1904 u69 69),(R Z2725 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3912,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u84 Z1415 84),(R u105 Z2112 105),(R u56 Z2863 56)⟩,⟨⟨Z778,Z3991,Z778,Z778⟩,Z1553,(R Z2326 u125 125),Z3352⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3632,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4111,Z1048,Z1048⟩,Z1798,Z2560⟩,⟨⟨Z481,Z3805,Z481,Z481⟩,Z1275,(R u70 Z1944 70),Z2760⟩,⟨⟨(R u6 Z638 6),Z3930,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3178⟩,⟨⟨(R u65 Z824 65),(R Z4009 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1609 32) u64 64),Z2363,Z3408⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z4048,Z911,Z911⟩,Z1699,Z2399⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3672,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4133,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1840,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z527,Z3873,Z527,Z527⟩,Z1333,(R u71 Z1994 71),Z2806⟩,⟨⟨Z686,Z3957,Z686,Z686⟩,Z1500,Z2260,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z979 84),Z4067,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1736,Z2422⟩,⟨⟨Z421,Z3721,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),Z2687⟩,⟨⟨Z576,Z3897,Z576,Z576⟩,Z1375,(R Z2060 u120 120),Z2844⟩,⟨⟨(R u71 Z726 71),Z3975,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1536 32),Z2285,Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3589,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1006,Z4085,Z1006,Z1006⟩,Z1773,(R u57 Z2490 57)⟩,⟨⟨Z457,Z3775,Z457,Z457⟩,(R u57 Z1223 57),(R u6 Z1914 6),Z2736⟩,⟨⟨Z613,Z3918,Z613,Z613⟩,Z1428,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z791 u96 96),Z3995,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1575,Z2336,Z3373⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3641,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,(R Z4115 u48 48),Z1057,Z1057⟩,Z1812,(R Z2566 u58 58)⟩,⟨⟨Z493,Z3826,Z493,Z493⟩,(R Z1292 u58 58),(R u70 Z1951 70),(R u56 Z2767 56)⟩,⟨⟨(R u6 Z647 6),Z3936,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z854,Z4013,Z854,Z854⟩,(R (R u32 Z1613 32) u64 64),Z2368,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477276 ok2477276)
