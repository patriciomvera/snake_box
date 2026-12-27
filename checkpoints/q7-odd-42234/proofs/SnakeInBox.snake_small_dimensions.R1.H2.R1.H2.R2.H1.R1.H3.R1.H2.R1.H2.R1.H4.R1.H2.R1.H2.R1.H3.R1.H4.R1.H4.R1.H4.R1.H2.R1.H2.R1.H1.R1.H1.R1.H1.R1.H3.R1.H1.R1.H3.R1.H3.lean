import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2437946 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (lf 10846892702916925472774) (lf 9445602264933595545776) (lf 15772442819)) (node (node (lf 1433745) (lf 12886007872) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 120410282221763) (lf 68726792478821)) (node (node (lf 1302679) (lf 116559507521576) (lf 1302679) (lf 1302679)) (lf 12819308695) (lf 396363501956268052) (lf 1974385)) (node (node (lf 12819112095) (lf 128658296356966) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 139103053766861) (lf 3227907))) (node (node (node (lf 73733) (lf 57349) (lf 73733) (lf 73733)) (lf 97318121824393) (lf 46734412128323) (lf 129757741613220)) (node (node (lf 1450129) (lf 16912539772) (lf 1450129) (lf 1450129)) (lf 62126769446957) (lf 3984911095072614334532) (lf 130307900350637)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 122060287819926) (lf 811091)) (node (lf 12953329823) (lf 9298023808194401697964) (lf 14967070879) (lf 3260687))) (node (node (node (lf 1630343) (lf 12885426181) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 7822338331541218279556) (lf 843817)) (node (node (lf 29138736029715) (lf 14228267092) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 7449862223) (lf 69826572574827)) (node (node (lf 981871590655615122) (lf 125357211287616) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399019) (lf 14564270233) (lf 140754468831420)) (node (lf 11476983971) (lf 140200686117051) (lf 14967054497) (lf 3211553))) (node (node (node (lf 1417361) (lf 16912449541) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 114912455614661) (lf 495455339820105802)) (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (lf 270246767524986900) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 14832378013) (lf 126458065109076) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 122060489179290) (lf 140203706269886)) (node (lf 99517145063587) (lf 292768064666533936) (lf 7181475939) (lf 3277117)))) (node (node (node (node (lf 9518817198302440767492) (lf 3228003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745435815) (lf 9445602263833815416992) (lf 59930162520133)) (node (node (lf 1695879) (lf 14228185172) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 129206509461699) (lf 68727060930637)) (node (node (lf 3246879172297385738248) (lf 128654135607336) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 104465954128038) (lf 120960776315076) (lf 132507192107185)) (node (node (lf 14966579355) (lf 131957099724906) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 14832803997) (lf 3326211))) (node (node (node (lf 1122437) (lf 139269) (lf 1122437) (lf 1122437)) (lf 6789194545579406164104) (lf 55531042086981) (lf 131407143526567)) (node (node (lf 3422724115) (lf 10201735192) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 14027432133) (lf 132507057823949)) (node (node (lf 10404224882845128286226) (lf 109963645616186) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526453) (lf 48933972287513) (lf 1859763)) (node (lf 7084274890716363292816) (lf 9298023808193998979228) (lf 17114587343) (lf 3195157))) (node (node (node (lf 110512261243017) (lf 14227767301) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 13490512067) (lf 827433)) (node (node (lf 46731190542357) (lf 15302008932) (lf 46731190542357) (lf 46731190542357)) (lf 1482931) (lf 13893198023) (lf 69826438324327)) (node (node (lf 2214830101) (lf 138551351017536) (lf 2214830101) (lf 2214830101)) (lf 279256166205636650) (lf 51133398278219) (lf 1153060608667254972)) (node (lf 15235113123) (lf 140200686117039) (lf 17248788697) (lf 3178789))) (node (node (node (lf 1417373) (lf 139271) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 972891882211819716) (lf 495454789460115498)) (node (node (lf 7822230220957683957892) (lf 116558433779736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447603) (lf 16174948553) (lf 131407411994831)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 51133398294557) (lf 17249067249)) (node (lf 125906229436579) (lf 106115691421873) (lf 6913024067) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 127005338427555) (lf 13356277955) (lf 7315693605)) (node (node (lf 927837191354318982) (lf 15301927012) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 1053955576194228418) (lf 110016824881924623630630956)) (node (node (lf 88520954912905) (lf 102266661453876) (lf 88520954912905) (lf 88520954912905)) (lf 104465551376534) (lf 120960574849172) (lf 141303419347153)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138605) (lf 139103053717661) (lf 3195149))) (node (node (node (lf 1105927) (lf 10200743941) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 125907571876035) (lf 127008761233574)) (node (node (lf 3025491222364862709779) (lf 12080783412) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833321) (lf 15906480325) (lf 139104127590605)) (node (node (lf 120407194837147) (lf 126456320278586) (lf 120407194837147) (lf 120407194837147)) (lf 12953526425) (lf 14564368585) (lf 8389492796)) (node (lf 6644080675) (lf 69823350956079) (lf 140202699612367) (lf 3211543))) (node (node (node (lf 237585) (lf 15301640197) (lf 237585) (lf 237585)) (lf 1417261) (lf 15503794375) (lf 598057)) (node (node (lf 83418980732527781374738436) (lf 15704662122) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1532083) (lf 16040714439) (lf 69826438291503)) (node (node (lf 6241361941) (lf 125357748158536) (lf 6241361941) (lf 6241361941)) (lf 105015911276715) (lf 423388948615217178) (lf 8523595838)) (node (lf 55528894275619) (lf 17114325179) (lf 1153043565163249872) (lf 3162407))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 15906218149) (lf 972891882211803272) (lf 1071986469458493610)) (node (node (lf 1252017190627065862) (lf 128653061865496) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 103915996881045) (lf 5704933395) (lf 140203773452495)) (node (node (lf 6375612447) (lf 131956025983066) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 68725718556701) (lf 141304224686273)) (node (lf 125906229502117) (lf 106115691389089) (lf 106993846205060452603936802) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 15235342531) (lf 129757741859012)) (node (node (lf 401425) (lf 15704580202) (lf 401425) (lf 401425)) (lf 16040583343) (lf 7315497035) (lf 132507057873101)) (node (node (lf 7969822190145161576596) (lf 119858847760436) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4362543157) (lf 14899937478) (lf 1085498367919390896)) (node (lf 10625612834976808796176) (lf 139101174472861) (lf 69825364451359) (lf 3326221))) (node (node (node (lf 581639) (lf 12080021509) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 117111747322053) (lf 843877)) (node (node (lf 10403111059) (lf 12886089792) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 7449747535) (lf 9298226494919463764140)) (node (node (lf 120407194820755) (lf 139650460008506) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 14564270233) (lf 141304224653501)) (node (lf 11208532131) (lf 11732417495893935505438) (lf 14967087313) (lf 3195163))) (node (node (node (lf 630789) (lf 15704342533) (lf 630789) (lf 630789)) (lf 7315267629) (lf 15503843527) (lf 61030211084331)) (node (node (lf 99516339626131) (lf 16912621692) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 12396716465226540220432) (lf 132507192090831)) (node (node (lf 12684861595) (lf 138551887888456) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 122060556427466) (lf 140754603065566)) (node (lf 88255274378863047984037892) (lf 17114325151) (lf 1153043564894748832) (lf 3244331))) (node (node (node (lf 385055) (lf 12080701492) (lf 385055) (lf 385055)) (lf 3288719403) (lf 12175328513094859710530) (lf 62129722712165)) (node (node (lf 10671562903) (lf 98967321215016) (lf 10671562903) (lf 10671562903)) (lf 846776247694688404) (lf 51132995624981) (lf 8855513644349823500462)) (node (node (lf 6375596055) (lf 128658162139236) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 14832853197) (lf 3162371)) (node (lf 8412526040113757855876) (lf 106115557171377) (lf 15369789603) (lf 3195229))))) (node (node (node (node (node (lf 286727) (lf 3277151) (lf 286727) (lf 286727)) (lf 96218610196643) (lf 9445602264933595545760) (lf 15772442787)) (node (node (lf 1695889) (lf 13422362631) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 129206375243971) (lf 68726792478797)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (lf 12819259543) (lf 414377900465750036) (lf 508967238280806448)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 139103053766813) (lf 3252619))) (node (node (node (lf 172037) (lf 1105925) (lf 172037) (lf 172037)) (lf 101716705222821) (lf 55531042021443) (lf 1892455)) (node (node (lf 1712273) (lf 17046683655) (lf 1712273) (lf 1712273)) (lf 62126769446953) (lf 13758980293) (lf 139104127639757)) (node (node (lf 50031738724379) (lf 138550545711156) (lf 50031738724379) (lf 50031738724379)) (lf 4362543145) (lf 14899789974) (lf 811059)) (node (lf 10805813401) (lf 9298023808194401697948) (lf 1827023) (lf 3293455))) (node (node (node (lf 1122313) (lf 12885991488) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 8412634141899923931268) (lf 925797)) (node (node (lf 46730922074131) (lf 14630469649) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 14027448519) (lf 69826572574823)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 34638710399003) (lf 1794139) (lf 140754468700348)) (node (lf 12013854883) (lf 12953575599) (lf 17248805073) (lf 3244321))) (node (node (node (lf 1679505) (lf 16912523388) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 110514274869385) (lf 495455339820105770)) (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (lf 252230719546621972) (lf 16174948559) (lf 140203907735759)) (node (node (lf 12684861589) (lf 128657088397396) (lf 12684861589) (lf 12684861589)) (lf 68723839311931) (lf 1810525) (lf 141304359002353)) (node (lf 125905424130211) (lf 292768064666533920) (lf 6778806339) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 4765294659) (lf 59930162520101)) (node (node (lf 1433759) (lf 14630469639) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 3246879176145877778440) (lf 131952670539816) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 104465954128022) (lf 990910679573102740) (lf 141303419363537)) (node (node (lf 12819095703) (lf 138554169589866) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 16980353229) (lf 3350935))) (node (node (node (lf 1220741) (lf 1187845) (lf 1220741) (lf 1220741)) (lf 828759099802173604) (lf 97926681079912863791333380) (lf 131407143297191)) (node (node (lf 5570207763) (lf 11274616849) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 14832771277) (lf 132507057823917)) (node (node (lf 10404368998033204142098) (lf 116560715481146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622761) (lf 5973385241) (lf 1851570)) (node (lf 1335331) (lf 1564735) (lf 17114587295) (lf 3227925))) (node (node (node (lf 6198790635083801870468) (lf 14228168788) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 127007083520195) (lf 6778593321)) (node (node (lf 46732801155093) (lf 15435874321) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 14966972619) (lf 69826438324303)) (node (node (lf 4093911069) (lf 139650862661696) (lf 4093911069) (lf 4093911069)) (lf 279256166205636634) (lf 51133398278171) (lf 2089087)) (node (lf 8338730055520019054755) (lf 140200686117023) (lf 14832836769) (lf 3195173))) (node (node (node (lf 1679517) (lf 1187847) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 7969930299079227113608) (lf 131407411962027)) (node (node (lf 7822230220957885309060) (lf 119856968712216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996995749) (lf 8855378520966094717072) (lf 131407411994799)) (node (node (lf 2214846491) (lf 125358956118106) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 68725718605901) (lf 141304358904001)) (node (lf 99517413531813) (lf 106115691421857) (lf 6913024035) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (lf 15503515811) (lf 13624713411) (lf 130307497681093)) (node (node (lf 1187857) (lf 15435874311) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 101715631349909) (lf 105565196386356) (lf 101715631349909) (lf 101715631349909)) (lf 1515577) (lf 990910679573102740) (lf 132507057660081)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 9298154428528259072156) (lf 3244301))) (node (node (node (lf 73735) (lf 10201636888) (lf 73735) (lf 73735)) (lf 828759099802157192) (lf 117111747289283) (lf 130857387475110)) (node (node (lf 10134659219) (lf 12482723857) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 15906611405) (lf 139104127590573)) (node (node (lf 102814874558611) (lf 128655343566906) (lf 102814874558611) (lf 102814874558611)) (lf 12416524441) (lf 14564368537) (lf 8389361724)) (node (lf 2886000675) (lf 69823350956063) (lf 17114587343) (lf 3227927))) (node (node (node (lf 368657) (lf 15301910628) (lf 368657) (lf 368657)) (lf 3020251173) (lf 13893165251) (lf 1925227)) (node (node (lf 86321931657363) (lf 16107044881) (lf 86321931657363) (lf 86321931657363)) (lf 1466531) (lf 16040845519) (lf 110620845065368920025317422)) (node (node (lf 6241624093) (lf 126457259802696) (lf 6241624093) (lf 6241624093)) (lf 7010609527555859234970) (lf 414381199000682522) (lf 69826371108926)) (node (lf 29140078370853) (lf 140200551866543) (lf 999920078052524192) (lf 3227943))) (node (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 15906349229) (lf 1663051) (lf 1062978719843958954)) (node (node (lf 10268893331) (lf 131951596797976) (lf 10268893331) (lf 10268893331)) (lf 846777897163571364) (lf 6107586627) (lf 140203773452463)) (node (node (lf 4228112411) (lf 138553095848026) (lf 4228112411) (lf 4228112411)) (lf 68723839311925) (lf 12839352759550854397980) (lf 17249050817)) (node (lf 6641602578041397330052) (lf 141300197744825) (lf 15504023779) (lf 3178833)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 3288670247) (lf 1017924579749298371) (lf 129757741858980)) (node (node (lf 663569) (lf 16107044871) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 6241755205) (lf 132507057873069)) (node (node (lf 7969822186296669536392) (lf 125356405981236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638497305) (lf 122060287819926) (lf 9445818464107209818288)) (node (lf 106113677910173) (lf 139100905971885) (lf 1576312102422429726) (lf 3162383))) (node (node (node (lf 1122439) (lf 12080685108) (lf 1122439) (lf 1122439)) (lf 96218878664867) (lf 125907840344261) (lf 925799)) (node (node (lf 12013723795) (lf 13422362641) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497320592) (lf 6375989323) (lf 9298240007367613317292)) (node (node (lf 120409073901723) (lf 109964048269376) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 14564368585) (lf 141304224522429)) (node (lf 11476967587) (lf 12953575611) (lf 17248805085) (lf 3244315))) (node (node (node (lf 368669) (lf 15704563818) (lf 368669) (lf 368669)) (lf 4094009381) (lf 8486430125394151096454) (lf 59930565173323)) (node (node (lf 117108525670547) (lf 17046683665) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 12396716465226540187664) (lf 132507192090799)) (node (node (lf 14832345243) (lf 139651399532616) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 122060556427418) (lf 140754603065534)) (node (lf 88255274414894044026257412) (lf 9371810785588751483038) (lf 1153042465383121056) (lf 3309867))) (node (node (node (lf 647215) (lf 12482723847) (lf 647215) (lf 647215)) (lf 4228259887) (lf 12175328519692063694914) (lf 68727060930667)) (node (node (lf 1253527) (lf 102265856147496) (lf 1253527) (lf 1253527)) (lf 846777897163456660) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 6375858207) (lf 131956697071716) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 16980353243) (lf 3187075)) (node (lf 1368103) (lf 141300197728441) (lf 15772475619) (lf 3277149))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 11342766243) (lf 9445602264933595480224) (lf 8634112179769926238370)) (node (node (lf 1302663) (lf 13422878792) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 48932092846103) (lf 125355600674856) (lf 48932092846103) (lf 48932092846103)) (lf 12013854871) (lf 414379549934518292) (lf 141303419363565)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 14832804045) (lf 3260675))) (node (node (node (lf 303109) (lf 1089543) (lf 303109) (lf 303109)) (lf 97318121808009) (lf 46734412161093) (lf 495452590436827174)) (node (node (lf 1204243) (lf 17046757502) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 14832738507) (lf 139104127639725)) (node (node (lf 50031738740763) (lf 139650057355316) (lf 50031738740763) (lf 50031738740763)) (lf 4362543129) (lf 1777753) (lf 679987)) (node (lf 12953329821) (lf 9298023808194401632412) (lf 2089183) (lf 3326223))) (node (node (node (lf 40134926082057) (lf 13422362629) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 8412670172895966150788) (lf 7584129065)) (node (node (lf 46732801122323) (lf 14630920282) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 14966989007) (lf 69826572574799)) (node (node (lf 1946378261) (lf 128655746220096) (lf 1946378261) (lf 1946378261)) (lf 33539064487979) (lf 52233044189259) (lf 1153060608667254972)) (node (lf 15235080355) (lf 12953575583) (lf 14966988961) (lf 3277089))) (node (node (node (lf 1286277) (lf 17046683653) (lf 1286277) (lf 1286277)) (lf 12684992683) (lf 114912455614601) (lf 495455339819909162)) (node (node (lf 6641530511650192507012) (lf 105563317338136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 270245118056103956) (lf 14027432137) (lf 140203907735727)) (node (node (lf 14832345237) (lf 131955623329876) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 51133398294605) (lf 17249067261)) (node (lf 99517413499043) (lf 292768064398032928) (lf 6778806307) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (lf 15503532199) (lf 5570601027) (lf 55531981545509)) (node (node (lf 1695903) (lf 14630838362) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 129207314768067) (lf 68726792429645)) (node (node (lf 3246879176145877762056) (lf 138549740404776) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 101167016493206) (lf 120960776315028) (lf 141303419363505)) (node (node (lf 14966579351) (lf 139653681234026) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 16980353181) (lf 3178761))) (node (node (node (lf 1351813) (lf 1089553) (lf 1351813) (lf 1351813)) (lf 792726454291169416) (lf 97926681115941660810297348) (lf 130857387704518)) (node (node (lf 5570224147) (lf 11275477032) (lf 5570224147) (lf 5570224147)) (lf 132504104607919) (lf 15906513101) (lf 139104396091597)) (node (node (lf 87421711769747) (lf 119859250413626) (lf 87421711769747) (lf 87421711769747)) (lf 12416622745) (lf 5973286937) (lf 2072701)) (node (lf 2885984291) (lf 35738356244511) (lf 14967070927) (lf 3277077))) (node (node (node (lf 7379382255801213173892) (lf 14630469637) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 13893181639) (lf 925769)) (node (node (lf 46732801187861) (lf 15436226662) (lf 46732801187861) (lf 46732801187861)) (lf 12148170915) (lf 16040714443) (lf 69826438324271)) (node (node (lf 6241394717) (lf 116561655005256) (lf 6241394717) (lf 6241394717)) (lf 270248416591036442) (lf 423388948615282762) (lf 8523726942)) (node (lf 1351717) (lf 12819325103) (lf 14832771233) (lf 3227941))) (node (node (node (lf 1679533) (lf 1187975) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 936859236700815496) (lf 1071986469458690250)) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (lf 103915996995733) (lf 6107603027) (lf 140203773485263)) (node (node (lf 2214846487) (lf 126458467762266) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 68725718605853) (lf 17249067201)) (node (lf 125905692598437) (lf 141300197744829) (lf 7181459523) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 15503581351) (lf 15235326147) (lf 125909316706469)) (node (node (lf 139273) (lf 15436144742) (lf 139273) (lf 139273)) (lf 12819226791) (lf 5167996997) (lf 132507057873125)) (node (node (lf 6789122479188201341064) (lf 109963242962996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542185) (lf 14967054487) (lf 1153054011731837136)) (node (lf 35736342732825) (lf 139101174472885) (lf 1826911) (lf 3260685))) (node (node (node (lf 188423) (lf 11274616837) (lf 188423) (lf 188423)) (lf 1400875) (lf 125907840311491) (lf 1071983720075411622)) (node (node (lf 10403094675) (lf 12483436602) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 1695823) (lf 8855504637150434525356)) (node (node (lf 120409073885339) (lf 131953878499386) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703145) (lf 1777865) (lf 68726725247036)) (node (lf 6644129827) (lf 69823216705583) (lf 17114587295) (lf 3277079))) (node (node (node (lf 630801) (lf 15435874309) (lf 630801) (lf 630801)) (lf 7315234859) (lf 127007486173379) (lf 61030211084387)) (node (node (lf 99516071190675) (lf 16107315312) (lf 99516071190675) (lf 99516071190675)) (lf 1466515) (lf 1712209) (lf 132507192090855)) (node (node (lf 10805813403) (lf 128656283091016) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 423388398255423514) (lf 141304358887615)) (node (lf 55528894308389) (lf 140200551866527) (lf 1153043565163249824) (lf 3162411))) (node (node (node (lf 647185) (lf 11275395112) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 58829979623499) (lf 1071985919098699946)) (node (node (lf 10268893331) (lf 138548666662936) (lf 10268893331) (lf 10268893331)) (lf 846777897163571348) (lf 6107586579) (lf 9372026984762366017742)) (node (node (lf 6375596059) (lf 139652607492186) (lf 6375596059) (lf 6375596059)) (lf 68723839311917) (lf 12839492372788973043740) (lf 17248952513)) (node (lf 8412490009117514285188) (lf 106115691323553) (lf 15772459235) (lf 3342673)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670217) (lf 1613893) (lf 125909249589412)) (node (node (lf 1187977) (lf 16107233392) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 7315497029) (lf 139104127639781)) (node (node (lf 7969822190145161576584) (lf 126455917625396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639465) (lf 14899937430) (lf 1153054011731607728)) (node (lf 10805829789) (lf 139100905971869) (lf 1827035) (lf 3211535))) (node (node (node (lf 1237127) (lf 12482723845) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 125908377215173) (lf 7584145449)) (node (node (lf 801725406134829203) (lf 13422960712) (lf 801725406134829203) (lf 801725406134829203)) (lf 1466419) (lf 7449731147) (lf 1957999)) (node (node (lf 120409073868947) (lf 116561118134336) (lf 120409073868947) (lf 120409073868947)) (lf 864792845361676440) (lf 14564368537) (lf 139104127525053)) (node (lf 12013838499) (lf 106115691405487) (lf 14967087265) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 16107044869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234853) (lf 1646665) (lf 59930565173291)) (node (node (lf 117110136283283) (lf 17046839422) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834773) (lf 14027448525) (lf 140203907735783)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 999920078253801626) (lf 140754602934462)) (node (lf 88255274414894044227608580) (lf 1581121) (lf 1859683) (lf 3178801))) (node (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 120410416455883) (lf 62129722712141)) (node (node (lf 10671546515) (lf 105564391079976) (lf 10671546515) (lf 10671546515)) (lf 12819308723) (lf 414379549934633028) (lf 9372026984762097385646)) (node (node (lf 10805829787) (lf 138553766936676) (lf 10805829787) (lf 10805829787)) (lf 95507501207548606221221916) (lf 14832853149) (lf 3195139)) (node (lf 56627600613411) (lf 106115557105825) (lf 15504007363) (lf 3293533))))) (node (node (node (node (node (lf 548883) (lf 3195235) (lf 548883) (lf 548883)) (lf 127004935774371) (lf 9445602264933327044768) (lf 1876069)) (node (node (lf 1433735) (lf 14227767303) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 120410416439491) (lf 68727060930661)) (node (node (lf 3246879176145877778452) (lf 126455112319016) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12819161239) (lf 121510330671253) (lf 132507192107217)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 16980353237) (lf 3293443))) (node (node (node (lf 565253) (lf 1106053) (lf 565253) (lf 565253)) (lf 101716705222793) (lf 55531042054213) (lf 131407143526599)) (node (node (lf 1812111379) (lf 10200743953) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 15906480331) (lf 139104396091621)) (node (node (lf 50031738707987) (lf 105565599039546) (lf 50031738707987) (lf 50031738707987)) (lf 3825541145) (lf 5973385289) (lf 6577340466)) (node (lf 12953329817) (lf 9298010295745849426076) (lf 1826975) (lf 3178773))) (node (node (node (lf 79791760605864921497911300) (lf 13422862408) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167055019) (lf 1630279) (lf 827465)) (node (node (lf 29139004497941) (lf 15301640209) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 16040730831) (lf 69826572574767)) (node (node (lf 6241361947) (lf 131954281152576) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 52233044189211) (lf 139104060407996)) (node (lf 12013887651) (lf 17114341567) (lf 17248805025) (lf 3326241))) (node (node (node (lf 1417349) (lf 17046741118) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 119310502125705) (lf 486447590205374506)) (node (node (lf 7822122132367603810436) (lf 109961363914776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 270246767524872212) (lf 16174948557) (lf 140203773485287)) (node (node (lf 14832607389) (lf 138552693194836) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 68725718605909) (lf 141304359002305)) (node (lf 125905692565667) (lf 292766964886405152) (lf 7181492323) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (lf 11745419427) (lf 6644342851) (lf 7315693637)) (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 981897982156300482) (lf 68726792429613)) (node (node (lf 101715094462613) (lf 139649252048936) (lf 101715094462613) (lf 101715094462613)) (lf 104465954029718) (lf 118761551593620) (lf 132507191877809)) (node (node (lf 14966841503) (lf 138554572243056) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 139103053717709) (lf 3178765))) (node (node (node (lf 1613957) (lf 1187973) (lf 1613957) (lf 1613957)) (lf 828755251310133384) (lf 117111478853827) (lf 130857387704486)) (node (node (lf 5570256915) (lf 12080021521) (lf 5570256915) (lf 5570256915)) (lf 106114751766697) (lf 14832738501) (lf 139104396091565)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (lf 12953526441) (lf 1777877) (lf 8389492828)) (node (lf 3422855203) (lf 69823350956091) (lf 17114587355) (lf 3162391))) (node (node (node (lf 7379454313395251101828) (lf 14630821978) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064422562) (lf 127007486189767) (lf 925737)) (node (node (lf 83417800140907063963435012) (lf 15704342545) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170899) (lf 14966972615) (lf 69826438291535)) (node (node (lf 4093878293) (lf 119860189937736) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 423388948615282714) (lf 8523726910)) (node (lf 29139809902627) (lf 12819325087) (lf 17248755921) (lf 3309861))) (node (node (node (lf 918828892453732484) (lf 10200743943) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 972891882211819656) (lf 1071986469458690218)) (node (node (lf 17044108140563) (lf 126454038577176) (lf 17044108140563) (lf 17044108140563)) (lf 103916265447573) (lf 5704933443) (lf 140203773485231)) (node (node (lf 4228128799) (lf 128657491050586) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 68725718556749) (lf 17249050865)) (node (lf 125906229469349) (lf 106115691389105) (lf 7181459491) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 13624729795) (lf 130307497435301)) (node (node (lf 270353) (lf 15704342535) (lf 270353) (lf 270353)) (lf 16040452263) (lf 6241755211) (lf 139104396091627)) (node (node (lf 7969714099905612644488) (lf 116560312827956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 14966907031) (lf 1153054011731837104)) (node (lf 10625473221738958618640) (lf 139101174472877) (lf 69825364451407) (lf 3293453))) (node (node (node (lf 319495) (lf 11275378728) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 125908377182403) (lf 7584145509)) (node (node (lf 12013707411) (lf 12885426193) (lf 12013707411) (lf 12013707411)) (lf 7084346957107568115856) (lf 6376005711) (lf 9298240007368015970476)) (node (node (lf 102815008776339) (lf 138550948364346) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703129) (lf 1777817) (lf 141304224653533)) (node (lf 3615787041520735256611) (lf 69823216705567) (lf 14967087321) (lf 3162395))) (node (node (node (lf 237573) (lf 15436128358) (lf 237573) (lf 237573)) (lf 3288703013) (lf 15503777987) (lf 61030211084363)) (node (node (lf 117108257235091) (lf 16912449553) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 12396576851988690042896) (lf 140203907735787)) (node (node (lf 10537361557) (lf 131954818023496) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 121510733373595) (lf 141304358756543)) (node (lf 55528894341157) (lf 17114325167) (lf 1153043565163184288) (lf 3195179))) (node (node (node (lf 253959) (lf 12080021511) (lf 253959) (lf 253959)) (lf 1433647) (lf 58829979607107) (lf 1941613)) (node (node (lf 10671562903) (lf 139648178307096) (lf 10671562903) (lf 10671562903)) (lf 828761849185206420) (lf 1744981) (lf 9372026984762366017710)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (lf 68723839311901) (lf 14832853205) (lf 1157564759124345024)) (node (lf 8412526040113556504708) (lf 141300197744817) (lf 15369789635) (lf 3178845)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 46734143692867) (lf 1062975421309026468)) (node (node (lf 1319057) (lf 16912449543) (lf 1319057) (lf 1319057)) (lf 35737416605737) (lf 7315628109) (lf 130307900350669)) (node (node (lf 7969822190145161560200) (lf 128654940913716) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639449) (lf 14497136790) (lf 1153054011597390000)) (node (lf 10805829785) (lf 7084401006900703232156) (lf 17114587355) (lf 3244303))) (node (node (node (lf 1368199) (lf 12483338298) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 125908377247941) (lf 843849)) (node (node (lf 1220629) (lf 14227767313) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 6375989319) (lf 62129856929895)) (node (node (lf 837756402579759250) (lf 119859653066816) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 119311307448473) (lf 140754468831452)) (node (lf 15235063971) (lf 106115691405471) (lf 17248805081) (lf 3178785))) (node (node (node (lf 1286289) (lf 16107217008) (lf 1286289) (lf 1286289)) (lf 7315365933) (lf 3246987285079943315464) (lf 61030076801099)) (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 270246767524986916) (lf 14027448521) (lf 132507192058063)) (node (node (lf 12684894365) (lf 125358553464916) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 120960977551514) (lf 1153061708313116862)) (node (lf 95119098552483) (lf 35738356260897) (lf 6913040483) (lf 3211569))) (node (node (node (lf 1302673) (lf 12885426183) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 129206509478091) (lf 62129722712109)) (node (node (lf 1237139) (lf 109962437656616) (lf 1237139) (lf 1237139)) (lf 12819308711) (lf 414379549934632980) (lf 9372022478413690945710)) (node (node (lf 10805829783) (lf 139653278580836) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 139103053766869) (lf 3219847)) (node (lf 56628003282983) (lf 7121298999747529801888) (lf 15504007331) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p2437946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22d4551c3690e6526ce29788c08ef71dec4d94aa187560d7c2024a9f8d021cba54ec53511792a6e06584fe953319dc3974a9786e61cca54ac2bf1527032c17048178cf61cba1d1c07d0da61e8c402881687430e8c03483a0944b1dc45488a0f0d5a2892548c7430e8216445264a6589ce2992547c32f151b08341184a0f8732283a545c4ad09521862544c6e1042218ba543c32f06112a0e5418a858b161ac439f4a83945629fa540c1a50b1a175253fc73f0e8216345074a7d939e123a3f2c4590fc929ee259806f0b1a1ae253cc4af088129de22b862d0a461b8436f81010121294e370871c8b03294c35886b30b0129d642b885314df17cc30e4a6794a61abc35685818b0201bc1cc874294a71cfc3a083970b01294618d8a4b808a04322c1c17f031610122c0c5830b01288e1e3875c943f15042ec4a1b889e18b2508c5330a3d28362de81169403168c2e849fb88a2147a411c2050619208635e874e8a43168c22685208fcb1b7c31647838d7a1d3226cc587087a144a26ac8590d022142223c26f00dd0f7e2fd862c877301f41dc87a1102a1f920b6c1ef0c3504161d7875080b317d4395405781da041402b805910820c7c013802500462834171883d0e4a28bc280832f109205b441a4059863e0094011802105ce0b8c08683df1435015e02c884101da20e450e882b10460f141e1809105920ca41868057064e20d41068855088e299a25bc1ef08bf17d434a861a888f0fb4500405780b221040768839143a0f1c43283ab020a015c4148023004200044108751021a05e407881990f5e20743df416d8c8219444fd4059864a04140768023004201640b68a4b10c905b602c832510720b2408280ed004e008c0108001104204340c9816d01e21ecc3c1879f1422215450f88490a0a29444f585630a6a2134422859d09a90166076805910ca16943b4885d0c7629d442a4059864a20e4164810501da01644148027004600840008821021a05b407887af0f661dec3c187f30f3e284442a8a1f1092294429a85bf108a148c223845f096e29bc26c44b7896e294a50fca1f0a5e0eac28e83110b46288a508c2c914220eac185832b0c8220d2525c10d0326292a539c3351465292e50288490b4a009c011802114e6292a50cc335143129d6537852294e714d428288450ac6135629185d7088e135422f49fb93f62152538c2a907fd29be228864d10891e96165837f05e51e2e03e878b0f49292e5028a51109129161b4834a947f1c9428047e38822116a082c1050a4a14ac2968849108a28fc3f18a4a93d31aa403747e39056208c076851d13d2133c2d3809104ee05dc1d58841000220840788a1d0f6620e43c187e3141a0ee251fc0ed147e219429688450a5621242928a4501da20a4000882102ee0ec407887b30f0627a428e879f08a2165403e885514db1b3c3a64a239056208c10a8a23012129ae33b873094d310f430c4a679056007c31f863b0c722804422885d10a20e441c983e909c201bc532c6a90e3d29363568a4c94c70f1c50e4a2f877628ba530c20d0c5d297e16883d106ad29762d98a5b8de21d6252cc4510c59295e368874e940318fc31c8a0094ab0a540484a5389721d32528c9eb109a293e2ce851c949703b4525852514892936357806e949728fc4324a498d921892523c4390a111ede40e87b6948b1474521c5950ea129061658356947f14ac5028848947b1d44260874e8f3b01f4095879d0f73207c3dc4a3b85a20e141ab4a3987561d4251bc6c50e9928d61ca8329080528ce15a840694630e2c1ab4a2f85a20c2a516c3630e6510ce219850894571acc0374a01908a28044284a298b2a1d32513c4570a4528962c7873e93d7009c01189ea9447169c28e4a2185921caa50fc7510a5e165428e4a1d85920ca41854a058a5e2812508c82910421d443a784c11421286e392802700461404424852f0a3a16542d2875110c9286615a8408942f14bc28e4a15804a008c1734a138aee156a508c6d100f9283e1cb806e941b0afc505c02500460b8a504c2c906560c32503c76f0d4e1d02502c5a50a39280e361874e9403208c00f81ef05e61ca416782cd0c3a10c400e49ff8b5e148a4fec2d505a600723e9c81b0fa527ee42289f988a227a24fbc43d08e127d634e874093e7114431849f18bce1c9a4f7c6c90e9d27b6353876f0e7d27ae276850093d314c428f49e78dba1c724f2c3950e81278e15f836905bd2786257806e93bf13b439349cf894a273a4eec61d0c3612c4355806e93b7187430d84b10881274e26889d293b31bcc268809093af092433a49d58bc21a0433049d3853202424e8c5ff0039273e253873e939b17e439549cb8dc61d8c3ac49c9817e13fa4e3c1cd05bd27161ea85b50ec1270e1ab818f0ab5270609e855a937f031417049bd8bf61caa4ddc0c509fd16062c0806e93730e3c35149b785ae0b6400e49b58cde19d413984a700dd1e463ce877f80ba1dfc3c849b38ef200224d8c6010c060072352c00900ba1de440e878e8d471a94351806e8b63122c2d88558935f0b2c1bf8356935b1ca44ce49ab8d0e26a61b98730934f114428c49a5801201f43be881f0f39268e3ce807c93430ccc08e499f81f6147a4cec20d0c61266e0f7861c9333247431d8920932f258431d8964932b26544bb863b12f5265631c86431305) (q (ReplayFast.packedGroup 6 0x2c960c783da96470bdc179816301cd2c861e280f706152c7e49983631289276e4ed8b1d805e187258dc1e30c35295601f8a5496331b941e9875a962f0aac372871c962b00ac017850e96270f642da875c9623177c2f089808f3720743cd4b0f88261242586c02b02c62932585c02b005e1442584c2bf05bd2aee1e8831093fb0b4418841ab8dfa06aa4d8c531134d06ae0d582eb0b6e149428e80fb115214ac2bb88c08357236458485630e5e1ccc12f89b111aa0bac2db882f10da15dc2e487751182147428c88b901fe03ec54b88a9116227f422b845115da007445e88c90356109c34684fd157614124fec8cd0c7e18e445e88c9089227f2584c8d9136223542b1872f01460284583c6770e3d0c16182872a93fb20bc436801d13fa2732550caa10e9d2c1636186c1119a17ec4684aff80fe017c57f4b038e5627f6417886d13f92bfe16a813e936326c4578c5350c9a22f2576c5f314412b863738758936f0eec20249b18b6e20bc43685630dfa236428e80ff136222c41648817136e23424d8c51d01fe2364417886d102e2a8c46888b513622b56168872a957f1af4337473b905e21b455f872a8dfb15ec175435387561d3a175c5b70146027c02f806305d60d4c2c985d90ede2bfc3b9873b0e6e235446e88b9160a1d3c04180630d861bf458388cc86a7161c1a949b793621caa3c7c8cd0d92234237ec6bd15c119ae103862e86a716dc1758353119223642b180a3013e1764462886b012620ac57788d50eea1da445c88dd152e1cbc3998a2d11621a3c346868106be0ddc45a805d11a20b2c3c7881d160a1e6c3a787510982166403e86d115d90d4e17585b70146027c2b186fd11b2176433582eb0dfa017c03185930ac616dc1a988d910da020c28c89b715aa116a4dbc41908221cbc33b861886a7028c04f85d911b2146428e8457136e0d4c45849b78a32115c051809f0bb220bc4368a97154622e445a8775136e235402c8af086a717cc46c80a301420204030882f10da2c0c3ba88b9145a1cbc39988b50cee0d7c16580590e32186c35e81e90e9e007412683ab01720d4a581c74b0eee20bc436832901fe0b2400e821303d20c24572c3ed05e519ae46e876d0cd622e451688b493cf0eac1d78ae48dfb0bac2db80a3013e1bf44f388d48dfb0bac2db80a3013e2bfc58187370e761bf417585b711ba1dcc45c8b090e9e2c161d58b049613020c03186c10d86234446685f50cda2c1e24784570a312c1603f805f075e22d41688357028202e428e4b0385d616dc580c0a3013e176256ac0a3013a27da37ecad516020bac2db80a3013e1bf439b85d89603020404185f50be61be237ec2eb118a028c04e85630dfa23342c388c109da186420e8b01117a11442374b018a4e13f237ecad505d616dc051809f0102020c31186fd15ff1d942ec4add859e1caa56ac2eb0b6e028c04f89e78ede1762175c8c500be018c29785350b262b742e485630a4a14bc4608535117a14dc45484ed15aa23244f382ea959317cc4cd42eb89da020404188dd15921bec34e85f5153622c41758afd883a13f2564c6a70e822a6c4588395071622e456488b495f70ebc3a74add917a193456e88d485d71d0430f82eb0e552b562928ad495f30afc170479f8f3e01f257bc5ef0e4d2bd6364874c93cf18fc32688cd13ce23523b3c767144519ae33583c11172158c46c876911aa2bbc4648817152e23444588af38bea2a96165872a8cd71da433549d18ac61cba335caa50b6e020403f806100be1d84579835506ae27440a080170cd61caa4e8c13d13a21caa579c563059622c43b2876d11b22a5c45c4af1902e23424e8c083010221b441789d113621be2552c73b11b20d7c2b187328cd719ac12645bb81c2047a2dbcaa511aa16942db88d911ba16542b180a301421d3439786bd0cee16ec38d4aef8d0e1cba552c5a50b6e236446e85950ac62bbc16482d1154a22c2577c74d15a61b0c4688aed937a23322dbc5870b6d275e30189d695d7027c04e8313064a22a407d853302392ba607d8a108b6f16942db4ae78f061c6a572c8b515c70b441ab4add8146028438e87370e3128c606582e28e7b075416f45b791ba167446288c109da16dc51888b10e7a22e42b18add153622a256ec09f013a03ec198811c953714ac54d473d8b3a231446084ed0b762b742ca8563014602842a7854d0e9a1d4409084730d7a0eac1d788b505a20d5c39e871b11aa2b8636186c1119a23442fd866c9463167446288c10b762b742b188dd0b2a13b45184adf81f60472518c54f0ea204841d58a30946b017c41780fb01fe039a518c2c9013e28d445c8751075e28c445a4add80c6017c2ce859295b70d841a549d190da20bc2fe89d095b3233456bc63911912b5621384fc95a71b043a64ad1842618d2567c2130c612b362bd8742959713b427f4ac9814602841d7874f0d7a1dbc38d4ac78c0a1caa562c32908110b1e163872695871dbc3a44ac18d021cc254ec64715392afe16682cf00392af602f882f05e60bec16780e6957713bc435882b0126030c06486a4957306540638106956f0eac188477d903e1df2555c0a3013a2aaa3c8c79100f92ad639888d895670afc4ef4ab18d0226a2557c0c705c12ab618c82bf06c20b7a4f3c0a301421d8c4f34aab88a211b2554c78f00b92a9e1af8732954b) (ReplayFast.packedGroup 6 0x2fa42c08beb8d3a1a9c4688ad311a92fa62bf8b0b119229fc533897915a625ea5f3c1d516112e8e2bf87430e7e09cc58588b9073e2cc40ac81630abe14442658b0f0d3a1a5c5d18940976315fc58588ad166216543a883af11fa29fc5338bb112111e76141879c96631d0c598873e97cb132c5874be38b32165c4d285ef0efa2f8c4d14bb989da13f42a7854d0ea21d340928495097a2ee25f1c3b50d9a1d3a5f0c6d50c592f7e18e8bc5857e2f125e8c66d17a21d125eec4ef09e21dea5edc0fb02312f6627a878097a311cc5e84bd7908622e44a287410e8616443514bd59196224c3c84bd38ca225425e8c5630aa12f3e2998bcd81f614724d2c5ed03ff13cc39341fd83fe07f44d24bcb839a2ab25e4c61d0c3209c40f942a385460f825decbbd12752f1e07d830a978b0d945e1c1d305bd2f0627a84f3024a26925dfc2a3062a0f825dec955108e22f453f4bbb876e2ee61da8790976f1ca41854bb58bc21c9a5d9c1270d492ec6569890a94ff2eb42c8858f0d4629fa462c8c5002a00440098804801310ac00487ec975f0afc3934bad8e7e1d0c1cc86a297570b4c10b4ba997520c8c18c88f8975323f418e89128e7b0d8439e4ba78b6616d400a4ba5898a133c2374ba391fa19144a34ba1849226d25cfc0e307260bd25cec293052e072a108c2110c692e6e1248b690cdd2e66020803d0a3d2e5e4c6868112fd2e5635f866094ef29dc4c4868112f52c760168b1c9727180c5c8c2cd0e552e3e300872a966b17f43164a83813a013a53bc67b0d0e25e251dc02f086e2262452c50f02ca1422450c0ff0615227615c826d04c219ba44cc03d007e0c3a44ac041007e18d2448c66d110a1aea440c1bb110122360ea89e291130bdc17a826f03e91cf615f83150e79221633682670ce9220613181f290fb17f453b48798ee62a0a00ec85f003921d6425887890e3210c43a486d90c621c2417c86710d9207e42d881e903b211c40e481b9076206a40ac8331029203642b880c9017214c4054809906e2022403c83f100d20164278804904f0eec51d4091905e02423f3c82f0fcd00ee014803a80632094018404f8052013a025c02900950136014804c808f025401980468123209c0484015802a0242009c013012100460088090803b227400e48799112007243ac881003921c6450801c90db229400e481f9132007240ec8850039206e43c801c902b21c400e480d912a0072405c8910039202643a801c900f21f400e4805911a00723f3c86d0039021e043801c810b021400e40418082007201fc03f003900ee01d801c806300c400e40898112007201ec03d003901763f3805c80131f9c00447c78fce1f1a03ec80500f91e1e40287868ffb20143fe4795902a1e523c4c8150f111e1640a87848f43206c3d0478190361e023e6c81b0f991ece40d87b28f57206c3d545f1903e17c23fcc81f10191fbe40f87f88faf207c3f747d5903e1f5a3e5c81f0f951ea640f87a88fa320743ea47af903a1f423d1c81d0f5d17c640385f08f4320242f84799901617c203ec7a300f91e563d0807c80bb1e6402e47938f2601723c4c79500b900263c480088f0f1e1c00447858f0a00223c0c781001129de00a8a7694cf1dc45334779804a1de255cc317157129262f38a48965f01045974b2185a62cd2544c33116412a062ff8a8893b31dcc54044d780822762152c0990549066604b8198832f025c0cb40d1804603420edc02503b5077601281dc83b300940ec40f1806a03c2100c037040110ae013842a885b009c216409b8136135a26dc09b09b5011e0108046819f008c0674b49866a2d223f1c0410fc529e60178a7888b7010422d404f8076013a275c0a309d5039601580e481cf00ac07340e9805603a215cc0a105710ade05082b68353027c0d4404b8076012a026c03b0099274e02089d2888300bc22040eb805603aa15dc0a1057507e601681f8842f00fc10b4445805e1112221c02f088507de01681f683eb00b40fa41f3805a07ca5a8c02b16a12c3e2518b0e8ef3177c2f485eb001207643bc881d0f912e361688b36971701b41d44b89809204725c3c6c10e9d2e1622c8634970706942044b8189a6131438e4b7f8e2e131c38f4b3d87762cf25bec04908dd2dee0d0840496f314d42374b778092047a5bac4d309a2148a5b9c1ed04652dc60aa840296df10c420d4b6d887618825b5c18906ad2da634c869b00dd2d9e35187408f371e6c03e4b6584ce09325a0cb4108012d8e1bd873296c3031c1bd82e096bf0dec3998b5d82a20b823cbc05d100a1e5a5adc1650ba52d6633d873096af1c5c256871c96ab06942024b53856a2cea3bec77d00111fae40287ea8fd3207c3f44b51816a055c07441c3838607041aa4b4f8dce1d825a6c6bd14512d2e2188618969307bc3d24b478eda2d162d2875c968716bc3b04b4186be1cc259ec32f05a20c241068961167a2cfe31f894c967b2224460832f05a20c241048a2f02020244425820501fe0074229820d12c2265c31c84e112be10c429a84688913122420d4b3b8eea13a438e4b39887618624dac35d06aa05644da49e98d5627a259bc20d06112cd61098310966701ac03486b49663156c2ac827302b2273c0374acf8bfe2b3a597c3cf13a52cb62c8858f00dd2cae2c5858d00dd2ca61fd83ed06112c9e035806d073d))) (q (q (ReplayFast.packedGroup 6 0x127c18e8b5d076e0ed45dd8597182630a2655c07d0c9e0da444d885d11a60c745f38bdf15461cc43a8874d16ba127c5dd87970d9620443494ca9876a0edc5ef8c371826159c5dc4ca7954631d465345f1881e17c2653c5710ade2eea652c56b0ada2eea651c127024603425edc1a706622f6a650c31d06d20afc17080bf193f143464ec5631545326e0d385d4992f0c5c5494c9584e60e7a647c5770a19300e0658c02959b323c566896e991f2eb43a1857b109d313e4298bad12f130f62c6874283af17542ed84c509d501f615f807d121a22ac439890b191e23f41d783610ea232243a78a3d0d7a1b043618909120e17ec0eb89050d3a313c33741d786c20afc5568349069607440eb81751879323e03e890b191e193447f4c8f80fa24343b98837115a0afc64b85950a6a276464689031936241464a890109da323c5da8908992b1dcc2c385d5034e325264dc53513b220dc4568878992f242c64b8c9b0e992eb65d6858d191d326e29a8773106e22b435e86c3120e11442fd8635042a084c64c89d9191d32662d385a317e1325e569890880fb01f432781b4992b14bc4ec83df0a3a324e07f80e49923027c05181ab0bad32261da86c70e9d28ae3588a2a990f23a4580c1a70662100a2c0cb0112de216c2c04c7b82ba176a580cc7b0bea1a74016802f0c3d16de2db8b008a2700ac017884b0b0e144a2dbc09f014616dc2ed43df8b0e14320dac65112ad01f603e831d036a263c6448948836b06d43278c8680fb01f432783de991f2eb45b38397165532362bd8b30816313b415f80c5024e02c25bdcbbb08ea154a42fc5870e850f7e2ca898f16f614d44ec885f11aa21e203ec07d0c9e0f7a63dc9f507330e6443c4bfb8a76161c60e8a7f17f62f9a53fc97910a6232453f43df931e1d4442f88d507560f7c47981a70a820cc42018397141e2cac27285da98f317cc52c43df8e9a0c745578bc511a6217444d82bf07be30cc5dd8c7912ca032c29582e3039e13bc27884fe98f313645bdc64912f50f7e35e83ab063a217c46a84b50d9e1b2c4c1898918aa11442fd897b0c6a2f9c10a821306be22745bd8bf080fb31ec63c807d07bd322e2128c838aca13f262ec537179901f6327831d057e226c42e88d3128e0ebc1b08bc5155a0b841a58349147a1d3c0e78175014e0514141807d0f2a268c3be87db0f7a08e44d2812a87bf0c746438c89108622e464188e50ea21d3456983ab0d7a1b0c4a2894307be14dc07d845718ba0c4410a851d0b4e3012644c3af0545320e08288b710fe24ec3a8874d076e0ed436287950f6a1f146414c87820a251a642c8f515bf069c198853715bd320e18e852d155e06646264c7b98f631e43bb81b58c9e06d2151c3610545136629a8587183906d615f889b11a6251c18e83af06c21364170834b069228f43a783e3029205d414181b489b30c744a3836117ce25ec15f82e118c602fc4b2853b09b13206065850098ff14ec63ec5771839269e29a89a698f71d441d78c790c9e251a63cc7730c9e263a63bc36d0e65310e1698c4298eb0dac639c68b0e6131c612e873098df1a143984c6d8a722f32182c4510be618c4182852298ab17ec34e8c550cdd31ae2848c698826128c2214bfd85c614140e68bfc98cf13b427e4c6589f21e4c39385ed0f01311e29885088e0714c460e41b5988e065a02bc1b500ad026e04d8702947717d428685090e56035c1698a3a98c70c6c5494c618fc6143a62fc023004a0b9262ec2d505a621c260ac31b155e30525dfc361177d316e2648490989331242ac4c59887a315e34a861898ab220430d4c538be61a9c30d4c518c061caa627c235069131360228a510216030407849cd85a62732625c54f092e15525f6c0bf05c607340ea8bed12f931260c4855e988f1e543e24c45842a18d2621c20f061131060ab80b501c92d7615f8b5c8f3b0afc170834b069203140ba879c90071e54401859a96bb0d9c5ae4c3f893e1dfa61ec9a30faa08e261dc1cf05c530e634e861e955f0afc1b38aae986f0c745fa4c3586d61cc412a834898670edc1da89a2986322c400880150026206a617c369057e2a8c1a585470ea130b62b38aa282ef05dc0b7810a985715cc3c487fa9853127c2b987ff178a0172613c013101130962998a1098470acc38f4a1181f60c2c508830f05a60b542848411007d015e32e82388043008c01080570211308621e8620823703ec08d4c1f8ca222ea60ec43d0a11306e5848bc51833073c3524c17886e142260acbc50efd304e18e82bf06d22a8c3988bdf16122fd4170849f039e031427c8aa90f261e0439387b70fa217b40958239069910863cd84211345304649086c31239108655484210ef9303e2f285e30ef913c624d850089df13bc278877c981b17d430d4c0b8382092a57ec56315f9302616982d5105d301e07d89fb8a7227ea602c21308b22fc2601c4270a013006207872697ff13fc2828bdd08522aa24ddc4f113751086277842109f92ff620e861e97f70d7c3a14bf98d86250a5fbc9450d82251a5fac2bf06ce03341704bf3830610125f8c015002200fa5f6c6bd10c61b245f6898501b617cc317861d042610dc01f4bef8bea1a8430f4bed91b2218c56986c9131e26144f48be98be6186a5d8c4570c692e8e5d8857f0e860d7c39f8b0b067e1d441d78ba317ce) (ReplayFast.packedGroup 6 0x176c08f84e9009d0d9615f831d06be2a4c5f383af06ca1dbc2db894110a623b41cb84f5034e2cac289c4e70bb50d963b785b7057e0c741af8a93075e0cfc35389ed0b1615ec0b384f5127e0e7c276826504de0d9439389450bba2fbc339866f099a104c53e44f5941e00a4015883309df069c198811e836f0c741d783ab057e06dc5f38a9309b61dbc503836792822c0447643658e4e0b7c2f381cd03fb2fa44a141b7863a0ebc1db83ab057e0d9c1b2864903fa227c430897d09b614ac06582e3039e13c42b181b689372eec619849b09de1402278c0cb0a5626ec27f84ef0f6106de1d583af09b6032c15f82e3039e07344a4877511b2218c0db8be9130a13c43a685950ba21754274819314a22562278c86111ae227c15f86c90d9e262c5dd8c330bea13bc2788bfc8687190430d85f3130906de3ba81b713d107f632481fc836f06940db41fd8ede16dc1a1836506ce0ebc0fe8595140e2504428888f10a6231c6278a6713b229344b5874909da165c2b18b7a89730acc20241fd8ede0d0c1d783ab0e86158c2bd839912d61a9c0fe439989da153a0fec93f109e144a056c3af00fa0c74056859503fa259c460884b127a2764526839917ce21e44af439992ce0d7c1cc447b8c92257a1ccc76f075e24f442588c107561d2459582b3080a173438f41fd863a0ebc0fe8be709ea25f446b889f0b2a0c741d783b5076e0afc17080bf191e25cc2cb87950f6a1f145e7850f11ea10f45578959033214b462641fd875e0eac324835f03fa23644be847b09b502b61d7807d015a20b404988d7117e289445b40ad863a0ebc1d5807d015a2f9c25c89671182212c49e895f0d4e0e64289c76f0e922cac15984050b9a2b9a25cc31d17ce0ebc1d5807d067e12e427a886312921dd428988f5034e0cc4203826b074e16245084513863a2f9c4be88d908f7040c23d44f58ede161c28985b70e7e2894353894089730ebc1d584b903fa136e4a488f50eea2c0225cc103063a2f9c0fe88d912fa11ee025847b0ca22562250c2b30e3511ee27489f6815b0afc1af847b015a0c74505447b913e221c0fec76f10bd06de20287130bb502b61d583af06be02b4250874d06860d941b3831d057e06dc0fe8c3317761ea462584f509e6034461d877c83fb0c7436584bd0aa2158c0fe81d505c610b605f850c83fb07f422e8a83085a1dbc5eb87490d4e29fa0dbc3ab075e0d7c05684a10e9a0c7415f81b7106a12e43248caf08f62fb225cc3b5076e1e2c40c874d0e02190436944a192ce23a449e876f160106de3a6835f063a0ebc15f86cb0b0206dc0ea82e3017e17c44a48bdb11e906de1d78581036e11742f88a83085b32144a441fd8f321dbc5eb8bbd183a29fa0dbc581106a10b2056c74d06820d0c1b28367076a0edc38082bf015a12846198bbb0f162064625872109ea13cc3be81cf036e07f436984750cce127c2a844a18e9a1af41a1835f075e0edc36786cb097a15542a884f509e6158c25080bf0a1a259c4b089630ede1a5c2fd8bd089430d9c1af831d057e0b8c0e781d50efa1ec429684a112ce25844b18c5512bd12863cc831d0ede2f5c5fd8bbc815b1d341b2836706be0ebc1da83b70b0212e46198bbb0f161e543f487d70fde1fe43fa87b50f8a15d40cc87a10b0220d43a6836506be0c741db8701057e0b8c0ea80ad0a5a10b6216847b8ede1d245d186a712d510b64b9897d18fa2562056c2e303aa294408384db01e2001c056842d0e4e11ec32a865f094111ee348847b094112e62c0835f09721e8605f8cae8b03259c460884b12ba1dbc2ce8c8c89731b2c1af831d075e1c0415f82e303aa160441a84b90a5a17c43ccc97d183a25622f8c76f0b6e2b345eb44b9897a12e436586cf063a0ebc1db82bf0ca21e642f887268b03259c460893d12be1dbc2c04799906a1ffa2f8c2bf05c607540e7836506ce17c400387990f421fac3fe8797101e10b43e345f1857e0b8c0ea81cf06ce1ec42f887a28fff0afc17181d506ca0d9c284841d0f4602b408381990f821fbc3fc8c150f8f15d43e347a3857e0b8c0ea836506ce1e8c2ba87b10ff230543e3c69109411ec63d887c119691e8e3fb87ff0f461f1c65ac0f10332041a657c835191e25cc51bc76f0e8520d62c3857712e501f603e8811121628dc41a4ca784a60d2241acca70ea221cc41a88ab06d20afc5518c750ade15c43bf834b191228f40ba89a284a706b41298238994f20d44558caf0ea128ee12981d8946f28dc65a8ca70a5e24041b482bf05c2032c51d4cb58b2a242c65a831f179a237a65cc643120932d665a8595075e0edc41a88ab154631d42b785710efe1f045e6851d0332237c076852b0196041a65ac873106a22ac1b48aa30e6231d43448b5d196128de4858873106a22ac51b8cb5194f0c7c51dc53711bd28de4858a3b10e622ac41a8a37194d32de0d881d8947724044858cb7063e237c189836915461cc4343867b120a24242b183ab147532de4398835115632d61b48aa30e6231d43a686890d8a2d745dd4caf86d20afc551873118ea32bc1a58689028e30aa659c0cb021132c66158597177532ae0ba82831345204603e8cab0c9e2042657c369057e2a8c2a3834a90230da415f889b10ba234c18e8be717be2a8c3988b5d093e1e5c4088693195a19661a486590e9d32b655183690e62)) (q (ReplayFast.packedGroup 6 0x206c40a84db01962aa417181d117ba1c9c30685008f8f13ec171479985d2003c006800b01221cfc3538853065e182632488088bcb003c006800b005e00ac01485250a1e212c293852b103a20cc274846b034e045c28b85d885d3158c007800d0016179442982e910da1cbc340881f001e003400587290c72191c42b881d0a8f1b5452c44218e4e182427e42e9801e003400580910626108442582bd0f321d041af82e910360cc42a347998ac6003c006800b0bca214c15e869710b6178439384ed0af620122f2c729005e003c006800b005a187c33b86a70e5e21b2210c52f16290246007800d00161ca4017802b005a0b2440d842110ea2c5428885630122219c2f288710f3221b43978733154619dc1af88070c3e214c340881f0f8e0eac1a88abf0e9d1f1e2e584028f330034007800b08421e6443a45e5801e0034005802f005614442b18a970f3221b2048c5e507b202443c5c6e30b661d62210c78b08411ec6353873110d91e8e0d384088e9300a401687488f171ca4014802d163a214c324878a8843003c006800b0592206c421842106c21e86168880681230f5c048479d8b52272a210c00d0016003c164881b10860c6415e84210a8f2a4c40a4421801a002c00782c91036210c2108867063214dc4218b4507561e82210c319057a2a4c41982d1107e0a0c292811a85070ebc18c82bd105a209400f82e105be2fd41a4834b0e9e1d4451e83e1018a06b412b828302ea1e742a384208f4300ac014811f03260f8a3ccc02f0056161c288478b906e1d2615a82328bcb1d6c3ae86e50dc616d404845e38bc617943bd411b805600a408d4721859220ea369c2850f211b3e21484230d491a7e33b86870c3e214a348c52f0a191996350869f00dd197e1cd839d00dd19563a0873f07360e744f044478e821cfc30d8167088d17c6133835a8b030d5c132835c84ff09fc0d982368aeb29041ad829116c9155639182de8307060c0d4455187a20d52278c5fb17c1136e1bc83a18d1e1cc2175c5e505821c9a0bdc0390efe05ea0fec5b30de21d820bdc4bf02f6268a0dbc0c105860b82056c439188d013e056807d03fa013c0db852506d213d45ef8851111e231c6568ca90aa20baa0dbc33f0e5a0e843ba81b68937004c00a803c836f0da41da83b7057e2a8c62f81b705d615d42b385410ca222ec4418c1285d714dc29788e8836f0da43988677057e317c5ef831d15260bac274853b0e2a22fc44386bd195a1d32027c1b700fa0cfc056872d03fa0e843ba85b706d20eac24d804f0aa9126e0db80ad09e2136a0dbc1b700fa0cfc056872d03fa0e843ba83ab09362a0c32888e70662069c203811f04d6058c1d3449b867e1cb42c083a0836f02b41b482bf06362a4c0db43678b2e29b20dbc33f015a1cb40fe83a105d601f43ba85b70206012c1b4807d15461cc42b18677036d07f6056836900fa0afc0fe836718c60ebc1da83b7075615d42a0849a8aeb2a8c2b382bf06d2317c43788a718250d9e0fe80ad06d20ebc1d5807d0aea13c427a89410eea0d9a2bac1fd0aea0ebc1d5807d0be2126e328893b0eea126a2f8c0ad075e0ed41db85f1185a210443f88b7182517c6056858180fa1dd42db84e906d22a8c39885630cee176c0d3804b036d15d60fe80ad09e30da41a0c2bf18c507f6056836900fa07f41a085510aaa14f418e84f08aab13d4476455186d20c6c29784f086830ebc1a0893d0a7a14ec17588e486830eac3ba83410a5e321a1a0c5510a6a0d022a8c53b05d5153e36a862e85d70c6c1b482bf17be2a8c3988c5f155e278c33b849f039a2fa432888bb1106254c5dd8cb114d907f60568369075e0bac18e88b710fe21045f3894115461cc44f18bc516ba30a46528677039a32b453681fc85d701f43ba80ad06d20ebc1d582eb09b60d9c27ac31d17cd136e0568c9d06d20c6c26d84f197ce257a26dc2bf09b50bae03e8775015a0eac1758ca1190d136e21682e089372c04473436589c628020dbc7750b6e13a423785db0e3e1c540db84d103420ab4159801303e50bae03e87750b6e040c025831b015a0da415f89e305c2073405f82eb193e0d06328894c85d71dd4274846f14d606de5f4871f0e2a186c15684d10bea1bfa056c07d057e02b40db835f05d60c742978967152614dc47a42eb86be0afc18e8be705c20d0406582eb0a6e23b2175c31d057e0d7c29282e10682032c1d782eb0a6e2392175c6a7063a0afc1af82e1018a30dc16f81cf14162f7c3b783b5076e0e5c39f85630af60bac5958825105a213c5dc859708410d061af831d17ce0d04297895e86830ebc1a089ec8687165c3a643418b0e162c2bd82eb1096283c49e41b78a4a0ebc1db83ab057e06dc44f88d710c2136c18e8bdf155e14bc4b380cb15261924171834112fa073c278849b06ca07341a143658cee1a5427a898a836f0d940db44f58d961d3425d866486cb0ebc2928bdf186e0c7415f8a0b0ede0eac51b85630b9615ec2c682eb13760d9449f8843116e21fc2768bb916ce1c9c5f1894486cb15ec17585630ede10141598b2b109e2c042768a9b106506de3b783af036e210c45c8a91127906de3b783ab146e161c2e5857b05d6212c20282b3165502b603e80ad075e0eac15f833f063a06dc1af8a9306ca23644a488f50eea013e0d38331080e09ac1d3816702c6) (ReplayFast.packedGroup 6 0x1c9a5e1cbc30b1a2c74512838d0e812f0e3a1873f071e28925dec4e90a7617425ddc52f0a312ee6105862e976b1dc415a871e975b1d3c51e816f04fa268a5d1c0e105e92e8627487750bb52e6e02e88130d252e6630585548cab2e3c3f3400b8016195232fc00b0cbd2e360058c988937002c24d4a2b801628aa332c00b0cc92d9e0058b66888f002c2234b3180162cc25bdc00b18492da60058c04968f002c5f84b2d80162e6a595c00b1741021e0058086810b002c042403d801600f244cc00b113102260058088807f002c01f40418016010244ac00b11292c8e0058b2c93d3002c4f44b1d80162caa4dac00b13692c560058b689523002c5914a7b80162a42526c00b14f528960058a4c941f002c5124879801621e24eec00b141d26e600589dc80df002c03746a380161a8a176c00b137100360058729007e0104176880b0c620032585c4b108850bb617685bf80162e62176c5870d22002c2c382ed07f61f9c51581630b7e1d0a1fdc00b007a010429142ed8b0e1d1c39f83fb10e20bb4348481b8946123a176c35f057a02fc176881b06320b821fdc00b07da0fec44c4b0184c6092a573c6af0e812b363b28742957f17ec31a4a75801629d253fc7650e7d29f60c985d694eb1dcc5d64a6d865e0eec5c64a67801600fc01e82bd057e2aec4034a3b83a20b041714a37857e2ed2508c5fb0dd61792506c7630eb5281e3478a0186ea1cc24fbc7070bad151e2fd854693db116c29149e1979a148c29c845a90a70ddc2b68732908f16643a8428382020c42063c2ad0e2d00a61bd80c705cd007e080830a801f0f1c5a3400d8c722032005c00f001a002c141801f10a600a4323884693b316742ac49bf89c61c52433c6e91709218e1d9879090bf1d8c3ae485b8db219b242bc5e90bd61e02427c55909a619b2425c2e7058208640ec416f82de05c43a842bb85160aea421c0cb105920fe198883b81f628ba3d8c0fb0a6e293a3a4c3d10ec118260d485d882370a5410b401f801e0034005801f02362022017c7690eb5007e007800b001a007c4388283065e1d22016c76d00570f1c3ad401f801e002c006801f005600b4017835f05f2206c1b9886d05061a9c304402f805e00b43d886770c411ec6007800b001a1ec4141c283003920de2fa8c388f63003c006800b0f62182241ac41f0d4920ce2b38732905b13b42b384fe904b0dbc5e1481f87a60d5212bc36f05be095c1f0481d848e0d7240cc7cd03b1205612383d306b9203e2b38a96900b0dcc1f047f583a630623f5c76516891fa63a88a3d10051f861b98a928faf1b2c3cd411b805e00b4320811a8f93029c094479986f231ca014c02f005213a434fc53508e11826017802d0c41103e2b7872e86fb1e243f0837c850700bc01686430c7629d208dca6f10ad02462da83cb0eda1d72032c28d0571007e007800d00160b2440d8609057a1fac425801f023602443a1835f00ca2054033c31f1525019630482d10592019c032801f023602443a187f5073d046e16882c90c12019c032802b005214943cc883315be03ec34f839f022e171c3a1401f805600a44078833003e149407d8a0d0d3d007e00f80918fd6212c168883f001a002c00782c9103618243b2877310ce1fa4421401f8fd6212c005800f001a18242bd880509da158c164881b09fa0b4441f82bd0e4e103c40788330fae046c048801d104a007c3fa884306c22ab414181b10c1a219c3bd8b450f920eac1518a3b06911f5e007800d001600a43eb8adf10e1203e3f5884b001e003400582c9103618243cc80cb001e003400585630af62b2c402414b87ca052c1f047f98eca1d623d0c0cd09fd1c862768a9a8c13002c007800d10da1e84304873106d21c8208dc7eb1096003c005800d0ff220543cc82c91036030408d82d1107e0af44dd82e10ac60d7c1b4836110da21c43ffc7730e851ff61b487308f33003c006800b005e00ac292852b0f311fe608d800f001a002c164881b05a220fc15e802f00561fd442183610ffa143c3fc47fd801a002c00782c910360b4441f87f510860d8408d82bd0a7a1fe64df884a8feb00a456f411b8016003c006811b0592206c18f853710651fbe10483c3061d046e005800f001a0c4c164881b063e046c41947eb801e0034005802f005614442b1858710da1824397469f8a6e1472304c00f001a002c048801d0e5200bc016869e8123003c006800b012218243b7886c8fd30d841414609812200bc015800f001a002c3048875162a172428846098fd202443ba88430fae1824433800f001a002c15e87a1105a209400f83af06c62bec5168c35147a0d2c1a483e3029a15bc3bf8caa8fd302443ba88430c12219c007800d00161d441d787a08faf0c6439047998a1e21d2304c76901211796123866e85d316943ac409181221ca458e88530c72192442b8a61106d02460488843001e003400582e910ce1af457d87a085d3003c005800d0dba20343948b1d0c72214a048c5e501220c4c007800d00160af4394882d104a00bc00f802d05d22c2c425879910da182430f88530fd220dc19a833b1036205426d80cb16c20b8c3eb81d10ade2ffa3f4c64910a51086210872e8c131ca4017802d0c1218744294609801e0034005886d0cee1cc439781530ade0af430487d7862620b4412800f001a007c00583350676)))) (q (q (q (ReplayFast.packedGroup 6 0x20c45a8363013e237456b80630e61027e02f88c1010622d403f81ab0146027c29785d30b2a0412049c14d07c5018e03f80930142236404188b506c604a402f88c100c61da446a867b0d0e234446484450c3e073458488b115ba0b240f48654888b018c21b8b0287731514330409380be2bac460408380c62b5203fc09d117201fc2968adf115102062b6856b0efd01fe09488b90eda23743ba88d5013e06ac051805f118214bc2e985950e9a1b0c466875107561b1c362807f0102020c22288c5013a2b7c4548093076e22d416883ed115a0c9c02281768127028446c812911721db446e877511aa21ac049882b0f361cec435809307711cee63a8ca509f516de00b813e8253017c460852f0b6d017e02f88b90252027456f405f825214dc02f465786ee0ea62b8873280c315bc21284fc80bf195c46e80a107ba04a427b80a3013e0274030805f0356174c2ca873b0ea203ec196811707522d444f3473b89ee027c04e811f146a047232bc65702511b4e1858bab061d195e29b80a3013e06ac25ec5a50ba51086210842a892b032c17343ed865e2cda1ccc1e905f106be1d88a56825322a40d788c90a56028446c886b0126020403f882b01060e642ca85a50b3a2374462856709da13fc27e874d084604a21ccc1ab0146027c54e85d2835f22a429581ab0142236443580a3013e024c040807f1056020c0d785350ba616542d2859d11ba23142b384ed09fe032427e88330e5e0e642a6874d0ea2125425e41af91521cec45e81af0eea193446a41af915213dc1f6865700fe020404189b30da62ad446281ab0142236445c81af1162018c2ad872b05962bfa0d7c52b10d6024c4158373147e2a5c4d484250ae206ba55ac0a111b213b42b3852b00c613f420e86188da714ac05088d910d6024c040807f1056020c2ca85a50b3a1b4c46e473b8a5606ac05088d910d6028c04f8093010201fc41580830b6e175c60985350b2a167446e88bd0da723142b384ed09fe032427e88330e5e0e642a6874d0ea2109425ec25f02e612f436943ed8356028446c80a3013e020403f808306be2af41af88a90356028446c84f700c6028c04f808100fe018402f808307da2ad44198733118a15c42b7859d0ba614d445e8af111621cec46a8775154a0e9239dc1ab00c619ec4688559091a1cea578c52b10d6024c41581af147d2ad61af8ab495af19dc55ac0a115690fb64548313063e0c9c19288b1115a22e40f783ed059222845484abd8bae167461b49b38cee06ac05088d90146027c040807f01062af44d985d6957b19dc05088d900c62af446a877511721cc41b18373116a2a944584abd8cee06ac05088d90146027c040807f0106193445e85350ba626ce2ce8c3311891bf61b187308caf22a4189831f064e22c445681ef1579028632b876f11aa1d9404f86fd014602842ca8af10ba51d8e24685588caf16dc32b8a9d1191195e60988dd0cae028c04f86fd0bae16545f546578dfa1cfa313c4730ab102863b988b911ba018c05083af15aa22d2222c0a3013e16742e940a18ea22372031cad7119a1d8c46480631366111432b88d90146028404e8647117a190c23688d50c4e1dbc38e4a9385ee02cc5484a3f863e2a4c0658a3e95af1d8c56b44198832116a4f6c25907c126ce4f680630ec626cc60c88c9014602742378ad988a230ea4f6c0630ec631344d9c1ab0fcf14bc28447638be617d432b88d90ec623540d585f30bf217dc3f385f511a2195c46c808313661d9446e8ad30b2a30a429a8ad8936732446098b048ec7028c050808101061a9c38c871f0ec61bfa3c7c0ff0621195e0d580a3013e195c2e9807f0102020c32b80630f1e17d42fb84910ab223142f985f90fce14944f688a9136613b42b385f3119a1ca427f80bf019622c4419835f05f207bc32088ac8f1f1cb43c749ed8a7203d44f64c4f8ad61cba626c531183130de41988c495b3116c555c0ff0a451e3e46480a30142027403186430c8e18e446a88bd119a30dc38c862708da14ec222465780c6169432b878f11922b6432388bd0a6211145554c4b8e520cbc1854ad98b4a1e3c56c4c3b8c7223323c7c8dd0b2a1e3c3a646578cae22f42d288dd0b2a1d343c78647119130e607f851e8f1f17cc2fa878e960b23742ca8b048caf30e42d288dd0b2a1cb4040807f00c2020c031859d118a195c60e88c90d72190c46a80a30142027431c871908de189c466465791a2230427685670e5e153432b874c9873028c04f809d00c617ec2fa86030c02233446487e70c6e23545d08c39088a11c261cc8b90b4a23742ca872d00c2017c28680b501ba0ea44f38750986f018403185fb0be61ae2619c5670e5d111620a8444960b2c143a64c298146027c2ca85d2984b02fc0864c19882a110a585c4151615304e2d28c90981f0b0461d4c05864e01140844bff81c214325fec3bb17f6055c4d74bfb86520bd25f8c2b50e2d2fb633c866097cf0c3408d830a97c7059453c8be18032039a352c2f705e6058c3524bd985960bcc5ebc387071201ba5e8c2cd0bf20bdc179861b0c3a058c25886a584e601ba27dc72f0e661a241b68aa8835f107c27d82e705c209740d782c30d492f162fc861e89e712cc0b3806e828b13cc5ec41298a9a0e643a884bd02e6029c0a282850f2a1e7c4d187bd0f02303c09482c5858a) (ReplayFast.packedGroup 6 0x20243e487590dba0a8a404c017155620241eb83d919dd202655582d50ec218ac3c747c98f921d8466e8b211a1a148a3e4c3d707b21d545c28cef195e02242fe8ba7060e18d2151ca5d14461d7468b8ba907560f441eb83d90f92317c5c28011119a2024151801c9a4b0b4c0424d23817e1a42690c1030679347e07d85370a362d143ac83d913a5347607d8331061d28363728a0c9a3714c45f64d1984120c4268bc3d707b2005268ac209061d344e22589ac8ff316a43fc4ba7802a114c5d34d118cf626a2658c6f11961343e33d87fc9a1b115c0204cdd82023372685c28306221e3c66e8ce1176200f2684c52b0a4e239a141c3d90505341e22c8b2f079a0f3c6574d058be6267267cc459078a0f0c67c4d03865e3352680c3bb06ad33fe07f8ce099fb0a2c38d482f802200544174cfb878a230416483290786126c1864cf9802633ba67bc6eb0dd2126a67ac7cd0f2533ce2da81010c56148a678c2c906562cda677c45708b200440204b85842617fc00986f1170933b60af81a899d70b241958cd499d308545b4852299cf193c4834ad985920cac56c4ce580de10fc2844ce380d6057427585d299c317fc2fe803c83eb2a44073806903e9337e29e8c730a19337637886f30935336e541811c974f2e9c29141318b4204c266cc6db05561c6215cc28905711f5e36687d699af0cc45174cd5841a0c32290c54105921cec07d8bc7151214844604cd38ace154a61fc393072201ba402c55b0ab204d4242806e84b30dcc40283e313522a5c12c8bad029a30fa566c58715991a9619582c90d49334647883251289060e2ed81830ba1333e1af836114be24c2666c19f07b203dc0c84ccb83c61872652c7430e7e1ab432f40819912020465286c58d8a0d0a652c3b718ea32943cd84fa8103322463a8751147a16643cd89a3010213ea664c04b08d509161228012998f1bcc3ad4cc587060e040374cc38e8e33061c7838d00dd32fe1c68b2297871dbc5e143a38e9e28f41d149ed84be27b265ec6bd15f532ee65d89050c8225da65dc6390c92241a279c97d0c92243202fc05f09e51a9602f86a497b3017c5ec4bc380be2f0a5e8c05f17a129d602f8a748017017c005465f80be197a5c6c05f171928ae02f8a2a8ccb017c3324b6780be2d9a223c05f088d2cc602f8b3096d3017c5b44b2d80be2cb2595c05f1655004e02f80128023017c008401580be00525d3c05f174d2c8e02f8b2293d3017c4f44b2f80be2cba58ec05f163926d602f89b4962b017c58a4b0d80be2c3243ec05f10f929ee02f8a7a949b017c5264a2580be2892507c05f141d21e602f887893bb017c4ee44d780be135a4dcc05f1371012e02f804a809b017c02649d380be274a037c05f00dd1a8e02f86a285db017c176437d84be0df265ac6df1963113c3194caf80be22f40088015002601043194cad84de07da655c05f045227cc0264c7d85a228142d2852f01fe04043b0851909a2126c63e829306ba05640a04ca986662f1a18bc317036d32863b48b44993f017c0f7816d0c3a12c43524c998baa176425584ea97af017c5eb4c9184de059c1d242fb84e609c417d47a98f521f024fbc83312051c1638289f6984f017c00a8c26956b017c1868631156a18ba646c4cd190f15844ff8559190b056c57f4c7d87a60d54149876096d7063c5b54c7380be16142c4806e849719cc33682930495317e02f8013002200544034c5580be10f460e86190c3a2294259827100dd04c602f848500de15f4098855a989b078c5ce4c3b8de61d8257fc18515fd1c462ea87110ba530de0ae81a898530eac5214c138c722472605c28b0e312fb6226851897d71b2448f4bd586c620ca3e4c3d907ae30c22a6c1a70bb105d62a9854d02ea1f225d5c2b308112d4602f87170e2a0acc2738b1d13ba1d1207ec0fd01092d1e02f85c5034a2c5438d4a8784122a1a585c2150c5d2c162528490960715842ac815b027d2c0649a8687125d2bfe05c813e95e3017c3ae8ab50eb1126e02f801109352bae07a80e9023d2b661048308957b0f5c55e4ad78b662afe3768758957b1bbc3ad486d80be004c00a801110d92ad60c589d2953b01241194a57809208c252ac297117928fe080851c917b017c45e404f85b6013a408c219102101f63a5807c91430b5445046f780be055c03746f58dea023c37b404f8432013a51ac52b147d20463a5881080fb0b6c03e4a1b90aa2f524f3c5e117d91f8618b87e0904b0c5441249b38dc22ee2108c5ff042123763738abe8fdf0cbc3f748d98a5e0f7a2a8c2d10aa1015e12a805691ab0a3c605407f899201fa309c613161523460dd8b00901b017c0098011002a2032466c05f0026004400a88709193286c44ac05f0022005400988949183017c52a48bd80262d1a45cc373062e125245ac1cd1163107431048ad86520f1c18448a9802e07a4548486b817e1412415c2d107a20c2239dc2c901f60cb418640e5802e039232ac2c915222a4c00b8be68673038419c82f68a8b06ec0fa444581f6298a1d0c205061109ee00b80e883570f8c1f3827b054904a600b81b91521028e1e38a8681430dac1d0409f8032039204ec25904be0f9a041c3b30ea101fe20b845a80c71a5c39f405f80be230403188bd0a7606ac60e88c915b2017c4608063117a14ec051809d08dd018e05088d900fe)) (q (ReplayFast.packedGroup 6 0x35ce2268d82972b179c5ca4b019ae61cbc3998b010d0e0d8c4a3485b8bea216a6a5c5f51a9619bc468861e9ce31b9424d4e6f87561d7a405c013002a202a736ce39116d39ae39e89009cd30a747234e6787ae1d6a732c9410dfa24ba595c1a50bad0f4e1e98b2b010d373e6d18dce9cc70da427a484f8c0212344274871900e28b44384d6f92720d846b742ed85da1d0a730c911063e238a72fc13d01112be61b08af89cbb1a8c3a34e5b92862bec4984e5992be14ac4764e5786322382586cb0d0e7d395654b85630a150b1e5ee82c70ef5394e29a85d89ca30b5c1ad4bf3831e2fca664c29106ad17062e081a71991393e66283bd0809393600b80e69c970cd40f582289c931f4413f4899865e0e8445088989c8f0d8418c83e087430b4c1d04e45856a0cd43ba8c3f0801390e04484908f470cec3d148858c0212344424e418e9e0eac1ae4e3f8b92146271ec65f0e852cae30182d7165538ee12c88638762218a71cc09701320f92613c011184d31de2b88c769c6f30fc2014b478db60ab41de8b470809366619482c9089a112467d88a11b31024e1bb80930e650ea61bd83a89c1b14ec706454584c61512431c65710c5287e3ba81a7143d38d61c2874482fb05f40aa81a89c6713a429a85d09c6309fc3344e2f8aee2ef254fca9f0c4e2752684cd0911d214b44a64e2d9252149c4954e2b8d4a35546de4e2986460c9446f4e2792621b244994e2592562bec49e4dd99bb22442711c323128905e62b8856f155103ce079803c82e305e40b84e2186d2387e15f83489c3b0c7419388e082e305c40854e1b9c0e288270cc49f185534066628d009c2f362c3a74d0185a2340270ac7b111c9384e6bf855a9c23156c2ac8135090201ba313c5630c4d179636d85e4900b20146bfc5791afd383e29b854c90b7122c42d4df5877a37d2706c5770a1131be1bc8c6e9c17243419388f49c0f2aac7034e09890e0052703ce010a452906520835b05220932702c9ed0e610fc627183f09c0703fc56a8e018bee17e401e4dff968a17246c14dfd8b9a10126fdc2650ce537e666283589bef134c37d4df5855a10126f9c49f0e6137c626284d30e35213e624884f1b6200526f5c2d71bd5363648386c912111dae372876b1b1937be2fd8ad4945328a42e84ded928634444c14deb84920d726f4c9410d0225126f3c43f1ae136be0438089010a36ba6f2c2150611378e0468d469b6b1ccc6bacd751b6a24426f0c7330e5e2c7c33d8ddf926a28b44a343f3925624f41d783f29bbb04146edcbf90e99376657d89129baf2524191890c821f0c2408783109bab24a41d7893a9ba71d343a88d8f0d92371a6e8c4cf08b5373e49389a91221373661b85d49b9724d403e89209b9302e401e4dc792620ebc4a14dc59272264c4a58d650df9370e06f850c909f122c4274dc1924a0c644a54bf997f2251a6dfc31904b136f6164832b05e536ee13583a69b732d746154db7869205cc0954239869a0d2c14082389b6b0dcc4934899865e22625b8c15916e135366a689109b6702cc01e4db18cda0a4c3394daf802236ba122c245010d36be40680130c72202a6d6c1df039536ae09c80849a4b0b546924da983d60bca6d3c59d0a31369631b89469b4735d43984da19b161d326cfc1a1174136761b4834c9b37147c05985be848b180c122866e9b330c2c184803d041e126a6cbc1891a8d36562978a4e9b2724bc1d789409b2324dc1d789489b1f24cc1d789449b1b0ab438d4d8b9b161b0c36089809b17260c36489889b130a4414582749b0f09043394d858e560b6416b85be9b0716bc28c4d71859635c26c0c18b093535fe2be806e87e7258c1f989689afb230431a4d7b857e019a1f9c9ef12c10bde19582f687e30fc41f985d89a870b246a14d79865a0bda6bbc18b030e021416a80bc9aeb0da41b189129ae724bc516894099fb0a6467e4d59856635626b8cbd705f135be49c8af91249343e49c8d0f132535a66b489368947128c20984409adb24c436189349ad724dc4c98d69921a20444914d0f931a264468789249acf0b24549830c804300844184d65931a19ec4c84adb857e2b6a6b1c2bf06c2019a3f0c9691272252c49288f7057e1f823a9c6c90ea50bde16482f69ac314bc6af4beb97d624726afc51d0a32126c07f8453008135761af8d569ab724bc3218934803b004400e4d598ee21c6a6a3c0b51a8d355e53b87309aab01ac03683a49aa725041b9891a8cf329dc33c897c9aa30f4c1ea80128cf3262c33c898e9a9f25fc32189909a9b24ac03388e29a970a64148866e9a931dd438d4d4782ae04fa522c2bf148935164ee87469a8730fc6a0c32905e534fe4bc86c912ed2c4658889790bce25da69ec5f915a934ee4c7864312f934e625484409a6f062c0c2835c987b01ac03683a68a9b1dd42a648798ee630f443c4d358be634ce28f851d099e1062417c013105d144e3ba85129a630aa4697c3c3080d2b9e1cd8ae69a5b1b6436d849a943f13a450f4d2b8e520bda694c5f303c6276a5ffc53317fd349e28c851d08b2345e07c849a9a171a1c37e4bb38be618ba091c12317652e16228863296d716d42d988bc919317cc464480983120b441ae8b6b04ca09323e4c5b50b661f2410a88090e520b4c6868634901308541888d0b0a2e08423e4c2d5002208543c742a38b4a) (ReplayFast.packedGroup 6 0x1d942cf83d718760b447798cf30c762602425c0670196212a779c98f1de318ec4c2423d8b3e1cc411e872e99e7167c40b8b59047b158c1af823c990f1b94733428399e60a0a26bc6ab0e3111f6046845909ae11f46434eef8be618b2743ce8712653bb620e85049d8b062c0c382a713fd22560088ec489f704ac0d6834c82f331d40bc84fa8dcf2d3c37385fb07b22252775c63b131d3b8e095834c9ceb03547424e2f83de1882131c263049932e61068bb28ccf193432788fe846f08dc33343d399720f4c4bd4cb98c9e32e235dce2f0d7532160478c8502aa021a717c6431dc536be49d8647128134564dc81ed00dd32c620b8b02986330c45048c26991f0c4c68a8ba882bf10042038cc5187e09cc0af83a698ff249c5d78912966735444a98b058c8e25da46ec96312be2b044b348918c8e24a235dc9570c8e25ea301c74316661cfa05cce0912a619344c140b5817202d42cf87691c5d16c608588a68227101408984008aff083465842a7960a1582122c24d0aa1080e153820303be08aa0aac3d7041e0b4c188413f8666012475840b58b3e02e4509853b027e02d4647413f82aa167c50980b918fe15fc2bb85b10ec604fc12288bd0026010446e8dae848b0614502413f81161bbc09f80870c0609121e9c649121504fe04583d3027d0916035806911221aec24682449c1b0f5c68c4155817215dc2cf853b142615647068b0f011a137c26485d10ba611bc3b68155035204446474e0d9c1a02e254fca9f12f52c16264841716092f1673a81870ec12e2619d8b88903f07a45e2423d847a207a1eac3d502761602774c5f30e553b9e2ff862e9dcb2484468c64312350a1e14388d0999b126c5024bef83e22fba2d7cd510c7e19042fa869502da23fa05cc5af017215dc2ac807f1999326e29e8c9a9c1318ec31f895696e70abc5b94d95856207ac11941e78bf2079c30d4d518c7218fc4a84c95856208cc138871896672ccc64a40b9817216bc2bb8b4f0bf616c42ad81871d91135e2d7808f08b22aac70440b98b5e36545098ccd0172061422c845709ae01046428d5116853b8e32689509ccb2ea417049e78cf2279c6ab8b1f13aa39924f3c98f1316279c4be457f8eca15fa770c93715b62522006c2d700193b36323864911fd32166428491160a01ac57f4e43841618ca704cb031c123b347214edf8bea3152634cc690ce231a4309867497730f2466346eb8dd62ee276ecec1082e3b0a0fac1f511113b6e045808505b23a6a76cca8100253b5e26784d30c593a6e74d835c851b0a34144862e9dab191c4ad4ed3851e0a4c317469b84821a6c3374ed192ae1b044aa4ecf88c2174a5c5c06b17153b3626684c915a13b2e11f835a9d933b0c46089d30c5d3b1e14c86fa807f00fc02086309d8b005400983fa9d8718c452a862c9d831334264862c9d7f18bc26886309d7b130c2ec4e8f9d1e254a696cd2d1d772c5433846638bce198a75cc5f70bf2021a6f6c91d1bda2602708c5f70bf202224e0cb5513d107de13881f6847b2704121823d1c22021a75bc5f504821994339463791de23cc31b88ec9b4b36944a14eb582de0f8a467c3c10eb9216606582e48f23216444b88cf0f213ace428888f118e1e420fcc1f917393ac6155820904613326664835a9d5f243432589589d5b1a0448f4eab8202126a628c2d718a12c162b08b050ab5208e07d882296731aa459c46b780d601a435b4ea980d207c44dc4abb917a126c1688aba9d371604126481587aa1d721e9c3d305b204f440a43d38dde091c1e98601091a19d26d2cda51281315e2fa8c56954f1c9c5538e9a9d4f07bc5494e4b8eea0ab434a86db0e2d369e1998d1499a7252c64b88f6994b0abc0f68a9c96fb15042748b7c862b2aa43c9877b0f9a031417082e5062a076227dcc7509f51f261eb87c8980b14b46024809831e20225fec4ed19a5188e38086228f1f0b543c74ae787122ff2542c76f15ce2c7465248798ee621e454289dc975b02645d6404f8e96013a2e0c5c50b8129061658a408f931bcc3e4480981162022671c16519c515d6165857490230b6c4084d29803634a2290c32d0a41321e2d78c8696a31dd45a84c7d87a231f21e9c6ef07a51afe1578e4a8c47188c35f4d598d5e35626cec2bf1b3933362978da68b5716ac6664ad18bfe2b42698c32f1a612f6e29b8bda9a3f169468f4c4d8bf23132607c31d181d2ff61648bfc96d308545b44b2d8c062cb2744c5f91d112f8e2838be29037104c40d405f84e6017a54ec33b15393a9604b809907cd303634e8c0c90b71a5442d4ea3814e08e2750c5f50d3a1864251c4a30c351ce639c8b6d0cbd3a7e0f78dbc97a307a45e844a389463a766d888d10ce5039e05a815701cd3a6e15e872513920bd2255c4b309561c7a74ccdcb13213a5e4c786c313252e462fc8b908d7f362c35f898c803b004c00e48a9859a22a274acdb31111202e008880a9d27147428c807f19093a465f589249d1f2554364895a9d1b34fc4bf4b3184d209bc202457f8afe2cc26c1c9d91b0632162ac8c850ac13a2e0f682749d131acc0f3861e9d0f247c55689449d0b07bc17b4e8387ae1d82740c15900dd39fe61888cd155a317a73ec1eb1b7939ee4f889429cf31344266841b011139de33d8b949ceb023404586f89ce71db45114d838b92293a646c4d11919))) (q (q (ReplayFast.packedGroup 6 0x17a40ff401587960f2400a4c4d87d633b2552c43d1995077e0ef8aa51b59112e2258c45885e11a261cc5fd08ae30c628c85a3184f147c2df851897fb31cc6724bb982fe174a5cec61b0c3207c421f806e972f038c2c4850c8df72e746fb86fb09a214625c4c8f70d8223c25b8c8f30a56259255dcabb0a4a147c28c8595031a168c2d28b710022338462286bd171214ac3a6896897131d3447b4b718a4a2aec61c4b458be62b7676b8ec2957711446844a37946e25aa558c73112e5299e1df8010949f18bc75f86fa946f190c4b8446788ce18ca043ccfb19e10216042808681130cd45cf8c3f149d021e0448087002128ce397899294131a64273871493fb33141df840493af069c4dd454f841a153a466c6e10dbe0042462cb8d0a4522f63b989dd0805153e2fd854e90eb100c2038b711b7521c63b68bb890db0cb45e3460995c228142d2858902021822417c9431057190447e480d98f6060a2bfc3d707b215fc008480b997200fc1068d0513a6062c18684571a490a163a682850ea1201e19d8a32871f275c515858d071e1d0a3bcc5f50d3a1cfc30c8447895e111a37bc3d90021189e3a1858d16cd167e25885088937142428684b10ded01062d2882a8023004461386491016005440685f300810fee2b786830e5d00c63b28a7f0b3e1d0200ac0110c82309a009c1d1028a1c9a008c013002a00440188ab110e900c61fd882f016a2314276886d003a233410c801500260044018849b117a2aec403862714120c6453383610e4e39fc1708257146e03143bc486d87f620bc05a88c5003a0054009801113fa21b455888750ace2aec4384ab187f6333441749fd87f620bc3fbc3ab0fd51de63bc880c8aa715ac2a984990e5d12563fb849f155215cc12e849487f70074466849b002a004c45e801107f60eac1d789fd100d2a96130822c937714e45c4403b8e66158c289401d9376007415a803a946f1774020c013002a004402088bd0c6126ee00980150022010445e86430c76202c40685f30c6100ee00a8013002200ec45e8895865e08c23c7c4ed146d0fee00a801300221d442ca83fa8e4b289432dc0e311b1178e1648c9e807b03e407a8ed9007916fe28b818d1d85108606484fe85ff1c9418f82e085fb0bfc17e83ab155a0d8415f81cd06920b8411a80bf1aee17fc0e5403f9a0a115c10685f31d7e32e43c7803f05a62c846268eaa82c317442ec81610351104e558894a819f017c0b386010c3e12bc2098dfb00dd02a627688330e5e13f412f814f093a2aa43c4805d0f5a1fb4409865b0152033c16e85bf0bc61c9a054c0070152108232dc4ed09fa1274213841f0d2616fc06780a9014e1c9c32d8bfc8b7f13f424e89bb112a1dea09ccadd17222a942df84370272305a444ccb5093507d644480b303e92d0e5cb8992963f25ac4b9868112dd2c0e416850112b2109c4be4af79292159c49e428d851a294a570c5a50ba1028e10480a2801b33040068356957f0b5c7654a4f9b5201ba4ffc0cb0a5214024f3c1f100dd276610689f2801b0b6400649d78e821cfc1c68b1c8bc7178c2f68692912b0bac1608af70d2512467608490910b17cc5308d05078a274a35fc6bf00dd212e047808b055208c446083fe900b0784102822e8ec717cc30c46e7898e134c2ec459f8b16197a11ec92d0ffa246209cc5f50cca187c0f881e90496129403740b5816a167c09c8abf016a04e42cf8ae1047917260f8861a847b167c5a2882b112a062c0c38a4f13fe158429a807e827302d409c848b047a167c6c1423d89161bb42cf89d7100a15844428e5e827304e405a401d802a007209cc59f0b9208f409c81011129189e24d88bd186117263778e82847b2d3c1eb86e68273167c52789ff0a6a17243b1845a816b167c09c823d016a32343ac447d8ac6378205ac139016a167c5a28ec5112908f609c859f04790f5634186850f2508f61e8875c82730f5439680b50b3e1da43b6823d024204e423e8933163e212c5e28895191a33cc5a185c90756276439884c90cf2291470d891e88fb279c11e4139847a1db43b483d5016a2c0c64289470272189c4a141398cf6249c2cf89a708fa23340c2813913fe34346d78b911b45321611e81210ed2167c6428bc5112a32345a183ab19e617244ec84c9196224d41b18adb1aae386c4904cb18cf61bf46584cf38b3e35cc7494cb18c4e24c2642c23d1097167c23e884b11292c0e11e80b513cf167c09d89e711292a7e47e832711c9103e344840e87ab02d42cf83d5168a1d64762889507a232321eac7690eca263c1ea8ef093cf167c1e88749099a13446ff89d887ab1d9405a859f07aa08f423e886d10973b140c2813913fe2c8468643d5816a1d942cf874905a21bc4436813b07aa384a05ac59f016a20ae5a282990eb1189e33d859f102e189c5ca46b78de61d6211ec59f0ab60a9c71f40b5816a1d943b687690116023c2cf87b107ae3a0c61d86bd052e1e3c11e8c85160632c42398b0f1bfe27fc2ad8aff0d6e3bcc4158965126a26244a388f3153e0d8c70d8d7b124120ae779859f13ce386c3108ded039a39dc743423d87ae167c74182970f1e0a4c35e8c3b0f6202d43b2876d0ed20b442a8882b06be0c4c7798cf312ca234c4c4894710ba23cc11e8a9f0d021a0c3428eb90cae28843c98921067a1f344254cf38ed2) (ReplayFast.packedGroup 6 0x382c15c83271b5b23c434088ec9b531dd461f840308020694573c2b300dd1d7e06d875e945f138438a49af95ce0ca41dd8a2f135e06166d48185002d36a66e481850281368e29784590a311dae2a6876b01b5360e158871e888712bc2214d7f956a0c226bdc16f033135e629b899e9ae70cc420440838b32020a3e3c1a70eea201a306c60d0f8d35b62b38b0098bf0eac01f4c4d8b2a26c252dcb690621274e2f18e8517a21e762fb808489d713ac04684c51b99180e301876500811be60d38331080d180e30188790eca036c37c87eb0eb224bc04689d30a3214d444846f98eca296c49880db002a1d7c3ce86f894b7036c52d809118bd180e3b2879d1ada35cc3b28c4d0b0e13643014c4d8eca35b43f585a51a3e238c6b989110a6a02d4496892b09da35e429580cb09fe158c53f87430baa28ac0ce8c4c9af335cc48880b5125a24ac27687650c06158c54d8d1f11c535ce54282fd1ab535b64948d390c9a24d269cc7650f391306260827d0f351abe39d8c5d04122e3200ec2b509d22d4c38f86970d4e1abc5128a4d165606942698bf3080a0a6400e4d1394ca1a9c4ee8be90e8a31f60f68b1c98ab15c421046c78d8e2f161d8874e910b22141f640a9815220b25cec76508252e462fe85ff1b652aae3328b9c952314c462a44c389d6130c2d1851893ef0b6c732418983122f12450c2cf1d29075e29381d690470b4c411486d826e3b6a2d7c5af1c11207605a8c7c8b6b0b4440e42d5859221b2074cd1301bb0b4c074408581ba0212099c133010904b60968084826f04dc04240ff81fe0212069c0d30109035e06b808481ab0354042413d827a021205bc0b7010902ee05d808481d30b5404240a5814a021200cc01901d1050600c8140802f005c0a045b3859227dc2da85b3118222824fbc2c913ee2a44450c30b114238045104a9187b223024fbcb6b11520b24046808f172211347038aab13ee2a440f7821697232e4407f8e11144134be47488eb106623d2692c9030ace24025d3caf7127d2e465b5808f011a22a4164830b174e298c67483d117ce0b240f782f305fa355471584410c412dae164886d01f61cec1ec83d7174e2dac6748b91042e39d40424d0d9aea20ca640c52b1901333e48e896111de250c6678d7b1261322e0f1822a83af13b4645415d8b121a440ae81d699ff0d8470f44618eda2af423049a180922682679c1f700b133963a68ddd1ad9338645083a1010904c66bf813085af15bc1b98e3b0f3602743df8495032d07de16b81f699b7069c2a085d299af0c241448460999b03846bc4b678e8616445b340f581ea338259ac18f1d911bbe22b8b34873f058c13782f1073d1bb637686ef002132c6561891a990f02fc7424b0d840e27ca4ffc8df084e27fa2e5c5cb072d29ee53d8587161a0f7a506c08d01161bfa3cec79d141a321c37b4c4991f60afc47c4c098bfa3b725d5c93f075e24b205ec0bd0109283650680db10bd2c4e3ad818f0eb12be649c82bf1249111e223873e9587191c48a49f7810a004446484311cf110260d38775081122f66438460904309b458e42b992121a04482406591f20c7c46f8ba9062601943ba876d117a243c03e88fb05a22f1a032c8df034e23e441088bd080e100c45e826b00ca0ae44fb875b121d27de45e807d11f60b4418448bd878e0eec487807d11f5208646f81a714462b0c410853d18e60acc204840700be0f1400884e31be21762410c8df034e2b0c1cb882112010e5e1cb8b1c9043237c0d38ac30ac623e4486882108060eec55188fa9043237c0d38a23117a00442718ac300be27dc1d583c707d2243c4108d4893ef0d7c48688df034e27dc20348bd91be2b0c0d383c5117a100c203890d06be27de1358d7f13ed2b0e0d38a2315f22b0c00883c501ee100c203826b16261504541811502c6335c1d34b13834e2e8466d4ac3834e2b0a57cc1a7144622f40088ac389c614dc2ed4397872e2eaa45ec1a7078a22f42c586ad0e7d288e1568d2e88c3288c048846094a7069c2a085da8d67255c4aa8dd5170d19c62c38ac28b530e543b9874488c316a4008441395ae2af45898010859f0b34167808485fb104c1cd839d14560bf2209c76505b10bf658e8a7e85b31d043a186b31639036606c80848447118469c40db8b52036a0fbc2d9010902ce1068671181202cc1888cff18120c443178101119902ce3388c090166206c197894b124a08340fb86310c5e3afc7648b2f12720c4c17e41f78ce23024059881b065e252c1898925041a17fc0fb8cb50446233400882ab079a24e42748a530e321dbc33b87fd1325088e6bb83cf017e2be449c41f78ce23024059881b065e252c189892503ee0f3c17e893883ef25fc05989250ce2302440d83330a9e26341978413132601342ff820d119a07dc11682ab17860f6a0fbc1f704461dbc38b481b841a2cdc66a8cff156902ce3388c09041a153c1958ceb19e22ad467080b305ea0d7c542899316861cc2338c20d0bfa115c31842878e2a1c5c271881b050e19c236dc6d90db60042098c13118910d6e165835a8e0b017c3824c8d8cde13343394c8598820d5a63dc32f145d20761e6881c935b023404783da906b26b466a40db8b6a0042064c0db0109030e2768529105a13f403080c9018620d2124c2491ca11b4636883b50e9d2cae3ba8b2a83ff)) (q (ReplayFast.packedGroup 6 0x2d439682bf187a2e9c49f854b069616942978a0507562b842ea802f09c605fc7384c3d86d21ccc3fe849f0c160afc6008319155a282c1708b5d04ba13e46158793110e0512600c76904431694297822082bf100461e815e95470cbc1194123934a197409141458a9605140d68d9c8247048c1a6401386d20afc18c8aad1732004a434c25d19ea2232414c0790255182e1b482bf193a02fc170831f114e0c6445b805500a201cc03a805300e22a8c75982e503a207341898e631156300445f886910521ff43998ac10cee0294343860b0ac6234c39382b5196e230c2a581450fb208e265bc84f01ae08141154c9d80aa0144039807500a601c45518eb3180222fc1b487fd0e66158c64e861113c53276286831f0a66229a551cc01117e0da415f8aa3116e0c6454b82e118c7158c6914aa39546300445f8369057e318c05f8c9d0d21318e29782e105fe0c74453882311552a8e3fe82bf0e4e177460088bf0cee2a8c2b18c6311a629a432688ba98c7318c18e8319063e22ac45b88a7056a1dd437c8b7f1bb9318e60088bf06d20afc69182e098032a8c15f83690ace019c45387b1118522363058cb6863710f429d850e836f0c6c1b482bf05c202fc63181b7111a2abc60a8c1b0f82221c4478077006a0c6c0858651110610f40cc853b1ca910362068c0099fb0ab43ba81a70812101c02f8cfc9a7f05d42814d1b85921cec08d8bc69a2f10bc04f850e997f2e3c0424c998e6607bc1af8dbc992b19044874b67863a243a176c2ed197e2d9a176c2ed0e7d31c607d8311042a302c0084c459bca345c1854c0b8a6e28fa5a2c0d70a1d2d0e4b7856712c51396272843b08e12c7e1aa83cf079a00422bfc57f19e12c5e2f9816c962717f42ff80848d8325c4360896e8c47188c4c349c39d2e2612265c9c31992156c2af84cb0021270e09d89c2960b0de4638855494ef14f4411c0fb147e2f3c3f785a300210d0e041879b0fae0d0a3cec0d1000a3a8a283c3130d22305c41180d687372c8c1cd85068b2317e43ce45078b222c8c51581f10a0e0be439482cf142710dc30f4507964607c42c88a2b0a0e187c744879c93f727ec29c80f9168a146240ac0db102a00424a8c09f01ca366a357c8230d5d1fe62b687928d1f169428c8ebd193119160378c730ba212a4284462b8532360226ac7f91626399c00844af96161d7a061c56701850c3e47580cb12b9089e47c89210c8a246a0cec5fd01fd0296052819d197508865788a048153159c05441a3853a1c6a0cecb0512a214d43968187168629dc58289510ed213a458b80db0cee1c5437180111b061d642e785d9033a067c0c0817f00de12bc2388221044e0c3a0c3c0a5197618ac2e78de9035e029458884d5030e18e44bc88c71a7e1a144f78af515f60ecc0d18aa90d1e05ec3e884bb1c6229220d1cb0512a229dc2e78de90c5618e44bc8af509d2165439683770cae1ccc6f685630ada14ec2e98b1f1426068c0be4ba38892311252bc5a31a3528fe2d38a3e83472c144a88a7709d20124238842f08720ccc0d180df01ae01bc10282b114ad068e53b8b0512a22df402484e90e9602945bb81a300de325409f84d10dfd1e2e3b48ca100821e2c37b4b6387663ad2578caf10a312c1e1968ba2960b11740528b04895f01ac27384af03052b763ba88bc90031dd415a87588b9f02942e78cba8eb313a438f45cf94ee02942e784e9160a2542340c56d16c518ae05286808b9f29dc15a8775160d166e2718ddc85731da458c80db0eb10a9e0d087750e1e139c4fe41878d1a1a0c4bc40a59baa115c06e80a5030e0404188820d1b75061e0528dd508ae037453b8b6915ba0c42052cdd50e5a11642e7801107b22d0c0c3818f02020eac22b80dd1aa20a9c10682130572029405e80bf02021474292816918ba14bc6d68ded180a03c43d9882d147a1d44400859a854f375439684590b9e00440c3818f0202115c315862f0bfe0a9c28e8d77163e149405f852f1b99173e6ea862b14ee19dc045828b1bfe116456e8c0b0e2e173c28e4dff8e5a0f5c6148b429bf72b4407f83070bfa18d26ebc5a30b4e00426eac62b156e36ee15c86511aa11bbe56886ef01fe36ea55bc20d0c6518ae53b88cd0202169c291845701ba1cb453b86dd1686233408086bd0e9e18ac55b4dcd905a37b26ddc633042a23126a8cd5112a1302e4668c0b0021354653b8ae588a22b3c6a8810115c9354622885350a3d11961068cb501d22cdc66a818b002223341458eb11c86119438c4b059aa22c1267dc71716fe1bfa340c9770d0226024dfc2b318e5031e3ba88cd137e031a572c8cd0dde03fa063c8cd018e004256ec45708b2040476c80fe95130ccc51740f58a3e146407c80f515b900f622b8459007928be07d883519aa115c06e468f945e25e43478790945f1a143408eb28cf336ec6e682d50cf22b946dd8dd51b9a0b2454488cd0cee33ec6eb8a2f15bd375e6dd8dcd059237541fb8ae519f619e454488cd0cee1cec07d8ce9098b131438c4ae59b9a0b246ea8dbb062619e433b82d50e76046c0dc8ae50e760b5408d81b91bae0b245bf83e905e537c62a08ba09b9b13cc15c831d1b9937b64b1868112bd25464aa868112a137761e183c50021375e67d82d495bf2a0c56f4dd59bae0ae46ea83231281375615c86811c453736756891a9b77) (ReplayFast.packedGroup 6 0x182c02b802506d21ccc3fe849f10d21c9c12e87970fb60b8427c8c2b0082152c0018887036e08e2027c0570ffa09741b48733093e00940a2860b057e398c027831d16ba19645cd404180ae1ff412e83690e66127c012860b00821fe20afc4e3011a1dd402b81cd06d20cfc3fe87330cee158c5bf8715056a0acc36c84d3099a13440528b2b02be1884037843503c615742db8dc90a45078e02b87fd04ba0da4399849f004a182c39682bf1a5e349418f8067009e2d846178c2a82bf138c3ba815f16fe1884159843f18e62cac037415f8d5627a46398b2a8233008c2b78c64822b045408c8541150502ae0d380ab081104c615a8ddd080e057c0d08801002204860268eb08157138c5bf871d17021c1202bc2bf06d20b940118b09028a182c3fe8733093e054402b8607015604843c48b9b0f7a1eb418f87270cba0d241a68173014e0a8c0954121857e0da439987fd186a048442c84f70d0a094402b828116121cb416d831d155a01940f188f11a5e239442d8e4b026200420f1c4f707561cb43e38e15174d048615f836905ca1ff412a834d014e048461a817307561a1405580570e66054433b8281017e2c2416d831d155a0c7c393806501a217743d387b70256150c0f188e90f8e24f20f1c33f0c3618640f1843701ba02f407980fd11e2239436d8775050d02ae15f836905ca1ccc0a887fd1612182c27c80ab046a095461a834d02e6152c09587bb0f560eb211ac0ab09f2054424f80230f121eb41d64057857e0da4172873302a2008c584805709f202ac11a83ad863e034211ac3690e661ff424f80130c160afc3d387ad0f6e1e2426d8255186a25fc1a683b70a9604aa02bc36916120c7c15f87270ffa0294329836905ca1ccc0a8849f0502008c58481450026182c16d8235111e25fc5cd831d04aa30d4032854f069a25dc05385eb0bd21e143c387bd0f5a1f6c02b82a39066034211ac3690e6605443fe849f0046182c15f84db05d61e243cb87bd0f5a1f6c3ce82390ace08d2140c14506d22c2418f88f3155a251c15f82e502cf02fc5ed41458c160da415f87fd0e662d643cc849f02ce13dc151856d05022c2417280230f121e5c3d687db02890a06151836916b21e6439987fd093e182c2b680250f2e1f6c140854b0f9e0afc26387268547059c27b83690e661ff424f87990c160a8c01283ad063a36e21d6c2a30ffa1a1c1b487330f322d641d6416782ce004c38087fd0d0e1e641b48b590e660a8c1da896910220eb61d681471b3a0a040d688190fb10eb601287fd0d0e0da4399849f0f322d6430582bf0f121e5c43487bd0f9e1f6c39381d9050202bc1d643b5854600943fe868706d21ccc24f879916b2182c15f83a902f21e5c3db87d10f9e0a0411a82e1063a076400283ad835a36da11ac3a906d21ccc3fe82bf09f20314393812b02e608d2151c36900261cb438087330ac61ff424f86770f322d6430582bf05b60cfc58482e506260c7418f802302a201943c487970f261ef43d687db0f3a13e40628727046a0eac02b88a31a1e25d442780dd166e215c4c34057876a0edc02b8ee2846b3884522882900ad059e1b480130e021ccc3fe849f0f322d6430582bf106615b44b48849110e1e243cb87930f5a1f6c408804116120b940a2c31f0f3901061b487330ada1ff424f860b057e05140b340138c160da439682bf05b60cfc05a823500821ff4399849f0792282c4f182e116ba09743c487970f7a1eb43e787db00262e9c2838b590502048405383ad025620cc2a58ca3110e1c9c081888d0432306c2f482a3199d0eb603c83ad04a7094c710450792e220cc4b24013857e02d411a80410792282c1b4873316ba182c3fe849f13c6097402e88130f2613dc61585071136251c09180130d25141e1b4823500821ccc05a83c916ba182c15f8a0b0ffa127c4f1825d0f2e1f6c5ac850705030da415f834b1b3a0a041294507846a01043fe80b50792278c12e83690e662d7415f8a0b093e182c27b8c2b0a961c9c1b480b5046a01041e487fd13c609743998b5d057e282c24f860b0f2e1f3c263c64f11190f261b487330ac61ff439682db06322ea418f8947174e2394343853d0a0e25020b3c8690e4d010602081670eda2b5c048801082cf0da415f816707920b8405f80b50e66158c3488b4280831db402043c98eda0b6c189831d063e019473980db07920aa420381a7157a23c20b3c76d046a0da439682db067e2d645708313063a0c7c48588f3078e069c37c8875080634c415785ab074e036c008875f02ce131c2eb4ae1816a08d41b48b5912e2226c42e89e30247182c1b487fd0e6615b409183d4846b2b7411a44af9066221a0dbc7fd09ee1a141b48ac10e66158c24f860b057e282c4f182e116ba30ac05f83d5134a14343e685250a7a048c001803310de06dc0ec4123893e182c1b482bf024605143934235846a2b841b487330ffa127c3b487010c160afc18c8aad0e4e282c1708b5d160a2e640d885dd0f262e6c4f885ed0cba0d241a683ab014e1e0444986dd095d08d657083690e661ff424f86770ed202d430582bf108221fc49f87270bba30f409189450cde08d464e8e6f0691327615f83690ed21ff4570860b0e66127c420887f016a24fc3938123128a2af406d41238bde1a140914c3d8dae1b7473d894495c30da439985630ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x235c051818704ca0b44007807684cb054445580ab012a025c1858ca903c703b42d8418782a222ac197804f11ae028c0c381e2814708d445783bb078e01de459807711b5013e43c807500e601c402a805100a63acc05180dd030e003c13288db009e0c0c6ee85a30a45099603a807300e20154028805308ae0ce20c3c23501ba0a1c29281511156061c18189d71176149c1324187846a0374143852505a605440c388aa850f1494453852b0a5a22fc45d842f114a345a0c3c0fb179a34743f78b8c81470544455832f0146061c0f1c151115632a418583090742229c0808209171a14ac6b088be830f028c029805500e201cc03a8051046a22bc1d583bb078e377445988db030e286c50188d309c6000c46b85a30eea14942a685d103c6229a0c3c15111560cbc40d40a380a60154038807300ea014475980a311b602ac0a888ab012a025c027818711960a1c6814187846a22bc1dd88b30006235c3b983ab02a222ac1978a0311a60ad40c386ad144a27745c1418782a222ac40083c8809f014c02a807100e601d40288eb302a222ac1978235115e061c46b8643009e1dd44694187846a22bc05582e502a222ac04a80970f8e229c08680cb141e22fa027c05300aa01c4039807500a23acc0a888ab0c8601dc46988b3056a1004203835f198a068439884e70cee013c0c340a382a222ac11a88af0eda028c06d88cf0ece22cc00188d6850f03b408580fb114d08d60a888ab06560a1c19b8151115602ac04a8097114e0ed411a83c98c8e22ea11ac07500e601c402a805100a608d419cc639143508d60a888ab041a33c4675818b067232d411a43b5918e309474243ad8656274a19cc0ab02a20ce4455433782a222ac0558525066e229c295852d117e22ec51f8a570673004456c83ab1bba39b219bc15111560c5619586ae8547290c2eb40ab862602ac453831f064a22bc45b82e5054605444558775117a0c5446d88d706720cda1a6c6df010d0ce63ba82b50e9e0eac5398da9080206841af86db0e6229942e743378eea054445588bd11b60c5446b82b505461d3c1d58da90802139c1af8a6b0e350a8e0a888ab0d7a0a8c46982b516a622ec026863f151e232a18ac775056a094c1ca81eb158a2c740d28a250b5102ae1898287115e0c6445b80ab05cb234c151c15111561934321863b1176231c46580e9110902ae1898287115e0c6445b815111560ad43ba80aa850f054435788aa8503038419c81eb19bd099641188be84ab08e406e425385920e546a041cf859222b20a8c07100e6014c03a805100aa05443208a1a836f032c2948a5082e70dcc752415180a601d402a807300a201c40b981b702a21ca410c86511176073c0de8bc9086203720e7c1b7115e05440e78a6f11ae10c40fb860b116508e62178508846b190c469415180a60154038807300ea01440a8817283c714ac2c388be82a3307c22881e302a217cc318862d119a1b840dc81011189078e32488c7036e22bc0e788d70c9e234c2f989b917d229bc33b8651117610f445f860b11661cc4397835f0ac6159c46181350995073e32788d300a601d402a807300a201c46298172836f014c03a805500e601440388aed02e71924759415f814a1cba0a8c64f11a5051e1328b1c82630b244de41238bf618d467b830c823317d42e440af85922fea02bc1a10b9a013e36d8d4880830cdc20440139272000c492400580de31cc523400386d20afc00980050006243c5b38e6305c225fc05f8041009e2abc5fa88f712d214f418d8a8309dd013e009800500060da415f8b6705c2015c48781cf17be398c4518025028a182c3fe8733093e1e245cd87fb024615cc06281188083004c002800306d20afc5b382e100ae243c0e78bdf1cc6228c01281450c16252c3fe8733093e05443c48b9b0ff6048c05785730bda0c52001c013000a0b6c10c8041009e3704001404f802605140028991056a1dd40278313063e02ac47b404f802600140a289910eea0ad402788f7067602ae3e380ab1bb9013e15f801300ae00140a2899106d20b840e68131056a040c0274131817e0ad44008b530cee2a7439a88f70ac6032c4b4831b0a7625fc6cf88cd00f318e44c3404f809a2a8a020c013028a00144c88369057e0b6c399814716ba0d2c18f8dc107561f1c47b4005809e086402083a90009013e1b480770e660b6c5d4804f036d01061b480770e66158c15f8219000a051c5ae834b06260c7c18c83ab11ca2dec49e400580ee1ff41b48733093e015c12e80250c160afc3c488690f7a1c9c09883b7075e21fc0208079000a13ea098c3690e66015c7108a45035a152c03c40af80ae00943fe83690e66127c12e860b15520afc091872717ba30aa03bc13106d20afc16d873302be01dc0a38b5d009e0d2c03283ab0f8d01e602b87fd04ba0da4399849f0c1600943cb87db0f261f343c487bd057e07645608239015e04ac03c817304a501de02b80250ffa0da4399849f04ba182c3c487bd1552057c09882bf05b61dd40d3804f10d2000c3938065100e0eac7108a45035a02bc2a58c2b025601dc5ee415f8262051444d881100821ec44b8413180ae00940a2860b06d20afc098889b11e620443fe873300820c7c0338b6104ba3862098c15f06d21cb419f8733009e04c40dbcb5d000504c63ba82db062604c40324003857e) (q (ReplayFast.packedGroup 6 0xdd44b587310d0a2bcc4b742d78cae2a5c16b89a8827f03ec2a08b7d027e26840cf8545889a00420abc2cb05ea0bcc2a2835b02e6039c0ab801702820352382c4350df31f4c10044bd830606a425e87768def130413245bf94b226c44fc86df0b7d19c639286708de701743f646e1972632fa367c0dd01fe2f9a35bc3cd1885099e0d681da812b1c0c04a8a2b04cd1a8e2fa8aaa8d270b24583468f810a1432341c7371b861a8a1cac3950ffd186621f86188cbb1af465c46598a3a338c649463580d2135c13489b88c3f279c6a143d787ae1bda304c52f0c110e7e1cf861e8c631f944668b0b002118b606e830c8c4b1af465c8d8a8c3b023c1978ddd14e1182e168860b00210b960f7832b05ca2f6230cc6a90c41054e0a984ee8c170f3c74d45ed9a7a33cc43645e98d0a1a0c13245cf81e614722e4ca070cae09922dbc4c7086916c625782648153109c132400f801e2e6a00ac015001e02a22d5c015001e1fa21a1c015001e0d0a16bc00f002a0b5a260c00f002a13022d4c00f002a1fd2061c015001e030a2b9c00f002a36fa2a6c015001e1b3a24ac00f092905e6007817887ab003c1ea4009802a0022163c015058d152e0078015100514a600a800f10c50e8e007801507450966007801504b1144e00a800f0fad0206007801501010df6007837c8a0f00545d6417b801e05ea27dc01517b913e60078c1489df003c61544cd802a1df2265c015001e2f02263c0150f0112be00a877a8937005400789a2886b0054007879e884f003c00a879a87b3005400787948793003c3c443b5801e1e5a02ec00f00b90ce60078792850f003c3bf4265801e2aa2108cecd17a624120cecc730d21048e32089828157006c12540998a82069c5d084e90a9a33f46eb4037834e37c201acbf30bb100ce2d18da2805f17cc54840158066228c00a8893005e16945028da319ba04047418010806700cc43980350ca2220a01ac02f0a5e28fc00a889308a226c44fc8a570b2a004410a874d0d7a18d4108819c806700cc00a88930be6083475f802f101600fc1808b35142d00ce44780330c8e220a019c0151126083401789f908a20a1c4f9402f802a224c0198035110e00bc04c8873015621bc295826510fe0c940848037017e21dc1068e8506560b246758cf1111e0404323888308a2269c5c281230b4623347634265867209944474339813221cc00a88930c8e220c19bc451065e276441a8287959e0672132c09910e600544498235865e202a105c2b51a2502ae04c8873002a2a2444940998156192444786511106005404c889281571944441864f1136086400a8893009613a42288b78806f00cc01a852b196500be00a8893005e00dc441402f805e1944439402f910e00bc43b8015112608d422b85a5134e220c055886f063e0992055c5a50a6e147405580f30de6082c77342658a4e00cc01a8cb2846b005444985a5134e220c2938033006a146429b886f00730c7c659402f802a224c01780378b4a269a017c887006e02d444584ed1106149c01784fc806f02d444580151126158c2b3889f0b4a1d943f5873f0d6e297471e8011095a06042eb402f802a224c20e84271592223a00ac01510de08d445182871a3d005611a88a304ca328400a887f050e08d44518265020602d444583d907a20f5c43d80db0022272c44f836309c6058429784ae802b08d44518265078e0a1c00a88970bce00dc01c802f0d7a189200ac6d70029099631d889a802b2b5c00a875a846b08d413282b98b463172132c2b9046a03ec29b8c5d147e16540088a391b4d08d615c886f006e00e411a88770c720cdc44785250a5a14ac44188871dbe099219bc31f006e00cc01a80390c72223c31d8a490212226c44b80cb0bea1a544438a690c7e220a11ac3370c76226c19c832510fe08cc11a4339806600d431c8109190e223a19bc52b110e0eb411a423383de36f419a81ef056a08cc5e88c3f07261aa44dc86210bee34ac21d80d500990b963548b6c85a717dc51042878c72223c169828710ee0b2431f8641110621cc29a81ef06561abc5e88d67152608245c6851c85a718e4447828710ee0eb415cc64110e50a1e14388a30c761da444d4287806e00e431d889b0ede099431c888f0bea227c0018ad510f5002e0f7800b0c41099e61081ed164509965248896846b18e444741e38bf217dc5a2418785920834678832b19d62ad45c882f482e7023458f41518c3a10444ed40ab81b6349a04cc45113f5025e5508730812b14c421e88a480ef138c5c085d080eb161428940738eda1a3a038c76900ab0ae458c86e31029014e2c88510803b200400e86ad13b9014666f80df17f9003e0558099012e08d4457800f116e01dc75283e506c20eac45982d100a205444558095012e0c24188833303c50146029805111a5014e00788b7046a22bc0558ea506c222cc0b98bc311ad0146038807300a601d4028805502a222ac106863b1435028e133849a80ef149400788b7046a02ac03b88a70a5614b445f88bb14ae28fc00880a311660b441e688af1d4a05cc1af88d7190a0f7a051c00f116e08d445780ab06c23a9203bc00f116e02ac0a888ab01f6302c62e85a30022369c1d58e38809f069c197854113ae01245bb8ca501ee1394037816302ca212c00884df174a336a007c15111560cbc11a88af009e) (ReplayFast.packedGroup 6 0x2d520c0c7750f0a1d145958a2482e31b0c6f7896c812318ec4b68701146e193463c894e805b010448c818112e605c4016897109c609c40ab402d805a25d40c0809082e300b40c0897502e225c4048c973008221343ca809082e306044b981710082352433b823c830300b44ba81710756060412989711a921e145128a431655094e0c0802d12ea0eac1298773075627741f5858b054506060168975075606046ee4271877a299a129cb870ee609c20c0c77309c613744b889dd051105c6020891907ee0a2c1f4817103020f041e5892d0022138c4b8834d028a25ca0c0c97502e2094c4b8839105160eac0c04253851601041298918872305c41458041123228dc129c4e30e2600445a883bf02ae25ca0b8c3e907ee01040b8897104a625ac1a689730d0e08f61dd823c869b1d0c410874085132e1c138c62712dd094e3cf817112e2010448c825307820514496425382e225c414583ab12ea0606501896d0be606045018cb912d906063a7889d0d8105c60b8828b01b605e6614897482e30fd41f783f7008224642ec85d70b9625cc0018091877624b2020c09112e21e1c19487750082240c32886410c92253c4b6896b0be62ce4146879d078a36a2020c09112e20ad4020834d12da08cc3d5414d84ce25aa086c6510c8219244a7896d005e25aa020c09112e21dd438e8b57167630fc4a780410ca201340c08902812302444d7892c8123094c138897502de18ec4b6870101221d3c3a886bd0d8205e40a6894f051233c416a8903021a23ac0228abb02e10a262fd83c31bba33e44338ad11bf623120bcc27112ea094c31d896d0e6e024619482c9109a0eac1db8cf11bca2874086895d02f212d4755402b8eda00ac43880910de20042138c25308c225bc33d876d05920ca41e38cd71681094e4b9825312e621e43b98a7513ca0e541388a4c829b1d2c1c8896d051205343d842898a6a0f0c6ee81fb9bae2fb20a6c7870e960e444b6832905920c2450e89af1b5207ec080892d00da2354144896f029a27bc57a8a49076e12fc2a5428980d61b6c34c8d2d1a9211fc144801087230ca4164853515ca11444d3851f1bae1ba46f2414d99121b444b88ae512d9043619482c9173e240c08682f30722187c0a643918a5e161417881e9029b19244b5410d8652240c1af8391187e0dfc639892d0b7623ac0ce80bf0a5e142421c894f0a5a124c29784f702de2134022810d032601d44b88c750e66053427745bb872231cc61f81a701c214f42dd850b08722a0a2e4c64d129d10ce323894e85e310cc347428185e214320eec323064a240c47582c9050105be0b782c90b9207744b586af064e240c442896d04661ec631d89708d5f17240b7831311d61ec43578ade8f6305bc29085c882f33224213817883bb17240b781dd064e240c32189710eea0ad43c386390e3a0d344b641dd83ba1e9e324890283bb23ac0ee816e8b9305bc49f83250f4e23aa133c63912d9077618986ae82df246418f88eb063224fc189883b02ad05ae6eb8c5c82af000c496414980e225d2095c28506a9029e1ee833f000625cc05383ab17561fac4ba40a786c20c641f182bf05c205240ab8bbf04ae2ab41a48adb035a05ac053812b0f761f3432181d882af0d8419f831907ba055c4ba8bab15f6041451e83e307c205bc13e854a82af16940ab41db8c8225b20abc971000625cc42f89cb07ad046e49f88eb039a046c1b989a9146a19dc458411b8c0e24fc2e4865709ee073442689190f620d7c12d836304ca0ed449687cf059607740ed826705f206c40738a5f00b225d40ab811b12de144c3a684bb0cd11ec630381cd109a1cc433b825d17d20ed44b687cf0c8207723d6c5eb098d1eae31c896a8f4f0c4c19186af120517262b78a2d0b9224b23d1c52912dd1e7e43c89728f3b23344644437919a2eca183c307156910ae2fc8aa482bb01ac297815c831b06345dc40c98a12143421c80c900dd0d4666380da838f1cac3b0866f06a219bc3368d4b038e01fc21b80bb0a45078e29f81e2800f38a454f4001800e0004215479b893a003a35fc6bf0ad6159c42482868d7f21344ae856f050d060627184e70eea391461f8a190302069446086be8f2f16943a44795828a020448c4793887a14ec274878908e207b402547898a7631cc60e47878652139c2718ddd1b511e166ac8b1c8f030ad43d1477f8eea0ad44e08bf08efb07b4610477b81060d9c213411d833e03dc08e46f38022138c2d18e0e803300640794503804e008c281442b8de610aa3b3c7c901b51d7e20e886a8eb722041ac4737991216aa275c80d095213aa39ac9ff11fd0d5e09b83568e4b1c940cb46e9878637ec6ee86e91bed1c961ec87c48c27184c3954399831e2302166c2cd073112263ea849a850b05640c240cd818a03342d8426988a612220f1c43d03c629a2118c0a5135108be22784e108dd087611782690461055e142811b864625d41d9884d02de0f8c1b1892d06be0f943a8859504b2246427b821902360874475411b859614dc07d82d5065a1cec28d8d0705e6046c0f48156843b08740b84685934e25b22e4c3fb0ade25bc397868d12d614a62fa8ad4850b25d414285950a9606bc4b689a705af19444a74285864625d442681050ea20a14496842705ae246429483fb12de1924579896a8a5325d442685290b92))) (q (q (ReplayFast.packedGroup 6 0xc440aa828f042a0d541ae8ac702b20502047c0db011e0f4405a828505261e5a06dc2d1016a0f4406d812b07960724395412b9d36061409540db814e0f4416880b50622036c10682051d3601c40c48ac7048a050206dc2d107a20c4439581c5042e18a406d8748814f0f441688e030622029c0e18551051e070477482168383380c16883d10622029c0e18551051e2d94126806d00d209840e0828314bd070616883d106220f9468a85f70bda004437184c50e91029e16883d11c060c4405381c1051e0d3c74d40a780e20b441e8835d1c060c440538e0d050708340c483bd16ea0042053c0711c060b441e8835d062202d414180a707d2023c0fe821685070b440c4828313890fa616883d1062229543cb43e5842e1b747778749099e202465741859d3609340348184879734dc053c355014e0d721abc1f706ad0f0616883d103b60ef606d876087370c9447b43958dba0ba21c8c59500d22c946c48dd3130e264c4878a250c7a26421b8c50f05f210540df80fe869b083407485f31afd098e05a80288297052c1f28a3d01061c920ddc1bb04c50c5e7248a48854712cc2cf424580d20564122427585a22e3c62880fe84a711dc23a85b081932c8c0644239856209d2094c2c9061a04a45f3419586e22ae418b80f082e30b4456a89bd0bfe17f443680ff19d20c420b7c5910c2a379a029c39b087e014a0a6c5450a3105262fb8a1282370b0c263410d86520b2418440a782b2005a020c283002100b60f785f31592186c25886a4805300a4020814c805300b449f810d12e200a44ba8071125a0d8c3b4816f008228b42b180a707560f5c1f184e314f9029e4b8802912ea1da4020875c805305244b58971005225b4572894f0ca2240c01f8d051a0e029a014c63f0c82253c481814912d6043401689710052010449f8c5d11d614ac053811b05ca22e448c40a7821a00b449f80290cae05bc27b892d17560d8c053414992e218e44b68ae5086504364b98971005a094c49f40a787c61cc41f0873313da1afc2834029805a24fc086891912ba05c4053892d005220744ba410d821a05242e48970829325740b88029032a0524496419592ba05c40148975150a25cc3b48041005a24fc4268363145a08e41d5875c82e300b449f831902e100a6014864f12ba0a8c4b58903032a0eb448c41ab8a5e2ff20cac029054625ac016893f05b6029c496819512e60b5c4b68a03076606aa16bc5f315a906ae016893f0d8e0434380895d00821b0c3a6854b0a5e2f3c46c84b50cb10656014802d127e029c49682a312d60dcc5ac87a2805325740208029179e23aa014c02d127e25c44ae82a312d60b5c48183ad1232029c4968bc312e60dcc086894f109a2a5c398849f005213bc637896f0a9e18fc4b6402986e6016c0ca802916c206ac16087df0f9607621a0c52d14950b5e08682d6861f14bc17842a3821a10ca133c27d0b55094e5e1892d014e0a8a11cce05012637cc277410d84a625b408687b0819308e406442439b66090c5f3410d92ba14ec274826712d610f4238810d120630740248c730f260a263558c2084cf099c129c95d008226c2121c0d7010a0cf20eec2390d1d076e12385f5136905c60ee891880831654016893f0b4a25d40208971020a2b4c3a6892d02e225ba0bcc7170b861c62020c02d127e16944ba85950512375c0bc82d1008234641888903042a076a020c5a31bae05e402085170a2a0a1412986ef048625ac4b680ff0c7e253c274843108d10a161688b1f050a0d72151ca85123105e62d281788513041449642538c9218e44818ab712d901065a685a512e900b61298975005a2d3402042538b4a01020abc33105a23112020c04112e20536326863b0d0a253a020c02d0eea0104383818f12e6055c2b18253029a175a129c02d0b2a094c4ba86e501b5094e3c1802c831f1c1c38487750d5a28944ee858d034a10142eb8299031e134c0084157953201020a6c041005a06940d089e9119a0532020c2530ac6055c4a7880109d21dd4020891905460a24153cc2318e50a8e0ab894f09d200b435e8a1f0a821dac2ca874d12e90a264ae84e911d6012c187852b0a0a107434f425384a625cc0208919000624b40ab894f09d21dd401686bd0a6a28a40a44253808224640ab894f1002240c274877504a61d14529835f070a23ac507892d06822572129c157129e13a43ba8c231639055e0ab864712d5055e3ba802d00822464328863f120625b415a820b119a1c7c4b982a702ad08f615a8a64812313a438a402d84a608f44b6802d012225c414482a30efe1904481423d805a02444b8828905461dfc11e89730eea010448c80c70e2a1c5c27382b300de000c496812f0eb62fa2129c23d12e600b404889710eea0a2415189e9034a101438982ad0cee094c39742a392d602444b886470c92253c5a98902851308f44b9809112e2010448c828909ce33140ab428986be0a2433b823d15610a261af809112e208f44b987750e360ff4156873304a7158c6eb85d6847b08f443c896a847b00b4048897103021dd411e825316a21714389840484a708f404889710eea00b43c28745144a069420282b50f4d08f604889710eea010448c835f070a277449684e70d5a1c6c15a84f5120506063ba818113ba162c27386ad0bae0ff438d41818eea06045a88a250e26) (ReplayFast.packedGroup 6 0x5c51f8e7d14ae0044107823b03960dc43a3826d05360c041c8851c802f08fc55f8173002d15162c380ad00de14c42bd854d0a8a14222bdc23f157e05cc1cc817d002e137c2bd45e38b0e178a31ec65b1cb918c66ad810517ee1d32309c4a90985178e16487470c261f9a288c4870bc50e7e16486e111b1014e32f838b0d6210fc029839f0a210bc6178806e87b72bc428e43718a6227e4589837084530b240f082288607239c192893a85170b2459b8cd516260c0a114c20507420c34114818b05160f6a314c1a70a7a01d2311c6b500de2c8c28681630e8d18567638d7c8c1b1cfc3a18273043a13144e78e808c1704d43008b2d0279180623886010cd9173e2ff866a8a733b7c04a40498a72012457589ba896309046c38271096237e22e5c5371bae172c2e74381855e0e041208e8a8bdb11dc26985ec8a8319b434d844300dd00662a08539009226ec305811f002200640b1884a8c1703e44dd460988ee08722a0c04909be15045bb8ba516b517f62f987e48bf301bc09a84c48bdb167423b85e388ea08722ecc38107062ff22e5c53718711726221821c803309ec00c45c5989a2b4a18ec2db063a019204ac02f012905164c48145126516ee04789368857188c4c840958a6210ac18d8a910bee36cc28e85951b420254215831b152217dc6d9843d188e158c2dd8a05146516ee21e8c470cee1df463945b199723b1c01f45ad891608720b7c53502dd0c862b18acb091509fe6f28eab0615086e0f7832b1acd05be0b7851f02562d2c07f420198ba05542978691147e305c28c8c3708b6138c2e9407b80f6179c25f84bb149219a413f81b306c60ebc100832104360f822d5c5a302aa14bc3488509182e1f8c4e68d9a8b5304f426242c798ba28fc67685d4858b0b1416345a180da01a4263459f8be618c20a4c45b0fc6052428781f1013d031e0aa85890b0a187c297851d177628fc64980c718c1164e3ba871f16fe17342c9459d890a123403745939bba101211ec7750479163615682970e35162e242848d15ce1dd45bf871f04e237f22bec4e308ea175a24ac13b092a13122bdc4750ba515e66fa8010826f04dc0c845778eea0ad40d08a6513f9105e20b8c5a8487037412144a595d237445e7404189ea0102248c1c5098a1294248435d83ee004476c8ed306b9158643e84950c610d661068a4e85271c7c67d871705320a4c1ac8355026a1ca45458d148ab30b4456a8d3d0ab2332430585511c0e0714226807e8abf04ac625416f8bf22c6a0b6c1ef02da05bc310435d827a0d722aec67f0cfa09922adc14901090b3672682cc85a72bb416986ce8ab304f42fb872a83770d6c66481ba8aaf1dc471a4551892a11d4008454d843a365c014454597ca2c3c6f184c48a8717fc2fe80d68a7f14fc52345158bfe36120fec1fd0f1626520dac667036a242a27ac3d70de21d9c27a43518eca0d420fec289059207f40208a5d07ad07f60fe87550eae0f5c27ac4591bf6148a0fec289059201063b381fd0ec230ec020428985120f4449084658c9e23e2144c2890472115c11c82890bfa26721e8c239072b1da41ca435186a21d72144c2390512246c06e8ee8851316943038239134e32c211cc91d0472093e31c891a847324744cc83d11a72119448b815503db18fc48a41e78562079c38b824f03da08e2127c293049d05560aa879305121e22232c465124635d4419826287a301c44cc43c187a20b441e086ed171e17b2232c02b15ba266221bc2db063e398400188f4869b230421b42fb85920d341868309196a0c0c0c585f30bfa2e4400888a105ea0f3423282fb0d5a35521a6c5ff042635fa17dc32b0a9e0d3423282fb00de1ae41ce8186829b14d46eb814c852b1cec14a82d4849b244c1268ba9063e250c47281c118ba03ec0b589450b2a1694647894b07561d4a1fec3fd0de90fd619483f4827317d409c44eb8e46183226ecd1f0c1113562768b0286070c0418144d380d23ada263c5430b25005e2a18016891f150c24740298abe00a2262c55b005112ce6d58028827b04f40144487890e00a2258c557005104d609a8028827704ec0144481890200a224ac5a10051124e2ce8028891b15f4014448b8af600a2242c579005111fe2bb802888ef122c01444758b5a00a2238c48d0051110e242802888671c044ca43fd8bfe1bea1fbca1509290fd61648cd687df2f8c27543e98a563152183c76f14f5001629d800486070c0c1834341864e0d02066c02301990cb61968d1a804b00942d443978ee60e5a013c0270a990026013800887cb375c6b043cb87862a1a0abcddd02ad09a63008268877b17f45d8439985a22c7a1a7c53117450ba61958804803b1dcc00e42bb8656178a148c5f919950a162fd86ea815b163c05641198d420462141c76509a909862ff8b0c84471044111424d86262ea4489831f145e2392122c8cd0309070e02481c2828332a41cc8140843b156401441e38aba00a20e4c0e919aa070c7588888838b158401441c3841a03a4546821d05762cda0e0c0fb18ba35e46eb82091b4e050414882990e52037420b86748313244c19288e118ba16542d28dc11d221d320c2ca610e52206a0aac1e3087a14fc45289e8828303ec199830c825717dc2fc80fe81b7021434784430a1d02d63b486d705d1023e05383d105a202d406d808b011e)) (q (ReplayFast.packedGroup 6 0x14ac04d8a850d2e194c3b787010106046c0d7836709361f540a58173075e03320b9c639125d052e48889151bb20ebc17684e90d7a068c0a540638016011c04d80b300c6250431c894280c7002c02380b3178601f404d8a850ca61c040678083023606bc1b3849b0faa018c1d7824f019b0afc1b08ca71559018e2768a850ede24bc488806305d60774066411b9b8e24c448e83a30e9e09f472340cf8ede122c03140b380160a3c023407d80fa026e34b876f019e0c1a03ec00d12be01f4048c63912c101f60068a85122e24f404d854f1cd624aa023c00d00fa25a4005876f01221a9c18384ed178626340238af9016627c44c340b380fa002c0488bc31272252c023811a815b109420f82c4812301f44bf807900fa25fc4a5800b0166243c08889390e7a2a14492407d8122002c0568bc30ede1a9c183800d127a13b403e8943128a179c0b9409180161dbc05686a700fa2f0c0238dd30b2a02441d78afb0d7a3a447348716812324c431f892909d2024429a8c5d141a0582183c48b0e7d05ce5428c7e815b04440b980ad001a011c1f9830702dd0c8609f88ee860f13b45888baf125e18e449841d189da15a43d040cd8ac62c7419084fd04a2108c06641738386002a056c00b001a2f0c0e1804702e62b940e88211151202b46848307125e246c476836115290c1e2768307075e1d3c35e8a610bba2ebc5614307922224a460188e283a321244b1895f1256245c2f083af1c4a1b2c3668baf155a2b6c0e884ca82e724f40b9894485730ae46384147862602b45d48cd501ee0912067ca850d2e1dbc5e185f513ea1cfc0a38b27019e2c72147c6970daa17ec33781478ede018c0a3862683871dbc24584930c1905ce4a089270f1e244a0b7cc13123504465e1800a819f09bc6468673019e123a04dc5fb0daa1a5c3b7869b163a1d145048cc080fb1a9c3b785f3088e1d8a023ca8500170a3c0e1804700160c6408885f514423a6404d863b126201f448e411183860a3c18c800b008e05bc0888e9882df011c14782c91dd205cc088c09b0c760d62005c047051e070c006800b06e21a742fa8111181a05bc1838e9d08921134593848e86e3095c1b8894b12d226344c3893915f224941b089f100ce13b447b838b892631721b8c3590c7605ca1accd8b1cb505ce4c8894702e6385a199c961123a019c47743198a6a11442f98c30808f0a3c2948047051e0b44774812382460c0631d8ce68247048c4854047851e070c29a830905a23ba422e800d0602042405680470543264404dc63b130d011e6c58047013618ec4a1409b8c7625844c08855123a23bc276852b019613fc2b4856515a61b1c1a1855d04ca165c3f982a10135011e4a389891306011c490410985a232a41e6816a808f2594276821915ea06bc1a1808306ce16541ec878d18ba1ed40238b7111e6032c4f882c301e20422184c49315aa04ac28e43078e8e31f430d400b9d0a07bc74f81630e7228ac005430187163a7a176c0ad03822ea2167c4930a310b16162826481d317ec10680e91afd0a962288e431bae269a14dc64312fd0a3e0e18249932a0f4c11fc4510a6a098461c80ff0a3d083e30882e68387070c00686bb047e3a82088c20f08e2044211fc1c30a521aea0eec4ed0852320a0e1c1c30d7608fc0ee81c30d76092411f42578be632e401f829906b109562b4842084931934359423f9322251c0b9874f1b161af465c8aed1b95083e24985ac83f3107c08741dd8c9a256a0e1c6bb05ae02e20d4ce4d01ce15d208dc9251796314a088c0dd00b1043e160811a81af095c152404180821d9c27a80dd0ec2115c66e852280a7146428e84570a2a03ca018c60b02761b6a006c1dd0a5e0c1c0064017841208b2006c00d01f6161c2978509133e104406e8a3f0572004446c80d7041e043c1e680bf0062005c029823e802f1f8c2a18ec8801b236405f85870a5e142451f8031188230dc00b84d9182e10fc30980dd0ba601642ca8dd70b46003408880ad19ca24946b7894a822317cc10a85b1067a0c3418485170c2900361e6800c802f23642978a3f186e00c42c38509002e044452b8255085e00440e18595017e08fc0298c9301fe01a40d48ce483873b3c28c41a988a209842ff81f915a1014e4fc80530a39044601888d90a5e28fc61b80170b0e142405f86130ba616546eb8031047e18c43a686bd18d2339414789bd077a0372056c24d064a395a00bc8d91882161c2978509147e0b4400b8ad50c26105460c85d300d6375c0728c9312a20f342da8a5b0c09028e19981c280a7165467240178b0e14ec284842f08720f7c26c82551982014c0d480df01ae02b431180a3002e137c23a821d0ba6105c088846e80a71424217843900a6310405640a38e8e028c1cc423f924a252c6e08d6e84770c6412641dd8eca08820d4c2ed0a7e1a0c66140c998d60872056ccc103ee188c2f8874680a731040298163071a039406440539cba092403480c8806302b432f858f17fe02b4029865f0eca00c425684dc80a72a14029417393220ebc49a4053815a197c2c78053073a0e2c297839f0a1228fc25481a91a9e174c2ca8630815b161c31e8acd0bc602b40708172815b178c0568172839700a45f284c482e7161c29d850c815b038c2f180ad00de14c439685870ce2311c0ee842f03ca0b3c17983fd0a8a) (ReplayFast.packedGroup 6 0x24ea142cc390daa13c414285cf19de375c07e851c848b074c0df824502ed09862a385bf0a6227e40af8b910ac61432122c003004e29b449a420f86ae00420e9c177001600044c7864712b2065e29d84e90896098410782a480c716fc4fc853100c505de00081bf001609144be8177051e03464d4894080b7016c0e9829f104a0b9c1f382c3032e1ea4068428f92f60844000828f12f905de000897b02ee25f2122c1bf001609140ea83d30c92084414789a911f909460418250851f274401b42838eea2d1c6eb42518a262f141a14245800213cc1e9817782ee0842117c775006e13a4153420f93f203f446641fb89c6070e0d2809a837f234448d89210c8e2b9448a40378a7600dc6cf804b119a08bc59d817d855a004207ac4b30321033e27680ce8147032c00a400b8002002c051891712be259c4b289ab127a19240be89008147002c0e180a312362654000897d000603d402340a38016265400581c3037e08ec0fd83d30d76190c4a383730146190c47980cb041e1cc20fdc001001634ea0e6c0011a75070e00589950386002c35d41c380160cdc1e941bf80163b920cdc56701dd05f659e818e82ef151c05241738eea069c511816a82e30ad45a98775065e0b14115820903f629520a1c775100219dc619872f0926158c71941358ac6159c2498c6d008500c607d87ef02d5005e0a1868106f62c542498733006205ca005c01700160246048895e802f002c00b8b32824b04d458a8030804b0c7c29383a900c22a6c6408727083e0b04161810f095e0ce41bc83f70e61005e0928017004900e60e688b8804b00e429588ed000214d44be802501f625044078230807300044be88510e0205c40818015007105c6000897d0752214438088ed019620b402185630b3a1cbc0af850504a2194c3cd4043892614d42748e330ba613143ba817c802f002c599800b002e18e432481030642241a01cc49318d9005e092800b0a6a05c465d863911de14ac0658003105a24c41678231147e2b54224844d01da03fc0088039037e0aac021801682e300040b7c63913090496005816e81631dd440082b516a619dc58a86bd0db6066c04b405382ee1d42005c0010016259c48b817100060492005c0530016301c058821081eb37bc49740b18daa0a142e785ca80a7000400580530a4a149c6038959014a03d401e8c330461014e058800b02061c0429b8245014a070c42887fd125e005402941c3801602c41228a8903860842122ca8903a908c6249851c83ab000427940538926014a0e1c0a50e620dcc0af8563006e192447e418f800624aa0c0c5670e4105c60008967014a257c324890111ba1ff41b9892b167a24f2058c001124602940588c33122a03be24989a680172b9468480ef0016257c323894c824b37bc495400b95ca002c2a78def00020494497800312f90496092800311f6192c494412580023aba005c00115ca002c4be88ed014a032c39887fd09aa354c4978493077605c2005c12f0016191c473400b814a0c7c398837906f604941fd815f0042002c132412f8002191c4ac40ef95ca32c2058c6471235026e1c182828017032c51d84fb0a0213ac005404780022504118897c804f1dd415a832f058a091200ec13b092a16042ce400b8e4e0fa416082c3004d00060238001150a026a000c00b0002283c04d40018136002c53a81c3003a0002012c3310131007600581a7003a0cc41cb803715bd000600e800b0002241448488f912021784276872718920eec413801d11be012c0978734800300740598bc3000225e44b1891f126623c40ea82bf146100065e1800111d22384476878f11c500065e1801d0166002c1ee864910a2246c4af892f057e032c29584ed153615a42b289a50a022f7c17184f9004a1f04058800101de06640db412f89d214ac065800b070a1dcc54d85630aae063c512850103020694097841d1bea0044267846c841737d46eb401d813634e400e800b0ee21de43538bf104160b1a00ec00b051e026c00e8b32858f002c15a8771031e33ec5da829909ce27746fe8d44858b06841e28406851f026c00582b5003a09e2141c271080909e61978a89009a2a320eecddd04fd07062b18eec836317d4258847709a5068e474831f122d05ce2b184c48297154430484c502760042092c9790c8e255208dc891125d04464b2852712ad02ce70e80648137002c43c899500160f4c19b86ba80c72e44286404790f2002e04d811100150036095872a8017011c031800b051208ec0598263001a046c49e894309da1d941c782d9124e0d7c15f872713e215544a281cd0249046e0058b9d0296002c13184ed00c60a243b280b3071e180c15f82d906be08ec033872703a227ac16f82e1036203143fb811a8297011c0068996824b1a7441b8afd14fd011e023800a82370d2c092834907c60f840cb82790f7e1f4425789a50199044669c800a819f07fc3d687268167002c0238d391329026e292800b0eca16941ed407d865607bc2d9873b1acd018e03182fd0015018e0058a85132a011e14183510de20f5a005c04700c6002c04d897f150a249400689691296044449c8af906c21cf466981c1121d018e005804701362a1434b876f00fa018c29280b30222033c4a08943124e244c2ef8ab30916124c1638744819f002c023806300fa149c0598111019e)))) (q (q (q (ReplayFast.packedGroup 6 0x9d448880170b3e026c0b489131aea37641d7826707c100e601280f5002e17cc380803d007209cc13e803701ae0d8415f821900ce27dc13680bf08fe1a4201cc025002e03d42f9803d092603bc2cf8a3f020214bc291818f08ae000c49388e30072276a01ec537007903d600b809b8be61f94249859f1bba15840d08101164203d201ecc31007a08c2012c2990696005c0bd898712d2026c24981d3124a252c1b98865152e158c2628125131a179c62e813511ee256c06582ff0049026e4c381b1013632520bdc17b123a0d2c48b8299002e083c0e28beb123e179c48982751072195c0d7874f0e9a0ecc2a58641097612fc330866914920f540d986f8841f247400b81b10136190447c417b871a083c1a5849302f621541178981128625841b9831712a62a5c398857107aa3174477833303f228d218bc943045e04d454b417b853205ec1c783cd002d05ee1c6820f05320cfc1a580170c0e1c041ec83df092631741d48d0900420f9c54b89a9035e15cc2b1856f043a11cc1f985e70d9231bc57a85e90cd205ec18b43f391e2003c12e88b887cf18fc49d43df8a6a005c184829887b32cfc1e6c53506110e3600b8299038b1a5409285f5092613140e2848d0b3a11c42a0824103ee1af4720420f85320d2c00b81b101360f7c483822f12c206c44c0885507ba0e341e6895311de0ea41fd8c6f07b106c62fa86950bda09c410786db092a12140d8859c87bf0a6400b838d0772026c1c243db8c82011a1ecc1b7050e1f046bd409b847a026c662848d13d2162a1e6c4930eea069c70785370baa139c271859d198a09c425c43b989260494680848509890ec659e839f8c82240214cc2990027004c0e9439d8eea0ad4162817c85330d2c00b86070e020a641cf8d75073a20e448b891d122624441d78093145a1cc42b783a793da27bc007439d86960a641cf839d074b000c1d1c9310c7e24a21cfc49304ea09f41368037057e0d840338c5d04e50e7614c834b073a245c4898911026a28b21cec2990696063c09a8db48533005c1c68299073307b448e4299802e0e3414c8397845e0e3e31f816e8533005c1c6838f05320e46001893106e3190447d42998eea005c15a82990cee27a40d2837085330ad43ba8bf119f60a6414b87c7009a22521c6c775092638cc1c6848d13d10e3e1a580170d2a0e3434a85f50946315a1c6c775092638cc3ac82b30b390e16320863f11fd0a4e001893881370ad411e8775198a0a4c4f481a50afa026a1b8c7fd1c4e025a0bec69502f90d662f48c4f04c90d5e2b384ed153600521aac0cb048f190446f418f831e09b2107c1251bd619bc33685410c02091c23b8383041d0d4638585d2869714bc23f8493059e317410e804300fd054e0a983bb0692114c44c41fb8daa1dd415a8bf10e3a07ec58a434985a231ec1e58eaa800300042d043438002131a19bc001086d0c8600084bc860f000433c42fd80023242175c00113850b9e0008af685c7000477542df80023b8216cc0011ad10b1e0008e2a855700046e242a78002364214fc0011aa90a6e0008d6a851f0004430428580021dda141c001131509f6000894884eb00044914273800223d2136c00112cd08de000898e845f00044c241d38002264a0b7c00112b1034600083a6819b00041d240b1800225f2023c001121900de0008936802f03244ca8001006e246c4be8017016a02940688add002f00dc058891b008e000401b897d1236000c49780b112822a5c4d4849f0ac6194c005852f1aa61c044288017001e097421682e681630004058803712fa25fc06480cd1d1a2c444bc80a50e9a0ee439740cd800200dc4be891b0016000c49781d30a5e28fc0be40b18192002c23f87750a5e09b424985d50ba2326c5de81a509c61f8c22d809f0a1501de0008d9113de033201bc0c9006e0a2431c89950002261405a80a515ba26a44a140378192265431c803702de032448e894306e62b044c080031262002c11b8b32806f18e40b780c9130e01dc01b80b11665074e2978b150b1206941c182830e21054e29782d10796074a03bc639006e0ad40b780c9001613dc42a891d1302054c0648981123a2154005852f006e0ad40b78b110eea057c5998563167601dc35e86ff13aa09dc2a4822e82a7029426d815f0e622ccc0a98b3b092e1af44ea422f814a000c175872709b6057c34082c30ad608ba136c52f059d05be00080c902dd05f63ba86db0e2a1c5c271817c84a71dec4298264846f000429782d1147e295c36d80110b6a0f34123835504ea2e3c5c581590462123c75d422f84ca094c3e88236806f032465d40358a7613a401b822f18e609cc136871d119a068401a40c9808203220cbc001175e16ea064c0c9032e0a6a066c001129224dc6c880cc832f032438081970d7509163448c4e83a7375c28c419780160324321853b032e17144bc41978bf600cc2288c2682ef000c49a40d78002252449b8d91057e0d8457d81051c8e2d8c13e84c10fba035a064c177001603bc249852f08fe03220bbc1bf02ee065c0e9897b001614bc142804683a705dc0cb802712f5065e0bb81d31322002c0cb8ed483a7074c0bb81bf0006091414784db0d02217449a894706e626a412c80831aae19dc34683ab07622844143849b041a0b4425a8eab06210a3e00581970a5e0a1405289a90c8e) (ReplayFast.packedGroup 6 0x5c00485a70002074c492894b06e61ccc2b18567040225a202bc83312d1000601c8025013a028c000883904ea24744898915122e159c0eb873306ea01da000c0a30072009403a80a3013a00240b480390002009402b828f04fa05bc13684ed0a4e075c0e88367035e1dec21a826506de019c605827280cf32040fc8c9680af1c0405580c7101e015c6908066818f210449e893b0a4e0d5a055c08b011a005c38081091a1200841ab893d05a204041e789a906160c4433b8205043e23143f18620814704ec004409d801214d451f4083893a0dd40074067811604041e786d2801300e401280170012074c492894b06e61ccc2b18567036225a2004c009073200e4012801700ce08bc4a183730e66158c2b381b112c1019e0338009070901fe2b181b080ef06bc1294067801200e4012801700ce01dc03a4067801200e40008025002e01fc147827d02de0d9c0d780830ef610d43d9810904e614b403b819504da13b40eb8c8104ca107c1b7810f00cd01fe380810900fe34240108357167d01fe00b80778a5e06c42c285891a2a04ac69940098072000419f8025002e0554004883904ea2474489891700b7159c27687330e5e0dd41bb81af06ce020c129849b093a12643dc8d3e801314d400b815509d200e4000802500b601d4004833d009611bc226844900221adc367400980fe08640aa845d0c0e01dc13e826d04e60a0c276852b0196179c54d87270aca0b041618501035e0d9c04180090e0a102c524407780ee159c2768a9b101e239203bc4e902aa14d403b893c80ff14d427485f50d2a117c36d8cd90cda1c6400884c9044a11ba03bc8490d022a5c4d481af0ef6158c2b586770bd209944b1809d19b2064c6eb85d280b7005c0aa8039004a016c03ac22f12c2203c4a1405b827e0f6c00b8025007204fc081815500ae159c54b882a80af24f4424890106e61ccc2b581af0106016c129403b8c7e256a01cc001004a00e413a883907ba0cfc00b8013122a00ec1df8075013201da01dc275002e004c48a883907ba0cfc02b803b00ef245c47084ed106630cc0eb83e906f900e601c83dd0002009400b860700ee05a42bb83bf00ea02640518273051e05bc023826d019613b454d8c810ad2107c607807f036d028e68480170aee1c04010835701370e7c4b040998b4e06843ba853701f2383c2ea819109ce056c1a140758b4e06843ba852f00ea17544df89fc80ef00e403b839680ff06640a1810f0f8501de01c8001004a015c01d8d0900ee23bc421896080ef342400b807707620d54416403b8eea14dc0d386f3055a37d4727835f007501de3808b3d0136159c2768d0909fe008c05140578eea005c29785d900ae162463989e9056601dc4db85bd0b9a352406384d1177501de3ba81a7081237d420280111bae0fc202bc52f0bb21dd41b28c170a1a0044138845b055a044c0e189508073005c0008025002703143ba8039002601dc025809900ae33141fc84aa80ef00e429a815509d21dd423784e5089a0d0c00882ad0385015e3ba8a1f034e082a009c0390a6a05543ba823d056a2d4c1a181a50dce070a000c0130002015c0b4802500ee01fc1478275045e09f415382bf03fe2ab467f82df0da20d9c0d681270b6d01fe03b8001004a005c303870100fe20e40e2891c80ff000c03bc00100ae00943808037122203d409d817a8003015c000891d018a07b2000c05703421dd41ee8169011a009400b860700ee0afc09d8003051e08bc13684ed018a05bc29389df0bba17ac2f385a70506074434a814304e614dc07c85d50a36000403f80ab08b5050e0658c8114620b84212825b050e0ed43e087cf033206dc0ec40c58eea0684062413b8a5e28fa03bc1a10eea1c0401b807702f6031627485a71ca501de01b81a10eea023400b81550b4e14bc2ea85630b1231cc39989e905660d7c6b985830292146a02bc025002e04ec062805703a609d411780370da20d9c0a1827d00ee020c244414382de158c0a1818f09da149c54d84ff02ce09ca0a1c0370b1231cc4f4814306be0acc2c941438a5e0afc17080bf0285015e0628399018a04ec2b1802500ae36d20bec5891371015e001805682871dd42c48c730a1e27a4159871f16fe16e43f1851880af1dd42b180170e0205ec2c48c730e6627a4159835f02861b6c02b8d490b3610120a1c1e70721031600b8155004a03140e98925127230b44b440c5802e05540128143051e09d4117803704da05f413e82a706c20f8c1f084ed057e0b840628baf03fe17ac266850682fb055413684ed057e08bc0be89f10505050e09d8563004a083c48e8db5002e055448b8641028623e2107c003002e055401e8391153220020e2c913075e28b4049856b03670e9c37e41b18b56080209dc13b073204ec1cb813b074905ee41e892b1c5a0d5a09dc01702aa009401c813b04ea244448b8bd5122505e63f081d2827704ec14981d28277005c01c8535004a03d400182bf02aa13a4117827d054e09b41b084ed1c8e0f8c14e81930ba627c414186950db605e207ac01702aa00f601b8d0d125500e629a84e90eea2e842e881a51bae27a41568758804b005c012803d0071035e3ba848d070615f42bc409b8eea08f46628780807b17cc24987e50ac200f409d84950922123436a86950a8100f62f9834d06b900e600980250072)) (q (ReplayFast.packedGroup 6 0x244a3837300a6259442e89830016181c00182590cae203c54b89a9126a06bc5b183ab071615bc16888f3009222e41fb874d04ba1ebc3e8842700f6003a029c001007200044cc80090476005c00082850a5e28fc029805d011605745fe806d0986025a029c52f147e002411d801700020a14033815d17fa01b42618053012f060c0b085630b2a2a5c6ed408b80121c0c18d8165013e0394121405d802e00045e7859501160174175874c81172f3c57484cf0a6603ec2528d350fc6006c5e4405d802e000400487030ac61d343998bf906e63042029c00100122f3c5748595099e3394168814080670f1c1f64019892616742e485f88013002401580188013002413a8053062600cc18e405380320004004805305360b5c0644053803208d40644045876e211a004c001003200241898033063a02cc04b82268067006411a8031041a002c2978033147e377413f801119c20e8439482a908ae32ac28c8cad0c3a171c20040098032032411a808b08ca00640648097011608d41ee8099013a00240c089691092240403b82451a12253402287990d020ce41e487b30f8a35ec1a0810b018203c42cc8052801320c447b88e900061b142768567048a1ccc397837b06f219ec03b805d079234243f887bd105a13f40ba82dd0011027604c80190192025c0458235005e14bc0198a3f1bba004413b821500061e64340809d014614b401080a900d2166405340a99272243c168852906222634076881718c63012053c5f30e9a1af431740a38002256c422892900d214a42cc8ed10e99027641888f711c601a4294859917121d3204cc019019208d400080ef0369025e11a8c0715bd022e00c80c9046a000416b8e9880ef31e45a6830480d31b1412280a880330064027c001007308dc31d822e804b14d401285188033013c00c891d063a0c7c01888ee8033006401c863b12390156294801680931af46c581db0bea26d40a582410b3900e601c8017003220fc02788ef009206044b0815319cd012641f88ef00d2261c42a83dd0092258429580cb00ee0ea402a89070f8235ec0db810712a603b429a823080ab1e6420783a9050d00e601c80518002266201cc039009f18ec00cc0011306006402840498a5e0c2200cc0011242006418f804911e5006600c800110ba248400b8003126a013c4798055167a032c1ab8077865e0eec67083490bee121c28884530382106a039c76d044101a623080a680ab0004490800302a624d200cc00113060064028c6411215013e0008921009320fc0bb40198002248400c831f11e6013c02a800a80331494000801700d6069c00c80490a7201cc4c840498002005c035833b034e1494490801900a2000c0368069055e24d466283ff0756385c332838080330004035833b034e044400c804880d714944798b710a5a14e44ab404f809e29dc08840678a6214e2032c01700bf00040bb80358782023a004c40d08f10006000800900ce0c4c11d824d028e2ea414482d1030a370465e89108013019c000802700ca38740008067004e1dd41898009034e002c51180350a7a18a4541811f023a037c466801100de138c15984a10bb6017c2044067800201ac03383d080d7000418980610eea05cc05982b500d6249413a891d049e0e7411e80771d2201347588b7319f601bc33b81a5012d01ae0008067862601843ba817301660ad41628701063e09cc4188067047a00f403581a300ee01346848eb116e6375c008806f002a138c2468b2a80ef13a429a8801004a05c430b846880d7055409083e480cf0004030831302e602cc0058153066d0186176823b0311015618e8a77047500f61028c8a804b11242268ddd11310006000839500020f4401280b50506098c11785e700ce0182012c0010ed2015401283d104c6019c001803c80cf3004000406184da13b40cb4039800624c2012cadd0001007e2248b6e8013009c3ba81a70662288c004808d078a03dc1628403022a0acc0b1815701a100262f988cd002218bc77784e30426115438a80f313d2034c08a4001802e0004004803900c2019c0358025067a169c43e81f7079e007a035c0170002018401283cf007d009600b8001004a002401c806100ce169c4d3803d00ee21f419e808b00d619dc6e7827504fa09b46b1827281170404316406b80ee0cf4080821301ba0c2c6bb80eb00d601a422081f30c4101de0bc85f314c21af462f874e80cf169c04585f3180e14dc0cf80f90b96146c6948151150606e408b8bb304f605941a885d480c3167c00b40398be614bc61c80390b4e14740bf80fd00c206f439540618be62fa40be871080733ba42fe8ed9119a14bc61c85f3016e02ec0ce86910a3a16e431a4009804a000400b8039018a00241ee86070e02019c41c8275122a245c2b384ed0a4e13fc399814f002a13f4030872f06fa097c05680c30bde003a033c0170072169c0d085fd00ce09c443e8101164204da033c0170072019c4f485a703420f14080887d164204b40c84067802e00e40628701001201dc0b7826d0a4e13b401b82bf00ce09cc0658501116a28c203bc5f300ee14947168c39057e0da44e389da80ef000c41e83571255019e2fe8ddd013100e600487750bfa17cc0088ec31db20a344d98223179100262cf852f0eea17cc0d085a70baa1474639817d03162cc2000c039004a) (ReplayFast.packedGroup 6 0x24032800300ce01a4000852f140a2e5c5fe806d098601cc6f08563031a0c82039c139000101a6000800300ae01945ff807508f9019e001805700ca10f438180010ac631cc5f78de08007002400181fc80cb01cc004405d80021db419483c708260fd46ae840080b7000419485b3039d015e3c5800880a7240447d8bd511f9013e00082c903de0eb415d8e851d3e0cac549829f02c62edc03783d705621b8c27084d68093327c000404596d6000200fc00101c23334349826f19bd002600481d3003e0a9c02481d3045e27bc03082828013007c0248009008a013c49c894b00d228b42b3807512d1014615d8000809f0114004804f10aa24c40408982809f0114004801f0092181c0278065075e280c42e8052809f249c4208081128d0116004801f009201144c3893912960d8c02b8001075a3252022c009003e012402289311286013c5ea8960809f250c03f8a2c808b002400f804900a2013c02e80450092007c004804f00b6017600082e70c82326447e404f800201440048049075a01741b88045875e013c37e8a2d06ce27bc02286d113da127c3c8405d800201241d6801f105501463808009003e0124303865300ba019c02d83af06c6013c41986fd145a2124028405b801220f402d892a80cf249c420893d05ce13b4399872f06d60db4007855306ce01143688127068e033c21a405d8002012434a85f514d216ba004c01f0092002402e8061055500ee4b0852b11dd002600f800900ba24e44b48987129628b409a803a80bb007c024805d1262250c6e3836310aa01844c08731009e17a43a78b630a25017600f804900c218fc320805d07463a3c57d893a80bb00040308535046204ac15d88fd11f6363457d4053875e014a00fc01f045e019c171401f8092007c49c805d00ce01dc4b4883306be01e600080af017e20b4295803111ed01de0348075800214bc5cb86a280d3261c4c88d65131a10ac39787310cc62e542f383450a921c9a02ec075003e0a8202ace2f0001012e0008a910b220c6a01fc38512a61944483401f8002012402e8055007e019c19480311152007c70b805f05a60eac2af401f80020ca401888a90c0e194c00f8d09004202044ab896503ae31dc4198c3306d6003a00fc0010bea00c41948535057628fc02586cf1b3210c400f851908d609a424185c10b86377471b4031800214840188ade80cf0154024800d800208cc164832902e60034094403f80aa012403a800106520e2c454803f07263a7c169403f80020e2c19488a9007e0b24249861f090a019c70b83ab061601a407f407580aa0124000823309260ca41c587870252195445486cf03e21674595861f00d32bfc24081e280cf1994000806d0bea110c6d8824b0aa2006c40f8a7904390176024893100ba019631d893480c317d402fca2100010176000893104660dc202ac001009214bc5cb8bfd00da187a029ca03145a013c37e89ef00a327b424f800e809f0ebc0494049806a002c020804912ee25fc4a0892f10a2364c4af8a03145a024c2b781b2809301e4020800b0c72215449889431b8e25841b18a2d012615bc050810515f62d8c37b83e080830004164899519762ccc1e580c5029900fe0008535147e3664167400b801632ea01bc775000214bc5cb8a3f006e37741e185a306ca357c322858503ca350a01bc0010f0e0ca42978b97021a36a403682a30c8a16346eb4035845e18e40584017800207ac0f08c7305e1002e000852f172e28fc1958995166600142748a5703d60d3c00882f704060212004c52f08fe14342498a3f1a8e1312001c2db0003000c00488f90002000c32789208013002c00181bf00060a24492800b001232e401f86bd1bb1000e001800b006e0024001800b0476005c16b8034806f01040e94035801209f40058001006e0b6432e8afa800701241b9804f000600d400587330ace01044b44035806a0154027403f99723414597803e806b000c02780530091000e02480090476005c028805d0002000c4d48d1100be00d42948d6480bf002c49c89330ece13d45a7405d80a2002411d80170002017c4c84051809e014402ac04906e6002411d87330ada1e6450a8b630d8e01a2028c00110ba00243a582850476005c005802f00920dcc39985630006096449a83ab0a5e1a4416882b907de1422027c055001601241b980090476005c2f98003009e344456a800b12660e2c4de82bd1a99013e004823b00920dcc0008a150006015413180171322259449a825905a20144027838b0756242c4ab833d11e60c2c06580ed1809015600580090476005c16b84f704c601241b980010e66000c3988a15126a24e4344868b0cf609646c789bd09de0af45af4049801208ec0018049124d0146131800b000237bc12b404f801601dc00b4049802e0b5c005c04f001608e4024800904c601d431d805080a7000440789648093000401c8051001608e40248373001208ec00b803500021ccc2b187310e0634442d28a050a5e19dc51f814502561bb40e340518016002411c823b00c901260058009047209f411d8003124e0154047400b801600246e08001129624940e989a91aca000c02a89388017013c004806100a2012418082190092014c00586070012000c3cc863b10aa250c4b0893106e6103c32b810906660ce447782c10f9a076445c40498002))) (q (q (ReplayFast.packedGroup 6 0x2a00fc021001e00cc01a856709da002c03d8d0900a2007c2ee8064806b2cfc4b0403380160214001402f81ce00ba010c00b001e01ec001805100da17dc073808a803b32544c34013801e002c0018053007e048c0098003005a01ec01b801d006627a403380210b1604f40174033834a035a010c5f71695003e0058015001e02e404a8122801f002c0018049001d005600585f500fe048c62c803e801f012c01f400b811a01040308035001602442198b33132a01ec00780a502be30cc2b18042801f01ec01080030ca600cc2b3801518ce20cc6198079093a183c12f800e811b002c04e86390075018603d8092808b018402280028117023c01889e90112022a041c08d0106258a046c25106b217a450040838ace20cc619808318cd01f61af808e808b00dc56a8d3d0bee04ac09e80bd00fa27a4045808d008a1562045c08500aa29e40e54049804e025c30c89e90092016a03cc4ed0a56095200ec3bf003900be01b8cc9005d001e2498007092a302446685cf0b51005e2978c3900f2022c00b82070bfe173c54081df045a375c639870d0e1e174201dc07b0075027603d8e5880eb000c019c125003200cc1208074800306a400040998376000204bc16d0001023e74f8000811b0b4c000408b81b60002044c4b70001021e4cd8000810b0b9400040818232000203fc3ad000101f606c800080f32e5c000407586b60002039cb17000101b6742800080cb2a9c000405f9482000202dcd71000101665eb800080a72d24000404f8f4a0002024c0e3000101161778000807b0be4000403985ea000201bc2cb000100ce1c3800080630e24000402d86fe0002015c1e90001009e0f78000804b0cd4000401f8656000200dc47b120100361288358800f124c10e40058772000e00080030626003413180050036001c1648025003e07bc7428e9f058e058c1af80cd04d600f402c8cd1004e00ac5ac8064805700047428e9f02c62f8414f81ef058e38bc0278440804f156c000402580360014001827d064a09ca00fc003000a006c047801f0c8e0c0a00fc0010006006c002800d000e15fc31c8080803700340228005001a098c001802700f2006c00f8d6d0059006e0018005004e007c016800d016a0c1c03c8c3304c50016000800d00060c4c00281cf00361db40158bd1042e0a5c733401b80020034002800300360f1c02483130eda11841fa830716810016000800d00060c4c1648a63003600147538001001a0b240198add1329006e0008445001b000c1898025001a001c00d8001059201f200dc025001a006a016c097127900360008003004a009c0168031062607bc1648a930116003415d85f5176e18941a9402d8002000c0128027001a00b46788ceb135a18ac01c800100060094013800d005a33c467589ad0c560a92018c001075a00040018025004e00340168cf119d601cc01b402d9b4a0c9431b4027862a0002012c001004a000c0188053004e0b240168313115201240068099063211642d18523152603fc02d81f1090e16740f180e715fe056405740538002009c0018313004a00c401688a90d9e17dc02f402f8aa21312016c00100060c4c1648b9f004e187c03681aa804f009400683d2804b00040068025005a1aec0008cf1075600b416483cb010e083403a802f089e137c59483eb0c661af46fb85d7039a158c3a7807e804b0004164800d0796375c01280b8800b0004001803105920c4c5cf808900da1614002804d05d20c3a006c001004e0b2400680030626014c003807d978e0a544d68b2501f6289c03e40538002014c6788ceb006f00e44d6862a804f0034001831300020b240b98037004e026404686df08b2168c2cf8ad103ea021204cc00105920772024c047064e09ca006c00d0006012403d8006812f0c8c480407b80020a540b54049800201ec164800d00060c4c18a809700923a7c0f78e851152086c2fb812b053e0b1c0b1820919c223140378e2f135a10642318d94812f0004001800d062a024e0408639011f23b4192894080f7000c006831300f5022e1cd894a810323bc192894280f70004164852f147e2e5c00b82f3019a0ac4115820504120f9203cc27d0646011a00dc0010006001c196829505aa006c4d68b2501f62782006c079006e003465d4079800208cc020407789c21b6438c403980020cac1068ceb15120ef4026822901fd000e001805d00ee073403d8077007204bc058405b8002016c2b384ed1066140c1af8079015e02fc4168111010238b203bc07700f70174001407780ee01ec35d408580020ca4164830d143a148c1e28b6880f701ec03b8085014a1cc408d83631b5d021603b8211056a000c03b827880b7212402d407f93222bbc4bf407d80020b5439d8213118203546bb407b80d2000a03bc003063200e4124407580020cac074407380020b24195828b166e0bdc675820d01d2061c4d68ec70316072417e8467050101a6098800080cf0b34000405d95da000202dc969125602044b24057800217cc75440538002083419582fa80732b94001402f830e0002004c02f04c1000e00180570071000e00080090006017403e800900b6000c13180530c9e016c00180570012098c032c9650ace377a02dc0090006016c02ec00300ae0024131805d1602159c173892b12be342c4b2405d8012015c02e400380ae) (ReplayFast.packedGroup 4 0x2001c005000217cc01389b9000601cc354805b009201ec07380310112015c0038d2900bd001e0018085000b000c038800b000a001c00780a502be1cc42b382e70ada0dd44248969001a258a007c54f0001001e000800300ea057c2b18006800b002c0018b3d000a159c0af800103f6000a002c025000a003a008c5470001003e001802d00f600dc027803901ce0262005c00b02be01a4000400b800201ec00180370016013400b400b8ac6018c000c0030002002c117863b00e208da005c0030002002c038812280170004131800b000600dc01380110026265c00e84ed0ace20cc1af800e802702e40058015012900463c58000801f272401e40018016000c000822f0c76190431f8237008e02140b740018016003c0088123132e000403e88328003003c008801d0016048c0138997017201ec0018019003e158c242848d00b2016c0008012803f000c013807b003e0164017805a803f000c21d8087052201542fb813d094e00a200cc00b0006020400c401d8246002c03d803b0c7601aa009c75f00a90046009800f0016181c380801f007e026c417802109da159c008801d005613fc399802306ee020a015c09b00f600ec29582468023000c2fa80810d2a2ce45a585e50c360adc02c806f005601dc0998011079e2b8a010c00f008a)) (q (ReplayFast.packedGroup 1 0x8fc0b74003800601740004003800608440008005000e006c0cd815e800f000c10883d300120002002c003042200441e940038002017400186bb047e) (ReplayFast.packedGroup 0 0x805d000600040ea80b10c8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437946 : (runProg 6 (evenMask 217) (s2437946,get4 s2437946 0) p2437946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h52 h58 h59 h60 h61 h64 h91 h105 h107 h112 h122 h125 h188
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437946 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z919 u27 27),Z1635,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z302 71),Z3954,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1124 7),Z1883,Z2758⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z4037,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u91 Z1354 91),(R (R Z2141 u58 58) u170 170),Z2859⟩,⟨⟨(R u71 Z720 71),Z4153,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,Z2363,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3895,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z983,Z1698,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3976,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1178,(R Z1926 u166 166),Z2786⟩,⟨⟨Z580,Z4059,Z580,Z580⟩,Z1392,(R (R u107 Z2221 107) u123 123),(R u57 Z2926 57)⟩,⟨(R u112 Z775 112),Z1529,(R u112 Z2412 112),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3913,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,Z1741,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z424,Z3994,Z424,Z424⟩,(R u57 Z1225 57),(R u7 Z1978 7),Z2808⟩,⟨⟨(R Z628 u69 69),Z4095,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1430,(R u112 Z2267 112),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u65 Z830 65),Z1564,(R u112 Z2468 112),Z3470⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3935,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),Z1826,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z463,Z4016,Z463,Z463⟩,(R (R Z1292 u58 58) u154 154),Z2043,Z2839⟩,⟨⟨(R u70 Z674 70),Z4117,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,(R (R Z2328 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨Z873,(R (R Z1609 u64 64) u160 160),(R u57 Z2493 57),Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3769,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z929 91),Z1639,Z2547⟩,⟨⟨(R u71 Z310 71),Z3958,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),Z1890,Z2767⟩,⟨⟨(R Z551 u140 140),Z4043,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2164 u105 105) u122 122),Z2889⟩,⟨⟨(R u71 Z727 71),Z4158,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,(R u112 Z2368 112),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3899,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z998,Z1710,Z2633⟩,⟨⟨(R u1 Z376 1),Z3980,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1194,(R u70 Z1944 70),Z2791⟩,⟨⟨(R Z601 u5 5),Z4078,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1402 91),Z2238,(R u121 Z2943 121)⟩,⟨Z786,Z1533,(R u112 Z2416 112),Z3413⟩⟩,⟨⟨⟨Z187,Z3917,Z187,Z187⟩,Z1048,(R u107 Z1774 107),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z434,Z4002,Z434,Z434⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z1997 71),Z2817⟩,⟨⟨(R u6 Z644 6),Z4100,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1450 u61 61) u157 157),Z2281,(R Z3210 u122 122)⟩,⟨(R u65 Z837 65),Z1569,(R u112 Z2473 112),Z3488⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3939,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R Z1846 u116 116),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z472,Z4021,Z472,Z472⟩,Z1296,(R u112 Z2054 112),Z2844⟩,⟨⟨Z686,Z4122,Z686,Z686⟩,Z1488,Z2336,(R u112 Z3298 112)⟩,⟨Z880,Z1615,(R u57 Z2502 57),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,(R u65 Z1670 65),(R u52 Z2554 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3966,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R Z1901 u69 69),Z2775⟩,⟨⟨Z564,Z4049,Z564,Z564⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2168 u105 105) u122 122),Z2899⟩,⟨⟨Z735,Z4164,Z735,Z735⟩,Z1518,Z2374,Z3373⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,(R Z1002 u116 116),Z1722,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z391 u137 137),Z3984,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1202,(R u70 Z1950 70),Z2796⟩,⟨⟨Z610,Z4084,Z610,Z610⟩,(R u91 Z1407 91),(R u107 Z2251 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z802 1),Z1543,Z2422,Z3424⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3925,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R u107 Z1780 107),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z443,Z4006,Z443,Z443⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2003 71),Z2824⟩,⟨⟨(R u6 Z651 6),Z4106,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1465,(R (R Z2300 u61 61) u173 173),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z854,(R u91 Z1573 91),(R u112 Z2482 112),Z3498⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3944,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1102 70),(R Z1851 u116 116),(R Z2750 u125 125)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z4027,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1312,(R u57 Z2074 57),Z2849⟩,⟨⟨(R u7 Z695 7),Z4136,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2348,Z3305⟩,⟨Z889,Z1619,Z2511,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,Z951,(R u65 Z1682 65),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3970,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u6 Z1915 6),Z2782⟩,⟨⟨Z576,Z4054,Z576,Z576⟩,(R u60 Z1388 60),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z2908 u116 116)⟩,⟨(R Z763 u48 48),Z1523,Z2398,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1027 u5 5),Z1730,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u65 Z405 65),Z3990,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1212,(R u7 Z1968 7),Z2804⟩,⟨⟨Z619,Z4089,Z619,Z619⟩,Z1415,(R u107 Z2258 107),Z3199⟩,⟨(R u65 Z821 65),(R Z1555 u27 27),(R u112 Z2463 112),Z3443⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3929,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u6 Z1073 6),(R u107 Z1789 107),Z2704⟩,⟨⟨Z453,Z4012,Z453,Z453⟩,(R u121 Z1261 121),(R Z2035 u48 48),Z2835⟩,⟨⟨(R u70 Z667 70),Z4111,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨Z868,(R u91 Z1579 91),(R u112 Z2486 112),Z3521⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3948,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1113 7),(R Z1875 u5 5),Z2754⟩,⟨⟨(R u107 Z507 107),Z4032,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1320 u122 122),Z2124,Z2855⟩,⟨⟨(R u7 Z704 7),Z4148,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,(R u112 Z2357 112),Z3317⟩,⟨Z897,Z1624,(R u121 Z2523 121),Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R u1 Z10 1),(R u1 Z10 1)⟩,Z925,Z1636,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z303 71),Z3955,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1126 7),Z1884,Z2761⟩,⟨⟨Z527,Z4039,Z527,Z527⟩,(R u91 Z1360 91),(R (R Z2142 u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u71 Z721 71),Z4154,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,Z2365,Z3322⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3896,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z988,Z1701,Z2594⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3977,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1181,(R u70 Z1938 70),Z2787⟩,⟨⟨Z590,Z4061,Z590,Z590⟩,(R u60 Z1393 60),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z2927 57)⟩,⟨(R u112 Z778 112),Z1530,(R u112 (R u107 Z2413 107) 112),Z3388⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,Z1041,Z1742,(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z425,Z3997,Z425,Z425⟩,(R u57 Z1226 57),(R u71 Z1991 71),Z2811⟩,⟨⟨Z633,Z4096,Z633,Z633⟩,Z1431,Z2276,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u65 Z832 65),(R u91 Z1565 91),(R u112 Z2469 112),Z3471⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3936,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),Z1829,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z466,Z4018,Z466,Z466⟩,(R (R Z1293 u58 58) u154 154),(R u112 Z2045 112),Z2840⟩,⟨⟨(R u70 Z676 70),Z4118,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1485,Z2329,Z3292⟩,⟨Z875,(R (R Z1610 u64 64) u160 160),(R u57 Z2496 57),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,Z931,(R u1 Z1644 1),Z2548⟩,⟨⟨(R u71 Z311 71),Z3961,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),Z1892,Z2768⟩,⟨⟨(R Z552 u140 140),Z4044,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R u91 Z1371 91) u123 123),(R Z2165 u105 105),Z2893⟩,⟨⟨(R u71 Z729 71),Z4160,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,(R u112 Z2369 112),Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3900,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z999 u116 116),Z1716,Z2639⟩,⟨⟨(R u1 Z377 1),Z3981,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,(R u70 Z1946 70),Z2792⟩,⟨⟨(R Z602 u5 5),Z4079,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1403 91),(R u60 Z2239 60),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z792,Z1534,(R u112 Z2418 112),Z3415⟩⟩,⟨⟨⟨Z188,Z3918,Z188,Z188⟩,(R Z1051 u69 69),Z1775,(R u52 Z2663 52)⟩,⟨⟨Z437,Z4003,Z437,Z437⟩,(R u121 Z1249 121),(R u71 Z1999 71),Z2820⟩,⟨⟨(R u6 Z647 6),Z4101,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1451 u61 61) u157 157),Z2283,Z3211⟩,⟨Z840,Z1570,(R u112 Z2474 112),Z3489⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3940,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),Z1847,Z2739⟩,⟨⟨Z473,Z4023,Z473,Z473⟩,Z1300,Z2060,Z2845⟩,⟨⟨(R u7 Z688 7),Z4133,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,Z2337,Z3299⟩,⟨Z882,Z1616,(R u57 Z2503 57),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z939 91),(R u65 Z1673 65),Z2573⟩,⟨⟨Z315,Z3967,Z315,Z315⟩,(R u71 Z1152 71),Z1905,Z2776⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,Z1375,(R Z2169 u122 122),Z2901⟩,⟨⟨Z739,Z4167,Z739,Z739⟩,Z1519,Z2380,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1003 u116 116),Z1724,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3987,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1204,(R u70 Z1951 70),Z2797⟩,⟨⟨Z612,Z4085,Z612,Z612⟩,(R u91 Z1409 91),(R u107 Z2253 107),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z804 1),Z1544,(R u107 Z2425 107),Z3425⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3926,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),(R u107 Z1783 107),Z2700⟩,⟨⟨Z448,Z4007,Z448,Z448⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z2004 71),Z2829⟩,⟨⟨(R u6 Z653 6),Z4107,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1475,(R (R Z2301 u61 61) u173 173),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z856,Z1575,(R u112 Z2483 112),Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3945,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1103 70),Z1852,(R Z2751 u125 125)⟩,⟨⟨(R u91 Z503 91),Z4028,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1317 u122 122),(R u57 Z2081 57),Z2850⟩,⟨⟨(R u7 Z700 7),Z4138,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1494,(R Z2351 u48 48),(R u112 Z3306 112)⟩,⟨Z892,Z1620,(R u121 Z2516 121),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u52 Z958 52),(R Z1687 u105 105),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3971,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u6 Z1923 6),Z2783⟩,⟨⟨Z577,Z4056,Z577,Z577⟩,Z1389,(R u107 (R Z2218 u105 105) 107),Z2909⟩,⟨Z768,Z1525,(R (R Z2404 u43 43) u48 48),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1031,Z1731,(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨(R u65 Z408 65),Z3991,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1213,(R u7 Z1973 7),Z2805⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,Z1418,(R u112 Z2260 112),Z3200⟩,⟨(R u65 Z824 65),(R u91 Z1561 91),(R u112 Z2464 112),Z3445⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3930,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),Z1795,Z2706⟩,⟨⟨Z454,Z4013,Z454,Z454⟩,Z1269,(R Z2036 u48 48),Z2836⟩,⟨⟨(R u70 Z668 70),Z4112,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),(R (R Z2325 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨Z870,Z1584,(R u112 Z2487 112),Z3524⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3951,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1118 7),(R Z1878 u5 5),Z2755⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z4034,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R Z1321 u122 122),Z2135,Z2856⟩,⟨⟨(R u7 Z706 7),Z4149,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,(R u112 Z2358 112),Z3318⟩,⟨Z898,Z1626,(R u121 Z2525 121),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z926 91),Z1637,Z2537⟩,⟨⟨(R u71 Z308 71),Z3956,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),Z1886,Z2762⟩,⟨⟨Z537,Z4041,Z537,Z537⟩,(R u91 Z1362 91),(R (R Z2143 u58 58) u170 170),Z2887⟩,⟨⟨(R u71 Z723 71),Z4156,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,(R u112 Z2366 112),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3897,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z989,Z1704,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z368,Z3978,Z368,Z368⟩,Z1186,(R u70 Z1940 70),Z2788⟩,⟨⟨Z596,Z4062,Z596,Z596⟩,(R u60 Z1394 60),Z2223,(R u57 Z2928 57)⟩,⟨(R u112 Z781 112),Z1531,(R u112 (R u107 Z2414 107) 112),Z3390⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,Z1043,Z1744,(R u52 Z2660 52)⟩,⟨⟨Z431,Z3998,Z431,Z431⟩,(R u57 Z1234 57),(R u71 Z1993 71),Z2814⟩,⟨⟨(R u6 Z638 6),Z4097,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1433,Z2278,(R Z3208 u125 125)⟩,⟨(R u65 Z834 65),(R u91 Z1566 91),(R u112 Z2470 112),Z3472⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3937,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1091 70),Z1832,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z468,Z4019,Z468,Z468⟩,(R (R Z1294 u58 58) u154 154),(R u112 Z2048 112),Z2841⟩,⟨⟨(R u70 Z677 70),Z4119,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,Z2334,(R u112 Z3293 112)⟩,⟨Z876,(R (R Z1612 u64 64) u160 160),(R u57 Z2497 57),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z933 91),(R u1 Z1649 1),Z2551⟩,⟨⟨(R u71 Z312 71),Z3962,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),Z1895,Z2770⟩,⟨⟨(R Z553 u140 140),Z4046,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2166 u105 105) u122 122),Z2894⟩,⟨⟨(R u71 Z730 71),Z4161,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,(R u112 Z2371 112),Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1000 u116 116),Z1717,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u1 Z383 1),Z3982,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1198,(R u70 Z1947 70),Z2793⟩,⟨⟨Z607,Z4081,Z607,Z607⟩,(R u91 Z1404 91),(R u60 Z2243 60),Z3158⟩,⟨(R u1 Z798 1),Z1537,(R u107 Z2419 107),Z3417⟩⟩,⟨⟨⟨Z189,Z3921,Z189,Z189⟩,(R Z1053 u69 69),(R u107 Z1777 107),(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨Z440,Z4004,Z440,Z440⟩,(R u121 Z1251 121),(R u71 Z2000 71),Z2821⟩,⟨⟨(R u6 Z648 6),Z4102,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2297 u61 61) u173 173),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z845,(R u91 Z1571 91),(R u112 Z2476 112),Z3491⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3942,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),(R Z1848 u116 116),(R Z2747 u125 125)⟩,⟨⟨Z474,Z4025,Z474,Z474⟩,Z1301,(R u57 Z2070 57),Z2846⟩,⟨⟨(R u7 Z691 7),Z4134,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,Z2339,(R u112 Z3300 112)⟩,⟨Z884,Z1617,(R u57 Z2505 57),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z942 91),(R u65 Z1676 65),Z2577⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3968,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2780⟩,⟨⟨Z574,Z4051,Z574,Z574⟩,Z1386,(R u107 Z2203 107),(R Z2906 u116 116)⟩,⟨Z751,Z1520,Z2382,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,Z1725,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3988,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1207,Z1958,Z2802⟩,⟨⟨Z616,Z4086,Z616,Z616⟩,Z1412,(R u112 (R u107 Z2254 107) 112),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u1 Z811 1),Z1549,(R u107 Z2427 107),Z3427⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3927,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1067 6),Z1784,Z2701⟩,⟨⟨Z450,Z4008,Z450,Z450⟩,(R u121 (R u91 Z1258 91) 121),Z2011,Z2833⟩,⟨⟨(R u70 Z661 70),Z4108,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),(R (R Z2302 u61 61) u173 173),Z3246⟩,⟨Z860,Z1576,(R u112 Z2484 112),Z3517⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3946,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1105,Z1860,(R Z2752 u125 125)⟩,⟨⟨(R u107 Z504 107),Z4030,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1318 u122 122),(R u57 Z2083 57),Z2853⟩,⟨⟨(R u7 Z701 7),Z4139,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1496,(R Z2352 u48 48),(R u112 Z3310 112)⟩,⟨Z894,Z1621,(R u121 Z2519 121),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u52 Z970 52),Z1693,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3972,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u6 Z1924 6),Z2784⟩,⟨⟨Z578,Z4057,Z578,Z578⟩,(R u60 Z1390 60),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z2910 u116 116)⟩,⟨(R u112 Z769 112),Z1526,(R u112 (R u107 Z2409 107) 112),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,Z1733,(R u52 Z2654 52)⟩,⟨⟨(R Z417 u105 105),Z3992,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1216,(R u7 Z1974 7),Z2806⟩,⟨⟨Z625,Z4091,Z625,Z625⟩,(R Z1427 u124 124),(R u112 Z2262 112),Z3204⟩,⟨(R u65 Z826 65),Z1562,(R u112 Z2465 112),Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3931,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1076 6),Z1799,Z2707⟩,⟨⟨Z457,Z4014,Z457,Z457⟩,Z1275,(R u112 Z2039 112),Z2837⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),(R Z2326 u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨Z871,Z1587,Z2488,Z3545⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3952,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),Z1880,Z2756⟩,⟨⟨(R u107 Z513 107),Z4035,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u91 Z1349 91),(R (R Z2138 u58 58) u170 170),Z2857⟩,⟨⟨(R u71 Z714 71),Z4151,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1502,(R u112 Z2359 112),Z3319⟩,⟨Z902,Z1627,(R u121 Z2528 121),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3767,(R u1 Z16 1),(R u1 Z16 1)⟩,Z928,Z1638,Z2541⟩,⟨⟨(R u71 Z309 71),Z3957,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),Z1889,Z2764⟩,⟨⟨(R Z550 u140 140),Z4042,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u91 Z1365 91),Z2161,Z2888⟩,⟨⟨(R u71 Z726 71),Z4157,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,(R u112 Z2367 112),Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3898,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z994,Z1707,Z2632⟩,⟨⟨(R u1 Z373 1),Z3979,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1193,(R u70 Z1941 70),Z2790⟩,⟨⟨Z599,Z4077,Z599,Z599⟩,(R u60 Z1395 60),(R u60 Z2237 60),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u112 Z784 112),Z1532,(R u112 (R u107 Z2415 107) 112),Z3412⟩⟩,⟨⟨⟨Z164,Z3916,Z164,Z164⟩,Z1045,Z1746,(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z433,Z4001,Z433,Z433⟩,(R u57 Z1235 57),(R u71 Z1994 71),Z2815⟩,⟨⟨(R u6 Z642 6),Z4098,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,Z2280,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z835 65),(R u91 Z1567 91),(R u112 Z2471 112),Z3475⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3938,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),Z1834,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z469,Z4020,Z469,Z469⟩,(R (R Z1295 u58 58) u154 154),(R u112 Z2051 112),Z2843⟩,⟨⟨(R u70 Z679 70),Z4121,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,Z2335,Z3294⟩,⟨Z878,(R (R Z1613 u64 64) u160 160),(R u57 Z2499 57),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z935 91),(R u1 Z1650 1),(R u52 Z2553 52)⟩,⟨⟨(R u71 Z313 71),Z3965,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R Z1900 u69 69),Z2771⟩,⟨⟨Z556,Z4047,Z556,Z556⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2167 u105 105) u122 122),Z2895⟩,⟨⟨(R u71 Z732 71),Z4163,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2372,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3902,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1001 u116 116),Z1721,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u1 Z386 1),Z3983,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1200,(R u70 Z1949 70),Z2794⟩,⟨⟨Z609,Z4083,Z609,Z609⟩,(R u91 Z1406 91),(R u112 (R u107 Z2250 107) 112),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u1 Z800 1),Z1538,(R u107 Z2420 107),Z3422⟩⟩,⟨⟨⟨Z190,Z3922,Z190,Z190⟩,(R Z1056 u69 69),Z1778,(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z442,Z4005,Z442,Z442⟩,(R u121 Z1252 121),(R u71 Z2002 71),Z2823⟩,⟨⟨(R u6 Z650 6),Z4104,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z847,(R u91 Z1572 91),(R u112 Z2478 112),Z3495⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3943,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),(R Z1850 u116 116),(R Z2748 u125 125)⟩,⟨⟨Z475,Z4026,Z475,Z475⟩,Z1307,(R u57 Z2072 57),Z2847⟩,⟨⟨(R u7 Z694 7),Z4135,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2346,(R u112 Z3304 112)⟩,⟨Z886,Z1618,(R u57 Z2506 57),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,(R u65 Z1679 65),Z2586⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3969,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u6 Z1914 6),Z2781⟩,⟨⟨Z575,Z4052,Z575,Z575⟩,Z1387,(R u107 Z2214 107),(R Z2907 u116 116)⟩,⟨(R Z761 u48 48),Z1522,Z2396,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1025 u5 5),Z1727,(R u52 Z2648 52)⟩,⟨⟨(R u65 Z402 65),Z3989,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1210,(R u7 Z1967 7),Z2803⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,Z1413,(R u112 (R u107 Z2256 107) 112),Z3198⟩,⟨(R Z814 u145 145),Z1550,(R u112 Z2462 112),Z3441⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3928,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1069 6),(R u107 Z1786 107),Z2703⟩,⟨⟨Z451,Z4011,Z451,Z451⟩,(R u121 Z1260 121),(R Z2033 u48 48),Z2834⟩,⟨⟨(R u70 Z664 70),Z4109,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),Z2311,Z3247⟩,⟨Z863,(R u91 Z1578 91),(R u112 Z2485 112),Z3519⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3947,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1110,Z1869,Z2753⟩,⟨⟨(R u91 Z506 91),Z4031,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1319 u122 122),Z2117,Z2854⟩,⟨⟨(R u7 Z703 7),Z4147,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1497,(R u112 Z2356 112),(R Z3312 u124 124)⟩,⟨Z896,Z1622,(R u121 Z2522 121),Z3742⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z979,Z1695,(R Z2592 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3975,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1174,(R u6 Z1925 6),Z2785⟩,⟨⟨Z579,Z4058,Z579,Z579⟩,(R u60 Z1391 60),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R Z2911 u116 116)⟩,⟨(R u112 Z772 112),Z1528,(R u112 Z2411 112),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3912,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1035,Z1736,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z421,Z3993,Z421,Z421⟩,(R u57 Z1223 57),(R u7 Z1976 7),Z2807⟩,⟨⟨(R Z627 u69 69),Z4093,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,Z2264,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z828 65),Z1563,(R u112 Z2467 112),Z3469⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3932,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1077 6),(R Z1821 u164 164),Z2712⟩,⟨⟨Z460,Z4015,Z460,Z460⟩,(R (R Z1291 u58 58) u154 154),(R u112 Z2042 112),Z2838⟩,⟨⟨(R u70 Z673 70),Z4116,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R (R Z2327 u105 105) u125 125),(R Z3261 u125 125)⟩,⟨Z872,Z1590,(R u57 Z2490 57),Z3546⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3953,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1122 7),Z1881,Z2757⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z4036,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u91 Z1353 91),(R (R Z2140 u58 58) u170 170),Z2858⟩,⟨⟨(R u71 Z717 71),Z4152,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,Z2361,Z3320⟩,⟨Z905,Z1634,(R u121 Z2529 121),Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437946 ok2437946)
