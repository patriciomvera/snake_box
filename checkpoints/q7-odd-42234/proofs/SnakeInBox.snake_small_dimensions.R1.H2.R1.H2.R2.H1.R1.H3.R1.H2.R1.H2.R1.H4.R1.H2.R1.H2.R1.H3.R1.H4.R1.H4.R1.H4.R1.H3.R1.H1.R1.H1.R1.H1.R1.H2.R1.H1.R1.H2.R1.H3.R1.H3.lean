import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128653061865496) (lf 155653) (lf 155653)) (lf 7449600047) (lf 51132995624981) (lf 8389615723)) (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (lf 3825639465) (lf 120410684874907) (lf 3260687)) (node (lf 7969822186296669536392) (lf 8523341883) (lf 14832836817) (lf 3391859)) (node (lf 725166411895472272) (lf 12175328519692063703115) (lf 1024113) (lf 10200743943))) (node (node (node (lf 1220741) (lf 139649252048936) (lf 1220741) (lf 1220741)) (lf 91882494582086001678942224) (lf 1540282755446358086) (lf 140754468700348)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 16711622809) (lf 14832853205) (lf 3162411)) (node (lf 981886983952629915) (lf 1441185969645944864) (lf 131407143526599) (lf 3416479)) (node (lf 127004935774371) (lf 14027432133) (lf 69826438324271) (lf 15435874311))) (node (node (node (lf 7379382255801213173892) (lf 126456320278586) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1466531) (lf 136903762043093) (lf 141304359002361)) (node (lf 117110136348821) (lf 102816351084699) (lf 9298154428528259072156) (lf 3522881)) (node (lf 14832345243) (lf 918844288368394372) (lf 7584145449) (lf 1187973)) (node (lf 828759099802173576) (lf 14966972615) (lf 140203773485263) (lf 12080021521))) (node (node (node (lf 1679533) (lf 119860995244116) (lf 1679533) (lf 1679533)) (lf 846777897163571348) (lf 16711884953) (lf 3350935)) (node (lf 14429708439) (lf 8389107741) (lf 17114587343) (lf 3359067)) (node (lf 10805829787) (lf 127008023109831) (lf 7449960491) (lf 14630821978)) (node (lf 3288703019) (lf 6107619411) (lf 1007699) (lf 16107044881)))) (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 1531274456545771540) (lf 8523833435)) (node (node (lf 1187977) (lf 128658296356966) (lf 1187977) (lf 1187977)) (lf 66524279119913) (lf 990912328639266970) (lf 3277077)) (node (lf 50031738724379) (lf 12819325087) (lf 999920078052524192) (lf 3252619)) (node (lf 11476983971) (lf 120410416439491) (lf 8389533741) (lf 12080021511))) (node (node (node (lf 73735) (lf 117659824472116) (lf 73735) (lf 73735)) (lf 1080961229026328720) (lf 12617996332616565440534) (lf 1720444884832075870)) (node (lf 1220629) (lf 136901614182553) (lf 121510733455565) (lf 3424565)) (node (lf 4093878299) (lf 13356277955) (lf 130857387704518) (lf 3359103)) (node (lf 11745419427) (lf 6376005711) (lf 132507192090855) (lf 16107044871))) (node (node (node (lf 630801) (lf 138550948364346) (lf 630801) (lf 630801)) (lf 1482805) (lf 14564384921) (lf 17249067257)) (node (lf 1237015) (lf 855786745484361882) (lf 69825364451359) (lf 3342667)) (node (lf 12684861589) (lf 47834058006599) (lf 991345) (lf 11275378728)) (node (lf 58827831894059) (lf 12396716465226540220432) (lf 8855513644349823500462) (lf 13422362641))) (node (node (node (lf 647185) (lf 136353669906516) (lf 647185) (lf 647185)) (lf 12819308723) (lf 52233044189211) (lf 3514795)) (node (lf 31337759301653) (lf 139100906021045) (lf 122610245099679) (lf 3195229)) (node (lf 10671579287) (lf 1646665) (lf 129207851638955) (lf 15704563818)) (node (lf 11879686315) (lf 6107586579) (lf 1859795) (lf 16912449553)))) (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 121510330671253) (lf 8255135803)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 8120639513) (lf 68725718605909) (lf 3522841)) (node (lf 10404368998033204142098) (lf 17114325167) (lf 1153042465383121056) (lf 3449251)) (node (lf 95119098552483) (lf 1053955576194228418) (lf 1957999) (lf 13422362631))) (node (node (node (lf 1237127) (lf 131953475846196) (lf 1237127) (lf 1237127)) (lf 3557187603) (lf 122609976533143) (lf 14093884496544365527102)) (node (lf 46732801187861) (lf 94905178124558541550665770) (lf 139103053766813) (lf 3359035)) (node (lf 6241394717) (lf 14161600707) (lf 130857387475110) (lf 3539327)) (node (lf 8486285992611741450374) (lf 7449862223) (lf 140203907735783) (lf 16912449543))) (node (node (node (lf 9887797121271134814212) (lf 119860189937736) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1387139475112869908) (lf 14564368585) (lf 17249050865)) (node (lf 10268893331) (lf 8389107771) (lf 12913288357382577569822) (lf 3391829)) (node (lf 2214846491) (lf 113812943986883) (lf 991273) (lf 12483338298)) (node (lf 129204227498147) (lf 16174948559) (lf 1974385) (lf 14362001425))) (node (node (node (lf 1695889) (lf 126458199326806) (lf 1695889) (lf 1695889)) (lf 12819259543) (lf 104576584825608357357961290) (lf 3178765)) (node (lf 10330428900450345582600) (lf 139100905971869) (lf 140202699579551) (lf 3318163)) (node (lf 14966579351) (lf 972891882211819716) (lf 129207784521898) (lf 16644087928)) (node (lf 12685025453) (lf 14295916691) (lf 2039929) (lf 92369177608216)))) (node (node (node (node (lf 1089541) (lf 128654135607336) (lf 1089541) (lf 1089541)) (lf 3288719401) (lf 972894631594852500) (lf 1711436586065559612)) (node (node (lf 10134659219) (lf 139653681234026) (lf 10134659219) (lf 10134659219)) (lf 12416622745) (lf 68725718556749) (lf 3178785)) (node (lf 120409073901723) (lf 4228358177) (lf 15772442819) (lf 3187075)) (node (lf 810742502000967812) (lf 761933) (lf 69826572574799) (lf 14362001415))) (node (node (node (lf 40134926082057) (lf 109963645616186) (lf 40134926082057) (lf 40134926082057)) (lf 12550840499) (lf 999917878962077846) (lf 140754603065534)) (node (lf 117108525670547) (lf 105016045559979) (lf 16980353229) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 8338874188302428700867) (lf 843849) (lf 1106053)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 140203907735727) (lf 10200743953))) (node (node (node (lf 1286277) (lf 136352864600136) (lf 1286277) (lf 1286277)) (lf 103916265447589) (lf 119311307448473) (lf 3187075)) (node (lf 14429659287) (lf 4094074925) (lf 14967070879) (lf 3359063)) (node (lf 4228112411) (lf 127007486189767) (lf 7583899689) (lf 14228168788)) (node (lf 129205167055019) (lf 8855378520966094717072) (lf 132507124760752) (lf 15435874321))) (node (node (node (lf 1433759) (lf 138552827412566) (lf 1433759) (lf 1433759)) (lf 101167016493206) (lf 121510733439131) (lf 3326221)) (node (lf 101715631349897) (lf 1135011022429847708) (lf 14967054545) (lf 3285391)) (node (lf 2214830105) (lf 972891882211803272) (lf 1024107) (lf 17046741118)) (node (lf 4228259887) (lf 14698569923) (lf 140754200232120) (lf 116558433779736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131951596797976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 186923151433810) (lf 8389615707)) (node (node (lf 139273) (lf 136354072559706) (lf 139273) (lf 139273)) (lf 3825639449) (lf 999920078253867210) (lf 3293455)) (node (lf 7969822190145161576584) (lf 8523341871) (lf 17248788697) (lf 3424627)) (node (lf 11208532131) (lf 120410416455883) (lf 925773) (lf 10201653272))) (node (node (node (lf 1351813) (lf 102266661453876) (lf 1351813) (lf 1351813)) (lf 132503030849705) (lf 1540282755446358038) (lf 16980345020)) (node (node (lf 14161207443) (lf 139654620758136) (lf 14161207443) (lf 14161207443)) (lf 101716973658265) (lf 14832853197) (lf 3178801)) (node (lf 1286173) (lf 1441185969377509408) (lf 131407143526567) (lf 3441021)) (node (lf 11745435815) (lf 14832738501) (lf 69826438291535) (lf 15436144742))) (node (node (node (lf 7379454313395251101828) (lf 128655343566906) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1466515) (lf 119311441764505) (lf 141304359002353)) (node (lf 6641530511650192507012) (lf 855787295844221098) (lf 1826911) (lf 3547567)) (node (lf 10805813397) (lf 954875284410613892) (lf 8121016393) (lf 10200743941)) (node (lf 828759099802157192) (lf 16040714439) (lf 140203773485231) (lf 12080783412))) (node (node (node (lf 918828892453732484) (lf 126458065109076) (lf 918828892453732484) (lf 918828892453732484)) (lf 828761849185206420) (lf 136903761928345) (lf 3416479)) (node (lf 7895918115861830975622) (lf 68723570810909) (lf 17114587295) (lf 3391835)) (node (lf 10805829783) (lf 7896134315035445444742) (lf 131407411962059) (lf 15435874309)) (node (lf 368683) (lf 5839151171) (lf 1007667) (lf 16107315312)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 186923151433748) (lf 8523833403)) (node (node (lf 1319057) (lf 131956831289446) (lf 1319057) (lf 1319057)) (lf 66524279119897) (lf 999919527894007962) (lf 3162391)) (node (lf 50031738740763) (lf 17114325179) (lf 1153043565163249824) (lf 3375481)) (node (lf 12013854883) (lf 129207314800843) (lf 1024077) (lf 12080701492))) (node (node (node (lf 188423) (lf 119858847760436) (lf 188423) (lf 188423)) (lf 1466419) (lf 119311441748167) (lf 1720444884832075838)) (node (lf 29139004497941) (lf 1116994424494424216) (lf 139103053766869) (lf 3506485)) (node (lf 6241361947) (lf 13624713411) (lf 130857387704486) (lf 3383707)) (node (lf 127005338427555) (lf 7449747535) (lf 140203907735787) (lf 16107233392))) (node (node (node (lf 630789) (lf 139650460008506) (lf 630789) (lf 630789)) (lf 31339638579221) (lf 136903762043081) (lf 17249067249)) (node (lf 47830836387863) (lf 1548349) (lf 69825364418639) (lf 3408207)) (node (lf 14832345237) (lf 56630687899719) (lf 925769) (lf 12080021509)) (node (lf 58827831861283) (lf 114912858317001) (lf 9372026984762365821102) (lf 13422960712))) (node (node (node (lf 9961593105864873607174) (lf 138552693194836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12416606359) (lf 51133398278171) (lf 3547567)) (node (lf 10330428900450345598996) (lf 139100906021037) (lf 140202699612367) (lf 3277149)) (node (lf 12819095707) (lf 1477224663142154248) (lf 130857656139978) (lf 16107044869)) (node (lf 11611234469) (lf 14430150867) (lf 1859763) (lf 16912621692)))) (node (node (node (node (lf 1597587) (lf 117659019165736) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 990910679573217476) (lf 2072701)) (node (node (lf 1812111379) (lf 131957099724906) (lf 1812111379) (lf 1812111379)) (lf 66524279021593) (lf 51133398294557) (lf 3195163)) (node (lf 120409073885339) (lf 17114325151) (lf 15772475619) (lf 3473785)) (node (lf 99517145063587) (lf 1053962173398212802) (lf 62129856929895) (lf 13422878792))) (node (node (node (lf 1368199) (lf 136351522422836) (lf 1368199) (lf 1368199)) (lf 3959840803) (lf 999917878962176198) (lf 141304358887615)) (node (lf 83418980732527781374738436) (lf 94905178124558541550665754) (lf 14832804045) (lf 3391803)) (node (lf 4093878293) (lf 15235342531) (lf 1071983720075411622) (lf 57349)) (node (lf 1384489) (lf 100949364644900102929465414) (lf 132507192058063) (lf 16912539772))) (node (node (node (lf 1286289) (lf 126457259802696) (lf 1286289) (lf 1286289)) (lf 1387141674136125460) (lf 16711885013) (lf 17249018097)) (node (lf 118207768879251) (lf 33539064504365) (lf 14967070935) (lf 3424597)) (node (lf 2214846487) (lf 118210990497987) (lf 598057) (lf 13422362629)) (node (lf 129205167038635) (lf 14027432137) (lf 141303419363505) (lf 14362484822))) (node (node (node (lf 1302663) (lf 128657222615126) (lf 1302663) (lf 1302663)) (lf 12819161239) (lf 104576584825608357357961242) (lf 3195149)) (node (lf 88520954929301) (lf 851282596235411612) (lf 9371950412022486253726) (lf 3342687)) (node (lf 14966841503) (lf 936859236700815496) (lf 1071985919098699946) (lf 16912449541)) (node (lf 12684992677) (lf 14698602707) (lf 25233924152) (lf 98966247473176)))) (node (node (node (node (lf 73733) (lf 131952670539816) (lf 73733) (lf 73733)) (lf 7583703087) (lf 990909030104334484) (lf 141304224522429)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 16711622837) (lf 68725718556701) (lf 3211553)) (node (lf 120409073868947) (lf 4094042145) (lf 15772442787) (lf 3219847)) (node (lf 810742502202318980) (lf 14027432139) (lf 69826572574767) (lf 14362402902))) (node (node (node (lf 79791760605864921497911300) (lf 116560715481146) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12148170915) (lf 999917328870719638) (lf 140754602934462)) (node (lf 117110136283283) (lf 105016045559963) (lf 16980353181) (lf 3408193)) (node (lf 10805813403) (lf 117111478853827) (lf 843817) (lf 139269)) (node (lf 828759099802173604) (lf 13893198023) (lf 140203773485287) (lf 10201735192))) (node (node (node (lf 1417349) (lf 138551887888456) (lf 1417349) (lf 1417349)) (lf 103916265447573) (lf 136903762026649) (lf 3195139)) (node (lf 10671546515) (lf 4094074909) (lf 14967038159) (lf 3408215)) (node (lf 6375596059) (lf 127008023060679) (lf 8120770601) (lf 14362001413)) (node (lf 129205167022243) (lf 1728595) (lf 1153054011731607728) (lf 15436226662))) (node (node (node (lf 1695903) (lf 139652339056726) (lf 1695903) (lf 1695903)) (lf 104465954029718) (lf 121510733373595) (lf 3162383)) (node (lf 6789122479188201341064) (lf 1135011022027194524) (lf 17248805081) (lf 3309935)) (node (lf 10625473221738958618640) (lf 1663051) (lf 876621) (lf 1187847)) (node (lf 7449485359) (lf 14698569875) (lf 16711876792) (lf 117657945423896))))) (node (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 1531274456545771540) (lf 8389615675)) (node (node (lf 270353) (lf 138553095848026) (lf 270353) (lf 270353)) (lf 8120639541) (lf 999920078253867162) (lf 3326223)) (node (lf 7969822190145161560200) (lf 8523341855) (lf 17248755921) (lf 3506547)) (node (lf 11476967587) (lf 120410282221763) (lf 925741) (lf 11274616839))) (node (node (node (lf 1613957) (lf 109963242962996) (lf 1613957) (lf 1613957)) (lf 132503030833321) (lf 1540278906820018198) (lf 140754468700348)) (node (node (lf 14161240211) (lf 139654889193596) (lf 14161240211) (lf 14161240211)) (lf 136901614280873) (lf 16980353243) (lf 3375413)) (node (lf 2214830107) (lf 1441184869865881632) (lf 127008828350631) (lf 3506557)) (node (lf 127005338443943) (lf 990906280989769924) (lf 69826438291503) (lf 15704342535))) (node (node (node (lf 237585) (lf 131953878499386) (lf 237585) (lf 237585)) (lf 12550824099) (lf 14564384969) (lf 17249067261)) (node (lf 7822122132367603810436) (lf 855787295844221082) (lf 69825364451415) (lf 3391811)) (node (lf 12684894365) (lf 1630279) (lf 8121016361) (lf 10201636888)) (node (lf 1400875) (lf 16040845519) (lf 140203773452495) (lf 12482723857))) (node (node (node (lf 253969) (lf 128657088397396) (lf 253969) (lf 253969)) (lf 846776247694688404) (lf 9150562459341049888920) (lf 3449251)) (node (lf 1253401) (lf 103916399665325) (lf 122610245099727) (lf 3440987)) (node (lf 12819112095) (lf 8486430125394151096454) (lf 131407411962027) (lf 15436128358)) (node (lf 401453) (lf 5839151123) (lf 679987) (lf 16643981329)))) (node (node (node (node (lf 1335431) (lf 102265856147496) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 119311307530437) (lf 8255266907)) (node (node (lf 1450129) (lf 136354877866086) (lf 1450129) (lf 1450129)) (lf 3825541145) (lf 1810525) (lf 3227927)) (node (lf 50031738707987) (lf 140200551866543) (lf 1153043565163184288) (lf 3408249)) (node (lf 15235080355) (lf 129207314768067) (lf 1024045) (lf 12482723847))) (node (node (node (lf 581639) (lf 126455917625396) (lf 581639) (lf 581639)) (lf 3959857203) (lf 122609976631447) (lf 1720444884831944766)) (node (lf 46731190542357) (lf 1531963) (lf 121510733455517) (lf 3522869)) (node (lf 2214830101) (lf 15235326147) (lf 1071983720075411622) (lf 3408255)) (node (lf 15503515811) (lf 7449731147) (lf 132507192090831) (lf 16643981319))) (node (node (node (lf 368669) (lf 116561655005256) (lf 368669) (lf 368669)) (lf 1387141674337476658) (lf 119311441666201) (lf 141304224751857)) (node (lf 10256524826167014998022) (lf 4094124085) (lf 69825364418591) (lf 3178833)) (node (lf 14832607389) (lf 56630687883331) (lf 925737) (lf 12080685108)) (node (lf 10994736874783114616866) (lf 14027448521) (lf 9372026984762097385646) (lf 14227767313))) (node (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (lf 12819308711) (lf 52232909905947) (lf 3383707)) (node (lf 10330428896601853558792) (lf 139100906021021) (lf 140202699612319) (lf 3342685)) (node (lf 14966579355) (lf 114912455614661) (lf 130857656139946) (lf 16107217008)) (node (lf 12684992683) (lf 14698586323) (lf 1728691) (lf 17046683665)))) (node (node (node (node (lf 1597603) (lf 119858042454056) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 8117540287063797563540) (lf 8389615709)) (node (node (lf 5570207763) (lf 136355146301546) (lf 5570207763) (lf 5570207763)) (lf 11511308765289616048152) (lf 68725718605901) (lf 3277083)) (node (lf 102815008776339) (lf 1144019321196232862) (lf 15504007363) (lf 3506553)) (node (lf 99517413531813) (lf 1679437) (lf 69826572574827) (lf 14227767303))) (node (node (node (lf 1630343) (lf 138550545711156) (lf 1630343) (lf 1630343)) (lf 3959840787) (lf 999917878962176150) (lf 140203773386943)) (node (lf 99516071190675) (lf 94905178124558541550600218) (lf 16980353237) (lf 3440955)) (node (lf 6241361941) (lf 14161633475) (lf 925799) (lf 1105925)) (node (lf 10920724719606218145800) (lf 14027448519) (lf 132507192058031) (lf 17046683655))) (node (node (node (lf 1417361) (lf 128656283091016) (lf 1417361) (lf 1417361)) (lf 1387141674337476628) (lf 14564368537) (lf 1157564759124410608)) (node (lf 10671562903) (lf 68723570860085) (lf 14967070927) (lf 3490133)) (node (lf 4228128799) (lf 127007083520195) (lf 8121098313) (lf 13422862408)) (node (lf 102816082649251) (lf 16174948557) (lf 140753663541456) (lf 14630469649))) (node (node (node (lf 1433735) (lf 131955757547606) (lf 1433735) (lf 1433735)) (lf 104465954128038) (lf 104576584825607806998102042) (lf 3244301)) (node (lf 101715094462613) (lf 1135011022429913260) (lf 14967087321) (lf 3514795)) (node (lf 1318945) (lf 972888033719779464) (lf 925803) (lf 16912523388)) (node (lf 846773498580123812) (lf 14430134467) (lf 17181909208) (lf 102264782405656)))) (node (node (node (node (lf 172037) (lf 136350717116456) (lf 172037) (lf 172037)) (lf 7583703085) (lf 990910679573102740) (lf 17181941980)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (lf 12416524441) (lf 12839352759550854397980) (lf 3277089)) (node (lf 837756402579759250) (lf 1441185969646010416) (lf 1053968771877191842) (lf 3375485)) (node (lf 1368103) (lf 13758980293) (lf 69826438324327) (lf 14630469639))) (node (node (node (lf 110512261243017) (lf 117660227125306) (lf 110512261243017) (lf 110512261243017)) (lf 12148170899) (lf 14564384981) (lf 1153061708313116862)) (node (lf 117108525703317) (lf 103916399648939) (lf 139103053717709) (lf 3440961)) (node (lf 10537361557) (lf 117111747289283) (lf 8121098343) (lf 1187845)) (node (lf 792726454291169416) (lf 14966972619) (lf 131407411994831) (lf 11274616849))) (node (node (node (lf 1417373) (lf 139651399532616) (lf 1417373) (lf 1417373)) (lf 103915996881045) (lf 16711885001) (lf 3219847)) (node (lf 118208171532435) (lf 8389107765) (lf 17114587351) (lf 3424599)) (node (lf 4228112407) (lf 118211393151171) (lf 1925227) (lf 14362386518)) (node (lf 837765199746654370) (lf 5839167571) (lf 1153054011731607728) (lf 15704342545))) (node (node (node (lf 1695919) (lf 126458467762266) (lf 1695919) (lf 1695919)) (lf 104465551376534) (lf 122610245066907) (lf 3211535)) (node (lf 7969714099905612644488) (lf 1564735) (lf 14967054497) (lf 3342703)) (node (lf 10805829785) (lf 58829979607107) (lf 876589) (lf 1105937)) (node (lf 4228243499) (lf 8043744303020015894674) (lf 140754200232120) (lf 119856968712216))))) (node (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 186922681647124) (lf 8523833451)) (node (node (lf 401425) (lf 139652607492186) (lf 401425) (lf 401425)) (lf 31339638497305) (lf 999920078253801626) (lf 3227925)) (node (lf 1269787) (lf 12819325103) (lf 1153043565163249872) (lf 3539315)) (node (lf 15235063971) (lf 129207314784459) (lf 8389533773) (lf 11275395112))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 797232803100295312) (lf 1540282755446259734) (lf 2089087)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 14832853149) (lf 3391797)) (node (lf 1946378261) (lf 1450204164956667971) (lf 131407143297191) (lf 3539325)) (node (lf 15503532199) (lf 1695823) (lf 110620845065368920025317422) (lf 15704580202))) (node (node (node (lf 368657) (lf 136351925076026) (lf 368657) (lf 368657)) (lf 12550824083) (lf 16711885015) (lf 141304358969585)) (node (lf 7822230220957683957892) (lf 846779546229620890) (lf 69825364451407) (lf 3457353)) (node (lf 14832378013) (lf 47833655337027) (lf 6912811049) (lf 11274616837)) (node (lf 58827831877675) (lf 1712209) (lf 140203773452463) (lf 12483436602))) (node (node (node (lf 385041) (lf 131955623329876) (lf 385041) (lf 385041)) (lf 846777897163456660) (lf 1794139) (lf 3482023)) (node (lf 18143619768341) (lf 103916399665309) (lf 140202699612375) (lf 3490139)) (node (lf 14966595743) (lf 8486466157489704943750) (lf 131407411765419) (lf 15704342533)) (node (lf 499757) (lf 6107586627) (lf 203417839091762) (lf 16644186232)))) (node (node (node (node (lf 1597575) (lf 109962437656616) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 119311307415701) (lf 8255266875)) (node (node (lf 1712273) (lf 138553901154406) (lf 1712273) (lf 1712273)) (lf 8120639529) (lf 51133398294605) (lf 3490073)) (node (lf 10404224882845128286226) (lf 140200551866527) (lf 1153043564894748832) (lf 3424633)) (node (lf 8338730055520019054755) (lf 981897982156300482) (lf 13429788193594112835628) (lf 12483354682))) (node (node (node (lf 1122439) (lf 128654940913716) (lf 1122439) (lf 1122439)) (lf 3557187619) (lf 118211661586583) (lf 1720444884026638398)) (node (lf 46732801155093) (lf 33539064487963) (lf 139103053766861) (lf 3178809)) (node (lf 4093911069) (lf 13624729795) (lf 127008761233574) (lf 3441023)) (node (lf 15503581351) (lf 7449731143) (lf 132507192090799) (lf 16644104312))) (node (node (node (lf 630829) (lf 117661166649416) (lf 630829) (lf 630829)) (lf 11363464596172608782356) (lf 136903762043033) (lf 17249050873)) (node (lf 10256777031044682629126) (lf 4094124061) (lf 12913148743045081579550) (lf 3375445)) (node (lf 1302559) (lf 56630687948871) (lf 991305) (lf 12482723845)) (node (lf 129204361732267) (lf 132505178595529) (lf 9372022478413690945710) (lf 14228267092))) (node (node (node (lf 1433745) (lf 119861129461846) (lf 1433745) (lf 1433745)) (lf 12819308695) (lf 50033349713947) (lf 3211529)) (node (lf 10330428900450345598984) (lf 139100905971885) (lf 140202699579599) (lf 3211615)) (node (lf 12819095703) (lf 114912455614601) (lf 130857655943338) (lf 16643981317)) (node (lf 11879686309) (lf 14295916739) (lf 15168323762) (lf 17046839422)))) (node (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 990910679573217428) (lf 8389369917)) (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 12416622761) (lf 68725718605853) (lf 3522845)) (node (lf 120407194820755) (lf 4228358201) (lf 15504007331) (lf 3539321)) (node (lf 774711505958748292) (lf 663629) (lf 69826572574823) (lf 14228185172))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 1482931) (lf 972895731106496662) (lf 140754603065566)) (node (lf 117108257235091) (lf 94905178115550791936065562) (lf 14832803997) (lf 3350935)) (node (lf 6241624093) (lf 15235375299) (lf 991335) (lf 1089543)) (node (lf 101716705222793) (lf 14966989007) (lf 140203907735759) (lf 17046757502))) (node (node (node (lf 1679505) (lf 131954818023496) (lf 1679505) (lf 1679505)) (lf 103915996995733) (lf 136903762026697) (lf 3162371)) (node (lf 118208171548823) (lf 68723570860077) (lf 17114587355) (lf 3539285)) (node (lf 6375612447) (lf 118211393167559) (lf 8121098281) (lf 14227767301)) (node (lf 129204361715875) (lf 16174948553) (lf 140753663541424) (lf 14630920282))) (node (node (node (lf 1695879) (lf 136353804124246) (lf 1695879) (lf 1695879)) (lf 104465954128022) (lf 122610379350171) (lf 3260685)) (node (lf 119307280507017) (lf 1135011022429913244) (lf 17248805085) (lf 3342701)) (node (lf 2214846489) (lf 972891882211819656) (lf 8389533803) (lf 17046683653)) (node (lf 1433647) (lf 14430134419) (lf 17181909176) (lf 109961363914776)))) (node (node (node (node (lf 1122437) (lf 138549740404776) (lf 1122437) (lf 1122437)) (lf 7583703081) (lf 1761367) (lf 17181941948)) (node (node (lf 14161191059) (lf 139654083887216) (lf 14161191059) (lf 14161191059)) (lf 16711622825) (lf 12839492372788972978204) (lf 3457321)) (node (lf 981871590655615122) (lf 1441185969646010400) (lf 1892455) (lf 3391869)) (node (lf 11342766243) (lf 14832738507) (lf 69826438324303) (lf 14630838362))) (node (node (node (lf 6198790635083801870468) (lf 119859250413626) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1532083) (lf 119311441764553) (lf 140203706269886)) (node (lf 117110136316053) (lf 103916399648923) (lf 139103053717661) (lf 3473729)) (node (lf 12684861595) (lf 117111747322053) (lf 7584145481) (lf 1089553)) (node (lf 828755251310133384) (lf 16040714443) (lf 131407411994799) (lf 11275477032))) (node (node (node (lf 1679517) (lf 117661971955796) (lf 1679517) (lf 1679517)) (lf 846777897163571364) (lf 14564270233) (lf 3252619)) (node (lf 14429642899) (lf 8389107757) (lf 14967038111) (lf 3490135)) (node (lf 6375858207) (lf 127008023044291) (lf 7449960523) (lf 14630469637)) (node (lf 1053937981860438178) (lf 6107603027) (lf 140753663295664) (lf 15704662122))) (node (node (node (lf 927837191354318982) (lf 128657491050586) (lf 927837191354318982) (lf 927837191354318982)) (lf 1515577) (lf 122610245001371) (lf 3244303)) (node (lf 7969822190145161576596) (lf 4228341807) (lf 17248805073) (lf 3359091)) (node (lf 10805813401) (lf 12175328513094859710530) (lf 8389484621) (lf 1187975)) (node (lf 7449468971) (lf 1744981) (lf 8523849851) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7400d85f30e1a1c5433186690d4e1b4438f868f12ee03c43ab81750632252c3a5825505960b74492877286331cf439a831306160c443a7807f09c20c6431b83b90a1a123425a89690ee50c66322864b123d033e466876f0002007400d85f30e161c3438a866d0cc619a439486a70da21a3c4bb80f10eae033c128825504560b2c18c82dd0c5a18ac3b984c50c3e19443af876b07da165c2ca85ef0ec6144c3b340cf919a1dbc00085f30e1a198c36889770eae1c2c336872901921cd400c874b046e033c3b1894b05fa18b426184c50ebe0fb425085ef0906239405d854f082e11443a940cf919a14dc3b74001919a1dbc148875b0002032446680cf0edd054e2558622819f17cc2f0801d0e1a198c3688407124e1d5a000c0c9119a1dbc3ad80010516007400d85f30e1a1c5433186690d4e1a3c12a825101e20c642f289368097069c29b8762800323343b782910eb6032400e801b009600043bb899901e205d448d4001809623343b782910e9608dc3ad80c9003a006c00087330be61c2c38687130e2a19b433186670cd21ca436886c70d1e03c40ba8153019e1a3432f867f12821d8c4578757081626542038903091a11141ed875f0ea6134c1e3404b919a1dbc3a580c900961ddc325876b0a7a268c3b1404b919a1dbc148874b046e1d6c064804b0e76007400d80010e6617cc385870d0e261c5433686630cce19a439486d10d8e1a3c0788153019e1a2c34686590cbe1b3433f89410ec622bc3ab8995080e111427d83db0ea610ec1a2836b075225f41e443a987520eaa457c3eb129a10f417e843504fa136c4574941846e250417e8277052e251a48dc5f312921d5c26e801d00361c3438986630cce1b44363891b088a101c205875307b612341e3c43b0a1a0d141e3836a92fb0d6c2aa87528d0b1bcc330c06b0cc21a1248dc949132a1d5a466c9b9119a26ac3a5828313561d2c48d85e3003a25f412849ab923625c2466c9b9019226cc46689aa92a70b5415948cd938627044b588fd05fa0a343a381a70ec6192422987770eae254c466897693870a0c3a549c184fe17ea4d9c9b9136617d400e84530eae25c43a589770daa19a4355825505960b7430f8772937f111c2fa499387e6264a4dec27f0bf126e63ad8447137126ee2f28406937326cc2fa49b786520d924dac5a30c51265600e89949367193c329891e93630ba431149af82360b22457c73d0e6a00640d781ad115e01fa458c8b10d5126b645886d2935709fc2fb491f923e1dca4d4c1a70a55237611f88dc934f171431b49a586b614a24d1c5570e8e26860d38934933f083c03f48cd919a1ca24cec29b0bf1266e4cb86ba93331a3c334899887570eac31449998e2a17ca4cbc7210d4d2656203890307b61d7c4c9c4d30869264637a868e931f0d6c21c498d867e104a332c6650e1d262e38787110d79262631683b10c551a4e38d86929307260c352498788420ebc31449858b3218a24c1c66d0e5218b24c0c6050bfe1d3c1858776929708dc13b8297129525fe17482c492fb1aac33486d512ee1d5c4bdc4530be925e622985fa92ef00744b649758596187a4b9c64f12e30a6c2fb496f8ca218724b6c3dd080d25ae11b829b04ed25a616886188d3f199c34f4967896a2596322861c92c70cf420949618b6218e24aec95d0be5257e1af843a92bb18644adc70d12b31c8438f495792421a924aac29b0bf5240e00e890292a7194c31585970ed522be45784df08692546223894f8c9217d24a6c3eb0c5a10f42618434929715443a3494987d610f426e8434928f15143a349418e761ccc2f9870b0cda1ca4316862b0762250249bc01d0e161c3433686630e521b44203875707d610f421a84c309ba24da4a1c3ed1285251649e824c9287128424249418b4a01aa356c66b0d5924ee49d86d0927f1d2c128893d8d4e24ee33189398e1a17ca49bc62d0eed24d611b829704f124ce20389318cd21b52497c6d5125b1bd4355492b8e421b42494c2a50bf5249e1f5843d086a137426987770c121d7a492c6450c3d248e38589218e561ca248fc5810ed52476273843a9237192432787770bfe1dca48cc64f0c3d245e31589158e5219b4489c70b0be524461218241002d243e22588f8921b0ac4358c66d0d6124061ad8900921712d430e49098d4a1bfe33686ff0bcd241e36e87110e5d24161ad852e92070f7c203490187d610fc21b48ff8b62177246fc8df0d4d23f611b829b04f123ee22388f98ca617d247bc22d05aa093247ac64911e711842fc45878b0e162402848f1873e1872477c3eb088210d2474c3c311d123b60ed857291d716a42b948e9842601fa473c6470c6d239619b88e38a2e005a15fc5ed057e1212470c5b70c8618da46fc7210e19237618582c491b70fc42f748d58ce2235246cc2c502e6121246bc11b090923562c2805091a70c2c31f48d1847e0b12467c5130bdd233633686ce919719b436c8420919312bc03148c7848a091c00b48c58cfa1976028865d0ce5195e32b8002918714641c685709183146428d8016917f000c02886570e3219c245ec2eb0c4522ee1c584eb090522e62f588a8916f0d6c21948b5800601ac32d871b0cf922ce33e806a9163199439148af87ea0fdc00b48ad834214ba455c0d9086d22a60d3852e914f229c44685351135229e29b85491115) (q (ReplayFast.packedGroup 6 0x1dfc48849ef80da014c11f8243023923fe11f85ee825319b4047808b00a6015c09489ef0982143c32888ff0fc615243f349ef896a19b404781290116143c4f787e70fd6160429b87e30fb627c6047808d0af217642d487de93df26543f549c58fde192c4fc49b98fce265632989f892ff0684295492d8b2218aa468c2fd0602234247fc64f0a1d1ca611c85ee8dcb1efc15187c28db30fac21941298cda140c09487d30ea611143f386d58a9e1f2a368c6d5125a093a2c3c3010c5504a628187d70cda014c02b848d07c204a43f3845308ba1f3c26087cb08061b3c39587290b0e1fbc30484c513de27c42a587e28b0f18dc2c389950fb519f62cb834b0ce7054c31443fd802200541fe42af845a093a094c7d707c2014c02b848d025213143f782af0f9e130447f89e28b0f16c42dd895c855f1f5c09484c50fde140c22884b50fd61f2c047808d0e7627e2094c7d707c2140c3bd80810e7a123415787ef0c121b942f9870d0e1e1c2c39087110e561b4438f86e30e5e1b6423986290c5a10842118201075e0574035867d0e3619cc20187cf096a1fac4a686190fc604a42c346e5855e1fbc3eb848d137212d43e7860907c2271438886e50e5e11cc316810705fa0a144bf87c2938b1b4c20149b980a6015c4dc42af80a6015c15788ff1373130422a82910f7523fe14887bb08be23fc3e542af8fae0f8424685f30e1a1c8436882af096a100c3e742af8fae0f8438687210e021b8c38f848d0fd6180c30c84730596041c46e87c7055e179a39dc5dd0a861cea149c293138a1efa47fc5430aaa1f6c47f87e2927f150c3ed48c787d622da2b2c013023626e2160c77f0e8215942f782c1118d230e49f86fa858317b41c6848b0582230a4fac64b13e9281616481db13f927d64fc87ea8cdb27d43f5866d13f125a630289688cdb13dc33649db8c0a1bea336c9f50cda1fac489c9db0b562492336c66d122601c403684a109e5280e31485910bb527ee05f81048cdb244c4fd87e713e619b2500c3c70c3119b633689fb0be61f9a336ca010fc613744fa87eb0fde17fc261808f011a1c2c33687290c52164427b85da940327d44ffc5810fd527ee489844113f613dc2fc49fd8aee1f7a4fdc91309ba1fbc4fa87eb0bfe0fac261848d05361f0c16e86190e3a19b439486290c5a164418087c7047e27ec3f1865313b527ee4e685970fbe233c3ed49f98b021f8a4fbc08b01120364150810293eb12d448949f38116022413f82910f760364221810293b7023c04685da9227276c26e891291a323443e349f1811e023432685dc93df164431449cd8c0e27324f6c35b08960dda4d5c44b0bf5244e27a84f7122617d43f349138fde26ac48987c2927724ec202491393b6134c3eb86090f9e0f7c27b84c3091a023c0468285122619b4370872908e218a41bd85910bb61f8c2cb85950fb61f7c4f2c5130ad526ae4ed84d30fae1f3c27a89e5091a26aa4f4c0d90f7526ae3f784c307be022c04489e90cda1c2c4d589eb0f76036408149eb852217ca4f4c6090dc21ca4239862d020e0bf44bf49e780a61d0406c80df018925fe11b862d060225fc3e349e593b6015c02984d30981276636d87210e01274e1ee834b13b210824cac6410a6a1f8c4e9899491c71dfc3a0851511c5276e3e787d307ba123427a89db13ba1f9c4ef89e38be6278638686638cc61b4420149df8116022413f829102061eea4eec4f70be9276e3e7848d098603243e983dd0846276636c866d0d9e100a4ebc04b0e1502960368053014a047a4eac06d0efe028c07149d3811e02342d585da93a3135c28649cf87ba100a4e6c5950c5126564ca87de93970a7c13c49958af215d43f587e30c9a26524e4c2a50bed271e1ee8404938b0234044827f11e5270e0d68532938306b429749b98722122a4d9c6430c391b06398831f0cd719ac36049ab84fe17ca4d1c4ab0c3926564a6894681d716442ec40ab82f202ac075465b8e36196a462c8c500d525b6057896c93030a14116897d859a09324aec9470fbd23fe047808d0c8623fa338c67100a12536047808d0bbd252e3f785950fc5251e2ba87e292830b74142895c927f256c2f949378aee1f8a493c5b10bb124962bc87de923f0f7405784048cb30a2c2f946578cb2195a48dc34b08411bee16e86188de302bc127468380d6169c34186f10df50bde195839d06850bd617b805d05e9240e1f6848491e7069c0e048e58b6a06ac29548cd91e20e3a464c3a3068522be399854b0a9a203a3a9c08b011e1f4c223850e8e7716c43ed40f18aa61d5201cc03901e11cce42b855310351c4e38988530aa6205a389c5390a76203a258c4b111911b7622f850e8d9b0d6429446c78b621752353c2850be51a3e2ef82070ba91a360cf82788cff08dc131466989b60d5c21c4667835a09e232fc2a10bf1178e15385f88793144c29443c792421c721d5c2a111e50ea62d588e686330f5c2d485d482a7241c21040cf8e221b72025c72b0db1000606488cd0ede0004149828b0e8e1d2c025893480030004466876f0192007406785e3127e054c3bb873d0e6a252c4c0831306160c443b9807f0e9e1914270860f0c6e17043b341538bc6007430585ff0c121d3c3b9875f127e0ba42f9870d0cc61b444bb81530ead033e00088cd0ede032406783190eed0dae177861e8633) (ReplayFast.packedGroup 6 0x29f444d4a83843e0c7245fc8bf082d22d606c827685a70b4c12643e987d20f9c08588b4917f02a445f824e9197232c3854a81920e18a253fc66b0e6129f610f8281063929ee380872d0c5129e61e1836294ef1cd453ac8df0d4d22fe1658624821b043445f4a7388ae17d23ebc7d7001e002c00686e694e3118c32f4a6f845a1c02536c57511392996532810e94d71c043964a69845a179c356873494cf123430e49838602260c39a4a658d2622ca531c28f050a202a530c5f30e16248452fc3010c591cd6166873494bb182c304883e839f073c2b743b7876e0f041bb4a5b8aa2208246dc20d0422063a3dbc1db0ad91ece302860110851ebe01a8031086d1eae301860110fd1e9e2bc88988f4716043cfc57911251e6e011802104c51e5e28d823b0bdd1e4e30285ff10951e3e1f7878b8a3217ba3c3c17101c51e0e28a852880870224021477f847a236a3bec0df04ed1dd63018605107d1d860f4856c8e8300d401985328e73098c13081f3032d1cd6116828104990ce61c68338802f1db400b472b8eba1caa390c7590e411c6e3ba871a8e331dc438c47118ef21c42384c7690e111c1e3aa87068e0b1d3438247038e8a1c0a37cc7650df11bd63a486f48dd31d4437446e78ec21b9a03fc74100fd1b8e3a086e28dc31cfc370402f803e00ba013c737004d1ade00c86b68087007c021403f803e00fa020c01f008100ee0418029007501fe39c807e801f003c03f400d801a01fa005c00b00fd005e3d580168e571e6c00b47218f2e005a38dc7b3002d1c663d780168e231edc00b47098f4e005a383c793002d1c163c580168e071e0c00b46f98f46005a37ac787002d1ba63c780168dcf1e7c00b46e38efe005a370c77d002d01d603a801680e701cc00b4035806a005a019c033002d00be0178016804f009c00b46b78e6a005a03bc077002d00c6018801680a31adc028406b8df201aa33bc6f90ced1a1e38486868dbf1c6c37446a18e321a82345c7190d1519e63888678864f1c8419346cb8e421b8a359c7210d651b0e39586e082731b0c09c46918d861a42362c6f50dcd1a5e37a86de8bcf1c1c2f346818e0a179a33cc7030bcd0ece36583b2864f1b1419341398d2e04e2035c68100d5014633c80508ceb19d402846778cee0142476c51b11d9289601a8a248acb0fec2b240ab850602aa511c035144528a61208a2891cb145c47248eb8a2623aa110c087044105ee042817a8167007405940cd8056033252cc517115900ee00d803a94af17fc31549f7889e27da4dbc035136d232601288c886cf00d41b34363806a0d8a1b2c03506c9010e017804287b3023c1ec40c38042030a062c0210189031e01080c6844f023411341818116060201fc02f007d0106017804091d300d447440e38062038a114c08d0451066e011819a836300cc0d84343804a0d0a1a0c025068106660118198832f008c0cb4a3f804228fa4fcc39d13f10bde01282f694ab08fc5154a5380c20bea528c3610a651c063908700949f0e2c2b54a4d8716144c2de856a949700f41bb4a49849a1aa638886a8948f05b41624a4583a60b0a33dc67b00d5290e26e863a85c70b8c30c465b898a0f8421040038cb6000a520c1d9058528fe04d813d018d062e0c58189058528f62bc886494770f4c2844a398b3a18a251bc3f30bdd28d62ba88649467219c2c0886a94630f844304a2f841215b2516c58110cd28ae0d38274945306b413e4a27899a18b24e0c517138128961b183b507861762511c30911d112fe25f84bd00c512ee25c84bb00c528860b98314943f098c12f81490189287616888428e031c042f3499f8066267a50dc30b118128662dc830d0c71285e01080250831285622585f494270c4c31d4a1187d6110420b4a0f82de10ea503c485090e0cd41c8467b8e3219ea4fcc32b072127662f389d9084127c601080250835279e3ed895d94161fac09487e70a9227c43f14927845a0932471c30b04f9231e32086368253282c3f581290fb619b4047808b132a143c22e85390f95230611f827c8a07076c2b841298252023c044874100ae128428187cb08ba0ddc1bc83550685140e1608503025212943f5841f0efe01c41b488c10b5227e2369c7110da52306289852906c61d4e1c6856a8a07140c2fa86530fbe282c46045038a061d4c3ef894d11831f8c2bb87ea8ea72574326894c8e1f09bc2fc42c182521294160451d843e0c8a160c7d305821f9c09483f30cda123425084470ea61f3c21a843313ee192406f89e70f761fbc3f587410efe1c3c3e1829b046e098c2f788e311820ccc0c3851c8e1f17fc16e80af05061bec39187110da61aa412785e508090b063e98a0b05821c3a38fc43f118d1c3e336808f01161c3c2878449062d1c3e09483f30cda140c21a80d9062f27ac3dd42c18582249c3f787eb0bfe281c3f1808f011a1234386870f0e421c4438f872f0c32283c2ed8591062e18aa160c2c1141f04a41f9866d0a0610cc4f7835b0da927be29b87da8583249c3f787eb0bfe281c3f1812907e619b4047808d00de01c424685f30e1a1c3c39087110e3e1cbc30c8a0d0596176c2e785910c560bf44b488d10f8e27bc16082c2941b023c04685db0b522492505c4a50251249e50387e3011e023429b89270fb52826303862a8ad315a41644a07825212944ff49118e82))) (q (ReplayFast.packedGroup 6 0x28221dcc025004210f41f5841480b30ffc02d8059096a2bd432286210c6e0bcc27e863b0a1a0c3418783b900fd1b4605786d1123d167e2cf867a93af17cc4eb842496a7009400f83d7088a0de25a8c025004212ac5a7c3ed08352d360028009000e1c8422a8af4942f11041f58a16969700240038005088e11843ae8b1d0e052d260048007000a1c842298af4968f15dc00b4b0d87be2c324f8c3ed13e12c360578b0c938f1bfc385412f864604bc18e41378c8a18da096c133063e04c409689c6826704dc09989c6857b0af40ee4673899619ca595c4d70c752516002800700122cac0028007001208dc38282cd12892d161808b2a968707642b645878c16161a4d2c5a913492d062f98718967f17fc37d48e189c22382596c4e300fd25160048007000a2cb438c82850456251259ec05b003e008c0df81c3040608a259dc2a90bf12ce60048007000a2cda596cb2d004a007c59c844b06f217d42fd8b2d0bda09ac27f843496732cb40788749053e111c2fd4b2f85ba0932596c22b0012001c002875d165e1c6c5968b3b0eb208dc3828b390e060b7458e4b3985421184003800500122cbc59c871a967717b42298a16965b2cb413f8005000e0024597871b05061d142308b398bf22cde3298b24965f193c597861c966b13143bc4b2f8eba00240038005091a12d425287590dce2ccc0048007000a08fc15087510e0618445974b338c9e17da598c575002d2cbe1ee822b0d0224c448f8b2d846e1d32595c23f0dd12ca62dc8b27862218e2592c581002d2c8e1de848889fb060427e81650c752b9e21e8ae6964302fc1304b1f85de0bc4031497592ea2c761ee80af0da2101a58dc3d706ed0d9e194836696330b140f682c8962f0b840bc8324962b059c0c04b1386160b0a545c51315152c461178700961f0a6c13a4b0d85aa1244127892f925e1012585c5150a2e1c22584c1a7053e06fa56cc33f15b12c1e006800f00612c162d4852a96070084012841c95d310dc1e089b6955b131c3144a8587be11ca4dec0990185260e328890a81e71944578401b81e6006c56948df815e196446f824e8ce716641a48672921b0f74211828793ae17ca00dc0f3050e160400d490982561baa234c0af01d9006e48483010fc21dac3d484690502243416a860b045a276c24c849b0036197447b86a50d62248415882b30c5626240ad81ff116511a61408469121b2434391446990ce1f843b582d50c16276c55684c508d221d2484c60b060218b4397828112190a1e14380f28def02a457f42878b02154444d40f3950a0a1c40f864f0dee03cc2238813098a2bc440a465f880e24c434040f38986193c305822d15e226f440a84c5102603cc40883df1212204c166822d0cbe093a45fc21b06391bde305822d06020b34316872f0d520f9423084530fe22044378c2830de1197e05786f687cb193c2fa4287950a260c14383e511390a1e14383e585021cd44cb86bb15d103ce32784b515e623bc1f280f30a150f9632784b515e623bc28580990286030a143c22d0f521f84166865f08c2114c223880310ce21d414384c507c9197e16683010c9e182c1168af11102131443a865f0d4a1ac4159846d0dfd197e3278281059a08b445f8867050e197c4014b0186520d0257fc3ed0942105a57ec57510e51a160578406899f1a142674afb865e0eec1b148bf896a0fac45f4a85950a20742a4881a95f31c3457bc99713012bbe26f84db151d19b63368aee95eb00840128759096a1072336c08b011e19b42884af3896a2b9e1f58416950b2b9c39a830115092bc6252861c95df022c047850e95db00b4015842495d71294269850a95d30c045414a85932e1aec2ab8a8495070b345414ae794ee226a572c445116d2a161668a849577090455d4ae38b0220c2570c41315bf0cac1ce834095bb160444f43e387be100a1a3c34707c52b6e2ba889895b30fac21f841295af110c20b4abf87da12ac20b4aab957e05ea234c22d091a11a450882b301522aaa56ac6a9049d2b4e2c0881a850f0a1c37848b19162093a1f1c3e308412b462c087a8959f03245494acd87ba1082565c4630bf52b2615085fa94fb0c041668a7c95832b042414ac787f6090c2f749838c16260a562c2411587146c2f74a5f8c16297a560c16d09112afe035869c957b06bc2994abb835209d255cc13d0136030a16bc59105ad2ade1cc865c956b0b3415942d7838a15b20f1c2d703c60ac215ac2b1056a08d40884ab38b1a1972558c7c30016003c0068704955f0fac20c4aad845a0b544ed839900361bac095813505662aae1278aa98d521ad2375c49d0cee1baa553c00d0de90b4e0068718803708b41694001803a006c00080ec921b1aa447b42d385a6078c48686a4930f132c4c34aa5875e1082551c4cb02a626d2550c58110051bce2268a8687cb0a0416683010c1608b435286ab132e1ac449089310d760acc158862b0c5a0c7c0ad81ff0762049433d88b30cc21a6434986f302f6044426780af07ca101a54fc18903b92a761f9844f150d2a6e1ee887a953309041218710952f0364226835b086d2a560d68361151d2a4e1ee842295230f7433c4a8f801e002c0194a8d877a27e2545c5a90a510b4e11682d28def1fc432fc44f0cbd163e2c780510ded2a2622085f48fb31f643d088c4950f036421a4a85903a) (q (ReplayFast.packedGroup 6 0x32431682fd122209f40d385510f7d2a3e047808b09861422144c08d01160224037806d00e209fc14987bb0206041404c80bf0dc606b455881c105121efa53ac0bf082d0d9e1bb836706f1299614f85f6945f0ba411c82c2944b09e45b28276943f004c0624a1785ca0b9c03149d1854a0a9c01f49bb87d6110420949b58c3a12ec23ac2eb0c3d056623a847102b204ac532495787ae11442834945834a14aa471c62b131205540fd88b2918714ac2948355035a00d23d7c3ed1646240a3c3c0a30f0d1c0e3dd800d001e002c38147798bda09d413c816f01c51dc6131809f0e09087610e88c4800b001458f476d800a2bba3b4c005160d1d960028a948ebb00145474075800a01d2039c00500e500c6002803080ef001403b4033800a00ca3a0c0050f5d00d600280348e3300143a044bf800a12fa25dc00509751c160028a1e896300142584063800a018a15fc08f0116274215ec609098a18a212bc4b50c3a193c00280750c460af415f8983002e17b42f580770e32095c20d87050ae215d43844705873a0e3a15ec1ed0579095e12b875d14ea1c1215fc0050c3a188c4c180170bd601cc15f84c312ca193c27d87110e322bfc2968b450eba255c317475d859608ac05482570e0a0a1412742bf8bda121415f813f02391d3631a843a8e8b07ac0ee452d800a16442cb87410df101662898532803f1334182862e8033144c2d4852c801300140198031045608b447186e8800f0a7c2fe40058012001c0028019003e1d14150829d00b1016e28985bf1685007e00c8009000e001400f874d05360a5c02cc7190aa21bd2012c6430c7100861eb85d8803f00140048007003e1c840728021004a1c6c02c866516922d0202cc0590ed215d402d876c80b31cbc0028009000e007c39080e5004a1c6c12488c30eca251428985ef07d61d7402c877116c609f23b8c005000e0024072801f0e42009438d824911861d9400c81a716920aaa02cc0050012001c00f8721128a230c3b280e5004a1c6c28985ef07d61d74124878700b22d243b8405981920014004800716a21b9c01085f30e16012c02c81c30ef109460b480e281e313144e6405b8e4600140048007003e1c8407280250e3626d44b740258492230c3b280190012001c00285810af21db438485a90a2626a428985a900b600241558a17151614ac0d782270bb20f5c512401f815e0924072801900420024003800504a206cc155801f0dae1ab412a82cb05ba1c6c2a6876d0c9a187a00fc8c30eca02bc1288019049203940d982ab080e0024003800507ba1cac0788025003e0d6c22583748e9311742fa425180421d244dd82510e1926ee0048007000a006414f8719004217ca128c0af1256265c12880af1375230e0048007000a0064461829f0a6e1c624dac009000e001424684a1096a2cf2461c009000e001429d86f4827305e405681388f37038413e47598af21c6a3aac4cb13691d460d88211145d070e1f08b028047167450440198012001c00288c30e3200642a480168033006400380050012230c38c8b5d0ea2001c00280090f361c1416688c30e32008400f802305fa17cc2a887170e9219ac0e1807f842e0c7200cc009000e001400c872b00fe2d4c383407f8012001c00288c30a9e1c6200cc007000a002446187190032153c3aa401980321d640048007000a230c38c80210be61c2c02583dd128a2cd41a284250a6e03243b2827704f206bc1ac830900fd2cd6012801f165b0f5c1b94b03898a108a4f8c3d10ba9230e0048007000a230c599871a9187001c0028009166e008400c8759000e0014004879b0e0a0b742fc8b4b08c21794381873f815e1cde20386d70d5a095200cc0190772001c002800907fe2d2459c871a8773114c2fc43498c9217e200cc007000a00243cd870500421c6400c83b9091a12d4250871b0dce180c4614019801200140038719169a1c0c3cd870507fe008439f80190eba17cc386870b12b2248459a871b05ba15e4384834905fa262c0bc87370ef22cfc5ba858d0b161baa39bc313062201fc59685c10c6e1604325876c8693002400380050e3200843ae85f30e1a25642bc87090e16012c490894506921de413b87870c7618fc32585bb114d0d26003800500121e6c3828b3f0b1a12342c58b0308a21d541a489f10dcd0d2639f873700320f845ba849706920c0c5bbc30511892cd60048007000a1c643cd80210eba17cc385804b12422d344a28b510dce0f845b1827701921e1c211805916692d8e0028009000e2d4437382fd16ea1de4189805906222d8a5bac609098a18b25b9c6430c752d764a285370aa21d945158748969b1154003800500121e6c38283ff00422c0c24685f3169a1284386871b0dce25645ae4b3d8e362d743734021800e0014004827f0f361c1401082810de90086010877104fe2cf413f8b708f3725143cd4b718ca617da5b6c64f0c39008613f89450042008c5b64b6f87ba10925b6c28504c61d325b5c483078a15aa0abc5c109d618fa0aac15502ae18b25b4c20504512d9e06c844913252d9610781b096c7138403f4b2d89c22cb25b0c4910c0618625afc3df0922101216cc2d904992abe2218aae96bb180c37d4b5b83b20b225acc1d9061a0b225abc64f15e12d5616e831c95eb192c31b498b8be6262c18f434989960d2421044fd8b2a) (ReplayFast.packedGroup 6 0x2c5c09a81310072088215fc0810e7a0b2c17082df058619742bf89e90fbd0876046821d0fbe0afc3f386490ca6252a15fc21d0fbe0afc16087d3062f00ec3e783eb02b90b0650587eb011a0a2416042bf94161fac10e87df011a0afc160c7ef0c9624da15fc03b0f9e10f410e87df0b220da449280710b3a08fc3ed85ef07e20fbc59c42938236240a10ec03b0bc21f3a0aec23f02b9015e038805707da0fc41f7838f11da1b8a0aec9250bdd03f6008811c811b02344a687e2811b282c3f5808f01162574286808d09ae1fbc2ff803b0f9e19b421e84530fce11543dd84c305261c2c49086290c5a27342cb82fd0fbe1f6c18089d50f8d023601d87cf0cda114c3f384510f960afc01d87cf0cda10f40368071011e022c4ae850d09e6114c3f384510f96023c046873a80a718b40ae84228077282c3f583170fde17fc01d805308921f4c1ee82c10e1a2564094892b00aa03f2094c2e10936186207ec2c10e2e19ac01d805308921f4c1ee83170fde282c3f581290fce17fc385898712420874072877b01021cf407e858d0cee197433d869d16861d540bd8a570fb607ec2328322858300ec029845f0f9604a43f3851d127d03f601d805308be1f2c09487e7043a282c3f580e501021cf434c867102f603f414787bf0a8624443ed40fd85be17cc38b81e50cd60c9202ac4990805014e18b87ef02521f9c50587eb0bfe00ec1ff808f01160224037806d00aa014c03882890fa60b0459b85090fae130c24883df0c2a198c31680d9053203f417d8a3f11a1198e50587eb00760c5c3f785ff02521f9c14482c100da01bc0388b370fae12441ef86150e5e1cb433289590a3a1bec3ed85450dc9185614487d313be022c0448105015224ea094c3170fde00ec1ff8925011e022c044806d00e204a423085090cde0a9c08280b50cc60bf418087c713ee08dc13a84f30bde11f41fc82c903121b8a10ec3170fde0c1450587eb0bfe198c3f3821d0c2a18b2331c08b007611840448a0b0fd60ffc18b87ef0252023c28484c30cde0a9c08180c90bfe18b439780cf0cc62a4c3e9466f8542022c0448053020a040c04c80c68cc727dc01d46158e5e19944f7851d807617cc232c28f08c9087618b87ef007601bc0368071099a13243e982c10fae112459b421b8436087218bc9f5062d119648887be862f00ec336846108be1f9c3e5894d057f15543f1403b8f76119401d89eb0fcd00ee18b87ef00761b541ee8a0b0fd6023c045806f00da01c4094850d057e130c58187d70c06134436d8423019214742abc7230da6100a28ec6fb12d21f0c3e3830b12d513461ee866288cb282c3f5803b062e1fbc386895908ca130c047808b09a111963868959062e1fbc01d8a0b0fd6023c045846509a31434246863b06162c1a232c6cb12b20c5c3f78a0b0fd601bc036807109ae2c0c3eb8603150a2d8408382cb11ba2c1a18bc03b14161fac047808d011617fc4ff87e3062e14342618a030daa023c045803b062e143426189ff0fc6282c3f5866d07ba1cbc36980cf0cca108c232845d0f96246c50687da88cb0f743dd87e70be603a420343178daa04a41ee8465062e1f9a232c48d13c105de1fc85ee82bf1f9c32989ff0fc500ee50587eb13721eec14886d514161fac2f9870b0c2a0f7401d8987138900ee36a8a0b0fd61eec2f987170cd61c544c8870b009617c4036806f00e2265424887d70932126c24683dd083e0ffc047808b01021cf4461864b09ae1f8c284846506d2162432e866f09a2032c0bb842301de057c28e803a89a3189c49286ef09a210841a285570f7e14f445487da91871b5450587eb0f7617cc38b866b0e16012c49085f10c2a01b40378071132a12443eb848d07ba107c1ff89250ef602043f78289169213ec2328ab316861d544598a570fb607ec2c8831d11860b441fd88d70f8d2ace50587eb132a126424d80810e7a2aca5a5c0af04a92d2606584cd08452a961d88aa4930f012c4908986968b0fec46b4b438ef6020418183051165185650587eb0c2a26523aac77b01021d5445983030b4a295a149c5f3052614f43ed49ff941627fa4cac6d514161fac1ee87bb137227844f546d58fa61b544ca87e694d726b45af499594161fac4ca8a6a8dab1eec14887d314161fac037806d00e22d0c16087d3011e022c28484450da927d650589f493d30e344f44b4389a61f5c24883df13c52c7e2ca85869417282c32787e70ca22c7a5a0c38d0905282e505861c967b28a42e64b398dc60d8c4e14b37811e022c59b85088bc324942c8856d03b6178259bc4d305121f4a58fc5490fc5275611f89250bde17844ea8a2893d3076c37149df93be0a444f44925963e1f6c2898924966b098c04c870496470ccc1b2494783ca0c72492c7df128e24943f58a0b12dd25764ae87db163f2bbc29b87e6924b2c7c492455f8e1a1c2c365892108e2157c3144b1f95de1f9c28989ee960f25a43e349138b021f8c3258912960701bc03680710922135c3eb4aef95de1f8c047808d0ca6177a577c9ff02522bbc30e432d865a0d0a577c5810c9e1faa54ac11b09112a3e196834094d7111c33649e787c229ac5ba4911811a02240d3829d0381178611f878f0bde0fc437142898daa14dc4f38a8f0fb6023c044805706ee0de41a2832906860a242f9870b1242012c21084270bc2)))) (q (q (ReplayFast.packedGroup 6 0x16dc3df4b03834e09e24cdc99b09092ade1f689031337120c089838700c5079616e85ff0d7a1c8c3978b55063e1bec0f288e302622ada126c31d13360932579c4410db129161758a4495df115c553c29f0bf529e62888b150a0d2986307860d107d285e30f861d097a00124a3c31112491d6e0c9825e8c8714ac53c852e83cf251c50b87170cd61c2c490870d12b20fac553887b14c221e4321883d07da21bc3e887990eb61844168830112d20c7c18e8495092e079c32e88e2954f0fac553864b10ea29845414ab382e205cc5144aa787d6298443c83f107de1cac55388730aee21d4559863b0c6e084c2db831300192ace27084e316520032553caa70b86170400684e314252a9e2f486370ada138427181d783ae003254fc175063d29861f5898314c12a4e2e3863894af0b1c0b5811e947f0c1c00649b38c461b5617682eb00c5190e50b870b12420fac1f883ef0e560fb443785ed147e190c43d86090daa21d452b857510e626cc2c8862b05fa0b2409f811f00f601e40b48b3c9507160443c4a5787d621d41f6886f10f618242f685e905860bf431585910b2a295a36ac3eb147e17a451186d510f126ce2f4856c8dab15e4439856d0b5214dc438464387d61b5443c8a830c8626cc30f82eb097d2a0e1f58a618a9221d236aca3f07d61b542f4857914af15b44394a478af221ca51fc3eb07e20fbc39581db10e615d443a857910f2288e32889b4942f17cc4a3c3eb128e0a14414494784fe0fac1f883ef0e5617b450b82790ef202fc4ff8946942f067c4a3c28f1025079e0f38946941b14dc2a8881693a3154440f401f803e27424dac01f1369001600f80048edb007c3b64769803e1da23b2c01f0ec9003600f800c8017007c005400f803e003a25fc01f097d282e00f8a228977007c25d44b1803e12c201fc01f007d010600f804091d3007c4744063803e018a4e3c3dd138e17ca502c5b314070d6429844ad803e0d94005800f001a00d429844a9803e12b4254806293ff17b41f783f104c6064c01849fd8c96290a169c01f001e0b4a4fdc63913ef1b8c13e49f5922a2dd24f9c01f142d27be00f82ed05d60aec03184b1070e121a4f4c01f001e2a9a377c01f04f214bc377852a93c30c34161820d0c7d277e0b98a4693ab105c20d84510681273600f84b3096e018a4e2c9c5114a180c44349c58bfe182444249b9913a17fc44f41dd8ae215ac10681dc933f007c006800b001e1ba24cac56b0ade146c4aec20b03b925361dd832f071d252e06f827c927f01e403e893786c6004c07149258b8e18fa3e3c1690f8d24760e9856c922714dc4164911840a176246fc35708651f6e3ed883091a3234441848dd89c2235e2db863691a315d441740dd81ba01ca461c7230da6273a454c367036f007c0db803e8fdf07a411347eb834206fa3f3c44708651f8e49085868fbf06bc29547db8b0220d2341c3c714bd0eb649086c30c5a18a42388201075a1a0a3ecc38b071a0d8a3e9c579105d1f3e1cf83908283122c241814102391f2e2c088448f8f028408e47c38a7214d442b47bf803e002c3b447bb834609d23bec14905f51dee14f82c9031206c23aec20b0ad91d5639a899b15051cf6188873c8e8b170431b473d8b8618e239dc01f001a003c005871a8ddf05bc47446e58b0221d2371c21106c91b7e070843486cb007c1b246d58af2160443985ab10e91a7614588de8d33090c3be401b8492006a0f1c60503c51a461168b0c8cdf1d8c3ec45038a36140a336c5bb00b1198e21e8af28cab08fc589463384122a7a01cc3bb007106160c287448c2b144c58545e18aee222a1bac375076a0de22bfc5811115147600f800d0016003c37c449d94da225a232c6cd0855094605082508857007c005800f001a1c62211c01f133d0d96006875c862f1a4436b42c18536098215fc2450bdd0a4e21585f4851308dc06c829904f1030e00880c2843b08dc3828b35002228920fcc0bf0546098a0afc45b02bb0aa42fd408f830a065a046c3f31239022e0cf827481130c7c19281f90441020600980c280e32804315406f846e2c3a036c183032d00ee11f8a3680730cbc1b2401f811a057c01d87cf003e1f2c228895d0116023c284806f00e201b43f78b3709e600e41ad89ee80af0bf4460403980761f3c00f87cb08a2023c0448376803f007c03787ee803f2bbc3f3803914161fac00f87c705a200ec3e780810e7a0c040ae80570fa5057601d87cf003e1f1c57787e70072282c3f5860512ba023c045843d0a12130c53040a582620c7a037ca0b12261faa02bc28908aa262c2f987bb02f21c34385871712b22484335896916ea0c741cc81e50dd5007e0ae803b0f9e023400f87ef0c961f8c50587eb00de18cc02b89fc80df282c3f5803b0f9e0fb41f883ef0dc602942f68a04807300ec3e7808b011209fc14882850f761f0c22a89fa803f022c4ae808f00761f3c00f87e708a61424313892500da01c418b84f307da23fa00fca0b0fd617fc10e895d00761f3c047808b003e1f4c21e89f30a12130c48a8628803f02343138a0b0be219542e887eb0bfe08744ae803b0f9e1dec040806f00da01c4144845509f61eec14885f30e1a1c2c38a871712b224844c8866b0c52295c00f823f0996131417e8303168619ec3eb86df0d460fb42418293057e18641cc849d009a) (q (ReplayFast.packedGroup 6 0x8b4414408b8482022a63fca5f104531f61f6841298f70b940ca823904bd2ebe0ca8bae98f300342d78c0698ef25a43744c75870e140a0fac2e5044a074c0ca81f498cb046458c8c648f6f146c3db4c5d848e31725bbc5ff0e46079455bc30316ed12a62548ab693d3002c4f44c73800a188a19cc5190671029638b866b0e1a256417080a50c3131c6181862a811f07ac0474b7782522dda09dc161027606024abc4a112ad31be21e841298db037c1a9803498d70a3c14887f0940f01ec26c8a0697ef034401847518ea231ac0d48bf685af1ad439782b105ae18aa635c1890ea131a616a822d056105e60bc88c498cf0fb42508c2898cb12a44814c6389d6235a23ac4750c3928fe1848a3e98c308fc1634c5f87f212142418113070a018a62ec11b168a2c645fa42d380160b4a520c75d14812fd62518bf487130e240074c5b87f2003c08c848a8b7316e431e4c5985ba20ca1e3c8a3078e211a23cc5ed08f22c6262bc1ed0ae128de11b8a3698ab135426c800e90ab21542a98818842b088c10a4c5387ba246a628c7d310692b061fc8ac116d6313e60a800e989b191c50c4569952a2f3a23fc5eb08fe15a2622c2451889312e12385ee9893144c47f4c4787820f1429942bf8a2e0afa0d5c1ab001931160ed82c896632cc430a4c43912a154440c4c41823213642434ba789ae2e9a61fc50300ee15ac60a85cc987b30740714c3b835e09d2602cadf18092e5e1f68c05172e27e403d8bb29873158c2f74c37902e1cd44164c35846e0a6c33f85ef030e1ce2595c64916551a0e3418968878f25a41e3858698671e4c30c82d110962cfc4114c318c320b4437d8822985f0b4416e88229187230c4b44c2d81aa1efa615c27501ea09f2614c45514e9309e1b287bf04f53096422801b1061308e421801b105d30860508030983f0c044204c1d82e205a42434a9b953621b25b5c38b16d5306e4cf8a5f0e212ebe11b829704bd0ade2698bae83fb17b413e8365183600ca0e6c2b7056607f40e64c1b8bda06a413e4c19813200c260bc4fb0c3930562b5820d0ae108560d182149827170c6038074982321e4435883512da201a607c0790b99303608b807297ab003459247698ed2068c13a827d053a2f52605c4d30db130261df89f88e8310dc04c8740980f146c0eb856c980b120c0b68488980709dc13a803103521efa0b6c16d17651da6005876906ca09f2600cadf06820e8c2414bff860221225fec30110852fee25088c8943b18642bc8a1c8b3b16742cb859511111676445859d11252fe60e9857097ef15b42b8838b0b9912c60b787be88eb11d42584bf5894e018a5f9c86b07ba21e25c5c843171621225f8c2970cfd2fbe42d888f0a7e22725f6c2130c6d2fae14c867e97d315dc3844be78f9621225f2c16f02d601cc12180a697c7003439d800b16492f8603e8314932b05ac03983fb0909073e10981cf13292a561fd8a948e871d0c4504bdf9082165c4224bdd908e228c00d883297b72124452801b10691d0e2bb889a800300043a14ab5845a2ad25ecc43d06bb10d436c87bf01be0d7401a4bd793f2120a5eac0a101c52f4e005801697a30fec5e7cb250e352f36421857510892f2e1fc83fb00ed2f2609f87c6978f2f1c305860710852f1e425860f11312ece04d8bb2978b1ecc424860f112d2f0e1fc83fb00e92f0642d8543111d2efe2bc8888977b0c34187800c975718045d54bbb8f26182c424475d84261d725d5cbab11492ee656e88a4976f0c4c188800c976b21242bc8842976704f408e4953845a254a0a1c5771141031e08081030286031a5d8c86707ba21d25d7c3f308652eb641e83dd10752eae2ff8607112d2ea644a857911412e9e32585068f4f1e9c452475b854a1d6a5d2c88b0696215a300c5ff0c0222625d1c5170bdd2196432857510cd2bf657e887497431e8c24e4b9f91361604450452d8a5a165c2ca86150df12e76390869d0e052e6e03183870ad52e660b7816905912d061fc8b408e230034388451187420e8c2884b9787da1ebc4fc8488972b273c20183df10dd1fae0c987ea8dbb0f5c36e4b938b7618fa221c1e7088629d2557c443155e02fc20b83a3097e0014133c19504cd2abe05f8aae821b04240864b9186b614c25c7c31309c618fa5c6c16d047e0b244ef81ed03bd2e2e2bb8844804b16e401248df887e237a5c4c3110626003a5c3c1a304f52e161aa88b8826f138409b4a03947a21aa3cdc5c514051d360d3835b120a270445c85310bd21e6c4a5874c9707035413d4b818b6214aa541ca8310e92c2e1af803492970384585479b8f3609f44a58b0b166e2dec018479b86261e6a5bfc36114160c1c18484ac96c72d745b14b7d8b0222925bdc35f0a652de606f8b3695b72b6c44f4b6589ea18725b1c173078a084c388c00b001e1c425aec3c502e6084c0064b538b7e16f43df4b518b6616d43df4b4d846e0a5c5154b47968e1c225a1c35f06c2002c01a4b3d835a145c00685c514a105160a281808e57003c005800d0e5508a60e081bf03de08a259cc237052e1eea59bc5170a2a00c2382c705018a065e02e8196962f15e442a4b158aee215a589c52b035e11921dac3b506c52c3e22a89cd082d256e4ad8968961b06bc1888274961717142e387be93b316bc11185d88b430f744ec459f8b42167a583ca190c72) (ReplayFast.packedGroup 6 0x281e622803103f923163ee811918ba311403947dd80f201ec59c4381823201e411f83090ef60b2458c8c5d058a03545fa8c5f187a01cc1c08189140e01bc02f82fa88eb193c23a47678ece1e943ee88c4996700d4018843a995f066c46d4c0b81b20a8460588b4984f0c546134c958446068c0e04c8b8a72223a644cc8b058d2b0e1228ac2900315e4400481791fa108c4b545418a82222c40b855910a51f3e24587cf09091eee11f83070f7531fe1838309172d2eb60f9819a8b9b076c3a885030ada2eb41c582130b9931f606c868c948307cc5204c0b884609e25fdc031006609e254ec44f07e62a7406c803b09ca2c8c21b48b1916218625e1c38b179612225d9cc630e75286e1b287bf1435077e58c81de975b08fc13a4b8789da0c3c31d49cb847e272a5acc73b061e2e1a567cacf048e046c5ac4b878232311403c84ed17662ce61c68c5a959f170c0ec8bfb0a320e342b949df8c9a11d2484c24713be2c643be80a68ef708fc13b877b04f91e2e31485910f6d05de28c81768ef30a845654381871a076c0394327864e208c07c84d516ae210442487cb0702168629c88388703194c22e83d70bfa007c1b3432787020c9c2d08b57111d168607c84d909aa14742c0857911161de4444432787022d5c07c84d509b20c9c43c872b150615e432985a110e51e1e302860b11490c9e3c380f909aa13642618b710f1614d452f872f019e0a6c5cb87a3064e083c56788fc8f1703e426b8bb88f0f2d5c07c84d909aa30545018a330ef3194c2d0c5af18fa1de21c0c82901f2135c41b882709b21354558882d09860e045ab8834870316044188c7f0d1e1cbc41280cf18a50c9e59c823704ee2aec6548bc30f1508be14e8b8681e703cc26b84c3045e218c438884119762242117c0f309ae135426c84c3121220f45d6899f109620ec2338b5703ee1f143a7878d10921e1c60588390696314c2d08aa30db6033c117823112561cbc02a862d14720c1433088b30d92000c1c083269817212434787ca92132d5c07984d709aa1364261822d08ce2424605887b10f2182c34182cd14be1cbc35486790802094a605c3dd045a302c30286810e021a5c3968c53183632243478cb915b91a3e32983d70d1d322652f885c98fb088c2eb4909845a1f343ab886d10d60b3430586830602297c1cc872d0d66242260ac00b001e3052636c00b001e00343834a6794ce1b4260ac00d0e41302e43c8cbb11492f8e3268a648c7b191c53240f38c7a129407c884710ee21a41ee888d01e6226c4b288a30dda165c39685869497117c1eb8a4a92d3322431d463d81f222842c080f9108e1814434887707ba08b437f871d12d20e6409486790e5e223444d86050f5a1f943b785790b1a225432e863d1146161c52f85a5099a2a8c459463d8b56192c644863c93cf18244f3490b8c9e242a5c6c17317192abe1518aae8b2717442c9436b8ca20dac25d861c956f16ec32486370a26138431c81730eba10aa1d6c609075928762ff8ab691c7021c47147b38f662872551c34f15450d761f5835c97b30fac5ec4b97801e2f8a5c6c079171910462088b96932b05cc4ca4aaf87d62aba5fdc5c31929164e28f8592977710f460549538c0a254a3adc23b0eb5270e28b89c291bf0fac46f4443883e110a3b2c1af0ec92d8e2558c7c8f0f189c5dd46358c6a2d8a216c42d0f0d151e0428087064903e607c864f0a8d2bc6225843518da10ca2a3caf101f115062a085470a7e206a2a0c8570a82203a5b8c65312e12b562308b3a9153118456447c386022b5236ecc15030a15c207cc6dd01f2111c44788f90a6903e636e888f01f214d629a889c81f3223c3e1865308ba17f407c88a88f8714e442d46dd8f86111c36e8bfb137e1f0e36e857f16e21b743e14ad585a208b456a4b7188ba1b745b88bfb8c9232bc2fd4b718dba17f44ce829f19651b7632985f516e20a7c22e871281f3194c1eb86dd0a0e03e41bc837706522fea454c65307ae143c2838147030201ec45485de9213078c48482b2995f0a6c14f8cae95ab0a0c0578ad503c932ee1ee8cb994be04f6376872c818b026c09e80c4996f113c0ae4ca78c9e329a126c21f049932d631b85c1192d32ce2c088451762206c418860514d132be6578cb18b022f6a657cc25113d303e44e85971149167603d8c0e8b2716742c98898995b0fb42508453082532ae0068bd29953306439c426583de07c41324ca788ba26723bcc99d0536329423083fb07f208743bc81830065329614d8797046e30d42f78a250a323062548ca9110ed2ebe1778bae8c7f0c4431f4ca385221fca650c4a512c9327e1df85c8993b01ec03c85c882ff05fc2844c978c76084c64b4c9b8ada07b417c4c698c320b443e54bd5801e002c5ea4bb3861e3174039439f873e122a5a7c60518d1240e4818b4f02d62eca644c3130622318c169460f8c1e3222583c23f06162c1c4fd4c99908220f441c8bad1235325e189873a992b1edc03a4c9387da12145d9841a958314641c68ac086730fe419c4a6f823601da376c60b14dd12be36a84af0c39127e142882c85af182c18082cd045a0b5a028c0510dda127a648c1db031d323e28d818e94eb116453a4c8d848a0b1a645c20b0589322611686fe990f1b3c48f4c85890a300455c8b4e9473181c51c4c83859a0a1418e4c81907a))) (q (ReplayFast.packedGroup 6 0xc364a1811907da1284241864b082a0f541e8839107120c342dc44158c96250c2508ba70a1a115409d40f587da055c26b84a11286120c08c823f11a60c2c1df8c090dc609d43b4827d055603d422a841489cf0c2c31d41b18cda06c427384a11726144c1f688bb090a05ac410466d87da06c425084d7128622ec5a08b9302d60d8c211866c8363135c0d883ed0942203c2418adf120618ec473c64b174123962a4889c918b2e84407c645134506c626b81b08fcf08942ec41b18362234c185823f0b8a319450d47dd8a9e15444074755834a14c238cc5b111cd1c1e1208ba282af19240ab4615903e21243aa88348b9b0a043f844eb87da13ac2e0838b149e122c28c8a6e84d3116c15385fa82af173439e8269170e0c2c0ab8a1a84d30fb42e6873d0c2a268c134863b02ae13b45cb42698e7a0c4c38386370b8217dc005826918720502383c31309d61cec005800f176e2c9230ac5cd09ae0ea22e6c61518c61732382cc37108118561f684a1195a135c5eb45cd93462e8229fc4eb134d13fe2df8944895b069c14f86ef14550f3641c88450ab220321cfc7050e710e062df85728067007c019830f165500ce00f803b0066191c6268c630b6212b2193c30d152506c618689248067007c01d8ab70c92135c59589a708ea0c345de873b001e0e0200fc03b036200cc28a85170a26007c08c8173057d007e01d839f006614540d884d309aa0f3400f832706c616d423ec1af0a610e7e0d884d5007600cc2f585cd0236002c644803b0066144c5d0864f094a1b544788a94803f00ec0d8803309f211dc26a85130a2e14542f5845d0bea17ec327839f0a4200d4256811b152a3224546839106f2007c529439f86ee0dc401782f715290afe03c8073048e077a101c8e5001907562ff8a010c5100ce0d8803b03aa081c01988e515660032019c03b0362075410389df140e1ca401985a9151624745cd81130406185438c4203904213fc2564033807606c40ea8b8d040e20841018033001613d429f4203840e003c2da820318fd081e1e083c50a51075623a839f036200ec15f85ed08fa081c0ea807902e60b2462281890b9614aa0eac00d03aa208416442bf80760afc103461582e205cc48441df83be0b22103c03b073e06c426c85691042081c5d084ff8b7e07642b9853f071a00d2103c4d918aa002c0194203840e080c29544f989f213fc2fa44f584120834295447789ea27721cfc1b10076311c47f81ad179506c601d8477036211d428985170a2a17a43ee839f0c2906c601d84770a2606c223bc03b08ee1c1c3eec6530b6627c2383c03b08ee1c1c0d8475386c21f9a383c5bd149d11de01d87070ca611dc3a9801511ca003408c87cf07e617d422e836313811d4e01d8a0711fd11de32985a9151624744cd847707e617d422e83628e0f06c401d8753147e2314383475388ea1d4c1fc8bd08ea700ec23a87dd0ea6016c00547538e3216fc5cb47198ea61c623eec7dd189601ca1cfc11b073e2d12529c05f14a515961df83bb13850e7e1cf8564940f0fe41fd8032904315a421188e90a551d6610985ca8c2b1d6430a4033806600d4297477b801e0034659475190ba154c41047078f6e16fc00645cd8a2e145459845698a5e1b8c2944479877e0eec29440f98a560f0c297403b8076135c07c830b16550f3607987bf0ad1062e3298ad481e70a7c3dd403b81e6134c07c818b09a60fcc3f3890f0072122c329844700762a74591813b07a2143a0c5c0f309a603e423a8ba107e6281a079c5f1031603ca108caa1100d062e108845d11f2062c10882fb88ba25520d8c4751741062e0c5821106120c1c0d882fb172e13545d08309060e2e5c11f8177140e0e2c2f483fb187d0e060058b468363084422e8aa703160c1c18483ab0542193c5cb84d51742281c2f485cd1795062e108818b03620bec5d0807900fa08fc0ec81770592046c3838ac300e90bee22e864f094a188417686d507a629e20d8c23f07560a843278277157603445e781771741062e22e8aa7047e1d4423a8381172e13541e68c5d01c61dec13e8113027606c40c582fb0a12063423c88fe8ea31174553823f07560a843278275036206343a88ba0935f0f34284438189b20e0242ac45d154d14fe12389ae842317c410880f2864f135426c8ac6842314fc193865310aa0834109821118d931fe32985d690ab2154193865318fe13e42fa4c7f864e194c2ea4c6d847e0eac13e8c5f84a20b2242ac53f064e01e4329823f07560c1c62e80e304fa080c2eb453f8a7e215426a84d913d214ec28e4855864e288c29f8c3d0ca60e0456383d10baa16b42bc8854987b216c601c553103d2b1e4f4855318d9272e32983aa80e317fc03846f9844e07a40f882c28a7f0c9c257c65314c911de5fa8c5e864f17c423b80f381e60c9a23bc6f909aa12bc23b84a517ea08fc63f8b18895f14fc2578ba08ad308fc14f89cb084609da29fc23f0df213540bb847518fe14fc23f851b0ad112be32784af0c4114fe37c84d909aa08fc47f8ac702ee11f429f499b97ea266a59ccbf917e91be623a8ba1047e11d40bb8a070bd20fec37c8c7f071630fa37cc3fb179e17a437c8c44940f08fc0bb8ac3179e046c62e848b071631fa383c5ed180607f415082508df3120461f415582aa0c7a29fca07147e1c1c00b853f0df1) (q (ReplayFast.packedGroup 6 0x8c52281fd1335008e2528627062a0034007800b006a0d9402c851d0b2e015c261802280ff0034005800f0032188438589210c4e1efc1b285910b96161c02b862b0dd2130c304823f0dce09f4252802393de188a00cc6210e162484007800d0016008c00c85910d21008e18089e08033194400786210e2e19ac38589210a5a0b4c00c851d00461c241b58ab1050a01fc3eb860916ea18b439584c30ef617a4466407f8ca2129431285d7059601fa348c00f001a002c2c389e0803318843858921001a003c005803506ca006438485310b22282202bc6270f7e0d9460d80570c5d188629689f105a514b63df8a3b12ea1bd438886210c9e1cec006800b001e1a4400b87bf06ca27a400d821f05021ba42ff823f04fa14b417e862b14fe2d52310ca130e561bd4388800d0016003c34880170f7e0d944ba89e9140e14b415087030c42161c374823f04fa0bf45ba862b0dce17fc23a871a8c430a0400b821f0e5e1cc4369866b14fa1ba411f827d05fa2d5418e871b05961884485848d123e1c824bac6f5053e281a37aca130e56003c006800b011a19243eb86f508a6118439087031486002414180f50e360034007800b0e42284c4ba872a94871efc51dc81715611bd6324800f001a002c51d80070de928ee509872b011a1f5c1f0800d0016003c3df8365143623f43748ab10c2229a2518c1c3098a2a0233ec3e10c12131433e4a13888e003c005800d0d220f945e746918d222546329897a8d230034007800b0e421a44503829f006a00bc56388f588ba2c6a348c7bf06ca23f455888f50e060a0c007800d001602343238b0700121f5c3748691059a1c6c4a88a670e5523d615088f5140f003c006800b17f608fc6134a01896a105a4fbc4b50c4527c62f9828f050a050a466c8cd0ad5278651186e8931f11144c749df896628ea4eec43102e215a24b5c23713422de425649698b0222124abc36700f60edc283850f028e06024a2c3c306ed10464438abf08222d8a195c14d0a320e8c1958c5700c50f8e49583e2926b114c57f4909929a15aa268c4d10db5235650287be873f25ac0c180998e7202641cf477d953602343be839110bd22ee442857910fd1df61c88a308ec3137c2238434881b10342078be48e872c643be82c48e33181c304887e8da311041f58ae911dd160e2c188d48cdb193c1d540c781b2031a2f0c1a7120915de32789b48a8b0cfc20e453f8a2612b20bcc31d063e08640bc44ed910a135e2c0888087230f7c1ee886e82a3064c0cf81be823b12e400240f585060b7424886d0811b023426b86490c6e03d401d853f0b8e1c6455b8b57165613b464b85e11175023604684d7023a1d14046811d0722135c39e84ed0c6e16ac0a8442b8ec2175a1c8c08d023a32842c084d719690476046864b023a229c03e84d707210476325808d09ae04744534151801e32aa0a1c7bf06ca19b208ecb93062210aa046c4d7011a04740a189691135050e0468143112904960a881251555047604688950c9619143a1408d928a023449a861318c62e82046c9451212135c08e83f3148602343bd411d928a242408e84ed0e11047649a861312ae2f144a280f51212135c2bb84ed133e305400783650f7e0034395851d023a17b413c827f138e08b455882970a8a27a22bbc909126a251426b863b0c6e16c42bb88ba92af251426b84e68e13003c005800d0e11251649a861311cd24d648489351942255c2768bb31289255e26b853f192e18da4a2c89d0a7a223a49ac6450c9612720a1cca10285242626b8909062218ea492cbed1485171e2e386369213191447344ed89da284a1c8ca4d085505061978362823b002c3e78141001604741c849038d2e1092046c3f302de05ac0b0808c8ef7002c3bd48f195f217ca215cb930b76144c189842a8bc3003c2f048c586262e240058bfa917b145c39c48bb86262edc5c48bd282af08dc06a815690a700b40158b6f0f3106c642981b11135214e2a685491039203e3b4889b0f37153c42b47698a92152c42c466d956224d44f445e1801600345f445c18a2613fa2dcc5370a9e214a2a1c1bd06df0dbc2ec438394ee2042115c22b04f903d607a838309ae192c4ab4325842e0c92286c0ef0f7113ae1e785d48953067c13e449f8be614dc24f4415834e1e6a1ecc16b02c305842454389853a00f464a438389ae03d44a184510706026c57f4383918a135c40783ed094222ec5a08383172e01cc1f68ac511890e0e03c8c12861b00f41b341b18aa2206a0b0c3bb065e1f3a08ec05f070a01cc08e41178a9220c207ac4d701ea045c2d58af4822f0fb407a84a109ae2d044a181b1022e01cc3cb84d707da03d425088bb09060e1c1ec8943036205842848455168232120d8c4d707da12840d8830d01e906c607a84a107da22ec5678bd503610c365a08c01192506c626b80f509522b3c18681b116b10c362e0838b11da13aa0d8c4ab1179055e14c827681eb135c0d883ed0942120c01c8bbb09ae203c0ab80f5112a22842bb889b0c9625a207ac3ed09ae1284241880f036203d4186864b082a0f444fc89030c750c365e08383061a2c521c1c8890a7a224a186cbc10a86178207ac1b109ae0c3407a823907da1284241838305ca234c4f08c9e8707135c07a8c671286094411c811302320fb4250848300c60e0c469830b13ed) (ReplayFast.packedGroup 6 0x17260f781988b8f11d4273c45d11f111d65ab8ba086172d5c5b88ba085e7069c298425d86be1e0a063c14903e6097417940a1814202345d58475178d02861d980c707ee1904050842d06162a4c123430b87660c2c063442d8c76269c2e3830f861e00221fbc7ab085a225a050c0c707660534320823f0616139c31c83c5193a17244fd820d0caa0b2417680a1023d031e38c88990c1a221a038c071117217b415080c718fa010a063c44f07d60fdc15080c68b9b1bec217c0af14d5050e0a1847283fb185444e40718b9a18d445c81ad03fa0fac1f985e911f601644e0852b085e16445148b7f05fa2f6c3a88a2d15c60b7403846358bda17a425645cd87d60f6c4df86530c9e17342f1cc8b10b517363ed8a33042202bc16e82830e6d10e621c85cd0fe510e6141828d101507f645c81fd0c92111c26e8637176e0f0c38784388a8713bc46b45018eea30c2216c60d110907f61fb83f50a0213c4277842d03f91406324863a852722e41498a5889c7068448241418a26082c55e8141070112e6116868088df1a143f8446d976e231221fc4610bc510464d1803a804b23840128b2900ad0fa6406822d10150f9e180883e876b20342a98838814f029c0394025804a091c5b940db8c7205cc31b403181b600c21d9ca611086184443f414d8c9a187430f814d0bea12e403181f10a02177a11ec579103108ee11d823d00e5091e2708246872f005419a81dc848f138c00441df848e01ca0e5c3c102e2002207cc691034e249454c8975106e034413f829f01f209f406481cb0bd22cdc06f80db014221ec5a88531068a077c4258bc7045a1e9c0e3877d07c2221c208816109f6268a0efc1a7124a2a6407c827d0d2225d4068827f053e0a740e58b3701b62d4429880df0142145c0ef8b19044624fc0cc854283972a6413e80c9114614bc29583450c5e03840b4817110f6275c1ed83e10765071e481868081f3249454c897501a20a7c45188370d22069c17e83b50a5e14ac07c88210b22282c31a816b10962f1c11682cd15ee1f9c21f8981068a22643f687b50eee1a9435882b30562072c0e381c9072e0ece0b08886872f0fa41f3846d08de0ecc1cb810c887f08b421f47e7845a0f6c21fc6ff0d4a26021dac925153225d4068827f106e1a440d385e90a2e237450283b5004318bc004822300410ed644c8be5061205ac0b980a910961f3c11682cd110e093c352860f07c20f7c43d886d087e22da068c1a714562c0c0b786ef16a22cdc28b853101be03444cd83b500821f9c0cc81be9337069c2988a050012088c1b78c9492eb1a441b587a6924b069c28a852f06aa237642e88dd0d222f8c3d348dd8a9e228a321c29d170516be00a85170c8516b62d685af001101c6038849109ad23362f4856d077e15c2460c5bd14a1031611c88c10a2617bc1f588b90e76031416048c184720a6c12f8261011e0b1c06283eb194922e61fb83f500e51f5e16e8b4a8f7f0c1c5ad479b80f62f823bdc64f14c91dc645c8b028ed3215c2c0885a817302e4039474596822d14039473b83b63232395c64b11b91c861aa833b06e10f1e1e388a08e3714541af843309b61c4621b89dd08651c260b185088e07030425b8416840f081c2b446f58bda1dc22e5cb0b0a661b9c21143fb8a5603e42e543f987f60fe403946e98a922202373c173141d054e2ca889a80eb0f840a9407380e601d203bc7690f3501d603b807500110e6e2d485d907362792370c49112811ade1ea85d48d23069c2eb462f8b6a16cc00446218eda10ea2edc4c51109175e2898b048a3b22840ea88a289fb153440f40f781ee01021e8c54910cd0d9614c88b4866302fc22a8a0085a72dd448381c282a713140a98b7484af0a5c63d84bf136108061888313082a00220a1c6c30e39047631482010c5903ee00484e10e8901fe14f881880b3111c1f240578626002201ac735102900be2b7856d0bb60cdc1e8838e804f18bc31686090b2e220200cc23905d2295c51740178c860cc4297400f89ba2492004c52d05a600242a889e8801b114458d400b8c8a259408e861e8013005c38881b30a5a0b4c007800d0016006439d89f102861c344cb828500122cba00cc019002e25943884019801e00340058019096a1c8200cc0170e220034007800b011a1f5c00c84910e3612344b24019802e1c4404687d707be14b416980190366003c006800b005e1efc50d86e902860a1400482cd0d3a24ec2f9870301521c5c14e866b153e03ea00cc0170e2202343eb852d05a6003c006800b004e1cec4f8870d12b200643908491143631da00cc0170e22006439587bf1291009e00b8711143614b417e80170e2206cc16987bf001e00341b2800b0dd209ec0a1827d053a00241668026803306cc0a180170e220034007800b0032286c3744019802e1c44007800d0016002429682d300321c6c17e87bf06ca0b3413d827d053a009e12b8b9c8033005c388808d0fae0f840d9852d05a6003c006800b0c0627c4386814300121c0200bc00f001a002c3df83650032003c006800b004e1adc370852d05a6188433280170e76008c0d9814280470a140f240178f7e003c00683650016005c00cc2fd060223043744017801a002c0078019002e18843858921006a1efc1b2807f09fa1c2402c851d0b2e015c31585870986182437486e7047e))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c3e9829f175209fc12181a71352145c28a80310be609f4386830915ee2ed2010c1a7140a008212ec1a7140a090c5158b0302de00243178205192a0dbc3aa42078c5e097406f40d7887e10da069c43f086e10cc06b80d3040d10fe2f488ad117105a62bc858d0ecd014e26680528027004c5d0843f103e0a3c1408ba902d220d221fc23d00260a3c1408ba90fa62e840b4c653087d004e009823d051a2002009c81f051a201a008c01302d20042009cc2102d2004a2c4c43d06c210ca2abc6ef04e9112622488aa895b1324182862c839f073c5f384ad0a03193c3a444ef92d61932256c839039e152c42243b5895a08ec4548241046e010415441cf91f211840a68849076a20ec0e787f516e2111c411883d123e1b5c3568684876b0ed423ac29f12f10ed6406854d08ea29cc1da44758ca621121e6c29b046e06b41e6442f846e1c1c2f7851500e50f3613a88fd075305bc07141cf839e20ec22988f907510ade3cb80728477090c29f41cf856e0bec0e782b716e212341e68929054a272423084fb0c9e010442487eb092220fc23a83f90a262d0411d85ee879b0adc5b883cc862f101c18b80ec87532114246858116da212215bc1cf056e0ea441e844700b20fd40388849092220fc26989930ea6073c06f80e10a2e06b4101852b16a62e2a1d4c42f08c20adc18c83a91092193c2fb829f07690ea63fa882305060f743a787c50f1a124424c883f011a212c1d4872303ca163450e89870d9e25b2217c2b710720f944248491093220fc046884b11520f9442483dd10460c643a787c50f1a1fd414185f50ca60ea4422872303ca19cc2c48a1c856f073c22e83e51092124441f808d10960adc41e849910460c643a787c50f1a22a43fa82830e92194c42283a90e461cbc0f28589143a132c4c243a990461aa434242b786b60ada1a4c0bb0bdd03ee07d85c8839f073c22988f90f96212448581cf869200ec0e78841107e20ec2d087f507be11741d4814d0ca621244ce8491186610bc41143a988ba1fd43e58849154e193c65384391046187c05782cb0c3a0954246892e8693210429c87791071073e0e783a908ba0d221d4c3a90536212401d883f107612442ab85008753170c38d41cf839e21143e588490aea170c42141cf807620fc41d814d109212443eb864707be100c2bc86cf1086012c36183a90b56130c31c847119320dec0e784ee8e372f34012c64500490c663eb831907671c6c1d947d79092115c046877486330c642e1884a863329742528b6d108e152429b854f108a210441c865106311efe2a788388f57182c3c3c54910891dfe0d3824304f90ec61d881fb0cf51db645c82890df6068c3b64557907613c624883df0aad13be27784f1133d1dde26f80d7131d1d0624d80ad12751cf624c82a08e6f0c14513471b811a2f1a2e1c64501f6170a38cc2470c751c3e28a851718311bee2248a868d63190431c469b823e17ba0bcc28d02f1157e303855e8c4322e431040778be201da34cc23b19511a1614187d68d03090463e42bf822a0afa334c8b90e810fd61fa871a8ccf22e457843f1847e1efa1b2c23706c90fbe2dd89e484872e1405d411f87de090a05dc241023d01ce05d8072822b045403940df81be01ca05bc0b700e502d605a80728237046c039409d813a01ca04fc09f00e5090e1f880728137026c039411f848601ca051c0a300e5024604880728027004c08f40118022047a071c01101c519563fc87fd16c2201a321c8150922204230ac62914be2f7a2e5c8a9100503ee39e831301f5172632485c38c7618e42e182468b8f1dfc3c7807289ff13fc0f5445b8d32022c03944578f0e1e4c42443e387ba232c2f942d7988a2d7447642a787ba261a150c3dd13c5077e12281de83d700242de8464829711143344019829612fc25580bb03d600620c6c5eb04f20634512426989220f8a0bdc0bf17d5057e22d8ac882bb0bf44908026803f057436986cf12420eac22b889f086221d428f80e50fc21ea4230864f113a26e40af88671762261c1348929103605ec00f88810af213142488b75060a0eb20bdc6d30e46163409486d70cd61b3c49087e10f521dac4228c6906020b4452f8499099a19c432e867b0d3608640bd832084d3219c3918457113e20c416e8b611102007c42287a30a260b5a0afc3ab0c9e2274134815f106105760ae8831054e11842fd415d8756057443385c702bf057c22b889f04923094150823f0f46144c3c788ff07e201cc0d681db04ea233451f415d886221d41ee83ab080605742e3c64f113905761ff824908ae227c248888108c2007c0ae8c2488af115c336889c88af184c55b8ba081a7034c59b444f83ca0b7452444318542036421885ed0cce22e2218c2a1089e2a1c4558361086205cc22b85eb181510c634c843088af113c4558361150e05cc60588e90482090c2e54431961610c451443d982e62082185c15f154e115c02084410c290aa614f85c8833307040df85af044a06620d2c30b05522b2c18582a90076023400f85c7034a0f644d483150bd628aa0d2c07d034a14ac2988515196e0d8a2e3c30b0076023400f84750b6a18bc1ecc2a9011a069c31a80d50c861dc451083d8861700ec18585c707e6193614f89ab0e0e01042e4cb090b9223ca2e3c30b0076171c0208615853e069c58488f30b5e) (q (ReplayFast.packedGroup 6 0x111c21b808100be2a3c0f485fa810302040618668843b073c10e8bb885ef111c4aa421d80361f6a0cbc213096101f603e894e81f718dc593824681b704dc06d8b270011027e2f787390dea027c0cb8a1e80fb03ec03e8649041b0c441898247134e00220b1c933097103ee3248a6501f6053422e854081f701f418883130012091c32480fb08ba058c46b854082c718f45d0407d888e118432485c900fa0bdc31c83690c76327412384e1041a08fc62f89fa80fb1724050807d0ba211740b18bef0c920c9a0b1c649061d01f6324807d02c60c3c445416388ba14e442b40f592e620c203ec5c9029a01f4050889680fb01f407a814d111e17240b140f58c92258203ec51f08ba172403e81b3029a028461e407d829a073c03e84610c4e111c229877d011a03d431e814d103e20443f88643043a183c643421d901608740378237073d03d614d829f1016207c1f48815102203d43f8407d8b92111c22e884f00fa0cb21b4c649189a1c62196c4470c9221e4193cb650c750c3e549871885ef19242168327048d0b8e612862719610afe289823f11fe016c08f850303b6159451f8009173228a2150c51501bd06665b8829f034e06620dbc30f0c7502ae32983b88143184c0558b1704ca2ea40508779100102863d1861304ca2ea40508a3d0ca6184c1328ba9015629cc58b40a181ca02ac58b87a30c2609945d4800d01420a84225865307ae1a3c2fe85df0baa06dc4a285ce8543184c1328ba90f46194c30982651752003407280ab162e1e8c1eb845d0bbe17f4135c1b712ad02863098265175200341ff803b1176124405085cd0c2609945d487a30c8e25c43e942658a6e058a0a8c03d02a20f5c22f8a4b06f20ca405a8bf7020108f626d88de8433137c36f400f8c9627f4007854300ad055618281548157184c03e80aa842f0a6459041e984d617ba0e5c05f07aa0e8c53c41af8ca6267203ec07d095e1e8a0b4c0b70201059e24b82e282c700345df41618c96286412386368197136c26f8008801b1e8c065800d0ca6299403e40cb8c260034055c54f175101f62a9823c8043184c3d18653175217ac28b85150042176431785210a4600c413c827d04fe245410b40218a2a184c3d18653175200341b485d300420d8c29881a70ab608f2010c5150a2e17ac2f487a30c26037c010852504f209f413f81cb09be05ac5f2843502c202a421e88bb147a0f7c248893a804314c40d78620801b1e8c3098b170042004c0558a47001a01f42d984eb0d9a0d641e789c30f0617640658ba90c96245430086130f4e17ac009823d0e6e058c0b485f282c7089c0f881e90df20b1c17e811b16ea22ea065c7a3001a2c5c1ac802102c5003658b80210f4600341aa80cb02c723d40b1803e8197184c3d183550a2a15a40558a470042004c5d480cb10020f5c22f816706e21c844fc8a3d054212342488c411175059e3098021002608642f940cb8c261e8c1aa87830b621e9c5d480ab148e18042da85910a2a15a4010801301ca09942f9803f11761c2c490862909862cb44fc8c5b043100363d18b1701960034317847d001100360108167007e2004309800d0fa60afc17b8ba90432196217bc8f50f450afe4e08309057d09962f98923057900363d189c10c2600840098b71175200342f9870b1242085c15f8219829e02ac52386130042004c11e87a302d21e9c2d88b8e82d31c344ac87b30732185c1d987170cd61c2c4908613176a297c18084cb014a0c7410c8168842f0bf4184831304da0ecc3d3892d0a61003630987a316e22ea44e080bb001a02ac5238021002609dc17e8173062605ac3d389f511760fe43e742078c5e108c29840cb962e059c06541cb8c5e244400441678c261e8c0b18ba90042154411e41638ca629c2065cb17004200fc05d87a30c260f5c065816317521a3c22e865312a200241bc81670a220d0a0b1c4c30f460f5c1a2800d0156291c30980210026072c2ea864b0be61e9c300870b1242012c316842105fa0f8413e88bb035e136400440cb8f460f5c010803f10020d1405d800d0156291c309801302c62ea40e585d50bb2192c10b85f30f4e1c5c33580cb147a114410382fd145209dc13e82ab035e01cc1328226840f27d419188bb02ea128428440cb8be61c5c33583dd13ae0f8c3a080cb09961cf40b4830306460c7407386171275072e00686130042004c3d185910b62149c3d3860104fa0bf448b416387ae1174329895105ed00360558a470c26008400987a3001a0d141ac8355040e00fc0b18ba90d1e11741eb865312a2072c17bc3791192141a0b1c0c90be6275c385804b084e130c0b1420781aa080c5fb41638f460f5c30983dd07c228f445d8451094214240b1820318322bfa006c0ab0c26008400987a31382081c06a8031007e1e0c2c885b10c02184c3d380c9148e1e8c47a800d165a2ea451e82f7054228c42468c1d1175081e3d189c1004218bc29485310f0606bc5fb8009007e0f3c1b985d9044e0184006832c81571e8c1ad89c10156038410340ab86b6270445c8445086d00863d181a7048600840558a4701c217841ad827d0bd21b9a055c7a306de16c430086130f4e1644010814f04ba0a7c5d482970fa60a74400827f0be625043858715073224844c8862b0c520bf418184cb0efe05a406480aa86df184c3d1802104ba) (ReplayFast.packedGroup 6 0x2643d0828f050a1e143c4826b046e2d343c88b0d082a11b2135c1610a9e1eb20b0c1610f22139c280826a82c30c5c0b08453154e15643c2431782c225443d4416182c21e042a9854b0f0a062c3d4416182c20c9c141878882c305843cc879507ba00a40158317015e1e24193cb710a961ea20b0c327142a1e440b082938aa61e120b0c16101321e84193829309dd058604c84310f4102660b0839b01321e6429c8a150f2110a626d86fa88230a74340439b82c20c9e32987a90b02193c3d8426b95a21ec20a0c56d03b6326a04cc1610132058401681410f3a0f8401584c50852033c397841f064e107c28f85910b2e1ea432985390a761e443c2845d07ae062c2fe826b0bb905060a081618a6e1eb20a0c51f02c21ea40a0819d8c9e10420b0c951007505062c087b0813301f404a4087846e11aa042c0991449020e3cd831504260502040c237034e2d3414b89a10dde1c3c13040698eea184444240679102053444140658bb621e2024c56b07362532022c0490fd213dc02287e5033a12bc3de4049808a1f940ce877b0f79005e2f48016808f192c0b08a190b6e0202022c4f5010e021427087c10be61c5438b89910cd6151c19182cd05fa1f1411f8045033a1ef4041808504ea09f414e842e808b011c02287e0808f13843e084f50be61c5c3358547059a1f142168a230fd101160328067008e01a40228049033a1ef40d3853d0cdd13860ce87bd052e1384275450d86ae2cd42198193117113ae3dc84f50106021427580c9133203ba275c19d0f7a01a403380650092011402389a109d511ae0fc846a8403069c5a689a104020a245c085af0a2a2fda27ac4f505221ee227ac27f09c20a143e041f983f2064c08f44e189c206743de81510a921f82270c54f0f9111ae05f81f9032a2c3a17bc0bb06760bda217c0c90a1910b616e8546833b0194033804700d20114024819d0a7619ba0dac33b08250676216804700d20124033804500ca06743b381b50fd205342ba87e0836b067402380690092019c02280650af21d9a0cec42d085e06743f48b7109ed067621787e909ee1f0421787e90bae06740da82dd0d3e1afc1408546836b021c0418281036910be217854d0fc110be0a6842d8aa21f92200c1ed09750cb6289853316a609e2193c79d057a1e62190c65b10e90b56442865b10f1094e19381e38a92227a0b1c513134904d628c838d16722b02059c063139a263204ac42f085a0a7c216809516662df407c889e812b224429c885c803f02bc0b1401d932e08b416a825312b2181430c8135003a249c2708401012a007c14180b2803f256430282d50c320e6400f86890b1a19da0e2c0a101f7192c2d580fa806b01f401a40ab877a15ba01ac03515ba12bc21640358d662564302822d06022cfc5a78953038a02ac050803503c60c8401d846b10c10c864a880aa806b265c4ac82d5045a0ffc3788b61006a00ec0f1c513065900d64cb895905aa184c01a818b0ca902ae116899705aa02ac2c088670de2172a055c959167e0e64359830112a604ac11681e3003e0b544cb80ab003a19d4343809307fe02cc14188f68157093c14185810b95007e27a87e50156007c27b40ab80fa1fb200fc01f0f9a13d43f28087010a265c4ac82d5045a0c0459f8321091a1ae449085110152093c13f80aa8a2328443e88b75126a1f52235c46b0e0113d614284f489ef16043f044f5932e23da275c5370cdd007e4ac89db07fe265c24887d509d61f9401d84f5015e1ee44cb801f0e6a1ef200fc18b0b02007a27ac2d5045a094a1dac513076913ae24887d505aa08b434e87b909c20f745b387d089c308b4302870084c7065411b826309bf1e3c03944cd987630b413b44b98a6a223a258c4c509d911fe4e2803308ad11f61fc85ee886f0c2400441e983d215b21eac3d50f2506de5b081b716bd10b6217875087d323fc11f878f023e076c21688cd07d1027e14d8237079a027a217c7490ca6227c3278b7c885b15b42b883bf071d0fa652983e283ab124426281d487c70b0c18483d9860e00221eac03313890f061008b4c86e71344566407f8b220dcc03f8ba1118e1ac4320831102e617dc004826d078214c21e7c5eb0a2e145403988bc80ff01fc56d437380fe0f3c03e8372835717a445c85290a560d840d543cf80fe01f444f407f80fe1e8c44e897300fe1e8c44e864f0bee0a7c4da8c2487731cdc4838b4880ff165403f8581112d0e861a2865a80ff193c2ca85f7074206cc03f43a1853626d4611439f81be10da1b9c59311210dbe2178c3482ef08fc0bb836e86e3303c447436d86da10721b7c3ed11fe2b143a2811b07e212243d78009132a11fa0dbc0a9036d0da62898a36836f0b2c0db432d8b5215b2193ca5b0a6e1a444484313862632242428489077a0022189c11911b10bde2f68412858312b433d859f155907f655c874283d313d43f785d8836f08dc160409d927a0952040c247036d00861f588a9088e0bdc544802109ee12cc25b88ef15e626f4580841880430bdc544864f07d622a44dd8ae701020ca41a0805f018630643688761168600842e08ba0804326ec040832915ce22a417b834100be030c60c86d107d61d845a18a89013a0e8456f843911de0fac3b084db0c9e1d9413e82fd060e23a410583d903fa15bc010408191520bdc57389bb07d6))) (q (ReplayFast.packedGroup 6 0x39e09f886b10f201f4033872f0da603dc23f8bf3114a0194074889d0ee6039c2c28160838716441e4807e81cf04fc435887900fa019c39786d301ee11fc5f988a500ca03a407340f7891e273a074c72d0d961cbc3698493080a049c23940e790f201f403388a50e5e033c0e187310cd604fc5f9889d08fe21ac3b980e701ee201a073c6d30772086c1498303080e03a4073832281ef22740388463154e13f2079c4ad023a0a4a038c8a900e2216c02080f3187a03dc6454229833e113207bc53f04820aa2079c071046e178c5b8853f115d01c642d8c0300e2212411f829f01e6178c553863516062e8c07b82a881e701c442480f310b6322c14f8b71034e0abc020822880e3225c0388b7114d901c609f886b00e201f417a836f103e225c03383df106a183c3678c11055f1184553407186de207c42d8375106a01c411682af0862322a157c13f10d6201c27780af055d0dd61b7881f10b625ac645436f8aa6216a17ac85b027e300c0d2c03b076a0692157c07d027e11fc435803b00ce0f7c32f415f8716002209fc951027e1104553813f0972057c01f8021054b1c7c27c89ec827f11d425c815f06de01f445282e3057e1272008c13f002107be1f88008838317a420b4169807a0a74152806306ea0cec0df819f17ee05a20dfc1bf03de0702152c33f07960de20a0c51b0281062e03e8067854a073c04a818b102a17c43af82af00ce22141f382f5105608b414083ac85eb0abc5b88880855f0abc2c0891911090abe16582af054a02541f381cf031620542f880670cda087c3fe828d063a1af4354873512e620aa157c2a505ea22145b884d6854b0a942bb84ec854b062c40a855309ce21420ccc2870751062e2f8818b00ce0f9422e854b10a1062e44284d7054a21f40c58aa7088e11740208198854b22142c088810ca60a944378447000d0a96157886107ba0a9403e8095110a1604440818b0ffa194c4e4882b07aa12643af896d15461634369828306e50a961528861055f0abc2298006855f194c440864f12d10a9615287fd08c20abc3278b3a855f0a943fe818b09d90a96157882b054a102c599888488170abc41585811102194c4e442af815e102c36b86ad0506137444285771232073c16582ae89bb1b4c39184d7167e18f404a44cf8f2e137a0d7c453035d02661208098899b08e40ed869a89630fac56b447183262fc2236c237042d099e1518266889f01cc20b43cd8a26113a1b7c36f079a047a227c5bd0ae50c4605f82a308b200f453a89ff020107e62f681f8802f047c1f581ad002d015e18880568577116420e415380fe054a07ec16b027e0aec07e415382a62252226c1db191d10be1fc811b0911109e047856c85830a1c077404589622a0a014c029008a0b021d8c04500520ec21d6c0450052113a1d4c0450b05008e0228029004505e6014804502f10496014804502490e6e022858e843700a4022821a86ff00a402287c280a301140284373805201145bb436d808a00a426743598052011450e410d8052011408641e5808a00a40f24341805201142cf432d805201141d64159805201140ac43278052238a18bc0450dd5000e0148002854300a432b4293805201144594287808a00a433d426b80520114330406b8052011403541cb808a19da0b0c0450cb903be022867081db011401485ff15461314248862d1472047425686610d920dcc0228029098a12442ff834d0b160dfc238858d0d8a1c9450e40d3878a13ca04cc279075209d2043c41303960d02034c51309fd00b603487d68057220424888668053034c0b087ad005217b4015828f050a0a443c2878903f21e02015c0d3005205843d681e707b600b2014c0d302c21eb404c878100520a3c1428785010e1e22014c02b0f3200a43da808d0f3a0f840b0802d0f59026601487b5011a1e74015879907c205843d68291005b0a1c576402b80521ed404c87a101a613744a485891296038431f8008805305843d680290aa21e12014c1610f5a00a4193400d8d220032014c0990f42069c121826b05260d641aa80ef00521e0414e84cd17ee145c37740298f3205843d680d3005200ac01682910be6114438587150096264432d80ed0dee1e72077c26b0f3202643d0824302c21eb40698029005600b44d0877f16061e2417e827f053a1e0432c89f50e161c543ce845100962644250842701da03bc26180a902ea0db4284429381321e840d381610f5a14bc4e085310a2614542c887a50c0e0a4c4d0877f0ee21e2417e829d0c561e0439786650cb10a4e04c87a1006218bc2ba87a884d702643d081a701a624041ad82a11209034e0b087ad01321e843ca8293085e1e140698781052217cc38587150096264442983170f12069c14b823713422d34070826b0f220d6c2168b91065a136c31787588543270415040d3889a10bc3c2879501321e84385804b10a6034c1cd444d82c21eb422685490f5111360b087ad064e10bc3c281610f5a17cc04c87a102c21eb41428789034e26841c48a05185910be0b085510f5910563178b12862f00a4015846885270c5c3cc82930f2202643d084dd15ca263c4a388b901c22cf2149c415052510b61ad843f15c9034e1ad844d01a5105618b879901321e843a6839b82c21eb4193c54f0f210c5e20f879502c21eb442986970e2a17cc13f81610f5a) (q (ReplayFast.packedGroup 6 0x11d401940118066184c4a8803308a60fac10c88a900422bbc11e803f0a5a0a9418380450fb601bc40b8209002100ce0ce8065005601240198173104d00ce02481e1006606dc0e181a5031608fc14d808482e7006c0324049833a00cc0db818b0a2605cc2d4891d0fbe14a4113804883c30674032802b139628b20e1c19d00ca00ac22388f9146506de0ce81b5814201920d2c3fd1589062e0c5819d8c26001a0c5c4af02e701940158a2c82e3073c423415f812a228a0aec4bf010d056e2b8856d077e0f8a0a6c301064e0c6c349816103c20ad209fc5190ad5039e0e984ba8127062c441813f012500be01786fa8127024c440818b1106039c1324093910a024c4404087823e06d4043414385d20202074c3d70c961b1a041c11f036a020a008c23f07c60044164409381260dac415409381d2024c511883e827f17443744127842604460b983c50011041e2c5816081ef047c4b18082806b116401a40938316220c57c80f680b30b3411686bd0d761aa4359824f05622ad40ff815b0126049c02c41038e5e1aa44c040f783161a9c44140e983161ba444140e78316220c2a88537102a1a4443e40d38be61c2c2ff89870e7a0b02062c245192102e613986ee815715c42b6859d077e1b8a04dc1710e11021e08f8413082e0cfc05c80628107047c227407f846e233a038c44506b627041fa88b9073d011600d8006806b05a41c48008805f104445c402782be15ba00dc01b004e1604273888a804f006c3b180a100fa02540388453049201fc0c58027039e307c01a872d16ea21c4010865314ca17e4382827f0d520792013c071014201fc00d82490c26160444580270bd20fa2013c23f0f1e01fc32983ab08a623fc04384b3139a2a3c0e9841915720b24163830903e216b4017401b8036194c4bd80708037028403e80950106006c0e780710492184c01385e907da0fa2013c071014201f404a80830036073c11f878f0c260314541845304922b0c47f80450136130c05580e70ed201fc20b834b03161d0c17e8027120e196a04dc07d00e2114c04a80830036073c05080c5047e1e3c56188ff008a034c3894045812a184c541811b008a026a069c23f0492184c4a183f1008a039c20b80b701721d0c1848009030226ba055c8ff158608fc3c7807d012a114c12486130986026c1f880e7082e104c0bb80b90e860cfc18480630012034c0e980aa81cf12344e684a1167e2c640ae871c813717fc083811b0136062c0e083e1091a050c59f40c580fa025400d81cf08a6092401083eb047a2b0c11f82190cce002460583f1157211dc573408388ea01c203fc4a1195a24d41f68177180901c601588630c2628cc2738539109900ee28b8515016a22f2015c02b00fe03dc07380e90c260ffc03e80950076062c1ef81030db622bc4948447008a2a0c2108581174900ae07383ff0056020c0c580710075020e2788082813f0f7c24884028107124407380f7005622a430983ff00fa11fc5b080a118d20b2c39480c50eb622e2015c0f70dca03dc074861307fe01f423f809507ba1604454880310ae0ee4041818b00562e5426286cf0142274c2ae832c8107039c07483ff007600cc0d280a100860a6c03e8083013e118407a4083846e020c23e81ad00dd040e073892b12b206da07bcb7101cd03d60be80d50205039e07b80f503160f7c073865314ca22a407481110e461b4c354846f0aa61a143fb41118316124403e8b3f012903de073865314ca03a44128553101503d6073865301d20ffc07b40e781ea03a407340f5915201f404a83ff0c2606940c58aa10fb60f7c24880af01ea101a07bc03b006623e422380a10a2616a42eb8a8b085618cc3ec88ea81d3139c03e80e9039e025407b8855003503de30982fb0fb503a61ff80e909ce0bec019818b0922160403e809510ea20c44548803123e03d64d68b3e81d3243c30983ff05f600cc0c5849100fa02543ed8b3f0e461aa42c088a90d0a200a073c5810e6501fe28980a080e30da405040678126049c087405982221a4c149400780ca01c4073800700fe242c02c89731049016603e8095039e0c04305866d0c9e25cc3a587f3104e016441483dd077219cc5ab8067098a19f45ba80e90aea20b43978731105e1b4c335861f076a03dc165843904360c7203fc00700ca053407a400781ce019403880071216073c03e8095029a04fc03f8b5700ce08b430585870e5e19e41ef8a34827f01f404a81cf029a04fc0e1819d076a006a0cec22d00fa0254180860b0cda0674033839113ce007c3fd41c3827e01f404a814d109a217c00d83b500fa02540ce88630cfa019a09fc07d012a0b3411683010c9e111c2fc827f027e0a7c1268810827f193c22385f904fe08b44be864f088e17e413f866d00fa025416683010d56265c49886bb14fa0c7c0ba8aeb00ce0f7c14f846e800f039c0e782cd045a0194038864f029a172c42b82831216219c58e88750aa6111c003881a81cf15dc032407188ba0f94032c07109ce01c4032844b154e13f444e4065827e019403e88a500e200cc0d282fb05c5019603e88a500ca21e4073807d00ce2294038813f08fe297c15e862d109216441b8807f05fa08fc3c5851305f6070c3ef835512121194529823b822a0b12073c879113a01f4452872f019e0b54073834f111e127427e823b00e1) (ReplayFast.packedGroup 6 0x1417884bf0962105c20d8111067a0a340d7847108b6037c2068121014d00660af827f033a08dc169830102e20ba4130825f0032188a0cec31b055e0dd41b5818b056205b42ba819d0c460afc0024375855e0c6c20b841b15be305c1134371835a02621b7c2af082e106c27d839d044d0da615f857086cf04fc3db811a827f0b0409f43618a2e25fa1a6c5130b7a0d32135c26b0ad509ee2b5891d04d70afc03141a189b60d8413d8433034222e20ebc00903ae09aa1afc59714f50b1e16382f5044d0d36163856a80fb01f4424407580ea07b2071c0e314510d1e1a682a084db0b5c136430f82360cb20a2c6fb04320514285410b8c961cac59480570e3101d603a810b12dd0b8e2628c52858b0d1c0b941c9823a00a2085c2c5028206740d28075004a194416b857b0afa057c3068a2306d6187c0b8813505960c0411681c902150b5616a82e300c50c2e1bb83c306cd0b1625a807485630b5c4d842a589860cb20e4c3df0cf1042e35a872f05660ac408581090ac207240778631098e0a1a136c2b9044d085e0d383fa8407046c0494197969a26840d3879b01c2065c10182a501bd083618582c5001105b6113816d012504de28b8515016d034611f82e9042d01be09a827f050203440d7400f80de003c04a406f80de083402b85c5026d08360c2806e83db06742ba818a830b1914187406f80de061410689611741028e04c80a304f1004628b8515046e0a645fb8b0300210616473806f84ba144c2dd87df0a2616ec2b683ef046e2e3c123806f0012234c1dd856512ba061429981ed04da097a1a7c5c100dd09761a785c304b90d3e12e80fb0fb50976628802511a102e611b834b04f209d405c851504ba1a621a5c517035a155a137c44501961434004420f8512083c1b2402f819600ba131c29704c502e613780b88673119c1fe433388ce0e3a197c46707250486233812081271224049432d890a024a191cc0d0125046e08d80928227044c04941198232024a18dc4ab01250c4e1c28092861713a404942fb89b2024a17ac4d501250b9e269809285c7129c04942d7894a024a16ac4a301250b262508092858f0e2c04942c589ca024a160c38d01250afe1c3809285730fe404942b587e6024a157c3ed012509c630980270c3103ce30480f28053181c014416988b205a2059c451016502e613880b8855718242564151853205420f5c51303d50aa62f48396848b032c5ec4229848a08a2152c51516f50a7e11f83e2853710443b6427b8a262302139c45113bd09ae2898380824f0a740934265897a2b6206dc64501b5094e129815e849b145c271424187a2050208bc117026908ee4728176845f27440bb421594b6057a07ac03d08be03d40d3803d0429049e06c84111172049a0dfc03d037d089e2418092843b121c049421584862c0c0df8c9511a9049e0d38b0304f617ac05d835f16f6049c21d4213833e09ea0dfc1a7048623cc0df8b691455082e06c841111721bec22480cb034608bc10a820b042617ac05d832f0ae500d61c4864b0069086e050804881a30bcc4d483330bd6034210ac0d9053a09e20d8c60b0c59001e00381b08413001c1e341ff800e14720f8c007101d07860038a90839f001c62c41c3800e2e7a0dec007188506de0038bdc836b001c15541af800e20720d2c0070edd067600388948317001c44d4177800e22820b9c00710b1051e00388768283001c4344135800e20ca088c00710090316003888c812b001c453408d834606f2042c03d08be0d9a03ec047174101d60038ba8804f009c1fb808d175500b60ef823a804f001c01380930c06228401689c5008e2392037c2471725019613586fc804f023422b802700de046c0ed851b0ada009c046845700de046c0ef81190226019428184810a3631d45b580630012290446d402780de023422b81df004e0b1c0e9873b07f22fd4189402780fa023422b802705ca27cc173838702820212013c07d011a115c0ef83f1012a0fe403a80a70e860ae4184802680eb023422b807d012a0fc4018800900ea2f0a04ac8ed188a0e2c51f407d811a115c0ef807d0716158c2b382c90eba10da03ec08d08ae01f4245850307f101f6046845703be01f416b808597ea10ba03ec1d31632084c2b885e90222122a032c08d08ae11ec03e811b0a3215ac046845700fa046c28c847b0232313c046845700fa046c28c847b02260f0c032407d88f60234281845680eb01bc046845700ea046c23d88ec80eb023422b87b707f201d41c584d5091501d604681ef08ad01be046813508ad019619c83a317f2018a024c00711420a1441a403b83b20c1c10a4035807a0a7404683d708be091c07a850f0a0e0de40a383a3006a1302015c2851945006e0468092802317ac01d4007800e00ac00d8a2d095e001c015801b0022073c4088049104e01f404a8301050208b43ab83ac8093001c015801b16e228b200dc951003500ce1a580748037114c019892900660c2c00d403388a617ec14d80070c2601f4008821c8037001c309801b0fb500460198011009212840bb404980222d5c0da401180fa00440034045807e2eb4311403f8a360312010c3eb047e1e3c56180de8023004401982bf014100460108045002220b429d880a802300442c08021006606bc454879f053600cc65285e9023e133405580988043)))) (q (q (ReplayFast.packedGroup 6 0x16443f140e784fe0a4407a880280db21142f9870b124226a404089a1036201b42f482f10f8e130c16b832c816307c405880d7812a001c1ad8445049a0fd406f80d681632bf456d80c70c26001403a88d1050a2194028854900e9014603a85f30e1a24ac4bb870b1242265c1ee88930afa15ec2018051026602c412a40518c0e03bc02884c50391038e36980a312da0442063c0950286001a039c6f100e5030e11c82e91362039c0ad40ab85ae0d340558c7305e20bbc15f81dd03ae0bec10e87c701fa28a2060c1af00e7082c08840458a260b5c039804505f60bd448e826b00120bb408981d9191215cc16081de808b16fc2de804505f60022039c2d70a26011448e8072808b16fc2de80090232011410e402d861200b205ec60b063102de09683a880e70b5c05b82bf05821b54031807302261cea05bc8ed04d9019603285a681570b5c311409385ce0b5c15a822681172d24088407987760872039c2b9061d017e07d807480bb0bfc45f40038d962c440ac837d0005011615f89b280870afc049801786ce04642d6401580e6104a002c4b512ca0012005c54f104900164c1800b000a036425a843d07d6104c45583290176086421480090cc602dc0d48c2b002a26dc09b8820800b002c331843d07d6086400284b5082607c411e82f70676002400a89bd01be017404a835b049a145c65789c2802b240404a400b8016047c15783db03e2001400a815f031604d40a38609098a005c0218171036e08b4051835f0189010e25a8075008a025200bc015028e002c157815f000a04d402f8005096a07c422880170182107200ac00b023e07c425a808b002a002c0f38005023e0abc03c85f30e162484025804303c5005600581f1002a047c25a808a808b00140d6804501470a740df408b88a2025417b8007053a0d2a00ac00b03ce047c15784b503e2114417b800503c601e42f9870b12421824262878b002a025203cc27f0132298a00ac0150bd206b405181b5042e01e418380e2801712d40f8845105ee001450084130676030c0058171036e057c09a8147045a182c1668301015602f405b803d053a02cc0c8808a815704d4054811115720a0c12786a512422dd4152862c801707c406184b508a2104c19d8a0105ee033400580bd016e02cc07b88cf0c46146c0e880c70156063a07bc1f1096a1144209833b14020bdc06180cd001602dc04a8137035a30ac3cd87590a5503361298ada8017001400580cd119e0252066c06d0e5e199435388d080171eac5008005157212d4005832d119e130c30a872f0cca127a061c4b508a2104c060c33f1365017e0b8822d0602279a021c7ab0086196c2628591068a270c30a40438f560af43158301107900ce1738019855e2b8411340178c46052417580c302b9002e25a82af0826280455c8072800b002c4fb8005097a005c0668443006602fc17482cb00321154198805f018203dc20e81c10bda25bc0218adf02f60a640c186dd020a09d456d817505fa1b0403640cd80160332090c00707820252066c23713ee001425e82f105de0484132833f08a202cc06680f7083a17a43c7836b04b6028c0d68189015504861b581f081e3227c180884481a3227c5ba8874819b001425e82f105de0cfc22880b307a603dc1578015074a0cbc1de807b030209ca060c4bd06de285a048c565079901ce0498a8d065901b6036887310ea2c7c41e406d898a2dd452f8bfd01e2211200bc075142e27dc17480050c36005c2e18005142e186c0198265067e0ba417882ef046e260c22880b3010610742f482a904b6028c31981ad015500ce05f8032802f170c50b815f130601b40a3818b02e601cc157867d002e0312039c07f018a19f415f816d06dd01b611b83eb099e198a030c0f700c5017e0fc833080670cfc15d4019846e0dac00c846b000d006600c829100320dac401803300be018413f8c6b031a02cc2aa87f68067006411b827f000a11b4130825f0182018c0ca8c6a803308dc13f8019019200cc0bd846d03e601cc036827880e700cc05f846d02f607cc25f82f1000a03440728019019208dc13f824903660c440c68193052a106c357833d0d16024405380cd029e04840ce4033846e09fc088828d035e2ebc019800500c60304130403384fe044414681af031a2ebc25f823700e6098412b82e902e2259c019407382220a340d78baf097e0064064823704fe01cc207868d01ed01ce088828d035e2ebc25f827f031a104c00c80c9046e081413c861d033e01cc19b85050749081613f8111051a06bc11b818d0bdd00ce14681af02be0c040198147040a0832019c15f02e60064064828d035e268406280330339006600c82b1035e0a34088817b017e11b422c81f3000a12fc2a242b184fe00645d784bf046e063412b80c10165095e130841b067e001200cc967003106361f5811f03f202660cf8098803308dc13f8019028e0fac10285ef041a06bc1e7818d051a0364088420d86360fac11b827f155e010431182e9000a095c20d847115be0cf406f822704f2068c1064257846e031c0b6808b062601ca102c2b1017e0444020828d035e2ebc25f82570c460ac405f8111051a06bc1f5827f000a031c1698c6e8117067c102808a85a708dc207833d01ee116c0cf820584f206e40b7820506290ac61f5823704fe19fc13081f305d2) (q (ReplayFast.packedGroup 6 0xc4142845f07ae000401b8a0d007a292c186837906160edc1a888c90be6142438b85d905ba05d43358324806f000c00080248063007c0008031088a00b450685370ffe02bc32c870d0e2a24ac00e899116be210415a808f017a086447f835306ae032406f8009008a061c1118037011900c629b87ff10e20a2c2f9870d125625b2016c003004b14dc447401f9226000600f805f003e0004012802d02e6049c0494025803e009401880b080af154c0b940318006009400f814702be05040bb80c701861244268402580ea007e00f80e9038a00aa00fc003003e21ac4368827050a01c42f9870d003a20ec012803110bd009641382850be61c2c02580c301a1007e00f805700fd007e012801f00fe009c37080c6818716a428980c7074214a200fc003106a01fc000801f0e1a09a406180cd85ce0ad437d40c3800620d413485a9018e0d3409f83630176270c06140c78b52144c29485d706aa06b405d80c38572233a05ec2e7056a10d203fc0a1004b00040018047004a0a7407a4047800608ba016c777152e18bc0d5401f8be615442a7827f101603d44124001800203ec038801b008e03ec12e83df0142000c0138807003e2122000c001005a01fc0b180b182e61a44049c553035d01fe016807480e7009c32f40718006280a033c2e7016100b60008071005a015e34887dc806316a428986911892247445c819b035a00fa016c071014200ae00180258a9e216a000c003000206940bb8135028204440af82dd06fe0a0c057817100ea16a462487b704aa0ae4355893116bd000603386910002008e2a888108003019c012802b0be61c3449580570002202416e809c800300ac2f9870d12561a4402b81b50e2a264400086650fba16a428985290bae1f7c1aa81ad03d602ec018827705fa008a012c003004e16a42898691005617cc38a899100021c5c335870d12b21c2c41a8837104e1fcc414802510161f742c6812907720a9c39e80d30a520d640fb85d706aa05e40f581ad059600b461740678142000c01585f30e1a24ac608405780063042013c003004d014615a86f2808b0a2c2344025904e0f7441440038006009404a80db030a171402b400b824201da002c3df12561b2c20280671509000e00280450ca2000c0af814101860dac09a80c700a205c405e822d059a01fc00583df14d2179c0d786ad00e5002e16b800b01260b9c15a8625088a00e41968bc9087501fe1b5813502e208b418080bd018a19440a381e107ba1cbc37686db019a01fa061c00300e9002e16b82b505ce05143124003808a000c061800b06d6127c386807f07be24ac32880e30c3903ce0fd8c82813b02bc04e40c3808a031c001400b800a039c002836b104e030c34883831075000e001800b01af14dc448400b8006011407c8214800701440058003000a035c07380f3122503de43887ff005f0e2401740f387be127c38686ed0a6e2102073c53710c5038e2468402801701fc0224003808a0014511807f0006035c03880d10fba049c01583df0f7e17cc38686ed001503462a7884c8007011406b807f144603440738a6301c60c04001882281cf0ecc0d380e701c60bf4180883d098a24344e380c90455039e13f802b050a03d400540e387be0ecc4fa8829190220f416686ed0d3a19e435d872d0d6a320c18f858713122ad40fd812481a3001441d882706020a1406840d786d60112001c1bd0aa20c0c1ef860910261d1c4e384c50be608c4386870b12420a9c00180f281a327d442f40cd8c121314171863102e616441eb85d4818f16a4289856d0ca21874200861e8187144c2d48651123a12ec31286b70da9030608c82fb065901fe16b896e80a3288c022c1f100a201fc02240b785060a0406040ab8056082c531408f856a0b9c2194081980e037a03fc445012a001c1ad8513034210fc3884045819a01440f8804504fe001c04a805d8a26069c1218556808b030c0c5804502e201fc2c387310cd6001402881f1000e023c02e82cb059a02540408134811f161c398866b0e5e025406786d30602051c0a0818b034a144c0d380a30a5e022c1a28acd09960a1c05b407f8186051c0c5804500a200142c885970b32166c0628513018e1cbc398866b01a203dc09a89a900fe06bc14681110ada15ac055808f066a0ce405a8bea81a3033c2898171060200140c581a5135206dc0d78237043e0c7409782cb0332022c14c842704bd031e0c5817106022dd42cb859100a2031428989a9036e01fc15c81ad0a55030e02281f10186025406385870f0d030e0618094818f1cbc33280070a92035a061c0510a2616440684045808a0252045c141028e0f740454045818e051c07380c3008a1cbc09a80050282038c0f84045808a0142061c05101860252073c0c7031601442c8859701cd038e071800681ef0a044d481ae81cf031428980d19352001a063c549018d030e28980c2818f014400288751762031c41882850be61c2c49080d1008b0af4022809481a321d42f9870b009624845528095008a0aac06840d781ce17ca068c55d0a3e0114032830301a101460f880d700a102c615a8ae480db0d6c3aa80cb0859014605880050c2601b406680510282054c0a3813502e2161c1ee813c80a3090408b8549050a014443a406d95b602540f68549016207c442280f1000e039c2f9806d0e16) (ReplayFast.packedGroup 6 0x219c02c8802809b0254085804c80b312444ad89ea809b0134016401d80020abc164801d05820afc15b89d4809b013406b4051846a0a82026c5370ec6210460f82d10be6262c3858717009a0094490866b00b20c72026c30100cd00f60008451010500d60668031006900de15a84450432023c05e85ad06ae0d4c0404027800206540c989cd00c100561248000801b125424b80ef021a009a000c00d0002045c1428014804f1a84031400d80ca00060138001007a009c01b8001001a298a01ec06f0b5201d2000c04d026a009c028804d018a016c0138135050206bc000803d008901360388912807b11540268169096e00f2038c285004d016e013805b026a02dc03a405b804e02ac0444053847e08640708309095222e2026c3d7010900e62468035856a0b9c163822700720b0421d80e118f2037a013c01500be00d400a8027035e154c0b9801f00e9009e00a8026806b000400a80c50a7205cc29d80750096073c09a815f035e114401a8171018a0084049814707c21314026803d00f500d602581a5006901360b8815f009612344e6827100e2074c391871d0b22168c2d2856f00a62484361837b0462016c026407b87ae024c11f808700f60c2404d807f083a0cec19f83330a06047c08a80a6810f0f5c2d687b70bb20894043403d87ae00f41868169076e05fa049c2af059202360608017058e07ba010c43d07d608642d6802101960d7400486d9077623b201ac22d06020eb2013c69100e9001601380048007000c01a40898006086a03fc00303f9004e001801280fb009c1dc407980060842039c003041101c600181fe80db000c11d4069804e0782033c0270149019600181c280c7009c0e6405b804e056202cc027064d01560138a8480a7009c33c404f804e0aca026c0270c59012e00181768093000c40340438006227201dc00310b500be00182f88053000c40f40258b1a041a00ec2af0592089a00ac015003a14dc001888f0afe000c0e2888e803b005404a8537003900862d6803a803b009400a889112720054416876300020ffc4ac801d0af2163459f88411112162c2468021055e0c5c06080170086048c2d6832d04f6018c17a85eb07b22c62010c015105a15e4444801d10821744000802910e2079c01085b8805315e42f980530e150096001801500490086001843d047e086411e85ad00120c1c0ec82c300421e3c52980bd066615ba00ac549005e00a400a8001009207c400d80a107de144c2dd85c100d211e41a78529048e05941aa82730665012600a81c5005100be00a800701d21f72014c01504ba000c44e80fb11e201f200ac549000600a400a889f0096229200ac01503e2000401482c900aa0abc024851f00ce21d400c855d005e0304034402f8006009c44e884501e20074081858713121aec39b80f300c900660018ba0802b01540068049005201540d9802f00020abc16480c10c5e005400c805a802b1a4422883d70e420abc16480c10c5e0d8408d8014805f000c013877310922ffc11682cd0206161c52f898900b2320c017831f03f60ec43518221009a013c16c8aa90299016e4d482f306c2145457d820280ab001c014805480330b9c21e82c900310156023804b80020abc05085130b5204fc1a44029800601cc01488a5001a227a014c5f3005201cc024870d0e1619944ac801d1242012c00680270b1a059c3b5884503ca0aac3d1858b05fa0c0c02d81610526069c11f83a7098e09f4004862901c20ebc1904053804e012c49083e1098a0af44c38053023a0192014c07300920004001889d0a9e216c02a887907c2131434888970afa17cc2af83990051015622883d70e42093402a806c8053000c38b866b0e16248444e81b300e20b6c098831f01120c0c35186910052225a039c0470142001c00f87dc80e3000c01382ab0ee60e6c077834118e200a202ac90101ba18ba024c003106a1604001883510621544006880a803f16a428983d703d100060018001003e070a017c02702a9007e00180011466000404a8001003e0a14017800703e20b740518549013a200a017c003000208ea00fc0030fb6000600f8001018a00bc022c53902e500be00f805f0002007c0628141026a0114024802f07b60f741ef8147088a0b9c543805185060442017c27f028204d429d81af00e6009c05480af0222117c01e8a4b005e04041a281470192071a024c003028205dc2f2822d049605c42c68003004e031429d81af02be0f5c0bb81a500ea162c05b8407028e1b3c3698aa3050624843918359022203b459f862d08be292c1868017091a130c03c40458006007c0bb858d0092007c0008003004e031429d81af028204d40bb8051039e015402288b080ab02bc017811080a3000c013817702be03140d2814703c20f7455186ff0d9e01541b940498006007c0bb858d0006007c09a85e5000203140a0853b035e05dc0e78049005e1cfc0884049804e17940af80c5028e2a8c00185e5035e057c0a08177034a012420386d30e460dcc24c8b3e8093000c0a385e502be0f5c0a08177034a02a4057811108be00f4525830d053a04041bc834506a203241a18425072a033c1b94045891a124417380510061007e00f800101cd00de001804880630ad4173844507ae142409d832c803f00042dc80010062039400f841f141a14dc07b401f803e))) (q (q (ReplayFast.packedGroup 5 0xb2400e801b005d00760008023028e0ffc0b9802909860072014c003000e0c041688a5f0d061cbc39683990b1a0c5c06786b30256246c2f2804e80470b2421e802a80270144038807708aa016458780bb08320cac03c400b801601d2008c00100e9001e00081a48007012c000c00100da004c00080470a9e018c01d4001814200a400380110002008c63580028053028401481f100ba004a014c0a10d22004a000c001002700a4016801301ce025405080038be61c344958003013e002a018c0430011004e00980a0805300440264013812a28342dc800300c2006c0094001800601240188513002200040ed81ad06e2024401f8029053d00c628983eb0e0e0002015c0310065005e01282928017005c00582d50056074c6304013939a00ba008c07b0022004c00380f503e101ee00880948003171c000407984ce000203bc46b000101c60fc800080cf0a6c000406183ea000202ccc290001014605f8000809308e4000402b85ca0002014c2590001007e0ca800080370a5c000401385320002008c01100261f72008c013000600445064019803e0282008c0110001002e00582b90119004600884150612055a009c013002b0544000400b8002005c005401380020a8c00182390b7229540d380110ddd003e00081930451002e0ed873b0a360da44f940038016000c014801b00a2003c2c08058801f002c02881f1002a002c028802b000600a4635800f00c20062005c00300560a440244003800200a4005802b0026000c03b80030052019c2dc4003800200a41e080030129019e1008000802700a407d801280a30714014c02b00a2019c014828f15a5019e015806700a20a4403c406780a2019c05181f080cf0254028c02b04fe0144033807118d61f740008011046e09fc22f8415069605f406a80ff016a0d54545801280e3000411b8063034e2d344d0879b0dde05bc1038011126d019e000823700a200ac13f806718d622d410782890f3628840d688b901b2257c03d4067832e0002028ca0d0056013400081510b7100be000818d08a2020c381819f032602cc11281ba804f00040c68237087a0864381802704be00bc11281bb033e068c1224029851e00a2026c2910a6e1ffa021c00104de052a015c05100561524021402b80a200ac028804d00c6011a028c0a100ce01fa006c497092a03bc028800c80cf019c03887dc80ff019c0f8407b80020d9414481ad084602d45f240718d220132033c0a100ce0134003805d80020a5c02e406f80020ae40c986f480cf0134050801f00c700040d38297017101860008451052e02640c682630e0602ca02dc10909260b3c09c4059908a) (ReplayFast.packedGroup 4 0x50424889d3002a05ca007c0010012031403a8001001a000403089cd0a7205cc007803c8023000406280110019004e0038003060a12441ef835905261c8c01286d3015a1022008c001002200240628013004201d2009c013088a012400d80530f7600c2009c0010089004600080c500ce0032005c0090002002a004c001018a0024006c53b035d00260008003018a00340098111002e05040b88011003601bc00e8147003e130c013804100121234461400980360b1c113832d058209440118c950011009e00083d7004e123416a8073044a03aa013c3d7003601bc1638227065a0b04128802313b20022011c01b02d6084c191401f800600040038147018a057c52f86830e5e16342c5849b019e01a40778acd046a08cc1a3401d8002006c009800d018a044400b801102be107c01b8041003a00d424682d500e6007c11285910b4616940dc813f06da068c22d814f062900760008003018a00340098111002e05c4008803702be00e434140178006001c000814102be05c4168849116c201cc34187270b461694264805b002d004e00080c500020054022400d800e000c0008171002215740af830105a2004c00e8147098a279c5ba868304661cbc396858d091a006c06786b3005e0b14006401d8036009a009c00102e20044009815f018a)) (q (ReplayFast.packedGroup 2 0x13140a08491018a274c0b98009055a00140ea82bd05be0b84397872d0b16072c06780690d961a5402a8097021e005404540058002000c008814702be002c262800f028212441f08009055a03142d185a5002e044403e806b0d2a00142c5872d16ea1634009401780060004008814702be002c26280c5001e) (ReplayFast.packedGroup 1 0x300020192001c0030002001403a8691035e006402b40058002017c00080c5001a000c0038001001e00440a3815f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h54 h58 h59 h64 h91 h112 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u49 := (R u54 (R u52 (R u50 Z2542 50) 52) 54)
  have u34 := (R u54 (R u52 (R u50 Z2553 50) 52) 54)
  have u18 := (R u54 (R u52 (R u50 Z2554 50) 52) 54)
  have u116 := (R u52 Z2647 52)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4027,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1130 7),Z2124,(R u57 Z3110 57)⟩,⟨⟨Z315,Z4136,Z315,Z315⟩,(R u32 Z1386 32),Z2320,Z3386⟩,⟨Z577,(R u32 Z1538 32),(R u112 Z2472 112),Z3835⟩,⟨(R Z786 u96 96),(R Z1876 u5 5),(R u54 (R u50 Z2764 50) 54),Z3943⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4047,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1186,(R (R Z2191 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4165,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1411 91),(R u112 Z2356 112),Z3517⟩,⟨(R Z630 u69 69),(R (R u32 Z1611 32) u64 64),Z2632,Z3875⟩,⟨Z928,(R u70 Z1944 70),Z2821,Z3967⟩⟩,⟨⟨⟨Z189,Z4084,Z189,Z189⟩,(R u121 (R u91 Z1257 91) 121),Z2252,Z3291⟩,⟨Z466,Z1471,Z2380,Z3619⟩,⟨(R u70 Z668 70),(R Z1742 u114 114),(R u52 Z2654 52),Z3902⟩,⟨(R Z1002 u116 116),(R u71 Z2002 71),Z2846,Z3983⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4114,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1318 u122 122),(R u112 Z2268 112),Z3328⟩,⟨(R u91 Z519 91),(R u32 Z1497 32),(R u112 Z2416 112),Z3733⟩,⟨(R u71 Z714 71),Z1789,(R u54 Z2704 54),Z3922⟩,⟨(R u6 Z1060 6),(R u57 Z2076 57),(R u57 Z2924 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),(R (R Z2142 u34 34) u58 58),(R u57 Z3117 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4153,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1390,(R Z2327 u125 125),Z3417⟩,⟨Z590,(R u91 Z1572 91),(R u112 Z2483 112),Z3854⟩,⟨(R u65 Z830 65),Z1889,(R u54 Z2768 54),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4053,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1213 u96 96),(R Z2196 u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨Z421,Z1421,Z2360,Z3566⟩,⟨(R u6 Z641 6),(R u65 Z1670 65),(R (R Z2641 u116 116) u123 123),Z3880⟩,⟨(R u91 Z935 91),(R u7 Z1967 7),Z2833,Z3971⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4088,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1269,(R u112 Z2256 112),(R u112 Z3296 112)⟩,⟨Z474,(R Z1480 u125 125),Z2398,Z3670⟩,⟨(R u70 Z676 70),Z1751,(R u52 (R u50 Z2658 50) 52),Z3906⟩,⟨Z1019,(R Z2035 u48 48),Z2855,Z3991⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4120,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u91 Z1349 91),Z2280,Z3337⟩,⟨Z530,Z1514,Z2421,Z3743⟩,⟨(R u71 Z723 71),Z1799,Z2745,Z3930⟩,⟨(R u70 Z1086 70),(R u57 Z2083 57),(R u121 Z2942 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2161,(R u57 Z3124 57)⟩,⟨⟨Z368,Z4157,Z368,Z368⟩,(R u32 Z1394 32),Z2335,Z3439⟩,⟨(R Z602 u5 5),(R u91 Z1578 91),(R u112 Z2487 112),Z3861⟩,⟨Z872,(R Z1901 u69 69),Z2806,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1226 57),Z2214,(R Z3237 u59 59)⟩,⟨Z440,Z1450,Z2365,Z3589⟩,⟨(R u6 Z648 6),(R u65 Z1681 65),(R (R Z2645 u116 116) u123 123),Z3886⟩,⟨Z947,(R u7 Z1978 7),Z2837,Z3975⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4104,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1293 u18 18) u58 58),(R u112 Z2260 112),(R u112 Z3304 112)⟩,⟨(R u91 Z503 91),(R u32 Z1485 32),(R Z2406 u48 48),Z3708⟩,⟨(R u7 Z688 7),Z1773,(R u52 (R u50 Z2662 50) 52),Z3912⟩,⟨Z1037,(R u112 Z2045 112),Z2859,Z3995⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4126,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u91 Z1360 91),Z2297,Z3372⟩,⟨(R Z553 u44 44),Z1526,Z2427,Z3756⟩,⟨(R u71 Z730 71),(R Z1846 u116 116),(R (R Z2751 u118 118) u125 125),Z3934⟩,⟨(R u70 Z1097 70),(R u121 Z2100 121),Z3052,Z4015⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,(R u32 Z1168 32),(R Z2167 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4161,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1404 91),Z2346,Z3469⟩,⟨Z622,(R u32 Z1590 32),(R u121 Z2531 121),Z3866⟩,⟨(R Z896 u114 114),(R u54 (R u6 Z1925 6) 54),Z2814,Z3959⟩⟩,⟨⟨⟨Z161,Z4078,Z161,Z161⟩,(R u121 Z1249 121),(R Z2221 u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨Z454,Z1456,(R u112 Z2369 112),Z3614⟩,⟨Z656,Z1687,(R u52 (R u50 Z2650 50) 52),Z3898⟩,⟨Z998,(R u71 Z1994 71),Z2841,Z3979⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4110,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1306,Z2264,Z3318⟩,⟨(R u91 Z510 91),(R u32 Z1492 32),(R u112 Z2412 112),Z3716⟩,⟨(R u7 Z700 7),Z1778,(R u52 Z2666 52),Z3918⟩,⟨Z1045,Z2060,(R (R Z2908 u116 116) u118 118),Z4003⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4130,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u91 Z1372 91) u123 123),Z2309,Z3380⟩,⟨Z570,(R Z1531 u96 96),(R u112 Z2466 112),Z3823⟩,⟨(R u32 Z751 32),(R Z1851 u116 116),(R u54 (R u50 Z2758 50) 54),Z3938⟩,⟨(R u7 Z1118 7),(R u121 Z2107 121),(R (R Z3101 u122 122) u123 123),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),(R (R (R Z2138 u34 34) u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4137,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1387 32),(R Z2323 u125 125),Z3388⟩,⟨Z578,(R u32 Z1543 32),(R u112 Z2473 112),Z3837⟩,⟨(R u65 Z821 65),Z1880,(R u54 (R u50 Z2765 50) 54),Z3944⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4049,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1196,(R (R Z2193 u44 44) u59 59),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z409 65),Z4166,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1415,(R u112 Z2357 112),Z3545⟩,⟨Z633,(R (R u32 Z1612 32) u64 64),Z2633,Z3876⟩,⟨(R u91 Z929 91),(R u70 Z1949 70),Z2823,Z3968⟩⟩,⟨⟨⟨Z190,Z4085,Z190,Z190⟩,(R u121 (R u91 Z1258 91) 121),Z2253,Z3292⟩,⟨Z468,(R Z1476 u125 125),Z2382,Z3620⟩,⟨(R u70 Z670 70),(R Z1744 u114 114),(R u52 Z2655 52),Z3903⟩,⟨(R Z1003 u116 116),(R u71 Z2003 71),Z2847,Z3984⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4117,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1319 u122 122),Z2269,Z3331⟩,⟨Z522,Z1500,(R u112 Z2418 112),Z3735⟩,⟨(R u71 Z717 71),Z1794,Z2738,Z3927⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u57 Z2078 57),(R u57 Z2925 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),(R (R (R Z2143 u34 34) u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4154,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1391,(R Z2328 u125 125),Z3422⟩,⟨Z596,(R u91 Z1573 91),(R u112 Z2484 112),Z3858⟩,⟨(R u65 Z832 65),Z1892,(R u54 (R u50 Z2770 50) 54),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1216,Z2198,(R (R Z3233 u59 59) u64 64)⟩,⟨Z433,(R Z1427 u96 96),Z2361,Z3569⟩,⟨(R u6 Z642 6),(R u65 Z1673 65),(R (R Z2642 u116 116) u123 123),Z3881⟩,⟨Z937,(R u7 Z1968 7),Z2834,Z3972⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4089,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1272,Z2257,(R u112 Z3298 112)⟩,⟨Z481,Z1481,Z2399,Z3682⟩,⟨(R u70 Z677 70),Z1754,(R u52 (R u50 Z2659 50) 52),Z3907⟩,⟨Z1022,Z2038,Z2856,Z3992⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4121,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u91 Z1351 91),Z2283,Z3339⟩,⟨(R Z550 u44 44),Z1516,Z2422,Z3746⟩,⟨(R u71 Z726 71),(R (R Z1821 u34 34) u44 44),(R (R Z2747 u118 118) u125 125),Z3931⟩,⟨(R u70 Z1089 70),(R u121 Z2093 121),(R u121 Z2943 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),(R Z2164 u122 122),Z3158⟩,⟨⟨(R u1 Z373 1),Z4158,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1395,Z2336,Z3443⟩,⟨Z616,(R u91 Z1579 91),(R u121 Z2525 121),Z3862⟩,⟨Z873,(R Z1904 u69 69),Z2807,Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1234 57),(R Z2217 u123 123),Z3246⟩,⟨Z443,Z1451,(R u112 Z2366 112),Z3591⟩,⟨(R u6 Z650 6),(R u65 Z1682 65),(R Z2646 u123 123),Z3895⟩,⟨Z951,Z1979,Z2838,Z3976⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4107,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1294 u18 18) u58 58),(R u112 Z2261 112),(R u112 Z3307 112)⟩,⟨Z504,Z1486,(R u112 Z2409 112),Z3710⟩,⟨(R u7 Z691 7),Z1774,(R u52 (R u50 Z2663 50) 52),Z3915⟩,⟨Z1039,(R u112 Z2048 112),Z2894,Z3996⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4127,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u91 Z1365 91),Z2299,Z3373⟩,⟨Z554,(R Z1528 u96 96),Z2434,Z3757⟩,⟨(R u71 Z732 71),(R Z1848 u116 116),(R Z2752 u125 125),Z3935⟩,⟨(R u70 Z1100 70),(R u121 Z2102 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4044,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1172 32),(R Z2168 u122 122),Z3200⟩,⟨⟨(R u65 Z399 65),Z4162,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1405 91),Z2348,Z3470⟩,⟨Z625,(R u32 Z1601 32),(R u121 Z2532 121),Z3868⟩,⟨(R Z897 u114 114),(R u70 Z1935 70),Z2815,Z3960⟩⟩,⟨⟨⟨Z164,Z4079,Z164,Z164⟩,(R u121 Z1251 121),(R Z2222 u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z457,Z1457,(R u112 Z2371 112),Z3615⟩,⟨(R u70 Z661 70),Z1721,(R u52 (R u50 Z2651 50) 52),Z3899⟩,⟨(R Z999 u116 116),(R u71 Z1997 71),Z2843,Z3980⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4111,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1307,Z2265,Z3319⟩,⟨(R u91 Z512 91),(R u32 Z1493 32),(R u112 Z2413 112),Z3718⟩,⟨(R u7 Z701 7),Z1780,(R u52 Z2667 52),Z3919⟩,⟨Z1048,Z2064,(R Z2909 u118 118),Z4004⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4131,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u91 Z1373 91) u123 123),Z2311,Z3382⟩,⟨Z574,(R Z1533 u96 96),(R u112 Z2467 112),Z3824⟩,⟨(R Z761 u48 48),Z1852,(R u54 (R u50 Z2759 50) 54),Z3940⟩,⟨(R u7 Z1120 7),(R u121 Z2109 121),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1144 71),(R (R Z2140 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4138,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1388 32),(R Z2325 u125 125),Z3390⟩,⟨Z579,(R u32 Z1544 32),(R u112 Z2478 112),Z3840⟩,⟨(R u65 Z824 65),Z1883,(R u54 (R u50 Z2766 50) 54),Z3945⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4051,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1202,(R (R Z2194 u44 44) u59 59),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u65 Z412 65),Z4167,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1416,(R u112 Z2358 112),Z3563⟩,⟨(R u6 Z635 6),(R (R u32 Z1613 32) u64 64),Z2636,Z3878⟩,⟨Z931,(R Z1952 u118 118),Z2824,Z3969⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4086,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1260 121),(R u112 Z2254 112),(R u112 Z3293 112)⟩,⟨Z469,(R Z1477 u125 125),Z2394,Z3623⟩,⟨(R u70 Z673 70),Z1746,(R u52 Z2656 52),Z3904⟩,⟨Z1004,(R u71 Z2004 71),Z2849,Z3987⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4118,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1320 u122 122),Z2273,Z3333⟩,⟨Z527,Z1512,Z2419,Z3737⟩,⟨(R u71 Z720 71),Z1795,Z2739,Z3928⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u57 Z2080 57),(R u57 Z2928 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),Z2145,(R u57 Z3122 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4155,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1392 32),Z2329,Z3425⟩,⟨Z599,Z1575,(R u112 Z2485 112),Z3859⟩,⟨(R u65 Z834 65),Z1895,(R u54 (R u50 Z2771 50) 54),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4057,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1223 57),Z2209,(R (R Z3234 u59 59) u64 64)⟩,⟨Z434,Z1428,Z2362,Z3570⟩,⟨(R u6 Z644 6),(R u65 Z1676 65),(R Z2643 u116 116),Z3882⟩,⟨(R u91 Z939 91),(R u7 Z1974 7),Z2835,Z3973⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4102,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1291 u18 18) u58 58),Z2258,Z3301⟩,⟨(R Z495 u27 27),(R u32 Z1482 32),Z2401,Z3689⟩,⟨(R u70 Z679 70),Z1760,(R u52 (R u50 Z2660 50) 52),Z3908⟩,⟨(R Z1027 u5 5),(R u112 Z2042 112),Z2857,Z3993⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4122,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u91 Z1353 91),Z2289,Z3341⟩,⟨(R Z551 u44 44),Z1517,Z2424,Z3749⟩,⟨(R u71 Z727 71),Z1826,(R (R Z2748 u118 118) u125 125),Z3932⟩,⟨(R u70 Z1091 70),(R u121 Z2096 121),(R u121 Z2944 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4039,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,Z2165,(R u54 Z3166 54)⟩,⟨⟨(R u1 Z377 1),Z4159,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1399 u27 27),Z2337,Z3446⟩,⟨Z618,(R Z1584 u96 96),(R u121 Z2528 121),Z3863⟩,⟨Z882,Z1905,Z2808,Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4061,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1235 57),(R Z2219 u123 123),Z3257⟩,⟨Z450,Z1452,(R u112 Z2367 112),Z3593⟩,⟨(R u6 Z651 6),(R u65 Z1684 65),(R u52 (R u50 Z2648 50) 52),Z3896⟩,⟨(R Z972 u18 18),(R u71 Z1991 71),Z2839,Z3977⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4108,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1295 u18 18) u58 58),(R u112 Z2262 112),(R Z3312 u96 96)⟩,⟨(R u91 Z506 91),Z1488,(R u112 Z2410 112),Z3713⟩,⟨(R u7 Z694 7),Z1775,(R u52 Z2664 52),Z3916⟩,⟨Z1041,(R u112 Z2051 112),(R (R Z2906 u116 116) u118 118),Z3997⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4128,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u91 Z1370 91) u123 123),Z2302,Z3375⟩,⟨Z556,(R Z1529 u96 96),(R u112 Z2462 112),Z3763⟩,⟨Z739,(R Z1849 u116 116),(R u54 (R u50 Z2754 50) 54),Z3936⟩,⟨(R Z1105 u118 118),(R u121 Z2104 121),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4045,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u32 Z1178 32),(R Z2169 u122 122),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z402 65),Z4163,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u91 Z1409 91),(R Z2351 u48 48),Z3472⟩,⟨(R Z627 u69 69),(R (R u32 Z1609 32) u64 64),(R Z2537 u114 114),Z3873⟩,⟨Z898,(R u70 Z1938 70),Z2817,Z3961⟩⟩,⟨⟨⟨Z187,Z4080,Z187,Z187⟩,(R u121 Z1252 121),(R u112 Z2250 112),(R Z3262 u123 123)⟩,⟨Z460,Z1459,Z2372,Z3616⟩,⟨(R u70 Z664 70),Z1724,(R u52 Z2652 52),Z3900⟩,⟨(R Z1000 u116 116),(R u71 Z1999 71),Z2844,Z3981⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4112,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1312,(R u112 Z2266 112),Z3320⟩,⟨Z513,(R u32 Z1494 32),(R u112 Z2414 112),Z3719⟩,⟨(R u7 Z703 7),Z1783,Z2700,Z3920⟩,⟨(R Z1051 u69 69),(R u57 Z2067 57),(R Z2910 u116 116),Z4005⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4134,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u91 Z1374 91) u123 123),Z2315,Z3384⟩,⟨Z575,Z1534,(R u112 Z2468 112),Z3825⟩,⟨(R u112 Z772 112),Z1869,(R u54 (R u50 Z2760 50) 54),Z3941⟩,⟨(R u7 Z1124 7),Z2112,(R (R Z3104 u116 116) u122 122),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1146 71),(R (R (R Z2141 u34 34) u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4139,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1389,(R Z2326 u125 125),Z3415⟩,⟨Z580,(R u91 Z1571 91),(R u112 Z2482 112),Z3841⟩,⟨(R u65 Z828 65),Z1886,(R u54 Z2767 54),Z3946⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R Z1210 u96 96),(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨Z417,Z1417,(R u112 Z2359 112),Z3564⟩,⟨(R u6 Z638 6),(R (R Z1661 u34 34) u49 49),Z2639,Z3879⟩,⟨(R u91 Z933 91),Z1958,Z2829,Z3970⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4087,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1261 121),(R u112 Z2255 112),Z3295⟩,⟨Z472,(R Z1479 u125 125),Z2396,Z3656⟩,⟨(R u70 Z674 70),Z1748,(R u52 Z2657 52),Z3905⟩,⟨Z1013,Z2011,Z2850,Z3988⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4119,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1321 u122 122),Z2276,Z3335⟩,⟨Z528,Z1513,Z2420,Z3739⟩,⟨(R u71 Z721 71),Z1798,Z2742,Z3929⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u57 Z2081 57),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),Z2158,(R u57 Z3123 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4156,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1393 32),Z2334,Z3437⟩,⟨(R Z601 u5 5),Z1576,(R u112 Z2486 112),Z3860⟩,⟨Z840,(R Z1900 u69 69),(R u54 Z2777 54),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1225 57),Z2211,(R (R Z3236 u59 59) u64 64)⟩,⟨Z437,Z1434,Z2363,Z3581⟩,⟨(R u6 Z647 6),(R u65 Z1679 65),(R (R Z2644 u116 116) u123 123),Z3883⟩,⟨(R u91 Z942 91),(R u7 Z1977 7),Z2836,Z3974⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4103,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1292 u58 58),Z2259,(R u112 Z3302 112)⟩,⟨(R Z500 u27 27),(R u32 Z1484 32),(R Z2404 u48 48),Z3707⟩,⟨Z686,Z1763,(R u52 (R u50 Z2661 50) 52),Z3911⟩,⟨Z1034,Z2043,Z2858,Z3994⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4123,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u91 Z1354 91),Z2294,Z3352⟩,⟨(R Z552 u44 44),Z1525,Z2425,Z3752⟩,⟨(R u71 Z729 71),Z1832,(R (R Z2750 u118 118) u125 125),Z3933⟩,⟨(R u70 Z1095 70),(R u121 Z2098 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1163,(R Z2166 u122 122),(R u54 Z3178 54)⟩,⟨⟨(R u1 Z385 1),Z4160,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u91 Z1403 91),Z2339,Z3458⟩,⟨Z619,(R u32 Z1588 32),(R u121 Z2529 121),Z3864⟩,⟨(R Z894 u114 114),(R u54 (R u6 Z1921 6) 54),Z2811,Z3958⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,(R u121 (R u91 Z1246 91) 121),(R Z2220 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨Z451,Z1453,(R u112 Z2368 112),Z3613⟩,⟨(R u6 Z653 6),(R u65 Z1685 65),(R u52 (R u50 Z2649 50) 52),Z3897⟩,⟨Z994,(R u71 Z1993 71),Z2840,Z3978⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4109,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1301,Z2263,Z3317⟩,⟨Z507,Z1490,(R u112 Z2411 112),Z3715⟩,⟨(R u7 Z695 7),Z1777,(R u52 Z2665 52),Z3917⟩,⟨Z1043,(R u112 Z2054 112),(R (R Z2907 u116 116) u118 118),Z3998⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4129,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u91 Z1371 91) u123 123),Z2306,Z3376⟩,⟨Z562,(R Z1530 u96 96),(R u112 Z2464 112),Z3817⟩,⟨(R u32 Z745 32),(R Z1850 u116 116),(R u54 Z2755 54),Z3937⟩,⟨Z1110,(R u121 Z2106 121),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4046,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u32 Z1181 32),Z2170,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z403 65),Z4164,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1410 91),(R Z2353 u48 48),Z3512⟩,⟨(R Z628 u69 69),(R (R u32 Z1610 32) u64 64),Z2594,Z3874⟩,⟨(R u91 Z926 91),(R u70 Z1940 70),Z2820,Z3962⟩⟩,⟨⟨⟨Z188,Z4081,Z188,Z188⟩,(R u121 (R u91 Z1255 91) 121),Z2251,(R (R Z3263 u123 123) u125 125)⟩,⟨Z463,Z1460,Z2374,Z3617⟩,⟨(R u70 Z667 70),Z1730,(R u52 Z2653 52),Z3901⟩,⟨(R Z1001 u116 116),(R u71 Z2000 71),Z2845,Z3982⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4113,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1317 u122 122),(R u112 Z2267 112),Z3322⟩,⟨(R u91 Z516 91),(R u32 Z1496 32),(R u112 Z2415 112),Z3722⟩,⟨(R u7 Z706 7),Z1786,(R u54 Z2703 54),Z3921⟩,⟨(R Z1053 u69 69),(R u57 Z2070 57),(R (R Z2911 u116 116) u118 118),Z4006⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4135,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1375,Z2317,Z3385⟩,⟨Z576,(R u32 Z1536 32),(R u112 Z2469 112),Z3833⟩,⟨(R u112 Z778 112),(R Z1875 u5 5),(R u54 Z2761 54),Z3942⟩,⟨(R u7 Z1126 7),Z2117,(R u57 Z3106 57),Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
