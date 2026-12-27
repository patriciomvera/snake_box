import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2473924 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1071986469458690250) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 3178857) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187757) (lf 423386199232135190)) (node (node (lf 1433759) (lf 132507192058031) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 14362001415) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557171361) (lf 68725718556701)) (node (node (lf 963870386419851398) (lf 141303956185273) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959873587) (lf 105565196386356) (lf 3959873587) (lf 3959873587)) (lf 14027382921) (lf 123709890961617)) (node (node (lf 6375596059) (lf 3178773) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813337) (lf 128657491050586) (lf 31339772813337) (lf 31339772813337)) (lf 6375989319) (lf 57731273252903))) (node (node (node (lf 172037) (lf 62129722662989) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 1089553) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697964) (lf 53332287348761)) (node (node (lf 3422724115) (lf 508967238012370992) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 1826911)) (node (node (lf 50029859676187) (lf 141304224653501) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (lf 1044953874766004360) (lf 6778806339)) (node (node (lf 35736342732825) (lf 3277089) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526453) (lf 131956831289446) (lf 12953526453) (lf 12953526453)) (lf 62128917192781) (lf 9076870068535266394278))) (node (node (node (lf 1188959098322862084) (lf 139104127639725) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416491657) (lf 14630469637) (lf 12416491657) (lf 12416491657)) (lf 4228341791) (lf 414381199000682522)) (node (node (lf 1220629) (lf 9445818464107209818288) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 14630469649) (lf 11879702699) (lf 11879702699)) (lf 55531042021443) (lf 6376054815)) (node (node (lf 837756402579759250) (lf 141303956119745) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 136351925076026) (lf 103916265447573) (lf 103916265447573)) (lf 129207314800843) (lf 15772442787)) (node (node (lf 2617548835) (lf 3211569) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 5704933443) (lf 15638257893))) (node (node (node (lf 1679517) (lf 7584211051) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 139271) (lf 58827831861283) (lf 58827831861283)) (lf 35738222010417) (lf 999919527894007962)) (node (node (lf 47830433718291) (lf 16712130743) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702701) (lf 12080021528) (lf 11879702701) (lf 11879702701)) (lf 14430036163) (lf 53332555800609)) (node (node (lf 10537361557) (lf 3178761) (lf 10537361557) (lf 10537361557)) (node (lf 101717107957911) (lf 15435874388) (lf 101717107957911) (lf 101717107957911)) (lf 14027432139) (lf 486445941139210276)) (node (node (lf 12013887651) (lf 3211591) (lf 12013887651) (lf 12013887651)) (lf 33539064504365) (lf 51132995624981) (lf 2040041)))) (node (node (node (node (lf 1204357) (lf 1071985919098699946) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 3342697) (lf 56628003266595) (lf 56628003266595)) (lf 103916399665309) (lf 122609976533143)) (node (node (lf 1187857) (lf 1080995317913796782) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 15033171975) (lf 3020251173) (lf 3020251173)) (lf 106115288670369) (lf 123709890977997)) (node (node (lf 31338296188951) (lf 1153058410315055288) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840787) (lf 123157382692916) (lf 3959840787) (lf 3959840787)) (lf 15638077637) (lf 141302345474209)) (node (node (lf 14966595743) (lf 3162391) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136281) (lf 125359358771296) (lf 66524279136281) (lf 66524279136281)) (lf 14027448519) (lf 495453140528414758))) (node (node (node (lf 1220741) (lf 68726792429645) (lf 1220741) (lf 1220741)) (node (lf 11879637157) (lf 12080021509) (lf 11879637157) (lf 11879637157)) (lf 9298023808193998979228) (lf 66526426865689)) (node (node (lf 3422773267) (lf 132507192107217) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 12080021521) (lf 12684992677) (lf 12684992677)) (lf 3615931174303144902723) (lf 53332690034719)) (node (node (lf 10404224882845128286226) (lf 140754468831420) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 131953610063926) (lf 33538661834773) (lf 33538661834773)) (lf 58829979639883) (lf 6913024035)) (node (node (lf 87045020344130017658339344) (lf 3309861) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1531963) (lf 136355146301546) (lf 1531963) (lf 1531963)) (lf 132505178595533) (lf 9076870067985174806694))) (node (node (node (lf 368645) (lf 139104396091597) (lf 368645) (lf 368645)) (node (lf 828759099600830600) (lf 15301640197) (lf 828759099600830600) (lf 828759099600830600)) (lf 106115691405487) (lf 122610379350171)) (node (node (lf 29139004497941) (lf 811059) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 13758931139) (lf 123710025162959)) (node (node (lf 2214830107) (lf 1157563659344150720) (lf 2214830107) (lf 2214830107)) (node (lf 828761849185206420) (lf 119859653066816) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173263995074) (lf 57731139264549)) (node (node (lf 3422871587) (lf 3227955) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 5839151123) (lf 16712016103))) (node (node (node (lf 385041) (lf 7584211023) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 196615) (lf 102816082665643) (lf 102816082665643)) (lf 292768064666533920) (lf 53332555816989)) (node (node (lf 47832446984211) (lf 1117028512710705334) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686383) (lf 688152) (lf 16174686383) (lf 16174686383)) (lf 15503909063) (lf 436900847076114464)) (node (node (lf 12684894365) (lf 3178765) (lf 12684894365) (lf 12684894365)) (node (lf 105015642841255) (lf 16912449620) (lf 105015642841255) (lf 105015642841255)) (lf 14027432133) (lf 130307497681061)) (node (node (lf 55528894275619) (lf 3195211) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 48933972254741) (lf 495455339820105802)))) (node (node (node (node (lf 1335431) (lf 62129722712141) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 3285391) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115557138605) (lf 9076770979996205891734)) (node (node (lf 663569) (lf 1974385) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 15435874311) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 139103053766813)) (node (node (lf 48930482233365) (lf 2072701) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (lf 15637979273) (lf 8302034753247350751392)) (node (node (lf 12819095703) (lf 3162395) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023577) (lf 136354475212896) (lf 66524816023577) (lf 66524816023577)) (lf 14966972619) (lf 495452590436827174))) (node (node (node (lf 188423) (lf 132507057873125) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 12482723845) (lf 12416589991) (lf 12416589991)) (lf 4362592315) (lf 16711885015)) (node (node (lf 12013707411) (lf 141303419363537) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 12482723857) (lf 1433647) (lf 1433647)) (lf 15235326147) (lf 6510338127)) (node (node (lf 120407194837147) (lf 141304224751857) (lf 120407194837147) (lf 120407194837147)) (node (lf 270246767524986916) (lf 12482936890) (lf 270246767524986916) (lf 270246767524986916)) (lf 113813212455107) (lf 15504023779)) (node (node (lf 123705863954589) (lf 3227943) (lf 123705863954589) (lf 123705863954589)) (node (lf 279256166205636650) (lf 138555109113976) (lf 279256166205636650) (lf 279256166205636650)) (lf 15101206733) (lf 66528037642343))) (node (node (node (lf 9887797121271134814212) (lf 9298240007368016167116) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044936280432230536) (lf 15704342533) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 105015911309487) (lf 122610245066955)) (node (node (lf 83417800140907063963435012) (lf 2023635) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 15704342545) (lf 16040452263) (lf 16040452263)) (lf 1026932878448541828) (lf 1008928926708973774)) (node (node (lf 2214830101) (lf 3187075) (lf 2214830101) (lf 2214830101)) (node (lf 31339772796967) (lf 128655746220096) (lf 31339772796967) (lf 31339772796967)) (lf 6241755211) (lf 59930430971973)) (node (node (lf 3615787041520735256611) (lf 3227961) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855787295844155546) (lf 14430134467) (lf 16175145189))) (node (node (node (lf 647215) (lf 7449960527) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 12214255623) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421873) (lf 68725718605901)) (node (node (lf 84023517546408279781031942) (lf 8120893496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 15301640216) (lf 132504104607917) (lf 132504104607917)) (lf 127008023109831) (lf 123710025212113)) (node (node (lf 14832607389) (lf 3293453) (lf 14832607389) (lf 14832607389)) (node (lf 7010591510958326464662) (lf 126458199326806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906480325) (lf 1062977070778040516)) (node (node (lf 11611185315) (lf 3342667) (lf 11611185315) (lf 11611185315)) (lf 68723839311917) (lf 396363501956268052) (lf 495454789460115498)))) (node (node (node (node (lf 1597603) (lf 59930565189677) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 1105925) (lf 12282355879) (lf 12282355879)) (lf 139101174472861) (lf 53332287348821)) (node (node (lf 1712273) (lf 62129454063665) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 16107044871) (lf 7315365933) (lf 7315365933)) (lf 1597507) (lf 1008927827197264028)) (node (node (lf 3246879176145877778440) (lf 8389361724) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (lf 972891882010476680) (lf 9445746396616225063072)) (node (node (lf 1318945) (lf 3293467) (lf 1318945) (lf 1318945)) (node (lf 136901614297269) (lf 131956697071716) (lf 136901614297269) (lf 136901614297269)) (lf 16040845519) (lf 127008828350631))) (node (node (node (lf 1237127) (lf 139104127639781) (lf 1237127) (lf 1237127)) (node (lf 15637880999) (lf 688133) (lf 15637880999) (lf 15637880999)) (lf 4362592303) (lf 51133398278171)) (node (node (lf 14161207443) (lf 141303419314353) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 688145) (lf 3154468903) (lf 3154468903)) (lf 14161633475) (lf 52232909938719)) (node (node (lf 102815008776339) (lf 141304224686273) (lf 102815008776339) (lf 102815008776339)) (node (lf 270246767524872212) (lf 125356808634426) (lf 270246767524872212) (lf 270246767524872212)) (lf 129206375243971) (lf 15772475619)) (node (node (lf 1008894837821505680) (lf 3244331) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 279255615845777434) (lf 8855446076609906966672) (lf 1621361844068098148))) (node (node (node (lf 1286277) (lf 9298226494919463764140) (lf 1286277) (lf 1286277)) (node (lf 58827026571307) (lf 16643981317) (lf 58827026571307) (lf 58827026571307)) (lf 864796144299262110) (lf 999920078253867210)) (node (node (lf 98966046916740) (lf 1728691) (lf 98966046916740) (lf 98966046916740)) (node (lf 62126769446959) (lf 16643981329) (lf 62126769446959) (lf 62126769446959)) (lf 56630687948871) (lf 1843297)) (node (node (lf 6241361941) (lf 3260675) (lf 6241361941) (lf 6241361941)) (node (lf 252231819058266134) (lf 14362001492) (lf 252231819058266134) (lf 252231819058266134)) (lf 7315529805) (lf 486445941139456068)) (node (node (lf 15235063971) (lf 3227973) (lf 15235063971) (lf 15235063971)) (lf 35738222026805) (lf 981902380672499858) (lf 1908965))) (node (node (node (lf 1695889) (lf 132507192090855) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 12885426183) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744825) (lf 53332555767837)) (node (node (lf 118209782210711) (lf 141303956299993) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421747) (lf 16643981336) (lf 3691421747) (lf 3691421747)) (lf 15637995717) (lf 123710025179297)) (node (node (lf 2214846487) (lf 3244303) (lf 2214846487) (lf 2214846487)) (node (lf 9076653869361651826838) (lf 138552827412566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 125906229436579) (lf 3277149) (lf 125906229436579) (lf 125906229436579)) (lf 95507501207548606221221916) (lf 423386749323591750) (lf 130307900137643))))) (node (node (node (node (node (lf 548883) (lf 1071986469458690218) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 3211625) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187741) (lf 119311441748167)) (node (node (lf 1695903) (lf 131407411994831) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 14362402902) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728441) (lf 105180088500219139439820828)) (node (node (lf 18143619768341) (lf 141303956054201) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405347) (lf 12080283700) (lf 3691405347) (lf 3691405347)) (lf 15638143175) (lf 141302345474265)) (node (node (lf 10805829787) (lf 3227925) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136309) (lf 131956025983066) (lf 66524279136309) (lf 66524279136309)) (lf 7449862223) (lf 61029808365607))) (node (node (node (lf 303109) (lf 62129722662957) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 1187973) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401697948) (lf 66526426882073)) (node (node (lf 5570207763) (lf 508966138500743216) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 53332690034775)) (node (node (lf 50031738724379) (lf 141304224522429) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 125356540198966) (lf 31339638579237) (lf 31339638579237)) (lf 1663051) (lf 6778806307)) (node (node (lf 53328528777241) (lf 3178789) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184565) (lf 136354877866086) (lf 136902151184565) (lf 136902151184565)) (lf 12396644407632502292496) (lf 8781695141208057757862))) (node (node (node (lf 237585) (lf 139104396091621) (lf 237585) (lf 237585)) (node (lf 15637880997) (lf 14630821978) (lf 15637880997) (lf 15637880997)) (lf 4228309039) (lf 423388398255423514)) (node (node (lf 29138736029715) (lf 9445818464106941382832) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 14630920282) (lf 11879702695) (lf 11879702695)) (lf 55531042086981) (lf 123710025195735)) (node (node (lf 981871590655615122) (lf 141303419248833) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 138550948364346) (lf 103915996881045) (lf 103915996881045)) (lf 129207314768067) (lf 8634112179769926238370)) (node (node (lf 2885984291) (lf 3244337) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 5704933395) (lf 136905372803303))) (node (node (node (lf 1679533) (lf 62129856929839) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 1187847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738222010401) (lf 1810525)) (node (node (lf 30238650343447) (lf 16577781975) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 12214255640) (lf 106114751783085) (lf 106114751783085)) (lf 15503777987) (lf 53332555735073)) (node (node (lf 12684861595) (lf 3211529) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091751) (lf 15704342612) (lf 105015777091751) (lf 105015777091751)) (lf 13758980293) (lf 128108474425541)) (node (node (lf 15235113123) (lf 3227975) (lf 15235113123) (lf 15235113123)) (lf 33539064504349) (lf 46734814781461) (lf 1925227)))) (node (node (node (node (lf 1335429) (lf 1941613) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 3178861) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021045) (lf 9076798002144061571270)) (node (node (lf 139273) (lf 1080995317913600174) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 15033491552) (lf 4094009387) (lf 4094009387)) (lf 141300197695665) (lf 139103322218715)) (node (node (lf 48930482233367) (lf 1121531562716496056) (lf 48930482233367) (lf 48930482233367)) (node (lf 92484965266054652776169490) (lf 125356405981236) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027366537) (lf 141302345441441)) (node (node (lf 10671579287) (lf 3211543) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542169) (lf 126458870415456) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 4058752127208773959718))) (node (node (node (lf 1351813) (lf 68726792429613) (lf 1351813) (lf 1351813)) (node (lf 12416508069) (lf 12080685108) (lf 12416508069) (lf 12416508069)) (lf 1564735) (lf 66526963769369)) (node (node (lf 5570256915) (lf 132507192107185) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 12080783412) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 53332690001999)) (node (node (lf 10404368998033204142098) (lf 140754468700348) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (lf 58829979607107) (lf 7181459523)) (node (node (lf 87046200935750735069642768) (lf 3326245) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 33539064487979) (lf 138554169589866) (lf 33539064487979) (lf 33539064487979)) (lf 15101206735) (lf 1908841))) (node (node (node (lf 368669) (lf 139104396091565) (lf 368669) (lf 368669)) (node (lf 1044936280432230564) (lf 15301910628) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 106115691405471) (lf 121510733439179)) (node (node (lf 46731190542357) (lf 679987) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 15369543875) (lf 123710025162911)) (node (node (lf 1946378261) (lf 1157563658807279808) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 123158187999296) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053962173398212802) (lf 59930162520133)) (node (node (lf 6644097059) (lf 3277107) (lf 6644097059) (lf 6644097059)) (lf 102816351084699) (lf 6107586627) (lf 16712016103))) (node (node (node (lf 647185) (lf 7584210991) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 1105944) (lf 129204361732267) (lf 129204361732267)) (lf 292768064666468384) (lf 51133398294605)) (node (node (lf 47832447049751) (lf 2039929) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607919) (lf 14362001432) (lf 132504104607919) (lf 132504104607919)) (lf 118211393151171) (lf 436900846807679008)) (node (node (lf 14832378013) (lf 3195149) (lf 14832378013) (lf 14832378013)) (node (lf 105015642841239) (lf 119861129461846) (lf 105015642841239) (lf 105015642841239)) (lf 14832771277) (lf 130307766132933)) (node (node (lf 55528894341157) (lf 3244363) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 51132995510293) (lf 495455339820105770)))) (node (node (node (node (lf 1597575) (lf 62129722712109) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 3252619) (lf 11745419427) (lf 11745419427)) (lf 106115557138589) (lf 9076798002144061472918)) (node (node (lf 1187977) (lf 62129856946281) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 15436144742) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 139103322218701)) (node (node (lf 3246771085906328846344) (lf 68726792364093) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 12148170899) (lf 136351522422836) (lf 12148170899) (lf 12148170899)) (lf 15638143185) (lf 9445746397716005191840)) (node (node (lf 14966579351) (lf 3195163) (lf 14966579351) (lf 14966579351)) (node (lf 11511308769138242404376) (lf 138553498501216) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 16040714443) (lf 128108608643271))) (node (node (node (lf 319495) (lf 139104396091627) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 12483338298) (lf 11879637129) (lf 11879637129)) (lf 35738356211759) (lf 16711950553)) (node (node (lf 14161191059) (lf 141303419363505) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 12483436602) (lf 3288719403) (lf 3288719403)) (lf 13624729795) (lf 6510338079)) (node (node (lf 102814874558611) (lf 141304224751841) (lf 102814874558611) (lf 102814874558611)) (node (lf 270246767524986900) (lf 117660227125306) (lf 270246767524986900) (lf 270246767524986900)) (lf 120410416455883) (lf 15772459235)) (node (node (lf 123708011454623) (lf 3309863) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205636634) (lf 16174948557) (lf 66528037642341))) (node (node (node (lf 1286289) (lf 9298240007368016167084) (lf 1286289) (lf 1286289)) (node (lf 1044936280432214152) (lf 15704563818) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 105015911309471) (lf 122610245066907)) (node (node (lf 83418980732527781374738436) (lf 2023603) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 15704662122) (lf 16040583343) (lf 16040583343)) (lf 1630279) (lf 1008928926708973726)) (node (node (lf 4093911069) (lf 3195139) (lf 4093911069) (lf 4093911069)) (node (lf 30239992635415) (lf 131954281152576) (lf 30239992635415) (lf 30239992635415)) (lf 7315497035) (lf 59930430971941)) (node (node (lf 11208532131) (lf 3277117) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 14430134419) (lf 16175145189))) (node (node (node (lf 9961593105864873607174) (lf 7449960495) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 12214919222) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421857) (lf 68725718605853)) (node (node (lf 100615985488019) (lf 66527433523256) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174817457) (lf 15435874328) (lf 16174817457) (lf 16174817457)) (lf 8486466157489704943750) (lf 141302345490653)) (node (node (lf 8117414157133615939732) (lf 3326221) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361651925158) (lf 128657222615126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906611405) (lf 1062977070778040484)) (node (node (lf 12148056227) (lf 3178833) (lf 12148056227) (lf 12148056227)) (lf 68723839311901) (lf 414377900465750036) (lf 131407546245323)))) (node (node (node (node (lf 873787397950718084) (lf 68726792478797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503581351) (lf 1089543) (lf 15503581351) (lf 15503581351)) (lf 139100905971885) (lf 66526426882133)) (node (node (lf 1204243) (lf 508967238281003088) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 16107233392) (lf 11879686315) (lf 11879686315)) (lf 4765294659) (lf 1135030266232520860)) (node (node (lf 3246879176145877762056) (lf 68726725247036) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 12550824099) (lf 12214501430) (lf 12550824099) (lf 12550824099)) (lf 1044949476048404616) (lf 1859683)) (node (node (lf 35736342749209) (lf 3178785) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526455) (lf 136354743648356) (lf 12953526455) (lf 12953526455)) (lf 8781650092566125297862) (lf 135805726941383))) (node (node (node (lf 1368199) (lf 130307900350669) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 1089620) (lf 12416589989) (lf 12416589989)) (lf 4362592287) (lf 50033349713947)) (node (node (lf 12013756563) (lf 9445818464107210014928) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 1187924) (lf 4228243499) (lf 4228243499)) (lf 15235375299) (lf 6376087631)) (node (node (lf 120407194820755) (lf 141304224555201) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740197) (lf 126456320278586) (lf 101716973740197) (lf 101716973740197)) (lf 129207314784459) (lf 15504007363)) (node (node (lf 1008911880453079184) (lf 3260715) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 105016045559979) (lf 1728595) (lf 132506789404901))) (node (node (node (lf 1417349) (lf 9298240007367613317292) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 16644087928) (lf 58827831877675) (lf 58827831877675)) (lf 864796144030826654) (lf 999920078253867162)) (node (node (lf 98966516703364) (lf 135255098540210) (lf 98966516703364) (lf 98966516703364)) (node (lf 62126769446957) (lf 16644186232) (lf 62126769446957) (lf 62126769446957)) (lf 12027664488512300269574) (lf 53332690051153)) (node (node (lf 6241624093) (lf 3293443) (lf 6241624093) (lf 6241624093)) (node (lf 279253966913847318) (lf 14630469716) (lf 279253966913847318) (lf 279253966913847318)) (lf 6241755205) (lf 486445941139456036)) (node (node (lf 11476983971) (lf 3293509) (lf 11476983971) (lf 11476983971)) (lf 35738222026797) (lf 48933972369477) (lf 16712081641))) (node (node (node (lf 1302663) (lf 132507192090831) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 12886007872) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744817) (lf 68725987057741)) (node (node (lf 819742003734659206) (lf 141303956299961) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 16912449560) (lf 3959857203) (lf 3959857203)) (lf 13356277897) (lf 141302345490641)) (node (node (lf 4228128799) (lf 3260687) (lf 4228128799) (lf 4228128799)) (node (lf 9076653868811560468630) (lf 123159932829786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5436465223) (lf 1892455)) (node (node (lf 12148121765) (lf 3342685) (lf 12148121765) (lf 12148121765)) (lf 95509714830349899919622172) (lf 423386749323591702) (lf 131407411962027))))) (node (node (node (node (node (lf 548899) (lf 1071986469458493610) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 3228009) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 122610110881991)) (node (node (lf 1695919) (lf 131407411994799) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 141300197728433) (lf 105181121531399715726917660)) (node (node (lf 31337759301653) (lf 1153058410315186392) (lf 31337759301653) (lf 31337759301653)) (node (lf 3691405331) (lf 117659824472116) (lf 3691405331) (lf 3691405331)) (lf 14564253833) (lf 141302345474257)) (node (node (lf 10805829783) (lf 3277077) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558553) (lf 136354072559706) (lf 35737953558553) (lf 35737953558553)) (lf 4058707078566841499718) (lf 56631493189671))) (node (node (node (lf 565253) (lf 68727060930637) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 196613) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401632412) (lf 66526963769429)) (node (node (lf 1812127763) (lf 132507192107241) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 196625) (lf 12685025453) (lf 12685025453)) (lf 6644359235) (lf 53332690034767)) (node (node (lf 50031738740763) (lf 139104127525053) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579221) (lf 126456051843126) (lf 31339638579221) (lf 31339638579221)) (lf 58829979623499) (lf 7181492323)) (node (node (lf 53330676293661) (lf 3195173) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711622837) (lf 138553901154406) (lf 16711622837) (lf 16711622837)) (lf 12396716465226540220432) (lf 9076843046387410583718))) (node (node (node (lf 368657) (lf 132507057823949) (lf 368657) (lf 368657)) (node (lf 12416589961) (lf 15033171973) (lf 12416589961) (lf 12416589961)) (lf 4228309023) (lf 122610379350227)) (node (node (lf 46730922074131) (lf 9445818463007429755056) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 15033171985) (lf 12819243183) (lf 12819243183)) (lf 11953868503918561476612) (lf 123710025195727)) (node (node (lf 981886983952629915) (lf 1157563659344281824) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571364) (lf 12885590080) (lf 846777897163571364) (lf 846777897163571364)) (lf 981897982156300482) (lf 1876069)) (node (node (lf 6644080675) (lf 3309873) (lf 6644080675) (lf 6644080675)) (lf 105015911276715) (lf 6107619411) (lf 16175145191))) (node (node (node (lf 918828892453732484) (lf 7584211047) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 1105937) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738221944865) (lf 53332555817045)) (node (node (lf 47830836387863) (lf 16577781943) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 12482723864) (lf 132503030849709) (lf 132503030849709)) (lf 14430101703) (lf 436900847076180048)) (node (node (lf 14832345243) (lf 3227913) (lf 14832345243) (lf 14832345243)) (node (lf 105015777091735) (lf 16107044948) (lf 105015777091735) (lf 105015777091735)) (lf 14832738507) (lf 128108474425509)) (node (node (lf 8338730055520019054755) (lf 3342663) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860085) (lf 51133264076869) (lf 59930565173323)))) (node (node (node (node (lf 1597573) (lf 62129722712165) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 3309933) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021037) (lf 8191327264458147414166)) (node (node (lf 270353) (lf 1080995317645164718) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 15301640199) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 123709890977949)) (node (node (lf 48932092846103) (lf 9445854497302006923448) (lf 48932092846103) (lf 48932092846103)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (lf 15638143173) (lf 141302345375905)) (node (node (lf 12819095707) (lf 3227927) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023605) (lf 128657893703776) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 468430992672604198))) (node (node (node (lf 1613957) (lf 110016382146554406048989228) (lf 1613957) (lf 1613957)) (node (lf 11208532105) (lf 12214255621) (lf 11208532105) (lf 11208532105)) (lf 35738356244535) (lf 15101272279)) (node (node (lf 10134659219) (lf 141303419363561) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 12214255633) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 6510338135)) (node (node (lf 87421711769747) (lf 139104060407996) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286629) (lf 138550679928886) (lf 33538930286629) (lf 33538930286629)) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 87046201075363972919820304) (lf 3162407) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 33539064487963) (lf 136355548954736) (lf 33539064487963) (lf 33539064487963)) (lf 16174948559) (lf 62129454243941))) (node (node (node (lf 630813) (lf 139104127590605) (lf 630813) (lf 630813)) (node (lf 1044931881714614408) (lf 15435874309) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 106115691372719) (lf 121510733439131)) (node (node (lf 46732801155093) (lf 6577340466) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 15435874321) (lf 16040452267) (lf 16040452267)) (lf 125907840311491) (lf 122610245099727)) (node (node (lf 4093878299) (lf 1157561459784024256) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 125357211287616) (lf 846777897163456660) (lf 846777897163456660)) (lf 1679437) (lf 59930162520101)) (node (node (lf 3422904355) (lf 3178809) (lf 3422904355) (lf 3422904355)) (lf 855787295844221098) (lf 6107586579) (lf 1908967))) (node (node (node (lf 385055) (lf 7449960551) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 12080021511) (lf 102815948431523) (lf 102815948431523)) (lf 292768064398032928) (lf 68725718605909)) (node (node (lf 84022336846697872777953286) (lf 8121024600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460909) (lf 14630469656) (lf 12953460909) (lf 12953460909)) (lf 127007486173379) (lf 436899747296051232)) (node (node (lf 12684861589) (lf 3244301) (lf 12684861589) (lf 12684861589)) (node (lf 100617327796375) (lf 123159664394326) (lf 100617327796375) (lf 100617327796375)) (lf 15906513101) (lf 128108474179749)) (node (node (lf 10773132750418740527108) (lf 3260747) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 35738221977629) (lf 414379549934633028) (lf 495455339819909162)))) (node (node (node (node (lf 1335443) (lf 68726792478821) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 3187075) (lf 12282290339) (lf 12282290339)) (lf 139101174472885) (lf 9076798001593970114710)) (node (node (lf 1319057) (lf 62129722695761) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 15704342535) (lf 4094009381) (lf 4094009381)) (lf 9445602264933327044768) (lf 139103322218653)) (node (node (lf 3246879176145877778452) (lf 8389492828) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12550856883) (lf 138550545711156) (lf 12550856883) (lf 12550856883)) (lf 14564335753) (lf 9445746397716005126304)) (node (node (lf 14966841503) (lf 3244315) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719541) (lf 126459138850916) (lf 106115288719541) (lf 106115288719541)) (lf 14966972615) (lf 131407277777063))) (node (node (node (lf 581639) (lf 132507057873101) (lf 581639) (lf 581639)) (node (lf 15637815463) (lf 12885426181) (lf 15637815463) (lf 15637815463)) (lf 35738356211743) (lf 136354476007638)) (node (node (lf 10403111059) (lf 141303419347177) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 12885426193) (lf 3288719399) (lf 3288719399)) (lf 14161600707) (lf 52232909938767)) (node (node (lf 120407060603027) (lf 141304224751809) (lf 120407060603027) (lf 120407060603027)) (node (lf 252230719546621972) (lf 119859250413626) (lf 252230719546621972) (lf 252230719546621972)) (lf 129206509478091) (lf 15369789635)) (node (node (lf 123708011454621) (lf 3162411) (lf 123708011454621) (lf 123708011454621)) (lf 279256166205571098) (lf 132506252353741) (lf 1621361843598311524))) (node (node (node (lf 1417361) (lf 8855504637150434525356) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 16107044869) (lf 1400875) (lf 1400875)) (lf 864796144299327662) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 1859795) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 16107044881) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834057990211) (lf 1008928926708908190)) (node (node (lf 6241394717) (lf 3219847) (lf 6241394717) (lf 6241394717)) (node (lf 279253966913945638) (lf 136352327729216) (lf 279253966913945638) (lf 279253966913945638)) (lf 5436448837) (lf 57731139018789)) (node (node (lf 11476967587) (lf 3350935) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 14698569923) (lf 16712016101))) (node (node (node (lf 1302673) (lf 7449927759) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 12482723847) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744829) (lf 53332555767885)) (node (node (lf 118208171532435) (lf 66527433523256) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855301943827497320592) (lf 15704342552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14027382981) (lf 123710025179345)) (node (node (lf 1302559) (lf 3162383) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8707854109071898132676) (lf 1044961022799544484)) (node (node (lf 15369281699) (lf 3211601) (lf 15369281699) (lf 15369281699)) (lf 68723570810925) (lf 414379549934518292) (lf 131407546245291)))) (node (node (node (node (lf 1089541) (lf 68726792478765) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 1106053) (lf 15503646887) (lf 15503646887)) (lf 139100905971869) (lf 48934106603545)) (node (node (lf 1543675923) (lf 508967238281003056) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 16643981319) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 1135028616763637916)) (node (node (lf 1269787) (lf 68726725247036) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 117659958689846) (lf 12550824083) (lf 12550824083)) (lf 1044953874094915720) (lf 6913040483)) (node (node (lf 53328528793625) (lf 3211553) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184567) (lf 138553766936676) (lf 136902151184567) (lf 136902151184567)) (lf 1712209) (lf 131407143297191))) (node (node (node (lf 1630343) (lf 130307900350637) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 14362001413) (lf 11879620745) (lf 11879620745)) (lf 4228341815) (lf 423388948615282762)) (node (node (lf 14161240211) (lf 9445818464107210014896) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 14362001425) (lf 4228243495) (lf 4228243495)) (lf 8338874188302428700867) (lf 6376087583)) (node (node (lf 120409073901723) (lf 141303956250849) (lf 120409073901723) (lf 120409073901723)) (node (lf 99517816152213) (lf 128655343566906) (lf 99517816152213) (lf 99517816152213)) (lf 120410416439491) (lf 15504007331)) (node (node (lf 1008911880453062800) (lf 3309867) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 105016045559963) (lf 5839167571) (lf 136904835916005))) (node (node (node (lf 1679493) (lf 1957999) (lf 1679493) (lf 1679493)) (node (lf 58827026554915) (lf 16912449541) (lf 58827026554915) (lf 58827026554915)) (lf 860289795624386718) (lf 999920078253801626)) (node (node (lf 1237015) (lf 16712130791) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 16912449553) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12027736546106338197510) (lf 53332690051105)) (node (node (lf 3394471143134332141588) (lf 3326211) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 279253416822489110) (lf 15033172052) (lf 279253416822489110) (lf 279253416822489110)) (lf 7315497029) (lf 468429893160960036)) (node (node (lf 12013854883) (lf 3342661) (lf 12013854883) (lf 12013854883)) (lf 35738222026781) (lf 48933972369429) (lf 16712081641))) (node (node (node (lf 1433735) (lf 132507192090799) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 688135) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744801) (lf 68725987057693)) (node (node (lf 963857191810515078) (lf 136905775325369) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557187619) (lf 100067638165556) (lf 3557187619) (lf 3557187619)) (lf 14564335815) (lf 123710025113761)) (node (node (lf 2080595991) (lf 3293455) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 57731273482311)) (node (node (lf 15369347237) (lf 3318163) (lf 15369347237) (lf 15369347237)) (lf 95509714816837451367415836) (lf 396364601467912214) (lf 131407411765419))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1062978719843958954) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724199971) (lf 3309929) (lf 30239724199971) (lf 30239724199971)) (lf 103916399665325) (lf 122610110881943)) (node (node (lf 927837191354318982) (lf 1080995317913796814) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 14630838362) (lf 3288703019) (lf 3288703019)) (lf 141300197728417) (lf 105181121517887267174711324)) (node (node (lf 48929945346069) (lf 1153058410315186360) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959840803) (lf 119858847760436) (lf 3959840803) (lf 3959840803)) (lf 14564335813) (lf 123709890896033)) (node (node (lf 12819112095) (lf 3326229) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023607) (lf 138553095848026) (lf 66524816023607) (lf 66524816023607)) (lf 14027448523) (lf 495453140528414790))) (node (node (node (lf 1122437) (lf 68727060930605) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 1089560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298010295745849426076) (lf 53332287332377)) (node (node (lf 3422740499) (lf 141303419363565) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 1187864) (lf 15906250925) (lf 15906250925)) (lf 6644392003) (lf 6510338139)) (node (node (lf 50031738707987) (lf 140754468831452) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 128655075131446) (lf 33538661834789) (lf 33538661834789)) (lf 58829174300739) (lf 6913024067)) (node (node (lf 53330676293657) (lf 3227941) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711688377) (lf 131957099724906) (lf 16711688377) (lf 16711688377)) (lf 14027448525) (lf 9076870068535266164902))) (node (node (node (lf 630801) (lf 132507057823917) (lf 630801) (lf 630801)) (node (lf 15637881009) (lf 15033475168) (lf 15637881009) (lf 15637881009)) (lf 106115691405495) (lf 122610379350219)) (node (node (lf 46732801122323) (lf 811091) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 15033573472) (lf 16040468655) (lf 16040468655)) (lf 11953940561512599404548) (lf 123710025195679)) (node (node (lf 1286173) (lf 1157563659344281792) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 117660629778496) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053955576194228418) (lf 57731139264581)) (node (node (lf 2886000675) (lf 3326257) (lf 2886000675) (lf 2886000675)) (lf 105015911276699) (lf 5839151171) (lf 16175145191))) (node (node (node (lf 253969) (lf 62129856897071) (lf 253969) (lf 253969)) (node (lf 10994736881380318609451) (lf 1187975) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 292768064666533936) (lf 68725987057755)) (node (node (lf 47832447000599) (lf 16577650871) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460911) (lf 12885426200) (lf 12953460911) (lf 12953460911)) (lf 15503843527) (lf 436900847076180000)) (node (node (lf 10805813397) (lf 3326217) (lf 10805813397) (lf 10805813397)) (node (lf 135802505339063) (lf 16643981396) (lf 135802505339063) (lf 135802505339063)) (lf 15906480331) (lf 130307497681093)) (node (node (lf 1351717) (lf 3162443) (lf 1351717) (lf 1351717)) (lf 68723570860077) (lf 51133264076821) (lf 59930565173291)))) (node (node (node (node (lf 1204359) (lf 68727060930667) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 3342701) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 139100906021021) (lf 9076798002144061571222)) (node (node (lf 401425) (lf 1076488969238724782) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 15301927012) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 139103053766861)) (node (node (lf 31338296188949) (lf 1153058409375531192) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550840499) (lf 128654940913716) (lf 12550840499) (lf 12550840499)) (lf 14564237449) (lf 9445746397716005191888)) (node (node (lf 14966579355) (lf 3277079) (lf 14966579355) (lf 14966579355)) (node (lf 66524279119897) (lf 131956428636256) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 495453140528185382))) (node (node (node (lf 73735) (lf 110016824881924623227781164) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 12214902838) (lf 15637733541) (lf 15637733541)) (lf 35738356244527) (lf 136904298930391)) (node (node (lf 10403094675) (lf 132507192074417) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 12215001142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161584323) (lf 53332690001951)) (node (node (lf 102815008792731) (lf 1153060608667254972) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286613) (lf 105565599039546) (lf 33538930286613) (lf 33538930286613)) (lf 12175328513094859710530) (lf 106993846205060452603936802)) (node (node (lf 106113677910173) (lf 3211559) (lf 106113677910173) (lf 106113677910173)) (node (lf 2287666513556575436826) (lf 138554572243056) (lf 2287666513556575436826) (lf 2287666513556575436826)) (lf 132506252353743) (lf 66527500755045))) (node (node (node (lf 630829) (lf 139104127590573) (lf 630829) (lf 630829)) (node (lf 1044936279761125512) (lf 15436128358) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 106115691372703) (lf 121510733373595)) (node (node (lf 46732801187861) (lf 2023651) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 15436226662) (lf 12819226791) (lf 12819226791)) (lf 15369609413) (lf 122610245099679)) (node (node (lf 6241361947) (lf 3162371) (lf 6241361947) (lf 6241361947)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 55531981545509)) (node (node (lf 6644129827) (lf 3211577) (lf 6644129827) (lf 6644129827)) (lf 855787295844221082) (lf 14698602707) (lf 136905372803301))) (node (node (node (lf 647199) (lf 61030076833871) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 12080701492) (lf 129204227498147) (lf 129204227498147)) (lf 292766964886405152) (lf 51133398294557)) (node (node (lf 84023517438318590189256710) (lf 8121024568) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686381) (lf 15033171992) (lf 16174686381) (lf 16174686381)) (lf 127008023044291) (lf 123710025212121)) (node (node (lf 14832345237) (lf 3260685) (lf 14832345237) (lf 14832345237)) (node (lf 105015642742935) (lf 125358687682646) (lf 105015642742935) (lf 105015642742935)) (lf 14832738501) (lf 130307497435301)) (node (node (lf 10773348923200854310916) (lf 3293515) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 68723839311925) (lf 414379549934632980) (lf 486447590205374506)))) (node (node (node (node (lf 1597587) (lf 59930565189709) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 3219847) (lf 15503515811) (lf 15503515811)) (lf 139101174472877) (lf 1777753)) (node (node (lf 1450129) (lf 62129722695729) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 15704580202) (lf 7315234853) (lf 7315234853)) (lf 9445602263833815416992) (lf 1135030266232520908)) (node (node (lf 3246879172297385738248) (lf 8389492796) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 12282388643) (lf 102266795671606) (lf 12282388643) (lf 12282388643)) (lf 1044953874766020804) (lf 9445746397715736690848)) (node (node (lf 8191210140627843104918) (lf 3277083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416639157) (lf 128658162139236) (lf 12416639157) (lf 12416639157)) (lf 16040714439) (lf 131407143526599))) (node (node (node (lf 1122439) (lf 132507057873069) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 12885991488) (lf 12416508041) (lf 12416508041)) (lf 4362592311) (lf 1794139)) (node (node (lf 12013723795) (lf 141303419347153) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 12886089792) (lf 4228259887) (lf 4228259887)) (lf 15235342531) (lf 6376087639)) (node (node (lf 120409073885339) (lf 141304224686305) (lf 120409073885339) (lf 120409073885339)) (node (lf 270245118056103956) (lf 123157785346106) (lf 270245118056103956) (lf 270245118056103956)) (lf 120410282221763) (lf 15369789603)) (node (node (lf 864779649745649808) (lf 3195179) (lf 864779649745649808) (lf 864779649745649808)) (lf 270248416591036442) (lf 16175079633) (lf 1621361844068098150))) (node (node (node (lf 1679505) (lf 9298240007368015970476) (lf 1679505) (lf 1679505)) (node (lf 32438747504683) (lf 16107217008) (lf 32438747504683) (lf 32438747504683)) (lf 864796144299327646) (lf 120410684874907)) (node (node (lf 85771907383428) (lf 1859763) (lf 85771907383428) (lf 85771907383428)) (node (lf 1450033) (lf 16107315312) (lf 1450033) (lf 1450033)) (lf 56630687883331) (lf 1008928926440472734)) (node (node (lf 4093878293) (lf 3227907) (lf 4093878293) (lf 4093878293)) (node (lf 279253966913945622) (lf 138551351017536) (lf 279253966913945622) (lf 279253966913945622)) (lf 6241787981) (lf 59930162274341)) (node (node (lf 12013838499) (lf 3178821) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 14698569875) (lf 16712016101))) (node (node (node (lf 1433745) (lf 7449927727) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 12483354682) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389089) (lf 68725987057749)) (node (node (lf 118209782145171) (lf 141303956300009) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466419) (lf 16107044888) (lf 1466419) (lf 1466419)) (lf 14564253893) (lf 141302345490649)) (node (node (lf 2214846491) (lf 3211535) (lf 2214846491) (lf 2214846491)) (node (lf 9076626847213796245654) (lf 136353804124246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1695823) (lf 1062975421309026468)) (node (node (lf 125905692565667) (lf 3342673) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 1761367) (lf 130307900334251)))) (node (node (node (node (lf 73733) (lf 68727060930661) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 1187845) (lf 100617059360931) (lf 100617059360931)) (lf 7084401006900703232156) (lf 66526963769431)) (node (node (lf 1812111379) (lf 508967238280806448) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 1135030266232406172)) (node (node (lf 32437673631771) (lf 141304224653533) (lf 32437673631771) (lf 32437673631771)) (node (lf 6863008549520194945170) (lf 119858981978166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1044953874766020744) (lf 7181475939)) (node (node (lf 53330676293663) (lf 3244321) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711622839) (lf 128658296356966) (lf 16711622839) (lf 16711622839)) (lf 62128917192783) (lf 9076870068535266394310))) (node (node (node (lf 1122313) (lf 139104127639757) (lf 1122313) (lf 1122313)) (node (lf 15637815461) (lf 14362386518) (lf 15637815461) (lf 15637815461)) (lf 4228341807) (lf 423388948615282714)) (node (node (lf 7748434236364146507923) (lf 8892402629997261095088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4058562945784431853606) (lf 14362484822) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1613893) (lf 6376054863)) (node (node (lf 120409073868947) (lf 141303956250817) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 131953878499386) (lf 103916265447589) (lf 103916265447589)) (lf 129206509461699) (lf 15772442819)) (node (node (lf 1335331) (lf 3178801) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 6107603027) (lf 15638257893))) (node (node (node (lf 1417373) (lf 62129856929895) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 16912523388) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 990912328639266970)) (node (node (lf 30238247673875) (lf 16712130775) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124826914795126800) (lf 16912621692) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 13893165251) (lf 53332555800657)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (node (lf 101717107957927) (lf 15301640276) (lf 101717107957927) (lf 101717107957927)) (lf 7315628109) (lf 486444291670442020)) (node (node (lf 15235080355) (lf 3162439) (lf 15235080355) (lf 15235080355)) (lf 68723839311931) (lf 51132995625029) (lf 1974505))) (node (node (node (lf 1695879) (lf 132507192058063) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 1106004) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171377) (lf 68725718556749)) (node (node (lf 963870385950048390) (lf 141303956185305) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187603) (lf 102266661453876) (lf 3557187603) (lf 3557187603)) (lf 15638077639) (lf 141302345490593)) (node (node (lf 4228112411) (lf 3326223) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558581) (lf 126458467762266) (lf 35737953558581) (lf 35737953558581)) (lf 5302214727) (lf 57731273482279)) (node (node (lf 15369412773) (lf 3309923) (lf 15369412773) (lf 15369412773)) (lf 106115557187765) (lf 423386749323493398) (lf 129207851638955))))))
set_option maxRecDepth 524288 in
private def p2473924 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a6a9c4d30f51354610283549a9f294440a8a489a9b0aa40324d4b8e3608143d04d49925624a41a3816f17d9351e39c879e9a8b08141bb4d4392421dca6a0c677122934fe405889e99ab042c5124cab995628b2086c7e1121d042e0858cd5021934f64678d3183fe34263e9877299471ccc46d497f827e02fa086c10b021a29644bf8c81871e23c24bfc10d14b225fc5168d31146a03745148a3d11ce328c50f8a19089e1134043830d072a0ddc085821d149a34246404d3b83fe34e63e9873310621dca684c4751a1134de1ef83b29a63043452c83911a6132761d08c9c9a6b0b9c2464cb7804a008465b4d33861e0ffc1a24d31821623c2697c3a105e612324bfc10d14b2042c1c488f092bf01cc4af897e9a5b23844844d1387ca0eca67eca4d18fa2922086c10d02163352679c39d1a25334e46b88029993173c67e410d947a0434318837d11be334a086ca3d0c6228f40868a3511be33ca086ca3d0c6228f408580dd1472237c0868cc9148933fe1cc890a999300940108cfe821b008400f81a70235042e0858cc9021934ae09f83d4821b043452c8629147134a642280649a4f10544954cad873a334a086c10d145a32b451e4d25862a0e7c1ba4cad91be32b2691c2cf08b132b630b8c79873e334a086ca3d021a31e46568a2898f3237c30b8025004632143d587d70f96292463c8a4c9a43202c48b4c81990223b268fc8491189320650f801d0f561ec43d78c8114aa2924208841308e216b40328d1d908a231268dc84919f134664328d178e3a1e1a68ac71d0f19344e4708c949a231c7443287ad0f11335e2238cd69a1f08743d04cc981ce28b406e80230042185c3118621021a296452288e11a2225044998d0f146a29742158cc519913446470839f1211343e4a08933146a297423483ef194a28a2686c7311a1713a43cf4d0991da32063d587af1901341e16780869a0b0e644844d0387462422680c62d0c1d33fe2f88c5f0b76290467ec6c30c1d33ee46f8c9499f3212c0324cf791be33d61d3890899e71f841d3890a99e321b43c84cef86020d52676c8df19d71f844824ce9937e264650a899099cf065422d4ce58cc6196a4c9ca171325338e18a8405079d33863d68c4c99bf150c32f4cdd87ae0ce266dc6c50a82197266cc40b079d335e18a8374999333245144cd599a228e2669c7e1121533460128021198d333e3198908999b07fc665c7d90ee533261f78338998f16f42f84cc591c20c341cc837499870f7c48c4cc18d9a15043304cbf909e019265ec4e10c2132ee3e58cb9874e241a65bc6770be932d646f862f1282241262fc0250042317a659c3a3120d32c63188904995f18c46424cad80460084655c2f9066932a61d38ca78fc23222652c7e11909328e186839506e932863678614993f07fc1a24c9d85e6125a64dc5430cc132662718be8992f24d464ac7e1120d324e1798250992318bc62b4c8f882e0192646c30d072e0dda645c9351211322646f8c878c62242a642c3a51215320e392886d0f0d32066408a4898fb1c7463e4c81943200740ff834511ae0c4c188877518ff132c00d4c7d804a008c3ae4c7b8cce246263cc71d0eb931de18c8317003526c650989b098eb24d4639c39d120d31c60118021066931be3de890498db20e4494458389b217e42c1878698d7134c2fc4c698746319e49f890698cb13a43d249e39426278a631c72511991ad62e286b509b217e2630c39518b5317e2df85f098bb16fc51c4c5b882a125a62cc30d11c20e641bb4c57927a241262ac8e309d21f2431887a511aa18424ddc997142226ea629c2fb07ca0cc2628c7270b8e2332627c56f00c9313638e875a989716fc4664c218aca3082624c2f9066611a40818356988f0acc1314c45893a153c29684c71887279c50a89d698831dd43b98571108e0192617c597185d30fe13c8808987b1c7c40687ea9877085c3e587a4987321fc0434c3791ba236a61ac71f102a1fa2619c81517c930c62c98c2f85a6021a616c73d003530ae09b813f027a30ac00d826d04e601942998086985704dc09e85370a7a0194134808698531c7c3f84c278ace0a840324c2584e60f52611c5670cbd30862b38926983f23641e0865a983b09a41e84c1b8e6e236a60cc0eb01d2305260bcaef019a2c2260ac20b041a2f765ee8006982703042f74c11827e196a607c4c10eb1303607383569817166432c4c098f5624125f9c00703d62fca603c5d70baa006a602c68f00c9300e2078bec98030c6c18e801a97ff200c40482ad0ace01924bbc97712d701444aac95512d52ff642f878897f7253c0034bf98e7e150c4034bf78e7e1d0400d4bf5800e2fce028894f142a25a25f8c7b30eb52fbe4f38a1513e52fb6420883f00c92fae18783ff079d2fa646b88d3179d2f9e40f8be587de245a5f1c4e90c152f8626f8bdf8a7a12f25eec07312a6285c4bb4bdb92ee01ca5ecc4b1095a20025ebc5d10ba6006a5eac2170f492f4e3d888ee97a313a45e7c21d0f492f363d988ee97972ecc4784bc983e60d225e3c38711e12f163d888ec978707fc3ba4bc1961a1ec45884bbf871a2c625decb610f622d925ddc383070e2c025dccbb717362e8c3d68bac976f2edc5ca87b117312ede3d787b317412ece5d98bb5976a2d6430f8b5c976b189430d8b6c97672d9c5bb86191721) (ReplayFast.packedGroup 6 0x22447388aaf11ce3a3456d86251d223a244458e7b11da2b3c3d58d0c9d2334147318c5b158e198c7388aaf15763a3456d862515963a3e3d988ec9d1b239c3188c789d170e7c4854e8980ee015441c8733100e236c18a831704f539c655d86a11ce13a1e40587589d0b13a45674e719ce22b6c3128e8391e20e245534e719ce23a065678e7f8132024c27487c90c62147a738ce711cf6329c56d4e7d8fc2321a73dc625178939c61be8e71155639ec5e98ada9cf70e8c5538ab71cf3189c73bc1a70dcd39c61be809701260be45e98adb11be1f843188905126a2adc6ee8e53840a093455381e71c7f033419a4c5b9a0a2aec33186ef0de61b0c56185bf18b62b6c46f8909120a39c41d28aab0faa38fc5678acb0e3a1eac7294e7585f22332729c8650132024c55380cd0be6394c3c34e7390ca1e22738c8df1cdf1f244824c5b8cc62aec68286c3158616fc62d8aab154e39b63148db098b72aec3798e631cda2abc7338097012a0df41c38c5b156d39b66308e6b956e2a9c734c6291c39399e4788629154d39960298a2301ee035a630c097012a3182731cd0500ae014c34f86c30d39341603c80750dae1bbc6824e5995762afc56386190b7a2a9c6da8aab061a3962730c015002e1d0a720c7ab1c81397e04c809300f2299c02b8a2309e6134428d4c2d94ce288c39d8c2c9cbb0e445534d059576341456d8aa7157e186c04b809311da23c43d5837d071e2aac6dc8253159e07fc7048aca9cb703047144e599c862aba72bc3d71231341655f8abb0d42198c72886f3154e34145558e558c3a36ca682c5bd1a0a2abc5538e4f81ce393a729c4bf09a61462728c07900ea1b5a727c61d0bf539363d585209c97186c7244d0591c23412724c5bd0bf5391e06080cd068e2aaa722c0bd0285390e07385fa9b532b4c720878b0e3e38e456b8da90eb539063c58ad31c7238fe3ed8ad69c6f16f42f64dad8f162b4c38f8e3f1b5a1f6c71b4e3f8f5636b271ec09701260e7c6cb4dad8c662b1c55d86170d5a36b271dc5d7028136b62de8099012636b25fdcbfb0bf138e638f8e349c6f2b5c71ac80d0eb538ce1cf83769b5320546d4893115bd38c628d84bf0be138be1eb892c9c5b0e944834e2b8d5a1b92714c5bd0bdd36e604b809306fa0e246dc4e2784461ea2712c2230f49388604c80931c41388e345892a9c431eac28d4e1f8b7e17ba70ec39111e1386e2a386609c331d0c46d4e178a8e197a70ac5bd0cee17ba709c2f91bb9384604b809500ee01d4483849511c21172707c30106ad383604b80931c170e7c1294e098f5e23b2703c7ab11d938161be88f09c07171c4a84e0181ce37fe21683569bfb0c345574dfb926e249a6fcc80b125937de0d3843108d137d62e085c317e937ce1888313003537c638f881709861d626f7c05314460d141a6831301ad37b63e18931120d36a604c8097101620346d44deb902a245a6f4c43706ad379e18088cc9ba70bdc466478b83ce2b4c38f809701261e2c5678dd315b61f2c1268253043a0e945578aab05f218c455f88cd0b7a2aea6f2c4d30a35377621b83549ba71e2c56781e715a6025c0498dd31bba094c1be8de38c2e23c26f0c9210799377e38f880d0f661d626eec71f0f561f1c3ac880d15ad376e0d080c90229376600389af12a7285c4a94dd58132024c3e684e90a3525de4bb80729ba7185c3aa88ec9b93216445f478b95a61c7c3c58ad7101a1eb40f386170eb2374c25f877b0132025c049807900ee299c31887e1049a094c28d839f1b91373e17c83568f17079c30b8dcf0f1637544818dd29baf1fc43f585530a59375630b80970126094c47f8dd391da2b6a6d2c3a504a51e2e3bd8099012e01e403b8dcf0f16202c6d24dd181920cca6e7c1e70c2e025c04987ab0f5e1d541298adb074a18c45558abb157e2a9c6e6c0cd198d1e2e0f38ad30e3e1d6425f878a9b9721b43c4478b8132025c04987df1186093428d885d040a134c3c54dc9844e00642794dc7840a1e226e2c38d05f60f641984dc38b7a370635685f89b7f25a40284dbd8132025c3d587b31b5136ee45f8ad69b7309446dbc21d155d36d630b8631157e2a9c6d9c5bd1b6303342f74daf8c2e23b26d6c5f90be22fee26984bf0a3525464a88bfa9b570df41eb8497156d36a64628ad69b4f0fbc48c4da5911e23026d1c0cd066533062e78cc09b43096c130863f0c7a048c093852b0a4a2fd26cfc71f1b3b20543ac49e7942a279a211c4ad0ac61342210c42300be10826cdc71d0e3e2e8c43c8ba89a3b16d468e4d99816e03ea6cbc21d04a1323e20c8c8e9b2b15b42b487709b27173c34e4d91910208843d04d8f87360dca6c4cd891b1b1a4c42689269b1332fc6c44d8b836a1a543894d89924e24a434a8c8e9ab713c46ad4d878ae6019434a88589b0b18c43198b6c9b0715bc2684d819102230a6bfcb6f0f5a2dc26bbcd73109a213c6bb4d7d949e292c6bdc7310ee935e66b9884b109235de60280651aeb10644954d73924e24a420b8c049ae3173c33086590c2a02d434881409adf06140c88492980b1a446024d6d8b26161c4614d6b882a0d1a6b4c4e70f3d30e64408c3899f305ac2b98cf89acf0bcc2474d6589961dd26b1c2e91185358646282c71175357e10a83769abb139c6adc87f0f3d356640587709aaf186c6684d558d46)) (q (ReplayFast.packedGroup 6 0x198c46d8db50a86198478683cb123e24143568e589b6b2aec511805709a237cc5558099012636d42904df39446299c6f94d7186763c5a616cbf70f920cec563873906da198c6168adf10722aec3b885bd0c323ada616c33b00a6015c488869e86771f245fb87391d6a237462d8099012a024c51180570cc61a2c56f86330a3e1484271871709a2250455b890b1446299c48a8da710162aac19d877297ef1f245fb88dd06da198c4828c2d127a24fc5638ab70d5a2a9c3108e7699eb3abc56b4c2d95a62fdc6168adf15ae203c63bc663122930b61b68eb50132024c3458ac7157616f430c86ad1dd52fde46e836d185a235c3988acb17ee33d455d8dad18ee2aec49189031c8e2a9a67ac05719e92fde616873117ed30b602b8c2d19eb014c319869e985b23741b685f71d6a288c02b86630d162b1c6168ec9159636a43568e5911b617542688e211d6a1a2c563836d0d5a2aec2de861718d530b61b68eb5157630b42de868b158e185c46e807700f2222c3568c6b0f3d0cee19d81f9180f301c46d4c77920e36b41d28aab019a2a9a616c7bd17ef3904565436d957e0db456d86311d6a2afc2e78c5b06da2b6c46f860b09a6183c5118a6719ea03dc63b88db0e362fdc5698c2d1ae22b3c482886d0f561e1a6b8cabf18b60db456d88df1d6a173c3078cf501ee3c643058c7711b61a2c5638abb154e189c73280dd124624d455b81a71dde0d941a38e4715560e2c08a4c779ae23c8463b4eef80ea014c5118a6700f2015c46b8f091e2a0f340a04cf598b63ad455f836d15b63c642e788df0c16134c307807700ea299c5578cf5156e116c21b8f1d124624c456b8eef12161eac6cc88db0e361e4c7878787159d3c8625986609ddf2abc06e837d06ae2abc1808eef15653c765578c5b1d6a2afc2e7836d15b6237c78c860f19ea2adc21b890906fa2abc03a8a6701f6037403c8057016e02d478e8e0f156533d649a8cf49e333c641b68adb157e014c02b862f0d3d3c5678a88da9e3f24fc6814f1d9d620f5446d8f1b8ffe198278ccc5b157e0db456d88df1d6a173c56f8099012a014c02b86630d3e1c5c49e894115ae2adc6d38aab1d5e24546618ad3103e2acc7698aca9e2f014c02b869e9e2b2fdc25b8e1a98c3242448587db12950db655f805300ae318434f8c5b013202547828abb06da2b5c4a18e6a9e272a9c3148aba9e1301dc02a8a2314ce3c22782c62d0e2d3c0e399877098c32aec55f836d15ae2a9c63089391df739a455b4c619d6a1a2c5638abb0c4a31844784ead802e02d470d436d9d6a2aec781868b158e0db44718f0486db3bec30b8abb1d6a3c0c3458ac71d5a0db2788c7ff07a93ab64768e7b0f663ab2787c86510c22b3c39c8ad29e13078c5fb827c86db3ad42e78f0911b6316c75a85cf0c2a0db403a8a671b313c262748f089e1b01d40298f0b81760502784ceb51e061a2c5638f0515753c1e42f878686db3ad4781868b158e2aec1b68f059cf62b3a63bca2314ce31da6b8c07500a60c5418c814086db316c4738eb50b9e3c0c274861501ee30b444880751446299c1b688db11ce173c30a80f7062a0c5c6b8854300350db603b807911b60db444587a89e073bec02980570c5a1a7a780c7311df93bfe471801709de03ec30a4efd861a236a77dce85154e2aec77cc62911d93bde31588ec9deb0c5446d4ef39d6a1a2c5638ef19d262aea777c07514ce3bb607d8d991d9f02d41e74eb598b6026404a805300ae3ad455d86990d3a1c5c767893b1cd62b6a775c5f909a6147a774cab71cbb39744774ee7863e236a772c099012e217443688c110662b4a771c2f90b8a3b8638e88cc9cdf23747374edf959e3b763d68d189db723743e4890a9db3245476bc099012e202c40a88bf10f22b4a76ac2170f413b4e1878ca29da31ef43d04e858132024c3d587b11d0a147a767c9330e2d3b363df87709d970c4c46d4ec99086026404b89310f9e2312763c73103fe1f043ba4eb7897e17b275aceb51d6e18cc56d45d9802a00642ec4ec587b20bec1994ec38fa22312760c3d712513afe38f875a9d7b0d5c60c835492f325e40394eb78c2e3adc4784ebb8f761dc275bceb50e063adc75ccaa718c30e441c4838f156e2abc6308aaa9d6f0df475a87030cc62b7c74f8aa707222ada75ac05300ae1a62759c43d1c1d3ab67568ace9d63005c09f8e1a9d5f203c48a43cb91b2150c5fc83cb0cc13ab63988aca9d57079c3ad4ea98b8a390a753c3bf100d3a9640f89149d4722344004ea1861e0f3a74fc097012a395c24b4e9d90162452726c0990126393274dc3e512313a663158aa69d2f242c1ce894a9d2b217c39287869d230be41984e63823a18fa6dbc315079934363158e1c9a0b398446d4c5b9cc6341455d805700a6316c56386991a1a2b5c6db8e910f563a4c3ed8ada9d2718944764e919066026404b80931d2221e44628acf126224e456d8ab70c4a23c4704837d071a2b2c55581ff04a536de2e78db69d23026404b88c3123e22fa744c099012e24c43e188c29b6f36dc56d8e83926239c63ed8dfd91be32c26dbc0970126189447688f10f560df46fe8acb0f5e2b3c1288e831b6d37f604c809700f201dc42188c5117e24e44478ab711c61cc41c6838711b637f45554d0d80ae014c62d86990c8e34142e78ac71cc62aec331807900ee) (ReplayFast.packedGroup 6 0x17dc7b482e705da12147c38b5f1f563e8c6034fa783ba076c1e64fa39ede2c0c3ec82f316ca0b5c4a0890b16ba2ba47d18fa7047a3eb628787749f57235c39987371f5309f41e64fa78c2e1f6455c8a3914fa093c0f38f8b16c21cc43d087a510ba13dc6ac889c9f170e0407386ad05f20cd41ac83570bfe3144061844509b230527c3cf69046a2c6c7ab85f71f16301c1798b6505ae24d45b48e73103e2d845748fa3113a21744308f870f413e8e0738205045234cc58182f907020d627cac66712293da611a8b1b1eae3e547b78b031f460f5c17c87d915d2039c1c08f69040a0d627b4c2f91ed13e960f383309f4708d458d8f951ede2c0c7ab85f7091a06646038fa185f21f64485861715d2039c1c08359040a09447cfc03f02313e567ab85f71f2a0f5c2028b691f36301a7cec0e715d13e6e5af893f1eba2d927ccc20504953e567ab85f7180e12345af8f8b046a2c6c53f8abb147624fc4a08b651cfa39cc5b08f951f2f123473e8f7307a2235c46c8c011216138c28787a50f3e12f410d85930ffa222a7cacb5f1476094c12881e703a638e45b183d117d609c41014c07980e2d9a690c4cf1a421dc27c9c3d71f23203c48b4f8f9802138c3cf4f8d87ae245a739c86508be2ae451c893516d2346640f8d1913b2284c6268e73122e22744e1820d052a0b727c5cf570fc22d9c2fb8c069f13123c24a8403031206e27c3c73916c52f5e47188d517aa2f5a7c2c7cd09d212347b988e311ae23643d28d5b0c2a086c0c480869f07238c3e68c869f03082c39487889eff2aec51d83d7080a100c200833116d201940f384cf122e3df640587789ef7332430785d302853de61eb8405080610045b480650b66245c40588c49ed739f41e74f5795d208d458d8f571ed62d9a7bbc27907993dd618d83d1053a080a306c8d10c193dce1e78e7d09193dc626587709edf07fc6994f6d8b6e23127b5c38911dd3da619881e704953bb60c284871dd93b3e18e8ece9ecf076c1134f6589c2182a7afc2d7040a09227adc5cf11b53d5e6538b589a33219438e87591a32226c2aa849b09893d2e4868f4a9e8f16dc0da8f489cfb060c0af81b8846b08d44708b6711ce2d644728b611cfa1ebc5af8f471e9b2c0c5748623190139f611a88e116ce239c5ac8ae90c4623b2656cbb311d931fe0fa8c7e980f23b4486cf5916cd1df62ce8518846b0e6c18a8abb06e608745b08f4d16ce08d47ad87ab0efa3d844868b5f0f5a2d9431982f31ead1df67ad8e7d16b20e6c18a8373043a2d8453f8cd71e9a2d9c656821501ba28ec49f89351282301c5b28b6916ba006c43287ad0d5a02e405a8b5f0bfe328c3be8b63101e1fac12a83d49eb739f45ac83150736335c7a68b6706e632b410e8b61040a03747ad8f611ebe2d947b1c7dd120d3d863eb89069ebf0c541cd8373040a08745b08e7316bd3d7640f8916846b39f45ac83150736335c7a68b6714fe0dcc656821d16c2085451d818501e6006c11a87ab120e301e1cd8cd701ba0c5453f8a3b127e25045b28b5d0f5a1ab45af87350bf6301c7a942359cfa2d6418a839b19ae3d345b38373195a08745b0820501ba3d6c24a8235120d3d6e49f894116ca2d7443286ad0bf6231c3c44e7d87363d3473e8b669eaf12542478169037132b630b8cac9e9b0e6c18a8373042a086466b8f4d1eae3d665ac862315d13d5e30b8a7f157628ec5eb80f901ee2ba4043801b0c5613ac5ae86c90c153d5629f84bc9ea717145ad4f51928616dc4614f4f957628ec24a848d12720f5c201840116d2245c032880b0b6622fa7a6c39b062a0dcc10e8b6111da1ebc5af8f471e972c0c6408ae89e93214c4624f4787360c541ff8c9e9e8b14d429f80650036100c7a1c133079d3d06267877097ff0f541e6816317fd34a61be838316060ffc2464853908e34a2428c85100c6214a682c0bd1a09277e50a89de9ce71c747394f3f843a0dca79ec301087a0eca79dc22306f53ce6030805f10a93cde32c82ad02c6308403244578e62115627387a486f3115c040845486e30de446983709a1f23946874e258e7a23947124e45862a236c1e683d308a6391279ac453185d3cce349869500c93cc612182410a413cbe35586eb0af617e2796c48308ea0dca795c06100c6107a794c19508b13c9e30c8e369e4b1ebc4774f2386920d140b680d69e432cf41ef8b509e3b00b43ba4f1991aa1dc43b9802d03ea2f5a78bc7dd1c593c560fa87729a0f00ec6834f098f9e1de2779c2fb05f22c5a777c1910c293b9e00b80191dcd3b6632d865d0972151a732c71d0e3e2e7a4baca1512e9396625685469c8f2b3c5fd8adf06762b6c565836d0cc62aec30d88ed0f561ecc76c8ad697f70cec1b685f71d6a026404986630d162b1c5d98abb0b7a391c3d586ad17f617b2723c33b1de62b6a720c2fb066137ce06e85fc9b6b208c3ad433b86da0cec75a8abb0d162b1c35686630b7a18642f785fb0dce040c5534d71820638a2616c81512292fde3d6875886772b7c62d8099012a014c02b869f067618cc38b433b86da0cec2fb80990126299c03c86630e0624f456b8bf71d4a2b2a5fbc7d50a42147c26584f286773ad45fb8a23185a015c2ea84d106762b1c1b68abb0c3216f43e486ad0132024c6f285f897ef3ad46b88c2d06762b1c3e48bf70e7223741b685f718b6))) (q (q (ReplayFast.packedGroup 6 0x29fc55d8a3b1ffa3fd27fccae916063fde3158c809feb3e3c1e683cf091a3fe47fa815f0436085c45f8fdd1fad1c2e7398b670e162ba41be8f8711ee2d943d98b5f0e6228ec53f87ab15763fa67d088e3200131fe032885702661dc463f87729f431e8410d8fe89e8b3fec5ae4c2b91c6236a385ce7316ce08d458d88f716ca1ecc5af8f6f16060e0c2468f870e6228ec53f87ab1f1e2aec1e783cd02be3e8449d86ff0e161c243868f4518560a8442b84cf0a2e13a4486c90d11e130ae7c783cd079e3fdc03284cf0aea145c2c78c2b09c6152a7fbc7311fc707f43b94f459f1e0f3413c827704e23f147f18f450b353e8651d8a7f11ee1eac7c78abb1ee53e1e7398b6711ee2ef44a18b5d1ffa08d458d88f716c21ebc5af8f6f16060e0c781cff316b939ce49f8b65126a2da41d3894111ee1eac53f8abb1476334c5af87ad16c23e3c7b983d71f35334e49f8b65126a2da447b87ab157628ec66983d70806100448b80651016203c2678f0316c5334e1d38f6f160623dc3d58c8916b208d458d848d03323e844698f86912723dc3d58a7f157628ec42e8cd311260bcc1768b651fee2d9c5de87b316be1cc44308b631fda100c7394fed8e623e3c5ff827905da0b9c7e283cf1fda1e8c41d823100ca3f9e0af84909e97237465d489391ee334c42e87ab1e96100c55d8a3b080201947e08b6511263f9a7fbc3a710ca2d847e4c8dd19293d2e51d8a7f11ee1eac42e8cd3091e0e9c5b38f4b1f1e2aec7e48f6b1ea22d927c7c8d711a63e3a7e4c8f719a6123c1d38b6710ba3d2c574837d0f5629fc55d8a3b0f6621845af8b630e623fdc7e4900196b23ffe31188f09fef124c73e8ff71ed53d2e42e87ab16c22ef443687af117a2d8c4188b5e99a723dc3d58f4b16ca0bcc6698483090e21747a74cd39e962d944a18b5d127e2d9c179885d11ee1eac53f8abb1476334c5b1886d16c23ff47fa88bf1ff23e9c10d8fd7079a235c4698fe89ff33dcc46b88d30f413fd617985ad091a3fd446b8f729feb3f8c10d87a30a0209427f1cfe9010e234c7f14cd39e962d9449f8b6712862d74179885d11ee1eac53f8abb14763fd45b08cd31fba3fe47fec37d1fe53fee31588f09ff31ce4246815f1ee63fde1e888d304ee3fa2669c739117e334c2d985ad04e209dc03280871fd204bc46983ce9feb3d2c5b2893f16ce08d458d894316ba0bcc42e88f70f5629fc55d8a3b0f5e2d7c41888bf19a616cc2d6827104ee019404381af1a523fce4788feb8c562ba27a5c85d11ee1eac53f8abb14763d2c17382ed090a21944308b6116c61ce47f58b670f662d7c7f8cfed107601947f488d111a60f3c1e6813304f21fe400d8fc51fdf132c25e4fed8e72334c3b9827904523f143d14feb8f5629fc55d8a3b11ba3fa63d0879f1f4e3f1627384e31f893d2e47b88931e963f9e1eb8405122e2da27f2c4cf0ef13d3641d88010ac61dc27a5c85d11ee1eac432886116c22d8c7f28fc912822d645b38f4b07423d327a5c8f710ba21945b0886116c63f944a08b670f662d7c3d58fc91ede3d2a7f2c739112223dc3d58a7f157628ec7f28b67128a1ecc5af8839125a334c40087710aca09c42658065180205941e74fe591ee1eac53f8abb14760e9c46e848d0f421e7c10d84e709c6021c6008fe383060f3a7f0c18f079d3f7e2e28b5899f324a467c892a9fbb20d441b80649fb72fb44944fd984e20f324bac97500e53f5e150827c9fab19f47e9c3f712313f4648b891507ee0fd433d80509f9f03241fb83329f9b05641994fc5810e30047e24fcb8cb22d6a7e4ca7f157628ec42e886510c22d845b188e30e721e7c3d084f109de086c10b808700361b2c0d9813901ea065a7e2cfc5079d25c602889fd12e13f1e35b85c50bf13dee46387589ddb123437f870b036a06cc776860f1ef623641e74fc58272006a7e1c66716b53f0645e856d11853efe7b78b029f7b0b5c1294fb18312125205ecc0100360f3c05e88da9f5f236c7d4c7390e7a3ea27bccabb14763de27bec71d16bd254e4a980069ed73dac24949db93fa276a47bc8f7074e2d9c7b3c37d11dd255616e805112aa2702669ccd30799276650989d89eaf09dc1e648f7846a2c6c7ab88f71ece1f647b78b0315d20e047de82d705e60bb45b28fb11f5e234c5748ab9147229f455d8a3b121e237430b863316c22d744328fb9080601947c5889d099e079c7be4fbd846a2c6c7b38f6f16062ba41c08f570fb223dc55d8a3b091e1254201840100ca133c7d18b671ec2243c46788d30c661dc43ba8e7d037220ec0fa83d5010209f27d9cf3312553d9e7ab823516362ba47b38fb29f6f232c7214f679f62234c5af88f7046a29fc55d8a3b11ba1f844878b610c663d9c16b82f316ca3edc7ddc86511393ee67b584909ecf123c24a83ff0806100473e81b907aa02047b48f6704953ede405881f16d23ed620289289f6308d458d8f5715d23ec47d9cb670c460e244794fb191ee32527d7cb671f47188c4794c07901a2d8a47bcf570bee23dc6034f6983aa080a739c06510763d0247bcf6911a6233c11a8b1b1eae2ae451c8a7d11ba23dc49f894116c22d945ae88651ce62d7c7b78b031f0e0b5c44e880b15d21dcc31081e71f153e1e7b78b03046a2c6c17c894115762ba47b983811efd39ce49f8e7316c93da611a8b1b1eae) (ReplayFast.packedGroup 6 0x1c2e05e83ff160608d458d8b670706100455d8a3b0806019463f88f70f5616c4486845789d218b428b42319126125463f8f4b017a0ffc581823516362d9c1c1840311ee1eac53f8abb14763d342748bd703723e240c28614817b224c63f848b11ee1eac53f8abb14763d2c5b38cd3017a0bcc17382ed04762d943d98b5f04623ecc385423194762aec53f88f70f56122c63f889319a602f47a58b6705e62d943d98b5f0e6208ec11882ed05ce115c4698d5b0e160f3c426892b1aee059434c445788ae3004636888a817b122c63f8893092623dc3d58f4b19a60df405e8a7f157628ec61c8d6f0312243447184e917ae1852669cabb11ee1eac63f88931e962d9c11a8b1b14fe28ec247849105e60b9c1768b650f662d7c7398cd3036a06cc0328087099e16c427385170c5a2432669c48b18fe224c248848f05ce08d458d88f70f563d2c5b382f316ca1ecc5af8e7305da334c60088e31e99334e55d8a3b125224ac6bb884d02d61a62600ca7f157628ec6004893912623dc2458c7f07ae12142028b6919a608d458d8b67090e34a47678b5f07fe2c0c17c87ab1efd3b3e5b387b316ca21e47674cd3912610145b4848507ae334c7cd489391262d9c776894316ba3ff45b38abb14fe31fc2458c3905e608d458d848d030a2ba47c283891e993c0e316860a9ddb31fc4498b6711ee2d943d98b5f0e62122c3d58a7f157628ec7a2893b017a3bb417382ed1802234c6ad870b079a3c0c0fa8fd698033d1c385c7311ab63c0c38540bd846a2c6c5b388f716ca1ecc5af8e7318fe02f4471890c817b2d9c47b8b650f662d7c63f848b0f5629fc55d8a3b0e6230046ad8f031116115c10b822b017a132c6bd4f03907a1fd441d88831e060f42600c2d1059a1e941e684e318013bb64498b67046a2c6c7398c7f14fe24344718eec921b24345b3470b8e62356c3858d7a9e8f1cc40fa82291f8a1e927a2cb5d046a2c6c4498b6711ee2d943d98d2196be39cc7f9489398fe23dc3d5823516360e9c49f8935128223745b48b5d11261cc467dcf6f1a42242a449c89316ba08d458d8abb14fe23dc3d58c7f074e3d0c5ac86ad16ca237451d8b5f103e33ec16b82e705da245444f86df12162ba472185bb1f5e235c1878d219a422c0a7a1c8dd190d348617c88dd0c2e18c45ac8ae90d5a039c1c083590bfe081426987a499f723741d3848d1f2e39f47b9825317d63dd263fc8f70f5608d458d8abb14762d846908c7f07ae0ffc202840308022c0c5b4806519f62d9c5de87af05e616cc7a48b5e99f71eac1d38cfb16ca0bcc2d988c5108a20d45af8ecf9bd62d8a67dccfb16b21eac55c8a3914fa1eb45af8f61099e3dac4874c7f9a4208d458d8b6111ee1eac55d8a3b18fe2d9c5de87af05e62d7c2498e7315d23d1c7a24c7f874e123c1798c7e9a4308d458d8b61091623dc3d58abb147634845b38bbd0f5e229c5af8e731d9e0f5c1ff840308022c0c03282f9099e3c667d287789d9f2d8447b8d2116ce1ebc5af848b177a229c3d58a7f157628ec76788cf1ab53b3e47b8d2116ce2ef44a1823516362d843d78b5f1ce63d3424588a70f5629fc55d8a3b1e32356c46b87370e661cd41e6801b059a3b3c44785990b2e18526adc7710ee63d0c26781fd00c9348611a8b1b16c2122c47b87ab074e24fc4a08b6516ba1eb45af8c8919a63dbc5ac82e705da121458186ad111a3eac444858d0b2e3484485851f11a608f41e687f50ee5348617c861715d20e0407385ff0f020d624b4c8e31ab5122e24588f70f5608d458d896907fe2c0c69082f316ca3e1c7a58b670f660e0c5af87311a163e2e5ac8fff15d134864b4840516d2100455d8a3b080601941eb848b11ee1eac7e08b651f0e3d2c5b387b316be1cc46904d0b91c6342a7c3cb6508022aec51d840300ca0ffc581848b11ee1eac11a8b1b157228e453e8b61177a1eb45b38b5f074e33ec7b084cf121e2d647b5c8cf0eea2ba430b863303ce3e2c5ae4969891623dc3d58a7f157628ec4b482f305ce0bb45b28c7f1f1e0f3c1e68f4b16ce1ecc5af87311fda09f410b81f50f4635ec27384cf1e07021c097806498ff2d9447b87ab15762d845de87ad16ce2d7c1d38f61121e234c3198fb892d3122c47b87ab14fe2aec51d848f06fa0e9c5b38ae912d23e3c7b58f5116ca1ecc5af87311fd125a6247837d0f562ef47a88f028e17133c42b448b846a2c6c4b48b670e160bcc5b288f70f662d7c739848b0e6228ec53f87ab1f1e121417682e715763e841e783cd11c63d3449d8f8704fa31fc0fa8fa9899e35ea7c3c7311fe13d365e58b6692d328ec53f88f70f56122c7c7870b090a0bb41738abb11ba3ea47d0448b846a2c6c385848505e62d9424582ed05ce0b5c44988f70f562ae451c8b61177a1eb45b38b5f126a25046448fab1ede2da45ae8b5916060be46288f4d16c6203c3928c631d5e3f4444f87e90b8a19ec4b4859f13ce14b27a6ca7f157628ec7a680651e86202c48a86630cce2d6c09b83cf07a223647a7c7f90cbd3d0e3b88773099607d46008f43003539ce1be83831f7d1c2e73988f70f562aec51d870b080a100c2418487080201947a78b671f0e2da41eb87ab16ca1ecc5af8ff51f222d8a7fac7311e993e1e3d58abb14762d845de87af0b662d7c42988be8e1739cc5b38f870e16250c5ae88f70f56)) (q (ReplayFast.packedGroup 6 0xf479a4cb98fae32e2780c3171e7523de47288f69d7b239479f4cd9861e336273ec8e51e01364639e8d909b1724ec6c540ef806203ba16fc08f05bd06a604681a8835b02340d641ab811a06aa069c02101a50b7604782dc83db008c0f641ef804607ba078c03101e103b601880ec842300cc108420f8066083a26dc03509b5137601a84dc898f00942634c45804a3112262c0250989168e04885a298771cf461d45a581221692020c01f0081034601080d09ce71f546444e59853a3da271ec9351f6936661d18d3297af025c5eb4d8387423dba690c7cb1c79334e0168d82997700e46cc44f3807a13ca2dcc0990b71036601480d881af00a406b41b7812a06da0ddc095037506f604a81bc988f0a1c62341b9812a06e2617c03d185d03ee01c80fa81fb00e407e41018072040207fc03901fd036e01480da85eb025c17a42278076089a268c02d09a1080e015820298ff025473e4c518ac63962211c02d084530e63eb890a986307cc0fd827c929f1c743938729000e07bc4a78a15134530063118e4297af0a6c17a48f7862a3cfa449c1a7071611a23cdc1710d3e08c60318428817b02f41188b670f360e84581844716360be4574847708f20df447b8a7f15761124225808708563fec5ae85af1ed51e6e3cd8bd716c2238c05e823116ce111c58d8f59112623c25ebc0bd04622d9c47b844716362f5c7a38d2116b92f5e05e823116ce23dc2238b1b12862d745eb8b5f1ce6334a47bc23116ce1e6c47b837d186123de47b823116ce1e6c05e844716362aec51d8c0116d232ec5818383186331fc4718f8a9817187c4784c0184622d9c5b2879b017a111c58d8c0116ca08c45b38c3116c123de5b2823116ce1e6c05e8447163623dc600c8e31eb23a3c5af8e7311e124362a086588e170e0c47842318f36234405e8a7f15761124225808714760e9c11882f3127e1f746b68ecf121e202c7768f4316d21c2c3198b5c8e17245433186671f9508c65b282310e162da2118cb65046202f42238b1b08561e6c46f8b59074e2aec51d8cbb1606122e17c848a8e1702f42238b1b08561e6c46e8b61074e117c55c8a390e1508c605e8447163610ac3cd88dd16c2237c5ac83a714fe2aec224844b010e15dc22f8ab9147229f449a8b6904622d7c7b78b0305f2314475e838115d11e6e05e8a7f1576112422580870f36243460082f318721f1c2d688c298031e6c05e8447163629fc55d84490896021c2158c0106fa0e9c23b83a116ce2ba458182f91ff62d742d58f6a98032d946008c0a9aa313c43d44c0b96ce243405e8447163629fc55d84490896021c2158c0b1aa22d7a65dc4051ede32ec494892b1a663ce42b98d4983f6019265dc30f1a9124364868b610f3602f42238b1b14fe2aec224844b010e10ac65d8b5d0b5e3c645b38f4d1e8e11dc1d08ae916060be47b5c35711e2039c30b8b590d921c5a7a3cf4d14fe2aec05e84490896021c1798f4711de2aec51d87ab0f5e3b3c4298b5e9e9b02f42238f4991262c6a7a3c403036a125a78cc3a71ec532ee78c837d074e32ea7a2c83312513d0e2028cf9092d3c665b080bd088e2c6c78c8b671a432f5c6904f19921a1e6c7b14eed8b32162c4614ecf917a1634462490d98022d9c5b0890d16c930c605e84471636117c55c8a3917a608c47398b5e98031e6c1d38c948f3702f4618894316ba1e6c3e38abb14fe112c61c847918022d9c23a847b0892021c6b480bd0f8e2aec53f844b187228ec46b87390e7a1cec00d80bd14fe2aec224844b010e16b445f8fd707a602bc1a38ff89ab73fdc5744c31817a11e46008b670f3629fc55d84490896021c2238b1b085630c46a8c7c10e623dbc7398b0305f2139c694cd510f4930c66188b5e9a33155c44d4c3198022d9405e844718622c6a67dc5410e72220c4004c3196ce302e4498bcc980302f42238b1b0f361f2c4a08b5d18021cc423c8cfa980325045ae80bd127e2d9423c893516d2111c58d879b14fe2aec224844b010e2d7c40f87cb1e862d6435689150cc6199c5ad890b09ce10ac53f8abb0c2e2ba40738e430b76232c1ae82050f4e30c4605479b817a111c58d879b16ce30045af8e7318fe334e4a18b5d19773fcc5b34c7f977a23ba600c79b16c223dc4a18b5d17af2d9c7f58e0891ef2d8405e8b650f3623dc5b3490d817a23de2238b1b17a6224e1c48ae88f372d8405e8479088e2c6c215845f157228e449f893516ca2da4385c23116be1f5c7b78b0305f232245ac848b95d208d61c08c0c846321943d68d18817b122c47b87ab046a2c6c55d8a3b18fe02f41ff840308022c0c032823105e62d9438588dd11c61e6c5b383830f663d345af85b1099e146c11e8d7a8e1702f4118847f05ce0bcc1ff8b03046a2c6c17c8401157628ec201806507ae224c63f848b11ee1eac4868b5f1ec2133c5b383830e16165c445883b1e311c2e26787310f4a08cc114870a921b08c41798b65112631fc47b87b319762d9a118c0bd112631fc47b87ab1e962d9c1188b5f0f663de45b24231912631fc7a580bd08022aec51d840300ca0ffc581848b11ee1eac11a8731099e08c4486879b1af63654120851a921b2ba458d8b67070624342749000921b133c39887a5045608dc385c7790ada146a118c89318fe3d2c05e83ff160608d458d8b6707061c2c7a688e30461) (q (ReplayFast.packedGroup 6 0x2f6a86cc3df2169435e555800f0026004450950d582061b9a7e1c6771f85434e3368e9a94c314bc4f8805114c2001a868c6671d35433e0be80a5025527e6341814f07651a0e341895d13f143360088a16a1971f3c63950c990da2e8a696c39d1a59431e3f382648217008400f810b022d43162e480a50bf5430e0678336a1831afc2fd50bf8d7e17e285ec6771d3542ee38f8b0ea1732c444328b0ca16f2c3c4308b10a16b069c23450b3925624a44278c04a1631f1468550af936a2f6a856c4e90c2942ae391872112a542a63568e48a14f1cc43998b8b10da2e32852cb8f10c22e32851c431211d42868268db1213f17042e18952a13b18c4307509b8b7a390a84cc4bf0ee9425e3998772a12b076c13d509392ae05f44ca812aa12335d45f68d72a11f0f64449508d91ce173c84582230c2a1b34831508b844613c483150898766047432d508787ae4162842c5c3018e17ba841c05113ba131a840c6311cdd26ee09589bb04c941fe5a690450f9e21945a9507d973221845cb507b8c3216f42fc8035200941e65a8886116a541de38f8b72a0eb0e745714d758d2235d2839c6310a4141c62e0906f8e562332836c74104de200a835c5bd119941a617d83e320cf033c19950658312124a831c013001e00ea2a9c7eb0aa61fc282fc7311062417a830c73120bf1eec3b9505d9042168444d4f379256249c79b865aa0b716446285059823a0eca82bc8790f3d41563de87cf20a72e2c4328b8ea0a31994827c5bf1b61413633c867512d5412e31288f08bc70cd446385e30eb9412646f86312065411e2e085c312a141165a687bd169d36c63138db0a08717344ab5041959a2a444bb503f8e5640f62e588cca077079c6e25039871a23ba81bc1e70ef140d64ef89d6a0671f5448250058c3216f480288cca06323b45c2502f8be20cd425f81e71af540b63998839124e24a43b8856f205705c434c502992b2263a813c3d911262bea812cf7519dd31ce4708c72a0471cc43de88dd0f3d4086220843f12ed407e46b8374a03b1714466501b81a625644c25019824e2fd280bc091011a1baa80ac71f11992b0e5618013001e00444f750058bf240143725013898e404600389dca00b12942bd85ef0bda031c2aa9004a01f0bec466500d8bf217ec804817d119a04a417e900b92ae2652804c71d0e463ff2803c927125610645f65005898e275c4ef89510e521372801cc21097a15c42b789269ff31c8c390871d006a38a40638ff8a00325744d04ffd806a15fc7fcc4dd1feb001c4f24ff38cea3fc626185ec9fdb2d745ad86a316b13fae7f58b7b0d6e2db27f5c6a70d5a2daa7f4c26b10093f462c585950a3d3f2e7c384b70c213f1613c8bfe9f7f16842cf89769f73039c2ff4fb3964e20545914faf859a0b440f24fab84421ea27d2c2791fba200a7d0cfdd10013e6e3e887709f2f02142c88f8f90122a2c13d4f8b8f8a1e7a7c4c5950b2212f27c3c03d007218427c2c19302013dfe0d386e89ef316542794dcb8e4a372a7bac431087a2c627b9c85f0fd13dbe0c781409b3b39946ce4f6b8e3e1d62780cf01174e20545cc4f1d80563c727b4c599111a3d3604086d69e8f00ac01483488da70c4446d46d18da6020c3684f4380fe01ec36b4f3f915a22d44004f3b8e761e7a79ac31111b607641a24f01901e207c5cb4eff971218ac5784e5995da039c58f4d8981ee0dd2671c29b100530ee74d891517af207c5854aa3863e00e401d8370953f01840a04a9b805600a41a64a97807a00ec3d44a9390022a2c42d4a8f8a8612f2545c80105422022543c6191c292a0e49d8d8894e7174477f401b94ae006a537ca3f14e529ae51d8a6e94cf28dc5354a65945e299a52fca5f14c928665238a18942f296c50b4a1594a62852509ca2b142528465138a10940b293c50249ff949627fa4feca3313f927be52189ee94ff23947804a7b888e338a511c8dd1875021e511808693db288c4f649e9944227a201bc027006d275600e89d494ef00ac72c4a1d85822f5a020c08b005e0102043ca1d010d004e009808680230044043400f801e021a00dca9b003529ce541801a94df29fc00d4a6b94f6006a533ca7300352996551801a94332a2c00d4a17953e006a50aca970035284e537801a942329ac00d4a059526006a4ffca8f003527f653b801a93df2a1c00d49ed94ce006a4f4ca65003501f603e801a80f701ec00d403d807a006a01dc03b003500de01b801a93ab286400d407f80fe006a01cc039003501464ea8050800f275400349c793aa271a4d5c9d51355259e4ea8966930f27544c3407393fa01ca4adc9fd12b527464fe89ee933327f44cc496f942225ba4aeca1112b925665088958939728444f64973942625ca4abca1312ad27265098a04936f284c4e849a79426269a4c6ca131319260e509898292cb284c4b249b5942e27a24d6ca17136d269650b89a4931328544da497d942a26b24bdca1513111cbe4ff872e8617272c185497393920c2a039c97d00e525be4bd807280a325cc028496d92da01424aec96f00a1001e4ae800692b7256c003495992b2001a4abc957000d30fe3a08c3e98930e046244c198062306260ac033182933e604a8cf89a0b02ec6824ead8bae3ab277fc0131dfd3ac62eb8eb09af324e46bc494f8046253a6edc38b1bb533c63928cf09e33) (ReplayFast.packedGroup 6 0x34005800919e6285c1868a2f15360f5c17b8a21003a1a847af841514be438c48c89171e7a053c2af8dbf1476264433b866d148e27bc86786c31c9628fa7afc00d001600246798a17145e28cc013802b146e0e1c6778f5f08cd448e1868a2f061e10f45194cf3a24628ac187920f153633cc8fe805b00b224c449f842499e7448c5158009001600349078a9b2426299c20a8a5f07ae33cc51d88d3242a479452352158c5e340e4a08d02a427483c22f87e12415484682389a303d9483e89183a514553d761ef8f5ca41b1c843918950a24733cc3188009001600348918a5f23fa24cc49887e10b11482e02d802700564826127825305860bd28feccf311a632c63f08cb0a2470034005800922461f543e487db23fa006a8fdd1fb0035448e67988d322460df4643512399e628ec46986311216448c903c0cd144d48061f78330a2470bdc1d38a371ba70fbc1994cf391a633cc8918a4b1ba6295c8fcc93d221b1f6c9024dd380160024006910d142628ec50880cd23f20bdc19992010012002c0068dd314be44345098cf311a60fbc5338941240b18cc4825201a4020024006800b1ba6480e8d18a5ea21b289c51f830d145e0c3c51991f905ee4432900c7c9149d47e66e98cf311a6016c02c837d23f228ac1878a9b084a25043198d02a3f347e451351ff80361f5c3e591fd949647ee8d18a04a3f30024005800d19e60e041c58a652306299a8fbce6f149d47d62de8e4ea3e718748f8c6b71c85374e6798933147e003400580091476448c52586331cde281438e8dd2a3df20cc4004589805a009c02e851d0b1214826d9c6191b65374e2de8dd2a3db1f243d051e1a346006a679ca47001a002c0048a3b19e6297c8f0800b001200341868a13062a42f451951eb903e006a8f4c6771985479e26184c117e9448e46b802d0056448a8f2c677123147865238a3b23c228fa8f1c6192135478630c91e099e728fc5238a3b0c3233cc8f0ca2f0b7a1ab47218a2699e7291c006800b00120c3418a8a13146633cc51b8431211e289a679c93519e5477e4418f8e9d7f07ac75f51dd907a20ec03251db80c2017c42c51d98fb614828ebc4d709b22f728eac41b083a0192627c929124e106c20e8c4e9a9b24a4493877302e235328e9c6651b61474609b865ea2a716f430e9152a39f16dc28f51cd895613ca8e5c6210d563ee28e4c16507a5471e46983cf07aa0a7c21451c5879e0a7c1ea51c383061c428e0c2b9038e098a8dfcea107a60b2c7eb51bd83fe1dca8afc357233610d44ba4557922e24541f983f10aae457a8ddc75b2373232419851b7831206da8dac39911c231641b980ad2367114c07e51b18a9e13128d7c1ff107a20ec1a2834902da01928d6cac70022003c50c4bf383d22fca82bc73920ad46ae1fa91a99056245a8d3c72305fa23328d2c39906e5468e43287ad0e3a207c626875918fa344448a891722ce227414a81c10ab60ad40ad896b12e227044d482dd17ca07b28d0c3e50665467e0c580faa33b1cec39e8a14a3370d5c15e8358a33308741cf824ea32f030c17f8332a19724fc8654bfd8e4a2ff27c7c8d71f1d465600880130071464e43c87a0a3231adc5b7518f8b6e1c628c6c2f10925462e2df863ea3130bc4460518783860a241325185851207ba8c1c63322f146063148c80a2ff07140f7517d90ca459a0aec12302b945ee39388cca2f32504696513f8b7a031c2f3913ea2ef0b6423351758716368a8b9c2ad083d31be46e8c6ea2e31a54495516f8b7e318a8b6c94122b220e419d8926a2d7186c4764417a00e1a5420b51698d961b2483151678122023c4504cbf909a32fa529d1591702294c6bb5159a2b21ccc41c802b005a1dda8b0d161012a026462d8718882f401c7ed84171e65458604a80990e2d290e6c5800914861a2c2e791610cb606cc0a051659dba2d828b1c035006217f28b0c68b0d861c4a8afc5a322bb01444fb515b8c8618f409381230cd62fd2861c2fb07c6430a8accc6d08322a0a8abc71f22ab20343ac5153819a17c25f1c62d17c5454646e87c31215453e8a4914d1b7e19ec4128914a29b19f48a5c3e9123143d618b90f4a2930f9c8a3c827122d45166b88e48a28719dc86ace2921aa39228a0c81d122d44fe07685faa27b069c236513b84ca0ec289cc96512d944de2d0855d113544d62df85eca26706940ac86e6a263027407750c7839e431a897c7d50ee544b63ed890aa257171c2fc4fbf81223efa894c8dd11c22c92893c619224b16f42fc51238faa1dd2890cc6316a1447e18c831714cd44763188be28b1316242dc511b9ede197a88cc58f0a8d445e87e8658a22b20c43b851138b421b92888c5d70632236a887c7bb0e62210c3b951058cd24412800cba90e3e2e6a0d4c6e70dca05e40d485a12001443621e8c0ca2170c5c884c74111b5306e18b8c1aa20f0f5c6fc5105824618fa881c63f0aa2190a880c4a509b9354e1028d52a1df1cc487750ff831e02fa87ec18f0cbd43ee37585570dcd43e611287a8a1ef148c40050f5843e0dca879cb1d16e62dc44728d46a1e3226c450829305b93f3617d8fcca1df1efc68550ed907224b27e6c3e31f9943ae7df86eaa1d320e43bb4dd185f60f8c6e850e78122023437650e584aa200a871c3e7122e438614683b0a1bf21d47c050dda19e3cf286dc441087e))))) (q (q (q (ReplayFast.packedGroup 6 0x340058009142218a453550e98fb21de215ec2bd21d1497e0e481c1066143a615a846694571ccc8744a21860a170c466457d8dda15f42d24589813a2fd2014ca2114562a6c014802b069216241d28a5aa4bb102c1a545898b1228dc92dc00d001600245088e6914d549663368918a4af16fc33685eea4ab2a6c014802b074a0d22510ca21144d494e1f5833124a30a3c233524f8cee369a8fbc27707a945b64d381eea2470b4c22d50eb8cda369a833c3ef08cd10d617c837f086a03ac1ab4ffb87da419a517c02d004e1f7c8914a218012002c0068a21142e460451d4a21945e162451b84371441368e1f78da29443162451b8009001600345108a5f07de3fec52381a7145e0dfc2344a2180120034005916d14de18c42c48a37145e3fec5238009001a002c8b68a6f1476493c928889307da0fac498801b0c4e237c0d391f701ba038c51086e70d421a9c30785cf13dd28865108a1b001a002c00e80090cca27bc2e786110c1e165435086cf010e0ac4875525180120034005916d19da29ba927c589146e10dc5175223859a0f528fbcffb148e28ec31380cd0b1228dc0d38a2f06fe04528b6cffb148e0034005800914d628bc07386210b1228dc0d3837f019a04527fdca2f05f2162451b837f23fe03341998ffb147e47dc8ff861d019a162451b922322d947de004800b001a47dc52f524d8cc6369a8fbc589146e0fbc51782f906fe368c51d516d801a002c00483d707de297c499892a9ff728ec2c48a370012002c0068cf714be0fbc51782f906fe368a67bc62f11be290e4998cea8b1328bc006800b001200ac5218ffb14b6366450982f90b12297c20289351256198c67b91ff1c4627bc50885bf1caa29bc317916c99ef0024005800d0b12297c7fd8a5b126a28bc8fb8a11148e003400580091476492c67b51f7948e002c004800d23ee289c006800b0012492c535458980160024006858914d5490e006800b00121f6c3e491fa8b133fec52d9243149616245238941005a00ac3ea86330eea233c482458980160024006802b1ff6296c5088a2f2486292c01680270db2492c53788df0faa18c43bc8521120a22dc2c4524b8d5a478a924c93f0fb6243a921cffb14b6490c527800d001600241d387cb23fa006c40f89150cee291c923c941248b18cc4875243a346295c1d392418fba47f27fdca43153600a40158ffb14560ffc1a5523f90c230f2438c87112e9451e1fa9146a47b111407183569ff73fec517802d004e002c015923d05e648fc52387df0b6e09347a8851b05a21e74113523f8e1618ac513523d87060034005800900362f34525891100b600b402e802b0fb248be3bc88570e661dd27fdca2f14860034005800914be10145088ffb14ae24e491e892b0d1648ba91eca3b019a18a451d805900ba24ac9118698a45f3fdc5234ffb87063fea916c0410235481e4ae89d29ff735f44774d679272359a521cffb1486481c51352138c3623c2903c00d0016002453580090016003452f922f001a002c0048a172302284a521ca2f0012002c0068ffb14be48bc50992130012002c0068ffb14be28bc5218a3b245e284c519923d240e48b291ec00b001200347fd8a5f126a28bc508923d19ef33dc537523d946648e621e8301181948b65238a27126a002c004800d245e284c180833307ae24ac3318db1001a002c00485bd23ef18c45374a4380160024006922f142628cc21e83012426290c916916d919a002c004800d126a48e450a916d14961c748fb52398e3e1c945258c6f149d290e8ff8935001a002c00485bd0b7e29bc4f7862f0d86290a8ffc00d001600245354ffb94663fec51791ff247228aa91dc67f122948e654d8029005648de1d08348a3ff0c04006800b00120f9490991ff142e23c41998e9b001a002c00485e714d547fe909843d06020034005800923fe48b63178a3f181a28428ffc941074e243c3ed800d001600248ff52138702289a7fdca33001a002c0048a471ff6284c9098e9a9ff72a6c014800d00160024015922d0692285c1be8ffb142148d624e852ca4671ecc749523181d617ea1fcc95d13a60fe26bec7ab005a00ac3d987b11af948b654d8029005648b2917ca9b005200ac20a834aa45b0e8c1a4522b87fe0f32914c2d7244f0df412452258f9a343a911c00d00160024331868b1c3e27ba910c46d02a6119a7afcf5f08d205540a88e289ebf056c0ab8e2899e70efc13d4a9b9536002c006800919e6285c9108a65061a3d7c5095221801600340048cf3142e0e24513521f927624aa78ec219089a0dc254dc00d0016002454d801b19e6285c46b88ef179a3c7290ec7f907a1486e13b8802a427003400580090cee29aa54dca9b06fa0034005800919e6285c47792130f56486c51d86250b6e291a90dc02d004e185c2905217a42e245290cc5eb066942c643c90b0a42f23343a585eca42b0cd43ab85f4a4270034005800919e6483e4788a169e3b1eac78e8a4a9537002c0068009153629aa8fec0270056483a891c5b70a413d7e1c78a269c9706540c783d09537003400580091536284c006800b001233cc50b9181144d2a6e187830d15360f5c8918f5f2246392c006800b00120c345178a9b07ae0c3c519841523fa297a907c2f304a547f6006800b0012236448c8f3d0cc6047432d8a3b0cda27ba725c30f1466) (ReplayFast.packedGroup 6 0x159493185449a93002403e807f13da235c39c8347111a05bc40285651a9149ae14e827aa41700249055269a3fa229449d8935142e10541d08a1900360d1446b88d3001200ec01e8a6b1d2639ec3d592678f4a2812523c389179922d650287b1148d1df61d088a5126a285c20a88b5068a229449a8a1723fa47ec3be926583fe27fa920c0090742229449a8a17127628648fe801b082a27b41878d33068e499449691fb237e058492052658182198c93189ef14d6189470f5263801227b4602820114d648cc4ff48a58742002445291fd082a27b4693892923f60a9c2b9806510aa05bc0ff834c914b10544958009082a22944f692631fb647f401d8037125232fc2b9885505560922452c4150746229450b5263882a498424b83a3142e349c452c8a51251498620a816b1255490e1d0848ea48332fc3be89fea3fb0e848fe522982d606e2913c165028547f617980091272105467c84968efb006c50a886110161c7c00487b3007a00dc3ac88ed113612fc30b877c916b002445291fb142a01ec4f688d905ee0c3c45a8cbf028247f44ff85670e3e197c4f788cd0b7e29aa45ac009114a1074495830d14ca234c46b91fb142a202c01d807d006e01fc45a801b11163ce44308a97140a1ec45e9889d03fe48a245ac0090076210c45a8939114e27fc3d08a67140a24961c38f24914b00248fd8a15007600f403e807f0ae6249446b82f711a647f43488a6b13de16fc6318a050f521e94452888aa3fb002401d803713da32fc68d806513fe006c15582a70f663d9e91388ee924b0024492857313da47f465f8d1b00ca27fc00d82ab0f663d9c1a251fd924a1a540b78a6b14320d1c3128e04a3f700244f68bed23fa285c41c8833003647ec5339241179a27fa920c3911421483e1c38bcca41721744328a97140947fe1d28346a3fb0024419801b107227b45f691fb14ce0e940048833108201f422f82f5001200ec01b87e104a147ee004841d00f600ec01c807d23f6285c62c83a3126a24ac0b5816f09220d1c187845ca3f727b420b89ff0f66291c50c4f478e722fce47187a8948f3a4c53544178012105a48ec3ef123928ce26184c117e528be07286c10bf5105e49d8416944f0e6c22388f6805707a417e833480530e6c1b8401d8c6639ba006c6332491002e07c83748013003400580090052285c930801c805347fc00e8617005200340058009144e291c015839f140a28bc3f0801b241628cc4874a278c4e289a6a2c739110a486a667c82b07e2245a54dc18b01f9296e4a68928915322a438a4a4f90f21ce4525c7c71a1d23d64999204803b00340058009005200741cf8a4e8d730fac0f5833880b703741bd405981ca1ae4724401d80b6292c014800d0016002400e88e111ca285c7048a04803b23d400e8059001a002c004920f00b6292c006800b001200ac92091fa91eb007402c800d0016002452f88f52332483a47ac8f50fc2296a47ac7ab00b223d251fc93b1c4522e6248848d1172251251dc5c523f928de269859d0a35286e06e8d44803b0164006800b001200749074115834e045200ec029001a002c00488e1003a291c50d8a5f1266333a50dc01d148e002c004800d1e8e284c51b8a3b127a286c00d4a3b803a291c02d8a4b0c66490c4874a1b80b62f9c52540278cee498a00ec02911c232545138027147e1ab451d800d001600249328a5f1262006c7a38a13146e016406681a71b6619e43758115001a00240058f47142600a4470805915360374072837508560072016c7c90a3500760d38a1b003a224c23683eb05b23efa013ca37001a00240058a11034e28ec7a38a13019a499452f89310036016c525802d004e499c93586eb0b3a18c429085190f92134c934526b953600a44708009001600349328a5f147619944f785cf11b624c4350800d0012002c00d86310052238402d8a4b001a002c004890b0c16134c3c992699dba2812933c02911c20164006800b00121b9c35086a713de173c318860f01ba0452932c00b001200347a38a131476493c51b52639b46232c6d85203887625da8fec6b70bf5293e5278a169c0f1a9c3734cdb8b8a1a8c2fd4a4f91e20166006800b001201645354a3380b6292c006800b001224d490140878cee38da02cc00b001200341be8f471426016451b838b144d0166703800b001200341be8a4f14b63d1c509805b149600a402c8447089a113c5198141010e47f452f83e51d3637ac33186770cda28545238cdb13dd47f61be802911c2325a703c029149e296c470837d1536016c525800d0016002475e87e1140a381c00d920b2346297c8ccc935120d381e1be91fd1c0e28da7a3ca9b1e8d381e01488e11536003400580091e8e241c509893d1262291c9278a5e805700a4013802b0f964662527c37d00b6292c014802700563824527821d1c0e093a92dc5bd0bf9495632c922f8b3220026bec2c505e9295e04080fc80b700b40158d7d14b6016c9178a5710863c22917cd7d14b6016c01488e1112248bc92a8907126a482a92acd7d14b60e7c014522f9afa1f5452d405b9afa296c91787d700b548be004800b001a297c6be8a5b24aa284c014802d0056432c7848a3700bb202c5f2405b80b600b402e802b245d35f6006800b0012496c533926124c6006c6be88ec8f1f21943c7526380520e6c3e991fca4c3)) (q (ReplayFast.packedGroup 6 0x1d6a6decacb0ed22b6c04c80970126015c3d587b30f5e2b5c5678e21117e1e5c96b851a99eb1da456d89110e3601d403c805719ea185c71a8acb1cbe1ce47108ad30f1620543ad8dbd0dee1b5c96b8dd49cbf1da456d8cf50c2e38d45658e519c122b3a71ac76915b6026404b807700f21cc43998acf111e23b43d587b115ae38d445f4cf58ed22b6c9638abf1ca22b4c67a8ac71cbe2b5c7878e85101e23b448a86df1135397e7288099012e01dc03c8e5f15961cc43e88e3525b1397e67a8ac71ca21da456d891100aa015c3a288591cbe3bc267ace510ed22b6c9638abf00ee01d403c86c319ea2b0a72fc76915b6026404b80930f561ebc45f851f0f2e2b3a67ad16115a62aec3368e5f128633d272fc76915b639ac55d4e518ed22b6c04a87390e662b3c56591a30f5e2b5c72892811dd139465638739159e1ccc565876915b61ebc7784e358132024c39a87d10ece146c29086051ef1388602a80570e721cc442c4dc9a2ba16926d6c9f50b491e6608786e68ed31da431886331ca21e6456587310e661f5404c80930e6a01e43b4863109e6146c25f8abf0676235455d85bd0c662b1c02b85470c2e01dc03a8659158619942f64da98cda24523cccda90f322b5c3a287690132024c02b92d70c621f6c72f4da99b521eac3a287690132024c02b92d71b5a18c472f4dad8f561e6456b87450e7236b43cb8e209b5b026404b805500ae3a246e447998e8a1da404c80970126015c71a87ab0f5a2b3c39c8e7f157e2a9c55d92d70a3636b43cc80cd04a20e945554e5f9cbe12dc28d4da99b521da271ac7690e3638d439c863125bd38d6569878b1c694b7e39f87450fc2397a6d4c7391b511da63b48abaa5b3223c45f47698132024c02b876925ae4b648ec8ad6a5bb24cc8d18adea5b3015c3b492d71dbe2b2a96bc4b109a13b7e04c80930a4214643c984d31dbd1da639987310132025c049807700f21da456b87cf111e22fc3b391d88ed31cdc39a89ed00ae01e4399854715a64b5c19d88d500ee01d43b48adf101e4b645638941156e245448b866d07be2b0c55992db827e197a96cc73315a61da456f86771d5d38be113824c8ed3233c96b87d5121624d44998ab7158e1cdc398833b012e024c03b807500f20e7c1d28aaf044e435c5538437049a224c3b48e2ea5af233c67552c98c5e4582963d2c725914b5617c8dd28617256418552d1897e1dc26acc4bf1ab224523d3c8cf0f4d4b3e47288daa5934b3c3d592c8a59f4b3c56792d111e14b4e04c80950d421ab43888ac6a5a336e455352cfa58e17dc476877b0132024c03c87ab259b147c8e68520a59726cc10752c991da4b1e3118aa6a58b20ec26688010b2e12f2961c447258205845f552c1872a0d1a95fc30f061a2c641ef8b16a57b0bcc45e52bb8832298a95cc8e10fba4ade1cf8906a56b102c18783cca56720343f452b1802e035a957c279100d4a961a4834502da4a92956c30f068a4aae203840900c94aa61888737254f0d241a287730eea05b42b892a5855a0192848c7ab159e1ccc3b98775106242445d083110626132c4f752a387a6195440352a18f96321294fc915123220941f48dbea53b234c1e783d502e20a7c032529b826e05ca94cc11d23154a5e39b8776a52b15cc0b88064a087172c8215293a5221a547918d1b081a24a2948c92b124e103c68d528f94c6107449551b9a3721d72946c7c72517086c3d05289927e4a2424881af00c94a2649f82f1091d4a1e5578011001e004c53252858e6a1cdc532528392720bcc46252818b6e250c38c527d91ca1e8493e879ea4ff23943e2887920ae1e8493ec4e3044600f293dca210606255a93cc051141e20b293bc61924d9272e29789cb132d49d655380110026003c508527385f23b82938c2f906fe0d52937c5a10cea38aa936c1a50cf21b9a934c8d911a20dcc1bb819101f9477605980d8a3ab0d240598d78a2570b6c4bb4c4f893644aa004c009189d46be00491d4a2d300248b451958012465265fc009197d42ce00491dc9fb700247ed5091801246ba6a6c0091a993cde0048f36a11b0024859508b801242426b9c0091ae5418e004908aa00f00248314fdd801242327e5c009200d3e960048fa49f8b00247e2407d801201f27a1c0091e853e860048fa080f7002403d4039801200e2551c009154501fe004807e8077002401d4f8780123e1a01ec00900792a5e0048a969e6700247e54cf9801233e2429c00910a53c8e0048f3297ff00245ff4d8780123f726bcc0091e4535de0048d869a37002468d4c8f801235da541c009150531060048c8e984f00246bc4c0580123012601c009184d2fb60048c4080cb00240324a6380122fb250fc009180502265318089143e499e06681a700561ae408d90a112c7258c020526590ba1fa2931c17102ca0f42920c5670a8d35262b1854499e70a7c6794c01854a0bd24f7c00911a6235c01d803d0f561ec493348b582c60502452c7b324c91df6004803b007247f400d88a5126a24ec50b8a1907421df4186837711ca22d23bec0090742229449a8a17127628648fe801b082a01ec01c803d00fa01fc53292410efa24b4934926b1a92222c93189ef0daa1a9c93688cf11aa185453785c518022842936c009143200ec01e926d0f9a1e8a936c8b5142d3526004892d142e006c03f8d49100e) (ReplayFast.packedGroup 6 0x15c5638d21159e3b946438adea5bf1f243cf51d9a3b2473428f4e5d80ae2b1c55386271575365e56d8d971cba2b3a964c293053211ba72ec7af1cb9365e56d808910ba394c6cb8e5c85230a4416f4d978a321eac68740899ca6015c563808917a22afc6cb8adb0c3e38745534d979ca6348472988e100ae2b1c0448bd1157e1ab43d5874500aa2b3c3d68ad7073e38348ae8abb0406186478b8931154e2b7c0d38c878cee1b9a5e8c7ab0e8a01546438bd115b60e7c706915d04052f4647387ab0a321ebc5e88ace990f1eac04b8093190e2b6c3d78acf072e365a643c8e70f560e646434aab8e3a1e22013c38b004d02269648acf0e3a397456d8aab0f12081455f8abb00ae2b1c729807700ea01e4854861901ba316486b8aa707160222555ce5d15b64b24567871d1ca6015c5638aa7034e1e2410292df1556146477a4aab91c2015c563845f00ee01d4559845921462aac8d2c30d23494b7e02b8ac700ee01d403c85cf15862aec96ec6a70c4e4b6633286e6a5a7173c77a52c99ca6348472e8adaa58f207c56b87c31dad42a630c90a8a2c3208c6df4ee590ca2b5c4988ee493db175c2ea89eca2bb025c049825303a60942789c25304a2074c1014f0f8ba6236a729caaf00ae2b1c04c80931ca62b6c1c388ef11e21eac3d786170c3e2b3c28f84e9157d3a1641989269ca73c4c56b87dd155e10dc04b809300ee3c3c7428e5315560e94129825103e6089c73f915d157d3a163ee843700ae2b1c03b807500f21a8435686a7157e2b0c74290d71ca7394c55d4e858b9e0cec742515d990a2a9c30b83851f6e3032729c09701260dfc17c8e5324e144ae71f8aa69e1f015c56388df157e1ab47878aba9e272abc04c809701263c4c9078adb11ba2b3c76e8d1109a608143f0851f11fa0942789caaf1e26483c56d4f13954e3c4c55d8aaf070a015c563862701121f843188c8515553c4e55d8aaf00ae2b1c55f86ad1e1f16f430c8e43154d015e02b8aba9deb239c77a4f0d911a200a783c3f31d031a0448c4e31870e0d6a6d5c2d922551d9631e89150a463a021b6c7bd120d015e02b8099012a0db43b287150d4245842de8aa70c3a17ec2fc84d30c6616f4553861d0132024c56d88f111da04143d58e308ecb1d9456f805706da2a9c30e8097012a198c19d8adb1cd223c46d589189df7316422d4ef18baa236a775c38505f236ea774c63312153b7e4708eb9873e37563198c389b73033419c4c1187363af2569c5d718211d9e0fc834a86db2a9c1b68ad7127a250c77d8ada86db015c553861d06da1eac4768adb0faa1f2456592dd159d0db602b85bd154e187404c809306da2b6c19d863325a63baa1b6c8f111da36e43d88ace80af1d9456f851901320254049807700ea01e402b8abf06da1d9c56d862f25921c4449e86c315ae2b0c3368dd5159639fc3ea888d0a42132c2a28eaf122a2b4c740c80b100135666ac85ec9bab4b2449e8ad725ba3a023b3caa71baa2b2c74c8391156e1d9456f836d157e025403b807500f218b4940876715ae2b0c6f7c81f1b5137565538def1baa3a6631488f09d0b146432d88db061e3c326f7cabf1bde18b48b04def954e18a455f88f1154e0df41c7839107122aac55b8aaf03fe11d4473830d1b1235e26f1c3df122d3756553837d071e2aac0ff8dee8f17079c62647658f1624cc3b28ada9b7710dc6064bcf8a8619623c5c78b15b63ae43c58adb1bc645823c9c7c1179d1e2e31991608ed33a3c56b4767813202543b387108ecb1d9455347678d8636ea3b2c93b156e39a455d45198eca3a1456780570ece4b5c04c80930a421e4c28c47659baa3a1456787390ece2b2c3c5805725ae1da456d876515be1c6c04c809701263a643ad87ab0f66146c56b8797126e230a74cce85159e1ce4569876515be1d9c5fd8acb101620346fd8ad69bab3a1456780570ece4b5c3b48dd50c693a163b38acb0ed22b6c3d78daf0ece2b2c02b92d70eca2b7c7428ac722c224dc76f8ad69d130d240568d789d0b1da456d8abb0ece2b2c735c7af1d2539460ce86e69c9b24e46934e478526119a6ddd2c7157d33d61bd823906e9316e1c788ee8ecf1da456d8731159e1ccc569871b0132024c3b387ab0ec623b430b87d10a322b5c2698f068ecf1da456d8731159e1ccc569871b0132025c0498c5b11da185c290851f0ece134c3c3885d10be36ea62dc731159e1ccc3b28adf0ed22b6c04c809700ee01e43d88ad710864b623b2ce470e6e1cd44f68cf518b63ad446a805700f21ccc2a38661015e3ac45598ad300a6244434f866311ae026404b8eaf1232245474d8cc315ae0f5c4058aab156e0d2c4a187651189391e3b48adb19ea391c5678e4d1595391e3bd87311c8d39367898e089b7b04fc1e94cf58ed22b6c04c809519ea36f43888ac71d322aec72880c119ea235403b807500f2015c72687330e6a151c32c9257158539363b48adb1b7a015c96b8e4d11d9394667a8095013236f43888ac70ed22b6c46b8abb0cee2a9c728837d071e2aac72b83469ca333d46de809501321c445638abb0ed22b6c3128e509b7b2a9c6de876915b6025c0498e6b0ed2378c56d4e6b86fa0e3c5558e5f83fe1f641294e518ed238864788ada9b7b185c3b48adb159638846de4e3590522452710c7391ca136f64888dbd15961c6c569878b102a))) (q (q (ReplayFast.packedGroup 6 0x243c4a0893516122c548d18b0b16064bb630c92eca6430e9c76d8b0d24fe2c444848c39126a4c829a0c8d711aa064c87f533f8b1e12cc2a2453f803214fc13e533d80a614ec032868d0262196a99dc8dd23d931963e68c64a67303dc1bd533783ea3eba99ac31d0636284a999c01701f94cc606e80f521522c128aec18b22b94cbe38988b70e214cb64078b0ea6571efc3d05329826e0f4a993c27110054c963d78b0ca647139430553219616468c58a531f87122bf298ec94325794c6e4be89a2a6330fc416d8466a62f26246df53158fbe2312989c0f500f54c460c880bea61f19dc35686190b7a38dc71485f9122a246471584c302ae13644158dc8a3b309148ec530d887a0c041ae52fba5f62c2a985d1a316214c2610c8d8ea60f02a4094530584aa1faa981c217049d4c06317860aa5ff08943d052fd8cee30b297dd1a316194be604d8950a58b18646e152b390da2c3a957c1cd04c94a36319927f874e492293dcaff06022bf2935c5650a8d475e30c86a30dc937fe1bf8dfea36b19dc75251b18cc219640b28140a33f017c34f4bd797ae2c428cecb3f103e2ce28aec0b50281456e029800f23292fde38e8bf6a28b2c345c58b4f004e2bca7e1cfc316ba19b45bd513f89f614042ba512b83ce081416b824aa18f4254330865902ca15ac34f50958b0e15842dc50418846198432c900d82ca40262b7869ea00f08641b94115819a0e2c08a4ffd82da10a27d5c5bd24e53e5e1bf82f918193dee31987e10a2d3cce02980110026003c52f4f1d8a3a147c2b484d09d9306446174ebf85a2015a75ac0f90c1d015e02980569b77458c75a45318e7e14c26cec3851b752b7e3f18d9c957f206475f4889919e2b7a443c319157d1e9e029816100c91e8e3d387a28d37221c04288888d2f1a5c030869a9d6b43148064e7f8b7e456a0d4d0170351399e464927a9cbb033489f4e458c42390a519c0231465383601a91d69b4b18748a245318a624b126d1c3152369362652690409ad31c7c9594d218716368a02cc61d00b1341e2508ffc99e7129c8044cc78b323e5a56fc8d51e652b6e39c927e959722049464ac78e7a3eaa55fc8e71b112aee3a092ae956f0e6c78e4ab3893a46c2553c28d218d2a6e164909493db0784679451983aa49aa19dc0b5233d026639c919c812f014c008800f00262812049c0530022003c0098a66811335a403b4079816a2a6a03bc053001e004c0088a9680eb014c68340578022401a02acb6921522de2029c08915961f6455b807900ee01d46d290d700a60e2c5534053812e02245658e6715b6014c55f839f1ce5014e0448acb1cce2b6c55d85bd0bee01e403b80751b4a435c04b8aa7019a015c563862722ba2b7c76488e10676331c28c8099012617c419c84bf07ae014c28d90ed002a0064279888b24f9014e04b8ab700f201dc03a8da521ae0f6455983150a32457456f88db07ae0224565805500a627b475a8e4521da09f2663c097198e079c7064aaf91ce3d6a04bc097156e01e403b80751b4a435c557837f198f399c56d4097954e14640448acb155e44ac0f38775097e397403c807700ea369486b8abb019a025c3188cc7157d025e5578abb00ae2b1c04b924b157d025e28c808915962abc89581e70ee6015c5638ab722ba2b7c03c807700ea369486b845f012e024c46f8e7f20663484490824d1ef6076c22d83cd086e423c559512b80f201dc03a8da521ae2aec17c8ab706fe44aa97bc8df2139457655d8057158e19dc03c807700ea369486b8da7156d36e61f7838b1b71397e202892a956f02245658e5f15b62aec3ea8ab700ae2b1c28c83a71ce62afc30c85bd22ba31cc49a8adf0cee35628aec0891596397c56d8abb156e0e9c7398abf0b7a01e403b80751b4a435c02b8ac722ba3d2c49a8adf154e4bd633b8db09cbf397c55d52f383ce12fc3bc515d81122b2c3ec8097012601dc128915d044d397e02b8ac70c4a01e403b80751b4a435c478838f154d36966d2837d01122b2c04b80931cbd388621e8cee9b4b39746d28e20a5e319dc793405b80b617f2977c01503f235e2976c67725d716f46ac4e9186fe3a42974c31b11b54b9e49a8926a5cb12e42a252e38faa3562963c6ad2009481e06e90a89ccf399c55d51a9819a0e041994f7b81122b2c04b809303ea07741264ed7886e31226d2c08915961f5c04b809303fe369274fc3e5122d394e21b92709c9b1ef446e890a9c73102c49643fda40e0ff2717c2791005384610a83729c1f10b47074d978c56382215bc46908de0adc16f4d21812e024c03b87e11c1a38ba643cf7b0bd92fee17c835895af1c8c0e0875a959f376410740958f6638e2044c07900ee01d404490d7012a2b6c02b8ac71fee2a9a3b4c3e72351022655d808915be025456d8057158e189433b8ea515ae23b470489150f563b5c567408980ae2b1c04a8adb154e18ac0448ab717f639343b4423585f208d204acabb00ae2b1c04a8acf190e2b7c9638d40990f02545678089156e2f4649a8f4a812b022455b83a701122adc5e88adf126a025c04a8497080a1f847084bd181122adc02b8ac7234619dc56b893f074e3a7a044c099012e394c044885d1b2e321c55f8bd11a422b3c432871d15ae1f7445f8e0d25c3202c7554ee592060dd2643c057158e2a9c0d386ad1ca602246cb8e5d1576) (ReplayFast.packedGroup 6 0x511e17682aea86723b45cd4613897e108c55d86130b76173ca1986c5288e51464968927080a2532a23d443176651043e694470bda19dc5c4944fa3462e2aa19c42300322aeca1987cd0d3551365d58095173945163568b888c272aec32c865f0d9a1b141e483bd0f9a24b4a21944106361eaca23944d03b207cc46d88e9088e45148d18612a89b51045d9831b289a077c10a88e911b55136780831b03ca1c6ca1f87591c6e512e33b8b888c272d345cd8b6f0c262e22a24c0d70695511e56a8ba1173229545ba9445a61e2e3aa21cbaf17622eac6ef8b9ca8832d7c5b18b651bbe2d9aa1fcb7716de2dd46ef8b72a87750eca1e8ae90c422d72a1ec6190c3a2bbaa1dcb6d16b2189c57554398cee17b2a1bc65d077a24b2a1acbe5122a2d1433b8b4aa85f50bc589543389a215a427c859aa8630e345e6542f95fa2c445858bbb179950b626887d52712251a905c40f00c92816905886510c20264502542b86fa0e0c1bb9286a853238c3085427826e05b41e95425982a0d52a11c13711ce237c46983a90b9e196c35086c30d9e003c8d690cd284a0f3c49694231e65509600792ab21ae29ac8c09274a847003c4f489d5250e051c22d845f14d619dc312904b1a82246437283830ab24dda8f0d1e113fd50862b988009f43019429d8fa0a83f0c3c40188351b0e50769559328a83706440c583d4a8330b3c22d5417974a19b45bf541580c2018c2135413863a0f525e7c5d5179d45c60ff83a106992a0e49d91711505504617987c704a1503e20d884b12514976187925ca81b21ec43e915aa8171f4c45d54098992146c2b084bca60707cc98154078fa64a9aa02c8d70691500e0fd834ca6571cc49955019824640629dcc4e927714e2e398938aa803063c18a83d51fc20a7c13e53ff8632003c1129338a7fb0c5c03d53fb87aa0b241bd53f987ca3e429fbc21906e132663e68c98a7eb423c57953f389de00f29f8c3ef08d14fbe75f87a48f271cc43c953ed81f2113c1bd53eb89de1ea29f4c39b275d4f9e22383cea7cb3b2460853e3858a23029f0c16703714f7e2cc819505a600429eec0f70ba618529edc44f00ea0c341ca844d22b60dda9ecd3bd0f514f5e442888322b54f5643f888122b54f4e4d3896ca7a3150c9a653cf861a0e5c75e53cd89de13c4007803ca79705a40db53c98026003c0088a6ea78f0c341cb93aea78b203c44e5063844a418c30a4df98cc637e29e1c16f01ad4f06128824f05460bd29dfc30d072e401a9dec73d0e7600e29ddc7a1044a02229dcc7cd0f454ede272860ca67b1b1c99e53b590fa4ece17488be90e70e9c247849105da05ac032487190e621c29d8c7c725054ebe10e88e506ed184e30f86771232484c35684630dcd18363068612a75b23bc9d5c38f15e14ea6209841100c94e9e32d8659026e14ec032531b87de0af4198925304224c6c0f74589886e1c9c2c453a591aa20245458a9aa74717542eb8a04a74324fc7384fd9881a3f62952c397061a4a929cfd39f15ce0e1c571539f87220e2458c539d95ea0e445a851b78e3246dc387539ba4d2085401d458987de0dfc17c835506ae369c5f292530666497c0ac855f0b1109fe14f827ea733105446983451252349c155857310a94e5e46e87c923314e560f98344a72724ac4938849235d4e4646683ab0fd54e3e13a8010a71b100c2008064a7171efc0445389925a4e1e2079385881a01929c1c92b124e103c65f53818a4a25da9bfc8d5187e200c50f82ad0ace216a949c93725254df60fa8774a4a3111c1b94e478532391a14ac29524a14dee13683cca6f321ec43e800ea5772e443328b8480a7014c95d528980a64a2294ac05325294a76029929ca54b014c95252ad80a64ab2949c05325254a460299290a553014c954441780a6105a004c053001146be02991aea2d3014c8b4519580a6465265fc053197d294e0298a52a167014c8594fdb80a63f6a8acc05322b135360298d4c9e6f014c79b508d80a642326b9c0531ae5418e02990629fbb014c7ee4fcb80a63f2a7d2c0531f493f160298fc49f43014c7d0401180a60042007c053001d004e029801290a7014c4294f1980a63c62791c0531e452ffe0298bfe9b0f014c6c34d7780a635da68dc0531a35323e0298c8e9507014c5414c4180a63102613c053184d30160298c049807014c6014bed80a62fb2617c053185d0196029806494c7014c5314a1f80a6287a9bbc29907f1489e1e983cd031a489a9bac5c10b8630529b9c7c510fe139c3d1537180a6015c0078013002200f43d1536f8e3a1ebc3ac4fa387223e8a9b6c38d17a54dae4b6811f12f14da61c59196a6cf014c8d7892926cb0aac1a550cd80a6004c86652a780a607fc9535363886e2d4a9b0c38711dd4d7e2e980faa6bb24f473852ab80a64aaa9adc171084944ce15682ab0699372637291331b914d660298a6310054d5e07d8614a6ab014c207840d077a0194602853b0cb922a645388a89d93014c47283770f4a3b243d0535391e20e44579535182ca45729a7c0ad01f53f860ca8fe0a69b201c40082cd04f54d2e07f819693fb014c008800f002627f29a4c801100a1d04165827aa68f014c3478691235e3f6a947c053251e249a9a2c16f068d422e029893521154d0e02988431e823532990c3a724fe2c4476d8b0d2642233c46f8b050fc2)) (q (ReplayFast.packedGroup 6 0xb4c5ec807ca9cf196432e88d50792201a9a4c24926921d8ca4a86130f56539c663850d0faa0654007801308ba53642e79468a9cf09249a4890d8ec6525430987ab179e143427c87d529ca243401c860d29b124362eb890d001d53960c6807b0bae196a9a4c61326920922a52cb9b294a2ec2a71cb2307122bc29a4c423291a3fa4a7194b30cb2331c2cc92d700c64d22a71c423153e004c32f84d111aa018c9a64fe985a63fa49a454e1881a103ca6fc4cf00c9537656994bf0cb1536e007859125b7175c96d54d9942e29ac8b58a6ea9af497c98d54c9a8f216f4a6454d5923219dc5b18f9116c9534e59e946d18c62ceaa68c33b0c29533e4458076a99b1b14a1ccbb311da50e2a65cb4116260bec1d954c9901e2dca124c7d90491531e06a80bea98b0c3474483768217042c51254c3967a203c59f54c185f60f641d954bf98a212b403f54bd861a0d22959d2b3161952e659694b7962a2de4a4cc23515f551a636688e70026003c7c35437967e4684588447786fa11da973c0b501f92efe5d5886d1749285659c8b41179a2cfa124c613084652341248bbf142a50dc49392e7126624d4a3452e78492108c50a8bbf0c2612fca4c92e7080a24b2973d437124e52344a686c525cd52661248423142a50dc4938bbf291a184c49c893728d3116ca3485d5293151a6211850d28d2173c2eb8f42a8d3197c09f8f4311ce3e1a50acbbf0492184c3f08a14a7b3003c00d4a158846523425f87ab0fbe4f6456986590baa285450b53d9a8d24b9e009800f219a285650a89ff1bbe006a5dfc2490846184c16982cf2952197c32c83bd125a4b9a5ddcbbb16560dfc5aa4bbb97762efa973c4f9097e1eac28687df0fc24556a2093d928824554a1f916b200111de4778d9e8493108ca4685090c2612fc12494b708ba116423b8a9f29661964366859929724b9ca56c7ab28821f34a5654bb861a35aaa5cc939296211c449754b7884652343d5845d08b211dc54f94b30cb21f84a3444778a12108c32f865d11a223642ea85cf0bae00e47a1803b0a1a11dc1bb54b58cb252ce2ea85d700fd2a7e009800f153e1342a34c6cd0d8a2ecc4768b6717362ea45d892fd1721092612494691ae611d449654b192722302a34c4230c2652a432f824901020de4a3487c911c23414a50c8b5125951a604084230c2652a432f82490cb20de428682c505a6021428484f9097e1eaca3494410f9a5284a56ce6522ab50fc8b58b9b175245545d654a18d86239c4a68611125e058c8ae5469918224dc36b88e70c2245740b1892c8493108c30994a90cbe19643ef94ad0fc20204288850d29520b1416782d3010a142427c84bf0f5651049ec86d708ee1f34a3481e7049111de23c8476a90f02bca4353d9a8863c0436193d91cca2b7c3ac94a0a7b350a447180b527b152b6a548081010a1f841bc84230cbe143432c8509128e52b436b8719295f057c0db54ad8a1a108c32f84f911ce184405a836b007212c446d54ab8b7a318aa1ccbb316ce2ec45bb85bd287152a62ea85d700f911de23b8718a94f3c0448b54a59746468c5d654a396d245ac5bc54a19d262e22a4dc06100c61092a45cb4d07de2c2a88dcf0129362e72309c6132236522c39b876d2942004409e81950cba314413c88030f7e1f4444654a186360b3ca4bc27303c9522e88d8613097e108c28884f929161f343f09496a9372eac4068baea92f06540088451058a112403a86a115761eaca4b87df29365104a4e8b77293f2cac8fa8af8a93b4e7c477549b8b9e1b0c32f894d077a24baa4cc92d077a197aa4bcabb1cca1eac56f87df288223bc749916b06fa50fc12486c303ce1d745c4549386fa0d12a45cabb063650dc32e8659027a0f2446a88d10b9e004403a82d303ca2b1c0f387e12925446e00c8015291623543b184d10846018488d8658a9171f64a45549585a60b2c401548b8c2613e400c84bf09a2108ca46806129160054008814105a61974400865f11a2173c56386d70fc252544968927127607cc795549583ce524e3d594699cca51a2a48c9431181523e4078de2a8d31d745af8b6f28d2186c56f548ba91652360ca818d0cb9522e00a801100ea0504165865f11b20792a44cb391676468c59f548782c20502a41cb9d29062ebaa42c2fb1a25520e6ef8baaa903077446d547f8b9e239c305547d8e4a1e229facb8b16762d3c9fa8b0ca8f72cfc5a98b11171e423c57b547996ca16f45ba547796c61c945b0547596ca2c446e68af68c271f643095473988224b2a38d3a928df0e541a2546d966616f459846138c2602140418019002a12fc3d584d108460184031850d0282117422c946d0fb61f2432e86c50b324d246968e65126a51647808759122a512ea258b5ea8db184c04280830846005400c84d100c2050422c84bf0f56197432f86cd0d8a16eca2a892d08ea249a6cfcba91736367c5d84adf97522e6c56f8bb0a8d33994a3450c9a1922ea2a35c8ed1745184e3ef8612a8d31d74a1954679d262d829cac3a5272951961d28344a8c721843f4546196f21ab45c95145a28a2dbaa2fcb8b0d5a2dc2a2ecb750d5a2e3aa2dc73d186d184e3f086129ccb39945cb8725172951665d78bab22aa2e72a2bcbab1b962e92309c7d90c2551565d9945511da2ec2a2acbb311da50e65b394391721514e5bb86ad1721) (q (ReplayFast.packedGroup 6 0x2a7c46a8423295a020c04091c329f22002abad3d303d94fde9fb8b1aa95b2a7c268806300c2108c2eb88d519a6470c40088072af64d328e1ca9f0b9e1f7c25f94ac95bf0c045954ac780ee2b1c54b4a9f95be334c3ef8a9f0106445c628853b125a31042868509124e253436391c30cb5367e10680e91c192a7e54f8d9f15be334c12487ab09a2108c03080630cb2197c78581410d421b143618015269a233c20b91952a935274a4fcb7728ab527c5b34d9f953e1f7c6cf850d09f25152aa1c0ad0071515666984232aea19629fbc42d1689367e6cf8a9f95be334c124954328aa1b143618c510cbe134454f87cd00c2018c0a0915d124e24b4682893b11d2107c1cb93f6a8ab2b7c66995430fbe092425f87ab0f9a143427c84d108460184031865f0282457400a828128aa2ecc73289271a0a25344748029286608143c4946aa8ab1a6c08e915d1cca1b34aa4953d124e24b44a683d7090a0b54102943325ce1e2479e8b3aa5cf2c8c5938b2b1bbe2ca256fc4bf15be55dc46a85d719a61344284842300c2018c2868801100e4d34abd94550d8e4b9aabec677171551562e785bb0f565152abdc141271e166432e55778fbe55dc3d5957b0d8655f4a5288ed29fa55865af956116d155fe40082cd100d55f66cf8adeaaf7334caa1557987060e3c57155778fbe2b7c3e6850d09f255d482051e1801e3ccc04b801123c155d666984d108460184031865f222e45747b78015269a233c3088f690dae2014042827aaae7084c0f2536f801e3ccc04b801113fe006c40f936eaae32de45b48b151b9a2beaab7c1f103c955b6040888d20d955ae040888caad32cfc74d8b10aacf04ec03d53fd86324ff2a1fc81f1d3d367e39c8cfb19a613442118063100e445c9c7934c95bf1f7c25f8d9f15bd4b9e32e8711030605026cfc5cf0f5651046cf916b287d46568ca821925ce0dea56fc7df15bd55960fd8344aac72c8c8d18b28aabf468c5a9542f977650ba56fc7cd1cca1344030911b097e1eacaaf8adf0d865104a1f875922d62e6a56fc7cd1cca143427c8423223612fc3d594e715be558c3ac8b9caac723b4a7e8b5f2ac32d948d18b60aabf1eacaaed44128862b7c749944f9712513c5c7555b81ce2cb2aaccb2f086e2c5aaabc30120d555561f283b6aaa718440568f86aaa31d049c78802aa9f1d041378806a0db04c409d906d00c9553632c818f0cbd41b6836807aa4f73bcc93d554b887a2c6a0c7c18f290d4656007919500ae0deaaa4c8e70c21551e5c88af90c4e2d9aaa2cb43087a2cb2aa1c4230cb1550659c8431169954fe5a1843116ad54f60078140aa5353c448c8c2d1e41544e5ab9475a04e2c52a19d43310ca21845cf5433974221b45d354238d8a166a124c7e1049134b618a88e111b50926a9484cb04912f6616582c5055d296ea3a8b749113203c5a94249911254a412484b1095a1754403949517b20f2433081951a590926124850d0a121f7ca9484b1095612b42ea8889097e1eaca3494230d16544c34d943314b6112400986cd0b35296e602840d0d16296aa89c7ab2a2650ce5d99441287e50cc8b58ba922ae2eb2a89c5d52a2654ee471860aaa73446c3ac9432aa6f2c8c1c18b0aaa6b0c54967553384e2201aa98c101017d54be22d9469832a51a2a96c8e311b654ae18e831b1f0d41de83b8b6ea9e7235c3a094f2a81b456ca06854110094a8e18792a2aa530924a93c7d919a55496a4a82711006201c2a0888caa47201c1e48660aa4306448ad551f964e203c594551d980a1034846551b8c8e20042cc888caa332d0474d8b12aa2f0d141a6831301ad323e49a8c8eaa2b1a340325513832a238c366807500260b4c3d454c3aa1a530c48a551196d216f45bc550f91a60c441898f86aa1b3a6ca85cb111d5e2c3aa84cb671c6e2ddaa83d18115f554160b7817106951176041845caa070e5ca5e55019666039c57248898fb22222a38c30d28e153fe0f2807ca9fb18a430d8aeaa9f70c046314d2d8b32004a444cd2d049222243238fe9032a15bc66992d70032331c009488991120922a7cc7cd111953de8ce8914a9eb0f941ef8b00a9e702fc03d48898846334c00b85d5111153c659c94ef99862d32a75d3a9068d53a688d891528854f8e16993e288bb021422e54e78c1a457433054b19726187c5bc488991121982a34c083031a31443304d2d849215bc25f842309f2142466992d7002e1754286888928461a2c330819528d252c436b808508b2117449a8d2ca963237c30888db06d632eaa34c195180a1754a34801308b2166436694ad05e252c2a34c68b180a1eac16982cf032a021436b8bf31cca0b14165946906f2310415781e703f61d745cd93ada75a2c2aa34c195010a1b5c4738aaf06d61842a11c249097e198c3d5942328d21f7ca2154698cc624543ef8f00a8471f6c3e48e6526935164486d11b122922260b2818d0281184e876840d081e0eec0328563100d092612494e70ec652549a486130f5624340ca94db0a1a1efc26787d50fa2132c03f888d29d653643288888921b092448694e6a5474aac1a54889a9b600e403f94691f0e222422d88d32846019413884012545539e9a482490c26108ca4692db29ce53a4a75859900261eac535807f29da4334a6c86c31d2646b2a76c7db0f922232a75c801100a23541e4865ea9d3) (ReplayFast.packedGroup 6 0x197c88b94a082bf087c25685d50cbe144400b8f6f02be12c43b69117049212fc3d584cb0fbe091c4a3850d0a121c643e6955c848f005c7b7815f116a12fc3d58477128a091a23bc6c500260b9c23b50f991ca43e223bc4770919144610f84c90a213d9e5d48b9b175a20347b34511843e12b42ea865f026e14449c2892c8a231f342885335a5560f327b3cba91ed62e6a171c40104d20b8a288c7df043e12b4258876d0baa197c09b9117049212fc3d593350992144403283d7275a0c3c1e682691ece004a9d6d4a51cca446c3ac93aca66b132c10f5255965610dc5aa4f7784320b52788c2692ba60aba457c58b0b3223023b6c5d5222e4954abf80128ec72e3c5ba8b651652478c57b46558ec6236a288ce65294e5162243cb2716e647d457a421f8fc2087c3e68487153e455412487ab0a2219543ef876d115e3c4496d865f00fa01fc1e1888d10091db63e6876d0fbe092454f821f0a2219547bb8f11125a4b6cae54f77843e121c92a87cd0fbe092454f85110caa45543d593348cab2aec32a91949e23235c32a8f109e1b0c6c7bb476d8a22087c3e6848722aa2a7c12487ab0ec61db492a87d3293e22bea178563285e19548ca9255077e0f54138827700ca05b4af288af29b50efe18e83bf00fa3c32a4fd49f266b573c32a83cf063a4cd4af18a16a93f0c6c13c8fa703c9510e0b680bea85f197c9b7c3c3100d465618d95da915f064c05f4511843e1f342438a9f049212fc56986590cb64e9caef8541027a09c428887df115e0f3418d8a1700fa4dba457c271027a2b4c60f82a929fe1d04ae54511953e087c24393a704e21d8c401876d0cb215043e68511055e22bc163888c8a23087c54f84870cb2150432d813d274e09c43b1876d15a61f3460f87d129fd087e3ef87cd0fb22a7caf3848722aa09243d5851120b6445ca17892d0f56092454f91550f9a1f64af384870a22416c88b865f285e1a6c18d83c3232a233ca2886c50d86004447482132b7a087a8caca9f090e09248aa87cd0fb2579c288905b0cbe1eac88b942f080a0c6c8ca9450848708541b9824303c9465635087ab0d8a1b0c8ca949ea85f0c6c25f9443294e0f5c1e6827300223d9e36694cc8a230c6c3d595eb04da0f3420682a50802529428888cf2ade0854a1788ee8a2352940f885110f56236c0ef8f66a93f50bc477949eabd7196432d8563026e0192af4cb27086e2d42af3c487153e455412487ab29ba416c96d95e5942e284caf1c8ef007200ec1be838306e22992af0c13d07a9577e2438a9f274e103449655dd863a236aa1cc861113950ae13681e4a847234c18d959c890f1f842434a7785f2318a243c7df153e1f3424384230bae2354ae887cd090e2a7ca1c84f9084614242eb88d911a24554124942b28a21a6caea9423184a004453b823f2ba708bc16a542b942e284c01d803900fa27fc03f807b003650ac5e654398fbe1f3424384f9084614242eb85cf11aa2a7c12484bf0f56572cae8869b28725754a1191e1184a09cc10995bd847e0b52acec07d00fe01eca6744878a1a121a6abcd5714714d8e9b18b28a9b32d3c21b8b24a85b56f45b2537b87de3e42612c8d911aa574a243ca9f099e4e243d58487097e5672243c5cf0bae1eaca6c87d1099e236454f8249090e1b143638653184a0042243c50911b22a7c12487110e1e50b424381b526f5576e13c83d4abb32d3440a8b50a6f74dec0325527861e1cf40f98217292d4556a93850d22a9574e0088213292d45563f09154ab9b19dc5b151558f9a1f7c8aa421f8022087ca4b5155aba61f6454f8e3909f20924ae692db097e1eacae58abb0d3650e42e786590cbe445c36691e104264552aebc65307a9574e3ef8a9f04925734aea87d91c7213e428492db061e12fc3d595cb157607cc34d942323c2574c139821311aa0f548aa8658abab04f4363865caba7525c10991e0a92f525c00855d1957601fcae7c8012afe2232ae6c30f0ac6108c955876d079a3a84951813f0f4e09c413694beab3f567c07e4f4d810a3d32ae5c07d00fe01ec8f055c9a3462ce254fc7e1153d571e6828f6ea90f020ca434ea3aafe495475155c58bae5532ae1cb4f085a2c92ae0d57d16c156fea568b78ab7b2ebc33b8b8eaafb55f45d24f0b91b2197c88b8f0aab772cc48b58b32ab732d148b58b46ab6f2464a7a8aff1b4e2cbaac0d4f52b022bfaadac313142d56ce48c89151e42203c59f8cc316a556c62e786c30cb156be02b915b06e156b6ac388ecab5702d401c532da65a2c42650c5cf194156a64689116ab4f2d0c59b86771661569659d8431169d567e0c9959eab472c843568b1cab4310dc597559f8316197245cc6c711721972acec5cf287122e60c18714848f22e41238492a4ab150492a42e385c60abaacdd38f29fd566601c803b005148be2a0922eab2f0c341cb8344ab2b3f34341559382c63c2aab6c5cf010655b4367865a953f1f6454f55918a821b1432c54ff90063afca7f888c810f2d145ab8b4b010e2d1aac7c3b102fe04aaac6cb711c862bcaac5ce4315e956265ae8b6d1612373457755879eb22ddc5b3861d15f13d66a7e8f58ab0b0edc1d982bb04c9560e59994ad1d3556061f78b2eaaf731c45144fe782c63f9a8e1d1c3166155de46c8faf295153e680b8ac4a95b2db433b8b58a3870f945814a9f8fbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ad61c78af2ad6718a457956b18fbe1f64a5287ab2d6223b457d862916d11a1602889fb0d094e6e2ea85d727355ac68d187df0fb252943d596a311da18a457b56af84f20792b56c39115e1519ea338b8aad5718ac57d56a997422e545d28b612afa3a92b53c74103c940e65a9903916215a9638784ff28fd543e0b38169068d3d964698f652a1d5a8e5b291a316d15a865ba91a316f15a7e1cd844706e15a7641a965ca8570c6ca1555df8cc205bcaef569b86360f4a832c19520c95a6616583ce9c77196471d865cad2f09a41e656958b7a2c6a8d6c01323595a4e9c684490925178e2f188ccad23005406b568f9cc25772b46d1c11bad5a2e60286470c921034138953311ae0f4ab41c42b086210f45aa968316555666473839b1c22221cacc568987b20e34233568796660bec5825685966e0bec584568398820e6c6b34e11862e3842b40d38d2c7159fe10c8056acfb0cac2f8567985de59e2b3dc2f30742250c9d4848eacf30e842088943091d59de2fa85ed019e37d2b28c8372ca159d61388dbd03e2285ab39cb0f07ca2cf2b38c9151d3e569ab37d1ab1b7d59b63a093dd2cda00429e8c0190e7e4f42b36c87d2aa159ae4a18c9cacd30e0c58456678b76196a0f8c1f104de0abab32c87d0021598e59d966199862d3ab2fc13729ce58140b48714acbb14ec55d565b8a7605bc03255e394d619dc50c5311863a578c988800eacb3507429d8806acaf4d140325655826e1982a0ec30f283a0192b29c8d50c9654cab28c40705de09c40fd82aeac9f173c09f831d2bc633041ea86cf04ee003a7e2c74106363f12b26cabb1e1a14ec9c6564b863a578a901c439240521d643a84d90f0d5926224844b219912a626b84a8ac8f114c22890cca55f0ed495783b2ac8b3bfc47655eb8e7e150caf556438c562a92b20c30f255658e2b1fc3091c1958f6046808f08d9482eb1c8fd9241558ee8d7892ca2971a048a55639879e0f3409b9630951f1cfc54756378d621acc5ed896b0cfa58d61f98918ac674ea4186844725860f34b18c27100c958be405875a8f1b00d4019878cac5b30149d3562b8a7615d2740c3f71d0138d633d8e3482bf1eac25f8e8702bd480e7839202ac53130c4148758a95f10144974183830652bab13c5b70c5a1c3aaf2cc2d2bca30d2b12c0dd06ed4e469c88f90ac4703dc270803cac434f6c1ba52a5a54a526cacb561f8a7651cab0ed61d04023014876561d855220e439981f9235e14ec9a6561b80c251cab0ccc8d0e6a550ab0bcc051259585604186c71db14c1698283d2ac271ab45a356118d0219fc6df560f8cc20594859560d8e4e1e1a281c6150a06183a54fc5cf153d582e2eb8ecaac130f9417d83b08ed71dac0af5607a71a4f9ab02d3a70cba23643fc83d2ac0708146e553e7862a4f9ab00c54725b557fe09b8428a9b7536c56955fd878e14f433043bf8e660aa4a9283bf21d95476a8e8926abf7114c2288010abf30c6c1ea82d5027a00426dec31d1b7957de71c8201180957d62ea95eeabe74aac1e755f18bae285aaf7c543097a20042cb95ceabdb2aec13c81e50a82200c168888c9e7f0c3c09f8f3f15a557ae27084bcabcf175432d8659026e14dc03255e58cc6148c32c55e3827e2b4c8e283cf0cc2539c0b895df8aca1a7a5f0cbe100fd433600790ccabb717542eb807aaa7323641ea5515a4c61a7a90dc87d24353d5ea4a8f56a9cf1a24a8a53dd8a8221ec4004511889214428a0c3f522814a7647393dd25394d2629e8012a33f018c8cf529d919e13e430a4f3f8cc215949558f119d420f4c165827c8a1b4b4c07d4509855210a227cc7350e6e00e2258cba319062ea2170c5d5002604f433042498f9a057e3f087d90846057c2b784d10baa12c479f869104921a2c27c850d29ce4a72124c7d90846057c2b784d10baa12c479f8661180a142496b84f904921034a99813d0fbe1a6c2cd801305c23c4279fc7e102be15bc3ec84d10baa12c4820868d0846198400b850d0a124b5c27c84bf26920504a73808303061c5ca9c8f3f2b9d54e63d58e650fbe561ca9c55d396aa0fbc589534982be15bc3ec92d7084613442ea84b120821a3403295331cca198c25f87ab0fbe4d22ae6c8df0c2946368c68064ab7b2d046618b54aadf236432691c4aabb237c98055099cae0f32383c7070925222648c89152a1653a41f78888a9d32c3c6d38b50a66b4a8c187829d26690efea9982710c9e1504aae91c5077e0f42a20c03d007218328aacb6d1612454c5774ddfa71a0f426b9c9351ae512c63f084b08c8b2e4c59b8cc3169512c6258815f22aa19143ef868b097e1eac26594411ece3a4c5c48b8f1bbe2e325f9c2cd05922fca60ec40d18394a763318bb3097e1eac4769508a2ab12c4322815f0cc612fc3ef84cb29d12a7e4738efc8cab30b458744b18c8a12c40af8647097e1eacabf94a129fe2ecc33188ed17222d9c7938b768c8b057c1248a9f22aa15bc324929d0c8a1eac2688655063a0c6caf2555d863609b41ea54ff8d9a1b3c00951a591c24692a66c5991115528636286c70025527e18788daa8b32c8433b8b1aa75b57345c65385861e0ffc1d18f6e82bf1f840af4f6f879a0b04247451185d6124a10fc8d30799057e10f84ad0baa057c32c44778e3e2eaa123c2f3073612320afc21f095a175400b851102be) (ReplayFast.packedGroup 6 0x2e8c432871d15b22a7452c89110f5618dc5aa838b09fe2ddc342875907da06842608469085649541218d8b159d090e46a88d111b217542eb8a1719ea090c601959e9d8b1f7c6ad8bad00a62ea457c815f16262e8cb5887ab04923b1497090a188be2d9c5c8880d15b22a7452c8dcb28720ad455f8ad705ba42844e0536d901a372ca1c82b505ba26fc56b90471b614b866ad87ab0fbe5ac45d6815f1626014c1248ec517222ea44068ba315f225345aa892715b22a743318b67243b189c1c58c87189a36c48428a3311963fea762cba9174621943458ec5127624bc90e8c409d8b2be45b380cd16aa0e2c9708ec516814b863458ba9174621944969387243b16c4a8b8574959f16f46e5943918c647d415a82fd05fe2b3a6c5cba91746219435095170cb113fea8b95b080a7356c5d187df15f2057c58996b10f56362c5c884ff14c6210434892e100a62d9c0a3880b0e3a2b6454e921d1682403c2e185138e3a144a90ec627026e58149f386a11656487484d8b76a43b173c660865f2c924872970c7e316262eb44a68b55242a571c5a0521594c61a44281ca1f125513fe6c58d5b17461f7c38e815f16265ac45b3850328a22d0427f96b48a273134519875889ff1f7c28192e11b165ac4a28961b0b9e0924b5887df2d9a310429d962b1d46197c27f8513119e5b3a281cd5b15f2362c5c88b670c4e4b841248ba30fbe1c740af8b132d621a3c6028691242a594c62082ed01b62d040f896b505f6198c56c8a9d0f56173caf58503142e2cac04d83810bc6321c6e88a32a5c3362c3f187df1ab62eb45d1815f2d6225345aa92e107ae51fcae252159ab62be46c58b9116ce189c1248ba30fbe1c740af8b132d62198c3478c050d22036c9b68c4105da594c0f88b41242a2cac28196b596ee5a962de900e8a07173caf58503142d485617d80cd07024852281c5cf11ce0c6407b85030c9202fa9b6cd8b0fc61f7c6ad8bad1746057cb58894d16aa4b84b6a83d72b89362e6ad8ba30fbe2eb40af8b132d624db453188411b162ddc531814710161b6457c8ad914b224443d5863716ce1a1420b8b548d0b1c743ac84c30716033472a86b90d09362e3f18b130b9e1b0c316962d1b162d045aa95c787b257129b6d6b10d16356c5d187df175a057c12495c70fc624b420b83d7270e57145aa4d5b82be1eacb5a87ab1ab65b8a4b3c96713b9356e3d587df2d62057c6ad96eb2dda3824477936d0c2e55e41c78ae71276561c36196a49ab71a2cb6496e51ab62d72b71ce092dbe5b8c57456edadc22d92b75cb032dd33be457056e7961a2bcc8c08b60adcb4604b71ce9315dd5b868c08af6adbf18ac3148b5cadbb2c243158ae0adb72bfc1c78ae4adb309c46de56d795ee3fdc5c756d58d1e4e1c49456d3980a247c176848eada30b240ed8226aceb064c36b5653880a301417696532cea1cfcaf756cfa2ba1842b66c92d2d615b2e09f807ead932c0c7498b08ad8b10e47df55c58e3a2c4c54e8a59168210c417d88cd1a223b7425194cb076202ac0e382b912b626cc4de820f230e3a42a3fd38728cf1a3c49352e192525ac2656c53b270d1e9e531892c89632d3c1c68b0c82bf5ac43ec87df0f5632b45d18bad0e3a21940af8415074256b449684b117523ce4a3f8d332d9512c61d084152d92105497042398b9e4e6a0afc7df0c6e1eac1908cad175a2be40af84b1072e0c34b588239175220345d188650e3a1e9c205875b0fd2079c29194bd2b8a35e23d3c7a72b2d12c65d4880d16aa2e8c432871d165649541c287590eb612c47c087e91136155414a857b03da48d44e889a88f4f1f7c5d68ba9101a1eaca334239975220345d188650e3a2a7452c86370cc61a3c602868b16ce46bc0fd8b910c4e565c5958c87144237c42588f810fd2126c4ab889b0af627ac91a415f995a2e8c3ef871d2d621eac9a3894d0d165b14030963b1016057c3ad87a703ce08e2b65c3451e16545e2918d68a8ff202ca33c78b174532b6b5887d90fbe51fc20a8cad2b5a24b479c83a12a2e202c73287ab1d5532b6b58947f082a28fc3d5946719595b261a288d90ef9519e20a95ad147e0e842e7877d2d921c74a33477d882a0d141a683110ef95b2620a95ad25c34b84496477d882a24b441f8a6310823d3c06a954d0a861df27a7c1371e9e5072ad6c3a1082a301434881fb2a2d55265da88eca8ff51fc3d595ac84730184b1d841d0f56565caa486a1179e08e4189831123f508e65e780612c7610741a2834b047203540b091fb0cba1d043fc81e4ad8f14cc29b84f2ad8b1a2c5318249125a1a2c94791af1242571e2d8962aa8ff5ac43ec87df28fe5ac43ef894d0fb21eac9a385cf2d8a3cdc493892b1e72102c8d788ef18424e7c32f88e72b8d5b163478c05235e07ecacb949cad7f0e444775347a68e4a3aa3fc7ab0b9e18b43618f650d1656c421196c30f4e5afc557839728fe398425b874303b235e23d3c5cf0c5a1b0c7b2868b0cb656c4af5853b235e58ec4208a630f4e04d41a581f328815b0e5a98b652d8339a457b56bfa866148c6b48b5126c22c9ab55d6ab17255ae65c78b111fee2bdab58c7df0fb25294b5896b8ad7b5adc5af56bba8fe13841cd88e7110e3844ae556b98f562d7c47696b78c522bc2b58d6b10fb21f7cb5b94a4ad6b2c34b5a88eead6f1eac5b096b311d9)) (q (ReplayFast.packedGroup 6 0x2d0c52e8aa115ba2da45ce8b7928c22d5ca9f871d0c3216f44668ff300aa17e41808307061249b406e84d709b22cb46628c5912b2255c167899712da116486783db02ea0ed412b8978a9df319c48188912e5e53bcad3944b0cee19f433d8b4507be378c415976312162344470865b023a34dabb1ca39157201444fb8971138a2d14adf86ad0862185c57481a70dd611ac2d2807105bd53be633889129dd4286186865b11b60584a02834703f64282bafc30d0bae175493497111af153bebba94ef14622ac4bb18b329a6f19dca2c8b4527ee0c0469b4c67874e319aa89c8df120d319eb9789032a26319c468865b0cb224fc1798c7f1ada125c24a8163031a109c03a82a90495319eb978c66aa2724fcb978c690746234432d865902c2285c9d4853b0ace16cc29988bb118a0b1c4474161815e058406b4903aebe24fc331951312061912b30c90b0c2e5dcaa89c6632cc1240e48188df2ebe24fc331972f2ef2242c1d29512aef318c4481577385ee232c609834692072244baf893f1206198cb9797652edf23847455765aeea5d94a1d976f2ee9240e33197752e5e240cbb286632eea5de4bbe9772af030bec6905773aee65dfe58a8cc316015df68cf935b061a0d1c1a2816f01ae1a7c00b80ad0ade15ac62c8cc5045a0b3c28d8459010613caa89d5132ef756dc5a15513873e544abbad7691661409e5ab953f204d5dceadb977196f236cc57d575fae5e5d7c33188912eea39c4bb855139eea56dca895771acc20e7cbb9943b2ee15de6bb496610c2e5dbabbbcb3316622cdc6d98ae4aeeb243c483861711c2237cb3097712ee728c45588b3316622d0c59c930f166d5dc632296612ed25dbea778b2d16f25db6a30976ba1362beaa77d4ef19865d845a3576996d25d9e6618b44aecb28c455897651665598659d966117495d965a19763a61e2ce2bb0ca35156a4c3abafc3a72e5e0bccbaed75b2eba1a7abadc5732eb55d760b8816b092d5d6e2b588c4aeb32d74babcb092eab2db472a8aeeaea751b457f97519b622b92ba7c41302de285aba6c91916d15d2e5998b6d168e423c57557499616203458757478d1e30148d782ab12515d160b181691db219742c38714ae874234a3391ae9173388c3458d75188230842b688b91c755d061ec8c48ae7f4d8ca3d573d892e11740c38074ae772d3459c8b0b1712428c578552992661a2c7118927235e159c2b688b92a515ce66b98935074635d420a8d27180a5cce15591332e660d12b9bc71d1bcd5cd6498940f180a4e4ab99c0b101ad5cc65d2880f16c235045c549bb83d226eab97c7e100a55cb638e96a4ae571394270854726a15ca61678226ae4f21945d7556b810655aab92cb4317265c8e57d8b57162a5c86a9f908ea8ff51fc57d571f8ae6216a369c7370da54f6600893d8abeb31641028bfca5df0c449774ecb8e661ddcafa820103f24d342a0971f29523b2c03e571f911a3d9ab8ec03918b15c6e03080630a761a24b648e3aae33468cae2571781ba081462c8b2c950f2dd45b28a87171d356e0078d5aae2b079c06094bcab93572459f571397322e5ca258eaea88b5a84b5191a314aa2b54a22571183a600eab87c01701f5552eaa58b30ae1b21b45b15467909a519a9a8c65926a21982b85c1fd055d58fe183963eaa9f301432588412a9d5c26216908eae0f41ac5bb5705968a2c0471f8ae6ae072cdc5988aff165e045457257018b26151ab7fccbf125a1ddc154841eadfb2dcc6068af4adf72e340d38af4adf307fca8156f7971e2d945a98b11022a2bdab79cb5f2de62d82b7acb3128da17bab79c85f1ad15bc6876865b2ddf0aa4b76c16300c926ee2338469056605dc4dd56e596422c6c57e8db115c55b8e585871d16195b3e60289232d9b07ecacb56bfa1661fcc34696bead93539c99e8658ad7f04c432e56b18e4e131a756c0b51d5a19842b2865aaca72f3c8cf960eac97560c582560f8a862f3cb0793d0ac933abc5cf4f678e663d9c4014f738e4a3dca545c5411515591626b8c18ac370cec32d51eb801e00448f589feab8f0e840f9834ca9d70e84a7555c5a8f2379c59454218a765082acfc39b27fa0dcaa9ec2ed091954a603085731c75545e1be8376a8ff2da45bc8e5516294b862eb964aa43b1ccc9ee50e58cee2d82850c16308493fd62b286609ecf14643bb4f1b9b0e4f72762c3df1bc60ec440590e49c37082c4a84d8b96d2186c5bc4d5b8022004c4ff4cf5a75a2eaa674d53d0026386a601d5292b4e512c9d688151bc62d1497e8b4a959f06d438a4abfa9ea245a547c12b19d20b7a3b6c73f0a861db251fc8d5027e3c6c6de4a1791a60d1a4e8c5d5151d258e5bc95bf0d0b2d1c6618b328487219c55582b5113906a60d48e4882bf05e40d54053ad621f643d58053173659143d58af102be316c585415f82be105451f415fad7e2d32029c7df0f56057c6ad8ba3175a2c4c57c80531752090c85087ab0fbe356c5d6815f16262be4029824317522e8c5aa8b671722069c1c5880d15b22a7452c80cd0c4e50e416d921d023641344b144ff9fea136a121c7df1ab62eb40298ba9101a2e8c432815f16261f643d5863716ce090c22f8f671b9650e426182b5157e35a444d82dd0af248d44e889c48487356c57c815f16262d9cb58868b0db21f7c3ec80531d8a3ce45d68ba9101a) (ReplayFast.packedGroup 6 0xc0463194c916a13c86b97890312c6344cbcc8f2129931ccc1d292a70c66234c6524f21af1e3c84a47cde31016547c18088cd0e3646f297cc0cd0c3a373484c83389a275cbc4b18d1311c20e7c7744f21a992378a689d79b12c6240c93d8f211a2628c45588b3b14ea51b45978aff2b2a2c5a689c63729ea344c5a78b53168a28d455a8b4716322c042de8f751b932464340867f228e3a7c6df899113125dd2689d4f50e665cbc6898dc9163a2c146f1880b0ee6079c7484d139a262d826e4c73324f61b64b978637291e16f46e48b11145229b45548de31986202c41288270cc61a044668773179e36fc393872903ea4be45094dc98c6e1b64a4785bd24f63724bd0cae3144a29a455295958b122332a47d4f514722ae45818b1b16ca24641bf8de30abe209caca4f21a4f6534c93d8f21169e2d145a394ab16a13c86bcd8f2116ea523c5b9579f9622523c587579d973e523c5d0578f96ca523c5b14f21af1e344c790579b92c65e66b9791d8af2f49ec5ac8b33168e2c14a7a9795a2ea2baabc9d35b070a2b82bc7d27b2f1e2bfcbc8cb171dd62b92bc7d4f51e425e3c57e917515c55e3e2de8e012127318c57a4f2196062c6c57480e72f0d258e4b18b6916f216f4a308f212dea2cb2790cf2121255e362de96f59c9e2bea849c96316d22de42de8ba516ae2e4c5508a5d1686240c3a28637162a0beca30953f200a233433c80550e4e1ca4a6080a521254d161ec971692c7258cbc14dc9819a0e2c8d04ce5aafe1464403496392065cbcbc68ce512c62cdcad38b330d5a1864597946d156228c448a8d590e665bd479385f9123238ac59e855509b20fc44078dc8a5d718649754963af1a258c790c399061a5d7cb7793450cb5258eb9789032f1a3394ab6943b12c6233c790867719864bae33b92eb168d258eb9789032f1a33944b1894b1c59258eab689631e432db45a58e011641258e4b18733106246f24b1c67712c6246466185bd1e4253ec58c4ce596b22d745988b450d5a50ec9228ae907320c34baf81a72dde3394373578daf0a5e22bc5c8e1256d5e26ad395b6af0b5224ab697652e335a14b5dd4f5169645d4584556d95de47a4573548996ba2d145819475a1462ba284cc1e721314c067008aeea48b4fdc58d8b4515d20e1486ccb5d168a4364574490392064914a3a85cf11be4c04269862f173a2e94b978c571dba2ebaa3ad24516d22de42de8ba5173a1c745a189032e5e2334807863306022c5459692af874a238448551d9927a18cc8ec890ea48b240cb9794750c5e49144a096baa48b240ca3a92450b9e5224b8c8a4917322b245af8b4d07be55046618de30cc61a0433f880b1e02203c4138bcf2b225c6c4b8956d23d6196c4de82b1023a4abab8cd2452e3251d42e7890311be18bc30780dd248a5cbc74591a316a62ca4bc28af6af0f0c046ff5785870a3acaa3ac90328ea5df64a0972f2edf18ccb5dc3a7121d51d648194752d762dbc31985bd172a2ce45a683df248a2e645648a492e5e18dcaa08de319862094413868112ba25c44cb89bd2eea5dbc591577586023cf446683b1219e2a9c106930cad774914b5d9488ae4723841cc8906ad774914b5d971997423d745a7571785f645d2700c301070a3802b5dc9030c665cbcbb7871d248a5c62b51c5bd2a2749ec4665475a48a5582946c4d30b3a145a922c903251a240c49e972f248a237c3178904a48b240c922947523b35cbc49e85b70e2e1c3c0b594e7036e020c04091d9118a230c41b888ea8eb18cc4815245920624f4b979244a6b70dfc1c08ae693f3438c4fc53458cc2467c2b2935b268a1a7a6e8cd2115c9344e586978115e530d65af8c3516c5240e4818dd1074e5e0c1d3944f1a260e9c1d2839f2e7e468cb9d4dd1ad76240ca278dd12d4651d4b918b42a8eb5cbc481944f1ba2252ca89890328ea513ab51c9032d46513ea278b929ba33744b5dc9032d51374648197172eea2d0c52e8aa115ba2da45ce8baf2e4e2c5438e87ad05f62bec06696bb165a0e0446685e3005637440f5905d1be95aee5b4890316865aecbbcd6a516f15dd6b8b89032b92319c33b9569987655a2b5dc5cf11be18c4307860b2d7603e427284e1089a4782b8bc9032d475df4b518b4316d22e745bc8baf0e3a16f446680551a220c04b8b56a3920651d6633943b288a428633b8b6f15e2451486a508994aa2b549874c67ad462d7a481cc672142240c5c98b5d166e2d2c1ef83a516125a148ba8aee9207428463389031a272d0c5ab953f074a51d2481d0890b9e42846338903074a344cbb2c6772b6d53be318833b0c1d42268508c6712062244bc1908917122d7459b8b6d0e3a16f4a77972dad0a2332a77c3991bce2c82844d08916862da45ce8b790e3a16f4466900f06022c541cc8b2ca1130e948448677073e5d92850d77d29de2e2c5c4871d166e2d745b685bd2142403c58450a1920653bc5c58b890e3a319c5ae8b6d0b7a2cdc6f38b2111c25d7c85054efaefa53ba689cb31168a2c0c17d84310cb6047468954ef98ce5e0cbbc94ef16862da45ce8b792e5a2c52844cb3116be2d1458182fb07be10c438e88cd0b764222bb1cb3116be2d14bba83df0cfa19ec6f1882b2ec55de663397792f072e94ae09662aef35cbc6449778addf05841a3834929365bbabbed72f19115de6633863729de))) (q (q (ReplayFast.packedGroup 6 0xdf4ba581f51eea52243ba81e52e3212fc10291550d5a042c1aa90a90bf20ecc1d8901727ea2b8c59380e102fa5e7e12f8e0cae8f0da4b978f3711a2241c493892b055a491c42a83a7074a3caa6fec3692e5e1a3c3488dfd191e5d0c65f8d4d0e36233c482973d8c625d4a6fec3690d1e5cbc6fe9747235e0e94a3288d3120d37f61b4972f1bfa30146b982a705561a3c62083a72da65cf41254dfd9cca5cbc6fe9753a4f65d2ca448f75290341acb8c524786d25cbc49897bb248e4ae447e533196625d4c59b52478e66491a47ec9311d0a20cc4948c05053e2fe4669973524f61a2c73882a51d9e13cc45e887d118a0aa41eb86910cc6309c06d974b1eea520446788070c9e234c46888cf117a23145fc97bf06fa23f428e823703ca00dc9bc80bf01ba586cbcf933116115e7ebcf88c706ae5b92bdfc90f0a2a094aa40c9050a2a0934113954f0e825202bddc369184e5cd449897bb0d16388c4938f2b1a3605a40b187150b5e3b62bddc36912624ae41b489311ce20da4b9a927b12625cbcba597bb2f7b42344219247124e233c6028905054a0aa446285071e115eeeb9a89312f765ee661397b929115eee49889271e6e24ac68d884911a217540b1890709a2197476c8d6d0b1e161c122851aaf7339943488c051a360bbc49488bd1d9e0f5c154888f05a2092c1be979f160a5ede5848ae124962bf2bcfc8cd066616f40668aeaae972cc459b8b3328da2b9458b86ad1c9d5c66ba58b04ac372d745a28b03211e2ba2923d467108635327cecafd1642423c5714dff932204aa481cf9d16b10da6b97836911be491c317890b074a0da446f972f248e18bc485839f06d2173c46f92470c5e183c06e89032e5e241449e890b196a37fc39988db016e0c7c0eb8773107a539cb0d4dff86fa37fc5a18b57162a54fc57d9741165937fe93d8dff165e2bfc59f937b167937febda979f1bc637fca8f5247a48e0e9c92383a52e315ed67598b18af635ec49a857b39dd22cc45ae8b4515d253d46fb57b19d5a31442a384f92f5d5c661b486312e4a491c1b485cf11be183c06e839f1dd22cc45a28b032f0e2c6a923c3691ce6240a242c48504a53ef65988b5d168a2ba41ef8431034e11ac0ff8fbc9dd35d9459b971915dd258e1308dd686d35cbc4b183690746491c77457af8ace1dc2774d72f12060da44b18ee917262de4a30805501ba5ebc5968c732ede3312bd7cb690b7a2e4cbd6c6192ea3390c57d4ee9ae5e240c1b48ee92ea256fcbd38b74af573abc5b957a79d5e24545b9880b0e6646f2ba8d72f1206258c1b48ee92f4e59861d188e11216185c70d85bd2ebe5d44a1997a92cc22e3459b8b8b0e4a4e464079390acc3242c30b85bd0cee356438d88cd1cae5982bd4cb8f285a517486a8af6af4f5cbc481896306d23ba47dc8e1aaefb1c6c4664e1b8746386abb7c475229f07fcacb4e1b96c22d944328b5916ba29f455c8a391662386c8a788e12ebe5d445b19477101e1fac13093911c07172470157518e663bf2954c1f9255106a68a486770c321ab465b914d03513ee62de943b1f722cdcaa5cb1715ca1ab47214fb9a87616f47dc92c7964a517cac64fb9a8763ee41808ae316425164b334fb98b7a233438d8d5925da5164577843d01ce17f43c2835c9c372cc45b08a3915722d7458d8b652a961ab4180914f14fa28e4a1d8ae91f72039c72184d706ba172470d436992c6240c3a2972f258e23841ce8c7312820da45a18ba514ba2a845b48b9316f22c54a3082fb0b7a318cbbc8bab200a1c6c33191112736236c5e7831714bd0da64b1972f258e31cc4a0964b12c65cbc9638c7311c20e74485861712820da45818b0915c219dcb33c6ad21a90da64b1972f258e31cc4a083692ca72cc459b95a728da5d421b4c9632e5e240c9638c7312820e7486588e10e8a4e6cb33976f0e66594c46d9111062e2a8c1b4803708f60942bb7c2fb2efa5dbabd2d5c11d355df61f28e9b1f224eb2bb7cb8f14aa2a64a16945d2009599e1f28b5d29aa3a6c399965311b6444418b95e2a58f258cbbe92c6ab2b2504bb752c7a58e4fe65bc8b15165a5514a4c52c792061d14b978ee9258e1ccc9fc8b31166e54369768b32a7f3565448187451dd24b1c399972f27f22d849768b8aa7f3240c3a28ee9258e1cccb97863727f216f49768a45158a2c845c78b091b9310f41f28dc8a7f318dc51c8ab916ba2c0c58d8b652a960f94ba686630cfa3a7c8a78f3d1322262408e96672ee94b1e93d94d32b2a4fe45268a9116c257049638b8aa7f354345818b6527f22d8aa86c5bd18c633d4a864ee992c6240cb9797a51dd14b1e9638b0caf4b1ccc418978f0ee15e8e59b95a72f3751b4bcccdb115fd5e3e49f927f05e6141c462448b96062c6caa5848aab2b56fc74d8b049dd35cbc48189631a2724fc65c82f3074e233c468975d0cb2196c6b68c7f18a2125c3b8816310a5258eb9789631a262d0c5bc8b572b2a56cc7748b2cab67380457d55959a262d5c5b48b43162a532617d8f2187b245d457d4d1392c65cbc6898f211dd323841cc8ee89e43240c4b18d132f325cbc7908b3b16622ccca368b1729922cbc59f88651e0e29d45588a312b662cf433f880f1f22318c39287eb07e20c1418189711b7e26f44a891c109ae33c2790d72f1206258c6898f21169e2d145a38b190b7a) (ReplayFast.packedGroup 6 0x50604f9584816f5cbc1b48f37190e4cc4b978369248e050479b8c870b9e237c79b86310c1e182c485890526a2138484a81d7084641cc1cf833b048a3cc432d8c051246247c0f882af28821ffc05b8f5a83af237c3998839225e3d6c05b836103ae0c7a79bc9330d163cdc4689204990f5cbc1b48141190e12ec8459247287649a497b954b273750ec6fa8b6116e2517c59285bd2b194bde1b48141268e0e64186975f2d9e196c32c81610a7646bc1a34df590ca50ec7ba97bb25ee28f455e8a81168e2db458e8d7f16de5f041808f8120ba1c741ed83dd1bea233297bc8652e564bdc573977716314bdeb9e85bd22c6219435690a924de19e480b85f919aa136426b9645034e380451780e116461c743d688cd060e38344ab82d9048625b414c846aa4d350ec5c78b3f14aa2a645d08b6528f22dd45a98af728ba2e6438e81a7119a3fcc2fc830706121bac79784d712a636b2643c36902825cbc6438dcd8e6620e43b884bf24d250ec5988b3315ca373457f526990721ccc3b8877303ce132c25f908b25ee238488897112736236c1cf9268a7370c5c88f8a131422428c50c52f7a91250ec7ba97192f6e37345738ae322ab0f647484c8786d2050484592472e5e5cec643915516762d845a78b0d268a2bca8aac8e1146e5ceca1d839f273645545988b37166651b45978ae515fe1ab40d380cd071636c42fc866309a6196484a84230a3600fc08d51558e3a52247cc8b0916022c14a408d1105ee0814b1290a89f330beca40978a990f49ecba58f7529125c642de88cd0e3a4fd251bd155167d12ee39988392c3a1dca13fc43129810506643814104fe237c2e7865b1f324bdc05a84f91eb60d84739427f8282321c1b4827f126624d4b97943b09765bfca5f8b31166e2ccca368b2f15ca2bfc35681a7019a0e2c6e6811b0bf21bac25f803f146d5bfe1cc975f0cb605840ff94bca97f0da413f8933126a52fc5a384312e3152fe923827f06d224d4499948909762384a1d8141190e5cbcba9979f0e3644441cf939b0cb6196446d8317297e1dc4b7f8be1109a04c42a380fd269208641b8842b27ea1c945a88b0f211e2e32bcfd4332ea616f4be2979f27e95f1621897c3a01e2c02bcfc39f0b7a28bc2de88cd201e33449cd9685060e0c245548b0f0cb21ab429185f92f3e1fc2ba9c5bd15e62b8457a8e458e4a403a25dc36904fe24ccba58141190e0da413f8933126a3dd425d97192f820f5c0ff83a51c8912ee1b4827f126624d40a08c872e5e5d4c25d57bfa1262bcabbbce0101ce42a45a5575383fe0e9472294ef92423f948d74e45868a0d3446c81610cb512ee7ba97bb0b7a49ec9fa97b72ea6424c3928235164d050664381411c8a237c2e7865b0cb205847cc8399061a52f47ad81f309761d0a7ccc5cf11be53ba722c141190e39144708399061a5d7c32d865911b6058425d874303b20d22722c36904fe24cca1d81411cca321c49a92472e5e50ccba58e4500c658ecbdd82ab054e57147cc8b4d16462bc4963ce0116dd3e669638b711a220e947cc52c78b7a4b1aaa5cb37166651b4aa54e45a48e0da413f89351cca50cc499943b2eee0f5cbd897bb2f8216f472292c7af7e4b1a722cb8916462bc48a28e44af7f1eb48b397beaf832d1c5b68b1d15d60e146fb57bf9dba00d43d68c7d0b7a136426b88cd06020c1c1848ae3164e254c517880d04862f6abddcb59168a2ba47008b1aaf632e3ca3c8b7515ee51747228b28aeef491c1b48141190e24b479c8dfd1e1619740b091fe8283321c1b4827f126a491c0a088df0b9e196c32c977700be457484e414186d209fc49989351cca321c923975311c20e7c9cd865b0cb23414bbb805f22ba05040c6837505ee534ca44948116025e2eb528b46aeef37f44968163083d37f62b38854990f37f413f8369123e248c602972f190e08043b988d728c9321e6fe827f06d2491cb978c872663237c6574c8792461a443318933126a5d1cba5943328764cc46439528ae8f23841cc830d2ebe236c1a38e6101ad321e7ba972b16e228f455e8a811afe2dcc5a38b1d15d62dbc5558edd101a35a4180838504160d5c07180df041a321c2bf849d17b95caeb95974596965cf69808b20ae5716f435690a91c56405c37385f919aa167cb2281a71c862c62b22caf315c62bc43d69645155554a6a1d8b5d16b22d14b958ae8a6632e3c5a98af728ba39da6fed3311bfa09fc1b4891f180a198c49989352e5e5cf42e7952903ee588e47086310c1e588c305573da8765cf4bbb943b2e7a5224a1d82fb03fa1dcc3bc871b097e52049b6c5ed0b7a2d1a998c36904fe24cc49a8dfd11c230141428663248e5cbc1cf890b0c2e18c4998973b291245549b6973d960a2c245708b012e571ab473b536d9cca0beca408a3514f22d2c5738b51169e1eb49b65481886252028aacb53086251ea6fec27f06d2247c6028933126a5cbc6fe915503fa54a62e788df0ee61cd4318860f0c161394bd8515583fa1dcc38d97529bfb0da4347827f126624d4732975311be173c6fe860f2e56182a6fec36904fe24cc73289352e7909fe1b4972f11725e2c13f48b98d1654a47118927055a22e47959745083d09fe1b4972f1bfa249c79b892b11aa16ec46888d90b9e0f5c48389050c2e5d1c64794672e8632fc0b18ed9010a52cc13f81bf24f6)) (q (ReplayFast.packedGroup 6 0x1765978b4307de0c84319805d167e57243ea88cd24f64dec4708b3d18722b94399837d25f101765978b4300ba3582808c18920221a2c4998927125655b4620856d0c661c64240810caadb24cc345892b07ae24cca6982fb201e16f4bca8b46a9a7560cbdd518f8c66463a808c18920224ade3f09594a0230bec36c8637039e5a9455e8a3d15022d1c5bc8cc308620f6433f8681119a170c2e085e121c60ec419b896d0386255a6b0c93d0fb616dc6b04d05858e23124fccb4d22ea2bc2245c2e92c49073e17d8b45157228e45b483d9198610c46f1855f13f10626a3986a10c6e122c46388c903122a445c58b61149a2dc459d86191a0a44ac5a783d92b4a49dc85485f907660ec425290c5219e073c8054d0583122cecbd28ba483132324350871d1a0a44ac0c48a75166628c45988b372b4e40120c4d4d31a0a1c7439294c903123da47a687290e4e232438d86a1074e4adc3eb901117262e347dc88e1222208e446d83171f1e150c50c5011864250ec85e8a5d15422bec80286752ae242a426380e1202106265ac818916b953263ed8fb1927e0e9c1798eed0dae06547d852b7973a512c74d4d058e4a1c7446486a106424adc6828a75166628c459b8b39167a40143ea8dcd2b4d424e28c88029a0b0c8446392b70e4a1c744648d0506425cec3eb8dcd16a24d148494d0586424adc4648321299255b468296baa56f5224598512b991e422c7324d0586425d9247ecafb23ea2cb2245c48b09ff2dc45b085bd201e2cea245d473064223f495b848b166628f45408b5916ea219480785c30b82592c5bc8c8f1ae62dbc6bf880b1a223b7444d8ad70af613fa245c48b1a0a2b9489589352e96560e4709026a2572cdc2de95a71b613416b52848ba56e2cc45ae8d050313122c0c486d69a0b2d94647908b1ae62d7c5b1880b0f5a1d6c68894390fc20e9c895448b98ce2da41f28e9f29aa202c399922e83132d940ca81930312122c647908b1ae624d45af8b6310161eb4ac182d72871122e5ae8b3106422da41f2848b12323a7c1cf94d511c20dd4331880b0eda4ff245ac65f1a0a22d2ac1c3a709294ade61396530642309cac192b6aea724fcaf8c7db18e5560eb5294d3ab062de295bc93f16b24ae42454f99801e004c95b48fda8e623f47cc8b37166251b45728db10cc63da4ba588e11e9a0e7c11c95f113fa11642c88e110cbe01e41ba82f71f1e534aaf8c1950326445c1ba82f727fa150ca694f99abe20c847cc573d8bc20ccab95c38b15c55326a648b56abe30c84a4452b7802229aa80dc37f1d220ccc0f4901aa04f1f8495b48fdabe223f45a18ae5166e2cc45998931064236cc3318e8529a64ae493d48fdae5657c417d8321204e5cbc49892b90fba23f4bdc892b07ae23342de97c0a04f409c5c9572babe25cac5b4572f92621f3cbde572b92620c8495c971ba7ee586ab78c7d7121d57c648883212be25e22b5fc9112b7e330c5a356258fba22f2af8c3212f0951ce05b972f174651ccaf896252d7e2eb45a086370e3a2e6c3928a5317622ea45bb8b670b7a2b6452c8dc916560e6c5a082391d365c6c3318bcf2b22196c03c8ab7111a4334836813121655afe38e8b9b0e4a2ea44188b410c6e294c5d883e505f62ddc5b392f395f203348a992f3066d57c6a3980b717465cbc19096bf0d16589438e872517362ea464390ed179e3cacb7881f52be15bfe34690b2ad7f02dc5d896bf16a95b4e33f9588ad7f02dc5a08b672f022be2ac4cdbf12da25444d380c703de0cdaa39c0b716ce2d045d1972f2c4a1c6c38e872517362ea4ac4965f1072321c3b884cf03fa3014a39565f972242f45d85625816e57ae5b396b51681347e2d98d1eab3f033c33c85eeab27208c0f58c4cab1302dc1b0cb4106420d82abbc43d2ee94a7e8a4929e8c2720e430955558b9e5d7aa11c31d284550060ca9400a6871f449a154818e7e5202713c8e51c4d4b0e18c92c2a4c310249304d8d926e503c7919392950724ec5418d8d188150961ab80eb01d25092933c38b24cd155e04885569e9f3d3c0325311827e4c422c4c0330b11552e02f965ea9e750ecac4509183fe424285fc4d9217d090e3d68242a9cb425cb69521180464842a11c8d728453dbe2248f6e9e230c3c78851e180264782831c8e720c54dfe13c937ea8030204a00536780c64d9a937c61924dd46fe18791be84131ca410451eb802647aaa65c6c72d7d52fe227959ea70b11249c24be1a9662f8299ac063266952ee0ca94e4a92f237ca68548191aa53ca9ffc31b292d4fb647293fe822b189c08a51d78cca475a8d0c2fb23413f761128fdc9ecb23647b253958baa57aa94ec8d525394d4617d9554a6730c449ca4be391c62f8a713c73d1c4d4cde3d788f2a663239c9f652f78e6e4cda961c8e7267131964718c64a4c30c34961447d88fa4982529c93b14a53e963a08fa4a52b117cbc94bbb86422eea934c8d52aed491e1ca94ba8f2723943c9453f810a14fa91ac54f2469456649d9158a43b0f04ac94d49895a352284bc2ad252941ce4b58dbf17b608244a84f37811a023c2374c879072425a1b0c63706c1219e35787ff833e1b9a104c86704121e221b4c867057a1e221b0cbb314b22a745d18b6717222ddc5898b5528a616f417d83d90862233485487270e52532c93690cf218a402a0ebc8312439) (q (ReplayFast.packedGroup 6 0x5ce42528aa316662cc45a195c91f723732551d739094a2a8c70d8b93175e015406e8cc518b208146888b9d2ede473270dc30d016e3da4b9c8f4d0746386c7b38b6d16ea56fcb508b6f1a822464757880b07ae2dcc1a2873321253d9e7b38fb9ae721f54b304f679c365ce4a2786192142468cbd44e1bae72386c6334aa3ae7202dc3508aa316f22da45c98b2d0b7a5eb2551c0b7094a3da4b9c8f4d15462dd4adf96a1122a2dbc405880f16e63d9c12497a695471294b9c8aa31beb386c6e6c7d51f712a8ea228c672aae2c8a4fec8cf1ab11296a6480b685eb1f3c7d841a988be02dc3508aff160a2c0c58485bd29922c440d48935119a560c93d41a99606186458a91430351073e05b86a1031218dc4fe88c7039e2a445c58b61149a2b345b88b3b169e2c3430c8aa317423d3479490a90bf249bc93680dd094a331459280e914a60bd45ca4a538e4648344ab8dbf132a0f6c86e41cf93fa231c38d81890e3a1c940e78b3315fe2cc459b8b39167a18643ea84bb1686569c6ac41cf93fa1c9438e80b7031240447a68f2914a6073c6e687d5097651dc5b98b8d2152037466282f49b9b3d347948b5f16de2e645c490a901ba33146fa41cf816e3da438e871b0d42252c0e79245225a47346e68b4b16ae4e6e3ea92eca39b1f54b914dcd8e4a232438d8f751b9a2e347628b929b9b47a447e4a539606294cb718b0f0faa3732808d0112e6a073c8e69244a5e70e64975c30d254d4916b5f8b78a39b1c7489687cf0e3647345a592eb16ad473638e912d0f9e1c9438d91bd101620c46f18baaa25b2e745a691e9171140465818a532e5e5b8a4fec0b7031227f45c58b6116e22cec58685bd1e9a3ca485480dd198a34de6f38b2495475cd4bc149fd816e06244fe8b3315fe2cc459b8aa31e9a3ca48964aa396662cc459b861928da02dc3508b171c862b924fec0b7031227f469b8f4d1e5240445518b0516ea0e648d28cc510ca08140c9915b1a222dbc3c487ab2e464aa44a594b324892a8e69b80b71e9a3ca48e688e10d420e7c55191a5198a081406e92f31a222e2461c86171c914bce06e85bd0d4218642fd524583263d348ad859111c23254b6780790cbd2a8e7a68f2911c20e7c70885bd0d422c2458086190fc242a42fc8ae101ba134c0d3837106ea1bac10288d7063216746888aa32e76132c28d822d0ee947365888b8f225b481c6625011831227f469b9011160a2dd417a939aa02306244fe8d372d46404417ac3a5016e3d343ea81ff2552089c1258c0105ea0d1415388d7237940460c489fd1a6e37d4ae24c95874a32527decaf11c862c8a6e4c8cd1cae5dca69bc0b71a6e5cd44988b050b7a4ae4a894d379e9a3ca43508a531a6e331406e8dc91e4301545c94dc9998a23841cc96bf0b7a03743ed890b0c2e17ea69bc6a1287634dc5bc976b165934deb5f85bd1bce2c64a2c8cc294a72c2458a86772efd27f605b818916063d340e797351e5227f45af97bb07320c3466281ff1d1127f67a68f2916ca34444fe8205234927f65b287452735073e5b481cf1296319c3ea97232489073e0e78b5f0f9e2da4173839911c2242c7de81ff0a1e4a9478442e7a48a2da20e7c891168a2da41ef8b5914722d7455c86370e8a333cbb183a5122e5da48a6855f12e236fc4de81cf11c244b20e7c991168a0f7c2188a7d14722d7458d8d37060255dc86783b11c06071c98641898c6e0c84a3986a100ba2d9c5bb8a5915b22e8c5a085bd05f6062436386c5219a014c0e796b50e3a1c945cd8ba914a62ec41f28487175a372459582e7156e0e6c10c80dd049617ec0f395190bce0cda243c94305d620c443e88bc86c335a46f8852c839f01740298b4105f62d9c5bb85bd17462d541ec900f0e3a1c94393872917362ea40e7883925e5073e5aa843107b20bec54e8ad914b22ec46f18cc30abe1a048719588831301745a08ba316ce51cc0e7871b0e3a1c945cd8ba903123d34b2f8839184e48bcae7951b2c3d073e02e95ea83130d8402ed47303121b1c362805d1192073c59d89fd0e3a1c943938729256e2ce459e871916862cc45588a3114ea2cbc27f8487167d1c6634589331072249a243c3ef17ca3c1c6d391470abe56220e7d2b7039d04361d3810c839f232435081cf0d1624cc711892707ae121c5b08b4f22ea2bca243c8c90e3a1c9438c89330c6627e441c87d5120a23842434719a8ee20e45af41cf91921b1436386d90c6e073c38c8a4d159a025c5a78ba5056256946618de30cfe1a048719609187725c44de8aa68e331c7431b86a10db2073c19084211192231c38d86c50c661c643f090110dfe1bcc37d8c3b239a3c845ab51cd86420f9455f880b0ee21dcc26791cd0996079c0fe81f50a3e0cdc0328037018204d40b94c3b8e521c9c38e88c906422e74aa08ac9151a29245cc8c3b07ca3a0487196d2a0231f843198321121e0df41cf90112ada5e5c5bc556d91fa0f9497c97a115cd40465ce83e513f11c66392871b0e32302440588311756378c5a84c098c6624f43ed890f0b6e231411d87728e331c745ce8b4d2f022bc22c4c5891bb913fe4188d6080bb13fca3981890d8a1b1c8088b3328da27f402e946d0c6645e477988cc80bb2cc4190805d0d1624cc493892b055a107c0b4880b12660c84319918f0e322cfc2ce8865119a49ec44d88e11811) (ReplayFast.packedGroup 6 0x2c24585930f162917ae84985eb1739367e1bf843524e20d5c6cf85f88bd72da45c98b5716f2518493b8ba50e3a23ac0d489e92256198c5698b690cea0c54470871d16f218642de8add154229748d388cd00aa17e417f80dd09ae25446df82852bce297cafd837506fa1ae42f59570a2575dc45c95093a12642beadf8da7168d424e8498ecb11d606a48579115969e4376ae08da6a15f16f4448871d21422d2c1f78e751642238418a8deb171a3bc46d3866315a6578c13c95fb07aa3f1409e9664a143493cbb0509391d606a45b08b4516be1c747dc909311c20c5477894351b4e202c3318ad32bc659b413c84532bc13bc639f8ef0a1272c6c61d82f90cc650d45698bcf119a202caf185bb2cda0c6c76250118bf2135c4ab89eb12da14b440c87e89ef73dec1f7924f1bd62e327dccb4518662d8a7bdd76116953d9e2a096551e353b2e5a6944b1b4d27a65bc8b69165a0be483549d59e66003c04b8f99002600448d693c913fe27544f4930e9d8b020409e865b0cc215943cd919f0d3e0f4c0b793111c36151c00c827c9c37150c13c807a98772d146d38b68933318ccb784785ad422dba254d5631659095e95b80b704ae2bfca368b3109523b2c3508b330ed72c5c7278ae489532cec59c84a92e6a1a2c4998927167e24ac8d785710ada3b742698f7a89532cec5a195c909171f6c27f425784ae122c3c284a9169e2e946f1880b0ed6386cbce478592665d0a254cecb09521dac05b88c90d8a1b1c7ba97bb0f0a2af451e8b4716f24f246618de307be3c1c87182b10cfe30ec1d847858e4a231c3628f670faa1e145ab95b316591e167ba86a11192438c4cc87290e4e28d453c8ab516322d4c3c280e912a2255c94f867f0d0225b23c2c8c70c021e1498649999192438c463871b0d4218dc6618de307be3c1c76286630cfe202c1d883b3111a1db4ae78773023a0ac4328853b040207e4553806500fa26f44c480d501360c4c05f899901ba04ac30080670f0a36fc9868a2c9ecf2d445d587d5291d12a62548ecb91c20e646ea44a98ed602dc36297bb09522d1c5bc8b7507be378c7c8880b16e6386e39988b58fae46f2254c8b50e6616f46f395c5119a2c645168aad14e22cb418483071986378c78391490faa19fc405896d0ee2573c4ab84bf0a4612a245ac5bd1bce2c64596951f1bc51dae3e784ff927a18cc1d2890e8917095c27f8b6116e22d3c2de848b174a1a2c499876b251e2c9438cce651bcd122e5ca80b70d8e1b1404b8de31016207c40a8ba1173e24f424544ff84ae13fcb9a868b1266249c495928f1e7246bc2b687188ed724cc345892b235e308494780b70d8e23841cc955511691c6631991b689ff02dc36286c709fe2d1c5bc8b6f2792378cb50880b102a24f45b9848b90fa122a27fc0b70e321b1436384ff0e36232438e87250e4e1ca47328b4d173a2b245248a8d1986378c21886630cfe1a04405876d21c625b40288957141e026c41689ff11220c440f9959a89ff1c642de84ff0ed623846fcc633194937d645088210b453736aaf8b4c993f185c652476bab8a379c59691a3164513fe38c80b70d8a1b1c49e84ff0fb65c8a27fc5bd1bce2c6494384ff16591c6638c893329a51c6605b86c70d8a3e645a28b6918ce13fe6f1880b1ac1095e05b86c50d8e28a45548b0d16062c0486b82b10862095c46487250e525b8c587871909fe2c5458883df1986378c413867f0d0236fc4c4913a84af02dc36386c521ae0ac45828b0d0d422c0c2de8aa914522b8430e88cd0bf228bcb1f41a9831206a45b38b7717462c4c5c8805304ae1c6c38e872517362ea43b592ed1761095e0d48b7716ce16f45a08bb303122c4c12b9453172237346fa84151bf20c341ca8c9e9bf32cac7218af89beb2d9c2de8bb11bce19dc59583951b9137365bb8b670b7a2ecc5d18b9b1bce2cac18683951b9a2ec46138415248e2ee41a280c103ce31346fc85ee9b9b2ddc5c88ad914b234de8d1930e876b07fc3ec877525524a9c26595b484af06a45c8818916262d045d18b6716aa014c12b871d0e4a47a45cd8ba909762ec212bcb1316ee2d54029945317462d9c2de8bb3086217e4a2a8b91215249b431b91e91762095cba1894d10865d0cb6781ff29de24b212bc4d716ce16f454e8ad914b22e6c7f988cd06120c1c4a889571b7e26541ed90cf076a0a1c12b846b033e3832663c1ff255212923b5c8392c3a12ec3b58776894b094c12782c3044d0bd6406885f048642bc1b041cf8e6644520d4c189039e06a438d88c7119244ac25283a305ea2e2c5b08b712afa2e9430c921725e238a46a08919172a12fc060880b07ae1dc450b87cf1d9659245d042f5839e062425283a3035244ac463871b016e1a8438e872505ea2de45b48b93173a2eac30c87d52552331c02a86d701ba06546628aa3aea22cb217ac189039e06a425282f51c3602dc7b4912b1e9a1c9438d8aa31bea56fc5b989151016200c28c912e95471c74a278b6f16be186485042f5839e24fcaf88189039e06a42528aa30e3a231c05b86a105ea2dbc5918b890c32390c5784aa38e3a0e8c38d80b728ee2d7c41881d70f9e1dc436b84cf032a4ea494444a5835244ac463871b160a2c0c58496e3162a186433b92e2835306a45b08b71161a16f4b9c8ba5094a5d4c7dc96a8894b34dc59d41a98352))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2672a915301c21e22343c0c90b9223ac0d48687112225fc58490a901ba5edc4708315073e560c8508239202e0dd44a58219042a1cd42298e0b142525fe06485bd0b9223ac0d4897f1402135c3938791119a081417c8b21214250ec6f9497f81921864343897f112217243a288eb0352493c4ed8a5b1f3e03341c581a71caa454c08d867512ce1ab46274f9f95c642a44708315073e405c06e823906ea1cd439b845108a62844705d4db027e1a4406d80be94b716f430c82f906fe1ab46ee87810bf125fe06485c912fe27ec500c8eb03522804503cb2105f236745774a01951229142de8745202e2bbca79871b1caa23342ad82fd05fe404a4fdc4d72c1925fe47581a90b92032430c874513f603341c581a71caa454c08d867512fe259e0208967098d27ee30c8cd10b7a2a9435690a90bf2037426c84d720362b8c4fd901693b7252c57d80552b06556a4bfc4d7093e1e1a343c0c90b7a172447581a90d0e1eac4ed8b0916221864b9790a9162a037433b8e291ab2030446a88d70e6a1cdc4bf8a1293b71a1c06485c911d606a450089db171e5cbc5c949db8c321d144758a072e5e2bdc52d945d13b63952503c61928c251fcab889db989e19d43dc84c713b6281a500c5bd249e2914562858916420e7c4708c390c2e2a2452283ef0e8a23ac57794f3202e0e2c72a919722ea1cd439b866305fa1ee450c8a0115a625443508c4e9bb708148504dc78f9e073a3c4c67520251a1e06485c90d0e2c2458886192e5e1ab458a86771cee2b822c4c2f906fe162473a4687819217243eb85bd11d606a4a1d8cd11b8e5cbc3438ac517262bbc1f78a2f07163bac72a919722ea4be4590866311920bf439a87370f0e1e247068a19040a0ac4a6d80f321411a1e92786869b8f50ecbd896f7202e03744fdc71b1b8d1a1ea1d87d7175e015457d957101ba039c25f8b2d039e42841029456819323ac0d485c916c23e7c43288eb035217245b08f9f168a0324a1d8b5d0d5a2c0c53e8a3915d211be1c581a70dd62264237846d07d60fb421d96c48193172447581a916c23e7c89d8b03168a2d7457481a7071650ec48886ad14fa18dc4fd92c921f61a1c1f68ddb01924da406e80e706722c6c4a78dc79b8e4282343cab914721a1a4fdcb4516ba2ba40d3838b28761f544fd83ed1bb6032444e80e70672046c16b8b1b03ce00fc70549fb92222d745a286ad15d2069c87d889d05b62ae451c86370d0f01444fd86872a5144ee3ea8b4516ba22445818b6912960fbc5f294d510161ccc3b981e71d22560c58d5093a8ce4e1a7cfcb03168a2d94b978b6907de1f3c7cf885d2e1a1ccc41881d724361dcc40088031f32079c70d8e910bae34b458d4f9f96ba2d94b978b691b4e19ec3318fd517ca1f3c3a28f9f2126202c1f78297103a3a445b18b1b0e661db447091110ee607d45355093957228e4475896b14061ee27cfcb652e5e2da46d3867b1faa2f941f78ab914721d141d486371f3e0a5c40e8e9116c62c6c3999017873e08e46964f9f92e201444de8a0d13e220b43928dcb190621d48e084d71bad172647581a90b923e7c5868b0516062c245858b110b7a186435685f909ae13645148aa92152344406e82051832428457e4f9f8b9223ac0d48f9f202e2d345c4914517322dbc93b86190b7a2b245468a49172a42a42fc80dd09b2135c80d8b2311c20c541cf837508562bc41c581a71b6628bc33a8dab08d9405e80b8b47169e17245a98f9f1696186435685bd0bf2135c26c88eb212606a2896c6792257068c3735093956a28d48548d1101ba306410290a11631405e80b90931f3d445629d965d25b629ba849cb6d15022af451e8aeb2876499a80bcf9f202e424a857c19f0dd5424e5c58619159a2a44526926715e5405e8498f9f11d606a480b87e11512291438e85bd119a469c76e8d1105fe0be426b820512a22c844b088e1073e4284020890b01ba185c57780cd0716045a80bcf9f21261eb447581a918fa1ab4854886501ba16f430c871d0f5a160c8b187871556081485090170c32499cb2250a191c20c5471950938b923e7c5c7861915aa2a6452a926715ed3e7e2e488eb03522d645b08b5d16be2d943d6871d168a2ae451c87e11dba21d468884d7040a406c58d88e1062a0e7c485837306ee185c22880dd15d24f041c581a71f3d406e17c843706fe5092808c2d911393deeb6a89269d972c34585930b162934962a182e093d3467cb8f45c991d606a42e485eb92624a443478691270e346c49445c99122424c2f585c9173a2d5c5b48b9316f2518493b85bd174a1c7430c8add154229742bb8085010623ac0d4863713d2238418a912b0cc619d4a6d8fb9177e2eac63182fd05fe40422e4d0af0bd6172476585bd010a020c44888eb035234945c58b4b0e3a39d459088e1062a369c33194db1ef63ee62a0887b1de230fc03f4d258cee42846d38b4e8b9317ac47581a916c22d145af871d1f7217242a0887b11c20c5461f8ef100fe493496d45eb9122424c47581a90bd61b5c0c981951a4a406c5d28b9d0e3a27a27fec31d1fc247147fe80bea03742bc448901b1d9644542de871d214239d46928b20a0372d845af871d0b9234964708d248b932d141f78b5d14fa28e458d8c3b05f210dc73a8c490cfa171c2e4901a8bd722442f59093955228a45868b051606) (ReplayFast.packedGroup 6 0x20d4b1586631c522d1458d890315d20e1408b43438e7e233cb9a88eb03520c3c7dc834308a24efa1a1d10726f20e9439f830f001e536c2a0834328ca501484b9543100a0eec6624343a20e003c09f88d50a8219842c593790fba0e9439f830f068636f41a387f72a8622fc1148c588687441c007813f0a8219842c594db26f21f741878343212e02fca0688bf077608a48d2510788a603cc6624fb991223ee278dc8eb0352032461190b9061e34fcb9a83a52ca23c6c2eb90dd01063e24a1d90a728ca4ab406083d7106a14eca1786631c525d3286ec13f08b6003ca6d83cf212e4f727c4c30f0106429c1a18dbd1fc23e22853c13f0bae02fc7c293109e3723ac0d480c9184642e41878d3f2e6a2844448907f13aa23442a18f1b214e020c88b85bd05c2198c5b48e571fc142e643e8277283d429e2a180c9184623ac0d4830f1e36020c88b82e10d423f84955856f13a2134ca1d85f89e37004c22d8f1b00c259024eac07d00fe275283fc8911de23ee67dc807d13ab01ec4ea5055874a1f849e04c2391d606a40648c23119e235439f87411df6252c64a4e5b9cb6501277dc30f08164154b6c8fd9007601f403d80391df541566028e39107e3d3a611ca110192308c00a905511d606a418783a51af141560648a1103e6308a79fc40b2671308e47581a901920c3c69f88fb20aa308c1a5816107a63a84138827708b63cfc041807b2976223406a942100c9308e95584070a763cfcae585d7027e308c330922f2b9d415647581a9061e0e940fd8f3f2b96175c09f8c232cb23e2491786d72b9e3f8429d92aa9847216cb8f8c229f1304fc2eb830f274e4b8433083bb0a76595a79fc5430baa3cfc42d971f0ae22f3c88b8f890dad3cfe2ea85431d4657bcabf951b208123ee1878d3f08164d1c79f925d068a23ec0b088db1de233642eb94a900f6116a79fc30f1a7e102c18783a503f60d1c6028e3902c220fc7a78cd90baa52a4a5d845a9a7f23848888ef100765c72656c06100be215a551c733061e07e4b574a1191d606a40648465061e296c55187cf1a7e50ec656905511aa1cd439b8a11027e3cfc8e288470402467c20394bb17b2536a508c7370e6a4a145088a190d5a426c5354f3f861e3cfc09f8f851e220d0405f5055861e3e7c82a801903f22fb40309505081204dca0e8ea104e6116c0418547291941567cf8ddb1cb93e7e02f820117d939769558065026e3c42656c0c9154623ac65681a89bb721147a04d3f91d606a41cc8cad83fe4ab442284cf1e112a8e47581a901921194187894b074a1b6c4678f6094b7032447581a9061e28d639986da8dbb1ccc41d853b2afe573c751951b0a62198409f95d08db71f5c1d292a68b9320eca0e4465861e5d0c20583bf08ca172448f868f0d223014afb9449255a175c09f8dbd12023364134952f0ef117262058e39197e21344278137283a33648df827308b606540418ed888cb0efc205830f07321f5c95483452bee32fc09b91be877f1ccc41c95f7040f1ddc1248772819303245828b47040e56fc6d38b78840f03242e48b59160a2d1c5b88a81157a28f447581a907525cbc1df8207086e0be41bf846516e61c948388a211ff649c4929820d0416255c4dc896d04c6154a232c73310721194a8e8923180a09c4a9995250d0f193c1e84465907243b43b69115270d081e06485c92e5e2dd447581a9077e2c145a38b6d2876081c23282d908722bac1c5913c88cb2d645a384650d621acc5408abd12f2263484280f1022a2baa232c6e7034e2baa103cb1d11c25cbc5ba8b6d16e22d645408abd147a23ac0d486630cea19e41038b7308ca1acc35886db0dba36ac3438bdb0872227c883846a8d0f1b6c55e8a3d209a204c44f446596b22db458e943b150228f4575846f022a372c06e8dda840f0c5439988391de243b48888cad2ba103262e480c90d0e2c345a788eb0352081c1df8464840f2e2c1038465a1ba2e92103d72f174228d435692770c322b345488a4d0b7a10dc17c837f086a49c41ab85f924de494c074896d08ca081c16c89570dc6126c7934465959a29344b685f9152236247df84d51e5e1b944ab86e308ca497a51ac6ad24ee18645668a91149a16f43a28b25225242a493780dd1546296c6d58a35056210e469f8f271c1742148028c4f1abf0bf48094d3f862a198c371837d1abe0ddc1ba93a308a634b439a94db00751b8e331846708da0f5c3718d3f1259357e1be8d5e94b703945794a358c3216f42fc8acd152225e452d89e3146a3c9a551cf2f034e2bca52dc6190b7a17e45668a9112f226344f18e5d0be228d662784dc8d0f172447581a90d0e0efc51a885d10ca415443690a7171e2e3441881d70ee6486c4008803235a0a7409e8e1b1f42175c18e8ec51fc2064ca214a3591d606a42e48687077e032451a8b570e8a21b483f8b510e664bb251ac0c90c3217243438a350cee18642de924f256642e439987cf1ab128d647581a90b921a1c1df885d019216f4b939461177e1ccc41881d7243620044018f331c36175c6968aa2877f5cbca1988390e661f5464387710996133c1df93872c2d284e8e2827c940310cc16c846c92ff238418a83728d0f03242e488eb03521a1c5808b4b0c3229e451a85bd0e8a2b9c8a986ad2152393c627878916320bf44708315073e08e46318ca316a1)) (q (ReplayFast.packedGroup 6 0x323c5bc8b752f56323c5bc82670e660c6c18e8a6f1d3a0d0a133c6dd0e662db4b4089d5089611249e4854129663504405922f2a45015613380c9074623ac0d4830f07fe0d1c02a893f270a36644b98c3102c20f4a4b9c7db18d2234454343bb927e31ca133c2670192015461389730776276a543cc27127e0bcc3ee83a71f625d749d3865b00be100409e81b9092d276e5b08b8b161a2e545d295c1164a16f430c89da8777032447581a9017a01544b982670b7a0eec5848b8924e62c821ddc05512e6099c0648c2707762a1cbdb871d0cee16f446682f92dc92a1e59186ad23c62bc24b9d7530191015602a80c911d606a41ff8267150e49844b99746950f099c06480552e725584a278619074623ac0d4830f07fe0d1c0608e1501920154b9c8267077655824b9c3a3061e0ffc1a388e1088e33147788f0d2a8501561338973150e446ca2795611a820152543c0c911d606a44c6c9351ae6101472f8d75180a0a9c1d394e5092e112c0dc497384ce0324845944f2ac2015447581a9131a19dc2de861912e62c345ca8b2513b70be490b4973aac625cc8448b9892e71ab433b91a314922a344b98b0a931b422ca2788e1073a481c66b405584ce5584a2780c911d606a45d2946100aa5e34254405591c20e7466b80dd00a9099e064826711d6360c0d447898a8252cc32f42678192099c27cc4f901921f3c6478fb11a250eee2de83ba89f3371c41887cf2f1d099e13380c9191e23ac0d4878909f202f23c4cba12e622e7a27cc0c9191e099c47581a90f122c245c78b8d131a2c8418a84f8931b16f453b44f98192323c5c98b8d11d606a4470844728760e7466b837301ba392435092e109f234b42ea8a191f263e9a3c4c6190b7a1d143568cd122c642a42fc84d70f1219dca6a950b1c520ca480247898c3233442de8745162a2eac63182fd0f122bea133c8eb0352032413380bc92e70be480246dd93b61b72133c8eb0352263418e831b11b225cc399939b04ce286435085430686198452dc1372165263647581a9019227544b98733273626324eac73304f207d44ed89d52bd926360648c8f11d606a413386a10dba4e34b1c844b089246b42a094b313191b76399883b0a761b74a5995ce84cf23ac0d480c904ce284659085bd1c9e2bba4edc83b2cb92756859938d2651263632c8661026e1a7a4b9c5bd0192323c47581a904ce0eee5c994612f5a2cb21a1c54307963da440042678e6623842238315073a3bc48888cd706e600e47d3964d080642ca064c3bb16da2d641338b7306862de406492fd16dd03261dd834316f256fc47581a901920c3c48c83d70cfb07fca32434387762dc41338b730e4a23ac0d480c9061e5cd4205846516ea2dbc6bf880d1d565192133c3bb168e2dc406488eb035219f4adf8b7914b62dbcb508343163a2dc45b78b590fc62db45408abd147a0c3c1d483a504ce350247dc8cd11f617b2133c71d105220ac51089191e0e0f5c4b68dbf23fe0d144c480c103ce099c2f988cd11f713047334267931a10dc46585c112ae082c1ae8ddd03a20e14133806d01dd0d0e47581a9094a0c3c1a18d3e8cfb3cfc47d873f14de175c77d458b8c322c8c8a2909b15e10eee50880c90b165cd41dd8e6511d606a4187897316c228e455c8b5d168a2d7cb868b6316d22054616867b0cfa245c6678c3507ae25b4a3289d903ce2acc3af4973942203242c59735077625cc5ca8b9f174a570461649738192162cb9a83bb184616f41d28a111122399447581a9075218dc4b98a4515122b145a58b89171a2c845c9886d102a318c1828303122a245c7838ccf0fd2198c33f83d712da148c96d933912ae12644ea49738b7a399430c8a8712e6276c30c85bd14ba51845508bab165a2efc85f8c631fe617e43f484d70a5a396e73389ea92e7186454385bd1cca25cc4ed86190b7a2d5c52e946115ba2a845d58c631032205c2fc926d09ae399c4b64c238b7a162c3ee80c9074a5cd450883bb1cca2384642861718462e94ae08dc89847032450883bb0b160e943ee88eb03520c3c61190171cc235e40f981fb1432397426484b70b66146c11691a523663162611c63711d606a41d480c914220eec2c59735074a0d3c3ee88e1190a185c4b985bd1cca0c844ed85bd14ba51845508bab177e318c85485f90fd6029c26b81cd061525ce5438973171a20545c94973950e16f4732832113b616f45ab8a5d28c22b745d58bbf217e318c40c8817215217e493680a709ae25b46df897313ce07346eb4a878b7a39945c48b9d13b719dc6e44805950e2eba2d4c30512ad162e1dd8a11019216a42c580c911d63cfc0d4458b87762844064858b0b535584a278e650b520e942de86191b92276a2d4d561289e19dc4ed458b81920eec47581a908160c3c1d29465068e07ec0b08f10877723ac0d480c918460eec252c30f0e8209e485c941f10f6004409e83d32d3a4aaa1ddcf1b11aa233c0648c232e6a284447581a9061e594483f813f07763d3413b86610a7650721ddc8eb035203241878a1118465cd478d88cf068641fc09f83a50fba242c30b873f07764de422d800f29b6590497083cf0cc6334c84b85a91ef20f5c45f974d1cb608f428d43bb91d606a4064830f1422308cb9a8f1b119e0d0c83f83a50fba242c30b965101063e2485384a5255a03042d9850f007e) (q (ReplayFast.packedGroup 6 0xa56174821904a1009e14a802700aa237c3ee8cae804f009c4ea82951d0601524ead7251dd25ecc5a28ae907162c0a2b4c6771a7d076639b92e8807f5a641e9402793aa15a402a88df052a1f743188c850b9e39c463c890b2d1e24c43c8837d1cc21a8436686cf18460c6c008821311b60ba40ec824d007e32f40138b451636195621b8f92804f399433b8027169a30b45a840278cee371c0138f1b0ca93e6640a8b0e997b2da457d8b570c4e3e6251fc0f922b527562b4805511be0a543ee8631190a173c4ea8de91ce224c4730900b147e1b343678c232c9e0c7409f800f08560b2c1e983d7123219dca2c8f931689308e7c380fb197928fe611944115a61e6c51f500b96d2297457d8b15173a2d5c56e8aa11d4528fe2e7860f1846510407a964f063a28fc86e82cb1b79401e48c891719ea2054a254fb98b9e525c3304f7985d2094278dc2f907de0dfc466973d123134fea7492fd1a7e2d326f4c31b2211371e5918af11a422c2a69fc9151b4e53a440a8b0a8ad3015414a972f0ad2237c2e78631194a39cc6e387910d421b34367837d1cc21d143ee8de9007e090478d8f791a7e10dc7c9862715c2493c57d4f1b9f322d145ab8ae7160219dc48a80cd10163c6c2fa4f999a7e10dc7c98fb90cee3e627dccafb162a069c066811a9bd339847dc8de91ef32d143138ae69bd334fc21b8f931ef2189c6f48ae127e22bea7dcce6129f2042c7dc8b4516ae2b9c5a88b010cee245448c912d1b6203341fa881b0b82420c2fa4fb99a7e10dc7c98f791f3337a43734f9395d22da45818f8987de31227bcc67715f62c5479982f924e20ba471f820503ce09323c8c5cf0c16183c61184e50f21371e31888df1b8e328c265952a9e3712fc7844e6196ba2d2c5c98b2115de34845844de9834e2b846d38afa9a430be46904d3f965a2c6c013cae3004e2bf2543cb2d1b4e2bf22b4c8df0b9e0c541cf92d31b9e1cd439b898d027e03dc44380bf08a62a1ca6d86cd2bbd147631381a70dd6226423644658a3e14742b485b8852b3984232805511be173c31887e1194a49ecb9f83e1052a5cec69f837d12150a562328e6100aa18c446f8ca50fc202dc3508e7320660df414a894a9a7f49ec78d8de91dba134c30880dd1a7e17761ab8eb32b410a5693d829507c32cdc5ae8b4b15de2c241ec9174852b1d14b9f86371ef23c6c6f4927b052a189c5728ae715c22bd41ec8c630bba0cca14ac10b24f63e2414a8b2f14f22c645a88b012f6a5c147ba835520e246a406f820b12a20f844d181ee852b44b4a7c810b24f6069c87d86eb0b3e0a547ba90a31f3a11b4536923d1b550a560d386eb0b3e43ec89694f9021649ec53a8aff167a2c5cb818e3f08de41c43928437247a037c14a90729f13042c93d8ae515ce2b845348ae315ea3dd41ec8f3d19de5e1c936907118c6433c055820b20153de63998c871862079c87683d724f65c141988aff1bee2b8279fcb4515d20e1458d4f1b968a2ba458d8b032e122cc26f4cde9169d3bee5a28c8f1605399e62c80751989398674680549bd356945798b0d211e2cea232c0550c621192676c39f1ec11e4619d86878cc249ac32d446588ca252c676805488cb1a1c02a88df0b9e1194b4786310d0e119402a88df0b9e37a473086a10d9e03ec30884d30fc232143c88b6116be3b745b24791a86639947338efb0f223b740198b53171e2b5452a8b111d462bda77dca4d15222b345c58b4f15e62c34751c62724cd399e5ca8a49151a2d345c48b9916162bc43c3862708dd39862e7860f18460cec07d86610cb6020c9354de980aa237c63c4dcf862a11448034d75925a15d49c34d13ae922c42647c37f1b9d309e5918b27101a2ca2232c68700aa237c2e78465184e235c39a87371cc23e1c6898b5d168a237c09f8c8f0d9a1b3c7cc8b0315d21f5c6f48905163635d421b92db1126151c1eb884d1259398631880549bd304fc2e7839f01ee221c05f845108a6036c34894da9aff05b406d4d1380aa237c3438c270e6a173c39b8f87027e323c36686cf001e235c23287d7187224141be839f1aea4b6c9208d129aeb301449182691b79344e09f92db125a31441eb840f0ef2036c0f380bf01ba344c69f82f916122c045708437216934fe57e8b19164204545714d139a2637a4b824d1395fa38fc5714c8f8b9e182c3078ead0b1e1982613c05508ca18c46134c318d22301465f8fe2984f1f5c2e788df11b60c7418d8ef5120a3e1c06c8c230d9e06ec07d861109561dc465f8921123e4a6a611c5cf0c16183c259833b0cc12efe228845323c12a1e18e80f708a2114c02b837694df0ab4214468780aa237c343894b19611a1e34389dba42a3dea343c05513aa237c2e7868711ae1cfc3a086311f0e04fc4ed8dbd147e0f3c13b86cf08b5276e49193870a764b6a343c8df0b9e236c318868693ab237c18a92d3073e3bc43a0898d110e04fc07b8453198201d41bb498d807200ec1bb46878b9e0c6c18e8f870a861a1c531891f23a11a1e3b6968b079513e63998ea314b6197a133c6872a65032624a848f02d206e202ac05516da032427c8c2716f2099c5b78b59131a4bf45b9498d819213e447581a9127e1f741d38a8712e7234448344f980aa099c5b78b71019223ac0d4898d2d410d0e266877084cf01540648c8f16b256fc47581a909f2) (ReplayFast.packedGroup 6 0x237427f84550dba1cc4618821729691b762c9858f0f3d13fe05b87bd11ba1cc461884ff09f204f409b94cf197e30943b881d929b913fe41c90ed29c21dc227cc65d1db2158cbd742f5a52a5caa12bc1e322b6458a0f1c39f1b9d077e0318689274d02de02a805d11be1b0c31780b71ef6077c8bc8e830f21077e02a805d11be18bc9ae8ca500aa017436180b71ef6237c2e7862f0c1e557412b8ecb09ca138417a869b2d1e00f418d88db03c6077ca0d915b09f2114407d44f9863657e41e683d5054a57fa17ac0dd0b9e37a45df95cb0952593c9ad82f908560d5a12bc5cf0d86557431788df03b21384b118791213600f202ec05511d60bd402e825685eb015495b82f48993445457d42f580aa18cc17a893d0fb616dc48288e109f213fc26444f989f21b1c0c387168993132402a863305ea1f6c49e890511c2234c467890f252616dc36e91d90d8a1b1c96687db048a46a446188c5059a476c53783cc8dbb24f4604884710a6539c09b918f02d20f3a264c0550c660bd43ed893d120a23842db84c923b21b1c27cd12323c2116a264c0550c660bd43ed893d120a238448792930b6e4acc8ec86c5259a1f6c12291a910fa230a1b0c7250fd50bd627c830f00aa18cc31b87e1194a4a6c1d288cf11a2243c36d8933095255841b084c905ea39944688785222a16f430e8dc91c9e529c33186a107ae196c0b08a1685eb2de45d28add15422e745d78afb0b7a1eb4073861d175642fc6418e4909ae1b0417a44c9861e132436e82d3058a0b3c165824b101207ec29d885a8dbb116c04186c7027a223485390b92d911326a4a952508b6539c36393a686c313e418780550c66329446786db0fc20e9448789332ac24a6c1b086dd0fc218cc1d2890f12660c3c65288cf0db6214488d94a7122a0f5c33194651d424ce40fd813f2b96397426485b10a6e15d236ec055061e18cc65288cf0db61f841d2890f126655841b088d12c821a2429d95912b9e197c40581611f1a285a1b0c30f0c66329446786db0fc20e944878933095218dc5bc8ba514ba2a845ce8baf0b7a5c9c38e87ad0dba2eac64184d709b2233472d83608dbb1f8431983a5121e24cc5bc85bd061e329446786db09522344b2080630d124e9c35096f489f313e48db870889f3015484987d5236e13e431991d10dba2224331908908b604041658c2510ae0c7409f8dbd1afe02fa844c6c7030e422236ec05509f246dc84991d10e661b7416982cb292a202440590b30a8604dc7c690dd807e36f418d807c984b020404294a903ea309236ec6dd0e66015427c91b72126474422d80830d8e04f444690dd101620f4a738f8d2c094376363952529ce4a22384c0550e12437227cc0550e1246dc27c90dd8f0a12a4985911521ba08d497d8b10a6172d5c21b94b6a5f32454a3f51b780aa3e4e319929a8e1318cc499868b1256103c9c385b1236d13e602a90930faa18cc94d87090102040427c88570bae0c7409f8f9290af215c39a873700f9215e040808510ae01f410992e983ea4ffa42bc6d90c6e132c3b890b51016539caf388570d4215348e88917122a056c9748a3915722d141f88682a5d34b245f28afd160a4b8e8fa8ae0a5932d1c58c91f515cd13e613b8a5b295213e48e3cd2b00f913e63998543099657bcb7f84f894b70c6c97b8fc48e130154319929b21261f5452d870923521b1497092e30e1a4b240fa8cad238e1dd47d384cf28560192971c7350e6e01fa964cf150e19471e6568a6e8e1b2f84265807e8e13424c3ea86330d8e04f497080ff032e06c48e389050e121c34b0a95d5099e5b1c28b4a5ba56646a43628a5aa5671b1c845529b91c231e2695c31d1a55424e345909294b7150452d868d232e539a4b9c93d05e2539c38a8659091225ca1ded2ab077a425c2b3865ca51304f456995d52c2a196c70d88d510054a161558202a4d7039c573524596e62d1c5828b6f18662de2920d1b32a72196a90ac081010a0b3475f83d5079a093409b8508a3d3526458a51e1858a230a8e8cb57165a10dca5c51cd90621ccc90d51b395a609cc13495e700f946a604993c9250e49d477590d692ff25048bc8447073a1be424a897f058656ba8cbc73304e242cc4035163862a23841cf90a100ea0dd24edc93313b5424e49990931255450e85a87710ace019289ed69516391e163c28b70a2770be48d4511595e62bdc8d18af094b72f3c56987332ba2296c32e5109a9ce4e9a86ed4d926c610dc86e4dcd9b9a2d3a86ed1a316992efe18a8ef11bd2572c09f92e10cc215045df50b9aa4a09c484b83d2a16b1dd41558770a11304f484495d4a14f349409e8ad3291a196ca5d8e1b11b24dfc1e944a989522c9284dc31d1945422e692813d25c2465403d4d258102020c69250898e221584b0a4f7b92661a2c7118f7b1cbe103c9c3856d18421c54aea81b6a107020c762410d926a043283fc3a71ce540ce066833681930bac22680c88907120c01f5017ae1a2d82805c31d027e003c7c9c0bf1afe00fa528ca51152a2b444bb4f6394922a3456489769e3715cc42b4ee9807a00e430a4e838c62237c2e7860b0c1e13942708de90b9e5104aa1964f08924c4202ac0551952009a730cb15165a0be458a8b2d15f6371e1c08e3e9a7f0e9c65ec93f1ec532be0418081027a01ec170827d0aca377a4eac4592b5d)))) (q (q (ReplayFast.packedGroup 6 0x51842fc8b7890b71cec39e8731013228645358a5f25fa27fa240c5eb25c202dc3e188dd10b624fc03b831b1b22004409e83cf18e6241c240934a80ef17ac97080b70f86237403b870d0baa14348cf8caf09c613fa42dc5eb25c202dc3e188dd05c20c6c6c88a5b002221e409e91c5079e0f540ed885b00c205c476c485b8852469407f81bd032d0b862f592e1016e1f0c46e80770e1a175428684f909660b843308881026e1e8434f82c30ae615ac45f470d807600f43d2450d8cb2196c09e84ff096600f203bd2e12116397443c8d8700ee2a5c09b94a9193513e62f5919f016e1f0c46e87a50f3e00ec4408ebf0baa09f409e8ac70f360f42128c0b709f22f44970802d04a2173c386808309e21434ae6470d816e09442e791a9016e13e45e8825125c200b438689e90b9e410446e90c710b6196a4f4c5cf25c202dc46e90b913d219645e787f31f8a3ba2386c5cf17a24b8446e87bd03b2216c9f9865b0e1a3ee2128c0b709f22f44970802d11ba094452b8f1b2126422410b87c908a9422601680b711ba52ccace904117bf13b45ef4f1b810a467c46e87bd08aa422478d87730ee2074c2b7827d2a29422646e88831f8a408c2768a96805b02dc46a873b0e7a1cc40164a5784a202dc52b90890f920c6c05b88dd14b6222c16683d50c9a516a844ca57016e13e45e892e111ba56743e488dd183b138c7dc4ac7861e30da52bc251016e13e45e888dd0e1a27a43e48e5c8e1b2f4446e87bd1cba20ec8599681026e498c46c87f90cc1094605b88dd15a6215c128870d211256742738a2290af02dc46a873b0e7a1ce43e5885684a313e42848ad3016e237460e88d90baa2b1cace8a5710a21f247dc8a5b0f3a222c16382cd24820f3432b938d227e0e9c1284a57816e30742ea88dd15a62b1cace84f90a1223643de8fb914b6295c269888b059a0f341eb97b1287642548c78f9116d1463e7c89163a8c223f45bc5095a2c62d8a563cc1d09f2142456980b72116396c2ea80b711ba52a401e8a9729da2b1a60ecad3016e237432c865b027a3074a6790952846516cace5163971a370c5b9509589663a0a60ec4f915a602dc46e8bcf274e1004786803b007a2a5c03e94ed0f49142649a8e5e89f302dc46e84f90a12173c60e909525c227a48208be1231e33ec8b151a98636516a8c7c0b711ba14242e7909525c22f8427c9041183a27a485c9163a18e0c6c61b50c7a33e56749f984bd0aca1a7c9318bf304f942e697085cf2116351400980111dd1425605b8509183a173c84a84f10c6254ea84ac68f0b9e237484a87391d622f8284ac68f11ba099c7ad8eb106364fcc3e58fb8983b173c569865b11ba216c5f0c73b0e7a3ba242dc8dd11b634b418d93f3292d142605b850910b6235c39d873d00fe04fc9708ad3238a301242dc50909f202dc273885b25c2288ca59904117c1216e84a8663016e142446e87c908aa081427384f9180a55bc42d8a2311b60bdc18e830f17c212fca1d909b183a429c9b68b44a14f4a546ee4c1da8762c6c58c8c1d1641426e5af8b6f171245145248a8d200a2c2a7cbcb7316a257a45938b0f1f2e2bd284ac509016e139c5699089144601fa2c5cb5f0b162e22849ccfb04ce27a2844c085010617549a48658a04f2c2c17c8b228e1b2b4c4418bcf1f8a01fa284c4f9016e1c34970850911aa1cec39e802da082431c01e80370059142638692e109f202dc46e850913d21f2472e8fb909c6508cace88db14b61934911888a9cbb4b848458d450026004401e8ac6987730ec58145098e1a4b844a580b711ba39743e489071f72138ca11959d11b6296c4459269248246cc09b83cd067e14227dcc7a50f3e0b444454e8391ba1f2c10d87a49cbb4b8405b88dd21162f3c3e48ac7007a396e7e2888500212b1e9f78ac69b832d944308b6294b71e8411081db2bc24dc252bc7c924fa29fc52b888a8e1b13e405b87cb0e1a235439d873d0e72215c444c68f19a616e4758803d006e146a42bcad30cb2537401e8037212a146a386c0b70f9623743868c052ade236c133942309c6215c3d2821b05c1099e3479387180a1a44531827104cd1c3605b885b0f9613e446e8ad311121c342dd88d90baa5674511821709a61e8444580812366549c1e683d7287629bc52d8bbe9aff3704612cb05183f36c45754a5b94b650ec5038c09183a0be46e08b04983b2bf45568a71145a499c5714c099b822dba537cb45168e2d2c58c924b15cd296ea1d8a5b14de2efe5ac8dc116b929bea1d8a6f140f2db45038b0894df29bc6e08b0515d610dc4494a6f963a2c9c38f906a94b72dbc8a28fbc91ef242c28282508e1b236c32c865b0e1a508a444c88911b2482c41f853b125a4dbc32e488991b658b460f88411259216e1cf88f690af3014259864f0f3e3074445479196be2dbc8a291248797298c1e5470d896604f427fc7a51d7e1e7a27cc0b711ba1cc43de84f90b9e4b4c0ec88db063a3ba49f987a50f3e3ee410d85930a86222a27cc0b70e6213fc97084f909ce288c38644f989fe252c05b88dd25c21ef43989027192a13e48cf879b0f223c6c3b9877103ea132cace4791a5c2422c78691a900fa1c2627184cb13a113e697080b70f7a1cc446e870909f204f48d48c250436076432c87a5096601f2384d2e121162f3c8d48a5b00f913fe05b87bd0e62) (ReplayFast.packedGroup 6 0x30760ef809917be02dc46e82e1183a01ea61dcb7528f217e25efc0b7005a237417088db1aba23743868a1309fe24cc34584b31c46487432f41df813200b405b88dd03be23643298bdf04e602040ca83d5232a076c44591ec84e72374008827307aa1f244444bdf83be02dc46e87c9195d077e05b91a903bd274630284ef2a59077e05b87c9013202dc46e81df11b60c7438684e3099627447dc4a138dae4fcc27f41df83be026401680b711ba27fc50986d709fe2224b2793f2942727fc0ef80b7158e00b446e813d032a2efc3868543222e1e6c1e7831514252efe0c981951ff9284e36786a10a86445c3318c3b0ec628145c997711629281648a8919103e522a4ffc1df013200b405b88dd1f7227fc0408f4d04a2222469593f293ff02dc04c802d11ba533c09e819509c6508c4b9ca1307a9077e05b8099005a237436384ff11121bbc0ef86f5910a09dc4048d2b0a8600f2377c6c72942003c38644ed858e0b0c3d043638dea1bec482425185920b343d041df805a02dc36388dd0132533c44484ff04364cec1668d2b03bd092637786f31209026605b88dd005a16642ca92de80ef09f46de402d816e237401680770f8624f49024077805a02dc23b80b700ee1ce4398802d1ef61cf439d88d511ba092412880990036297c4ff8a052bc909260168f7b016e01dc39e873b11aa020c042807f027e4b84569866108b6164c2c787c911ba1e8c1b189070e06242a03bc02d016e237403b82490f8624f443f85af0dba230c45d82a729ce1c5432e89730305092605b87c9049202dc7fa8076849302dc03b94b3005a2efc7bd88dd09da1ef4428824917be508c46d44ed805a02dc03b94b311ba115436e8661027e01fc276879f0b1a2374762c6330a3e08dc4854e5d8ebe0cac4664bd796be409c4fc4bbf9afe15044418a8b2966539c32c4077805a02dc03b83bd927a1f0c1de4a9384e220dc4014077805a02dc03b8477928200721dec8dd240901de05b87c9016e237401683bd00ee18cc4858f7b074a0c6c10b933b11160b1c7d78a97048248521dec0b70f9201dc05b88dd195e3ee412881df89c600f203bc0b70f9202dc0168f7b00ee11dc13c831b11ba077c2e7888908a6112c09e83d307ae2a4c5df8bd7077a59749554bd7816e2374319890b06fa085c0f291d103ce245c5eb8331204e0be440f8b28977f02dc46e8f7b08ee22240c394cb0c662aec3b987710c96074c38884f50f492a4e13c831b11ba3dec23b8889027a0f4c0c38c3f0f3e1e849bf864b03a635ec3198a5789ea1c4223bd08b1cb5077e7748077816e1f240168f7b016e237465781df221201dc44492e11cba1c3441e8543002622145494077816e23746578d252bba01ea016c0b7005a17ac03b88d50e7a1ce442d813f15a60944330919f010a14cc8444251827e2efc5694077816e00b43e188dd04a2364403b808314ad01de128831b00ee00541d281f31af101de12880772bf600b42f5831b016e23743e1888908963b142e785bb027a3b5476c83d304aa07540ed8476915732845b444778f8623743d0885d0f4a134ca1d88ab08ee3e5c4f488150e3e1faa455c7c311ba1e843d28d7b225e13ec455824c9db31e6c76c823180c208c276ac251005a02dc3e188dd10f23b52650cb930c322de2604cb4b164249c4584447798122e22128c0b7005a1f0c46e8caf04a221fc36e879f0cc213b4b654251805a17ac03b80b711ba1f0c444844b032204f41288ac71d8a51a4330865b05ee0c74331807b09661e7c3d28ca118761434a1d9245213616f4466921708ed14363e188dd1af61dc411588a7120d09462f580b70f860944a598f6684a302dc46e888908961432016c0b7005a021412888d50e761cf439c807f027e2b4c33085651fae467c844c69f04fa05c46de4fd7805a094446a80b70e7a1cec03f813f0cc2163c2c98ad30aca1ce4042808300ee4e1c6de8fd71c7a116c3e49083843a1e8a128c02d016e09443e480b71feb237478dc21708a935fe2a08d7e9dd30c6ca2d80b69d631c7ca314d7f910630fa5f0c5930b1e389a503c26d07a5094603b802d016e2374128485789da12f2128d4b305c2236cafe807e805b02dc1288a0711aa1ce40168857027e2efe7fa8eb0940f02dc3e4807717c20c6c12880b711ba22242258ec5140e2a5c76a4a07816e2374444813d089657ec18d827907a6281ca469097100d281e4a580b711ba241430b85cf0b7614ec9558a2309a629bc5df9163140e19dc6bf4a8796322cb4a2c8a869d8b02dc5638ec497c301dc05b88dd17c2112c6ae888897c32f846aec7c9016d2f861288077016e2374444850d1f722f84657c5d50bae1c325f0c13d016e2b1c84186610966508a286c13d1a4a01ec2eb850c911313fc03a8c2f0f41143605b8ac711ba196c330879b0aca150c34f870d02de0c741e5c03f2621094605b87c9016e094439887390e7a1cec444885684a302dc3e48077016e094418d945b07962a5c46e850d0f412a5e169888a8a1b02dc03b821704a112064308d6887970c6c9aa954f04f224b41e9813714c5094646e82e10f960942170c5d72bb9094646e870d0baa236c28683c70d2219841e584b31f7101de05b88dd04a21f0c2f592e10902173c5f08969235201dc170448184a217ac97080b70f86237442d8d5d0901295e43f808893d3)) (q (ReplayFast.packedGroup 6 0x32ba8d2c29d04f9463e16d8813113945ce10e932aa2c700d4018925b15013c6e39e8f1aa27f35045ab5109802e4422492d12f0c4a2e2c5908b4b124a2e22897cb61168a2c6c4928b5ea0172cc48058b36a23b07ec1a5503ba0762c32884c4e126ad431e5e28baea1730c0490b509b97da07f403246af8d5e48c21d7c3db08ce0a1c1d75095ac7a36ac4b583db08cd424e1ed896aa113323486b506d8e721f2c3b5500b967e39ec59d4427891e12549c693a9055a05a42134ffdab8a2cfa173c2e71661354e2de88cd06aa449438d8d529feb2cdc30c8b329faf379c5954fc18f9a27a2343c92b0d0e249a7d8cb5d1c522db209dc01702753e5e914849299d308541bd413b827633a27bdce0919022bc27bbc2e91eed3d0e84b93649dd3020c2a091b09db31f649be4ed5aaf24c7c570479b8f362d32762c1fd0495396e0fc929697af2f5c59d419d833a3efa621cab3188648d2711c55b0aaa1b9270bcbab0e3e2e726dec4e30979364658887b316153606795892c9aff1cec39e807c9ad31f341254d2b979e196432d853b0262361c8364c35858222fa60ec2ef03f6094a5f5c73703ee1dca5efccbf00ca24b4154877297af2c341f28ba48d0f3ce48b9413b82761a1a5dfc7310dba31443b88cad22852b1e9cf88f0950f1cec39e807a94bf51345d74a5b975e2eac6b48b9c94332ea45cd8815176127fe10d932a93d3086c3d149db834a11a24e8c30f2546101c14e83d292ff12cc79d48b98e76236a455cb2126022cda42dc5b90a2d1e6e5788b23258e2ce23cbc313186d1dae442928a8dfb237488e46f9843a0e7c7648ebc8deb24cc48246ef91ba115427385ab1d89181657f9791165d17ae49988b88b2b1b7425984fe89072ccc598946d0ed50d069648b4484e72214404403b807a00ec03e870d0f461ce44454267967e33bc594424997ae2c2a04cc3a511ed01de05b802d01321cec39e873900ee04f40ca865280ef02dc03b87c304ce0eec124826700ee17ac05b87c3013200b413986cd0682003c22893ec86831cf439d93bd143200ec535807d14ce297c62c924f21ad09ce36b85950b32420a133c0b700ee237469f824900ee17ac05b87c301321ce439e873b11ae235401688dd10b604fc1e0808511023d3401f826706821e8c03a82728683182430280bf0682242a133c2310f365802124c0b7077a01de05b87c9049202dc04c87390e7a1cec46b802d11ba01dc3668267007a18149e6813f120a120c48540778dde092405b80990e721cf439d88d7005a23747a68f43027e536c4b983a71e96466423a919f00ed1bbe05b87c9013200b4362824912fe250436180b70e721cf439d88d511ba099c6598101201600f2124c0b70f9209221e0c45b12e5092605b802d04921bbc2ca83c08ddf02dc04c87390e7a1cec46b802d04ce02142cc807f027e25cc841845a84cf099c03a8a970f45099e13393710f4601f4139c2c91a55099ea6682cd238d092605b88dd005a02641b182490d8a1cc439c873d0e76235c3198905121624cc1338797007a4dc409f92db007e151c1d2823084cf147c28b803708464b6a04cc02d04e61b1c05b82670f8602643678fb08ca7020403d831d12e514366c8801084e7026405b82670f8624fc46e802d03be13fc13983c189d21b5a139c1df04e60044377427391020bac6c08fc10dfa5a4a133c02d04e604f40ca8267232a576c0168273032a04f413391950d9e1b1c05b88dd0782328c18e87091e850f0601682730d9e02640ca813d04ce465405b8bd10d8e064c1e0807b063a02fc7f0968101820f5c29d91170cc624645b48b79115638a21e0c2670a8600b413986c7016e02640ca8bd1222e198c09e8beb0d9e1a8427184bd097e15bcb0380bd0ec650ec71b947f1d4a2dba133c02d04e6065405b83c10102020c44588dd0636099a1e0c0b70f9227fa170c29b04f909ce01680b704e60f042ea85d70b9e0b847a18d7f0dad0f0605b802d04e60b843e488dd03be13fc4e886d685c302dc46e87c90d8a222427f8e5b0d8a1bd43774273816e1f2401680b711ba077ca67888904a209cc46c95d684e702dc8d480b711ba00b40ef8889299e094469584ed09fe026401e8a130966250413984930df22412139c0b711ba02649c686890cbe0f0446d4099805a02dc46e80990f8617ac0ef827300320c6c6c880110d8e1b3c09e81951fc20f548ca83d703aa076c3d284d305c216ec2869007122e202c830450d915627a2170c0b7158e1e6c1188e1684e702dc46e802d01321f0c0ef85eb195e2b1c139887920ae2a4c7d0813705c22efc271870c89f32d5c21b8b2c85c3222437a937084e702dc46e80990f8632bc56385eb005a09cc04086c7027a2efc38682e10966445c8cf879b04fa392a170c0b7005a0264139813d032a50042f588dd0f8632bc5638bbf0d8e077c3cf87a509f22174102865f0a46416c2868a8705c230d4803856929162d2c5848c3317190b8658a8e5316ad09ce46e87c303be2224139870d001e0944695427391ba1f0c0ef80170026284c44084ed127a0d8c46141df8b2a16643cf4099805a02dc46e809903be0c6ca2d865304e602040ca91951116099e3e48a5a83bf02dc46e81df05c200b413385d50b9e56744ed8f4284cf02dc46e81df05c202640168bdf027a065403d82670f923072133c26719bd) (q (ReplayFast.packedGroup 6 0x4ebc53250898026004400788f1178e0e3453288e521114c9e02f827126b13d1649c8f44a0df20f499345c78b8e41baa4ccb932932237c96c80b700ee4a84b9252d997264f6496c54d392964202a67cb9329331b645bc8afb0c425262a64c62d298f13a430654b791c618240c984fea96b032c2f752f7874a329a961c8cb071e0cca386c79309de08743e088e30e6211548b992c30e1a0c5c53f92f7147d523646988cf07424a9a9d1c62b0b7e199447887990bdd4e6e46995f2a59b4b340418fd1036f1c3c38b816b036d457e2cb851ea2a336fc8af82f9060655d2849c8e1073e30e2437c52910de1fa283bd09702e21cfc3bb856f095a019414f880699ff425c3bb474b8b7e496448a85ed0532055c2ae8dbf12ba01444c289dd141e33fc06883290e964e8c4664cff8006028490b84c68e9717b42ae908527362542342cae316322bf458d861d2f020334302925700ee2c7a322c3a509ab1d2c26a458b87ba424a26ac4d5077a162c3e188dd18d233fc83b86450d5a0ef426a858b28c21f0c46e8c6919fe1a1483bc58b22a20ef403b86311fd5393e3538b8695b739dc574458b8f86237463483bd19fe45442c5861728aa1d2e31891508b17512426a87c311ba454430b8cff077a31a42c5874b1c9e2d2c5908cc3166e0ef4a248b890f86237467f8915185a202c5c68d450e7221e456d91070111393e3e188dd18d233fc8a886171c9e2b9c86a8b449c9f1f0c46e8c6928920ef467f84d522a2185c2c585f71c9e41dc5714e4f8f86237463483bd19fe13548a886170e960c3437381a719862b949e7821d275e078c229937322b51d2e57d8b931cee2d5a2c5c5f7069e162c3a58afb291a2d5a3a5c34f0bee393c1a08fb7122a2ba497885bd0e963722727c5f715de2d74a348e4ea933526457d48ab91562d2aa4ccb57291a2cb29b8c73d150e35fc03f9370a9172db45bc866716d533fe1de948b073213549ec8077061a1f0c46e8cff0cc631a4b7795550c0f4ebc32d865f0c0e1644b3a548b8f8623746428631074a13541de948b291f5164596548b877a0e9426a948b00ee4f62a46d4611f6d522e3e188dd18d20ef41d284d52916321430b95bf05ce19dcbb6548b91ba321430b8b4b16422bbc5b680e714762dec7008077166d51e63108fb79f6e3672a39cb4515d237dc59852d995f62d5c5b48b87242b069c3138e06a0ef50ec73b4d539c862c826a5cd531fd650ec7ba8d4b1666390c58b4d4ba87648547f58d4b1c864b6458d4d4b963a0c046f3907710f2352a96cc1a71c864b6458f4d539fd650ec7ba8ae315ca2ba45788aeb15da0c0480e871f1aa621e457a546996da16f45ae546387a60f340c69122a6732c6c5ac890314762d6a7a9cf5326722d627bacf752ab13ece7d98b2c99df33bca80835aa8b72df45c388151701396672c8b6aa8af2c7c21b8b48a893512418887310db55126a2b94489ea74ce47a9545789963b1aa2acaeb16da39dc5a3544d96ae19b45a254498e621f0c46e870d06261b6aa22cb371666370c5985443862604b4a635435834e381a87fc4e31e7503d62e980f521fe183aa15c7dd19095006a1282f906ae503421b9400a84b2c843538b1ea84749eca0f8ddd06aa10f4597541fa83e2c82a10d27b281a1774a0fcafd15c62c648518b16a81b2c245a58b21280710dc64754018d4e2d22503c31b140d4586073862119b520864109160a7e324ac4208f22a7df0874632512b8cd244aa9f6c49b09b50a3e626889d15ae0a3caba52bba5762d9a9eecb5f16fa19945c453d99f862e1c5c9866516d14f465858b7d20a22e229dbc6c9276d4f0649993a79252249c2068f22a7474834395882ca737469c17e882d270b1cb4466537f8e724df63e586f8a6f35c542f84c3b8dba151a3c8cc3b1d1e1e429b7c7311a1e1e4c2278c2ea6db019465f8f40a68f2d9c95d93468a3716cc28d887f0ae222fa6aacb6916f22e1c3328d54a6cb207c7ca535796be4d567048b609faf3f5c5a0534b8ae61a629a4cbad17462ff45d453478bde4ce62df85bd16d54ca69d4931faa7a019228dc4e70b4e146a987d3a928060192766c7311d994c2e2c685990e2d37b64998929124e1aae34991ae89ab23746f64073842226bc4d9895300e6171c35584d50bf14c0646e932aa5fb077446988d911ae11543d088850fe6445c0084c2b8e6230aa97dcb690c4a4b8697088f082f747b4476417982f605e41ab52e187122bea969d2d315fa55e447852d391e20e0c1c48ae0a59323c4963c38915ed4ace36688e309d23ee294fcb470c362d127accf5911e14a5e4d982109357070c2bc85a303da26ac4fb528b870e412a90acb1915ce0c0490a4ce3870a2be241bc83719c622f2944c01327b142268ad8057211149f63e091bca4d32b9489d8afea4cf206c40e896ca4c72f4c5b8523b904a48ea92dc9b913d65a32922c1f9040d352e4668d4b06a9271e2d182dd138e27da907cb1b168a2d949078b5ea4830f5c13083b0a463374457f521d8f9638b289fcb45227e2d2a90acc0d168d482eba28b6c908f211c45f4efb9df62c6a902c4bf0be947b6b6f8ae90c4a2bba774d19f2e3e4f42545d5c327e909ee2a088cf11a22a2c4048ee9002a09ea8f0c12b03860eda8ecd1492c224a7a8e3c383242546de09583b6a3672e2c7048b88a36307fc3bc51a983f2) (ReplayFast.packedGroup 6 0x22ea8add38d0896124a883cb670cda2e12879c88110fe00da86bc5b70e2943368b48614a16b24ec6208490a13b139c7c54ef38e72464a6a5cf531fd650ec33e8ef3064223341f083410e3a507c60392950f9623746a5508996762d3c5928e0115e5415648c8bb09fa33f0401b4fbd96be1ecc5b24efd96660c0458e4a678c522b9a24dc8431a610f064a9909f093617c207ac4e90e722d443988b4d0e7a1cec53388d711aa233c3e486fd0c62242caa9861106fa03d406e80f7016a2c647598b2f0782021401f83d71bd62d5c37a80770da935c654d8808985f2b9c5a386ad168a19943738d711475284e47191730e1a08743c98c2f03220ddc27793fc8def424c30b88e119da1f5c10e879322e61cc437c845509a6236418a8319062e447c77e93f3095612cc4538b47216a1bdc7e38b488def1bdc48f94e712951bde32c91170dee284a77ec8d311b2235c77e8b01223e0c5c59787d70ee61dc40fe84ab095a4d343c98b45016e2d445a78b490e4a3e1e2df900e9e67202c6d44bfb806200cc5fd8a709ccf187c3734e1fa01e2bf26d1d3a7197e1a54207892a99c30e8c4a0890e8d0b117c190862f0d0a2c72635c73310722b0e493877114d715bc6a6490196522c8c3d68b2491f318bc37a47fb92561a547ed467d9f7a2dba0a2c083028a54c21a9c08508b50a8633e8a6b158624043bd807711f20054498893512660c3c2058ce10182058405980d5015a0f4c01f8d5b054201945318e390aca15ac6d188db0ff60d4c635845b1fc24272635c40b158624cc49a893111f201dc480867d19c2030405980ad002a05846ad80d514c638e418783d3054201942b2856b0ef6368c46d87fb06a6278e1cc8ca686a71dec7f586d128763d4c4f18353220e399c635859a9b47238446f835313c5356e187840b07a63c4402f82a09aa7199470349019202237c18788f90ba6236c03b8015158624cc2058ce10182058406a83d305423c4453187391c722bcc5b08b8b16fe198c696c6271c3d0a8603182a10d3238e2670c30f081647fa480c077158624d4499890113c72dac5b68feb13c5324e1cc834693c750ec5ac866528a92406561893300ee23e4205890113c629ae47c830f0816336405791fe93c73fac04d830f0752278c1cc834714d6368a4f1cf532876354c7a989e315da2d6c9258b1e94d750ec7a98a6b15de2e2c2fd8e4301ba4f1c5904a6b9ea60ea44f18aed16b62dfc9258b1f06de4f1a4f1c5f90bf603744ea890316c24f1c58d49d5a4da19948eb88670c7e18f42bd8129094226544f184dc91f32b0c498893512660c3c2058a6b1c72202c03b867d074a0d141a380c101ae058479c83d3007e3a843f187f70fea09e43fc89d511f20d3c470845304ae34b42e884b51b461b442cd8205045e08742ce8c9316fe2d8487991d71715324e6498ce117062e3c8eb8b6499c334445af8b8923ae2df2649cb751a222dba47cc1e700ee116c7f08191192623fc47c88db0ba212d479d8ce09927079c76d8c9319c3301c1a98b7519c22dba1a9cc071fd63d4ca1d8d5306a6356a6a9cd5315dd356e5ad8b1b19d7240c51d435386a62c7c3328e2886a7492c5788aed15ee344438e901d06a628ea649c8df0ba2183a603caf316e22d84592924b171519f6205830f0cf929ae187840b14d6035c8ff4ac3980e01dc5614c07881624a44958573061e00545358fdb00ca46fc05793669587102c494892b0ae60c3c91382a100ca29ae0b791fe93ab01fc03e807b001d2406205893512662d2c4808ae6931b3f442324901861e01dc5a28b490cca189c2df85ef018247fa1c1c30f081624a44958c6d197e213c0b2950503f23c42127cc0716bd025e33f881b1229024e71185ec80af1f0439887a48027004c9d3401b801e4334127801b001e433412788f0807b0bcc3ef8f50806f003c866824f012d004e50f93f0801f004c008800f007a435c4808383006e015c82a403d931a4a1c93a8901012610dc01e8235279126364c6890180764adc8d6403b807a003c0088013070600ec9e486ad049e24044ea92751c864a1a01dc8dd0f9200ea4eac03d27920044009800f0b7a29aa480d15b00ae316486b80110026003c93a8a6b016e4144561403d8c620044007801311be00f48ad860d1f0e173c36a803712021f8478e49019baa1f54480890487070e0c9e489d524e90e0e0088013001e00f401b838322b6015c62a8631016e1b5430649d58022004c0078a6b007a00dc1c191ad13aa492c9434a658d5a51e24f7c54f20252756ba9898d873e26321c1c633070526360098011001e23844c6831513a924261bf92d4849f0044009800f14d6093c9e4861d24e9229621b846c87071f6c8e7424f87062294944935d049d22960098617001e00441c188df1f0e173ca2086d5114a004c30b800f00220e0c46f9441007a00dc675890192021bec28f48a59122004c30b800f00220e0c46f8f870b9e2b0c484824f12663ccc33689151ce647aa127c0130c2e003c008838311be3e1c2e7824e8707004c008800f219a29ac3149274849f1b54a20409780260044007803700ae23c4476837d0f56006c0499089071a025c86b87af049e07fc6ad401b91da1eac1be80130022003c01b80570036025c5e28c932511006e3d5837d00260044007803722b6015ca08824f003622944f790d70706))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x462c31e926f10ce1b940948579139540165a38b1923c62b9a7d5d3d115e130be6588c2f1f56560c5904fab985e510403b86970542198cac18ae315fa36cc58e4ced91c233b2617ccb1185e510499080770d2e0a843318f5328765d5c862947915c22bac5128a6905f23eac80254799c8636c458250c595e6478c5b84c2fa8824c8443980770d2e0a84331877b11ba1f2c4828617196201dc7a983a928865d5c617918b28aa43144ea85f8a8872c1c5bd8db115d95106990807727fb560c6588ae928762c6c5ac8f531c854fc61f68daaa7b72d743538b5aa64301dc7f58cb191be32c2439c0770d2e02f41d384051c7a24d42b98873088e4c845bd8b1f2796329c5b593c9a3c62bb2990c0770d2e0a8405e89351e9638f42b9840510e6111c9e485bf26422c2459082f9119a318c38e8b8d18da2e229e5cca71fd54c8635380bd279601dc3318697054224d471e8573080a21cc22386270b7e4144b728e43264218c458253cb817a16fc03b8697054224d47a58e3d0ae61014439844727922b8457182f918c62bd44668c6d0e3a2bc29e4cb8b16fe2c349ded05115e54c4605b8b611caa198c2849416a39b10141e64dc785f2371a569cbcf15a601ea64dc5d519353e8613c969a9c371ccc0eb8831239a2a4c4008803006e3e8470d85d715a658b40b79310959f250c567503d8e4e40f2239c47327954e8eade8bb0a6cf2bdc3118b74a6b31cec2779347aa761b248f6d429296e54ea8ebc1850e212856ac391d723da2852973c86115e9483e57b862916c947b62e985d100f6235447187cd17a915b62b68854942b3c74ac388e323ae185c308953b03261b0c50a93bd27de03ea78ed1ed2a8d28563e6861723ae561c471953b0c22064c00b80ad268e02d407b8313258e4aec78e871b0e724d64120822d068e4ee41eb8599006e2a5c36a82cd07aa4d9c50a93a9235e446c90792e6942b4d9c1eb85b108ae12fc50a8d6b294e520a50ad39f14294d9e9b38b40a6b3005c8eb958711c6185ca9d861103264b1c78e92bb0e721c6c0569347016a03dc1898e89069648dc1be823707ae4ee42cc8037152e1b5416683d5142a46bc88d92e7241e2ec48839054a41f18a490752e7922e2bea50ac5b108ae12fc50a9367293a3ef48b8935925cd4d9e5b38b8516564d662df8de6a68f4b1c3e290f325763c743d18237045a5012963c7310f7e4aee0ef84fea3f71f049b351eb95da28ec57551d591b247528ebc4e92b0d45c68eb8b7ca15b2e243538b7c9f0b2ebc5c1925716c93cd646983449a5b112c1e647a99106221401b422f8f3e08bc3d44791889600da114cb870d6e2de20dcc415074206e46968228847f1e8422a888a84534a241149587037210541d08f3522660d348b88347142e491c46b8d270ae656b4791930f02d6327424b823f0f213cd60dc93c31a4d08a679a87cd11c606e420a83a11a4e15cc9e1834d068e571c98788d727e605ac3d28229092d3cd60dc8415074234b61898d6b068a035415580650ae6349a42bc8e3215906e63e681b88efb175c19ec5d500f506e648f893b12724a2420a83a10372234446988e511c6285ca4683450182058415581f3067a197c32d85671bfa3d342c88f8500ca150c01b944323f50cf6ac3833d268d16e658f866516410cf625a88f11d1e08ce9638b28837324e420a83a1037208cc19e8f350b72235c186831325aa4fcc7dc808303be29ca2dcc41507423cd448f893b12724a244058d6b068a236c61580c102c2079c155871b0e7646fc6fe95432a9a4fa485686a10b722e4457c92bb170a34b45b345b9896a1d6c5f88fbd17062bdc9d18b8e896b3bfc2dc433d8742235446c85d3254e35ac79c80d68467247c20a83a10e72298c42b80d504660d1446d81f30ba247ea119ca63123e215c0b380d501821ce43b58839127624e4944841507422364188830f067a47ec9f9877d096a1e7c3d280830fe612f425f8eef091a08cc232861723d64aec2fa8b66a3d723b47de85f50be24f742df91d78f662e0a777c1951ddd215e39c876b14c610541d0834d068e571c187831323f64fcc25a87a5035e08a48eb41b9923e24ec49c9289082a0e84ac388570e72298c41c876b03720d341a395c7248e0c3c18991fb096a06bc0b9818d026212343c8cfeb23d608a43d284d30f2106e694488571072561c48f893b12720e840dc88d9061a0cf43be91eb2f62477e74785b9a9c623c225ac739006e16548ef41b990ae298c06a8739037224ec9448635127210541d0834511b607cc8fd84af096a1e7c3d28883045a16e42904857837224e420a83a110ae4d649b3c731254d4d6676384cb25a9215e79c973310a906e649c85710ace20fc9ac81b911ae236442b92d483734d6441f8f1b0ada15c4030893b251218d420a83a11ad60d140b080d7237e02b49f481b9047a14829acd289109a20fc2b685670ae2018449d86352b0e247c49c83a100fa145c26984e325aa35ac0b080d70166197c7f5879123d54b5646b831106265672944c8dd0f964a1e49a8cb2a4eb21845d65227812a2e0a242c7c705e6092a03fc3a111ba1f2c2428cb280fb23949ed93ce80f701ec03f807d006d06e6041845d091a123c49d81b8a3d72be45c28b2b16ee3aa635b8ea8a3af05cc0c6848ca39f21e439c8835117e158440051ad8262197a8c9c8350b6a) (ReplayFast.packedGroup 6 0x353605f807a8bd7009c32f865b0b22151c39d8ee686c7352c4988905063e4a4409d88330c5e3d4c2f586c7016e1b141b190f31ac600da6a5c931221a04ec68d8931063e24ac20c929125723dd4419939324f60f5c11d8a870d32379c677c41f04921c7c5a88af522ea2d8a543cb191f3a2c5a34ccb1724d22cc22b5cf531199107e85d8b0a863f04ec4258c05047620cc6bb8931063e241c4828617083e1a5c1cf8d3f0c6205167a9814481e73eac5af403981e600e220fc9311e2d0d7e9888af2863f04ec4258c0511be3d4c11d88331aee237473288e111a6346c0b790970d2e47fca8941459a9647c209dc31f027624c4493892906be018cbad86930ad622ec20f83a5121e185c47082a11262249c46f868f1ea61a4c7f588dd11a62344331823b028a29345b08b7122522e5459d8b7f224a17ec074863d19e6379a0a2c2a11262249c3478f530476051477e8ee116dd05161d282a1124e1a3c7a986931fd6308449481710cc617e42699003028a030471493fc828b0b1c1a48ce503e6223c0a2807a883f0bcc20f44fda4f63b8220fc1710d2e107a1afc31f1262249c494817100ca310415288c50b6e0d7a23fd19116f90d7e34c88dd004d0c7e09d8931124e24a40b88907120a11fc1be8065235e31049c382a5118a1c0431884fd2056009c3d28a87063e236c5118cae863f0d7c0ee831e950f08148888f7519de507a09dc931124e24a40b888cf11aa241423f8065235e31049c382a5118a22f4767870101b613f4815802720ae43cc4408a87268204ea23fc931120e05c4031975b0d2611fc34b8f17083d08ee49887cf10863534ab688cf120e249c4948171054a01942b7823b1e1155b642187cf12622b0a535ca6b124d36565988b1b28ee379a6a6c8430f9e24c4462956d1b2a35328f8cae1160e2c148f88afcaadb210c3e78931118a233c482892712525d6c0b880650a0e0aa478455638c621f2427486fd0b3247b2064c0810191376e3e88ddaaabf15cc1558d8710a62162aaec9190c7e0f5c08e83d0a59f1ce4967419d8dce0674372555b882a556649d892eaaa71eac8d8534b92564d2c494550b926a10547e5950b1fb537b694787fb212e37b2aa3c54300f555063568b04a4131cc41d281ff24fa094c1539208a6bf3f142e9520983fe48224c6c98d08ca182c306808326bd54e62668064aa4724cc6f69523083a32faa97c7d71c5954ae73b8b52a057249c8158928aa5308ac02b4ebb8e623aeaa93c3112a4b0c4c03d5523925224ac4278f22aa3f035403d551d8bb20762a8dc5990dad545649a8cb89f5b233c46986da998f1f5c6638fad1871542e1d1974f192953b659883a50132329cbdd51438faa4db286ec7bd2285078686e803f03c20c7618e807aa7ab08743e38ebd275e064476493d50e7a08743e387a326e600dc17482951ad2140494288bea9cb09e4399877127a2352455d479580320054b8887950ee5537643d887d006d536e99e9116a9b31ae419a802b06720bfc1f691e6a96f174c6155483830e06141bd547991ba1f341cf890712164546319894a981b0e1440f861d181a4304783923b199e2324181830523ce45443af545795ee2ca45ba944381ce187451d435381060d4aa20cb071b522c0aa12cbe51691500646f86310ba6183a9f8c30f07a54f4646a93219006164c4034d51910635428fbc8d50ba2173c862c8031012159c2a245d38ba6174403d50859ce250ea814c39b19ad3dfe22891f69e1f020c04284589afb01dc7f5409989aa23743f0830d278e4f3c10e8e89032207ec22c8d7d05a602643d14be997d24eba6d0c71d0982130c01285bf1a22219476e88cd0f1a07248c5863d22ce02a42bf8957137227ac297880d287230f46d08c4693df07243d6871d0cd619bc147896d23ce26c43ae9575064e27ba147c7ad2b26208c1474d5f85fe0c2458482a1166d27be0e4957505f20c8c1b4820e8d574a3c35587fa91270c7478748739952237c03b889310e61a9c97b8b0691272c0415083a516ae252c7b08fc91b9921ce97b89ca8d2f01dc3318697054221cc4498b0316122c1c4eacb010d4e272e73c8ae09127272c03b869710e60a84331889313aa2a245bd8b4b0b7e27bc577838b019a17bc30b929b284a500417c84371b8e377406f88cd24a6253c102871b18ca2e2a4f7c89300ee27545bd85bf10e62d2c5228a890cc62bbc0668d5f16420be4a0180df119a17cc6e381c50c7a12743a789ee9abf3a344e549d59126272c03b88730cc627546af8dbb969239e45764d5f80ee198c34b82a110e6272c44989d50b7e36c45738c2f8b7e36c45348a2511be17dc3188ca718f20df4b7282f92806377446681cb0c7a18fc253817d014a40a407749d58d421a9c57689d516fe36c42dd86fc93ab03343538b490716189c5608a410d661ac446f863118f25094a2b82f90bde4dd41aa489380ee2d6c34b8c2f12622d944398b451396198c574838b16ba069c3538a39157229f446f8f7f0c6216842cf8c79163610dca0180e311264fc423649cb80ee1a5c617893110e60a843318feb1ea650ec4e589d5168a307e56d8b5c93ab3faca219755183e0ea472a8cd1210a567c79391630bf2462c31e8af715ce313c71189d51b76219c6af8c62939750ec5708b091cee2c0222dc3d3079a063422d48678c3249dc7939085189e)) (q (ReplayFast.packedGroup 6 0x5cec07a841f15622cc45728b37146229d47518afe883f03d45e480b50d1604ec03b868f016e13b42c8973b29125c642de88cd07c21c7c20f908f15e9164605b87cb0b9e08ac37e84e90c62334c366885a81eb04ec05b87cb179202d43458663168a2b9c5a58b010b22173c07a92b30df916466d98b4689db10ac7ba8431073e3af464c911e88cb125c2478187245109063988c3081771c7c6f340b5827602dc46e877b00ee090400b809b0bae2f2427689330bd602ec3cb92d50e3602d47ba83a505ea185c6538ffd08ca0474057859107ae47fa232c077179213b4499813b016e09042f580bb11ba005c96a80b5074a329c2eb87970e363ff432f865b0a461a84241879b08ca482a2c8c5912e963cf41d98c27164628b459383071a0e3ac22c8d4451e7a5eec5908dc316391196a768caf101a35fa17ac8dd254102d62eb8017002a237403b839905ea02d43e5860719090bd66628c592976348a05dc4ed12662f2412085d7016e237403b82f50cbe445c32c80bb016a04d446d859108c91a1e1cf8eda8b2323743e485911c763ca47728e8a8b233f7462a44658e361a8409d80b700ee164436687c91f0613a462a8631046e11922c8cf7524f65c6446684830b7a5c6a17acbc909da24cc03b82410bae005c05b88dd0d0e5c042a385910b1e196c05a86150f961e8c10e82f4995f3ac46bf8b6285eb02dc03b8a6f0f961e8c10282f528451a1e2b38d808bd713b44998bc90482175c05b88dd00ee1cc4888879711b602ec32f865b0bd6416c03090dc89db090400b80b711ba249c34387bd0e62519c65f8c3b09d91a1e5e4813b016e237403b921d0d0d2f265e880b6848302dc5e880b7224235cc46e807704821ef45e48cbf1e162f7c496877311b646a47954bc9816e09048908d7309d922e6499801c89db04ec05b87bd11ba3c242768caf0cbe445c32c816303be423449986d689db1ef446e81f51e36085c5118ed9267613ec44584ed0499090609d80b7224235cc03b88b90d0e24cc5e48f39125a058c32e865f0b9e17547a6807b299a09025e4c077027622e43438933016e44846b98bc8a2431cec39e807a979304ec05b87cb00ee3c2c46e8f5b11b638ec6578f1b042e222c99d48b99ae604ec05b88dd00ee448406b8f0b179222e2890c0611e7258ea45cc07b0baa22e271dc0811e9a38ea6bfcb7315ea492c5934d73827602dc46e80771afe24b46b98d5d12fe018429b8f2b01ae443603d92d517930e945e44d7f827602dc46e85670f9625fe6bf897f26e230ea850c4ef1e7535fe2c9888b2e0202046bf85949f7724cc6d14de196020be489046038ba6288c3018eda9b9b3f0c6d34dbb9b9a2d5a6a1c8d911aa4df2617c8271f750bd694a82f515f9308e57d8b931b622da2449cb4516960d8e6d88ae6859f2d5c57d8b2d162a2e4cb848b42859304bc1ea4241842e4cea0eec1dd0457174400c801711be329c31884e1073e182c30881931845077674688931e12237ca8a87d71962329c11581dd06f20b3cb94831b0e6e076c6a1845a83bb224c653822b19623a3461787d704821cdc0ed81dd06c637843b942419126329c11b88df0fae23e4746813b0c6226342728c2f1e1202dc2e9822700f6090404082c928261b5419d9400985f17dc6178d85212530be46f87d711f254545a58893040a4bdc5908b0905f2429a449c8df2a2a1f5c47c88931d1a4bdc617927b07c130be44983630ba609021b1cf0925ee0d8c93d80b711be54543eb88f903ea321c8868c2f0b76233439290ba99df4a549ad8b0084833c2497b8363027602dc46f95150fae23e46538631185e1ccc41c8c870ee2090467284cf267e2632617c13b1eea51ec05b8ca706fa18c493d88df2842443406e860f0c221a8426993f518c6320c67785bf0a3a2d221b1c7d711be545479f88f906c62c0a449c13b1e1202dc46f95150fae23e434b82a111261cdc399807b1b7642846178b65168a2d8479f8b0314722ae453e8ae916362d8c5ad82f9086e31246ee83d707d60fb4a01820d125a038c6b1880b1ee5428646f87d711f23c2438d82a1016e2c245ae8b7b16423eae2df8e749b7703dc8504c2f827602dc150910d1f5630bc5a48aed1b761a84a00919181ba04526ddcb7f1706217c57680cd0c4e2d241c581a715822a145208dbb0cea19e408d846f0082463c89c4c2f8cca414457386a7185d3eae583866510e5224e150813b1e1202dc46f87d711f2224c03d81d9063607d40f285bb190e1dcc12a880b28663eac85d8361221b2e3457a8b8120a22c3a85dcaf316fe2e2c8e98b0c9f572d841b08b629f3b085c6324a73a99a222c0418a729e131cc427490231446174cab14ee7966a2cc4572905115fd39c65ab8b452eca2d2a6b1c529270104ee3ed813a99f333e424b4d4b96fe16fc5b04cef95d216fc5764a87963a171458f49319eea5c622b5c665226903ce7ba8a8701e60c7c1b185bf16f62d248478b3486c72d145ae8b3107b251ca18fcb070b7e2c0a079c0f3063e2bfc20f8de6863f0c7c5a58b4520a22d2218fd27b063e0f6467788cc863f2cf438f8e748477562c593414581060204447413b827624c418f9393252220cc11d92b924f6051446e88df1cca01742b5414586c6352c2dd813b1a3624c418f892b08324a4495c8833120a185c9c98163109208ec2f58e710289) (ReplayFast.packedGroup 6 0x9ca080c10102e31c2403d4101907a539c2eb9591216604d405f865f0fe620e4016880b0f7e04d4a7385d70cb61b1c01b86c30d42040446988e502e20354a98417193d2134c0b88b1517622de459691c716d105c60b88251067a186c892433d96263a7c5a0425196623a7c5814171960a3a7c599410193fe00da05fc83d29ce00b485988390e6602fc2eb81350cb602dc46e879711b6007405889410dfe10840b940bf907a539c39980bf00f62f3c2a194a1016e23743de825104e502fe05f883d29ce00b48598733026202dc46e87bd25fa236c32b817111064e9422a40bf907a539c85987330202234405b87bd067a19742a087f31da2408c05f863303a600446bd81b114ad0cf636386c50ca205c6007938f04e5040641e94e70cbe564499e87f3006e02dc05fc221260100b603b802d02e21b1c36290b3026e20f4a738037067a150c18e82770e661fcc5ff8075284e3dfc32886c3020202fc974807a867b1724a54865e82e3202c19e817103c32e446a08b6682e30cf441c8367005a42cc40587330e16245c09b880b07ae3e840f08171122a3504b34948e82e304dc405817118ee1e220f0c13707ae3e843898195078a1e2436b80370b9e337c0f043c5832a0f5c1e2803f006e33045e543c58c8e0c741e28bcb10120b4ca7f471387ae0f441e78277063a53fc5e5470b90162c0c48b83ef017a2d122e4d19527be30fa19ec367107200b4859883b17262ec45b48b15026e172419e8b2d2c0e05c45ab8cc1071a484c5bc433d8c4a1c2a0b8c137062a3dfc01b8fe108a605c41ea87f9235a4b6c19e45c99f424e345ab83cb871a412a016d0b3026e20ec41c880b079646547d083d7271a05c432d865d0b9e1504afd85c9216604dc1e58fa102e220e4418802d10764e344a381690e66552c38985071db1172648b94ce879742cc09b8c9b063a20f441c8ad312ee01ec84b816f0bae0f2a1b3d0b3026e20f441d92ab0b923e843fc83670cc2326c2eb807a86cf20f4859813710764aac7d0830f007e3f8401b8d8306cd172639985c92cb10d9e399830f296648bc651883b21664aacb208f4f02de285c1b3835292ef2b4ca5985410cc2059409f80650a6201ea18ec31b063923de01b88830111216e31693b690a3232c31285ee900b1a9c31f479b8d4e462a37cc643220614ba377c447080a397c0b58928854f231c48a85df0eb105ae2b98491091e05ac15380648c0f10540dc892882a7054c0ad8e668c0b04944bb45eb9b4e2d4a2c8c6671b4d145631f863d029612745fa436d91ba0db2276c8dd0f9213a4694441388261232241c195111111ee65386d906420e9c57b8b65146e01dc8288b82883f275c4ee898912ea25440288c470d52173488242e7874e252a120d0f30f45080e6778ae315fa0e2c58c40d7aac6342a03fc0b711ba02b469f80b500fe02b405b8077077a300cb9240ad80fe02dc03b80b50406035ca3c911b015a090206bc20301ae175c05b82e706931b0c5f142e7816a534c05b4203816e11dc6548349074e035c2eb801500fe02dc3e58077016a0b9c10e831927d2092c76d80790406467c3034349874e01fc05b8077016a0d244a0847b083e235c75e8482883f035c03f80b700ee02d420f8483994e0b9a20fc7cb06321be2120ce1704822d0a1a4cf4b016d035e05b88dd0f96035c87f80b701ae107c1a491210906138c7414483816e1f2c89086ef1115107e00c91210f9623749f990a11d061e9410e8a72869302d406b80b7224201fc3e588dd00ee138c3d2821d05cf0d241738e1716d22d0cbbc8b1485cf446c8e182e707ca350458442e7af462b9206bc0b7224202d488d807f0f96237403b807b1e36085c51187a111160b1c54b808101ae13a407e8a7f06920b9c1d388f685cf49ec89f82e72e4a53d491840d7816e01ec10b912118ca02dc03d807701fa4adc53f8f75297202b655f8605166501fe05b87cb11ba191417a83a500fe448405681df1f721414271930300f502b603f80ad016e107c32e93c30906175433040ad816e19143e588dd12fe02b403080d70905107e03f80b70c8a1f2c46e8161090602b405b807f02c2120c2ea841f224202d48208dbc8907191446e910c883f02dc07ac63305e902b629b897e80ff02dc17a8633016e0c4c20f91ff015a4f1c03b80b501ea01fc59e8b391686569c61640f5816a2cb4a478b27185a2c8a03fc0b70626107c8ff80ad278e01fc0f3809b016a19141d2877b0c6e329cbd884831c2e03d2241d11b2e262454adf93ad0e3e218491f8eb127221d7c13094690b7a00946838ae92396310a20fc0b5016e191446e87cb1c5a252c1d2807707ae11d49e78ca70693446c20f8483294e385c120cb2d01eb54446f3407f81ea02dc17a861711ba1f2c71680b50c8a446c1d2807728ca0d241eb80c102da1094032894100fe1454653850f0482107e48b94608483201442882410a4615d43318fb1294e1b9c5b48afb1b4a2de2120d4a714b621845d540f5874a02dc17a88dd0f9638b43228077016a018c0fd80f5062651949d4915081eb07ec02f80631af2035c4bf930f1e161c0c4a540b5816a301412080f5083607ec1d29465069a0c4c9e14241816a02dc3de824081eb2f2405a868b016e01dc3e580f505ee49ec37c839f1a86448475e93af1d1a3c3cb3a8eac81eb2f2405a868b00ee))) (q (q (ReplayFast.packedGroup 6 0x310e73b8b2e98634a6c58b4c2d81b2328a55fc1e9157e469a602c21d11ca04cc1bd432f87460cba231c8df19490cbe64595c91685055e0ab8463065e4dda00dc2f30b6e1f7c01e88c51066210c4258d1b1aee2b3c0da859920ca124c169801a980707f47914bff81ee18525fac6b31ca12fce3e0936f18212f5e3a5925697930bfc0638334957f231c46585e2955f2c8c3d98b28953f1cec39e9542825b00e40968d4c9517171405d4a538062294a3c6c78d20e514560108514851f013c14748738db221ca53fca8b167529ce6688ff894af18843754a358d5a17fa511c5d3219927fe1a7902487c35a141f049e982765a0a437c72510dd17462e891088ca704e4329497f8c4e44b24bbc7ad2b250b9e18882e691ef17449ac4887862a3dfa18cd54f0ef904ce64c80d9862e036203dc13300f504b6096807a827304e403d40f781ee01ea09fc13f00f502c6058807a816702cc03d40af815e01ea06cc31900f502e605c807a8137026c03d4017802e03620a1c017028503fe00b80fe802b00540a140fb802a03ea07ec01501f91ffe5748aed24b22bea3cbd44d16911e260fa87d904951c4e0cc87108da716ac2728516882719943ff42338742104a0f0c1e5106220e45d894b103c107960088839101608cc0f286d30e2618cc95b909323a11c4e95b94410e262f945738b49168e513472a471397ca2d12369d3d925f1079641c81e5106241fc4a58cb083cb1f5c11980111072202c3998cb50c5e424c38988d90ba607d43698b15165a2d5c57d84f905f2429c1028c4903ca0f6413c8b428e271f5c3179093107232d446f823304561dac7ba871316862c545968b572e822bea3b5c31d19451c4e405801104661f5c65a88390da751045f286d28e1742ec5b046ff8cda3952369cb49289a24522ebcbaf16222bdc5948b531a422d922eac18702e511565a485bf16890b5613b82d486272e4c5ab81a715f50b9e0fc81e484e72da486c8b3084a3505c48a42339f5a1ccc51a830d074a07fc6634171a82e2d8206acb2d2ea22de201dc8e111be00b65b2945717050046008802d00aa00b401d873311ba1ef4b0580d507464aa40b840d5807600b446e8839106200444a5952e805b00ec39980d5061a00b473e88e50bae175403d81f9044607943fa932a83c32ebc5d88135978a2e92016c053002200ec39980d5153e2ecc186802d046606a206ac0111e3a202c008803b04a203540f080530e6604d4469823391e20df49534135826a173c01d87332c161b4c03d84cb272904d606a80530076004401688e9035204d470292a8826b1ccc01d960b002200b441e883100f6150c09a8ef11ed23d347c740d584a200ec008802d107a202c1198bb303c223c41be803b11da1eac95480d4826b1754b0740d5807642cc4058917122a0f5c3318171026a0c4c06a950f02e5094641c801117262ec497d8b2c8467173c39982330a86583c27794ff17e609ca119c73311c63d6c369952483132394888910b00f500ee41c8011005a08cc01d8188836317d484c8dc6807720c441c801103620b9c399883d005a1ef446e845510161bfc836803b0e121c2c318825127f10b9e76d82e718dd094648a867704a11c2e46e821d297e51e237fcb3716123a7c5c944558a82220c6b884548caf1dac47b4233907200444058233162a2c246a08b02846720e4119950716d108ce0088839005a202cb3841b1907220c4008802d101606c4119865717262e9457d862b1789195e32b8aff166e3fdc57246579d3e2c34b6e8bc48b932e2c1e2cff715e508ce5d78233167d06c641c8011005a02dc0c4cb6717622d045c890bd1625040647388871c2201ea05fd4e729b5004605f810100a620e4418802d10161ccc0d88011175e2eb459f818904673a7c588418986fa4bac119401183620df400880bf020200b439983c503120ed458943c583620df400880bf020220e4418802d2166202c1e28b3b16c22e945b8861b28d6424474f8bc0878b18dc3d886d929461ec4add880b122a21943d891491a3221943d88147078a355c8b3916b0d050f165ac94fd178906c600880bf020220c41e285c90362498c5bb45c996ce2f4c5b041b1901620c441c90b3028e00b405f8101002206c41e286d9107616f49098bb114b22b645a08ba3031221945898de316aa172491d914912d627044fa86570b46561c85f465785ba227a2e4c20d165607fca3843c596ca2eb41b3d21316e906c605f8831036208845d64011907a539c85985cf2b621b0c008865b0a860d2609a807a8443483c47841b18362040441c8ba5005a2cec05f8ba31016245c6f18bd7169e23bc1d09090836302fc01681b1101620e401680bf02020d24859822100a620f4a738de317a6245c74f8b5507ae2c4c186839525520d1caaa80d52a8e55321a4cbd3176108860d88bd31c422caa0d8cbd31681004641e94e70e66173cad89591267a1fe400881b10442234c13ac1f52ae508862e786c30cb60cec68041b18e660c5c55741018e66040413a85410ff21fcc0d88220867b173c1a442218022088499588d303ea07920d8c2750fe6040441e94e721661ccc0d886c7267a234499581d30f7e35ec3cf827b89ea13dc3884275820220f4a73802d0e6609d419e880915360d9c04186c504f64e2a1b3c0112b524caa19ec1011106532c008427584ea) (ReplayFast.packedGroup 6 0x12d40a98cd31a52239c1cd8c0b11e23dec64c81a3197a32bc9df8a3e8347322c694861f0f5e2e5c780800d05e61eac0a98cd312223a0c6778dd1101602142bb85ad117e331ca2589f50346032c92b88510bde17d4a2d90710b76259c6ab80dd022527d67418d290c3e1ebca258cc7172e2b246778d4f1ba2499c4ec89f5021e21442fa9071098d27d66e88f011122353c694861f0f5e2e5c40e8ac912d627d42d28e8328961bb46774c0b9a52187c3d78e831dfd187e7418cef1cde23b20a9ce8319de187c4768e831a0633bc30f8d291a9e374478088910f5e0bcc5cb8ac9103a302c1be84b51d160f5c48981531c56399c4b5819913ea12342d2857719793a2e48890071d07202c7808e7d92860bcc70bc5b7262935e63398fd29a5334a4006ce7d2bb2244470b8a191af2003273ec9111af23ecc21b8e7d19320fbc6248c8a9cfb24447808e170c8a28620aac3f3123205542344e179c2e38eeaec8c8b1cd2331a70bce1719de39bc71d4e179e02385c405894305e63db271dc9111af238ec7d94e6f8c56322a728c5ad006d38ee47883891915385e3e28f009ba320a440d8b969b87114c3294dbd8d921b2c01b4d81a1e601d43d14d7991ca3c044058911043a04cc6bc8d8119a603e49f784e906f623547774d819e0224444058295073e2864645837d1ffd35e614a839b073e08749b987c5006e43cc17488bf117a16dc4a44295843a4dcc09987c51d7a4ebc0c8803721e60b1414a8fc10a0222fa6b9d4eb02de1a7a6b8c6cf0d9a00da6abc88f0b2e1b3430a4d43917a3b3c4474d29972a20545cf4d2387321352006c9111f6600346638f0119de24fc8408c8b2496334a006cd231e0224446458cc7016e516c0068c99019a495c30b927e801b00347804d239e02250c00e4d2186064e1268cc8e317aa1842242c1f309092f5647188d517aa174a677ccef1711340e2fb86ad228a33be40a8b8c99bf198c48c4cd396e620545b74cc796c620545af4cbd889a113c01b4caf861a588264ccf991615322e57a881515e131e64a193a90922123c0da8c0d85e2019259ec7c50b5a22ea0c5cb3d0316005259ed5ab0316050a59cc8cf203d1d3e6df882103d61d82384cec906e50cbe9c780f686333bcc41b8a9a83131d3c90c40ad815a2d0c59e870918f253da056c32f015a2c5c5728b31167a22e459b8b39166a02d40c4873906324b3c621830d2f352ce659b8b39015a2c5c31b83991dcd2ce659b8637065e2b943e488dd121646643188b2f1fd62cc459e8e788e1302b458b8b31167a0cbc3988ae5191630344998b3716722bfc384904f16691c266458c0d12661c22606cae5065e1f248408c0d1665322e5a180ad162e0cbc39887c918f22cc46458b37193218c4a864c998f92237474b8e6e99172d0c0568b17065e1f2459e8633255e45e4adb4c0d815a2c5c5988b3d065e5c8c00e8aff1b662cda59cc7bd25e529d649986aa815b0cbc3e4832f11ba02b453a8b39196529d65988ae514ea2ccc59e8e5515fd2ce653a9501166602b4598894121522cda53ac0ad065e28c6318891d874e3b6a079c80b1f2902b659e832f11ba2cbc0568b4301e6247439884e921de035c3d285d3122a202c3ca491d98f22cf48ce891d25ee2bfa079cb3115ca2ccc30e9501069e51b463c80ad16862cbc59f8b3d065e28c45588a751eea303459c87311ab102b65978ae5065e23740568b3314ca23d459b40ad99162b945978385069e31e419788dd11f218c4274898d074a08dc7848c650e7202b40794c8b869e0cbc46e890b120e24cc318974a98f3322c63c8b2e991749fc318946d167a2b943198b3716620cbc3e188dd18f22cbc634979898f304ec5a18b3d065e117c32295b681fb064407e4b3d9662198c59e86d90cca569c0c48b3498af1acc8574189865e02d439c8c4316661ab436c8ff50f922374ba581890efa3894269912483131ce40c484e3179e150c79d90fd2a35310e3e485cf01ad30c6099937e8e130cbc05a87091e125d2c06c937e967b0cbc59b80f5065e1f2459b832f167a11dc5974b3d865e237431986f5168631e457f927b1ba10cbe59d832f166202dc59a87d5186219b43328b43166e24cc6358633167a241439288e111be548c93d901d166530c605b8b3516622b946188b2f1886485459b4c43865e1f543198c431f5a3212621cc31165e0cbc3ea8ae516622bfc72a8b3311be23e46d38b4298634adc05b8b3718620e8c7734c3196622b9459b8627065e02dc7398b331fd643523e7c7cf18ad286e2ff8a1b19e113f61cf8c6088c724cc68183a327310cbe59880b7166a2b9423184fd166e19943538c43016e2cd427e8b3716620cbc2318b1711c22cec1ce8b390d3232f459f46998d4e19942df87ad1b4217b227ec32f1f262c5a231c61718620cbe57280b716622cd459c834f19160cbc30b861d1666237c2318699256e1f84ac086f516850cbe59d80b7166a2ce45988ae5191616fc38e8a31156229d427e832f027600345a18b2f0cda24547838ccf105223ec4b6432f95ca2cc42df8b390e3a28c45588a75167e57243d68865168624cc1978b2f119a28846888f8113de17bc2f680cb051e479a27ec34f167616fc27e432f882e0e8c9cc8633065d00361d1800c99172cdc59d871d146229d431386a70cca16fc47d8a21132a462c4bf8bf50251)) (q (ReplayFast.packedGroup 6 0x2d144888919256e4f620b8c3e51222314c5268b6115222dfc0b88d4b12362054414882b18e60f9417d900f234e1c843a690192b0a430c98b4c5393f20bec8d1871d119a3d4c22a8c5327422e0a629c5bf16ca4e847a949f985f62f942188da710165824a4282551e3627e43a2800d18a631c45b080b70e3a3dfc5ad4c5387ca0bec8ba8c53016e31c639c8d0298a70f9448887fe93f32f9417d843121c6369c2af8c73290a053c4fc8c7112e2314cb0489a91f0927e678d89f907162ba24fcc38b06fe117c1f282fb217a2b8c4fc8aef127a33b278dcda7086252140a78be50abe582417d90e318e60f9478d8021013e25c44b68dbf135226f44c189911f062f9c7c28e410716034c4fa85e1025601b455388cc9f0b070c0f74f8396ca45d457b4f1b86660cdc1c5802303862bdc4b88be71e3531ce6398ab89eff18e44664f6d8f8e4af27a7c38f154931ce74d86770cda2b145608f4f18e62b627b4c0cd154931ce55280b711ba0f9417d8d2b22ea2ab455a8c731eb730c403f4f4fa3022a92679c74d22fd153e24f863d224a153c679857f098e40d426e4f4d9a8a00da7a5c31d07a538168d78e0506891aa63dd80528d4b167c35286e488271aa420945818afe160431e4f1b935207ba784c21d0495140e28189269e0314ec41f868f285d355e00c87411aad3bc6154816d00c933d65a38cf5068111fe23f8af1164647d45b74ee796d22d5c57d8b2d16f2039c30e8a3b170e38046634251a346207c1284ee58e3a3722768cda122ad33863198ce09d6b2d947578b629d5b2e0c3538b8e9d5332645c74e9796362b8c58f86ff16393a2e5b88c6316e53a0e57b8b6517061bfc5ba4e6f81ae13a471285d2820f0d6c08385f29c771ccc0089245186d38ae7938619097e1b9494691249c173c9c30c8cd124de382a6e8c733190e20e467287711a92133c26580850a32355a61bc0b70efa30da6e0c31d11b5324e39c952c933f030464941ab933e06aa6bfc1b322b5355e40188070b26151267ac6b7169131be7d7888c92170f342298451006d23e66f180ac8deb19b4757447b874a30e2133c8df11f108ee39891bc805b08ec57b802d175e02d46e8826716521bd423d8ea916e911ee37a823b005a2ebc05a8dd115ee50cc46e8d5711f242943538dc10cca11ec85b92872a551bd611d802d175e2bdca1988dd1aae185c37a90a50c4e3702133cd572866237411d802d175e31d405a8dd115ee37041339723255e24cc30b90a50cca1a9ca954267a16e08ec0168baf016a37446e085bf15ee50cc45c91d3214900b66e0823b15ee00b485b943304ce242c5948c6f00ee37443368e5514622dd2637caf707020be406694369217370411d8af7005a42dc06689112866237442e868722e6185c03f8f8484cf370411d8af7005a42dc83c978107de2cfc03b92591ba100b611d943311ba21746378cf50e623b44102890b20f2099c03b90ef0059099e57b8b29070a4d8c133490ba866355c67a87310746242ca9392a699eb08ec57b8c6f16524bdc5ba80e71b82187483e8cf500ee28ec6e84cf5974e1c7c7fe4c6f9aae4abc3188d5728662174841823b16ea355c9578dc109a64b143198b8e921750cc42e84e3204508ee430943312162e3407a8dc110c2242c5c692e704762eaca1988dd216e31bc3368b8100ee02b4b39971720f201fc639c941197131be430823b175653a4430890b171a08ec5d59433128231cc637890c98e7218448586331719242e430823b1756242c85b92e70db221a44358dc119ea189c066966717ea2dcc7468b270702246463983f707ea20945284c739b5246846638b8092174b9c6ab943311ba31cc83c83a31216185c36c8861047618c45b98dc119ea599a639c6d910c208eca198d5708be252c63990b72e462c9c532908116e531ce430823b1756493c6e0423b816a37446e0823b20f221849738c7312664294b7d92dc98e74b9c05a8dd11b822184a1988dd1aae241c6398d7f11722e326bfcb730cca35fc6d98399216d31ce8409432847702d46e88861286623746ab893518e6241430b8dc1047628c45b9423b8b7e1adc11d4dd1970621845c04d61a6f21d726abc7c928652ede5db88ee9a9f24cc0094d2b87ca44ea694c7cb0b9e237c39c906d10f225a46b88d2b006d340e43c880299df021410993fe8283034c000814099270c346494cd38e7a236a663c077015932665c18af720a22c42645c2d32a41302e0d9803693eb19b466149d795da03345ad42458e7603da0a9c9d7156500366458cc7122200344fa8a191e02189c30e8cef26ba334a006ccc71e0224444fa8a190fb600344058c0b0c62054c49e85b71ac2243c46288bb048a457c4474153922227d450c81532bb2003405b945b0cda50d46774c0b82a6576448889f51432003405b945b0cda3c0466986b7181624f473b8cee9817334c0a995d9122227d450c800d016e3c043ed880b17ae33bc6e6924b19325c8c7d94bd78fb616dc31988c5121e09149664b978cda2f5a4fac1531c75187e47386cb1d69068e49e92b882a73a0c48881531432068c1d18cc7001a02dca2d85bf0cda3c0449f8e65210a37220d1cc991222054c50c8f011d0633bc3ed891102a6286400680b728b6331c780893f1cca16fc3368919119a414417c832920ea495c30b890e82a734a430f87af1d06) (q (ReplayFast.packedGroup 6 0x121e18692c0876f1ce485843378afa1b9a15dc3a11a650a5e14b86730ce225c214bc919122a0fcc4148970840f0bb403241d79266241a0bfc8dd0c8a053e4a5921c8147053c1f280531232028c7e680ab871e0e3457340a380a63a7c1f289190abe028c14b802318e60bec4ae8483132e23340bf8441086229e40eb80ab000247820bfc3e51232028cb0494850386081a0a7c17100a63a7c1f289190abe028c14b8023057631cc17d8b5508625824a4281c3029e25c4506817f119a081e31c80aa82ff0a5c3a687e7105902ae0518e9f052e0f9448c855f18e6008c4b889bd12da269c4ae899705f607bc6f59585015604ac036817f18a5014e15d817100a62eb454c8af703ae460419b405387ca014c10383b7090e31ec54481d6890f2bb47fb8b7a876f18dc10383e500a624641db867723022bba1dbcae9066f3a7c1f289190abe028c14b802318e60bec1c78fcf1fee1a0a103c17100a62e4485e8b6681870e6c784405382e2081c57c805312220c841d480c316560e0419b40c392860e6c061433787ca0bec0b8820715f20ccc0668b668473202c73e420780a60f9448883a9123208e47e682068473250c190837d018655e2103c2fb18e6028c01183e512323a7c2af8483119a0a5c36c83330bc21a0c53e81d781463a7c14b83e51232157c0118c730471014e4a185af03ae081c0b88a9d0aee020c051802318e60f9474f89191016157c14b8053170a19cc81086051752537417988c0840f028c011817118e60f9474f89190abe0a5c029820714d22bb411cc6730cf625b2103c7ab18b5014e40586a900a633ec00641d78b5e250c05181e707ca3a7c48c880b0cc63b3c45d82f110f616640068acf0283537c3bc40c385e632f44fc8e7c817f16bc76788c31dda425c45440a385f60f9419b80211c820aec6398e9f1232157c0ac80c30e8a028c05f895d24f2265c4c28141071e23343f383b1076e05fc04f82070255050663982bb07ca246474f855f05f60cdc01080c30e8a056405f9279014605c40eb8b2b119a10f40a041d782e231cc15d83e512323a7c2af82fb066e0084061874502b202fc93c80a310162f74720837d18c60a545d141418fce582205fc2fb07ca0cdc48c81591d3e390414690e3076e05fc04f81410cda40cc0958995136e02fc21e8431072502fe17d83e512323a7c0a090330cee207414280c317ba39041be89111b8a1f4cabc8aef15ea1ffc57381d70472121c05f803682830f947208141071e2ba20a0c17116cd034e01c803681470bec1f283371232056474f8e4102e231cc2f080a302820a3487183b702fe18e409589951306034a0a0c0a30bc205642af802112ba261406940c385f60f9419b891902b20084720817101861784051814101a7034c1c78b6682830f9448c8e9f0abe31cc17d8981130a26444ae828d21c60edc22086390255030e17d83e5066e24640ac8e9f0abe0084720817118e623340a0838f01862a745cd920d2cdd050617d88cd1d3e00343f183e5066e24640ac855f17ba008472082bb02e231cc190814117362a3493c9537051a438c52783b7172a027c394872712b2256c4cb8985137a2a9c103d25901a505061f2891902b23a7c2af802118e60bec8d591a712ba25c44cb8985137a0504ac2866d040d2f7615d83e51c8205c45d689a9871e2bda15dcc7302e20aec52c8b6723b226244c88e8117ba0f9448c8e9f05f626a4679833685772f7474f881f228e0f947c889191ce226a40a793510576070c8b689b89353008c74f881f07ca24642af91471f2231cc17d895d12e2120c4cb89a9137a23340f782bb0156070cac742079d020f9448c8e9f05f6178406388cd025605fc1034e7187ca246474f855f228e3e4463982fb1c820cdc1c7802102b225744b88997130a26f40a08cf38bc2031c4668207154f10fc2208aa7236d081eb049485040e2a9a5eec3e502e2246474f855f228e3e4463982fb0c6e49643399107147229f44ae897112da26144de867b1c820cdc1c781408cf70f9448c86731d3e157c63982fb0cf62f72629d1872c110aee1f282fb07664d4415d918697bb120c46649f9891e5054213481596be19b45be47c38e3a2dba3b6ca9d14b22f72302c17114b22a746399609290a097c09186048cf718e482181c326a1120e14b93d319e5077e0ef848286db0e9c61c431987023aca103c06d025505c61f282fb064205c405b89f906da0c6485e8b890e623a7c405820703ce305c19b431993f22054a1f867b127e27e4a1f867b0e8a05c405b83e512220c6439c90068cf72444a168e9a863305c405b87cb0e8a27e446e83e512220ea474f9007101621e418c436d93f220540b880b711ba0f9448883a916ba3a7c405836d0e8a50fc8038b650e7221e449f87c306330c64401436d87ca24643318e9f10163f5433d8a39016e31cc17d8b5f0f7a1cc43b981e71c820cdc1be836d127e2d94a6a91470eda25740fa89851862026c0698381163527e640a817108ee02da40ac171016e27e41f2891105f60c841d48e71168a2054a1f8b530f8624f4319890f06fa0ccc0668ae6902b02dc46e877b07ca2d3482287311d3e202c3b981e71c820df46ea417193f224440b887971d3505c6629847713f205c440a8b5b16fa2d24629894115da34ac681cced163d314e48893d91d3520564fc83e521a6) (ReplayFast.packedGroup 6 0x29c4739837d130a39cc1d18a7906fa00cc0188aa8839f0f2c0e7860119622a021e5c3cb1539126e39b8ed8879729a424d8a6d0796320224dc3cb178a38244788a99151a0e444fc8a78879718a453e41cf936e2a741e58a95006600d44c1849b1532073c4fc8a6c954b1dd43bc88d70e6e1cd4429951f069527e61d08d650fa607fc4fc4a958936073c53689b7153a1eac3d887af15322a340ff83a11aca27e69d4878f908a3f9224dc1cf14da26dc54e8a790f1e2a844fc8a71070e3c945468a950f561ec454c849b108624dc0ff88d70ef22a2453e84cf0c4a381254aca79136e2a744fc8a71070e2ac24fcc78f154226dc54e89f9151224dc1e58a9893f3073c53689f9151a29a4b7c80c1136e2a5454e802f006218ac08b49f9936e2a74019803513f11e3e4db8a9d006600d44fc8a79136e2a743c78a8d154a29c44db8a9d1222252447781cf14da0c343008a8111ce1eac31681ff072e4aa4a6291d51d1208648b4860e954b26dc54e8a79006600c45524ab1936e23bc54e4aa5886e38c254aca79153a1e3e1c88a68839f26dc54e81cf071e29a21e5c033006a1ec43c741cf839e29e45588a9912862a244db8a9d1fee29a20e7c9b7153a00cc01a838d07962a245528ab1153224dc0e78cf115292ac64db8bd31539073e4db8a9d071a117c4a389b7153a3c9454688310e66180454088f111de185c3d581cf0ee607d42db84cb0ba64ed407b861f10b600da552c9b7153a0e345fd43cb94fa26dc1e58a9c936f00cc4db8a8d154a344454c4aa5954a26dc546893f14f200cc01a8d150c022a0401887ab19120e7ca018a70954b18045528a80955b18c46524aa9886e0d6a4dbc601150226dc552d2f714d926de3008a8103ba2a843bd8a7d016e2a1433689b720fe29e24dbc1dd1b4e2a82004c1ff00121de2300c9b7150a171401880350d6e1802528c4bf039d26de4db8a9d0bee29f430d916293f31ebc68a49b78ef602da4c2cbfb14d9260e68a8a8c8b1b1efc39888e309d2342c3d285171af6074c2c685d323d916a618185a893032c6c30d8b1c923b2d643328b6c914b0c3410e93cf072e4f1c7648a9f068d21b64368c8309421fa2416d5411611205613c8271027204bc29c80648d470204041890b08b5075e41989391252310441985b30fbe4a0a048c4151251023e3ef92bc811b2e0c09d8b8481174f64a1d8feb224a5152034d3d91ea650ec03496e528fe02f417c921708fd01ae9b2847e80d302b40b893f880cf27c42974047940a1e5c5f38814808b19fc7f8401f8086007c89c80408087260c56c808f008602dc560404381162b740eb8abd011a024402186a31589010e4c18ad90c6601140218ab8808b260c56c87ab0fba2292021c98315b2022c56e806700d201140358043008e023c6c4891d155a0e7c849890f1ec624f4416491d954a075ca218abc914b2b540338069008a01ac0218047011e45f46c4408b954a022c55a81d7157a023404888a5136e2b12452c983256e2b62045c98315b2023c05b81d71ea6019c034804500d6010c0238d8901162aa41508ab1114a2b144998ded14a21c946f395831559229655c81d7157a2a9430e898315b2023c05b8ac1011a354a045cab91ed22a9455c81d7157a022c046861d0716046a0ebc08f13062b6445283a515522a940eb8add016e2b044fc8cf71589075e4c18ad9114a0e94554837d03ae2612416d1a315a9075e4c18ca915b1023e4c18ad90f9623740478aa9190a20b44c18ad9011e03d4554408f811e2b744c18ad91572075c560807702e22ac20ebc1d7157a023c56e866d1caa2a920ebcab913062b640eb8ac50c5e1a1c55688dd0f963214554808f15ba24743368ac1199201dc06e8cb51eea323c55a491d93062b6446e87cb03ae2b143178c851552023c56e8cb51b4e2ad20ebc98315b218c44c18ad903ae247455a41d7811e117c36c8add13062b6455c817f249e2aa2047c98315b2023c76d86170f9623740eb8ac5011a02444c088a59306329c56c408f93062b64047808d06fa0e9c1cf8ab5114a2ab26f5c8d50ba6074c3b94dc58b5e3bb43874d658fb207fc1a288d717bb3594a93401b9cfa006c4248c40930b261455a4ad180f60192553c8431cf9260e4c18aa711e12b360f6875c95931394744860b03e6174a553caa717b926064c08abc954f2b3456a8ac915a22a9a67dc1ff14192b26564964315892b365668f4f155131ce10e937300f92b361be8ac9154a0e245568acd15ba2b14b218c730cee2ae2639cac921ce2b12566c2f3248e105449c8d67092e113c9f04ac9954e260c0478091154a0e3c1c88aa9156a2b345648ad518e62282564c06b00d2019c0238043008a0bcc4a1803d11da1eac6798d890f5e2b240ff8d1d28e133ce43f807c99671f4c68e4acd90ba2b3401e8ad498f73c8c0da8d1b2ab52b4663988ec959b2174430886515a22b3439c922498e71ecc3d88ac9159a316e0998bf298a71f649754bdd956a0e445524aa7955a0e24552498393062a9252bc31524a12836186841528dd27e68288ab88d47199c35186e8936f1ab452b498587de3cda4c1c6291571260635686ea915343cc877482d8c2e2b14a7c86ad0c622af23ffc8dd19651d367f3818a8d5320c463843bf990e37441df961c853f0a7c791467b92661fea302c0f927ad15f65c38fc716f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c773803b234611fa124c01300ba118c46f88dd049226642d48b789333092400988df11ba19b448a891910160fbc765893d17ad09260098d9f11be238446e8249127a2f5c79994b88493118c46f824905f22c1435b92e2849323842eb87d511be01747a988dd119e2334631903d0e5209240f287710ee6133c26581fd03ea026c0328147040652e498c957b247619ee4a88a8684932eac8758b0e8027367c46f805d1ea6118c470813b126636ac12480130faa3eec4cc8c6b24f60df463196fc84932dd48f98af6802736ac499813b1b3e237c02e8f5308c6238446e8a29002619ec93d83d7119a1c741244a2990ca3d4c73288cd14420be48138b051452344c68887ad17ee1adc4f78da09b5724cc46f805d0e333d4c23188dd2a460a846f687190159367e46e8b6115e6237c02e88dd16fe2dc4a2184629b132e6409d8b9c9ac7039c7758a3b160d34de5748eeb160516a65d28b9d170e3b8c58a4297a71a123a017c02f0b51010e02182968edb010c3b644838086120a694c02f1c152e5e0178043172d1d3e021874e883f00bc021841e9a2b010c0178d6282af010c0ab4515805e010c28a428f80860a3a1e0c02f0781162e021858a93df00bc02189ee9043010c410419d805e067267bc043005e53623a5c043005e1d2a670c02f0086479a039c02f008601ca664c02f212932d60219266996300bc7014ca98086367a640c02f00865622529c04314a51e36021878c983300bc80949558086255260ac043203511be017846e91f700bc47d4589808616225fdc02f008636aa289c043005e144a1fcc04307f12f6e01780431d452f2e017921095bf00bc021920295bb010c017963695b3010c017967695ab00bc0219018958b00bc9064871805e010c4384ac1808600bc9b54abd808634da55cc04326e90ff602183fc956b00bc8214a33805e010c5194ab1805e010c73f4aa980863832550c02f213d2a7601790469533010c8264a95805e42aa548c02f0086436a341c0430d052a360178fbe92b700bc4ad4007805e001a4acc02f12b1254e017895292af00bc4ab4951805e2542544c02f00862f6a4bcc02f008625e24bac043005e25d24afc02f0086257a4b7c02f008625ba4aec04312b925c6021897080a3010c028496d808625b24b5c04312d52a1e0218dbe929f00bc4a74a818086306253ac0431829017646f88dd00b924065328ae090cf584c5a5485587464922231c8df11ba017447088671642237c543885515022cb4894863308c6548c3ea927b1ba2318c593446391c2237c42a80ad150e44a4591871d1c3e010c01788e115022cb409d8b292252237c58e8b1f1646344446e890110ce2c8435b8855015a2a1c4328a2d14ea118c5938b1b1632318c8ab8da1061227ba433c8e115022cb409d88df163a2c7c594912910ce2c8c58d8a858c321a62433c8e111be1b6454388d3119e2c6c36d8a8490ab238446f8a81165a219c03b82a100c2017c42a8a8716362a162dc96e490ab04ec9e08d4f1f762152433c8e115022cb446888cf10ce198c5428d4f0f4e4e1c78085b916352a1601788e115022cb4433866305422bf4894813b1652219446f8b1d145a237405a8b27150e1c9446682ff05fa2a144808a8d13f63762542c8cf22861f540318bde90cf00bc4708a81165a0a8457e83a902762ca446f8b1d145a44a446e8077163e2a1c54286b710ce2c9c631852b05fe0bf44ab8953137226bc54493c116422a343a28e0b16352a365948b23184e3444121820e95132ca4432880b197e0d844808c472871219e47088df15022cb403b8a87163a2c7c35b813b16520a8457e83a90fc6353c5318b211c7a2c644338b1a950b2c7458f8a870d6e18f2540c8e111be23745408afd016e3a5a540c8e111be2c7458d88d3119e2a1454086db16452a1630e8ae2950344a438e88e111be237405b8b1b163e19b47a983a51b9127f649f87db19c242144fe430b805e0c2a53ec00d122903f61bb80fd06e529e620591c9269529c656f8b408a2f1f7c28b4a6d96822e8c5cd9737165529a659992131661284e9af949e8caf1f3439c8656936f1cec39e9312930b4ac4aa14983874235920c5c18b0c210f2e4758bca839f0ec41dc814d219d00d67528b22805f00bc54e8a7d14d218a401a8e1d14f100d60e78a9107962a343e0803487970f2c54c8a7d005e2a7453486291d1d180627487cd07364fbc5f48e2504890f2e53e802f153a29a431481cf152246044788a6d071231cc53841198736284a01ac1cf15221cc453e802f153a29a4314918111e229b41be83890069045636590f2806b4bac5384033a1e64eea018c4e90f9a2f545f1402f805e29e495b83cb15022a243568035224e29f2017c3cb150204545388033151229a40178031034e0e1431081188067045453881cf152223743198033194a29b2019c0331ca504560e78a91022a16463198686822b117c0e78a9115120454536839902fe0a8404c411594fa00c408a8a688797073c5489081079624d453c81cf152200c431892f714da500c3438a7087970f2c55081cf1522260c54c893f0c8a29e45368591150a01fc9268d288b2318042c88a889307073c5488983146229e24c1c8910c02117c4a5460187962a3449e8933128218bc54c8aa114f2207c0e78a9105ea2f9453643cb839e2a4439887bd1cde) (ReplayFast.packedGroup 6 0x2e1c15083a501963b6c9448b490c6202645b58a65163d032e1338b07074a160c06586d90bee3faa065cb7f11d6340c5c3808d13ae2df41338b071b560e940658583994e2daa065c7ad0e3a29042de8f271c5247d47248ff30b06130406080c501962c7c07294bd0f1a079c6da4d0384ce2c1c4eb8b7d1bb22dfc3228d029bb3099c5838013194a18c47a98dab074a275c7728b7c9b57004c64f426780261f846d58b8704ce0e9c8cc4267969236ac5c387e113ae2df45208e5516d6099c5ed8b7a9b5739545b58ca7074e24641f78b489a073a945c149d79a06046c5a4893512822d6c9ec89d7074e360c5838ca715da39545b549d793ae340c08d8b49126a25049ec8b871cae260a4ebc0ad1a06046c5a4893512824f645c38e9b160d11ee9038b6a8237046c5c3847b160e275c6df8b1e93af11ec583801302362e1c1cf8dd516b6493c5bd447b80262bb43eb811b074a11ec6ea8c890c2e2dec9ec8feb1ced046e681811b0fae0e944b3c1ff29de359208dc1dd160e2dac68189331fd62dec3a28dab163e424c576838b034e185c5ad89d71b66454c08d8675189e259a6d5cd0312662dac5bd8a6515d9340e0098cb91692340c1a784371b560774a978e59191e2c1a6dfc9d7121136ae65c8b49170e340c5768437002654bc7c48b069973004c65c4d9f861e48aa0b7c16f083a0d1a15fc1c9039a0afa4d8c9791362083a6c4cc412ab134d66209446862f212449740fd862e03f267ac9e7150d334eab5845898cf20345a64bed9c961b525ecc31119a529860f99502920324045804a51882a487a526cbd92d2d240657e8901160927f65778b6d1642039ca0646e397f61b8a470c58b1511237e0098905127a5262151c05f108e0a8c5f6478791ca1e8236fc193197511860cf8bfa856b1c9443287870afe3dca145c7b1056a1c94432891519062f4c3f485510afe23b448b8361113a226c36f828b08c2271a15ac865113a0ad46e5435f805a0d7a46ec62915e9215647291728f2f02141cd8cbd1a69118e18a8463006d1e3e0ff83970f1e4ab23a5caf10c462dba2e2d2ab007d12d670484b488c7114c4b9435fa4ea2ea2173c2792d4d0b2e40e881b150d022e01b807505960b9a033c1a5033e01766ff8a8680271714009879706be017446f8feb08c62384a678f5327b250ec7218aed15d22bbc5128e150116019c3a545c580261e5c1af805d11be3faca45943b28a90d7e46f835f0b8a2c1442a88df0f2e237446988cf0db61e1242ac8df06be171458283a30f2e2de4009805d2916237442a86171ea62d644fe87191b91215646f835f0b8a215458245c586be237c575801316da01745b5905116b10d7e3cb8d8906be2bec009879717264584231435f802601743cb93d919ea36242e2846305f20c8446f8feb11ba29343ed975921a202b41af8c63203a1c7452891e30179294600988df287601743cb93d915d22bd45788a511c6d2936009805d0f2e4f6467a88df1d063a94009879700ba4f6467a846305f2237c7f588dd14c229345c5907b16c1298667a805d11be3a0c009879727b236242e2846305f23fac46988cf18c6245448c880b104e20941eb83e507ee233481e80ad0e5218fc31e8c67023a1f543b883cf07a600fc05e87730996112c0ea8d29013600dc522857714c13626231805d11be004c7f58b7b27922d6a67ac01300ba33d45ad88df1fd6118c8fa8aec99eb33d4009879708c6362400988df2876367c2e28daa80cf4f647578915123218fc31e8827104a0534250857f00a2019a6d5c46311be01740098feb1c86237446988cf0db644526cfc3a311be118c44892490c2e367c51d8cd501ce2e5c4814d9f80261e5c2318d899726458457d4cf58026118c67a8b088f2f237c02e801308c61e5c17c8301015a349e1508b0516122c1c67ad16115c1276e3328e2a8f2f237c02e80131fd6118c47088dd0f2e3d4c46689db19fe344c66a80e7287633d43858ae1086e1ca46544a7394e641ea689c5fb281a18645a284371df533fe5b68b6b16b22c148288aea93b70a844ed4c6797124f745af8a490c3242a49378e3701d230624edc0ad11be017447088dd11a6233c4ed97bb0e3a1b6c23f49dba1122dc24ccc3ed13b51e5e46f805d1ea61e5a0a9c95102a51f0e09d891117421c746c4479791be01740098feb08c6237446689990f2e47d45b68b6b0e3241443e18b04933323744cc8a299efa2d824ccc93500ba004c46e94770faa40b23cbc13b15ee1e5c49a805d0026233c4cc902b00c2018c8a1499991ba0794bdf47c3926a0e8c0488d272e9e32fa3cbc93511be01740098feb11ba39947e586630e321e5c1d180912e9e298a3cbd6e30e161c746948b888e331f0c5b845a9919e15bc67f424982e202b2009d2b711be01747a9846311a6233c6cf801314722d141248b690b122c0c24586db18cd09260098463168a237c6d5803b9606240ca01401380ba118c46f801316922dac01d8b0705f23674576403b80ba00ec49988df0e3100ee02e8b491482367c46f8f5308c6234c4678b870b122c1c2458b8323461b6c5be40139b3e017423188df11c2004c21b8f75168e00ec21b8f530542353c6f0401391be23840098b470d6e0d0201dc79700762c0472a8ae68077237446988cf09161b6c6dd40139b3e017446f88e111a6233c00982490916)) (q (ReplayFast.packedGroup 6 0xf0404683bd171e37bc5c443c1877a244415f8b6d00221b6c50843bd8fb60ef4644839f0fb60ef464483c1074a2c221e0c3bd27422d2c5908321182e24221dec3bd016e3f0c3ed801315de50ec1e08c692eb10f067e1808d16da2d2c6e6891914762c241eb80e71642267c7d843bd96da50f41e08b4b077a19146e68b0887830ef404687db002631a460b9256877b01dc32280ad02e22c221ddcaef016e023433683111b0a395448c8b0907ae260a0dec16703790c4e5fd8466846f0bec13f88cd0b7e18ec2408b62845301dc2028236838b14ac292825b0cf5046e06a800281af255c4dc40d5802618cc5214003800603541de8afb01ae2e4c00180d50c8a2c545b481c5011a4f6482740d7800603543ed8b69127e2bec8408b79077a51848fa83bb16590356001801323f22da406a8ca116f202dc5c98e4f27b208a206ac0d5016e4f645b4808d0b7e308a06ac63100061f6c0098b151e3e046a001c00301aa035c15fca3129a5035e00186310026329458a82bf165a0be45b480d7173a2e9405b871d1896023215fce8d0005035600186312536000c3188013194a2c5495b8b5716d20cf404685bf01ae2e7459684f905f20dfc7708ba52efa13b2001c0d500062de406b86db00ee55145968633002632948f440d5800654445b480d71942518436d80d484532da43738da515f5000e5bc8baf16d2035c5ce808d0452000c95b83a71726328434c8ba511fa2da40999207275d000e5bc8b690006187457d413982720f3a001cb79175e035c2be800310d213642bf8ba514b630c4773400381ae2e745b48b79011a237ca88822910ce15f42698b57175e297415f896b10460b6c4828ba50f92000c26e89df13e60f0444f85a30db2199418986e68783004c42e8d470059000e2be8b792a222da406b8b9d14ba004c001800509821c8448383c0857f035c5ce8b6916f2023446f95110452219c2be8baf0026278415f8823120a137426087210be2241e71b8e5d27b237e458a4905975e2974b93828f1a21237e261866b1c6d219e33785ef029618fa15fcb79011a28ec5ab9511175e2da406b8b9d14ba2bec082ca87145e03845fd8a89158a21ac21c88cd057e33842f88105020611b2173c21505cd1d9e9588e188db73d6c05b469f8b4601444fb44ad86a643120e2c6db16ad046e0098c91016e4b6206bc4ad209218c4188869f12962d5c3ea8c8906fa1d1452e8b69073e0e9459684f9162a0be419e811b01ae16fc337866b24a639844b689a703de0714466433d867a02da06bc7d5095a32241cf8b2d074a2c5417c8b6915f60334318831116ae046c2df85f31cc212fc0f3977d0ee9009e3ea85cf004e1cc406b469f895a1f5434f839f19111a7e25687d50c620c4446f44ad802612b434f86330f9d1a7e2568767002634fca6744ad8ece2cb434f8b790faa2bec07384ad09f22414a5c4767873e1a7c62d8b5715f62de43ea8013120e37545b4894b1726512458a8db327b21b6e03b972101591a7e5bc87d515f61a7caca83111726518430b80b716d24f646d28d548d3f1a7c0098eb915f62de45c983130c4202dc6aa469f965a2de43ea8afb01ce3b9c256d5951e410c46009836c84771cd4256877080a70c443b3401192220044499890f1fd6014c416801300aa1ef45df873100ee08ec36d8ec7195a549c266869f1e15014e7f58077015a014c43349338022219c7f5807f127e32e2487c98d0023219c00880131a7d00464338feb00ee02b4008805310590046a2e86a11fd6244400895271c76451440f8f8d1265004602a873900ee243c64d8bcf00221ef48068770931b01fc7f5493390ce2444350807f00aa191403b83a30e72243ca93834503e630da487cee9179d219e4338fea920b07fc3e58013190a48242878d7a91eb031c067867a90cf219c488894b00ee02b405b864511e923e6999954290cf3fac663886700263c5c47ac171105922e64ad929690cf35f445c88f910cd22e645c8013101623d45c7880f103e2e345c48733120e24143b9877100263fac02a84f72a5123d643386ad1afa02b4a568cc2917335747f547dd89d63d523c6c415037224b23a6c39b026608749f246d5844e5b4443e88028b07139c2d6851e82a707a40a9441f90be3dcc1b0905d113a107c559447ba92216bc2da8d7f006d08de009839d19ae111c3a693e681eb21a454440cb8fb631a2046cb5b011a032c5bd80f5073e04cc653847b275d03d607a801315da032c5bd808d0f9604ec5ad8b1f24962dac3188ca709d234645ea898d2a76064c11b86d50b324ee2065c08d117203d2046c0f500261f8447a8b7f11d603d4046886516f62d6c57686270b062d24065867913ae2df43d6871d14822f6c58383a50542329c0568b6b1ea6344453288cd163e0c1c1848d61051e33822c1c0f504cf004c1d38c9681eb032c9ec826716fe11dc06593d904ce2dfc2c180f5160d160e5a485831706275c5be8be7170d160e06593d90c66099c5bf8645160e2e1c343927f163e36fc5a4426781964f645c38b5b13ae2df400991a317061f7449e8e2d15da2c1c066858316d618c493f890f16920e7c13345838026032c9ec8b8713ae2df48d18b83127a1f747168b070ef617dc95b8bd710165092133c909163d032e5ad8aed0026099c5838d03170e032c5bd89331929032e1338b071a06) (ReplayFast.packedGroup 6 0x3e7427485d30c290b3e1018273059e007478e820311e218ea3e7c01d000518ce39888e50266236a310c36f1d9116563df88e50e6213a42e980f901ee132c2ca84bc8b730e8431944bb900e200cab585931d7d0f6e43c88be8327064c8eb426785e6123c64e92bd030e43ca082c8fd0fb62c8457182670f9e2cb45e88b19034e237c58e86212b461f2c5168b1b227a241457e82a1162e3dd451790a91cf243ec9368f2f0b722fec05a846b09760f6c2c581051645241658d82670f9e2cb45e88b1911be2c743ed8b2115c636cc2dc8077268a2c5a47ecb2902761f3c59648df84ce2c6c00e8b2d11be2f4458c48df91be4bdc57e48df9636007459681dd16461f6c5908ae3145a2f6a3edc11b0f9f007458d4267963602dc58f801d023616e41338b19164248545714267963600741338b2c883f3dcc437852b083d1e165928bc5096a27e4594476b97624b845964763861a4b3a37bc739293d1b86205830f269629e4a82816503aa356a36dd16f16cd1a661be92eb273d1a1662e8ab48867083421983548cab18b447384e90f8a389447b85d301ee184231dcb2b15f22d045b38d2b162518ce0ff8bdd254d18761c3843711e21b84234461985f2466a2f5c4a515a5175e9c390ed1806321a2bec5250cd618f22b4c3950b6a16bc65e8c7889fb0c4448884dd07de007400984fd09f308c457444dd803a2d121ddc19b067b10ec2344311862200745a2801d067a3b7c58d433d803a0c84488865480771f5c190801d002624f43e792b9192200ec3424311803a2d141f789112ac22ba40d182319dae2c6a115c95713d505c616d8c2e813b02741ab4027806e1b240db401d804e18cc00e831125360ef4115808d00ee0cf4056817116022c145708e0115f908ae48880270c66007418880130f9e0ef494d85d70faa18dc3368231045656dc48a8eaf101653a41dd876a846318dc1188b01160a2b8457e861d1ac508c6118847fa1d62b9a118c66d21d639545a3401d804e004c8fc80270c660ef400e80ad046211fc5858b111eba2c0223fc01d049108c695b8026803b009c319891100ee08c426e83bd09f2250400e918308fd007600e8eca88ff02347418def08fd13e601384dd0c660ef403b808d0cda13e42f58b1089f319b450244dd802647e2118c02726ba2444013847500ee023433692b709ba1f8495b84750c66004c84084e91a3200c434388f717aa0cec37d86c90d960c7446d8457006e4b5c118803e89bb3b2c6d38dba88eb18cc1dec01319490eeea7285d286db50ec37294550b3a37948924251a5a217b20d8caf71cf22d4a034cad50615009e0d880272ea606c4448802712220eec0098251077a023423a839906da1a9c33b8cb700d111d61dd8251077a0234353867712320fbc4e543bd877619dc03b8cc3015909460138251011a02dc37b86da84a316fc12883a9004e0eec488867700262464adb83d7061a0ef2128c3bb0b7e009c4888677002602b418a891907ae094458083bd87320d1c06085ef06db185c6304251877619dc2df88928363009c1dd8677036200441de8475016e02347a984dd04a20db418a89190c7e0f5c08e83ce84a324447658785016e244433b8c9904a234a226ec1b108ea02dc1de80110776244433b8c9904a213747658d290f091376488802706da111c4a58cec86db06c423a80b71ea60ef41dd8677002656dca61836d0e661f5c30b8d5888eb0eec33b8027077a004c488839f043a3f244a584750266363a23aca27015a1f2c9b79568877b009c0098911077a48740bf93cf0f9611d445243bd836202dc7a9802707320c841dd83bd0fae424c975861709b90ef60d88011077619dc48887850c32435426441b19d1a009a0a5c09f029604a2035c0cd172d01a637381a7172d00d60068f94804f00d40d883bd036201ac03b80350642009c488806883630eec0358077011a16fc01a80270cee18c40d890511b4e445493f8b4f163249cc5a641b1806a0c8401383bb0026244415f83b71a7e15a2035c249006b009c1dd801300d602dc03b807f0e7202b46218011287600d469f8645120100d633b81b10b7a00d457190b915e106c65ba91b516dd00d633b91f5006a2ca2035c013004e1f841dd808d036234fc1d38c8900d65ec20d8c08d00261f841dd867712222754716894b0776023400980270fc2191464283a50c2e18c42df8677180e372438e847e804f0eec00981b11a7e13e42be80270c760232013c027016e5124480463b8cee1a9c92c8e7907ae2b841d28d648afb004c69f83bb15ce2c6458086270c8a02dc97b8f530022390c5a344f9877619dc1de8027011a16fc9278892877b0eec33b8011077906c60098911077619dc0d8894b209232540088901077b369c80241b18fc20eec33b8311074e185c3188011077a02dc7a981b11ab2137633b871b0e6624546e4932c836302dc3a286771d0606c43998915101e34a45b943bd8e620f043b181b107790f066b28ec7099e4ea21ded2ed160906c63a28677036234a458e41b18e8a19dc0d880cd1a522baa0d8c677036238a457541b18cee06c21ddc3c10faa13e45848aef182e0ef459082f9070224245a58311077641fc30b9469205d0ef61e083bd122233b426e894a89f30f0400987d5077a2444a9781ff074a35944a593a91f520eea26ecc5b07750f061de8911289e))) (q (q (ReplayFast.packedGroup 6 0x4f7c645888d0c62531a1accddd06b249ac5a3418b84e20f341e888d7063a54cc5fc84b3031512b67f58642883f448c256436d9f2a513a12bc7410fb508a666d945483c70c4458141e1a0a6219464c8b6483473aa45b2407b8e7e1fdc03d83d281cb0e7c65381a31222046c34b841f00ee0db4281929b11fe0c5400981e301ca328ca8e81e10e663dc405c40e58346078c06e89110236107c03b929b0c2e0394114813b00fa28ec5ba8b6d16f62dc20f1c1a30026244408d8697083e01dc7f5836d0a064a6c47f861700fa03942df8229054204ec0f1839f062a38cc1ba820508a6095c0dd870b0a0a14d45318a1f0b2217bc31f80c1023a05ca2c8c07d0cca4f746888b8e8a6b24b4206938718023c4c2d385350a1e35d2282c91103c21ccc309877081cb107c0d182a1160608a45a28077062a4a6c1cf8617194e244408d93db02762d945b0886500fa2d7451c839f00262d6435a8a3b15d2037407281a7071644ac1ba90fb0dce10ac371441f873e01dc03e83151d1a1a1c9d7861701ba28ec5b58b588347000c00e80bd083e068c5ae807727b22d141cf801327b63184237c61715b5107e20f8003003a11bc2c8956088df000c00e841f017a0e7c4a58fc92ac1107e001801d1dbe01dc9ed90930c2e000c00e80bd168a01dc9ec8c1e86db0c5403e8013122204ec150822902361a6c20f8745212607743eb86172a3a3fac3688f5315ae0db45a28b0314722d945b18b6116b228ec57480dd08de580c719436d8c2e004c0f1807d0cca18fc31e85ed0dca047429184bf0b3a118c1b685050b352b5e488811b16122e2c5c68b5d148a2db4631857d224a357c17e94f309ae306220fc13b122200b408d8229073e01f420f8b4b17122e2c5c68b5d279616fc09d891102362e3c3d68a451b96455c6318da11abe27ba20fc13b045201f45be8b5f168a28e45b28b6316c2093c3d68dcb2872455c12182db15ae107a5bec07d0276244408d822905422d2464c8b7b8cca1a9c1cf929b0fc2322430b86e728aa36945428af096d7007400183150542046c03e85bf1d1a50ec1cf93af01ba28ec8f58b6d160a24746d84b49961a007408d93bd171508a649a8228949329243d68c7c867b067c19e4b41815a2d0259ac52b0a4a19ea58fcf57100e200c22d859312152bb617782ae90c7218c8084a5ba0ba2a1a0acd0fb0dce2a1c0ac8a0587da0cca499c96b1b59194e3a08e2e811b239418a8ef5259e1cf439d865301ee418c1bd407d811a2e144998b7b00fa2d246868aec813b028404e499f8fa222fa49fc4e5006d243e06e8e0e920f08ac29647838e4e1e0c4a8889b120b168454348fd85fe255a370d3d91b4d05de4718739043a354465e8c110052036407c93d727d501f60468b8500fa05da120c1c103dd01f60468b8504822e1c03e88fc848309045c08b7d170624cc5bd890f011a2e143708739037249f449f46e1920a2daa120c99f120a28145c1808d170a24cc12087e3120e1b8459a8a5b163e2bb472c83891d65296e48284150f562292483c08d170a24cc1208bb5120d267e0468b8512665524120c241011a2e144998b7b121e267c47846e192721b8472f490596fe02344828b8484832dac0468b8504822dfc482c9050f622e0a120c241043a2c7a120cb1f061a239c52d8b6b163a4cc45c187ab197a24142788240920b02344828b8496d72dac5764b7d882a3d1252dcaed1122296c5b5c93316f6023477b8b84963b0e541868372960f174c13c93d0920f241c5c34afd91ce0c3439c86f70ba6088c13c8d5112152b4e1388f2295a3079c0fd8bf11e46202c71c48df91be057a53cc5b70c5a06da499c933011a2e145ad8a791691294e3908a529567102c4524a8f99b2058492e46fb917a1bec45f4a799cd22bb2532c3ef24e20be4a6b4a5b970602345c287b122e22dfc3988c64926702345c2893302ef05dc5834a479d3a39f2521c2f3196520562db940a8a7f09dc1388815006e14d429f8ad0840f24ec62090b5091e06d4103479188921e42482cb7f13f22412499c93300fa02345c288fd91e223f45ad4a4185e6490a516c07b079d2846414896a940b22440468b85131a45c24ebc16127cd06b60bc81ac931b0e841e04933931a2e1c4998a0d163e2a0c5be808d170a291c576498d970e36345c14933970e2a0c0f38b7d082e2e040468b851266489a4a0c93b082e024452882ab1aed24ce20a966b03f631ea483c07d11e1237e4ae89a080fb2d6c0468b8500fa267c58f407d926602345c2830d11be23f403e8b7d17e62dfc4fc8bc5170501f646f807d126602345c289071706250c179856912821eac3d788c319e62dfa483c08d1d1e2e1246fc08d170a237c5a4407d80fa275c58f407d926601f45be891127b207fc72b959680fb24cc1be8911011a2e143a2898d0f561ebc8b88b7f13ae2c7c1868907052a4f3c9e388e5043a476c0c8862126e62a7c03e8037068e44cc6e7842493af02345c2899f87122bb24c6c08d170a2dec7498b5a848f31fc1234941811a40c249fc89122e223b2499c08d170a2c1c1c78aec865b1d6c1968916921f02345c2862b15d905de5ad918115d905461ec82fb071a0ccc1d894c108d2494c2338151056605dc04f8a8e920f02345c287af149e2dfa482c7af16f923f60468b850c522bb246fc39115d91f6e18d96ae8c77) (ReplayFast.packedGroup 6 0xc00e803b1689003e01d800f16020a8426e8002801f003c01a80e5020a01dc05a8d2680ef003c03b8d9903fe01fa03dc1d5234901de001801d160500ee22f802d01ca00d4007810500ee000c08d80b505423fac7a98cff1a2600ec03d90bb120500ee03b80030542046c072810505f22c0c01d8b0880ef042c007801d01ca041401a802d00ee28e45b18b611ea616244078b0316ca01dc01a80e5091650ec99c410b803a0394082802d006a003c48a891702b60fc403b901716b628e45b18b5928ee1fa4338852b203a00bc4b6407f80fe01f40078003001a00b41b64035821600b400981a3017a00d408d862f06222444581942b2ac100d60d1810b16be00b45b0800f16c628e403b807d01ca04140098b5d006a2d9412787ad0c62329458182f91dc2172c2e68bf7189a054cb7940358216003c09d80350005068e03b807d001e16fc00e800302360a840d18b0f171a19946d88af48347007400182a100ee01f40168b4901ca041403b807d0b7e29dc00e800302361a5c28482a1161200ec580410b821602f40ee87ce821700b431881dd25ee000c00e84fd1605036e1f98b350c79011e05a82be805b00b400e800317a20a8408d807700fa16fc0238b01169604bc1b14047805a00740018bd101ca0414150811b086e00ec604940d040a037462a89fc807701dc00e800305420394082807d0b7e0ea433286a71cf202cc570402d80ee01f400780e5020a28e45b180bd168a00ec001811b02760a845ae802d16ca2c0c17c837f086e500c6ee92531332011c5af824f0e3e3ac461e8e750a4a071c342896c808f0774481403b817a2d140078b63008e2c0c61980db008e2c0c48880bd168a01dc5af803b0dc1036e0238b03017a2d140078b6326f62d92023c911017a01dc03e80e5020a0bd406d817e801f003c0858477001e011c08587330236007403b807d01ca04145a2843701b639341be83bd160634dc17c84ed16b1036e08d801d0c2e18bc06d410b808e0794399800f0236007405e88b503c5011e007811b003a353c00980bd008e5584188893d1e2e2c0a023c0e5020a003c08d801d017a2d1421b80771a9e004c3e5810b160649c41028ef3008e2d92085c00f02360074072810500ee01f400986f7074a0bd4301861701b733ac5ac400f801e000c00e80bd001e000c00e8b5d00ee01f4072810501b62d648b08ae881b7003c001801d00ee4f6403e8b4527b6369c5818b5d0026036c237942a81b7000c00e8b5d12962d949b2904916bd003e00781e10376042c0d1841f0ba6003c71e82a102760f5c207831300ee01f407280db023a462c58184f91689036e18e80e50ba601dc06d8d4d01ba503419e845511262c0219ec0e5020a10dca0188731df50c4e9c380130e7e14e475388da8377003c0dd81e18d2e24b20ddc0e5020a003c71e807700fa1a9c5a5843705422c241bf82f9148a1af435d813b1d5a4f6c1eb93870a9a3fec18941a3821617dc0078e3d054201dc03e80e5020a198c49683d7270e1534097843703462d745848a45281a44ec33782f906fe494c46f8468834710dc334866514722c0c77d82f906fe494c6248333067a25ac4c591308217003c71e82a100ee03946be810b13fa01f448e81051ea6344c3328902825f2d143328b4a821735f40078e3d054201dc7a9807d01ca04141d4810b01662c0c4ea8b0882172d148028b4a81670be41bf94031cea377466a81cb0c7e18f4052817d094e255c4ca814b140a04a203dc77b00f601f2007c00f0d2e140a03dd03d0215003e20f8a1f14c601ec0a3883910160a8409d807700fa03940828013126a06ec46c82f7063a003c05983590b4e13ac35e8445078e18c430880dd095a3bea007c1bb063a126417b88d900ee01f40728105126a298c0a38839143e202c150813b0fea165c5f6800f025e55ac0f085050d7a134c0d184ad22ca2d7a097c8d90df9003e0728077054224d40dd831d0932165c3fa82f7123e287c531810b110a003c097853507a1165e17b88d9010616642cb88830a0a042a0ddc935143e03940dd87f528c506ee20f8a1f14c601ec00988db0ba624d441c82a1027601dc07280b306a60d64516407b91ae01ea059c91f14c6051c41c8a1f1016107c00981bb04ee003c0ba812f0b4e0c746e083cf016617522d3c935054204ec03b80e500260d642e988db05ee078427783c683c301f40f086a727b642b45c585918b7e3b820f0c105034612b451c8b5d16062d145af8b6106fe10cc3d6897703c22a3444d44ad834601f42df88cd2dc61c2c03e872914921c745a68b8927ba10dca01837f1bba18fc92980a50efe1e0a1acc49900fa04141ac810b05f2409c5818b0516122c345428b1086b3138c1e3410b9fd63d4c082943b04061c2c0858cff06b217ec85f8a80878f004c96f41bb80ee01f4072891f126a298c50f82a1002643145f688090a4612e425988db03760f4408e94971ea612b20ddc3c7037614d60c38534837706ec29ac01702e5141665d95cc883f01dc07280190e8209e42828a1f14c63c347d08165025e142420f450580ee004c6f485d904f21d0418d82a1027601f407281051aae2aec32993d11c7a35242b085050d4e2c245a582f9086e0dfc31884ed18de3cc4653450580ee01f413c8abb0a46004c6f493d10ca617642dd87410276190c08e9195292a)) (q (ReplayFast.packedGroup 6 0x4b149788e230dca15ec49940d58c7a19040c09306816f2c543338b08816b23c4704838d161502b60d286e6813b000c78e407f81da135c4ac898e80ef000c9cf8b2b19c62d52039c0031fad01be00188ef269101a618e813880ab1df40ca81910cc2596c6a640478efa35c46608f670e7e04fa01ac0a90a561494034401d880e09a49f840138b66426a008c21d11ca04cc3988708801f119449740038022011c082800f015a00d43ea959500260e9ca8a8c391ce6000c30b801d16b22ba44818a3b063201f458183c100a9011e01a87d52b2a003c0568013073a316c8658c75016e4f64001801d1d6a1ccc975807e80230044037803500261f8469f8c75008d01be01a80130f9201bc18687ff114a0874796406f806a0e749cb8003003a003c03f80ac802301bc01a810500e601dc001801d16be4adc00e8a3916b2003c056843d060200d40088b5d014645348718e35160625b454383a309aa2764a1d8ae912062d942ff8e43261a207c25188c7196213140e0875e80ef2f4401a4073820a01bc01a80b700fa01dc023893501aa01cc04e87190f863994a858fcb2dc6198cbab8e5515e22a14579409d816e3d4c0854073816e3d4c0078073015901de03780b71ea6003c056813b00060074039ca291bcd01be01a863124fe00d45188631021a011e001801d2ac100ee037812a806b00d40238b4715ce02d408280e700ee2c040078319015900d605a8077001e00ec0238035126100ee05a8105007602741bf800f015a0f64216804700ee49ec01a86ad1d6633546ee83b1038e0dfc1ec82bd1d6603a4075842d029e50ec2de80728197079c720409d816a01dc0238901007501ce6548072808f02d40078f75006a01dc02380cb059e0774b9d4047816a01dc04e8035001e041410187e11eea18c493d84ed09d21c6c39c8d19119a0374023845528060c7a065c00f006a01dc05a80ad1eea49ec05b807d14fe1644b0d40b59d1a00d4a1d800f015a02d405b807d1ea6040c17d803b1fd6053c06586650452233466a871d20f6515205ac1030076003c056811b00fa053c00e8003186202d208dc00f015a040c01d803502361994a3a812e8237040c01d800f015a046c0a7d4751689046e01a943b0c6e3d4c00780ad02060bec04e807700763fac51b8c251b6228947e3901d0d4a29ca081c03500ee20b45828b03160200ec96284d32152037408180b700fa19944e54103873e1f2c5f440cb801e02b401d8b4f21462bca04ec13b0006007400780ad00ee01fe0518b0280ef01fc3ea807700260e9464a8d6503fe02dca7780ca80ff01fc03b8e65013a040c082800f015a0c0405b8d4b1199040e03b809d15e62d3c01d80350732329c05b8b6128be01f43328e78813b040c03e809d02360e6400e8003027601f401d8665006a329c7f58b7b0361046e03f810300fa02742df80771cca042e00780ad1bce0412081c077016d027604e830d073218dc03f8035002632946538b6316be032c30b8b591fda04ec51d8a1b16ca344406e87812be9027631b807f00ee003c1d28ca71ea6365203fc077001e02b400980b700fa046c082830100fe042c04e8a29203a2ab45ac409d8026327c03b80b700fa053c08d807f021616fc01d8665001e02b408283011eea379c70387c30bde317c2f689ff1d6605e4352809d0206127c53a8af2829f01dc05b811b00fe042c082807d006a003c056837d1e7e16fc653943b1fd6379c33e871d2b1901fe001807f003a3cfa08dc30d0732003c03b80b700fa00ec01a8013019604ec4f18f532876042c7f5811b01ba3234662820504323c3c6698459031a053c46d94810182054c2f78b6116ca34445af415380fa19949ee8b611a222d920a7c8d523aa07ec54d84bb107e4b94404411ba87628ec48e82288217003c3ea8dd0819700d400780ad0196000a072c1a508c1032e9ec801d2ecd0266a9d86df285101de97b8077168e00ec065813b16ea003c0568a3d074a0bd430b8b5901322bac0828efd034e039435886b30216168433a86ec82170e140d38a0111c237da072c385034e48f437590fb140237dc2cf88e080ff000c00e8035001e02b49fb827280ef17dc01a943b00ee3d4c01d86ad001e01fc5748e43020a0e6404c407f8bee00d4a1d800f015a01dc03e8f5300761ab43bd8665074a026451d810519aa03a46f3854f0ad501de32283a5006a17dc065807f00ee5ec203fd55500fd032e01a817e80ff1d8c05a40778bee00d4a1d863700761ab400780ad020a5eec1a0801d19a216f472491f524de49b40018de701d2294c05a8af10f7a0efa01dc03b194e0e94007803507c100ee01a803b0276000c00e8b5c807701dc1cf803b006a004c03f944f12963d8203fc03b001e00d4475807f035201f203fc03b001e00d403b839f171e2e2c5b687e12b060f84a1d8a3b01ba31641028d1112ce2e2203bc03516da003c455403b806a2db400780ad002600ec00180a311562c24691814e807700d45b6800f0f9600ec05a807d11560e7c343861714763f1c06e84d317d100ee01a8b6d001e30c445540358236007401a8475160500d608d800f049100b639f934c801f003c072803b006a29bc0078697017a14243e7400f801e00b408d8311003a02f2007c00f0236007401d8b45256e003e007813b0006007403b8b030026032a03bc00f0276) (q (ReplayFast.packedGroup 6 0xec23e7c19515422a744e78a8712fe0e4c83447cb8216068c0c0879588621e3e84781048efb068c0ca8c630b8617043c281810862041473c897f0cc62a1c496924112a116760ad82fb021616743c282fb02160c1c1d483590612232c17b815b0e3e068c0ca87950efa0d8c2e788e711b6068c082809d0f1e1f2633c94b48f1f1d140ca878e8efb06040768745034606543be85cf11ce236c082809d12fe1e3e543864512a217c424c80c114c21d0a3bec1a3032a046ca1d92c524da135c33d459d85f6042c1d4835905ee1c7c0d181950f1e1e543e1818108620bec085830707520d6418488cb05ee0654188810524da39e40d389710c8a198c37589c5125a16741eb8df708d60df416b8d610efa1eac9e38f0f191622fa3e1c8e50d420d8c2e788db17b21ef639d80f710ad1e5646586a70f291eb617d810b1196068c0ca8929235e249c331868f0d4e1d9a3cac6650ecd1e3e17d810b0f0b24e4048418f8cb2063c03e4783a0b63144a43865a8f033bd4046873d07461cec366813f08c51df615b837d1d791db6235825f05bd1d9e3b3852b0c791dae26b91248ecf23348c5830715a90316062864482df0e5c186892d2b2e0d1c0b781f30ba61d9a3b2cb5318ce2d423a6c15b029e2034056474b96e620345b7424f849e2d9238cc15b101e053a385c7c106fa004410146fd81ba18ea104c4db13c227944a9820912bd0a0e3e982ef17d622f414181fd15d90a0e166828281ab34846318305166a035220ec66d0b7e1d921b9c321071e122c0518afa86d7318c07642958f8a0c34472837706e64dcc1b58191153e00dc1a38451052a1074424949a8d6b239439e82230e11156644e8559114110761cb8a4f00220a54899806510b21074452404b8c5a36f456480368093012c02440d591960352133c7c704cd062646481888d3b017c35a436b86ca0daa145c80f051517fe47185fe8a9f238c2a7465f80be465a31bc6370d39005631b8014828718dc0a145d98c6e17622a4c6370a91151631b85448a9718dc2a5407d8cbe01f232cc65900f9196e32d807c8def559c03e413f827e01f21a4c34900f9191e323807c8a7b14f403e46918d2201f2327c64f00f904c6098807c8c93192403e4137826e01f209ec13d00f91946328807c8c9b193403e464b8c9601f229bc53700f91a3e347807c8d9f1b3c03e46c78d8e01f2362c6c500f91b0e361807c8d1b1a3403e468b8d1601f2344c68900f915062a0807c8d9b1b3403e45338a6601f22a1c54300f914ee29d807c8dc71df403e45cf8b9e01f2147c7ad1b410126024828e8dc3431c09746df92222432133c3a104cd00960128cf68db7402c5a046d39222401a1ced52707391b462df88668d6b0ab4b9946a5a25e0432351ca5f025d021ea1d80868c431f4c84d457d8b7e15f21b5c36b0c411a5e3d78c4c8d0f018c69a4685804223d233ec7d10f1d04b606c812c8cd334b435141578042055a2e4c5c901d9198639e87948a371f1428d465d87424ca2322c02519c118d603189d08c63009460c431b889a4c22173c31b05cd18be39f87dc8b071f142c1408b8e6e022a309c7cd0e99180e1cb8c528bff1cec9f544838046120a2f5c315121517560408cee8b970e5465745b390fe2cf20b5d09702d509d639b82748b4f18b436945a185a2533200dc93b0035165e47292fe8af721fc84e454f8e72354229fc39725d514e61d0930e8a6b1f049b74509ad5604ba282c2790a7d13f63a580ac89db26040a944dd8e7a3e7226acaaf02a512ee907814e896b346caaf44b19f7a0432256c73124f912966c8810a89474a7c0c0449f896203b2245d6db168111de6c5812e88eb5b740854473a73a056a237ceff015911965de810c88c32f040854187830e11ca1e3c95b25950f0687983c0815702ac1e344558cba01f220fcbc516210f86330807c86e308541b843c796020e4457043c18f8e0874472932b1a1e0ef646b93d4876b50cc0a7815b187a02b21d1c8d711ce1cf4112873b07450e9e39a873701ed0e960768865032a043419e85c1154227044f084db0af643c209acbaf026a04ba1d1c0f706f50e7e56384b511e21e141c48af2873b0194a8f94ea8733082c54e438587b20ec2001c00321910dfe001876a86db000c36d43638006514a1acc00314e10d06001876c867b000c536431f8006400218cc00327450c4e00190548623000c50a42f580064d22167c00314310afe00183b48543000cb23427380065c1a124c00324a908a600195d283cb000c5dd41e3800652920f0c0032b0d077600195188377000ca2841b18006366a0d4c003128d068e0018b90832b000c52c418180062d520bfc003129905e6001863482b7000c5d4415380062caa0a7c003175904ee00189448273000c4a4412f80062ec208dc00316ed04360018b668217000c589410580062be2081c00311d103b60018ba2815b000c5cd405580062ee2023c003015a2e445d88b670cee117c07686a10d4e01f42e7804729ba4e8c09e86610cb6246429d87fd233e5074ae9404780062e445d880ed00062e44353807d0d4202b45d88b670cee29646d38cc312322c4c5a083f1061e17ac2528e1b233e2e6c71a8add0562011c01b908b027a349402a40ed80062d9c33b8e7915f102b60018b9117622d9c33b889117662ddca2980ad23ca000c33b8a5907e2) (ReplayFast.packedGroup 6 0x1a8435986b111c217fc3b648e18d621acc392843f15220d044da896291bf056c1b680ec83b3173c18a88e71dea0764170803f08c6099c272929c91934e0c494868f270d22d639a8fee915752ac08d48938146042a446c31d0f761cc4310883f145921ce39887c11fc5219e1eb83ef125a04ba424c3eb07da1ffa3d6c10b0f37369c0c042938f360604465803b015a068c40582930e321f4c086809d249e19dc08581ff1d6e1de2149c03b025e1e6c0c081a3020a232c056880b021a0a4c08582fb071603345a087ad03ce212466e892c90b31a4431347ad8216043408281a30f5a4e1c49688498cc636c23d6c1a31b62198c33281bb0fa61de43b984cd0ac6235439b813f00f90a4e04e810d007604bc3cd8181034604140d388cb119202b40ad8195101607fc4248b4106b210c4b7c959701820f5c8d7846b0a9a17bc14986790f5a1ffc448817e909338e492e8663182520fe39b8f14905b173c615455d8abe157471b48059026204454347ff80a2283c417479b8f36054c01d80ad06b20be46c1810a8ffb1a4437187f7ad22014a3ebc11b06c647d23cdc03b015a1e6c097871913f21f5a3eec7f10fb7148c32c47d78f36042c09781051196068c97a810c8f3700ec056880b0f362d0417d8cfb02151e6e0d18405088e29ec496811d02ca31fc331848f07361a3c98f448f91962012170c13f0c9a1cd446d40e3888e0f3452b8f6f091e3e9c170403b81c6232c086815b103200ec17e82ff0f361f0e06681048f37068c3cd86790c8a02742f8479b834618d66d881048077202c3a282cf021a00ec07188cb1682042c71c86630c6a4974060809d0bdd18d65a0810b08160bdc1a38165023a198c0d181fb00ca1e6c34746278d1e01921aec161068f4fc401f807a84bb020403d8668834b102c66c8161072e0d1a071c745059e00ec5a0810d02b61d3440c8817032a202c31a80ed22de1f0c2de811b01c61f5c0c0824911ce0692071c10d1016056c3a282cf00762d0431a80ed22de1d34071815304ba24e420285e114f6111c348868f18fe463212ec0e302a6060408687c30b7a046c47386350e8a0b3c01d8b4102b6206440b819510160696082809d0c4e042c205816e81c704343e18635000603b401d8b4102b61d143a682cf1032205c405834f01c606941aa825d00ed06960d186b10b82170c00180ed1682056c0ca820b153a255c54389b90cf24704614857904ba06040d286e884bb24e47da40e38b82170c38f916f1032065412e80e30416255c92d40e386ba038c082425da2de065455c85bd0b82205c67884db13c227944da8aa112be14b412e8c288f8740540ad4635821a056c3fb86348f0b1f1408280cd1566042a31ac10d02b61c7c1398745059e00ec5a0880b0f0a00762e788e31c720c3c5ec88db0d221a3c39d8065027e18d400e8a9f04ce215a3c2c7450e9a0434167815b0216027440c8817032a202c08287db0c4f03341c58ffb1c7e00ac5438757153a17c22f0c939295d16760f288cd0bc200ac54e41d1834604148c8885680771d14086815b0e9a0b3c40c8817101a202c2ce803b03a2042c0d186a70d621acc0ad871f0fae189a3b6c3b90fe2047429183e08c4f060421883d9119a41c42e185ff076107460d186b10d661a9c2ce815b0e3e06543c281810862017400188cd20e2170c0e885ff84be09841a041d18762375c1ee8cf480bb06041b181a30d4e173c35088e300ba054c0e8952709de185406e80771c1d0dbe27788e30f8e3cea0e8c5cf10ae047e47185cf11b61cec5ec95ab153e196c348868f235e4474032405d861a1f0a01dc80b02b6203440b88190e8a0b3c3a6810d0b3a0ea438f81d100ba239401d810b04e6047c9e793c70f8e087478780f9191614342ff80f684cf1b3c3668036844b088c2e9822506de3ca442b411f92721054133403b8076217440587dd0eda0f8a01dc6271032205c38f81950fba1fdc80a85c30b82047c0f490c3077201444ae89f1132e00ec6eb47f78e3e312a3eec1a310161f743f0d05102091f7621887db83021f5e49c877c8fab312c3bec929124e1a3c620462784c2206440b871f023d0f8e0d1878f0301047e0d18195119a2a74543867921861d5c04e8ad880bb1dec40c88170e3e06544058153087a189c085805d0efa097c46685c30b7a2a8454e898b135e2a1c1f18f3d2276047c10880ef06b91df602e810b02a610f438f819520e228844a883b107c62a1a1c2c153087a0e140c0405d8216054c21e871f032a000413081e91bce16fc02e876d22aa06023b6c9391ed901768798175218601741dc462782a6206440b871f1016189c130843d03461e140c083b107ae24b43318e790209189e40581a3032a233454e8785150e060404e926c83a3202c0ad880d102e20643a282cf0e9a04342ce871f0346065407680030c4e054c21e88cd0efa0c843c281810faa07445508a9d13822a1c1ee81a50eda0ec20e8c26103a11f563a98f8117951df60a9871f119a206440b819502161df454e8a8707c61f2e89d81048efb1c7c13081e903a3082c0e846278e8a0b3c0ad871f10320434405880d102e1d342ce80ed0efa042c3e588cd08be0d3c0ca81a30e3e20646258817101617043ea868515422a744e78a870cf2430c83487570726189c2fa47d584c224e43ea893913d21a3c49347d59d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53422a9d15d1a0112ce08685bd023616ec5a0843d07ae41643618b41025e196c34493a911250e061c08104853312cc88c4283876600ec216894306b204344058283063e1f52141cb4102a60ecc01d843d101610b44a1877d06b204340ad819505060f2414c90e08507202c01d83b3085a250c2a68d8918820a0c791442d87661d3401d8719150604ba1e4c5bf20e2233439687e715aa0ee21d9c359168204340a9815b032a060421683b30216080c1ec83c90e9a053c3a2881310220d5483890690a0f497c64043c98766042c5a083c908d7028c09743c98076202c49b83c908831a2c493443f815a1f4c41f877311aa235c39a8d4c879304342df8b410766042c8078b4103020ecc08583d902a610b41ac815b0fce0ec21d9c03b07660b3c6c6874c8767054c5a08359021a00ec40581ff079241846988d8d11aa060409783df02b603b4392842d1232496433182730d860ecc08e865a8793054c5a08181085a0d64086803b02b6202c38c812f095a03b4392836d119a09cc34585bb0d8624b4843865a85c3314422a4057834639e40c0404d83fe0d2a01dc057101600ec02680ad0e621f043b981e70ee212fc256810b021a0b840428081020a454c6e3811b02a6238c444870c85c304340f380ad0e621f0411f81531b8e0412149c6e30cb108fe472821d047d090621587c10e62184c265936d02a6106421e8b41063a28b202bc03b015a013402b880b021a0a4c0ad824105c2046c1b180ad101612b408581a3032a0f2409783dd8cee41ea1e4c7c10e621dc49d889390a0e276c3be42e188561f04398870d02a610f45a087711bb6132c9c6888c8483202c0568067095a042c3e08731021a068c170867705d225a4120803702a614d410e80f900510ba60d1819502360d8c83d4241834619dc056880b095a042c40e819512320fdc65a89a7020a0e046e3824106a90b8605687c10e6204bc49c8ac280af2244026803b015a202c256810b0f821cc4149818100ae0b84525815305d2238c3d08343840a394a174c10d0346065408d8363287616f493b907b0aba39d433b884909063a42170c2d7030202b4256810b0ef6043443f88b305c2054c124820314ca119c760812e85c306040d188e5043a1e545a0831505420dec8c8810480af0604405803b015a01340338891095a042c3e08731021a0a4c0d182e121e60ba44628139221e20fc3b881e700f6015c472821d0f2612ac06c803906f604142158f19211e2d0202bc0ad0f821cc44058771097e24440c084ad021606540a9824904060d54102833107ae0f644248b410abe116c79388d3063a046c277805685d302b44588181095a042c3e087310ee6079c3859201268604ba170c181095a042c3e08731149622fc0a982490ee213d43d1820524e1019e3e087311102086c17487a3117e13d43b8404d821a0a4c01d80ad0346056c40580ed0006237c026806711560b8409781390e3219dc1a182e91cae004a1a1c1a3021a000c0ad80ed115602b446f82e1025e0f243e986770272350c177827d1cae0d0a1e4c0ad0fa620fa1a1c919015a08a418781ff2b2e116a009c7d3118a350c45e82d3059a0f441e6813711ae004a170c5cf0e4a23240bf87d3107e0a3413382e905be0b84348868f124601940fe826915d90b86496807d270e148c11d85610fe20c7445f825505a60f5216fc649027e24b439a8343270d0a363e9883f051a04dc09f873504761dc4310856f0cb10a363e9865b07c21a44347823b0a8e5c040328587033f0bbc4234067901600ec056829311be01340ad80ed0e4a000c08688ab0b9e019c202892d0d221a3c03281fd05c61a1c133825504da05241e483e10a461fc20a4c149119e332a0a4cccb11ae0b841e74067807602b414988df02b6043407688ab0b9e01346c1810b000604bc0338153062a111c1cd88e706ea373c70883a701f203dc1338973006e14f409b84eb0cb2402425e4067901e06546318e81059632d454e89c90f723e02026c03b015a0a4c46f800301da04340d1815b1682067c0a9804d08821c944058a21119a41c421e81a3032a1df449c814f102620440338f3d0762097c1308a9d12ae2014560867902920b7a033c43d10160f5c49686910d1e01940fe868704aa0ee40a6880513222a740e7820b261901365a08153087a1c9405681a3032a202c0c0857f122241c44668a210bfe01341eb83d905320f74496892902161a44347817f03fe01944488aed0ffe09542a9404d887a3cf41d8804d04be0a34130881112ae019c56082df8d62167c374419f968200ec056829311be056c0768725021a068c0ca834f087e06042189071119a170c2bf891102560ec41d9804d04be0a34130881112a6019c4d7846b041e225c6e5412b87ae0f648a7810a809b170c1d883b304be0a341308a9d12ae26fc505899505be20bc235804d033e04aa2ffc9111016198c2af8679124e24b40bf83d711220ec414687fe8aff04bc33b8318887f2d0401d80ad0526237c0ad8003021a068c21f8441825e1c6433b89f903b910fe08680ed101622ac47385cf08be0d3c39281a30efa24e40a788131022318c2e185c10bfe33ec08587cf04c21fc43b6842b088210fc470857f190633c43d582051b1e235c7b880d88edb173c3b683b10d9e099c1eb8797245224b2470c95f068227c44b145ff8e4a) (ReplayFast.packedGroup 6 0x1a241418da71232330c08592bf1682080415092a302c247121e1c12f19862d0418a82a1238a04f401b82690bd60f5c18943b18b7a065435b8cc312320fcc16589910c7e18f43f288cd015204a402cc05902090dae086811b01aa060401d815b032a24dc3458f231b460a145a086b70862363408582fb0afa0f221abc10d0102046c2de86630076056c0ca82cf015a0c7c345881710321adc19ac5110ece2d02040c10d01aa060401d815b032a020416780ad0d16205c40c92931b1a2d04085843105f60f22170c0190e7613bc2e984bc8103004c01d880b05c2020432a8937036f223c40a4081807603543168081126e16dc0db42e18026043433180d5030200ec0ad880b025e0b841418335006e0ac418c82a106ae0b3416087d106d61c1445e4357832a0d5a1ccc4d31e050dae158810d032a202c3e88357059a30d21abc5bf2aba1aec35e897507610cd600980d50cc603e409788e706320c54150837512320e5c11442e18cc6018c02f8d9305c218b430f42e1825e00dc18c8315054209a4a8442838d121a340324239a01e042a0dfc1b321e5035611c803a8053087401440539286290a009c03b10160a0c06a8053037e2a0c097871900260ffc3e882e1055f1a243468c0d055d0b863e88943040616dc40a88c5058e00dc36281c10b26122432c92a90dc50abe4a18ecf118a1e44383401382a6042c08680130f95080e4a186c70366435a0e0c5af0d8a1c52009c0d502a6070422284430216014c01d8283037e2a0c097871902b6065440583d707ee0b2c4ba85770025076e09e86c7079e236432d40139286004c1b5803680270bac0338012838300ec02981bf150604bc0ed815302160be40ad810d032a1f2c1fb8355059641c41ab81051b8e037c0e0895083b7042c1c0815281af16ec46385c30b82196429187f12382071c06b41bf80a60354141803b10160b3c3a6868b0bc1014e141803b00a60b3c949874c80a7054c029810b05f2080c06a82490302056c141810d007606544058745037e04bc345929310ce053c409881106aa41c47fd8506837f042c17c8181032a207440d82291ca62424838925f019e3202029c0d5049206040ad8283021a054c01d819510160c3c0f282cf025e1c6402986630d121a349558065040241841a5834501da03041be8919055e0fcc46582cb07320d52029c80b00760a0c06a81e5059e04bc187818102b604340a9819500a616ec2de811b0d8630ac32d865901da000c78382cb153a06fc7c0813f0f5608ea029c80b00760a0c06a81e5025e1c64167830f03b60b84060834b00a60804216834683b7056c405803b050603540f2812f103a1c64167830f075204340a9819507ae4aac2da81db099e3aec72d8575066a03b4371853718c6246409f83030d020f5432d82cb19ce07e64c482b104c5076e95585b504aa0f0c19a856300fa115446a86e30d8e1b140fc81db27fd0cd60ad8ebb0aea03b400185230e4a1fc2170c80b00760a0c06a81e5025e1c64167815b021a054c0ca83350d0232d4241825505c23aec72d80ed00061b8c3928c63005e126429387f10a4601f2170c30f0966149c01f8ea106a6339c1704527826e1fdc09f44b38e6a34c2241c30f02a606541e6866907a60d4c045813f093200bc63180ed0f763aec2558d80866b202c01d828301aa07940978719059e0c3c1578335079a19a41e98353011610b609b813f00ca14dc2da84cd0ae90cd6157880b00760a0c06a81e5025e1c64167830f04aa0cd48308ebb03aa0d1c09b9539027d0cd606a812f0302056c0868153032a0cd2157c80b00760a0c06a81e5025e1c64167830f0302056c0868153032a12cc10082af20c2095419ac0ed00061c94631891906060c141f982cb0be61fc44f389510a4e48d20f2c68b1c710356141810d02a600ec0ad880b0b7e0354097842d0302154c3a6814f1b4607940858e39061e102c33187031e461a4c379820125462934060845b0bde17cc13684bf0eee233c46a87352a86183c0f041e58b7e3484408881305f20794466903f1ff61a1424183348aa70a0c06a812f0a234a4c01d44b385360b9422d442d85060354097803b1016101449d89288773144401b43b38b6e3b0a1d8cf070595036e73a810a81ab036c08d8719001a1f4c086866d050600ec40580d50e6212b40338969006e1eb41b5c7d312860bcc0d98d1d22b5035638c810d0cda16fc14183a90076056c40580ed1cfa20740a98195030224641f982cb1322035206dc719001a1f4c086866d02b620742df828302a6065440586b706d603b43928fab021634c46c1883f0e6a060404d88cd12320c0c06d436b8d6e043433685bf02a6202c256810b05f218f43f288cc8507056c141812f103620741ac8b41021a054c0ca843d07920a0c09782cf085a0d645a0815302b60ecc1b588cd0e561cb43f387310f7610f4086819510160ee41d8814d12261dc416584bf12a2027c2f9436b8766056c1ac836a876700ec08685bd02361b0c2dd8b4102a610f4141812f059e10b41d9835902b6065440584b30aa6233c2af86590cb604742bf8621028e0b2c54e858784c20ee22bfc5631f35157e344868d0c41154e2de811b0d8616ec4a1855307c2196c344868d00ca0a6417886150c1635bc380970f2e0246222a9c5bd02361b0c2dd855300c21a3432c855d8532)) (q (ReplayFast.packedGroup 6 0x15042a1853b0f2200dc9c6806881eb21ac07a44298e72220c21444898912200224cc8011526122629d8064870319b40e042c985923b541c0810a89071b24278854f2a76085c2e940eb81d603a41a0422b845648d2098c1310cb511166d4810c888716f417c8eaf0d0241c46908e49228e03a433d442d81462d02214c5411001108603281370cb5106614186e3079315041e1c6c50cb10ec629d865887332544410437588324db219fc6630cb10b2676a8152858304dc03e42b989aa0e245788e8f15ed0a6e5e28b9e84770dcc48a8b1480f71e441e740138026043201ac4d712a1004e405803b002600d43a68719025e056c0a7881300f6046c14d82b901da1c941a7819504760a845a082c10cc61a2c161c6b706ad0b06160892c8477202c01d8013006a1d3438c812f02b6053c03d82b901da217c392834f04761a2c49682c116824e1c26785b10aea148c29b82c304aa1fc2161c31507aa126c09f42c181da217c392811b0b7a0654139900f06120c1c08591af099e16c4aa985751b9627ec291895b0fe226cc12f820e8477202c01d80350e9a1c64097815b029e204c03d811b0b7a0a6c15c80ed10be1c940ca86b718c60bdc160892d04762d04807835706120c1c085866f235e201426789512aa627ea11dd387099e16c42ba854b0fb208ea160c1950cc61a4c1ab918b168204749c383ce8573202c00980350e9a01ec14d873111ca1efc7668fb90996134c06c883f05721b8c46d42b98586046a14dc0350e9a004c042829b006a0d7c0ad807b029e1d3438c812f007603b434d82b90b56046c2de880b16824e9c16086630d161bcc35b863d0a46166c26982c383c23f1a160cb410e4a16f44098195101624b471c93870216133c6ba85230a661adc63182fd05fe18f432187f10cde20144c88989025201b413142b982b603b4392803506be01ec01d85ab023616f40a788130e3204bc3a6819510160ae4139900f060e042cb1d84cf2aa615d44fd85230a661adc55842b982b603b4392803500f6046c2de814f1022204c38c812f00760654331868b0d6e1d9a149c68b05250a6e39887c1047d01ee01a874d002600ec405807b09ca064a0dbc5bb0b7e196203dc0350e9a004c01d880b00f606dc473815b0c5a138406c82b9053623541d3861f2cfe0dea15cc4e901da134c3d58c828537036447388db107e174a095c12b2e2d01ee01a801302b61d3403d81b684eb07fc1cb94c4836f00d43a680130076202c0c9c62d0103239c3ec883f0ba618441d38f7101ed01ee65e818105422d0421588e7029e202c26984e909c203b406c8c830f56225c41f812b19e203dc23382052a2d00d6086815b002603540c08081032603b403d81b7101600ec6fd812f0536239c40e803500060ae439281951e0e0b2c4c4839919e209d48e087dc85730ae4473862d0c3e24fc30542b9825e19b418c845111ce0c4c9df8228806b37ec09780ed03020d3c0ad81950d4236f43618003021a0db42df866d21d60c648c5863d08a200d4aae81c905820b34a3e87ab0df50a6e086811b0b7a202c01d801301aa02040c981b71bf604bc0ad874501da06041a781950006318c78382cb196a25f44f389c902361c9444881950f72372c43a89fb0392083c4ab82b903c2029c51d8dd684eb1f4c0518cf1021608148de96f91a7a20fcb0c425d827e196a0dbc03b059e202c0408dfa80f7020401d880b1bf60b3c0db880b11aa3424405803b01aa02046fd812f010a16ec0c0807b03ea1b8c2e9810d0cda046c6d3831912321adc08583d71cc64fc20dbc03b0026035440581b7126e04bc13a803705861f4409788d911a223543b9807b05362d0412e941b05520cfc164429b91aa0a6a161c8d505422d0414dc0a31a62042a13ac275058a0b4c2db899e84eb236446888d50b6e1f443b884af053622fc16082c304e90a6e46c88d1059a0b4413ac37b04ea02e20dbc1930076202c0db85b70fa2341440a41dfa4b204320c9c80b05360b3c01d80130e621eec1d883c31d760f244728081084223641ba879d290613dc0c981df0e210dd6086880b00260a6c16787310f7604bc47287a51c4a37ac1ba86e28843202c009829b059e1cc475d879311ca12ac06c88da879316dc01d43c38e62292a1d8d0f314950dd61ba811a8327239427a879d06f613dc0c943758cda0ec2164c083084210a418a82a105910cfe19f837486d71eec398803391ca00ca19ac31f11990a6e40580811bf600ea040c03b1016020419a89370b6600ec19a868b021a3c8c49b815b0102198c06a80ed05360dac35b82e502350dae3928285032a0d5c9498b4086af16fc2be87668537056c076872500760cd4345810d0b7e3c8c14289370102198c40586a1115e1b24466829b054a0dac17b80ad102e16fc0ca876723162d0408e83d2866b03541678013025e198c18c89190cfa08a2172c08314f1020601d80810de21bcc350866302b60654405810d06ae1b0c6de86cb0b7e0f0c791828505ca230446290f301da1c943e8833501590f0e40593e301aa0b3c09783192aba0b34a05435782b600ec00980d5030202043508357021a046c2de8663032a0ec4791836b050a02b418f8335902e0cd21d8c15b021a03540c083b1025d0d5e331868b07860a0a040c08106ae0dac097811b021a198c06a818100260d3c01d815b0762) (ReplayFast.packedGroup 6 0xc043a5c30706120f1a382c0550de70784476464180de1dec27e819502b6053c08680ad063e046c5a085bd090223341ac830706124f1c68381e11be513f625b84fd09621ecc5a685719cd22bc227ec8ef100a0e4457484dba2d62baa25bcb6516ea484c22bcb53049f0e4457b406f849e115c1ea805500de1c0c009406f849e115c1ea80551cca12dc3828181015a042c037835787160412037c15b01da04340ca806f0faa2afc121875905f20bfc10784c106ad12de02a9039029d0f56274862d006213743e686cb1b7a23dc68c8fc1063a56ac07b82cd22460f5222bc24f0c5a0c3c205845700aa136c40580130eca38e40f293a70c821bcc25b9361184d12de2e984b689b7093c22b94330d36015473284fd0bee0ea42b8818102b603b415a8c8310da136c4f082f50fd6463c4d691c08ae339942b8874396c6237447645718ae22d345ca93610eaa2c8a2b8c40b061e2fc447781e72925115e205874b1e72205c3a58f39055601942d885710f9a115a38fc71f17e113f6205830f049e18b40a78b5309fa202c71c81e5274e1d2c379864100aa174c9b08b29096f239c77a860b096e1d0a27ecb99174e1c7c5a9814f049e13f402a869b28662e849b08b290eab069422884530fd2320c6de80370a46134c2d5859a834b0c3c0d244fd8816093c31684e90e9613f43d58ab309ba346419d91be8e97102c1878e3903ca4e9c37986410ba62f8a27ecf390ffe2e645d3871f1d55093e27e8755049e1d2c5ba424f89fa1d5400980ab049e484c009475587521e2c0ad810d06be02b418f811b02162064012c181020a03341c591530eaa009240cc11b021a16f40a781950eb2130446691a70ece30f444e89b9188d1e2e3c58b7510322dba3c5c78b10321a5c5af48198f661c0a3c5cb650d2f186c3a644fd89fa015434b801302b6053c08680ad023603b43c58e3903ca198c35b8ed08f173ce402a878b0fff102c40b469789fa1a5c71c8f2300aa102c18788ef06fa559234bc4fd00aa56e402a8e6508160c3c34b87ff16de23bc1be8ad106891ffe02a916b1cca102c5af87ff15a2565a34bcf391016102c5cc8ba10d2e079c40bc77d24b913f627e814f06be02b418f811b021a16f40ad81950ef6120446687cd187a2acc0f08105039a054c0738a211a0e17f2404c40b061e3c8c3be8f42900b2d4c5a684a31d1d1fc64f987f089fb1f3455984fc8fff12c49b08b1a881b0c3c2058e3915a62c7a1e6c68b0b9e1f2c40886c30cb615942a1840d04e204f401b813f063a0f3416995508fe7238c39c830f0816205ca4f87ff0ba609e4a31440f8e721a2c40287f30d8e1b149938489006e103c09b8277007e20242a1831c902f102c57e481391ce173c3e585431859204679186c30b9e1f2c32d853b026e01923f9c88511061fcc407c6c7006d1a7e34f88a0900b1a2c39c87f3264e1f923f9c885110600dc09e84550a761fcc9c447ffa93e284c2e9835304f247da3f8c8210b462fec451448994c612223f2c68b0fca14ec2a1938700ca09743f3c1371f411f9661f82928fbb1ccc41c84190d161c34257853b270d1c36345892c847f1cc43e088550e1a0b4c11f47d586da3dcc3e7c5230f971b0c34587b98b9e1962320c92d1e461a5432047ad8cc624b23d0c7010dc60c543458da3197e248409b83cf2bf61b145f084548f3b28bc08247958de207923bed69102c246fa12ec6e304b91dde0c081950492054c938899905f2082c9298b3486f70c54a0d837a8edb079c643476785fa23f23a6c0ab11e110be21791768e5b06040858b410e2b1e540d1470b88ea23c2046cef50e7a239c77a808d0e76114422980f7279a1852383c53b00fa154e2a9813d29b91c1602a8703815623ba380c7312a691bc609b8cbe89fb2b1ca4e84fd0f664d9a374c431167d068623384690337066c0d0468797322cfc5d38b2915162dd2329c8e317b1192603e905b0cb519061368a070cd2005220dc41b1c7118e646586408a93159c2a446118a7a0f0a2ffc3d71bee04122f0cb4d0b9b38245a7441b9a3605fc49540fd842a03f21abc95b136506860d08bfa838b1f8c00981950fd207143f5433586ae096c1b042c38fc6178418f83350b9a2d0420d80ed1e460a14086868b0cc619540ca82c30235178620d80ed1e46212c4394335883603b4791884b10e617341ac868b021a16fc3f183348b9b3c8c4258937274d106e791884b126e17349498b4105f6042c20d89288b9b1c9434585959896043206dc0db02a50ab6493892b055a196432d8c212dd915962a086588a6315942a442d18fa646c2128c019010a14c413e41d38346004c2d9812f11c61cc43df84e90f4a074c08285d321de0b442e685950c2a533413388430b7e199412845cd83ce054c6e381ff021516ce6a081a28b5f1c6c0d8880284971f7c125459f99ca063c1a645878a76201a2bfd03f0ce2173431c896d0b0e255a2b1ca9711160b346cf4553826e152c7d2813e8a97150c39f88008a6f21dc1068aaa8a4f2334b5885f28a23141c99084f68a0f235c39f813f07a513de13895330f22193c6ef44f58a821e421fdc6790cea0fec4ae89d289e319d489b85f484af2ad48bd895683eb07d410b82568003000409444b385da1004138970a895f55fc55d80370dc61b1c32c44198a82197c55d84188957351439c86531002))) (q (q (ReplayFast.packedGroup 6 0x1b640ad80f50216006435b8147a3ea041207ac5bd1a420be46478e53046a171c46680e912a2256c392899b136603d41084121804a20e43df8ecd099e175a075cb1b08ca4d8200cc68b061e102c3ca81e5079e00fc00c91be80df1c34a708ecc8033213467383530032151c22a405986ce2d92012c6d900de00942fb862d02be07240ca8181029e0434056805901d60d3c14880ed10ca1c7411b810b057a06942df838d168103ae03b8059839202b4086814f03020654037802502be18b42fb86d902420d3c473829101da219438e805916823b7468884d300920c2c2df88cd061216fc4328d111dba27bc0a34059815a0a44076871d021a053c0af80eb0b7e069408588cd069e065436c8105019a344417f82fd0b7e21944bb8edd13de16042f9805913621af41474121839202b4086814f03020094316806f0492054c0908b4106b20824076871d119a383c76e85bf01ba134c361860c84130d645a0815306aa08144878364824307240a980ad021a053c0c0819500de00940af85f701d616fc10782d901da1c7429b8edd1a223e044668a2113de012417c858104121af431e918b051e128409083990eb1082638e89750412268c2608acc85b30f54012420f8302217443280ed0fe60bd41a1810a839301bc012815f03922d1453388ec8393072410780250c5a01bcb568391070e0f1c05582bd15d216fc1488af30e3a057c2fb86d910ca069457288cd19fa0b621e3c07703910e3646682d99dba344418489ef0092051e2c081470d7a04948c5414786120c1c4d8820905b212840a381230c710c2e2e786c30c150af647385cf0d861f2c3078543221603da148c29106160af21b2d4c905ea0c2e4428dbc85eb13a47a342bd85221814a6442918e720a420d2c31511ce06942298451006e216c1b2804a852313a471390f90ba636f45f1420f96a6093c0e4c06f004a23bc0afc62d0f560154274873909062f548f640eb902221041e6407188da0a44234405985b20af41f68146804b01bc36c805909fa0604086811b168216f4075802506fa01dc1a7814f015a0654027805501da1c7468889fb009221d4466900f060e0c244a8895b134627cc4d981ed041e313416c8df4809f1ce447287cd043a04cc384402589fa053c0c08059168203ac08d810d0b7a02b40ca806f0db2057c0128071085e07241eb83d90f560154452810a804b0d3c0a7811b021a16f40568195004a0154076871d1a2227ec3a588cc804b0604218811b021a16f40a781950e7223943e6821d0f4a07841a884d3224a17f435f80dd151225d49e3804f004a042a0afc181168210c40ca835902a60d5446685dd1b3a072c38e872101d22a544ce88b901eb0b64500922102bd03ae27e814f00b201bc42e886510d221ac076873901d6489403b40eb8e72046c08685bd015a48941ac8153119a1774391872101d5013e4d285bd1ebe2084664804f09861d642f887610e462a5406381ec81c3298c24480632c75016617a80ad01ea0164070805506160da611b810a86170604085814f021a1b641854351821a046c2de81e10f390c2e0ca811b01da1c7443a81c913f6305468885bd234e09cc17f83c681c30bd408d8059021604342de80ad030201bc20791a7046e046c35b810d03c2041451d86d1019a454c07086b90c8908de1ab8180839310e416c9221113a208c0a3c5590d3d016607a82f5021a046c2de80ad029e06040ca83a900de0c84187840b046e1adc0a3805501da1c7468889fb1dc201240e4805906fa0d441a2830b03ce029c054875d1476179431f40599a22046c35b85bd1dc2072438e887513f6345c19081950fc624441b4805907190da621c82d906d248842ac83fc871b2aa454480a9136a1be20a3c11b046e1adc20581810f9a22941c640f585ea043408d80ad029e0ea403786d910ca03b439c840f028e042c012811b0216053c43280ed10ba060407a8435244a054a07ac11b0d6e053c08685bd0302065407a81e10da1051e03782f5023621740a7886501da103c39c93271e461adc08685bd015a06040ca83a90db2102c3d38147096e016407a44b782361eac559838d83c204147db815281eb21ac43480f512ea264c3f884c30cd6440c0a585f285eb201417a84d50ae2135417a838d096d136e29d857489ab0bd425b84db16de45ac90987ab00aa0e1c55984d489b739a43d984da8ae31a5c5b7438d8f6645ac5e6838d16090bd62588b591f462ba211bc40b0d16079411b87a70fea04dc9f8423788160c3c34581e50f4e210409b87e5007e3f84362803680df01bc17a85710302056c0a780ad063e2d04382810b090208dc3e7470580de0bd42b88181063e02b41af810d029e056c00986d906421204382852300aa1c7c3e583590b291e2e2e78be28e3f4f3c3208f0f152d1c162408df10e0a1d6a320c4e90c8115c62b8871f0ecb2d7c3aacb0b0e874604578471f8e0612c425287b32dc119067e08dbd006115c63208b4d0ae22d7a320c6410f665b0a320c6d90c822d1483c8b5116a61d945978df1090230f444d889d0af2097c12d89c68c831b6432096c10e860c84430880d1be21c7c2408705987a226c8c789aa8c832d945e6839115d10bd603782f50f16043418f811b02165a945a042f580de190473280550e0a0654009815b029e043405680ed168221b4139824305ea) (ReplayFast.packedGroup 6 0x64e0c98018834302e46c680ab16be293c7928b60817320cc49b80b8824f0bfc322967d0eb902d60938019016a4a4c49b884308822d142df81a1169e2d446c68b2f1c8a2c02093c019126e02d4421844103424a4c09381a50b7e1d3430d81c90e061eac2db8815118a051416380371b7a0b920e4d6871d15049e00c80b52526210c49b8b31086236340938b0283431eec49b88430e6229ac75d41939b1a1d3205ac019024a39940c98025016a2d1459785bf1b1a5f0a05ac125034a068438180b50c5206ae57987af15e106865af8b610f5e1c0a0c9c019126e1a2c0e480191b1a04940c98b4d169e02ac2519336832700646c6812503c202d647880b5093d049604480190caa06940594123a4262cca059c0ab1eb1022600c89370112048c41980b30173249c05c868a8167054c6c6810b05f20434056812501da1c7462580b28247022400c893702b60b0c0918843124d048e044815b021a006418f819301da00941ac812302360db4107419381120c7c0868019004a0d64091811b1896064a091c35920d5022600c804d0112083c0d080b99b1a20cc49b92930e6631b449381231e5602e479141a1803201340d0820f1b1a06ac5a28b4d16322d3c58085bf24e506ae00c81a101123634419893725263dd416486a511de39a406b8ae5024f5a2416b8e16824b20cc43c87391006048e49b8e85053e1fea044c019009a0684107802501122c6c5938b250b7e1c944668d8d24f5022600c804d0342083c0128089168a2d445978b4f0b7e53ea044c01904220224421804d0342083c0128f750db2069493d88ef0f56048c2df8355119a1c6c3bf877320762cea091ca3916622d8458183d904fe31241aa846902460494093820b04ae06aa108c1a1003201341078025034a49ec7328c4b0d49083e49b82098d1607262e786c3055906966c680188343013400c811580620454320419391c624dc6c6868b0b9e1b0c3e5865b0aba3cac18b40d7a64a2c2a05cc2a92642201c83b8544816724dc3458e8481133634164406f827a1b1c32d404d80ee3d62012d2930033009400c806f0302053c026808910721ccc00488130fb206940c94089817203b43168009021602cc0448b4081670bec059408982b6004c086819b020a022421d843922de0bf417f8f7310de14ac1a040898716056c392801310ca065405987e905fa0bfc294852503420fb41f58b34809b01bc0a78019004a054c04480ed009a042c16482f90fb202cc41c8733190e035c0f383d7066102ce00987d502b50136012804d10721ccc2068234809b01bc04480ed029e006431680250026056c3ea804d06b1022600c80250112084405940b98c5a1efc47b80d9017101be0e4806f003200943ec8009041220e439988130327321c0c980d719ca13842728f2b0a89082611f80ab041e2f4c104420f893e0792104cb5316ca1ba41078b1083930934164806f004a0064104821103910936012806f041208d63ec83be84231ccc41c862d21de1efc27488e30b1a220c64388f70616133c2a28ce4841f2d4c5d38b3f17421c947c381508413009400c80b300ee079647780fb91e2119431484bb17a62bca059c62d0f7e13a439888e3268e3ee42e9808301f6216a037c025034a009400c806f062a02e405980ab039308845e996e68337239c2e786c31dea0e9c30740b98f7e13a471294b680df00643168025011201bc02682c880df022405c806f17a62d3a037c0b9011201bc0758bd3161a057e8c08af281af24b4601877281730224a19806f075200645a98a55174e2d949b18b2917422c4439282f906aa233492985bf0d161b0c06b408987aa0062037c0190c5a00941ea804d861e102c3ec81ff009a058466c93f1007e0d4c6738a1d2da200dc12681910c1a13ec24d91bf0ef100660128019017201bc090810d00120222090c0ab00131f64b7c81ff229e05b4a778cbf001102e60378019004a02e40c080b306ae042a05cc06f0032009405980aa80df00640128f590302043408d85bd00de2d0421880b9024203b40af816902160f6417d8e41201e09fc9298127129d05a6399860282bf20e45a0868b0e1a03d41eb91af02be042a05cc181168210c4086811b0b7a053c0ca801302b60d7c05c80ed0e4a0d84807827302160eac8a7846708d2078408291af217e15340cd40b9821a1cc4301808996820604085812b020901be01281a507523d64086811b0b7a053c0ca8019004a1b64009815b06be01bc07680890d6e318c059857d1ee60d84437810b0a56073417f895112b627cc4de85a3188e227a044c15b029e01bc0768013023604343a28f730166042c0f085bd217e31148a9810480df1efc398806f0e02176405c8088824305a409041a58e6620e43ec8f410bad02e63c98f190171022647285970f3e02242718dc282d31ccc41c87bf11ca3b3464384cf0996339436e854482bf39043ec876c82431a2c41c80f50e1a1ccc3df8ecd190e2f7c2658ce502d2036496786e30ca209ec71240b98e021e4c60285d909c602e2059c40b229d01be3d0806e803301dc7ac81810236054c00c80b3168103d62d884cf09b502ce7008104803304342de8153049206040ca80250752006441c87330fba048420686b701da042ca0180b31cea1ca439382f901d219bc33592530cf500660a98249021a053c0c08195004a)) (q (ReplayFast.packedGroup 6 0x9431a810a804b00640d1810d0cca16fc35380ad019e224419086d1119a3fcc2f7863d00ae028200ec019013a05fc0568019021a068c0c0808d02fe056c067801900760c7c00e800301da043401288cb11561fa4291836101d20c8405680b5020a031402b85df0ebe070c1448bca818b239c35081b71246247c0b740b5821a00640d180cf11220924053c153119606040ca810500ee069c1aa843300e2082c55089c0804b05fc0568019021a068c0c08025011b042c082819517b500960bf810502fe056c067801900760c7c00e8003021a02b4076805d0fd2148c4668361039a09540d18ff3004a173c0c081951122069c3e4808d0cb21a8436686eb0af2029c5a0825b1265029e20585ea811b198c348868f0bda17bc03282850189009646682f706b20d84205825507a604dc0b08025223a189a02ec1a3032a046c1b188ab1c9242fc0538ff3224a0d843f484d7039a241a00ec019013a05fc18f8019021a060402e85bb0b7a046c00e80b501a22d0404686cd05421e02068c715021502d6085810d119602b40c08249059202d49298105034606040ca81a700ae16740ac40b5821a16f408d85bb03021a840e8810c803b05fc086805d0b7a046c3bd80ad063e056c06780190076224400e80b5168203440d18181032a041403b81a700ae37dc87d85df0b163dac50187b681a31a842dd810d0b7a046c0678857023e0ceca9383e106de148c93240b58b9e05ec13d86cd0d9e01d487987c509d21e8a02ec17f063e033c00c803b0346060402e810b01b602b408688cd234e403c05a959f05fe2d0432281050f0a0e2c35c405d82fe033c00c803b02b60c7c02e80d111c6173c00e8653119a0bdc1ac88db04f61cec11280f7191903463bd80ad021a0064067889101a2042c08d8181034649dc0ca88cd234e02d417f84c11466001c3ad8a090f6d034608d810d0032068c46690a9224a03749e384d30032068c08690a9014e0bdc3bd8195019e054c1ac83030816341c3e287ef0fd2095442e92b50cd250643d1405d82fe00641b185cf0d420c7c0c0805d0216036c046815c80bb05fc00c8363019e007402e8b4081431b9405085290b4a03444c389f6829717bc0a5918a82ff00640bf812102fe00641088e69046a06ac749421196be07161088b6082ff033c00c817f168a2d2c312824502fe00645a58257168905fe126817f019e095c0e2904a84f7173c472830d02f6236c1d1826684af1894563424d834a05fa122c1c511e105fe00c817e838b0df40e280aa846b2e245c58211813a38220f6c6251c124a2c59241c7a5162c8a0e2c21d052905fe5ae8e6915dd05ee32988e3061a1ef446d401d8b9e194c00e840b1a3604dc8df40eb9c122e2a074d393281e2162072c68f0761033e07580e50216043400c81a30fc203ac0728019019e05fc074872c82bb2d0421883e281cb033c0758019021a068c0bf928f01ca198c353812b80ae0412090cb4516962d347358b4e81d3140c348868f270e3f6a072d28f0d221a3c8d78fda819f00640bf80eb0302068c08680cf01d2002408581050256414407240e981d603a40768013029e00640c0835f02fe056c0678f7306c2043439281a3032a054c510812102ba2d04039826104b62a7404e926d150e19d4889415d8032068c1c1819302160b243bb41218d4e1ac4359819316820d6412f907111c103960c98b40819f03ac0ad80e901da1c9400c835f002604340a781a3030206540568055056a04842fb8f6b1be21d6c74a8bfd06c23dcc44e918f03864fb407289e1134a26b44da896b153207b48e09235019e0fb40ae412180aa02b40ad80ed0e4a004c0a78dcb076a50e48ab81c705b60482074c0eb02f603a44718731047e3194877824902a608142d080770dfa0d6a074c17b0e8a1dec00c80eb02b60d7c009810d029e068c0c0943b02360d8c2de90a924da17e426981c501d21e4c0a940e98b7a06540748d211a0e1fa4395895314061ed20e2c195231e218c44d8a8d0f261abc0a9417b8ef60064075815b06be004c086814f034606040ca831f015a1fa43f585230f9a05ec0e284e909ba2f54082809d17b6042c10893ef048a4f1a108c181020a069c03b824908da147444c86a10d4e0cfc37641c5821a068c0ca943b02360d8c2de90a90bf2233405381cd1a0d05ee3f485230fd604340d18f6b0eb6463c431889b097e13040e1857902420b8426e809b013a0d0432286b324d9048608681a32876046c1b185bd215249b446680a70c8903ae00c81c5042203ac5a28b531cf62d3a075c019038a08440bd823501d611943d8928b2096048459240eb80320714108817b11de3a4c055800901d508d600c82111a1a2bda108cb8f1716083e04e8bc483932d143128b4a838b00640bd873103922d140e28b4a839305ec3988019039239a457781c5a096071474941c9834a2d720e2c7ab0d3202aa0bdc01902f607240e28e6915de3a4c3d98af0838b05ec0e281c996962d4c9198b4c838b5b040bdc4b102f506966868ae88343102c4944193a70623243488cbe81132ed496940258032102c20d4019803202240c0810d1b1a042c0128b4105f60f648ba8104824b03b438e8272817316fc0ad87250026065419a88cd0cde0c1c18481c4816b2334b3e875e8113006404480b50342064c09286290172363405581ab11dd) (q (ReplayFast.packedGroup 6 0x15ac2aa863d093a15e42978bef0b49023600c80cf001200740748b8880af34ec5279356804b0274478401d800e006400e8745004a0b2406d81950302068c086815302161a9c33285bf05f236c4a018e7520f637740e5863d2316129c052817d12b2263c07740258012007469d80ce803b001c06780091066006404f801d004a068c08680ad02a61a9c33285bf014e379a012c057004a02341c381c8804b015c01285bf01422d2c5a68b190ad623b43a38de6814316fc1c38b21164639ac3538665164a21e439c80a0813f027c0d1810d015a054c08586a70cca16fc73a80a78e3606c4050d0f70c79027e1648057813e23c200ec007003200740d1810d00771a9c332812a803b006401d8077001200641e587f3124a23c2003c009019e0064003801d00ae028405c873310661f4c41f8c870ee21b8c6ed8ce503fa132c31085410d220d2449680b51de204b436b40a18b9e239c651405781721ccc41980d90a96150c43e880719ca27b464388ad18d900760048007019e029c00e805702160b240c08b4107b21f4c0658c8680af033c0048007014e007400c80ab00ae07244784057819e002400380a7003a006402b8f75015622440a8870a80ff1aa4033851880af006401dcb17165e2cc49458b36803b1f441df40078012033c00c80570302068c00e80b9168210c40508057019e002400e80b916820d3c05681811066224400c830d01c203b438e80eb06fa00ec06880610a9a1a3c29d80070b9e239c072807d11b6099c8ae8fe91671001e076810d03460654a1d811b04e616f496290bf06120c1c26b800713ee169462b86eb034e01fa075c057019e002400e818101722d0400c81a31066034434785ff125901fe076810d03460654a1d811b04e616f496285fb06120c1c03f40d1819e002400e883301a100ee01d80d1a35e58ec34880c5ad9a019200ec057015a04340c080cf001220cc3f1824902a6007408582c905f2029c5a083d9070a09542d78e911ff6494c79e8a211375029e06780091066031400480cf1066154c9c38fa10dc603440538ce704ee141ca4a40a7a70e0f4413880a7125903464198553270e02d41f082710a863d2a00ec077003900ee35083630b9e039200ec019013a015c067800900762d04056801d01da1c741ac81530492043400c81a3030206543f180d11bce17042e189ff1d6610cc936820b12ae26544dc81cf219e0ebc13240d180ae033c004803b168202b400e80ed0e3a0d640a9810d0032068c0ca86b10d66233455c89fe80af0024067801900ae03445a681c9149e1732068c14b01a203ac312904b07223824578414b81a203ac312874d01a203ac31280cf0012015c9a980e1906621e439c87631002194432580e081d7015c00c8b89013a0064067800901d3293c07540e1ac76018407288d501c10346067800900ae00645af8a4f038902e6419855301720316347853b0e0e2aec37140b9910e0c549c38fa1079e0f4c371845304e200dc03285410d220b0205ac0e50cb6029e348806480af0024067801900ae027ea1d83b71249023658d86251641015e3a6801d0bc2006400e86a52366015c70481c680af07b45ca403b9066154c2058e3927e21a443479630803b033c0048833003221e439c842923de152c401853b2a4e46bcb1d86910c8e193c244849904de0a741358379069600dcaa181bd032d002600c809d0012056c0678019007604340d18181032a007442180570d4e19942df808d014e042c04f80ed000602e4631841301d1027e00480190346043402b86650b7e033c04f801c814f04342df81a30cca1a9c0ad830d014e03b400187250172318c2478b41023a102c98240a7821a16fc0d18665013f210c75b8eba811b16fc33286a702b606040ca81530ad612fc6908ebb0bde462c2be863d082603b4001809f0a2a14a429587250fd6254c12c8a8880af002406780190346060400e8057011a2d0421880c501431e3c08540938cea024a046c0570012056c0678019007604340d18195003a1d14046810b016a03b400180d10e4a046c1b188ab0b7a42fc2fc87e909ae31143b38f2713d619d4296408d80ae00240ad80cf003200ec086801d10861d142058e390cc61a4434780650ffa08043808a8f01da000c06882a10e4a1fa408d8577188a38da02bc0090302033c00e88430e8a09240a9805716820d64046810b05920f64a60978706620ccc08e80dd03ce030421f408d8012043402b8359003a033c12480190346210c44884ad1a6203b438d80a71199015e00e80cf0012054c3e9810d030200640a5810b05f2064c4218745107e015c05086e305be0ba404687ac829700740678009021a00640d18181108638e433181051cf21a8402b411f96ba06945a240e98b7e18f4074852b0ece2652074c5bf0295036e00c809d158d002600c809d001102d605a910e818b03a44218d31229e5be416888d512460312068c5cf11ce306c18a8ef50e6a0e9c09f80d104ba099c22893fa81a3064c49181d880131d3400e8009158d03163c1818e816b1cc43dd88e52a6a1b8c11181d51c4a1e1c1b58f1906f502860c985cf10860a343e9883f04ce0b7c046892d007e1a4434788d70c4102361eb89231d22192481b405790860a343e9883f0dc500965a28bc71635007600c809d02fe00740ad831f0032068c08686650b7e) (ReplayFast.packedGroup 6 0x65422f812b16820bec466836104c2097c12d8a9d134626fc0f782dd2186241444f412d81e20244072835f02b6004c08582c902fe02440768725021a054c17c8745032a04140968b41087a0d5410588cd153a371c1b089a3230904b604881a301da04340a9810520a202740a78195000e117c48883a902921a8413382b11b8e44ec1b0897f051204b20bfc091021a054c17c80070f821cc426e8c65013a08140e983550eea1dcc427824081e302440a780ad01ca068c08680130216001c07888e70c0203b402a8105013a04ac5a082fb1dc2170c2e0817f0a2504ae003839b080a111c53d83151b9e38448e68c7f2a7a09f208ec055015a056c009814f032a0ed48ab943905660a1c261897f12a903c6048814f015a03940ad81a3021a0c7c009810b0592054c17c811d01da015429b82b51cea170c2e0810501e22afc3598340823b02440a982f9021a02b40d1814f032a1dec47187cd09ba13a408285d3019a414408e82670d9e4aec1588fc1059a235c39d812b013641c45a0802b11723882095c0070892473208ec85706760f84291848081e3455c2f1897f1465039604881a302160394048810d020a41440be40e58122042c09581a3021a001c0bb80ed015a04740728b4105f601540a78865020a02740668ee10b86170427880f102ff033433c90c312fe17d45fa81e90d621d5c121834081e3239c2e7910b0122053c003817701da25dc2e180cd01ca2d0417d871d07360d3c2fb81950a26208400f880b12f62a740f4875d206612fc2ef83d717ea24b4078885902260bb40cc848d0f2e32f413384e50c5e2ffa08ec71d0122001c2df86650b22403c2478b41023a29ea095c091021a042c1648153025606840868105013a05fa0d0c091029e03b443282f90346065405680550e3a164406d8b41087a0d5410588cd12ee41a454e8a5a825702440858091021a068c063c10520a2027e39c812b0f9a13a447186cf2575024604f8007018e33ec04896b9018e027c0038cfb034106960038a7b062a069c09b813d197e06ec42c864f0c9a09a41368037027e137c45a41a1813e031c048809d000e316c0d088ed178a0f1423041a195de2c245c5838f17a505f639980070fb2321c0fe817c82ff033489d8dc707ae05fa0c9c73309ee150432f417fa1da079c33192051455031e04f8007018e10544c1417d90b20dd487641498b9e05f40a481fd10b105262e78007080a064c3ec817d123e216441f82ed05c6089c0a484791d8905f600384050cb61bc4496414b85320b02063c2c90122009204fc14b000e05fc20a809102fa031c0d2809e82ff0244b5c817d8296001c0bf8415012205f423781a5034105f60a5800702fe28340be81e7082a02440d281ab176a025414d41ab82fa001c0a5817f082a1ecc0d28007141a239c732841503ce58bc0b741a58f9a22920bec09102fe05f4237814b000e283492381f3034a068205ac2670169069e0038447239906969e793c702ee113c47c41a1978a2e520bfc17d0ec903960038405088e29ec18a8f0d1fb2473413b850501c905f6048809d1d1d039609e8137027e1b8c01b8a6300ca1cfc400859901c905ee574838f16050596003839b009d05762e7826701dd05662e780070f1a137442b86910d1e261429c414b812202740a592c91651052e048809d23bd03a6074812b110a099a096c3fb033904ae2e784dd0e72238c31d865706764c4c2a183e081df159432d813d006d03ae0038415061e34cc1ae8d6a81d3001c1d084150e7206e43c6854b0d22549cab2848881b703a4003840501b61e9c3f386e281d3001c20286910d1e298c032827105da07c428840db800e101449687a70582150c2a087f9063a1e448e640998132174c78682170a9e1e4204cc8e30e72324c46d84ef0131031e57b862b171d029647882b911d902460638007082e0244052861703c2036607488e701b2001c1cd893b0c021a6c06d870f0d26081c65e84e50b36182c25c853081d3239c003839b127636f4226831b156e040410388d711b2182480140db800e0e6c2d585b101b5038647380071276105418696cd06363c8c6de955b0ada1c3a06dccbd040d024604882c901b62eda048c00712760e840708f230d3a0242070ca51000d036e05284bb00ae0b2406d8629179a2bc206dcbcd16bd0366003893b0d161f2c361830b0e1e158414c40c79506001a052c0071506029205dc0bb0be1029605c80a481771d3c0638ac4814b027c05d80a50c02001a05dc0bb013d0346361878a8177477c05d40cf800e105446682f72ee60d1433181e72c5e556a05dc0a516ca2e645948ba701762c4417c80cf0b7616fc3618be2819f40545cc40bb96ca032c2df80a101762cfa050c0071276028472f40a5814a027a065c0070d162942052c0a511e2032c9d58b0a819723c40528e8f13522c4205cc417000d029e2df8fde814b001c0528941141902960038417014a1a2c05091df0d0d029600381b92ab5028634a8007082e24ec40481a0813f0154476408d859223ca02bc0071276181a00ecc4f0c610066186839723f500269c9840b061e068468d950502ca0d1a003c019000e002400e803b834604343f0810a803b006404e874d0013001c004810d003200ec0d140098032027400e800700121f8c067889100ae027c69d808c813f16fc35386650dca))))) (q (q (q (ReplayFast.packedGroup 6 0x33e06b809b003602b408680cf021a049406fc007021a042c09780db0452245c3a9833081b7250c73e880b1b52245436186632c4d035e003809b015a042c09791ab0136042c003812f021a3a0417f82fd119602b408686450be21f0c08640cf81da02b406780d681b3170c32285f481af001c085812f01ae001c097871d2c52042c74081951dc2170c2e0896d157e255a06bc82b07ea07ac8dd40cf800e02b4076871d025e042c46580b88197198c33680b481732afc46691ab1d02049a04dc09b16be006c5b0817b1e49028609b8d870aa5026e05096b70036026c0508f7b172902d62e786c30c5a16dcb1387110cb6250c0c140a18136006c05080b50f5e057a05ac8ef01560e3c73e8af310161c7419640a1800e2bec0038629174a0e3c99b409b80362b84314809181ae23b2047c229122d0236331838081131b0c2e7860e8037045400d40578cb2150c12e402f9d322bc200dc01b005e042c082811b02a63bac0c0808f10f200f2024c403016900ee4a188790e721f142db8f51232620dc1758065050606d456781c1101d00be00d82c91eb1006e003801b01660604097810b17ca293c00940298d02191200dc94305e60e6c07283c0801f04f410191c5050500263c8803703661242003c0070052002442187d312720bcc68f8c4112510026014801b005200bc0048007127210541d08c9d148211f468d800e8013002401d8088801f001c17989390fbe347c620800e805f00a43ef8029000e0e6c1798007127200bc68f8c40805f001c49c8cf88013001c01481d7063e00bc01d811b021a16f4014800703ae24e40398009011900be0868029000e075c18f8007073600ec08d85bd00520bcc49c87df1a3e31046b38497088e32f44668b411d9e0bec68d847d021500a6017803b0122001c014815315060244050402981220434017803b0236001c02480ed0a6a00a454180dd2152068a024c091000e00bc67d810b00ae056c08687450076046c392809b009224ec6d18b4105f61652024c6b7029e01240d1409b8122001c0178cfb021600ec08d810d0b7a2a0c0d2900f1681015e017800722b200ec0488363021a046c02b814702a5015e017800722b200ec0488363034604343a2811b029e33ec085817d00931994694402f8122053c02b80ed10ca02b438e803b023604342de80490026056c06c80910076046c08680ad00ae03b42de8007005e0e6c38e805512761bbc5a0809b019608e204dc03b023604342de8007073602b42ca82fb0216078406740498076024408d810d0b7a053c02b80ed10ca02b402a81950172068c1b1943b150a17e406d84d716823b84184830712ae04147f98aab009225fc4b6402f8122053c02b80ed0136056c42f801302a60154056803b02360654003845f1b9614dca1c83b504160a1c16e89fb137e270c658802f18c503660d1943b150a0172046c153011a042a04dc09100ae03b4056803b0236053c08685bd0172068c54280db0679015e04880ad0076046c0ca814f000e1dec02b81a301b2289c5a080df0026056c18f835f0c2604cc39e873b27d2026c06e84810fd650ec51a82611a0d037e0b280d980ae02440a9803b01430d8c08d81470219015e01d80910236001c49d8057021602841cd88e50dde08745a082fb0f9a184c099871b0e7a363c65e84e70f46164c2cc901d05250286048815300ae042c01d80b9011f0c7c046c11b05f241ac086403b800e028449c808f0076210c3e98c6b01b2037c04640d9954e001a047d1fd000d00ee05080df01b203a4046884b000e0bcc3ef89391a3e310401d88591255023600382f30fbe24e468f8c41011e350c497814505a63e5a01dc0a101d2001c17987df1272347c62080d9013a037c01d935701be399406c80a1000e0bcc49c85bf011a239c1cd812b092e06646a9972c811b16fc164808d01ae03ac5c4905115e103ae3d78b8b164a007c579403b81b200ea074c1d7000d03960d9844f0929037e05087c7000e0bcc49c84dd09d2347c2e98c4101be43cc4618fc11ca1037e6b7906510ad007e0668db10cea19e42f88dc703d628cc00f80df022d0366050801b8036001a05ac7910925028600380d9082a260c04880b5000e036420a80ad0142068c1d0814f0bee117c0868105013a03ac07280ed023a015407486a101e2173c92396cd11ce05bc0b08dfd07c10396048800701b20e8405a831f0142068c0a780ad06be04340758b41013a04140ad81950c020d6446685bf187a056412f825b0f1a1a84331897f033902d604880ad000e036420a80a103460e840a785f708be043407280ed00aa027407485cf01b603c418692472d9a239c18d8161016903c605680ed10ca054c29b8edd1f020e92074c5910cca5dca072c091021a001c06c80a1034605dc39c88e30f1a054c33180e909ba3194082809d0b7e174c102949f1682381c2f780e1821e3882050c00715060364048800712761aac18f80cb021a02842df862d01c201ca06cc00701ca2a0c0728007082e024408680d9000e180406c809101ca0c7c31684e901e200c432087cd1a3216fc6de86c90d960cec65d8c8b244601ca06cc0e5025a18b406c412d812203b4072815b0026042c0a7815305f21f52078c00712760822072c0f101220394085812d021a02440ad823f01da1c9400388e70e8a0d7c00981a3029e) (ReplayFast.packedGroup 6 0x16dc0ee86c32b0208445808aff08620896661822188d2198c389421181462cc48c08ae483bb007400d816792861b0cb1381670d1a214a0b3c9430d86589c1d982f1050503664298167265d0076012810d003a068c0858195025e0274108407b825e199c0ee401d804a068c085812f021a19dc00e879a80570364086401d804a007409781a3021a006c015807a80ff484c0a2402b90f220c4255807f20bd0076012812f0346043433b801d0302011c015401d821a068c097810b00360274110801d00f703546a0401d85e6068c0978677032a1f4c3a2801d02a60be4108807b05d108464489051172d01ee41887330b9e01ec1eb938d06621c1c0f3856f0ef101ee2e780a100f63e8436682670daa1e4443e82d4803b068c0978677032a1d14108811b06c616f483d82fd05fe4bc4049801c8443068c097867703b9012605091951006200424c854b04ee15042018048842320c42598733088e07bc0759599160e4c84128938c8413173c473902903de03acacc83a7271a14f427584cd097901ee05083e10a86150418e807a810b021443d847a840f0c540378219042a00dc4b98611027d08062238db683fb004c5f241f1824e042a0f7c31511ce40a418d8a3e800f001c11d41ed800e18da0f5c00706e504d60038134808f001c02340b7800e02da0f4c0070a11078e003977a83b3001c1bf41d7800e35ca0eac0070991074e00386e083a3001c6dd41cf800e0c620e6c00706250726003944c838f001ca8841c5800e109a0dec0070d4506ee00382ce8373001c25441b7800e55820d8c007289d06ae00384768353001c95241a7800e078a0d2c0072235021e00380868343001cabe419d800e52e20c4c0072a7d060e003949a82ff001c8ed417d800e29720bbc007035105be0038baa8277001c09d4139800e04e20b5c007165904be003812e82cb001c5ab415f800e2c520acc00715f505460038b688293001c5d24145800e2de2099c007084904b60038b9c8257001c5a14125800e042c216812e822f20ac508410f81420f3c01f879104ce15041f040f188523d3205dc00716ae2d0ca9f8150817310dc5324029901600a400640698f8e202c0068879263901260348036808306d4024401f960a3ffc570401b800e006c00f81e3000e007c056812f0036053c40f8041013316cc08640418082026400f83688133007c16480ad0036053c04c810a8083006c00f814f0082043408580ad000e04bc40f819501463a048d58be7247636a45a08181150e0344513811b02a616f417c88cd158a1d245e44099800e04bca1f8a2716810106003801f015a04bc00d814f103e0434085819501460a9c5f38917168206041eb8a2702a6010417c8617119a0c7c04c81e0808348ec40f89151d020a9c05c81890175007e003801b003e558400f8b5f1606006c5b29431168a03a45e6401f8eaa006c00f80ab0e061ecc110401f8036010402a88ef000e006c020801f071e1322020c01f01d201043a140e9800e0b2451383728083006c4788bcd0975007e00d84a52dd1006e078810f008203b400d801f03460434056811705920df4085810520a2173c09280e9024f001c2354125800e04bc08ec67714f9045e003812f03460654089cabd0235043e00f80d70591007e00f80f1800e01040c0801b034604bc085924f0219036600381a323ca04ba00fc0410036043404e801e8057004c48a401f821603c40a98105015a068c066801f000e04bc0d1867712320fd474080ad00560362078c10b000e04bc0d1867712320f5c1f28b4101d7111c12393e681d32d0477a84470e7e040206bc39b01ad026e1db8a7c8083001c02080ab01362c0c5b480bd01462cc204dc01b013a01041be801b01560b2404d80d7071e037e7bd8af281bb19dc192885081af0ef4309409b9612189404882c90156033c099809a819f1804164409b961202ac1648b05215203749f4404180360092014c8790955006e00d809b021608dc4a1801b05920df401486170fbe39f401e82f303c2032c07288e7250a0aaca6e8e111aee371465e401b8082006c04d80ad0052037c0f040cb85e600f44a1839b01ca092c047c8e70432085475f8dbd0ba64c8a00dc0410136006c01480ad01da1c74086808f0bb62332047c0070082026c00d80ad01da0434085812f020a03340478dd30301023e38e8e871cf9010604d801b015a00a402087ab02160be40a982fb16820bdc06580070c2e04bc0f088e7011e250c2238e7d007a0bcc1cd8d8f02d603946e28ebe8197202c3a98e7d0302001c086812f1b720412020c10b0082001c07680cb021a17940978c4d064e246a065c00705fa0bfc08685e9025e20ac3ab864507ee0ce2020c10b0082001c465810d025e078406585f280830cac19491b88053006c04d80ed021a042c05680cf06fa0b240148ee10b7616f42df811b0c5a239c30f830b01121384272810501ee00dc1c590f5089a0602014c00701da1c74086812f032a232c17d82fd05fe0c8c19280d7005220ac3af84c112a225844e69257008208dc003828505062d041a7837d08be250c2238e7d007a0bcc1018393084e12542b3819902260374814969f11a23afc2cc86588053001c076871d025e00a43a885f080531d7c01485ee81af001c19182ff05fa1c74086812f0eba035c322882b0a25035e0038e81025d)) (q (ReplayFast.packedGroup 6 0x7845e2404180f60b24223837d0082239c0f795991c221b2427585d31b5e182a048c1eb00f5008e09e830a804300840118caa811b100427b8f0d04b901eeb738bd300cd01be03783c9006d017e02f8271107a087c0c54067800e2c444d4806711e101ae4b78979134225940d6922c80cf001c25d4041800e01045868475083d014e2e783b08083001c020838f15ee083c579404180822f4c2e44041800e5b5a00ec44703de173cacc853d0e6a0102003c01d000e0da400e80ab000f007400382c918b6035a003c01d05920df40358007021604141c5818105e6006c02987d31cfa250c42981c5036a32f405f8496800f01ac05b8067003a0df416480ab05e6250c029807b02be39f40bd880b10a6071400381b5011a32f2033c067016e2c145708623012102de035801d0156250c17982c906fa006c02981eb00f7111c14b406b80ce01ac097810b0346046c082943b021a033470a406b803a019c0358b0d00f62c2c3e98b05161255040af817902f619dc715407b976a3822035c067003a0e3c0358aeb15de1ab400e838f144a05643a2817b01ba0f72035c01d071e019c5da80de80cf0074033807b021608dc00e806b059101ee033801d059202ac035c01b0b6e18b473e813d01961dbc28b4067803a019c085801b020a0e2c0c080b700f602f404e80cd00d501ee03381a3003601ec05bc01d0592042c082838b0302068c0978197091642f40864067803a0324033815f16122b8423a80b70d4e05ec3cc925680cf032400e8891071e0564512809d00ce05ea064c01b003a0b2405581970b9e0df417981990fa604f407f83a701f2050407b84cb008214f465e80370192086476287710502229c7bb4199842a1e220a0c0f9074e20c4a6e81410a96200c2d6832e81ff173c16488e701fe099c30a4197888e08220a0c83129ba22fa09ec4e109ca32f4acc40ff81562adc16440db8cce2d72053c8530281012658c94591b4d01062708fee803f029c5818b4516360be47298e75086e072c98d401d803a01247ac812f0216041408686ff0235007600f801d00821b2c018400b88a6002a020c8a90035007e024801f025e010411481de80d7495c097401f9eb20104024801f00d62c3200fc0db0082007c013cb0104722c0a00fc01d004e010400f804901fe18b4091813d0cda16fc7368a250b122b8a09ec3ef09f1048e18a88e70c3e03e42298ce90ba503fe0e48b450b7e39b45734027804e2c0c0208240804f007400d8041003e012401380a382ca05447348158804f009c33685bf1cda11fa013cb4515d20fbc1188b4511e20fbc57480a316c60eec51c83a91122009c15893691af2369c5f291410ce20b2c68a8971132225d44e281290d760adc32181112585009e31687d10b6e00dc6de802709ca169c04084cb114e15242cd40a38c5a1f442db8733106234e4a6e93b5100222fc01b858f047a147a035c14916c243ac5a7406780d6495a020c01d003e0124033801b0082250c0298e7d05e64e3442981b5092e124c1cd842b0339019e00e801f009202f43368a468083019c316894300a60bcc01e81ed036a4c2c020401f824a036c00f80492b02028c92c8b028147028c00f80ff0091007e00f801d02462c0c9098b05017706cc4a185b70175048e00f801d0036048c0518943036616dc05d813d106239f20c4c8530fa618843998d42824706cc4a18b310b6e048c05dc6cb1e09007e09280bb003e08ea09ec12b05f604f200fc0bb003e089c05dc0bb01b708840af40bb803a02ec33182112b6e036c58140bb81763d6209ec149028a0544a55816e8177007400d804900ce02ec0af8aff160627d458040bb80360074033862d0092006c05d80ff82562cc433681e28177028c17d87d10b6e05240b2818902a20f642df968908d20b5c0cc871118c605bc41894dd0df5019e31685b712864a0438781b51b7a214c17583b28093007400d80490336042c05d80d101fe019c08d8181020a020c09e8eeb02a60c5415091c50506059e09e86c70f761cc4037845511a21b8c25c8ddb03ea30ea0a5c21b1ef1019e87987bb0e6216dc0a5816700cd052e468857b032d019e87981fd006e019c7e0883110a621140a541fda6e61b14308821704b9065e468850d0dc5059e151828281ff03440b381b30d8e112c09e800f032e0c7418a80fe82cf250c3dd90f303fa06d40b341fd92861eec87980d502cf214c45d88bd0b6a303206ac9430d1a100c0e083b88093007400d80bb033604bc0ca810b01da0434024818101aa046c2de858902a607f418a87331062028420c921b054200dc8e2919505061b8c03740d5833604bc0248181021602ec00e801b047e07f2024c19b01da042c05d801d00360124001810d02ce046c024815b01aa1d1411ac1050b7a1c9463191531caa1fa417e82ff0ab6127431841dd922a1fa433187da8337066c581823503362c0c0ee8241960208e67348ae083373d640cd822182a246040ac419b8036007405d82390336460457383ef19be02d20cdcb4507de1b0c2db862d044210dc0cd8b1a8443088448c423f81421ccc36185cf0abe196a11cc1dd1eb101263998831014210643c88049232a5374371806f0d12064e0c982828177049405d8239047701fc0a84239844e007a11ad2131609089e0518a68817722440ee82270176057a113c01d0c5a) (q (ReplayFast.packedGroup 6 0x1f1418683950d6a239439c90570af600cc27180390b9500be66680008057501c000402587d2246a00ac01500d6028a00ac02b005e0094035801501560f7c477925908c902ae5e98b3e805f009403580b700d602ac7ba8025005e02e405883df012249646f18cc314722c6c5b18e470ce60c042bf8c62816301ac05840b980022cbc58c8b45060216fc6318d3b16a102de59d8b4f07be49645b040ab805e23bc47887ab00eb000430b830d03fe0e5c8a796f90a7e02740b692b1119e23540f082751d12040430f885b00e900960f28f5901560094361806b11e23dd431685b7016202cc1ef82248167299c5a240b1965e2cc47348ae4815723bc3d5806b005e000404881ff072e453cb7c91d503521de41eb81611232198c32440919a76000203fc0010a86167a03dc00103fe43a2030c00112860e5403081b50d1a31e40e08cbc80d723bc07d800113f200ba02dc0310f6212ea02cc169000101264fc8000808300041d086c32c4e39f434e828280635acc5b04027804e02d43468d86805f00c40178b5e80633c94015cb611d322bca013c5cf11ce18b430f830b0112537427284e12aa203da010c0010ad2250c1ca80e5003f202c00694dd11810076a2594f080372e2c8729662802315042cd4007864200060008011021608dc00e801b003e006c3a2801100020604085812f000e1dec0a9824914c9007e0038011023600845a0810d03c216f400f401d800200440c0810b025e001c3bd801d02a6006c3a280b8804300440f840178cee068a008c0110002009a008c01102a20004055801700fd007e18a88e510aa08743c98f1909a6016a00bc01d0022006c00380310121004602080170056004400080ab00361d14003877b1b4e2f948a3882500920084336801e809300043a6402180420fbc2768437121218740aa85e70d05010600388e30056004400080ab00361cc43df84e90f4a081470980310091005e00080ab002d00ae00e800101650076003801b0e624fba008c001168a4604573400780020074097810b030208a40038153049231240824007803a00040c0810b06ae007400381a7021600440868127168200ac08d8041003a0044076810b000204340938b41000e053c432812f030208a492c81a7032a245c8a3923b10161c6444b889508321cccae7852320ce2b7c26c86bf0b09010600e812f000206040768007029e05c408d8865234608a408581951e0e48ec4b689fb0ece09cc3948c8080570c54086812f000208a40c0810b000e245c6d390eb0e32198c36185cf0056150c32c402b8e661b0c029815d04ba41bc0fb8fae803b0004055807a802f001c02c401597a62d4a008c011025e0004114802a8023000405580248003006c00a800118b60b22000c0070022053c0858195025e005400d87450e62005c05b83a9003a046c35b810d0dea056c020815305f23a04000404180221adc05f401d8022005c00d801500820072000c7e30cda16fc3bd8da9104a209c4b8895d119a10744cb918b0c7a1ea4253817500021cba020c8e30e6204bc3df862d09d2342c08693470f4a19b42e98e9d0cc1005e0088041003a00540038017016e056c0a7810b144e054c09782f9021a3a0408d86d9032a117c08281e1019a039c05886c10d7e186403540b19d5e19fc2214041803a034400a40178036005400e80b701624e3400b841901e21e440c981da802f02c49c6883d21660a0c00b4015800e00440a7810b032a04bc0d380ed021a005408d85bd024e2d0402086f50d6e19b40ad8da9039a1ccc4058825104e0fdc31e80bf150e148c0a989e72b9e0be42bb903d0a5d02c63448733107614ec20c84ae808300440038015034e0104008815b000e04bc38c810d0236053c07688650e8a08d408540418022042c00381271682069c020801c811b1a24046404180820a0c046938d00ca005e0da813702e63e848ee8017016200fc037408d907603d202fc6c30e66014c031865f107a150c2a08791011900560038011029e03b405b810d034e1d1400e810b025e18b402f80c702a6005438c8da8818f16fc09782f91d0223343938729025e19b42df8195039a36a41fa88250d0a25b44ec8526802b004400381a70e66111c77a85d31f8a3c348ca956b0806005205fc12f0cda07341eb929927cd017e0038011029e219409785cf0d86017c38c815b0e4a077202fc05300be13d432f405f8b9e014c200805e80a7173c361828300a6108205bc0110249010641e84b2803b00440d1812f021a19dc00e801b0e8a042c05b804102a60be417440b7803a006c0088119025e042c00388e30f82043439881a321de13a426e8c6517aa086c0638719111653347ca80830dba215c2e895ab07c101060978a27085900760088007029e006c3a281a3021604bc00e811b06c6043433b8d28803b004400d81a3021604bc0868677020a027474d8b410082054c828801c80830044097810b034619dc00380cd05f224641fa8e81029e03b400d8745032a48ec4b689d90a4e17d42e084c680230044164804118b6006a008cf590082006c008803191c600c427486cb258d02460f481d88023001c05b802505920df40488bb5008223b43d58011094902de01280e90081024602080cf0049019e473862d027a182a020d6e70082019c3d896ea8047239c31680228083024403387b10082) (ReplayFast.packedGroup 6 0x13ec78781870432142c0408c511e52078438b83e103a6021c36d89f5023d00e60008015003a01dc00d8039279e4f1c0c88459058a0874047837d009e35a423981e7012a115a01cc1d107220752015c6890d8a14cc22a401d8002006c00e802b0622035c052402b8056007600a801d007200040ff837d0fb2260c05d92ef23aa3d242dc93a90e6a501426780af00f6202c2b390971b5201f201cc01d0036007c00a401d8036007401c81490356074a01cc001003a00e4b7c80c1229e4ea40ff801b002a0df426791d503c201ec2b3909711da063c92b8464803b000401c81ff061a007400a837d11ce0c6c8ea8dbd00cd00e600d805503aa3be40db401d800200744c68039003602740524039803a00ae00d8001279e006406580390f9a06941eb84710186079c48b81bc803b006c00a837d003a02ec079801f000207fc3ec89830b724ea446a9405099e01ec40585670ae63e540c7401f83720e240ea401d8002006c00e914f07ae4ea404e84cf00f6202c48b8134803b006c02a81b11dee075200dc01d003601dc00a401b803a006c00a801f0176033c0348f8d00d5007e00d80cf005600541be8179010621e400f4083802a007407980bb023a3d2200fc00105e61f1c8e793a90106007c27190570f4608b479a401f80020bcc3e391cf27521ce400f80b31f163bcc280822d117e0d34a8f8d86816700049d480c71e69020e00082f30f8e473c9d48739019e50440a58c1d0b062a6c01b8065035e327404184e31006134445b85208107147c45b8c708057006c08a8001002a007405d801b019e0df400f85d30f8e238c27483b7001a3d2401588d7159625a427f8eef0106215c0c28d2f07ae1b4a041cda904cd00ae00080151e9213a405d80cf06fa007c2e982f30f8e238c0158083016606449898185136e08cc632865d2562502411692368107000417980830af64dcc9a7940529d608b428d402b8ba600ac42b40bb82d60e240ac402b876e13a4006802b016636a436740b3a1e63f42015c3b7001a36a4366401f8002085c242401d803602ac00d8c730001006e00a801f00ee007c00a801d0002006c186801f002a0df4059804b0de61eac3d785b7011e00ac8a78d3b03fe5be446781831d1253140b680651672086417788471e1e223a059c00100360c3400f801506fa239c05987d30056453c0ff96f925de09d41d38183035205b410c8a2300ca0b4427d8c1c8167005400f804b0176007c00d80c511da0054059839115ca27d457440c5802a012c47688e70c2e0c2c01384d3190611ca05dc7af011f2bc41c88b4c80972bcc1c88b4e8037007c00a801b003b05941c881588037000400f8139061a00541be801d176a23b400d802b229e07fcb7c88cf0306012ca62401d8002007c09c88e7003a453cb7c82750306012e0b6821902660bbc0c4401d802a04841c880df15dd006e00d87af0039007e000801f029200540ac89f9025a1ebc1c4816b05e604ac0be837d0176250c0728e7d007a202c42e94dd02de05fc0a88629009605140e3808f1f8e1adc26b869d00ca1534631836106120c1c12d86d10cf5023e38e80c50d7e303c04740c58e3a17e426c84d7011f23343ac87e906120c1c115404b80020c3431688e7011e0c6c0258c8c8177000400f814913f204b43d781e911d900b6362880e803f000401689f9003e00540f080bb1c12538a05dcaf307122c92030c001275259ecb35845d05a6302a016c01f005a018400089f905e600840f080bb1c1236a45af40bb9b522d82030c02d000200541be89f905e6008463b80011cfa02fc4a180410ace3e3452083c31979010603080c4803f0004016801513f203340208f4905e6250c2db80bb003e36a2020c02d12860102062c00127520312066c001005a00541be830d11ce0bcc4a1807f81ca0c6c07880638002012c42d402d800200b40668bb501ed00b600080cd005a27e45da801500c61a9c33380fb01be28ec0848e6680c72ed48d9402d800203345da89f92366000406689f9002a0df45da807f01f214ec03187df05e620d4074802d119e161c6728a9b049500b607e802d01a503ee5b88b6f1b2e2baa03fc001019a27e400a837d176a01fc07cc00d14fa35049aa944a80ff00049d489f9017e05e418680f90a86150421184f3197a145c52088b701a6233c0eb807e81a70004186831b01fa034c2e540f980024ea405f80f9031e121a07cc001061a075a066c001019a027407bc9f901eb0e7c00040f396420e2457740dd8fa23dc2066c09d00020c34473831b01e227e417987df01ba03348d98a7d01e603a2078c00111ce28fc2e540e98b5a21ec45f40df95e62bc47358ae881bb000409e87df13f20c34473831b0b9e099c30a80f9006e16b400880dd0b260cfc53e40dd8002004417988bf0b3605fc2b3853d0a725a44aa1401190f6004206dc8cd075a123a06bc98d0001033e00087bb0e6216e2012c6730049033633680da819700041cb804e81931fdc00040398f9a00e203fc00107424ea41a2807f03e6031e0fd839c817f000437181f323a902e600087311f3d005600a8000816f0a0c1ed82ef10f21ce42148803100202c454d853b1de601944688130816343cc9d980368157000410e8397052901ae000803d037e59aa00ac015062223c2019c0330f8a003448b83d70073229400040338002)))) (q (q (ReplayFast.packedGroup 6 0x24005810d0b7e2d040d18667015a1c7406d89188023004400e806f016603144a1808105e604840c28f6f036a02fc3c8802d0fbe39f46b6818b0cb21a240a2402380de02cc062894301a64f9c071816102550076004801d06b2043407680ad0e3a09cc00e80110d86250c01e96270d12018200ec01101a602fc0118e7d003a01042b38029156e01e403e402981a602fc0168658803b39f406981410505004600a8009001602b407681a30022043433b8abd0236007453e4011801203b44488b410022054c1ac8009001600540d1810d0cee02b438e8105013a00a4466914b1a8238d43b4803900a21d4454e89f70bea082c07083368073002400580ad1c6a0062014c0090016005433b80ad0e3a14dcb1488cd00322fd454e90df12e90066004800b002a02b48a58769150d004600480150016068c086867701da02b4089800b019a04f4473831b04ce03c42d6801114f900560048194801704bc004c00b01460054004800b144e057c0ec400b801600a400a400b803200240af803911e2002c04787b308ad00e600c800902be005451380a48033005400c802981ee0024000815f158d006600c800902be02ac5634019802a002451380bd0166057c03580190cda16fc00a83a911e203cc35386e70126495c92c81571229006600a80b3001201ac01489150012005451380bd02be19dc07988f08013002400a801902b203dc0b28e6902a10066004800b003200e4232804b007e495c56380c1027100fe01c804b007e0022025c05b001500fe07588f0807300fc004808700161eac00a80c500aa031c0b780c1097e013401c85bf0be500e60268009002a05cc01c801900ee002c3d58ae91ffe24545ac880b107e012a026c009002a03140438055018e05cc01c801900ee00fc00587ab0cc619b45748fff16b218b40258737107e17546de80d880970024043800b0f5601540b784cb0b6e005406280c7012205b4aa18853014e216c1778a4d111e211a01fc009009600e400a8091010e006400587ab018a16dc02a80c702c200fc074804d06a60a0c447819e809b006405a804c80ab002c3d58015018602ec053404b82e6005201cc09d00322b1a018c1b501a9006e39a80dc8033017c004c01b00120064478401b80165af43d78030801b018c01b4009801601541798081002a02cc025801b0f560024006803912863d440c287910b32164c6d48915017e0cfa01cc00b009600e400d40098016015400a8009013a021407a404b801604b43d781488033002c04787af0095002e00c800b002a0314477837d02f623bc005805f009601dc03a80a100b2002a03ac00b00ee1f4c03a88ec81d7017c03b8139002a061c0b0837d010e05ac07d804b02e603ac050c47301420a2c12740eb8a7605f42d4807c80bf03dc00a401f80be0314043816903ea20ec85986e3020204dc08a817d007e007a02fc6330dc6088c09940538e66031402f8053018609c4a31906e81bf0314371813304f2084c06f80f70202116a06fc7331076161a050cb4f16a20a2c5a94085802a02cc4eb8176809f028400e804f27ce040a005c00b0033056477c81508013250c09280b301020022007c44b001d002e00c800a80cf1ce40628083042e5aba00fc0ef00fa339c29d814a8033057c476400b8de60064a4e88ed002a01ec4738dcf018a002c01b8063013900663798019001a005405e8da9002a00644778081016603142e78067003e239c22386df01c6060c33182070275019e00a800d00ce24542e78015017a020405980c50cc619dc079894302421b0c03482031ede06d432d803702c214cc0a24067810202cc4738447040203ac6e78e11024e09f2004c0df05e600240da8d870109006600a8067017a03f46d4801900290496224827702f103f600a80bd101623b431491151cfa027200cc01d0031019e04080b3018a019c473800b024a07bc22380fd2b324f9c2e98dcf0c5e050c2b7815c8033007c4774001803200020c7c5630001062e3be800083130d1c0004187a29e00020c2ca410001060e58e800082ff2f0c000417d9da600020bdd1fb0001022e045800082f3367c0004177890e00020bac983000105ce33e800082e30aec000416f954a00020b6d51f000105ae8ea800082d312b4000415f862200020aad48d0001052e9cd8000828b14e400041418d3a000209cd6f9000104d615f800082672a8c00041319eca0002003c00707f104ae50b8000824f59e40004125ac660002090d66b0001047e788800082334cd40004115aa0a0002087d3c70001042e9d4800082134f3c0004101a556000207fce89000103f6930800081f74ab400040f9a552000207bcd83000103a6750800081bf327400040d3872a0002066c30d0001031e1a58000818b0c3c00040c3880e000205dc409000102ce1ff8000815f1044000409583f60002043c1ff0001020e0f9800081030e84000407b872e0002027c001009e1b8c769406f80020c3cb2880a1009e0a0c371807d00de14ec2e240698d861ee2027c0010142013a033c00103e60b9a01cc03914f9013e13c8fa10e824aac41a85868073512c3d781a0803b00042e783ff061e043a00dcb610f5e2d7a00ac001002a007403b8039229e5be40b68133054a0064025816106fa07fc8ea830d1d1206a400d81770c061f6403d873316723b1412984bf0a1e) (ReplayFast.packedGroup 6 0x56a00cc00700160034004810d015a207c06885b280270034004800b0022004c06b8019088a007a00cc00d0012002c00980d703022d041ef8011122d004e0058009002600442224017801a002415081088027002c00680090022032c0a9809f0236004c03386e3021a245433180570d42051a009c009001a003c00580cb02a6027c08d810501ce02b45a08359021a057c2de88cd218217f488089df008a0062008c00700160034004880b103e05a4056400f8ef600360098003000e002c00480ed02b6217c3928719021a00340078181002224543f48b410cc619dc3368523034601a401188cb04e5004e00987330fb200bc0bf880b0996002c00480130e660434006800f030224546f186770cda2d040d180df00a6040c6e0400d80160024009800f0302005c00e8de316820024005810d00f6021c09c81350fb203e407d80c102c2233c399800d03c2373c23192570055007600180090016004c02c8718802f002400580130346043433b8e57030d004e0018009034d003e00780130006002400587190889004e0018009034e1ccc00480810269003e0018009001e03b40d3810d002e046c2de801302b6007407b8b40803b002c003872510ca4e42009c0030012069c009800e802f18b43618131010e1f6404080ff02aa0222009c08d021605d2007c0090346003c001800b00121c64012400f801600240d1810d0cee24540048003034e1ccc405802e800f000c004814e8007002c004810d000600a400340038016002400780030f7602e400e8283002e06043988ddb00ca009c0148013122e378c1eb8b41026e00840b3811f06a6022a014c091001d009e0078001000500760058009002e060402380130131005e00180cf001f00240058015003a005c0a9800f021a2244013811b1476039c5cb402780160024086800f0cda24540048003076e06ea00ec15f0005005e00b80090006293c0dd4017801e002c0048444801f002400a802702360414007815301ce005c03b81810006057c08685bd145e0074056802d24722d04037815b063e23341828303005221c44a887e9094217f2016c009003a16dc00187c5101606ec21480b107b601bc36382ef016d003e00b800e8053002c00a8ccf1e0e025c54340278006034400ec00b0012068c00b80270301005e00b8003007601ac01e8e7d015e43cc6bb8202802f0024086801702a604143eb800b0012000c08681a30cee026a00bc00b0066000a007c0ab000700240058003021a00b4003c0131b51000e00480ed002e046c00e810d0b7a003c0c0802902b6004c00180070047002400580150e4a060408680c50752054c48a8c630cfe1a0418189170fd60f5c1f88255150e07e422d4007800e05cc00e4021820203a409b81610232019200dc009004a068a007c009002e007400380210026002401281a30012008c0a980b3021a031408d87d1020a003c0f080e70062392442980c90d42006c157825c80430074059804f000d005e0058009000e03b400e809102b6004c392810d122a008400b401d801200740c08b41002200b60488006804b00240058d41021900760248007801600540048007030202b4012811b005a1adc086866d01da00741d4871d24b236a41f883f3105225741398997231602a41a88128805b002400580ed015a001c0128181003a00a40ad8013000600d408d810d0b7a031438e810503c228bc85f803915120ac401b802d122a1fa437186630a46020c22a891702c20f5c06340398012002c086803914fa00fe00580150cfe1a044b54039801600240c08ccf015900de00582b1005a077201ac009023604342de871d28760172014c00900de011a012c009004a00a400e800701da2244004800b002a04141d48181015a1c7408685bf0cda00340a98077049200d435e86bb006e00e429b820d122a20ac414875112da041c47d40398016005433680371512045c6d44037ac6a002a01ac00b002a19b42df8915105620a44668a210606010c783918b138a19144ae91350be6265c088812900da01c2006c62d018a239c03d81231b9e0032012c009004a00a6004800b000e06040d18027821a011c08e4025803a03b4056871d0043002400586c30b9e01bc0ad80130006077200ec009168203b4056871d021a00940a9801d2aae046a00ec0070042007400480350169009600480ad000e0084086801d03022d04008802503c2009c3508009005200d633181ce80531f7c2db807b017e03341e486590cb6150c0b08079005200dc10c93b506ee361c0b1812a805301ec0c683710ded009e0058009002a046c076871d1bc6330c41588290d0209cc543912506120c1c01a40258012001c010801d03022d0401380108043002c004810d030227d45a0401d8012001c0c08b41008e0046004800b0026378a003c011000e007400480b3018a250c0908185036a0414223879102a604340109443023500863648081128639f442d9627096a03fa00ec009002a002c008810d0b7e19b45a08007128603b4056808105e6007408d86b700520084072803d03c253743b588df06120c1c4ab8045123600941f3896c803b0024086801d005300242df80ad0e3a01ca00ec2f30102250c06688e700fd001e00580150012004422f80ad0346199c353801d075204346a08e3524b220ac003814d23150076004801101da)) (q (ReplayFast.packedGroup 3 0x27741588263000a34840e1875f0bbe131200cc0110012005c5a08025034600340018013010202cc06280bf02e202540418189050604fc0b0873b0c22138c095818f045d005e009800b002a00440038009003a000c18f80ad06be4e4448a84810aa2529c3b48c3d07d22a1c1308a9d0219000600680010022002c00484450022002c003801d001a002400c801f003602b408780170d8a245424086630a4601e422a401f8006004c008801d0012002c00c831f06be173c00b86cd03b9006600480110016111400c800100190066009800916820c7c08680190006004c0048007001600741af811b0b7a4e4200ec0130012) (q (ReplayFast.packedGroup 2 0x5c0c0835f00023e441f983f1122a043433f8a871312054c0028de316820314416811b0b7a348433b93c51136311c2ab85790fd9005e00280d70019001600480130006002c00a801d0022001c000815306be02b418f80171682031400c8181122a12042a88ccf294e30f41eb83f304aa25c4028845b137a) (ReplayFast.packedGroup 1 0x90022002c222801d0016003c00480070022005c0c08f9107e22454086803f140600143a287b5001a000c0098009000e002c00a801d0022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473924 : (runProg 6 (evenMask 217) (s2473924,get4 s2473924 0) p2473924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h58 h59 h61 h63 h64 h76 h84 h100 h106 h122 h125 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u145 := (R Z3479 u207 207)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473924 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2747 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3793,Z889,Z889⟩,Z1509,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),Z2839,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z3959,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1625,Z2348⟩,⟨⟨(R Z525 u76 76),Z3096,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R u57 Z1229 57),Z4050,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1832 100),Z2472⟩,⟨⟨(R u7 Z701 7),Z3412,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1378,Z4135,Z1378,Z1378⟩,(R u7 Z1976 7),Z2604⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2765,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3901,Z937,Z937⟩,Z1529,Z2230⟩,⟨⟨(R u1 Z376 1),(R (R Z2884 u64 64) u184 184),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z584,Z3199,Z584,Z584⟩,⟨Z1269,Z4069,Z1269,Z1269⟩,(R u100 Z1851 100),(R u57 Z2496 57)⟩,⟨⟨Z751,Z3472,Z751,Z751⟩,⟨(R u84 Z1412 84),Z4154,(R u84 Z1412 84),(R u84 Z1412 84)⟩,Z2025,Z2642⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z2788,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z991 84),Z3921,(R u84 Z991 84),(R u84 Z991 84)⟩,(R u63 Z1550 63),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z421,Z2909,Z421,Z421⟩,⟨(R u71 Z1139 71),Z3997,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1701,(R u63 Z2401 63)⟩,⟨⟨(R Z627 u69 69),Z3309,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4087,Z1307,Z1307⟩,Z1892,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z795 1),Z3546,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,(R u57 Z2072 57),(R u84 Z2677 84)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u63 Z2808 63),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z3939,Z1022,Z1022⟩,Z1598,(R Z2328 u125 125)⟩,⟨⟨Z478,(R u121 Z3029 121),Z478,Z478⟩,⟨(R u84 Z1190 84),(R Z4016 u76 76),(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u100 Z1774 100),Z2448⟩,⟨⟨(R u70 Z664 70),Z3351,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1351,(R Z4117 u106 106),Z1351,Z1351⟩,(R u70 Z1935 70),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z835 65),Z3644,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1486,Z2124,(R u100 (R u84 Z2693 84) 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2752 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z3800,Z911,Z911⟩,Z1513,Z2214⟩,⟨⟨Z315,(R Z2854 u127 127),Z315,Z315⟩,⟨(R u6 Z1063 6),Z3963,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1630,Z2357⟩,⟨⟨Z533,(R Z3101 u122 122),Z533,Z533⟩,⟨(R u57 Z1235 57),Z4055,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1837 100),Z2477⟩,⟨⟨(R u71 Z721 71),Z3422,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1385,Z4140,Z1385,Z1385⟩,(R u71 Z1991 71),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2770,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z978 84),Z3907,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1533,Z2239⟩,⟨⟨(R u1 Z385 1),Z2888,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z3983,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1661 u161 161),Z2386⟩,⟨⟨(R Z601 u5 5),(R (R Z3206 u122 122) u125 125),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z4073,Z1275,Z1275⟩,Z1866,(R u57 Z2503 57)⟩,⟨⟨Z760,Z3495,Z760,Z760⟩,⟨Z1428,Z4159,Z1428,Z1428⟩,Z2040,Z2646⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2793,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z998 84),Z3925,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1562,Z2306⟩,⟨⟨Z433,(R u57 Z2927 57),Z433,Z433⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1720 100),Z2413⟩,⟨⟨(R u6 Z635 6),(R Z3313 u127 127),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1319 u122 122),Z4093,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1903 u69 69),Z2545⟩,⟨⟨(R u1 Z806 1),Z3557,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,(R u57 Z2080 57),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u63 Z2814 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,(R Z3943 u76 76),Z1032,Z1032⟩,(R (R Z1610 u64 64) u160 160),Z2333⟩,⟨⟨Z490,(R Z3050 u127 127),Z490,Z490⟩,⟨(R u84 Z1196 84),(R (R Z4021 u76 76) u106 106),(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u100 Z1780 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3372,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1359,(R Z4121 u106 106),Z1359,Z1359⟩,(R u70 Z1944 70),Z2574⟩,⟨⟨Z854,Z3663,Z854,Z854⟩,Z1491,Z2132,(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z921 u20 20),Z3823,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1518,Z2220⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2859,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z3967,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2365⟩,⟨⟨Z540,Z3158,Z540,Z540⟩,⟨(R u121 Z1251 121),Z4059,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1841 100),Z2483⟩,⟨⟨(R u71 Z729 71),Z3441,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1394,Z4144,Z1394,Z1394⟩,(R u71 Z1999 71),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z982 84),Z3911,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u63 Z1538 63),(R u100 Z2257 100)⟩,⟨⟨(R u65 Z402 65),Z2893,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z3987,Z1110,Z1110⟩,(R u65 Z1676 65),(R u63 Z2390 63)⟩,⟨⟨Z610,Z3301,Z610,Z610⟩,⟨(R (R Z1291 u58 58) u154 154),(R Z4079 u106 106),(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1879,(R u121 Z2516 121)⟩,⟨⟨Z769,Z3501,Z769,Z769⟩,⟨(R (R Z1450 u61 61) u157 157),Z4165,(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩,(R u100 Z2048 100),Z2652⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2800,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z1002 84),Z3929,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1571,Z2313⟩,⟨⟨Z442,(R u121 Z2937 121),Z442,Z442⟩,⟨(R u71 Z1155 71),Z4005,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1744 u106 106),(R Z2429 u127 127)⟩,⟨⟨(R u6 Z644 6),Z3318,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1324,Z4097,Z1324,Z1324⟩,(R u6 Z1914 6),Z2553⟩,⟨⟨(R Z814 u145 145),Z3583,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1478 u125 125),(R u121 Z2104 121),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u63 Z2820 63),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z3949,Z1039,Z1039⟩,Z1615,Z2337⟩,⟨⟨Z500,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z500,Z500⟩,⟨Z1204,(R Z4025 u76 76),Z1204,Z1204⟩,Z1789,Z2463⟩,⟨⟨(R u70 Z679 70),Z3378,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1369,Z4126,Z1369,Z1369⟩,(R u70 Z1950 70),(R Z2588 u122 122)⟩,⟨⟨(R u84 Z872 84),Z3670,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1496,(R (R Z2141 u58 58) u170 170),(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z929 84),Z3896,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1523,Z2224⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2878,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z3971,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1640,(R Z2377 u106 106)⟩,⟨⟨(R Z552 u140 140),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u121 Z1258 121),Z4064,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1847 100),Z2487⟩,⟨⟨Z739,Z3447,Z739,Z739⟩,⟨Z1405,Z4149,Z1405,Z1405⟩,(R u71 Z2004 71),Z2636⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2784,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z986 84),(R Z3917 u106 106),(R u84 Z986 84),(R u84 Z986 84)⟩,(R u63 Z1543 63),Z2283⟩,⟨⟨(R u65 Z409 65),Z2903,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1122 7),(R Z3993 u106 106),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1684 65),Z2395⟩,⟨⟨Z618,Z3305,Z618,Z618⟩,⟨(R (R Z1295 u58 58) u154 154),Z4083,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1884,(R u121 Z2525 121)⟩,⟨⟨(R Z787 u76 76),Z3521,(R Z787 u76 76),(R Z787 u76 76)⟩,(R (R Z1454 u61 61) u157 157),Z2061,(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2804,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1008,Z3933,Z1008,Z1008⟩,(R Z1584 u127 127),(R Z2323 u125 125)⟩,⟨⟨(R (R Z471 u76 76) u106 106),(R u121 Z2944 121),(R (R Z471 u76 76) u106 106),(R (R Z471 u76 76) u106 106)⟩,⟨Z1172,Z4009,Z1172,Z1172⟩,Z1763,Z2435⟩,⟨⟨(R u6 Z651 6),Z3323,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1346 u59 59) u155 155),(R Z4113 u106 106),(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R u6 Z1921 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u65 Z828 65),Z3635,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1482,(R Z2112 u106 106),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2833,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z3953,Z1048,Z1048⟩,Z1620,Z2342⟩,⟨⟨Z519,Z3084,Z519,Z519⟩,⟨(R u57 Z1220 57),(R Z4029 u76 76),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1828 100),Z2468⟩,⟨⟨(R u7 Z691 7),Z3385,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1373,Z4130,Z1373,Z1373⟩,(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨Z880,Z3746,Z880,Z880⟩,Z1502,(R (R Z2191 u59 59) u171 171),Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2748 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z3794,Z896,Z896⟩,Z1510,Z2198⟩,⟨⟨(R u71 Z312 71),Z2844,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z3960,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1626,Z2351⟩,⟨⟨Z528,Z3097,Z528,Z528⟩,⟨(R u57 Z1231 57),(R Z4052 u106 106),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1833 100),Z2473⟩,⟨⟨(R u71 Z714 71),Z3415,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1379,Z4136,Z1379,Z1379⟩,(R u7 Z1978 7),Z2607⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2766,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3902,Z939,Z939⟩,Z1530,Z2233⟩,⟨⟨(R u1 Z377 1),(R (R Z2885 u64 64) u184 184),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),Z2383⟩,⟨⟨Z590,Z3200,Z590,Z590⟩,⟨Z1271,Z4070,Z1271,Z1271⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨Z752,Z3488,Z752,Z752⟩,⟨Z1414,Z4155,Z1414,Z1414⟩,(R Z2033 u36 36),Z2643⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2790,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z992 84),Z3922,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u63 Z1552 63),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z424,Z2910,Z424,Z424⟩,⟨(R u71 Z1142 71),Z3998,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1710,Z2409⟩,⟨⟨(R Z628 u69 69),Z3310,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4088,Z1312,Z1312⟩,Z1895,Z2537⟩,⟨⟨(R u1 Z798 1),Z3547,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,(R u57 Z2074 57),Z2678⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2810,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3940,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1599,Z2329⟩,⟨⟨Z480,(R u121 Z3039 121),Z480,Z480⟩,⟨Z1191,(R Z4017 u76 76),Z1191,Z1191⟩,(R u100 Z1775 100),Z2450⟩,⟨⟨(R u70 Z667 70),Z3352,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1353,(R Z4118 u106 106),Z1353,Z1353⟩,(R u70 Z1938 70),Z2570⟩,⟨⟨(R u65 Z837 65),Z3645,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1487,Z2126,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3810,Z913,Z913⟩,Z1514,Z2217⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2856 u127 127),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z3964,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1631,Z2358⟩,⟨⟨Z534,(R Z3102 u122 122),Z534,Z534⟩,⟨Z1237,Z4056,Z1237,Z1237⟩,(R u100 Z1838 100),Z2480⟩,⟨⟨(R u71 Z723 71),Z3424,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1387,Z4141,Z1387,Z1387⟩,(R u71 Z1993 71),(R Z2617 u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2771,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z979 84),Z3908,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1534,Z2242⟩,⟨⟨(R u1 Z386 1),Z2889,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z3984,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),Z2387⟩,⟨⟨(R Z602 u5 5),(R (R Z3207 u122 122) u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4074,Z1277,Z1277⟩,Z1869,(R u57 Z2505 57)⟩,⟨⟨Z761,Z3496,Z761,Z761⟩,⟨Z1433,Z4160,Z1433,Z1433⟩,(R u100 Z2042 100),Z2647⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2794,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z999 84),Z3926,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1563,Z2307⟩,⟨⟨Z434,(R u57 Z2928 57),Z434,Z434⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1722 100),Z2415⟩,⟨⟨(R u6 Z638 6),(R Z3314 u127 127),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1320 u122 122),Z4094,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1904 u69 69),Z2547⟩,⟨⟨(R u1 Z808 1),Z3559,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1471,(R u57 Z2081 57),(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u63 Z2815 63),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,(R Z3944 u76 76),Z1034,Z1034⟩,(R (R Z1611 u64 64) u160 160),Z2334⟩,⟨⟨Z493,Z3052,Z493,Z493⟩,⟨Z1198,(R Z4022 u76 76),Z1198,Z1198⟩,Z1783,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u70 Z674 70),Z3373,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1360,Z4123,Z1360,Z1360⟩,(R u70 Z1946 70),Z2579⟩,⟨⟨Z863,Z3665,Z863,Z863⟩,Z1492,Z2135,(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z925 84),Z3854,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1519,Z2221⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2860,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z3968,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2369⟩,⟨⟨(R Z549 u140 140),Z3178,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨(R u121 Z1252 121),Z4060,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1842 100),Z2484⟩,⟨⟨(R u71 Z730 71),Z3443,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1400 u20 20),Z4145,(R Z1400 u20 20),(R Z1400 u20 20)⟩,(R u71 Z2000 71),Z2623⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2781,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z983 84),Z3912,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1539,(R u100 Z2266 100)⟩,⟨⟨(R u65 Z403 65),Z2894,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1113 7),Z3988,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1679 65),(R u63 Z2392 63)⟩,⟨⟨Z612,Z3302,Z612,Z612⟩,⟨(R (R Z1292 u58 58) u154 154),Z4080,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1880,(R u121 Z2519 121)⟩,⟨⟨Z775,Z3505,Z775,Z775⟩,(R (R Z1451 u61 61) u157 157),(R u100 Z2049 100),Z2658⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2801,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z1003 84),Z3930,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1572,Z2315⟩,⟨⟨Z443,(R u121 Z2938 121),Z443,Z443⟩,⟨(R u71 Z1156 71),Z4006,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1746,(R Z2431 u127 127)⟩,⟨⟨(R u6 Z647 6),Z3319,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1336,Z4098,Z1336,Z1336⟩,(R u6 Z1915 6),Z2554⟩,⟨⟨(R u65 Z821 65),Z3602,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),(R u121 Z2106 121),(R u84 Z2686 84)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u63 Z2821 63),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z3950,Z1041,Z1041⟩,Z1616,Z2339⟩,⟨⟨Z512,(R (R (R Z3076 u58 58) u59 59) u188 188),Z512,Z512⟩,⟨(R u84 Z1207 84),(R Z4026 u76 76),(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1798,Z2464⟩,⟨⟨Z682,Z3380,Z682,Z682⟩,⟨Z1370,Z4127,Z1370,Z1370⟩,(R u70 Z1951 70),(R Z2589 u122 122)⟩,⟨⟨(R u84 Z873 84),Z3689,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1497,(R (R Z2142 u58 58) u170 170),Z2729⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2761,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z931 84),Z3897,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1525,Z2226⟩,⟨⟨Z368,(R (R Z2880 u64 64) u184 184),Z368,Z368⟩,⟨(R u70 Z1086 70),Z3972,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1644 1),(R Z2378 u106 106)⟩,⟨⟨(R Z553 u140 140),(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u121 Z1260 121),(R Z4066 u106 106),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1848 100),Z2488⟩,⟨⟨Z745,Z3469,Z745,Z745⟩,⟨(R u84 Z1406 84),Z4150,(R u84 Z1406 84),(R u84 Z1406 84)⟩,Z2005,Z2637⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2785,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z988 84),(R Z3918 u106 106),(R u84 Z988 84),(R u84 Z988 84)⟩,(R u63 Z1544 63),Z2294⟩,⟨⟨(R u65 Z411 65),Z2906,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),(R Z3994 u106 106),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1685 65),(R u63 Z2396 63)⟩,⟨⟨Z619,Z3306,Z619,Z619⟩,⟨Z1297,Z4084,Z1297,Z1297⟩,Z1886,(R u121 Z2528 121)⟩,⟨⟨(R Z790 u76 76),Z3522,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1456,Z2064,Z2674⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2805,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z3934,Z1013,Z1013⟩,(R Z1585 u127 127),(R Z2325 u125 125)⟩,⟨⟨(R (R Z473 u76 76) u106 106),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R Z473 u76 76) u106 106),(R (R Z473 u76 76) u106 106)⟩,⟨Z1178,Z4010,Z1178,Z1178⟩,(R Z1768 u36 36),Z2437⟩,⟨⟨(R u6 Z653 6),Z3325,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1347 u59 59) u155 155),(R Z4114 u106 106),(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u6 Z1923 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z830 65),Z3639,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1483,Z2119,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2835,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z3954,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1622,Z2343⟩,⟨⟨(R Z521 u76 76),Z3085,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u57 Z1223 57),(R Z4030 u76 76),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1829 100),Z2469⟩,⟨⟨(R u7 Z694 7),Z3386,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1374,Z4132,Z1374,Z1374⟩,(R u7 Z1965 7),Z2594⟩,⟨⟨(R u84 Z882 84),Z3749,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1505,(R (R Z2193 u59 59) u171 171),Z2739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2750 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3795,Z898,Z898⟩,Z1511,Z2201⟩,⟨⟨(R u71 Z313 71),Z2845,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1628,Z2353⟩,⟨⟨Z530,(R Z3099 u122 122),Z530,Z530⟩,⟨(R u57 Z1232 57),Z4053,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1834 100),Z2475⟩,⟨⟨(R u71 Z717 71),Z3417,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1381,Z4137,Z1381,Z1381⟩,(R Z1979 u167 167),Z2610⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2767,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,(R Z3903 u76 76),Z942,Z942⟩,Z1531,Z2235⟩,⟨⟨(R u1 Z379 1),Z2886,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),(R Z3979 u76 76),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1656 1),Z2384⟩,⟨⟨Z596,Z3204,Z596,Z596⟩,⟨Z1272,Z4071,Z1272,Z1272⟩,Z1860,(R u57 Z2499 57)⟩,⟨⟨Z755,Z3489,Z755,Z755⟩,⟨(R u84 Z1416 84),Z4156,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R Z2034 u36 36),Z2644⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2791,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z994 84),Z3923,(R u84 Z994 84),(R u84 Z994 84)⟩,(R u63 Z1553 63),Z2303⟩,⟨⟨Z425,Z2911,Z425,Z425⟩,⟨(R u71 Z1144 71),Z3999,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1715 u36 36),Z2410⟩,⟨⟨(R Z630 u69 69),(R Z3311 u127 127),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1317 u122 122),(R Z4091 u106 106),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1900 u69 69),Z2541⟩,⟨⟨(R u1 Z802 1),Z3550,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1465,(R u57 Z2076 57),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u63 Z2811 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z3941,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1601,Z2330⟩,⟨⟨Z481,(R u121 Z3040 121),Z481,Z481⟩,⟨Z1193,(R Z4018 u76 76),Z1193,Z1193⟩,(R u100 Z1777 100),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3353,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1354,(R Z4119 u106 106),Z1354,Z1354⟩,(R u70 Z1940 70),Z2571⟩,⟨⟨Z840,Z3651,Z840,Z840⟩,Z1488,Z2128,Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3816,Z916,Z916⟩,Z1516,Z2218⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2857 u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z3965,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2359⟩,⟨⟨Z537,Z3103,Z537,Z537⟩,⟨(R u121 Z1246 121),Z4057,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1839 100),Z2481⟩,⟨⟨(R u71 Z726 71),Z3425,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1388,Z4142,Z1388,Z1388⟩,(R u71 Z1994 71),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2776,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z980 84),Z3909,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1535,(R u100 Z2254 100)⟩,⟨⟨(R u65 Z396 65),Z2890,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z3985,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),(R u63 Z2388 63)⟩,⟨⟨Z607,(R (R Z3209 u122 122) u125 125),Z607,Z607⟩,⟨Z1280,Z4075,Z1280,Z1280⟩,(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨Z763,Z3498,Z763,Z763⟩,⟨Z1434,Z4162,Z1434,Z1434⟩,(R u100 Z2043 100),Z2648⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2796,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z1000 84),Z3927,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1565,Z2309⟩,⟨⟨Z437,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z437,Z437⟩,⟨(R u71 Z1152 71),Z4003,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1725,Z2419⟩,⟨⟨(R u6 Z641 6),(R Z3315 u127 127),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),Z4095,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1905,Z2548⟩,⟨⟨(R u1 Z809 1),Z3581,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1476 u125 125),(R u57 Z2083 57),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u63 Z2817 63),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3947,Z1035,Z1035⟩,(R (R Z1612 u64 64) u160 160),Z2335⟩,⟨⟨Z495,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z495,Z495⟩,⟨(R u84 Z1200 84),(R Z4023 u76 76),(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1784,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3375,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1362,Z4124,Z1362,Z1362⟩,(R u70 Z1947 70),Z2583⟩,⟨⟨(R Z866 u20 20),Z3666,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1493,(R (R Z2138 u58 58) u170 170),(R (R Z2724 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z926 84),Z3866,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1520,Z2222⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2871,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z3969,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1638,Z2371⟩,⟨⟨(R Z550 u140 140),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u121 Z1255 121),Z4061,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1843 100),Z2485⟩,⟨⟨(R u71 Z732 71),Z3445,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1402,Z4147,Z1402,Z1402⟩,(R u71 Z2002 71),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z984 84),Z3913,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1540,(R (R Z2272 u76 76) u106 106)⟩,⟨⟨(R u65 Z405 65),Z2896,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z3989,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1681 65),Z2393⟩,⟨⟨Z613,Z3303,Z613,Z613⟩,⟨(R (R Z1293 u58 58) u154 154),Z4081,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1881,(R u121 Z2522 121)⟩,⟨⟨Z781,Z3517,Z781,Z781⟩,(R (R Z1452 u61 61) u157 157),Z2051,(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2802,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z3931,Z1004,Z1004⟩,(R Z1582 u127 127),Z2317⟩,⟨⟨Z453,(R u121 Z2942 121),Z453,Z453⟩,⟨Z1158,Z4007,Z1158,Z1158⟩,Z1757,(R Z2432 u127 127)⟩,⟨⟨(R u6 Z648 6),Z3320,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4099,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u6 Z1918 6),Z2557⟩,⟨⟨(R u65 Z824 65),Z3613,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),(R u121 Z2107 121),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u63 Z2823 63),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z3951,Z1043,Z1043⟩,Z1617,Z2340⟩,⟨⟨Z513,(R (R (R Z3078 u58 58) u64 64) u188 188),Z513,Z513⟩,⟨Z1213,(R Z4027 u76 76),Z1213,Z1213⟩,(R u100 Z1826 100),Z2466⟩,⟨⟨Z686,Z3382,Z686,Z686⟩,⟨Z1371,Z4128,Z1371,Z1371⟩,Z1952,(R Z2591 u122 122)⟩,⟨⟨(R u84 Z875 84),Z3690,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1499,(R (R Z2143 u58 58) u170 170),Z2730⟩⟩⟩,⟨⟨⟨⟨Z35,Z2762,Z35,Z35⟩,⟨(R u84 Z933 84),Z3898,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1526,Z2227⟩,⟨⟨(R u1 Z370 1),(R (R Z2881 u64 64) u184 184),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z3973,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),(R Z2380 u106 106)⟩,⟨⟨Z580,(R (R (R Z3184 u58 58) u64 64) u190 190),Z580,Z580⟩,⟨(R u121 Z1261 121),Z4067,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1849 100),(R u57 Z2490 57)⟩,⟨⟨Z746,Z3470,Z746,Z746⟩,⟨Z1408,Z4151,Z1408,Z1408⟩,Z2011,Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z989 84),Z3919,(R u84 Z989 84),(R u84 Z989 84)⟩,(R u63 Z1547 63),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u65 Z412 65),Z2907,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z3995,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1687,(R u63 Z2398 63)⟩,⟨⟨Z622,Z3307,Z622,Z622⟩,⟨Z1303,Z4085,Z1303,Z1303⟩,Z1889,(R u121 Z2529 121)⟩,⟨⟨(R Z791 u76 76),Z3524,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1457,(R u57 Z2067 57),Z2675⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2806,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1017,Z3935,Z1017,Z1017⟩,(R Z1586 u127 127),(R Z2326 u125 125)⟩,⟨⟨Z474,(R u121 Z3027 121),Z474,Z474⟩,⟨(R Z1184 u20 20),Z4011,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R Z1769 u36 36),Z2439⟩,⟨⟨(R Z656 u142 142),Z3327,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨(R (R Z1348 u59 59) u155 155),(R Z4115 u106 106),(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R u6 Z1924 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z832 65),Z3641,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1484,Z2121,(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2836,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),(R Z3957 u106 106),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1623,Z2345⟩,⟨⟨(R Z522 u76 76),Z3088,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u57 Z1225 57),Z4048,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1830 100),Z2470⟩,⟨⟨(R u7 Z697 7),Z3388,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1375,Z4133,Z1375,Z1375⟩,(R u7 Z1967 7),Z2597⟩,⟨⟨(R u84 Z884 84),Z3756,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1506,(R (R Z2194 u59 59) u171 171),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2751 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z909,Z3799,Z909,Z909⟩,Z1512,Z2203⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2853 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z3962,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1629,Z2354⟩,⟨⟨Z531,(R Z3100 u122 122),Z531,Z531⟩,⟨(R u57 Z1234 57),Z4054,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1836 100),Z2476⟩,⟨⟨(R u71 Z720 71),Z3420,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1382,Z4138,Z1382,Z1382⟩,(R u71 Z1988 71),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2768,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,(R Z3904 u76 76),Z950,Z950⟩,Z1532,Z2236⟩,⟨⟨(R u1 Z382 1),Z2887,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),(R Z3980 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1659 1),(R u63 Z2385 63)⟩,⟨⟨Z599,(R (R Z3205 u122 122) u125 125),Z599,Z599⟩,⟨Z1274,Z4072,Z1274,Z1274⟩,Z1864,(R u57 Z2502 57)⟩,⟨⟨Z758,Z3491,Z758,Z758⟩,⟨(R u84 Z1419 84),Z4158,(R u84 Z1419 84),(R u84 Z1419 84)⟩,(R u100 Z2038 100),Z2645⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2792,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z995 84),Z3924,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1561,Z2304⟩,⟨⟨Z431,(R u57 Z2926 57),Z431,Z431⟩,⟨(R u71 Z1146 71),Z4000,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1716 u36 36),Z2412⟩,⟨⟨Z633,(R Z3312 u127 127),Z633,Z633⟩,⟨(R Z1318 u122 122),Z4092,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1901 u69 69),Z2544⟩,⟨⟨(R u1 Z804 1),Z3551,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1466,(R u57 Z2078 57),(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2813,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1028 u5 5),Z3942,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1609 u64 64) u160 160),Z2332⟩,⟨⟨Z484,(R u121 Z3041 121),Z484,Z484⟩,⟨(R u84 Z1194 84),(R Z4019 u76 76),(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R u100 Z1778 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3359,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1355,(R Z4120 u106 106),Z1355,Z1355⟩,(R u70 Z1941 70),Z2573⟩,⟨⟨Z845,Z3661,Z845,Z845⟩,Z1490,Z2130,Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2755,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z919 u20 20),Z3817,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1517,Z2219⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z2858 u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z3966,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2363⟩,⟨⟨Z539,(R Z3104 u122 122),Z539,Z539⟩,⟨(R u121 Z1249 121),Z4058,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1840 100),Z2482⟩,⟨⟨(R u71 Z727 71),Z3427,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1391,Z4143,Z1391,Z1391⟩,(R u71 Z1997 71),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2779,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z981 84),Z3910,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1536,Z2255⟩,⟨⟨(R u65 Z399 65),Z2892,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z3986,Z1105,Z1105⟩,(R u65 Z1675 65),Z2389⟩,⟨⟨Z609,(R Z3210 u122 122),Z609,Z609⟩,⟨Z1281,Z4077,Z1281,Z1281⟩,(R Z1875 u5 5),Z2511⟩,⟨⟨Z768,Z3500,Z768,Z768⟩,⟨(R Z1449 u157 157),Z4163,(R Z1449 u157 157),(R Z1449 u157 157)⟩,Z2045,Z2649⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2797,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z1001 84),Z3928,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1566,Z2311⟩,⟨⟨Z440,(R u121 Z2936 121),Z440,Z440⟩,⟨(R u71 Z1153 71),Z4004,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1731 100),Z2421⟩,⟨⟨(R u6 Z642 6),Z3317,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1322,Z4096,Z1322,Z1322⟩,(R u6 Z1912 6),Z2551⟩,⟨⟨(R u1 Z811 1),Z3582,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1477 u125 125),(R u121 Z2102 121),Z2684⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2818,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z3948,Z1037,Z1037⟩,(R (R Z1613 u64 64) u160 160),Z2336⟩,⟨⟨Z496,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z496,Z496⟩,⟨(R u84 Z1202 84),(R Z4024 u76 76),(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1786,Z2462⟩,⟨⟨(R u70 Z677 70),Z3376,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1365,Z4125,Z1365,Z1365⟩,(R u70 Z1949 70),Z2586⟩,⟨⟨(R Z868 u20 20),Z3668,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1494,(R (R Z2140 u58 58) u170 170),(R (R Z2725 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z928 84),Z3868,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1522,Z2223⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2872,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z3970,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1639,(R Z2376 u106 106)⟩,⟨⟨(R Z551 u140 140),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u121 Z1257 121),Z4063,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1846 100),Z2486⟩,⟨⟨Z735,Z3446,Z735,Z735⟩,⟨(R u84 Z1403 84),Z4148,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u71 Z2003 71),Z2632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z985 84),Z3914,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u63 Z1541 63),Z2276⟩,⟨⟨(R u65 Z408 65),Z2899,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z3990,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1682 65),(R u63 Z2394 63)⟩,⟨⟨Z616,Z3304,Z616,Z616⟩,⟨(R (R Z1294 u58 58) u154 154),Z4082,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1883,(R u121 Z2523 121)⟩,⟨⟨(R Z786 u76 76),Z3519,(R Z786 u76 76),(R Z786 u76 76)⟩,(R (R Z1453 u61 61) u157 157),(R u100 Z2054 100),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2803,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1006,Z3932,Z1006,Z1006⟩,(R Z1583 u127 127),Z2320⟩,⟨⟨(R (R Z469 u76 76) u106 106),(R u121 Z2943 121),(R (R Z469 u76 76) u106 106),(R (R Z469 u76 76) u106 106)⟩,⟨Z1163,Z4008,Z1163,Z1163⟩,Z1760,(R Z2433 u127 127)⟩,⟨⟨(R u6 Z650 6),Z3321,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4100,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u6 Z1920 6),Z2560⟩,⟨⟨(R u65 Z826 65),Z3632,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,(R u121 Z2109 121),(R u84 Z2688 84)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u63 Z2824 63),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z3952,Z1045,Z1045⟩,Z1619,Z2341⟩,⟨⟨Z516,Z3083,Z516,Z516⟩,⟨Z1216,(R Z4028 u76 76),Z1216,Z1216⟩,(R u100 Z1827 100),Z2467⟩,⟨⟨(R u7 Z688 7),Z3384,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1372,Z4129,Z1372,Z1372⟩,Z1958,(R Z2592 u122 122)⟩,⟨⟨Z878,Z3696,Z878,Z878⟩,Z1500,Z2170,Z2733⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2764,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3900,Z935,Z935⟩,Z1528,Z2229⟩,⟨⟨(R u1 Z373 1),(R (R Z2883 u64 64) u184 184),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),(R Z2381 u106 106)⟩,⟨⟨Z583,Z3198,Z583,Z583⟩,⟨Z1263,Z4068,Z1263,Z1263⟩,(R u100 Z1850 100),(R u57 Z2493 57)⟩,⟨⟨Z749,Z3471,Z749,Z749⟩,⟨(R u84 Z1410 84),Z4153,(R u84 Z1410 84),(R u84 Z1410 84)⟩,Z2019,Z2641⟩⟩,⟨⟨⟨Z141,Z2787,Z141,Z141⟩,⟨(R u84 Z990 84),Z3920,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u63 Z1549 63),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z417,Z2908,Z417,Z417⟩,⟨(R Z1132 u151 151),Z3996,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1693,(R u63 Z2399 63)⟩,⟨⟨Z625,Z3308,Z625,Z625⟩,⟨Z1306,Z4086,Z1306,Z1306⟩,Z1890,(R u121 Z2531 121)⟩,⟨⟨Z792,Z3545,Z792,Z792⟩,Z1459,(R u57 Z2070 57),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2807,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z3936,Z1019,Z1019⟩,Z1587,(R Z2327 u125 125)⟩,⟨⟨Z477,(R u121 Z3028 121),Z477,Z477⟩,⟨(R Z1186 u20 20),Z4012,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u100 Z1773 100),Z2446⟩,⟨⟨(R u70 Z661 70),Z3328,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1350,(R Z4116 u106 106),Z1350,Z1350⟩,(R u6 Z1925 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u65 Z834 65),Z3642,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1485,Z2122,(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2838,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),(R Z3958 u106 106),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1624,Z2346⟩,⟨⟨(R Z524 u76 76),Z3095,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R u57 Z1226 57),Z4049,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1831 100),Z2471⟩,⟨⟨(R u7 Z700 7),Z3390,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1376,Z4134,Z1376,Z1376⟩,(R u7 Z1971 7),Z2598⟩,⟨⟨(R u84 Z886 84),Z3773,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1508,(R (R Z2195 u59 59) u171 171),Z2745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473924 ok2473924)
