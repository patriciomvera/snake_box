import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 122610379350171) (lf 3162371)) (node (lf 1450129) (lf 3825655849) (lf 15772475619) (lf 3285391)) (node (lf 981871590655615122) (lf 4228341815) (lf 1071986469458690218) (lf 15436144742)) (node (lf 56628540153895) (lf 127556637982856) (lf 17114800375) (lf 123157382692916))) (node (node (lf 1351813) (lf 11879686313) (lf 121510733455517) (lf 3211535)) (node (lf 99516071190675) (lf 101717107974297) (lf 1062975421309026468) (lf 3359103)) (node (lf 12819112095) (lf 1144019321196298414) (lf 15906676909) (lf 12215001142)) (node (lf 1384489) (lf 7315497029) (lf 136905708339384) (lf 119859250413626))) (node (node (lf 9887797121271134814212) (lf 11363464596172608667668) (lf 69825498701855) (lf 3391797)) (node (lf 10671562903) (lf 103916399648939) (lf 66527500755045) (lf 15033475168)) (node (lf 1008894837821505680) (lf 1017924579749298371) (lf 16040911023) (lf 16644186232)) (node (lf 102816082665643) (lf 14966972619) (lf 140754468831452) (lf 123159932829786))) (node (node (lf 1433745) (lf 105015777091763) (lf 17114587295) (lf 3391829)) (node (lf 6789122479188201341064) (lf 4094074925) (lf 136904835899561) (lf 11275395112)) (node (lf 95119098552483) (lf 15503777987) (lf 17248919785) (lf 98967321215016)) (node (lf 7315365933) (lf 14765695124) (lf 140204310257855) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 12819226795) (lf 122060556427418) (lf 3416479)) (node (lf 10134659219) (lf 66524279136297) (lf 15772442787) (lf 3375481)) (node (lf 4093878293) (lf 4228309023) (lf 1941613) (lf 16644104312)) (node (lf 100616656707747) (lf 129206509478091) (lf 17114783975) (lf 138550545711156))) (node (node (lf 319495) (lf 12148170915) (lf 139103322218709) (lf 3326223)) (node (lf 99516339658901) (lf 136901614297241) (lf 1612349146718330918) (lf 1106053)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 139104127590573) (lf 14228267092)) (node (lf 89464347826477860678582308) (lf 14832738507) (lf 1024059) (lf 128655343566906))) (node (node (lf 1286277) (lf 103915996881045) (lf 123710025195679) (lf 3522869)) (node (lf 12282159251) (lf 105015911276699) (lf 15638257893) (lf 15436128358)) (node (lf 12013838499) (lf 13758931139) (lf 131407411994831) (lf 17046839422)) (node (lf 129205167038635) (lf 16040845519) (lf 139104060407996) (lf 136354072559706))) (node (node (lf 1695879) (lf 135802102669479) (lf 123710025212113) (lf 3514795)) (node (lf 828750302635278472) (lf 103916399665309) (lf 1908905) (lf 12214919222)) (node (lf 125906229436579) (lf 13893165251) (lf 17248886961) (lf 119858042454056)) (node (lf 15906218155) (lf 16510599366) (lf 1153061708849987774) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 1810525) (lf 3547567)) (node (lf 12013723795) (lf 8120639541) (lf 1603340847951945764) (lf 3473785)) (node (lf 14832345243) (lf 105015911309487) (lf 16980484331) (lf 17046757502)) (node (lf 127005338427555) (lf 120410416439491) (lf 16577781943) (lf 119858981978166))) (node (node (lf 1368199) (lf 12282388627) (lf 139103053717709) (lf 3490073)) (node (lf 6641530511650192507012) (lf 136901614182553) (lf 135805726941351) (lf 10201636888)) (node (lf 1318945) (lf 1441185969377509408) (lf 69826438291535) (lf 15033573472)) (node (lf 92919941079177) (lf 14832738501) (lf 876635) (lf 119860995244116))) (node (node (lf 1679517) (lf 846776247694688404) (lf 140202833862863) (lf 3473719)) (node (lf 2214797335) (lf 855787295844221082) (lf 1908967) (lf 16912449541)) (node (lf 15235080355) (lf 125908377182403) (lf 140203773452495) (lf 102264782405656)) (node (lf 129205167022243) (lf 1712333) (lf 141304358953199) (lf 126458870415456))) (node (node (lf 927837191354318982) (lf 9076653869361651925158) (lf 1013431976714698912) (lf 3457381)) (node (lf 102814874558611) (lf 139100905971885) (lf 131407546245291) (lf 14228185172)) (node (lf 125906229502117) (lf 14027382981) (lf 1071986469257216176) (lf 128654135607336)) (node (lf 15906218149) (lf 135254830006422) (lf 141304359002337) (lf 139653681234026)))) (node (node (node (lf 303109) (lf 3288703017) (lf 139103322218715) (lf 3244301)) (node (lf 46732801122323) (lf 8120639529) (lf 130307497435301) (lf 3391869)) (node (lf 14832345237) (lf 140200551866527) (lf 139104127639757) (lf 11275477032)) (node (lf 8486285992611741450374) (lf 981897982156300482) (lf 141303956300009) (lf 136351656640566))) (node (node (lf 6198790635083801870468) (lf 1482805) (lf 9298154428528259072156) (lf 3522857)) (node (lf 10256524826167014998022) (lf 1116994424628641944) (lf 9076843046387410583718) (lf 12483338298)) (node (lf 6509830173) (lf 15235326147) (lf 16040943823) (lf 15436226662)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 1711436585126035516) (lf 128657088397396))) (node (node (lf 385041) (lf 1396149973103861798) (lf 14967070879) (lf 3408193)) (node (lf 101715094462613) (lf 1548349) (lf 16712016101) (lf 1187975)) (node (lf 1351717) (lf 125908377247941) (lf 16040960209) (lf 128653061865496)) (node (lf 3288703013) (lf 1531274456545656852) (lf 141304358887615) (lf 139653010145376))) (node (node (lf 401425) (lf 1515577) (lf 15504023779) (lf 3539303)) (node (lf 120407194820755) (lf 1135011022429913244) (lf 131407411962027) (lf 15033491552)) (node (lf 8412526040113556504708) (lf 15638077637) (lf 2023651) (lf 100067638165556)) (node (lf 7449485359) (lf 8120868889) (lf 141304224751841) (lf 7449485359))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 121510733373595) (lf 3219847)) (node (lf 1712273) (lf 3825655833) (lf 15504007363) (lf 3342703)) (node (lf 981886983952629915) (lf 4228341791) (lf 1071986469458493610) (lf 15704342535)) (node (lf 56628540137507) (lf 127557309087880) (lf 16712130791) (lf 126455917625396))) (node (node (lf 1613957) (lf 797232803100295312) (lf 139103053766861) (lf 3244303)) (node (lf 117108257235091) (lf 136901614297269) (lf 1062977070777794724) (lf 3383707)) (node (lf 14966595743) (lf 1144019321196298398) (lf 16980484301) (lf 12482723857)) (node (lf 26940786663461) (lf 7315628109) (lf 1040509) (lf 123157785346106))) (node (node (lf 1286289) (lf 103916265447603) (lf 15101321435) (lf 3424565)) (node (lf 12282175639) (lf 103916399648923) (lf 57731273498665) (lf 15301640197)) (node (lf 1008894837821472912) (lf 1613893) (lf 17114718415) (lf 16912449553)) (node (lf 129204361732267) (lf 16040714443) (lf 140754468831420) (lf 125358956118106))) (node (node (lf 1695889) (lf 101717107957927) (lf 9371954918371161129118) (lf 3490133)) (node (lf 720660063086346376) (lf 4094074909) (lf 15638241449) (lf 12080021511)) (node (lf 125905424130211) (lf 1695943) (lf 15906709713) (lf 100066832859176)) (node (lf 11879686315) (lf 14295793812) (lf 140203773386943) (lf 139653278580836)))) (node (node (node (lf 1335431) (lf 16040452267) (lf 999920078253801626) (lf 3449251)) (node (lf 10403094675) (lf 66524279136281) (lf 8634112179769926238370) (lf 3408249)) (node (lf 10805813403) (lf 8523341879) (lf 68726792478821) (lf 16912449543)) (node (lf 100617059377319) (lf 120410282221763) (lf 2089207) (lf 139650057355316))) (node (node (lf 581639) (lf 12148170899) (lf 123709890928797) (lf 3227927)) (node (lf 117108525703317) (lf 101716973658265) (lf 1612345848116068390) (lf 1187845)) (node (lf 12819095703) (lf 4228358193) (lf 9298226494919463764140) (lf 14630469649)) (node (lf 89464347826474012186542088) (lf 15906480331) (lf 1040491) (lf 136351925076026))) (node (node (lf 1417349) (lf 846777897163571364) (lf 15101321423) (lf 3359031)) (node (lf 12282224791) (lf 105015911211163) (lf 15638257893) (lf 15704342533)) (node (lf 15235063971) (lf 14295802051) (lf 131407411994799) (lf 92369177608216)) (node (lf 102816082649251) (lf 8781650092566125297862) (lf 1153060608667254972) (lf 138553095848026))) (node (node (lf 1433759) (lf 105015642841255) (lf 141302345490653) (lf 3375461)) (node (lf 828750302635262088) (lf 139100906021045) (lf 16712016041) (lf 12482723847)) (node (lf 99517413531813) (lf 127007486173379) (lf 15638077617) (lf 123156577386536)) (node (lf 11879686309) (lf 14899789974) (lf 1153061708313116862) (lf 139653412798566)))) (node (node (node (lf 1597603) (lf 8781505959783715651750) (lf 68725987057749) (lf 3383707)) (node (lf 12013756563) (lf 66524279119913) (lf 1603338648727093284) (lf 3506553)) (node (lf 10805813397) (lf 105015911309471) (lf 15906726093) (lf 10200743953)) (node (lf 127005875298467) (lf 129206509461699) (lf 2023607) (lf 123157516910646))) (node (node (lf 1630343) (lf 12550824099) (lf 139103053717661) (lf 3408169)) (node (lf 7822230220957683957892) (lf 833265998702641304) (lf 9076870068535266394310) (lf 11275378728)) (node (lf 2214846489) (lf 1441184869865881632) (lf 13503584176538449985582) (lf 15301640209)) (node (lf 101716168335497) (lf 15906480325) (lf 876603) (lf 123159530176596))) (node (node (lf 1679533) (lf 846777897163456660) (lf 140202833862815) (lf 3522871)) (node (lf 2214797333) (lf 855787295844155546) (lf 15638257833) (lf 16912523388)) (node (lf 12013887651) (lf 14295867589) (lf 140203773452463) (lf 116558433779736)) (node (lf 837765199746654370) (lf 1843409) (lf 141304358953183) (lf 128657893703776))) (node (node (lf 1187857) (lf 9076653869361651925142) (lf 1153045214564941984) (lf 3539301)) (node (lf 120407060603027) (lf 139100905971869) (lf 130307900334251) (lf 14630469639)) (node (lf 6641602578041397330052) (lf 15637995717) (lf 1153052362329948336) (lf 136350717116456)) (node (lf 15906349229) (lf 135254830006422) (lf 17249067257) (lf 138555109113976)))) (node (node (node (lf 565253) (lf 11215841098488869093392) (lf 123709890977949) (lf 3293453)) (node (lf 46732801155093) (lf 8120639513) (lf 1062977070778040516) (lf 3416479)) (node (lf 14832607389) (lf 140200551833775) (lf 139104127639725) (lf 12080021521)) (node (lf 8486322021408760414342) (lf 1053955576194228418) (lf 140754200477928) (lf 138550679928886))) (node (node (lf 237585) (lf 1387141674337476644) (lf 9298167940976408625308) (lf 3260721)) (node (lf 87421443301523) (lf 1531963) (lf 9076870068535266164902) (lf 14227767301)) (node (lf 6509830169) (lf 13624729795) (lf 16040943791) (lf 15704342545)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 141304224653533) (lf 136353669906516))) (node (node (lf 647185) (lf 1396149973103861782) (lf 140202699612367) (lf 3440961)) (node (lf 101715631349911) (lf 4094124085) (lf 1908965) (lf 10200743943)) (node (lf 29140078370853) (lf 8412670172895966150788) (lf 17248936169) (lf 136349643374616)) (node (lf 4094042157) (lf 121510330671253) (lf 141304358756543) (lf 126459138850916))) (node (node (lf 663569) (lf 3825655861) (lf 15772459235) (lf 3178861)) (node (lf 120409073901723) (lf 1135011022429847708) (lf 131407411765419) (lf 15301640199)) (node (lf 1368103) (lf 14027366537) (lf 2023603) (lf 102266661453876)) (node (lf 4228243495) (lf 8120967193) (lf 17249050849) (lf 4228243495))))) (node (node (node (node (lf 1335429) (lf 16040468655) (lf 122610245001371) (lf 3227907)) (node (lf 1204243) (lf 8120639543) (lf 15504007331) (lf 3482023)) (node (lf 981886983818403986) (lf 8523341883) (lf 1062978719843958954) (lf 15704580202)) (node (lf 56628540203047) (lf 127557309071496) (lf 2040055) (lf 128654940913716))) (node (node (lf 73735) (lf 12282405043) (lf 139103053766813) (lf 3260687)) (node (lf 117108525670547) (lf 101717107875993) (lf 1892455) (lf 3441023)) (node (lf 10671579287) (lf 1144019321196232862) (lf 16980484269) (lf 12483436602)) (node (lf 57727649128487) (lf 14027432139) (lf 1024107) (lf 125356808634426))) (node (node (lf 1417361) (lf 103916265447589) (lf 123710025195727) (lf 3473717)) (node (lf 100615985488019) (lf 103916399583387) (lf 66527500754985) (lf 15301910628)) (node (lf 11208532131) (lf 55531042021443) (lf 17114718383) (lf 16912621692)) (node (lf 102815948431523) (lf 14966972615) (lf 140754468700348) (lf 126458467762266))) (node (node (lf 1302663) (lf 105015777091751) (lf 1843297) (lf 3318163)) (node (lf 828750302635278484) (lf 8389107765) (lf 2040041) (lf 12080701492)) (node (lf 99517413499043) (lf 15503843527) (lf 17248919729) (lf 102265856147496)) (node (lf 11611234469) (lf 120960574849172) (lf 1153061708850118878) (lf 128658296356966)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 120960977551514) (lf 3482023)) (node (lf 12013707411) (lf 3825639465) (lf 1876069) (lf 3424633)) (node (lf 10537361557) (lf 8523341855) (lf 13429788191944845393964) (lf 16912539772)) (node (lf 127005338443943) (lf 129206375243971) (lf 17114783927) (lf 102266795671606))) (node (node (lf 1122439) (lf 12550856883) (lf 139103322218701) (lf 3277079)) (node (lf 117110136316053) (lf 136901614280873) (lf 1612349146650951718) (lf 1089553)) (node (lf 14966579351) (lf 1441185969646010416) (lf 1957999) (lf 14630920282)) (node (lf 89464347826477860678582280) (lf 14027432133) (lf 1040475) (lf 138550948364346))) (node (node (lf 1679493) (lf 846777897163571348) (lf 17114603743) (lf 3408183)) (node (lf 6715326495144419672198) (lf 102816351084699) (lf 128108608659625) (lf 15704563818)) (node (lf 11476983971) (lf 15369543875) (lf 140203773485263) (lf 98966247473176)) (node (lf 129204361715875) (lf 1712335) (lf 2089087) (lf 139652607492186))) (node (node (lf 1695903) (lf 105015642841239) (lf 123710025113761) (lf 3391845)) (node (lf 102815008792731) (lf 139100906021037) (lf 1925227) (lf 12483354682)) (node (lf 125905692598437) (lf 15503777987) (lf 1153052362330144976) (lf 125355600674856)) (node (lf 12685025453) (lf 16510599318) (lf 1148553160883421374) (lf 136355146301546)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 123709890978005) (lf 3178765)) (node (lf 801725406134829203) (lf 66524279119897) (lf 130307766132933) (lf 3539321)) (node (lf 14832378013) (lf 140200551866551) (lf 15906726061) (lf 10201735192)) (node (lf 127005875364007) (lf 129207314800843) (lf 2039929) (lf 125356540198966))) (node (node (lf 1122313) (lf 12550824083) (lf 8265136760400524181660) (lf 3424553)) (node (lf 7822230220957885309060) (lf 1116994424628740264) (lf 9076870068535266394278) (lf 12080685108)) (node (lf 6509830175) (lf 13356277955) (lf 16040943847) (lf 15302008932)) (node (lf 101716168319113) (lf 15906611405) (lf 745531) (lf 125358553464916))) (node (node (lf 918828892453732484) (lf 1499191) (lf 14967070927) (lf 3350935)) (node (lf 84626873552489231146975240) (lf 846779546229620890) (lf 16712016103) (lf 17046741118)) (node (lf 15235113123) (lf 15369609413) (lf 9372022478413690945710) (lf 119856968712216)) (node (lf 1053937981860438178) (lf 1744981) (lf 141304358953151) (lf 136354475212896))) (node (node (lf 139273) (lf 9076626847213796245654) (lf 1153045214564843680) (lf 3359079)) (node (lf 120409073885339) (lf 851282596235411612) (lf 130307900137643) (lf 14630838362)) (node (lf 8412490009117514285188) (lf 13356277897) (lf 1153052362061512880) (lf 138549740404776)) (node (lf 8707709976289488486564) (lf 8120967253) (lf 17249067233) (lf 139654620758136)))) (node (node (node (lf 1122437) (lf 11879702701) (lf 121510733455565) (lf 3326221)) (node (lf 46732801187861) (lf 66524279021593) (lf 1062977070778040484) (lf 3441021)) (node (lf 10805829787) (lf 140200551833759) (lf 16980484325) (lf 12080783412)) (node (lf 8486322024707362447494) (lf 1053962173398221003) (lf 1153058410315186360) (lf 139650191573046))) (node (node (lf 368657) (lf 1387141674337476628) (lf 1826911) (lf 3309873)) (node (lf 100615582834835) (lf 105016045559979) (lf 9076870067985174806694) (lf 14228168788)) (node (lf 123705863954585) (lf 15235342531) (lf 17114718439) (lf 15704662122)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 141304224653501) (lf 138552693194836))) (node (node (lf 9961593105864873607174) (lf 1396146674501730326) (lf 140202699612319) (lf 3522881)) (node (lf 101715094462601) (lf 8389107771) (lf 15638241449) (lf 10201653272)) (node (lf 55528894308389) (lf 1630279) (lf 16040927409) (lf 138548666662936)) (node (lf 7315267629) (lf 14765695172) (lf 140204310388959) (lf 128658162139236))) (node (node (lf 1187977) (lf 31339772813353) (lf 15369789635) (lf 3309933)) (node (lf 120409073868947) (lf 1135011022027194524) (lf 129207851638955) (lf 15301927012)) (node (lf 56627600613411) (lf 127557309087940) (lf 1859763) (lf 116560312827956)) (node (lf 7449468967) (lf 1794139) (lf 17249018081) (lf 7449468967))))) (node (node (node (node (lf 1597573) (lf 11745452199) (lf 122060556427466) (lf 3350935)) (node (lf 1543675923) (lf 31339772715033) (lf 15772442819) (lf 3252619)) (node (lf 1286173) (lf 4228309039) (lf 1071985919098699946) (lf 16643981319)) (node (lf 96218610196643) (lf 120410416455883) (lf 16712130743) (lf 136351522422836))) (node (node (lf 188423) (lf 12550840499) (lf 123709890928845) (lf 3293455)) (node (lf 117110136283283) (lf 136901614297257) (lf 1612349146718330950) (lf 1089543)) (node (lf 12819095707) (lf 1144019320927797406) (lf 139104127590605) (lf 14227767313)) (node (lf 89462576903014139050622984) (lf 13758980293) (lf 1024091) (lf 126456320278586))) (node (node (lf 1679505) (lf 103916265447573) (lf 140202833862875) (lf 3506485)) (node (lf 10671546515) (lf 105015911276715) (lf 66527500738601) (lf 15435874309)) (node (lf 11476967587) (lf 55531042086981) (lf 140203773485287) (lf 17046683665)) (node (lf 129204227498147) (lf 16040714439) (lf 1153060608667254972) (lf 128657491050586))) (node (node (lf 1433735) (lf 105015777091735) (lf 12986944728738600452128) (lf 3490145)) (node (lf 828746454143238280) (lf 103916399665325) (lf 16712016041) (lf 12214255623)) (node (lf 125905692565667) (lf 1892551) (lf 17248886993) (lf 116559507521576)) (node (lf 12684992683) (lf 14966907031) (lf 1153061708850118846) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 122060489179290) (lf 3514795)) (node (lf 10403111059) (lf 3825639449) (lf 1603340847951945796) (lf 3449251)) (node (lf 12684861595) (lf 69823216705591) (lf 15906726117) (lf 17046683655)) (node (lf 127005875314855) (lf 129207314784459) (lf 2023655) (lf 116560447045686))) (node (node (lf 1237127) (lf 12282388643) (lf 139103322218653) (lf 3424537)) (node (lf 117110136348821) (lf 136901614280857) (lf 128108608643271) (lf 1187973)) (node (lf 14966841503) (lf 1441185969646010400) (lf 69826438324327) (lf 15033171985)) (node (lf 89464347826477860678565896) (lf 14832771277) (lf 1040443) (lf 139650460008506))) (node (node (lf 1417373) (lf 828761849185206420) (lf 15101321375) (lf 3424567)) (node (lf 1253401) (lf 855787295844221098) (lf 16712016103) (lf 16644087928)) (node (lf 12013854883) (lf 117111747289283) (lf 140203773485231) (lf 100065759117336)) (node (lf 129205167055019) (lf 15101206735) (lf 1720444884026638398) (lf 125359358771296))) (node (node (lf 1695919) (lf 105015642742935) (lf 1153045214564942032) (lf 3424613)) (node (lf 120407194837147) (lf 139100906021021) (lf 131407546245323) (lf 14227767303)) (node (lf 125906229469349) (lf 15503843527) (lf 1153052362330144944) (lf 126455112319016)) (node (lf 12684992677) (lf 16510402710) (lf 17249067261) (lf 138554169589866)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 123709890977997) (lf 3195149)) (node (lf 1220629) (lf 3825541145) (lf 128108474179749) (lf 3187075)) (node (lf 12684861589) (lf 140200551866543) (lf 139104127639781) (lf 11274616849)) (node (lf 6715398561535624495238) (lf 129207314768067) (lf 206716307046456) (lf 128655075131446))) (node (node (lf 11342651529) (lf 6863008549520194945170) (lf 9298167940976811278492) (lf 3457321)) (node (lf 1237015) (lf 1116994424628740248) (lf 8781695141208057757862) (lf 12214902838)) (node (lf 2214830105) (lf 13624713411) (lf 17114718443) (lf 15435874321)) (node (lf 8560118009301034123428) (lf 8707854109071898132676) (lf 2072701) (lf 126458065109076))) (node (node (lf 253969) (lf 11437260579666835849238) (lf 17114587355) (lf 3375425)) (node (lf 88520954929301) (lf 855786745484361882) (lf 15638257833) (lf 1105937)) (node (lf 8338730055520019054755) (lf 15369674949) (lf 16040960233) (lf 123155503644696)) (node (lf 1053944579064430763) (lf 5704818709) (lf 141304358887647) (lf 138553498501216))) (node (node (lf 270353) (lf 9076653868811560468630) (lf 1153045214430625952) (lf 3457383)) (node (lf 102815008776339) (lf 1135011022429913260) (lf 131407411962059) (lf 15033171975)) (node (lf 8412526037914533249156) (lf 14027382921) (lf 1153051262549885104) (lf 139649252048936)) (node (lf 3288719399) (lf 6510256153) (lf 17249050873) (lf 139654889193596)))) (node (node (node (lf 1220741) (lf 11879702697) (lf 139103053766869) (lf 3162383)) (node (lf 86321931657363) (lf 101717107974313) (lf 1044961022799544484) (lf 3539325)) (node (lf 10805829783) (lf 860289795624386718) (lf 15906676941) (lf 12214255633)) (node (lf 8486322024707295297670) (lf 1679437) (lf 140754200477880) (lf 116560715481146))) (node (node (lf 630801) (lf 1387139475112755220) (lf 69825498701903) (lf 3375413)) (node (lf 10268893331) (lf 105016045559963) (lf 1908841) (lf 14630821978)) (node (lf 725166411895472272) (lf 15235375299) (lf 16040911055) (lf 16643981329)) (node (lf 8560118009301034107016) (lf 13893198023) (lf 139104127525053) (lf 139652204838996))) (node (node (lf 1302673) (lf 11437260579666835849238) (lf 17114587343) (lf 3547567)) (node (lf 88520954912905) (lf 68723570860085) (lf 16712016101) (lf 11274616839)) (node (lf 55528894341157) (lf 1630403) (lf 17248936145) (lf 139648178307096)) (node (lf 4094009381) (lf 120960574849172) (lf 140204310388927) (lf 136354743648356))) (node (node (lf 1319057) (lf 66524279136309) (lf 15369789603) (lf 3342701)) (node (lf 837756402579759250) (lf 1564735) (lf 1071986469458690250) (lf 15435874311)) (node (lf 56628003282983) (lf 114362498449544) (lf 16510632114) (lf 119858847760436)) (node (lf 7449600047) (lf 122610379350219) (lf 1157564759124410592) (lf 7449600047))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x203610880708ba316042f985e489e713cc3e985a50b561f5c3ec8847101a203c42384f30fa616c43e0840909e61f4c2d287d7101e17442d587d9057e20ee2f785ea901f13cc3e985b10f8220ec07a8731108e16943eb86c1101e0bb402a88510a46170241dc4f30fa616943eb85ab0fb21b0439885b10f82211c2e886f9107a0c5c2f7883b0b820bbc1768055075610322e8c4f30fa616ac3ec85d10df21cc42d887c10a8a20f22e8c84709e61f4c2d587d90b4a1f5c2d887c10e621be42e885d910a60f0c20582bf0b89174642384f30fa616ac3ec85a50fae16c43e087310d82213c40782ef00aa215c2e8840710b70eac2e048598586102242bc4f30fa616ac3ec85a5109a1f5a427c4f30fa616943eb82ed101f211c27987d30b4a203c3eb484789e61f4c2d587d90b4a1f5c2d887c10e621be43608423084a015417688470af6213c429885710a217a242bc83d080221560e082d290a70c6418b807090a313cc3e985a50fae16ac2f787d8909f211c11a86f90d8208cc00a857b09e61f4c2d887c10b4a1f5c2d587d908b60e4420782c9109b17bc2f4484789e61f4c2d287d70b621f0421187310d82109402a82ed0b561f6442382cf03d220a2423c4f30fa616943eb85b10f82108c39886c1084a015417685ab0fb21be418c831700e220f442385d5109714942e1484988fe15fa423c5a50fae16ac3ec88458bde20fe2a185e4905719b4410c69b0d15171e342867689e713cc2e387d8903b162c18c84610bd913ce41587d709e620740e781d103921cc437c86c10b5a20843e08397072a0e3c00a807100aa03f411a84251071171e41587d7103a13cc27a81c90e621b042e382ef00aa0ea441245c790561f5c40e84f309ea20fc2f785c6907f20ac3eb881d09e613ec27a81cf03921cc437c86c107520154088883f108a0c6403883c10bde1792422c81d09e613d441587d703921cc436083a900aa044441f84fb108717bc2f3482b89e620740e781d103921cc437c86c10b46169c3ec87c1072e0e541c7801500e2015441580fd046a0c64420c11b05a120fe2bd85c30baa0b4241cc2d1025e1022415c4f3103a073c0e887310df21b042d185a70fb21f041cb883d002a19c607e84088c43183433845d783020962279c81d039e072439886f90d8213cc2eb87d90b4616b43eb87c101f603f407a80711032146402a84ff08460f2420345d789e620740e781c90e621be436085d70fae169c3e080fb01fa03d441e862110320154203881f876a13fa2ebc82b106613cc40e87310d8204441658519107113ce279840f0f82169c3eb8511105613cc20787c10b5a1f642d388290fad13ce415881d039e072440f87c10b5a169c3ec87d709e6175c28884fe8baf13c42eb85c289e715f427985c30bb60b4241dc2d10af6179a40fc7310df21b04206883d0fb2168c3eb881f084a0152415c81d039e1cc437c82c510561f6441d87d70b4e1f04207883d88ba116c038483b90561f6440e82bd0e621b0441a88398bde14dc41bc5e7105b15e427f482b903a0b140e487310d82168c2d687d70f820bbc41b481f8846103240ec7310d82207440f857d05aa20ac41687d90b4616b43eb87c105de0bb441bc40d105f108c02a482d9056207440f857d05aa0b5c39886f90d820c6418b862100e2140c41a87d70b4e1f0422d840e9057207440f857d05aa0b5c39886f90d8220843ec8319062e01c41c483951055207e40e87310df21b0440f87d9106e1884283882d05aa0b4c1198235105e0052416c6f90e62207c3ec88370c42141c280881d0d8220d441687d70b4e1f041ca8071062e208c16b4837903e1f6440e87310df21b0418c82d305ae08cc11a8015105a141441a87d70b4e1f0422e840e906b0bbc28c482d8e621b041cb838d10571f042d387d705de0bb402a481f903a1cc437c86c10b4616b43eb87c1103e0e5c41082d5104708cc11a80149043168c3eb82ef1045207e2828519084a103240ec7310df21b0440f810f103a03ec07e8819104e18843ec85a310461f5c28c8820904f140428381f30756015240ec81f021e1cc436087c1104e169c40e481f8e621b0440f80fd01e21f042d685a70fb21f5c28c88298bde170a40fc7310df21b0440c882901f603d440f801504660b3c41585010a0e14641ca87d700e2168c41648299052040408887c10b4e1f5c419c5110b9120a63e085a70fae16b43ec86c10df2206439880ed0a3220a240fc7310df21b0407d80f510360e5c28c85070fae168c40f4831841a055a417c7310df20e5c1c987c100e216b4416c3170fb120ae09387310df21b0410880710a9a0f0c3ec88210b4616b43eb87c101ea1462413c7c10b4e1f5c41087310d82043c17680550752209a414c5370a01209e3e085a70fae16b43ec88258bde1702411c7310d82168c2d687d70f820bb41c7805490431cc437c86c10a0a140c2438489002a03f407b87c10b5a207e3ec86218a9e153403846178c42180e02086030c2d207628c87d69037121c1cb85049033121c24480148c03000402086010d2e185240bc259102b1a24409c6a30c9520462928054901f16ac3ec880d8bde171228cc51b0a320152405c3951013116c203480786ce0fa2402c62100b9200e19c833709fd200606183ee8fff029c1f147fd815a0f8a3fdc2990ec51fe614282910ef1) (ReplayFast.packedGroup 6 0x155c39c87190b860b6448382f50e3a0c540ae8721030208ec351867492cb17dc33449318982232c39c46698e8a169c39644398cd2010c02389310871258e25f886492c3163c403495f810601fc4aec5fd08e9256e11388cc92b317d423a495789be2192498c4db10c919a633484db126125562c583e88cd312bc041807f0086011c28e866908f6254421a895389b622e24a8c5fb08e9242e28e8083010217dc26c85768cd3147404180810086011c33484790992126c2bb85fb06ae10d2334c51d0106020403080630aaa17bc33449098b161792334c4db0aed188e311805c8ccf1474414464b8106020448546138cd2199a2ecc047008617642fa84368bb317d43a289470baa12bc36c86af0bb215fc41182c9081e0e5c4a245d98086011c21d8947062a1c842ec85d505fe12bc041807d0ba21d0414286130b2e12fc1f48367070a1ce41ab89088c271d141428043008e10ec4a286890c26192c2be84af0db2011402186af103203f420784fd05aa0bf4053894d0129253e00880fd10d5251e25785ef128e1d124a6c0b704b5252e2c583ec928f251c4a4c58b0bd9251e29b89458b4a1cf249dc07f00fa0abc49d45dd8bba13fa432c08300fa21924a1c73d0a6e15ca4a0c22705a124fe041807d097e131c1c283570e6924f603f807d04f209fc145871d0e2a24ee05680ea926b0fec38a492d8e8a229e2d18748895f12bc3a488a7122f168c3a2491380fe01f406182a901d1229e489806300be107c21484628d1b025c49646758c9619d412c84a905fe14b42f3466d814e0942305c07f00fa09e4142829b122e1c82257c043008e113422b84370e62162c04180810bde12bc2bb85730a5a14f439c8935097e0fec38a84e90e320a642cb86890c2619d425484a703020d7440087208c1302b438a44af9226113445387410e62020c03f807d095e0fec38a80e901d60f9c1ed837e895f09e40218047089a115c21b851d0e6a229c3a085ef12261cc4041807d095e24c442f852d0e7213042cb86890c2619d4253835d070512be13c87410a12162c25f85570b2e179c344868b0d1a184c304860b0cea19b432d8491091e0d0c1f184af09d224e615a80ad057112be17f84bf04f2099c13083ef0afe0d742578739095613a438c815d03461c7419882a102761c52453c043008e113422b84370bde229a496c34307c524760ae84909227011c0218913089a115c21a491392261ca448e892d0e6124de0ae849289f313e416b493589ca1d02499c3f50e8124c604180810aea16ec2b8492f810602042fb84cf0ae924b61fa8741125717dc00d49298b0a166a493c509091d2496041807d06ce13541c14923830212a2490c01b0e81193e347864e923f16b4396491d8886246e39689198b5a1d2248bc715122b030c0744913808e010c21d84430871244628e849c921f003c008848a921b060438c490b897e15d42bb853d0a3a1ce4484c4c10e6922c62c388b0920f018402f82eb11620c7a351c6a30c7d241616c85c892070ab42ce4901905612420c9c193097923fe20c85c490d70e6c207465d8b1621aa308c6110cb923f629784a691f70a8c112824a91f3068c19648f78602096a47ac181095523ce114822b002923c6185825e8c2f185c02e452b8106020402380450a7a217c295857091df0b6c19748ed82f612a2475c29105b608ea42fc083010217bc42f46158c2a0102417c081105d026e04d823c85f30cdc1d3835a85ef0be402782f691d317142e184331021024604880cc91cf15040c884b491cb213c1cc48db86de236a471c01306da12cc25c8541032d23861d8835a905f011402380830a5615da324c479093d18de212882e8c1b18dc30686910b2d18a632486290b2d237e1e9846e91bb062413a48db8a7e12ca46cc1ef00a9235e157859e91ab14dc2e848d38b0e234627285a0919f15e40b784dd0939233623d857e91970d9c1c146298c221a52303c05d0c0e18a2464c57d0a01231e07e840e918b0a8c2d048c385d61722460c0fd05ad22fe28f80548c73184431c48878b0a221a31ac68f0c6922f615388bb89ce168200dc5851145006600d8019092522e61ab849a9023148c40848b7845a0c541684633915618ca45ac367096522ce106807091630a8c2cf469b8cb2190634d8640915f110c1f648ad89ce1672455c69b0cd918c63348630915316141f648a78b16228a452c89b0b2d228e272859a914314bc256489f86a60f7232bc64b0d46195a44ec60b0d19226e346868f0cb522660978326912f1144422489589b2166a449c60d0c6d224622a888f872a103a446c52900a9220e2c58882911714f42f346998d361a62444c5fd0b3d221e267859a90eb139c43a488587a611d2441c44d07d921a64348636910311641f9487f872e103a43ec415081121ee308864890f31a2c43bc69b0c8208fa331c225053e09d2307c60f0cc5198634d866090eb0ab42d048738c421912438c58510b521be1da84368d431a8c350486d90a21a22435c45707e521a6342869090cf08c4117801490cb0d5c1c248638a2e170a430c3670971217e29e857490432084320485d844a161c151827490b717f42cd48578b1e0d9c1f742df85be08ea429c27d030208fc255863f10a31a8c33a484f8752216a423c49f093a0ecc2908054901b0f1c406483d83a2141a407c5830afd)) (q (ReplayFast.packedGroup 6 0xa043a749c787c20f74057893b0f2b03fc20642378006001411b42df8f2a0b7c3bc49c587c604641ee4711895e107438849c38b4e16a43d049a383c614024a3c05101fd238e019803109791bd60a386f485bf057416f471187fe108437c80548e1b093c12681ef02e91c2626a85a08e0b0a34380c15d04751bf623d8351072e0d0237cc4ff03d2141a37ac1e502e51bc626189468ddb120c47140158d7a0052374c6b70dd11b4e36986f48dcb1b0437646e18d9e1b9236ec6d50dc11b6636686dc8daf1ad436c46bf8d621b5a343c6c90d0d1a0636286808ccb1acc33246558d72195231dc6bf0c7501c635780708c571abc31546278d5a189a016c01d00591aa601089a28073007401c40718d5201c2006c00d00e1002e00580708013002403840158de20052374c6e900291bd638680148ddb1be400a46e58e120052370c71100291b7638280148db31b9400a46d78dba0052343c70100291a0637e80148ccb1b8400a46558dda005231dc6f5002918ae36c80148c4f1b5c00a406780ce0052032c065002900ce0198014806300c400a402d805a0052034c069002900be017801480831954020405d8cca017230cc6810c311896340863a80031a1c000461d8d0e18aa02ec62700b91866312805c8083187402046058c320102000c605000120f6244883c91c70034471488b8b12222a48ec4c31239192e2f7864a91cf121447340b9804e02e210dc0790435270626f898e934707944d149838b0a260a470c02311c1024601780908163007c05840b3803e02ca111c081044504fe03f813e828701fc0a14039805a00e2406c0331019033601780cc833b00c40ce41978062065a05ac01f0169050603f8140833700c40cd419f8062067a0ccc03103310d6e011835a82f300840bc4175804205d20bbc02102ed05ce010817292770e9c49d42f980460be24dfc4e10b4126f609d828f065d26ee08d843b1373014c17e49b7872a101a4dac5110b8526ce1e483bb0ae9236e01b80ea916b163c46d468f8b1e22d2321c68f0c8526c62c085e6935f070410949ad82520b424d5c5130a2a01524d4c1c9059d187e30f805c934f07a40ea49a58b1611342f441ff83fe07f412c461b8082199430d48c991920b3a4d1c14702f126860a7814d059d267e0f282ce933b163c26b85a093370744167499986be0fba456c5851159265e11382ce932b161445d499385b226460ac823a931f16142d0498d88ae17b24c5c3550935262616b82cf021e209a45fc521117d261e20f85c5130b102420381f3021e213c02a498382560c8e09783ec86430c8c0358320930310cc2188054885b10b4217805492ff13042cb886d095525f6011849e92f717cc00d4979850225de180825892eb17cc494490389ce240a4b9c12b07d925c62f98886916700c4459496b8a8a0c5c2f3495f843e15142ba48e991d2257600f802307c5253626c84a2928f05744a2891c8d2f04ac1f9461f8d2e187a4a2c873047524ee19b839a9247007c08b88109243007c01183e491e7045c1f04823862a09da40cc08300fe11d2342c6af0db223ca337c5350965197e116857e8c5f1a3c337443987ee1c52187c68f0c5d09ae1358741061e17dc1358920861f1d1418784390bb316a43924439887209ac3a084af0b0a0fa435786d910460cec20782c9128e229a187c43904d61d043a2865f095e16141f68819061e1abc36c85d9017e1a122ecc58507da020403e806100be011435786d900c6011c066808907c616141f6800f07d215fc4b7847b090205e40cf837303720acc2d0430f8872206420a873104d61d04257858507da197c030805f0db2018c023893b0e2a0334048808f061e1d242bf896f081e13dc2f689090bb20c7a187c58507da023c3908063008e251417f830f12461c924a2c58507da023c05b87450e421734030805f00c6011c193813b0506248c39282dd125b0cbc32b825a9247253c16b857f10cf13f42074819895e09ac3a0808300fe010c023895d0875197e1358741095e257c3a2826b0e82161425780430d5e1b64023843b07da0fa448980c9122e1d2432f80b107c60cd443386858afe20644a2465f887212bc13587410b0a0fa402f80430d5e1b640318047116208942ec857f01fe206419e886a84d7197c13546778a5e248a135c26b1259197e33b84388ca7197c329426b887209ac33bc419083e1cc4295c3f50e5109ae13584af010601fc4ac426b8b1612bc02180470e6210ec135896b0d221a1433b852b0a5a14f44a6873892df0044047886a8a5712bc3a289090b521764392426b8b1612fc4b687390a7a09ac24088b484d714ac23c826a92db13044b1873484d709ac295496b8b16165c1fd893d07da1c54061872084d7162c2bf84af00c2017c29e84c90bda242425a85d904d60c7a4b4c4fd05ad251e25789470bd1259e02f80431237024c07f48678d5e1b644334919844a15fa21cc4af12c210e2334c5ef0a7a16242f244398e5a19a421c858b123119a633485ef123510e639c872d095e16b43a485e50a5a10e233ac2370afd10e633a874108721cd426084af12ca1a443428677129925963058596929b129c1ae83e8923f020c040852d0a5e15cc288873c920f13a415a46a3929a0fb233ac66908721cd425780450086259448f87490b0217a42cf859b0bca09e425f853d09ce) (q (ReplayFast.packedGroup 6 0x2dc00f801d01a2038c358426384f205ec13186b70d2f0c2c12c45598aae0f5413c8007000a000c55786e10afa165c25f897d0d8a1304562455787aa09e4003800500062abc3708023003e155c2cb84bf156e0f8c35e83f507a61b022abc007000a000c2ab86d50a5a0f5413c86910d12171c2d78655045a1adc2ac85a30da61a5c366c5ab0d991a5e2968007000a000c55786e10afa008c01085350d0e129c28884c1155915661ae88130d4215ec185825b0b9e02dc21e83f28aaf14b41ea8279000e00140018aaf0dc215ec2be8023004214f42a285430d0e01c42ab84a10d8a13042cb86910b8e129c1ae84610d2e17a22abc5570ab22ade011801d07090f56003800500060f5455d492d87a60e121eac3d5000e00140018ab70dae24b416c82e505b61b4c32a85c30a221b3455f85ab0da92b1652086c89587131c480c15d1202165a560c12f15812afe2e185110b8a15ec025800512d6075455f8071063217a4560c12905a52afe024804d108a225c22d8434957b007c00e813d02560382496c0050006001c55b86d7125a1b54003800500062abc370857b0d5e008c00f801d07f20fd435886c107a603ac4d2844d06fe04f440685e4925b001c0028003155e1b8414883f90d6224b451186e8925b0c2c00f801d12592ade1138ab715721b52496c0eb01ce04c405b892c9577257400a4ab98b5e1ae255bcab9089a1b0455d8ab70d612aee003800500062abc1fd86e0957315ec2f485e50a8a150c4b98070956315145584ab593a61b4a557c007000a000c55786d30bee2ad255bc049003e007408f4ab58af6228a557c4e5155d288e00f801d14452abe2bd8aaf0b35047e07580e7023e0502559c95d08692ac62a180708c030d1c1a28600955f168c2f986d4955b12843624aab87821032554c57b0b3d2a9e056824c954b0bc4179805491b3170c2e0849d02362362551c0f508192a8616881e705ad2a7e0b7849c95132a242474a9d862a0b3a279c4f30b6a1e8a54dc4f30f452a66398800b00121b92337c4810cdd2a5e1518270952b04940664a93806e0e02548c4c70b2d2a3e005800d005d28be1498a2e951b14d425a4a8b8b2215fa544c34307b929de1a18a76950f17ec2e24821904208f204cc443147d000604c800081370a3c04d4a85882a0f82541c44f089628d2540c02500521bec446c15d0355149e293888c94ff06bc0ae8732903311ec28b802100461282257c81900fe020c257847694fb10a41f04a6188f2298253dc429142529e620a8a1294b70a5c52d4a0989b611ec45c417d82fa12a230ec61d0b5e1e2a30ec61d0576274a30ec5af0c3a1fdc2fb85af0fb21fd45048a4b87ea1efa504c5af0eee1fd414987f705b628bc3f1851d14121a2c3208a4a9413165c25f84c514121faa525c7770fea0a4c16d8a2f14961f8a53bc09707c91c262c1870894d329a42034a758a1e126a539c1e70a0124462648479122129c616d89bc94df02dc42b4a6d845e29ae244857e94d304a42064a67821a022c0584a65898a0604531c8170b2d149629285c894c3132c3474a5f8a2e172252ec3f50f1d187615d89d30c39296e1828a5694b30fec3a64a5785ba04ec1974a558e3a0024006800b0dad294e08a80ea94a3030c2c98272949f0aa44e04a4d8986124a525c23d012e290a524c00b0cc9291e00586e0948b0d5c2514a4386ae0f8a511c0c301cd284e1ab83dc930f161c509461d8576188c30e871d0f12288c4c3877c94831344347461d8c3a16bc3ec4a2987ee1d7250ac47b0939187651485af143e16bc3bb83f50fea0a3450381fd0b0a2254503859b0fc61e74382863f102609640c08a1483fb0c043ce41af80ea01e40d741f983f207f40d441ff84b607fc30e80b8947f164c5094a3d8e42244c38a490b92161cd251dc69b047928e624481c70a0128de16d8135065d027604e823c9453188c15d85af0e9228a43fb4a35801a00240184a338b1e0fb2518c3fb0eb928be0ae84c70c5318a411d4a2d8c8608f4515c09707c128a64c387be930b17144c285c0944f14642e149e3878224ea4c3c41f0b8a17040f98921130e289408b8055109e103404589e2944b107c1f04a238f02006c1fa878694430fd43fa4a1f87ee1d7a50ec3f50f6119fe118857e80831434020867e9437030c42b4a198e6e1bfc30b4a1782ba1a3250ac4cf0fd51a36455864109261a3411f4a1381860fb2508c59307d120062c98800941f127c24d81f102e5283628e856c82b7056c11d48958b0a2252505c4d90939282623c88b8940f161c154859e940b14442e0472d8e5a0034004800b0c75188e2d785b50f99187630e862294070a6414887609403280414482930ef128063b0827f0ec51c1616d870493ff16bc2d687a093fb070c28149fb88be118400649f993ce0cf41f749f783a226224fac7e3098e1dda4f9c20b041e055a0c8c191097927c60e889ab0a0127be4d584fe93db01bc1e085070df2074a4f5c4d1096527a62d485a50f51279e019802f07dd27962d385a50f8d27864f087f10a161f8a4f1c12901fd278624787e293bf142c247497d804225f24eec7770fd623d43ce49db8042007c12749d98912275e114857e93ab156c2b084fe93a716a42d187ae93a3121c2bf49cf86a60dfa4e6c4830965272e1268253045205d24e4c9c90ec60a0c3a549c9852e) (ReplayFast.packedGroup 6 0x1ac600189f08d5b000c4fb40678006019a353c00313dd1986001871080cb000c032402f800600ba034c00300d100c600180308c77000c4f34033800600ca31bc00311c518a600189f88c07000c4c0459d800622fa216c0030859156600189888a33000c4d5447580062042236c0030c6d0fc6001884680ab000c02a43d58006209a147c0030a3109860018834846f046c08882d283f70e9c1cc41f983ce098200ec003003907de0f281d282ff09fc3144023802a00861fa86e4803f093412882ad02e900762bd89e6802f17c42e0400785ca16e2002c17f03f212a2001c017000e0014001801d0d6a007c15182a111f21b8200fc01d03ee1ad200ec01d04f2001c002800303f60a3c35f401d802e008c00f801d000e00140018aaf07aa1b841fc83f50d621b04061859301c60084364836707e211b41bf402180421b14003800500060f543708aaf07f21ac400b8a23054a1994263815d0b2e1a2c455823707ae29321eacaaf157e005c1fb86b1055207ea1d1c4810a96155a170c2e102be090211bc0210d8a057443b421985b61bc210bc0cb04ed07ee511801683ef08dc4ed4137880e0f2427f41338a9a116c2f640718bda156c2f4404b841a0662010c02102661b52010c01703ee1b3c2c3804b004600842f984d90b3a127c32482a7026e0c6c18e822300e22ac44d985d083ef257435e83f50d82136c2ac41378af2005c11b80050bce17a45588545025a066413b4133800e001400185ab0b461b6440c86d281b707ec0fb832c809b03ec204404985d6094200bc0db0d6a1adc11b8049003e001c002804d0006008400b82ff06020c2c32a86d5026e094417586d312ba10ec1ea8217026e036c35a8003000e001411b801f0042257435e86c1049e04cc34e889d120e1b3c15783f70d7d085e16c8237000e001400185b90b4a169c28486d90c7614dc10b845d08b601c456381cf080a140a10bc5ed0af224841628408826f1adc00b830b0daa17d400b86b706161b5417f89a4802f005c099c0db0d6a08dc13c89da802f036c35a8237003e001c0028003004211d432686510c9e194c45586610b8e196c34a89070d9e093c12882ad055e0b6433286bf065e0cb410b8219026604ec09b86c10d7217f435988870d0e24b43628abb0d5a1a9c00b84ab09520ee44028603068e123c1d180d307b124b6011802109b22ada47cc92d0d7d11d60038005000611d432d889d11f21b84483c0db0d6a08dc00f8007000a000c010824f146e1ac415586650b2e131c48386c4925b0fe455d48f98d6e096412d80b701b61ad411b801f000e00140018021049e0ab4332818110ae1b22366c5f7110d11d635b825b01b61ad411b801f0042094416c84748d73036c35a86b7046e007c00380050006008412782ad0cca060436486af8bfa221a0adc2e102b5090e170823b03b3076419640db800e00140018abb000e001400182430da624ac06d86c1000e001400186ae8487090c36646af87ea1b8234fc1cf05ad090e06d86c1000e0014001897b048511d64be832e84af09ec34e869f0c86193c308823b11f2095a06dc003000e001423a86d5089a162c06d86d315721ac435785a70c7622bc4aa80c10bea242440689a488eb000c002800701b60c0e2d186d281b7000c003800501b61b5418184430b5a18ea181c5fb0d6e036c36a830b15721ac40018007000a09ec00f801d08ea15e42c2858f0dc21a1c18185970d121a5440986110b56096c36c80b701c604c419782d9136911d635b80db0daa0c2c55c86b10006001c002827b08ea02dc12d86510ca6171c34a83e906ba0d9c34386b9000e0014001859f0562166c33284bf11e911d655c86b1003e00740738239003624b415a43bd839e141a09ec211064d036e55c86b10b1611342f885e50bd2084455e813d01b603041de8474827b1abc00f801d01c60fc409e880c957b2ae43588abd15612b1e0e7831705ad2b160ea82d4813b0b8c04e48ef84f60c04477492d80460074274892c9573001c002800315721b8451bc95d146d0ef61de80709573001c002800315721b041fb8aba87ab0f543604abf8d822ae62728558956f127c2bc859a9567150410384b4920f008c01084bf098a241a557c0050006001c55d4aad87f61afa51bc3f90d792486167850105b214242dc49078c921b22181c023004212fc260849f0d890b061818a3684c717c42f242618582074a11bc007000a000c11b82630da617ec13086c084c7098c366c5a30da91ae637085970d6712fc2acc3d3156d09860038005000609822abc1cf0a010f5600380050006104420989210029098e11b8003000a001c2fa86c104c32abc121c6e107ea2aea11bc2630daa001c0028003046e1b4c2ab857b0bce17940978007000a000c22f80710b5225ac32a423787aa155c2bd82630daa179c13085e5025e0124026844d08ae117c038896b046e090c55985c484c715f4011802104c61b14250850f0d99098e1ea85590d16190413186b3155a0f5455789068d67001c0028003155e1b84112822d0dae1ae44ae87050d7a1acc1fc82a50d61098e00380050006098c374822d1571098e0038003000a15ec2ab857d07aa1564344881304c612d434386950c2209e400e80210616096c12c81810d6606e410a8331026202dc12a8aaf003e007407182b7155b089c55c497d8262)))) (q (q (ReplayFast.packedGroup 6 0x182c39a464b8822001a305c35113ed1236158898e81271c642468093127e1d02304c30b0d891236246858b114d12360498741091a1ce438c86090e420a242cb86910b8e01cc39a804500c2017c03185a50b4e16a447a857f0e7a1cb4392835d046a08cc37e862a8c13164c304448d8126123448b87408c1301cc39a85a50b521cf4392822d119912362d187490a7a01842d187490b12011403987350afe123426484b4891b053c0cb409380e6255c39a4073925e024c3a4848d0bde01ca295c14702e901ce3a0852b0e2a250c3a2864b0c16142c030805f00c62954172848d0e820a442ad86090a561c5402284e914821c6439c815d02fe01cc390460b8c9618243a0852b0e2a018402f80631286295430584e912021c6234cc1d10a01192e32586090e82020c03e89650d1622ac1c28343091d192e049874901060204284850b131215c2246c74101261d2434c84bf0c96123234cc7410a561c544178699128712bc39883f504d625743944931815a094234cc4af0e621d14498806100be018c52a829105ca259434588ab0d32190400384110826123c11e8a770e5120be417874091b7003c059485f855602b446d482f81261d24417873909a2217a417c0930e9209ac2578731008a018402f8063094a0fd4394858b105e1714355857f07c219cc16c8685012e21ec52a8291047924c604989430e9114ae25787310a5624be0498984923f089c2ec482f905e024c3a485ef04d617042848739010601f44ba83850e820d0c4b6848e905f09ac04987490bde170428484bf151112360498749091a020c04085750a6e20ba465c4af07ee1cc2355c34b07b918263a084c10e7212fc041807d11950b863a084af0c11090600880b080e7030c26089650d161904455807f00fa01cc030805f0d56018c07180e912fa025c1528a5505c21c640ae8ac3149a09041d082e305ca010248bc4af0e620fec50d871483b7076c10d46cd8b0e2312049c6cd0125205e1128a968d9b01142d789670e491a9614c8a9081271c8435287190502205c47687390d9a1d0454886890d42024a476c2810986060425486790ca61a5a366c6cd122d205e40b8739122e14b449787410e421a9438c8281098e245c135806100be018c4768a5502ba2b0c0bf8509120923b62d785ab0e4a1cf41758832902f1c8448b852d0d4a1c64140830b0302247c2fb8741102e23b2352c08301021a9429689310e82139c4d9857492631c84352852d050a23b434488130b2a173449887390a5e1cf427484af010602042ba85710a2217fa498c0450b1e134c25a817b0d2d23b602285970982290439c46a58e42020c03e89c70e820a1404986a5113a165c25f893081271c84142830b00c2173402f8327008a018c2d185cf0b5616bc2d68745087a1cf4392872d04d614442038409072e03f4049862b03a224b428082cf14aa14d416c87390982165c0bf869102b2171c4768156938f09ac2d5873d0b461d142fb8a048e3b025c11e80ad0e392606172823c92cf164c32f44af93021d242578916921b0aa42d048fd850a097a049c09312ce08cc31548a3872e101a022c90d0e8a011439884af8bf612ba304c3f50e6114ae1fd8740808b228c3a080450a5507760ee832c894f17c42e2404584d615e44fb833907c2129c244862b01120fbc4f3873500c6018402f826b07c227dc19c84a7091218ac0538a5511461d04240873909820d0c0518715052a165c34588ab0926057438c804502f2020403e835d06e625fc0bd81b8894f1cf430489e70e6a228c3a0808300fa0e0c1b3873909820d7425385c70d222592253c9e70e6a228c3a084c1121a1d14041808111fa129c3a4852d0bde15d2304c26b07c227dc45187410af212fc1b983ef07d202242748719138e1884348859705260a74304871c938f27dc1a189e70e6a24343a2826b00be018c24784930a1205742e085c9104a1c742fd846305d6271a4fbc26b07b927c617f89bc93cf11e423d890d0e8a136c041808100c2018c28e85710aee17bc2aa490d84d6243249ec0fd05a9243645187410af2020c040807f00fa279c238873113e20fd41fd87290e2a284c4b083e907da0f7451f80a30e6a1ce41ae833d06e60364390862b127a052c4bf81bf121927c64f3807f010611c439888a30e820f8429549ef8a161242070c07f00fa09e407080bd050a1c824f3c8a700be018403184570b4e1cb24edc2d90481228e45185f30e9226ce2fb891693570ce41ad499781fa1032451c5791145250e04180810a12142c4a149898a6e1cf24c2c97b0e9126062fa84ae92fb01fc03e82a101d112ee2bc84ba92bb02b41f0492d85d6265a490c275009609ca483c1d10a092366127824b022e236247cc2e705d20152471c22908fe093c125849d093e045c1d988d983e60152418c48909de07c44188558917f08cc11a86e890ef15ec16882d70236079c02a4847855a0abc01c4835876a046c02a48278b1e0d9c42b8a410976273405f8485006110be408842f085a11d440cc2ed0b8520462e285c105de11d2402c28f05e61712388c7210016002400686e88de3258442b812d01991b56114822b00391b3e55584088d931c54005800d00121afa362c27b04b1000e0018aa48d83000c54146bd80062a3a293c0030a4d1ae60018a268d6f000c46c46b580062612359c0031469) (q (ReplayFast.packedGroup 6 0xa9c01c4a238b0a0fa24d4c2ed1351129e21484a6943317c44d2474f85360a143a749fb8b6616c43d049f9901a279c4fbc5c30b8210c400141d783ce075a4f6c5c50b82279e2918002938f0734005447388e2159c23949c185aa049c08049b585de26ce1768054935b17142e082ef0a4d24e61768602885f17bc40841e1849624e412841df8bf610ba0eec1e103b907660ef81d8931f040402a812705da07141674989859620c24c2c5390a7600224bec97d090e1224332497d89fe14141058539121525b61fe89c2906b15e440347db81460f823b6c8350eda13143ed48358982131c3b74007800e20d2423c007108d21de0038876885f001c2174811800e2042471c00711c5000e00380028d83001c3604527800e149a35cc0070d711ade00386b68d6b001c35a46b1800e1ac2356c0070d591a9e00386a68017001c0054009800e0022006c0070019248e00389fa8c07001c301459d800e1672216c0070859156600385588a33001c28c48e9800e248a406c00711d111d6003847488db001c23643f1800e0fc201cc00700711816003880c80ab001c02a43d5800e0f52147c007051d09860038260821308ec11f849302120e84302415f8982057c24881e104750d961b283d892cb001c0238009001a002c01983d8922b0a9448a49638a22140a339c0070842107402a4115822a0f820bcc1ef02f10f1e116858b1106113406480cb0bda0fa41e386850ce6082c16b810f0201255e2fa89a4928707c4128493f800e00345234935800e24d4230845f001124d6003846108be002c4fd86e09267179c2ec827691b30ecc1da83e4893f001c0b78a9f093e0ecc46c492f8af21d8a492c5fd003523e600388f8923f07bc08d82fa922f07cc0f882529227001c14785009217001c0068a48920f103c32e840711eb044435948ed87da21ee04480cc8ce70c5c167820b0bd90cae09789ac835309f40c084c302ba124c3358673102618e443d825903520cac11d442b8af615f425c89cd041e065a213c007084e10ac02a48cb883a1032459c8370fee169c3e648378b4616b43e545bf8a22001c2df8805105e170c17882eb0c0610b44ff879f0f4620dc3d748a78a0a13fc10581d2906f0fd41fb87ab0b16235c3a845df800e002c004800d0ca916fe0038805105e0aec31189b505e2000c08d85bf075220dc2ef886490c313fc43085028bbf15e42ef84fe906f188c41b85370c45219600385370d4e140c2f38861891220c610481d2905f001c211842500061ae2402c007100a17023b1c00706ae284c24d849f138a0ed40f880548e930efc19d83988e8b004c1c981d48e83135c430473d819209da359c1250d651ce607a82d48e6b112c398c36307d106f627481bc81d3039c0744729843a15ca392c0c700c91c8609580948e3b001c1cb838f01ea03f402a883100cd14be29788ec8e330ea41cd471584f623da37ec7a502ba1d9216fc2df0ec51bb6095831e8d8f103c203811101fd1af6027843a8d67023c07f460b800e17a430585e48d0b001c00486bc8c970be4207840702220ec421d4143831609c2073c1410286044c01b80e68c8f045c17e462b854e0b5c0a681988c53001c005800d00121b4a307c38107060eb41ad460b825620320dec0370379176610780468977032c1f64047800e011a25bc00708c227ec00580090e2200c40178276895f15e43144439800e043402a43d9897612da170c293158509ae3638a1884330a3410c415b851a056a12bc3c913d907e62c786ec832312140c841f78912241a0b1c22d1539053e0a981f88167051c0fb407d811e2a52039c00700160024006868680c7001c004800d001618da030c0a30129017e00388b2808f002c359400780e61cd426d8006808b164c2bf4007800e01cc39a886500f9001e0a7806300c2017c0598a5500e61cd42578731008a001c172850902c6127424d872902b20d0c20988cb04ae1c8413d80930c7e191c409860f07ea1d041ec8097008d095e003850902c61ca44658715095e1cc4489893282c701cc39a80451171053e3a28073121502ce0398735095e1cc4059874112ae1ca41fb8715055e2702059c4af0e620fec4a1871481630b94049c27b0475020e119857e810308942c980c3054209d203fc00f0161001e0498729095e1cc449980070b0a01142bf407d85c21ca2023c71500fe01f407180eb147a02dc158892504ba1c640c08738800f024c39484af0e6224cc00382350bb1001e48f800680870abc4c74007895e1cc404987290872024c02180b3008e018c030805f14aa1c6439484af0e62104c03f807d12260b9400380e30e4201cc39a808300fa02dc12b83010e4a08cc315834d06be0dfa023c093095e011c02185b7087601cc39a84e1010218ac031806100be168c2d285a70e921cf4396839701c3115c203409380e61cd404989570e8102060398735010201f40b1814f0371024e2578731126a182c04980730e6a192c0b1862b01460384135464b80c6018402f868514aa024c0398735010201f432586fd00e61cd413c89630b2e0b9434586410e39192e417827904d7018c030805f0d0a2954172864b0d3a09ac516464b80c6018402f868514aa192c1f0482f812601cc39a808100fa1bf626e81be8d0b182c04980730e6a05bc34286fd015a0aac12746fd895e24d4398460b80e6) (ReplayFast.packedGroup 6 0x136c4704b598596103a5abc12b0d092d561ff85e309fd2d4e1448a6496a315fc4ec822b00c924662c68918936f00441cb89b6969f18743d74b4d8fb22d2e50f87be88d311142358469150e00325a4c41b00a92d1e1bc8a86968b1ee42d587be9687046408d825096830a7c590404589b6011259fc2a116412cf61e4800c9677025403243298f361fa43f98a650ee901161b98045064b162c22b83e8808b01140708373064a04bc1ff8455165a0ca43428b398b260fba192c04506e60fa450883eb0af204ac5838328808b139459c812f01c2011420a8379083e102c19285ff150f08445434b3981c20dcc022842108161f6c50883eb127604ac03783288fb70fac359840e8817115c1b98954864308bc118806884db01b4093893b081d011607083b105f20dcc1bc88e113560044205840f0fb60c842c9804504da0fba581c20304222c0a4dbc40b081d1f6e09785db0bc6116c543800c8817044409380fe875b15740fa40e189b6038212bc8f904a1038612b8b17167203841d68b1b064d095e22b8b3881c3102c58b825701c20eb41888b07136e15e41b987db07c221ec1f74b3984ae03841d68b37914619c459ac02f00660faa599c2850b2d102e12b80e1075a0be42058997080e26dc59883c9001a005403484e5127e110c1fa8a989663140c165840c936f0844401806684af136c12b4947936e002212bc3ad01c2095c58b8ae1128e0eb458b8b3116360ca2598c947075a038458b880b001a2cbe0048b258d0a00cc32e4ae195c210224a3c3ad01c2095c1088b07100615e40338373164a0f8212bc2f908162cb44a3840704ae0f244d5805310c1251e17c894708192cb610889fd10c12cae01186e0965300241e08996964f19c45918406964b02241f74b1f8fea2c7c2cb466d845619b233bc7ef0f361fa433b877481c3136c07048099406165a075c0e304ce03aa2ccc06f063d038640483ad15a603f45918407057e17241648b17164a0384193813d040616640334b25862a2bd2591c93b066e01a2590c225049d1bf637e877a963f1e7413f878a963711542c98b1e95d70aac126480990122b4c0938ae195fa0f82404caeb05f2202457085c10bb62c6c20583ad064e2c8422a800c96430be420680fd0b2618ea32fc5870cbd202658d8af505f2102c1b988090d0a197258dcaeb05f20eb410883170406103420380fd057e0b2403385c90b312c06148827b0f31166619c83790ae62c042cc857e95d72c6c17c840b16422bac4a34b2185f210324a3c00d0012251c1ad4b1f801a002431d4b1b85f2103458d8407163e0c841b98b208b6716cc2d785ab0f5116ce3d785b30fe12c862c983ef0d66043c2e44b1f8bb6170258dc2f91636101a57ec08b15f92c764f487ad0b661fba58dc20304220de42b984e50bb62c0a58cc7bd07ea1f5a579c7ad0f121c143ba4a9787ea1f3a1d6caf3162e002c54b83ad15a60afc2e48af3162e002c18b8af4875b2bcc58b83ad00152c5e0978b15824e10221d6ca9707592c461fd875e875b01ac1d6800f07c22bf45694a9789122c1a1d6c4db0759072e119820d0396055a3cac3170632002a1d6c79515e6004c1ad82f9075a101c272812f0016080c18b8b11152d2c4e3a785969623172415f840c952f2a5c58149e18fee1f8c4f08b0c961f16ac3ee4af595c62bd2586c6a50eed1e5626d87949617274c584c5af0f592c1e10882090a011e56009835b05f2102c028800f0f292bd657a87f695af2b5c3df4b0595ee1fd2581c5731603110c2ff440b825e049c2054aff863a0c6c0054afd821a03fa4efc49313be1e140ae877095e711545794afb9402165a57ac5a315f12bce5798af495f316ac3f74af78b561fb24f0c82b13c12bd6037806d0e62164c1934af388b62024578c3bf12a92bbe2fa846e95db1fd456ccad90f7d2bae22a840695d3088c2ff857295cf1f843f487750f3606a43c44ae5890a203a571c5a30b4a1fc2570c40b057e1722177c2ef00a92b7e2c783ee8d4f01541c786a68e7323e439c4add8256049416b4adb88420f82436c15d051a06aa254c4c1095221b42cb4ad987ea1f6256bc3f508861f6256ac44f08962a760058a9c90970bc44254049844e0122569c6cf12761032568c5390a761a122a3c5470bd92b3e2be824e959b12042a3868e95971ff405683e10762180c001816b04a52b264aa83ed06de03043424a7786ce29da55ec4611579209e2688826958717bc4fc4abf817e025255ec45f008d2aee2268668957308c4117801c956f11e42658762842f04a411682d70656079c0ea419588c2117c39e8195042e15f41178aa50979085e0ca8277042e0f9c0c8473d846200240ca873c956308bc032492381860fac4d28909063a1812421c5450bd915462a2884286d300341b4892286cb15441b24aa586da00ca524c0cb1491085e10b82770e7a29245418aa5005d085e18e8216955f0b941974aab8bb212e2552c36d09792a1e101857293cf17044f38a86953b002400686dc952f0f2409782110015229e1cb88a6952b15342f64a8f844a0a7c0a14a8980aa0d641ee4a83890a120c0174a7789ae0f62524c5510aa61a12491c92307e5291e1b183ea947b0c542f64a3792d6179c2a186848ad315a42b081f4946b0f841ee811707660152516c409080e03d41c780548d371a6c11d4a278552))) (q (ReplayFast.packedGroup 6 0xf842bd82de93e7265c181499f846a0c0e18186dc858b10341628504926f08cc4cf485988ba08d407e8ac716510eb627484db092e102c05d8a2d0392102407d8407072a13440228343097e216416788c901c20eb242cc67110b207bc23884890d5a27cc00544718dc21b5c34086870cca20240ae8b788447088c2b9440b89d22e0405d847113c6103407a840b09b6125c25f85c906860bb402a835316c22bdc404868b115616ac3ee8785126e1dc2238c4d1081602ec591823309b6125c0228343097e101c2048b2b06f213a42ae80fb01ea071416782d905da07b42b985ff08e204fc51f879795ce16943cb4b2b880e10241d380f500a92c8e05d8b2713c6265c36c84570b561b723cbc7ed0fba1e143b8879702ba05fa582c1c502ad2bbe3f187770f1606a43ce4aad960a1dd24cfc1d105ad125e05d8045044e125c55683b107b619cc47c899f04ad2ab627280bb092e01144ae83e1015e029c5778353044e23e402a82cf038a1b8455686e495df125c05d88c3008a0f84057822706f20d4c57788f900aa0b3c0e48af4892f2d6c27280bb1186011424b899716462cac0fb8b8188162bd25bfc7ed0d4a1dc25bbc30b0f312c8e05d8045092e2dda577c44715dd1a9e29b86a6892f089c1d382f911f2125c167894104ae03f421c81c9038a2c8a517ca2f15a624ec5bec06d15f92c8611282a3164215fc0a5870c8177139405d4979830225e2581c22b16052dde221840696e70fd43e84b6f811e00ba0fec1fd0f5d02ee26d80ba96db02ac1f04137872a04da5b2c2910f152d46112829f049511161ca8445080d2d1637e8054960709e415a822916d92ac602780f300ce074a2eec5dd080d0646180878e80c7018c0c88636904320842cb49c7811200ba4c2c2b90e19082e27f820b0a0923862a789fc8ecb050407146fd8a9e070c280423184622ac22a3c5890a8d15761e1893a81772d141b980bb160628142e4855b0dfa0d4c5128003022e0bd451c81e70aba244a37ecb0316f915762bc82df87de022431d40c58912271c28040bb88162d141a184bf130a0ec447083db0ce61574274837909a22d9403582df16de100c27b84fb0dfa2d44134857b00ca025438680c501760ae2134c22904d11bf630e87ab0f4a1d9437e87a714062de42cb426982ca055c127826903392dbe5b7806501f2103c0968b7b045602525b7c489038e141216fcb650bfe272451c857300ca078c0f581ed0a0215f459d8251016e031430e832905be1eaa5b2c5ff16ca14e45bb4b65947215cc0f181eb043a07b428085030afa0e541288b74930b13a44c24ae9945e0f8255aca69071e01ac4e48409025a112404a8b6f15d1272607780f916de01524c2c373130a29a417c83e108b2102408686b307d526165b28b4509a22724296853b130a14e4005890b00e624fc38886810532060425449c9968a13442058b6506520dcc0228b7d06a60f845178395156a2dcc24484fd139228040cd8055043a084a5bec35b05f2014420684ff0d6615e41f74b65968a0dcc5b28b7096f718744e987ac96f320ac5264b778a762c2c54e4b738a022ad44e38b7303862dd6500862896e701540e980a500cd2ad605780a700aa28e455a4b718b262ce42bf80c9091200ba517c40716ba1032500c0091216177c49f8a550d020b7451742df94022bec34586891156190440982df0f4a1d9437e8a4d0f4d0b7e47b82de96df28e403249c980a20d6c1f080ab014a27245b6c6870cca195437086e9060229925b2c225045e08c436b86d30cca1a0432a82dd145e1b825b0cad70fe92d760948afc93c327843fa47d58faa1d6c1fb87ba968f1fc42d287f6968b102c2d94b3d860a1eb2582c15d0f112c0e20f88e0958b002407f455d882a2382194c7ad0fe61dd43cd828906020ca2297c7b908d30fd43e94335888a0f2a022c4e5008903861138b64808b2d740228b0304da14bc24b80e108d211b41768851001a0cd419b84550ab92146104820303e911a62978497008a2d74581826d066a0cdc07083b110a2106c02a84690abb103c16582bf03ea15ac2ae48518a5e03841d8804516ba0cdc19a8b0304da0d4458280130876013c07a811b10a20c441168ac4960b0c5c5b6800d07760f3c207811108752c0e19c83370a0a2c1c40182cb081e04bc59e4a878b1e0fa2297cb5d069614ba428c5ff168e0c9a335c22d151514be5ae8339066e0114070866b08da14bc310c1c90a0914be335804501c211b420c84e909a20de45ae8335066e0d0c1768b6d097e2d841048203062207d40ac86210fbe1fd43f687730fce14bc3cc462195b22c3c24986210d222d14352876b87ea1daa335c0e1076213440228b5d066e0cd41bc8b6d09d20ce41a184bf1606192c207841b0596015440d866a8abb15a40fa8a870aba19de1e5800c8cd70afc1658b0513c2259c5b08b0f040607d40ac84930cd6188442886910cee1a942d28770960701145ae8337066a0de45b6812f08aa2c0c0064b6d862e0c64006845b0a860f2a136c12f04d92dae2c78b698afe2d9e11a82330c75277e34588ab13bd2d76070837906e6102c5ae841f082a01142ff8a8716c12d961198176967715f42448b3a96c71a1456883950a052d865b08327025604bc1f54b618626284422a8b1b80162c6a5afc457064a18144844257844e095a5aec0e116b7) (q (ReplayFast.packedGroup 6 0x37e3b880050002037c05d82e2888b11143d142e389da168c3c286d10e861dd43a88789155a0b8a3a8c7fd1461037e22180de876f144c1c783d106a610741db447387f61c4a222c3fb0ea10e8603b8079066104fe47c822707ba19cc0e487e50a05037e20a887d11be11cc22288a30ac2156c085811d0176037c09f80c507be028c0194001800a00043db87710a1a2dca000c4db000a00041d087b50a1a2a5a2dfc9b51065102e30e87a4874314343b5850d0a2202ec3ac85b709da16bc3ee87270d761e7c2df877d08160b8e17082990d4a1a2c45586410476056c52682e3074201022dfc5110006189c11385bf08da156c0e489630fcb100c16a47598a220e3c1e88423076d19f61c783d1076d0bbe23489a905dd189e00185c88a1b10642fd8a048003136c0ee80010eb10c160458250800319f414c844309b612fc2cb86950c221a444498005060a0002237c8f9044e11a616882cf01ea186a182c4bf060a11a2000c0010b461ef200cc81b0029000625f85970d22171c255868b115600641e9850d09da168c00087890c4e2994237879a8ed71dac3b347dd87ea1e162d78a9a8ee3168c3f4450d8a2602ec28647598b461dd2237c3d30b2622bc0658ad10eb214542b0846e8eb3164c50883ed06c60d7c06480c5166919f62d18b188cf71c9c1fa872e8c4f0bfc59e822711f20b3c4cd82d1039205d421c8250860b01e403a84bf035a060438f822500f201dc18283308c37072402a450d8a260e3c20b83b6860b01e403b82ff060a0ccc39182d9059e266c16881c901fa15ac4518626895700ac01484aa88d31c6c1498a7e868b0e3c1db41dd8b461f82002c4db000a16ac3ee81dd16fe1a2c45580450ffa1d641c883fb0fa5011625f8343124e01120eec7b915ea0424234417d83ca14aa084c4190bf6279a002c4db097e2bd42db85ab0e761c0c36587dd0fca1e143b882e102ba0a4c284859701761a2c32089db0f7200060ae82930b2e1a2c455849305c20e8434885c71126001434a86110c8200042988109061a0774286867d013a186a084c2930c3e19ec0af850c8003057414985970d1622ac24983450d22171c32082e102fa056c0848001047d276e20f83e50b92025c4ed4b2981760f724f7c41511bd11be2b5846e86ff05744f740df90fa0f4c20a88df08e6158408e810b017604fc1bf80df07bd2c3e064835f00651d2e14c829b0e9502f605e802e95f7044420749e196ee1fd2209c4130fb1277e339840892170c6418a83170012242a4cbc39b132d24fe594867092170bfc18b83190e2201cc49f8b53121526be32786c4907f116c41f49ab85a2100403849598b1601c249ec2ed08d922fe189831100151f6e11a893c8f2f0d7c1a04729938e0f8a374c0fd0ce22a84168840f0ce615ac08d83a90875038637a80e102e51af6004893e8d0f15ac5164677845a22fa2abc53b0aad15ae20b8b48892f0e5429c84fe872310541ee4379954219ca1b9c1ef0ce50d6e1c8800c866b014c35e42f98fd21dd43f98b530f350b160f782fc83531ba434386e116a61992070c1ef05a5035e00680fb081d02ee26880458176136c17c82c50e52035c212804506e61f6a022c0bb09b60be416283b106b61ca406b840f01f611b4176837906e6011427480e10b85066e3f3877303521f7a070c55b092e038206bc4e50176136c16283b106b600441bc82f90e52192c207841b01ae066c07f811d12b1066e02282c5076202ec26d835b0e52192c1b980d705f2103c07d87970bea00342a285ea81af0b1405d84db0e52192c20d82f906e61f6c16283b10176136c4d582f906b61ca4325841b00aa18841b980450686259c1f5840f00fa004c25f84e913c2066c57b8b0f066a156c44280d7133e2b9c4ef8afa879f1d9c0c0878e866b103c07d856b066a26bc0064335879e0cd22b5c56b043a19da05dc0bb0e520dcc511499f84ae089c0f2899e8f2f150c2f58567079502ee1a580ba892f070433b40bb8e520b141d8835706e60fa42bd85791422107c3398045068612fc05d849709d221dc07e8403166a18840e282cf05b21e5a42ac1e70a091ca65ad8729008a0b142008b7908da2cac59185b305da2152394c2c516f211b4595845b08ba17bc1bc800d0a8a1ca20d4c1a90f312de65ad845715e92d6e5958339058a0ffc1058b2296570b1402280bb07622cac26d835a96570ec420088770ce62cac55082350c752cae11981c505ad2c8e22a84590019205e2c38816956b089c2bf49f38f7a26ce51487d6869318743d642c5858a0cdc2038457058a0d2419b8339080a16ca205c77d02ba1d9a1a4c2c506920b1419b840d01ea102c4d985c88817115c20540e181c215a24cfc8f9059d038607082ce92d3062c10947fb850a1fea205c2c5066e0ce42028af487770eec1e48572880b29a409b820b00190eb62c085f312d50b361668504858b139427489f3008a02ec20583ad080a136c2688497097e0de4162440583ee101449b42c585b20b142bc857d08e2265c37086d7006200bc332868104ee05740bf86e888e315f42028968858b0d0c16283a7136a2c8c1628405133e0b5c0e481cf09f6015408b8471156a2ca24f9c40b017601144cd84e913e5266e119899a93e7134426d8373075a102c05d8497008a12fc2e4834313e62c8e42c847093e727cc20282f905a2) (ReplayFast.packedGroup 6 0x14dc2bc858d0ba6125c19488a30812272450041a98a6e111c2fa83d30bca15cc2bc89a28267000429b8a390392206c2808503072a04cc17f8317062a0c6400481a8826715e42388070800b0014099851908421d42099c4e9026504fe34488130b52096c3c64133800a0edc099876b00a904ce0008223000a02ec1db8537147204fc23783dd0266179c2f2883f16aa11742f0446f8af229cc2374133800214dc51c80bb044614ac099807108ba19842f0c3ff090e23842b3c00904a514ae00085db136e1ffc129446f8af215ec2c6850103ca0782002c0010a6e00141a2c56101bf115c484401988ba17aa002c019009e000429b83450a0200143b7805101be11bc291c0c508ba2724204446f95620c121a2c0050032013c3b7882f0af2122437c88df0001006641780190df10c1622b84088033000429b80bb01be19f402a8a39000a088c00c84970a0213fc37e81e703ca0e5c182825384a61b4a182c3050012117420442538b521952011c5e10b1a1d5c2044019800215e424388de800b037c41780010a6e089c00c8051009e03d42378005158e0c6459881d1127e0e5c0114021817614dc35380550af20e3c1a28b310ace179a00cc0df0176000429b867d00aa23e451c81c90d3a0064000882f0a6e28e40e482e70d3a206c01040df8002037c111c5ef0a45074e05f802e81bf20bc19a80010a6e13a40e980df0212046408d88ff092e140427f852b07fe094c15c858d00e22bfc4184109866a0004353843b10e615e41c7886481bf13a419a80010212088c43980510222046c06f88b7057121ce19a80010a6e1a9c21d857909120e3c28188e91319074e274882f000221cc19a876f0a6e074c08c811b13960a8447f85010a562c0c12848ff8afa12240ba8b4283a70cd43b785370d4e10ec17d857d09120e3c0ba850304a2074c05080668447089c5a183350a6e1a9c21d857907a225ac111487389d220bc19a8109044e00045a186a70af21224243887291d3176c4c4840e91bf115c463cb35017e0fb2439c2270c76028407e8abe905f00042fa8537088e24223abc9c905960c7a380c2610b891be636e875307ea1d5a36ec3fb07f21eca356ca590f011a760e487da829b081c0a6819e8d0f03f403445b9871e26d2291c82f1009104e37c847687af245c339414b84fe096a026c1d102ad0006274800109b61fd40a587770fc612fc14c85970d1622ac02286ad00990e4647485c0829713a40a5404d809a00045b0414b89b600043bb87f7009a1f8c3fa8b0d05321a2c4558641008a052c3ec8ad707f61d7c3fe878b05df0b94380414b87222d82084c1750296051c1eb404d8002136c3f1841305b21fd44cd8001009a104c17780030a4602ec1ee804d000204245764413809a16e400087d908261a1c40685610b911a1e52587f48b7317ec47f441380020bbe3fa841f08322b62026c00109b61f8c3fb88df0d3a21cc4e987f705b216943f887f5009a11dc173878b16ca1fd425f892683ef08cc582404d8fee0b642d287f10fea1efc0fb804d0a1207cc2dc8687082501363fb85a50fe2228c33886dd009a03120fbc7f705b216943f8811b0a320bbc4cd88f9075207dc46386dc933712fc3c58b65124f165c345864104760574274877690e700043fb89d3000221cc3fb8ae30ce2228c36e81d10466266c16a812701ea146406248738fee1fd45a385a910e61eba46fc4db00021f8c46f87f490e721cc3ec89270a2a11dc525492790e60bbc4ed80c5124e1b741ca88c693b703ec56c89df03921f6c16a82330db9249e0628a9d0dba073c3ed4873883615ac28c887303920bbc29c853b0fb62a7436e80fb120308cc16a48df913a13a4586487383920bbc51c87db0db9024e24988730125229e10482d083830704167487d883e203450285c108ea23a40878ad307c920ce0068a989057146429d89fc8fcb243c11a857e8f2f11b41ff84010f09172e4da85ca8f0b0bb40e486210afa0b52000c4e900011dc6034839a818b122424b80c500151dbe0098487114d031629d80c482c305840e381f48e73121c1cb86f88e4316a43d3430584560c12374c38f03ed1b861c7811900a916fe11a86e90e4200221ebc005071e1412177c487072e125c2ab80d681bf015447c811904a50016113873900a9000600080df000a144457b41dd8f5616a43f9419b8b521eaa06fc00115ee001405d80010eb2037c20f85c907ca045c2d7805505da1eaa06fc00103ba136c000800501761d6406f878707ae066c11682ef025e0c4435e83950a72258c59881c908d90f5e000800509b602ec3ac80df0f0e066c11685bf05dd066e3b9828d0fbe05743dd87e70f3227840cd81810d8a193432083d7047d037e00186270b8611b42ad81c91472206c06f46ad883e0f722dfc31306221af41ca853916b2140a2b1c0fd046a1ba444882d708b2073c004450d891208cc356440b846a1ba2002c001000907762d787aa81bf1f6c37040058b461fca000c4db000a037c000851103b9000606f84db000a00041db8563083e143431385bf0815158e26d80df03b911de3398a2c85c7121c1cb879681bf001400080df083e144459440df800a000425f80df0a1214542b085630a3219cc23b876b05c61dbc3c1829312010b8e3b584bf05c6202441580448ed719cc3a8c0af07c111de23b81131509))))) (q (q (q (ReplayFast.packedGroup 6 0xfb447f836312450d362c28873119a0d345b349338b461f5a493c1d505a5248e03e8719881e1c642044921895e245e0a8827686730e0419c860e921f115422c8b1a828708b4188814291d309ec12d40b581fa23a40648311012a0b4408b80b4920f1094236852702da127247fc3e907da0cec03e840e91eb07cc17e48dd81862372474c22d0b0a261c06182a914a2115445f892091c7017c13a48df872a1032011c0fd0046237c20748e182fa05d40f787da91bf0e3c47c451f8a3e262a45bc04f02e20fc21aac51f06aa2532411c4a10176127233bc047001a1a1438886771045223e55081d490fb161c15389be90e71364429486b88ba219e18c85e88cff243c33f48658b8224f42e144058632101200cc019046a03f4563440581f624dc035845d10b2101236bc4eb0dad21661cb80d68033153c0e78019090e18ae1cb850684e7161c11682730c5609da2dfc06b01f6102420783a913760cd421d82d5023216fc42c839b0026075242cc39703a201920ddc16f0375214e23d8a749063160418d85f30a8a179a417c47b0a1e2c1a3b2c0370ec91e1615d896c820b003c08241958636065210bc12f042d12de2c584b68a37146c3c2482b890e2cea40fc2ab15951d660038758832716440c9442d8bf6212c21689ec8b7f03f42df42698af209a2082c98f020906562a981948e3b163c564421780d6085a27ac4f50e3912de22f84b68447116c111413f8bde04fa3ffc053133d1e361ed8a2e8e7b164439e442b802610aa3b7c457120d0f1e18a83c68ed710845b64767809e20aa00cc54f00310da62c583688eb307cc51a4193890a064a3abc44d12451d062c787408d631224358456988fe15a23a9c44d15a91d162c388bc8e6301bc3a247218b9a2c2a0fdc33703f5001e0f98006866701dc03c83328e0b145c50a43cf8a1e0f3a37ec58707da2c3c1f445dd96121fda0c8c1910f6507f63ec875f03fa1e743bb85dd14ad05a60b488e28377238c0df81bb043e067a374c5210935082e10580b30a0915de26188528aeb15dc2ba85150aa906460c8879e840b15dc10285548daf0ac42d046a79616274c3fb43298e421fa20c8c7bd0f7e06443b387530652195c52d469d8bee212c23689ec8cfb08340cf466188fe275a2f0c06500d2019c06f41eb83d607b412845dd8cae25e22e9c2a313b20894590857f1242121c4e345cb802203322ccc3bf0ae7101c47a840e8ad314a40b384a08acf05bc5a0452b80da1662087c10f00a9148e0b58b50811f023c4b7840f0752102224bcb330e210bee1ea81e705f511be1c7881e88d3162c39844138bde21f2202c319081601921e7c47b092d000626d8000821704740858ac486f3048418f43458752103a194c3cf04b21e3a002c3b307b900060008457000200144ac4223872a0ca457d880a83bb0e542094005800200140ee831706321af42a1822283bb077400085ef00e10ca628c8496860b162c4c641dd800a0772177c22d05dd0016000800500e10bbe18a858d146e24ca038c45700e1001600084570009094e2008378800b00042ad8005044720742c5898d07da0c5c398868483870f94386824f02ca19ca0d4c58d147904fe422858d026701b40378543063e17aa06fcac5001a21aa002c00501be0002084c31b0bcd037e19284570b16182c1f640718b1601c45af84570256252a002c005000217bc58e4019862e14340334005800214dc1a280010a6e037c00085ef000a042417b8019017614dc274813308b611740628177027e03cc5ba83b700ce06a402a80a507bd06a60e18568827f117422d867307fe1984470848716e904ce00c83b7021202ec00085370266228c20489c915fa0f92099c00112b2006433980010bde001408482f709d214dc51c81770ad2070c2ea89b704a604cc4b98008826702ec1ca840f01160f8a084c0010bde13a400c8005000212fc4048a0302661a2c3398a2d0c822164079845d018a1b5c340866505de1b4a079c487072e101200cc4e90031008e07e88670fb5008629b80de8033001400084bf10121a2c3208019004211b44124021897e00040028021004620243458641003202ec33e80550ede14dc079852304a503ce07983048047000429b858b0046122428081530afd008e25f8001000a0084404868b0c8200642c585370046044408c898d0ede20241298a030a6e0bfc41885010afa025405b812b16c60c6c09f83288047001425f88090d16190400c80210ad60422010c005097e20243458641003202ec00080210bde1d6423685ca8043001425f88090d16190400c80010046008407a858b0002115c0d44023800214dc2b589bb0046088c41f890b0bcd088e00080230a6e088c028838f0dd21a9c281857d11d226aa111c0010046015407a81a90bb60ffc234857d13a906a60008071111e242a011c5370af215ec24b84ff12160ea42344019800214dc51c8133003217bc011883f0bca179c22e81a907fe20920d4cb2d14aa003400485df12fa1c143404023809e14dc2bc891303ce20a200cc001035204cc29b8a3902ee0bdc19a8223003220fc2f285e708ba21440068566803314dc51c80530af216342ee84970a021bf41948397004600645004223800206a419a813305ee14dc51c817700a615a40e1822308de116c22e8629001a2802237c8a300e2094c58a89468447) (q (ReplayFast.packedGroup 6 0x1b0e361840e9023037c07f854b0d8d19c633a834c86b7023c22b807110120d6c20e88110ce203ec18c83d1081e21dc2f486c30abe0df2408c34501fa03fc207467188ae023c2348617801a002c59a43d181f60c6443b85ec86b7101c204867101f60d6c07f800b073600cc08a83d1139d03fe1e68616811f01c422b806f00d615141ee84210a1617dc07f8011011e1c6457e864b867e0d362c58872867f050440840ff8a160f7420e842100d601bc22b807110121b1c1cd833f069a01c4404854500de0f7420e806b08ae142c363839b084203fc36188490bee104c10c8a93019a197210cc64b043121262c489cc8a17151418b83048433142c10c4847806e06e2404c4d1000108663c387ab0fbe1f9c10c87728edb05c4251464b8eda2024325868a90231d9415a80e4900f1c6c53f87168ff3087c4b447e5800e250a3b8c1dd080a002239ec2b7036d1b2e58087f90f0d1b0e1df833b0e311ace18c80fb154111de1b584768bef16342fb46af9146101c204838f01de14644e4468788f61ba20eec54d072a20f40ee46838a06078c2b846778a42128a33ac31504aa163411681a9154215142a180fb0ced14ce341853282cf11fc0b3849c8caf0dbc1f442e18fc21e2417087748c0b03e438c44958b1201b430240bb892a02ea325c64113d22bcc3f0401d84660072285c7ed0fbe142c3f9463785ca2082028c57307361c6402886b28c13089c12b82e703ca0b52302c5ed024e1c64207833b139916fe363835b0b7e1dc2038c5f300e117e611682528bef0c6c2f6445b845e21220eec45b0a9a0e540ee840f090e1a1a08ac009001a00b2089c141022604522f1c47b0ec5152e05183e287af257405682af07ae0abc3fe80bb0b4101c6038892888bb096c32b8aae877b0c7c2f18127081e1c640088013067e19d219ac583100d0c0e2fc859a82b7152c28340638aee160c01880630be621aa05ac0fb063211740358387044e10243028335124d018e01885770b06133c2f983ad107e14f44b240318aee018c0188483090a120405a80fb025e145205ac637060615dc018857d00c6115405a815b00120c4439e415b890a120c0ad43038c6e17dc2bb84cf0062120424284830afa018c2c1830301fa18240378541013a192c35783d900be0ef2357c3e7012a091c2d0464b8bb226ec4cb4303890a120c18146378d5e15da304c327070d0ef610383bc8a2b01ac0328235070d00c603185770b06133c21d803111ce116400544b586161e6a018c57700c6116401843a38c121e22018c583099e10ec20583a30062002455983bc8747160c267843b00220e8a21dc3c5079212ca1d1caa50cc10e1e44782d680c715dc357806286d7072428a850080c715dc2c185f700c6121424083a301fa19c41a2840f066a01bc1c3843a868b03f41a2867080c715dc26788b50aee160c267836b046617dc03184b5081518164dd84088bb301444dc436b8aee133c2c185d90a7e192c259840f06d61a1a2ecc5f700c615dc2c184cf081604ac07d84b5081e08d4032833b110110ee21d81d502361f6a2dfc3c3077e064a0e2c1c505a90d161a2894e896b15dc35f85be8817198402f86050969018e2bb8583099e17dc20583a3116a018c1198ae480c717dc2058577099e160c03180310c6e176419d80d7081e150407a84b5087608041da83af0ae100c60188033097118de203840901f6198419d803280c7102c03185350a3218dc07a887e8bb317dc19a8577099e160c25c84b30a8217640ea80fb0d7e26ec16946bf844e203a34ec00d001606421d1c483090a0642031c40b068e0e8c006800b00662aac031442b86c210aa330c4b90bb212ca325c3c3077e12ca30bc3bf06f915de4928040891b02743ed823300cd0ef611a88c0874b21dc20443558a1e11ec2ab434d8dd2126c1d58054868f0ce407d840b126e019219cc06b00da2162020c585008217cc038859a86531b2c381873b0c2d0b8e36186fb0e66185a0c8c033005e0fca0adc6bf002902d62c280c30552238c5284041808202d434e82e302b613942c28043032216820fec1fd0f5d064619482790322274c4d9415b82b602d2171c0b5048b161415188d082b7161443a40b5808224ac05a8b7b02ab139c24640b58e422d32020c4e50b0a17dc2d080b50082089c423857f02aa0ce41b1835f15ea008e113857f11fe00cc07e802308b20f9c0048095048e02720aac2af044e161423d866108fa21cc31d845508b203f4004809d11f209141aa40418bee010457a408388fe020a04ec8a705a901062c284e50b4202d449182b30bee09e41a688ff013a055431d823501fa02fc1f7809506ba025c02087eb0eee1e2c3ce87e302ba15da020c4ed0b4601020aac487072e2c8c29d83bc813b192c1f682e303a501063de87e90da21e243ba87430f362b9c3f08181068e1a5c32688ab0c82247404e815b008102d62c284e50b4217dc491822d12ce0a8c5138811016a0ce43f2836306be00cc45f8155059e24844dd83e7080e192c1cd83a5070902d6116858508fa11fc05a4811845a161447f89d1016b1bf431d80b5121d17de2fb886510221b9621284748d7f1afc1fb86e4924724cc3ec87bf09ce248a00dc01b0bee2bd2499c4e7091a006c2fb89330b4624f249fc63b019a266249eca290f79248e2468a1e91ff08cc535487387d2) (ReplayFast.packedGroup 6 0x234378434d890612144e38856868b22cc57a8673090214d41b5433f844a127a192c58f07ce04b433043218b0a235a182c3b104a22d0c1ed84348607001c08d848707620cdc42a805485731cac00c874684d3169c3ce80190f21099622c83e88457168c4b885a90b4a1ebc11587f08453089c00780a704520f8c1f0801f076208c602784368457120435f422991c219b2111c3f70f7908764e2805484331c8447f8af483bb0b6c0ee42039542191c16841eb8f1626043fb41dd947623ba0ebc09d064d07162d585ad0f8d070e11981c4803b08d400e41338896291a085c00713ed042602a8527131502d62be83408137117c4aa407187da030405a4031806226742bb4031854e01c415682b1006101c62c282b116961f6418188b280631e2c3ce875f0f7e161401887af05b6026c31f88130e2a02dc4578b4c80430a0c3ad4019803201c401040c582e2127200cc10b0032111c03880c50266163441f40c580e2042400c84470b16269406280b48337106c2b5819182da0fc2085c0710032042c5af89a48313163418a85e882830034004800b0db1042e00c8447063203ec43583a5082e1022084c019088e01c407cc9a504222422038c5f5003100be2a2802e80a303ec38c401988ae162c1f4836308ae01c42c580b5003225cc047401988ae006402840c58256049c361865c816b002434e40198b1601c422b8019068a03e4062869d01f602d4009871881f3162c18c8795001a0642062c58b08ae2132059c1810359023e29b85ec80e3115c00c80710aee154c2e84071811e01c43f984570b16210c18b819a811f115c00c808f0a9e17dc1828909016620bc06280ff07ea1f443c980f90f9d03fe3db878f0f6a03e62608b32818b006428580c7011e01c422b85a90189031e3cf83f50f45031634488130a9e0c1417f858b0bee1e6c14286a28167120407c8561160d023e285806f08ae0142038c4570cd201c2028c58b064a0fb41af805080e3151400085ef00e2080c2b786e50d6901c62a2883a80c3145c38280bb094100be2c681088033006422385f513dd0066047867300c214dc210851914721ce400c8457076e104c062802f00e201944e4822b014e025409585ed0af20bec28080b30cd901c6030853700e220240478673084214640858a390e720064597402f818a018429b80711012023c33984210a32042c51c87390032115c1db8413080a1dc4017811500660f6c1c040c5811e19cc03085370842146451c873908ae0314032858b018e0fb2062c06100e2202422b8019011e031429b8673084214640858a390e7203fc004819082170f341ca868281ff104c2bc82230bbe16a431440c58ce614dc21085191472104c03881dd08ee10140e489650af215f402381150a0617b4201890b05aa088416281b8811f0184405801908ae14dc35789471146002c592401988ae01c44048061076e14dc0358019084219cc28c808f0e72087406285790ae225541f683710e510066030801900d6115c57040f980d601bc2c485470902102a06fc3ff0ecd023e28c8b4480c3018422b80711012023c2108673083a03fc1ab834b07b600bc07c858d044a24643f281eb01be14f42ae8543091615cc57f891681bf16342fb85ed0ae209b41e680de81f3115c1a6845700c2023c2108673083a03fc1a583db005e03e42ae85450a86103c2b9810b01c60dd43b740f988ae018404784210ce6107407f834b07b600bc038880901f20f3429585ed0af61f940f5857081f3115c030808f084219cc20e80ff06960f6c017807110121c640a0806b04da125407c811d00ca17b442f822902ca09a40eb825082830d2c028871907b6107433984210282246c06f80e30fca08741bd8570805f01c411388f90cea095c30486b3049a05ac0b280fd02820ae4016802f01c503fe047867308420184038880901fe16743b640ff83120184047841d0842115c03888090432163407f854510b103fe112858d083a10842fb85ed063a037c07f867f014e0d942af8265038503fe07f86c6843301843fe854a831301843fe808f0ce6115c338408f88ae101c1de83dc80c3023c1a9834b06ae115c209807107a21e34030853d0aba15142a18407081e15cc0858421158a08641ad826d0bc203ac2a5858d0462062413b40eb806e038a030c3d1011e0d4c22b8605084201842a5858d0bee17b4136881080c3023c302842107a21e341a9834b06ae115c0388809082616642f6826d02820cfc18d80eb01be0dd41bd803706420f2c10c840306ca16fc1378060867f14ac028833e8b33023c21083d10f1a0d2c1ab845700e2202420985890b1a086401b861700da0f3419f85990705185e38c8051067e047407143d1811e115c1e8855d0a8a150c207834501f6185a1e8c08f06a601c422b81a90c0a10841ed83d10c960c1418b84690d09181622b808f080e0ef6234893a86b7181406f408f877a0f7420e842106b6023c22b854b0b1a21242f688598a8612ec06f484986b60f741de854b083a10840478457063a204623480de8abf063c1b2454b88ae0d321dec3dd083a19cc210835b08ae01c440483bd0b3a059c374854b08fa17821dec457147e0d6c047845700e2202420988110a7a150c10c8037070a157c2c583bd0bd120461ee841d08420d6c047845700e220242098811092a08645498305024e))) (q (ReplayFast.packedGroup 6 0x182c1f440e9843e01ac01b81bd030e074c07440718b1605042348070823f0aac08f437d86be0df225dc593089e12ea24bc2a1154d0eb62f983ad088e125a2aec35f06962a4a2aac0010ad9154e07e80948a9b17d425ec96b046a1792137c58f0cad064e0c98591019209bc24184bc874b116422a80088183161446840bf8b1e2b7c1f480c1017e0e92092c2350bd5003e2a68125001d15365b78125002114862908952899b133400040c78a6a031c3d5454b93b2011a2a3c33707b90cfe1b38443150d05a619f856702d214fe23e804682170f5c08588048a6b24ac28f452993fe1eba021c4e5008506ee27181ba896b04844a8420f896a083a28fc7ad0d4e00644e1406188f601844c98a5e8a2b1b54128450b810228fc0c586c0899f113c0608a32866b163419a44b5803216ca152c2a501cd09ee55c8b7083bb09ec0ee4345868a1a9a117c22f11b90fde07b8514878f006456b421980320f1a080c22d07ed029e1128218808f029c02340f181e2011a07bc0f7008d03260648046813f027c02340a38146011a050c0a1008d03f607e80468117022c0234085810a011a008c0110201003e0078100819b003c06644b3803a2332257c4e10bc5127e25a87f688af115c3bc449b839e084a24bc581092b0504246c867001100ce08c8603083e029c0f28032891702b459f447784fa130c50b4461830209f4261888c87af171421986b8821b135442b810d017f02fc541411f815a047a1b9c2ad07ae02b44ae857b15d60dcc127445786161e2a086c10d0d1d00c600c80308493045c0f7824905e9006e22b80190035115e495843b93ca10ec3f74453935a180c2948818838b07143f885b10f990676106819c88a3112c15988888897139c438444788be150c484443b8b621f2a21cc54d0a9e002221ac013002216144ca835f054e0fa41f7812d127d0e464068429072229f2213c06d00d6155219ac897064a00bc0344095812a011a192c551046a2132107c9fb0f5216d43e3407380e61702100c20f040215ba086c4d506ce0cd41e483248093089c175804905aa022c0868032883b136c28f441789022a2a209c0a914a5031629480c4846b114411a440b88f6143c505423588a600220a9c48d013a054c11a8046864714e429d800880cf01b403341f189d20d320bec22705a9008e113802302fa120440740238b0a089c0e7809d059e0c44108807d06460944011824c82eb140428383ab0731008e037822711fe15fc1f7817503e2121c0118053073227f2191c227013a161404589d111fe18ea0bec2270646092c126817d059e0b54093840b00110c8e2c282270546105c0be81d104a215fc2438047138e022c168841306460022209c58500da104c19344178b0a0b3c16a83e7024e01f4004841388be0fb2205c5850116043408084550ba623b2202ca6705a1091e47c82470451100e1d883e287ef0c4434f43e785aa0b3c093832687b30c6418b800887a310842bb40a5814a011a1e5c7eb0f3a1ddc4bc87ae877b0744480437d86960df21b6c48306da2a1c225832595be0c9454343b7956e02221d9c427151102262c7836707de2a1c0968089150613441d241b18df21f52044c3670b1e2a1c1f7812d002202241d984d106e20e9430783d9007206cc0d88ace876711e426583a483e307c40ba43a5887619821d1c48107561d2427784b2870714d41bfc481148103be077840c86cb1aa40dc418f8b22063c269836486e3150429f800886cb1204546434d908e1cf210cc2a114a1085629e8a40832f05140cb41238762046c21b40e7806e28fc06189150246039a0a0c46108be002207cc02700520974373408d88f6145c2e0849b00e70ec435b4069863a0022033c06f064d01961ee83e1076610e2023c06900ce01940044033844e0bac4e0892c805b113407c4015898e0dfa005c28f0b9100260068009001600542c2863a802f129c21481f3002d0056005800d001200cc3428adf002a00340058009000200b459a863b0b16118a016c72d001600340048b350b5a1d4a00ac6bd001600340048033005a1a14023838107060f4c41983f507f62cd40a080150d9201cc1ab83ef1002162c0464141895e163c25c411587a613441c140918a3a2092046ca9d08c61af4006800b00121a0426084970d7a003400580090d0213041a1868b0d2a22ac308848f092616ac2d785090282195404685a30c5102360ac87110016045435e800d008e00243cb88c314aa09fc0ae8665037208541858905065901164f980450432133c1a640458b0a21d40228af509b2178a022c0450fd22674158808c808b161436b87d70fee1d7409d85dd06ca05ec4598af511fe1f84252879b0f1209ec185837101220b642ec8179065e196c31786430c9e08f44748097016e0f8c56d83ef008a0dd402a81ed03710dc64c18459068d0246048836311fe18a40e787db127d0d963cd87890fae17743ae87f706160e8c327865b137a16b42d582d90f961fbc47f809106be1b4c3ed8563039e260c193409187d20fbc22c845500fa1a14048809c8433161410c835b8566234210cc7e90f361dd40c087d70b0a1d7409d8283043108a61f183b107c108663fb830b15ea1c8410c8259044e193c46689d10cb61b4c19782d904510d362c283670cde2bd2046c4cf011a25d41f083450bb902361a685830afe) (q (ReplayFast.packedGroup 6 0xca400a81eb00e716943a1401580861c6c0628159002a1d0c172869b0665005602181a1015205240b981ef002a13242be8a0f093201cc41485fb0c3a1c8c33580c0802b010c38d80a9007a016c01f80590076015c1c1832903420b8c00a874303d605240bb4043815206842688042818b02a4062873f04f21c22062c29305121c6c112871e8153065c062873f0152056401e803f00ae016402d803b05c6131c14c8190832f163c0d080a906ce132c23c89eb09720dc42a0819701962ce2054c03d00b600fc02c803b00ae0e0c19480a90e36031439f82570e86005415c8732802b0a4c0ae84c7002a18cc0d742b9818a1cfc264864906ae1c9c1fa872f07f21c4c158c4cf0571095e054871b018a1cfc0f5c293007a016c01f80590076015c48882e302ba131c0c8410992561d0a062c383003502a6054873f125607aa054c299007a016c01f80590076015c1c1832900ea01dc12b809705621d0c05482e315221a4c31880c50e2629bc06a40c5815a1c9c1fa872f067e16c439540a988f20edc26580a9018a0422158c38305610ae61b88a60856300f402d803f00b200ec02b85a506510a0e216872e84af0a0c25f84c70e6611e424e841d0a3a095c3a182ad8b521c8a141c251048b0b64452833284570d4c1ef41918322165a0f5c22b0e8507762d382b8832321a40d7416181021c4a09dc34b07c504de33983c6806311ec28784491171008e018844b004500c6122892b15ea24ac45980230fb200c41f08097026e1ebc574838f072e05843af813b03ba06443c541dd80461d140ee879c83230ab40c8416192560dcc3b580a305ee146402a822102c104de01883e1004607ac3af82b10ed622ec28c85790af603cc09b8557014600240e880fb162e0b5a0f5c031091a0f842c2879d00460a0c0678097006224ac3fb87d910ea23fc3c58a67166e0b9420681eb072e19045b4865913e211c21e7c39700390d1e287834686ab2dbc1f9434788f6208a120c5790bd1066e28085050a7207ec1ee41718816037e2d5832880970894040804b14a100c600c802309ce00c400c84150fb2108449587f702e21e74011819104f20ac4156875f0f1604ec0cd86a7003219cc00e81e505fe260c193845d016e006c06f88a883cb19cc1298aa100fa22a20cdc34b04820f8a0c8c019132a008a0b8c0190e8a008a020c0190322010443e80228083010400c87f50fee06444e98ae306aa0f3c54e8313068e17e41e34041808213240cd4041808211b42b484250832006425184d502e205b40f281ef0afa11f45a7834581fa0b520c8c0190f3a0d143f5819b03221fdc20c841f08da10940208569094613542bb817102da15f423e87f50eee2d4c5a782ff01fa2a820cdc019000214540114191868a00640c8802307a215dc2ce867302da0d5c4a641918032064423f847d0af21fd40cd87d907ea0fec3df875f06ae0e120cdc019082a1efc1fc875f03a622ba0c8c019068a06443fa819b0f1622dc28541918032008c0c88576833700641a282e50a421efc2bb87f507ea1f6420d8019068a1fac3ce819b07e21ddc0ac84c502fd14862908672868b006423c85670fea0cfc3ec84c909aa0fd41a287be8acf0064011847909c206440184563803a0b520c8c6730842064228ac4e10001128e02085270945142e2b5867315b1010600c8419083e1f643df850b08f20104510450b8176135600c841f0f7e10643ec890700462882269cb2713c61032230c4d3000103364b08857025a0332224c4cb00010f5e224893907ad112638085c081df046c08b80ef072e0252215c41501f61124204438581460f8a1c0c01309120f0a1bac41f0b910d860f7811700a90d7607e840d0b720d62123c8b300c61a9a0fec37501c5008e49587f700461454058c4df06ae214c00d4023924a1ddc3f180230f1607f43f58245125613943fb80350b0e243401c801b169e13942c3890d0f1624ac3fb82e5051a05740498343128a2932049c22d07c60e1453383cd040604041898008806b0b943f187eb0eee130c0ae879d0162024c32283431126171c23089dd006a0d741c042458a1616dc28a41fd803613542c1866f06c21204492802316d22d3a011c023125608ac3fb4043844a10ac36a40238fd624943bb82450f3a0a04021802303fa142a011c56300861614468801b048e008a2b1c92500862d3228ac51513a5157e05183e08787140428283c3073114fe16783130622002228ac0631165142e49587f68143028404a448d8b0e08b44e885870cbe29b459b80fd020210343678009162e11c2227c58514460fbc22785ca88af13041c187ea86b30d6404e8409081a0f04004435981f620e2179ca67040507e61ac8a42822b07e430182f1022907e60fc8527015e0bcc1f2849906a214520fcc1f907b90d6623f853e83f30d6431341158866180c2938171022a09442be86d506a2128208ac60302e210cc29383db094215a429f40c183f2007200bc7790ec203043c381150f06005c22b8b52802f12343c480c10f0e1d34285877d002e1ab2253c58b1212179c18b8140802f10a400b84a703be23cc17a450b87f21e1a246c5a70efe00642d1878a856708d4246411581821e1c01c874d07f61e041b3811481830acc060407f848201fc16f422f845e142a0f4c1e905a506f61088b56830f17d42c5844d1106) (ReplayFast.packedGroup 6 0x4242d181dc802b00f401f805700b2016c01d807305c60054260873700621cbc1b384bf017e11ca018c0310e8600f401f805700b2016c01d807305c60054260873700ee1d1c03a82ac80ef00c403d40758b12050a018c1df007a00fc02b805900b600ec03982e3002a130439b803102f601d438f80b30e462aec4bb87470c9e196c07440158166165c00a86950c2203a200ac0b30b2e1a2440980790d2a18443a3816105fe01dc29e801480ef00c4059833305b2268403a814d033e0b3c2bd82270aa201da03cc03102f601d438f80b312ee1c8a03bc71b01821d0a00ac031002a1c5c0c680b300f201dc2c480df05fe0cc206fc031157a17b2039c05b00b2015c01f803b007a037c287851d00e60ca206fc149002a1c5c26e803102f601d438f80b300f201dc06f8747024a0bfc198865b0c9e25dc36287230e36233c0a140df802a1c5c26e805b00b2015c01f803b007a05c438d8a9f08f6037a092c5f50402049411a853d048204cc0cf4171806205ec03a871f01d20c2c4d7865a82931cbc0a4872f02e21d1c00a871709ba01d438f858b02e60c043918083002a1c5c1fd871306ae15741c24173806205ec03a871f016601e403b83310cb6193c12c4171806205ec03a871f016603a432d864f0d2d05161ab89c48267051424e40e980ea1c7c059807900ee0c2c1984031802a1c5c01887370e8229dc242848306e21c9442b40318266005438b84e902e21cbc0b9813302e21cbc0188747002a1c5c27480750e3e02cc03c80770d2a1844198833305fe0c0416c872307ea1c9c0bb83fb0e2600dc2ae807101d2087c2a2821305560d920bbc08306ae1d8c1f1857d08fa022c16841738166005438b83f50b2e1c9c1fd84c10e261ccc0b4c55d0ec60d5c23f8384806301d438f859500b6016402b803f007600f418583f50b5a16ac393872b0e7600c40b44171802a1c5c27480750e3e05c43a185fb02e61d1c185816109821ccc2d5808d0e7505ce00a871709d20f4c0b887430bf601d4192895f02860c7c11a84b482e3168c3a382ad028717d42a6896b0a860aca099c133028616bc391416982c21304171416180ea1c7c0598160828702cc03c805b00b2015c01f8077007600f40a1858f04d605a432d833082d3005438b813309d202cc44e859709821ccc497872707ea1cbc0ef807a82c32ccc44d83a0828701d438f830b0267162c3a340d581e2015203ac143026602cc00a871700ea01dc2c981610e260fe43938735097600240c581690e4608b4188821904ee1d1c05b81710cb60c3c06a809714fa01ea0b8c71b0666030416c8743080a29f20b4c14302661c6c05982db0666196c32185a9047a1d0c04b8a7c82c3050c04c872b147e11342d687468287005438b872f07f60a9438940c5853e0312099c225002a1c5c14f80b300ea01dc099871307f60fe439787270976164c39a800902862a3c0c582ff0cc602dc1d0865b061e035404b83e114fa093c48f824c8267005438b829f0086039a059c0150e2e09e4059829b050a1c4c073871e818b13740b440b384f2005438b829b050a0a44389871f0e36010e2c9822e802b010c39f8299018a005403dc5a30e85005603d871b0506015c02c803d00b600ec01f801504d6010c39f84c50c1a010c39f807b0e36015c02c803d00b600ec01f801504d61314122805700b200f402d803b007e0054135807900ea010c39f84c5035a060438f8225035e056412582a108e501ee02b8059007a016c01d803f002a09ac021873f098a068403b807b0472058434886930d2a224c3098611035e201c05981590a3a1c7c09985fb0e5e0ccc16c85c90822119c1fd843d147e1c4a099c0c500861cfc09985af0e46114c33d413380861cfc0b88713018a173400a80c30a3a0f4c26d8133141a1c14102417187f229ec393416180861cfc02b8059007a016c01d803f002a09ac2628596818b010c39f829900ae016401e805b007600fc00a826b098a165c0b080430e7e0a643a380c50e86015c02c803d00b600ec01f801504d613140d086910d2a224c30888070a3a20a416c833282c3010c39f8747018a1d0c2f7842d13f219ea0a4c3f50e4d0316021873f00ae016401e805b007600fc00a826b098a031414c8596818b010c39f8299018a1c6c34a86110d22224c3a3805700b200f402d803b007e005413580430e7e131403c807500ee06b40bd81810e3e08942c6833105fe09c4150871312ae0fec39740c58d2a1844021873f05260302021c0430211030617283328167015c02c803d00b600ec01f801504d601e403a827d0165010e02182790502234c38f40a9828a0202021c0430e3600540d080a906660e8416c82dd05fe1c8c060871f06160eb43a340c1844e23ec40b8145033201bc103853e8153010c38d805700b200f402d803b007e0054135807900ea196c31a80a9097e130c39989750e8e030436681590e3e06040d340c180ae016401e805b007600fc0b840a98c6a0c3c38d805700b200f402d803b007e0054135807900ea01dc0d781ad02b205ec0c0871f044a0a8c42e824f016e025c06a81608087015c02c803d00b600ec01f801504d6068411c828d05ca0ccc32d863500860b8c26188068087169439d82e5051a0ccc32d86431322102a00ac383002a006c39f401580861c6c01e805b007e016401d80570706)))) (q (q (ReplayFast.packedGroup 6 0x24dc0778054811b0234287881b01e60724339408d86a211f4009807b011203ec0358387044e023404189de811b1ba4266808c8107004c035867303aa29a41f28ac1071626d4323407b81f601ac2c2808300f619cc4ef8a69025e02641f280bb07160e5c02a81d5022e2b0205dc08309660fda04cc35109662b4a03dc58501f601ec1a8801d096609b4550407b8b0a020c07d807b154215f411386e909c2023607084a103e607a203dc12f09b201ea044c08907c603ec09789df025602ec13683510a1e00740b38094811303ec097840913be0f6c224807b80da1ba4343847d00a101d607e840c80af11dc326402580ea015a00ac025002a180203cc025002a07fa03ac015004a187a039c025002a181a02ec025002a186202dc025002a017202bc0150c2900c602b851e801f003c1f7402b8b4609a2014ca5d0f25009e36a80ad0275009602d870700621b9c01280750dee00a401383fb0db623f4185870f00561bfc29e8826804b016c3838073004a00ac03c86fe80eb01cc012805b0e0e00ac37f807500f3194c34a86a5156e1bea039c0790ca61a54039407980b61c1c01886e7050a03e2039c02500f61c2c02d870700621b7c03986db07f61bdc214802b00f21bfa03dc5a70de600640a44079962612fc1f0858f019a0d9c1b682de80eb016c38380310dce0a1401586ff0052009c47e88f706161bac03a870e80e700ac03086fe806301cc387805b0e0e01e437b803107f61b6a018c02b0dfe164451f8195006101e6039870f00561bfc226888304de292406585f7001101ce03986f700561bfc19f812480e7016c383802b0dfe0fec039402580b61c1c377807900561bfc01280610dbd0096377805b0e0e00ac37f8025098e1bec03d83f505621bda03dc05b0e0e1bbc03cc3f90db5009602d870700561bfc0128289053a1b9c039ca1b0db5009602d87070b2e01cc387802b0dfe00a40128691112606ac0ac807b0dc62a04488807880f701cc38780c100f61b9c039870f00561bfc04680a70111023601586ff0b1e0c44189800906de0dc40c983f308aa049203dc0290d12204c039870f004e23c2039c02b0dfe01cc37b844d106a0852039c05b02661c1a030c4d706ce02fa02dc02b0dfe01ec443402b8056018402d84bf1251016e0148025095619e431c80730df6023402d84ab0cf2194c0158061115a09e415380f8811b00ac2c280610dc6240c01586e3095619e403086df011a22c4373408d80c200ac19086db0ca600a4013828704b901ce0158061112900ae04686db0e0e01cc3878061005609e414282990dce1b7c3ab80e68057023436d870701321bdc01586910b8e031437382a50299031634488130052009c12e402b805600a44bf86fb07ea037c2cb4099811a1b6c38380730e1e162c0308029004e00ac226875702861b9c375830111fa16a4328870b0b8e0262046c70707f61bdc38380730e1e255c38380730e1e0064379858b05fe0234373831d062a0c6c3758141001221143c2870a811b1c1c04680270e0e01cc387829b0052097c32885c70b1600ac22681430dd616a4385809984c614b4256408d87f61bda039c0730dce023436d828b02120a2c07686fb013216ac381409989ba178c1fc86ee811b01cc3738061094a00a4013802b013212fc26284c10dbe1bec01b80c50616097c32885c711421c0c0468078818b1b9c13c827f03761b8a04cc0e90d222cca039c0c50b2601cc04c86f707ea1bbc400835706be116c1c24099818a0264092c5ad0de501ce37d80c501da09e451f880106be0d8c55c8a51025e017c040807281db00ac014897e818b00a401586db018a1b7c14e83fb07f21bdc37780ed12fe1bea076ca7914f620da062c6db005200ac06286e3052a25fc37d83fb07f21bdc37784e3028a0d5c1d9816d0ced0316014802b07f21bbc06286fb053625fa030c0610dc601ec38380290056049438581690dce0a144bf86fb01da12fc26286df0a3a17ec0b78a4502c103b603d870702d21b9c14280ec82d3049438585ef0e1e05a437d80610dc608942c985ab119a1c0a0b4c593024a1c2c03086e300f61c1c014802b12fe09e414d82990db61b7c117881f02c31bdc099c3f50ddd049609986ef024a05262d1870e81db01ec0768706824b01ec38385f5024904ce03d87070b6e01843718029004e00ac0a4897f0df604cc344881302c21b9c47e88f706161bac387858b03f22ad20b0c07b0e0e00ac014897f0df604cc34885c700c21b8c062814d8dbe131425541498e0e09e414d8299050a1b6c36f86e70086029c51f85db0bfd04ce03086e300f61c1c2cb84bf03f21d8a030c0610e1e006437985ef0b4e1c2a092c3f50ded037e25f84c50dde05a436f406180c21bdc2fd807880c300ac014807b0e0e0a444bf86fb0b9a11942ff80df01f2193432886410b8e22842d683f50e061bcc377841f00c1037e03d802b00521c1c148897f0df6164c06f86ef024a13742d58703119a214c1a88ab8824b01ec38381098dbe1314076c5970d2203a62e384aa81bf01ec1fa8706818316bc37540b387aa074417d407b8be61c3c49580798b461c2a03bca4502da180a039c2910dc5016e43686de80b311fc23e838480af270c2da87ca807f07440e480f701da0e3402a403d80d601b429f83e6807724ac3e4403182821c7200ac0150e7e) (q (ReplayFast.packedGroup 6 0x8f406b8a2a82db122434c404380b21f0401d87c907f61d541fa80430f61021e01d87c9052201643e083f507f6165c3d887550087010c3b48061019a021a0b4c0ad15d5059e01781610f41048e2f7812282c7179c427882c82c317bc088415b80761f2408284bf159a178c043406980760164034415782fa140c078851882ab122424384fd07820efc1aa817c821725743aa410580761f2401b859681af129c2ed8141039e035c11b886e81f3058c0d480e7839e050206dc4330209030606d8489002601643e0803b0f920fec3aa80c100e2153c0e6817481b722cc06d84890a2203e40cd40db81b6074409240db8bde0f5c08587a1005e1dfa02cc0590efe10b4073402d943200b41bc888480b3016406d87ca80b300bc3d085a300b1051e56187ca827f1aac0a340e781ce1f2a06dc02f03be1e8206ac211025e0f24004403f839e072401f800907121cc406a40878f8613043e2404380761f2426284c70f8a2adc3e14037806e021c01d87c90536010c3aa403780761f2401b82990ed100de01d87c10f922874043803b0f821f2401b83fb0ea9021e3bf803b05221f22034c7c907ea1f0202cc7cd0bea0442017c6230576061c3e0803b0f921e84148802f07f6165c1fa8755097e1ec42d787cd00e2151441387c5098201643e1402f80761f243d082db05221a2c34486950c8216a4409861111d608f43e585af05821f340178791060225dc47b8243065a29c40d180db010e02e410d86250c5900be2f7802f02821634426813f00d1039e07389c2808700ec3e4827905320a143b480430f2105363e180190fc50136119804c8293299c1b082d4828f0f741f08353014a0152099c3d7083e04cc00e835c8247048c4064133883e04cc2de80f28287089420b405782461eac08f860303da050c02b858d005e24d44264145877604fa02bc799060227e4365888b0fce1e1c02b85450b16050442640578ade136c27487df00ae1dca0a1c60303da047c4fc81230286163403483bb1089050e08f86cb0a56050c00486ed025e252a0a1c79905fe1e1c2a2856f09d2136c26887730fbe015c3f34123927210ba088c58b088e25ac24a410d8ed200643bb40ed830a0c1c12c40e78b6e22cc4f285f50a6e039a03ec00908c60fb443d807d07c20f8c091809c81bf10d400e8585117a12bc47f80ed0cfa019c4c180090646087c0e780df09d616140bc8759037215c41bb837b05be0f8a06fc345013a037c5b783ec81db0bcc1f083e303ca0ec421b8111108101ae03585028163161422840a98be6222a049c5f301da0622022c5a3004500e60a18039015213940224039807224943eb403992f61fdc054858508ca22f427288c5069200e457c406b872a002201cc22d0b0a139446288bd007201ac04989d1091a29b41ed80c90aa502a60aa810d140e02a40a2822d016105164bd85fd069102c608682a90b0a28fc40080c314a20f1413a812f00bd02a608682a901620894056848b01521c32086c4e50f361dd405887e112f616142d0849f04f20abc3c48057021a1fa202bc0570bad02c626f858510b61f5c0a28a4f0eba02c4111414589be01140a1805986ae01643b1414392f6091a09dc3150a19035e00c8317039e08dc28183a9086d02662408b69072e02640ad80d68267107c00580f515460f3c1ac41258c4614a208fc43308e904162188603083e26d408281c282130d5c02c895281f310c4301841f038e0e02077c29302ba21e454840e98982208201bc03705562574209811e81cf22cc07384bc81671224059403b92f6165401d88b280d7161411689d1070609ec53683630dfa0324231806b062603a2076c31513620f2441882ef025a03a6094827281cf16dc2c588b280e701cc29940e18bda15e42ac40b5816a007206fcac108c501de2718076819b138c5098077828a149c03b40cb815e031623a85c88183117c23440bf80a608c205dc225092d02662a48506811b16ec5b6828e811321440e040458b0a166c2fe8975008901a618d80688107136c522401780d603ec00b80130112020c1138387025e04ac36183ea8107022400b801301f6023420f8a690812134c1c58083136a1492046c08901f601ac04683a50d86288a046c019011210ac00b801301f601ac2ff83a513be1b0c132857b0b1e109c000808d05aa269c0f1856e811b022400c842b01f601ac1d286c304ca163c000842713be17fc0f681f30add022600b8339072e121c5348673039218840f98ac080f703641f1406d81f601ac55082d1070e03bc17e405181ca038c0d982b4802f03ec0448409083e01ec4ef8019003a2a8402881c9007a07b40f7800708560c4c095806b00da02342ff80990af21404296801702ae05ec2588001033a15d41f58377037e09e401a85a30fe61fa425487e0806b1fd43f184a90fd5005e02880fb0112277c0e4840900320074550803d013215e4189808d083e01ec17381ed03de04ac17f806b012a028c5b58001033e07c400b82f90b4600d204cc0fb0112102420f842b003a277c00c808d0bfe01440e4803d03da001c207857f090213dc000856e811b03ec04489df003a260c550408980a20074097812d04a60264534405180da1164028407b81f601b403d8089011a007405d8aa105ae15e433989df14d204b404c839b07ee0eac0a38822813303ec1688aa1071e) (ReplayFast.packedGroup 6 0x46c28787e100c205640bf84c114821fa2030c0190d4e24dc24481cb11321022027c04f00321a9c00e8095016e23a4327865b065e034c0e9875c809f00143f980190d4e0074410823d0c7e1904409865904b2052c196832f02f602dc0d2813101a21dd43ae80e501c606d40268094806b00142ec87890fe60b6404b811706c2080c410805511ea02cc15e84bf03da1404240867d069a0be200bc00500321a9c00e852d009e0e3c1ca84f709f613bc16b82d5160e0bfc0de80d505b223e4004801702420c4c36584090236016416281ed006a025404b80510b460fb42c7819f03e20be2028c019004601043c587e308ae208201ac0050d96006435388db03ee05ec02885a3008200d42c7809880a300143f987bd07f201443ae404f881e0064353801d01aa0b5c0e783a4808b0064353839710fe103401d800d801a1ce201dc0050fe615ac3398b18801b0f2424381c90c4207cc1698ac10422003201bc0fb0645007e00288b30d4e08b42308487012a17fc08c85190ad9006e0e783110ff1003e3fb875f03be003c3ce822d147e2004061859312ce0f1419e801b0146025451280f708c5006e1168151117e09da007c7f703be1d7c0118285001e1f8c00d878b00721a2c320801f012e02ac077823f047a11d43bb815905b20dd42e48603006e071201cc7d90046165c58684c100761faa00fc3e3003e0d2c00e401f87c60d2c3fb875f07c2036c1f183430866006c007825503be074c04a885701ee1fac3b28aee8037003c3f181df0046089c4ae87fd05d605a420f8343060a27d458681590d1622ac249400f8a3a0422005c01900d10016002892b12f61a9a002c01b125600e400280630b4e00ba002c0050016161447f800f011e03c4030400f809e161447f80050016003c02a8229003e0114030c01d09f22da2022c585001e01544e8834f071a0d7c05a401f81162744243838d0599003e027858511fe002c0e4800f07ba0f8403f857d003a0cdc310400f8b0a002c027800f05da07240298045003e2a842be801d0c42206c181833b086e0fbc1f4844f00f611ac2cf401f8b0a002c027800f05da072402988ff058601f400f400f83920b3c169857d003a188440d833b001d013e002800b09e21d641698519009e08dc032400580c20724043857d003a02340028055011f0d2c4e24005876a0012046c4ff10060e3410e40878016143403081c9027e002c04382d100c2072408d805507620f8c030858500160724301808713a2152c101408780c21614005850d13a20724078808b00aa100c2c2800b0a1a274404583e080c3002c286858500c201f42be862b003901f64e880fd05ad0186005850d0b0a018403e807f93a2022c16b407d80fa15f400e85470a0d01f6030800b046e01f428c850d1192140447c89b50afa121c045820280c30f84030807d876a0ea4281406180160f8411b805506d6002c02a857d13520f8400fc925086d002e022800b0596161416489d1003e03f404580f1024e021c28c850300c201be1cc81fb07520f92030c06707821742005c00b003f161447f400b803e018402285850016274424382c71306021c283833706760e4c1ee89c507c6288c1f7807f07b2118c23580d91551002e00f80610b0a00745b4800b09fa0b54495807d0bb20e641e088d48017002c2f9800b00de129a005c06f0b0a2da400e804500ce01f428d8603011a0024095882b014a0a3c00582bd0a050236104809d04c2140a03ec04500ce161400e801f00c22494046898300f9023600e80450146157c04a80bf025601640eb406f808a260c043401f8b0a089c4e8804511fe2ad44ad854b012a04ac0378087011a072415e801e811b05f428188d911f1021e21c813c80df13f40be88f907520e9c1f24061808a006400b832700c208240be88f9071e232a030c58511fe005c00c8045064e04f4037840d072e2da42af84810162161447f813300320114030406f8032161447f8133008a1054339873916d2054c240800713fa0ffc45481d300c3037c1ad405982360bf2026c4890099011602283150152024a022c92b008a00e2024c135061a0cba021c5350f55008e01187f480770fec030875e806f0bb40e4806e805f00ec3e480590f8200dc3e580490efe00bc14880870f421a2c03481c507ea0fec02187b10eaa0f5c060808d02121f0c346815d0ed213a42ae801d0146074c0758095023a044a038c55b10c501be11081f480d300dc3e5804902ce1dfa024c03b0f9201643e08a1d006e1f2c561806f006e1f2c0348603024a071401981c9009101be01b87cb00d2180c2188003086601bc09281c50ffe18240e4828f024e00441e183230af2258c0aa839880df00dc0a34069806e1f2c03488c315860492034c0370f962b0c28881c4806f16dc459858b0b6e22cc4f28537138616dc459881d138601c43bf82270b6e22cc4f280590f8200ec3e480690f6200dc39681cf062e03841fd80d7021500de4e180710efe089c4f289d10182011c2db88b300de050401d87c9011e1f14038877f13ca270c4ad87c3098204143448813044e16dc459803703522a543c882ff04b602dc1f98095077e0afc1658156811f279424085b711661624038877f156a270a038c2e50b6e22cc4f289c3006e01643e0803b0f920fd41fd87b10eaa162c0ad80710d160c5c2a78641011e))) (q (ReplayFast.packedGroup 6 0xf6c03580af009a0154113804500660224018804709d20d7c1be83cd011600241a0832b0af20fa2008c22713520724027803d00ce004404380188153164c112843300d60114019804704960cf41f483ef042e099c0088940806b09440b2803480cb1f4c2d587d8806b09440b5803480070134001402b9586008c03285110056230c03ec5af00850196032807c805716b4035401f8b921d4423a4007809a001a00cc32312c5001e00c8007044a09e400180bb049a092c057805502d61d2a00cc007003e00ac14b8019091602b405d81ef0006180c115401f84f2001c00f8603044a02a4057804d00a902a612683e506a6000a00fc2f10a45001e003881f003d01f6561802280eb17042e281f300fa01ec427810e80df01bc05386b100e9029e02b848709fd02962be848700ea0b52051c6b1014615e424388c6814713fc1b5805300a90286029807c811f01bc0174021811e008204fc5c904920f9204dc5b1004100162f78091000a199a032c5ab00410166032805900110266094807e81270f8404c809307b9026603e8b5d005d024e4f1893b16fa01ea047c5ab0045009609c81350049007e3fd801f050200aa040c081041a029a046c3fd08c500461fe801081170ff41ce408787fa0e6203fc3fd020500be206802e80fb101c017407b881200ba03ac0fd005d01ce212802e80df03d4017406d81f600ba035c41f005d01a6211802e80cb11640174063888600ba030c419005d017e1ca802e80b311540174057872e00ba029c38f005d01462fd8390803703fc00d404b8542012a027c0530c110136218889e808b08cc06d40418bde0cd201fcb65004500de14880368077103c017403785361d3450182a5006d004e0e98012800b001402b4037800a1b2a01ac005130900c600281e0805700143b94021800a1fb200fc0050f31006e00287ba803300143ad4017800a0a940d8400d801a000200ac0050361003628888290bde2814006851102c214dc00c811b05ea07b40f381451226121c4728962801b14442f781610a6e212c2e188050006058c1d48860800f00143a780210f310006000843b00322bd2000c001116614dc00088b3006200540068007090e039c2804007800e00540008031116600745638140800f001400a8001005e169c00680070fe600c44598017090e022c22f8141089a073c281806f1631005e280803f09fd00560028001005e169c459803103521e6c00b85790bda0bfc3f98285002a1f8424087e909822ccc34488130d45005e00088b31292000400684ff006214040e788b306322bc40044015801a000401888b308f6140427f81cf103a00241df809a8027027c04a400d8a1e144c000802f0b4e142401888b3001a095411683150352004c00d84b6802700143f982e111f203e2006c37f000200bc2d3879b0fc21fa40068005000200bc2d387f3106e13b414283070612004c4bf84a9077201ca009c001006222cc17f817b002d00360028001005e169c3f987e909821e6c28c8509000e00c44598013050a2ccc006868b0d121a540c188ab10261844248848f04b6076405b801f062e0c6408386d106d2007404280f1012a005405287bc803f000401888b3002f162c08885ed0aca126c0a04013800a000401785a70f361fcc0bd800d850a298a003c001005e169c01888b302761e6c286883d00260744244817502da143c0028001116600c401785a70fe60a1417f85090fc2001c2ea856107461fa42608b330d161a244558813092209640ac817b0099001e00084471165000600c86a7000203ec003801d01fa0744244800d0a0e15640b684f5072a22fc193400d80321a9c01b8000800f0064353800101f6001c1918738800f0e5c24380190d4e000407d80f500aa001c203832308dd001e00c86a7000203d4200851901e5000600c86a700020e5c43f8045081a168c011813710fe0e5c006400180321a9c00e800102a60b4416a83bd03920d6400388910011001e097812b081e1b8404a4001800a005c00c86a700020b9c47c82e9071e02cc03a80070ad60ebc23785ff09021552000c0190d4e005c01a85a300460b643c58001016605b4027811b0a1e00ac03087e302b2115c0bf400180321a9c00b80350bb2007c00e803b166e237c0008101001204bc096806c8003001446f8b370032168c3c5802305b200741fe802b0002015408b8095016e04b400481cf05ae0bfc474864d0ca6190434a823b163e056422b834702990006002802b11be00642d1878b004600741fe81c9154207b40f781f30a020bfc58b805f090211ec00087eb0fc62d4c22b810d0c6e06dc0dc8097056e037404a403b803200d42d1878b0d4e005c00f802305b2007402c8007008201440e48aa10fc6025c28182ff08ae02541ca8597016e2b743448009102604040a5802a803f006401a85a300462d9400c80350b46008c00b86a707fa0b9c47c82e9071e02cc14c829b050a01d4086875f0f3a15ac1d7846f017a007a01ac005002e0064353801d0fe600d414d8291050a1d743c4879b009e018c05040358032005c353803505ce23e4174838f016600ec03a4035802e0064353801d006a04040278063012a045c10188f5057a0c4c035406380321a9c00b80c9009f20f449b8395117d00d600287890fe60b6400b80190d4e007424f879b006a013c24480b302da) (q (ReplayFast.packedGroup 5 0x14ba002c005000e16b40114007800e000c56c85ad000b007c002800f0012164c4664009801211ec2888ab9014e015c29d85050416053c0388704801f003c0088003001e001c00985af15b1004e0038003018d004602185af00450016002801f0022008c004807c80230014011807d001f007c2888019003e144400889b5077a003c0098899039e02945834013936a0b4c0e480130b91003e2888011136a003c01d81c900ae158a002c01b07ea007c0028009000e000c3d18015002e18740128a3e8037007c0028009000e000c3cf801b002a005c2c9861d13b2012a00dc18f02861872004c5110022002400cc06900310026080822d136a0b4416a83130392002402a805f00e6023a007c00f00f6004e0398054800b001c0018ad9000a16bc06340058006001c0148ad90616001c0018ad90fba001c00f8021006e1444008800307062b6436e80150d761ecc3da878f0f6e006c3be868b0d121a5445586410d42204c30880ed04b6175c0af80050b9e14b429880a702da0074042801300f2028c024805905b20272002c6950c2210f421f8441000a01741cf83fb0c5a26d405c803b077a015c0424005887e110400240218a22004417588c302fa01cc034861a803f00840038003003e2b62012c08100b1001602d80250c7a001200fc01f07ea000c2d587b8803f001c032400f80d20282003c007001e077c2da87ae801f16b4003c5fb00c2018c03a40058662076c1974003800e000c0028007001e145c504400f8042000e00180070122199c28e860303de020a001c00700a2000c28e800f06ae0424041809f00ee1874222400f800e147400189530212020c2be8a43009a033437a8148800f001c006820f0246001e003800f0fc6000c01f878b0f5e0b6c02880390d16190411e809707c216d4035400f800e01f42d6800300a200dc003806b01260f8404b85af0a220e0c3bd87a50b921e9c16c80e8800f001c01180510fb216dc1fd800e800f16b4001806b003e009c1ee800707c1009e44f83e1136a02ac062401f80d614442e489b50033014c017801180de01b4191400794ce00c2001c003158600640138007015a094405d801f00d6180c219843102ca0f8c008834b03a6025404c807f07d604740fe40199586007c0358429005613cc2d68b10800f2b0c00385b70032033c05680bb004e10b40b48931022a00cc035860302ca0f8c1a581d310ae16b43f1800f0796205401c403392ba006600c842d022a00cc035860307c60d2c36a8251006a05942c980c916720fb404a836302520232019c01907c100c601789e300f5006600c80cb0b2608942bf80a9041d0066065820f023e) (ReplayFast.packedGroup 1 0x4002800b0006003404d4003800a003400480050016000c0034009800a010400285f103be113401640078b62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h96 h100 h105 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1142 71),Z2306,Z3317⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 Z1380 32),(R u121 Z2525 121),Z3823⟩,⟨(R Z628 u69 69),(R u32 Z1535 32),(R Z2748 u125 125),Z3968⟩,⟨Z907,(R (R u100 Z1849 100) u108 108),(R u121 Z3026 121),Z4055⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z1202 120),Z2362,Z3384⟩,⟨Z450,Z1404,(R Z2592 u122 122),Z3880⟩,⟨(R u71 Z720 71),(R Z1582 u96 96),(R u120 Z2792 120),Z3986⟩,⟨Z951,(R u6 Z1924 6),(R (R Z3102 u108 108) u122 122),Z4081⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1295 u58 58),Z2392,Z3564⟩,⟨(R u107 Z507 107),Z1459,Z2649,Z3924⟩,⟨(R Z789 u96 96),(R Z1687 u105 105),(R u120 Z2839 120),Z4010⟩,⟨Z1032,(R u71 Z1999 71),(R (R Z3205 u122 122) u125 125),Z4132⟩⟩,⟨⟨(R u71 Z302 71),Z1349,(R u107 Z2427 107),Z3708⟩,⟨Z574,(R u32 Z1492 32),Z2688,Z3946⟩,⟨Z872,(R u100 Z1775 100),(R u120 Z2896 120),Z4032⟩,⟨(R u6 Z1077 6),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3256,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1150 71),(R (R Z2325 u105 105) u125 125),Z3331⟩,⟨(R u65 Z396 65),Z1384,(R u121 Z2532 121),Z3858⟩,⟨(R u6 Z650 6),(R u32 Z1540 32),Z2753,Z3974⟩,⟨Z926,Z1881,(R u121 Z3036 121),Z4061⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1251 121),Z2367,Z3390⟩,⟨Z459,Z1411,(R (R Z2616 u49 49) u59 59),Z3898⟩,⟨(R u71 Z727 71),Z1586,Z2797,Z3994⟩,⟨Z973,(R u70 Z1940 70),(R u61 (R u57 Z3112 57) 61),Z4085⟩⟩,⟨⟨(R u70 Z274 70),Z1312,Z2412,Z3570⟩,⟨(R u107 Z516 107),Z1466,(R u120 Z2674 120),Z3928⟩,⟨(R u65 Z826 65),(R u100 Z1720 100),Z2844,Z4014⟩,⟨Z1039,(R u71 Z2004 71),(R (R Z3209 u122 122) u125 125),Z4137⟩⟩,⟨⟨(R u71 Z310 71),Z1357,Z2463,Z3763⟩,⟨(R Z578 u108 108),Z1513,(R u120 (R u100 Z2692 100) 120),Z3950⟩,⟨Z880,(R u107 Z1783 107),(R u120 Z2903 120),Z4039⟩,⟨(R u70 Z1093 70),(R (R u107 (R Z2217 u105 105) 107) u108 108),(R Z3260 u125 125),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1156 71),Z2329,Z3339⟩,⟨(R u65 Z408 65),(R u32 Z1388 32),(R (R Z2563 u49 49) u58 58),Z3862⟩,⟨(R u70 Z668 70),Z1571,(R u120 Z2781 120),Z3978⟩,⟨Z937,Z1889,(R u121 Z3040 121),Z4068⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1258 121),Z2372,Z3437⟩,⟨Z468,Z1421,Z2638,Z3904⟩,⟨Z739,(R (R u32 Z1612 32) u64 64),Z2823,Z4000⟩,⟨Z980,(R u70 Z1949 70),(R u61 (R u57 Z3122 57) 61),Z4114⟩⟩,⟨⟨(R u70 Z278 70),(R Z1320 u122 122),Z2416,Z3577⟩,⟨(R u44 Z534 44),(R Z1477 u125 125),(R u120 (R u100 Z2679 100) 120),Z3935⟩,⟨(R u65 Z834 65),Z1727,Z2849,Z4018⟩,⟨Z1048,(R u120 (R u100 Z2049 100) 120),Z3242,Z4141⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1370,(R Z2483 u108 108),Z3780⟩,⟨Z612,Z1525,Z2730,Z3958⟩,⟨Z889,(R u100 Z1826 100),(R u120 Z2908 120),Z4043⟩,⟨(R u70 Z1102 70),(R (R u107 Z2221 107) u108 108),Z3293,Z4161⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z1174 32),Z2358,Z3375⟩,⟨Z431,(R u32 Z1393 32),Z2586,Z3874⟩,⟨(R u70 Z677 70),Z1576,Z2787,Z3982⟩,⟨Z947,(R Z1900 u69 69),Z3083,Z4074⟩⟩,⟨⟨Z188,Z1269,Z2380,Z3515⟩,⟨(R Z496 u43 43),(R Z1426 u96 96),Z2644,Z3912⟩,⟨(R u32 Z755 32),(R u65 Z1676 65),(R u120 Z2835 120),Z4004⟩,⟨Z1000,(R u7 Z1977 7),(R (R Z3184 u58 58) u64 64),Z4118⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1344 u25 25) u59 59),(R u107 Z2421 107),Z3615⟩,⟨Z556,Z1481,(R u120 Z2684 120),Z3942⟩,⟨Z845,Z1736,(R u120 Z2888 120),Z4027⟩,⟨(R u6 Z1069 6),(R (R Z2142 u41 41) u58 58),Z3246,Z4146⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1375,(R u121 Z2516 121),Z3792⟩,⟨Z619,(R Z1530 u96 96),Z2739,Z3964⟩,⟨Z896,(R u100 Z1837 100),(R u121 Z2936 121),Z4048⟩,⟨(R u7 Z1120 7),(R u44 Z2239 44),Z3302,(R u7 Z1120 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1144 71),Z2311,Z3320⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1381 32),(R u121 Z2528 121),Z3825⟩,⟨(R Z630 u69 69),(R u32 Z1537 32),(R Z2750 u125 125),Z3969⟩,⟨Z913,(R (R u100 Z1850 100) u108 108),(R u121 Z3027 121),Z4057⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1210 u96 96),Z2363,Z3385⟩,⟨Z451,Z1405,(R Z2593 u122 122),Z3881⟩,⟨(R u71 Z721 71),(R Z1583 u96 96),(R u120 Z2793 120),Z3987⟩,⟨Z952,(R u6 Z1925 6),(R u61 (R u57 Z3106 57) 61),Z4082⟩⟩,⟨⟨(R u70 Z271 70),Z1296,(R u107 Z2409 107),Z3566⟩,⟨(R u107 Z510 107),Z1460,Z2651,Z3925⟩,⟨(R Z790 u96 96),Z1693,(R u120 Z2840 120),Z4011⟩,⟨Z1034,(R u71 Z2000 71),(R (R Z3206 u122 122) u125 125),Z4133⟩⟩,⟨⟨(R u71 Z303 71),Z1350,Z2432,Z3713⟩,⟨(R Z575 u108 108),(R u32 Z1493 32),(R u100 Z2689 100),Z3947⟩,⟨Z875,(R u107 (R u100 Z1777 100) 107),(R u120 Z2897 120),Z4033⟩,⟨(R u70 Z1086 70),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3257,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1152 71),(R Z2326 u125 125),Z3333⟩,⟨(R u65 Z399 65),Z1385,Z2537,Z3859⟩,⟨(R u70 Z661 70),(R u32 Z1541 32),Z2758,Z3975⟩,⟨Z929,Z1883,(R u121 (R u107 Z3037 107) 121),Z4062⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1252 121),Z2368,Z3425⟩,⟨Z460,Z1415,(R (R Z2618 u49 49) u59 59),Z3900⟩,⟨(R u71 Z729 71),(R u32 Z1589 32),Z2804,Z3997⟩,⟨Z975,(R u70 Z1941 70),(R u61 (R u57 Z3116 57) 61),Z4087⟩⟩,⟨⟨(R u70 Z275 70),(R Z1317 u122 122),(R u107 Z2413 107),Z3572⟩,⟨(R u107 Z519 107),Z1468,(R u100 Z2676 100),Z3929⟩,⟨(R u65 Z828 65),(R u100 Z1721 100),Z2845,Z4015⟩,⟨Z1041,Z2005,(R Z3210 u122 122),Z4138⟩⟩,⟨⟨(R u71 Z311 71),Z1359,Z2464,Z3775⟩,⟨(R Z579 u108 108),Z1514,(R u100 Z2693 100),Z3951⟩,⟨Z882,Z1784,(R u120 Z2904 120),Z4040⟩,⟨(R u70 Z1095 70),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R Z3261 u125 125),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1158,Z2341,Z3341⟩,⟨(R u65 Z411 65),Z1390,(R (R Z2565 u49 49) u58 58),Z3863⟩,⟨(R u70 Z670 70),Z1572,(R u120 Z2782 120),Z3979⟩,⟨Z939,Z1890,(R u121 (R u107 Z3041 107) 121),Z4069⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1260 121),Z2374,Z3509⟩,⟨Z472,(R Z1422 u96 96),Z2641,Z3906⟩,⟨(R u32 Z745 32),(R (R u32 Z1613 32) u64 64),(R Z2830 u56 56),Z4001⟩,⟨Z985,(R u70 Z1950 70),(R u61 (R u57 Z3123 57) 61),Z4115⟩⟩,⟨⟨(R u70 Z279 70),(R Z1321 u122 122),Z2418,Z3579⟩,⟨(R u44 Z540 44),(R Z1478 u125 125),(R u120 Z2680 120),Z3936⟩,⟨(R u65 Z835 65),(R u100 Z1730 100),Z2850,Z4021⟩,⟨(R Z1051 u69 69),(R u120 (R u100 Z2054 100) 120),Z3243,Z4142⟩⟩,⟨⟨Z315,Z1371,(R Z2484 u108 108),Z3783⟩,⟨Z613,Z1526,Z2733,Z3961⟩,⟨Z892,(R u100 Z1828 100),(R u120 Z2909 120),Z4045⟩,⟨(R u70 Z1103 70),(R u107 (R Z2222 u105 105) 107),(R u120 Z3295 120),Z4165⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1186 u56 56),Z2359,Z3378⟩,⟨Z437,(R u32 Z1394 32),(R Z2588 u122 122),Z3875⟩,⟨(R u70 Z679 70),Z1578,Z2788,Z3983⟩,⟨Z948,(R Z1901 u69 69),(R (R Z3099 u108 108) u122 122),Z4075⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1291 u25 25) u58 58),Z2381,Z3548⟩,⟨Z501,Z1428,Z2645,Z3917⟩,⟨(R u32 Z758 32),(R u65 Z1679 65),(R u120 Z2836 120),Z4005⟩,⟨Z1001,(R u71 Z1993 71),Z3198,Z4120⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1345 u25 25) u59 59),Z2422,Z3616⟩,⟨Z559,(R u32 Z1482 32),(R u120 (R u100 Z2685 100) 120),Z3943⟩,⟨Z856,Z1744,(R u120 Z2890 120),Z4029⟩,⟨(R u6 Z1071 6),Z2161,Z3247,Z4147⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1376 32),(R u121 Z2519 121),Z3810⟩,⟨Z622,(R Z1531 u96 96),Z2742,Z3965⟩,⟨Z898,(R u100 Z1838 100),(R u121 Z2938 121),Z4049⟩,⟨(R u7 Z1127 7),(R u44 Z2242 44),(R u120 Z3304 120),(R u7 Z1127 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1146 71),Z2317,Z3321⟩,⟨Z368,(R u32 Z1382 32),(R u121 Z2529 121),Z3830⟩,⟨(R Z631 u69 69),(R u32 Z1538 32),(R Z2751 u125 125),Z3970⟩,⟨Z916,(R (R u100 Z1851 100) u108 108),(R u121 (R u107 Z3028 107) 121),Z4058⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1246 121),Z2365,Z3386⟩,⟨Z454,Z1409,Z2594,Z3883⟩,⟨(R u71 Z723 71),(R Z1584 u96 96),(R u120 Z2794 120),Z3988⟩,⟨Z958,(R u70 Z1935 70),(R u61 (R u57 Z3110 57) 61),Z4083⟩⟩,⟨⟨(R u70 Z272 70),Z1306,Z2410,Z3568⟩,⟨Z512,Z1462,Z2656,Z3926⟩,⟨(R u65 Z821 65),Z1701,(R u120 Z2841 120),Z4012⟩,⟨Z1035,(R u71 Z2002 71),(R (R Z3207 u122 122) u125 125),Z4134⟩⟩,⟨⟨(R u71 Z308 71),Z1353,Z2435,Z3756⟩,⟨(R Z576 u108 108),(R u32 Z1494 32),(R u120 (R u100 Z2690 100) 120),Z3948⟩,⟨Z876,(R u100 Z1778 100),(R u120 Z2900 120),Z4034⟩,⟨(R u70 Z1089 70),(R (R Z2168 u105 105) u122 122),(R Z3258 u125 125),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1153 71),(R (R Z2327 u105 105) u125 125),Z3335⟩,⟨(R u65 Z402 65),(R u32 Z1386 32),Z2541,Z3860⟩,⟨(R u70 Z664 70),(R u32 Z1544 32),(R Z2777 u56 56),Z3976⟩,⟨Z931,Z1884,(R u121 Z3038 121),Z4063⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1255 121),Z2369,Z3427⟩,⟨Z463,Z1416,(R (R Z2620 u49 49) u59 59),Z3901⟩,⟨(R u71 Z730 71),(R (R u32 Z1609 32) u64 64),Z2806,Z3998⟩,⟨Z976,(R u70 Z1944 70),(R u61 (R u57 Z3117 57) 61),Z4088⟩⟩,⟨⟨(R u70 Z276 70),(R Z1318 u122 122),(R u107 Z2414 107),Z3574⟩,⟨Z521,Z1471,Z2677,Z3930⟩,⟨(R u65 Z830 65),(R u100 Z1722 100),Z2846,Z4016⟩,⟨Z1043,(R u120 (R u100 Z2043 100) 120),Z3211,Z4139⟩⟩,⟨⟨(R u71 Z312 71),Z1360,Z2470,Z3776⟩,⟨Z609,Z1516,Z2700,Z3952⟩,⟨Z884,(R u107 Z1786 107),(R u120 Z2906 120),Z4041⟩,⟨(R u70 Z1097 70),(R (R u107 (R Z2219 u105 105) 107) u108 108),(R Z3263 u125 125),Z4159⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1163,Z2356,Z3372⟩,⟨(R Z417 u105 105),Z1391,Z2579,Z3864⟩,⟨(R u70 Z674 70),Z1573,(R u120 Z2783 120),Z3980⟩,⟨Z942,Z1892,Z3052,Z4070⟩⟩,⟨⟨Z141,(R u121 Z1261 121),Z2377,Z3510⟩,⟨Z473,(R Z1423 u96 96),Z2642,Z3908⟩,⟨(R u32 Z749 32),(R u65 Z1670 65),(R u120 Z2833 120),Z4002⟩,⟨Z991,(R u70 Z1951 70),(R u61 (R u57 Z3124 57) 61),Z4116⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1322,(R u107 Z2419 107),Z3613⟩,⟨Z548,(R Z1479 u125 125),(R u100 Z2681 100),Z3938⟩,⟨(R u65 Z837 65),(R u100 Z1731 100),Z2858,Z4023⟩,⟨(R Z1053 u69 69),Z2117,Z3244,Z4144⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1372,(R Z2486 u108 108),Z3784⟩,⟨Z616,(R Z1528 u96 96),Z2736,Z3962⟩,⟨Z894,(R u100 Z1829 100),(R u120 Z2910 120),Z4046⟩,⟨Z1105,(R u44 Z2235 44),(R u120 Z3298 120),Z4166⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z1193 120),Z2360,Z3380⟩,⟨Z440,Z1395,(R Z2589 u122 122),Z3876⟩,⟨(R u71 Z714 71),Z1579,(R u120 Z2790 120),Z3984⟩,⟨Z949,(R Z1902 u69 69),(R Z3100 u122 122),Z4076⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1292 u25 25) u58 58),Z2382,Z3550⟩,⟨Z503,Z1456,Z2646,Z3918⟩,⟨Z772,(R u65 Z1682 65),(R u120 Z2837 120),Z4006⟩,⟨Z1002,(R u71 Z1994 71),Z3199,Z4121⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1346 u25 25) u59 59),Z2424,Z3619⟩,⟨Z561,(R u32 Z1485 32),(R u120 Z2686 120),Z3944⟩,⟨Z860,Z1746,(R u120 Z2892 120),Z4030⟩,⟨(R u6 Z1073 6),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3254,Z4148⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1377,(R u121 Z2522 121),Z3816⟩,⟨Z625,(R Z1533 u96 96),Z2745,Z3966⟩,⟨Z902,(R (R u100 Z1846 100) u108 108),(R u121 Z2943 121),Z4052⟩,⟨(R u7 Z1129 7),Z2276,(R u120 Z3307 120),(R u7 Z1129 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u71 Z1148 71),(R (R Z2323 u105 105) u125 125),Z3328⟩,⟨(R u1 Z370 1),Z1383,(R u121 Z2531 121),Z3854⟩,⟨Z633,(R u32 Z1539 32),(R Z2752 u125 125),Z3973⟩,⟨Z925,Z1880,(R u121 Z3029 121),Z4060⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1249 121),Z2366,Z3388⟩,⟨Z457,Z1410,(R (R Z2615 u49 49) u59 59),Z3897⟩,⟨(R u71 Z726 71),(R Z1585 u96 96),Z2796,Z3993⟩,⟨Z972,(R u70 Z1938 70),(R u61 (R u57 Z3111 57) 61),Z4084⟩⟩,⟨⟨(R u70 Z273 70),Z1307,Z2411,Z3569⟩,⟨(R u107 Z513 107),Z1465,Z2662,Z3927⟩,⟨(R u65 Z824 65),Z1710,Z2843,Z4013⟩,⟨Z1037,(R u71 Z2003 71),(R Z3208 u125 125),Z4135⟩⟩,⟨⟨(R u71 Z309 71),Z1354,(R Z2459 u64 64),Z3762⟩,⟨(R Z577 u108 108),Z1512,(R u120 Z2691 120),Z3949⟩,⟨Z878,(R u107 (R u100 Z1780 100) 107),(R u120 Z2902 120),Z4037⟩,⟨(R u70 Z1091 70),(R u107 Z2214 107),(R Z3259 u125 125),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1155 71),(R (R Z2328 u105 105) u125 125),Z3337⟩,⟨(R u65 Z405 65),(R u32 Z1387 32),(R (R Z2562 u49 49) u58 58),Z3861⟩,⟨(R u70 Z667 70),Z1547,(R u120 Z2780 120),Z3977⟩,⟨Z933,Z1886,(R u121 (R u107 Z3039 107) 121),Z4066⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1257 121),Z2371,Z3434⟩,⟨Z466,Z1417,Z2623,Z3902⟩,⟨(R u71 Z732 71),(R (R u32 Z1610 32) u64 64),Z2817,Z3999⟩,⟨Z977,(R u70 Z1946 70),(R u61 (R u57 Z3118 57) 61),Z4089⟩⟩,⟨⟨(R u70 Z277 70),(R Z1319 u122 122),(R u107 Z2415 107),Z3575⟩,⟨Z527,(R Z1476 u125 125),(R u120 Z2678 120),Z3934⟩,⟨(R u65 Z832 65),Z1724,Z2847,Z4017⟩,⟨Z1045,(R u120 Z2045 120),(R (R Z3236 u59 59) u64 64),Z4140⟩⟩,⟨⟨(R u71 Z313 71),Z1365,(R Z2482 u108 108),Z3778⟩,⟨Z610,Z1517,Z2729,Z3957⟩,⟨Z886,(R u107 Z1789 107),(R u120 Z2907 120),Z4042⟩,⟨(R u70 Z1100 70),(R (R u107 (R Z2220 u105 105) 107) u108 108),(R u120 Z3292 120),Z4160⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1168 32),Z2357,Z3373⟩,⟨Z421,(R u32 Z1392 32),Z2583,Z3866⟩,⟨(R u70 Z676 70),Z1575,Z2784,Z3981⟩,⟨Z945,Z1895,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4072⟩⟩,⟨⟨(R u100 Z187 100),Z1263,Z2379,Z3512⟩,⟨Z474,(R Z1424 u96 96),Z2643,Z3910⟩,⟨(R u32 Z751 32),(R u65 Z1673 65),(R u120 Z2834 120),Z4003⟩,⟨Z999,Z1952,Z3158,Z4117⟩⟩,⟨⟨(R u7 Z285 7),(R Z1343 u25 25),(R u107 Z2420 107),Z3614⟩,⟨Z554,(R Z1480 u125 125),(R u100 Z2683 100),Z3941⟩,⟨Z840,(R u100 Z1733 100),(R u120 Z2886 120),Z4024⟩,⟨(R Z1054 u69 69),(R u44 Z2132 44),Z3245,Z4145⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1374,(R Z2487 u108 108),Z3789⟩,⟨Z618,(R Z1529 u96 96),Z2738,Z3963⟩,⟨Z895,(R u100 Z1832 100),(R u120 Z2911 120),Z4047⟩,⟨(R u7 Z1116 7),(R u44 Z2236 44),(R u120 Z3301 120),Z4167⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z1196 120),Z2361,Z3382⟩,⟨Z448,Z1403,(R Z2591 u122 122),Z3879⟩,⟨(R u71 Z717 71),(R Z1581 u96 96),(R u120 Z2791 120),Z3985⟩,⟨Z950,Z1905,(R (R Z3101 u108 108) u122 122),Z4079⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1293 u25 25) u58 58),Z2390,Z3563⟩,⟨(R u107 Z504 107),Z1457,Z2647,Z3922⟩,⟨(R Z786 u96 96),(R u65 Z1685 65),(R u120 Z2838 120),Z4009⟩,⟨Z1003,(R u71 Z1997 71),Z3204,Z4122⟩⟩,⟨⟨(R u71 Z301 71),(R Z1347 u59 59),(R u107 Z2425 107),Z3620⟩,⟨Z564,Z1488,(R u100 Z2687 100),Z3945⟩,⟨Z863,(R u107 (R u100 Z1774 100) 107),(R u120 Z2893 120),Z4031⟩,⟨(R u6 Z1074 6),(R (R Z2165 u105 105) u108 108),Z3255,Z4150⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1379,(R u121 Z2523 121),Z3817⟩,⟨(R Z627 u69 69),Z1534,(R Z2747 u125 125),Z3967⟩,⟨Z905,(R (R u100 Z1847 100) u108 108),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z4054⟩,⟨(R u7 Z1130 7),Z2304,(R Z3313 u96 96),(R u7 Z1130 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
