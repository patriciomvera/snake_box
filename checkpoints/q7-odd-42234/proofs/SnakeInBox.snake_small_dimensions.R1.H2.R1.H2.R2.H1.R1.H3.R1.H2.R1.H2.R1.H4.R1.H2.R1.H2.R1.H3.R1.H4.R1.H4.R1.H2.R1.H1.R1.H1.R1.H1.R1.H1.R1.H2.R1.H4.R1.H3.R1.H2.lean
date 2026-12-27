import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2438097 : Store4 := (node (node (node (node (node (lf 1335443) (lf 4094124085) (lf 15973843146) (lf 1335443)) (node (lf 1269787) (lf 128106595147973) (lf 2039991) (lf 1269787)) (node (lf 1324087980348211239) (lf 119311307415701) (lf 3277089) (lf 1324087980348211239)) (node (lf 3691421747) (lf 141302345490649) (lf 131953610063926) (lf 3691421747))) (node (node (lf 13825851550) (lf 1564735) (lf 16980484269) (lf 13825851550)) (node (lf 12684861595) (lf 120410416455883) (lf 2072701) (lf 12684861595)) (node (lf 128104447385737) (lf 119311307448473) (lf 1835104) (lf 128104447385737)) (node (lf 30239992635415) (lf 7248609381) (lf 125357748158536) (lf 30239992635415))) (node (node (lf 954848893111279762) (lf 4228325409) (lf 16175194319) (lf 954848893111279762)) (node (lf 14966579351) (lf 6376005711) (lf 69826371108926) (lf 14966579351)) (node (lf 11879686315) (lf 14698496154) (lf 136349643374616) (lf 11879686315)) (node (lf 66524279136297) (lf 7047258185) (lf 138553095848026) (lf 66524279136297))) (node (node (lf 3758358553) (lf 125907840344261) (lf 141303419314385) (lf 3758358553)) (node (lf 95119098552483) (lf 132505178595529) (lf 141304224751841) (lf 95119098552483)) (node (lf 16040468655) (lf 123710025195727) (lf 102266661453876) (lf 16040468655)) (node (lf 136901614280857) (lf 132506789388457) (lf 139654889193596) (lf 136901614280857)))) (node (node (node (lf 110512261243017) (lf 103916399665325) (lf 15973564586) (lf 110512261243017)) (node (lf 120407060603027) (lf 128107132035269) (lf 17249018089) (lf 120407060603027)) (node (lf 100617059360931) (lf 118761551593620) (lf 3342701) (lf 100617059360931)) (node (lf 32989107363890) (lf 1153045214564909264) (lf 109963645616186) (lf 32989107363890))) (node (node (lf 84672462880915) (lf 8523341871) (lf 139104396091597) (lf 84672462880915)) (node (lf 846764701413228692) (lf 14698520779) (lf 68727664771132) (lf 846764701413228692)) (node (lf 8560118005452542083208) (lf 136904298930329) (lf 2064508) (lf 8560118005452542083208)) (node (lf 279253966913847318) (lf 130307497435301) (lf 139651399532616) (lf 279253966913847318))) (node (node (lf 2080579607) (lf 34088887451680) (lf 17114718415) (lf 2080579607)) (node (lf 6509830169) (lf 14966989007) (lf 17249067199) (lf 6509830169)) (node (lf 11879686309) (lf 68725718605909) (lf 100066832859176) (lf 11879686309)) (node (lf 8120639541) (lf 7584161833) (lf 136354475212896) (lf 8120639541))) (node (node (lf 119309428007063) (lf 1026932878649893058) (lf 9445818464107210014896) (lf 119309428007063)) (node (lf 125905692565667) (lf 132506252353737) (lf 1157564759124410592) (lf 125905692565667)) (node (lf 12819226791) (lf 140202833862815) (lf 123157382692916) (lf 12819226791)) (node (lf 1116994424628641944) (lf 136905372803273) (lf 1116994424628641944) (lf 1116994424628641944)))) (node (node (node (lf 1417373) (lf 139100906021021) (lf 16175177957) (lf 1417373)) (node (lf 120409073901723) (lf 128106595131529) (lf 141303956185305) (lf 120409073901723)) (node (lf 1384489) (lf 6308905030) (lf 1245208) (lf 1384489)) (node (lf 103916265447573) (lf 9445746397715736690848) (lf 125356808634426) (lf 103916265447573))) (node (node (lf 99516339626131) (lf 105015911309471) (lf 9298240007367613317292) (lf 99516339626131)) (node (lf 6375858207) (lf 981897982156300482) (lf 17181941948) (lf 6375858207)) (node (lf 11745468587) (lf 1117015867454455960) (lf 100065759117336) (lf 11745468587)) (node (lf 1515577) (lf 129757741613220) (lf 131955623329876) (lf 1515577))) (node (node (lf 100615582834835) (lf 13624729795) (lf 62129722499121) (lf 100615582834835)) (node (lf 88521290514584) (lf 14966972615) (lf 17114718399) (lf 88521290514584)) (node (lf 15906218149) (lf 69825498701915) (lf 119858042454056) (lf 15906218149)) (node (lf 8120639529) (lf 66528037642341) (lf 136354743648356) (lf 8120639529))) (node (node (lf 119307280490633) (lf 598087) (lf 9445818463007429755056) (lf 119307280490633)) (node (lf 125906229469349) (lf 696403) (lf 3350935) (lf 125906229469349)) (node (lf 1450033) (lf 1008928926708908190) (lf 138550545711156) (lf 1450033)) (node (lf 103916399583387) (lf 1117024664621449416) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 148439304618014) (lf 1135011022429913260) (lf 16980484325) (lf 148439304618014)) (node (lf 981886983952629915) (lf 8560262142083443769480) (lf 8389615675) (lf 981886983952629915)) (node (lf 128104984289447) (lf 123709622493385) (lf 1523770) (lf 128104984289447)) (node (lf 101167217803412) (lf 59380608049250) (lf 139650460008506) (lf 101167217803412))) (node (node (lf 117108525703317) (lf 860289795624386718) (lf 69826572574767) (lf 117108525703317)) (node (lf 10671579287) (lf 14027432133) (lf 69826438225983) (lf 10671579287)) (node (lf 11745452195) (lf 122610245001371) (lf 119856968712216) (lf 11745452195)) (node (lf 66524279136309) (lf 60480119423014) (lf 123159932829786) (lf 66524279136309))) (node (node (lf 100066162565266) (lf 117111747289283) (lf 132507192074449) (lf 100066162565266)) (node (lf 11208532131) (lf 1712209) (lf 141304359002353) (lf 11208532131)) (node (lf 3288719399) (lf 6376087631) (lf 136350717116456) (lf 3288719399)) (node (lf 101717107974297) (lf 66528037642313) (lf 138554572243056) (lf 101717107974297))) (node (node (lf 7969714099905612644488) (lf 13826056386) (lf 811091) (lf 7969714099905612644488)) (node (lf 1026919682362613922) (lf 6174711890) (lf 3293455) (lf 1026919682362613922)) (node (lf 132503030849705) (lf 53332555735073) (lf 116560447045686) (lf 132503030849705)) (node (lf 855787295844155546) (lf 1117024664621220008) (lf 855787295844155546) (lf 855787295844155546))))) (node (node (node (node (lf 1597587) (lf 8389107771) (lf 15973843114) (lf 1597587)) (node (lf 102815008792731) (lf 128107668906183) (lf 2089143) (lf 102815008792731)) (node (lf 96218610196643) (lf 14497259716) (lf 3309863) (lf 96218610196643)) (node (lf 3959857203) (lf 123710025179297) (lf 136351656640566) (lf 3959857203))) (node (node (lf 10134659219) (lf 4228341815) (lf 139104396091621) (lf 10134659219)) (node (lf 10805813397) (lf 13893214411) (lf 68726792364093) (lf 10805813397)) (node (lf 101716705222793) (lf 136903762026649) (lf 1867876) (lf 101716705222793)) (node (lf 279253966913945638) (lf 130307766132933) (lf 131954818023496) (lf 279253966913945638))) (node (node (lf 954862087250813074) (lf 4228259873) (lf 16175194287) (lf 954862087250813074)) (node (lf 14966841503) (lf 7449747535) (lf 572024230268092478) (lf 14966841503)) (node (lf 11611234469) (lf 122060489179290) (lf 138548666662936) (lf 11611234469)) (node (lf 66524279136281) (lf 7047258153) (lf 139652607492186) (lf 66524279136281))) (node (node (lf 88520954929301) (lf 125908377215173) (lf 141303419314353) (lf 88520954929301)) (node (lf 99517145063587) (lf 132506252353743) (lf 141304224686305) (lf 99517145063587)) (node (lf 11745452199) (lf 140202833862875) (lf 109963242962996) (lf 11745452199)) (node (lf 136901614182553) (lf 136904835899593) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 11275534473) (lf 103916399665309) (lf 1941613) (lf 11275534473)) (node (lf 120409073885339) (lf 114912455598217) (lf 17249018073) (lf 120409073885339)) (node (lf 95668787273890) (lf 14295793812) (lf 3285391) (lf 95668787273890)) (node (lf 3758530610) (lf 1013431976446263456) (lf 116560715481146) (lf 3758530610))) (node (node (lf 86321931657363) (lf 8523341855) (lf 139104396091565) (lf 86321931657363)) (node (lf 2214846491) (lf 13893198019) (lf 68726725247036) (lf 2214846491)) (node (lf 8560118009301034123400) (lf 136903761928345) (lf 2080894) (lf 8560118009301034123400)) (node (lf 12416639143) (lf 129757943210180) (lf 119860995244116) (lf 12416639143))) (node (node (lf 3691192343) (lf 32989107322912) (lf 17114718383) (lf 3691192343)) (node (lf 1297089471455674392) (lf 13893198023) (lf 141304358887647) (lf 1297089471455674392)) (node (lf 12685025453) (lf 68725987057749) (lf 102265856147496) (lf 12685025453)) (node (lf 66524279119913) (lf 8121032777) (lf 138553498501216) (lf 66524279119913))) (node (node (lf 101715631349909) (lf 1026937276696404162) (lf 8892402629997261095088) (lf 101715631349909)) (node (lf 125906229436579) (lf 1008921229322191048) (lf 1157564759124345056) (lf 125906229436579)) (node (lf 16040452263) (lf 140202699612367) (lf 125356405981236) (lf 16040452263)) (node (lf 1531963) (lf 136905372803241) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1679517) (lf 139100905971885) (lf 16980517101) (lf 1679517)) (node (lf 120409073868947) (lf 128107668971721) (lf 1153058409375531192) (lf 120409073868947)) (node (lf 57178363133993) (lf 6308904982) (lf 1376296) (lf 57178363133993)) (node (lf 103915996881045) (lf 1153045214162190496) (lf 131953878499386) (lf 103915996881045))) (node (node (lf 117108525670547) (lf 140200551866551) (lf 1957999) (lf 117108525670547)) (node (lf 10805829787) (lf 14027432139) (lf 140754468831420) (lf 10805829787)) (node (lf 11611234467) (lf 1794139) (lf 102264782405656) (lf 11611234467)) (node (lf 3825655861) (lf 60480119652422) (lf 136353669906516) (lf 3825655861))) (node (node (lf 100615985504407) (lf 111063963566275) (lf 508967238281003056) (lf 100615985504407)) (node (lf 123156108132508) (lf 16040714439) (lf 17114587327) (lf 123156108132508)) (node (lf 15906349229) (lf 8523620447) (lf 123156577386536) (lf 15906349229)) (node (lf 8120639513) (lf 62129454227529) (lf 138553766936676) (lf 8120639513))) (node (node (lf 119309428007061) (lf 113812943986883) (lf 1007715) (lf 119309428007061)) (node (lf 125906229502117) (lf 6107603027) (lf 3162383) (lf 125906229502117)) (node (lf 7583703081) (lf 1144037465621479582) (lf 139650057355316) (lf 7583703081)) (node (lf 105015911211163) (lf 1117024664621449384) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 1433759) (lf 1135011022429913244) (lf 15906676941) (lf 1433759)) (node (lf 981886983818403986) (lf 8560262142083443753096) (lf 8523833435) (lf 981886983818403986)) (node (lf 101716168335497) (lf 136904298930389) (lf 1638472) (lf 101716168335497)) (node (lf 103366241058964) (lf 59380608049250) (lf 116561655005256) (lf 103366241058964))) (node (node (lf 117110136316053) (lf 1144019321196232862) (lf 8523735119) (lf 117110136316053)) (node (lf 12819095707) (lf 15906513101) (lf 69827176546398) (lf 12819095707)) (node (lf 12550791339) (lf 14899962058) (lf 123155503644696) (lf 12550791339)) (node (lf 3825655849) (lf 1908841) (lf 125358956118106) (lf 3825655849))) (node (node (lf 1253401) (lf 125907840311491) (lf 141303419347177) (lf 1253401)) (node (lf 11476967587) (lf 62128917192777) (lf 141304359002337) (lf 11476967587)) (node (lf 4228243495) (lf 8523604059) (lf 138549740404776) (lf 4228243495)) (node (lf 101717107875993) (lf 66528037642281) (lf 139654083887216) (lf 101717107875993))) (node (node (lf 7969822186296669536392) (lf 57179973951558) (lf 679987) (lf 7969822186296669536392)) (node (lf 1026919682631049378) (lf 6174711890) (lf 3326223) (lf 1026919682631049378)) (node (lf 132503030833321) (lf 53332622934048) (lf 119858981978166) (lf 132503030833321)) (node (lf 103366643761306) (lf 16040960203) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1597603) (lf 68723570860085) (lf 130857723052202) (lf 1597603)) (node (lf 120407194837147) (lf 119310502125705) (lf 17047683254) (lf 120407194837147)) (node (lf 100616656707747) (lf 118761551593620) (lf 3178833) (lf 100616656707747)) (node (lf 3959873587) (lf 141302345441489) (lf 138550679928886) (lf 3959873587))) (node (node (lf 10403094675) (lf 8523341883) (lf 132507057823949) (lf 10403094675)) (node (lf 12684894365) (lf 120410282221763) (lf 68727664902236) (lf 12684894365)) (node (lf 6789194545579406164104) (lf 136904298930377) (lf 1966192) (lf 6789194545579406164104)) (node (lf 279253966913945622) (lf 130307766132901) (lf 136352864600136) (lf 279253966913945622))) (node (node (lf 954862087519248530) (lf 4094042145) (lf 140203907735759) (lf 954862087519248530)) (node (lf 8191210140627843104918) (lf 7449862223) (lf 17249067247) (lf 8191210140627843104918)) (node (lf 12684992683) (lf 53332555817045) (lf 139648178307096) (lf 12684992683)) (node (lf 3825639465) (lf 8121098345) (lf 125359358771296) (lf 3825639465))) (node (node (lf 119307817394327) (lf 125908377247941) (lf 141303419117745) (lf 119307817394327)) (node (lf 125905424130211) (lf 132505178579145) (lf 141303956250849) (lf 125905424130211)) (node (lf 12819226795) (lf 123710025195679) (lf 116560312827956) (lf 12819226795)) (node (lf 1116994424628740264) (lf 136904835899561) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 13423018121) (lf 139100906021045) (lf 68727060930661) (lf 13423018121)) (node (lf 102815008776339) (lf 128107668906181) (lf 16712016089) (lf 102815008776339)) (node (lf 100067236446375) (lf 118761551593620) (lf 3252619) (lf 100067236446375)) (node (lf 4026990645) (lf 1153045214564909216) (lf 119859250413626) (lf 4026990645))) (node (node (lf 99516071190675) (lf 69823216705591) (lf 139104127590605) (lf 99516071190675)) (node (lf 6375612447) (lf 14698537163) (lf 17181941996) (lf 6375612447)) (node (lf 8560118009301034107016) (lf 1117015867454554312) (lf 92369177608216) (lf 8560118009301034107016)) (node (lf 12416639127) (lf 129757943210148) (lf 123159530176596) (lf 12416639127))) (node (node (lf 1252030385236410391) (lf 13356277955) (lf 1144046262788145326) (lf 1252030385236410391)) (node (lf 123705863954585) (lf 14966972619) (lf 141304358756543) (lf 123705863954585)) (node (lf 15906250925) (lf 1826911) (lf 109962437656616) (lf 15906250925)) (node (lf 66524279119897) (lf 8121032745) (lf 139653010145376) (lf 66524279119897))) (node (node (lf 119307817394325) (lf 1026937276964839618) (lf 9445818464107209818288) (lf 119307817394325)) (node (lf 99517413531813) (lf 1080978823360118984) (lf 1157564758855909600) (lf 99517413531813)) (node (lf 16040583343) (lf 140202699612319) (lf 131953475846196) (lf 16040583343)) (node (lf 4501284810151336230954) (lf 132506789159081) (lf 4501284810151336230954) (lf 4501284810151336230954)))) (node (node (node (lf 1679533) (lf 139100905971869) (lf 16175177933) (lf 1679533)) (node (lf 837756402579759250) (lf 8560226109437932765320) (lf 8523849851) (lf 837756402579759250)) (node (lf 92919941079177) (lf 5503500310) (lf 1474612) (lf 92919941079177)) (node (lf 103366442524836) (lf 827491) (lf 136351925076026) (lf 103366442524836))) (node (node (lf 117110136283283) (lf 140200551866543) (lf 8523751535) (lf 117110136283283)) (node (lf 10805829783) (lf 13758980293) (lf 16980476092) (lf 10805829783)) (node (lf 12550774955) (lf 4501428942933745877066) (lf 109961363914776) (lf 12550774955)) (node (lf 31339772813353) (lf 60480119652390) (lf 138552693194836) (lf 31339772813353))) (node (node (lf 100615985488019) (lf 117111478853827) (lf 508967238012370992) (lf 100615985488019)) (node (lf 123156108132504) (lf 16040845519) (lf 1153061708313116862) (lf 123156108132504)) (node (lf 8707709976289488486564) (lf 69825498701903) (lf 125355600674856) (lf 8707709976289488486564)) (node (lf 66524279021593) (lf 66527500738633) (lf 139653278580836) (lf 66524279021593))) (node (node (lf 101715631349897) (lf 13423403202) (lf 1007699) (lf 101715631349897)) (node (lf 810742502202319010) (lf 745555) (lf 3244303) (lf 810742502202319010)) (node (lf 97318524526761) (lf 1144037465621381278) (lf 102266795671606) (lf 97318524526761)) (node (lf 104466222637226) (lf 1080992018976014504) (lf 104466222637226) (lf 104466222637226)))) (node (node (node (lf 1695903) (lf 1135011022429847708) (lf 15906676909) (lf 1695903)) (node (lf 10805813403) (lf 1663051) (lf 8523833403) (lf 10805813403)) (node (lf 128105521160359) (lf 123709622493337) (lf 1736788) (lf 128105521160359)) (node (lf 1499191) (lf 6980149346) (lf 119860189937736) (lf 1499191))) (node (node (lf 117110136348821) (lf 1144019320927797406) (lf 8523735087) (lf 117110136348821)) (node (lf 14966579355) (lf 15906480325) (lf 69827176546366) (lf 14966579355)) (node (lf 12550758563) (lf 14899962010) (lf 125354526933016) (lf 12550758563)) (node (lf 3825655833) (lf 7584161893) (lf 131956025983066) (lf 3825655833))) (node (node (lf 30788473266198) (lf 125908377182403) (lf 132507057856721) (lf 30788473266198)) (node (lf 11476983971) (lf 1513271052884099144) (lf 141304358904033) (lf 11476983971)) (node (lf 11879702699) (lf 8523604047) (lf 139649252048936) (lf 11879702699)) (node (lf 101716973658265) (lf 136905372803301) (lf 138555109113976) (lf 101716973658265))) (node (node (lf 7969822190145161576584) (lf 6979919942) (lf 67076786634802) (lf 7969822190145161576584)) (node (lf 1368103) (lf 696402) (lf 3227927) (lf 1368103)) (node (lf 97318457409704) (lf 53332622835744) (lf 123157516910646) (lf 97318457409704)) (node (lf 104466155389082) (lf 15906463915) (lf 104466155389082) (lf 104466155389082))))) (node (node (node (node (lf 13020446866) (lf 8389107765) (lf 15839346858) (lf 13020446866)) (node (lf 102814874558611) (lf 119311039013061) (lf 2039929) (lf 102814874558611)) (node (lf 100617059377319) (lf 14497259668) (lf 3318163) (lf 100617059377319)) (node (lf 32989107363890) (lf 141302345441441) (lf 139650191573046) (lf 32989107363890))) (node (node (lf 10403111059) (lf 8523341879) (lf 132507057823917) (lf 10403111059)) (node (lf 12684861589) (lf 13758980291) (lf 68727664902204) (lf 12684861589)) (node (lf 8560118009301034123428) (lf 123709622395033) (lf 2031736) (lf 8560118009301034123428)) (node (lf 252231819058266134) (lf 128108474179749) (lf 138551887888456) (lf 252231819058266134))) (node (node (lf 1237015) (lf 34088887451696) (lf 140203907735727) (lf 1237015)) (node (lf 1318945) (lf 14027448523) (lf 17249067231) (lf 1318945)) (node (lf 15906218155) (lf 68725987057755) (lf 98967321215016) (lf 15906218155)) (node (lf 3825639449) (lf 7584161865) (lf 131956428636256) (lf 3825639449))) (node (node (lf 119307280507017) (lf 954875284611965122) (lf 9445818464107210014928) (lf 119307280507017)) (node (lf 99517413499043) (lf 132506252353741) (lf 1157564759124410608) (lf 99517413499043)) (node (lf 16040452267) (lf 140202833862863) (lf 119858847760436) (lf 16040452267)) (node (lf 1116994424628740248) (lf 128108474212521) (lf 1116994424628740248) (lf 1116994424628740248)))) (node (node (node (lf 13423149193) (lf 139100906021037) (lf 200118633341028) (lf 13423149193)) (node (lf 120407194820755) (lf 119310502109321) (lf 16712016057) (lf 120407194820755)) (node (lf 100067236438178) (lf 5570617367) (lf 3187075) (lf 100067236438178)) (node (lf 103916265447589) (lf 1153045214564843680) (lf 123157785346106) (lf 103916265447589))) (node (node (lf 117108257235091) (lf 105015911309487) (lf 139104127590573) (lf 117108257235091)) (node (lf 4228112407) (lf 14698504387) (lf 140754468831420) (lf 4228112407)) (node (lf 1400875) (lf 1117012018828214424) (lf 98966247473176) (lf 1400875)) (node (lf 855785096552431766) (lf 127558718357668) (lf 125358553464916) (lf 855785096552431766))) (node (node (lf 87421443301523) (lf 13624713411) (lf 1974385) (lf 87421443301523)) (node (lf 123705863938201) (lf 16040714443) (lf 17114718431) (lf 123705863938201)) (node (lf 12684992677) (lf 6510338139) (lf 116559507521576) (lf 12684992677)) (node (lf 3825541145) (lf 7047028777) (lf 131956697071716) (lf 3825541145))) (node (node (lf 101715094446217) (lf 1630279) (lf 9445818464106941382832) (lf 101715094446217)) (node (lf 125905692598437) (lf 1080987069898670284) (lf 1157563659344281824) (lf 125905692598437)) (node (lf 8781505959783715651750) (lf 1144037465621479630) (lf 136351522422836) (lf 8781505959783715651750)) (node (lf 4501284810151336230938) (lf 136904835670185) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 13691617436) (lf 851282596235411612) (lf 16175177901) (lf 13691617436)) (node (lf 981871590655615122) (lf 8560262138234951729288) (lf 8389615707) (lf 981871590655615122)) (node (lf 128104447402149) (lf 6308806678) (lf 1490998) (lf 128104447402149)) (node (lf 103366442524820) (lf 1876069) (lf 138550948364346) (lf 103366442524820))) (node (node (lf 99516339658901) (lf 140200551866527) (lf 69826572574799) (lf 99516339658901)) (node (lf 14966595743) (lf 15906480331) (lf 2089087) (lf 14966595743)) (node (lf 102816082649251) (lf 4501428942933745877018) (lf 116558433779736) (lf 102816082649251)) (node (lf 31339772813337) (lf 57181181886502) (lf 139652204838996) (lf 31339772813337))) (node (node (lf 100066162573463) (lf 125907571876035) (lf 141303419363561) (lf 100066162573463)) (node (lf 123156108116120) (lf 8781650092566125297862) (lf 141304359002361) (lf 123156108116120)) (node (lf 1433647) (lf 69825498701855) (lf 131952670539816) (lf 1433647)) (node (lf 101717107974313) (lf 66527500738601) (lf 136355548954736) (lf 101717107974313))) (node (node (lf 6789122479188201341064) (lf 13826064583) (lf 1007667) (lf 6789122479188201341064)) (node (lf 1026915284316102818) (lf 1744981) (lf 3260687) (lf 1026915284316102818)) (node (lf 132503030849709) (lf 1843297) (lf 109963377180726) (lf 132503030849709)) (node (lf 104466222637210) (lf 1117020815994978472) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 1695919) (lf 1135011022027194524) (lf 16980484301) (lf 1695919)) (node (lf 10537361557) (lf 113813212455107) (lf 8255135803) (lf 10537361557)) (node (lf 128105521160357) (lf 136903762026697) (lf 1785946) (lf 128105521160357)) (node (lf 34638441930775) (lf 7248584802) (lf 123158724870216) (lf 34638441930775))) (node (node (lf 810733705035423890) (lf 4228358177) (lf 17114734831) (lf 810733705035423890)) (node (lf 12819095703) (lf 1062963875027697860) (lf 69827176415294) (lf 12819095703)) (node (lf 837765199746654370) (lf 122060489179290) (lf 131951596797976) (lf 837765199746654370)) (node (lf 8120639543) (lf 8121032805) (lf 136354072559706) (lf 8120639543))) (node (node (lf 3758301206) (lf 117111747322053) (lf 132507057856689) (lf 3758301206)) (node (lf 93469629776035) (lf 123709085573321) (lf 141304224751857) (lf 93469629776035)) (node (lf 12819243183) (lf 8523603999) (lf 100067638165556) (lf 12819243183)) (node (lf 136901614280873) (lf 132506789388489) (lf 139654620758136) (lf 136901614280873))) (node (node (lf 7969822190145161560200) (lf 6979977289) (lf 2089209) (lf 7969822190145161560200)) (node (lf 3691323431) (lf 753749) (lf 3277079) (lf 3691323431)) (node (lf 131953275027628) (lf 123710025179345) (lf 125356540198966) (lf 131953275027628)) (node (lf 1548349) (lf 16040681643) (lf 1548349) (lf 1548349))))))
set_option maxRecDepth 524288 in
private def p2438097 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab420046d380120a62368c2ad05ad06de0db81a48d9f0ff41a046cd8836100415a83aa8d9702f40fb46c9882a105c00b44f389e600621abc357097d1b1e1a385aa8d8b060402581b7034d1b0e24a84a686570fbc1958492808b009404f804481f7036c07d46c1892e0d1c25246bf85520cea35ec13d03e9095e12b83aa8d7707fc25346b985ea16aa341c68309751ade13083aa8cb707f40fa80a10c15109e213865a8d6b12c4359c33d0676054c05085ff002d1ac613883168d5f11dc0c346ad8026005410b46ab877e0eda354c2bb05d51a9e0c2822303451a960bc844708dd1a8e0a582168d43060c0c085748a1f02841a044f38a1e13ca27fc019009a13dc28584fe8d3f060c0c3469d892a197a328c43308050ef61de86508d37125c254469985ea0d3c1884697878e09fa32bc3df0cad1a5611284bc89eb13d400c4693887e1352348c04b0d1f09c418a468d85ea0d3c278468b85ea0c4a344c13d03f91a1e20683988d0b032402ec04b00b91a0e23a83128d03133c200467f893218f233ec44d080119ee0c081868cf300d40cd423f847e0dea0f2c1e5007607a233bc435097501a60398069005119d617884f08ce703241bd467185e20c4a337c17308a519b60ff84b4895f1364257466789b212b232fc3530975195607e83b48c5b072431545ed8402061a284c2f105f513ee1ea839889e309c41884455840e12a210dc24f056a09b210cc21b00220862207c2bb05720eaa1edc49b02250b16238816108cd0b0e11384bc848b10d4260424386a6044e11384be818f00ec18340498caa149c0e9804880c318bc29140498096145c024862d08ee11cc24e84950a3214a431a820d096a102c20c839f0a45012632a804b0092145c241852b018e14540c6806103fe08fc10380c9097a14a429084350962138c29240c78a2e120c295852705fa018428e80c90a4217b431785230586031c31c8528818f091406384a70226149421a86330976090c1a6845505b20e3a161c5270c5e148c241852b00c2032429082c50a52138c16185250a2618cc0eb80f1044a06541068518858b14ac12284a1094e044c2734245847e0914333865e8227113c317852308160f6c289811304860b1427d840f09e214221edc0f107c20eb2161c4e305860f6c292466b882612b2334c2710765199e25e862f086a148c292866581e20f84331c41107590b0e0e9811300c205cc064852509c61482160c2c1058519861ec827e866f0bd41a783368cbf044c289427f85b609fa32ec20d0969196e21280168cb310ec25d465784c60eaa215c429085517b61e585ed0a35195602586538902145a328c4350c9f0e541d9464d85fa1472119c23303ed192e0b4802085870b0c25d442b8856005a2f6c3bb077e0f3429185ed0a25192612f83028c8f030c11e4645881a190e1de86248c830d4c25f463f886e12ea17ec2f105f918f610184a88c7312c42568213042a18e231dc259060510be217801685ff0d2c17f418b8302062a31bc351097d0b1625f84bd058a18da31cc42d002d18de21e80188c6b062c28a4633886a12f2318c40d0a4518be1ca839c8c5b120c295462b8306062a314c2f305f9189e0c18205030d18961ca839a8c4304f42044605856e0d02301c0ff076917fe15b84ac89af135c30285cc89af135c2ff813b027a126c30185b9055e0ab400380210126188a302c6210b9611dc31281ff041a15a423f86050b91189631085cb0bfe135c1fe84b48c4707dc061833c8c43135c2ff813b027a125424b85cd0b720abc30b861f800e1876049833c834b012c0d2461b81fe068a304c04b0625135e2ff813b0c12135c2e684950936172c2dc8091011600842fb860788020b5419d44d78bfe04ec26b85cb092e16e430b833a89af181c23984b50962102c20c841309ae17142f183988c13181c30483430b72126c2e684970b9607dc26484b08c13181c1a085b90936173426981f68c0f17fc09d81f10c0e173430485cb092e16e41a1861786da0dac01046098c0e173430a8401098a12b2303c5ff03e2126c1a085b88bff181c0fd86090b9a185c2ff84090806181c30a85cb092e16e415680210c3308d40fe46178c121734303823703f9185610885f68c270844307c20f002d182630384950b9618240fd8603892a172c10886028c13101c2fb821103f5181e30480a10c0e024430585ff0b9a125430185cb0bee101a305c4030812054c15b80168c0f181c304c60b0126021c2dc81f5092e18242e5860d8bee100a305c60d0122022c0fa8609080610242fb82ad0b96008424a860a8c1b18342e484730b72125c2e581f50c12100c20584130832171c2fc85c48c1b07d405d86090806102415b860d000e183c04582ad002e00840a8861182d2037a307c5b90936125c2e685cb09ae12c2306c2af055616e4010849b0c1708d42e64609817605b40108449059e173420384950936172c2dc808b0bed181e2dc84970b96126c2e681ff041a15a4303847f0b91181e23b86058392061a301c4950936172c2dc820f0c030aa400b45ff889617f622480208bf70abc20345f987a20e6a2fbc421083e005a2fac2ad06d60cea2f9c22d097917c610384a68bdf093c20045ed84c603c41d745eb878a15b22f4c1d10a91179e1e285b08bcb06fc0e4855e8bc7178c2e883bd0bad178e1df83c50b9d) (ReplayFast.packedGroup 6 0xae413643c3801204aa0b5c16b0041069e1e181a68e07027c00b4603879a180a12dc29f04b51bde16a870282c7127437b40dd82c603723e8c0db0fa11d162da87450bc120a61a3867e904f089c30d466d8cda061a412c001007d208e28584028f5b1254121465989321eb21aac3550cb1208601d881f83ba066240ec0db01ed206e01d830a903304f420148178076066a1cdc2070735205619083069027103437041b7830206da408c003007d203e1ca83b4901b0e541e1860287b7104c25a435186a20f6a405c4df0cd5202617a835b09e10c3e12e830e8f6f06f40c087b6900f03ac0cd407f892a01fa402c49509751ebe24c87ae90070abc19d44fb872a13ea400c44d08051ffe11287fd893a18ca122c22704890ef613883bc88a311441be47fb812607ea281c02f066101fe1a484a480b3024c1a0402380fe01f4011805882030a643c7829a80330064281810084b7106c12d840105a6094a3fcc2030ae91dc62f787708fef000c02047f5827a101a3f7c199032a029c3f747f3832a1fc6104820b002d0ebe0cc8195075a0ebc05382bd0fdf054c00b47ed8f020eb2308c3fb02a2184432d47eb827607d40b684028fd312c4256821108551f9e2fb821509611f9618583a903351f8e174831907111e863d0833c8fc3029c01f47df8a8e157c28385608fbb0af413447db89360d6c25d47d9856a0ac23ebc14b02fd1f5605080948fa7138c25647d1828604fa3e7c1b90cf51f3626d84ac8f97104c23347c9893e1bf61ad86fc8737129c239839a84fb09c413e47c789360d6c25f47c585ea0d3c18947c385e20c523e0c2d508011efe0eb819882b3056c0ac824688a3114412547bd81220cf234dc3490d350bee179834905f51eee0b6823c8c3304ec30c461b830206cc30d47b989b612c23dbc22703491ed609d81fc8f670bd41a786088d8b03fc36247b186da0cea0e6c1cd031110de21b835d098118fe1ae863e8f5f080c25347ad840a129a3d5c13b08051a5624e86948f53125422a47a787ae0e6a229c173086a114a3d2c38f09220e2a3d1c35b07b502d603f807b016a034a3d0c2cd06811c6e1a9871a8f3f107420d80168f3b00ec0cb479b87d20a6a3ccc213042a005a3cbc50f09621e56256820f04220af400b479381160d023c8c2e905311e3e12682788f1b0ba41c9478b83ee05140fe478981660e2a3c3c0f107591e0e18387630dca0d0215dc4ad0962054c3c1801705761e161c48393016e03423c1c0a7060d135e26b849f0b1d1e06078877f883a106c0ca81990efb029c00b477b804600fa259c4e3082612ca289c5130e5f1cbc292465183da194425e41c7838e06223bcc153042d166e138859a885f10b4217477781460e4a396c3190e9d0ece1388311876611e418847258e4a1cb23bac3030ee7093c3b8c2b504d11dbe19e875f8ec60c2a0e2c1c50c4d1c963af872489ef0bcc17c41cb83960622065c4f701951db603d807d0146034a397c22504021cba3b5c34d06791406280833a8ed3098c1ef876788220eaa3b2c14508051d7e3ad871903060d3419e8081093a1d7a280c0bd068113de27b85008ec7027c012803e8ec3106425a475f844a1d7610081ee8eb7127437e4759806602a23abc3210e9d1d5607f81a28ea70acc17546c784060324124439d86961b1a0c5c39507860e7202fc18b0a2d013602683168093012402f475185520baa3a7c26306051d3612e83028e97081425381ed097a102c328c12f0ca11cb639685728e9312743204747886a15b2396c49d0e591d161a9867081bb037409f472b893a1caa36cc2010db11d0e28385868e8310641d6473f825e100a39ec13308051cee20e83b08e7310642ea46b5886a1762359c4b10d6612b2287c4ad083212c425681530d6a143c05380170bfe0d0401286fa8a1f054c183830b063e0af41348017049e143a39bc4190761103e20782ea8e6b05cc123473385e20c42398c41909591cbe0b981c5048d1cb62b4872b844a1902394c2230b0d1c9e2e2834f0b751c96371855c8e470e5423e4721869e159a38fc1d10392151a38ec71d0382072c2af471d8a8e06e42a446e384021b8a2c6c49d0936163238dc49d0df11c6638c835306b616e238cc5cd069e170a0d1c18503451c5e09884048e2b17241a385be8e270b2416882988e23088c10182468e1f04f432d41d5850e0a3423541c3838615240ea85308387070c0e0852c8e1b109c00b870b84ca0ec2384c16702d6037a383c13d0d92100a382c6c908011c0e00f82cd0812143409f47018182015a37fc2d104f11be637c86fd844a12fa37dc0bd01291be608985748def08b425f437385aa113400d837486df0dcc00e836e8deb115c22d84008de7126424a85988de31bc42a481bd0a591bc60e781bb0a611bbe2e283470b750c3e12782590dd9069e1ca80ff08fa0edc18781a68ddb100428684308dd7100c374c3b10a17036c28546e78332065c0a780f68dcb0abc154826906051b8e0c181c5030d1b6e15782528a1b10040a384088a17050c07a4507830a088c0dd861a89fb057436d40198a0e006227bc50b09ed13e628684fc803313e400c44f789ee0062355c3950d550cae0f1832a8dc30f0c312418b8372062a2f9c49d0be51b7e24a85f08dbb125425e40fb828603ea36dc14102fd1b6606481c704911b5e156833a8dab)) (q (ReplayFast.packedGroup 6 0x164a4adc43312b21a1e2ea83950d0d256646884ba92af04c44a98006929f101400f813e8503062c1f8828d05020a2436880b906da20bc12f8307129e25564a8801692a7040c06f4951928200820dcc57f0ad606e40c4494f80662536010844b1263238c003482f84da086c0098015126102e60c580b907e220bc12f828d125d252e2cb85d90b96178432fc49d086a197a4a4c0e101bd251e00d844d126524be19d82ad060e23e44978945803611324a0c44b0262100a49bc08f000d02e619e833b1282062c1f8828d105e097c14883bb060e23e44978703004a02cc05c843307fe001c070848301be03f408e807d126e250e29880489283062c1f9493f81da065248dc4e7071e02cc06848a3832e047c0cd418b8316246c15a850110c9062e1fb828d031619ac25a84571146097c1838799014e085c0a2860c927b089c2ba48e390ee100a41dc0c10051062e41d818b12360fb40098015056a09ac48f8341126a140437d800110d2101409f8307003e05e447288e292670214047892c9147086c200418b90760fdc14683bb1266097c1838935127a062c21983ff08ae24fc1a68365128200d4451800692831c942cb85990de612ea451c03d1146005a49fc25f07760cf44918703004a001c45187250b2e163c2cc86f30cbd228e07380df01fa228c49bc80f0ba1228e07e88a3101e1642451c695114617520c5c92f06ca24dc392818a927b0fdc1468933060e24d4156825f10ce100c43b893b0262008249dc017127300cc0034937807a00d4496c92d002d24d619d8927068124ce136821b0026005419d893186821bec494c00110a1062e2c8818b0a9520ee49483ed05120a3421f840108060aa410d8307125e131c236815d107524be19e8703004a24b639e8006925723640cd4929887e1dcc200483789e2169a350c6a1106d249e05e88d8924b06fc46e855e92470a34144838891cf0cfc1c580b311cd24861128590923f1dcc19d4755844a165a0e0c5970bba156c2c281c104461d5248ec3dd07d209a2343c5d50bb61a1c2f0491b87c20fb413449198ae216140db85428da30dac22486d0922f04d448ac43f0805244e39286c58aea152c2b086c50a650be633f82f892231c942cc490f8b1616dc2898564917b012c29942f98b1622f417c490d81be001a485c1d90331242605f80bb120f00a400347558b2e16143aa855a920b19fc2c8415f82da057a481c5970b0a141c2ad4901859a001a47fc7f1033523be24a88ee91fb200c30f48fb8dae0082478c8eb11e2099a47cc33b067a1dcc46c88f7851a0c1a47ac1890ac123ce2cc869f0ae5235e2e888d70bb923c600a885091df0d3425f42cd80420b3402c48ed85fe1782033c067024923362ca85df119a1562475c2b5049e099a474c4350b251cbe2cb85e10ab61cbc2b845118b2a15bc0c181ee80930124288475d83061d72315c62b0a31239e19f88d9060d193e138864e91cb0dfc1c0846c91c7237c236849109d123860ee819691bf0a2415c82ea91bb07240d9858291b706fc2bc48d9804a231246bc6450bad23560098015043905a60b48137826e037a469c235046e0082465c8cb02ca0084061816510860082468c6f3093a165a467c4bf097a10d445b41cd8b2a073429948cd8e5e15ba465c2ad0802224c19d48c991921c942cb48c98e4a231e2c886450b25231604f80948f830b343e048c381c6037a086c0df09060432460c1950336076442348bf85e216c245ec2f10b1522ae45585ae9177077c43d48b98bc20d4c2e548b78bb60d4c2e348b584e2168a459c10d01bd0bfe2e682ff0b6d22c61a985c8915f13b425648ad86a61712455c34b0b8922a604580a703f5229e00b82a90e09229620184150d9221063f88840914703f4450c3bf101d227e236846702ba05041f0817c8ee31c143648770913b074439a489b89b221e244cc107035d225e1c08302912b0abc200415f82be11b2449c2d5018605b4010489188de119c0a6817c911f0abc428488d825604a40a4817e9117005c132830291130c74183488781d60662442c0f30fde0ec2426c3651099220e221817908d508fe1a98495069612a411f86409103118c22d81548c030cf419d808b0c0121fe0eb87ee8a63074c0df853090fb0ad4203487b81c6065243cc4b1095a10a43cc48778272008243ac10507f121ce30984b48e1710bc38547e989b21fa2438c19503cb07940cd486f84e20d6c2ce486d8bee12d2435c1b103321c72434c44110cf110c01048658802101c0b384410041218e017881490c30efc1e6855490bf0e541df83988fdb03c43f6485d844e176a365c0c30d95216e183830b063209a242cc2270981215e23a83530c11215642a85e1092e170a42ac49509361702429c5d9092a176a428c4070802059c09f44d189a210023f3c7e70959213e07f83cf076d2136154884b802e021419e4849868a13da419c0b91065211e05180d082cb05b40b28402908b030c421c0bb0679210604581fa87870fb41e141238246002a41fc2c70ea5013e0278006907b19142b6483b828205f241cc14f03e9184615782a90116024c00b8611000d0f0613883c10c9d20de2b081850abd20d62c9840d0b2120ce01380948d8f06f411186c6873b0e742d683490b7120c616382b305dd20be10d833a843f029c10f482d85e211f2415c2970532) (ReplayFast.packedGroup 6 0x1ae01383ef12ba086c031806b11910a362e985d90ab61614135c435101901ae035825f051a0c1c01e8017006a086c031895d125e001c1b9873c8437009c035831b060e018c10d83e904d5086e013806b06360c1c031821b04d71dcc49a421b92ba018c01383ef04362344035825f063624bc1a684810df1086e2ea85e10bb6204c2ae406b804e018c13583e90436257433e4063804e018c244873080c725944178265004e0f8c1f283dd074e2574240806306460c6c489406382ea0c1c035833d09020bb40078489091e018c3ef8375016e030403e86c50a261d0a031c175121a0e4c05180d1005e018c0034965804e0f744ae89650cfb059c0ba867c92cb009c4ae83a707ba0f8c417826512c91d0e2cc87430ab9259615682ed091a12242478307018e065401e806b043a1e1419e814506e6100a417c02707c60f74417895d88fe009a4acc40d0f5d255e283857e92a3154c283857c929b153c28385788deb165c2f087ff0bb11a7e24181c08c0712a410184550ac1098610182070ac102e623984990a96180c2ba4067898a100a013c0b900ce009c25a82610dea0f8441782650d3e16542ef894b8ffe175a34fc4b50f3207fc34f8519095a12d4276890d02ea1d6c1a6833d0142008400b81310c1a10cc34a469f8b3215cc47a869e8deb12b425a826107f2138c37a82b50f32251e392851884c3098c1f3826107be1e6417e492d844a1622491c31d018d246e423838c91bf164c289856c8e531ca42cc48b18b2e163c1a5858a90cf22c42ef480185e216da06ec95d0975009e05c880102ea019c01383a701ba246c46f886709d20eca48dc17510ce05d447184030042001c4a5815d02620c1c472870d11d7022419e40dd817220040ba826500ce009c1d388eb11be23ac1ef83bb09d203741d9c89f08050376280843307fe037419e834d07650376047800701be03f406e88f18d2a165c34e858e81bb03742d448eb86ca0cf449980b308ae11641c748018172009c1ef88eb11e2100420384410a0221da3d8c695127a12f2303c039060d0e2e01c888882eb0ab4303406390ee2002013c067090a018c3d8838b00ce02e41d388cb07760fe441788c104ca05d4180802712361f041ba491b803a006c05b80c1017a113401480a91259009e19e833b055a251c19881db0042041c0d78027000e1c24471490f86a6163a0bac307126a0ab4035833d069a05d42d285c904fe175a0bac1750b2e1d6c2f041758de605d447a88cf044a07242b048f5839215ca0bac6f3076605d447a88ce82eb1664313857280d7251c46c406380ce139c3d8838b01720e9c46583f9105e0994476890d05da018c180831d00d60e0c0108167067202a400b813102ea0552035c4e7067a0e3c04e891a80c70c1c1c9884700d600bc03181af10ea001a460c1d703291ec61c5806701720e9c146828904c60f9c3d884e707260e241b288c105fb0bf448743b392b20ecc2d4482f91d6099c4788401080e059c0098001105e0074226438b8716019c242490d91da0d944a3833c91db0ab41b0833a9003100c0b5890c8717086446a806701720e9c1c588ed04ce0fe43df8935014e00d4156821d028a255c40048ed84c61ec647688d1119e08942cb858f047e162a1c5c21911aa019c27380b9074e0e2c13383f90f7e0c0449a80a700760ab41768784871708641d388cb051a0a24491839306ca0d84052821d0f0a051448581d90806018c0b581ae80cf019c25684c700ce12d4256833d0676028415a8017028a1314306411988e619a2033c06706da02e400d83a707761ec419e82b5010a023c4998017000e10cc1ff848301be043407e811d02320f9c0aa82670432066401d8943071524a62ec85cb04fe169a1c5c5a501bb09c41dc406781720e2c132806706c60cf42fa894d00d300840448941002d019e05c838b04c60e9c46589290d020fe42fa84ef129a008422589411296100c26a80dd060e13f419c833100d2019c0144929871617d446f80b9074e10fc2018929067a131c44f4929887e238c4b189510e1923ce278857687170e2c1b188f301710e2e05c85f507160f9c241892891e717d41c58261067a23cc262895591c625544b1c089000d24a649481c092bf16542ac85070b0524a628e852106960be2479c5f5119613543c4c44b00411a06340833a871723ac148c167004107360e685608503088c2bc418b830a160a05cc0b903160a442808773051a0a24256828109da0d943c4833c852302e40c5895f071624a425a84ad11f207fc1c0834d06c20c1c49a80a705521dcc00b87990522052c0a7814507e623cc30648f5844a23a2479c43302d604940d888f3097611dc24e88f4925309b410d8013002a0d04494809488a30324228489983ae22624adc1e90dcd20be04a887705aa0cfa05cc0b9105e0d9448f833d051a0a243c4482f831602e41c583bb105e0d341b083f1051a00840b3821b00420c1c4ad894a92c306bc242494b82ce0aa44718403026224ea0b3c40102ce101a417c33b11f2086a343c5910be615fa1c5c363123e0cec19e828d0512086c1c580b311f102e60c583bb07e20a3405c8281105e257c00e801b089a2584003894b069a0c1c01a868692c3097c1a6873d002e252c183803d0d0f1a1c3ad8561106a1b7a4afc18b01720a041b986d506e9257621a858102c6))) (q (q (ReplayFast.packedGroup 6 0x55401383f7129e005c031843f026a22924d2c06306c6137443f893f09ba10fc1b189a389061354268816508060abc0f9c33d126607cc11c481580722052490c93506151ff62c889210ff9268630a84b0933f0c84181499d8042266e09d81fa8297053c0a581248ca31274112820103061942367c08b0d9e21024ccc3fd01bd265e0768016932b143430049938c8a171a4c8c435117212ea4c7c0a3014a065a3a9c5330cfe150a202c46d0ea610124c6c40b0c49031e19080c6931710544bc49898d9225f24bdc45d12f610aa4c3c0810eb91fee3fd80068f271c3c44a80070d920abc3c949858eb61582472c303061600f43648017118a05ec472487f85ce21fa49fc45d13021b220aac41702a90826104893e93071dcc1854981871e027419e497f800e25f6497897d0041223e002888e92fb110c47144fb8ba613ec2d3497b814a0e3a4bcc2a90fe925de42082a9080d2106420801682ab08240bd813501da05524bac5dd0f5e165244ac70f112a001a4b9c495044212fa4b8c091004125be3d3854a91ef1bac01e88f692db028c183496b8fe223aa4b4c4150552259e172825f057d231619e880302420c2c49988c4805f00bc00349658f3212d2282c8230a450b7628282dc92c300940cd494f85520b9415f494b82ba1012475c1f703ea022c442487f882a009c43f40639046018a442c135002d21fe20a876a90470eec317406380c6148a3c0c4e30cd51dfe21e8229845212f23b5c2a9057d1d2e18c83028d77050c40e452d8166027406842fd86160c843b141cd802a22120adc87f11aa2302085c1d103a614b2031c10b0bbe056c361841900c60ec42cc811f0c5a15ca090c0350615047e3bf87608217042c3a586bb0d86056c20c83b10216253c3a582fd01e203940778121023e21441548761002e07fc05380a5014212143c0876b08ee127400381cd00a201da3c0c7470c5a14623b5c76b09750bf6361815b08320ec4085874b07f2106425a84ad09da1cb417e877f829e10640758799055221423a5c15b0832018a085c15b0d86108c031810b076203cc07588510ec20aa43cc410b82b61b0c21183b1021612b20adc15b0a551aee4a58594839703c43c083b082b71d2c0ad86bb03961dfa3e1c051000d1dfe468877f0bb210d43aa84bc8eff1b0c34a835d0eb610cc1a6894f0762100407980eb05521ad635a80068e971aec28c46b591d6005a334c3a50efd0d7620587ae82b71aec0e5815b07ce1464289851482b71aec0e583f90cd2056c4688225097a1ad40c1874682b7044446883bb0b12164c21a819d097a12ec058827106ba0ee40ad80188cd3072c35d86690d42234411286b5897a1d1c3a586b48cd31aec2ba86bb0396164c21a88d10585072e35d86c307be104433485a903960ec407980eb10a20aa41578017000e1bac04480310f8616da0e5c5e10b320f842b98183040a177c2ae81cb0ae519a6361866908220ec407986bb01d6214415480170dd60abc1ef882301e6104407588510552005c15788d1044a12fc1a6885d92c60cf2411c589000e162c04480310f8709c43e180288dd700f418546698d7610441ef83e10d860eec28c86eb0cd11f0e02387c28cd3089433446eb88661baa361c3a3004d1aee1dd80630816208c20d879f083a022c35d83e712ca07fc29586c30ab6114c2ec46bb92ce102c4b086bb0b4e176421a827110ba0c4235dc08b0816125435d896492cf022c3f889658d9e07ea4b0c5e10b5215cc2f884750c020d34278485d869a1802429c21b10a612541228584843712fc25d84350435208e20880628d7b1af42ef42cd859a1872085c3e108ae208a035c231045e0082031c10b12c21f04031816501860082031c7c100d60abc154806310b92586013810b076218744b080e90c012586013894f000d257620181350c01253e157825308020b4c0354293871e0a4c1c641f98a1607e407a410b929e1eac1f0802712ba0ec4075810b12ca030c06086cb031e25824b2c7ab125e00824aec7ab125e1ba420383390042030c0fe494f8f5624bc4a74669897a1b742398668929f1ef401047ab88861eaa41cc83901e924be1568441080124ae181830b00760cc20fcc14f03f1247601080910685244e103856e921b089439446698cd2169a480c43f0bdd232e0818948907716242a685070aed20be33f858e902715f41a585788fab1f544954027804e093c14847df84461642307c4b504b2183a35ec2270b0517a60df85e8852314040ba829088f311e41db4027804e232c3ef8813004e232c35e87df004e232c417406380c60ce434481fd026a04ec00b80a7000e20ec166482f905e016223cc47909e12176035882f867207da409c063056a0ce43448063067207f440981350182001c00b80a70051204e031833903fa04ec480406380c60d02406c36d0126186416647df804e180409a833d01220cec15688cb03ea18740a780070e1e1c2401046fb841e12d202cc059000d0dce2d485870d22151208bc11702dd086e42e8580826f04dc010413f887e229a035c40102ce1132031c1f1080d009e0138063091212b2031c21b004e018c4ae806b07d224743b98013002a0cec1a085010df60dd4000801f088204fa035c21b00c62574035877304d2004c00a833b068214041b986fb06ea00044a7413f827e1012362c935060d) (ReplayFast.packedGroup 6 0x1344269833d01021d742b584cd0ac9134e2688281044613342bf44d18b22162c266c395105912ae03180b908ba12ac257c33d100617d419d82a912ca17dc1fe80850112001c0108103118512ae49284770c6911762418062888b03b44604233867a0554401833b010a0aa42fb89328173018c119844b0172141436b86c30042111417e83b1028603a42fd845a846702e428282330d86006c182841d05f908ce031850504661b5c241845d074a1e7c19e88d9014221ac0cd84618d4218d222ec40105520abc202c95506790d2e22486d485fb213419d42338172141436183b3100623b419d833d0552213400b80890042001c072887712a502e6282845d07ce018c34f82330a0a11741f3840500c6112c22484330d86120c05c8021088a0ec43e885fb05fa03ac22d42fd8e3a180c4588627069508ce03185050d861014225845d022e11141d887d1080e0aa417e80f304650bf63a782fd06791176282845d0809117e241858488bb1b0c0318449089601441fc82770db6008422283b101ca116e003808f067911163cf83fb010a0cfa202c64d00c6014428286c309de0fde1fb84d4876703bc39d43178c16051410e413f894a12a4101883481b722fc166858080a3018c06d823500a2036c031843f0822257206dc06301b60d8c02883df027e10fc208845d080a0eca09fc06301b601441ef83e10d86116c22b836306da0dac201840111c60abc2228021026204fc18b86e8888b24ac37440db80c6111406d8692888f0cf41c780b30041036e02886c300c6116c1d88457080610040a180db055e217409f444580a21b0c03183b7887e10441db434b8aca0d2c2b443f7867a0c2c05d88d8876f0594182c4030fa20ec2028c05100c60c1411ac617088e08d44068792860b018c02883050c3a1a4c22d845711290c160318051046a08dc2fa802085f30ab44ca405180a2018c175c4130ccd014602885dd0b2a018c21f84830b06088c0c2820309321ebc0f6840b0e7d0b360c2847c834f0edc0d0847c81f3007400f844504721352028c0f90d9201440458063087e105c30085f506820db440682af0042047611a870f000d014607c845b00c601441b1893e80a3069c07c80630826102c0288483023a22c43d781c107da13ea0d3c0f90d92018c209840b00a2069c1a682cd07da0bac3d7869e85d716441ca896e859b14a40f9c7af0b12158425585f0834f0cf4042815591f2045a08ec3bb023a0fb40d3411d85f213ea08bc45f067903e607c866b059a018c028811d01f2045c1b6836306d6117421f802703e625f410c8291000e0554182813e83e70fdc175846d02f2008208bc06303e603e608e802700a2018c21f84d908c20b3410c80f907ee12bc1b5836d099a25f4148876b0042001c08b801700660c2a08bc46309a604c408b44af859a118408e802700c610fc401833d0ed612ba07cc06309b20144166821909ba047401383ed09a20dac1b6897d01f20a440108969000e134c00b8305811200cc18280a906420352269c1311101134608e8969059a009c031843f10060cf4257c93308bf23641854405880a0dac175445d80261172202c43f09aa13444978750823b018c21f845f023a0fb425781f306d60db4010817908da10141758131002604fa0f9c43f09aa13442018165055207ca257c063087e117c1b1887f134507ce15781f288bf018c263845e895711d42784291855e0a4222fc43f125e100415482af067a24cc034897e859b018c21f8917080604ec30b8600823b018c33380510776047416683f7004e018c4a78017034e0d8c26e82e91301069e38f84830d42070422f88b11156204c24c8395105a069c2a7445f8906166a166c051023a018c09f808b125e1eac4d3411d80c60474008843f0c1a0514257411d80c604740aac43f002a1a04497840312820abc0f982cd00410476031811d043210fc39e80f9002a2204098843f098e24bc401833d1266008208ec91700c501460318051023a1b2401e86eb11ee0c1c3b983f706820cec0508363111e0cc208ec051004e047437583ed004e018c0aa845d802a04fa0aac43f002e0554472892a823b01441fb8969023a08ce47b8016823b018c028843f0eca120c201814310e10146031889b134a10fc0288415082e1b2422e845f081608cc1f684d309f612ac0ff88a3000a09d436880e303361fbc49a809f023a0ff448248a3914600c44d48934911f00dc47044d392d6134c30042338776018c44d89a500a2102c119888e895712ac25384991161241619e836d09a605bc010488f890607042cd881d8f5e22c22cdc1c10c5e2412119c415082e1b24105808b108208cc40e87ef033600dc0f442cd86da1352028c063087e0b344b080130022223c02883ed129a0c5e003803112c6001c19e8029069a011c338859b062d0146031843f059a2584008888f002601444a68063000e00c4241895a80a325840088063087e0b34447801300a225364be836d12660cf2028c03712c6001c19e834d0052011c0288671129a162a4b0c063135604fc21f873d01da24bc2018401128205144b049ab80c610fc01383f7129e005c39e892f080610044a0814502862586157800712c2269e010836d067907ce269848303e50b36031843f134e004c008808b12d6210430c8237080204f416689a9855e001a4d3c063027e)) (q (ReplayFast.packedGroup 6 0x9ec23a82d90c0611ac44184a306f205c438f824a84ef0dac1b1816308fe0bac1b6834d1256186413b86db107a07cc205897d000e140c185416388fe0d8c0b185a50b921a5c2eb416386c611fc230892b10a2217428d8483099e0c3c0b1866106621b1418386e5007a1b0c3cf87868cc300ec470881f11aa03c4134416385de19840b1446190ba120c230485d86da0dac30c4851898e1cc425684b10bee028405389830681213e053882288c317942304841878a0f2c2d1483d8ae218b42cb483581d20eb2416c3bf07961682411c42f002e12d40a783ac902705ec096815108d51e9e2e987a70ab520361ec85a087a70f4c2e847fd8bb20f442e947bd834a16121a5c7af0b22152c1a58560836b17742ac85950b0606d42b745038a060c0a363c6c70bb1008e3de8022852f1e3c14b47d986d6112417c47bd92da034a269c39509a51e962cb858504461e5a363c53f0b02171c36385928f2f165c2e585430db215c23c9c77308111e3629e857f034a16423b5c79706051d961138584836f15fc0db853c8ebb04d420b84028ea313941f5826a8cbf197c2a1466f8b0e15cc30d855c85330a642f043c986ca1ef20b7c3c90cdd04be097816e8e9704ec32d473f892a12fa38ec1350f3e101a32fc53f0c8a14f230ec41d0c01151e2a380910c3a1a2400345478036007432f447182f2041c09542ef92a2163a14cc5710ab6209c2c2416188e2119c0b0817c852f0a6414b82b905dd06ce0d981bb0a8d1c6e25a82bf0c251ba6117888c8dc7053c3f546d5827a1b544528441004202440fd898b0fe11a7e25d84950d3d1b56221813b11491a7e34f85848c0b181421846b7884a1ada369c1e10da31fc43f9819701e600dc00b46cf88362102013c3b1004e0eb234fc5e111722162349c9a109591a1e2b5883d0ae11a16010861f846e187a340c8d30c3e1866010811d823a024c30c461f81221a2400d836d0c3e197e157891c823b112c09d811d055e1022327c4bf09760884219870e8c73077c1f287ec8c6f126424e85e08c4f0f9c3f646118d860ec2306c1a50a81155629e86090afd14de4c285728a0f02240544505864a1e32162c4e507d20ba416244fb8822059226fc32705d21b4a034c08f00d10aee27082ba87af0f4c327439b8d9e005a1a5c3d7073501a61a5806885770c6c15d44d187fa1842266c49b0c6d07ae0f5871a823b112c08e44b383d62432255c4b711a1124612787d887eb104449743e3893a243446743cf87c60f3c1e3855687c7168c1e4854c875f03c4460429381d60eba135c32904d50a2619481e109250a063ff852484d7078c24940db82ce036a0d2c2230349073629b82810af206960c281bd034905562e589930b890106012809f0081036e3e88406817302e40aa80db0a1e1244183833d0606027c2fb802681b702e423f80da82c712ac2c940db8172055406d816309c21cc20b1c1550172036c1ee83e507c60eec0b18681122210d439285890b1e09c41a9831082c7122431c40db8172055406d816309c212c4256897b02a61ab410b80a1014a0cfc1c782ad05260bb20b1c55501b602e41dd826b07de0fac3508289039a058c2c842898b26176c2d885cf093a1332135c55504d6036c05c828907d2164c2b686e30aad0a260aa80b907ea137c14484b312f612b2144c0db12221c9426840db82aa02e41dd855505120fbc06d87e709c207342c885d5115a127433b41cd839a16a413f85cc839b10d43ff864f0b11036e0e685930b9e0e540e685db093a036a247c76b12c90a2605c8155039a1f9c2708289090209ae24785990b22152c1358574891f123c2e285cd0aa609ac2be448f8cbe1d0a0b1c5d5115a058c2bf42898b26176c2e7849d072a120406d41cd89be21e20aac0b908fe02e40aa83e5039a13ec39784fb039a02e40aa83e50d020a2428c83e50a2607142ae42898ac21ffc2b94155817213ec0e68507091e0fbc0aa860d119105563a582890f4a0cf40598154891f183427d848f0bb2174c2d383bd0bc1123e2aa84fb118e141c05c86270a0a175424786868a0b191428285da8c4f199c0aa87730a0106d60da86268d03237c2ed46698bb210d42f0448f8b9e10d42ea448d803a25120e6c0b908fe0732182c0f30e7507360e6848f060a02e41f7891f01721234181448f860a13ec1fa80b90cd2009c12f843102a2123c3f7466989f602e41fa831f0605199e18d8302860b0c14306c47f0171166e16382b305d90c1628381cd89f602e424083e507c6003c361848f091a200c0e68669076203ac42882ad05520c1400b801b000e263c01880890046015c0144305889a0c12283c0b90a0e11fc2e984fb0bb202e41dd85e1086a193c2d383ef09f6178405c84810519141e05c850708fe13ec2e787fd0ba9155624080b88a0f02e423f80b909f6231c37983950902191406d4505916e058c2c044fb81720f74411859107ba0fac2aa848112ad13462c5858909a2163a269c271109d13461a98674895f0a8419d445b9006116a05cc0b90a4d12ae2c085070aad08ce07887be823f163c2ba86850a6502e605c805104660fcc20c86c30762047c285840705520ece3b0833d029e028400b4233817208cc361841907660ec40788761042e028419e445d89b61aca119c063046602e426286b28467018c05c84af017212ac119845d0d42) (ReplayFast.packedGroup 6 0x10cc08d861f000e212c241813301ce037c08680fd10421b1c0f985950ba225642ee41f39142148a08dc121007e02540f288fa8173048401f809503ca023c12a825f0dae008430f8007109602e4008813301ce182c0ca819b01be0434180811b052d0796047825504be070c36b826300360474225800711c610c40a887d50679070e047847f12ca1e6406385f7000e00f424181b98336065c07181e8812b00fc047812104be0dac1b68095006a0084225848310c61c0401483390112005c38b81b582a6054433c411f806a023c4b2879910c6035428385f6812b185c047812104aa097c01f809506da0dac131847f0896001c47184830862054c0a887ef04f6079204ac4c70fcd00fe23f8121011e098c08f8095007e235c12f80690816058e42f852280d301a419e411f812a00fc047812104be0cf404485f700d102a60048100812b120c090808f04c60dac1b68021023a025423f80a911ae1b1c0f98187081a1e92054c08f10c600fa04ac36b007e0db4010811d069a0484047847f10c6120c04a86a104c617940f9840b096a07fc0c4856d0ad2114429740958b9215bc2ca85410b06088c36c403f81521b5c23f808f0242098c054825f04aa025408f861f000e120c425801111ae058c01f81b482c7023c090811f0906025430f80a908fe058a0dac25f109602e413185e3037210cc10280fd038606d4147830683871a840e18634836b03840da4205901e148a0dac1e70251058e05c82630bc60c8414b8009036a1a8431781630ad506e639e840b10be15ac2c882390ba5047e0dc847f011e048413182550d02001c010848310ee112c201840b023d06e6047812104be205400b832108fe098c04a80a90d0202e40dc4095811e0484054825f04aa1acc19e82d901520cf4090808f04be098c23f80950116205405084b50816120c08fc11f03e7217c0c3c1a50ad5025600b8277012902a623f8121011e098c12a80a910ba0db41b586170896001c471840b030e047a0dcc2970012008424181b51282102c0c3c85f0ad6164432c85d2823f175c32185d0815311fc047812106da0dac12581b909061e24131811f060e095405485f71261047e3f0878d096a102c08f40a984aa098c18085e30152175c2e8800711c6102c32140a98042179435080d5000e04e4471840908160ce405481ff0742061c2b5411f90be047a0dcc08f04aa0db41b588150bee12b4265893082c716442e98205037104860b1808f08fe17d4401833b067a0aa441881f3018e1bac090801705b625c400380e7026602e413c84830e76043406f829501fa046c3f788c508661e34450811e85b7006c08e809483e7058c0f9808e836f23742f2856e82c72174047805d018e1bac090830b126a0abc1548831036e005c182836d06d6023c23f8163004209ee00381311195094600980110dda10c4157893080bb120c42e808f06060c8423f805d023f1654306858280bb179408f862d0ad214bc02e855e8497131c34941f3933e1dba02ec0c9037a01720dbc2510dfd06962bf87df036d058e1f9800b0529023e0d2808f087e092c0b1833d0d7e13742fa880308920fdc0f9891e834b023c21f8163049602e40d2841107ea103c201815d875a11ac0ae87d0834b058c047843f08920be2047c163049602e40d2808f05b5069613d816304961afc2fa847f034a11742ee833d10061654010844b06ba255216dc47f034a09ec0b1845d0bba175c125859512b21742047c80306760cf41548085011e005c3cf837884f711fc0d285a50bae172416d83c704e211fc0d2827b0b4906960b1833d0bea200c19d82a9034a10fc224827f078207ce2088954834b111c0b181f310060cf423080b9034a0bf4047841d06f320d400341a58bea1e240f981630676118419e88d9060e0c7422e85f50552200c0d2895508160de20d2c5970a86069422f446182c617d419e811d12e1111e0f985f502c60cec15482ed10060cf423f85e305f2006c17e808f088e001c09984c50806102c202c6250a450be60b1824b078107ce0b1847f03e610fc028844905f210441fa87670d9a2404202444990060cec19e82a9010a1b2449942f983e60be40b183c1923e045a17cc163087e09fe3ae8600849704743ec868484731964205840110060cf4154893283e7146c0b1827f047207cc21980b9049614643d7840b10060cec19e82a9010a023c00b8007106a0f04291424b84fe092c29441f383e617f411cc27f049611fc27781f302c6120c26a88430471092e0b180b90d660cf4401833b04960aa416cc0850bee1314499427f84fe1124340427f88fe058c300827709de135417c88d284ef108437d41f388fe112c0b1801b023a02e412584ef0a3613540b2840b04ee1ebc0f942778036058c08e80b904962104494424b822e247c13283b30e8107ce420858f04fe164a0b1c47f0a4e0dac1b6802102c60f2c16c416386da11fc1b1816305d609dc0f98529049621742c487af081625f40038035060e0cc4330848310750b6623f836d02c60bac0f98529049610fc028885d06f2102c4be8007006a0d3413886b104f6011c16c802908d60ce44a543798f5e1462125c47f06c6058c1b5843f00a20abc148861708121aa40ae84c708dd07ce1b5836302c611fc02882eb06da0d3442e85290042146c21f81f30a42102c1e5827109e2)))) (q (q (q (ReplayFast.packedGroup 6 0x21540d686330b0e15742a2804b01fe1bc40d441ad87a2176a0d5c03d06360a3c47f411b8836022436984190fe2079402188550f3e102c11a835c821317642f081010b81022631c84810832010c42a8411036a1d0c1e884350f61010e0148419007e017409c8411008617644c885e0808700a4019803f0832017409c879f0816129c25281ff046a2072019c03f0832104402e86f50272102c12340298c9a1064014879f00ba010c0848007011200cc19e83070706086408d41098f3e107447681ab06c600840e2810883570ff404288768053017432680430002018c01f879f08361bac01e83a90052001c149819b090a02840d58999068100a601e803f01121fbc01481ad09090e2e0df858084c30a4c0188196827318dc3798596821304e4000803f0832104402e840b090a042406f80eb0e5e00fc379824784c2129a0e2c0e512a5010e157825d1241000620e804300020d2c32640438f3e0714021864d007a079a0e2c41d08361c0c0f3864c80871e7c19e834d090219341c581e700ba00fc20c841100860c6c0f9813701bb12ac06e4137838a15ca02ec41d0f3e022c1cd805d0c9a111c1c581e7069600cc3f0834480bb18741cd879f011600fc223836506c200844cd822f03fe01742ef85730f9e161a02ec61d088e0d941b0879f011600841a082af02760fec32d864b133607fc454822f07361064208834d089217642b8858511ba11540148007026e039402e824688ab011c02b8671111216d2228c7a11339112e34488930c4111261fe897303f9111e30e879f01160d043d083fd06d607f21cdc79f0116107422383fd068610743cf808b08361fc44cd86cb07360082223c6cf12ed0e6e3e0841b07350fde1bb834f07ee22da217c38d07260d9c176440f83fe21b21fbc03f0b790fce01d890a87a71dcc18787dd08010f463e385bc878f031c32640e181c204b20f2c1e50b950f0e1138572840b08142be43c1814e053c0c98216858715cc3a382c2848f089c12343a185ea15ea1cfc4f10a990e762aa82f50b750e5e3e3856680ab0154003437986b616ea1bac3df0d6d0dc6390835306db00fc2b9426b89c209aa1b5c0c3025500de01b81d9032d00c6018800686d30d9c1b442d585aa04aa0bbc17703290da61b48020838b16641cb836b075609940e285e1060e213c3b041c586da15740e2859886db0db41d583ad04ca097407780e5002e001c019830686db16641cb836b88161ce432c85e086c72134280407f8ace15cc03f856486bb05cc252422f845e1ed211dc01d003e08ea05dc1fb03ea02ec11e434b8636222c183874d1271011602280d2868b04f40fd43058f3e0eb41d580f304ca005a17ec03d060d0216042834085f316dc1a4845485e31ddc3c242bb89c21a4c15d8307124612c425680390ef10b6e15e830285b30954181429589820a5425f42978f8e14e214ac49b086a16f2147c3a906190a2e1818307057a1c0a143c307007a17da13dc40d0d8109e61ee866284a30c941f48790849700e406780788203126c1ad867681ab0d3440240238646002419581e30046007400d810108ca0f0c06a812c83cb0ddc0f24239863a1d3207dc0fb09fa049211ac03d0fc9087e0808713071108161a9834f0b0e00fc2bd41f38d86199a0f3c31b060d07962a185850bc222e442b811283ab0d6c39941c3900200fc0bc41c18ff216120dec1fb03ea02ec3dd41b9844207d40dac729096624f20d1c1a3117a06a20c3c2270af505e617886b881a71e2c10f81f68167029405980d282ef03cc00b4173873a17042e583450b69058e12f830c825f0304095c371007e0dd2031c03f00c5048607181050251047e18f874e823b107c25a4117840e1cd2087c0a7085d0436180809f0ec617dc2474103837a1502065c0f3075902ae05580ca81b31ef42a140d581b2043a04ac0950bae173c1ea85a2812b02541e985a48173163c111857c812b0f44406408f883218443a0403f807e193202ec1730ab501460b8812e807f023c01f805106c613743f140518bea0174028803f087e1124010405d80a200fc21f8483023a006c047896908fe200c19e88d900ba031c08b8307012a022405081b9000d017602e8051067a020401f8483023a0bac23f85950bba160c24c822302190176047805d007e014419e8803087e120c08e8263003623644b48121060e02540448007030e25f4205885e80bb047400d811700a3185c08e805d08fe023c01f805112d210fc17580c7098e120c0b1803d0dd60c1c131828708ce1a9420581e9032e07040ff84a708e612641cf8590812b1b2400b817703a9017630b803f011e11fc0288969087e131c0b18815007e10fc047896908fe0144263816309060bac08f821900ba0954131836d01aa079c08d800712fa102c3c68395012a1a940bc8103051604aa04ac0950171058e364801702ee11a2090c863102a2624003411f846a00fa08dc0890eb104364898510817317443708558812b0d2c3d3406983b60024238403f807e0d8c047833d063201a4012830680d300fc1b1833b055211fc047872d08ba0cf440185f5063201a430f80b3071a1314499840b02c625d2034c0210036112c12882da807f023c090826304be00fc05c8095021a01a40da8430821b000422d811e817311fc047812104c6025401f825f04aa1b5c0e181e50172) (ReplayFast.packedGroup 6 0x77c249847f0c92025c275852b09020f1c0f2849506060c1c12a803d000e005c36486d50e7a146421983b2812f0a1c4b240238c9a010c18f864908fe14ac2408023101603a2011c0970c9a010c08f865308fe14ac011815509d60cac1a940238ca6120423f864d0086047c04b80e507de008c0f2865308fe14ac07787b70a7503be329847f0f5a14aa072c3ef0a5615a43438023037214ba04bc64d00860c7c324811f0ca611fc2958481012e0394074c0e907c61462074c2ed04ed03960aa87ad0519025e3268043063e0c1c08f847f10161c9428c835d10d2024442280d28087025c3268043004e03a4148817506260aa400b80e5007a03ac1e18963025e0cf2072c64d012e010c074817506260aa4148802701ca005c23f80f5128e1804045836b0d1103a604b8043004e11fc07780f3028603a40a785fb0ff6251a04bc34b02821104189834b028221a4219833908fe14ac24083ff043e02440fe82210dba22e404b421f828210cc329847f0a5617cc28c4141869619341ae814106260cec2008921043e1bda0a0c34b0282229c326865308fe14ac1ae8519045a0ce43b982c50dd600e43b7834d0e7e1e5a0a0c4170a1a100c41f814108da1224235435d8c9a1d74453808b06820b3405382c486970ce41a5815486a706e432f434b88fe14ac1a9848110a50ce6326880b06ba122c1818773006a0d04210828a85db08441a5427784ee005a162c30b060e0c7c3b9421f800a1f72072c21f01de03940978339002e24e448342898a16061c2018869058a20d41b14079890201e443440c38ea201ba03cc329001e1394405847f086603341448079071903062b587a90ba501e62428329001e0334295834d06ca030c06080bd10aa01e406982ec85130334272832903c20a2403e845901820e420c5c18b0b29109e305813d062d048e249812308dd0226326831b09c2022220dc4e50c9a079c18d82e90a0a028c3c243c392c6241a1dac473076902361b88568810704f409a808d01060a9c00b43b38be6081425d43a5881a17121cdc30b04ca1e640cd4383810e005a1bcc1d70c4d0b1649b82c4828f010c0fd81470c090dce32480168697022c16641e3875a0394077834a81c30fbc0f18607001200bc070801686bb1a4c28743578b5e0d242dd424d849a0b5a191c03f0a3d087e10f802686271404095833a86130bd439142f98bda1662042c0a7010a0abc48342c586ca0cf2149c14f0ef9087e07280ef0d6904c622184030262229a0fac37906b619142e0401f8fa2007c24841bd860e0c0c01c85f70c1d061e2018407059e0ac20b4c73d02a31c2422640bb8fb6061c25e40898ed6193200dc40b086200440a8814702a6066c10f81f5037a02ec0fd81690a1a006c01284d10111087e28c87af120501d6289829280df0fa427282e905f201bc00a82bd02c101be17c806f043e0c941f484e509260ba4282838900ea0334067871304a2008412682c5084e09b217cc4e505d20c941f48493043e1e6c03a839285db06d4261406f843e0c941f484e509260ba4176830900de1e6a176c4e507d2087c192849305d20bb4128806f11110bb63c7801f05a6224210fc2e909ca0fa4192800b043d00b6016890685bf011c0408906806300c448342cd88a2024431142c984ba0ec2161c1a90f8d0a6624d8293896e0b0c2af428f8b3a15dc24f82cc848f03fc353423589ca0c6c24941238246087a115c22b06ad08a6004812105d20c9c26f829b049a00b43e1807a843707643ce421986d213520e2c3ad01e603ac1a541b990ae090a0d6c2ed003a0b2448d413785d204361f686a4811f07fc3574029893a164c2c684ab08ee11cc0d6858f005212d4256810d026e023c13283b3078206ce1c08306826f12d40ff84ad052206e449a81b30552072409b41b990b60c1c1c086be836724d40c482a9026f25942b0410d86160c0c44b831d070a043419e4029881600a409b41ad8b1a12ac24e84b706ee164c2398487115e102c02181378bf21642084c4390451026e13d8592812f12dc34f4035807e19f2003c035000d021e0438006811b0234003402b8056001a016c02d000d024e0498006804b009400340038006026a044c003012d01fe42a85e10cd205bc25e404b80861064208840b0112012c23f810910aa17c403f41178b820d3c2e5404b822e0f943cf84190822012c191803903c611fc44484eb0925012e08b83e50112010c20e879f08321044205804b06360d2c183828b090211fc053834510aa04240d681368097120408f80890086106420581b30a3e0bd41a7804a836716e426b85690be2172a0d6c21b06b61b7c2b341ab89761d6c474409d814a02741a2411789021064021847f10aa0224208840b022e0f3c0d581a90be205ba0d5c855053206ac2b685570c3616020d5c66f0356114c2a441ab8dbe0b0a08dc8550979045e208847f08320224021840b023e149408b811b02df1d942f0411b90aa05bc08d41a98786157a0b7c435044e05bc2a4411b8ae60be42e1411788221064044847f023e1494021885508160a64319807f0aba161c0d98116809723cc18984f1009614d2044c47f0902022431c841b0da6002c3f88043083a1e7c20c8411023606ac0bc81a9044206e40fb813b0e06020c01088ff07520e940d68373030e0d6c42a821a835b0c9416f829a8353)) (q (ReplayFast.packedGroup 6 0x176208891480b3100c041840080ab1374070402d805a147c24b8528805b00fc09c802d0122023c049813d00aa102432d881909a20ab4035823c80ab00fc02a802d007e04e404780930122022c02c805d02cd0166016803f027202444348131011e024c045833300b21ff44c6816792f205d400b80210dc61c22098c0010a5612542ee408f807e14ac0008333007e04e4016816700b2022c23984950bba0a4420586c90ffa0e6202cc5d3092a04c2016c187007e04e4166803f005a015624a852a805b00040c8803f0272177402c81d3039206fc2a185710b0a069c02a802c80b300fc0c88139011e1fc410582a9084e016202ac03f027206440d3822f00aa1e8401041a78c421a24156806a811f023c2b84191807e04e40c883ff03fa224c19e4191868600fc09c844b00b1061e157834082cf024404582af00ba1c740b3801704b600820bcc0010bba07242b84177807205b6207818882d717bc181416985ae00820a3c147060d0596185839b04ca0ea44b241618e1e196c208814b0802020c0fb41558822100c32b8401107e227a01bc1d90f3200dc0bb4153807623820a8c435052a1a0c25d8221008e11cc32a81ae829b00042424119883203ac4b282650e6d006621a81190031052e3f882650762064c1854019886a18fc138801907710526009831d00720c340de8268823f0b6408f40bb85b202ea028c22300a103a63dc87cd063203a41834147837a00ba028c18504061a9c38881ed01fa01420a1c885030d04d617483df08cd020e09d81350106008415182ab0705009e00a802710fa0c0a0a0c63b017504c62dd803f0ba9048e2038403091a0b3c0b5411f86060c1c12f893a82370e6c18083b08227081c0c6410f807e0e8447940cd860e0c0c01c8265104501f6132881a80a70334029807c8147028c06b40ff85e20ae40d640f5858213cc16e40f3849e0eaa077c3f70b8d03a60538153004d039e27c84f4816f1c4c097812b016e01f2072c3ed045103863a5821881bb142c41c40d3869a0cfc38c40c38b3a0d3c2cf40c181c61efa05dc007060d025e30385f6811310a44b3408580760774078819880ff0f8403cc1d70fd901d6082814a80df0c84186404b8fe2266a021c09103ee1e2c1548689010a005a00dc5c910ce0d3c01f85be8017069c18a4001801611fc00d800110aa1c6432981130a55006e405800108fe14ac00d849b0b7a002c38c82450ca5006e405847f0002006a01ac193032204b2012c2f50acd002e00580010a3d002e329847f0a56089c23f852b00160004012803502020f4201ac32509ca0fa403781df09250096012847f0016000424080351232030c03f403580160c94000847f0a5600d4219843507a213941f482e90186048a01ac6dd0a550096405852508fe14ac011c49b0c65002e011865308fe14ac1138001052e002c329800102f211fc29587a30d221672011c0230ea2149423f852b086a000400580250fb616aa012c0230ea2149423f852b086a000401287db0b390096011847f0ca6012c13887510a4a11fc2958435000200940ea83d70b7500963a8852508fe14ac21a800107ca09ac08d402386520004329847f0a56008c0f0803509ca124c329847f0a56089c329847f0a56000401283dd0f8e16ec269859c806b14941e78227004a10d407f83b910de2162011c0010ca611fc2958481004600d4021404b844e14aa01ac2270069010e14c8566806b209c012c7c70aa1008e000800b0ca611fc2958481101621540118025044e010c01a839680870d5c0604035830205e4391402582de1f1c2e0402384f2012c1ee84e500160eac011814902c203d4173800504cd008e27283dd00f211a2005c00b101611fc00088550ca614ac089835b0a3d002e000847f0a56120401180250016214a013c2db002d009618d82ba80470c6c011830709c212c408784ac804711fc0008855003714ac2408525086a02ea005c35b03ea16f2000c023011211fc295800b0002006c0138687006a00943288518806b0004011800b11da193418d8667011211fc15e843102a600d422683fb02da23ac36240358046002c04480010c9a199c15e8431029a054c23f801b004e079c18d852b09020f4c18780e10ec60cf4166834d01b9009e326831b0cce0bf40ef8027057a265c3f7402783be193418d82fd001623b40f3808908fe0a4401a80070552038c45d87f302a20c5a00dc0010046002c476864d0636199c0f3808908fe009c17e801b052200d400382a9002e039c0b4401b88fe120415e801a804f0004011800b11da193433381e7011211fc29586870a2614641e48021027622a401282bd002e054c0a388eb09a205b4376402591da19341e480210276002c0f3808908fe0a4401a81650fd6100c15480d30526054401240018046002c476864d0cce079c044847f0a56120400081f304ca078c01381c50a160a4c201844d0fd6146409c80748017193418d8667001600040f9874d04ca09e40f181c50511002e326831b00161d441f582350836077c3c1400b8c9a0c6c333800b0c0e030c03c87708017193433388ed0f1e0c6c00582510f061dcc17e850110d21c12011c64d0ca611fc29584810086047c18f864900460f1c04b80e501d20c0c1838255007a001c00b86c90266039c09888b281d30d4c0aa40e58c9a010c18f83ef0046) (ReplayFast.packedGroup 6 0x19ea0c5c3210c91061e106821a830b0eac1d883e70a15013e027802082f317a409881bb027105d6068815080070ccc0014099866602620b9c33306dd05c61a0851e82a30cec28f4121867a147a049c0930a3d022e045851e8123024428f40fd854a147a073c3650a3d03961b0851e81a30ab428f40cb8542147a05bc2af0a3d0276154851e811f128401684a880f70c641b9406983b20392031c1d70241017e18e824a80a70fb4034404d80be01b2022c38b0219010e20e80ca804b179c068401d83921c7c00081b103a614bc0468043004a158c004817111ea00742b685eb0e8e19dc3418151093a011c03185610dd206ba012c0430ad200040d8808d0d62011c0d784f1044211d4012864106d9010e04680fd0086158c1e5827108f1010e07e81d30a5e023400e856d0bd605c447a8747076a19da01fc3430a3d00ce1e582710622013421d843d01cd0076000871f07da01a400481b10066010c00e805305d2137c271802105a61f2a00ec1b100021c7c0198043090600241f6856906e202dc01f807b082601142b2809d011e0a6c00e844104aa1db440c87c2813b0b94439404585ee2124399851f04de200c41540438002010c241857280870c842b283270ad20234000871f07da01a402288490a3e19c40238413125e0084118809100860d0203dc41306ea21ca022c4b7064e00fe0468536806705e400f88f500660c9c19080450ad100ce00f88f50066158401f82250f8e147a022c23f0ac900ce00f88f502f200b438f800907da06c40198569016e0dc434e8641086609041bd809d04fe147a019c01f11ea000438f83ed00d200240d8805305d2137c0198021102609cc168804504421f1c300851e807f00fc000871f07da01a400481b10a6e0d34046805305d2137c010829b04e60b2c25783f511ce09b2022c00103621c3c3e1807b005e0112019c03302e3120c0004033886600b447a84bd09761a543ed8221069a158428f8547004221a4156868700661fd447e4001800206da00dc0010035018e000806282d700040c54095800202520b3c0010d790586000892a82bf0004466415d800221d20acc00103d1050e00084e6827300042ac41378002172209ac00109d904c60008582821b00042eb4103800213a207cc0010b4903ce000833081b3000419740d1800216ca061c0010add02d60008540815b00041fc408380020fc2035c0010ba1014600085e28057142428e401f80a20bac015801f087e00fc28f8401053a01ac05680830a5102b601680a9007e147c393813081530efc030406b88020a74035409d8ae20d1c2b44083868e1482036c0010a4d0176430806080af0c2c063826880ab1ebc360858e80a30144015840b05d6007c01f8529005a129442f86ee80a3000417585dd081600ac016803f0e2a1292015c43f003e120c26e87810056015410c805d00a2165c2c28223037e015c12382e9021a156a028c05100bb000421f801f090613743c0802b00aa08642c185950446015c09b895e80a310fc3c0802b00aa0144241851680a3137410c802d037e014428c402b80021374241801f007e147c01588d30cd600b4036843f003e120c26e82210056234c335805705d201741dd83bf08de174c2c8857f02e206fc388405d8056234c28c801f09061374110802b11a619ac02b803f0a3e0bd402e8083013a0c640e6834901b1027601f82e909ba0e241a6836902be102c312839c81070ba426e832707260e2406783690d92057a02ec08300b9023e1f680a881070614016863d0e46174a02ec5850cfe15d202bc001007e147c016808300da015c416808f05ea0172047c3950a450176016800b051e1622005c2710015015e000805d00b615fc2c181c1074215d42bb8395049209c402b868f0d5602b41ac815909fd020e28b81bf000200fc28f802d00db062c18485d080bb0174032c0010a62040c2c1405d85ea00b428b80598a460e5423e81a3030a0684347858880af13c4147402b800210fc26e8483003e00741b382e301f20e241c7802b00ae0344197884700260c2c42d87730499015e21f84dd06ce120c07c80cf00ca01b438386c90e0a0164155890680570074193805701a214b4423809d120e0aac13982d6803f00ac26e843f0822100402e803f113e0b8c248801f09f6008411b83b6803f00ac26e843f0822017444f82e3080200fc17382b1026a120c02a84d5069a0dfc00f816b07c212dc0e184f1107500ae079805d027610fc2088401005608dc01082c70992227a015c00101e6023c02e843f08222064200808300561d9c1d883df07c2003c0fc81f7031e082c0c980b502c20cb2015c0f3011e1fa4016805d087e104440c8401010600fc28f8901056a050c0fb802b03fe241c02380c309521f142e540c381e61fa401f851f02e61da417a868b0d1e030a047c08f0906250a08bc83b0d1a0bba00fc411003d03ce21f84110802017401f80f307be007e1d6801f0ecd03ce21f84110802017441f815d07c210fc2088401107e0a7402e889f09b203cc016803f0a3e045c098c2f50669045e01f851f05ea20dc1a384f10b3d03ce01f851f022e03841a3848305dd03861a7882e811f10fc2088401007e023c15982c7107e0ac41ef80f2811f10fc2088401053a01ac02e8411087e136444f406b800200fc28f82f5003600b42ee87150669))) (q (q (ReplayFast.packedGroup 6 0x4c3b040ab86b606aa052c0a701420c2c3b98170812b06440d9815080b31a4c1c383850702008a013c09500c1008e25a82110c261d8c180877b045e1c6c15180210462031200dc023019500063c0801b01d2006c26d87cd0f720c8c0018001004e04c417a85f70832185420f80a50a3210bc24f8223063a0162013c01b0f9a102c26d80030a2a1ee42fb84190c2a107c052842f063a217c0d2401b80360c7401380ab09c60ba41c980cf08561f4a055c0ab0006030c013801b063a025c28c8201031d02ae00d8003000202ac2b98587030202ca055c02700360c7400180010156025c35080b382ee222204bc18b012e21ca055c01b004e016c001800106ee15b40d484371112062c01c886d0bee07fc30981a7049214643508109015607ba013c7810006009c00d81670a56000409880b301861464100867a81670c740378693063a06f40a4886d0bee184c3e380b281731dcc203402780360c740018001004e1d840ff806f0d4202e40c485728173006c18e802700de00a400187610d5a106411c831d111207040178133080610cc3d840278036000c00080270ae6161c0c082f9029205b2013c01b063a009c0da80290df20d343e3877502a1009e0a4886d0c260c740a3813d004d02ce04e81c30fea00ba037c303019a09941d1887280c70c1c008c7630022029c1078825023d004643683450022047a00dc00300020122009c613038a17fc3ca875f02e1000e031848301661e64001806f00c6248c106801301720c8c28c82230d1a15da009c0b303fe006c3cc8013000601bc031889b1246083420f83230a421a6445a889d06460d3c17a803b02c21dcc06d881f073d018e0598799000601bc01d8013041a02f41f9841f00c502f6059879901ee08340da87e7026a02f43e3852a817b107c04e815102e202f443240f79246000a076c5db044a164a065c7c70bb5000e0018048816712d4209840b0ec20144202409f877e175200ac4b1002a12d204cc68d0b5102262e688090b3d00de34685a08037006c01b820d01121e62037c03b00dd022624187e70a56020c3c0810d020202740c881c2810714642958081844a1274320813680c70c2c3b980da806f006c1ed8107096a21b43b08421083e00f40cd819703ae03dc002885a8037006c491801b006e0c6405d80630426085403d406390da00f40cd819701c6056201bc7e70036136c0b3852b006e018c01e886d041a1e643e3809d0321018e26d852b0f8e0c1c18583810ee6054200dc0630fce00dc09a801b007604dc040879900de03e434683228103031c25a886d002200ec0a9881701ee00143ee830a8037018c3f38135064604c405a82f500361822031c7811136104c29581370cba077201bc761002710640b28119041a1e641e0811b0281000e04084830026000a01ac1d30a69004e076809f0026083432e84b1002b10ac09a40038362020401b80990216027c07680b300c6097c181801301ae00540878221010606bc44c8105000e000c0448253026a05fc1418285006a12c2001c01301fa0a7c0018173018a0082041c0131066020c0c880cb025e0482087c1d30a7614cc3a485448107074c29987c90a89018e00680f302c2050416d8265020a038c03181250106118c25640b382f203cc183409981da027c009808103620fcc01d81870436043c071830b056a09643e18907016601dc08a81af0906242411d809902560542087c037013e02040c3810f113604740e885530e56152a08ec1d10ab901be12f806e821f020404f8107890604d43f3409f924600dc04f81d30239027e0768013002a06c40408037021601ec0878781013e10b408d888a813f0034041809f0252041c3eb411d806e1e0429f80ed00260054085807b0a6a0f64078862f0a79043e08e80ed806e02040d887990436065c0ca803d002e03b4085409f801a020c09640378102027c01b80b5039e04e411980f1075e00f43858798813f0204087809f0272073c05a803b04360c840b18798813f043c04081b102d6120c2958179007a01ec00b809f033204d404e8088833312c42ff820d032105e60cb830b04be1e62087c0810906043a0b5c2130889043e29581b1021e027e3e38221044a146410681f7032e027c436410f8362043c01e803b016a073c09c816b02f20644436809d0f3105e601e820d0412197425881bb002e0adc12c889702a105ae01d80f302c21dcc0c8817104120a2c32e410f8362065c183830b0f321dcc15e817102a212b405e838105aa1002040c08103be14aa040c10f0102019449181d50d160c8a087c065124606c40e681d9021d0206032817900760c2c0f0879904b2011c0d8819901c6241c04081ff039a04c40b58519033e077c2958323093e07ba0f0c06503621e72087c0651246075406381bf021e161a0efc065124606c40e681d9036201940e68923026e07760f5851883b306fc2be81eb0ae9075600d81bf04090736106879c838b070c3b1817102420ad444b41c3860e0c2c1c082b502a1070600b8307014e12d2093c125024e0fb400641bb90f6001a0dcc09d080d024e04581b90e0e024a0dcc0b7080106de3468136835b10043ae809d002d039606880e502a1069e43980288347076436841a1832e066c0788158832709741d5407d812605c201bc07d006d06460a8892702e1063e06181310002) (ReplayFast.packedGroup 6 0x2413381ca80130244008802700ca0de4000400781220044013806503620004078823306f20ebc05782c9007a0034003807500c5000600880270012074c00040278c9a02440048085018e009a027c09105720582018c031012100260048011037e145a007c1bf01050026008800f0012042c01ac0a50c9900263268091001e0044491807f0012003c04880110362248c027827d0069013e0488923063202ec17e810501c601ec0bd8126801f0044055800f03a2013a007c0110156047400281d10aa608fc2a740058122004408581b10076086c1f9814f00c6263c0028757110e003c0508076800b0244008810b0436026401d81b10dce001402b40ab8c9a0244008807f00c220b4063800983a60022040c3df04ad019e170844108d5017e3188404808f0d2406240118022193201cc32301620d242c585af12b216c2008c0490122020405580b3002200e40338323010a02b4007883b05ea1a3c023805f060902ce008872d007102964918090802302ac00840818906019a01cc0a50072019c040806f0646120c3d98082814b019c191852100720d1c05980e10ce500e601c802c8147031c048403980ce028c01c83230906045a01cc0390eae193201cc0ab00ce00e419140a3812202ac03383230072021405282fb014500e60588039068e171c4ac85c4803b0e942e3400b803a02f41ca868d001615f205ec5a304f6167a055c01f00cd029605284f70b15028e41485ac81430c2c12e87c280170bd40054067814601ac05080cd00cd028e29580a305021462051c0a301561464101869b0a39028e295864d012200dc066808d017a0d34051872d12460544090859b0a5a0e3a051c0ef086a028a066c0ab0c99032e3328090815702440558923009102ae29580370112032a04dc3cd0aad0246036802d0122072428a409182261452033c09100e100e62c8809b0b1d00ce0558067007200ca005c3cb001503161a385ac818702d43e340979012019a00cc0e50042039c00c4093879a0f2c2a64013889e030c06280ab012e024c33a80128197028c011c43302a9004e01180128193008c19b400b8046002a062c02306a9030e011877e817b008c0d540018002197a05ac00102dd02ce00087528163008c09f40af8002056a055c001117102a60008836814b000445840a3800223c2050c0010ea9026600088d4812f00043a2409580461902049c023048502460118632811b00040a1408b804612fa044c0010205020e0008584810300042a14073800216d2038c0010bb101be00085ca80d700042f040678002169a031c0010439016601184a6809f00042ad4029882a00a2026c0d1007d00e6011835f097e02bc358402b869200aa00dc08b0d92006a01bc0a90a4500be4168060805b00042944023800200b200ec0370b8900660ba81210122008200ac5ad06a215e2009c22b01ea0df406484fe80130efc29e400180021932001c09d057d000600180090026000413184190e6206140334001802a000400980f9036e0c8a009c0090002004c20c87310cae04d2009c0150026000404140158006000400e80090a2a106425a81ff0319004e00980150006002400c834f0132108c24d84bf0fb612d432782210866083c30982110e1a1b341f080dc8033004c0008088802b000400481350e61002600484830006013428a401180a20182004c52b0022002428c8001010100460018001003a002400a862b002100560018001003a002400a862b0a6d0056487849d069a02344878121044a261a004c52b0026000c000800902e600643498135002a018c20984b50c26084412f82e501ae008c18540198006013416140138002004a00ac32103160c1c30980390029004e3498135082612d40148612801314ac017800100120064209804f093600bc0008003003a004c3ed87c7125a12e4336847b09e1013e01780190002000c3358413096a029410b86a3028a053c05c830b060603cc03880730c16115c0968946805f00640008003082612d43098211005205cc01780990b9900be01487c70fb60884219870f00d600bc183830b01e61dcc15c8793027607c413a890705ae013a017c70f005e0162035c2a70801016607980a30ec620443bd8303018a1dcc15c8793027609d40b44029813a05c400dc093012221a200cc019000204d429584b1095a17dc05280a70142126c185877301a606ac2954019800204d4349400981021462000c00109061e0400440138dfa1582008c35b0a6d002600080130632000c39683070606095400880190a32057c06181830402006c01c802f0012076c03d810501f6252200dc0c3038e02d200cc0030026004418c830304aa0c1c2958019007200bc03d886d0bee04cc1e0812301bd006601480ab00520c1c001876302420d340d5401186320c1c04b80108027000c00c852b002614643ff810c80270434295801b00de0404009401b821a14ac07c83bd00d50066013800100320c7411c8889019a0c0c017803907460e9c0ae888b01be051425a401980b2006429580290fb606ac25c801a803314ac000802700b21cc404a80d1000607143b08419033a00a40d5834d024202844118017077602b40a28111080610cc22684bd02ae24b4058801901d90166013805900df0c7403740598002009c00184190ec2083c309821104ca222c02c830a8027)) (q (ReplayFast.packedGroup 5 0x1e0248003805a00d40014005878a026a001c64d001a000c00280070a4200243ab80ad00360d1c360808f081607fc0c9804d0f8a0b7c064400780120144003400586460532001c00d003600240008055000a00ac0518033001e102c014800b009e027400f8002801b0074006403b88160162006c001007e00a400d80a306160994006401d800200fc01481ff0076006c0048011000a014c00e808f068e0c2c04e801f84b201f2004c01f0011016e1d7809080af06840484055810a0242029c0c101210136403809080970de4048404584c20242021c043012100fe10d8090807b0c14048403b87e6024201cc079012100ce4108090806308cc048402f83960242015c8e1012100a63f88090804f1fcc0484023807a024200dc03b012100561058090802703ac048401181e20242007c0e301210016048800502a5002600d801100d6025c00080090022006c035800f0185004629580910022006c0048089002a004c01187da8027011c0094015812200040d18425002a193200dc14d0122000400480290345006604e8170802b052c10d401389ee0052007c09106ea068a006c09100760fcc10d86bb03fe016420580b90615002602e8009001a01ac00780130122248c03982f306b602a2009c091001e0034035800900d2030a007c00d00d6002402d806f001e13341138032801f0034007401192461932006c02f01220024063802b0a3900260008009001a01ac0378011001e01ac02d819d0065004605a8094801f024403780c700e6004c035400980020024006c091003605c400c809d009500260088009001a17542d483d500c10036000800d0122006c01c400d8002006c00681fb133607dc1108647047a1b7401f80bf086600c2004c00100120bfc000801b045e003a004c0910012086a008c52b004e0fb404480910002006c01c8001003600440fd899b03ee191c11e803f017e0ffc018c0b707fa00c40d64039827a0d143f884150371009e1f6805300c2027c0448001003600440fb82210462008406888ef007d004604880010fe20b94000801b082a0274233803f08660352007c00d0002006c0fb82210462022c010834d009900360488001001300a43f8400780be1492000c0110002001c2418064800f00440068091000e00041918085001218a403940098122001c0428009001e000417d8322801f236c008400d801217a2003c0110012003c003800d01220024008800f000e0114291840d12460044007800100aa0c8a006c039000100262418000800f007c000400583fe0162000c64d0022000400285e88003024400881b1004e0194003800104660ebc04c80a70fee) (ReplayFast.packedGroup 3 0x6d000e000c1e2800100e1000e0018323000e000400482fb0049000e0008007000a00dc00383bb00720532000c037000e002c04980070776000c000804308220dd404087ab075a05f401480170026019c0438045004207dc11881588017032c01b4009806e001c1dd8003000200f400a802300ae00e400287690125001e0038003090601940244007805a002400381b100c2000c085806500160034046806100b607fc0188003005e012c06c80ff008e023a006c0610006032c085400b800601940858031000201040d880110032009a004c00703620184001800102160194008805b004e07fc132803b0761)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438097 : (runProg 6 (evenMask 217) (s2438097,get4 s2438097 0) p2438097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h32 h43 h44 h51 h58 h59 h64 h110 h117 h122 h123 h188
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438097 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1482 32),(R (R u117 (R Z2747 u113 113) 117) u125 125),(R u65 Z31 65)⟩,⟨Z580,Z1828,(R u123 (R u121 Z3029 121) 123),Z580⟩,⟨(R (R Z919 u3 3) u17 17),Z2158,Z3472,(R (R Z919 u3 3) u17 17)⟩,⟨(R u57 Z1220 57),Z2467,Z4073,(R u57 Z1220 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1534,(R u117 Z2788 117),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z667 70),Z1880,Z3158,(R u70 Z667 70)⟩,⟨Z993,Z2264,(R u2 Z3923 2),Z993⟩,⟨Z1336,(R (R (R (R Z2567 u18 18) u34 34) u58 58) u178 178),Z4106,Z1336⟩⟩,⟨⟨(R Z469 u66 66),(R u32 Z1593 32),(R u117 Z2835 117),(R Z469 u66 66)⟩,⟨(R u71 Z730 71),(R u7 Z1967 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z730 71)⟩,⟨(R u70 Z1086 70),(R (R (R Z2327 u105 105) u110 110) u125 125),Z4029,(R u70 Z1086 70)⟩,⟨Z1384,(R u51 Z2650 51),Z4138,Z1384⟩⟩,⟨⟨(R (R (R (R Z553 u4 4) u10 10) u44 44) u140 140),Z1731,Z2902,(R (R (R (R Z553 u4 4) u10 10) u44 44) u140 140)⟩,⟨Z872,Z2043,Z3302,Z872⟩,⟨(R u71 Z1146 71),Z2410,Z4049,(R u71 Z1146 71)⟩,⟨Z1417,Z2686,Z4167,Z1417⟩⟩⟩,⟨⟨⟨Z187,Z1512,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z187⟩,⟨Z613,Z1837,(R u123 Z3083 123),Z613⟩,⟨Z935,(R (R Z2167 u105 105) u122 122),Z3817,Z935⟩,⟨(R (R (R Z1292 u10 10) u58 58) u154 154),(R Z2482 u110 110),Z4078,(R (R (R Z1292 u10 10) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u32 Z1543 32),Z2793,(R (R Z417 u89 89) u105 105)⟩,⟨(R Z682 u110 110),(R u117 Z1886 117),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z682 u110 110)⟩,⟨Z1001,Z2268,(R u2 Z3935 2),Z1001⟩,⟨(R (R Z1347 u59 59) u155 155),Z2586,Z4112,(R (R Z1347 u59 59) u155 155)⟩⟩,⟨⟨(R u43 Z481 43),(R (R (R u32 Z1610 32) u64 64) u160 160),(R u117 Z2846 117),(R u43 Z481 43)⟩,⟨(R u32 Z758 32),(R u71 Z1993 71),(R u123 Z3244 123),(R u32 Z758 32)⟩,⟨(R u70 Z1095 70),Z2335,Z4033,(R u70 Z1095 70)⟩,⟨(R u32 Z1388 32),(R u51 Z2654 51),Z4144,(R u32 Z1388 32)⟩⟩,⟨⟨Z563,(R Z1742 u66 66),Z2907,Z563⟩,⟨Z878,Z2054,(R Z3313 u96 96),Z878⟩,⟨(R u71 Z1153 71),Z2418,Z4055,(R u71 Z1153 71)⟩,⟨(R Z1426 u96 96),Z2690,(R Z1426 u96 96),(R Z1426 u96 96)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1517,(R u117 Z2780 117),(R u70 Z277 70)⟩,⟨Z622,Z1841,Z3095,Z622⟩,⟨Z951,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u2 Z3903 2),Z951⟩,⟨Z1307,Z2486,Z4083,Z1307⟩⟩,⟨⟨Z453,Z1572,Z2805,Z453⟩,⟨(R u7 Z706 7),(R Z1900 u69 69),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u7 Z706 7)⟩,⟨(R u117 Z1034 117),(R Z2274 u107 107),Z4017,(R u117 Z1034 117)⟩,⟨Z1375,(R (R Z2592 u113 113) u122 122),Z4119,Z1375⟩⟩,⟨⟨Z503,(R u65 Z1679 65),Z2875,Z503⟩,⟨(R (R Z786 u72 72) u96 96),(R u71 Z2002 71),(R u123 Z3255 123),(R (R Z786 u72 72) u96 96)⟩,⟨(R u70 Z1102 70),Z2385,Z4039,(R u70 Z1102 70)⟩,⟨(R u32 Z1393 32),Z2658,Z4150,(R u32 Z1393 32)⟩⟩,⟨⟨Z568,(R u51 (R u43 Z1754 43) 51),Z2911,Z568⟩,⟨Z886,(R u57 (R u43 Z2067 43) 57),Z3328,Z886⟩,⟨Z1163,(R Z2430 u107 107),Z4061,Z1163⟩,⟨Z1462,(R Z2694 u115 115),Z1462,Z1462⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1529 u96 96),(R u117 Z2784 117),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z630 u69 69),Z1850,(R u57 Z3112 57),(R Z630 u69 69)⟩,⟨Z984,Z2260,(R u2 Z3911 2),Z984⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R (R Z2562 u34 34) u58 58) u178 178),Z4089,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z460,(R Z1581 u96 96),Z2815,Z460⟩,⟨(R u71 Z723 71),(R u70 Z1944 70),Z3231,(R u71 Z723 71)⟩,⟨(R u117 Z1043 117),Z2317,Z4023,(R u117 Z1043 117)⟩,⟨Z1379,(R (R (R u51 Z2619 51) u59 59) u179 179),Z4132,Z1379⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1724,Z2891,(R (R Z526 u67 67) u107 107)⟩,⟨(R u65 Z821 65),Z2011,Z3292,(R u65 Z821 65)⟩,⟨(R u7 Z1116 7),(R u43 Z2393 43),Z4045,(R u7 Z1116 7)⟩,⟨Z1404,Z2664,Z4163,Z1404⟩⟩,⟨⟨Z575,(R (R (R Z1798 u67 67) u107 107) u115 115),(R u57 Z2926 57),Z575⟩,⟨(R Z895 u66 66),(R (R (R (R Z2138 u34 34) u44 44) u58 58) u170 170),Z3388,(R Z895 u66 66)⟩,⟨Z1196,Z2450,Z4066,Z1196⟩,⟨(R Z1478 u125 125),(R Z2698 u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u32 Z1485 32),(R (R u117 (R Z2748 u113 113) 117) u125 125),(R u65 Z32 65)⟩,⟨Z609,Z1833,(R u123 (R u121 Z3038 121) 123),Z609⟩,⟨Z925,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3505,Z925⟩,⟨(R u57 Z1223 57),Z2468,Z4074,(R u57 Z1223 57)⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1535 32),Z2790,(R u65 Z396 65)⟩,⟨(R u70 Z670 70),(R u117 Z1881 117),Z3178,(R u70 Z670 70)⟩,⟨Z994,Z2265,(R u2 Z3925 2),Z994⟩,⟨(R (R Z1344 u59 59) u155 155),Z2579,Z4109,(R (R Z1344 u59 59) u155 155)⟩⟩,⟨⟨(R Z471 u66 66),(R u32 Z1595 32),(R u117 Z2836 117),(R Z471 u66 66)⟩,⟨(R u71 Z732 71),(R u7 Z1968 7),(R (R Z3237 u59 59) u191 191),(R u71 Z732 71)⟩,⟨(R u70 Z1089 70),(R (R Z2328 u105 105) u125 125),Z4030,(R u70 Z1089 70)⟩,⟨Z1385,(R u51 Z2651 51),Z4139,Z1385⟩⟩,⟨⟨Z554,Z1733,Z2903,Z554⟩,⟨Z873,Z2045,Z3304,Z873⟩,⟨(R u71 Z1148 71),Z2411,Z4051,(R u71 Z1148 71)⟩,⟨Z1421,Z2687,Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1513,Z2753,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z616,Z1838,(R u123 Z3084 123),Z616⟩,⟨(R (R Z947 u67 67) u115 115),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3823,(R (R Z947 u67 67) u115 115)⟩,⟨(R (R (R (R Z1293 u10 10) u18 18) u58 58) u154 154),(R Z2483 u110 110),Z4079,(R (R (R (R Z1293 u10 10) u18 18) u58 58) u154 154)⟩⟩,⟨⟨Z448,(R u32 Z1544 32),Z2794,Z448⟩,⟨(R u7 Z688 7),(R u117 Z1890 117),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z688 7)⟩,⟨Z1002,Z2269,(R u2 Z3937 2),Z1002⟩,⟨(R u123 Z1357 123),(R (R Z2588 u113 113) u122 122),Z4114,(R u123 Z1357 123)⟩⟩,⟨⟨(R u43 Z484 43),(R (R (R u32 Z1613 32) u64 64) u160 160),(R u117 Z2847 117),(R u43 Z484 43)⟩,⟨(R (R Z761 u8 8) u14 14),(R u71 Z1997 71),Z3245,(R (R Z761 u8 8) u14 14)⟩,⟨(R u70 Z1097 70),Z2341,Z4034,(R u70 Z1097 70)⟩,⟨Z1390,(R u51 Z2655 51),Z4145,Z1390⟩⟩,⟨⟨Z565,(R Z1743 u66 66),Z2908,Z565⟩,⟨Z880,(R Z2059 u72 72),(R Z3314 u96 96),Z880⟩,⟨(R u71 Z1155 71),Z2422,Z4056,(R u71 Z1155 71)⟩,⟨Z1428,Z2691,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1525,(R u117 Z2781 117),(R u70 Z278 70)⟩,⟨Z625,Z1842,(R Z3104 u122 122),Z625⟩,⟨(R (R (R Z977 u4 4) u18 18) u148 148),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R u2 Z3905 2),(R (R (R Z977 u4 4) u18 18) u148 148)⟩,⟨Z1312,(R Z2487 u110 110),Z4086,Z1312⟩⟩,⟨⟨Z454,Z1573,Z2806,Z454⟩,⟨(R u71 Z714 71),(R u70 Z1935 70),(R (R Z3208 u110 110) u125 125),(R u71 Z714 71)⟩,⟨(R u117 Z1037 117),Z2276,Z4018,(R u117 Z1037 117)⟩,⟨(R u32 Z1376 32),(R (R (R u51 Z2615 51) u59 59) u179 179),Z4120,(R u32 Z1376 32)⟩⟩,⟨⟨Z506,(R (R Z1687 u105 105) u113 113),(R (R Z2881 u64 64) u184 184),Z506⟩,⟨(R (R Z789 u72 72) u96 96),(R u71 Z2003 71),(R u123 Z3256 123),(R (R Z789 u72 72) u96 96)⟩,⟨(R u70 Z1103 70),(R u43 Z2388 43),Z4040,(R u70 Z1103 70)⟩,⟨(R u32 Z1394 32),Z2659,Z4151,(R u32 Z1394 32)⟩⟩,⟨⟨Z569,Z1773,(R u57 Z2923 57),Z569⟩,⟨Z889,(R u57 Z2070 57),Z3382,Z889⟩,⟨(R u32 Z1181 32),(R Z2431 u107 107),Z4062,(R u32 Z1181 32)⟩,⟨Z1468,(R Z2695 u115 115),Z1468,Z1468⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1530 u96 96),(R u117 Z2785 117),(R u71 Z311 71)⟩,⟨(R Z631 u69 69),Z1851,(R u57 Z3117 57),(R Z631 u69 69)⟩,⟨Z985,Z2261,(R u2 Z3915 2),Z985⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R (R Z2563 u18 18) u58 58) u178 178),Z4102,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z463,(R Z1584 u96 96),(R u51 Z2823 51),Z463⟩,⟨(R u71 Z726 71),(R u70 Z1947 70),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z726 71)⟩,⟨(R u117 Z1045 117),(R (R (R Z2323 u105 105) u110 110) u125 125),Z4024,(R u117 Z1045 117)⟩,⟨(R u32 Z1380 32),Z2647,Z4133,(R u32 Z1380 32)⟩⟩,⟨⟨Z527,Z1725,Z2896,Z527⟩,⟨(R u65 Z824 65),Z2028,Z3293,(R u65 Z824 65)⟩,⟨(R u7 Z1127 7),(R u43 Z2394 43),Z4046,(R u7 Z1127 7)⟩,⟨Z1409,Z2665,Z4164,Z1409⟩⟩,⟨⟨Z577,(R (R (R Z1820 u34 34) u44 44) u164 164),(R u57 Z2928 57),Z577⟩,⟨(R Z896 u66 66),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3390,(R Z896 u66 66)⟩,⟨Z1202,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4068,Z1202⟩,⟨(R (R Z1479 u89 89) u125 125),(R u117 Z2729 117),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1488,(R (R u117 Z2750 117) u125 125),(R u65 Z33 65)⟩,⟨Z610,Z1834,(R u123 (R (R Z3050 u107 107) u115 115) 123),Z610⟩,⟨Z926,(R (R Z2165 u105 105) u110 110),Z3689,Z926⟩,⟨(R u57 Z1229 57),Z2478,Z4075,(R u57 Z1229 57)⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1538 32),Z2791,(R u65 Z399 65)⟩,⟨(R u70 Z673 70),Z1883,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u70 Z673 70)⟩,⟨Z998,Z2266,(R u2 Z3931 2),Z998⟩,⟨(R (R Z1345 u59 59) u155 155),Z2580,Z4110,(R (R Z1345 u59 59) u155 155)⟩⟩,⟨⟨(R Z472 u66 66),(R u32 Z1601 32),Z2840,(R Z472 u66 66)⟩,⟨Z735,(R u7 Z1978 7),(R u123 Z3242 123),Z735⟩,⟨(R u70 Z1091 70),Z2330,Z4031,(R u70 Z1091 70)⟩,⟨(R u32 Z1386 32),(R u51 Z2652 51),Z4140,(R u32 Z1386 32)⟩⟩,⟨⟨Z560,Z1736,Z2905,Z560⟩,⟨Z875,Z2049,Z3307,Z875⟩,⟨(R u71 Z1150 71),Z2412,Z4052,(R u71 Z1150 71)⟩,⟨(R Z1423 u96 96),Z2688,(R Z1423 u96 96),(R Z1423 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1514,Z2764,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z618,Z1839,(R u123 Z3086 123),Z618⟩,⟨(R (R Z949 u67 67) u115 115),(R (R Z2169 u110 110) u122 122),Z3854,(R (R Z949 u67 67) u115 115)⟩,⟨(R (R (R (R Z1295 u10 10) u18 18) u58 58) u154 154),(R Z2484 u110 110),Z4081,(R (R (R (R Z1295 u10 10) u18 18) u58 58) u154 154)⟩⟩,⟨⟨Z450,Z1547,Z2796,Z450⟩,⟨(R u7 Z695 7),(R u117 Z1892 117),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u7 Z695 7)⟩,⟨Z1003,(R Z2270 u107 107),Z4015,Z1003⟩,⟨(R u123 Z1358 123),(R (R Z2589 u113 113) u122 122),Z4115,(R u123 Z1358 123)⟩⟩,⟨⟨(R (R Z495 u3 3) u9 9),(R u65 Z1670 65),(R Z2857 u115 115),(R (R Z495 u3 3) u9 9)⟩,⟨Z772,(R u71 Z1999 71),Z3247,Z772⟩,⟨(R u70 Z1099 70),Z2382,Z4036,(R u70 Z1099 70)⟩,⟨Z1391,(R u51 Z2656 51),Z4146,Z1391⟩⟩,⟨⟨Z566,(R Z1744 u66 66),Z2909,Z566⟩,⟨Z882,(R Z2060 u72 72),(R Z3315 u96 96),Z882⟩,⟨(R u71 Z1156 71),Z2424,Z4059,(R u71 Z1156 71)⟩,⟨(R Z1450 u157 157),Z2692,(R Z1450 u157 157),(R Z1450 u157 157)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1526,(R u117 Z2782 117),(R u70 Z279 70)⟩,⟨(R Z627 u69 69),Z1848,(R u57 Z3106 57),(R Z627 u69 69)⟩,⟨Z980,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R u2 Z3907 2),Z980⟩,⟨(R (R Z1317 u89 89) u122 122),(R u57 (R u51 Z2490 51) 57),Z4087,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z457,Z1575,(R u51 Z2811 51),Z457⟩,⟨(R u71 Z717 71),(R u70 Z1938 70),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u71 Z717 71)⟩,⟨(R u117 Z1039 117),(R Z2297 u173 173),Z4020,(R u117 Z1039 117)⟩,⟨Z1377,(R (R (R u51 Z2616 51) u59 59) u179 179),Z4121,Z1377⟩⟩,⟨⟨Z512,Z1721,(R (R Z2884 u64 64) u184 184),Z512⟩,⟨(R (R Z790 u72 72) u96 96),(R u71 Z2004 71),(R Z3261 u125 125),(R (R Z790 u72 72) u96 96)⟩,⟨Z1105,Z2390,Z4041,Z1105⟩,⟨Z1395,Z2661,Z4152,Z1395⟩⟩,⟨⟨Z570,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u57 Z2924 57),Z570⟩,⟨(R Z892 u66 66),(R u57 (R u43 Z2076 43) 57),Z3385,(R Z892 u66 66)⟩,⟨Z1190,(R Z2433 u107 107),Z4063,Z1190⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z2696 u115 115),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z1531 u96 96),(R u117 Z2786 117),(R u71 Z312 71)⟩,⟨(R u70 Z661 70),Z1852,(R u57 Z3118 57),(R u70 Z661 70)⟩,⟨Z986,Z2262,(R u2 Z3917 2),Z986⟩,⟨Z1322,(R (R (R (R Z2565 u18 18) u34 34) u58 58) u178 178),Z4104,Z1322⟩⟩,⟨⟨Z466,(R Z1585 u96 96),(R u51 Z2824 51),Z466⟩,⟨(R u71 Z727 71),(R u70 Z1950 70),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u71 Z727 71)⟩,⟨(R u117 Z1048 117),(R (R (R Z2325 u105 105) u110 110) u125 125),Z4025,(R u117 Z1048 117)⟩,⟨(R u32 Z1381 32),(R u51 Z2648 51),Z4136,(R u32 Z1381 32)⟩⟩,⟨⟨(R (R (R Z550 u10 10) u44 44) u140 140),Z1727,Z2897,(R (R (R Z550 u10 10) u44 44) u140 140)⟩,⟨(R u65 Z830 65),(R (R Z2034 u8 8) u38 38),Z3298,(R u65 Z830 65)⟩,⟨(R u71 Z1139 71),(R u43 Z2399 43),Z4047,(R u71 Z1139 71)⟩,⟨Z1415,Z2684,Z4165,Z1415⟩⟩,⟨⟨Z578,(R (R (R (R Z1823 u4 4) u34 34) u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z578⟩,⟨Z898,(R (R (R (R (R Z2141 u10 10) u34 34) u44 44) u58 58) u170 170),Z3425,Z898⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4069,(R (R Z1210 u72 72) u96 96)⟩,⟨(R (R Z1480 u89 89) u125 125),(R u117 Z2736 117),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u32 Z1494 32),(R (R u117 (R Z2751 u113 113) 117) u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z612,Z1836,Z3052,Z612⟩,⟨Z929,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3756,Z929⟩,⟨(R (R (R Z1291 u18 18) u58 58) u154 154),Z2480,Z4076,(R (R (R Z1291 u18 18) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1541 32),Z2792,(R u65 Z405 65)⟩,⟨(R u70 Z676 70),(R u117 Z1884 117),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u70 Z676 70)⟩,⟨Z999,Z2267,(R u2 Z3933 2),Z999⟩,⟨(R (R Z1346 u59 59) u155 155),Z2583,Z4111,(R (R Z1346 u59 59) u155 155)⟩⟩,⟨⟨Z474,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2841,Z474⟩,⟨Z739,(R u71 Z1988 71),(R u123 Z3243 123),Z739⟩,⟨(R u70 Z1093 70),Z2332,Z4032,(R u70 Z1093 70)⟩,⟨(R u32 Z1387 32),(R u51 Z2653 51),Z4143,(R u32 Z1387 32)⟩⟩,⟨⟨Z562,(R Z1741 u66 66),Z2906,Z562⟩,⟨Z876,Z2051,(R Z3312 u96 96),Z876⟩,⟨(R u71 Z1152 71),Z2416,Z4054,(R u71 Z1152 71)⟩,⟨(R Z1424 u96 96),Z2689,(R Z1424 u96 96),(R Z1424 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1516,(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z619,Z1840,(R u123 Z3087 123),Z619⟩,⟨(R (R Z950 u67 67) u115 115),(R u43 Z2185 43),Z3866,(R (R Z950 u67 67) u115 115)⟩,⟨Z1306,(R Z2485 u110 110),Z4082,Z1306⟩⟩,⟨⟨Z451,Z1571,Z2797,Z451⟩,⟨(R u7 Z703 7),(R u117 Z1895 117),(R (R Z3206 u122 122) u125 125),(R u7 Z703 7)⟩,⟨Z1004,(R Z2273 u107 107),Z4016,Z1004⟩,⟨(R Z1369 u89 89),(R (R Z2591 u113 113) u122 122),Z4116,(R Z1369 u89 89)⟩⟩,⟨⟨Z501,(R u65 Z1673 65),Z2859,Z501⟩,⟨Z778,(R u71 Z2000 71),(R u123 Z3254 123),Z778⟩,⟨(R u70 Z1100 70),(R u43 Z2383 43),Z4037,(R u70 Z1100 70)⟩,⟨(R u32 Z1392 32),(R u51 Z2657 51),Z4149,(R u32 Z1392 32)⟩⟩,⟨⟨Z567,Z1746,Z2910,Z567⟩,⟨Z884,(R Z2061 u72 72),(R Z3316 u96 96),Z884⟩,⟨Z1158,(R Z2429 u107 107),Z4060,Z1158⟩,⟨(R Z1451 u157 157),Z2693,(R Z1451 u157 157),(R Z1451 u157 157)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1528 u96 96),(R u117 Z2783 117),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z628 u69 69),Z1849,(R u57 Z3111 57),(R Z628 u69 69)⟩,⟨Z981,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R u2 Z3909 2),Z981⟩,⟨(R (R Z1318 u89 89) u122 122),Z2541,Z4088,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z459,Z1576,Z2814,Z459⟩,⟨(R u71 Z721 71),(R u70 Z1941 70),Z3211,(R u71 Z721 71)⟩,⟨Z1041,(R Z2299 u173 173),Z4021,Z1041⟩,⟨Z1378,(R (R (R u51 Z2618 51) u59 59) u179 179),Z4122,Z1378⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z1722,Z2890,(R (R Z525 u67 67) u107 107)⟩,⟨(R (R Z791 u72 72) u96 96),Z2005,Z3291,(R (R Z791 u72 72) u96 96)⟩,⟨Z1110,Z2392,Z4044,Z1110⟩,⟨Z1403,Z2662,Z4162,Z1403⟩⟩,⟨⟨Z574,(R (R (R Z1797 u67 67) u107 107) u115 115),(R u57 Z2925 57),Z574⟩,⟨(R Z894 u66 66),Z2117,Z3386,(R Z894 u66 66)⟩,⟨Z1193,Z2435,Z4065,Z1193⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z2697 u115 115),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z1533 u96 96),(R u117 Z2787 117),(R u71 Z313 71)⟩,⟨(R u70 Z664 70),Z1879,(R u57 Z3124 57),(R u70 Z664 70)⟩,⟨Z992,Z2263,(R u2 Z3921 2),Z992⟩,⟨Z1328,(R (R (R (R Z2566 u18 18) u34 34) u58 58) u178 178),Z4105,Z1328⟩⟩,⟨⟨(R Z468 u66 66),(R u32 Z1590 32),(R u117 Z2834 117),(R Z468 u66 66)⟩,⟨(R u71 Z729 71),(R Z1952 u110 110),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z729 71)⟩,⟨(R Z1051 u69 69),(R (R Z2326 u110 110) u125 125),Z4028,(R Z1051 u69 69)⟩,⟨(R u32 Z1382 32),(R u51 Z2649 51),Z4137,(R u32 Z1382 32)⟩⟩,⟨⟨(R (R (R (R Z551 u4 4) u10 10) u44 44) u140 140),Z1730,Z2898,(R (R (R (R Z551 u4 4) u10 10) u44 44) u140 140)⟩,⟨(R (R Z840 u89 89) u113 113),Z2042,Z3301,(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1144 71),(R u43 Z2401 43),Z4048,(R u71 Z1144 71)⟩,⟨Z1416,Z2685,Z4166,Z1416⟩⟩,⟨⟨Z579,(R (R (R (R Z1825 u4 4) u34 34) u44 44) u164 164),(R u123 (R u121 Z3026 121) 123),Z579⟩,⟨(R u51 Z907 51),(R (R (R (R (R Z2143 u10 10) u34 34) u44 44) u58 58) u170 170),Z3427,(R u51 Z907 51)⟩,⟨(R (R Z1213 u72 72) u96 96),Z2466,Z4070,(R (R Z1213 u72 72) u96 96)⟩,⟨Z1481,(R u117 Z2742 117),Z1481,Z1481⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438097 ok2438097)
