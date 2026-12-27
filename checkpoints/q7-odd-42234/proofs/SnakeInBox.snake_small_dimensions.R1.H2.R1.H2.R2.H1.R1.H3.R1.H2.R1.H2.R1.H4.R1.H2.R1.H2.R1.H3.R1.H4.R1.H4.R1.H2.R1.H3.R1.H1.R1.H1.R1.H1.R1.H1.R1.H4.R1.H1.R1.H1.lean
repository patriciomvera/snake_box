import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2466374 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141303419117745) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 3375485) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916399665309) (lf 17047437438) (lf 103916399665309) (lf 103916399665309)) (lf 6510272597)) (node (node (lf 1302673) (lf 141304358772929) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 12080021511) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744801) (lf 141302345490593)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 91882494649641645491191824) (lf 16912449553) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1035937878814244998) (lf 128108474212521)) (node (node (lf 10671579287) (lf 3178833) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 16912924796) (lf 101717107974313) (lf 101717107974313)) (lf 6375989319) (lf 9298240007368016167084))) (node (node (node (lf 873787397950718084) (lf 1892535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 1089543) (lf 127005338427555) (lf 127005338427555)) (node (lf 9298023808193998979228) (lf 136354877866086) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8120967241)) (node (node (lf 1319057) (lf 3162371) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 15033171975) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 7181459491)) (node (node (lf 1269787) (lf 3211569) (lf 1269787) (lf 1269787)) (node (lf 8855301943827363070096) (lf 128653061865496) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1044949476249747652) (lf 13355938164705535475754)) (node (node (lf 123705863954589) (lf 3277151) (lf 123705863954589) (lf 123705863954589)) (node (lf 136902151184537) (lf 116561118134336) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192783) (lf 69826438324303))) (node (node (node (lf 1237127) (lf 17181941996) (lf 1237127) (lf 1237127)) (node (lf 10920724715757726105608) (lf 13422362629) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200686117039) (lf 68725718556749)) (node (node (lf 29138736029715) (lf 3211529) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 10200743953) (lf 1433647) (lf 1433647)) (lf 55531042054213) (lf 129757943210148)) (node (node (lf 981886983818403986) (lf 3391803) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363446580124630417428) (lf 128654135607336) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 62129722712109)) (node (node (lf 6644080675) (lf 3457383) (lf 6644080675) (lf 6644080675)) (node (lf 11584834533905444192282) (lf 126457259802696) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8855378520966094717072) (lf 140203773485263))) (node (node (node (lf 9887797121271134814212) (lf 17249067199) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 16107044869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356228145) (lf 140202699612367)) (node (node (lf 117110136348821) (lf 3195157) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 704529) (lf 12819226795) (lf 12819226795)) (lf 8412634141899923931268) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3424579) (lf 12684861589) (lf 12684861589)) (node (lf 12819292311) (lf 131953475846196) (lf 12819292311) (lf 12819292311)) (lf 7315497029) (lf 139104396091627)) (node (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860061) (lf 1785942) (lf 68723570860061) (lf 68723570860061)) (lf 6241820693) (lf 132507192107217)))) (node (node (node (node (lf 548883) (lf 9445818464107209818288) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 3473789) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557138605) (lf 131956428636256) (lf 106115557138605) (lf 106115557138605)) (lf 6510272585)) (node (node (lf 1433735) (lf 141304224686305) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 12482723847) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 140752589668512)) (node (node (lf 84122774184073) (lf 3227943) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849709) (lf 92369177608216) (lf 132503030849709) (lf 132503030849709)) (lf 4899528773) (lf 136904835670185)) (node (node (lf 14966579351) (lf 3162451) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184567) (lf 116560715481146) (lf 136902151184567) (lf 136902151184567)) (lf 14027448519) (lf 9298240007367613317292))) (node (node (node (lf 303109) (lf 17249018089) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 10200743941) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956079) (lf 136355146301546) (lf 69823350956079) (lf 69823350956079)) (lf 12691900407449651839000)) (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 15435874311) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 55531981545509)) (node (node (lf 87421711769747) (lf 3162419) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840803) (lf 139648178307096) (lf 3959840803) (lf 3959840803)) (lf 1044949476249747592) (lf 131407546245323)) (node (node (lf 106113677893785) (lf 3490145) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150449853405433594008) (lf 125357211287616) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 101553310987325458780586000) (lf 110620845065368920025317422))) (node (node (node (lf 79791760533807327459983364) (lf 16980476092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 704517) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866551) (lf 1826911)) (node (node (lf 46732801155093) (lf 3244301) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 12080021521) (lf 7449485359) (lf 7449485359)) (lf 97926681115943859833552900) (lf 1892455)) (node (node (lf 6241361947) (lf 3309885) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447573) (lf 139649252048936) (lf 103916265447573) (lf 103916265447573)) (lf 981897982156300482) (lf 68726792478797)) (node (node (lf 3422904355) (lf 3441003) (lf 3422904355) (lf 3422904355)) (node (lf 104466222637226) (lf 138551887888456) (lf 104466222637226) (lf 104466222637226)) (lf 5704933395) (lf 8855513644349823500462))) (node (node (node (lf 1417373) (lf 17114718399) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 16912449541) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779502624) (lf 1144036915530023070)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 15033171985) (lf 16040583343) (lf 16040583343)) (lf 1630279) (lf 128108608659625)) (node (node (lf 4228128799) (lf 3227973) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542185) (lf 12483739706) (lf 35737953542185) (lf 35737953542185)) (lf 15906480331) (lf 130307900350669)) (node (node (lf 95119098552483) (lf 3473779) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723839311917) (lf 15704342614) (lf 68723839311917) (lf 68723839311917)) (lf 1745092) (lf 132507192074417)))) (node (node (node (node (lf 1335429) (lf 811059) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 3383707) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139101174472861) (lf 126459138850916) (lf 139101174472861) (lf 139101174472861)) (lf 5839069209)) (node (node (lf 1695919) (lf 141303956250817) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 13422362631) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 6913040483)) (node (node (lf 101715631349909) (lf 3522857) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 105563317338136) (lf 106114751766697) (lf 106114751766697)) (lf 12101424440460528091144) (lf 9150634525732254580904)) (node (node (lf 35736342749209) (lf 3408215) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288703145) (lf 125356808634426) (lf 106115288703145) (lf 106115288703145)) (lf 14966972619) (lf 69826572574823))) (node (node (node (lf 1351813) (lf 140754200363192) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 12080021509) (lf 1384489) (lf 1384489)) (node (lf 11732417495893935505438) (lf 138554572243056) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 122060489179290)) (node (node (lf 3422740499) (lf 3326211) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 16107044871) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 1603336999258325028)) (node (node (lf 120407060603027) (lf 3391797) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286643) (lf 105564391079976) (lf 33538930286643) (lf 33538930286643)) (lf 58829174300739) (lf 130857723322538)) (node (node (lf 7084274890716363292816) (lf 3375461) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638710399027) (lf 136352327729216) (lf 34638710399027) (lf 34638710399027)) (lf 123709085573321) (lf 132507192090799))) (node (node (node (lf 7379454313395251101828) (lf 210015244632158) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 15033171973) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833759) (lf 69825364418639)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 12482723857) (lf 4228243495) (lf 4228243495)) (lf 117111747289283) (lf 1612345298024710182)) (node (node (lf 4093878293) (lf 3309887) (lf 4093878293) (lf 4093878293)) (node (lf 101167217803412) (lf 109963242962996) (lf 101167217803412) (lf 101167217803412)) (lf 5436448843) (lf 62129722662957)) (node (node (lf 11476983971) (lf 3309933) (lf 11476983971) (lf 11476983971)) (node (lf 104466155389082) (lf 123159530176596) (lf 104466155389082) (lf 104466155389082)) (lf 1744981) (lf 62129856946225))) (node (node (node (lf 253969) (lf 141304359002361) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 139271) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 6510338129)) (node (node (lf 87421443301523) (lf 3244315) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695688745) (lf 15435874321) (lf 62125695688745) (lf 62125695688745)) (lf 56630687883331) (lf 136904835915977)) (node (node (lf 6375596059) (lf 3227975) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119913) (lf 1491030) (lf 66524279119913) (lf 66524279119913)) (lf 1062963875027697860) (lf 139104396091621)) (node (node (lf 125905692565667) (lf 3408249) (lf 125905692565667) (lf 125905692565667)) (node (lf 95507501207548606221221916) (lf 17046683734) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 14295793812) (lf 132507057856721)))) (node (node (node (node (lf 1597575) (lf 2040039) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 3506559) (lf 100617059377319) (lf 100617059377319)) (node (lf 9298023808194401697964) (lf 138553766936676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6510256153)) (node (node (lf 270353) (lf 9482770506747171700928) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 704519) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 7181492323)) (node (node (lf 828750302635278484) (lf 3260715) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7084346957107568115856) (lf 14630977560) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035271) (lf 61030211084331)) (node (node (lf 53330676293657) (lf 3277149) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280873) (lf 136351925076026) (lf 136901614280873) (lf 136901614280873)) (lf 16040845519) (lf 69826572574767))) (node (node (node (lf 188423) (lf 208915598770236) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 12482723845) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117051) (lf 139654889193596) (lf 140200686117051) (lf 140200686117051)) (lf 68725987057749)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 16912449543) (lf 12684992677) (lf 12684992677)) (lf 55530236715075) (lf 130307766132901)) (node (node (lf 120409073901723) (lf 3211577) (lf 120409073901723) (lf 120409073901723)) (node (lf 29140480991253) (lf 14631108648) (lf 29140480991253) (lf 29140480991253)) (lf 129206509478091) (lf 1941613)) (node (node (lf 1335331) (lf 3539301) (lf 1335331) (lf 1335331)) (node (lf 11584834534455804051498) (lf 13422477384) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 132505178579145) (lf 140203907735759))) (node (node (node (lf 368645) (lf 1720444884026638398) (lf 368645) (lf 368645)) (node (lf 128105521225897) (lf 15435874309) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751483038) (lf 140202833862875)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 13422362641) (lf 11879702695) (lf 11879702695)) (lf 125907840344261) (lf 131407277777063)) (node (node (lf 10537361557) (lf 3440961) (lf 10537361557) (lf 10537361557)) (node (lf 12416639143) (lf 123157382692916) (lf 12416639143) (lf 12416639143)) (lf 5436448837) (lf 68726792429613)) (node (node (lf 55528088969251) (lf 3375473) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064504365) (lf 131955623329876) (lf 33539064504365) (lf 33539064504365)) (lf 51132995625029) (lf 1657386792661942320))) (node (node (node (lf 385055) (lf 141304358969585) (lf 385055) (lf 385055)) (node (lf 96218878664867) (lf 10200743943) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389089) (lf 53332555735073)) (node (node (lf 711652314142883974) (lf 3211553) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446957) (lf 16107044881) (lf 62126769446957) (lf 62126769446957)) (lf 113812943986883) (lf 132506789388489)) (node (node (lf 10805829787) (lf 3195211) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023577) (lf 15436529766) (lf 66524816023577) (lf 66524816023577)) (lf 6376005711) (lf 139104396091565)) (node (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557187757) (lf 15705260138) (lf 106115557187757) (lf 106115557187757)) (lf 6376054855) (lf 132507057660081))))) (node (node (node (node (node (lf 548869) (lf 9445818464107210014928) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 3391869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021045) (lf 125359358771296) (lf 139100906021045) (lf 139100906021045)) (lf 5839167561)) (node (node (lf 1433745) (lf 141304224751857) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 12080701492) (lf 129205167038635) (lf 129205167038635)) (lf 106115557171361) (lf 141302345375905)) (node (node (lf 18143619751945) (lf 3326245) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494649641645356941328) (lf 16912621692) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1035941177349128326) (lf 136905372803273)) (node (node (lf 12819095707) (lf 3211601) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974297) (lf 17047142526) (lf 101717107974297) (lf 101717107974297)) (lf 7449731143) (lf 8855504637150434525356))) (node (node (node (lf 1089541) (lf 139654621610166) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 1187845) (lf 127005875298467) (lf 127005875298467)) (node (lf 1564735) (lf 138553901154406) (lf 1564735) (lf 1564735)) (lf 6510157849)) (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 15033491552) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 106993846205060452603936802)) (node (node (lf 32437673631771) (lf 3244337) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857203) (lf 131951596797976) (lf 3959857203) (lf 3959857203)) (lf 936859236700815496) (lf 13355938164705535279146)) (node (node (lf 106113677910169) (lf 3318163) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614182553) (lf 12885606464) (lf 136901614182553) (lf 136901614182553)) (lf 62127843418185) (lf 69826438324271))) (node (node (node (lf 1368199) (lf 140754468831420) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145800) (lf 13422862408) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200686117023) (lf 68725718556701)) (node (node (lf 46731190509587) (lf 3227913) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719403) (lf 10201735192) (lf 3288719403) (lf 3288719403)) (lf 55531042086981) (lf 127558718357668)) (node (node (lf 1286173) (lf 3440955) (lf 1286173) (lf 1286173)) (node (lf 11363464594523139899412) (lf 131952670539816) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 68726792478821)) (node (node (lf 2886000675) (lf 3539303) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 128656283091016) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 140203773485231))) (node (node (node (lf 1286289) (lf 141304358887647) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 16107217008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738222010417) (lf 140202699612319)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 1187926) (lf 16040452267) (lf 16040452267)) (lf 8412670170696942895236) (lf 132506789404901)) (node (node (lf 846764701413228692) (lf 3457347) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12282290327) (lf 136351522422836) (lf 12282290327) (lf 12282290327)) (lf 7315628109) (lf 132507057873101)) (node (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221977645) (lf 15033172054) (lf 35738221977645) (lf 35738221977645)) (lf 5704818709) (lf 132507192107185)))) (node (node (node (node (lf 548899) (lf 9445818464106941382832) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 3506557) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557138589) (lf 136354475212896) (lf 106115557138589) (lf 106115557138589)) (lf 8120967255)) (node (node (lf 1695879) (lf 141304224686273) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 12483354682) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728417) (lf 1153045214564843680)) (node (node (lf 101715094462613) (lf 3309863) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783081) (lf 98966247473176) (lf 106114751783081) (lf 106114751783081)) (lf 5436416071) (lf 9150666052579048063176)) (node (node (lf 14966841503) (lf 3227987) (lf 14966841503) (lf 14966841503)) (node (lf 101717107875993) (lf 12482953274) (lf 101717107875993) (lf 101717107875993)) (lf 14966989007) (lf 1957999))) (node (node (node (lf 565253) (lf 17249018041) (lf 565253) (lf 565253)) (node (lf 8486322021408760414342) (lf 10201636888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956063) (lf 138554169589866) (lf 69823350956063) (lf 69823350956063)) (lf 122610245001371)) (node (node (lf 3422724115) (lf 3260675) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 15436144742) (lf 11879686315) (lf 11879686315)) (lf 6644359235) (lf 59930162274341)) (node (node (lf 102815008792731) (lf 3195187) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 98967321215016) (lf 3959840787) (lf 3959840787)) (lf 1044949476249731208) (lf 130307900137643)) (node (node (lf 123705863938201) (lf 3514795) (lf 123705863938201) (lf 123705863938201)) (node (lf 9150418326558640242840) (lf 126456722931776) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 101553901283135817486237712) (lf 132507192090855))) (node (node (node (lf 110512261243017) (lf 140754468831420) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 1089622) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866543) (lf 69825498701911)) (node (node (lf 46732801187861) (lf 3260685) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 12080783412) (lf 3154468903) (lf 3154468903)) (lf 112713432342723) (lf 61029808365607)) (node (node (lf 2214830101) (lf 3162431) (lf 2214830101) (lf 2214830101)) (node (lf 103915996881045) (lf 12215287860) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 68726792478765)) (node (node (lf 6644129827) (lf 3457387) (lf 6644129827) (lf 6644129827)) (node (lf 104466222637210) (lf 139651399532616) (lf 104466222637210) (lf 104466222637210)) (lf 5839151171) (lf 9372026984762097385646))) (node (node (node (lf 1679517) (lf 17114587327) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 16912523388) (lf 1400875) (lf 1400875)) (lf 11806208975238511067168) (lf 1843297)) (node (node (lf 7822230220957885309060) (lf 3490073) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 15033573472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56629748359235) (lf 136905372803303)) (node (node (lf 6375612447) (lf 3342661) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542169) (lf 12886392896) (lf 35737953542169) (lf 35737953542169)) (lf 14027432133) (lf 130307900350637)) (node (node (lf 99517145063587) (lf 3539315) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311901) (lf 16107044950) (lf 68723839311901) (lf 68723839311901)) (lf 14295793812) (lf 141303419363537)))) (node (node (node (node (lf 1597573) (lf 679987) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 3408255) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100905971885) (lf 128658162139236) (lf 139100905971885) (lf 139100905971885)) (lf 8120885273)) (node (node (lf 927837191354318982) (lf 141303956119745) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 13422878792) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545776) (lf 7181475939)) (node (node (lf 101715094446217) (lf 3162411) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833321) (lf 109961363914776) (lf 132503030833321) (lf 132503030833321)) (lf 114912455614661) (lf 9150666052579047833768)) (node (node (lf 53330676293663) (lf 3424599) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703129) (lf 126456320278586) (lf 106115288703129) (lf 106115288703129)) (lf 16040714443) (lf 62129856897103))) (node (node (node (lf 1613957) (lf 2072701) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 12080685108) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405495) (lf 139654083887216) (lf 106115691405495) (lf 106115691405495)) (lf 14698496154)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 16107233392) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 13134568224772871192612)) (node (node (lf 120409073885339) (lf 3424565) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638579237) (lf 109962437656616) (lf 31339638579237) (lf 31339638579237)) (lf 1486230763086635074) (lf 1071986469458493610)) (node (node (lf 8264866511433774596240) (lf 3391845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638710399019) (lf 138551351017536) (lf 34638710399019) (lf 34638710399019)) (lf 132505178595529) (lf 140203907735783))) (node (node (node (lf 237585) (lf 210015244632126) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 15033475168) (lf 128105521160357) (lf 128105521160357)) (lf 7084410014100092207262) (lf 69825364418591)) (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 12483436602) (lf 7449468967) (lf 7449468967)) (lf 125907840311491) (lf 1612349146650951718)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (node (lf 103366241058964) (lf 116560312827956) (lf 103366241058964) (lf 103366241058964)) (lf 5167996997) (lf 68727060930637)) (node (node (lf 93469629776035) (lf 3342701) (lf 93469629776035) (lf 93469629776035)) (node (lf 1548349) (lf 125358553464916) (lf 1548349) (lf 1548349)) (lf 6241820755) (lf 1657386792662171728))) (node (node (node (lf 385041) (lf 141304359002353) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 1187847) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 53332689952801)) (node (node (lf 100615582834835) (lf 3277083) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446959) (lf 15436226662) (lf 62126769446959) (lf 62126769446959)) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 4228112407) (lf 3342663) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119897) (lf 1786038) (lf 66524279119897) (lf 66524279119897)) (lf 1695823) (lf 132507057823949)) (node (node (lf 125906229436579) (lf 3424633) (lf 125906229436579) (lf 125906229436579)) (node (lf 95509714830349899919622172) (lf 15034171488) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 14295793812) (lf 132507057856689)))) (node (node (node (node (lf 1335443) (lf 2039991) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 3539327) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298023808194401697948) (lf 139653278580836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8120868937)) (node (node (lf 401425) (lf 9482770506747171569856) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 1106006) (lf 4094009387) (lf 4094009387)) (lf 9445602263833815416992) (lf 6913024067)) (node (node (lf 828746454143238280) (lf 3309867) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8855234388183685070992) (lf 123155503644696) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035269) (lf 59930565173291)) (node (node (lf 87045020344130017658339344) (lf 3342685) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614280857) (lf 138550948364346) (lf 136901614280857) (lf 136901614280857)) (lf 8781650092566125297862) (lf 69826438324327))) (node (node (node (lf 319495) (lf 208915598639164) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 12483338298) (lf 31339370061861) (lf 31339370061861)) (lf 106115691372719) (lf 53332555767837)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 16912539772) (lf 15906218149) (lf 15906218149)) (lf 55530505150531) (lf 128108474179749)) (node (node (lf 120409073868947) (lf 3227961) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538930286629) (lf 123156577386536) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 62129722712165)) (node (node (lf 2617548835) (lf 3359079) (lf 2617548835) (lf 2617548835)) (node (lf 11584834534455804051482) (lf 14631370824) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 132506252353741) (lf 140203907735727))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 128104984289417) (lf 15436128358) (lf 128104984289417) (lf 128104984289417)) (lf 9371810785588483047582) (lf 123710025195679)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 13422960712) (lf 12819243183) (lf 12819243183)) (lf 125908377215173) (lf 15638257831)) (node (node (lf 12684861595) (lf 3522881) (lf 12684861595) (lf 12684861595)) (node (lf 12416639127) (lf 125356405981236) (lf 12416639127) (lf 12416639127)) (lf 6241787981) (lf 110016382146554406048989228)) (node (node (lf 55528894275619) (lf 3408241) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504349) (lf 136353669906516) (lf 33539064504349) (lf 33539064504349)) (lf 51132995624981) (lf 1657386792527724592))) (node (node (node (lf 647199) (lf 141304358969569) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 10201653272) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 12986944728738600452128)) (node (node (lf 819738705199775878) (lf 3277089) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 62126769446953) (lf 16107315312) (lf 62126769446953) (lf 62126769446953)) (lf 127007083520195) (lf 132506789388457)) (node (node (lf 10805829783) (lf 3244363) (lf 10805829783) (lf 10805829783)) (node (lf 66524279021593) (lf 15704965226) (lf 66524279021593) (lf 66524279021593)) (lf 7449747535) (lf 139104127590605)) (node (node (lf 125906229502117) (lf 3539321) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187741) (lf 16107913328) (lf 106115557187741) (lf 106115557187741)) (lf 5839052823) (lf 141303419314385))))) (node (node (node (node (node (lf 548871) (lf 9445818464107210014896) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 3416479) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100906021037) (lf 126458870415456) (lf 139100906021037) (lf 139100906021037)) (lf 8120885333)) (node (node (lf 1695889) (lf 141304224751841) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 1490951) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728441) (lf 140752589668560)) (node (node (lf 84626873552489231146975240) (lf 3162407) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97318524526761) (lf 17046683665) (lf 97318524526761) (lf 97318524526761)) (lf 1646665) (lf 136905372803241)) (node (node (lf 14966579355) (lf 3244369) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719529) (lf 105565599039546) (lf 106115288719529) (lf 106115288719529)) (lf 7449862223) (lf 9298240007368015970476))) (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 127005875364007) (lf 1089553) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244511) (lf 139653412798566) (lf 35738356244511) (lf 35738356244511)) (lf 8120967193)) (node (node (lf 1712273) (lf 3195139) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 15301640199) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 1876069)) (node (node (lf 32437673615379) (lf 3309873) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557187619) (lf 136349643374616) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 13355929156955920744490)) (node (node (lf 123705863954585) (lf 3342687) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084382990303170461848) (lf 14631305280) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 62128917192781) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 17181941948) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218129416) (lf 14227767301) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 105015911309487) (lf 12839366271999003951132)) (node (node (lf 46732801122323) (lf 3178765) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 11274616849) (lf 3288719399) (lf 3288719399)) (lf 97926090784102505085681668) (lf 129757741613220)) (node (node (lf 2214830107) (lf 3522875) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608667668) (lf 136350717116456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 59930565189709)) (node (node (lf 3422871587) (lf 3359083) (lf 3422871587) (lf 3422871587)) (node (lf 103916399583387) (lf 131954818023496) (lf 103916399583387) (lf 103916399583387)) (lf 5839167571) (lf 9372026984762366017742))) (node (node (node (lf 1417361) (lf 141304358756543) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 16643981317) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568176) (lf 1008928926708908190)) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 1785873) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 136904835916005)) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (node (lf 855785096552431766) (lf 138550545711156) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432139) (lf 132507057873069)) (node (node (lf 88253503491431971867082756) (lf 3391859) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738221977629) (lf 15301640278) (lf 35738221977629) (lf 35738221977629)) (lf 51132995510293) (lf 141303419363561)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818463007429755056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 3539325) (lf 56628003266595) (lf 56628003266595)) (node (lf 139101174472885) (lf 138553498501216) (lf 139101174472885) (lf 139101174472885)) (lf 6510272537)) (node (node (lf 1433759) (lf 141304224555201) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 12885426183) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115288670369) (lf 1153045214564843680)) (node (node (lf 88520954929289) (lf 3424553) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849705) (lf 12215058456) (lf 132503030849705) (lf 132503030849705)) (lf 5436416069) (lf 9150666052579048063144)) (node (node (lf 8191210140627843104918) (lf 3424597) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297257) (lf 14631256122) (lf 136901614297257) (lf 136901614297257)) (lf 16040730831) (lf 62129856929895))) (node (node (node (lf 1122437) (lf 16712016057) (lf 1122437) (lf 1122437)) (node (lf 8486322024707362447494) (lf 11274616837) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216705583) (lf 139653681234026) (lf 69823216705583) (lf 69823216705583)) (lf 14899962058)) (node (node (lf 5570207763) (lf 3285391) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 15704342535) (lf 11611234469) (lf 11611234469)) (lf 97322144410151951708749891) (lf 1603340847750594628)) (node (node (lf 120407194837147) (lf 3309875) (lf 120407194837147) (lf 120407194837147)) (node (lf 11289668610479358230546) (lf 12215189544) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1663051) (lf 131407411765419)) (node (node (lf 123708011454621) (lf 3162467) (lf 123708011454621) (lf 123708011454621)) (node (lf 9150449853405433495704) (lf 128655746220096) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 114912858317001) (lf 140203907735787))) (node (node (node (lf 6198790635083801870468) (lf 2089087) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 1785861) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 69825498701903)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 1490961) (lf 4228243499) (lf 4228243499)) (lf 117111478853827) (lf 1612349146651181126)) (node (node (lf 4093911069) (lf 3211583) (lf 4093911069) (lf 4093911069)) (node (lf 103366442524836) (lf 102266661453876) (lf 103366442524836) (lf 103366442524836)) (lf 1053962173398221003) (lf 68727060930661)) (node (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 14227783764) (lf 855787295844155546) (lf 855787295844155546)) (lf 5839151123) (lf 9372022478413690945710))) (node (node (node (lf 1679533) (lf 140203773386943) (lf 1679533) (lf 1679533)) (node (lf 32438613270563) (lf 17046683653) (lf 32438613270563) (lf 32438613270563)) (lf 11806208974138999439392) (lf 6510338141)) (node (node (lf 1237015) (lf 3162395) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 15301640209) (lf 1450033) (lf 1450033)) (lf 56630151028807) (lf 132506789404873)) (node (node (lf 2080595991) (lf 3162439) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023605) (lf 13423263816) (lf 66524816023605) (lf 66524816023605)) (lf 15906513101) (lf 139104127639757)) (node (node (lf 125905424130211) (lf 3252619) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810925) (lf 16643981398) (lf 68723570810925) (lf 68723570810925)) (lf 1745044) (lf 132507191877809)))) (node (node (node (node (lf 1204359) (lf 203416228479026) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 3441023) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100905971869) (lf 131956697071716) (lf 139100905971869) (lf 139100905971869)) (lf 6510256201)) (node (node (lf 1187857) (lf 141303419248833) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 14227767303) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 6778806339)) (node (node (lf 101715631349897) (lf 3195179) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607917) (lf 116558433779736) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 9150666052578913616040)) (node (node (lf 35736342732825) (lf 3293529) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184565) (lf 128655343566906) (lf 136902151184565) (lf 136902151184565)) (lf 14966972615) (lf 62129856897071))) (node (node (node (lf 1105927) (lf 68726792364093) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 1490949) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691405487) (lf 138555109113976) (lf 106115691405487) (lf 106115691405487)) (lf 122060489179290)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 16643981319) (lf 12685025453) (lf 12685025453)) (lf 111063963566275) (lf 1603340847750348836)) (node (node (lf 102815008776339) (lf 3473717) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834789) (lf 116559507521576) (lf 33538661834789) (lf 33538661834789)) (lf 1486246156383649867) (lf 129758144315562)) (node (node (lf 8265006124671624773776) (lf 3424613) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064487979) (lf 139650862661696) (lf 33539064487979) (lf 33539064487979)) (lf 132506252353743) (lf 132507192058063))) (node (node (node (lf 368657) (lf 210015244501054) (lf 368657) (lf 368657)) (node (lf 128104447385737) (lf 15301640197) (lf 128104447385737) (lf 128104447385737)) (lf 9371810785588751548590) (lf 12913153249393488019486)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 12885426193) (lf 7449600047) (lf 7449600047)) (lf 125908377182403) (lf 13208364209366475784230)) (node (node (lf 6241624093) (lf 3375425) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163456660) (lf 12080300084) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755211) (lf 68727060930605)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 126458065109076) (lf 35738222026805) (lf 35738222026805)) (lf 5704933445) (lf 1657386792662171696))) (node (node (node (lf 647185) (lf 141304359002337) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 1105937) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744829) (lf 6510321745)) (node (node (lf 100615985504407) (lf 3293467) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416605737) (lf 15704342545) (lf 35737416605737) (lf 35737416605737)) (lf 98530627489893313900199942) (lf 128108608430249)) (node (node (lf 6375596055) (lf 3424585) (lf 6375596055) (lf 6375596055)) (node (lf 35737953443865) (lf 15033876576) (lf 35737953443865) (lf 35737953443865)) (lf 5436465227) (lf 132507057823917)) (node (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (node (lf 95509714816837451367415836) (lf 15302606948) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 6376054867) (lf 141303419347153)))) (node (node (node (node (lf 1597587) (lf 2089191) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 57349) (lf 127005875314855) (lf 127005875314855)) (node (lf 9298023808194401632412) (lf 128658296356966) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 5704851481)) (node (node (lf 663569) (lf 9482770504547611443392) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 1785863) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 6913024035)) (node (node (lf 828750302635278472) (lf 3326251) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497320592) (lf 125354526933016) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 114912455598217) (lf 61030076801067)) (node (node (lf 87046200935750735069642768) (lf 3162463) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288604825) (lf 139650460008506) (lf 106115288604825) (lf 106115288604825)) (lf 1712209) (lf 61030076833871))) (node (node (node (lf 581639) (lf 1711436585126035516) (lf 581639) (lf 581639)) (node (lf 10920724719606218145828) (lf 12885426181) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691372703) (lf 68725987057741)) (node (node (lf 84672462880915) (lf 3383707) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906349229) (lf 17046683655) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 130307497435301)) (node (node (lf 837756402579759250) (lf 3277113) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782372) (lf 125355600674856) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 68727060930667)) (node (node (lf 2885984291) (lf 3408231) (lf 2885984291) (lf 2885984291)) (node (lf 11584834534455803985946) (lf 123158724870216) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353737) (lf 131407411994831))) (node (node (node (lf 630813) (lf 17249067247) (lf 630813) (lf 630813)) (node (lf 128105521160329) (lf 15704342533) (lf 128105521160329) (lf 128105521160329)) (lf 9371806279240076607646) (lf 140202833862863)) (node (node (lf 117108525703317) (lf 3490067) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 14227767313) (lf 16040468655) (lf 16040468655)) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 126455917625396) (lf 105015642742935) (lf 105015642742935)) (lf 7315529805) (lf 110016824881924623630434348)) (node (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860085) (lf 138552693194836) (lf 68723570860085) (lf 68723570860085)) (lf 46734814781461) (lf 132507192107241))) (node (node (node (lf 647215) (lf 141304358904033) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 11274616839) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 141302345490641)) (node (node (lf 819742003801809030) (lf 3178789) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 91880723694654925561987088) (lf 16643981329) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007486189767) (lf 136904835899593)) (node (node (lf 12819112095) (lf 3293515) (lf 12819112095) (lf 12819112095)) (node (lf 11511308769138242289688) (lf 16107618416) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 5302214727) (lf 139104127590573)) (node (node (lf 6641602578041397330052) (lf 3187075) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472891) (lf 16644784248) (lf 139101174472891) (lf 139101174472891)) (lf 52232641470535) (lf 141303419314353))))) (node (node (node (node (node (lf 286739) (lf 8892402629997261095088) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (node (lf 139100906021021) (lf 128657893703776) (lf 139100906021021) (lf 139100906021021)) (lf 5839167513)) (node (node (lf 1302663) (lf 141304224751809) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 1491079) (lf 129204361715875) (lf 129204361715875)) (lf 106115557105825) (lf 123709957996704)) (node (node (lf 88520954929301) (lf 3211559) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 17046839422) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453701) (lf 132506789159081)) (node (node (lf 12819095703) (lf 3342673) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 109963645616186) (lf 106115288719513) (lf 106115288719513)) (lf 14027448523) (lf 9298226494919463764140))) (node (node (node (lf 172037) (lf 25233924152) (lf 172037) (lf 172037)) (node (lf 6715398561535624495238) (lf 1187973) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956091) (lf 131957099724906) (lf 69823350956091) (lf 69823350956091)) (lf 8120770585)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 15301927012) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 59930162520101)) (node (node (lf 1270031589472165906) (lf 3326257) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3557187603) (lf 138548666662936) (lf 3557187603) (lf 3557187603)) (lf 1044945627757707400) (lf 13355938164155175485482)) (node (node (lf 123708011454623) (lf 3408225) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405433594024) (lf 123158187999296) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62128917192777) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 140754468831420) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 14228168788) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 12839492374438441746460)) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 11275477032) (lf 4228259887) (lf 4228259887)) (lf 97926681079912863791333380) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 3277117) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447589) (lf 138549740404776) (lf 103916265447589) (lf 103916265447589)) (lf 129207314768067) (lf 59930565189677)) (node (node (lf 6644097059) (lf 3391851) (lf 6644097059) (lf 6644097059)) (node (lf 105015911211163) (lf 136352864600136) (lf 105015911211163) (lf 105015911211163)) (lf 5704933443) (lf 9372026984762366017710))) (node (node (node (lf 1679505) (lf 17114718431) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 16644087928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568160) (lf 1144037465621381278)) (node (node (lf 7822230218758660702340) (lf 3162391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452263) (lf 1786001) (lf 16040452263) (lf 16040452263)) (lf 8412670172896167501956) (lf 128108608659657)) (node (node (lf 2214846491) (lf 3195205) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (lf 13758980293) (lf 139104127639781)) (node (node (lf 88255274378863047984037892) (lf 3424627) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723839311925) (lf 15435874390) (lf 68723839311925) (lf 68723839311925)) (lf 12544200348022960848916) (lf 132507192074449)))) (node (node (node (node (lf 1204357) (lf 811091) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 3359103) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 139101174472877) (lf 139653010145376) (lf 139101174472877) (lf 139101174472877)) (lf 8120885321)) (node (node (lf 1695903) (lf 141303956250849) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 12886007872) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197630113) (lf 140752589553824)) (node (node (lf 88520954912905) (lf 3457321) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 102264782405656) (lf 132504104607919) (lf 132504104607919)) (lf 44535120437257) (lf 8855486620552901755048)) (node (node (lf 1318945) (lf 3359063) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 123157785346106) (lf 136901614297241) (lf 136901614297241)) (lf 13893198023) (lf 69826572574827))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 11275378728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 136355548954736) (lf 69823216705567) (lf 69823216705567)) (lf 14899962010)) (node (node (lf 1812127763) (lf 3293443) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 15704580202) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 1603340847750594596)) (node (node (lf 102814874558611) (lf 3375413) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 102265856147496) (lf 1482805) (lf 1482805)) (lf 58829040083011) (lf 130857723322570)) (node (node (lf 123708011454617) (lf 3195235) (lf 123708011454617) (lf 123708011454617)) (node (lf 1531963) (lf 131954281152576) (lf 1531963) (lf 1531963)) (lf 123709085573325) (lf 132507192090831))) (node (node (node (lf 7379382255801213173892) (lf 69826438225983) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 1785989) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 69825498701855)) (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 1491089) (lf 7449468971) (lf 7449468971)) (lf 125907571876035) (lf 1612349146651181094)) (node (node (lf 6241394717) (lf 3277119) (lf 6241394717) (lf 6241394717)) (node (lf 103366442524820) (lf 105565196386356) (lf 103366442524820) (lf 103366442524820)) (lf 1679437) (lf 62129722662989)) (node (node (lf 11476967587) (lf 3195245) (lf 11476967587) (lf 11476967587)) (node (lf 103366643761306) (lf 14631469140) (lf 103366643761306) (lf 103366643761306)) (lf 12470386349580669698066) (lf 1974385))) (node (node (node (lf 918828892453732484) (lf 1153061708313116862) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 17046741118) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 53332690051153)) (node (node (lf 10256524826167014998022) (lf 3195163) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35737416622121) (lf 15302008932) (lf 35737416622121) (lf 35737416622121)) (lf 56630687899719) (lf 132506789404841)) (node (node (lf 4228112411) (lf 3211591) (lf 4228112411) (lf 4228112411)) (node (lf 31339638497305) (lf 14228570196) (lf 31339638497305) (lf 31339638497305)) (lf 15906480325) (lf 139104127639725)) (node (node (lf 99517413499043) (lf 3375481) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570810909) (lf 16912449622) (lf 68723570810909) (lf 68723570810909)) (lf 14295793812) (lf 141303419347177)))) (node (node (node (node (lf 1335431) (lf 2089209) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 3473791) (lf 127004935774371) (lf 127004935774371)) (node (lf 7084401006900703232156) (lf 136354743648356) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8120967253)) (node (node (lf 139273) (lf 9482770506747171700960) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 14228185172) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595480224) (lf 6778806307)) (node (node (lf 720660063086346376) (lf 3244331) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132504104607913) (lf 10201251864) (lf 132504104607913) (lf 132504104607913)) (lf 110514274869385) (lf 1925227)) (node (node (lf 53330676293661) (lf 3195229) (lf 53330676293661) (lf 53330676293661)) (node (lf 101716973658265) (lf 131953878499386) (lf 101716973658265) (lf 101716973658265)) (lf 16040714439) (lf 69826572574799))) (node (node (node (lf 73735) (lf 208915598770268) (lf 73735) (lf 73735)) (node (lf 31339370061863) (lf 1491077) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405471) (lf 139654620758136) (lf 106115691405471) (lf 106115691405471)) (lf 53332555767885)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 16644104312) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 130307766132933)) (node (node (lf 120407194820755) (lf 3522869) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661834773) (lf 11274993704) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 130857655943338)) (node (node (lf 8265006124671624741008) (lf 3457381) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 34638576115755) (lf 116561655005256) (lf 34638576115755) (lf 34638576115755)) (lf 123709085556937) (lf 132507192058031))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 15301910628) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588751548574) (lf 123710025195727)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 12886089792) (lf 11879702699) (lf 11879702699)) (lf 117111747322053) (lf 16040927463)) (node (node (lf 10805813403) (lf 3408193) (lf 10805813403) (lf 10805813403)) (node (lf 12819308727) (lf 14631206964) (lf 12819308727) (lf 12819308727)) (lf 7315497035) (lf 68726792429645)) (node (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311931) (lf 128657088397396) (lf 68723839311931) (lf 68723839311931)) (lf 5704933397) (lf 13577312605488510795824))) (node (node (node (lf 253959) (lf 141304359002305) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 1187975) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389105) (lf 6510321697)) (node (node (lf 100615985488019) (lf 3178785) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695672361) (lf 15704662122) (lf 62125695672361) (lf 62125695672361)) (lf 98531217785703672605851654) (lf 136905372803301)) (node (node (lf 6375858207) (lf 3162443) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023593) (lf 15302312036) (lf 66524816023593) (lf 66524816023593)) (lf 5436465223) (lf 139104396091597)) (node (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187765) (lf 15436824678) (lf 106115557187765) (lf 106115557187765)) (lf 5839151175) (lf 141303419347121)))) (node (node (node (node (lf 1597603) (lf 2089143) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 1105925) (lf 100617059360931) (lf 100617059360931)) (node (lf 9298010295745849426076) (lf 131956831289446) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120868889)) (node (node (lf 1187977) (lf 9482761497348356702400) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 1785991) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 7181459523)) (node (node (lf 828750302635262088) (lf 3178801) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8855301943827497287824) (lf 126454038577176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595131529) (lf 13355938164705535475786)) (node (node (lf 106113677910173) (lf 3211615) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184553) (lf 109964048269376) (lf 136902151184553) (lf 136902151184553)) (lf 62127843434569) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 141304224653501) (lf 1122439) (lf 1122439)) (node (lf 10920688686960707141640) (lf 12885991488) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 140200686117047) (lf 68725987057693)) (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 17046757502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505183301) (lf 129757943210180)) (node (node (lf 981871590655615122) (lf 3359035) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782356) (lf 126455112319016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 62129722712141)) (node (node (lf 3422855203) (lf 3424615) (lf 3422855203) (lf 3422855203)) (node (lf 11584825526706189451290) (lf 125357748158536) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 8265082710607389065360) (lf 131407411994799))) (node (node (node (lf 630829) (lf 17249067231) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 15704563818) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 140202833862815)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 14228267092) (lf 11745452199) (lf 11745452199)) (lf 7822338331541218279556) (lf 15503777959)) (node (node (lf 12684894365) (lf 3391811) (lf 12684894365) (lf 12684894365)) (node (lf 12819292327) (lf 128654940913716) (lf 12819292327) (lf 12819292327)) (lf 6241755205) (lf 132507057873125)) (node (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860077) (lf 139652204838996) (lf 68723570860077) (lf 68723570860077)) (lf 6241820741) (lf 141303419363565))) (node (node (node (lf 9961593105864873607174) (lf 141304358904001) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 11275395112) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744817) (lf 123710025113761)) (node (node (lf 819742003734659206) (lf 3227941) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 91882494582086001678942224) (lf 16644186232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 927851487757353094) (lf 136904835899561)) (node (node (lf 14966595743) (lf 3342667) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719541) (lf 16644489336) (lf 106115288719541) (lf 106115288719541)) (lf 6375989323) (lf 9298240007368016167116)) (node (node (lf 8412490009117514285188) (lf 3219847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665325) (lf 16913219708) (lf 103916399665325) (lf 103916399665325)) (lf 12617996332616565440534) (lf 132506789224625))))))
set_option maxRecDepth 524288 in
private def p2466374 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2142711c9f3104d388641d8e1f9a46281a488c9110489269e67e89a69c3b1e3434c86cc9bf313a46fc4e1b817e373a70cc0d906a5385e1d380df075938560f08cbe95a70f2c5694e138dca1f2a708c7390d593326664807e99f333e44f24e0f942a38364fa89be9983078419e8cef1981382e050809f06ce0de408e8ac29c130f4c41d4e0783c20d12702c1e119bd380e25b84e90a4538063038ac29bff20645794dfd8142027c0408a7701f203fc1c1811e9bf70bec3ea4df98f161b326fbc78f10a137d61c48ace9be70f4c4244df199461aba6f7c6930d5d37b643988429bd721cc420495b9436119c45dc8bb12b522f650788bd13621aba6f4c4ef1bcf1e6c3664de58c9621426f1c2330fa9316e62d89b49bc3169c3e94ddf8f361b3a6eec37f0935376e25f86ac9bb3172c4514dd78c9218b26eac7391ba722244204dd19112212a6e7c4b70be1373639c88489b971a4c3a284c30d5937263a188389b8f220c4204dc5942a214a649c69319131cec35648a593fe2292453c8a7097a324a48ecc8900fd22ce48e8533116625fa6e1c7270e42155c2994dc18e8631926dfc0c7067d36f61b6832307aa0cf262ec6490c5d2316462806093e731744f94dbb89821ab26dcc327114536de21183c898ff196457348a3914631fa6dac42307a6125a6d9c43f093136c61f3883a9b5f032419f4dad98ba26d242bc42710ad25de4fe8976883712c42b384e48833106c03484188ef3222c3bc4dab86820d0c1b383d3093535362dd8d4c9b530e1410e826699e710446794da59b4a369e3bd88409b4b340c4204da3835a1a226d0c8410ef61df46d0477990821de43bb8da180de10444224d9f8f7216cc4054d9d873a366e0d7811c921f10341a748b9921e22e46ccc9f7104d365e40682dd100524c63028a44916b24c445a8d9593e2209a6c9c78b1a6d364626d85f29b1f29743a18a549b1b0ff44224d8b98de21226c4c4031089361e45e8a0f10b5361641b8d8399ce28026c0cd7d14c935fe6778344932727d44c9498f9422263a6bec81b146935ee06f85ec9af30bec1224d77998626c26bac07f0862235c4ea894e9ae716743454d7183f21bec3604d6f8d3235b627786cc8af715e42bd4d6b8722343a67ac39119e926764fe899c9ad30fdc1a64d6787220c5c24848db80fe22cc46d48ad91ae22b44d086549acb0f741dd4d639aaa21426b0ca591aa229526afc4031091357609d83d09ab71dcc0374d59881a2112488c8bb1221355e3d28850921b27d44864d5599ce26c26a9cd4b10753546015802919bd353e26d86be9a9b1dcc4064d338eee34ca6a5cc5b126535263c88d478d221b326a2c6910da1350e34887910d9d350632588549a7f0b940494d3d89d21b322bdc57b10a133c667888269a7728144984d398c9234de69388509a6b28144d94d338ef201ba475c9ab11d534c6413879119d5332e66588529a5f1e6c36a4d2d89ae17a245bc8b713e534ae693885491db27f44764d2990a6349e50788bd13de209a692c9f313ea2562691c8b713e6209a690c18b08b5347e42a858510a534761e9884491df27fc4774d1b8e9a32fa68ccd11125d345e1fe83ca9a2b33a442a4d138f2e2142688c8bd141e2152687c3170931343620183ca9a170d2c3624d0987ae20ea683c8b9121d341640a892f1422278a681c77d00dd3406324885099ff27c467eca05140533ee324885499f322d44de4cdd99ba243a67bc1f9069933d618b849a926f22ec49b4cf3881e01ba678c9f1140a24c41a04cef936e24d2676c8890ee2210a675c85319d327bc673ca11141d33963a68a5499c7330c4f74ce193e627d44ee4cdf8d221ac266ec9e113ed24264f6890899b70ee449fc8bd127d33661918cd78052009c1a04cd58df2334e26d852a99a301fc66688d2999f1d9c4214ccd914e23bc0934ccb93ea2852664c8d512e327b44b84ca1994224c23cec4f30d321e743664cc791e624664ea8918998b0c8c1ee833c998728444dd4cc189821ac265fc6910d5d32f61618274997725dc4fe896499731b0c360856f0eea01ba65bc6930e761c8265ac6930e861c7a659c6930e86319438f8cb19402271650889c4995f1a4c3934cad8ad20ac40374cab8f1a3012654c5690c65329e3168ca58ad22102651c9b3194328144f84c9f904e302a4e0c9e113813186630800c993b0f1c31a4c9b83aa1b1264cc3cb031618ba64bc13b0c5d26de45c89b6992b1cbc2cc862c992722940064c77801a078c63b4c9188960f42647c40718dd32363988737057a15a40374c8b83aa074a644c8d3190f0184642c8a7118d320e3c686ce9903228c0628c7f9142003263ec5470e6931ee0658c79801a31de03088a113fa2312639cc7311a131d615883c898e727f44c04c7189a217a2637c76f0eda01ba636c54518d719843164c6987ee0f2a633c74d18cb0f9c41c4c6389f2150425a4c6180fe22944ff88d298bf234c03f4c5d906e316e45b8a0698b312c43974c578716047262ac0df0bdd311e6238c4498a70db45b54c47988e07e4628cb6b06ee2cb2627cc41189b17a426d8c4b98962f8c3108bb89897182c3078bbc98932db43078b70988f0d9c1a68c4596d60db45a54c4397ca182c6014c41987a30fc5e6860b17a130fe30b860517c530f65ed8bed0c02302a61dc02f0172056409e808100dd) (ReplayFast.packedGroup 6 0x34be34c8d2e9e730e8c77245a987463b4a181c88d1b450c0604d830085ff026c17f42fd81360c0a0cdc0990335067604c819c819b009c06641e781360bf20f2c02903c903be01481e6807300e4077420f8076083a108c03b042113d601e84f489ef00f427b44c78056131a262c02b0989132601584c8809302742d44025804a01222d5c09d0b553b761568edc9e6f0e546b44eb381463cda65ec3911d65140e022850289ff011427f4501808a1402271c03309c5014601f80508b7f02942df45c3814a170a2e0c0a50b81038e01780e281cf00bc07340e5805e0392074c02f01d10c6e051831a8633028c18c431f81460c7a190c0a3064106c605081b0836f02840db404d807e0132027c03f009d0a5e14b8cbc836702840d940f9808203e207ec04101f903ee02080fa845b010c11642278086089a07fc04101fd137e01984de81d700bc075431d81460c72102c031040906d605081b48457010c115422f808608ba114c0430451139601984e489c300cc27044e78066139a101c031040507fe01881fe840300c410041fd806207f275ac0a11d693b7e0178ede9cfb159c73e441b8066106a450c6910d361a7400681e7114227f447e4f3785560c7279ac19906d6119a799c06d08413cc62a2862c9e5f224438288309e5b18245db4f2b835e1a3a794ca0f10a53c9e2a2872e9e4b16642c5880a9e4720142c6880c8a0f141c3e94ef99df22eda790c55b0fa53c7e2a287bd0e5d3c763b388489e37012c2944f198a8a166a4d9c9b308662dba4e5c9e113953c5e025811e9e2b1cac3194f01867a24ce4fa8932938f28144e348d382ae1252463cf030f4201fc46989ff118e3c043a5874900c13c4e13d82ea9e2313643634a03940627c2787c18507953c362dd868a9e171d8c3b2806e9e1331bc4214f0785060f22468c8d100fd3c16158828e9e0718fc1f7883a9e0320e441b83ef07da18f40304eff8c9e215277ec0c707de0cfa77dc153067d22b6456807e919b01844d188cc9df3183c5e64ef78e7a20e277acbb70c422f42779c39f10613bc6402856d101538be2d38e2f1bc93abe75787d29ddf06b424b4eed8d222f4a452c8a500193bae09583ca990b0bf40308c8512413ba603084c5119225a64f6896892cf27fc4b34ee7835e3102772c7091061211e1fe88469dc71cec5eb4ee18e12310276fc0b902b203a276ec1cf04053b6e2ce8ed989d214a276bc1d107913b5650787d49da7012c08e4ed1809614aa767cd8310713b361e98a03940a280c41c4ecb855a0f224d9c9b316dd3b262db86869d8f1e6c4284c7398e601fa762c28b07913b0e26786be9d830f4c2494ebf87ee125275ec1a9023d3ae635787d50d9e0754176820704bd3ad60bc8157036526ce40d8bdb179a26ec4d9881b17b62f346208613162a277e0258d9c9367206c5ed8bcd136a26cc4ddc60f176d26d65e68613162926ce4d983851036291c079804b188206bc24a8eb9023d26ce40d89b317b2225462049b386c626cc5e98eb506c6206c5ed8bcd070a291c620860f0c262edc58a870101e606bc0258267023e12240748159079526ce40f8bdf10422f541c2881b0d221e445ed8bcd1882183c309888d176e2c545ee804b0e9a26cc6a484e90bf2214450a8a1713ea27844da89df0d5a1f4c25b859d0a4526ce4de89bb140a28444d989d90d5e1f540ea82ed04bd3aee3a68eb09c5b38b44dd4eb987ee0fec0744eb7912a16f44054eb5870a3ace1fb8cf69d631f54757c8391d5b33f44ed4eab89b21afa6adc3d10792056c64647818eea356a3bfc77f00da1e024b6c9fd12d93aa639d8693117a37da753c8531d4b109c5b54ea380d601a43c14ea1908a115e317862d057a056c652806e88ab115c04684549ccf194c42a4ccb9022399c42949bf999626fa74fcb3b1812303c5c78e9d85f6109c2324e9b99420cf274cc06b00da105a74bc5a70f1a3a5639e87d29d27209c67186d09d230d441a6816101c93a3e5ca83d717593a3601986c293cb279440a4e8b83da1b0269fc0431a7d3a2654f80929d0f1bdc3634e8586462da273fc1e11cfe3852741cab701253a063488693183933e6277881519f21b32468c9fd11a139fe677833c9cfb12c42a54d778d9a35dc3564e7b805e05846994e79805e00cc2f84e7782c217b2474c07f01de235c4ea88e89ceb0c8c19e4e7383aa32fa738c743106d39be17d87da9c8f029404f84e909de391a736c6911c8126364fa898c9cd727d44da4e679cce285a734c74d1a9238cc41b497593ea25d2733c9c10d9939961c2849a9cc71e2c3984e6183c20d026fac0a30142108c6fa84989cbf352470788549cbb383c4284dfd912a223c56b8aff06da37f272dc78b10a5396637e8cd295a7108c2138ad29caf285c3ec8e5593c2277a6fecdfd1595394e21388529ca313bc6a34e4f8e7637ba726c6f91019235646a807e9c971b8c35f49a9935626a2724c73d106d391e2918ada996332c43904e45817e17ba721c60515bd39063a686ac9c7f07543574e3d8142027c3098ac301be0e4c08f4e3b87ba20ea705c36d104d37f61bc8e0b159e2b0c07980df1bf938e6433872e9c6f183c56d4cd3814a027c6694e358c262b0a4f9c8270e9a27ca719ccc3140138c64288e2f8fa6283e5078e2d94222762715c7cb0e5d38a606f811e9c4f360c41d4e259b06)) (q (ReplayFast.packedGroup 6 0x3eac7e88bfe9fab206c5c04fd1988230045f08fd116ad3f4e40d8b4a9fa33f1c7c2832310322f3c2e28601180e3edc6024fc78ece2102796cf2d17a2180c5de4f2d8c023cb27d5cfa11f8e3eaa7e7cd411e6a3f3645d8a1a9f8f3f1c5f94fcb8ee23f2637b86c09f8f3e743048bbb1f8b136c2f44fc385f60da42324fc1874220c27dfca151426286c499894111763ef619f83bb1e6a119c0a280a902ce3eee09380cd11c623c27dcc4ef17753ede34c879b1f6b257c7d9ca1310a13ec66138baf15f6298c7c94fab97fe2d5c6008f851f562fb459b83711a4e2b8c525885510a2109c5b88ba31f262fa43cd882117cd3ebe7d18c0a9f5b135425a4fab97e6182c5fe4fa9904230827d0cbf51f362ffc7c28fa117da292c5f88b3714922b8c5708a9916aa0dc47d181e11a320c8c4f889ef174634d469d8ce71f260cf442a885117d20f6c1ec842f085a1a4c3d08fa78d5e317c3a28c869f432d5c7c283231f4230045268a9d15ca293c59c8ae717fa078468c83711f462e944f889ef1f2634d469d8ce717f21abc19e885510a21e843a2874707b63e96217842d12393e8e1b888269f432fcc7c286931f42293c59c8ae717f23e4c68c8ba49f43182c61b4f9f94ce2bfc7c98c289f3b206c5b84f9b90362dca7cccdf71685332647188c88b0700f421688510b06332427b4e8995ce3a227cbcbd3180618045f24f958646257a7c9c841108a104463748e9885a23a27c8c95f142525ee454897a9f1f1a445fb4d19884e346451d4f8d9f1a0ddc1b68b2a9f1b2cc41b88b4e9f17285445b8f89904e3e1e5968371169528ee1ea8a3a9f0b30045f9864b17c13e0e13e87329f03162c2ca85289eff0a2c6ad45a18b4a168448e4f7d81c2102c1a74f7b965a0dec5864f79896218ca7bbcb7b0e862dda7bac17f03653dce3c0806f09ba1b127b8c2e305ce074a7b7c28b1e161cc27b6cf0b0e5d3dae04885910e6e28cc1464f698b2a164425a4f67831203f27b2c5950a05377e34c8dde9ec72da47b0cea510a93d567aa8f5f985a1d0c60d4f5d96fa37dc5bd4f5b985a30cc6128f598f1a1c7a7abc18502793d566168f4d18353d4e04280810ccd3d467408f4f8e861ab27a6c6930d592afe55f8c270e863052746c0311d193d2e5c78b870c462c3a7a4c5990f963d1e04686669e8b022c04386669e871f943f7872e9e83062407c4f3d9e7a3cfe79f86210c4e2c6a79fcbbd0c4a2c4a79ecc0b164a188c5e34edd89ae148a54bcaa3152d3ace0c480fe995732ac6034da5813e014268bcb2d06ea2c3255fc73d0e9a304a55dca6715fe01ba55bc4d50a8e17c43978a330c661da461d4a8f968a2e645b18a8f182d2ace5bb8a7716952a8e5518be30c262c6a557cb8d10720f745ab4aab86360adc553c2ab0e612a8e3058625162d2a7e4f5860b140929ae00d8a6a953738ec41b874d16b52a5e6058bed0c1a2c92549cb5916aa182c5b14a8f87ba1d3453b8d4b10712a2e035813c950f1cbc519878895071cc453fc6c5144b073c5124a7b96160e3c5a54a7783c2331253acb77071e2c72535c0d914b70d441a782b903fd28fe2a3853f09c217a251dc32306d2078419e4a338e5e0ac439b4a2783320dd42364a25855a07f2510c1df197d287e4468da48043298c0104a05949628124ffca4713fd27f651f89fc93eb28dc4fa49ed94d627b24f5ca5313d527a653389e893cf29bc4f349e594be27924f1ca4313c5278651989e093ab28ac4ea49cf94b6273a4d7ca57135d26b651789ac935728ec4d549a3949e268a4cbc4331a2d2656513899692a728944ca403f805a00fa01aca210069008e0118952942300c476e409385ae3aca028c02d00a10136016804c809f00b40274025812e00dc01240198032024a00bc0170125005600a809280432acc0104a05953600824ffca97004127f6547802093eb2a1c01049ed957600824f5caa3004127a655b802093cf2afc01049e5955e00824f1ca9300412786541802093ab29ec01049cf955600824d7caa7004126b653f802093572a2c01049a3953e00824cbca770041265653a8020811302240104087810e0082022c0450041010e0218020807f00fc0104035806a00824a9ca1f0041022e045802080830104010406192a60182006c9530019249e4a989269207254c481407f934601fa457c9a3115d262e4d1899492fb268c4be48f5934623d2465c9d5119522c64ea88b091572754455492993da24a2454c9ed115124ee4f6893a91ff27b447f48e393da238a461c9ed11851a8e4ff86a2865b27fc196498993fe273a4bcc9ff132d258e4ff8978922b27fc48a48e193fe2382495c9fd1255173e4fe85ce91af27f446b494b93fa252a489c9fd122524164fe890491cf27f4473496193ea258246cc9f511b1257e50289e491bb281446e4941940a25024aeca1112bd25164ae8944816b26ac05a44ad93c212b240ac9eb102925864f3881492bf278c40a492d93d22052351c9af0d4524ae4d686a28b9f26242e749299316173a256c963095923764af84ac91b32584256432d92560cb246bc9290659233e496832c816b237405a407f91b201fa465c8d700fd018646780609193232403048b191960182006c8b1001922be457800c915722ac00648a9915200326bbc6911aed313e4128c4e914300a44504e938d223a4a79dc78d1add) (ReplayFast.packedGroup 6 0x49c05980070012257436586a2a147206c5b75093940e0f741918cd7067e424c05f85ed152942864138afc9fd70f741918feb140e24cc19f80bf14ee22dc413909ca13f136c363509d97b6305c2f784db178e18245f64feba1323faa84dc5ed17b542661ee8afd15ba408457686211f8a2b627f5cfeb02022a5a849ca15128638ec31e8f03085a10bc19183dd1cea3f6c84781d7190e23341df8c5f1236193413b88c710a13fae7f590929e7f3f1479f4feb9fd6182c5324feb9c7618f41ee88391e06109c21683af1882182c3048bc71f8a305c54781e114ee1d6449a8c871a0e23044908feaa12f39d47ed909583ae31e2849c3dd17da40846278be4a12313542f446cb8d9608f2847c3231fb60cfc45880a911e6049a846c323140e28044998961127e0eec1dc81cb0e3a09dc02d81dd024e422e0628342a1130c8c1ee90871a3e2854509893319fa25046fa8fdb1c760eec320908111da2312843c32307ba232c46888f3210e38ec41c86410c86231466dcfdb053a336c49750878646281c5008933127e42041dd508596760c8c1ee8c0b06e2327c4f889ef19fa250467388390772214c39c871904d61e2c3988c06a107032c1a15081864637d419f907f818a049a83ed05d20ae41ee40d8b74a0f32704496507790362c32801c371104e3e861b8832307ba27c44f78cfd1a76250471d88391ffe39d46fa833f0ac6075c06285db118a2324454895d11da244c34f81271d3f09dc1df463b875e3e8431d8acb16ca3a7c8028b529f972104422900308ad3a7e5ac860116a932ae5b0879116b929be30b8b58914f294c4ae86b10652229a529c6970d2a229247bc697042118ee7d083af14de3034575863b200a2f4231dcc0f16762ba455083af20ee2e9c21383d506d2294c47b8a3b1cea300c0ea863b10a6286c45d8fcb1d3d18ee31d86c10ece1dc440c8cab181123de1b483d5084e0c8c4978d3b127e339c4ab83bb0772214c42a846702e20b3c2c2814511a2236c47b89a5033a181c32a4a53967641dc5d383691816349c6078b3b20ee2e9c21388550c922bac5298456a0ef2bac52983231b42300c0f088411f261ce460386930d5e26c44ae85c517c541d62e385c9114941ce1768498a0e3074414648e9885e23a282fc60117dd29be82f8a6ea0df17145f84feb804a3faa836c03700760902835c09701360912834c2c905a608f2833c4a512bd41965338aff1b42305a831c1210775418645b8942a0bf415c82ec5d11881416e47888f31152246481d8276a0b3206c56750578c023e7282ac81b16f5414e40d8f5ca0a341043bc504f87760484317504d89821ad2825c7911755331e0938cc704ed41261d7881b1ec5411e60a878f182541163498be8a087206c5b55041903628da81fc81b1d4940f640d8a84a077171c34f8960a07331bc81bc2810e6140d61ea819308cd3e6640d8b2c9beb0c8c1ed80cb067d29be7d08df514de3e62819c019002a010a818c33f028e0eea817c625164d409639085570e4d3e665ee8b47186a3e648128c18a05b23bc48a8277077e40ae0548126a0531af42f850278ebe3fc2812cbdd0bd22f7426d86211791408e3b586c4a00f17b45ee4ff18dc61b027cccc3506e2209c5c089f106463fc4750c821184529be1d78ea114de2c1c5a48bdf186e0dc4422884108ae0f4c15e9021183636843b39007082d3a867508f98a03f1d3c2d287d2a02f1a4c3a287209f4f1a4c3d18fa69f7f066c33d4f99966a291c56f8fbf0c92115a750ce791f323a841b8836915fe2ec47cf84571b421de43248c17185e07847544ea19f32211442082bd07a639e41d79017203a1924750862f0c5a019c0428aff187640842f88aef0ece39f280ecf99108a0f4c4208e79075e407480f9021204636843b3877115ee37dc57d50239cf22bbc7c98779182637dc60a502183c222d473a501f9cf22bfc7cf87791bee30ba80ec84510820af473b8416a03734d480cc1e10d69405e42283d3064640568098a149f3321141e988411cf20c8c1d78ac7168a115c7cc8a1520263e34801c41119e632942b78633200617c27ccce79158e115c3248855084e2cc47c987791f322d02809c93320230cfc806c0bf0bd937d67d08df51fa93ef650d88bb1426250450a89330646109c1ea8fbc9beb0ebc6fa8b07200a2f7a6facdf5201a2cd2807c0a9028e33461678cd0a01b3efc804c64b1799115e422845710813efe5238adf064640245e98da11742109c1ea83691f7e2152805c0a91f7540265238adf03c234645d0877917b23aa47c98bd69beb0c8c1d78df52009401e0ad81610c6617c47a9c5911cf937d64228841057a0f4c1d7806315c63d4c20b862f1bea04846a09001a0020eea802c84510820af473c8ea10bda05840378ca50c66400e05c8f56a003251450d463b8dca1bdc6028791181118de31d8637190d3ffe1b88fdb86463f6a7fec617179d3fee1a085dd901e17743584ff9894a131a7fbc4e91a913fd62e385c911453fce21383771a553fc60f086911c353fbe3ae806113a53fb65788aa912393fae18082449c3734d469d86b11c360d027f4c20b041231827f3c79b1a6d3f9673c87789fc707543604fe18d861afc15d81fc9fbf2d147e18c2e9fbb0bec2324fdb87b23f660ee833c9faf091412181bb04213f4617d87d89f5725dc4624fa19f42))) (q (q (ReplayFast.packedGroup 6 0x22dc7308b47221b3e8c61a4e619d3e44345bf863b1d3e44342e88b451f7a2ec44458c2f142e395450a8e0d1cd62fb44108c210f2239848888bc70b4e13bc3ec82370da544462f48fc5096e381460b4e61942a24cc19191110bda3f1405f8e61182d3ef61b48fbca22318245e3510d918e285445b8fa29d3f310474f8c0d181644347c2864916760dc48888c0ca23f168c39f87d2a23b18bc889d1150bd94436886863a9d3f18ec74f885510a2109c8898c35223a2dfa27bc4f70bfd44765d8888b185e3ea63c88fa8a227444c3058beea21f1e8488751139d3e214442a84270c76444c5968b3111162d0c88dc79110422cfa88bc1850c65444e6208e9f0c76444c3e7911711393efe2d08fbea22f0dc441389f11a7621443c88df7064639e431085e90bda02fc19f834107a6078442490e10ade3f1488b51138c763a7c889419b8336446646588faa2272154213860b2225445e56d8bc319e63c7288ac1590172038a889cba311162faa888c323075e444a74fd0a90c9631045f791111d3d444e45a8d8aa2230dc4413864906460ebc4f88d3b1f0a362e73c85e90bda18bc31680bf02b202e409e84b10ace0cfc047808107a6362c2a54efb86463bea887c1e11f4d442e8858c0aa21b21544288427174e222c604879116ea2084602510b987e2f42668c323067e0eec1dc80c502e2334277dc3db1df544262b18c86a20f317c882c91504ed440e30b8b6ea203185c5bf50ff83ae0d0287ec7670d8943ee13b81c3048136fe19183db1b7d43e65ec879121ef20845ea50f5877e43ce1358730a1e30f7c41c829d077143ae217842d18bd18ee31d8fd321d543be3ac8a20a1db189458550eb8c762a4a874c5650b7d439e1eb90e58332119a871cacb002a006400b89e0a1bf182c5f8463b8c762fcc31d8f9b21bd43865bb88211821437e5fe90dd8c162f8286dcbd50d971e445ec463b8d962d2431d837121b32e0c40d8c36a1af206c5c1416d82da02bc09350cf87ba433a869c5ed17bd18ee83e86cb181e18ec5ef8b4921a630dc1ee90cf126a26dc5ef90d7179618245f850d78bd212dc7e288191836381461250d582de423a869c3dd2042306c5ef862121a33f145e550cf86464042365d07d0c761b2c8678b3aa19b43345ba4cdb86460f7471d88390ac6336c865814902a60eec19f89331285433e5ba90cf06e24332867cb752192433640d8c0aa19719144588998a193387c1ee8ae914a20c8c71d88390e3a431e0a990b9916a0cfa38ec5630c8a266c03088b51fb51b2e83e863b0d961c7485c50c59f322d12860c01713593de603c82768e3b0c8c1ee90c10e3a0dc41b7891910aa2854509893312820eec1dc8cfd04d6048419183dd1c763c0c41c863d053a431440d85ed0bd220647bc8b0d017e034c3178633068627d42c881d50cce074c046822ca18b299457e88c911c62fb43048bc71f8a305c0f08343218702a4066509d802e27a248cc64b1f3a42a238ed0c106460f748189015140e2804499893f19ce335c73a8fdb067e0eec1dc8d4110a621540eb80a9059e193c09388f111e6238c48c80cd04ee1c744b08929000a2b8485e501586460f74861901510a940c619183dd2061426619183dd2132281c5008933127e339c66b8e751fb60cfc1dd83b91a82214c42a81d701520b3c327812711e223cc4718919019a09dc38e89611252001485e862515f9426619183dd1c7620e431e8cdb2132430c42a8a15142624cc4a08cd7067e29dc1dd88b1017e02a447280cd0c4a4272861c66d1c75430685190baa0633c0c5038a01126624fc81850bf9e06352c77e50bd8c9a193c19183dd217a281c5008933127e339c19f83bb0772214c0608cd0a17b1934327832307ba38ec41c863d19b6321c4668c5f13a242f44298a15142624cc4a0908f077542f619183dd0f460b3c3cc83b90eb6250c4998a7699b70c8c66d4cc99992033285dcadd148a2f6c1b8882706460f744f889ef19fa34ec4a08ce71c763c0c1dd88550c7a193c84746cb8d9642e659688c710362d1274fc64b166d231e3058b368d9741f431d86cb06ce3a7c81e90a3103620c440c8b7916e2231c325860914022db4673870310a242de3c88b7c918f192c5668a35085a10bc19183dd1c763c0c41c863d0e7217a42f680bf118e214450a89331c1a0d0c0ee8235190e1b4c2798c5e918f2b3451a878b118e1e445bd8b7d0e5e316437b87030a7e138274fc63b20fa1b2c1b7837106460f745ed8e9f216b281c49990af97da18245e38fc5215e305a859c79b18413a7e5ed8b7f21522bf455a8a65085a10bc19183dd1c763c0c41c863d17da18245e38fc5182e07846e48759190e22c44628c5f11ca244c8588a15142624cc4a08343019a001c0548e9ea163355c7d450af83c242b68068342a15707741a14ab797b62bfc5338c1721362adc06e80d30bd21cc44f484dd050201ba854c64b17d91b2e7f586cb1567206c56646cb9fd61b2c1ee832312660cfc05f90a30bde206c5598f9d09b618245b650938c963e72365c943140e28548498e3b126a24bc3368d071afa40f442886cb1aae429e40d881916f114be216842f06460f74326884f11aa317c4548c87205a14bc3a4869f0e3d429638d82768d9710b421788cb18be23cc71d863d07ba20e4781842d085e0c8c64388c703ba0a743ac82a3077e) (ReplayFast.packedGroup 6 0x42fc7e99134a2730f7c89bc7551071378e6a1874d1bc632fa89ad0bf152544ce18082a322630f7c41c4e579cae214a897c61716a544b634e82090d9d44ae3b386e7224a1cc2894c5e9223312c42b384e0a1cb109c87249a7934e19ea85fc00521ae00146078c37217e445e30b8bdea20b16942b087d2a1f304841df50e78d3e22a286ac621179542fe00290bf186d43263488c24a17f00145a48371104e27c460783230c422f2c85f8fc5183542fe69d81e1217b40341a050bb81ba17b2852d1190339352e0b88d4aa10f05c4843509391e6246c63e87350a7e1f5c0ea8343018a176c093896100f242360e590a4a11724cc19f5039942640c667e89411c7620e487883bb0ea640560a490caa017190432190811f493fe60f0908b14a53de632086431f4a17848424e79919a246c1ee83231cf130f61ee892f126e339c50688511c7620e43cb86410c861d547d24005987a001483d463b9dfa432a177cd1f10a6075c0b882cf18be1e3c882419b8ace18ca002cc3d1f320bbc1ee8c3d064618ec002819b214618e471d8a01127e339c1dd88551a3e214c0b8903d1566352e1918a01127e0ee416783bb140e24cc82d807f1196317c48d88f3211a172483a812703ae420a3ebc6c10d8a1bf426f46379a9638ea2c1c8cd211e246c7bc419b833640fa297c36f1b5d066e448819b202a428c559903d18760c8c1ee8e3b140e24cc500893f1412272c72a884f0b0618dc297875505ee19c43eb452f864638ec500893f07ba10bc065864d21d623bc0628127077e281c499905b1412272c29781cb0bae258231bc343047619c43ec8c3a8b070c8c1ee905b198a0cfc7ed8df503ae0314297426d9a960cfa0cdd00b207a40c450589a90b0628046738851127e281c499890d084e10b421783dd064618dc02d805f03ba421481c8ff9018a185484990eb11b623540cd88ef130e230c484867b024e00942d583bf0f220bdc1368211047d424e3cb87a516fa208460f50398c723fe687c8b6e8c6f40c450589a90b062804673885106460f74503893320b640e4851863700ba032c1a181d703c218547fc909321d53fe64c6896720ea25847fc85e68c6f214419183dd1266416c213842d085e424c31b8c3aa07318fc81c458395ba18e42c150b5a1d640b481d88a4a1271e9485350398c7a18e47d2879717b140c671d90158c72428a805c42d085e0f74191836f217e402c5038a01126624fc6738cc5067e3f6c42881d701922b7454a8bd91bee1e5c81690eaa0170c8c1b790bf085a0f7471d88390c7a18e45228add152a2f6439e87551f4a23343cb891b10a228545098933128239e666290d52071001617783dd187a0c8c2e880051cf2193c325903f212642d48189015140e2804499893f067e402c1dd50b586d22e8a849c36f202a0c8c1b790bf07ba281c50689331176416c8738ad5151a42f273cc5d1207e39e442a4005987a424c00250af800e02a48428276a15708ec3ec508185ee1d543ea505b804e00a41a14a718ea61f4a4bac09b0fb116864c985fe8b07027404c867a8a232154217858311d217fa264cbbb0c122f82002cc3d0c7622442e882ef07ba416c50a8a13142e24cc4ba8cfd1282395471d8f03107218f461d87550e9a168401e8a1d14e2001401b8aa511923f144b48a910992169c28845a187ba20e43aa873d0e7238ec31e8f030646168480a83b90bda02fc1a1823b0bda02fc1a181d70052417c33a87d8a0bf09ac3c5879904ee246c466873115e916861ee88390eaa3c0c216842f07ba0c8c2f680bf067e0d0c014823b0b4241243ec45a1813a168282dc851112230ec824c791214d40e61df81d704ed40d63ab84c49877206c5be42ef85de3e6461e42ef987a18ec61d82ef1f7f417c5ee4cc7840e350a177c8871106331c50a8a131436250445d82ef2156410a31bcc5f119618dc47d8fbe85df24cc1918bd9156229845d7842707aa0da481a8465067e39d41dd83b91fb60bbc05481d720b64202663c32320724124327864b1746109c1ea836905f6214c23287990f1e25644ab893312823f6c19f8e7507760ee4054814703ae331a81ccbaf084e35045f54feb8b4e1f6261dcc3b17fe30f431d88832072286c45d8bfb1fd642ae2138fc387aa3f0a81cd039084e3e1442a50398c7630f47f5c88717493ef62138854987730f47ea8feb187a174431d88871876214c73ccfbd208530ee31d8c3d110e17441d7878b103630ec7de8b6a987739e442a86490c5a18bc2f685e90ace12c488a80dd01a630ec09e8065011e021c81c8e7ca1533d5c319509982423172842c32307b242aa7f5c63b187a3f54443903e9f5f1e444108baa9cc3163c2a54c9fa22e18b261ecc9f1cc230f274fc75f0d7d398664f8e61168a3a7c60583dd142a24cc19190ae9f43238c0664e9f993e2d147308c0b07ba0c8c74f90b51c753a7e64f8b451cc2302c854885516fe0f74191863d0c7e2fb43048bc7216a3f1460b8afd156a299441c8759190e42c48754c9f9cc23a7c5508a5115d22cec1b88faf17a2327c842842f085a3e827d7c5d106e2432274fce9f06e2231a74fc8c71cc2185c74f90bb20ba3faa74fce610ba23fac81885d11fd64262730ce9f142a22dc7308faf1675449e5128734a24b28943604e619cc23102891cc290d26305a890c42707aa3cd2730ce9f142a)) (q (ReplayFast.packedGroup 6 0x40747c98bf8990300bc01985f3148d293e05080a50d1d23065f58303978a183c617423f91ee42fc11f914b06060f066188bb3221a109c69291548607452c181914522b23f7a181d14b060630bc7e68bb08607452c8b18fcd104e27bc67388511bee1e2c3c88bad175644ac68e8ba8847f23dc11f86491f520c0c5338aff186a115c5fe4303a17e0dc441389f113ee27bc69d89411a0e339c1e08371104e27c469d8fff0646335c4fb8d071a6a141485f8a4f060637d450f8d8b03c243848358341190e03242ee88c112be009434a8697048200ec6404d8b8c92295c577845717e92b9e05080a50d19287e5258ae31b410c0e1b8882713e2347418183231a7619241d78a1f17a50c0e1918d3b0c920ebc1814a4f8c9218141b8882713e234ec19183af0606287c68e8bd2943f362c3428a4f15ce16dc679884486070c0c56f8a471b410c0e6c58303149e2b9c50f4fa9985e30c47d48beaa0e72304490802520db091412082c506013fe634c895e9f53298c57d83af17f63f2c695c60517b108fe28288f7217e34ac11f8ab9160230d4886837113ee27bc6838ce710aa2144211842f085a2e043c8879711aa230c4849141164e00940d7838720e63f5a11fd0bf1f5241b459281af1ff2284c11f8bec9ff32bfc533885510a237dc5bf84230f1630a41c384950932104464682d7155508fe85f906d075e0c8c8b08bdb0b8a2c942828d351a76257c7fc8a15142e243472a823f227f1a948324dab809201844c3423f964a06bc57e8ab514ca0c8c3358c1703c21a54348869721c232041b39083227e321c46288c1120e260c4518025018a36ac1a182ed07a608fc24a8211084601f40248e56a27f0bdc3a887db0b3a1a3a841c32307b6420a640c3231fb637d41a08c8111894386261874f20313fe685f81af15fa2ad4532832310aa21446fb8b7f084610bc216878b0f221e5c614838718be308424a912b07a63fe460b506d86460dc441389f113ee27bc69a8d3b1a0e339c66b885510a237dc211878b0f221e5c8ab913f0c0a454c87081e120d60d042ee80c520da229c8754ccf999e104450f513f86e22c548a68b6f035e2f4c1c3902107a612527d4d13f06de0c8c7d48851142a39ac499916917b603241a081e120c945a67e285e91f3e305c25b8c92a2c32bfc5338fcb17f93ea67d48b7ea27f0dbc41389f113ee27bc69a8d3b1a0e339c42a88511bee1e2c3c8879722ae44fc30991530c3e2f4a89fc36f1b7e0c8c66b8fdb03c241ac1a080c9152a43ac89f8fa4a2af3f147d8cfb11a3b34748104fb19826295c5778f929a5730bc61883711a56298c57d842316fa3ec459181af070e125467985b70d1d3ec68a48d3b1f6145261b88d949f630dc469a8d3706e236fc7ed842f08be3ec4887c61f17b13ec657c8a6115623f147d8910f1829403e5318afb0b8a2f647e58bfa91ef0c8c85f88f722c222648a58faf9f5e403c8a48ab515fa2ec42139156a293209c4f889fb117645248aa9167973e183c5d15149884e45245d1500fa2960c8c6178ab115f22ebc21383d5104e27c44f78d3b1282339c19f83bb0772347c4298171201d3ebe8a583af22ca3f345d8882713de339c4288faf1ec53f3621391551f9a21528b2cc2f22c73fcc5d75161911a43ea8afcbef22bb183c5e4515b8c5a1a1c2a2853f0b8143ee5f78bc90c1e30d247bd0bf11ee43ec44c9159229645147efc9371a7627ec4ab8fdea2970dc41b48bb0a28b45148ac914b22b61e2c3c7879122ba27ec45d91551745452e8ac914b22b7214c50a8a1b116e22ec7efc8271fbd452e8a291590c920c8c1d7878b0f1e1e448a58d8b22b645764138bb11852308451d912b182d456e4fd88bb1fbe45548a8c6051741452e8a59150a2b3109c5d883711746209c4f891499a76109c3248323075e18148a48ba4a2af3f7c1ea82ef92b2255c4aa89331282339c7ed8e7507760bbc1dc515587aa3f728a9cbe922562f9a8a8cba5229f28ec5fa514d97ae44ac5ea514b97f244ac5fb51499b162e828a2c3230cd630bc5588af9175e0dc421383d5228a209c4f889ef13f634ec4a08ce711760cfc1dd83b91a3e214c233814b02e20b3c8525145985e0dc45d783d520423054191882713e234ec19f852f017e36445ec50fb911a30d4618910d13e227dc4f78d3b1282341c67383c1a28a347c429878f0f3245045f78fff06e22c0455c86490a0a0c8c32988d518be2ffc4618915004a18145ee8fc50c5e306409081e121f60f028a3c1c304ed451672a914517de2e045938387035e213c21183710c9218145ee8fc50d0e30642ce90210fb20f4c1768490a28b213c216842f1a76270472a837116022ae4191866b2286308c8a288db134a184c32a51458af616043ec8d490da630641198fc5068203245ee514390422e0247bc8f710aa285450d88b7117644344468fa31fbf2ec41ea8fde91ef109c47b8a15116e44344468bb11d433e3441348f7884e10b42178505064621443c58ea117662ec47c68baf147a2b545468df70f221e5c4138bad175643ac46a89f113ee44ac46189091a6a34ec6838ba91ffe078481083db1f4a44fc3a780250d5e23dc1204ea190a222346188b810f223a828a0c61317dd44fe0f0874f06821abc0608a528cef19dc2334e578f320bc472b513d8c7a1d4c41b513b8c7e44d61f0883aa17f) (ReplayFast.packedGroup 6 0x305c7bcc74d0fa52aee55b8e9518512a3e1ee8e3b107244e43a6873d18522ff455d8c1691d33e642c183dd075e2a3c4748937141a38ec41c91390e7a2ff46148abb884e2ec457e8ab514ca192455b871921e92ade5ed909b0c5e3f1488a81af22b523a62c183dd198a075c4748a01127e0c8c19f80bf1fb610b42178afd156a29942f68bdb1bea03145f686510b8a43ac4ae902d0d3e2292474cfdb15fa2ad453283dd1c7620e477d87531f4a1c663288bec8b070f741918371104e27c44fb89ef19fa34ec4a08e5519ce38ec41c913920b60cf480e8efb0e721d4c39e81d70b060ee482f88528b073bec19183dd20b6213c4ba8e788a230ee438c8852894b2f640b6c60517d5025e11f8097229645947d78fc717622b5441389ef19ce21542528850812f08fc1ee83231f3205b404b8855142a284c49988b719fa250471d883922720ee41dd87530e7a14440a4832307ba416c662882703ae2bf42c14097812e14461b88bec812f10b41ee83231f8e335c7ed8097142a284c45b8cfd1282209c71d883915fa3bec255c75320c9025e7e3842d085e21446fb8791012e2fb4252c7970f223f6c1918cd7085a0f7441389f113ee33f46838e3b10723bec3a987d111923e9401bc909006e3f5a0b6d0bf047e3e641ee83230cd63de41b8836f14ca2bf459281af094a215450a8a13132633f44a08e3b107244e41dc83bb0e721d4c3a6873d04d605244628c2911da244c865816d0e6217142ff87350b26258425581cb125609dc36482c10f9512967bc837106de2c9457e8ab514ca0f741d784a5125e24dc61e8ce7141a21446fb88390f1630a439c874d156e2ff2252c42d1ef20dc41b78b2515fa2ad457f8a6506ce0f741918abb17b617142528a151426285c4c98cfd1282395471d883922721a8c32186410e7a1e5c45888cd11e6246c2f083430646075c11d82770fb20efc2bb816d0bfd12962e2832310a237dc3c88797094a02fc062811f11d2014428286a3140e264c4b085ff09561442351ce3b227243d2252d0eb07ba0c8c842834303ae078487a8e3b140e26344b085e7094a1a8a87ac6430c823e9255dcf7906e20f7419183af17fa17441b88b7f06de2c942f680bf01ba17a41a181d503c2305c7e284dd157643d45098cfd10721ce4360910d90421c4a87acc1710a237dc3c58c290ed62ada7bcc3dd06463f1c19f90cf1ef2215450a8a13116e33f44138e3b0bc22f6a7bcc42d1fb60c8c66b83dd1ef2285450988b719fa25044138e3b10722bf45ed86430c82419639e8e789ef310b4217906510a237dc7bc8791012d419655a900f8c0a2a5204bccc503ae3f6c57e8097104e08444f8900f120d3de642887971bee10b42178cc503ae3f6c19183dd067e335c875900f13e2209c5ed8df51ef240b471d9055928a2832807c32307ba0cfc67e89411c763bec8164fc787ba0c8c4978937127e339c50689fb10aa21446fb8e3b107244e4413878b0f2e30a439c875314ca2ad457e8fa5029243d2121c82717f9025e04b809b15fa209c66e82429f3330bc5f58d2b06e20bbe1ee832320220dc445a423f847e0bbc7cc4daf835e1a221e0c36b1b5d0bbe11f8323217e0f047e3900f15722c046188bb3084e0f541b482eea01f221432483af201d414e34d895ea01f1a24420884502be3f3615e84169f8f3f1c7ea4e5798be43ac72b4fc79126206c3248a4f146e210442286850ada33ca1e0c23f07823f1a27fc4b30b1e13fa7e3cc3b20863ebe1b48fcc878308fc85f83c11faa3ebc7e39053142a39ac7e3881b20aa2ddc727c1e11c9d3f1e4499041149e3e4a7d7c8931f5e414c5278a171caa2854499889306460ebc7cd8da1200a297c4228841148e1e3c1e987390a5e1f4c515859d1e553ebe4498fc694c721446fb879118390f066188beb1126298c57d8f93184e0c8c1d7900f1f6e206460f423f864608fc5a38ac514fa2d145a183c116623e3421383d51a4e215480e88531a3e1e2c3c78b411f5e2cf43b3873104d641861dc9061104d3ebe1ea8323104e27c469d89411b7a0ee41dd81db03c605c48834ccf8c1e2cca1e0c23f168e0f045a24a43930201221e0d0bf07822cda517cc93143f35546fb43c1875e0f0447bc60516690f064468a2f158e3f2c59c423f847e23dc8a583c122960c8c7d742ef85de455247bc23f11ee230487d8323217e0ebc6678a1f14862fb27d8c9b71259290e57f8a670c922ff48328fcb17b61714342859d1f2630a43c786930e7624b472a87d2943f0dc441389ef19ce290c50f8fb10f1e214c8868be4a257186c5e9510d86e2209c4f889c720420ecc65b4fb1943e3ec2870c03700762a940f082409f630dc47d84975813a25d280ec42d1a071e644294ae78ef6340a521ca4315cd3aa62608c9295cf1924573860f1d513f7e83581e115d93ea658a8f9f835e0e1c24a4ea9875e2eec7e58605176d290e3078a429b17183c5dd4a5f8062297c6d04d1d82ba1a3a667d0bf199e44fc60b81e11d5242fc7cf8ccf86e2209c4f889f713de34d469d8d0719ce215442887971a3a362c5278031199e17446408f92999f3ffc1b8832319ae2f346fa8ccf03c243848358a991f49333e30d8bbe8063333c3b3803100661b126c5c371104e27bc6738df717d134761b8882713de339c6fb8a4f137617446408d1c937718144dd4d1d86e2)))) (q (q (q (ReplayFast.packedGroup 6 0x33b4495cba916ee3e7c58e45dd884e108c2ee861f148d229e44a86290f0117763e7842d084e0f642ee8a568c5306b449545dd86e20c8c35281e1104e27c44fb89ef1a6a34ec6838cd70682438406285dd114e257c48389210d2e1a443144a579112293c2138ced1752295c3bc4c3d862a125a55bc427012e2adc55dca6715fe30d43bc8bb0956f025c85f8ab717ba109c11f4ab7956e0dc421384231576078441389f1064634ec85e4abb87a6072c5818c19148e0404026898b0c4e2f2255bc3710646209c547c9f11a764042523cb8117662c9c44a8f9e934b0c54404498b8b7a3352495c4970ff21a3a314c211060208f211fcadf148e1de45d041cb9112211204bd0bf047e00dc5a1809714fa2b141ee8323039618a45a2898b10aa40744298d1f0f161e3c3c88b41167e26945038a01126624fc1dc83bb02e224aa4d2c3dd10721ce43a68b3d0e621b94892498b8ba228b456283dd06462854509893319fa250471d883922720ee41dd86410c861ce43a6873d04d62ce445888cd167a424c5a0492b98be23bc48a86a30686420c83f46a199420cfa314c6a1039728b4562866b03962d143148a1310a61e4440c8b3e8d4706f414c827683972cd45168ac507ba0c8c33581cb10aa19243518a01127e0eec090862f16711a8e1ee88390e9a2cf47e284aa83970f741919038812f2cb440d8b450396213c324842716622d0c1ee809706e62c2459b8b390d4623da474c34320fe0efa351c1af16861a1c2ce8eaf16861d3439e8b3d16823f148ad4097812e1a863028b36812f387c5168ac507ba19ac71d883922721d4c04b90ca83972cb45a181cb0d46280467386a08d4729f45628a2d187a0f741918e3b107244e435186410c861d343cb88cd10a2240450a8b370b8a17844b083430383070407741cb965a072c5008ce716861a8688d885089572ccc3078b3683972d0c59683dd064638ec41c91390e721d4c3a68b3d0396214450a8933166a28b4562866b21963f140a988210e263f8c1a141cba2362cb204bc82719423bea01bc23f217e025c01b8c3b039635f455984ab07ba0c8c35081e10e9a20e45038e6b12661ad42f183428d4312ac1ee8323207a1a84500893f19ce0eec4298d1f1a951a8681e84ab07ba0c8c3358e3b107244e432086430e7a22c40308c87118a23cc4c38f9d0ca619442e28c5f0f320bc480e8a151426285c7068961128239541dc83bb11d20b2c093800912561f6436984ef009112ae6be84ab0cd618a4509904910a518a61ee8323206112ae255881915e112ae3c88f2912e9072e01b8c3b039619ac2558629140e282472a8a01127e339c81e8ab313161d543a9832307ba24cc82d884f1f3a194435090649317213c3e9857b0d4310bc21688db134a235419183dd1266416c427900b21d6263432a85c512c23f5c2ac898b0bce40ec35080c51151262e02f8fae8957213c21683dd064635f481e8ab30c52281c5048a011266395449f8ce71bea331419f8fdb03ae03144c584ab0fa5262e216842f0af642d2314cab3207a35f435186511f39072e01b81cb06de41dc324903f0b3f224c6d741cb806e30ec1ee83232146167c559903d1afa10b41ee83230cd638ec41c91390ea61cf48658efb029224bc49f83bf1f3a1944875891504ee072c2fa895c8a23250c50a85108b3f404c503403787ba0c8c3358c3b006e215450a8a131266383467e894120b638ec41c913907720eec3a9874d0e7a052455988b1119a321c46288f31236260c81e859f0c5223a413b8ff500f21e641658961024e002449586d31cae142c02448e99266075c0e583430bb62582314c07b00fa42bc093459f82922acc2c1c66b219500de61d80371402339c8248850806f0f7441c8ab31afa40f439e8753227238ec01b842d085e160c32190f5187a22c446688f312361e5c4288a171caa284c4a08a151c1a0c8c853912d04ee0efc09380c5068608d411d86d30aee1f622c1cab31afa40f4191866b2196054c0a490a70f22214450a8a13126638344a08343225a0efc883823b03ae0dbc41283230cd61e5c4288a13142e250472a83bf0fb209dc2cf891b131618a201bc42d085e0f74191903d156600dc5038a01126624fc6738cc5067e3f6c4288df703ae1e5c62f891504ee0efc0a3902c806f0f7441c873d0ea638ec89c8d7d207a10b401b8fa50f2e214450a8a131266250473c4037885a10bc1918efb029224d44978d07127e339c1df88510f221e5c3e8858304ee246c48b803700fd160e0eb81c30479025e11f90bf012e23a45478f990b0619241ee832317fa2fb43298651156e280449f904e956f2ff48a5836f164a06bc57e8ab514ca0f7471d883922721d4c3a6873d0d0e305c614859d156e190c6438e56951f23a47cc858315fa2ad453283dd06462aec5038a0112662a3c66dc33f201a2f6a55dcf990b062bf455a8a6507ba19ac71d883919b61d4c3218a8f125e2aec82fc65317d92aee1ee83232112423c800901c951f0f74191893f19ce0eec80e8d1f210d23a67cc858311d22a3c50389331f32160c1b78b25151e282472a8427176206bc4278afd156a29943248bfd17da194455d905f0fa61d4c3aa90659f4a42ac841505f8b3a1a1a7ebc42d085e23447e3c9810c0601227d7c8ef064601742ac85e7018a40b409381cb077d2aee343859d1576) (ReplayFast.packedGroup 6 0x17b2888c1330c65441e3088b28a1eb181c59450e1940e20e2867c5bd0a5142f62578502a16b16f434750b18f162012857cc0f0c022f7a855c2b1079d424e2f48bdea11f0f2c1e882af084142261e582af07a1421e3e9908599c2209a83fc1790d0d419616581c304e9416e1e583cf05c23c12828c1f90d8141261f3836903c2408281fc6930f1e1ab481dcdfb207334d44ed4fb18d263ec472750318ab6432a816c839106e0fac1f4855b1b554086735893320171abc801c81106793f8e2f69115147e18ca507c857141e37ea7edc841108a0af473b806f0ada1a1434784831faf05fc0d84faf8aa613127d4cfb10d593a360fc876b0ed20d341a8816100dd39e65758017002a27aa734c697064a258263bc1db18ed25ce1f687591071142634b832512bd141e3a686910f22142442885070d9a35dc73489bd1c1a00ac2af8d3519fa277465f883912ea1f4c0aa82a500c215ec33789870a1a0122283c7910a122144348874d0a0e16044b989dd13b639ac67e86ad106e127c73c896f0bf213d273cc55f12ce177c2624de3807a3a324b9c7910a1221442c08507007a214c73c81770d221d344ba87d311a2236c4c089731bc61ab44db8a09106e3e662ad866f0091378e2c0849f0ab213d432580488a131e44348874d142a284c50b8e6b1c1a33f472a8cbf0d5a35446a18de3106e20e44ba87d5054a06ec2af82c502aa321c46689211202079c63281e48a0f1e44348874d0a12214450a8a171cd6395428386ac8a131e44348874d1f3225d44ee8e6b0a121ab27ccc7910e9a3e6428587d29f3300f43c886910e9a27744ed89d91cd633f46738cbf0d5a354441b883910a60a9425f81551cf23a366438cec9cf31e443a682d1058e350c716ce2d0fa9352e1c98d6899db1604641c17718bd32060608327067d262e380892b8096149a453cc2d184a1c7634c8c8285df1ae435d8570848319243424051802e0064020402d812e42fc1d7802d10661c7420c889507ba108c52782ef0482395c0288b7e84830bbc04b90bf075e00b4419871d0832225452783dd08462ddc028c24100a23e62120c2ef075e00b4419871d0832025c85f824119010bbe04b90bf075e00b4419871d083222545278423114e0bbc5bf805116490bbe4538097217e0ebc01688330e3a106444a842305de24ac6d2861b16da262c589492b86e20ebc41984191c3e3eba177c371114e025c85f83af005a20cc38e8419112a108c4958da505de10645b78b1513170e1c0d78499023e0ad40b0841e9257025c85f83af1066106444a83dd064616f47d78a0712660cfc05f8d911e562c52453c097217e0ebc01688330e3a106444a8a4f07ba0c8c080804d1256187c2978937141a229c7cf492b812e42fc016871d12560ebc4198419112a293c080804d17b6262c6be8bc692570ebc01688330e3a10644958627147b184c5dc492b812e42fc44a8a4f020201341b78e1f114f0f7404b90bf10721ce4676471d8e3a00b41ee84270846025c85f88a7048224ac72b8a3c92572ea444a892a84830f74213842d0f9e0c8c30f852f14ca2ad457e8b7f1762305c4978937048222546738a0d0b7a38ec41c86410c861d643428fa50c9242c2453c71d084e108c04b90bf1f52229c51ecbb1112a39e2453c4270846025c85f88a70c362e7c44a8d4a914f00b4213842d085e229c51e8a8d15aa400a453c371005a108c04b90bf1f5e281c4998cc503aa225452786f90d823a344534fafa17e025c44a8a4f0b7a0f7441c87390d1e06bc0268cec9f531c7401683dd084e025c19190bf0202187c2978aff176224dc0268a0d10721ce46768f9f8c3a2f1a7cccb25163a395e1b8902094af158c865471d805a0f7421390bf0cd6295c8a58ad5176228f441389f119fa34ec71d88391df61c7252bc097217e225401683dd084e108c52b8c811256395c8108e78990342fc04b802d07ba109c21687cf06de3e646408f9f04830dbc1ee8323126a24bc49b8d07127e28344fd8e3b1072158c4138a6515fa2f1c60b804703c237243ac8241048a44cc48f89211226321c0a49147077d3e7e1b78a77182e189c5df4f9997b640845e94c818b7a0dbc44a83dd0d0a19246408935125e24dc4db8ce7141a27ec42888390f161ce440186ed104e44446104c8186de433a52bc097217e2254016842314ae320472b8e79104e27c469d90ce9cf32dfc7cf8b249caf0d9c1b88495035e2c926a5cb6d1f3e2c4a640cfa916dd295e64090bf012e22545278101009a00b452b8937141a0f7441c873919da27ec1b78d7d1a95392e3138bfc9afb189c3088bec9a97209c5e34ced912a293c2de86f90a521a3c40688030d82165c0d3830f062a005c0fe4a57a17e025c1b7802d07ba0c8c662833f03aa02fc52b85ed17b633563138bb694af225452784230df2229c360402d812e42fc0168a571fa92aee25b85e894af295c81f4ab7868233bc66f4a57911e293c8284a3789ba392a3b8c771108100b62138097217e2adc0168aba8bbb2ec457f8a670ef100b62138423075e177430f802d16062e045d98b27112a01460d7838709320ad420f81610d1e047c2de8050805b0dc41e9861f2042109c5238889149e2ea458e802d035e28ae2dd868e805b33cc016802f146e28ac0d78387023d291e3b88dd28bbb0dc421384230bba408430f8a471112)) (q (ReplayFast.packedGroup 6 0x34d49328ad70d22029404f888915f6350c6a484e909de391c56d84b70a521ac40dd8a7280cb27dc4e089f11a6a499456b8691014a027c0328b0311122bec6a484e909de391c56d84b70a521ac40ed8a7280cb0cbc4f78ce713e233f456b884d014a0284040806500c6021441983e718ca3724210873915ee1a1c324866910a221543c58ad30c561cba932c88d112a2c0c2838afa94e727bc67389f713821b243528a73014a028404a88890d0e2bec38686490f22350c6a4823110b2483c279842924c701fc485820e9bfb028404f80830102021441383670c162bac5278dfd15f6141c3098b031586223408f8ad701be0db487152618866497c0ac8c68a4bf0dfc1a7525d862e201292dc41118dd496620183c8a4af1cec38f525585161cd2926c351069a05849265253869a49461ff840100dd493e1a8834d0d821b0c0b0856f249b0af4037524b85121f0c3985247a48e18b43178545027248dc924c28907920ba43985247a48e0a24924862b0a8a0f2c0c59236a4931cbc3198599027248da923c3cf0c561cd2681c2c71a05491641b883b0ea60f84462524387320e6c0264ce185f6209c67087d4a48304dc317523f908a21042038d32a47b31bc20a8844a47739ac49990030d6148e62de86849bb71d5c6ed494b87ba0fb4218894b118948de5678017002a00644fa523590a6347c53382c918bd48ce2de88950d1d48c601580290d6948be5148ac1119948b603089d30eb548ae4138ca31925456e8ad862ea4532b0c00b8019002a2752913c84922670f4c236400f801e44ca892c00f224944fe007913e80a3003c0284ae7801e2b9a8abc00f22ad3c260078f089d1b003c7464fdb801e3f6a22bc00f08ad40ce00790329f97003c7e54f73801e3dca7c9c00f1f253dbe0078f6e9eff003c7bf4089801e02227a2c00f1e893db60078f6c810f003c0434041801e0102045c00f0115010e0078042808b003c0224781801e1e026adc00f1ab53c2e0078f0a9d23003c7484d33801e34ca6d0c00f1b4133ce0078cf28ef3003c3bc4cad801e32b265cc00f197101be007806e991b003c6464c6f801e31ba647c00f191d3ba667e895f106e3c0c251863d0c723ba2912c56f09c1488e2b38548a4430ad418e521f82b604f290ecd59110e223490dca9f13d14866156828ca42f185c4ff521582ba125a74dce9b104d320e2bc8c82a4170d9c1b289f49347482c4d1521393fe185c4f5520b903e27d24d1c00f132a31bc20a921113d21d840108845241627f490989e713ea209c4d187911042273a909c36706f20d3c06d89d49347003c4f3899518de1054422920b13fa27bc67389a2a41721dc9055211903627d2905c41513ce482c4f488871089482e00789951b6e27ac0218041241627bc67389f506fe0d942118d411409482e4f588270c2e0d9c7be89fe9b6f003c90549a3801e265472989ab080636dc3b3876f18de484442c8649134604cc1e7872b0c6148460078403008601042118d0d13ea05641b28353070207fa6dbc00f01123c146db8852a41f194c2158858a40f21d44204c77898612f463b423d8d224824903920d0479481e65f8a21240d08f67f48c5f047a0a8c643520d841641a4367520b911a3e4a904c1df240f076463c520583b60c941a05203870a0d9231bc637198948063df9186a3ff1f8434551fd87c6078c1a251fb87de031c1a251f98ca2355a8fbc5070041470611482e7238147d624a84910ffa225a8f9c79b10a547c61768806a3df12e434a86b0a3db16d440151eb885624728f4c69b0d3a22a2820c5990e5d299e0b4816b10a9003e007904114cd479e17d83e71d61280e5018826a3cb0e1c0d78490a3c70c9c4af51e182ee35d28efc1a70d0d47763c687d4a3b70e041a851d9920e083a8eac2d123a9475e0e281bb067947561628464a3a717244af51d1827218ba8e7c40306a5473631587329fb30f8c7ec51cb8c1627a28e4c6391c75471e14483d0a38b23fc07751c38b021b328e0c2df0e6146fe174845a99230a2464851bd87ce11928ddc28f079d42560ee9094a3731e3c42946479162266432351b782f603fa8c2d18510a946d64488703106146ce1368838a3631e8446851af8af601228d6c757203246ae2af8836a26f0fb489b45a38b4624728d4c3f31162251a8d3c641106d469666890caa31318944ea4e0986a211bc1a94a4b894214ca019ce09079500be23c8688801f003c52540139162251c1f840118cc618b2007c033005e004c008800f0c0a46228d1c82712ba27ba8d0c3fd0791467e3e9850b0d9946761fb83c8a3370d9c12f519985ba0c6a8cbc42f1dfd0536235814d08c946563cb864d10a1464e18582eaa3232234422518f843210ec1b2518d835e2a7a8c5c1e307c60cf28c4c5ef13fd461e1448730a30b347c456518392c614ca8c0c5e5068145fe0d78498a2fb07846f8cdf1104d45ee42a8d1f19a145e646589a122ef181432a517591fa07928b9c6950d2e228a55bc1e1156d45c617d823ca2df0bec8b6c7911d6145ae08f811b02f606d28b4c74d004145962619163897a31e28b0c95d1401456e2c88632a2b305fc0da4def83c637ba8abc76b0ed201ba8a9c39b229b037c1a7514780d601a43c351458e0614aa8a0c4f109e6318289fc413082a01ba899d005108a44964208405080e15bc037511b81ae) (ReplayFast.packedGroup 6 0x232409188d494e71a4c53942038572080a640c36b19014cbe15d8352a13b018c00c909c9d07018c33086631d054cb64528c87064a3f62995c06303f24144361856f24994ca63028bf0a4a3018c9285327857a0aec1aa532591c223e2061c981130626144688c87041a030c45453238c7239c2990c06318de1cc28ffc53b0c591f7e3ef91fea183018c00c90c0a20344045ba4f0f83163c3a98fc8591c1e2c0a98ec063002a00644d1531b8e6a1cbc171828ca6331864587531780c6005c00a801913554c56434872ea6270b84146523d80c648f4420531180c6221c7c94f2f873e3cba2a6c091051215322a1c01f0a860a3a987c0630a7e01bc096862ea61b07b47b8530b803a03e2958c18125614c2634487f50d0d4c1e0ea82bea60b05740d8530383164bca980c6931b921d0c73887a30d5e376c0aa82a51162321c4cc8c5f0c9e191297fc133079d4bf61418730a5f71e6c5af52f98e0e4a7297bc04b01294bd62de8686a5e7060c31752c383164b0a978c89524b925ee139897aa5df06bc34652eda0ca244c46252eb8e0e2032974c04b0a454b9e03188030b7633cc42552e580c6095c02652e387463c5a874c58721d14b860788086a5bf069c34452dd8a0e2d8296dc2ab06314b66031867f035a3c2c40452d79ca6360c72352d5842e0992969c4c11aed4b464af8a1310b538967128e70a59f165469f52cd85720f22965c1c904ed4b26462891304e905ce329885502e617fa963c4ef258b1e6c6bb52c38cae438a960cb4d257f391c95ecd831f793d3e3498f4ea577130495cc4ef1aed45868b08836a56f2e440f08b2ea56b0da459652b3972e1d345c852b1817604f2028c063002a0142957c6910d594ab62c385650b854aae20d862ca0f341e470e52a982c21082953c063002e006400a89eca54b140c951c5270a5215ac27252a18e721cbc55f529f809609a294ec04b04cd4a6e1739032a533186458b503380c640ca4a5c3e7129500b6197802c806f08c401b503f8e7640fa04bc84d012d001619780049ea31c5c7a84def8e8e37ba3e3c06302b201ba3e2c7c501221f1a4a5c3ef129500b6118802c806f213401b52098052482263bc02918ed450601e9140812f0cbc04b4005909a00127f4c03b1fd145f61b8917c9fdb29647f652578d26495a7ecc3691fb128de3b98a369ed716647b54de78d32379a641c09d190533b601e8ceca31f0e148c74faf89423eba94bc81721ad423614e908ca0e30b7c8385219839e486294ac5270b1214aa949c063002e005400c89cea523018c00b8015003227f2947c0d3017934fe0318d3ea067005c819528d83aa12dc363528b803607cc7485289910e2102943ca2507914a163258df6a507006c0715281803a04f293fcc87190549f61ee91b2a4f719346ab527981be49de1cb8350a4eb0f7441c527383f249c61c8834ca4df073c0ff526d9a7a148a935c28b0e6141261f3904921c149a64db8d98a4cf0e5c06f8f16a4cb34d469d900aa0b3205c54b4f2988ce11b416382fe9cb32aec3564e37899a17a26ffc69703761aba6e6c3fd109131fe3d3885305a22c0a583c639106d2bfe15182a908d92bae15082fe95c70e0c1a6406380c62bac82c8aff0c162b8a581c6910d9d2bee10281d295df1d0c3498dc90d5e0f4c0ea834c95bf0ddc4134adb8ea22312527ca1710a521ee3b08848814b1e3c7948dfa814309a413381cd0405019e3b0884080c738dc581806315be293c0338adb01422bfc43d888f1cb22c1c57d8aef0a0e37fa050cdcd0142029463f86869587053c2334067949e499457f882b00ce2b8c3088ac2a4cb183c5714e01851a35e63e58730959f006c09e409f87d60196321883a80c73804583806300ca2bfa031cd790ba2018c1cd80679036019a031c063071e2b3a031c0a1013e018c08f811d016e03a2700ca4f10f62bfc3028ae29af338045714047808e0dd46bc50ff942a2142723c3d71071390e07283529c7b15e42c287d29c6f293c4428aff10ea373271ac5470c5937f617d846c9b9b01945834da988063732032c06515c5334e05d862e95ef0a8c2324af390ea211256bc7390fa221241e9846495971cec6bb4ac782760f3a539c7430d5d288e4e08a171bc926561e98344810304ec31940678142027c040809480cb019457986050c16183c56f8aeb15b6293c4ca806715dd26563738cd281470c9487f4095823e047405b80fe81071ce440340658c0a182c3078adf15d62b6c0328fc515dd01960328a4e80cf028405286870c92019c4f78ce713e233f469a86050c26183c56f8ac315b6020c04a8d7b1595025656b89f11a7634d4051809f06da17b42f480bf01a612dc2668995010a07540f08ac70dea085c13140858d6220441a040838c262b0c3028adf0cd6028c05080950106020451180851c7a223444a90e316062bec3a6897310aa20e441b842307a60fbc24890cb073a46b456340678146028404f80830102021441383670c0a184c3078adf15862b6c08f811d01be034c87180ff06da0dc456b8ac70dea36a2032c0651bfa390a032c9ef19ce20945399265109a22640328acb014a0284343864910a21e2c3cd8af71c6e1b24052809f010a019c569c529217a14aa033c6c90d4a029404f808500ce1fbc569852318b213942f680df1c692b4e28184b30e5d29ce4fb89c113e2))) (q (q (ReplayFast.packedGroup 6 0x495431887c5078e1b640e94223a826456c717862b0b0e088ca05c6850d0e1204a054223a826456c1e383c31c5e007c29b84e1026601bc28f8545109212dc11194110e19088e37a9421044630c461a8c2b18322d945a3873b2819088e2118abf286a2a5c86f822303aa2084a1d941b286f2fb43258c0aa8373e1c621941b0cda27ca111c091011e0afc0e9831f08ee11f41118094a86b309c5a18c15185e2d84a06c69322f938bea15915b0786212409983c72826024421184b724aa18b432486571c5e147c26b806f283e108c7178649157e50d4a1b870d03d20afc17682590622494ca06943d104e2a4c86f8c4306da141c5d5543d93e227bc69a8ce714c63d52a1bcabf0c92108c37a8a97286e075486f943b90aa285473586b52873310c60b50df981e437c61b54378036074c15f8223063e11dc23e8eb3023950860f79420a86b30cc6138c150d2650ce42a94319aaa1ab2717c70b0e2a085c0e981d51c5e312c61a4e2fa86238bc4d88ce7189650ca717cabf1eaa506435a8c13177e300c3c78e2ea86730a48dc8c36a8632fac617860b181150ae20d942aa85f212442083fd113950b63258c02a85718b4a14c6571881509e31c8c02a84b0d341a9839701c9508e3008c08a8431b6c0e9541f986230e46158a2f183150765e98bdf17ae28bc5ec541b9806301c9158c0aa8332f945f58c9317d1504e40b9412a5334a64a0c8b150c1a2f42a0cc6010c0e2c6a94ccbe325322f32a09d4130d7650648ad84db09ba0f1c1e18133103a1c4c0e9806f04960afaa0cd4130d7619842248091103a5064380822d03a60f1c3175419803e137c2b3862ca82f2d545b194158c1e2d4236ec6bb003e137c2b3856b0c62166c1e385010dba074aa09d4130786456aa09c661103a1c3438592ab22b6135c1e3813300de50460f482bf0496074aa07cc31176630ac60c836d245550365b18c211852305c6178c3517620f9c3c68ebaa81718bc1e1884910522262a04c40700dd501e32d817d0d0d50162b584dea807022c84e860f1409500615090caa7ff20dc81887d29e0b09ac4a9802301160224782828f13ca0a5403682af0f1e152c424862d254e192439e8851142633f44e38723107220dc0aa855521954ff60998161079d4fee91c85bd112a17b49828686a3ef47dc4d753f980de14fc7b652ffa4a24bfa9fbc2e508b54fd60c080bb01fd4fce39d86931f514fc6035806d083d4fbe44a92eea7db2c0c6718826a7d7185c60753e98df2353a9f3c73d0f1a1a643668721138e26f29f2c20b27c71e7c36753a9802e4ea2515c895145541e634c9078a7c30c2c9efc43b09314f768ad8e7d0c654f6e8ad86331cfa17c29ecc7af0f6201429ebc80910060b5c15586fb06314f56037840927054b560f592d4a7a70db470f8c66a7a316f434653cf961a184c5b853cd865625729e5c1f506a94f2662a8b6ea78f0ddc7ee53c58e7a479a9e1ce4f0e7640ea9e0c3dd24ea41541dd53bf87ba3bda9dec04f04bd4eee4928f28a77308641b253b78616097a9dac0f506c94ece2a3872ea763187c30d8b12a75f0f9c23353ad88660f2a9d5c5c10d1d4d8e679884a839721049b181caa753005400c89e6a74f202c40182b706314e9647f88c8a7471e0440353a18a8e4c6a9cfc2fb1d614e7600c8015002e281218ec26704ca0acc18e539b80de4e6626e85e8a72f2efc5e48dc917854e56159831aa72733fc684539186a20d3c52d82ef08114e3e6d2811ca71b07ec92686c4a717369408d530f8cb64c3a9c4c7b1061a201a9c3c39d270b06bc08c51b18f4646c29c1c0db069d4e063028be4a6ff0244047806f027e15149bd831f26fb1dfc15f537b8ffa1fbc15f44098816102403753798ade01ba9bbc62f0c5a04cc29f806ea2130f9c4ac8a07142a46f42338c651b620a8c91a814f22114dd62028f06a6e70e049265371961a0de45b54fd78d1e3f5c3424cef99de29da9b7c2af05214db60f686c2a6d71e6c72e8ddea6d32fac3c88be6a6cf07ac1a65365908a21049b1c777227d4d8650a8a13138e25841da8720a6bf0134291535d850e005a830c42720c14d6e11182150e254d665738848a6af1fec3445355879e060c09f535387f60fe4037535190924d3e203934d880a01ba9a5c8451082101c5735349869a385c1a95347911248fa658c6931b921d0c6585345966e4d0e1bb8ba295ef0aa457b5341827e01bc0c18405267f09fc1e4533d904e33a4729533b86ce0d447c353398f5e1ec400a53378e5e1cd417187af2181496e06985ec80c7018c92d524380c6490a926c0632499494e0319252a47f018c91f524f80c6493a6dbc0631b6d003e031800ea24b018c892513f80c644fa573c06315cd297e0318a5ea2af018c8ab4f0980c63c22018c06300613a360318e8c9fb7018c7ed445780c6115a802c06320093f2e0318fca9ee7018c7b94f9380c63e4a7b7c0631edd3dfe0318f7e9edb018c7b6401780c6005a00ac0630029006603180188f03018c3c04d5b80c6356a785c0631e1539ee0318e7a9a67018c6994fe580c63f926d0c0631b4133ce0318cf28ef3018c3bc4cad80c632b265cc06319710136031804c809f018c027406f80c601ba646c063191931be0318c6e991f018c647533583c632fc154833ca6671bb43da84fd0dc14cc60af914ca3470c8c1b691a28247) (ReplayFast.packedGroup 6 0x62c0c18630a977006c09e8632a97300145cd8b2f172251b45ca54b7a94e52d685f8b9d17222e4c2838b96a967520c07081ef00dd52c60ac813ca95f42fca56cb8729572e2c3048b8ea95304242f654a7a17e2e6aa52cc4b178e2fb43048c0aa94742fc5cc54a199ce47ca148c1eb03a5088e1488223011e006c8ad949f827a05642f64d6586463592a4ecabf24ea2cbc80c8b90a9332d745aa8b5f1e762d4236ec1d3103e08b2148c2230122023c00f86dd0d760a4429b85870b221f5ca4c84592937310434284810d0d526662088610d09525e59f8b9317563f0c5ae5493869a0d4c1c19304a91f523ca4a8605166e2fbc5f38be929262e8aa4acc21168a2ec46148c3529270bec3c694918e7a3ac2a47c16d185d523608d811d02ba03a2a45c6990d9d51ee5ec85c517d540be5eb869917a90a4636e86bb04460244047801f003631ac22e8459205e1f5c1c4806b00da04f431886570b321cbc14881d306ba4a2403586fd0dfe369400d947b069a03a408d90bf29132e1c5c58611161d521e5eb936b17a940be1119429205d52166798848a9071024a40c37f069951fe5c585c5171140be047801f003618c409e806b02ae40baa3ecc3918564dac611547ba7e211cc08e928aa05f137c28d8687188137a68178c0c8dbb088c048808f003e006c272841b00d604f46f4845d10361b72a3cc6ad106e509ea138bd28dbb088c047841b0036007c272806b027a1b72a05c84908ea21026f4c6610c611b76a14863084470244111915b078e1b7435d86fb0dc6502a36ec223003e108c25b86dd0e061bac270806d0ace15ac92a8c6b0c5a19246f481d5103651c65c1947128ef50fca3ace6b1c1a1ac4a064de98c5a1bac2cc86570c924954382870322b60f0c42484231bd210cc79b8b81149e51cea379471942a2152a37ce6b1c1a51a4a064de98dd650fc38287030122108c18c8809105e0d345278855142a39ac706940d28d22f245f78c2b1bd2308aa34d43f1a8150366098be518222efc9bfc4ef1bcd35063588f5116be07845a04a4f97962fc43048c0e8dbb1b748ad83c31092088c21184b7149e4dfc2c8865724aa437c6a087070dde312ca324d418dba456c1e1884926fe164492a8223149e195c86f858b0b321924211946f086611dc42a8a15116e50340ea8d41152e45347c44f4f9852305c7a78c34a81b495425b940d28d111de23d8477101151be4248091003e12dca1d806d09c21bb4a34546b872645326a0cc29182e30d45f68c0b14e635546a0537f84461b748ad83c31092293c09983c7003e006c21184b70c5a14dc2a2858709c201bc376870728d61a1444a937f03aa07bca26d43f063e51947c6943f289951b63a1917ca8d712dca34c849084617b4a348433104551a686f943f28ca519c7c68a931886209c4f888b71a6a1ac401481e114fa2b145989109168d519e06f8a96a8cb30a460b8c21186a47cc6aa8f50a8bf328c7aa544d904e27c44f78d3519ce1ac4a158852a16742cc614542b98261e6c6084a4fa2b604cc047801f0cc231ac29b858709c2147c3838a4f282721f43424a4f889201bc21c81b50bda385c04a911503de494a36ec223003e1b7438186f709c51b76a1482232856517c00f86f909be159c92a856b0dc61aec21186310dba0f1c3c587e503a61a141039463149e2704a269412a8c730dca30d3eb17bd517e37c86610f721b72a2ec685188151465f7860b18190c7e18f8c38a8770c6444d880886bf074c1af8822a8273014610861717a90c7e61b8b4918363d7c8be8b6684470244111915b078e206418f86bb0db31bfca1e431f84461b6440c915b0786212409983c72826006c25b94510c92164432b925528b6147c38484d70bda01bc18f81d510362e045be8abf170650ec531545ba8ae5122a2cc39926cd5126a248bc8a8af50fc55f92c5288a298c50a8e6b1c1a1ab4609945597ca304479d8bbea8a70e641a65445981e2f2c6168c251eaa40e474b52c5957e30cc60f8c27182a2faca2292c4a8a3088c36c881922b60f0c4248133078e504c048808f003e006c25b862d0a5a14dc2a284e100de147c38485ed063e07540f780e3103620a422d8b811b5e51445be943f157e2e0c5318a15142639ac4e386b518261e3c38f54519c5e514461c8bef0c963032a28cb83289f506c283942da85a2f92a0dcc050c962f9a717cc3317d6192c604431f8122023c15f831f08ee11f42198f37012a038a36cc2232826007c71786fd0d76137c36c806b0cae506aa26cddf0da62f0c2778be8a897441c5f8541b8dfa1bfc6d2941aa8932fbc3048c0ca88f30cc60f936b184d511660f84ef1789441e8838bcaa87b206c11681d29c5f088ca09801f096e139420d84e300d601b42b5851f0a2a1bc4384943d1c5d510e6188c3917de30ac60c8c0d0e761ab4a20cd55250950fe7408c130d323042a1ec6570c924954211941b03aa08146af881b17022afc85788552877285473586b516ed506e00d92990122023c40d845b1d663cdc1d080e90235502e0e9835f04594fde53190afa15e2fc2111d413011e088c35d940b22b6136c26e83c7078604cc0e9806f0db64d6c9fb82bf06221c4aa05d429281550465f78bdd0c0e2c9aa06c6330db60f1c0e9540b8446504c36c851b28163102717d2550f8a166a36cc6bb2826007c26f86dd0ace)) (q (ReplayFast.packedGroup 6 0x285473594190c0a448a23bc649101220a444d868108ea11dc37794c716de3d3e302861b177111de1b38da5012a345c6888bb088eb5304a808855142a22dc4138f4e85cb106ca5e94fb044612dc172847708ea1164a8d94fd1d222a2ca89862d0c921664a5a94ff121e4a24211941d27e61bd4a5853f38846322485f880f10222e545c893f3172d53fe23d846f109552d644594ff08e2212a23ac41b297a31ac54584750c6111de20d94bd29f612dca8c845d08b2546ca7e8e91151618b432b942907121c0c378870908ee4e44a5a551b883618caa8cc41b18d6545e5458632aa2b185c5c74a8b8032005454584e488ef3064615869328850b96172940b08ed544e446884b2a2311cc34754ff9116202223bc41b0c5a0b9423a8455103611daa61d21f109111de046841b05ca18b423a84550c920b6c174809129f6108c25b8477283a2084a58d43f1913527442a8a151cd650643028c1718523224617549d97e2181461b4865983630b46498c3288ef2024444866688eb219442042e5811a106c111863329fa18b43248423096e11d4435847708760b9437894e685cb0234a7e851f0c920b6c172809129f6108c25b866708f2527438694c303aa097aa4ec08d29fa1bd425b941f08763a442118a5b1706215450a8a131cd622dc67e8f89293a2d8a23cc47b08f13a4605c94b088ef106c316886b011a024423b881b08a911de22a841b0c6653f428f862d29f62264333868f02ae06c409e92b101720d5c08d4475811a53f428f82db05d253ec21184b71012219437687070e0650fca638e910876533423a8477063e42fca5c8b4c9d23108c43294c70c9253fca2f889b298a215434081d5142a22dc41383672a22047452d80b91d21544605d80f92962047a23cc4790d1d543e60c8c2b191230c2a86cabf1071542e2838c2eaa132f7430b8c0caa0f2f74a82c60517dd540e5e1861b17ad54067aa8c38a9ff531ca1f8f8d063e209c4f889ef1a6a34ec6738853285651a45cd8b65176628ec5a354fd89c6139c00e8a8aa9f7146c2b584e6a997185c6014477a87e108c25b87110a3611dc1a681d529962ddaa7cc56b101150869c08bd2a80f18145eb4d5580d601b420e4afb8a2a12bc271422384464c0c00b94071aaa534457d4d558d7653aa57dd40704462bec981801708964f741e188491cfa18b43248133088a10d416d82e105d2108c25b8d5510325084a26d43f289a1c14a7c8c19187230ac61888550e7650c2a7ccabf293e215450a8a131cd633f4356883929eb2ea41f38b5aa93f306c5b38c33176a3d5462d8c66a89b2e045c1885516ee28547359468a843206400f88292542516438784d700de4c1e0f782bea5431c0c404856b09c13556a038afb27ba0f0c42482231cfa18b432481332606005c222844b086a0b6c1708423096e3554a638d111af6539c95084b709ae1c1c037930728994a8625b8c49298d344668894f5187134469b894e1298227bc6888f549aab501c1118afb2606005c22593dd0786212473e862d0c9204cc22282e1084612dca7581d52542135c37686f500de2e0ca10949f10aa3e2c6aa52a1a80e088c57d9303002e53ac22593dd0786212473e862d0c92111421a82e9003e108c25b84e100da53e40ea8715170607aca4f885516964a8450a8a131cd633f435a8c65175153e60ea864908461bbc10285ed01be43eca7bcd5528be53d668a94e09aab305c61b8c2910aa3554539540784464c0ca038016a9e7183c5f754f185f62ea2a77c625165151d6a1f94ed10aa51d450a54ed9796183c5f854df957e537c60c549f983230ac5178c30a80f53440468afb0036527c9ee4afb8446007ca038afb0d76322ca7580170272062c3188e7d0a7e0a2c26f87310dce1be43e554eb85ca536e14281d29917112c226801695f7501c111801f084612dc272841b09c601ac03692550a3e18b40c580171a7e0a1421a844b088a536c64587090e0653a46af8afaa9d31924a73d43f17062ddc42a8a151cd61ab455f94df98561cec6184c8b8316005c222844b086a0a1469f864924aa006c2118c8b1abe03a40e981d5040a094c38380ff023650745c194df29c253965f694e38c0e2c92a70d371104d537ea1f89f113de34d467386b128562162a6ec849078618ca645d2550c92108ca638c8b0e0e50745c18855142a39ac30294189917108c92a8c8b2989517e61c945f2975536e14286490dda1bc437a941d03a60754a6d8855142a39aca0c8605185e305c5a28c29207e2ec2a6dcc1b185a30dc34994caa94350fc5bb86b129b626c461594a11845536e35889b119ce536ca6c8b3ea9b7141c8f98c26a9b3307c60e903f1755533e44c8684a97f2cdc56f8ba2a9772d2456f8bb4a80f088ca5f851b299e1aec37e94bb1cfa534400b94071881535e85f8f891731534e5cc8b890c3e2c3aa68c2e905c21cc2a5dd4bb29a6062ca6854d58cb23102a69c631025a534600b8d3f05c2074aa67c01f09ca106c03594ba9d772d2461c8c1b184a2e746168bb518660bec3c683d71d75530ea1f94c72996530aa66c8951011532e32486b11362339c42a94c9a6522f7aa63d465186d5316a1f864929861ac44d889b719ce27dc42a8b49176a2b7c61b54c397a62f9460d860528c953064d889b719ce27dc42a8827186d52fe00f84df00d6159ca5dd4bb297b) (q (ReplayFast.packedGroup 6 0x30fa23cd54d04460b9443093032ad611e400a847722b511e6aa6822305ca2184981957108ba1164ab9851f0a36133404580411e8a4e7423c881b213a184c6cd89d4aae74464319813d00d24c6aab8c22305ca2184981886b2ad555be00a8a9eaad711dc317554da9a20b92a8bc8932a21542e5cc8c3717622d8c7de832321162852350cb9d16ce209c19186a0a9ef305c61b8c352a163082430c41b297a2184a268f6b0c59513620d95169d6701b498d486185d21cba0cdc84907861014203819b00dd0b9611182e50d762184aa694f71d66135426d93dd0276278c90894029d67088c17286bb10c25534a7b956b0dfe1bf46d295510102513440d845b1e6e27d400c95650c66195c7598edf105a046c94c556d9c1e47ca716c2fb0f1a1cf4716556b84460b9435d88612a9a53dcab295552aa63442ab2cc972a4e18b2aa6c09105c20b6c73e80810c6602241e1813309a65532aaac0150b220202a05d555140934464f489ff0c0a2812430cd11281653dca7f8860a77f2e646148c35185e4efc5b1545b8cae5292961c4091c3138268f98b9306460f74288927490c3218468894f705ca1aec21192c308ba024473e945b0dee1bfc31981211d223824ab295699696559e04b8b68aacb2e7461c8b672a6a558619193c0a8b72184a7b92c308ba024473e8d1105ca1aec211862d0c6619247488e0928b65584ab186e91045558e7c4953caac327c44f78cfd19ce2154a2ecb9d28ba30e2a2dc6490df61b8c5c1945b1f162152aafcbc717da1844592549b86aa3a4431952c390c23444a7b82e50d76088c211843b10362084a4d955f0e02136437c94832585526ea4d862caabf54e4aaecc410cae006400a955ba73a556630289fea587310432b92c32752025c98b5557940a27a4aaac60f13c5554ea1480189df33d3c77c549b9cfa161ca4d5543aa862f7a017c47b005d55462b384b109bd55065c98791172d54f65cc8c37012e2d8aa2ecc2d18664efc5b34861a9ee53fc40b886b10c218b473e858728b93446a7b82e50d76108c688845508b2024473e953d0c92550442088490c660f4c0ad81211d2204f400e882906ae0d442f68e9928a6137c42a8701142a284c45b89411d42553e5cc8b6306460eeaaa0d4f71a2211640488e7d04460b6c170845505ca1aecaa084d509ba0224aa883570c660d44098954eaaa3036406b954f8832553615f806eaa8353dc6888459012239f422a82e50d76108c40d882106ae18cc0908e9106a2514ca3a954128b5552e5cd8c39012e2d92aa4cb8b012e2d52aa3cbef0c062f22aa2cbc30c062fa2aa1cbcb0c062fc2aa0cf8d0e02505c7a7836d174154fe32494c91e9e2e245d08ff3166954f6a7b8d1108b20244a9dce7d0c5954e661b8c29178e2fb461091f309de54de7078de6aa6b30b439e8c329a2321ac6885533979a2edc3088b14aa6327fc4f58601140954be5c5952d8c262c3aa95cba3173e2eac79d8baea9ef023c73e94bca8eb514ca2d882713e227bc45b894119ce214c6c392fb28e228e45448ad122122e6aa38c32307aa0eeaa2dcbdb173230a45f68c2116c60c8c2e28f918d323e448f95453a93a2f7aa19d0bf1739336666c8a389b0f2eb48f98baa9a23207c317862d030639f4048845285cb088c21184b705ca4c0ca2993dd02760f0c09988492a4e18b43248d11086a10e4a19945b0cae4ea400c92a713ca26bc40c8f51252626c43cd8d86a8b7192425b86671e8a16642c584cd09a201bc40c8829134a516aa19c649096e50cca944d1185ca514c11193dd0276549c31686490786212409983c72606108c25b952b2a5a116c16d8089099a134403782bf1a2220640ea94709a23075432494751a221c540fa8b4b27e611d2688c6490dde3442a3ad475298d34460ea82011af63444a7b8c34aa5b21ac316552b8c92108c25b8445089254aca19c65727520064a19552b903654a67a284cd2949549e73e84b1011554965f88bcb0c1e30daa22cc39288a30caa91c10f0bd94ade95b8b4caa432854a8fce6b1c1a1ab4a06551d88ee18c297dd2fb16b9546e60b8c29186a2f1c5f68c21258f1d0c9635433a54e26bc4f286930e8650caa8ccc1b18722fc45e58f5f25723092a89c621180553fe23b93dca9d330aca73c79b184553765df8be50c222c72a62cb9517222e649158b96a96b0e5c1a754738a3615ac2df545385ca4f740c184779d2217b2172c2e50836537423b82e50446108c25b9453296a51cc9558649298a2064a7354c5903652d2a60c61517c551ce11182e508ee52d4a29841b297a53ec21184b70e061c1437584e309ce0064036862d0b3207fc324882910120c642198f37170251cc5c154b5883652f4a5a92ab285248daa5ad453083652f421184b7086652d4316864928524ea400c801513ca26bc5178020a96b12dc95586492852006400a9291213a138c383847506ee4302a58c9ff28ef27a4302939ca8a7106ca5e944d889231ac91b447785ca106ca5e822308460ba421a844b05c20b6c22286330c5a04ec1e181330112212423b53f398a62dfa644c617186d11dea7d84b708ee132c03782bf03aa4fcc64486f129d132263248c88a7e71c0c3768707298911de3248477191220649f9870f289a2154a298a1503aa51da9f9cc2d186654045f88c25179626c46618f3a991350745c18c8910aa) (ReplayFast.packedGroup 6 0x14fc20d85ed2c36217c40482d725b5586e317956b0f8e02e4b0cd037010d585e6bd8a96ac2b3a441a95611abf2582e32c94a4ac0b3a145a555fd87260472535ca6b1ba657eeaf48c412bbf4f742f68f41830a3a42691c0b90bd929aeaef819b096e57a43248a6b0cb63d0428f851b0dda1c1c6918b7f170652e4b078367012a06bc7b18b81142a358e73595fc9a4712dc32d86572bf619246918c17185230d46108f510f36358a691c65b29fe12dc32d86572bf639f4272863300da01ac3248f5725623a44af6801b03fe581444a830f10121e2c94d88511a460d92b02cd5508eb11d41b383551f19348e50a83671a4511d623a88272be657944f889ef1a6a339c7a894e710a157eea1f93a92a0226dc5048c39185a30dc60d831f28be37241bf8895061e3b027a0d5e914d63d0427154d7962e183c58954b9ac0a209a7a0c6571cfa196c23b863294d757a4aef819b096e529428f851b0dda1c1c535960f1e8258146bd94d69e8312dcb0784e5083601ac3198b7f2c0a3d5c958882701720d9c08d4a6ba87e192425b961121be3d045358d7b2bf53d067a08b992bea0dfc85f4f41a87e52e4b054a6ba1be57ec5358f451e820d940e6835101c23d5c9ee560b86ce11d441389f113de34d4673885128564bec1bf960b2be5584e9588632ac2350fc272841b0c6601ac0368f572562061400d866701221664114943b06ca0dfcafd90deac1f2dfcb02960d9ef6209ab05c79b1ea2308ab04cc0b164a18645ed5607a7e62d2ab02c9f11a6a57f45c05603a17e2e64b00cb870c422e3a8dbc11f14d646dc08d55ff8a361a12afecb7716f63ddc7a655fb952642fca5c8b98aa3b18c434381792a3957965c8842717514fee6bd862d2bca4feaafcd1190c5957de5cd8427176557d65cc8bb1084e531aaf9cb95084e2eb2af5c1e116c9577eaef851b282657aaaf8c30f101157be330866329b157b600a813ca8271964a0955ebabd2198ca7f8c40abd34aacaf3c62d2ad657960478e7cabc7384c74155e197ae185c60355df903a4464270871100d615ac3198c6b002218b409e80150f760c34ac1c85f10113a3eac1883b1ce23a3aaedd5db0f221e3c60e55dd983e2f145f58d6f184d576e60f879b184d576632b859aabaf50fc5038a091cd6272c3568c13182a3d6460855d58dee1c0c27055d38c062fb28ddc445237557463028bdcab9f2f4c5f28605182d573630b8b3a9c83306c6198e411871572e37d870709c141168228be4ab93208438655c78e6a1cc42a2878b10a64ea2ae2c4db2949570e7198f3a9e3319843e08f18a3974e748e58e78ab83534414195bf8e621cd4adec5450f9556ee8f38c34ab732dec39e8b7ca3cf30a45a28c21185e2ec45b1873d0f1a479aadbc6052a9156d6ac8953d2b671814ad8d54917e156be6f28b8aa0ab561c82a8e3aab5b2e6471d8b62ab57221c6d055a996922d9c2978b28ab4f2f6c5e38615181555ce04495729d5b2f5c7568bdeab4b180c5a855a386a60d341c180e4ab432f6cacfcbed2b3b180c5e3559b87260d32756d1f317a93a5e6148c3518162f1c6108c2f277e3ab474b5599a9322d82acbcc2b17922fbc6118f3b18615656204834cab27074c044559197122f7c04b8b52ab1f187c3028b16ab1b0f5c5d852ef91024bbaac5d4e517b556261c18350a0ab41541dc558787ba0f5c5a75585817a021aac1cb911a122ea2ac0c8b7104e2dfaabfc409069d55f6204925eaaf7537c41b8a071cd655be3568b76a9b33a0ca5ec0191c27005cab74869903a50fa111d4df044511e659f94d918210b965ee8bef0c0a30d2111cd3519fa20dca87419b84460b9423c819b0d76534470984d52606136c26e8869297a555404589e32aee1bdc37285c10f961cc4141806f1052199caa6cd1d0bd952f643494d1192e4ddc317808b05060f0c39882bf0fd21b5c3e5486990d621a2a3bc5670e69384e172819b29a211e411194770316555470986fd099e3442709d477031611e4172819b29a25554a5e82232aa21cbc2cc801913c6384cabb547785ca066ca6886bb08f2088c71a8c970c5a4bcca3b54bd90d611e422682e50336534435d82231c6a325c316947793fe022c29f87d728ed3dae9288352833711e40cd957b1ed64c0c23c94bd2a9a55541728223084655f428f84cd135e022c4f389ed140a199cabf87030de200842839292aaff279c020808b0c92427442a8a15116e209c309836713aa35ec08e90e3035e0db4948557da23218cc1e38734aaf74c0c23c94bd2a9a11243309236aaf32fc4abac613165152f6981847905ca088c71a8c9726ee18bc316828307864464424851b297a1cc4044808b2ae2427454f86870d0a12043f28898a97b0b9423c8869a6ee0a0c43487309ed711e41728223083652f4040862d1ed61cbc43685990032138c0458d112ae31c0c37887ca9ed70ba462c808888f311e4ab884d50446136c98182e529a255ac7b5801513c655d422e881b2aef0054a015575aae24c0c172847929a2088c26a84db2ad63dac00a89e30cb228143048e789c271bdc709557185ca11e4a6882232ae2062c7b580191b361bf40c5801500323442ab9c0152aba4272ab8c2e508f253441118e351b361bf49798d111d673cc400a4d9baaa23acc26f48619c6a27fc35d862d0c5e14fcaa8813d0fae146c0ab89e90d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc4a85806f2cba57b2a85c069026253c6044828ca0ff06a408b486198da066c43787c3002a005c4304e399c7218b278cd5511b3659cc00b4a8b8cc255ca3f4d3a503c91456a788b3c830b14543f48185011e327c73e853f22322124679851b10822a2c44e865b20fe18ba545c515030a327c20d85ed1082023c73e853f0cc62174b0d41858a2a1fa454595fb1e3254bc424956b1b6e0f4c32486570bda02fcb1381610a7e4464037913f0a3e0ad415c82af030a1c34990878b2536097c1b3950b1a6e1a820c2c5152a5e212454595fb2ad617b4b13853f227e195c1e981852cd2005400b931721c642748608e57135d54be54584e5083601ac03686332c3e04f27b0d58b1ec227bca704f6199ce54bc7b09578abf72a2c28a87e92bf61c2cb1184d7108255aca42885f113902de05b8040abf72a2c78f96532ad620743334a8b8a2a1fa40cd95e92bf6196432b8e7d0c66589caef84e5151659ec035806d0e1a4ac44208849111a208c20b8381277159ee27284e300d601b428f86f5027a4ac400d8841109220844468681082e045cb37c3ad14b558465c18b7716f628bc5be53d98cb65942720c13d26ba166431845158a2a390432d95f90c5e146c83f4e418fd2584428a8f1903364f6432486572cde1c2c386851f0a363902b3ccb552ceb184c5854e41a19212dcb39841b219259cc29f94f70bda58ac3c582e705ba3904413836704be59d403781e9011202dcb3bc365104559d60ae81610d1e124444c562bace614fcb21873104fa58aab39c72f05c61cd2b37d6110a2a4f6432b87e92ca6061438a84d72cd2005400b882113e959a63df96430e6209f4b2ad62b0bd94f66316956b08354aae1b98b0c9e331964afc862d0c5e146c20d868702f255aa28ad6110fd259540c2870b2556145478c966f011e02343e596691e8a4f642f6566989ae40dc03796690bd959be3f496112caa061495585151e923c9c333566da16e2de2720c9f113de34d467388511c8147de0f4825ea19300548fb4e419836432472051f7a54e4a4c00b91f72751588613e966b0111380600b8e009e33139420d806b00da588228ad6112caa06143f4870b0a2a4aac28d8f19096e3104b36966eace3005c54f566f8cc62e6460b8e83186a308461787c30d221d34b2186ad0bda27a44db80d9141249d45b1566d8fd25844b2a81850e16145428d8f192556198c62084d70bda59a40378a9724b62a7c9ae81e9002e59ae10981d29cdb0054736566981ba2a5ab33d643011139b69539293002e26bc7368020accb07a40e95663811a1f2cb1c56618c5a15142f6956b2c36597e04687caacbb1f0cb2dc27d0e61596609b8086acaf1d3493a52abac2218bc3169655030a1fa438592ab09ae147c2f6956b2c361f1c05c817903021cb404381e903a6093408e8a96830b1bd478f911909c257e4397863300d61efc0c295ecacab58443f487150e1a594c26b84b72caa2074b2b85ed01b2038436b8f45206e01bab2bd54b217e54f45c88b2f256e2d3495986b506e249a2b2ad6110fd21c54386965309ae17b436b961aaca73c7c272841b00da1cd464f935d26355946318868702f204f2b16cc5b24e958463f4819b2c5a579cb08564f83ea0d32b26c50716f959262838baeac7b49d45ac5611ac22139427194fb083601ac37a862d0c66327c9588c410cae57b4411918f043222647eb838b06c95846b088a6aac5b1fa4b1695e7abbe579ab1ac5931cf958b638684b709ca106c035806d0c5a18ccb138f57003620840ff8b7f267652e2b14c35106a6355424284830d1d5846af393dd0bda198c7484a6b8836535431647e9ac7a29acb1287e900ce1de442487e52c5a135c2f6913f02c2105c1579320a7b3034c54b47e9ac52584453584b727b2327c29f841b2232572c37696350fd21cb4b2596312c9217b2b25c1a72465592607080d9081201bc9838086ac6b29ac9ec8c9f22321bb429f95cb0836584425b96390c5e17b432d963101c20364b1a5631a17e2e645c88b2f256e2d345c983712c614f66b1e93d8ac8f2e7461c8b67289b0f741df53d9ac2229ac0cd96470f161ec499c87af25364f6400b93a913d25134ab586491a6e0d9c1b29236ac8f29acb12851b2c525844b1684d72c8b1cc42f696270a8a590cb15827d05560ab400a9317299a42fca4189f4ac874d743985641831202f2b1fcaa7101158a6b14963dab961c1c2b384e32c77589c2f65619993e14fc04696390c5e062432d80bd2c3250eab1cc12d026e58d6b0c806eac5b106c3975629ac2229acb1286ed2c46135c2f6962d2c521e2c3f296350c92196cb0b90bf17322e74b1bcf8d1a6d58d6aff9617217e2e645c58b8f173a3e343258d36ac672ed45d18de5174d58a625b961b0c92196cb1490bf17322e4495b8b931f1a58c6413962f9946337ab16ca6b2c4a5844b1185ed2c4e151426b956b0c9258b43d893392752430498b909d1fe64a42b16c7312c524d74b15827d2c3a4a9ab15c06f051a035c044562981c20364037903713ce27f44d689ab1fe627a2b13c62d1e8218cab12d1190e221eac397562389ca106c035806d0c5a58863198f572c3f006c98d561d802a430498b909d21c626bcac38e56ac2329ac3d6819b18da584428d961d10fe21bc4d288090cc60c3c398801705195876b0887070a3629ac3d6872f0e62) (ReplayFast.packedGroup 6 0x74c1e98207291e521a901d3050d11443661b8bdf0c362f2a2cdc64928a6576c69b9495185d092e0c2819b0d7621845558dc52926443437494ff049514065ca8ddf1725092e28087c52aa2137c035856b0b36584c1c2856b2aa2463c901824b20665764b13889723b64fc4249459b80d65494aed85010f8a3554ad994172c565a3c32486310b364ac4b45568f9a6e0db48a8d15117455a2e31686330c9257b469b821906ce0d92b34cb97012e2d82a00c73d1dee39243c787d50fa605542ad9400ab1b2e5404b8b5ea21b524c88640bb81760102a49c8611b8a061435d819b0a36136c38084d92926520cada549391323104342868f0cae56d4a49815f1fae5624083838301a20d94021821f20655256a4a8b992b1a30d2b15cb992c5654e2b2acb9b171e18e45c45645973258ae2138bb0ab5f2e4c2138baa9b8b2aac6e2551583125452ab1d437186d54560c08630a0df41bc5ef5403acda21426e2c08f1cfa327a6bcd0bf2a292aae43081850d76066c55586fb1af2137464a8dc52806558cb1587312c8656bc317965528e63254b159644acab2254b2a562b8f6248daab1d403030a35e44308aab0df61be4b154dc5830a35e464a84dd10c22aac37d86f90d76066ca01966928e64b0ca418dc50e62590cad786670c5d4b0eab1889b258559a664a962b112a520c6e287312c8656bc3179655acaa269415783150cfe125a6e2c78b0f624ce400b931727524a9c86090e313d20c8c1b883dd005a404c6e2562b992a558cb2185ed2c56591e00a9633aaee278aad7d50b1ee609f4af655638f161ec499c9291262e4ea4860909d1ca654be1bb8d26a80706146bc84dd15561be483894a4a5874f5c39851dfac66394cad78b8ea0e3196c317963902f21f94700c7e70d1535e60c28aab0df255446cd872f0e6a1ebc64f935c955721840c286bb1af2380483886e70dd23c7cb4784dd0b825a7c55591df0dae199c3989643258618ba8efc66b1e3e1704b4f85d10dae1cc4b21826b23be5814ab1954b2a7a27c47c38cfd1a762504a9794032d4259a498b5403ac0a2c145ce8b672c8e0f7471d81492d154b0ea85806f2d2e57b28efd2c30112500c4f14aab830a1aec4308d791c0241c43748f1f03361b9cb4784dd0b825a7c8ef88970dae0234b1c8aaaa3bf3c7c2e091dead43025c5a5569fa692558c4f78ce72d3e533c3249688ad3f42fc5b4569d8cb618c40bc868aad3747d412c8496ad3342ec0374c958a8a3252b4bc27d2c030c1c15f4aab9556125c0bf862ea77b4d74ac9507190c2208c700cd7910c2061435d819b20e220843898e412c020e1426e93bd112e47d4249830b062201bc469819f22b638029dec7132cfa5a1c9de969526b64d740e956958082010c9015601ac0241c4a5250418a8a4102b48c21906ca02ec0208f712c855a365b3836d1769412e8258baeacc7598c74856019042218444c9071030a066c72084dd2cfa5a1c2e09600ad0b4a4498b8fbd275158062f6868f260a0444069810706ca4d6c02155b387020d32838cd7910c2061435d851b09b61c0426c9071290654f438084d90d76520c26d95b2a0e3310444c868f0d0a196ca4995b49af321840c28d792d0a41c437386e91e3e5a34b4784dd081242fcb00953cad1f554464f8f18ad1b3c7cb4784dd08121704ab189ef19ce5a4431786492d1a17b2b49c2b5083d5a4678f815b083e0abc39887bf23be57b2b47c4df1e3215ac8ef568d82c2107c15787310f1621445c1568b907220ec2b190cb0eaa2df2720d55109be366c39787352ce601ac00d8e41011e1f2aad9d5b32b215a160c28d55083241c4373968509bd5a267b18b82ad0b1b5c39882af2d0701bca78c0e10bd941c66bc8861104535e64108d7910c2061435d819b2d065a2438983852d0a4fc483894f10a8a1cbc7a4862ca0e3023c04696630f9618bc3988189055e41c41b2568989b61c0426c84092b2242fca8a953cad0735e443081850d765a0c389968527e259f4b4394f1a9e24ef61c280150432463c18580f327795a1eb3e865b2cc618bab42c40923b6159cb13568390c235e40c284db0e02136420495912a7a1c0426c84092b655a064d5809713c159f62a286570c5953c6ac9935d055e53c2ac9c7312536564c3e551df8cb6477a6bcc8210832355443081850d7659f4b1184df0e26476cb13816101b2151420e82af2c4235e2b3ec4191aaa218444c81850d7659f426f871323b6589c0b080df0a8a17047eb567d88321aec0cd851b2bfe1a3c32d865702be10747eb82af2b120e0c398810725360d92430c18510c2481cb3e567f8c5e18cc3308e7cacfb588ca52567b8772594e0b78126ac47136c62042a38fb20a8c3e9558bab1626d6ac789b49bfb2eac6fe8b3eac3f0efc1dd82cd04ed54ee096806e90c3218433181852ae654ec40e808d011e1aec008862f0ace05e409b9639010e1cb442e86dd0e02170434594a4ac3713bc369553b8cc6023ca9d55738cc6023c008862f0ace39f43d6963890c32184ab986592ad557ee00a81312cba01baae2c3e7170955ce0c295c510c154be66b8a30a65b4cb462f48d382b6234a430cc410cb2061435d881d0c5a18bcaa88e910a3e146c38086f92bfe1a1c440815703624ac408d881f10c20e9c1a983d3291e2dba90ac161242921866368f1909b218bc430885d2c86)) (q (ReplayFast.packedGroup 6 0x7540ff81cf0e6a50fc75d8b81294255ec7529654a72302bc78c84e30de21c2438184e500d6106ca7d96ab03364f643848395112657fcb1386332722006c7ab53d988361394036806b1aaa0c84b5681ff039e073400d873527b259443e2865705d643229e2cb7d165a3f0c5b54f199e3202bc883c82910813c66b5784dd015e1bf437f86f72d563c649e295e7103652bc64a85c111261a3c0d795b1220e559cb528b50a78b3c64b5784dd015e1bf437f86e50dee1aecb5594ad29fe2e045c196a127895a06b1393dd1cfa598e0478e90a9ff206c05753c5965e2e4c5ce8b97169a2e145ca8791278952b664a85ed1036170441494ff169652b4acac097170553fe64a96870d1e05740d880d3277a5a044f34f19ad5e137405786bb1e320e54aca4f19ad5e02bc37286f72d563c647158c9f29fd38aeb398c951c553c6605796ab0d761bdc37286fd2d5e1374b318f191cf9598e2a285c1105220b42f68d7b069a0384b31841d1fae18bc1578f490e615abe05786bb2d561f5c37e95510dfe1bdc35d96af2ad21bf4aa886bb072a5ac6b138350ad5f1bfc37b8d552d5a55a640d956917055ab6b138352ad57205c05756a9a23258eab53cc11167e2eac51d8b5c8c47188c58b56a58c222c2ab48cb9f17461844588562b971e2e243008b8aa983276c3ea4f2d9e5a2ee4a608bccac2730c431c8c08abfb0d4c1a6839b01c935e66bc9590ab3722ec7e1553f93d618844f152bda57a3422a69cd091b06394aa51c3550726562a9c9d39325dd525e8bf8b88a5df209c1bb8184a00318145d14aab9076561c5a68db117092186ac395c51699103e40f8b7e84974bbcac5418591ee2cda057c18510c2092c4208849015e103c37186e915562274a42840d0ace528ca1990bf2cd256345978b4d0f1e0dc47a1cdd71a6d2aae0c2840f0dd21b8c430824b1082212455583d3111a400426e8821227e39047a18b7ea0031ba4aa88d9b2a7e18b2207c861015e0614125884110922aac1e9840f173230a46108c370f36525c60594d309ba4f7489f8cf302422d8c5d883232001534e5e3861517b5525e61b888d2c553c6604794fe881f21840c2824b1092103c78c5001884e40047295013972a2e1c5c989f70f361a644e08d6d17153c6655594a4881f21840578185049621044248aab1112223438995e70d76554426f8e991892589c8ed40af815e103c6cdc82116fd103e0578f1f030a1ba43718861049621044248aab1b362274a42840d081e1044242856709ba4c6c78c90bf00365454074938b29a5366e42483d3108222346cd84dd227e39044108f439f1a59a441389fb11762da404b8b4f1656109c9e34e4190422e0a6cdcf1f2aa2137c6cd8f1900d615ac00d93d885333a9c5b440af830a2184125884915560f4c35d819b1e8608c437d8e4109ba44fc6799013156a2e645e38c21186e30bc5b18bb117da1e44191842709de394c50a8a131266264c70689411ada553c1dc880f024218bc32485ff0bda02bc05f834305322282809d4ed202641865c3860f1715404e420884919e62274b43913f07a6208ca4b8b5d175656bc191836d20c2404c1358a151cb61cc2a4bcc95292e209c51e83670bda0374069949b2c4201baa4bccf3227e325411883d313e227dc4f78d3b1382339c7b986490c5e487c0ad95ed2d22029c037827d06ce0a54990878b1ca62e8c5468b9f169e35b44508e749ee73ef482588509e8721044248aab0d761c4c3f28f430e6255441578e771ee52aae26d86e70e02136437c913f19e654f47c69591104e27ec45d8aab2cd251d43c895af292d51d67c6882713de339c6e2917f8c0a2e2a6e2c0971afb394c5a74aaba6525642125caab1b8a53fc0c2824b0df25294555818504961b8c37d88611afa1be45bf84df0ad655446e2819b22fe4fc4b098b8316fe2da47c3953f1d4a18c40909474a2ff21840c2824b0df21bec6be8b8309be15ac6e2819b2b36225434286490cae57f418794cd0f1634dc1b3917f1ef5566e26f95510d763554a0b4d7d9b8a2aaca7f959a929f1e6c34c8de71bbe214401e82d10b0205dc46589a1129e19542188d6d166600b45a84ce38f36338c6b64a3da9ae35f451e56a3970e109c5cf569f829e11b2acdc18504961be4acd94a4ad172f54ae9c6171809566e0c2824b0df2137c2b5955110c21b8c37d8dc515561aec0cd959b27e2574cb09c8950d0a192432b95432c2658a65cc8b452a7200b45b15613912a57f418794cd09261e2c1b38d36abfb005ca05c0152815574eaa195512c563e3441389ef19ce18b43248d3704f3215413c95f2ab3758a474886310cae550ca4a837f29360c3ca66929b1ee202dc1b2549ba06601441b25495aa7e58aaa49c3832b1509e63cd95ae849737145558861030a092c13c548fa4ea2d72a43c73d0fa9505ea4d8367104e27bc6738f630c9258543184279a9fe09e2938c40924e109e613c95a1294a19ac13c9543282e19247ae8a13142e33f472a8f4f2a062b745228bdd28022f62a0bc279260b5544316459baba62f6a13cc70117062dfc26c86bb04f255a4204859b2b3603f22cdc4db0e02313c5c195690a3e562c0d795fc84f31b9c26d870109b2146c35d889918822dfcaff868f28a6166cab483671ef606ac037835128a619245bf859b1ef655a4620865701a248dc4fa8279188e) (ReplayFast.packedGroup 6 0x390e41086db29b6390c4f4802113ca3e1c3c78d36abd72214796553183c2452c3cd923b21fd537612482eaa98357ac5a354b184a20baa80dc74d203627c2a22d44518663afc5da54458f1e213c8848baea863225434252a1835e562a8c4d61317b13b2e4e387209d7f0f9c77b4ebb85160f4257dd2511d963daa111cafb1032088c2f680d91d7602bc57d91891abe066ca5895f9102e3d1457d84b7015e088c6af91891d7635ec0cd85ed296257e43249119102e4954a1880e11eea13840368c9f0cce02442cc8705105220b49508ebf063150c6a1f944529be576c428943129b952c606c80e12312205ca584ebb95f620641118afb0bda0364070819b102e35ec05791891abe52c488c84e12bf2327c036856b0cae3aeca508705111e07fc79b8fd69d77005c14283c907ee3aeaa58c4d70e064944037933f2941462635d84dd105a494a782c3f728d5358e5d487431759338e3c5872e95f702bc111819b1af617b407080d915f6338c26b8f3c99c7494403783c904fe27a48c489ea95f7088c2f680d901c235ec0578d5f03362bec6718d630dda446427095f9193e15ac7828a3d13d13c1632b96bd002e1ff41878fd69ac7066c05782231abe338c2f68afb01b2358c88c87152bf2327c32b955703d6085ca6d4d638bda03640708d7b09ae494403783c904fe27a44ea86131409338e2f68afb01b235ec6718d6322321c4402795f9193e195caab834983d6005c1428213061a0f241a4825e9ac717b467180d901c235ec28d84d70e0e504c928806f07920a0c13f89e913ca55944ea89cf135a279c324837b1fcd338e57d80d901c21c2c26b925100de0f24141827f29421964ab24afb8cd6036407085d10d761374929925100de0d9c1e483cb050609fc09c89e913ca5594324865913ce3c1469b80210f361b8c4e744df8d32338a111c0af0336358c0408d5f096e137c27284e329f62bec035806d29621c0c38486f12d7e54c492a94c107a60fdca1f94df04461ab44db8d351412276ca868b47184630c46158bb32d831e346fd54c18792073cafe4223a87e537c6088c19182a2cf45d48c13284e1e3417d822329815afe0408d5f102e5a94a509255287e1f14aec90c9050a0f241e983f72aee0c84aed847905d6081c10f86cf170226f467e950ca96352c462054ff83aa1ad2a58c4df09c653fc272806d00d602bc6af819b1ac60204b5294b114d65afc1fb83c92d82022414756c187ee0f2404081cf1a955afe37a86ed096e0c8444c945f2bfe195cb5e89ad13ca26bc010903f13f95af600b8221050a5aee36b82eaa96302bc0cd8d632d4a020478f9255240252c2b5ccf5118b63722a8acc35168e308c5d9879b2a295786af08c28ad6f305c59e8ba928565452b59c01729b63dc416c8808ad43005c10f94daa9ff310426f84e500da02bc6af94fb09c6066c6b18081096e53fc38394132d425acca1f81d503fe073c1e483d307ee573ca2f86b1136226dc67389f7141218b432488512d6a1e6c6e48c22ad6b30a45d68adf16815ace057819b1ac65a94040862d0cae344400b94db043e5abe5bf96ad96de5aae3028b70ad5331fc48e545fa8be30dab50d2551a2153fe057819b1ac65a9426f8d5f15f653ec040870d29fe528492a81eb0f8a5764b5056a58272196c31856a1a9b6084c864569d97aa5a1e3028be689bf02bc0cd8d6301021aec26f86f70dca1f5c03595fd07a602046af881728ae206c31983c52d0e081c0e989f4ad0f59445bd5661942a284c7068cfd2b2e377c77b8c1eaca32de45be8b810e3a38ce7198ef6aaef30e46128c3316922ed4616953511831e349cf44df8d7602bc0cd8d630102357c46086e709be01ac2b58d4b103a55dc620557b8f1e2df2abbc6bb1fe2226437380af01021a14b4e86570db6536c4f180892aed536ea6d80169c87279ca6d93a891833104057819b1ac6230404086bb0df2390c31686570cb6555cab4c017050a074c10f8822aacf2f043078be6aa2b0ddc69b4e438df2137c2b594131881352e1fb8d4b1c854e463d693f8918302bc6af86bb0336358c04093910e26137c65e806b0ad650941e9951511823102a2bd2550116549a460c8990d0a192432b95432a4e576c4288a151426383467e959711823bdca2b55278e5e59cc3e55515815e31040cd8d6329ff196431654b797ba186c5e454af8c1e2faaa2bd5031851513e6248b7ea7231aec26c92511ed60f241e581330f8e568c13f89f49ac7159c20d92510d760f241e58f6b02761f1c141827f2a4d02be05791071ac53c663008be69ac73c640578d6327221bc4b545449aa2a03e29c8c0af1ac63c649c887032d513d1e0488f46a723358c78c93912d514b16a229449258a513ca2b54a18112022c04390c8a72302bc38496ab27223c64a5094b6a95b141c5c854a19ac617b4b408d6309ae17b4070806f01b24e44b5596611e8a3d2481b5391815e358c2f68f1927221c0ca5053919ac617b478c939129434464b135391815e5aac38495691ac6135c05785ed033603840379391072a1024449849305660d329c8c0af1ac617b40708d7b0a363aee4148fd69ac7358c0578f1909c61c2438196ab2ad1358e0578f1909c61bc4384870309ca5aac9c884b708363aec40d83951ac64f66b13834e9ac70f4c71594df170220e46b18a069d7701b46aa881b2d5a))) (q (q (ReplayFast.packedGroup 6 0x4e49bb82830e624a6c64b96212cca58ca453c0af063e4ddc141819b07920c7c057862d0a8a18bc09c937705061cc494d86bb0446555c14a8c9709c60fe4b5e89fd13d227b475089f113de33f467388a709b61be44ff95930c2e2174aff89ea914f273c0448953006a088c4f087310f161a9438b87130f9e1eb44f395c7085236c4632885102ee158c3ad89cd11a247e4502431fa41602bc18f88a70e0e5b42635c21305d5229e18f80af29623d4c319813309c631ac45382230e22212432484b707a610141fe806f09ae514c7f38b6318522d1460b953118413f9e75089f11a6a50fcb1b96b725f61ac40f08b3f0f362d0218fc0af29623d4c64f920b1fce066c18f87072dae0f24142945b002d5b5e905831f2b9615ac03688a70e0e31ac11180af29623d4c31981330c92138c0cd84b707a6108418b95d72ad25294af7c895299a1e2c69b8367093206bc51e5569983630b4b5c8c38863f31ac4538223015e52c47a986330266327c2718fe703361c4418f83c91dae289413f94db2ad201ba18fd43f063e192425b83d32bde5b56b5b967f18525ae461a55ef9ea618cc0998c9f07f2081403784d71046310432b96a0a963482c2718c6b015e3f9c453943f0446066c25b95f90c5a5894383852d04fe0f2420282b907f20c7caf78ea12cfe52c410396bcacff3a844f88d35287e5adc6a094c10d6157be5b18c29186a2ec460b8c210f3632caa58d43f063e27c44fb8d35138252c46ef86d10bf22fa2a58cc2328d23042905c4e3114e1c2c63580af1fce088c0cd920b1ea618cc64f81332bde21240cd80af0446138c4538fe718d61c2c9058f53193e18cc09995ef0f8a1c341e2942f0cae005c411821329625a82af7c649096e507c7aa950d07a60f2413f828500de005cab4c4d728513d565038a011cd6339c7aa940fabb62142905c70d096e589413f83c907a610141fc94f72cca08545a59607281d31ae7f388a7015e066cb3f81392ad2482c383911918d6005c3dd828504260c34175520baad202bc7f388a709c6088c0cd87110a36482c6f594132cfe04ccaf787bb050a0f24b6984210612560ab69c7bb10fe57c2905c0af0336589413f92cd241555a60578fe7114e138c111819b0e1a1c2cb3f81392ad2198400b8213026629ac26b806f03d25af2aebcc29186a5ae460b540fa9be280ca075569896e18b4b12852d103e09fc1e483d3080a0fe4a6f8b4b16fe503caeb950c914f02bc45386f92ad25b469a394a4aad3138c35d8fe7114e1bec90586f9015e088c0cd95691ea6327c411945b2d41588e5ef95738c3e2ca2ab4c1b9075e18b4b12852d1cfa0a5413f96bd0ae60f2410383f92ae653b4ab496232d9f2fa4b66c60f1785588e9b59566aae72ad457e8c29186e2ec461095390d3210ac2148ddf0f3601fc4de891b138e09d439355699f1a209c4fb88b7138253b4ab48b5f15ea2ab460e8a5d17d230ac5e18bad09de442442786d2aad33e3441389f71382377cab3520b815e55cc90586610cb2217ca3996b2a41718b4b128e7d04fe024436e48a7815e3f9c35d84e30446066c90588a7285e212420296250cae196cab448a78d76588c38088a72c4a3d4c64f96cd28b6536ab66d35b10455896316862f0ace5116099806e914f09fcb5e83c9040e4d6c1fc8b7f2c0e5114413944713ee27bc4e08ce714c6229aa22d607104e27c44fb88b719fa2704a2295db16f2522c5bd5445960a29b455e8c2516ce30b461c94452915588e35d871309b61364b1186491ea618cc099806f04fe0f241e983f92aee576cb1b95baac471c4c28f801b0c5a18bc73e8133012201bcb5e822d06c60d64a46958aa41702bc7f386bb09c659fc09c920b0c5a198432c94db002e084cb118712a41759fc099881f0d76159c73e806f012209fc36e8701289d3f9e27180af033655943248f53010227a44e789e520365b147f389e6a0370104021920a9c875afc03744e3815e066c2718f1f2402390cb12901b0516005cb63c13907a1589637686ef2c49406e27180af0336406c36b884926ea1cbc203856700dd555e05796bf26ed406e2718e4320361bd488c86d70e5d406e271881d1c8602bc111819b096e406c32488210dae555c3988567083618ac141806f0bda05841e5558586e234da80dcc9713d2278401089ad135e27b41b8901b104d390e27180af0336390c36b8f7e9c87138c0579201104220743748f1f0446066c72186492aae159c31583cb07a20abc0378161246e0624ac2555781021cbc4f489e70f163e1c69b4e43815e1b9c64b955689c7390c05784e30dda57e488c8c9f04461bbc04096c709c201b4102945b2d855b263a194c0ad8f12dc4f489e1135e27944d6869303c20dc493486b089c7390c057819b09c64f7409c813b103a584cb6386f52bf25b24a5256cb9bee1e3c76a56c9842e195c00b96c3050a0944b5d56c7a7ba04cc38a84d700de09fc1e482b90db65af2b09c4b72aca1924b0956c58cb20224af744e39c8602bc11184b709ca138c20d806d0dea020464f862d040a192440e961328525b0ea6d8221002d584e4d7802113ca28bc4f34e43815e088c35d86e30dd2584c9ee84dd027204ec099806f103a1b6cb5e8e42ad7f101442456bd84fe074a721c08b2aca192472156138dce1ba405786e30d76088caa88081193e18b440e86492852) (ReplayFast.packedGroup 6 0x5126b5c94e6a88f2254333544396b62d94b5c8b5ea7f309eca6e82bea77b1b6400f87110402132c266806f26f64e5e13d95529e0f07845a246d98d76133c269945b00de006413d937a821b02bc25882230c6604cc64f819b096e1b6408686ef272e3c1c1fb882118a32dfc62894b89e0f0f247838a4f85ae293a783c01f1e0e0a3a9cbc10d0dde1bb405784b10c66327c11186d90266066c9cb945b00321edc9de806d0ad657c421053bd821a02bc2588c9f0c6604cc11186d90dda1bbc0cd939728b600643db83c500de0ad436dc6db05d54e5e00f8201272e01bc2b593bd0f6e20249fbc2d707914ef600f828f07914e5e7838309149e0afa783d33f0031043605784b10c66327c11186d90266066c0868f07099601bc92883c904f60aac90580189e0f19240cd84b70e22516c00c830d149e0f241e992512bae55a42b584d110121e2c4288a1319fa4e5ca81861b17a65ae45ee410d815e12c43198c9f04461b640998649033612dc08684cb099a1c1c03794531e0e007c100933f003209ec18482bea67f482c99bc2ab0791043608694a4a4370064908c27b0791482e2c585991011043605784b10c66327c11186d90266192400f84b70cae006408684cb099a1c1c037820128a609ec18482bf1e0f0f4c9a996d4821b02bc25882230c6604cc00f801d033612dc388830d149e0f241e982032bae55a40868c952bde15ac9a9410d861a0864175878b0fce34dc1b3836504be5124086868e992b55a4aeb960713d734dc4f58b78949f09ec17194f900dd1b66099819b0d76133c26a86e30df6134c037945b003209ec18482bf24a20fe433388230db25492453c60517bd1b666d286490db21e2c40482eb0cfe0d641b1811d2b151b66b1b885118522f1c6108bed09c7285434c831f9c1a35b2111cc9f192a59cc00c40af863e02bc2718a4f044618b431795652c4a39f41e288190572024436c95f90e1250f2111c31f220e0c7c40b80af063e293c2718f530c66066c1e988a710320f1464f8649096e088c783901ba87e55a4aed8851142a284c7358cfd2a1a543a783c64907a61aec37286ff0dfa20a440d81d3287a20b4103809105b2199c7839353093213740d795332ca23f9e5f4860716413d565b38b5d26d62d7a783d4472aee298cb308b7a8447138c0578223063e293c4538f530c660f140998c9f0dee1c1437595d500da15ac21082051e0e0244a1e4f0791225aca527c4e3063e02bc111819b1092293cab2933f2c49293e40b8a4e9cef038c2f64a4f9ea618cc0998c9f0c9212dc52788a7079209fc142806f002e195c40c8e7729be4b14a1f870909ae510c7aa8837284e46246a089b119ce4fda73bc06f0dfa137479648a79ea6229a527cf53193e192425b86f70e061c1437588a707920a1400b881b0cae2e045bc8a4f28de2854545c85113d71e6c5bd48a781024842271c31f015e138c4f58c970c5a18bc9bb8139078a0ae440b85672baa151405788a72d864ef2453c5672baa151404488a70e6127ae18f910709c602bc7f38a8b033602bc11185670c5627ac20d4a8b833602bc18f82230dfa3f9caa885670c5627ae9a98e77211d138e057819b1092138c7839376914f1f2cab886e52231138e18f881709c6066c0578ec5063e229c905808110325282453c4e3033602bc18f86e5241638aa271c19b015e3b1418f86f7015e1c0c88c8081135e1c144d686eb139e12dc11189e103c2337c4d88ce701160224afc8649193e5754036806b27f10c7e18f84e3015e066c45389eb15163f9c2b3953129621964629921a9517138c4f5819b015e0c7c4539531192a2a2c04096c52a4d2a2e0cd80af2416229a4f5c19b015e0c7c45395310c924cdc4f595cb0ace020431989e9078a406c399878b0f5a34dc4f349eba66e066c057831f114e54c454584e304461c4428d89eaaa6349543158eba93d712dc7f38567269e54c43d68c530e6227ac14183fb00dd54c67f3862b07a20a0c144872d00de0fec0b089eb2c32555299bc8a70c920c7c057819b1d8a4cdcae5806b00da159c0408c9f13d20224045901b104e27bc67393f9a7224fe49d4878b10a14cde453831f015e088c0cd93370f5a482c3974f45835a48ca545c8a7063e138c057819b192a2a2c37d87011e8a3f9c2b3960b29633f9c3158ebb0c920f44141828900de0584a5896412aa952c64f489cf0042279c80d87911a6d3d16b05924a95171aec453831f015e088c0cd8f4515161be4a58828b1dae074aa58d60b266f19249058081193e1cbc99b89e913c2279c3c5958495170c7c7a28c950d76229c27180af03361c4c26d8a8b2497549c905c62b07953d16453831f015e066c7a286f91fce159caa88fe70c560f441418e7700dd3f9e31983c50e693d1635d88a7063e138c057819b0e26146c26d84d9269e325454595270c563aec64a83d1050601bc1fd815f02c222643478f452c82199a545c66318a63f9c5454c538cc604ec6489554914f0c7c27180af0446066c25b862d0c5e4ddcaab85670a8a0a0c453920b2b960f241418139192e0fe415c95930272492c84e90e3103e314c9348e6ca417229c111831f015e4ddc141862f027218b42a284e3033612dc1e48c9707f20ae44f58fe79efe3dc400b49eb93d227844d789cf135a3a840f0962e914f0c7c05786bb114e1c0431685450c5e)) (q (ReplayFast.packedGroup 6 0x58ec273806b215129ae4698f568db304346e386d9021a1c0c79680af096218cc09984d100de043440d8c9f102e088c36c819b096e29ac5c1884d0dd61c1438186f70c92199c5de925110524cfa5decb77170251bc50a885116f6539ca244a6b80de22449a98315105a124a36cc10d111e2104057810d0db212c432d87030dee58ec527d4fd0c65287e301860716251b66057865b0cae0064086888f096218cc0998a4f0336205cb3986eb0dee1c143818649096e1b6433f8a1f10360f241e98b7716de2dc43018bc32d722f2250fc88f096e134440d806f061209ec404878b0e2a06c46bd8b812a3251bc87f4715a6a60f2236cc4b10c6604cc32d86570032223c37b86d929f61a3a36cc88f0dd61c1400f84d110361a3c037822b0ffe1f9c789410d815e12c4086862c8daf487cb0a4475a6ae1a1a1acd5f32b5e377c4e089f71d425912112c2bf26f61ffc345410d815e12c400e810d044a18cc64f94c284f32ef477a4225844a196405794a5099a3102112c0af096218cc086801d1eae055c03582232c4e327c0cd822508ea09e444c83590a3613343478c4086b32264a528657275509e600e8f5702ae01a490f8649003e12dc13c871503fe147c266941d293a287cada835906fe0d5213cc279112e5a6a13cc65700320c2c13c4475833602bc08684b104460894319801d1eae055c0348c9f243e589c324801f096e1b5c53586ed0e0e1b640ff84752be929ae0cd80af021a12c41118633003a3d5c112806b2bce139a36ccb9d187255a41eb8bb48daf1b648fa86d70dda1c1cb18837f0726583a36bd1f506ce1b5c3778a6b173230d46148c17168a2dfc3a1837f1e9a33bc5b14a6b86ce52e41bf96028db3225432b8497061e006236bc711062e09e62488367070a52e45bf4225803e007425886331eae01a4149815700d6327c90f86bb099e135411282790dd21b5c8868c9f2b6a2084a0b8b7e8daf589ca5195b486b33d749fa8a1520fe22dcb0642798f8a1c4ca2d80190b8209e433388990d1d09e61858491049a0baa112c4d5099e007c00e84b10c663d5c034829302ae327c90f86e30df6516c00c8225292a550a12dc27910a1089637d86e3061e125c24887e505d60d64115410d815e12c43198133021a390ca6a810d14d650bc086819b015e12c411186d90c6604cc11284cb14d621241e284b70c92390ca0e8d5f003a03a464f8657003252743248a1f0e161c5410d88410d021b5c175825904b6187c08f94d6a4232d4c0f08b34943f30a460b8c2f0e76287a721c84909a24d32535c0af0962043464f86d909a250a49a386668db302bc25886330266390c086422589a6390a086c0af021a196411286d914d6133440e870a8db302bc25886330266043432c8c9f0cc20064a39881d0db132561f38cc08db3310411287bb099a1344388806f060a560a112c4cf2949043605784b1044618cc0998c9f0c9212dc08682250db2537c90d941d24223254265882124e22e0a64ac4b70db250a400c819b00de139c13d86f528be325492883c8a42304cc36c921b285200640cd9211078a4d4c265871504360c2cb5d5211896e04cc36c921b28520064324941d29be066c908806f0996514c938cf4f143d32564108c94a43704cc36c84d1096e1924a0f94df24360f4c92893531072527c5008ce710423d7290dc13309a201bc266819b2435287e6148c17185e287c7a6521ba8b6486a36cc19b09aa1ba4269882100de49c492886d8a4e3514c64acb7f0c923e244f78ce71eb931461fc86db84f65802112c10d015e12c411186330266327c324819b096e089438584cb099a406c03783d30db34e5c1e44225815e12c4111810d0f8a18cc0998c9f0336133c269871328b601bc00c830504f60bac10c8822821b02bc2588223193e18cc0cd84b7021a1f943fe86d90dc61bbc64a83c50db60fdc44d865700320bac1128c508db712c431986ed0ffa1f9409986db00da108444a94a48db712c431983c5193e4d4c44d86570db6006264ac6d90dde1bb437187fd0266007c0cd84b7192a0f24938806d03fe20841a6836716fe209c4f88d3516ee2dec7a6874322bd49c6037827b28b6006264ac4b7192a13444108b7f1b4a49c444a8681074e0254ac552719f1227c469a92712a061a4c7a696c90d6149c65df944717a5325600f8201003a01bc27382bf04f6006432b95288db31ff43f281330c92066c25b86d907a60f1493895d7192a494426584d128b60064a8182eb29ba081cb5c947c992b12dc1e995690ffa1f940cd8c9526a6132c268945b28853256ab495d70c92226cb3f8c950cae0064963c21905d549c63fe87e5003e007426784d50df6134ca2d9251003203a4175822b06b20d8c9c5958a8db3066c25b86d9277a0f249388c372a0226dc4fb882729920d9c268834d055a01ba938c3c904d61b64a1f84b724e230d46148c21182e3d443a1879b13622714390527187921b6425b927109961344a8194dd1e9e2f745e68bb7258e2f52a6ecbbf0c1e2f925dec6170c362ef2a23c615180549c600f806f04f60ab400c8657113649c4266955ca4e349c438853bd8db21ff43f2819b096e4ef4383945b00324fe403784d128a6510e32494472a36540ca2194dd29ce2144b478a1516ca39ac7a854e7a5f61e6c61183e7175553765ad942b2d1d510ea21968f2856) (q (ReplayFast.packedGroup 6 0x2c142a88cfd138e392477b8ebf226e3d6c39081550aaa233448d892520ca1c744e08e0d13ee277441387d506e20b0c0f34551937a276c4f886cd0fa6209c285837117961c045a445199b0a214a14bca7f068e576c1d780af0d8a07e4a3e8649281e28545098a171c1a271c72a851918422d146178c35185249c4896873d0d325b2c38f87210fa60a5c2ba8551094e22ca28cc347015e1b140fc871303e607ec05785e90a3204ec99f834b017a208c909c0f32b1514660578519267e18cca3792508a3302bc099862b00de15c428c85b7096a484aa3eca7f015e1b141a381f90e2607cc0fd8c970c5e18b4099806f28df14ec2b28045007e148a8ffcc070c162fa253fca7f0e020d1caed80af045647fc21188531426271ca378c21185e30d461486990e7a51e68f3871ea8df51bc36281ed192e18bc3168133027201bc29d85370112502a115c649281e285470694790bd208aaa3ccc21178e30bc61494739e762fb2115c649281e285470695db04565264b478f4f13654b36317862d026614ec03751ff94fe51cc96681ed28f20f441e4813b02664d3403791ff2d2a27d2a3ccc970c5e04cc037828f23fe0222a39ca7f015e51be0fb86c4a3cf14b43164a7f868e137c38980af14fe1b1451296c70d8a289426f91e703fa0f441e481330c564d349a985710b1616dc7a380169f170bb43ec8b7c94ff0d1c26f80af14fe04e43628a2507a1137eaed84df1f1656ea53fd2cd015e0d1c8f38a2507920f440ad934d00de17a453f545f922a33b253fc1fd039a289438987c514fe005c1758489090e1a246204a7f815e29fa8f3ca252bb60ae4a2f8c3523ce3e2c1e4545f89be0f22631cc6301154b3605786c4a58b33f477b51d187f23b5cb5e4f8b88662dfa53fc5ad0a6e15c226fc4231b0e214c2198f8a868f1be426f9443230e0d1c9d48a7f0cb6529253fd443230e47449d4434789be461ca2186fb015e4b3453f94450272062c0c48ebb04524b141e583470d894b160c586c5144a4b140fe4a7fa59a137c8c386f90df602bc53f86c503e608a4a2f818b03123c3c1a3c3472ced517e8c394430032591aa2dc39327a929fe8c3944314fe31f439887350f1618aca24818b07a151263248017002a438cac289aca59b137c8c39443259a511e8e89445802a4272966c4df015e4b3436281fb26ed4b3626f918728861be437d80af2599502e00b801928154b3636285e9282e2894398878b19d6108c8e88a25002e4b328c3c7b1230d4b3696681fca88715143d7872ea83f44541e844df89be1be4a9244df89be192437c80af2852507a36cc4350db150a62f48ef8a83f30845e38c2917da1e6ca0ece5d1add4fe6ad0941713de4fe4ab35417830a209c7a7837116a54fe667388510f36540a271c79b09c637929decc551e794e5e5e086211809137e26f9393815e17a29c5c6c503f607cc3e3853b13d1137e26f86f92b4e137c37c8278a6af150400c4d879f1a3a844f788b719ce361a99fc3cb079e0b8414744df8df602bc26f94310b764d4c99f94450c5d253e4a791f293cb269403744df8df21bec0578c970d8a18b4317813326ae07ec0f9806f0a7627f44f389e9140a273c4f189e509be4bba9abca25269a0f2421195391f1a209c4f788b719ce550c6c3cd8710a64bec9ab91f315e22aa452c910918454d5e57a8aad14ba4424615534d8572108299fc8230d8a10cc0fd9286a58b0ae41e652719842379c614521f803204e431a521b8c0a2f4a8fac60516dd38166108b45182e38145b1510d97620f9c5b151079d4a2e0a61ecc3d00dd43fe41d82e49eaf3d5c172501b986e2e64a698bb09eaf525c9c99150949f4944afe46f1802e556a372cb5f1b622eb236dc60517a9139ea4586d309de2f0a269c2132cc911e618a9353057d08ae5e2861b17b1066e5e0861b17a904365b18c3517320f74aeb40af815e12c408691070c5a043440b86db09ce02bc2588223021a066c80d8091011a199caf3901b0962007425b822b29f6134c38486f10c6643fc40d847889a702345274293a87e547a115d01b0962007c00e84cf09a602442e086ff0dca44343e286331eae01a4149832105d6206c115510d8c6643fe4498f5702ae1a3a80dc64920fe579c80d507f8cae196c00c4ec1aa562eb236dc10d102e1b6c05784b109ce088c0868ec120fd42a65ba863916dd41fe324901b903620645c184b7281e28545098e6b19fa2e0480d94df287e51e280dc4cf1e593b0636d80af0962139c111810d096e1354266881925891c565ec8beb0c0e2c8a379c3f7072a33ba36dc0af0962327c32b80190446066c08688170c6604cc2738649096e1b6c38a8ec10e121bfc37994df287e550ca90940e9d8312c464f86570032205c3198133096e3b0440d881908f13bd677a8f4d16bd11e65c184791e272ddcb268b809d83007c37284d310361f14115806f04f60bac5dec2b507911c5625b84d5099a134403787150de60c143e293f907a6406a38ac8190e1d1b6e32484b711262ef436d86f3073e0c2c760901a8db71c5436d4ef59e9a40645a04cef87920b5c24946db977a007c00e86db07ee352c1e482ad03fd1b6e5de8649003e080440c8bbd096e1c3c80d84cb07a61b6a5dec6bb09a64d4c36dc6db00dd1c56268871504f601ba36cc30f092d139e05784b10db2043400e87030dee) (ReplayFast.packedGroup 6 0x168e35b80ae875708ac37d86f907562c145368c25186e2e74a198c39185a2d245b3832307ba19ac1b890b9104e27c467e8d3b1ff238ec93a8fff0bb63bec52b43ab87562c046118c35173630ac5a38b65294e1e6c1b8866b0b46209a1d5d62907561b2e5a8860f16a9168e4fb89ef1382339c36543ab8756209c1b884aa875727c44fb89ef116e33f469d89411382339c80990bf1c7649d433585630756168c5628b410f361b2e729894e8b470f74191802d1ffe0dc48f9885310aa347c66b8efb15ea2ab48d243ab967e30740168e088457092439c86b7075608ac3b491570ed604cc76688b31e86168c3808c4707a61b2c6108c2f186e30d45a2916f17611b2e75089f119fa1b2c41c8c388d9727dc72a89f119fa20e46118b47176630c417d87910fa9168e0998f431d9a050c39c86cb14ca2ad457e8c21185e30dc61a8bc716c62fb45d8910d0f2231948b68a0914020be41798e5519ce1f4c90791f90b451b2e36594ec9e874d4c9d646cba2be04cc39c93770c92311c1e988391402339c4288f4f0bd21b2cab34ecd8266352e9288c469167092411591570ed61da41d586b716fe04cc4598ce9a6a6311e319872b079d22ce45989eb8bd25322459d607104e27bc673940309bf19249bb422b8756092435c87390456137c459870113d601ac2b4856d188e30a45a28ce906fe35a2674cc37185e2ec417d96cb0c92533ca1b4c4781023f146a58c4698f3519c2f84c47ab460f4cabb8c41299e1924a078a15142622dc67e92ef10722eca4f5c78524a2494c1588357079122ce39c87132a4a4dccad9856907a618b4324940f142a284c7068cfd1072565a26fc22b0756092435c86b7289e1c0445984df16fd22ce459878500d615a404085e91a9522ce1fb82b114fe2b1c21b8435045a5af44fa8c630031137e39c84df0f0a15a45c08b832bb618b43248f5d1a6e284c7668c4689bf01b49c683ff05620d9c1e484231706209c67482f7abb6214a115c3ab04921adc39c89eb04561c0426f843314fe1e142a785690bd222cc5328ab515fa30846178c37186a30a45a28b6317b62fb42e2862d0c92298cb65936b1f6e285450982f704120c9c7068cfd24e23924278864318f122ce12486b7045627ac1d5870109be10cc53f87850ad217a439c83af0c5a192445995db281e34dc50b8e55030a0dc45b08f55046e1f5226fcb8309be29fc3c285690c5a1924a078a15116e3e245bf4a7f87f231d2115c3ab04921adc3898a7f2a4a1e142b4822b0c5931a62b4862c93d70eac12486b70e7227ac380952514fe1e142b4862d0c92503c50a8a131c1a33f4acb8ec118ca566253fc2b1057a29fa459cc3911662d9a53fc3c92a4a108caed953910a6529450a8a13142e19ac7068cfd1caa3d3c2f4959717b22b74522940117ad27ae1d789eb2bb629fc3c285692b763e347a14a7f875e27ac26f82b1057a0f224f5cc3718722d24b468a7f104d0eae12486b90d6e1d7c37d86f90eea1dcc3c087ef0fe604cc4f5935320824eb41d58f6b18d203842118ef92a710eae9a981330756062c21a863322b600642a543ab8926125c0d483aa93d704cc82089eb24a23dac99f83cb1e1e0f3c07082850846005c32b82792a7127ae32481330e7227ac92583cb1e1e46ec8ad96a0a49705842f893f92a8527ae5bf8f8d104e27ac4f88c39176a2d9c67e8c64a08304cc3174d85826610821a3c017051d0a5e5e484ef17dd0926057829704921b146af8841068e4bb46c28f1d080e01bc29f808128ad361615c8f1c868f1bec3f28a250e610926124834713cf1c04a924347849230dc4f38d84849302bc12483471eb71c045e3859b8bd2166a1a3c249052e02bc36289e70f8a1c4ca178d5f144a2104424888d080e1014190806f03fa16dc0e68b7f0ae214dc68882ef888e111400b4249852e02bc3628d5f13ce576c1a3870103da07dc1248253108250bc424888d080e01bc1778f5b08460f0c317864910b2285470685e92d1e56627adcf5b0bd2208c90983649eb7022c0438089293627d2177d2cd0a7619f41774347852e02bc3628d5f13ce576c3e28713144a0d1c0f881cd108250bc424888d080e3e34190806f104e16dc4f7857119ce14dc688842310a527ae7c689ea93cf1bec05782970d8a357c512934713ce07c40e6884110921fec3f287fd080e01bc2b885371a220f0c317818b0ccd34461e882eb0272005a4f3c6fb052e02bc1a3c6c51abe07f415c8848852f02bc1a382971eb6512468892ed13ce325c820924b29a2062c9d45449a8924104a37924aa8fb49441e5546fa9a2062ca224f5ba4aa0a2c7ad853f0a8a1cc40f8806f0f9604cca688ebaa8934bb464b89e89a230a5c1a380af28921b140fc81fb03e61c4c97693772082549c29f925124923c3caaa8fc51a21512614b834728de4104a938547249653440c592932aaa005c010879128921c04b19524ba082549c2a3853f2962492aa37c0af068e0a5c3628c9728de07c49bb546f815e4bb404580890f961cc41419376a5db151c25a872f0b2e549a7add2550516074c2a2873105ce1f2a14bc347052e30e41d78c3711662d9c05786c503f236163898fc5299129fe6168c2518661e3434c953514da2c144f889f719fa271c72a89c11c923bdc7ad872121021b3c0aa855525d922ce6168c2518661e3434c953514da))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8c5a28713185e30a439e8c210d321e444598bb106fe26d45098cfd138e3bdc38f83d30a5a4f624dacbed0a0a30bc614873d18421a643c88afd156a2994a078853203a4a148fc86531f8a236c5ed89870b8a0f7c4de89db225a49c43e99141235e0cac320916087bf33f44e383df1ded22ce1eb939e8cdf14045bf45d38722174a280c5a30a021c04a1445d383f23a3436245018a02295c2e9822b06b6168c389866f104e0d9c63c8fc5030a26d4a8388b321021b1483c81fb03e65344989931b2b7a1cc283cd2ed0d8a3a6c0f98365202703cc02048b39f8a5a742528791104e22cc4fa8a15142e1cf47068e550faa08dc6ef48b39f8a5a7417b940f202622ca63ccc791881404e217842d0cd63f144fa873d1d9a28742fc85f527ce0edc83c4a1d95c22a6445649f5a80e2fa2459cbeb0c0a3f145ec466f8a0a27d43378bef1f8a5742337c9ef19ce27c467e85a30cde1e2c50e92ed0d8a1cc439781fb03e6486429f806f116602247b980d52af922ce36281fb0f161cbc29f806f03e64bb432488b30f2245bc4e74a1d8e721ae43b48e472906412a459d2ed0d8a1cbc0fd81f30a7e22cc010466f93de339c2d188531ca62144211842d085e192450e866f0e724bb436281fb03e64c6c29f854500de45bc87d4a1d8c92168c5d7837f21024bb474d86c506ca07cc669802093eb27bc67389f7138227c4aed82f7281e10b421789f514d22c046118b47185644b434c8de717de17f48a0832b12bd27d64f78ce7281e10bc21695db13ee395428289f512ea19bc39e9013183919be4f88cfd227227dc72a897513de339c41c88370fa638f41f0855b0cde46bc4c0898311a22874643501393e233f489c842f085a27bc67387530e7a2ab452e8be923f223447d28fc5248a190c5eb49f5abb627dc4e089f115f229845a18c1f184e44b46f38beb0bfa45041958ff88a0308ac280870120c114061158b9b0ba6295c1ad85a30e262cbc2828501104e0dec5878b8b18aa26ae3028b888a032e4c5cb879115a228e42d189f113ee27bc67e89c71caa2704673885310a219242808b8b1bca47e44d587390d721da43e99483205a2e124d5d2ed0d8a07ec0f9931b135614fc459d16f00dd14065c9879115a214045ca820b0d321cf46f38e490e3e33b476684a70aaa460a2e9ca5704560d6c2d188b30e02174c5b489f5104e0d9c7bd8b2d06ee2dac80990818d721da492650138d8a404c0fd81f30a8a4c6a820c0db06a9404e362952703f614fc9ea49f58ba62e04b3689ef19ce27dc4e08e5513e233f44298851165a2a1451a8acd16fa2de42169081225a27d441c88370fa638f41f0855b1f4927d65bc8b7d159a28d454287390ea64bb436281fb03e64c6c4fa853f014e01bc0a188c91bc622a464dc69b0d99174eaed8b8116d2326c4138f7b18aa404c5098cfd2b7220e441b8b7b16f22dbc34c85d326c1404ea0782f7085a10bc5bd8a85159a2df45bc95b916de3b3430b91789d9b38f42c089dd1c1a379a64dd5db13e227dc4f78cfd138e3954673940f05ee2dec5428a35159a2df45bc95b90d323bdc71e83de9167295c2d18b6d1166326a675c2a11bc5295e115835b14ae1c046754e9ba382404c10f95be99d755247e286052b212a0e3e385f08b7f2db430d85e916dd0eae30f8b0a86b708ac2d183ab0ebe0d6c61b85bf0d8a07ec0f9931b0a7e01bc4ead1a5299116fe61c8b9d0df61d7c2d18b6706460f743628c3716922d9c1b881d51d350d6e1d5875f0456168c54186c503f607cc98d853f0a8e01bc8d2835b13d204c406a80bd24262dfa1adc5a315060eac3af86c503f608ac0f9931b0a7e01bc8d286f90df63b34a4b818503e607ec3af931b0a7e151c1ad836706ee0dec4ea875f263614fc03780d5026202f41b080f30b7e2c4a4eac9fd27aa27521adc1fb0ebe07cc98d853f00de151c41389ef19ce0d6c8208cea86b71d7c98d853f00de151ca218423084e43ec09880d5017a16fc1ad957f2d4516fe3af931b0a7e01bca21854721f60354098924b0b7e02f41ad80f7069e102c96150fb810e43ea925c53f00de151c98790fb0262035405e835b069e183c2058ba2a1f727f4044837f29353b3698d853f00de46947668b350c362cca766d31b0a7e3b341b38f7b06ee4f545b54ecda63614fc2a38b691d9a43ea8d2c0e10be145be098862ea1f74c6c29f806f0a8e560450a8853208321543c586490e62542c3174ecd80de3a942048b6d13ea03541a783931937189c5864a8384560eac3af86f90df61f3c2d18ecd186a2f1c5b18b9906460f745a28c210e2e1a940168f4f126638345f684ef19362a0c5b18b9906460f7457e8a6510a61b4c509823519fa25041a195ad21e220e40a985632459326e4998c9b19893d3e4a18a150772214c731c26b1cc53b3611583ab0ebe1be437d85a320c212ac7a78a831d99404e0e891c09eab0f7419183b89e9f17a4a0b4ecd99d600b43654e0986e20dec5854c4790a62cb40168b4a95071e2c54143ab8df2549437c90fb075608ac37c85a3188e299455a8afd184230a45e38b990f361a64a9c8bed1ade26f44e08cfd138e285c42891f90c920f7c5cc8afd156a299441d88390e72158c3a58fa50c862f6c31785f10c5a03649c543df87be0f841d990251f49311e37c8a578b4650a24a7c96321d522ce5b6861b2791) (ReplayFast.packedGroup 6 0x32d45768b5b064e45022d3ca1326c24b12280d3b119aa2c52275cc1f1bbe309a151d3731aaa56ca124c37706f22c22115cb930f362e52061c2a30456030c1248c4717050926151822b018636844468c0f186e0924a19870121a90926151822b018609245738133132e2e0a061c2a3186e08ac2d18bb501861d9c12486c5173a07541ac8b671c1632846de40c38546279c061435b914a4762061c2a3185a30dc11585a301860d6c4ea8ae686b70a8c1ad8c33184a1e345da8b4909d62e7438985050d3230dc55e8b05045621241e9913f0a9e210444e866b1f8a290c4fb89fb1caa270445d8fd127ca38749e385770092109463944eb854630dc11585a304922b9c3bd86b9234a3dac5ef80db2ae5030e1518bb506b630cc5a482fb186e0ddc3898505184a30b434c878d157a29b4582822b16ce382c4fb89fb1caa270445d8fd10faa387438e855d0aee1ce43a0824910922e74a1983d323460c8c8aa866b1f8a12a485c84250092030c5ef435986b23c72151c22b0b460d6c28082a30ece1b142758c21185e1e447ad8b99168a169c6db85bf217d169e5cc8c2f0ece2ec44248e53084e0d6450d959b16c513ae2d1822b05461d9c362850109d607b40fb825504a64c6c29f8f1d00de05840af85f1023e562a275c5a304560a8c3b386c506b6140438984eb0b4e16fe2068f1c8b4f1d9c51287350a7e5212275c76710923f141ac8a252b221cc43c5947486b30ae43b381f3227e14fc98d42a38a020d6c11595db06b230846178b9918521a64339845f1b42223460585bf04621c045e385a718ba28545098a171c1a271c72a92711bbe447c3ec82a309d613b416281e7123e24144bb820f0a6609cc3934c5d9b422234ab1940e8b7f0d6411585bf0ce6311c1ad85012a7919ce1ac8c290a022e641ad8c2f184216fcaed8bb1084e394c50a8a13142e286c70689411caa22ec9388ddf0ce62d8c62e87012a7131765d88c2f0456168c5a282fb0faa1f6439c859d10920f4c89f846508d215c41b38375031e14ec3628b2503e60d2c08c80f313d119ce57e8ab514ca0c8ca3883d51f860ee45a282cb038609bc380820f178e242488f84ed02450d662df822b0b460d64623867303f256cc20a8ae70d89311e1bf840d069a1ae442446738ce6285445b835b0e263f1452146738b7e0d6411585a30ce62b9c3bd86b9234a524c92646738a020d6c17b95f304b61c4c1ac95db0456168c424913f108222743358fc50b6e15c4296867294af2e247298ba08ce756bc3398a43a5de4542339c69902ee27c44fb89c713821c7c3938de71bbe0a7416681c30b0228742fe895f076e2b44a2f827486b308ac2d183590e0219cc6d0888d136b17a413c467386b21c041ad89b5142a19ca4dac8b71c1a56647058ec08ce719cc1ac477d9afa2d32339c50106b60bdc38096a30b46186c30785e917990d661ad850104561c4c1ac87390ce6576c750966913ee27bc72a8ce70faa371459782fb17090d6628283590ce736844468fc51af10d66aed8f8d1092563475096692c6e0f4c4fb89ef13f639544e08ce7117625d417b8dc502ee0d64ad782d115122cbc5c286990d9a0bec7e885810faa11b42ae88d10ce6290a2dfcb7f06b6140411585a30b7e1df438081f914ae2b9c20a91a5108a26d4446827894af07e4362477d8b7e0d6c280822b0b461df457386b9082a469442289b5111a44045b749b5abb60a6450a88b7104e53841b390408efb576c42483d3081a2da414c8ea5143622ec5be8b2d278e2daa2dfc35b0a02168c3be87010b7d22ce69382988efb576c7c48b6913de339c62345018456168c1248ae70d7214048e791a501b6562a337c65b0c5d1406115824915ce101c09987670efa168c28087010cde0f3c1e582e1088e46ec8ad80168cdf16fc5bf450184560924573840702660d6c3b395db0e7214046108c290d320f3c1e5826b08461c848f985519396285a280d5db0a02265c1e58f8d084634a2280cf872bb6317469b435b8456291c37c94a4845714044f3866f0a0208ac1ad8c37184a1c4c2a888b317e226d41c19574936b2fc42d190810d8a07ec0f9931b0a7e01bc8d288a691672d2461c8b9d186630dc55e8a6d160a2d9c191837107ba42e47e288272b2227c406580c519fa34ec41c8e3b0ea6176c82990968aa32d2461c8b9d1866309461695350aa21e344598bb506fe26d467e8ef707a6295c1a749b58f1a26f44da948a94af1a644e3871f0a5a589a4dac9db13e2521c11b88268aa330b434c8c330f1a30e4a9a8b6728ba33f42a8466f8a022e0a2cdc6430c822312280c5010cde1c045e385a30b3519be337822b0a022e6461a835b185e2d1404b8b6314ae286c45d89b506ce0dfc5d883d71d3926d652b8a1b117619bc280835b04562e6404b8b63168a26d461785a321024bb436281fb03e64c6c4f4853f00de0354098834f017a0f4c20580f317622c9417d842706ea119252bc66f136a14041ad822b1732025c5b18c21185e1e442d188531ca621442118bb10c920dfc84092ed0d8a3a6c0f9836519a627a24dac66f0a0230841ad8c2f186a08ac61489b50e022f1c52b81f907020d341e98e3328e5295e5e38c29184230bc3c88b9915fa2ad49df8e97140e28043358e0d19ce49c479d940f10a64074276842f115926d61ad8501186a19bc1158b99012e)) (q (ReplayFast.packedGroup 6 0x2b145168b4715de209c1b383f5137a379c2fc8b3695df27c44fb89ef1a6a33f44e08ce714e63d447388dc91bce31fc8f982a50abe05546f143b1a87e14141d8837706f62bbc3bc8b11174618146bd8ba095df0d9ca1f8caf15de2c041fa89bd1bce17e45704caf86f61e6c428936b142a08d47358a730d622c9c25b8c552a0d2bbe1bb879b287e14146d089bd1426379c8f98aef136226dc4e28cae9b430dec69a8cfd1aa236845938d7b2a0d36867a890ef1ce237242af866d0bbe05548654caf8b0217e46d082cd195e409425384f50a66258c4b74da18b0200f40bb807f11aa25444b884311b8213d449684a7076e1c9a577cddf1bce08d42fc8a7317dd0fd669a8cfd15dd0ec63cd832f104e4fb469b89f113ee27bc4fd8d351a0e270467388bb1aa2379c1d888330ef2368402a80530132015c04d8acd15aa41ac2368e5303aa0f4c1fa8ad1069a25249a3838315d218949174da1a3e605dc2c089c70412082c01d879b19da23546d0891512e2394c6e08dc512bd0ec641389ef19ce47cc4fb89c11bce27c469a8d5119fa1e6c9f68209041634dc19783b108be36e46d0c1770b02271c105803b00fe23544a88971086237046d0895e876319241d889d516010ec60bb8581138e33f401d8ced11aa24544b88dc112be0ec46e2c32d00be09d480b4dc18b0217f425484f49b732b34580837f15dd368619583b71fd2129c65743b1875e0ec46e495f6865b258c48a832c8b7f030c59e879b01461c44a1085bf06ee0dec5d48b1d1b0f51ac62a8cd5881227362b780ae8b7f34dc324942d27f617a2071c1af27a1028e061943f0f9e038c41985bf15ea2ab452e8c13183a2d7c5a0917d03c20dc439c8827015e27c469a8d3b0d6226542b08bd7097a279c5d6888b01463ffc4238b9481470dc43ae89cd13a2233406580a31b720d024f3c1e106e2209c4f88d350d6212f48be856113ee2704683920d13f622ec4f78ce71a761d1c3d2823d0856279a11ec37111a227343ae805b266a0c9c11e49e795ee1d744e689d111a2233453383e508cd1d1e0f08371104e27c469a86b1097a27dc4e08d07241a0dc441389f7138244b436686cf13de339c4f88d3710a616040bb8ced1fd241d48f145bf8186038ca1f85bf167e2d74608917d03c20dc439c8747104e02bc4f88d3b132a2f543bc8b5d167e0dc441389f11a7630440f096a713ce2e4a4cac5f1109202fc4ca49e79756209c4f78ce713e234ec69a8a5915522bc466a87a113ce21542158fa701960f941a249e78f421e8c41389fb117627bc673884f1b0e18144f34d8794ce193c2338c0507a6374266acd37268e506a669c17902ae06c2650c8892471279e5548af119a516fe07187790f36038c06196370c9216fc22b87458fde4e4a2dfcea113ee27046ef89ef19ce47cc168879b2c6e379c2c0803b1a0e27c44e38d3b1a6a3e34a1f94211aa216fc5648b2b169e2d4c676912d084e372c48a896320ea257c196c32d001214cc38f87270e8e41922dfc2d102ee160401d8def0b7e2b1459a88d100fe372c462890b0196481410745bf9bde0b442c08fdf005a45f40f0874481c7030c2df845f01c62ae45808c23183230ac5a394e916ca0dc44138d3727da27dc4f7820b1382339c66a8de681c716fc22f80c3287e1c4428289e70ba2328457a8c13183a2d7c5a0917d03c20dc439c8757104e02bc4f889f71a6a34ec68389c11a8229dc9068b9517d234a43c580e30c16301a6bec96b0989038e44a85bd2c9648cca6692390bd606b40d7830f2aaa038a6aac895247134a641389ef19ce27dc4e08d370d9a214c676849f12ce1312180c8cd119224944618301048a18940124ca1a87e32842e8943f0a0a1e6c69487431aaa26f45098de710a217e459b917d16a9355669a8cfd138e35045398d511ce2372465a855f054a05547d7896512d625dc030807514950cd63a18d3519fa37bc6a08a731ce237242af8155066a3ba48654d298f362bb45528b3d16b60dc44138d3713ee27bc4e08ce71bce4f9466ad1f30b0205dc0168d7493cf279c4fa4cd38c2e22b24f3d43f13ce328659f8b5d28da30424f3c79b13ce50fca1083b514262144620958b0c9231ce2de93ee876b1d0c69a8cfd138e35045398e711b9248441e987210bb209ac4af8335076a2d3462ec4330791279e7c489f11a6a279c59f8b5d1822311e0f08a7293cf3e244f88f870f3634dc32489d516ed16fe061943f1b0e3a844f889f71a6a271c4e085bf1602308c60c8c2b2bee2ecc5a3951529d22d946ef8de729820ebc2148def22fa16043a2cced0d621d1448a8963093e41942998cae8b7f030c75089f11a7634d47c6943f0b7e279c6098bad16be2d046a083e703c212dc722834493cf16fc0618ea113ee27044f88cfd0e2219cc3cd8de72c6e13a432486e5285a27564e391e719691b9631785bd247211d43f7817902ae02bc0d88523021e17aa2dfc0c31f1a3a844f88d3519fa34ec3728d87287e275475089f119fa19cc3cd963713de339c2df942d1bca4c8c5e649d581863a844f88cfd1f1a34d469d86e51b0e50fc33585be8dcb50fc6098bad16be2d045eb86e51a820f9c0f085e58bca0d122dfcea113e233f42df867396ba2eac6e08c108b7f3a844fb89c113e2271c3cd8ddf1bce58dc16885810c9205dc50e89310bfa257c0e2862d0a5a) (ReplayFast.packedGroup 6 0x34dc6ab88551ed61e2c5ee8ba11a5243bc44a908102863e945c481331e862dba840cf0b13c93dae41389f713821a447d589ef19ce34dc6ab88550f16108c3028ba3273a225418792d9092e2fbc7b5840916a9402656e8d938c0a2b824a8c82713de339c7de89f713823e9c3488fab13e234d46a887cf12a22f745e68b891a5243bc8fc8d3710aa1e2c211842b18be321c0a18f0b00de0a0c8e6908892a3209c22f869113ee27047d589f11a6a35444f78ce70e2e215480490ef210105d6061882713f622ec4fb8d0701461c442de9017020a05d44a891011742364c74e51018b7a405c69b90fb8f163a7480050d5a4a2425e1e583c9026608e20bac5bd202e05d47ad4951904e27bc6738fbd13ee27047d386911f5627c469a8d510b7a405c4a88bdd171234a48778d371aae21543c584230856317c64381431e1601bc81b9089050604ec63e89fe92a3117c348882713ee27047d589f11a6a35442de90170e2e1f3c84b90ef2102254284bc8270b7a405c3e7900988be27dc4e08fa70d223eac4f88d351aa227bc67387171aae2154804908195de279c5b2500999fa34a46c34105814640240825041ab9a2cd2804cec12082402283cc61720f1414e30b905316b141067609040a0f31de45d35053884e357c5c750418c2e442a082c1052d3940960d3868aa02f1d8c057896683bf0ec46434105820a06120b5c82713de339c4fb89c118fe27ec45d89f11a5233f404f8c3f03be23346438d1f124a317c17f816b08d530fe3ac83e9107104160828c3f201340245e84fc395ba185c5744ee98c7e0fac41d41058c92030c38885bd020a2b7ca1888eb97421814a5f423d8b7a225474e93ef0d1a1ebc3d881a72451041606187110b7a3ba43488649014627c44fb89fb1a6a341c45d8e11047a0cbc4b388eb020a541a7d3c20b0f4e2c0a577c4232bee49441e48ec507960a0c0ff87c706a525464fd88bb13e234d457742358ac61ab2082c5bd12ce041411a48eb8b7a05d41bb837b15aa4fbc5604175a0d60754566817529062b520bac09b01322544235410593e234a44f78ce713ee270463f86911f5619ac32481df10a6347c3c5860522f2299c74e93430c923a740ba89f113ee27044fd88bb13f223ac0828ba29d3b16f444a8da30eca26926d1cda300dd25be1e48239850601ba082cd3521de1a447d58d5119fa141404f846b08ce321c46283d712de0fc47fa895f11ae02ac053800909ea1b4411982390d5e041439c8b8b162e3a7403781ab08e93a76141903718fa28124b3c7631d35254604d80990846109c2368ad107a63b141e5813b1c6a254a11ac9f11a5227bc67389f7138231fc69a90ef1aa216f433586910c92141411a895106ee0dec5d093ef162925464f78ce710a61e2c68f8add13ee27047d585bd179a194c62f8c8702863c2c3a38ba1112a269474e474793f622ec4f88cfd07d62b0c41d423595ba1a444fb89c11f5627c469a8d51109e05dc581912d0d9a160467688ad00fe259c27891410bfa2544262895f19be0cac11a8747086134a667e8d350eae46ac957474795ba27c469a90ef1aa227ec45d8cfd1bc613141f58cdf21fe08ccb4f423d8d2227dc4e08fab13e234d46a88d071a761c5c3e78f5b1a522d945ee94c106e21d1c8be920d0d621e942b084bd047a194c5f74d298d2227dc4e08fab1f4e34a27d5c03d00761b427d3c9ef19ce19ac0ef8d1f0a0a18145aa8f6b8d2227c469a83b121de35444fb89c119fa078403286b1190e231446484bd12de0fc47fa91e31151077e34889ef19ce27dc4e08c7f109e05dc58186cd0076077a7adcac906e23f7a694c9ef19ce27dc4e08c7f13e234d46a88d3b19fa22dc2de86910c9214145a98a9524222b741b8917d14ee46b43588739171234a43c5884f22122e8444a89a526ed3ba606194209d8322240334e9d80de3a6e29f857099ab187c58e41df8b0245e2032c3ef00c9028e061943f0146077c60989f51d2e2d04b5a882706ce0dec5908c5519aa453274bc9f11a6a38ce2f48e11896e38440574dc5990e16ac31f81970cf53706156926e9b7306bc9194d87813e47aa577caf71441251e13f84451a210fc6005820909ea1b421d8c4c30eae1ab20efc0a301861c441d88b3f18222bbc1f881df184637043bc88552a5e2eaa1f8c9f115be209c5d5837b163e361cb4e41df94b22aa4578832f1a6a33f45398f511ce237240ef84b70abe05541f88a15116e209c2ef837b17aa315458f43f19162251c462885110aa1e848d88fa508560fc2577cc11287e36e44f88aef184637145ea95d3039722240e54dc58e8a4d926e0c779084656bc68681331a66357a6dcc82706f62c7c6bd969c95df1d0c3248a5915522bc469a8cfd138e29cc7a88e711b920a940ec855f02aa233403088c5123625fc2df8cb50e4a1e8c8d882750c9e0f5c6028d55175516fe2bf8a4a8763028c061943f0e2214143cd85bf076228b45628aef10a234dc50a8e0d116e379c6d08b470ef22cc41bc8db9161136864288a13138e33f450a8e6b1c4a29cc7a88dc9196a157c15281550afa3eac5254aef958a29f45778779166232bc1bc8b091b4236e66bd92ee9b431e6c4f78ce71ca62cbc9a38b370c962cea657c79b104e4fb44f889f713de27046738de723e61604214817700fe23544858971041e37040e2895e95df))) (q (q (ReplayFast.packedGroup 6 0x2bf455a89bd142649c49f291f30b0247820e4c0c3182e30d4614874318421e6c96b8b99039238540efcc5b18c9072606183af17da308460b8c290f3630d47f9869115fa2ad453286510ca61714196842918be24540ef8275225a07247fc89bc83bf1d0c3908cb113920fac73581de865b3084614879b182e1a4457e8ab5298e47cc2618a15142638344b089c71bbe4f94896832d18bd31ee274927080674e4c01947338e32325c39987af0f62511a399cf7f276627a238cc447088a51142a287af193a1cca019cc410066030c38880a318421c6463d8bdb16c630d460b8691168a2fb42e28da3142a39ac87783b11bb9368e42a8da3005a2e626eecb63182e30843488afd156a299450a8a131cd639a44b08cfd1c0a0c9c03291629b4716f480b935320f2215263dc0c301462d1460b8b6303c230d461088d9976244348a58ff317b630d43488afd156a29945f685c511b21a4463d8a151aae179263dc933247639a44b08345097a0c9c63d47198e32558a6c3d2551d8a14fc9a947198c922d1460b85bd202e1c6444a8e9d0f5e1ec481294448e332f6c5b18c350d222bf455a8a65176244348a58bed0ca2194c2e2871911b319041d88c5b21fd1c667f981e10d2217944998e0d247625841a28fa7097a0c9c065932c8bcb281c88483f18852361a019c0af0bd200ca11ec7a509e61b32019c0a30186305c610871117b600cc11e905c84ef1a4413b87a7137e3e9a13bcc5f11aa25c413b43bda1de1d6438c4277922a1c5c643913b07c2281c500862f1c1a24fc09083f104ee0ef211ec5bd112a08f432d8657288a1ec4af8423d8b7a405c20488951b463a7418a87af0f6251140d381059bba2dfa019cbdb0e2e30d43488b4515fa2ad45328bb11fe617940198b99257e3ef495e8757142a284c3218e0d00c223244bf8bed020a14d42be87a50d99041634885c512be0cac19488a9097a13c446c4033968a30d45d88ff30d2214143e78105181618e482f909d21aa01b429f85b9047a1e2c3d787b110a25114509813919fa00ca11ec89b0479427631c8afd156a29942118855142a284c50c8e0d19fa26a47d3809f00c2321c4c3909d0ae62dfc8aac447088a511284ecc5f0b56064c33d41058b7a405c86a81050cae51ba2f2c0af221630d42f28bdaa0bf1d5c1d8871998b62c1a2f2c6491fe61c5c57e8ab514ca04145cc842707ae0c043218641190e400450a8a131c1a3e9c38c85e4a003109c57e8ab51a3e214c3d3905f18bd3fce8778c5b187d179669a894121de2334643891b18be05c41de92cb07750c065cc83d70e2e1a4457e8ab514ca20eca698a07140216143d38e6b07622fb432985c518be25744b1832b065214d44529141097a2362082d251192e38d431689e90a8a0a2c8c383cf02724272051c0c30e22028c08291af06022cf42f287390ec23c2c60c94f116b60dc441389f119fa319493a8ba919d22e42651c281260d0c06051810506021d849c9430181861c440518105235e1f3c8d585e50e721fbc3f88f0b2a9a53c485f8301167e308c5ae8b93209233a45d5430181861c44a7890bf0e721a447ad8ce906023a846518e109eb72d348be8b2e99d304cc6744dc582ba17b2577c625163d289e8d2806e93f3009412249e7a6a6425a180c301145a29f45628b4716762cc43128b0918aa3a847c69637165627c445b87a50f4e442467e8d29085630fc781891c86031a442e8850515de42fc7508f8d2c6e27c44fb89ef13f227ec3d287a71a6a33f468389c119ce26a445d8d511eb63eac4f38ba7169e2ecc0f08f03235a25cc18049e790aa108c69d8d350d221c5c2158c5f11a223844c489811b8a30345cd8b65298245f466f89e70ac20c9c84b875d07a6016c17a91fd144e03326e2cd3b19fa34d469490ef190e37141f58b59107607840a9834495df31545778adf22aa2e9a577c69113e227dc4f78d3519fa27046738d511f56355c42a842315de435469490ef1fe62e9c56a900117093fce7f99183171d46ae0618711014604148d591af8ec614fc2dc84d70ae146ae32485e50eca18bc3e385eca347189456051838c4a2c3a8aac625162144d604c809b08d541e621190968bcb02bc2f48104847f18bc91c84752cfa38d43f787e5112a055c0bc80af0dca06c4b2185eb01a60112082c1052d3905d62f286b0820b041406180a30e2205d411f8bd31d82532a820d34f10f508fe760823f20813f0e00a90c0847f3b043b080af047d279e348917d06ee2b7c4f88d351a760cf47ec8cdf07ca15847f7423fa0a6279c11f8adf1fe627bc5c48ce710aa108c88049e7a0f21a4456f89f113ee27bc69a89c119ce35447d58fc313cd414e3b0910a93cf2154348876110661c5c3e789e720a5442e29f85b90ae1440684b9375281143ee89f884882eb030ca10818502ea3102804cd571f4a2152800d13b1f493dae9a9828907912546321913491d7185c5d3423da876202416b873282eb041406180a30e2216f480b817506ce0ddc1b8837b12a208f432d865711d525465d08db9162923ae80088950c0a562c5b88b55273a06bc21d8409092908f62de9017047a27bc673885111d61e2c74e8ba091d716f480b90fb10a108f62de9017047a23aa0bac0a301861c442de90170d220414282882713e227dc4f78d351382339c6a88fab02ea196c32b900912a2) (ReplayFast.packedGroup 6 0x2e640869275097e12e45038a09140238344e58ce724e21c7c429858108f3253c29943ff985219ec610879b0d222f1c57e8ab514ca0ebc23c89bd142649c46ef88530b020b440bb807f11a2246c1ff467b9bde316c4b943ff8e864194658872107de27244628e6b1bb50d26610879b186a1d0c5e3834917324b5c5d8839107ea26f46b78bec869330843cd8c350c9211e450988530846325c1ff862f259a589431685f1027227a462a87c7009e14dc1a443ff87fe07d4ad98b7e8c2b3084614879b182e30d43a18afd156a130430a92d328ca3d4495c858102ee26c44568cc305a2377a01ac023186a1924019867b0e322d8c3998b99064600d43178e350c5a048429f854500de04b4098944513d21ec4186828718d609dc2118739278100d63248765006a50da399c64926ee1d943998b7e8e3319ec32480330e0e030c38c862d2bf214fc51347198066192433d87190e0e1d9401a80af27791e8631e8757106d1c6605193768cf7008c33d8bda8dcb1fc4342467b80661c1cacf40a38eca028a011c3bd0046030c32480330e0e17a4057922522321fc400f95652a3a529230dc3ff2c9d16ae3ac913088f333f469a85d10c921d0c4ea92310f361e845788aa926022f021dec03303bf1c1c77c402380463c2c3f887ef0c92030c019870703be18bc3168159223217c20efc6490d0a09e2011c023015e19240ef83558c5e18b429f8a82860325cc4624277a88607260e4801684b3007c9d041df80661c1c0118279015e19240ef806f22de192471a80af03be01bc383830104b2510cb2181a108e907263d89642820b225467a4023820a192406180330e0e008c5df95130e0e2efc01a912a82d7151c25a8df91ed9008e9c98022806b01b43178e3520e211da011c0330e0e09e401980230e0e52da011c1050066008c034864902d618bcb3e8137006a57b20b5c6491c6a19ac18980690f9e05ac44a81c9206e510c3f387b10d16069c00b41c9810e04f4317416b8462106402181c9139d010e0f48281057d008e3248e350cd60c4c3e781f502d6010c011903704b31f943f3868482d707d4189806900da0e4444a8409047e094cb4b83551d660392021c62f2cfa04dc00a8035a672596a011c231007e27f44e789ff006a254c0118043233605aa129c39d035e126a11fc895034e33d2082c649020a1d949bb41058c92030c0198707020a2efca89937700da08fc8388c972cfa09644d7410580661c1c0828253272e19249bb80a3050601b41de81e9206e599423c8276877b192411f8c972a7d094e2e88649047e1c1c335862f2cfa325c9bb813302720a540518259139e00d401189e113c6254c4f6825313fa0db470f83bc84a7028c1898283015e077c44a83f908f2094c24d81af1ced0ef63488c6506da36c43ab8827219627dc3a389c1109e05dc21486cd1ada1604456410580661c1c0828278865b108c1e8423f8a8e510c8c3921e83374bfc037410580661c1c0cd80af0c9200cc3838105047e4dda180c9e30c3627fa11fc1df0cd6192411887cf05060c4c63e823f192e07240f4903703a609de3c58207042a581c9f64259a30e005a11fd35313660afc56381e90c36278a082c0af020a077e2dd8966820b0414128825924a5028e1ff8313014507264f080350046254c4f689fd13fe0db40b54105a4a24ddc051c28303ea0afa019c0c30146308460b8b4500661ce43f781050ec21ddc614879b0392214450a8e6b1c2a2d8c89f88448393041401987610fde028c061923f1b45041601987ef0146030c60b8711186a04141da86492472558a082c0a303922e6461a80c300661f743f987ef0e722d1460b8c2115fa299438885050f9e3c2c3b1814303be4afc5d8823f181642fc082818f04ee53c45ed42778d222c1c31c905f077a28045058c8719ce26a44c1867b1aae16aa11fcb99257e3d145d84105881604120efc14317322d1432481df29e208fc85f41df8c922e6461a869115fa2ad4532850517b6077c605864b0c9a193c82f83bd1f4a09da0efc64917322bf45328e9d17623fcc7238301140219046738c87200107260518c3501862d1460b871103be0ed40e486e508be0cb20efc0a3186a00cc39c8b450186305c61087651e161d8c38c94f116c633a470a81df17611c660618c21182e2d1426f81331a9633a45b181e111b230d2019c0a3018602bc0198719193a368c2f48b451732305c2ee8d1916c6072c6204da397322d1460b85dd184230a43cd8e53142a24cc51d8b630396558a64ec0af0bd2028c5ed8033268e417238cc0330ef2028c0618711006632740579053168a305c5d887191732346487d8b628e33030c38880a3006602bc829871916fe44040c584452886511238cc0a30066030c38880af20a62dfc38c9100993b3b04ab14033815e028c0618c17186a00cc1da85e903910cb61da8649184230a43cd8691075e275419646e5876a19246148c210f3627544de9271286e13a437243b5984230a43cd8afd14ca36844288e0f24e107265ed80c3182e30d46148743168a30840e48bb1076a2e6464e8b632c5a385264eca65156a2bf46108c2916fe1d0c3cd869106fe0fd44de8a1324e24f9489691f319da41d40bb896317da45041958fa912c2130c2df89c919690ed65d88c21168a30a45bf879b0d220ebc19683b506fe0fd2196cc291842)) (q (ReplayFast.packedGroup 6 0x27c4af83e9119206fc47f81e495df33f441c8837054a190c0098c5b11890d2601180c329ee0d2462183490046030c71994f6928f30243058bea8e332bbc60245eb8a0e30221a4c3490046030ca7b870b0e1a19ac38c8a5515da30546088c190f222f942f588511a6e284c50b836719fa3954302861317a6500458e8c131af606bc025967d16ee047c08e80dd01ea0144185843b0432124412f83d304060ae441c841f0e72361a2f5c7190186008c38594f706922f9460c8c11182a1e445528aed14aa192466a8b5b1b422c741b9882713e227dc4f78cfd1caa339c90d862f222a17ac0578739106e251c41c4da1835e19245f28605204a2f4a66ac7190186008ca7b8be519aa184c58e4cd59af6486a531ccd517a51c6633583490046030ca7b870b0e1a1c645788a59183e308c3a68da117ce3a5c5ae8a63104e18143098367163e2de40d7804b023a03d47fd88511426285c67e8e55106e20e44b9815527fd3fee3c595db2cfa3fec9494a6396ba308c60f874d13e227bc67e8ce7107249d44288a6310aa0f4c5c9878b08463dfc80b839d035e012c08f811d092202dc185907f1c693a5e06180230e3253dc5f38e97202f2c7c3098be69d2f35ec36d4da18c922f9cb4e861320822c7a4a3c1550faa1f4c42982a11a06156c93f47198046030ca7b8691128e30c43c88da10e32541a6d0c023128e0d2406194f70e1619246d08e97104e405c5b28373164e41060d790258d0e146c2f450179af62c9c3098d4aa003084c9db4ff990a6257c16881c524c5251e34883490046030ca7b870b0e1a141c6d08ff91d2e209c38c83670f16576c4a3967d0cb6352c3098b231af606bc025811d012a01447fdc43b04320c2c1758a1104bd3fe628386910c923a5c41389471a5a352c2fc85f50c261b3459189bd1af633f44af8b6106460cc46658b972a1a108c4f3494786ce1e2caed967d1c6a18bc316853f1a96184c59181af0096047c08e81590f8e060402880b725624fd41888213128d3a5e3488e969edb187c5914f458516074a1a4c023018653dc1a494391c6738cc73bcc050c162f9a719ce771c66303273bc507181238ce3058d4a9c0b185c60443498046226406194f70e161c347028e770c923acc7198349182a2ea45ad879106da34da1a4c5d10cd608c4348834917662d9474b8e0a8693141c57c8a6115622ebc5b0836d104e34dc4f889fb116e1e943d38cfd1a5222ec8848c3f06913ace6bd85ed0bd2038428d8fd69cef57fc2f44e33983e30446118b5d27a62eaa702c023018653dcb4e8023018653dc6d094209bf305740af834e9b43030c01194f71b42368a6eec5b70d09368e5ec850717b936863028d4b97d6141c5f74d199cf6210267ac38508660d92674c0ad0199008e0118ce90e0e5492674c02321be33a401180c30e2230dc5f89233035e55d2674c0c30046306c6128691186e52ec4f88d351c2217a4a294c9d80de07d4a414c6b9fea4f344514c5b897a17644af832b0652228a212c007065206f41dc83bf084a049a541c4f111b9289e0de92c894173c2c13b49fd85ae20224f0c2e1079508fe191895c821b0c3c3d892d880670c5c01a810d020a08fc69f81ad006601ba4b3c84500ce21046998e7b02b64f6a4a7c1af26bd1fee296826b0e4d17769a98435092d0ef669a8d3b1ff6257a0b5c01b01c900ce1c881f504bd008e011816b077a00cc2ee8745abbe17a2019c3bd00661c1c06183b48bbb1d1491f43b5a25218b20b5c02301861d84057894f076a308460b869112ce2e642ee8a151426286c706894111761fec5b189e117b63f944248bb11d3221042f8842728e21f9444481610242302c037816b224240dc4f48b25016e4a3a3fdc761015e43ec91e87fb1d35278619189b592c217145f645dd8bba259e3b080af12ce41022eecb991f7a17724d4c2af1091259e29f85710ff621024a7c3b5004619243b08e350c5e18b429f854500ce1f94b1c8277288a27a4098965b00dd0ed601183b500651cce1ea836d08c90ed63b080af0e0e0ed225ccb8b06462d521dacec11369008e061802309721ccc60b83b518691c6638c88508e6700cc38380230972030c8af873328563974a064733aace1ccc307861491b3053c794461597d2292457086148e67290456c8bc30c2b1e6c4288da12a6d12e60198707294a00cc30a80231842030c60b8691077a1ccc5cc871910a221547de878b08462ec425c8b7e8c2b030c019870729ba0ef401987070c2a285473595670d2238ca30ac61500661f7638394a48c2b1ccc01186150066215421188510f161c1c3078b8b1f7a2e8c25c8c488e670ef406180330e0e17a4057911922223c2a30ac3bd004600cc3838615294a1c1c5e086910e661c6638c8a148e671c1c42888550f16108cb5184b916d91c667358e328c2b00cc38383bd0c2a52943838bc10d2200d438c8e97104d1c665a8836d16da2e7c21989e686930f9c1a44615814618543b193928c2b43540cd806f078e46946a580ae877b00cc38383bd2b4112e61c283170e0e00d444a8499092606b40d381af00de420402782b90b6a097c10c903287ff076cb0f43499b6210ac865807f029e4eea086c035062e0e4444a8409092500d62dd90168047030c019870700462ad457e8c21182e2f1c61a8691006a30a43a1879b0c2a2f6c1a48b6307fe) (q (ReplayFast.packedGroup 6 0x41e601180c30e1a08c4385850504aa22cca1f8caf2bb619ac83c8bab16ba30741b6873b21fd41e606180230e163fec38682310a0a0954459943f195e576c0258349210202bc2f490790e762eb45af8e0b13e227dc4f78d351382339c7b08e530b6e4d3c5ca4ffb80460d248808ffa91d744ac4758ba0a257414c7054a6f94de2d4a880c02301861c34118870b0a0a0954459943f195e576c3358ebd0e7242045d58b5d183a0db487fd22b104e421c69b89f10ab215e44e380490e3e26044bb8a4aa1031ce406180230e161c34118850504aa22cca1f8caf009641e482985ed24b617a441384d7099a5a041b396070f06584c15d82b720ff085412f4cafabb62be45588c1f175e2d84613836d195d22ce12a83490186008c38682310e1622cc6108c2f16c62ec483f83d3210222741ad8c8f10810d6e3c8869116c62ad45328b99084e0c8c7298a15142638344b089411a863524254954f077202cc0e182cb06b54206025908118de06ac0b0811f07162dfa840c7910d2202bc6c385e9269e2f6c5cc83231ca626d450a507f804622cc5d883491ff6008c6178c210f22030c385870d00960d2475e873918de1dbc83f8b991ca6410650a8a171cd6383472a9040a0ff04cc9bb86570cb6511414483ce9d7b21241a448b384aa0d2475e83d320fe420401188b3213b22744208348a1330ae415a825e916741fc75e83d304aa0d2445990818e7231bc64790bb20f24262459c0c300461c2c83f8ebd07a61c340258255069202bc6c3934f0bd242643c89081082e06ac0b0811f06ce0e2c459509995e22aa45d58b5d17aa56bc5c9836d0646209c85c89f113de032c69d894119ce45ec7295081a0e21e4415a82b913ee27bc4e08ce71a86081c12f838b053141fe75e82550692030c011870b183e2ebc5b0869106da209c4f889ef116e34d46738e1120fe22744208c6f02c217c474d507fa0fe20fc6378c8f03562e5c34486491ee541fe5d78d87269e27345cb4ebd8692008c75e8ffb913a211275ec2550692030c011870b0e1a3af475c81ab10921ce47fd9063217641e2831cbab16ba56bc5c9836d07aa0c8c41390b913e202fc4a0906302c541e606180230e161c34025825520a641c682f8e0b22a1417e5a9905d8c0a2d52829c79113e227dc69a8e55138241063e9859d1ec13fee0d5806900d6012c099937702c6195c32d80dd108a19f478a8367104e27c44fb8d3513825a747b0c6910f2238449364f15823a02540288445212d3af65d78b6106da209c4f889ef1282339c75c8ebd172e109c1ea83231ee642641dd4ebd835604cc0b180dd09493ae663788489d37302474bc61717b1375e5c786171711273621383d506463d3a12ac3490186008c38689cd04aa10341c888491e2a3d8212ac9cd00460d24061870d1d2e2dfc1c08255113a21144208403227e10542b48dd72d61095606180230e1a27346178e9716fe0e041a48c290e762ec461087910d2209542018b991ca628545098e6b138e1abc38f81d50a5a5ac212ac0c300461c3412a95b298f725f448042558046030c1a488491d4630bc614873b0e161c3412a8c7a9d2f27345d88eb91842008c61787910d220d24061870b0e1a48f444e8da100d63a5c87d94f117321ce47298a151cd61abc0ea8e9a9d732734011834901861c2c38683971d72103475e88491ec33a8c1a68dd78e72308434881d503ea1abc03789b10ad2339c6eb940e9d73030c011870b0e1a012c1cb89cd184230bc3c8869106922ec47598c290e763d842018b991ca6285450b8e6b1c1a395475c4f61985e30a439d804b072e2114424889d1d460d3463dcc210d2207540fa86af00de26c42db856f198631ec2914eb3a47a22747198da0939b0d2406180230e1a27347b0840d23220e444248ea3069a07d4759806e9ec30d244e680c300461c3478ac3911e2a10341a64f15872207ac487840d10921db4637876f1e2a0354b13854724393c560998f1503353af61c8840d0096212463780db1d7927361a48023139a22744208845227e3ace2b78c78939b0d2406180230e161c344e68d7b1d6617b42f480e1015e135c6d0883f0f0650fc0fa8e112b6626dc4fb94e0939b0d2406180230e161c344e6958a9d371054ad98f610c9238d403590fb082a0d341a9824d01aa05644d186310e56074a74bc06b21f601a4880819b26ee0b8414586570cb64c724e6c397009638cc6d0943f1d3644fc4e6913f0b6e100c719804b0a463db42b887391d2e589c93b4f6d8a6e14ec2814e9b90921ce41a681f526f23a5e0ea81f50d5e01bc4d885b71986148c2528ff72d39368663780af1b422122719c39701b606ac78b4da1a47a44fc41f8d878b6e3a6a66ad5db15f22ac460f8baf1646309c1bc8caf995e34da62dcf6d17b10d261a490df069230e40118c330186306c61294f70e1a08c4385866b19aa209c1b38d871b422d9c5c18373165206bc025811f17e2181462d89bd06ce1d343488abd14da38cc5038e6b1a36076c19989610bee17342e58d450d9a22943ca91d89c6729b4582927512e620e441b8b9d07a60fbc8658433275a153c1e4849105561f1a62dcc1b184a1a4462d4da18046030ca7b83492af2008c06194f7069235eca644d87904e2264b468eb32991335601183490186306c612869129ee27c462dcd351c2227aa0dfccfd1072) (ReplayFast.packedGroup 6 0x18bcb1c83c708a5008e0118063018615dc607835f069232245ef87190bda17a42b7968117061e0c2198a7e8e33018c2bb8c0f19124e4c5ef434980c615dc6078c3706921c64637861717be42eca7748eb938239543ca8b03058a1f5238cc35f0aee0d2401180af139e018c2bb946286bf018c2bb8c0f0186306c0118c33186e0d2444e8719185a0d7cb46922b096e185c849435f986e0d7c88b4719976a306c6128691247a2d9c70589f11a6a384438c48ad818a31da38cd3eb212515de0618063004630dc1a4870b0e1a15dc47595788aef19ac0618063183630943488023186630dc38585050e1a08c45da8719185a1cec3c688ad16ce5a347058df124564fb484389f703b615642bb48ad985a2ed46198c1b186e514c2f48d7b096e2ca41bc922a8aef39544e087d51c3a0bcc2bb471980c62ed40618c1b184a1a4461b8abd160a0d24456873918de050c4f58b671c1627c469a8e110bd22f7c38c832723a527ae1a480c300461c2c0318c37115a31bc3868eb329e2588a350cb9d07aa1a82456c0af13d518666c68fca86bf21144208403227e15bc2b48255ac4e17c2031c0c300461c2c12a8c170e1a0d246218c11182a1e445528aed046219ac031943f1826186458e835f16b60dcc4138d3713e227dc4f789c119ce379c38e91f30b0205dc16888ac86bf0d7c459c40d23210d7e5d48379104e27bc67391f3084657946868d5f02660d7a30cc66b0f222a94576823111d62ea430c8b5b1c160db44f889f713de34dc4e08ce71bce1c748f9858102ee10a4456cff90bfa22b230ccd7b28410d7e76391f30c92108caf29259195a18b2031cc11182a1e441af8b5b11662c741b9882713ee27bc72a8ce70c322ea44468a630e7231bc03187d5035a2ddc1768e6494c722340578d8726c518666088c150f22394c5c886190ede34049bb48b3982a30441af8b5b0f22012c4758ba91c1627bc6738e53172218643b68c6f0ede323c0d593770cae196c78a838b16ed18660578d8726a10d7e6d08e3329e2298a12ac35f11660954829861892b725f449246199166562a1d5c95b23e50d7e1af8c21004630bc4598b2504aa030c38583ab18163ecc39c861917b61e442f485ed0a3e44548208d010c5d1c66348871896b3323c42249cf8be250bca42853f2c4d1c6665f8c770d590eae1af8c21004630bc3c8825511660d24061870b07561ce4637958b0bda17a46db911501ae147c2668bb10c5e27a482086491ca621645cc84231d750eae1a4835f1842008c617825501861c34118870b015e361c4248db707a64d3c1ad8bb086bf22cc12a802301863ecc39c83ab1552307c5ae8b1f06e6209c4f889f713de34d44e38e5519ce0d7ca1f95db183a1ab484387d524ae37dc42985590af6340c525896319050d7e1a483ab00463ecc061870b04aa22cc38c8c6f16ba2c7c1b9882713e234d439c861f17aa17b42f48db7222a05840ae80d7096e133431990630d6a273c39581d506be3aea1d5c25511662d641d5905317a10eae01180c30e160d2412a88b30e1a14147d98b592bb60eac39c82310cd6316c66a88271c160dcc588888d20f2562a66ac9f113ee36ac69a8e551382017465f87d50fa635246a181db058a15de2bb8049130224141074c5b8d22141466a8c5b111a41e62f685e91b1a5a021d5c3ab20a717b42f4911527b92d664598aa30046030c385834904aa22cc7d9873918de050c5ac85050cd6414c6d588271c160dcc6db8b109b571e444f889f71a6a39544e08d51197e4abc4ba87d31a92078c2ac8daaa0a71a445918373104e27c469a8e110bd2443a5accb6116162d6430f8b530bd236dc28f8b4f20a60de44134dab8aee36aa7fdc88d10810eae1d58b5297a33fec5e88b149ff7187c30b8b1a97a3189430f8bd09f6722cc05785e92b153d8629f8e2a9ce722744204b59a1da2d62702cb4d06e62c3a657c283158d22ce1a480c300461c2c386804b11660e744758caf184230bc3c88e05185239cc324862d0a5a4ab492b89c91cd638347b04e738e76503c9b596cb142a081c1768e6b1ce6097a75ecf951f6532be06180230e1a1c2c1a488b311d632bc73b4cc784d632da657c0c300461c343858349116632bc7028ebd0d2223ac1ce804b188217a426b8e110f0626c418882bb1986331c12f4ebd8046030c386870b069222cc05788eb1d2f17a46204e058186008c385834911663a5c06180230e1a1c2c1a488b311d60e740258ebd18de06a408f80dd188132be01180c30e1a1c2c1a488b3195e309c34888eb1c0a2f642f685e901ba135cb408e111362339c8f980af00de108c53f4caf995e3a5e67980630a7e02bc2b885ad2a4d32be4758c09073a012c4248c6f0352047c06e8e9691d70e74025888d035e367434486570cb602549f08050916732bc01188eb185e22cc614873b1842576c061870b0e1a012c82095631d8d32be01188eb185e22cc614873b17623084aed80c30e161c340258255069241047298ec723e62e64324842316fe0e2c65783c9269e16dc6ee883f015e15c47b68522995f09ac0498a11196e097c4e4820714df38346ef48eb804622ccaed825520f223ac5d58b5d06da506c69b48eb804641e47fd80c30e1a08c4385850504aa22cca1f8caf0096420439c82bd1d4601bc2b78a6f0bd223aa840c02320f24272537c5e914dd))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18bcaff868902f2088a3e4c3d5217112066208033113e298c24087c9011a55aa240ca63090218b2531c023002221bc979956a913f023cab540118046004440f96ac855f3234157841c837f2ddc4f889f7138233f469a86911aa2227c7d581be93ab256c08e8095089e01424adc17d030e04720dfc1bf16fa1d3468d92af1c8e49d42af8ad515de2e820dfccfd113e2e5c5c28c670d2233f469a8b9715a24acc68d8839037e4aba44fc83710764acc3a683d7175d21ce4ad81e68fe7005400b9169135d11ee1c8957e802300cc008877f27250046019870b002211ec31747ef936e27dc705447baad605e48124011804600cc386870b0fde227c23d8010849b0c442484011849a1f0ca5e801109031ca49c9424daad638d43178c9f02f204dc096853f010e01bcb1c82812cca0c4415e824d092111ee44f8443103e11ec24087f28fdf00cc38588730b621fbc798877f015e1c344ea862c944f055c34349d58b1e254e974958a90e731043f7c0331e621dfc05787ee8fe74bdc5514033806608923f8c87312cd1fbe04782228fcf325c04347dd82f23a42019c02300661be440f8c488f3f168c2f44577a9a20f1e39892190d890cd62b785e884bb3c2ca21403380660896207802281870f5c67e89411c8e0ee439c90f28067008c06182250cb200cc77c85bd0495089662080338046030c43f803317ca50e432c92390c1e2efa019c023018621fc019865924720ed2019c0230fba0f1c061802304ba1f74112887f12ce00cca1f8d351c22514467e8d35004610e41d7887f08be1d0c5398f511ce23724918855f02aa0f4c15285770cc2198c19a95550032005c860895303c2004a2bbc9d50f1621ba12ec7dd004609741e3c9f1154635ec40f8f8884bb008c061887f12ce514401180c310fe00cca1f8d351c2233f41128dc904ba0f4c3308663297a0cd6011887f08820c3c2bb8493092e3dd408885f084bb27543c583490445089601180c310fe00cc5f482250cb248e4b664225806647fa0efc37114ed030e0118225018627ac38840c38186077a0dfc55f054a055400990cb0bb206fa112cc4101870cd412e80c300461e7c32c862f247235ec316813902661c440d8868b0fe21f9c2b2886f24a201bc1e381f504491e7e53183348ce7005c00c89ae866b008c33989eb066a3102339cef9066b008c3cf865900461fcc3838ea113e2141412e89670ba200cc19a8c19103e19ca19ac0330fe61c1c2e88ea113e214148ff8cfd0fde3a8419a89f08f3f1fcc383802304ba259c3cf80c28fe7008ca52865907691fbe5d48b5b18ca1ce49c9425d8046217c12e4673a3fe2e0419accfd1a6a50fc3398a731aa22a4c19a81e115890976011825d0fe61c1c01180c310e61e7e019881f16f60ebc5bb87ef170218b42968ea113e2271c67e8d35287e35043398dc90e8629cc4ea8c530056157c0aa8725054a1e7c5648a268fdf3a844f88cfd0fde33f47388b8098a737bc3398f511b921d0c65a8a731aa2157c1f783e70e4a1e7c0ed8ad525911fce011887d29491fbe60c8ba91b622d6a061c02301861fbc3f9865908ad1fce06187ef12ce31023f7c0230fde1fcc4f5c5bd28251fce77c80230fde1964061862f247218b488c85f11d22060c0bc8e0110dd1fbe62094510066529438387ef104e1fcc4f58ea08fdf174401989f119fa1fbc531cd7b154527ae5518367015e15bc06f93270f0d1fce55194a50e0e315475047efa87e529428287071d423e344f894391a7634d46a087ef06be561c3a186ab1cea2d7a3f7cd351a8200ac5a68ad1066a2e52061c023018609763f780af10fa31e2061c02310e61fbc057887d0066030c4f88cfd0bd254247479655284e0d7c3a18b5f180e47245eb40c38fba3a82019c0230f5a030c3f787f30fe23c2c3b1803313d6097421c89e693d719644e7c1ad0d150976011834904ba1984a5e8441188215de90a85ec84bb0974620403381861d940118577006619649bb403381863c2c2bb813300461eb43b287610e7200cc9bb8c6d0c66198c62985470dca4a4495390e3002e52944d7870720924302372c44b1efe02222bbc0c30fde008c2bb86590dc915de62080c31e16008c3b087390066097432c94a50e0e3a844f88cfd0aee0d7c38cc81f170115de5c88b930d223d6a1afd58710710976317812d2ad5030e9c980c2844718bc74885f08403151c11140c383be008c38880c30402097443f87ad069209dc398931329aa21ba12ec7ad10fe0d2413b89a50e3216cc71c965d0a8e39e400a92168403008c3d684390aee1cbc9c8853f07f6425a061c0231bd600cc06182010e2202bc011910b00de097432c887d0b7a0d7c345425d903e2e048548f56840300cc0618023272204cc3d68731230e18bc14586632ab9030e01180c300d21eb499082af1bd9030e011857704021eb481b806d103e38e4a2187312cba2e042a380c304ba5872100c0230aee10643d69037040201b49bd827d0f5a207c42f9443170238d431796392c391c663d6887d0b7a58fa2bbc0230f5a4bf2019c0330aee53c47854577815e17a4019434988860976331886e806700cc62040c390d6207c061403380461eb432c887d006a21bc372944329a21cc41a4843908123a7490c8711069a0974019435f82ae18ba1a4c87d0f5a196440f886f262a534439885470187) (ReplayFast.packedGroup 6 0x20c26f5c62f1dbe4fd48768fbf1bd62e82876c88f10620e8c6d2811703561e0498286be9983109c6604fbfac0a2da4ac38b6f146a2b345428b8316963efc58650c18ebe1afc360955103f607cc98d509d8ebe1afc360955103ee07b498d508baaa21afa838c9610d322dea7fcd5511f8359cc90c87349c671a644b0417d82c605f40db438987123f526c3c8931f810e263ee8389214d33061eb832320e10e2640d8388992b51ec283906e87130e245be88171c65303620d85210966163c2814389981a223c7fc8367214632541c49239072a0e7c1d0908b2c0a361c6608a1f1715361e50f8be699831a4450f8bb916aa330459b4c95903630347fc90a306ce361c5c98b91170a1a4484b839b074641e45a69605165e32545c350979716424e3038b0e9b0f2de46c38b76a1172f943038b1c9b0f30347fc90a30d22422c5d183d721260e6c1d190791b0e2ee2849cb1720f218745dc508ba14641e4840c60316d941e644792389ff330344478ff8a02b340459b4fbf884e41c278cd0f1202a0eea606c817181938e65d18deb8c0e2c42606ce391bd617ae6068c03180a17ac6074deb9bd63c645ea4deb9f7e38e46f590ae9b47368c5e9507186d60324831d08b221138e671c907aa0af1714820cfbd204b3e5450950239282413a7e5c2b900dd38e67df8e39103642a271cce3920ae408a71cce39204a0e7c1c483a11f962dd2812c8911ff138e64488e3881cb02e40ac80e4a0472e245ee8bdf179a2e8432592bc9ff30ed44184cc187ba33027e5cfcb217e4c627e5d0bf171138e61da8c4d872a20c21dac3b5002217b431785e902b202bc63796808e1f3134595401180220ed43878e39110a21144208ae702b618ba7d9c8451b4e44fa387c011076a1c3c71c8885108a210415e8ca7082e057c3444ca7908a329c6794e399c723dd274bc097183531a6a208e4e8e1f0ed40088c691d2e1c3a634c885108a2104634913e9f2f221422b470f80220ed47ad870f1c723dd444288451bba44fa6acc8871ab13e4e40d8f7596ea2dc43008b6e9eb7220c9b24f598c0e2c7a700cfa510a50ed61da8e3916f1316e5ea8f19180911d61b78b0c876b316c70085a30bd211d41da80111c021bf437f95912b62569466a86ff0dfa025caa14da19b422efa7abd66918653c9e618879118713c5660a879118353ace047965e9d2f1c247964e8f97be43d45f849d593aa2dc21dac3b50b4617a474743b59d2e3a3c008870907693a5e74b8e8e9d3b576c3c68c2c9d2f11d438780110bd202bc26b8789057620b49264e8f8022380437e84751e5a1bf4414862d1cf31a14732c5870aca1702700ce011faa004271cc81b0021380670087dd002138ce2838b829c23180c5e24e018022205c00884751c0137b66f68b9c9c03206cb268b828ce700543394deda95a2e5a6f5cf971a96368c28394229aa3206c5bc462381be0e6c8db447580221c0c23a881b16d911d66a88475295600446a88475102e1c1485f881b1af636ac3118be29b5718445864da18c062f926c3cb3717462d541b483231981354600887031a83206c5b68b710c062dba680c36f198133563018b868fbb206c5bb44758c5e11d43ee85ec991f2fc43cd8be89913180c5e04c7d97861e6c5e54c77a856306a62dc8170021275670689d498a705f434649d59ada2db215fc1f7057d22b671a89d4844b032c456401180220892626cdfb169d0d262c9854a8023008c0088875189e0d22577c1f923b50d56209835495472f945f5925717ce1e345f54349869257a474b4a439e3a18bc15c889f82b601ba1a4c01100460d2443ac87508ad0d2601183490022217422b4719a2062dd2240c8771f2508d62af823488a72d6c3488b5c869300441a48c408523084c148435583ea56ca1a4c62f2ad638d4316812d0a7e31bcb1c401180461c64011803308a61c4c1a4801106aa3f1424086f191024a8434444819f8a120440f8a4313e22df467e89c70c5a14b45bd873d1c8e092c5d54481903e2da2229c0110e02008c1e3c81f289d0d5601183c70f860d2400880331e620d542d18453113e28cc36282ad03e231f44ea44538032005437843c780460d2400883c708a61c621e3c5a3011a0f1c3b58a3288a7008c1a4801109023cc42d1881f08a61ce435c91570c5e3a440ab815b26761a241a98827110227c467e835f169a31945c244538e5e0f1c29f854708a618ba531c7c11e4d28ce987862c944f06ac3434481869200442d184810e0200ccb3e862d0c5e14fc2e08a2700dd0d562d18fc506aa1c4a4ead241010d227e8ab8729025a18c21aac355090307dc811434986923102229d6432bf602221a4cc4d0021092e34c8f588447151451941bfa2ae15da008c0330e16004424082232a0e008c019870b00221204111870d04960d240df958b1bba012c40f8453034a1a22229c82706ce4a6c04a81af035641c491b806f0f860b8c16e909903ea4df20dfc78b044608c44f889c7103e06fc22987c325be48da229d43f29be51e44fa41bf8cd606fcb4e434984461f042c685970efe02bc4a9424b804600cc38580110902088c335870d046221bc40f824b2d3a0d24413958b06ce377402589d512b606ac0d78d3f00de41c40fa909906990d260df8349088248da125c0230022207c43780330e161204111808f012216c412584528447)) (q (ReplayFast.packedGroup 6 0x5fc2d44771a04a3dca378c0150032005c4f1457786d62c32212cbb317de415c61c435b91061dc212cc56d0b8500461c48011184246dc12c835b084a30bc5cc8691182e1a6452f8c3507ba30a434e869b08be0c8c5f68bdb156a2bf4532832f0de230dca9e8791006e539408085770e7249d45038a011266339c8fc901d10a610bc87588d5114a24ec062837d067d15de5bf959d1c6a06bc1c2804b0d0e3c5c6ce85b101ea02dc028930d2c851236246880c884b1a4460b8699185222545f68bdb065e181c59280e31a2d0d6e12c91b707120d6c60b8da707122e641918bed17b617146108c3507ba257440a8961140224bc4a284250aee103c61b88390e7223a2521c31103ee42ba2bbc32f277d10961c48bdb17320c8c5f685c5102a25144ae892f140225841ad8c17236e308400884250ebe15dc61b88e9942a2e641ee8323156a2bf4532832f107256b403291f91e9e19047d290eb085e0a9c14e88ef11d110961c48bdb17320c8c5f685c512c228544ae8a0118422ad457e8a651852109461b83dd107201948f991f90e961d247d244258712103a1adc259236e0e245cc835b111a329a1adc32317da2f6c2e28c3507ba25744d88a0106b630bc3a686ad0bbe20f21adcbdb17da22543018bc701c6562a12cc38918420044197825906b61a4434c8c1718523e5c78e8e9914850d6e8db825907122ec45cc832317da2f6c2e28c2106b6305c5238c2f084a30a43b39207186e3e543c88a131ca510966178b9918421e3443a8961186e2854729435ba36e09641c48bb117da2f6c610842506b643d461b435b985e2e641ea832f006e0d6a212c8890c0648e45e3425987123084212869918521a4460b869d0d362e6461a8bb1236e2fb45ed85c50022180cac58bc704b230bc7318deb0286032c321809f22ae281c4c689330bce4a348414e638d22305c19182950eaa0be489c8a07141224cc72a8fd9168a012c3ed859d0d0e14ac0d584d900dd37ae6178c3507aa0c8c55a8afd14ca103c61b879125ae394c3a98a1512663b6212cc3891842109434c8c290d22305c34e869b186a2e645d883d5236e0c8c5ed8ab515fa2994008875f0aee096461b89cd126637ac32086431db137ae21394d31cc6415212cc75f07122e6400891b70aee30dc4e6893317b62bf45328ab519822c946f58323065e0a547ec8259168a140c68b91cd8b7a3c6a76cc8c51192228c47f80c5067e0d0c1b480ee8aef1d7c43e87ad10de200c39785770b7a5542212c389173230d45d883d5236e0c8c5f68bdb0b8a308457e8a650022257440a892d140224bc4a289c107822c9441c8d09013e158c2f08603067e0d0c5e3836706d207541538b451162232402588f311fe0994212820701de1d3461786d10b7a3b628dbc389188146be3c88ebca3571d440f18cbe98b730d462d8c168b4f1cf42d34a63a2724912052c73b014904de09b8a62a0ab0cbc82a414180360502670c37719c13f6e4428fdaa34b19ac0024e9d8f9e3a72200c40124c1369e44691911b4e33ca668c58519a1466e40c943ca05b02748165183abce17a2736c0191cd945ee42691dea2df026c91a4a6394c657ea82ac32320a905069a08140a2d31a94a34402d909a00b24a7c67f129d33be21a8ceea193006486451638d024b62448c891247100de19780368fe700643f9410d8d020432379c4350de52bee0368afaa2631a649f2512b912a4b9a893c32324f91b963e186e49d3b1b2474e51178266542a887c3232899442e1c293e094bf223452f50f58cb221d22dfc5530b7d243e1bf890e947b209451e45438122150a525c553149500c64468030a1db12c491150af873a4a7a7fcc099013611b27cbc7670d811e4e3c98c5e90b310a43d388589c67192c7634deb8ebe510a606c0a92c3d0e261c48f97181a3cb262dc7670d7e3fe43604c0d8712316c87683b518190d663b383590d81303660687670d7e1b0426c8a4298b7206c1c490f5110a316c87683b50712205c87a8887110a37ac85795db16fa38cc8878b691d4e284c4e3910aa21f0e24af590f4a21718b42968b7b04961ce475590fa9c670ed41c490ed21ea22147968c0d8c5a4ab46064deb871243d444288172c0a42bc6f590ed102e43d41c48887110a42bcaed96051d4e28545bc8b6f16e218042e28e33180d3c4641f8f11227d37ae5c98b8f171651fc6f551038ad21e0a880c1fb0d8143fe2c78528a1eb115c1c450ed8712220c22b5097a12e2e2285bc33f047e24ba858cf7503f209a4132830b045d42764498830a04707e4ad94dd98b9a37627bac1f3249d0e2640d83891eea2dc45b783b51b0e3a963038b0c9bd72e543258fb68713206c1c48b809a2f4274876438990362da45b583891f2637ac40b8d1717062dbc5bc8ea520460ca41958b7d146a2b34542879125ae534c66587530eaa190c46288a309e22dc2811cea5216e0f5c81150719706576cadc92d69a2f205c1da888f20f24304879948913ab5a4440d8d1728962dc45b785c513aa2de268bc1f90732493a4eacd17216241c45bd88110f362752858c42707ae25645038a1508ca391c42982ed0e7242c2879c39b106137ae40d8deb102e2da45b58b792b0e58145c1842716fa1e44811ce532046284a6f5cf930712206c6f550ed8ebe1afc3609551224d37ae1da881720f237ac5b84fbf8746) (ReplayFast.packedGroup 6 0x369c60b8779185e1e446a4823d10b613c48758963091a36dc614448da4ae372c299426f8cb230dc32d8657288a17143248c3504de46bc617426f87ba17147ca8603178e284c4de8ab515fa299444a830f0b7a3adc406878b0f621ce442d8c29107a1c84320864304de08f47d2448381d200441cf8659186e018c5cc8bdb17da1714610864909061a4434c869b0d3a305c614848d1066291c3b38c5b040221047b2867d012e14a402594e2891b30dc5d8842707aa0c8c55a8afd14ca30d495f92bd1f7a158c3218a15142624cc67e894121e23b62241cc3720822ec21cfc0e918810a4e1c593b881d3004449d829301d2093e40d8b6881d3196432b865b0c92093c0748bd517ce32241cf8c2481d3329c348869921464a5c1cf80e90906551c1ee80970dfe361c38a8fe70f2221445098cfd10721ce4845952689071a446d040e9865e03a46d086f71a2e3f9a1cfc893065e123404b838d873e3b92127c8110cb2195c324832f049e2214422884107a60af474c841702be12a41c68bd5184a2eac7b98097142a24cc1e08b1f1e724eaa1c6c88510221a4434c8483071a4eaa254c35b00ce50fa1c6c38d110a42d42548767012e3ce47f344a99e2a2ea442b8a15012e24cc79c8f18890740bc3b38bd2871b306c3b38c2c849f204432c86570cb619ac3248e63049e29645789293184a2eac61182c12b5e4af495f88550c82190c5098cfd128243c47aa835f919a246c846424f8c9219ac32c8e6310220cbc3488699049e0e34aa180971b421bfcaa38f73142633f450a8933065e0f7471d835f0e721b040ea84258bc20d0a1c6cda10dee345caa2424f8c9219ac32c8e63065e106440886570cb6093c86b8f73012e28545098709126633f44a0838d0d0219f4212848317660f541e08b2710360e8c97b4483865e0f741af87390d7e1b0426c90bd099e07540fb81ed0a520d0c037803f017e11e60988162884b1a7434d869110220cbc60c95e517522bb45528a55182a2a6c1ee806521e2190476c438d8e1220c479c838d1d4a2dc2127c6990d220cbc44787031062109423c81fd0e721d7c61592bf175907f64478703106216f46cb880d0d82005c159824f03f911e63488c1917522bb45528a55198229d2212d3a9183630b43af8d968527004449d86590cae196c324829317aa2f9c5c98c250b8a0c8c7ca895d142626c4212889308f2308cad5931125121de48c88c11183a307c15e8cf31d52440c2b7856d09062f0223ccbd517ce1714197847901d23d6223ccb9307ba3094191895d14023e545098af114b22aa460f92751d7a20ec032913710aa158c3cb8fa4884b3ef45d5438f8e0a3efa149c0111276196432b865b0c920a4c5c5947f173a4c5c1c78b8917163354a3f832f091a2e5c3c88851103628547428960871f2e745c4832f071e22144208845057a105c0af8cd50e7222145ce90b50d1e2e5c2ce87911c610e3e66a832f071e2e5c3c88851142a258440d9604871f2e145cd832f111e365c38187391062319450389612c0a0e3c8494293802224ec32c86570cb619241918425110a21044228739057a0a4cad593110ef233cc3e291030a9e15bc2b690a309061bc45708bf115322ee45f58be5191e2fa475484c125a626c47d484a909da339c4e2885b08f22a8a378c5c51c2224b44af8e9d1382272c509860317862f2c3788bbf1f6232dc42d8d43166609ac21182072325120e32b868f2a2e120c4188709129e18cc281801d14d50a4e4428841108a0af41e9832f1d32105c0af816105264eac85183230ee241bc2e2947b17461e4442b8097142a4b8c49983c1162d1dc6191895f1426435c40d91070ee22df21d2c83110360e923b8c79110b50a4e4428845065e210415e841702be1ce4191835b0ec2428c85a877117e22e8c5dc8be5191e109c260885b052628523b8c5c512be284c3018b9f179631f442b4425802224ec2128fd4891b03a438185c8884b0cbc32d86570cb2192421290a3112612343b88c95148234046828be50dfe56c2682c5c50c06550c8d78bc49a033ce437e8e9694831dc452086ff0e12287c5f24c959126361c7798a4187ba0c8c197809720de3414ad44771864632544ae895f1402284c71d806524ea25cc320874d1562298457c9009186512361978425214603a42468f9d0c061dc437b8703177d1dc650f85c98b7a3cbc2e3c04d15a503a64498d87035e0e844a287051b4a025408f811d01e60144074830f08764852246c3dd064612343828703143e2c5c59b8d01177112361ee8323091a4e7458b85c717723cbc80a45c79b2e3cbc8da87390ee22cda246c3230b8a180c4ae895f1402284c71d806524ea25cc3208739091a2f2c56c8a4115224022246c8930b7a48cc24691b4884b0c8c3358e63084a2b845f88a4915322e8c5f792bd084e0f5432086431f7a2854509893312c233f44a085c90b8e176c87883b9068623240de88a88ee30d9c73f44258b8a0c8c197842512ba257c5008a130c060d7cb4287391e5a365c3b890d69b2f223c38185bd1b2d3cb65cf8fbd17953c665d483c11639398e1918ba115ba29145ef8bdd07aa4af421392bf1f7a158c5098cfd12823c6249dc011127658aa6f5d2190e61329ead59311287d278e5098fbc9277205c94c832f127642fa4a2c3a1236924ee79688e980961c247c086670312))) (q (q (ReplayFast.packedGroup 6 0x18c62d884f926ae576218ec885108a101c9a785b71fad08b61cf8d410dfa3d8418e86c3009a0e94116809115a619f464b88f4845b1b0c18e839f1ec2350437e8631103608b481d92370cae325c8514631873e206c31846c3863a0e7c7b08d410dfa206c361808d01fa318c648813b017a03ac4f04c91811a02446488089042607b4a6d4c918cd6133c35f8ef30e724b343c286490a9e3a3ca018b81142633f441c883702aa32445228add17420fa48654c919c72319480a4c638512318c6488d5d011132462a38c9098c74c347bf46c39a820e7c40d831d1ec21bf4318903b246e195c64b8c63218207b45dc90930d863b5c26c96bd00dd43067458c62a1272ee464a4c6398c6133c045503b9ec2196c09c903a8c631b9491b86570c611b9632d86e4863b0e7c7b08d410dfa0c7477290c1012243cc47a801d0276278484483d1084201ac2a5909291eb3f8414283c907a223d40998c950d8143ce04882891ab60b9c8798d5d1fc143ce8798ec49fc33f842678088a1e723d4a6d50c18dfa206c7b08ee5045a48dc32b8c97214659f491b46318a8a18c2851d0c121e643d426784d90d7a428c04550f5a50e1b0a879d2870d81430686086c30d7e2ee49a650c1899e136404588f50d82428eb5e878491eb289447a934c863b206c37e839f00963efc1d1831d011a02543408c9701fe523218ec31d045e07b476b922104d1424e1e28632a11f3bbc3c050838f0242060d6868ea0e30f2c1e4813302763704afe506f87a63b3e76788549ab70a246ad5041a28e4102527c2bb149d415e772845a977b2ef418c50558b6a1a12820cc95079140ee64b80fb031a0684847502f85b6202a80acb0b0c0e2d525dec2ab177940262dd86849fcf2e445c98b9d172e141c5cd4fd5860e17727d8c3a1035e02527cecea91f2722145ac4f61910a4d2a7adcef30d7e15a40374f5987424e12212c42517cd322658f8b230a0e2c72318ce35192e515c64486309e9f07ec5274f2d8ed64dda246c48d17553c6653384669de71b0c15d86be9dcb04e43374ea997063c4c5bc46e58dca04e464b8ebb010d1b96046808f0dc92306a6f88c118293a96619874d18353a665ae8b6716ca4b745ad4e97937a379a48eca5d155a2bd448e4aed94aa2a94576891c9cc708bc1334e5f861a38ee10c82669c6304cc4f0c9e1079d3846406880305ba0c626d1c74316bd368618682669ab314a4293856b0b85345e2eb833e9517576c5458a15142e383472a8d471756345c60e4d51aada379a6a5d5db1a022dda68bcc1f167e341639d8dfa9a032d2c5bd8b6b16fa4f0c5964cd5909215c49a74ca788b60f22075c16101d52a2e5458b7895372dec5b58b7d15362cb264dc2b90409325615e842096b32d644204c919c563224319426d84da20ea647c8871b193226099915698fb0fd450948c198222ea459e8c191182304a3b8c615002e322c3b8435f86be2f5262dc7731d552ee603580690f092bc603481fb19712a8e928806f02664cfa54dc2fb2d9529d61cd8a5e94d71da47b04a5fa4a2494c1a781fb01b601ba520c6c5015e1b02507d089051d27562788c9a92771bdc74f48f582660f423f3d03b1c29113622687708c2b185409d8c908ee304e475d808d0cc61f9c372c547243d18563e182890dca151c39b44ed90aa2144211878b1efd120e6c18dc887131bf441840358712206c32c803516f2356424144259a962f921afcda317bd00d640d8b791036428c1c486571ab219641ca88930cb619241af8bf117de2f949ce8615061e1ec4086849b081200d4778435f8712195c1af90808187030c127435f8e061bc2061cfd3084a0d7c0618d5086bf22147d940c390361dc434c893b0712192427686591ee6284c4a08cfd1022195c32d910716de030c5708a4917462fbc9ce8d091c8e0f5c04f90f1058219041af83b88187196434c86570c06275447a8b81220e19247b98a1301862daa47ac6fd16d9030e4a08cfd102243c46848e4707ae027c06186410e720ee41dd87cb04021b0416081f3211a022448d8913014e23d40938071146a23124eacbad20e230aa49dc3890cb2195c44786f721e61bc486089d518551dc640d87710712192427686590cae2dbc5b8893b0b8a3dcc3018a1319fa2df44af8b6b146a2b345428b8116da0cac1948d091c8e027c89c86fd0c821ce446486bf2a4e22a425b852d150524ee7b98a1319fa2dac5c095b91c8d1dc61c486590cae223c37b90f310361bc486089d517011bc644785bd1062490c56944ed8712196486b44c187321bfc99544259aa23f4c1c486590c92428c2128f5b110a2104422923d0e723a8c89f856f0ada435caed881b16e22df4301910716d62ddc5b68e5f141e13a459692e91fad10967ce83890cb2109440d848289531f643a78048891b59245d4448396fa2e0c5c0850716ed109685183890cb2195c32d864910362e0c5b5923717024afc30187391b2e2db21cfcf93188109be380932a80c709a413282d9045d004619780110c9203a45ed8c2117320c8c1cf865b0cae1964a228c3700c6120c13786910d32305c6148a5f186a0f742468c2f0f22025c4288b7f06160e1450a8a13043209844998cfd03aa1094ad6448d912a0c3c3af87b1100909be32c8c3700c60c8c5f685c518422ad457e86491f2a26d44ae89bd1426272450389b104de) (ReplayFast.packedGroup 6 0x163c40f881d1aba1dfc05786b31e362a5a359d4df10d2279c7c486dd13e2075464d8d350d660f2421c86f29abb0f1c2f48869103e12dc6968877269e311442488270e7227c469a956e8dfb0f1c7e286fc94d730c45b083dd172d27a65358b928dfb350437e497b85da521a37ec5e91ea60f1c26b84cd096e205c37e8c1716c630a4617873b0d262fb46058ab514ca4f744f48b990646207461086ad1f521e346bb89b11a6a17342e584f3138a276c12584c1203e25ec29949e9982e198c3308081026627a40378a9b07a64d3c15c8c352d865ae265dcfaf1976292a6a5d251153531e640b8c7899df43ec89f932e995f32bc61144b589f612d237ed1830cc6198467786fd1c2533be6778d41902e585a677c44b19de35049a98d4b02760f2a6a5c3c70cc2198c9a98a9b1c6e02226a0cd2d078d3446242848b012933be40b881d19de537c40f8c45104e27c469a943f0bd212dc356943899df33bc1e38d01909234b49a74cef8efe198c33083c71c6e34b42a5934f01022a6c0444caf983e2d745c99657182132b671a862d0c5e14fc0968f0b2c7132a61e19376992f1b0486581d502a60d0a648cdd912bd322e93a87390e5e38d4317853f2c7131d63b796be98c7594c1df43c7902e0f1a629c31303ea09a25dcc1f10d812b1e573806f10920ae436043c5878a32b4424487790ee115a551c31304d20aec4034a9b802e0a1464583c894eb0e5c9954a6b96ba0f746114a4f892a5a4c24c4a0fa24a21124f3cc1916ca45f45a3494f9f1a42e247ad63d171d0c1e1fc8307092123061f790ca912330a460b874318691f9e27d85208faf4f742f4478584361b82372c6e501291c3e85e8d588dfb198433180188de753d446046f198062c743068be48dcb37140da46c381a617ba341d1190e6d003e00785e88c631efc39b45c99c4e21422e3c83b0e9a53d22a8ca0f07a1137e40c81fc84af095c5ec43c385061d9439843a5a08e306a1c6c06b1e650e26349878f05c10d1e13f83ce863b55ec68042e18e3e154442942578f1e2f5a0fec8170069066e38483a3253903ae9a9849481d3223c1c740c39a220f241e882b51b0900d61cf88251a8203ac07480c31fa6224c1ca8389006903ae1cf8d4101d6066c4a287030b92195c448419b873e03ac4498d41071a066c79b83f7072a1bcc9ca838909360d3c6e081af01ca0f3a0cdc39f01d6224c6c68d411036066c21b843503fa432432b85b10d0907f621a843711260e240178657246d066e1cf80eb112635041c68c8f033607f43bf82570cae196c86482e1063a02bc4168cef26a615c43478f6d129d0c76449838d1b0e171a170c5b70cfe4d4c7ea8e3100dd095e075839f11263504647819b03fa1dfc3e28c971bba4d4c31783c9027204cc508806f23a23144a508631219107f6075839f191e066c1af881b0dca07f432b90c90512357407f83d11dbe3d6474784250c0e08b66448b2683fb0e7c6a080eb112637744f3419b873e03ac4498d41071a1bf46c3804d033607f432b865b15a616dc33f9353092e0f2416b82ab068d07f644986fd071a37749a9862f21ea0f2409984cf144a01bc53f87d6833729ac4f340eb873e3504075888f0e0616f440d81fd03361bc432b907883fb0b8432d8c528337066c1cf8d4101d61c0c447881b10624d1c2de81fd20f2195c32d8ad3045a1c0c12b923710162034171904083fb223c83c86570cb607f43c08133216a057c1e5419b873e35040758703111e206c2de819b20f2196c170d1bf205e116a0cdc39f1a8203ac381888f103620c42de86e520f2195c569819b045b0e9408a90b483371c0c12b92370f62202a075c39f01d6206c0cd8ea9110a36220cdc0eb10360f0c0cd8d41073e3d841708bb9045a49443c28f4f05622b1a116cd4101d608b440d83c303360b8439c8b830ad2137c31642e18dfa1b0a0cdc39f1f26066c18e82e124a21e240348caf149d0b8629f96a5237e116c1708736833729ac18e876b03360a2439596a508b50f0e40d822d01d60f0c83884031d510f0e40d822d01d60e7c6a086fd1ec20f0c361870f0b6e1364295804d0d062e0a387d25118ea1e12361c6c10d7e07cc0fd84d915451a0e37e8a7500d613647ad86bf0c5a1ce426fc6491535130634c8720878729ac86a431da9a2570422d865b26ed08b6075839f1a82206c2608709073220c44428ea881d735041cf822d0846206c075831d0d06137c1e186c317050f0e442884510824d3c1e18ca889bf0e7c40d80eb1f390c76075881b1a820c741cf40eb903608b4211839f1a821bf47b080eb17022e0c26f82f714263b9467e845b01220b84adc883907a62b1c7f0801f29d6140c4f081f1026601bc2db84d90a41137e211905729a21ce43b59157026627841e984df1d9d03ae1cf8f611a821bf440d822d0d061c3c772845b01fa0b84648813b158e03ac05e470f873e08b4211881b1ec2350434194110e1e534439c9157026618bc32489e107a63b3c747470f873e08b440d90568d07012c1d1895b08b6024434146c3a9be576c36188531426285c67e8e55107253d43f383e70e1e2d823f3d64917551b0e6118c1918622ecc5b287e7168d08b640d822d073e3504361831d863a3aa2361c81b045a1b0c75446838e12012c7df83a315a61a0c04a46c3903608b41cf8d41110a2d6479c8d4b1705)) (q (ReplayFast.packedGroup 6 0x1c843e9823b053e154c0de850d0aea01240f28903130d1f0e3f88b77006619243e1832f2bc22dfc39d86930c921fcc7ae878f145e5b2c50a8a13142e34dc73589c71caa1abc38f87210fa60a7c11d8dd70aa61284139857503ca31ec29947f3806653223f8c033113a192442284030f872dec5bf8c45104e27bc6738df717051e1e32480330bd212dcb084033902e00ca3c2c765154e20120b3c5b11da105160b3814521491dd619183c08ee31d243a588c88e1f20845b846dd96620dec58846d780921f4a361c753234d19ce40f8b6e8cc740b4737466183e61b0232cc60f170d185602481e7124e261a019c81f16fe2dc401991f48b371dd44034227a272166c53141d183a2089a28fc1cd045d0ab609383be851f0ab414744d38c0a2a62240c3d7209d11e61e990b888ef39f47ad444d997207dc037444b85f627e2224c49309324d4c20482bd02be107a1e3c6f50f0904de5e68bd9176e3cec5ea4033878e04dc4f58032871b21f491c4033806631b440b8449071a04dc3d68cad297a5112224c38d0c5e00cc30a808d08ed0e361c683c70bd2133440b86630cc2578a1d3c7f705ae1cc21c6c137078e17a426686630066205c54b925b2176282c0444081892e04442494033902e585c0408817078e04dc01987f10bd2136c26b838d0c5a21fcb1a8e7d0b66367c40183150f0d0e36040881f078e17a426d84b7102e04dc3f880330c5a39f42c7881d0b662a5c294804b17022dfc622882713e234d48b48b768103205c54b8d7b01010a1610d80c38096098a019c6ed0065020633086630186005414280812bbd0a1606188170d85020600e81370fe20f1c09d808108960f2c2a585b90ad25b4c1c640c38cc6198440b94d9050a030c3308663078e135c26680891a96577a142cc790187198c330881729b204dc3dd85e91ea60f1c26b84db0fe2205c061881d10fe0c3c2208033100a1e1c53f963a8187205c54b85e927ba0f1c26680891ea658ec1e381370f76198c33087f1102e112c54d8133050a32542109159018602bc184821f0426201c1d3851d012906de1c5804b1cbd05e64f88ea082af2b247ef8ac4827b0c349634137826e19643178d2302ae04dc32c862d0a7e205c1e38fc510ea18bc71a8c6d036e35ec2f485ed096e04f40bc881f103a1a2442e88812c721ce45bc8b7f29c227c469a92af16ed04f609e8e9121aa112491b41b782ae04dc32c862f078e3f1443a8c6d1c6a04f440b85e9096e06dc0438179103a1a1c28e81370cb221d40ab8c6d089a0f1c31781790d12220420c86870b3a205c7e28d99030228cc31685ed103e4454622811d104e0e9c4f889f71a6a33f472a8caf19161e2c3948f8b008506de87180510ce6511495380170fe600fc502881d252639b43488613136e45f491489f7135a382c6ce9290827b02343e18c9b1a8104de1e385e909b6135c09e84d302ae12040db813708f21e220dbc01b115a06da269c817078e17a4240881d027a135c266815709a6147c043870f050207bc36e9279152d147e2f4813d0902134c40b83c702ae133479896712889134e0ab83c7099a135c2698f3109b6023430a87c30112590c3c482bb0dae18ba269c81710ee43ec89f8d7b18de268c070881f06a60d3c0f583ac890304f41e385e909ae055c330866309a6036400a87c3103e496c7b380bd0c5604c40378f8308f30af415d8e18836f036424090fb227e496c0db847918dd134e3318661078e17a4266881709a659c474144d382ae0f1c2f484cd09ae04f428f86630cc2136c40b87c30112590c40f8789056e0af415d8c9b10be21ac9268d7b09a60d4c0d984971c2d147e42f923c826f04dc31743b580962b4a09ec817152e496c0ab851f1e62205c54b8157078e17a43b8881f027a113428f881d102e0ed26cccc2f182e30d43a68e128e1f54ec31743b5876a136c25b870f00962dfc7c489f119fa32bc8068b771f1227c469a8f872c0a1a445a586b121724adc1ee94c0991740dc39c92af16b62e446458c188ee341641e385e909ae42ec037881709b604f428f881d099a12dc0ab8771076a1c3c01f804b002e207c5bf965d1f121ce44f88d3519fa32bc95794388ee318543b891ca827b0f1c2f4851f09ae13340ab84570c5e04f40968c6f10ba58e209ec51f0c5e17a41e384d702ae04f485d911c827b01bc63a813c8a3f416440b81570bd212dc1e384db099a20746e28ddd0cc6198426b90bb0bda01bc05f851f0e1e00fc0258017103e2dfcb2e8f891f0e1ce44f88d3519fa32bc9578b5b1722449c60c451f878e17a426b90bb00de205c0ab84b709b6133440e8dc51bba198c33080af0a3e1c3439c82bb056e3664709cb631732305c61a8c212c5a4aba6ccd439153e39dc00b8213255e097c4db83671b31377633086150ee22a7c7414dc5902e17a454b83c702ae133440e86630cc242ec6378841015e218c3879643007d361660c8d4718451b0e3618a969abb0ea41304d41811a185409e44d3811209f42694c9b80d601a454387890a8e599a359c70126d906c69558b4a82af0f1c35986590c5e3f1443a862d0efe17a473e80af011e16c42c786850d0e14a444081572a4606c2359c5e90d66579a434c39d1da51bf60f986c48d6735041e38fc50d661bce40b840e8d671bf431692ad078e205c2f484b72aca589473e827f0122) (q (ReplayFast.packedGroup 6 0x1b3a4d7c36d221126b62de87070a51149e18b87071d6d014638188190a3d005600a881b246d011638190ce807f03740d5811680432bcc15e9206803316dc76e4015a88a005c00a8019007e01449ce8a9f0c2648a401081af023a0e1c91b4021a46e4a44a22939d0c2648a400b8019002a18144ff940b154e298c022803f00420e2c1c18fc321c6209c4f88d351f8a26bc0f095c90a4e12dc66f882125250086a22939d0c2648a400b8019002a18144ff8a9f28162a9c5318021007e0144819811d02360d940c781ab01be108c871882713f622ec23393af08d60f4c4f682ed05f63f144d685e91092097c26b8c6f05761e0a553c0170032005401f805106ce2a9c948836d06f2438c914811b273a037caac4aa7802e006400a8aa7135a006400b8015007e01449ce8a9f0c2636749144aa786ce005c00c8015007e01441bd9229231a0472531d445154e298c5634adb8b7a148a563d4452816511400b8019002a011401f85290b7a2a7a553c01700320054022803f28162a7c2de86ed0a512a6e6c38893189a4452531c0231d112006034828326411b963b592fc8a3f012c79c83a30dca023c0468ad310024be428f826894232844049825e946753c46994a2397be18e461c4a0b87224caa502cad31f021a124fcc3910c3527ae57280331609268e3258947970600cc5b9490383120472460ca231ad922b681090e0910f137c5b9487790ba00cc3f84875a1522e02439c3cf0792060c8df486b88460f24434d10716d1217e7bb8b8090bb3d7c61c47f197ea2ffc3a18bf888f711ec5e747e9a24e57148d94745a1124aa41e5471d96ea2d2c5868b6b22422da2333d64f00dd19963a78ada891f07ec037436183c21d34810429f997e1f546ff829f04661fa21aecd3b12be14241a2832711460f944624259a2e61a7c3ad425187ce418a123d13f045f135c2f941878312066a083c4fb099e1492078c06f15ce3aaa031c0f1073a012c08d8d9d020e037c1288063030e018c12880f110d2068c025839d0236037c37a874506ba006495141879dc22b4c2938d590ad6314c037406381e2012c1ce811b01be367477080f110d2012c1ce811b01a2367408380df030e09440d18247008a13ec00c918f15a6018c85881f500de16e4117425184a2041c02586f509fa14a42d6806f03ea0c448574251812203c443481a3073a012c128870910363ce4688848f28b2398a128c0f100960e7408d80df1b3a3102123c1eb2002005a0cdc6650066199a0c3c18701e2012c1ce811b01a2037c0838247243a21a40d184f900320c2c6ce82511a7e066c620425180960e74078811b01a2037c0838247243a367443481a309f20064185840d0102221c620418780960e74078811b01a2037c0838247243a10346ce818700de07d41888ee1215d061e26585270a461c1c2d682591091041e1ce80db01ff06a478b40f3985e308438e8c2881e30e7407f818701e635ec42e80db020e094438487070e0203c440f87f084a31034ad1825106c2124242ecd7b01fe1c241ce8ee71e2d061e6bd80ff0e120e7402581871dce0252011c0330045061e07f839d03463c5c06d81868fe30d7ca7b87c38c0a10920c3c1870f8606243848ec9188111ee2e28be0848f07ac206942481ff03c41ce804b01fe023c07a81a32162499c123801f2549091e1ce80ff03463c5c06d926701e203d402590b1011e2b4c0c3806303ea0d2c0378d670b6e15b4424822f9882205c1af85eb0c02109207fc24701e20e7402580d101b6041c23d80b7045e149c27c805101fe122e1858e3a845f02dc265840900de0c4411740f1873a012c37a835d01e2014427e848b01a2208407f40f18dea0e7402592d501e2061c0d180871e2e13ec06d85290a4e15ac3e1c409049a01ba1aec21b0616099a117c6df04ce12441ae822e8dbf0244046830b04ce34fc248448b873a012c78b85290a4e06a42b58409279601ba212c42517e111ee07f836383d608541324247873a012c1a7824704ce121c78b4247873a3c5c1ce8351048e07ac1a7847b009606bc0d1848b0236012c1b1821b0dbe40cc2d6852886c70d8c117809105ce3bc46ac8503003a03fa3c3cd351bde33f43498e711b9208d4460468d8dce1afa2c6c58d0b321a3238cc3951ef91886070839b2662047a30cc34f24a6038415d806e8aeb07f45c6450d96d249d45a543899732449c5b1423b970208ec317862d0a1a0b0c4a3823b0c5a18bc28682c30a5a00cc2f485ed0ace5a04b1294850e7229fc2118b8323fe0e24a1c450d806617a42f68e7d0ace5a040ac808f01224d3c1e28ca684772dfc11d850d0aea18646d395068c333f14161915e8aeb1c6411d8b750c423f145b6423b96fe14345be8b770f0e117c324823b16f50b0e446861884771e3c6fb8a2f0d261cec69b8a151426285cb658e6b138e39543579257196e1f4c11d829f0aea292c16188728e4b09d4392478780662e0a340cd7b165114365c0850d0d022dfa3a2c6e914e91a063a2864900661e1c7d9889d0d02196c3f98f5d142a22dc41394e106ce02548a892ef009631223c3cc45104e27bc6738f5d17051d162f4874509ba4f742d18133158d14363c3850d0aa71294617450d97021e1c3e195cf0cd62dfc4fa86490d261cec3f98f5d0f1e28bcb658a151426285c69b8e6b138e39549f986af0e3e) (ReplayFast.packedGroup 6 0x22146478089006a17a42f684b727ba04cc09c9115036a2ccc40c81091036042c2d491190c5a1924a078a151c1a28bca2a410b863a2dda084c5ed011217a49ee91150212042c58788850272323c09981b510360252599c4dd15ce4d42587c00f09bd0d861b48c6707ce0d845034a1f891a2eca116c22d165124b63aa83e922d9220e04b8b0e90b707f45e746eba17e2cba01ac81b16e600d4375888312ce07f223dc8451a3217b2208c08f011a1f321adcba5084e2e32033cb4116664dfc59b403580ce371c6998883108a057c73d841126ca48fc3b0873906b617b440d9605103250fc40b8869006a2dc423d8961125a28544db8b8310b642d45b68b770d5e180c90840679b8e34cc441884502be39ec2089365247e1d841ad881b2c0a205c40c8869287e17b401a847b12c228540339297216a216a033cdc70ec2220c91f881726ca206cb02835b108a39ec2f68819287e00d423d8961142a34cc208886900ce39b442d8c0080cf371c3b08883247e205c9b2881b2c0a0d6c4228e7b0bda2064a1f803508f6258450a8d33082221a45bb8b8316de216c50f8b5500ce2e8a05ec0bd010d3b8638e8b8281ef2e741918b66808303dc020485b902e3e1440c885b17f21e6c5fb4b058806473c1e780b902b22c1276ec73b1bf6277445b8adf27862d8c5ab8edd096e40fa76ec5e909bd25f613a891b12fa16fa76dc1af112a126a62dc6f918b53b4618784410931231e76888c716753b5e5a0874316793b4e26a86c49da32cac1b98f8d1f0e0d9c768888d112a22045a3882116922d0c59f8507167a2cdc3078b331f8a061218dc491266e4fdc18d4ed1961206bc5958ed11da6126424a82ed056a0c6c8cc8ed7103e2d2276bc3d31da62d0c04b8b2f07fa20845a38b3f1ab61e44a488b409da710fc2198b49012e2cba768cb09035e3a3c768801501ea06bc919938e9da306bc2da868b0cae2ce2747c30f27bd3a262068e83911a212a738ce71183539de2a380869ce300cc5fa4e6d910a3efa5d3cba7181e394c5c74e6381b60e0c1a7465f81aa021a289c5132809197632e865e8ce719cc5ef4e3b81ca0d3a71cc48f069938c63af8fc89c4f125424d82db0635197e32f80149c330e2c9da4e1791a2384e48f8f289bbb1afc36084dd09aa07dc0f6806f1baf446c0434dc58f5e1ec400a4d9fa61e327a1aec36903c21a4469a8d3b1c2a1ac48fe83410ac212f4409835c8977229425d8c869b331cc42c987349b131cc439b85690a91361e0c580149abb11148e345c38b8634b489f429fa3561d4414f4bc1978a2f245df85071781116e8dd83ca83070f3c1e4818308b535669cd85ed2122035e06b80869a974d4c1e541b39bf206ca6a0c28b079d348e3d3842d10a5273e44a89ce9a3b13ec26685209a23406c61a4d0f9646184c5f54cc9802a08849ae87bf05d532be51e955e995b1b0435f81fb194f13740374bd197a25822280c501164a3e7c5ed4c7993ee395463c4c9ba4622952645c7bd0f7e005263dc437002931e63ea8b7c98db1e3c6174c53866a275e1c88f7d0812199a3fbc56f0be106860d090de84fb159439741a18dde1eac0d087f704fa1d8c2dd88068feb04b4319427d83421eac4eb867d0fea16d43988c01195a38d4b21862f222e005413e806e93af2fc461b81a10fee1bbc3d588071e1618143098bdf21762ca23fbc7f706261eac4eb8c530e5d275e18680151e3e30020d0c6ef0f5630dc4eb8313061a24dc03781a1002a16d45f886130d1e06ac59449378ec616ec40141a193ae1bbc61b87ab034224dc40141a19e161fe40d0868e93af275c61b4c53a61e30024ebc7ab0dde202c49bc5bd29d920569a98437092d1ed63db87b500291ea64468cf3092915d667e8c5f11b6321c4eb87571a521ea441b855b1cdd019e2ba8067163115d623d8e85102a24dc84b83d50aea2c62033c60700ce4112626cc350b9230da622c03317f5030e0618d5c85570aac18d49ad809626b25dbcd1d1fad2da60d286869517076c0039205067a05446644a758e0229d2421c85105aa2152417c39d1a1d20ae3808d4e872b0e5484e47098fa211b2033c067103217440fe861d177515d61e08b6a80cf22145ac85d1103207f42ba8067110a2064417870910623e3c415482f902e56522bac5d1103215d2228c451002920b65d2914f167120ae4428b591056206441781fd105a4a5c40d8e85065e11ec6db884510820af420b815f0d1219244b08a15280520be4428b591b6e3f6c2f68d7b108a210406e8fcc905b221440c81fd247a2d5a415c88500cd170e40b80890bda170c0478e91105d170e36485ed01c220ac03691530b8620b41a6964f05760134421882915a520b636485ed01c220ac03685c3248620b4569482f8bda038441580d922a6022471b808728b201340f7834d072a1b24422884922b620bc39c876f1f0a2ddc5c18a8b1db61b247b195db142e39543e98b7c905701bc19a884881133624442839f1abe022457380e12052473a044c0891b12357c441882b066a1e0a415d4f118dd022e2f485ed0ade1f1a044cd5f1b12100c036882b0c31021e0458089010e0052582c40326aa4962563cc2500662fda553cee317a52a7e3a583ed1071298e32089ff8e9220da154c341067a054415491a88b03355c3d285810da527b64088325064e22a47f488d50f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x53c4511401781aa39ec0198011013a2e3c00b90be813b02748ab90bb006639ec3af8011002e50cc11086252a79005e04e80171cf604940f6821703a61cacb1d41259cf6027412a8dd722ad035640c8016813b027400b80b59032366a04ec8250022310200bc0330ece1d7c0088e7b22ae1da400b809d1d3620945e8968b28c2542441288970e7203540928423016a0e746bc41258f22214c28c8a132caa33f493a912f11e903563c8886110723abc5008ce710a219c45d340b58e7206a4224849505da0f4c8b6409da1763cfa00bc0330ece1d7c0088e7b0e72005c6188c33185e2e5c5b092751402339c717881b2805005e0089157002e42ec04e40178ece1d7c0088e7b0e7202d488e8fc50c923cf494b881b2806284c67e8f4b1702005ca4740b5802202760fe8c40802f1e447e280171426285c67e8e5524ea23d46f08b50802f2144324911c8023455c07380111f8a42ec657401181ce1d7c2a9809d06ce039c019801700461d9c73d915702861da439c80d5186a2ad461b8a6515fa2e645ed8c2117da00443c885c516c64b5c5d8840926562d1406d863110a2284c50b8a1919fa395489c87d5046e2704361883711921b4c36785e113aa44b464388a909e617ec4088c5f024a02d206dd01d05e23b5206ac0e7002e1d9c73d91570ed61da4b4e87f30cd61ce406d80d52a0d036e3c88a091402395467387d310a2562c2ce8649144d0356a4b8739106e1e4496b913924ea03543208ba116a6516cac540d58286035449880db0c0a2b7206dc605219503565e68ba316aa516cac7409d81ce00cc00b87670ebe19ac73d915702861ce404e803b0aa6035406d8bef14922fc45708bed17ce2e2c413879113e227dc4f78d3719fa39546738e3d0d8644e470040d597b62e245ee8bdf148a2b7406a8bd481b71ce43af876722ae050c0198e7b01ce005c2a980230cd61da42e28605186a30dc5328afd17323084008879116c64b5c5d881ad081218c44288a151426285c4c98cfd1caa180c3619139190e260c3e9804909e617fcac580ed01b60e4c08c46318c9238d45bf837f19d50276073875f013a154a098c131010d027600b80e7013a5a74610409d8ece00cc073866b1cf6455c0a18739013a2f6c5c48bdd17be291456e80d5904e1e444f8908719fa20dc89c9030813b039c01987671cf6455c0a18739013a28e45688b9917362e74413879113e227dc4f78d3719fa39544e08ce710721b0c3ea86d310a60a846818de2813b1ce43af876722ae050c0198e7b01ce005c31880230cd61fa404e8c37104e27c467e88391c8e49d41e98bb501aa2d9a04ec7390ebe1d9c0198e7b0cd6039c00b87e922ae050c31880230f224b5c04e8853142a284c45b8cfd104e20e493a8bb107a62d8c06ac37f1eea0d3c06a8e772c4d02760738033002e1ce43af87671cf619ac3f4879125ae455c0a1863100461da404e8bb11106280467388510c9238d40088b6306fe1024675cf7518f3197c1a74883907249d41e98b631cc6562a04ec42d085e1e4441389f71a6e421c72a89c11c7a0274369803d22f11fa661c8ab9160230d4793882713ee27bc69b8e5519ce38f4429901d085e45e2318c63117022e0c5bf8791104e27c44fb89ef18f234dc67e89c119ce026c68186c322721b4c4298a351bc518c651c8ad117322e6c5ce88270f2227c44fb89ef1a6e31e467e89c119ce340c41c86c30da633ac429428783da59aa00bc75f01ce39ec6ac87e9050e15143958631002d08864418b0a802f005c110803303a607cc0f695b48c630a1c3b5930e850f3564143967d193e005a143c2870c611fa66ac91572cfa3a143fa87e89d0b1dacb3e8d59261e1cac00b82210bd21af40e94d599cf6455c6ac8dd704ab151c26a82549ab3039c41096ae81cf1dac073801b1ab2137a073d1571d0a039c40c94f103f93a163b587690f8e17b426f47e9802a4d7431840e7a2ae18bc324881b103207f485d85ed22ae057405f967d1cf61da43b3875f0e72039c7e285c10d1e224c94b87e916ca4b045a747e99d0a16a43f48b809cf73bc473d84de9de33cb48ab80331de2196c32b801505124ff47798c3717e218148694ef39e5a3bc432d865722ae04cc00a863305124ff43b386491dc630d45f78605200d3bc673d8c409dcf20845b74ee38e721cac1e883cf084641ba73dd157026618cc39593fd0bd91f9e26787e6988b06bc34345d9901e20dc2ec86ac92073114717462385b64e522cfcc3b0c1630ba1d0c3a1035e3ec4481859e8c43037c1cd8da50c42315431184dd229a3f2c1a84e6d81be56222d0c5a11429371e6228c329aa735ec0fe4d19811217b406e8eb8991f354c19e4b33a2120f9c7804b0f81be45aa474c8e90e0a223c41884df07460e6482949a3a23239f42c3804b21fd23a604480331032206c754464b8f6a1b822d4cb0d16960dac5b5410b96ea268c5b840898112137a084c16105720d2c20b4089a306022408585e90bda03745998c13096e2c3c4428c07006630b401a8be90c962064a1f940f142a182473586ad17861ce468040898112414c08480350b5230543498033186602245b08b0f110a2fac7178819281e307caed8a15142639ac70689c71ca22f14696934f10921ce470a871f168614b4474862c8b53042c18ec5e90bda0374599410b8112414a084d297161e) (ReplayFast.packedGroup 6 0x2dec349881916f2188443c888f10bd188640d8b7b16ee1a4c5b6881916f221dc5b587f1071e18845969049169521de40b841710bf2e0c5ba8b710f3623023f8c833010238022dcc7030b7a203441892e514090206419808110ed110623682ed10110b661cb8b0e8103209473d88331c6a296c16c8abf123a02042de85b913f622ec4f78ce713ee27044f8803f1ac6110473d943f0e7220cc42f8ed7003a1fc46ac8af50856299c429846b0f1647c23f8ce7b10be20cc00e8a5b05b22afc48e80810b7a16e44fd88bb13ee27044f88cfd007e358c220943f0e720fac41d814f0fe211b417688070f1634dc366864909d218b4b1a852090bf2474040803f1ac6217c1bc8e6d1bad2476220803f1ac616e44f78ce711ea27c467e8e7324f626bc774891c935f10ac77f485f8462110401f8d630b7227bc67388f513f622ec4fb89c11cf650fc7398abf0f9e3eac6ac89af0856217c48e8dd700b6014c1f581951c2d26be220803f1ac616e44f78ce711ea27ec45d8d8f1ce62afc3e791350e8e2bdc643891d1242299c742485f90be08c44d78da30b7227bc673803f1ac627dc4e08e7b287e11046ac88f514b60b647398abf1eee10ac72c891d01020fac31f8e20935f16e44f78ce7007e358c4fb89c11cf650fc2208d591f5623d44fd88bb13e233f445b8d8f1ce62afc3e783e71b623fe44d7842b123a234402d8a3890bf20cc1c5885e8b73296c16c8abf106639dc3838e2f0b72185c040861f1bae209c736ca5b05b200fc6b18abf10660d9c1b6885f1b46396602583630b7a473429584af01a2404c08d4e2f807e358c413837906da3a6c6eb42d38da20b4c3664e2b88563c6252dc8331c5e296c4484e138706453201fc833007e38bc4484d7981a6046a01fce131cda2afc39c803f1cb216f46bc8739157e39ec44a8e590b7a20cc6aa801d104e27bc673803f0c92209442e8ed510a1355644a83171c5500fe55f803f1aaa0b6276ac7f10f16008c4014eaf8e963b1c8f98de31bcd2bd673d943f08823eac6c78e73123a2bd48988c129cb300fc16c4e2b8b7a4baa01fc03f1c55110673d8e58807f2afc44a8daf035e2afc44a88251cf61ce401f865d061e11044178eae807f1ce455f8e7b112a06bc3248ed50b722094419885d1de2007469b878b0d1e22542dd85bd0b6a1c446d28805062a0c3c0378015031200fa778c8330e722afc44a81af062e20bc90580e310bd3b563028e129d5f5b4c3dd85bd0e22201274dcd7b1b453a1617f846a9cf720cc410885e9cef007441347ed8d16069c44a87ed0b762052739c7570e92304a2cac5950b1e18b2736c60b010134fe3da8d3f0dc116ce2d985289ccf201479187cc9cb330443a18c1c9c5f206c7bb4de1912a1ed48f68de09c57189c6eb4de18f6a00541878804980f1ed440340818102300a48ecc0718261d6448e4c078e961d0c5764a5b8c1e384a040c743180d00766f0801d0102296c4488d7b1c2618142dc4af58e861d6457a8a231839384e5f4874317c9296e0408e2b1bc2537c4a28819103618847094081803a3b5c0408da28b732f5c3a18bd285b32f0c3a18bbe803b2d1c00e8b6501030dc4700401d90be38aca6f881b1122007444a9450803b537c1b38de11c56206c44887391c5e007404080f5254e3a3c0d794508103038c41083650102023411481cd1cda541a040c0e306ca4a6c953821f05b2296c04088090b721022071c43b087a005200ece2f1bc238aca6f881b112200742cc80e328a10076a6f85b30e7200744018e3580461fc2717c81b179253cc4484e2b9c5e2d1c7158bb29c5f3b5c7178e2b175138be76b8743175a38ae1bb8e009c2707f43f84de19bc23b5c6eb837b1c03224440d885e9b47368c5ad4de190be2d1c593837b103622426ebcb210e862c726d9c8950812125424981ad03030c5403740bb8cba21ba00ec6ed0b66200a00dc01d0302006a00ec0bb030200726cdc8811b6535e6b69865c9ab3355c3d291c29a331bd40114d13835e225441746a98d5246024dcc19108d5244648889b899d7194468944179e5e25146d283a0815f42ec1d180891a3217a42f6963b18de042420b80af056a3e5c134804b223133462e0808f0b16480a1dec1db077a142262bc1af070e12625e8c82713e22e9e69a8e58971f521473945858b0a0b244684a63813e298c46283f12362214a529c649247128e60a78e1291eb1e9c47a4a239a525aa250cc75107c6078c80549838856399a4a7c79911eb10a44294887864e03141a043bd901e204c1de488394a61abc35681db09751fce8ab8cac8fd31e34260472b8bda03748488ae727362ee40694129808204a405e46718bda4244069429f9bea334202fc05f053d0f7e3c783de8a3f251428f425980060962028c0e900a118c6197894e8c4700cc71543a7904a00b209fc2dd074d03669888088810f0364043412f825e021a094c129010d04d609a8086819f033c04340d381a6021a068c0d1010d04ee09d8086817302e404340a7814e021a00ec01d027d006e00d813e81f3006c07c40fb803603ea2fdc1ed04be0984380804e80231d9c0088bfe8aa7012c62b449b9036221a12acb57012e2e32110c8511ee655020d4c58b0d1104960f981d281ab206c0088b72802f126c31184948023455c008801729e20e7a04ec0110066303c00b91570ece)) (q (ReplayFast.packedGroup 6 0x7b43814481865e33140ea86c10dfe076220bc3c12086112c24d8d3b07ba0c8c40d8f2f082e404423ac32f08ea2cb2225d07b08960f04040894119fa0f741918f0324ea20ec39c856309021a9428f81d500520a9c7438e31119a240400282311e5e03bc5d281bd21f24f7228fc3dd093634ec19190ac89031f741ee844b093634ec19190ad0782078440d839987322daa225ccfd0896595c61d444b99fa0f7441d92750ac61ce424d85d1010234ec191844b14a2300c6049137000a1bfc64b444b903233f41ee884d24ea1ce424d8d3b06460ebc3ee8fc5000a1bfc2648d930be2137426a844b174e1b047a48f471bd5112e67e881b2b7249d21e0c94119fa319421387391eaa09ac22588750d4a1fc41e088c110b60c8c67e8db118ca1ce44a084271eaa09ac22588750d4a1fc41e08d3b147635940a4856321e22134040832f075e120451690cb0cd61baa240c427128233f463288750d4a1fc441683230902359409086330e723d54135844b118234ec38286a507ba0c8c40d87311b8a196c2f68a3f017e147c2bb482d99fa319439c8941084e3d54135844b10ea1a943f887310e6a1ebc87685e88aef15dc19f43c188be34ec67e83dd064617448e483c1105a23040fe482d9a7620b45f980e9163121d622587cf19fa36c44a084271aca052463285630e720c8c87880811a760f7443a8cd7198a0cfc46681d513a21d6c38b87f11fe236fc2e885db03fa3e445fb4dbf99fa31941918941084e43c46d88563010235940a48d3b10ea335c4668cc51eaa24040de80ef046201844cd8c6799fa36c44a084271aca05246328563000a19ac322487599fa36c46328739089621d41918d3b07ba206c5b78b771b2e2dca43ac36b10661744633907701d2206c43a4c6790364ad2225ccfd1b6225042138d65029231942b18f55064643c40408d3b07ba112c01380a9119a232446289011236238c4768c3b18ce36fc73a836b019a176c0938079211a257a6dfc1bd01de36c40a4832f075e08c4b348ebf0d46368e03c8126992303bc0e0874d156232445f5444b867e0d0c1b48029037a30ec4668c670895020604084df95662bf2040cd3b07ba0c8c6df80bf067e0dcc560836d15aa2b3402b805300e601d402a80711b462bb41a181d506ce077c562882509be2b7467e92750e7202043a68af9062e2b941008c9901a608541304dbf89be36b62f68adc9b47137c56e8d3b19fa0f741918ae524ea1ce46cbc5ed1b2702fc1a181d51481137e2e88ae51b26137c57e41c18d4e0702251c4a320cd363e1eb8e208bbb177400a4d77a40200526b1d29716920dc461b4d0b8dc6008a64cc6ef00452e9e5d38a409903327c0cd862c9293136c2f880e115ce342c42546978d2e230e194895c8897240407743f3919a23244a488c308960fca3fac1610fea151c05e4c7d8e923aba606c2b902c201ba5d3c1ed03ee01bc098862e937f3e9c3d38429137d0ec63ab8dad07612bd62db84d90a5528160f8806e902b17b42f480dd18de390a381c0d30bd917be0d388148a931cc439a85930a9104567b887ca801f003c0fe41138792111c2228014808b1c0c44785bd0bde0114036856f1c2101162f78113140a1c0c44788310b7a42d43428115034a06ac7c08045002a12bc6cb878109c917be44785bd0e0620c45029145022a1a3a089ca050e06223c41885bd15ea17bc089914495eb223c3818819140a20c42de8af5008a044c2f64b0f812202343344af5a17a02442cb93a6940b16f44478703009a20645024abf8c1a2c3251ccbfb0f1e2fe2490c8192bb6248453d8033147129ee74e8c2494b7052c7f64a3997ee1e345fc4921abb6371a48ecf27184523a65be8b7b1c3a2de2460c7ab0e61164646089e10c5e18cc2c88014918304e464c42138122084ca6d48798f1e495a43bc0e3002a093410c9098802f103400b834c90bf184c5884795819a001c60647939c5a3cea392c7950f251886503883a89430dd47ee4137826e2f5a23ac47516950e6e58c80c9179d0e3e13583ce83b3025c5a7405180a21fc45bb8b7b03b20e3c40c8b791e5e013440b8b830f360e6c5b685bd008a451427484b71aed0e6e5b8881916f21e6c55d92b8871f20641c743999e5e2cb21c7c39916f107665bb8b7b0d2601443f8838f03b22dd440c8b79102e2e0c5d3839a87332dd41cc89470737284c7198b7087331a4c5d341d9965a01345b5881916f21a4c40b8b7117061e6c7f992d7073226f44e08d35138e285c53986ad0e3e130476391f303b20b344be43998f36379c6b784e9008a2db21c7c38f06ce2dac0288b0d150a28d45668b7b16ee1f3c3f8823107322d2c1cd8b7511d22dca1cdc3e70d26066433d8c65140e28245068e6b126640844e588bb0d5a32040ed8f351e5211b448f8921058e244c4518883094236fc392438f96d62ddc5bd87f1071e1c1440c8b7907362dd440b8b8316e238cc5098cfd07ea31945a5439b911e20c21c7cb2d10322dec1c78b6b20922d2c5b88b7916da2dec277881717060fd474b438f96d61c0c40b8819170620c45bc9049111e1e6c5a58b7116ea31f46f240518fe2206c5bb8b7b0c421c0c4a28b6b102e2e0c1c7888f16ea0e6c0288b71165a41245a583f5214e0e8e5098e32873704041d1839a871f04041c7883107372cb41cd904914f5188640d8b6d16ee) (ReplayFast.packedGroup 6 0xcfc77d88b1119a239448d85a90f29173e2e88cfd07820ab493a873907ba20ec3f88201074e001464c83170ac60104153802903aa0204191838504c2085405385a914f22c6c58e8f0303b61a9c46488a912be172c58b45a999fa49d41ee883b0ac601041538029010234ec19183731dfa189486543a799fa0f0441982ad24ea0f7441d856300820a9c39c802903aa15dc040894106462ff460586d523923c0c5ed88cd12360e9c5a2831716fe0e141348261009e085484f8c171122076c6e482012c3e029c45543a7865e08c485f42ad8782173c59283a7055914be3af8a40874f0f041ee8d3b064614bc1b78cda855b0f042e783a70b5220cc19783af168a2dfc44a83850559173e1d385a90cd634ec67e83dd10660ebc41d83bf0b9e18ee77d85108b9f2254197836725560ab4463451186460204020802919fa0f7441d92750ac6112c4af82a70cd634ec3ee833e877f010467e9275054e0f7441d85630052216c0408d3b0646077c1b8833f1df648b43ee83be874f19ac020802910b6020469d8cfd07ba0c8c2e792751076158c153863b03be0e9c1b88efb104e48b445b85108c770f0431d8b0919322c6231dc61f0c75173e02083c10e0916a633580410782173c2d4870597fa1b566858c991e0e305a2d4c3c119fa49d436a85a88c77010467e9275054e0f7441d85630052020469d832306e618ea36ac7391a16008c78f87f08b9f16d444a8cfd24ea1ce440185990d0916a60208cfd24ea0a9c1ee883b0ac600a40408d3b06462c641b9861f0c75105e01386410bb620b446442ad862e038c24c8705034e355400a804f1cbd02b62da8f2310163c943ef40419a760c8c1ee8343004e216c040894119fa49d441d856302a60ab435280ad008222c491688f312be1c6c20b43bf99fa49d41e089410646257c016871b1ea9010669d832307ba0d0c67e883b0bc2010214ec32f06e216a446340419a760c8c1ee8343128233f493a829d077e02a4878816f1076054c73a804106e63eea2d4cb7516d6344c955442d862e0c0e44a8c56808334ec19183dd0686250467e9275053a0efc05490f11076054c73a8577078230dc5ed8427008203344708939005a0df2020c30319fa49d439c82ad07824fa4191894121e215dc61b842717622dfc2168d3b07ba0d0c14e83bf015204840b780ad017e39d41b3808102020dbc0278b450b521bec41081ed0d7e397c61084d512be1a7434d86eb017a15cc0208014815b34ec19183dd068633f441d815324ea02fc73a83c1010225042ed80ad0daa0a7487883bf02de049c47888e30b9d1b5605685db02a6158c05f8027116223942e7c0cd06e6426a156cd3b06460f741a18cfd1076054c93a8563004e39d42bb83c1010225043f88717055a176c0568893019a0dcc55a8c37182e2dfc4b98821119a308448d88ab0776443cb0f8fa50016070c3d288c5101e432c2e7927b09e6285470686d4915722c447981212196049c5fe866b02ca18bc8ad819a912733f41ee883b24ea158c2bb808112820c8c46f88e511da22c44b9829d21e2306c180c3bf085e049a156cd3b06460f741a18cfd1076054c93a8563004e39d41e0808112be0ab41b980c1156a305c8b98300855b0c8c4af8cfd24ea1fc438b8d3b07ba0d0c41d81530ac6009c42d8577010225044498aa5183648b45bb829d21e220841df8c1101521a7434d88ab115e23cc48d82ac912733f41ee883b02a649d42b180270102250419189730a1222c446688f311ca246c3ca88932c3d0c0e42d83dd1a7639d41e08c2f06e62c8c6de8baf06460d0c67e8577106620ec1d7832f1eae02fc1b385ed231206bc5f58f1707820c0c42dc9010ba233f41ee8577107649d42b19137010234ec1978a6514a200a442d823106e242fc77d858290b729945288cfd24ea1d341ee883b226e3bdc4a0885a94cb33f41e092750e721d341ee89010ba234ec1918bfd182e364c84d490199fa02041e08c0914ca15dc3e78bdb044e244c4768065186e0f7441d9275128234ec191803712020d0c2ed80c51126257c15683ba981333f42bb87cf24ea1d3489b83dd1dee20ec4a08a5118762f7c01b885b92020524887885b037a471448b4901805233f493a874d07ba20ec2b191371dee02044a083231162233422588f31202246c4af80ef10b602cc6044c3b94a200a467e92750e9a0f7441d8563226e3bdc04089411a760c8c0328227119a23b4489890110b6224c19f837101de001c604c1bd2cf5224e67e806507ba20ec93a89410646176c062895f024e05bc4494a5199fa0f742bb883b24ea158c89b8ef70102250469d83231cea0d0c1b9802702a622c446688c911e6239448d87950bb603144af8893055a2af45c1882123d23092156c42d085e423415648939eaa35946d1908c90eb1a8c7aa485b87ba0c8c1dd910f059a1a8a418c60517c120b6873895e8fbb176c865470589264fc422446ff8d222f92375cab514ca31822d4c6fb062e0e1413445778066147e40f8b7289032eec3078be088eb43745f9444b854e4e940e043a1874200cc86b441787720efc0b7902a87834a5c1d0cd3b07ba0c8c24d901108960f0424d881b082e213441988191d52224c1b3883110363f1437f8da5074211d21e0c41709360f0469d8cfd065e2ebc93a874d0e722ea48488481012e1bfc40d86c10b52))) (q (q (ReplayFast.packedGroup 6 0x4e6a02bc88d1b19014e570860515ba014c56a80711592015c04d809902ae27ec45d8ff908d614bc1e983d508462c04568884907920f2c137c2b10115055e02b882680ab06bc1c2870113be012c78b8a4301ea2bd403781610dbe00542d88f811889014e0298ac5070a167c5748ae10c2618143078ac115ba015456c40b7870209ba02bc0570b5101d62dd88951da21974345403f912a0c5c4f889ef19fa339c42984231ad636cc24981a707a6371441c803f00e71bec6a6405780ae2b541b68ac900e32b8430283a71b59015e57083670c2618143078ac115ba2b64566805580a62b1402589df035e047c06e85e909ae133403780b7062208548fb405395662bf4029837106ee0dec5648acd15aa2b0457086050c1e0e9c56e8ad9045e384a029c05300aa2b02029cab315fa014c0ab8b01104e2b344fd88bb085a075402b8ad515c2183c3058ad91b722ba202bcff90a5e0f4c5718ac880ab2acc57e861315c1014e4f5807100e6015403a805300ae0efc7f68ab315fa2be43c8908512e9055e0ab8ac9082e072c574441795662bf445c8ab315fa055c564841715662bf4566906b03aa0d341c191a28b071034a40415795662bf4118832f0b0627dc68381570b2222242d4cae90b3f182c570459193d608c45238ae9234a4d2c568458395664282297c3e71ff1105e1e9840d082e2b52117c22f081114463af88c0885b209c66e906a882f209c6928ff8877f208456643a78c0a184c56e80df15810df6429885102ee0c0454e8ae518bd0c063288be0855b340c0f3429d987253a46c24259a02602f20efd6590cdd075e0029148837b021c2f6416f872235a204ec31100dd0206099859080f32f7c94b949c80ef34b4037404196b24012003d0bb0f0100161ee83231a7615dc00280071ac60cfc05f80411bea434a020cd3b07ba0c8c2bb8005000e358c19f80bf078230dc5a481df1836216c619804103aa33f4600807700f220f432090d280f31d242978c2c80ef15dc0028d3b078230dc0038b4910b60f741918d63067e02fc0208fff157a020467e8077107a434c01488cd13a223140eb8ff5018a257c12c909480ef01040148d3b0aee0f040028c37000e2d247ff8081116223cc466891b118a077c60d885b186630046858077065e42fc33583dd0646358c19f81d7157a25048658ff5018a257c84a84170d3630b4b0f8c25013a049c0b28de080ef0f041978577000a30dc00390bf0cd634ec1ee83231ac60cfc0208b4903ae3ffc0ef8abd0052216c0408cfd176a49d441d856302a622c49168999074e191434f8ed8800f01dc1188041005202044a08cfd07ba0c8c93a883b054e158c458844b11e6257c1568079000e06f463140778aee216c0028c33078230dc4a08d3b19fa0f74191832f107644ec0a48efb181e0eec1b9968d1706108c2168b28800b33f40028231060201940b74005853a33f41ee8077107634ec19791a51f1a00141df863a86030a7467e83dd00ee20ec93a87390082250469d8323075e08c40b781491df60eec887836d174a06f45d08a8d1746167c6cb95e482df33f493a83dd1076158c02082a7005202044a083231162112c479816e855b01044a08f55037a01e214eccfd078201dc93a83dd1076158c02082a70052216c040894106462ad45d884271eaa35940de8149119a22c446289d113320a744af8ff500f208c4633429d854e1a9c38d875a80ef0f0442d8077156a0ab402080290102250467e83dd24ea20ec1538563053a0c047aa81bd06fa08c40f0922d0e360e9e020802919fa49d41ee883b0ac60a9c04088c50aee0c8c197895f217e3fd42c1437d99fa49d41ee883b0ac6010401480810646112c03c895e860301040148cfd24ea0f7441d8563054e02041568077053a22c449e88e50782040422f8d3b064600b4225837d067e257c2ed8ce8853b0f0442d8c2f128234ec1ee883306460cbc1d781430c7e052477d8c0b07760d9c44a81af0846293a03bc2ad08be01040ea83c1128234ec67e83dd06460cbc41d83a700ee18fc0a48efb077e0eec4638423062e0a741818bf3193242bc625407799fa49d41ee883b0ac6010415380290102250419188b111e601dc0028231089605be4af8079000e06f418083b880f3010467e9275054e0f7441d8563010200a4466891b119223fc45888f312820c8c0778dc92c3e02cc093807902de21d203bc041005233f493a83dd1076158c1538081116223cc46283a7055a2504191832f0cd622540d783bf089614444af88c7105e108c7aa8d65037a02cc865812700ee3fd21d3ccfd24ea0f7441d8563008200a442d8081064600dc1d385a90ba20194225947b12bd16a642d8bfb156233f493a83dd1076158c02082a70e7200a404089411a760c8c5ec90cb0292443c5f581bd0b3e365c60a459f854e00a44a08cfd1b921a9cb0f895f123617342e588ae874f216c01b8cfd24ea0f7441d856300820a9c01480810646472478188c9118a112c47f895f074e076c64843a791fe0a9c07780070016167c49442ad90b60f041568c2f1646187c2d442ad855a0e9c2e78b190c4a2fca2e7c2ad0782001467e92750e7201040ea8c990d820e9c67e83dd055a20ec2e786d50c72187c58d46d58b522c522e7ccfd24ea1fc438b83a707ba20ec2b18041054e00a404089411a760c8c2e885cf2556) (ReplayFast.packedGroup 6 0x1b5601d8dd88d9300ec0298ed88d07014c642466f80a63fba323c03b00a63302315c03b18d50896029803b0449188e02986468027014c00945e58076014c2f243f18076014c1f843df80a600ec1ef45c380a600ec88445b9807645ca091c0530076048a2d4c0531295138e01d916e893700ec0299208882300ec64143c180a633b21d0c05322810e660298de2872b00ec83a429f80a600ec14f43598076014c87542b980a600ec7d2428d80a6432a111c03b115d003601d800c840300ec45241fd807622a20efc03b114504c601d805318bd042e01d805311a903a6029803b11a1036601d805311b5035601d8053119501fe01d805300fd02e602988cc80c3014c03040af80a62322044c053190d020602988c480a3014c7f4404580762282020cb3f167a141c5a1401f9c1e3942007c817252e206c40c90a7003e2e0401a8b7d0f2201141278f9b03fa0364044800f00823a9c4148a1b2c7622ec040835900a228fa040c24f01b2441c01a8b4b1dc202bc9e240519036007c5c080350b86429a022c81b003e2e040228b73080e0202022c81b003e2e040228b73006a20640448c6f0c45011640d801f17022dcc044853f18ea01ba00fc81b16e6035400f8c810936206c02280e901722df40288dc50e5a4c0c08596c7049d042e40d80e916e21e2c00f8b75252e37945098819000a2d2c6a98abe81d3042c40d8045093602e45be8051102e007c398872f0a7e151c074806f206e0a0c2f6824f252e021c0698b4b217e0f0479789570e3903a6029803b1036126c05c8b7d008a0144085872f0a8e1cc406a90a716ee1a4440b9297003e2dc451a814303be093c07487570eb2231409881b91bb217b40708b4b2c0a42fc4b08231139a0e62098c069051a04c47a3862e83bf32a4145818701ae16a2085c0d51036011424d80b916fa014494b801f02161ce47858c8101d2093c0998ee281d3206c40b9297003e042c05c8b7d09364afc5b58f2f0e3242fa06ac81b093602e45be804500a21ebc7cd9443044615140458632808b206c05c8b7d008a2dec06a80e928862dca074c81b01722df424d8b7303be53c407441df9036126c05c8b7d008a2dec49d84d509ba03547188817003e32040ef90bf144a093c39892471b8a4d4c98186c883bf2e9c0fb81ed030e18ac03780d70179011640d801f16ea2dc424d8fc516da429c2719296803f206c05c8b7d09360e54022801f01aa001c8298b72803f01141ca881b01722df4447849b102e014478587650bd217b406e816102ba4c2434790b50b6a1f849128fe30cd21a0c00f8b0f1e1e0a32022c81b01722df4447881903be01142dc41df8742206c1ca8b4b01722df4447849b16e2429c94b8b6d04021afc3608ddd09ba135451281df16f61e6c6b789bd0782093c15c8805056601c46d542b98d7e137426a81df0d82223c40b881908220ae49cd85ed27fa057433742b9902e206c40c82b9056621cc1e484351ccd077e2a487311b8a077c5dc8d9e8403206c5b683a101722df4447849b00a2080436a89370f0a01ba36ad0a710362ddc24d80b916fa01445b884ef072a2d2c3c58dc51a8e26f4002824f1dca2dca100c81700d601a42f485ed09c244640b0815902ba007c1008c5926360f2c337818b0d110e8640d849b27262dca1cac81b01722df424d94f101d20144785888f1af62c345b888190b7218445b640e98dee039e3c08cac8173126c419881b16e2429c94b87cf1e263f145b6860916ea02e45a594f1273607ec5b985ed0bd21e7c52090910fe60e5415e82b1010e5a0440b881b030653ac1e440b98936206c40b929716e2429c41987cf1e263f145b6860916ea1e441978b730bda17a43cf909109ba039c42988510c9218bc54d80b90f8e0564434827f1772325443540e7903620cc85392970f9e3c4c24d8b711f8a2db43048b7516e617a426e85ed103213bc50a8a131c1a0e84474824f01ce29046069246808b03a44a280448d9320cc2f485ed212213743a280b90f8e09fc0f88f7123351a9e2cc86688cdf163433486888c771c1c29045dba70601ba155c2d7055508be06f822f28d5173e5f085c78c0a2f3a269cd7b2d590b0e293964b0f6900ee542803b10422aa201ec39119ee1bec0fc840b197100ee54c8a9d207a2ad401d860b154100ee81e8ab50b9e40f455a85c7157200cc55e803b007a176c55887910da6134c4de89c1152a34d44fb8a171f8a17a41618aa5096e2a349578e0b1ca61ce45408d5f1511176e81e8ab50b8e2ae44448967201d171e81e8ab50c1e2a448078033157a18ec3cd8aad2cfa176c558903d156a171c364803b007a3f142de8aa515a635144e089f70c2629e46bd804b15023e8c53e463b8bb62ac481e8ab500662af401d803d0c1e2a447e285bd154a351c74989c1142e2144309864914f24fbc6bd8a8d06da2a022edd03d156a00cc55e850709a62a9454a8fc50b9f183c548400f910a003a2e3c5c7207a2ad22e3c6c9104a008c54e45a9826202f2253c79b1aa2129c170459f85160a0c09a812b0a7a01ba244c48904ce09a410b820289bf171c41b405380a6137a2c8c9f113de33f467388391b6a214a297c5b51e4a1a12216c5f109ba44fc1a944178e76421a1d3c317074d0efe3c58526874f0e7497c405380a62b320abd34f15e5026e1e58099825e01ba038c5ed01ba)) (q (ReplayFast.packedGroup 6 0xcc42288890e7206d45798ea30b461e0c6bd80d3056e0aec158827702822094a62882713e234d443285b303a505060698833104a0d1c0a0823b02261654435810f1042008c2944277896e22244468af30b3a146c2d8851d0cfa39f43168277104a531441389f113ee34d472a88650b66098ca1a8ef50a2a1f6a2d9c5b30d5a3bd410b8e808b672d6c5bb8215012d168e4478d0f24562fa43098b20836b02fc41281b507a605847e285e9273632bc20984050e56168c6c584b921722d520dac8251f8a17a4657872b0d6e2122019c8251882312c0da860b00663f146014033904a16cc54980330fae3104806822e8faf00cc2d9882518822a4c1b8926903c220443a7cabb0d6117ae4088325064e1ac40068d7c84ef05041a3422f86e208ba07fc39d01fd00ce4128c41006617a212ec78b1a8d00ce4128a97188200cc625804389ae5a62019c1b50c162cec5f9806d104a2a5c625804b188234643a780331f023cc2019cc4b104a310454b806d1a321d3c12e80331f8a16cc0da860b1902151c3f585eb06261d942f680d303d2010c13b90af0fae10623f5c60b10422dd23a7cfc50e9e32042a58e7d096624aa3a7c04b252a3e044d1862c84bb312c4128c411f8a2a5c02584751a3217a42f684cd01a609744d18c811f0218b212ec03300d201b46378281206e21045c7825d11821fac56945b3904a585c62041b5836a2dc22d6c0b9124912ee27e85b2845f078467841b5904a310454b8101189614140da8d7b152608bc7e287cf166e12ec7f294bf13e234ec69a8be503c20dc43a7876110422f9c2d68cde8e9f27c469d8d3517ca07841b8904522fa1ac439c85ad896e265225dcbe503c20dc45248be317de209c4f889f71a6a33f469d8d07091620845f386ff21de337c70d8325064e3c0c25d907289170f9c1f9c345200602fc6e786b0845f209462085e917d606d459b822f174620946258c411492136c1f9422f904a310454b8c4b091608bc549448b989e2f944128beb036a310459b8371104e27c469a8d3b03c20cbc22f8a490bd212dc66f86b10d6a2f9c408874f0e9a207485f82a887e72f942f68adf13ee341c4f88d3b1a6a0ddc4128a970202312c2828c41017e037c549836103c228ec50c8341068a20441f283f30e9e45f20dac1b517c10b66025838b060a0b6400a41b5904a2a5c625804b0716310485d8d1905b20c140da801508af03d42a9430580960e2c182806f252a13341598215202635e2159c2650566099a182c4d70b5a14aa16cc21904ce0c1403b41b5904a312c68c8c41152e42ec025838b05b2005424581b485b3312c4128a970716012c68c88cb00662fc462090bb14921f5c07a81a31716046c5d182d908ae109c05f8a9309722fbc1b6825091973e040c3819b02fe047222bc04b0716115c2f685e92176227426b84cd1a6601bc0698463109123261c58f16918b1c1c72c40db8f32036a2f7d4cd0b6a16ec2f7801491731e5c09848b19cde40e480c48af821624241074117834a4b8408b45d38ba613744eb48ab8b0a0202454ccf31d051f06985808688b3062c967445188b21f0422848a592ee020222cceb308b1228e39d8ba8914307ac8ed482fa17631ba33acbe517462cdc0528be88c2b17c426e84088afb037c1cb81f906a1142e034859b056632e2247c48f29051146227845088c7085484c42c582121b1214dc4dd0ae1079e2b786bd2905000e12586990f22079c14d8df7000627244e38e0d13b6467a14dca15142e383472a919e84971a643c88ecd10a228545098e0d138e1b342be824a83cf1e440f3850b1bee000c4e589c71412276c41b8f990fa5000e162846302ee042c48480d912fe04c43c8824b0982000c5038a091c1a22dc72a8ddf104e1f540e18237041d000e41c883702aa0a6c2aa8089000614ca285ca13142e33f44e38e55106e092c3e985550cea01220f3c463058a1e444c08987105e03a449388511a6e4dacb65842b142608dc67e89c703ce20e414d84c088c70b1434c879110a614646a88d3105c228545098a170aaa15f47068cfd138e39546ef883909821f543e986750536118c11b850b0c2920be34c896d01d205dc3298d51094e13d2162c6990f220b1450b91b91a060b344179486858b1e4472a89c10faa0b146ef48938f2227dc4f78e5519ce224668187d490eb248443a442d81c210b20b7c1eb02dd223e58e861317c9221692889e091070a9443fc15505191fd63f888368faf04e431787d7031606243fa8c9e8faf04e43eb487598da30a23fac1390796422429f8ebb0fea01ba435c6570c5a161c343443f90fe10fc437483d8e961d24040440f881e558a417cecb13b520b67c38b7e905330fc04f808090373bb45ea46ff8dfe2f9a40cc1df0101205e0748080901f0cd403746eba6a6124a029c0530dd5112e029844a8fe7014c91643f380a60fca3efc05320611f760298c7c807700ec02991848e4b00ec02987248f3f014c01d88828b0b014c01d85848f2b00ec0298d748f0f014c01d8a228ee3014c01d8b328e5b00ec0298a6280bf014c02f466580a6199225dc053007612ea38ec05315151c6e029803b21290d7601d805306b915d601d80530ae91c66029803b13d91c1601d805322c9094601d805304a11bde02987868553014c15441458076014c0a2422780a6089a36fc0530ee1) (q (ReplayFast.packedGroup 6 0x38dc5dd4871801e392a392c37f1efa04940078bfd1066073c0f98bf5104e27c41fa8bf90d2b01b440794770bd106661bf800f17fa10240cc8b190bd2135c2fdc62717750b3e0a7828c833310240d780df1c5217cc26b8da4824b003c5fe814b0d2a2f3c0928b3906f60b3a092cb7302961a545e78457174a0d9c6bd89d7106605bc0f58215069a06642e985fb024a0c2c9b74199903e30040cc8bfb17ea141c36e41998296066434a8bcf08ae2e941b3800f17fa1c9458c837b16e62ce43e8c9d710321c9444a8a2b0d0a069c3e884731066085407c8364906731c40de47d193ae0c5c24980e3066a482a392c1af14561024a354457801e2ff41bc82ce844f40740748226807f1e2c01f4199801e2fcc5fe8ffd0296003c5f98bfd1af60662159c6911ab21e1a0a5c00f17fa2d5c1b6837106e62ce458c868302962dcc5d282b301fe068c22b8bfb05b21bd43808bf717ea1326283881f18010b6607f81a305b1115e38388328347068c22b42b389922fca0a5c00f17fa2f846c5800f17fa0db45d28b7306ce0dc459c837316321a0c1598005171a10cc4108bf71a262fec67e8d3500aa052c5fa874d06771abc19d8838856706bc50982b30e4a2c3c440910a85672f840d7800f17fa0acc5fb860f1776015463980ff1d922fd45fd806f0a0e0c446cd8c0085672f840078bfd043a362c0d7804b0dea03fc76482b300dd1c96324865d1802214442a84231a262fec3c886dd90422fda341c695179d19e618b8eda8487003c1214625801e2ff433c8be087732bc470842cf9af62c620ddc23510fd06663128b1882e31f54882868282971a447e28bf4808b275402286cf0376049e10091d881ab003c0198bfc81530f5419183af001e2ff41b6845f0a3e30041ad87251ca63ef468f80a908ce119453385850592237c06a89a10dba27c40a58d3b1282195419f829f28e2065c0cc90c281530f54191895912ae24cc4a0833f077251c416781710152051c093472586da349a36ec00f1c162ff20a5c6dd0a3e052a271c91f05fd052e0078bfd06da2e3419183d513e234ec19f89fb117627bc673894108be30041ad865308ca119ca38814b09c602a466646dd971a27bc6738fbd05a91a56007883117f9173e0078bfd104e0db41bc8b57163235ec2e746798c1e2eec30286779f8a2f3a311cda717fd185e39a87311d66164c94d42858bd217b426b80d700dd098e0258263050a085c00a80d3022d130e3488d4505a622ba1aec4c3097a34d41ae91ab0475143e26e8c548493092436e41698fa21c94232816908d912566b987d287e7003c5fe83698c3e2f3a1b0c3eb2d3d0b5628f8c00842306bc1c183f70866125444a831a82f327c442d8b5682eb286c45d8676806b2304118832f08be00d469d8178806b00d439c8211182207841b4882705aa27c46118d3506c22f5430b8c051112212c1e9900302e90d8642483d307e50b561b4882713e234ec69a81e114b20f9c3ac833d20060d1419283270d6202fc0a98705096e17cc5ea4035842230440f0836904620cbc22f82d52042281c1b08d3b13e220e4750803486c307841b4900322fa412401acc21006a308a16acc1107a60f9c6118035184245f443d943e842330440f083690462296460f82fb05aa156c0078c21104e27c44fb89fb1a6a34ec68388bb143245c4122821102aa01844b5836122fa406440886950a1e1aa4262436184620da40f0855b104e27c469d89fb117634d450c89f71a0e45c410883610cf2188a108c45f0421188e52c81550c4519e639c8369104e27ec45d836118460bec33c922685ab307c17d8c11046207841b4845f119a0b5449a8d3b1caa341c4f887d91cde209c83487390e9a158c3a88c21184621044248ad710e20f4c6128dfd0f2e10ac0a78fec85ab233460f82fb182207841b482d50fb622c44ee84b71cd61abc40886a9068239145ea42d583c20da4118845f0e721d342b1875118460b544ee890d22e221241e98211a3aa084216ac2fb03c20da4118845f0fb239bc39c85630ea20b54610882713ee341c8b890691be6084652c8dfd068a475c0a58211121202ba16ac73908be21044248ad710e20f4c16a8c251bfa0d143cb842b14b523361b48959116e209c460c00f184121ae03f892490cb16f4b69865d247120ce18281b7002920969a78f1c90330dfc2dd85b501c636ca3f5c1af14551f5e18b82528b6716f4444868f031e06ac699880910960bb489945a3912a1bec18b908f24b90eae31e89fe8323064421583aa8b2b47bc38c42f985f224b2196c2890659069639892db101104760d280f502390f3651283cc824f049c47781308ad72edc2b58cd0826b04d41e5451d842a3d12258c4b10339146e2dc86b08963035447d42df829a08a60248061130d074616f81d0839b0734114445589621afa150c9dd140e521c88f8e491dee0a8443f434786ea067214cc915026109de0ad801a847703140658818836b36dc98894a482bb4e6467940ff81ba03fa07dc1b5104a212407d8caf01ba3ae4699882713e234d455d94190c1e2f0c5df922b178903ee07d85e88283184c58c40fb806621144468739036a2bcc25b84cd028231bc06e80d702b205744478d41104e27c44f78d3519ce4abc80b882108aa03ec5c18f63053219243c586870c5e06342d8935d1b110506266856f096e) (ReplayFast.packedGroup 6 0x144e08ce7171a0f34600886f01765b4c33f86d8879b44c434c8d5923e63b1c0bb87948257041402b8bfb033206cc2d18b3902962ffc44a803f16ae003c5fe86e31bc2200c40285bb062a01bc0eb8b8d02560f347f8430b820a015c5fd8895033206cc31487808367052c5ff866b17ea06cc5dd830b01ab03545fc430b807e2d5c0a58bff020a2fd40d489f1000a2e340cc830b07370f2476284710e5d0c2e01f8b57020a015c5fd814b17fe06cc5dd81a913e233f40cc89731a6a22543358a4d0e723c2c41c8837035a125c18b8b3903c246b4826887e8367066402b8bfb02962ffc0928105007e2d5c3358a4d0a4e2ce40f081b313e234d467e8d3b000a311c5c68bf9235a25cc185873924ca1abc80c883710221aa443f430b9d8a0f245b993ad044b026439741b3807e2d5c0078fa317f906660a58bff00ae2fec01f8b57033216ec9a98b8d000a27c40d4419987a6015c5fd889503321ce40d9908317e906ce02b8bfb020a003c5fe81b31672344c29385fb163106ce0a58bff024a00fc5ab81e11159066602b8bfb112a06ca0a5c10500ae2fec0a58895044a0c2c0cc867f0ff2125a185c22500ae2fec44a847f1095089602b8bfb112a33cc2dd877703672024243868e829722540a58cf30b761ddc34584871011052e44a814b033234cc3fc8eee833316ec454414b912a212c4e78d3280af06cc5ff8057033206cc5ff888d029600fc5ab800f17fa0dcc7958b188333110c5fc81b317fe003c5fe803f16ae066459c882713e2369c69a8e4f17e906661f9803f16ae2e34191844317f206cc5ff888d0f9e04140078bfd149a02742a7830b147208945fa8199082e34dc1e983d907b615e415c85ae844b06cc311419997f2003c5fe8bf50d261cec91590b91be212dc1128198861706cc5ff8105013a223401f8b57001e2ff460080bb10824644185856f07a642e424c85e9035e0e6a221c1b31b6e2ffa1f9c38516e506ce01f8b57036615dc60081a913e205e467e8d3b171a110c89b83f2888704940a183ef107620e403281530e721d345e7834517ea075436286e5194d0fce0d98105007e06a44f889f713de05e467e8e5519ce2e347bf83f30e721cbc398844306fa20ec1e984718796026614482830b3e005429c854301310df6526875301022674044800f17fa19ac146837d00fa45dc421437d82621e5c1be444385120a0c0b2801516e614e42a180991e850fce67e883704aa09f63c8849084ab003c5fe8125149a21444298f21112209f20d9c00f17fa04943e7803f16ae29345fc873d036606a451c89f113ee27bc67e89c71caa339c89b8ef71c9246e46fb83ef04aa0b34790827d8112104484342558e421c8c34f85550afe229429941b397f21cf4082803f180206a44f88cfd138e3bdc55783d3103a0f245fb826b0fd1052e3e7859d02962ffc2bb8c01035227dc72a8255007e052c5ff8577035205e45c6844313e233f408281b310720f4c1f9896f0ada09f21f9c59d007e052c5ff8577035227dc72a810502f22e3422181b30fb60bb44f88cfd10720f4c7bf87cf00d611c42c38589150e2dcc7a191e5025e2c647d683f288e33bac6ad80148887003c5fe8c01024a16745fb8791210e1ce439e8bf90e5e1cc42c38565050615349a9806f002a04ac9d68b7284ab2fe451c8e9483671f3c39c874d0e5e2fd42c3856521da1a342e041a9824a090a0a5c14b16e506662f48bce829722342ce87cf020a003c5fe803f16ae052c58c837303522ce440f8c01104e09544f883fd1a6a369c2218bf50332393c24b8bf9035a4dd403741a982962c640828385035202764468cf30f52124c0d6809c8353003c5fe85b70bf5052e082800f17fa0e1c0d787a90b6e1202082c00f17fa00fc5ab810502960dcc5ff8b731632223407181af03523caa082c10503662fec2da8470836706cc2e94105836604145fd85d384862ffc01f81790ba62e32082c00f17fa06cc5ff8105007e533439c882713e233f455785d388662dca23fd0811a6506ce0d9847f232116be0078bfd00d6212c6378bf91a4e46e223fc88d2a2106ce0d9847181c62dca221c56d109510e621a8c7a836722342d78cf3108904160078bfd007e2d5c23f82db08e204140d9843908862e3400a85b517f621145ff885b1b2906ce600800f17fa04140d98bfb084634c4248cbf7086f20845b941b385b600fc5ab800f17fa0c5c2da87ff0ff22ce400a912b086e2ffc0eb8b8c83332fd4176800f17fa2fec41389f71caa1f6c39c874d10962ffa082c47d08fe1a3a01fc03f05a90356349800f17fa049441389f11a6a2fd46ed8cfd149a2fe43f887f51b920664539403f81aa2fec44a8491024a003c5fe8b731032209c4f889ef19fa339c0d98317007e533440585d30dde1a0c0828bf7084606b48f98f0b17f106ce24881b316e51a0e18b8391092500fe1c8803e8ba70f4c20488390b761ce4a6643018c4e2c62150c757011106666dd888281ab2dcc36e84910a3e30040078bfd024a19ac52688270a0e34c43c889f113de22dc5fa8d3719fa339c0bb8b7301aa2e341808227179e066405b85d317760a845fc40d589220fdc65e925f0422035407293ac892322cc5ff41b38d0603560cc80d482f70dfc0718491036605ec0468365104207320ccc37f0332453492f834d16321c94a59808710e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32845ff801b024a209c4fd88bb13de339c4fb89c11caa27c43488ba5149a0754ad9835316720134070817915b6207c2748c011a8e1b441698d59046615d421589b882f3133426b82388283003c5fe8125104e27c467e8d350d4a29345fc87f514e6372411a8882807f0e3460040318922090c0bc81b300362e9428f8c01161e2f8401f80310c922dcc0d489ef19ce3ef44c18ec71aae2e344218bf9028208c45de825517ea1be43af80d484ab19240d9801b174a147c60081a913de339c6ab8be113062dcc42181411f7a2e34018803f1d8e2fe47bf80e913e234ec67e8d35048604945268d2910522f3c0de8b5703c2122a0dece370379050606c899b00fe249412a8b57048605e459c800f17fa2f841c088c5028109560bc81b3024a006c5d2800f17fa1f3c5f0866b07ce181412a862517e909564138e2113e227ec67e8d29117630fc32282ff06c1090e007848117f906ce5ff801b174a003c5fe851f180205e45f080310c9218143078613179e2eec58c9347171a3ef40548a1b16ae22ec22b85b282f30b540078bfd086e2fdc5f08bfb0f22183c5dd81790b8e2ffc0078bfd00362e9401f80310c923f142f48bf5096e13345178bf903662e340548d37043b115c5ab41b39efe4dd414241998706343407291ce831720540694179801e2ff4092882717f619244f78ce704fa21420a5c30d0e720356402867d100d01d6089827707a100fe01f8075089e2dca03ac03f0122062c334403f8846197400d8ba51802192468a85ce8063166401f803110ce300202bcb5701522e32018c00f17fa1e2c3248851142a22dc02b801b174a01d45c680a916ae2134018923d02962dca03acb73001e2ff43c5864901aa00c44268075001e2ff43c58d388297072c41087c480eb006c5d2800f17fa0db41bc882116ae2c640e584031cc63c243e2403190c630043c58649001e2ff44288a15116e00c4444805797fe049441340318f16003c5fe8863180219242cc801b174a2c3c35387cb1a6e003c5fe837706f2052a00dc057003601d401840d597fe049469b403f85d2361a018c031001e2ff406a8c0100ae006c2cc86490f1600fc5ab8b0f0d4e1f2c4288a15116e209c0078bfd06e20dcc0a5cb731672066458c40d5801e2ff45f0814100ae006c32e82dd10da220462b8b728037006c16a409b8b9a257a00dc03f00ae00c40d98bff17f603543a68bf50e7a2fe40bc81250486052c04d875304aa006c9a98491024a00c45fd800f17fa015c3c58d311a6e38845b98031001e2ff401f8b57024a209c4fb89c102ee06bc02b878b149a0e1c18d85a917c201541688fb90da5006e12a814b03662ffc06a809b035e00fc02b803117f6049439e8bf90e9a2fd40bc824300d64e6410e89f119fa20ec1e98b73070e4eb418d8edf00364e1a12ac14b03662ffc06a803f00622fec3a68bf50e7a2fe40bc87530eaa19ac52682550ba20a348488143047201b49cd42398472152212ac1b317fe035402b803117f61e2c3aa8bcf0c8608744f78ce710a621440bb837c8137003c5fe803f16ae00c45fd81250e9a2fd40bc87530eaa19ac5268b1901360f4c9a9825506d2174426e828d0d8a075445a91fa84ab04940078e2117f9026e0078bfd007e015c0188bfb024a1cf45fc874d17ea05e41218b1906d200fc04d4243801e2ff421184391a621ef45fb409b9d8a095412184d50a920a0c04d425589ba090e2f89115079508760d981a917fd05e60928bfb001e2ff45c68179104d06ce0a58ffa8333087470c414b801e2ff401f8b570e7203545ff888d0296090c1b98daf1631052e39c80d517fe00c45fd80570f1600fc5ab845f13e227dc4f7814b1a6a395467381ad18de2b9c5fc8bf51c9e37dc8dc8def0faa38f40bb82c710d60ab20a5c73901aa2ffc446803117f6015c3c589f71caa1252082c423237103560188bfb00ae1e2c01f8b57024a003c5fe8e23104e27c44fb89ef19fa3954673913710720fbc12a403180ae225401887e10d0a015c32480d518021eec32e40d580ae00c406a8bff024a1e2c0078d3717f903563f087e3112a1ddc6998cf3035a125c345807585d2062c2cc8014806300c45dd889500ae21949199239034e1a9a018c03100ea052c00785050e2203545ff8895109622a42dd880d090e28aa03ac00f17fa01d4689830080eb00c406a8bff112a212c1fe88a900ae0ba40cc81b3020a11bc03a818b08b906ce01880d517fe2254239884a833300c406a8bff112a015c0718599109611cc082414b80ae1ed40d3803101aa2ffc51588a8820b225478688a881ab003c5fe8bf500ae1e2c3358125020a30044138d3713ee27bc4e08ce702962fdc3d580d48297214c0bb86911ca231fc6ac8a1c820b015c3d987ad17ee052c5fc40318062188a039c31700e500c60188bf9112a015c3c5800f17fa00fc5ab812502962fdc3d986e31bc230040d38104829704940078bfd104e015c3c589f7138235bc5f0412b82ee0b4450e4031912a015c3c5800f17fa00fc5ab80310f5a37145ff8c01034e0494082c8271a6e27c432480050fda2e3202bc03f16ae041402b8bfb02962ffc0cc81b302562fe43af81a913e200141cd8b8c8257052c5ff812b03510c2e2de86f9100504ae185812b17ee041402b8bfb033206cc2d18b3902962ffc44a803f16ae117c4f889f713de) (ReplayFast.packedGroup 6 0x3e342e9862500660d9c0ab80230096047400a8331096e148c26d867e8a472eac5d78ba90a461c762a286228a4715dc29f8e9d15962eb2198c5b10a4613e42c78f650c45055e5d1867f0bee17a43128bab0cfe136c5d48691096e2d3c1b98b111f1a012c01984e900322e8c5d785f90e3a4abc4d889b719ce282411f8b8502ae2ecc4ae83311071055e0ab934f176a21246fb882f17591c765d58691175e2d3c39c874d0bf6481c4248bb5269e412c75e8b848cb707b428e46578096148c4c585b70b6228449a7811286bb0a2408942fd80560d72156c2ad05f9016602d805880030c94000431b88660c6a319c06d19dd0896935822480071cf4001401b8c66006a317c62f003515062a0801a825b04b400d41338266006a09cc139003514ee29d801a8a8f196c00d45458cae006a29fc545003514de29b801a8913151c00d405f8a7e006a02cc05900bd0006000871c890b1214244471ba4621e7a18dc38706351c4e3c78edc8e230e443e8445185d21142386c38510ed11ee444847a8e17279c238444d8df6113211dc02704751c161c188c48dcf00a438d44bb80561c120ffc38303fd112e37684ba842700a4225408d811a084a1b1c38106c51b9637387e6820f1b9c08341b78e0e06da183c435060d1b766f4847081330a2c04c46a9911e0fca353d01711810a9eb56849083830a9c0e0469f8ed644020d0c57703411a36a2884708cff454426246779c0a093a336c9311b0119a6ab388c08ccf5a3486c463598921242289c4af0a2518b646390c48c5318146c040238ba63e345a7837316222e8c10c804b0c4a0d9c01183650c0a2e847e28a110bda17a406e84cd00ee5994809402385b6008c13346259042174a311c62d0035008e011801a8c3318d400d45fb96ca11c41b68bb2801f003c85945d3801e581a2e7c00f1059103e007840e8b8f003cb3745b3801e437a029c00f00a516be00791228b53003c68840c3801e030a0d0c00f034116960078c4c8b47003c6574501801e1402079c00f01e50e2600783888b3f003c4a94589801e45522c3c00f1369008e00780228aff003c8864575801e50e22b5c00f29ed1596007954e8aab003cac5454d801e4d222a4c00f2a79150e00795248a73003ca524533801e50ba292c00f26b5147e007914a805b003c01644f5801e3cf2276c00f152d0eb600783ac8993003c44c44c5801e2ec2251c00f113912560078c288753003c1d44491801e2dfa240c00f185d11fe007889688eb003c44d4471801e30d2237c00f178d11760078bec88af003c5ed444f801e2d8a221c00f164910de0078822882f003c38943fd801e1c2a1f9c00f182d0f66007870c876b003c388439b935e210c074438d8e0e0ed21bec00f26e22dfa1b4c38b0e0e012c465435b801e30d46148c17221a5ae2180d43f104e27c44e387211682304c8be8b5e85df003c61a8c291962305a172c5b70a490896112873085bb0de459442d5801e0b9209ec289088a04f2169c82721b1063e00788990ad504660c78118851f00144f141cf839e0a3a14cc29904e90a4e2bb90d8850b444400d413b8276006a13ed2510c3109de0c9842b08cd095601380290689093e1278b988317062c2f64183a4921cd439881830b26044a121c36d231508e60f0917d045e0cf40a8866484671d7c39893e90e5e43a49eb409b87420c9c04d421d8ac219ba102c20f0386002c6e141ffa27e398c33341b3870644fc7318e3882eb109c0ba866d1f7906a619381fc82f31b3c369869b09e905061688794824b1694538407587ee0d4c1a7839103fd006e0078bfd003611d2030c1d51b521aba01fc9ef19ce27dc4e0803e80af10ac50e401b801e2ff4418801a807f1e4467584ef1ada00c6369869d115d006e0078bfd00361202010c06b01ba17cc40a84e080372dcc21b8bf7179e19ac0188bfb0cee2fd43488021007e015c9038c01003634045c6405782822ffa01fcbf517ee2fec0928bf717f62fd4010803f240e02a4600884900362e346af934f080e0a2c92a84d7191a185c2c985f303a60bbc3e59283040a01d4149401b801e2ff400d8ba5084e018201fc01b174a01b403484c917fe3ae487d840500ad00865fa8bfb004200fc3b78bff0a0e0b5201fc02117ea2fec01f812589922ffa01fc739001e2ff400d8ba50eda31bc40f8c010f2202a401f8ce1167102a671b8284807f003c5fe803f0be6228425b8b570fde4aba01fc7c702c203846a0805680432fec3bf8ea3101e003c5fe801b174a0af415882bb0042300401f8b8d06b60186054821d1a6100fe0078bfd07922c142118b5706da34c2018c43717ee2f3c0308bf50df2136c74f8bf90b7a1484274803119422ffc092800f17fa209c4fb89c11bce00fa030c031179e32845ff8125001e2ff400d87cf086e2fdc2828ba50cd62934348882713e227dc4f789fb19fa270467388bb0282018441c8e210eb21d5c14692390e8e053c1b0887d058e30046ac842b06b6109c085807f12d22494794817903c208cc5ab8b03037a213c27641799a7634d424586b1098a002400588cf09450186335801b001e00c45e78ca117fe2ff421b8bf70d220504092882713e234d42828ba5149a0f4c1eb83eb07d20f9c5c68b570376388c39c8757010201844b581790d621314004800b11ae128a0bcce1316321c5c0078bfd0062)) (q (ReplayFast.packedGroup 6 0x1066745838287731c0c2d14383827618ba13ac24f0d3236043668d51137a270470684290856271c50b91f901ea04c4311862f08ae2454296815b0e4e09d40dc813b0a763f2c769433188ba1254460833108ae3f1423784ef0aee131486c84271aa10cc66e983af0832117424a88c10d32171440f82e921b211bc00784ef19f22304262881f21b2003c2138cca85d335c42de86f907710b6e00f8dd51c010a6e18f846e839b0b6c17480d4831b1924311412d8706297a07aca07142a1fb205dc8c30c55024630e84570176007c44a84910e7236bc3dc87e7012210ec071847308fa16d46e894cd1c02164c14d812c8123007c44a8739108203d424a8739003e38043f381a7106a230434c861d08ae02ec44a8daf0f72093c248845d012200542bb830f21b2124c0c6837f089d024622e80f5092a1ce400f8e010fce069c41a88c10d32187422b80bb112a36bc3dc824f0922024419890d9031a113c1bf94810d06497c0e681f30f820d9207ac01f0176225434284950e72007c70087e7034e20d446086990b6a03d23f3c0bb003e2254344461d8176007c44a8689003e02ec44a8685035e110c2de861d08dd107e3038442860735540278e5f1ccd03d607a80bb003e225424884570606107c20688190812380426e868b034e17c4748862e883f113c22b8303049e1ce400f849108ba15dc86c841f115220840c6441f9ba64fc2181c0bb003e22546d787b8831b003c4608e0108e23f14002846f137a35b207ac0bb0922007c07a844f103250c207ac0bb003e03d412793530fce1ee207ac32f08ba124407180bb003e22541d783030c0e110c0d7838718ae3a3c18a8015083e03d4469818c860722548048cf28177007c44a87390176210470040bb803e225439c884101761be4418801f092210ec18783030b4520c600f88158a8e20362a280148fff3cac2d140bb803e225424884950e72115446087ff01c620343c5879b01aa436418780ba901b124439c801f112a1ffc071849508e2115446086990a8e00541878303101a16f440c846f089e1ee41278005137a35b422e47ff8b6a166440144558a8e3782096c895025a4154071412d912a04b430c8349002a152c0d384970d161ffc22a4349912a16d42c989cf13c904b644a8349034e04b461e4349912a00542da89cf00de4a044d283490c451ee600f889509221ce421987b91c0220ec40a93ad079204cc423806f062a09ec2f780150b3220c2423c43310760f2440a88950b760b8c00a85450d0920ee9a98c5b0b4501ce44a807285cf0c3c1738808906b1b8c6f042e3861e0b8c40448318b26188a416c0e502d64cfa414d5511eb5208e44a854725bd20762da85450d15205e00a881582720f2a407c6d90029202e2de8e4c8ff3180c23747e78b764fba259c4b31cc11ede308846e8dd3316c57893d4803f0a4c00f839e8a271ba43db821b061a1b8440385130d7d1f4637d8e8a8c2b1bec733880505d20b8c1e4459b8df63a2c317813b08aa188a27ac3130b3505761e983d52046113a077c13300dd007e05a815d08e203bc00f83f30c2a433424a88c1001e117420784f50fc6124227ace331426271c67e8a151c1a36042278f031f6e20f448289770daa13d4106c6991bbe08f4106820489eb38cc50a8e0d041217dc69744d58c9218ba166c2990f961c9a14cc2cd0531096626a86be82bb03bc00f83f30e72057442440ef803e03bc23883f3109a1ce442087e7094503be00f83f30c2a433424a8d810e721d2c3a484f5106a18fc05788e311fe03bc08087d081df174424a83f3219a110c6bd844f016a230434c880b142a284c4998961000a093c6748343067e12440ea851f1da603bc0dc80d30276096227ac4950e921d2c2ae84c5003e0fcc2e88615219a360439c84f5088635ec227857f1b62281c500893319ce1fe486286fb1016230451b8ff1089a1afc0ea81ed028613541a180a71f4202ba405c9191d8d1fe62628db11402339c28f8c8f123207547638ff1118113d62ae801f07e61ce408093e909e91fbe7e2846e8fdb0fc48f947e983f256cc9cc913e817b04ec05e46158aee14e483e84570c2a007c1f9873927d215742518471269620ac4a485488a1f143c0d947418e821cfc04047e18c02433230ac39f003e0fcc3f087e9049e12441918387089e453406f86148fd31ce43f48dcd08e11fa600f83f30e7215743f3d3e90a711f8e1bf8f7d2732123a3f0c01f07e61f4694c8fc509e91f2e29686228f773b4c09d41cf879e27840e747b99116211a00fd07d003d1ece1b784428de7180422e401f8d4a380422b86f30e72007c3d4c5ed0f5a1ea42f447ad8c463d0400d47a99ea639f4b31862e803f212486c90cd269e1174696846f016a1254460800f003e38ca0cbc8211181064e0cb8193102d1e7e5d788a317591c963928bea8eef168c39ecd7b1df102ee43e80ba8e4b2fa439e8bee8e471254240873b07e51b1e5f4873b17c918965538bd88abb125439e84808a471a648ea93e289f31c04363443f8d7e1b143808a2486631ee421f4263865e0dcc33b8005164d07a619190b682af1f542ae87d8822f26b427e804b0b7a34741898263057607a440380d3022e1ed2011cba30066174c7c68625169e0dcc58880230c1e2e7c383804b135a16f456984f91eca19fc51383048047459c5a783731622) (ReplayFast.packedGroup 6 0x24a287c04f0bd220cc19a84dd042a07ac1b1825f10420ff43fe884086ab091c3818367227e384c1a7834d01c201bc0fa8248848f1c0c26282470a1e110c1ba87e92189091e26287030e460d5486283750886037c1238e1286ab1c8c381836706aa1c9c07080768e4f091c1a74723898a0d9c2f680df08860dd439190c48c370384201861b0bce31c403747238bd244643d6801b0c36022c6af47039af60df2373c00f1ca2230236fc85d18ca30e22b3c5ed222a159c00d46b38f0601bc2f6816110911a16787880c8cab19ac42686490c4619542518cf30acf159c2f44661a252188a32ac841108a0af4311862f194a227a315c46f0c3b180c22b426184be0984383804e8bcf4d9c04345cf87ee0a1c9008439102d172609985a51ede04ea2d2c4890e5d168602f95268b3722347418f2b0b6e33ca1fcc53f087109a6134908b0c450afe18883f905060afa2c9c1af064210e42b683f9049915b60d7853100be4d4c0b1806e8a6359cc279c0150a8e188a263c07d0ca91216900926b0e5e14fc244805f087200549a9813488fb1e6445c44739e0618fc4d344198c1211ba143c7bd050d0cee19d872e87871cbc1e1833b80be01ba134c25908310286025870701420aec1344253835e094c3bf42718d221e447da41899a6a33f419d4095809606bc4ef809512b6062437a86890d0e12142db824d0f11094e44682530f0615b41384163826635040b180cf0912006a129c311057a094a21fc64906610f1602587010b623e0434343318a7e188a190c53f0e390b6e1fc83fb27350b3602f8622859719247ae41b1836218d2143c53f0e5d06c624881b1050e00cc24842878b9e174c1b3804b1b3a06bc04a818927ea18ba138c88d0d1d065619783710c5905762518844816311741b98b16807329ec619401f88e217ec69b400d8e72007c24880390e461574238800d08ae481c86c8849104202c44608da7098a21d424a845d1f8a11bc6b784ef1382354450b8427281e093c324934f080e188c31785370a7604e41e2813b050e0052058c739003e124401c87230aba11c40068457092a208442483d3240e369c26290d910ea117424090c505f6230439c920721b236047e2846f082e35bc277872b138627046a884431176285c214842b016211b467580e9032a1d02006c739003e124401c87230aba11c424a848102ba02d42bb90d90e7e09c42c4824f1b4e1314006884884e31ce400f849100721c8c2ae8471092a120422e815d016a15dc6d384c521b21f1439f8849001a093c9a78d5f080a1fe426c85b70ae214ec10fc43f07a204e409d80150d66087c19082ea801b23043c6869908ba17143358d811ca628545098a171c1a161c4e38f951caa3cec1958329089e11bc89f84d90b6e15c46ef89d5047a14b400682230e4e261c4858271009207167e8820e82bb1244410803901ea1c8c2ae8471003e05740e2427583fa26120e2c5b1049e1ce4424934f09b214dc66a415d892a230434c80390aee436443a801f01ea16c422e85c50aba11c439187391b4e13147298a131f2a113c87d84d90a6e15c207ac7f908b902c61ba836f098a3a2422740ab82ba1dd201cc0b505b602ac01c8457052611744608fc508de192424a800f283900e62bb90d908ba171439c801f0922024405a82db1ba611c40558649092a1d243a588c1098a36040078fb70a623b1c5098cfd138e027c41e890512ee00e422e86991bbe08f44ea81c5041e0b2c6e1403988ba2304301846f0df216f42628d810b2602c42748607007102c612782311d8e2854301846f098a284c67e809f126617147db87490e963604290852909b20134080803909e204b4227857f0a3e0c9411d83270dce0d1201ccec7142633f404f883d11ce28544c985c51f6e17fc6a880b1085600e2055c0b5092a1ce400f809105b6374c23887490e962304262833110fa4364007847d0b2603d4055845681eb093c22e8fc508de13bc13a84728157436422e84710e921d2c46086991b0214c40558d6d08dd02ae23890d9218a164c127845d0e921d2c35288c10d32360439c85050b7a1be405584e909e213cc29080f5099e161c16691f3142633f404f86df098e07f419380a70cc2113a166c24f21b211c43a58d81085210ac074883d059a131e0dc83828157360446084710e961d2422e90d90a621a64697820b0412166c07a85871aa210ac05584c68b3743646c084710e961d242988d2f04121714328859b1f6e02c42638d508a6327047068a1723f203d2263d0d9085610a42e284710e961a646c082cd107a235c07481df07ce47e43288531142617242ef88dc859b436421584710c860fac04f85a5141219444e582cc815717143a4874b001202c4055859b01ea03a44c68965107a131c32185e68b3747e432885a08b27117446086991b02394c50a8a131c1a33f46b6846f1f8a115c2c3809f06560ca441e89d503bd11f686c873908e2131423e859b049d11f637d8e5314260014828844e866302d424a8739003e124404882db1ba611c43a4874b0662093c149845d092a230434c84c5001e394c50a8a131c1a00142278d6d05d211ba198c331092a23042bb90d9001e48e422e846f09de11ce34c86cd1aa226f421189c707921fec311433188ba374c46083310aee4364007847309de48e4237447388ba11c426282750929))) (q (q (ReplayFast.packedGroup 6 0x4364240887507e623040b590c5020a357a0b5c0a50c365b02082cea3020a440c0b581d5197e26c4673818d281d05ae201816a820b100c15d81050c6501866af802100c253220b5d1cf020b0d341cb816a80c3034418e80210cfe1ce4a1f8403094a06645f48be517ce2dc4082836706ee0de41a68b37162e01840ff89b10b6e15bc2cf8cc31fed0666aed8739287e0f94211925904d618142018bd717a62dbc1a98cb72b6606644e443e58c0a50fc2018bd316de0d4c75695b3142a0666735806081a3357c05a80212992008433f80210e72100c18e80d107ca108c92c8dc1069a06645be8b7b165a1e3c67043e58e720c74010833b01a219d4302835384ae338459a40d19d46100c010882101a205ac8e78353039e07ac0379103027615bc25a40d18dea0e5ca5a804b069a4b540e782bb01a21f1c27d84cb05c90cee01084a4863b008412e862b08b90b4e19d831d0a8e151440082d3002a101c09989e0863b1efc3de83d506390f666ae801487ab151c00a422984521f6219dc31d10020b1218ec7bf0f7a005409c861900be1ca49a8403b8cd600ea169cc6f06750b16311805f09124d3c03783830266350215bc76706422124298805f269d0a065538bd316a61a4c117c45b104e37c44f889f713de078c0ed89c71caa339c11741058d26100c4138df113de0754673834d020a0662137cae7107e09ba12ec0211df1091e32a8d5e845f37dc8dc878f1c7a05dc275416b82d6039482d41a9922602020c3c1d51f2d05fe19281a8804315dc010415d89d20972088c3e50cc902a605f822e80430444010824701ee199c5b38b9d176a0f5454782d28043091c140844f098a044412783d5084e008486680a9081e117485f8fbd1f9e284c22189410aca04843d4801b0c5e14fc0cd818702fe154c2484111804204440548021048e0574162428b8a12026a140c0210065057669685ed269e03740ae426f82660f2a088cb5909461d84424934f021f017c00d81098b9204e46e240fb842a074a054c5390043008440f847b004203ec1238fc50bda17a426680a90212093c2a484c521b2113c19183d5084e043c06e80d300960e2c03b821514225992087c44f017e110c88a836b067e24bc67384d510a90426123802101f602a42f484cd0bda02fc088810f01ba034c03b826f10423ae463782810212185c0e9426f81f6008412380a90f5104465b38bb50cce1a82087c5ed048e445405f80210c5e208432482210972285445b88270c26008c7058b0a815317a426684d70bda3f149a7884901521d2406988210e7e1acc13782bb056e16c42a286230d0e12cc088810f0a5241fc1ec40a98bd2135c05491150e7d03ee12385c7004203ec216828b212217b439585e901a6037429286bb2736074c14087a88517110c3db845c81f703ec18e856681f7117424090d908de0fcc07d85ed0bd2037441084b711821e4495c8739001a2124721828a81f7150423c88491d4603ea2e3c5c70042168c84885ed0e5617a406980dd0d6e1aec292939b1352074a2b3c5411e3a21242b3865582662b9a2e3c5ed0bd244643d685c70bd2283c0109119048e198400d86490a8a09bc9a7883f09a220843a585432bb6503c69b8a15004638341b6959884df212413781128b8f171c21644b989722d540588ba30f922e2a2e3c655048e11e62a085c71d71116e1b6802281f703ec036856f0be24454941845a81f701bc1589113079d00862bb849100421c9c12381b101f61a543a496050bda02fc06e84791d711d26696882f26a11a561238b4a81f71ea41238021036217b4696934f01f5008623d80210921062e6fd90c480431c9c3a48021063a091c78e960507a606c42f680bf21721b2a010cb83048e06c441389ef19ce1d2439380211ec6192433040218042062a145c74b269d062e75c934f03160a2c34a474b80be17b492a80d28e931c9c3a4831d0f511d2612381b1104e27bc6738b830bd2446416586228e4f1c9c248473fa69e1acc85588488e4f538439389ee8153445439f8161080a4a0c054473f9d72350403480a88e4f339c32a82470bda445400d862f0a7e19242a380152d1215044f04655848e0b162f485ed222a0b122e3d1290509056e0b0815b058a17c22b3c2c50bd115062b3934e89d70a6465b435589d630ca123c54106aa091a2a0c727048d105693486b4848f091c2f642c580363d4c317415d82ba34cc4244247858a091c07d435386a607bc1a981f50b8d104e2a0871c869f35ec2d142c5858a0d3c1aac403227e017c3d685ec869f0b14a788eb8858b35ec1aa8491098a110c39f834f0826105403b84c509220d54221873f069e0b14201842d8bda17a488c87ac858b44fc201877b09ba0b142f8434f885a16bc1f98af321b221d4240800d092a0d3c12784271ca6029450a865521890d3e1f98af321b221d424a8481069e431468280a50c37276c21189c7198e49621a7c3810c360d3a3a0c83300dd10b657990d910ea120400690231f8a43142378dfb13ba243402381d5085a4d6239fc1cb06ab35ec1aa46559cd638fcad9435586aa110c86684c5048e1cfc2018293049e0f4c43a90e512aa339c32a88568e7f15dc1aa815c8e4f100c3d4435594660d52287c0e11d72100c89f805f0f590d566af87a8848f0d9c38182471af609241aa8d2d0a1d1c8e132825f0e0e) (ReplayFast.packedGroup 6 0x11a48098118832f008418e8023020a05340b5818b039e20843b3836702c209240d9806b0b6e136437e8571238214f4809836508a206fa0c5c021032e131486c848108ae1174006849510ea093c2e28e531426285c72a818b1042113c46086991f29062e0b0818a832f00840e7802102c2061e9a281870cfd014602886ce830f0ddc47b41618e022bbc0fc902302c23c445738840829b05ac011831d029a1d9c0cb8d5f0c5a3e3428f844e829b05ac1b3810500460c740cc84c521b2003424a887510421f144608187089e0dac28f8443218a012c3808af5269e05344248a1315ce271c099838f098106660b58023004206640e7c45b20bd06661b3818788060d3412381ce82d70414011831d02d6131486c84810332093c0ec882111821e447298a1512661d9c127884902820f4c89f844f030e15220ecd0d9098a093c213802108ae11742e28481001a125443a91b91426285c72a882111821a646fd8f95218a113c53a85548333008c15b816b21b20414011831d10421f1424a8021098a120443a8821118200340a68a13142e271c72a84c11bf609ac86287010aaa012c57a934f109219541e7416b804205aca6441978ece1c04755882482d7065c011816b0ece041418e8021109205041e9913f094a0664410882713e227bc69d894119ce08840f2877d03fe2e140ec81879cea1c040c341ff904e27bc673822e83cb1e444278cab053e2e4a0ccc02117422e242138d3121ed065e01182b702d7008433f816b0042065c0b6819917d22e2c3c7933c833305ac0108605032f095c6938a5682d70c74011810510421f1441389ef19ce0536410934b05ee108c1378d5f109210149a785b709b215c429d8537043d04160828490828316dc26c8238820b0084b5640f382ee050202bc46b15d6119a011c02100f20c74282866b0042015c0118d81098a120422b83f308ba093c2e280f31ca628545098a171c1a39542488105218a0bec3ec8157016a230434889d5225a08f44af8049065609d2082c4811ca6285c72a8a151c1a39ac50983f31b021414118882111821a446a189d500b208f44af8f9506520cac0ef822311fa260448581e5041e32fc17984a881e7008c2408791014b065c248402380ae008c18e8021014a19fc01094210042041425280f317162f9c2138e531a6228541b3836d06ee0de47068b55166e2c5c5b88d471a86012c0ff84e9040e16dc3b6859f08363f04391873481e7008433680f3142a285c7358e0d116e395456f88270c0a0db45c4881b17aa2dbc59a855516a61b3c36689d503fe016427485f90bee16dc138859f06520cac25b81df22ea1ac2079c60514ad02960b593690042181486d405780460c74052848107e611740798057050228545098a17143639ac7068e5511760a2c46086911a8e350c27482070922053422783f3098a00841b3836b0a3e110c862804b0cae284425b841b0d5a1ce439a414d898a113c240802108ae1c5c282866b1b02383422e88c10d2208f40a689d51a8639ac8d585c50a1206642c3842b064e0804483820f05f60812145c2d30045053621482f3029a1f543a882288503113c010845707e61204262802305a623046c08717050108a60ab82288503483c428894f19d606644de85f91a8d0666098896302161a442e28d350a12257c04d817f097a237435685570a6903ce052848100461e4416988c0814b008433f81992702015c0cc80a50676008c07989f113ee27bc4e08ce70c0a2d5422d8d3510a6253c1de842b05a62f9c37f93ed1ab222bc0f082fd19bd08e602f85708333029419d8023004229145e98bcd00ae2d4c22d882713e227dc4f789c119ce483c169881b17aa066436642058fb2055c16f4111904e27c469d8d3501d208e44578dff0222475a0ccc851129e03462fe828a814b0cec011879101a20292079c605104e0db45aa40d18f220b4cb4340a580420b4c5ea40578046100c6af8eb90ede04cc16289e10d09008e02b831d0cd6008405280790046131422b88750b5e1174227824f1ca617148124023a842141425280f3175a1e7c01180d081e727d425285050e7603441b6905e814b008403c8057063a00840cc943f2bb608146c084c5001a1254240845707e6230412784271ca602942538a15142e38342c388eb01e60ca41958126840b008433f9421004227d401095db094a50fc282866b0e7603441bb8379040a0a0450a8a171cd6383472a8c930c0a1f4c25b8b3717ce167469e859e8503576c117ce5322fd081639d95db0042295c5c48bd516de2cd458a8a15084e012c0ff8e6b1aa216dc70192ae833302d40b5c021020b3b9c302870e81a31e3c4138d372456421c4f885790ab201244e3898110f225dc2df4061864a22ba02bc31d0cd60084030805701a21b1c5f540d180c20084335831d00ae1894302800c80af0ebc2828105287e015c6c084c5092a4364240845710ea0fcc22e88c1089e1c4c12585c502d628545098a171cd6034472a8dcb130a1b5a0b5c4950b8a120443a88c104963604907894f026201fc0858963121603444de80f3115e081473489c881a334d44af8f4d097a05fa02bd4c92bb603445d18be917d62f9c5aa824b08b6382c6988d371126015a082c3af016a53240688be917d62f94822822f16a90346695860505022f5a030c02101a20184262800d092a)) (q (ReplayFast.packedGroup 6 0x28600b9504804b0e7c0cb8457004a03d204ec60308b902166dc8442804b16f40128197013a113c04284c50a3e0dac86284430e0e012c1c6852b096e005c190835a810b065c2278025010a02842aa4085912a16f4862836f1e56110a012c577032e115c07a8017004a16f40cb809d07e623043488457089e11c404284b70baa178c2ef895f12ba26f4500892f1b620d0426281e1218a149c0ae863a810b005c01285bd013a065c1f988c10d22115c22784710aaa02148628707009626b4050852b09d215fc20d84af06b6053427289bd0ade338c36640a181423552042c69103c2337c55b89b10bae2572012c09d032e0fcc00b844f064e0c942de850511821a4422b84711b02076425b84bd03be22fc0ff85550202009404284c5209243143838166810b1244191824f112a10cc6898c57218a0bb40f0808483ff005c19283271b02115c25e81df117e05fc49185df0bc6141423887cf0e721d6435584bb07de0d1449a89331a0e281c6d884c51aaa43148368025020215520ecc017089e2304348847103b21ab44db8a0918ca13140f2cdb90aa9076600b844f08ae230434881d9092211c43ac87570aaa36e4262857f03ca35fc35841e5802e16f486c88c10d2211c46c081d503c24314383804b135a0e2c132838d09d2081c2b986d11c1a17920ecc01708e2178419c8337247618820b3c1670719028618b839d0141072e32083b081970fbc32180cb04d9067e1f681e31159066e6f38ddf23e60b441d041979df2066c5a9809d1036065c5e98bd50ce6005c5ee8a45104e27c467e8d3b1a5225cc0cf8813037e02045e680018c26000436a419f904e27bc67389f7138235644f8895f064e005c5b78bdd104e27c42848005171219ac52286f717ae27dc4e089ef19ce31fc67e89731a5234ec5e68555033e36c47118e2117421ce41e981092759067e522866b051a21fc0a98db91c0e2e844c183a10985065e5a9819f032d06fe1f790c71c41066e2bb819a836b04cc785810883374e0477c905d0aaa067c04e819b02bd067e22d819518e626b41d384591a25066e99485bd104e27c44fb89ef116e34d467e89c119ce35844b9811b2d0e1a446948d590bca181433f8b37112a06bc293858d0719057e00b82d4824322546aa83170a4e1ce4785878b1b8a067c2c8411b83c23e8c4f88d3519fa34ec1de897300ca46b444380810976146a04ec821054d026641081b080b30fec0f24021802e2ea460c87f118c9005e01080991b4e02640908099002e07fc08d4017802e057c04c4017813a005c1f98457089e16bc14980170902016486284951c9e26c44e28875196e09ac0cd85c508b9066e02c90c51c9e26c411f84910336093a0b8c4d3253102660b88099092105c604e8016813302740b880990042160c0fd837f081a21243bd85db09d905c62bb8017013201640df8548813315dc00b83f3219a120401090d90132160c0ea8171001a12542d788bd250a11720b8c0990042243c287839e8133005c22e8017089e43641f990cd00b24314240809918d2125204cc0170132016602c809d8ef2008202cc017013a115c02c845d0042369c3f0409d80b2005c22e8fc508de005c304811b2199016600b81cb00b2207c86c4059802e016424a800d013a0fcc10788c10ba2005c22e8481023643342078609250a28bc1258a131976076202cc09d002e120410788c10f2221341f98d810462008422f81b51b6e43342078851142a285c7358e0d1caa2c0c10f873918de23ac0a1869100b205c4356421f80422124679805f059a135c2b8858b2a4d02761cf801708ba115c1f98481041e23043c8821f001a4aec23780210396223404e82239e56155210fc15f073d06d60da8020841f20840e5419983322d7a102c1a7087a12620ffcfe50041079621c849683b3271c43c4099813215220e5c491002f15dc00b41bf8042265c0998ae70a6506ce25982848337008421991a081330264010419986e62c8204cc433132e4dd48d08289013204e4099801518de01bc39785990599065e58a837316a5005e00b803283170cc431781390029005e00b811b2991005e0108da7004236dc0cb811b031600844468555035e0e1c00b8d8d2b6e564204ec021070a16c42db80e30139065e0108db7032e0084446811b0aaa06bc2698f8913de339c1658688832f057c08d818b80423be42aa82530b3505ae6fb887902c319243e5415f9b6e0082090c8b30041046e010888d1b1a36dc4208da7108a0af48818cf30f5a1fda010c577004103c600691dd0929021648886ae805704a40cd40298056009c0148085146102ae3148a488047258c5254021804600841cf402380463b0407890d90046008422b84c50156093c08d8495001e00340e5844f0646230434c842708ba161c2e2894313924b44a38871f0c92048429686188237208408d414d9a76345c4af411b892203c612e80f1004504665eb869317a50416669862e81e316f44448845108234cc0af868e819f04e42a3862e81574d1c011c023063a0084082816b06ce05340c587671042065c26290d90902115c12788c1084e1e444298a15142e286c4998e55117604642a4844f0e0202ac7458f970d7e110c0fb84cf009603c480980cf023504663b3836702c243141ba82fb08861f640d9859d00d6136475c90fd0dfa15c41e9834b0a7a) (q (ReplayFast.packedGroup 6 0x27044f78ce71ab22cac4f88d3521de28c40868b4f13061e1c0a187471e16108c084810f211201ba086d415169a040e44a80cf247248cc2a2810d0029033600b83af006e00a45ae8b2b16ce209c4f88d3521de27ec45d8d2919fa28c474c866b004a17445aa80cd169e2aac430842715860a32066d4151b7259d204bc5cb0b9a080491c835919f5010e01b80290cd600942e880430fe250fc413917d13e228b437b8b4080871fc40148b6716ba2d7c59592fb104e4fb469b830113e227bc10582091a6a33f44e38ce7255e288441c8cb510a60ecc4be4037802e00a46118691187253045a38b6514d219ac01288270e1627c44fb89ef13f634d469d8d071382339c4c788bb19be31fc6ac8097008630c401b891d1a8e34c46a18d37093e05dc38c81110f29010e00b871718462d1ca608cdf0ac21a446ac8c7f16ca19ac2e887cf00862ecc066898317dd033606c89d30eba0f8c17a8aff23fa033408182448087005c5b28b471846530466f85610e2e1f3c0218a6908be0aa400b881318461a446ac8b4719be29a45f78117052e2f240b98594822f005c25b8a690ba214146dc85eb009a127456d85031eca0cc2021c01714d2010c7ff866e812f005c61186911872356463f8a6929d20a7469b8853225a05dc04d8a1c805315dc014404387b6395a014ce410066053400b80430cd6025c118823900521f3c08b80250ba24f4c3a689f3104e27c44fb89ef1a6a33f472a8ce7193644dc41c819707de21fc3ef854f0abe3de43ed86b50f161e643cb82ed055a0754543891f091214fc07485b902ca029c00a96c31992218421d850c808719ac11c80290f9e045c01285d1008629541d280170f9e537c4138e23210e27c42ad8cfd226e21fca864043802e1f3ca6f882713e234d464d86f70085025e0198239004a00a408b85d10cd6067400b866b104e27c467e91370f9e025c1078a551722033c64581a50e7231947118839175221fc2a781a0841f005c335882713e233f489b8d350f9e025c3a689f32462094c41c887f0a9e156c8d69087165e1e2c10781a1950e1e2429f843914fd067600b882713e233f489b8d350f9e00942e894df2a1a1fd464d83ef10fe1f7c2af90871dea0e92021c82116f500a60198017005229b460d8c331872045c01285d10cd6209c4f88d3519fa001437b8973173a30b40ce81a10e722d2441c82471c4500a60218033002e30c408b8029175e0f9c41389f119fa001441c950d172e1ce412bc0cf034b0a1c6bb4043834a00a411c8043006508fe401814ba1d21cba021c14b0086208431a4043804a033c3da86ef008616f40828545002a086c18683c710420ea413385170bd1052e377802510c208fc12b88210f5621a433086490a8e1514767814b0029095e3f88a02847f1bbc02185bd104221a408286490a8e151476780150e724e243f84105820a1a1a0d2c0170052045c11f8c19182a2ea40d28e1f18c9069600b8c1904ae11d40d24257802e30643f88739167a06740eb8b90847f005c0148117004a08fc6188b43175e209c0f089f11a6a34ec24541a58e721fc43d587310e5e095c37690e913fa069212bc7310f0a201416b8318847f00a4019866b022e00942e88239047e094e4138e2313e234d467e923118ca25cc41c8b31048f46b443f423f804a19ac2e887390fe21d643ab819d10c22084b028e210c6206fc013828c812b1eac39886ed0b7a0254403813f25b508e600b9142833b1eac14385a5240249ac1ea8382805300a4019819d10422df20eec4890e6d067611c819d104e27c467e81dc8473005c61882c3045f005c8af4029822e00a460a8c43002e2cf460c889502f22efc41381d713e22e4467e822f10720f4c3138b1d035e36bc40e86d907a908be39c820f0fe100a601981170052005c012866b022e17446188a611eae2d0c41381e113e234d467e8d3b0dee25cc8d68c27041e1ce441b821f83fe0a32107c4852402322c054c547031500a6012866b0ba205e441389f11a6a33f469d8029041e00144b980a9106e20e443f91ad095502a601287390fe21eac397848522322cbc41085f12c0a02a2107c01702f2457a0eec89510720f4c16187d70b45067637787390fe21eac9784135826a0052066c05b03ba0bd47ec834508da0c9c0ce9325019907fe0a981550689045e4108b4a808716f4377804b022e010c29541df835a01620ecc0d30be5071644a8387035e3a3c40e811d0029065e0aa86af046a0a9414641798dda36e4b25804d0f6a112c75b8167861e005204ac5bd0dda200a012c017004a02540b385770ad505b6098847d0af63de20b3c0950169046e7f58178812b0e7c00b8025012a046c2bb835e823702545e9802517b2026400b8bdd16a64f4c5d0874d148a19ac4f9882713e234d467e800512e620e45c483ef13662cd48d6828c812b005c01280950236295460c8b5b182a2ea4a7a845b029a304471088270c82190c4f889f713de22dc2bb8e7119fa39544e08ce70b863c5447a82f902bb0fc40448d590af61604483869d038905364108b768237009404a905d02be05b49e9867e812b15dc0128095023501f603e8d030451046e00b87c2812b3be404c9381002e181482e802505aa15542528a490e9a209c4f9811b13e2177c59b8d35000a1054a0c86f5073a2e2c0ea90af1042025414383110ad9) (ReplayFast.packedGroup 6 0x5c2124281802e1a3213ac01713d109be00b8a6a84cf005c2244265802e361212ec0171d51094e00b8e98848f005c1af4245802e0aba121c017269908e600b82a2843f005ca74421d802e15aa107c0172b2d083600b94de8417005cafb4209802e552a100c017099106ee00b8c2a8343005c23f419d802e11d20b9c0171701059e00b847082cb005c5d94161802e2d920a8c017164d053600b8bdc828f005c6184143802e308a09ec0171871049600b8bc88243005c5f7411b802e1082088c0170839043e00b8c18821b005c3bf4109802e2d1a063c0171735030633d86910f423c0c05c808912360234324864d0c9e188c098852d05c232d41688a6f13910236763936b1426419476540618d220c8c00283dd1cfe26f450988ad1ab2377c63f919703b622ba010c0170d22113c2388d81049e0c8c00283dd137a284c6ac8c7f232e042c03f813111c6246c010806110720e244568a0714021a8c4b0893f221e051c674406187ba0c8c3ac80611e0618fc500826d191e24fc0a383fe8043005c238844f049e0f746c0802100c220e41c488ad140e03040f18e6b0e3501863ac82a080430f74191863f018e09b2000c577002e000460c8b5b005230440108c15104e27c40028b9119fa44dc4fd88bb13de339c69d8a55004a174460d8f1500062144609864900c204245d484df18ca1d4c311828d031618bc244836103fe04ec28a81d50119042600b8c11182a306c78a8c19104e27bc67388510c92000c6098d31084627c40028b910207188c0c5805f1ed5018600b8d311832209c4f78ce710a205dc4f88cfd226e27dc4e08e5514aa49ec3058f03024a2bb40578d0305a225c408d40218aee005c014800118222d6c60c8c1b00c2040c63b943f18261fc40108a091402272c673871f02c23b1a081cd95002e1c5c0008be500c22ea4019866b1832306c3e7802918222d6c01285d1104e016e67e8db118ca158c4f78ce723f2260c47a813112f226243ad805b0c89033644a810280c300cc000802916b6005c44a8c191836209c4f889f7000a27045c8803718ee50345298d36806f06d401b83f90035010e01a81b51e8500de0da8d4b006b1d8c0874001806615dc00b866b005200942e88035046200dc0218e99104e27c469a8d6100c20334619805700021232066c691104e27c467e89731a6a029e3a689f3037620e2000c0610ba2005c41389f1000a3f9c3358d351ac21bdc2838c271a7633f4212800107de388441c8ea903fe1ce40ea8d0f0c1e14740d78bc10aa6404c24484130a61000641389f11a521a4467e897313de263c67389f7138234ec1598081015e00044af817309e205fa030c0170ba219ac41389f11a6a358437b80051fce33f44b989ef19ce27dc72a8231183e309460e93d30e9a27cc246883902aa0a340cb87df0a9e3de43ed878b055a2a1c48f84890a7e16e421c8f7f014d010e00b8037006a00a4012804300c2209c4f88d3519fa35840668b67176a001436f8b9d036a033c3178dc50a8a2e0c09e8014819b209c4f78ce713e21f3c118866b0ba2015c5a780050dee2e145d680cf036a18bc324854510aa0cb400a4057904e27bc67389f7138231fc4f88d290d2234d467e80d113f622ec0668a6708561d1c2d68056819b1a446ac8c7f056601fc1f5892511b23882030c043006e36540148b5d17560f9c52c866b004a174467e80051b9225cc6328db11726307439c8757051a033c0a18dc50785010e01a8061019a010ca7640cd80c200d418b8895006e209c4f881210212001406690608213209c09086ca820753342f785bb1ed503463ac8839054a1aba066c0cf036a3714317801b22c6151402f85dc813722543eb87eb26a5018601b87f1005250fc33580250ba20184711882713e234d467e8d61197e08d4441883880c300dc01480250ba229645ae8c1d104e27c433586f6806f005c0148c230d2230e45b28a69006a08c4335882713ee27bc4e08ce718fe356401b80cd1766026c618891d1a62350c69b817700c2044204dc01717661c5c41389f11a7634d45b28a690f9e03445f78691104e27bc67389f71382356463f89830135034600b869114d20c940ed920504860cf465f86b102a2087204dc82713ee27044f886910136130a066c0170cd608c46118691104e27bc6738c3913ee270463f803713e229a45f780cd186224746a48d311a6e05dc06840cd802e2fbc8ae80438a4e592c6e24037802e308c61c882713de339c4fb89c11ab227c453494e918560a7469b885302ee0f044b18a1d1ab2042c48489c7041a026a01ac0cd008600dc014866b004a174441389f11a6a33f469d8d6112e600d45a481e1235a040c5da821f1b61040e41389f11a6a30945a481e11a3630cc70a8739000a2e7408180cf076a045a01ac0250ba200a433580370086033441389f11a6a33f469d8d61006a0424283810d168504264b98c1f167e27cc0f091ad043d00d6014882713e233f469a8d6113f622ec4f78ce713ee27040128109006a1a446ac8c7f0f9e043467e8973166e2cc44c18db10f0e03a42718360806b2eac59f80351b61045e44a8dc5100620142da81668213209c4f8800502122cbc59b8103199d042641389f10212043669a81e11576337a084c0051726040c33440cd802e010c01b80291d32114c5ae80cd16aa2d345b3882713ee))))) (q (q (q (ReplayFast.packedGroup 6 0x255c1ee83231b0213140658647084e394c71584671a3e1e9c258408582ce0f74460816b08ba12542e2869903d20324042419f806e3be401b802b004216f437c81e5033e0286050814c833f417c4308021292e00144ab8a130aaa19fc2138fbd1ca61194324878b05da289c9d1416b912a1be42de8135034e151c3454037805600847e2803702d6059c86c88c108de15fc0e1819f08ba1254006800f0d3220e418f8a068387059c262844f1b02093c1918427201a09420b5c0211f8a53b401b802b00423f140b5882713ee27040cf81c503862d745aa8b5125f635bc5af41c582860494090821f1ade06ea0e1c19f1f8a168c7e288270ba219ac35287cf0ce201c40f896bd040e27dc4e089f122ce19a46ef805b17d1067e091843682d700dc01580211f8a174433586a50f9e209c365822f033e1c5c4f88005170a2e4c02d8b8a81a7001c3e88670806f00ac0108fc5112a00dc0b5824f02ce113c86c88c108de117400284ef137a379c069849482d700847e2816b045d00de01b8059038905ae01580211f8a05ac0e286cb1f8a209c4f88005173a070c0cf41c59f8a369421b88950392033c00a830f03be071421988950f02044c2dd84dd05c6507c2f84113a6a601bc13d8112839316d42a289cf0c461e0429b834883872254069cfc50ebe0c842d18daf212217b42a381c901a505ae0b5802080b30c5c039889526a618543c081ad103a01620b5c6fb1f8a168c0b590912736001c5dc83b8833f27c44fb800513822e4c5c38b8b045635bc5ca416ba176168a0a5c895103a038c24c41358ebe045a015c033016a00aa097c511144a409a06bc7cb0e3d00ae015839e812305340028b8880c306d475d87310e5e0f0c2d282890a7e0fec09a402b804200cc0b3844f21b243344608091217e093c06b84c5033a124422e806104661ebc3d88589036a3aec01540d7806600842278091217e093c46090cd21b2117406b8495001e38cc34c8a1502d60a6a06bc75f27d21062048c8c1219a43640b38091098a067422e80d700c3125400680611c65035e3af882b01ae10da048c8c1219a43646c0816702960ebc22e840f025e1254048800f1c661a645098cfd153e067c489808c825f04bc21b419f9e060eac0cf414b862e1bec46090cd02ce093c0028a1308ba38cc6f284950f161d7c403882b029505ae21b86f902d5035e37d875f1d3e1b0411f8e8b04b213740fb8dc500de035c094419f953e02020b5cd4f18b61e040998f42825f1bec3af8e9f1d16096426e844d025e3d0a079d1f31d8e03cc6ef40218aee0082075d29b01f101866c18c64805b048c127402180020084000849110420004248800121b200b46c0816707e6113c262857f0f9e03ac0b5824f024601820c9c5bd0e0e012c1c683051f02289a0b5c0011182059c2bf84c500c219ac22783f31b0200942e8800d092a003c151819f115a1bdc65982a103b6255c4de8a130a460aea091c0cf036a0c841ec40eb864600142138957142621548de88530ee238ac2c282c903c2078c271409b886606bc3f5838701d5025e04d80cf062e10cc1c28493024633d404b82608247033c10c8215002a1544209813a81f30c5c1c280e318ae09841b28493040a025e07c8202805b117c00090d900c219ac22783f302ce360401285d108ba00b40068495033e1bdc4ed8a13012e120443a8df719d61f543298d0301d2247c1568e4f136227140b5409780c2225401285d10002113c6c0866b07e6059c24a86f7142626f404b849511821b9c7638a5308dd0306673898f19d613da052c0cf0642322c00a84391ab500b600090d9004200b404bc001016900b603088950e2e000422e844f07e623040168097006e093a04bc167033e1a446c08323000a0f7493a89bd142622b45038a01047a31fc0ed8e6b12c224fc04b86ad0b96173423784bf03fa245c091961e805b0004460845d0002059c1f987570eb21a44030866b089e00942e88037049e0c8c00289bd142608f463f80c1218a078453b802d0c6e24bc42a80a512ba17f436840c180020fcc0b3844f004a018401b824f000a26f45098c7f0d2208f41ee83230eae1d6439c866b0ba20c5c6aa846f1ca213bc3c586d10b4a53342dd84e1014a391413640a582ce113c12783dd064636041468efb029224bc49f895d221e15942e585cd038610bc02940618aee007e000801f004100ae01a81b505264224037818b0036122429f802a803f007c0ce800102ce15fc26290d9219a113c1f98d81081e11740528691018228545098a1b1c1a33f445d823d00c209dc09884290f4e475498f40c18d221f3c93d89af108603041cd810b20923194456891f140e28340f181db05fe383445d84c308da13c41d0819302fe173431e9160857725f476340c18eae1d6439c89af24f62164428839b032604c43c5808100c211cc506859d11761102030c9730f423c0c044401f8002007c010c0b50439007e000845d21b243341f98025016a113c0b38d810ba2230400f83af004200dc24a800f1c66284c67e80c0804300340218490803f113c0b3824f00421d0c0304017802e007a131c01704c50ade00b8724855f005c2fd42a9802e3f9a152c0170db90a8e00b835a8543005c177418f802e063a00ec01700390a7e00b891c845b005c116429d802e287a14bc0170b510a4e00b87448517) (ReplayFast.packedGroup 6 0x17dc1908d47012f00543c58d5a8033009401989df01da012c0d781b1000e204c04b8991142617fca0784e9064200643868020812f0ccc0128d350e9d002e0038c33178a307c60a8691004a17445b08033055209bc1918005137a284c11e8c7f012a042c4b480970016076c1a18935136e1abc81a86b0812f08c460f84c3115e13a41aa801906421c3403740958ca610bc42a4083800e00045f584a50c1e020a048cb230e2a189c041cfc5178901ce02a94af178901860038b7c805b2e5c0eb8b42804303bc7a1401d9c121ecc2274007800e02642bb800703620d9c00e8083089e0084221836f06d643142628317112a00b406580730df60c0c44a878104ce06b405680e2805b0074041844f000e0084221836b098a22541b790c508ba230486c816703620fcc016846f00c21b9c4de8097000a19da030c3f3000e0d9c44a81b1062e081422e844f02ce37140308005049e10cc0488763019901862778895000e06c44de8d45040e0c8407c402d889e001c221836b098a22541b790c5062e149c383852f000e0d9c44a81b1062e0814075402181061174227801d000e06c4030851f218a00b4010846f01a61872016c083089e001c030851f218a117486c8d8102ce007433581b1004a0fcc2e8819308de00b424a86e70dee26f2016c0831182117400381b1003a113c030851f218a00940c9846f09de0fcc0b384c521b200b4002828f137a192432986510c46130c88c848903720762030c08308ba001c1b381b1003a0254030809b1b4a18ac44a81af1d1e1fac08e811f002a03742da858d0f02279204dcdb90039025600e81af00c22254041845d21b2113c0b3800703620d9c01283f30136093c00289bd1b7211bc6d283b50dce047408f811701ba3c2a041c095010659e204ac08316aa007400381b1012a3e3406180212829030e00380951f1a020c5aa801d036200940c9941481533f14a0a4095810600745aa860f1b722d42041c01d000e0dcc0ca845b00c22c7c594800706e6065422d8061162e225418b81b106ce020c065807303321e6c0488263137a284c6b791f31626108c1338d54812310cc3754083800e0dcc0ca845b00c222540d88025163a174434880910106294c51e409186e628a40a88367112a065418b82050cd6098c37b818908662c8439c8dc50199020e5098a3d077e2142030c895000e06c468981af00872074071401d89da14e400e8fc5073d007601988c10a720fcc207845d219a43642278167000e06c400e851f098a15fc86281b706d20a3c127818b092a120c719401d87e61a4401290cd21b2113c0b380070362018485f824f0086007424a81890745018638382d880b31d7c6e28806806f33f489d91970565001e2bb8006805702445a940218df216f403089ad00960e2c2cb8af5154601bc0d583c4800f00dc05a8021006e00ac02c80cf000e025402787b501061b8c0548015018620841d480d7025e03d4080813302b6278207ac62f0c4604cc23b40d784363682054c6e30b6a151406b862f146e04cc285806e812b16f43da86e3012a01340838c5b025e142c0378133050a02a431740959f8a1ed404a80150a260f1c3af87810ee606ca04ad3330a8a104c10b8382800f033c003809501ea030e3da86e3002a2084061808301ae0404099828509fe1b8469f81d107a10406371878101aa073418482d702360f2207ac6e30a8a035e3178623026620a2061c6e30186005410d85130c961e0427f82848187151437182690c5e04cc3c040958f6a001c04186e30b7a1b9404a8c5b0a1604bc0378a27050a02a62a2854a812b16f43718821135a012c27e852b002a086c289830d0d7a030a041c823112a1b8c3da8083035a0252041c8950dc61ed404180958f02200c40285bb0301020e44a83fb103a203a02cc037004201645f886130c0a2ca40038bde80b300dc010805920be3f1400385a280b300dc01080590242020c042c61302a1020e003815e80b300ac01b80590042218404185a300423f142aa408381063be4003ca37000e17b47f8867101ba2812041c1010dc619ac2de8fc501061d7c14380950a2600542a38b688107525c0028957142619fc4fa84270e66119c72987a31a3e0bb40a2878b0106558203cc60f0249016602c81e51df101660108fc50b4622543718daf000e115201bc02b004200dc03c83af00b2059c22790d91182115c05484c508ba021424a800d001e1a646328a07141228042c389cb19ce0c94260898323f2214c14c826b08460a541e483d10266046a054c03700b2115c015845d0ff2115c22e8db9083d02864e380d680b300dca64803720be00dc015802100b202a4b4e80a101ea19fc41389f113ee27bc67e89c119ce02ac0328c6511ea1f744fa40f58cd629145d08bcd17ae032456f8555166a26ec2de86f900c226b402585450b2e2bd451384f500dd03261f389f113ee27bc67e8d3b1382339c6328db1153e260c2b1828d02a60cfc1928327033502a6015802100f202163af918700cf0c84054801480c316f41c6405b80b627c202cc0372d3a0084015807900c2016404283af08be209c4fb89ef1382339c03383cd2d9d021601b81e5005501863af8321087201840678dc480f300dc03c8037005619ac010819f089e230422b824f0192021407a40cb912a1bec18b8205026903260b380051426)) (q (ReplayFast.packedGroup 6 0x1244010d35300420a0c62e404b800e002424088c1218a113c86c803908ae0014127845d0f22007c6c08167142a284c4998e0d19fa44b44ea913700ca1b0c11d80af02fe0cfc30383d3088606bc18d40498ed20502002c45d118236040b38323000a0f745098095203a33ac1138a071266161c19f869b0d3a031402940398012001c10e801f08ba00c4015803908863f143db403f8c92028201cc007009500ae004845d0062001c10e84811f8a11bc0158611088500ae460845d21b210dc3c88167086600ac24a8f3b05b638348f289dd12f500ae015807080634364003848111821e4410e844f02ce152412782311f8a001423789bd142613bc6b68095203a33ac018402b8ed60afa00fc009003e00a6866845d0c1211bc3008fc508ad0026004802b036100260158635005600240148fc5054d00b600384a4805720840044025a26e3c0c8ca8131227a0222005c61f02990026004800b003305443098120801715dc01283af000e00240a381610016065441389ef19ce27dc4e081430066117c14f813d1a6e214c0bb812119d603cc00c8172804b001c004800b0412207c0b9400b801205cc0048121001600ac019401980e606ea005c009024201e40048007028e009401981610002048400c8577053e04f4005810f028603fc01689bd142609942fc8850805b1a440d88025000e34d44af83330d5e014410640198012031c00c8121006605cc015c05500f100660048121006606bc00081b100322204885802c8033050c087869102c20c8c0038147053e04f400582711f2a17e44de8d488017043c0a185f70bea39746a4400980322b1c00c8033007e06c45ae819501220064019803f03622d741b98b1f06ce002c00380251822002421981af08be00ac03383211aba0c1c045856c8057033c1d7874d0ba22f9c52c866b183a576c37b89db14261f54675809705ee340c32987948013002c00c8c110e9a00cc01f8b5d06e62c7c0d8819517ce06bc1b8866b08be2e4c13a8323000a595c4ed8a13140e28043078ceb203a02547358933127e19a4074807f021604c44ef88c9123e260448d897101da02fc1a181e303b60ab43ed87d500921e3c02e961f0d461c6c0598f550012213c060401980322d5482f8577000e02a41294019807e0dcc0ca81b1006615dc00c8b29005601542a1402b8aee0064019803f036200ac0ca837316522fc4219800b000e009473886910e9a06244ed860f179603fc02880390faa0bb4696935323c9014603383211a5a044a00cc03f036200ac1b9819500160d9c01980030a0e014400c84330c1e18144d98fc505b642445e193ad1d8a04ea00cc0b100322fa2028c007006615dc0128b1d0516304c0d78067060e183c0108d2d177d00ae2bb803f06e2002c0158b9d01ee29b400289bd17e218143078bdf21a239c4348874d24ea281c5048e6b12c223ac68d85f70b9617340ed81271a8900ae2bb803f06e2002c019800700061e4404180990056194c32885f9015626f450986d30d9a214c1688050815706540d8800504c6015432c402b8f2221443028a13005600147e28658813306540d8800701622e2c5f481af00aa001450988510c92188c343832100be1702041c7911bda0a2c00289bd14262144691809519d617e436986cd00a3071c457403f807e2d74005857716ce001c6558051010501ce4f78ce708460ebc22f80730f2a224c39c809880a334c4211800316be34dc3248102807f15dc21b803f158e020c2bb8be7075e002c019845f000e10cc028882713ee27bc72a8ce71a6e33ac42986530f2a0b1c16087d5290e1ce460e80998642549c00a805f02723d0a028c78b2bb6356c033403f8aee00fc5f880ab000100fe01f800b104e020c0008033000e34c41d7866b08be030c0c2805100fb19b4524405193de339c3c8885102ee27dc4e089f119fa01f403281bf179a204419391f913aa014203ec9ef19ce1e44428817713e233f489b89f71382395403e809b01122f343a991f911261e5203ec79110a205dc4a6809908620b44b0d807c8187012c7e285a2807f15dc019800b0002020c01f80ad97e202ae45385771f8a150a01fc8271a6227bc673879110a2000c11889f119fa0ebc335845f007e26cc055809b0c0a026201fc9ef19ce1e4442881770c92108c4fb89c102063f145f48bc309ce0b4401f409ba26e1b0c0328088813305dc4a6899f098e10c2041c0010016001c0418a310aee2d745b38b4d104e32ac69889f113de34dc2178cfd19ce2d54328822701522d4a041c00b0066209c4f88005172619ac22f85770105024633480550d4d020e41389f113ee27bc67e8d3b000a39544e08ce7226e33645c58b9d19d61e446988d370ca61e5468182d10d9e1b4c40884ef037e08a2039c3af0582356c3ca8e5a809706bc2bb82db063610da016c65d1b5d00661ce81af0b26455c1fd81628017001c5b0800b032a0004048800716c2002c0ca802d000200cc5be81af06360b6c252400b8aee001c619803316c2020c1b98b23035e06c4039802517d6183c5e288c9017e03fc0d1804b06ce002c21980190c923b249a9824d0041006604181b10866001c5b08373164600cc039802517d6183c5e281a3183e305434885d10032025c50a8a131c1a026204bd40f10a20c8404b4099800e2fac3488a6116c219ac37b895f184e) (ReplayFast.packedGroup 6 0x391c3ab828c80570044348882713e227dc4f789fb1a6a33f44e08ce7117635840688c7f0056525c01b802d012a0acc4a88031174100ae0008011104e27bc673869113ee270463f89f11a6a33f40688d6113f622ec0158037005a02541598d7b10be00c62138746805b2e8c5f183d7084e38ac01d402b80022e2c6bd952c802300440af8001002204846bd80848023004421b4027837a0002008c01117ca486c00080111af61aa2008c02b00222f9c36d80010ba229641bf882713e234d467e83f50b563074019866b004e307c4f9874d10720f4c43f94810abe53fa008c01117e2229c008882713e234d46b086910b660004335882713e20dfc1fa8c2d0ba234d467e80d1004e029c61940118056141c00884a500020e7c44a881904450046000882713e234d46b08d2913de339c3488cfd01a227dc4e0803700221fc428380331af600b468780010fe20c841bf80171b660c3c02f84f2805b108c071843f10a900ae000837f05522e2c41389f107ea2e5401989ab004f00041bf8f7d1e160c840718db3004b017c3d68fc106a100761eb88271b1e27c44f789fb0e8e190467e8ce7117616ac7de8e531c5622ac23240178002206444a837f040a1ce43f88dc51011004641389f11a6a1a4467e80d113de388c41c92af07c221fc25e80810bb202ea004c00103ea07ac3a040079af60002002c32f0003001c2488001000e2d2a000c001000e05ca000c001000e251a000c011002e001c00483e7000a116c000882713e227bc4fd8cfd19ce22ec6328ebf146a38ac4a7873916f6009412b8b74802f001c0304011800e5814002884d10d200241f3845b104e42e445b80270b850026002801d0cfd001e41080018aee0004248800108ba004422b801721b2001c24088c10f22001426280090cd600ac5048a011caa339c4a7920f10a633ac23080e902ae3f1c3ec40118002113c00284c5002e0dac221851f218a4364003848111821e4410e800904023f1422e846f0062004450a8e0d1ade125432d8670802f000400b84570002117486c8007090223043c88167000a15fc262844f1b0200ac5038a011266383467389d5129e483c675810b02fe161c19f869d018a07f2015c00102ce001426288c1000e120486c82f908ba1e44283857f089e360404f86c3013602bc0148a15126638344ea817f0b0e1a743644029929e483c6758130802f000486c8007090223043c8821d00120014100845d0062004400b8a128023001c0088850802f174400284c5089e059c335800719fa34ec6328db10e72157400b81ff0642019c0ea80cf2d421eec6ae401782ce001c2408005098a113c67e8c650ea636c417c8d81051900060008b83000200ac00b800102e62d2c004866b16f20f9c00285d30f22382c17c8d31005234dc71089f113ee10a4320864319fa34ec72a89c1146a02bc044839918ca23fc20886cd1fa20704801402b800a2daa014c3e7000a174c70582f91c4227c44fb89ef13f633f44e08ce7117628d4015875318c9005e0008060802319247e28e790c4500060048001184a53240028667000e30cc5368bb516ce04f41f38e211c1627ec45d89f119fa44dc6328753002227dc4e08d3b17e2005c0df836103fe0c9c17d82f30089005e0028bb516ce001c6198e0b0cce29b409e83e71c4227c467e913718ca1d4c2e8866b051900463848169029e0222000c00102be000400281cf0002209c00b802d001219acb4e89f119fa44dc4fd88bb13de339c4fb89c11caa34ec45b87911a62214401483e71b62319447a82550ac600ac04f809b0bca10440084029800a19fa00bc007000a28c45ae8b4f16c232ac5a9882705f234c421489f113ee27bc67e8e551382339c361809f02b900466ac8fd10426400a000c009000e001401482af0286051c14f8001104e34c400b89f7041619244e08fc5041e188c31780110642019c2448133044a49241c18243022900a6003802904a602a45aa40298ba20024335800508b600a400e83e70072209c4f889f713de27ec67e8d3b1382339c45d91371b62319412a856300560b3c6fe402b87ce38ac4a7879100560a3417d83608073001422d80010d4a001c60f8a6117d6209c064805a803b001422d80011f8a0072014c00508b600047e2882713e222dc69d801d07ce09542e184230052168a015c28d037e204419286cf1ab222ba014c005000e0e2c338821503da03ec1b280932952097a00ec00522cd0026003803300520872002c005036220842bb80090072001402a801d218a00ac2aa4055800e002402e88c1007200140d8848102ce06bc02a846f08ba01942a4831b07a64d4c00f855d092a570c41c406580120154237845d007200ac30e4055807206bc004800700ba00140d88055218a152418d83d326a600e42db80091182001c24090d90f220174002816700921a1c2ae84950c923ac411b936a80bb002400380518aee087201cc005036220842bb8009219a001c10e803900971bcc22b40398012433422e86090fdd00162bb8009016a002401c845708ba00143fc401f8ed2017c1908530800b002422780070902436401c8457000a11744608791043a007c22f8051092a124402e804b218a33ac428885301e6194c3ca8e0d05e22774078405d8012124402a855480a3002422780070902436401c8457000a093c10e801f0092))) (q (q (ReplayFast.packedGroup 6 0x9e2005c57700220194005804f030d01e65d783771685013e03280a9001701e4027850100020044032807906fa02dc005404f80020044032807906fa0d9c00581f915de02dc81182391da60384027808708c60442005c01100ca01e41be800b104202be057829d06f208b203cc007054e2084000800700f229d477c4079800e02c2032c0c100ca1552034c001091e1024034925f0f8e01e432f40c18002134c060806502bd030641080650182532201dc5b70076503c3248c448183002c06080c7018a00cc032969d000600ec4fa40c780ca002c25240c58002123c034945a818301942aa800109a6208403280b1801601ce1458605048d019600080730022019400387e31ef501ce0328011000e3dec055800b104201060588c8906f60102032c0650aaa000403280631df101960328007279d0196410807300ca030477c406580ca002c12e407380ca002c008836704ba00040fc835101c24e6c03689d680cb000403280c515de408c2048ef909b201cc2b487ac80cb000406290230812102c0058fc500c9031600580c3045a031430f8246818b0004008800b01860d9c7be89d700da01dc1fe804f06c620ca061c00100c61cf2060c0010e02282a032c4dd066a019205fc001106602ee4eb8000816304241bd81508017004400580b1054e1c0c00040b1801600440588249000e061a059cd7b016502c60588555000202c401980b38e0a3be2058c01106ce02b2057c2dd176900260008d7b001102b60008d7b0b46002604d81bd00ee002410a831304c102a600080111af6092200bcdc51e162022005c017002202a40a8837b021205cc056800b0e220002056c017054a02a600b801106ce0004269803d0501005e0008017002202a42698f7a815300cc0088367007a28f40088367006600f40358554802b000401e8043112a0c3c18a881500de1a244118487002a14dc71d861880d7000401385e90bda135ca59403d8002206444a81af1d1e205434540178066005c035803d0aa901ae00b8a3c807b01ac00040178002134c019801106ce02b4abc800100220d9c056803d062e005c51e80010a4e1e2c6aa8895015215a405786830e3a038a057c3d310722804673818d10a102a602180a8815b0c5c0d7814a81572d241bd8b2881533274000402580023c2c01240a7885a00044eb831709ae17c4054834b04c208540538086815300044eb84d70be2179c053c53b0f59027e37c8ec2813753c40004099869e000204bc66b032d02466728c9a811f343c3a686a880230004008882109a64f3a045c0010b7a1bb4a7880271af617a403b81ef075a041426b854d249a151c15a8c06810b00042de86ed1af60414a7880270a8e002403b82170f6a074c18982b101a901f6000817900d7314c6aa40118aee0042018c82719fe543200ec00101be3642008c01d002200c2016c0011af607e405b8aef031e1b12008c011015a00440168be70db60214000402d805a007400886a50116209c4f889ef19fa339c03e808f22fe01ac4a88baf174634c4361913919d60ae2047d0db14ad022e0008011003a00b4100882713de339c110864901163f146bd86230c5e3994669868a8117240c3c8917a805b022ca64843701165a74047808b003a004401680591df100b641389ef19ce27dc4e0808f0cd6007400886a5012200b412d80938bf2379a02cc0010b7a1be43af80491d3e1a7c17486c1099e01bc0f9865f064204a400a813f00b1024600e80110d4a209c4fb89ef1382339c12d802d0d32377c8f98d59025500b6af98b95175a2974016408f873e022e0008011010b3f141a7406b884e00b200ec01d00d6057a041c00100921024247925f02b218ba035c001003a00447e281251af6189c0a8405d80020dfc7be805d091d007600e80ad0021017626e806d0ed201dc032401d803a10da01dc06b00750076000805d00220dfc038801d00d601a42058e6324be4a2c3e3865f104e27bc673807980f212243d6407989aa503a00ec0010022007402e803300e2123c2a78079104e27c44fb89ef19fa39544e0807d010600ee01d805f010a455ca934085811e151456786188107339caed95dd026e503c17b913912a20ae430282b71c7901e62db804900e2349ca078649188a1552039c00103f213e2038c0011f8a1dda032c001195a1b140fc841680b7010c02d405d80ba10da030c0e700010176000882713de339c0088033112a20640218781286219242a2854710a2038c00a878b061e0b9c17182ea8087000444a837f00d606b40218db280b7000401e805b009a017437c8819112a1e04247880b0616136418782e50ae2163c3e6405d80020dfc37c8f750d3e3a7c62d806f099e102463c405b80020dfc37c86e880ab1f8c000404580020dfc034840b1bf2408c713403b80da455c02f931a80730d34000401d80222e2c4d58fc520c10046008801d0063050c063813d02ca082c6988827028e27bc6738fbd1ca619243c5821f02be0004311848900be5a0c2f68765206e021a00ec01d17e2229c00e8030806f00046bd80270b7a01dc6518fd715a61f94122403180022fc43098680803b004400e8c1117522e4452a95e5005b34c44138d8f13e227bc4fd803119fa339c45d8e4723e62bdc015c5630fe50076008802b14b22e4c5d595af07ae209c6c7801d13e200c40ba8cfd0b56) (ReplayFast.packedGroup 6 0x22448d81310c9a023201bc0a1142500c60018035008e01348628031002e1314127803307e6010422b85a3064216f4569809b1e163f5c3fe8036808f000c01a90c5002e0fcc00384570083007400f800308ba1714460869121b2072c26289bf049e00cc38b8041052e4af468487a50ca6281c5048a0101b2161c34b897f06560e840298535097a12b2020c003003a007c460869121b2072c22e89bf1fe6190c04480410087194c32881308083007c00e800311821a4486c81cb1fe6190c040897708ba171401987171f7a285450985df1cd638342c38cdf047a0cac24d8535150500d600485550006002422b803108ba124400181030ff1002600385a3086e0244004403180620e7a019c003003a4364006800f25ad00c600384ec805f000c24840258006007486c8495001e389200bc003092200bc01280d7007a155200ac0d70232010c44a8823002a005a017c025086e225408c806b0ffd009600190cd004a012a013c26b098100960018025092203d40698433275a015c03c4025800612441cf800321b22304013800307e6035c07090cd000e117401784951e16009407780f100de370418a8d99023500be00e80f90745009e06b8007014d007e0018d80803b000c0b3401b89b617c406a8060802303249cc80e6800700440018554800b007c0758004800701c4001401980da03340734013836a02c401a819d046603ec2238dc48017015421b40038006004400c40038aee00440018554800b0c841ae80668007004c3f880050022006c0018f7b104e00c44f889f713de0f4c69a8cfd1caa341c673806300160eb40798b7701f207546138b21185a2eb45f48b41008e183467586628017004c002810d0066002c0548027013601dc0658c5123a2037c40a802e80072084001401b8006004c005882100ca0102009c00b000600140088821003600747bd882713e233f441c83d3002602940194013801600441d680f31b8221cc0c1873700be004a00ec0031042002c0088033019e019c64580fd0512047c0ee80870179006e4108739024e049490081390316006c690805f01f500160088555000a013c00188210152022c001801d000a00440278249104e27c441083ad0aea03e45bd404f800600140088033010a168a020c7f100220df45bd8b770d262f4200ec073000a002c00e8038800b00442aa8003002200cc03e85a2800715dc027800b075e01d43f8943f011e000c02080311c46209c0aa89f113ee27bc69a8cfd138e39546738d6101a21ab411a8089000a02044bb80972bb6503c17b85bf085610a465a816d184d025e5a48c2518665b04616404180220104055408f811e01ca01fc03f1d8d023e03a943f0fe2013c008808f04922f44354408f801601d4a1f87f1009e004403c8f7b011e225404d85a3247201dc013881504fe10d4085408f8022028a03ac01100ea00442aa800b009e023c01cc035036a03ac1e783cb1b8203cc1ab8038811f013c005843700f3034c62e8dc10209013e027807380221552027c57700e6013c0088079012e023c03a4097a87e1744008837d29c2388c4f88d3519fa358441c8b77012e00441be943f01472f44378408f812202b203cc011003a01d611686130515000e60a8c111836000c60940738016019608a80be809f004402787cf011d013e2bb804e80af3ad406e404f8fe21ce411880110016007460f8c151d4a013c0578a6100ae2eba027c0d3018e045405d80ff00ea048c2d09249031613447b4401d8016004405880a3006a06d407580bb00de0f2c06a817c8023030400896ab00ca004641080072d5a002c2bb8073000e013c090801f002200743028be717e2000c5f4401d97aa2f7c0018bd68023013c00580730242007c008801d0aee08040898c3300f202ccaed8d370b6e0902089c0730226047477c4073803a15dc0038072824f1ce40d2820c80031bf400041258b9e0002091c5e7000104860968000823f0a44000411d94ea000203ac0750001046e0bd80008233206400041178422000208ac16f0001044e2be80008223079c000410f891e0002085d19d0001042692f8000820f49cc00040b7816e0002082d4810001040e38280008203197c0004087810e000207fc9f9000103eea3e8000802709f40004005800a004a07cc3f50001028e051800081ef2bec00040f59e0a0002079c54d000103c6a41800081df102400040eda5160002075d251000103a6200800081cf494c00040e39d1a0002070cf7d0001037e6b4800081bb359c00040d786fe000206ac0e10001034e1fb8000819b07ec00040cb83de0002064c1f90001031e1c8800081230e04000401d8aee02cc00580910186007415340c38002316c096409181220306003815e8153026477c40918152001c02780910022061c33f88212992002c41389f113ee27bc69a8cfd1382339c06081230fe903066b0969d0cd6002c09187f1287e27d441c8d5923e603041f4842b0e59030664d8bd30232065a059c73d000102c600081b50036019c02f888481230244054c0011af60a9a048c0010166013a032c0011af62dba027c0011af60e7a008c577009e0042031c09114c1013e000800b01860844269401180020044061800b1e0a06840b8800107260fdc219849305563172008c00100160044269821100650046000800b1e0a0e4c1fb80630cf2)) (q (ReplayFast.packedGroup 5 0x3cec00789bd049e271c069802718b9003e0008003003a002400f855d092a092c34c84ef1e7635441ef89bc801b000c248800100060874005846f08ba017430e400b800612440018001001a08747e280d70026002c06980e9003220b4084400b8006000400e801f001208740058fc501ae004c07690d9001e003424a88c1016e092c862869908ae11742e2866b0a0a1e4412785a701b60bdc034809501b20f7c2a7898713b61b5a009c00300020074004821d001602dc460800d092a1a647e2845708ba171486c8791022e031412785a7007500360008003043a002c21b8001009203bc0838fc50106043c06280f1001a011402686b9022219f4295400f80020074001821d00163f1439c855d009210dc006c0ef01ae042408780c501e200840768fc109120402005c0030922000400181a1043a0114087839f000600049cc821c8013000400184808003000c24888210aee000c22e800b08ae00bc3fc8003001200540058023092a003486c800f11821a641cf80c30002004c211844510a6205401b401381d60f2c09980e501ee01ba000c5bd0df21dcc26c809f000214847b283828017000c22e800921b2230400b800b092a003434c801308de35b44de89c1142e00fa009c6f90035002e00480150016004c21b40158006093c00a84c5004a00cc004839f08ae117421b80590ff1009600190d9049e0054262842708ba002446080171ca628545098e0d19fa25040198003003a007c1eb86a50f9e1c5c3af93e908de35b44088d091c8e43c41dd81490055005e00190d90012003c3af93e90131005600180171182005424a90d9001e00341278025219a1244001845d0012035c01e805b0f6e110a00ac003002e0e7c00a8490804b000c00f801d0d32115c31c8b070a32282450089cb19ce1c8493d8273076e0d641ca9160802f002402a802e8013000c00e845d00620ebc00b84c511820fcc34890d90012115c0118495001a003c01a90c51fe626fc0e58041004a1fd45038e0d0125010600e801f0c8600e405c891b0086023201cc01d003e19043218088804702c41cf4009803a000c00f803108ba0ebc00b84c511820fcc34890d90ba2001c2218009218a00e47f989bf06ea1254006800f0046433402386491d8e010450a81911cd6065c01240478006003c006849511821a44050862f137a334c37392f508dd0106763808d142a246c706879d00fd008e001801d003e23041f9869121b21254006800f004610ac0c8864f0a320554046863d0351008e001801d21b2003c006849511820fcc34880410fea00945038a090c9a39ac4e581311ea2008c38f4041803a007c31f863d0172) (q (ReplayFast.packedGroup 3 0x4c0038443002a431404880e300010056001800909421312000c0010059004e001800f08de4334304845c801f15dc0018009001a002c26288c121b21e440078457002602dc86282fb1bf6276c4ec8cfd19ce007400f80090006002c46087910d86131417c916d07d60224014845c80270004001801d0012003c22b80130cd6230486c87910a0a0034005855d0eaa02dc86280050006007400f8009098a0bec86c824f052e0f5c2138e530c8600e450b8a1b11f2395445d822908ca11a403d834680270e7c007cfc5001b00040018050801715dc0018491003a00040048003001a12542ae800b08de230486c879108ba) (ReplayFast.packedGroup 2 0xc05a8003092215dc001800f08de000404e84568003007400480031182003c237800b098a00041278005092a001c862879308b9001e001800d0002093c0488010800b000c007846f001a117430480052199000600e80090006230486c8791001a002c26283d7084e394c0198a1b1176))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466374 : (runProg 6 (evenMask 217) (s2466374,get4 s2466374 0) p2466374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h64 h107 h110 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466374 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2905,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,Z3873,Z895,Z895⟩,⟨Z1513,(R Z4139 u45 45),Z1513,Z1513⟩,(R u44 Z2224 44)⟩,⟨⟨(R u71 Z301 71),Z3300,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3947,Z1037,Z1037⟩,Z1623,Z2471⟩,⟨⟨Z527,Z3495,Z527,Z527⟩,⟨Z1187,Z4011,Z1187,Z1187⟩,(R Z1796 u107 107),Z2689⟩,⟨⟨(R u71 Z723 71),Z3689,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1403,(R Z4075 u27 27),Z1403,Z1403⟩,(R u7 Z1976 7),Z2801⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 (R u121 Z3040 121) 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z3897,Z937,Z937⟩,⟨Z1533,Z4155,Z1533,Z1533⟩,(R u44 Z2240 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3317,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3963,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R u57 Z2506 57)⟩,⟨⟨Z580,Z3546,Z580,Z580⟩,⟨Z1215,Z4027,Z1215,Z1215⟩,(R Z1846 u108 108),(R Z2722 u61 61)⟩,⟨⟨Z769,Z3754,Z769,Z769⟩,⟨Z1420,Z4091,Z1420,Z1420⟩,Z2019,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z975 u52 52),Z3915,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1569,Z2346⟩,⟨⟨Z424,Z3352,Z424,Z424⟩,⟨Z1110,Z3979,Z1110,Z1110⟩,Z1707,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3591,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1293 u58 58),Z4043,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,Z2757⟩,⟨⟨(R u1 Z802 1),Z3789,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1454 u61 61),Z4107,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2060,Z2846⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 Z3244 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z3931,Z999,Z999⟩,Z1592,Z2422⟩,⟨⟨Z466,Z3413,Z466,Z466⟩,⟨(R u71 Z1150 71),(R Z3995 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1742,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3625,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u123 Z1367 123),Z4059,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u6 Z1924 6),Z2781⟩,⟨⟨Z860,Z3830,Z860,Z860⟩,⟨Z1491,(R (R Z4123 u45 45) u107 107),Z1491,Z1491⟩,(R u44 Z2130 44),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2909,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z3877,Z902,Z902⟩,⟨Z1518,Z4143,Z1518,Z1518⟩,(R u44 Z2228 44)⟩,⟨⟨(R u71 Z309 71),Z3304,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z3951,Z1045,Z1045⟩,Z1628,(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z555,Z3501,Z555,Z555⟩,⟨Z1193,Z4015,Z1193,Z1193⟩,(R u44 Z1801 44),Z2693⟩,⟨⟨(R u71 Z730 71),Z3697,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1408,Z4079,Z1408,Z1408⟩,(R u71 Z1991 71),Z2805⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 Z3083 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z3903,Z947,Z947⟩,⟨Z1543,Z4159,Z1543,Z1543⟩,(R u44 Z2249 44)⟩,⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z3967,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),Z2551⟩,⟨⟨Z607,Z3553,Z607,Z607⟩,⟨(R u57 Z1234 57),Z4031,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1850 u108 108),Z2729⟩,⟨⟨Z777,Z3762,Z777,Z777⟩,⟨Z1424,Z4095,Z1424,Z1424⟩,Z2033,Z2829⟩⟩,⟨⟨⟨Z163,(R (R (R Z3209 u110 110) u122 122) u125 125),Z163,Z163⟩,⟨Z981,(R Z3919 u107 107),Z981,Z981⟩,Z1573,Z2382⟩,⟨⟨Z437,Z3375,Z437,Z437⟩,⟨(R u7 Z1120 7),Z3983,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1718,Z2594⟩,⟨⟨(R u6 Z642 6),Z3603,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1307,Z4047,Z1307,Z1307⟩,(R Z1900 u69 69),Z2761⟩,⟨⟨(R u1 Z809 1),Z3805,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4111,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2074 57),Z2855⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3255 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3935,Z1003,Z1003⟩,(R Z1611 u64 64),(R Z2434 u107 107)⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨(R u71 Z1156 71),Z3999,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1746,Z2677⟩,⟨⟨(R u7 Z694 7),Z3635,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1386,(R Z4063 u27 27),Z1386,Z1386⟩,(R u70 Z1941 70),Z2785⟩,⟨⟨Z872,Z3839,Z872,Z872⟩,⟨Z1496,(R Z4127 u107 107),Z1496,Z1496⟩,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z924 u27 27),Z3881,(R Z924 u27 27),(R Z924 u27 27)⟩,⟨Z1523,Z4147,Z1523,Z1523⟩,(R u44 Z2232 44)⟩,⟨⟨(R u71 Z313 71),Z3308,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z3955,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨Z565,Z3515,Z565,Z565⟩,⟨Z1200,Z4019,Z1200,Z1200⟩,(R Z1822 u52 52),Z2697⟩,⟨⟨Z745,Z3718,Z745,Z745⟩,⟨Z1412,Z4083,Z1412,Z1412⟩,(R u71 Z1999 71),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3104 u108 108) u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z3907,Z951,Z951⟩,⟨(R Z1555 u27 27),Z4163,(R Z1555 u27 27),(R Z1555 u27 27)⟩,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3327,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z3971,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z613,Z3564,Z613,Z613⟩,⟨Z1270,Z4035,Z1270,Z1270⟩,Z1864,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z786,Z3775,Z786,Z786⟩,⟨Z1429,Z4099,Z1429,Z1429⟩,Z2042,Z2836⟩⟩,⟨⟨⟨Z190,(R (R (R Z3232 u59 59) u61 61) u64 64),Z190,Z190⟩,⟨Z990,Z3923,Z990,Z990⟩,Z1579,Z2399⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u7 Z1127 7),Z3987,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1724,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3611,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4051,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2766⟩,⟨⟨(R u65 Z830 65),Z3816,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4115,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2117,Z2863⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3291,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z3939,Z1019,Z1019⟩,Z1615,(R u44 Z2440 44)⟩,⟨⟨Z501,Z3445,Z501,Z501⟩,⟨Z1170,Z4003,Z1170,Z1170⟩,Z1760,Z2681⟩,⟨⟨(R u7 Z701 7),Z3645,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1390,(R (R Z4067 u27 27) u107 107),Z1390,Z1390⟩,(R Z1952 u110 110),Z2790⟩,⟨⟨Z878,Z3859,Z878,Z878⟩,⟨Z1502,(R Z4131 u107 107),Z1502,Z1502⟩,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 (R u121 Z3027 121) 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z3885,Z929,Z929⟩,⟨Z1529,Z4151,Z1529,Z1529⟩,(R u44 Z2236 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3312,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),(R Z3959 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R u57 Z2499 57)⟩,⟨⟨(R Z576 u108 108),Z3522,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1210,(R Z4023 u45 45),Z1210,Z1210⟩,Z1831,Z2704⟩,⟨⟨Z758,Z3746,Z758,Z758⟩,⟨Z1416,Z4087,Z1416,Z1416⟩,(R u71 Z2004 71),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z3911,Z957,Z957⟩,⟨Z1564,Z4167,Z1564,Z1564⟩,Z2341⟩,⟨⟨(R u65 Z399 65),Z3335,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3975,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1696,Z2580⟩,⟨⟨Z622,Z3582,Z622,Z622⟩,⟨Z1277,(R Z4039 u45 45),Z1277,Z1277⟩,Z1881,Z2753⟩,⟨⟨Z792,Z3783,Z792,Z792⟩,⟨(R Z1450 u61 61),(R Z4103 u107 107),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2049,Z2840⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3236 u59 59) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z995,Z3927,Z995,Z995⟩,Z1584,Z2411⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨(R u71 Z1142 71),Z3991,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1731,Z2627⟩,⟨⟨(R u70 Z664 70),Z3616,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u123 Z1357 123),Z4055,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u6 Z1918 6),Z2771⟩,⟨⟨Z849,Z3826,Z849,Z849⟩,⟨Z1486,Z4119,Z1486,Z1486⟩,Z2122,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3295,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1031,Z3943,Z1031,Z1031⟩,Z1619,Z2450⟩,⟨⟨(R Z522 u107 107),Z3470,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1178,Z4007,Z1178,Z1178⟩,Z1773,Z2685⟩,⟨⟨(R u71 Z714 71),Z3663,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1394,(R Z4071 u27 27),Z1394,Z1394⟩,(R u7 Z1967 7),Z2794⟩,⟨⟨Z886,Z3863,Z886,Z886⟩,⟨Z1509,(R Z4135 u45 45),Z1509,Z1509⟩,(R u44 Z2175 44),Z2901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2906,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z896,Z3874,Z896,Z896⟩,⟨Z1514,Z4140,Z1514,Z1514⟩,(R u44 Z2225 44)⟩,⟨⟨(R u71 Z302 71),Z3301,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z3948,Z1039,Z1039⟩,Z1625,Z2481⟩,⟨⟨Z538,Z3496,Z538,Z538⟩,⟨Z1189,Z4012,Z1189,Z1189⟩,(R Z1798 u107 107),Z2690⟩,⟨⟨(R u71 Z726 71),Z3690,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1404,(R Z4076 u27 27),Z1404,Z1404⟩,(R u7 Z1977 7),Z2802⟩⟩,⟨⟨⟨Z35,(R u123 (R Z3050 u107 107) 123),Z35,Z35⟩,⟨Z939,Z3900,Z939,Z939⟩,⟨Z1534,Z4156,Z1534,Z1534⟩,(R u44 Z2241 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3318,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3964,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),Z2511⟩,⟨⟨Z583,Z3547,Z583,Z583⟩,⟨(R u57 Z1223 57),Z4028,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1847 u108 108),(R Z2724 u61 61)⟩,⟨⟨Z771,Z3756,Z771,Z771⟩,⟨Z1421,(R Z4092 u107 107),Z1421,Z1421⟩,Z2023,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z976 u52 52),Z3916,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1570,Z2348⟩,⟨⟨Z428,Z3353,Z428,Z428⟩,⟨(R u7 Z1113 7),Z3980,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1710,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z633,Z3593,Z633,Z633⟩,⟨(R Z1294 u58 58),Z4044,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,Z2758⟩,⟨⟨(R u1 Z804 1),Z3792,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1457,Z4108,Z1457,Z1457⟩,Z2061,Z2847⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3245,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3932,Z1000,Z1000⟩,Z1598,Z2424⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨(R u71 Z1152 71),(R Z3996 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1743,Z2674⟩,⟨⟨(R Z682 u110 110),Z3627,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R u123 Z1368 123),Z4060,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u6 Z1925 6),Z2782⟩,⟨⟨Z863,Z3833,Z863,Z863⟩,⟨Z1492,(R Z4124 u107 107),Z1492,Z1492⟩,(R u44 Z2132 44),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2910,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z3878,Z905,Z905⟩,⟨Z1519,Z4144,Z1519,Z1519⟩,(R u44 Z2229 44)⟩,⟨⟨(R u71 Z310 71),Z3305,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z3952,Z1048,Z1048⟩,Z1629,(R Z2485 u110 110)⟩,⟨⟨Z556,Z3505,Z556,Z556⟩,⟨Z1194,Z4016,Z1194,Z1194⟩,(R u44 Z1804 44),Z2694⟩,⟨⟨(R u71 Z732 71),Z3701,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1409,(R Z4080 u107 107),Z1409,Z1409⟩,(R u71 Z1993 71),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 Z3085 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z948,Z3904,Z948,Z948⟩,⟨Z1544,Z4160,Z1544,Z1544⟩,Z2317⟩,⟨⟨(R u1 Z376 1),Z3323,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z3968,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1656 1),Z2560⟩,⟨⟨Z609,Z3555,Z609,Z609⟩,⟨(R u57 Z1235 57),Z4032,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1851 u108 108),Z2736⟩,⟨⟨Z778,Z3763,Z778,Z778⟩,⟨Z1425,Z4096,Z1425,Z1425⟩,Z2034,Z2833⟩⟩,⟨⟨⟨Z187,(R (R Z3210 u110 110) u122 122),Z187,Z187⟩,⟨Z984,(R Z3920 u107 107),Z984,Z984⟩,Z1575,Z2388⟩,⟨⟨Z440,Z3376,Z440,Z440⟩,⟨(R u7 Z1122 7),Z3984,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1720,Z2607⟩,⟨⟨(R u6 Z644 6),Z3606,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1312,(R Z4048 u27 27),Z1312,Z1312⟩,(R Z1901 u69 69),Z2762⟩,⟨⟨(R u1 Z811 1),Z3806,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4112,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2078 57),Z2857⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 Z3256 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3936,Z1004,Z1004⟩,(R Z1612 u64 64),Z2435⟩,⟨⟨Z473,Z3437,Z473,Z473⟩,⟨Z1158,Z4000,Z1158,Z1158⟩,Z1749,Z2678⟩,⟨⟨(R u7 Z695 7),Z3641,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1387,(R Z4064 u27 27),Z1387,Z1387⟩,(R u70 Z1944 70),Z2786⟩,⟨⟨Z873,Z3841,Z873,Z873⟩,⟨Z1497,(R Z4128 u107 107),Z1497,Z1497⟩,(R (R (R Z2165 u105 105) u108 108) u110 110),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z3882,Z925,Z925⟩,⟨Z1525,Z4148,Z1525,Z1525⟩,(R u44 Z2233 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3309,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1055 u69 69),Z3956,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1635,(R u57 Z2493 57)⟩,⟨⟨Z567,Z3517,Z567,Z567⟩,⟨Z1202,Z4020,Z1202,Z1202⟩,Z1826,Z2698⟩,⟨⟨Z749,Z3719,Z749,Z749⟩,⟨Z1413,Z4084,Z1413,Z1413⟩,(R u71 Z2000 71),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3158,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z3908,Z952,Z952⟩,⟨Z1561,Z4164,Z1561,Z1561⟩,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3328,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z3972,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),(R Z2566 u58 58)⟩,⟨⟨Z616,Z3566,Z616,Z616⟩,⟨Z1271,Z4036,Z1271,Z1271⟩,(R (R Z1874 u5 5) u45 45),(R Z2750 u125 125)⟩,⟨⟨Z787,Z3776,Z787,Z787⟩,⟨Z1430,Z4100,Z1430,Z1430⟩,Z2043,Z2837⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z3924,Z992,Z992⟩,Z1581,Z2401⟩,⟨⟨Z451,Z3384,Z451,Z451⟩,⟨(R u7 Z1129 7),Z3988,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1725,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3613,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4052,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2767⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3817,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1481,Z4116,Z1481,Z1481⟩,(R u44 Z2118 44),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3292,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z3940,Z1022,Z1022⟩,Z1616,Z2444⟩,⟨⟨Z503,Z3446,Z503,Z503⟩,⟨Z1172,Z4004,Z1172,Z1172⟩,Z1763,Z2682⟩,⟨⟨(R u7 Z703 7),Z3651,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1391,(R (R Z4068 u27 27) u45 45),Z1391,Z1391⟩,Z1958,Z2791⟩,⟨⟨Z880,Z3860,Z880,Z880⟩,⟨Z1505,(R Z4132 u45 45),Z1505,Z1505⟩,(R (R (R Z2169 u108 108) u110 110) u122 122),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3029 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z3886,Z931,Z931⟩,⟨Z1530,Z4152,Z1530,Z1530⟩,(R u44 Z2237 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3313,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),(R Z3960 u107 107),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1639,(R u57 Z2502 57)⟩,⟨⟨(R Z577 u108 108),Z3524,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1212,Z4024,Z1212,Z1212⟩,Z1837,Z2707⟩,⟨⟨Z760,Z3749,Z760,Z760⟩,⟨Z1417,Z4088,Z1417,Z1417⟩,Z2005,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z962,Z3912,Z962,Z962⟩,Z1565,Z2342⟩,⟨⟨(R u65 Z405 65),Z3339,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3976,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1699,Z2583⟩,⟨⟨Z625,Z3583,Z625,Z625⟩,⟨Z1280,Z4040,Z1280,Z1280⟩,Z1883,Z2754⟩,⟨⟨(R u1 Z795 1),Z3784,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1451 u61 61),(R Z4104 u45 45),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2051,Z2841⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3237 u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z996,Z3928,Z996,Z996⟩,Z1585,Z2412⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,⟨(R u71 Z1144 71),Z3992,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1733,(R u123 Z2629 123)⟩,⟨⟨(R u70 Z667 70),Z3619,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u123 Z1358 123),Z4056,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u6 Z1920 6),Z2776⟩,⟨⟨Z854,Z3827,Z854,Z854⟩,⟨Z1487,Z4120,Z1487,Z1487⟩,Z2124,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3296,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3944,Z1032,Z1032⟩,Z1620,(R Z2459 u64 64)⟩,⟨⟨(R Z524 u107 107),Z3472,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1181,Z4008,Z1181,Z1181⟩,Z1775,Z2686⟩,⟨⟨(R u71 Z717 71),Z3665,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1395,(R Z4072 u27 27),Z1395,Z1395⟩,(R u7 Z1968 7),Z2796⟩,⟨⟨Z889,Z3864,Z889,Z889⟩,⟨Z1510,(R Z4136 u45 45),Z1510,Z1510⟩,(R u44 Z2179 44),Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2907,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,Z3875,Z897,Z897⟩,⟨Z1516,Z4141,Z1516,Z1516⟩,(R u44 Z2226 44)⟩,⟨⟨(R u71 Z303 71),Z3302,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,(R Z3949 u27 27),Z1041,Z1041⟩,Z1626,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨Z548,Z3498,Z548,Z548⟩,⟨Z1190,Z4013,Z1190,Z1190⟩,Z1799,Z2691⟩,⟨⟨(R u71 Z727 71),Z3691,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1406,Z4077,Z1406,Z1406⟩,(R u7 Z1978 7),Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z942,Z3901,Z942,Z942⟩,⟨Z1537,Z4157,Z1537,Z1537⟩,(R u44 Z2242 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3319,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3965,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),Z2541⟩,⟨⟨Z592,Z3550,Z592,Z592⟩,⟨(R u57 Z1225 57),Z4029,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,(R Z2725 u61 61)⟩,⟨⟨Z772,Z3757,Z772,Z772⟩,⟨Z1422,(R Z4093 u45 45),Z1422,Z1422⟩,Z2025,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z977 u52 52),Z3917,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1571,(R Z2351 u45 45)⟩,⟨⟨Z431,Z3372,Z431,Z431⟩,⟨(R u7 Z1116 7),Z3981,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1715,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3596,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1295 u58 58),Z4045,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,Z2759⟩,⟨⟨(R u1 Z806 1),Z3801,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1462,Z4109,Z1462,Z1462⟩,(R u57 Z2067 57),Z2853⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3247,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z3933,Z1001,Z1001⟩,(R Z1609 u64 64),(R Z2430 u107 107)⟩,⟨⟨Z469,Z3417,Z469,Z469⟩,⟨(R u71 Z1153 71),(R Z3997 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,Z2675⟩,⟨⟨Z686,Z3632,Z686,Z686⟩,⟨(R Z1369 u89 89),Z4061,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1935 70),Z2783⟩,⟨⟨Z866,Z3835,Z866,Z866⟩,⟨Z1493,(R Z4125 u107 107),Z1493,Z1493⟩,Z2135,Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z3879,Z911,Z911⟩,⟨Z1520,Z4145,Z1520,Z1520⟩,(R u44 Z2230 44)⟩,⟨⟨(R u71 Z311 71),Z3306,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z3953,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1630,(R Z2486 u108 108)⟩,⟨⟨Z558,Z3510,Z558,Z558⟩,⟨Z1196,(R Z4017 u27 27),Z1196,Z1196⟩,(R u44 Z1810 44),Z2695⟩,⟨⟨Z735,Z3710,Z735,Z735⟩,⟨Z1410,(R Z4081 u45 45),Z1410,Z1410⟩,(R u71 Z1994 71),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3087 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z949,Z3905,Z949,Z949⟩,⟨Z1549,Z4161,Z1549,Z1549⟩,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3324,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z3969,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1661,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z610,Z3560,Z610,Z610⟩,⟨(R Z1237 u27 27),(R Z4033 u27 27),(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1852,Z2742⟩,⟨⟨Z781,Z3765,Z781,Z781⟩,⟨Z1426,Z4097,Z1426,Z1426⟩,Z2038,Z2834⟩⟩,⟨⟨⟨Z188,Z3211,Z188,Z188⟩,⟨Z986,(R Z3921 u45 45),Z986,Z986⟩,Z1576,Z2390⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨(R u7 Z1124 7),(R Z3985 u27 27),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1721,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3608,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4049,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1902 u69 69),Z2764⟩,⟨⟨(R u65 Z821 65),Z3810,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1478 u125 125),(R Z4113 u107 107),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2080 57),Z2858⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3257,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1009,Z3937,Z1009,Z1009⟩,(R Z1613 u64 64),(R u44 Z2436 44)⟩,⟨⟨Z474,Z3441,Z474,Z474⟩,⟨Z1163,Z4001,Z1163,Z1163⟩,Z1752,Z2679⟩,⟨⟨(R u7 Z697 7),Z3642,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1388,(R Z4065 u27 27),Z1388,Z1388⟩,(R u70 Z1947 70),Z2787⟩,⟨⟨Z875,Z3854,Z875,Z875⟩,⟨Z1499,(R Z4129 u107 107),Z1499,Z1499⟩,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z3883,Z926,Z926⟩,⟨Z1526,Z4149,Z1526,Z1526⟩,(R u44 Z2234 44)⟩,⟨⟨Z315,Z3310,Z315,Z315⟩,⟨Z1057,Z3957,Z1057,Z1057⟩,Z1636,(R u57 Z2496 57)⟩,⟨⟨Z570,Z3519,Z570,Z570⟩,⟨Z1204,Z4021,Z1204,Z1204⟩,Z1828,Z2699⟩,⟨⟨Z751,Z3730,Z751,Z751⟩,⟨Z1414,Z4085,Z1414,Z1414⟩,(R u71 Z2002 71),Z2813⟩⟩,⟨⟨⟨Z88,Z3178,Z88,Z88⟩,⟨Z953,(R Z3909 u27 27),Z953,Z953⟩,⟨Z1562,Z4165,Z1562,Z1562⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z391,Z3331,Z391,Z391⟩,⟨(R u70 Z1097 70),Z3973,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z618,Z3568,Z618,Z618⟩,⟨Z1274,Z4037,Z1274,Z1274⟩,(R (R Z1876 u5 5) u45 45),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z789,Z3778,Z789,Z789⟩,⟨Z1433,Z4101,Z1433,Z1433⟩,Z2045,Z2838⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z993,Z3925,Z993,Z993⟩,Z1582,(R Z2404 u45 45)⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u7 Z1130 7),Z3989,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1727,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3614,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1321 u122 122),(R Z4053 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1914 6),Z2768⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,⟨Z1482,Z4117,Z1482,Z1482⟩,(R u44 Z2119 44),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3293,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z3941,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1617,(R u44 Z2446 44)⟩,⟨⟨Z506,Z3447,Z506,Z506⟩,⟨Z1174,Z4005,Z1174,Z1174⟩,Z1768,Z2683⟩,⟨⟨(R u7 Z704 7),Z3654,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1392,(R Z4069 u27 27),Z1392,Z1392⟩,(R u7 Z1962 7),Z2792⟩,⟨⟨Z882,Z3861,Z882,Z882⟩,⟨Z1506,(R Z4133 u45 45),Z1506,Z1506⟩,(R u44 Z2171 44),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z3895,Z933,Z933⟩,⟨Z1531,Z4153,Z1531,Z1531⟩,(R u44 Z2238 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3315,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),(R Z3961 u45 45),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨(R Z578 u108 108),Z3525,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1213,Z4025,Z1213,Z1213⟩,Z1838,Z2713⟩,⟨⟨Z761,Z3750,Z761,Z761⟩,⟨Z1418,Z4089,Z1418,Z1418⟩,Z2011,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u52 52),Z3913,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1566,Z2343⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3341,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1103 70),Z3977,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,Z2586⟩,⟨⟨(R Z627 u69 69),Z3585,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1291 u58 58),Z4041,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,Z2755⟩,⟨⟨(R u1 Z798 1),Z3786,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1452 u61 61),Z4105,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2054,Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3242 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z997,Z3929,Z997,Z997⟩,Z1586,Z2416⟩,⟨⟨Z460,Z3408,Z460,Z460⟩,⟨(R u71 Z1146 71),Z3993,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1736,Z2630⟩,⟨⟨(R u70 Z670 70),Z3620,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4057,Z1365,Z1365⟩,(R u6 Z1921 6),Z2777⟩,⟨⟨Z856,Z3828,Z856,Z856⟩,⟨Z1488,Z4121,Z1488,Z1488⟩,Z2126,Z2886⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3298,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z3945,Z1034,Z1034⟩,Z1621,Z2469⟩,⟨⟨(R Z525 u107 107),Z3488,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1184,Z4009,Z1184,Z1184⟩,Z1778,Z2687⟩,⟨⟨(R u71 Z720 71),Z3668,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1400 u27 27),(R Z4073 u27 27),(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u7 Z1971 7),Z2797⟩,⟨⟨Z892,Z3866,Z892,Z892⟩,⟨Z1511,(R Z4137 u45 45),Z1511,Z1511⟩,Z2181,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2908,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3876,Z898,Z898⟩,⟨Z1517,Z4142,Z1517,Z1517⟩,(R u44 Z2227 44)⟩,⟨⟨(R u71 Z308 71),Z3303,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,(R Z3950 u27 27),Z1043,Z1043⟩,Z1627,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z554,Z3500,Z554,Z554⟩,⟨Z1191,Z4014,Z1191,Z1191⟩,Z1800,Z2692⟩,⟨⟨(R u71 Z729 71),Z3696,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,Z4078,Z1407,Z1407⟩,(R u71 Z1988 71),Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z945,Z3902,Z945,Z945⟩,⟨Z1538,Z4158,Z1538,Z1538⟩,(R u44 Z2243 44)⟩,⟨⟨Z368,Z3320,Z368,Z368⟩,⟨(R u6 Z1076 6),Z3966,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),Z2548⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3551,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u57 Z1226 57),Z4030,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1849 u108 108),(R Z2726 u61 61)⟩,⟨⟨Z775,Z3759,Z775,Z775⟩,⟨Z1423,Z4094,Z1423,Z1423⟩,Z2028,Z2824⟩⟩,⟨⟨⟨Z161,(R (R Z3208 u110 110) u125 125),Z161,Z161⟩,⟨Z978,Z3918,Z978,Z978⟩,Z1572,(R Z2353 u45 45)⟩,⟨⟨Z433,Z3373,Z433,Z433⟩,⟨(R u7 Z1118 7),Z3982,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1716,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3602,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1306,Z4046,Z1306,Z1306⟩,Z1895,Z2760⟩,⟨⟨(R u1 Z808 1),Z3803,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1468,Z4110,Z1468,Z1468⟩,(R u57 Z2072 57),Z2854⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3254 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z3934,Z1002,Z1002⟩,(R Z1610 u64 64),(R Z2433 u107 107)⟩,⟨⟨Z471,Z3422,Z471,Z471⟩,⟨(R u71 Z1155 71),(R Z3998 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1745,Z2676⟩,⟨⟨(R u7 Z688 7),Z3633,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z4062,Z1375,Z1375⟩,(R u70 Z1938 70),Z2784⟩,⟨⟨Z868,Z3837,Z868,Z868⟩,⟨Z1494,(R Z4126 u107 107),Z1494,Z1494⟩,(R Z2142 u58 58),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z919 u27 27),Z3880,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨Z1522,Z4146,Z1522,Z1522⟩,(R u44 Z2231 44)⟩,⟨⟨(R u71 Z312 71),Z3307,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z3954,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1633,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z564,Z3512,Z564,Z564⟩,⟨Z1198,Z4018,Z1198,Z1198⟩,Z1812,Z2696⟩,⟨⟨Z739,Z3716,Z739,Z739⟩,⟨Z1411,Z4082,Z1411,Z1411⟩,(R u71 Z1997 71),Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z950,Z3906,Z950,Z950⟩,⟨Z1550,Z4162,Z1550,Z1550⟩,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3325,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z3970,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z612,Z3563,Z612,Z612⟩,⟨Z1269,Z4034,Z1269,Z1269⟩,Z1858,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z784,Z3767,Z784,Z784⟩,⟨Z1428,Z4098,Z1428,Z1428⟩,Z2039,Z2835⟩⟩,⟨⟨⟨Z189,Z3231,Z189,Z189⟩,⟨Z988,(R Z3922 u45 45),Z988,Z988⟩,Z1578,Z2392⟩,⟨⟨Z448,Z3380,Z448,Z448⟩,⟨(R u7 Z1126 7),(R Z3986 u27 27),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1722,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3610,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4050,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1905,Z2765⟩,⟨⟨(R u65 Z824 65),Z3811,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4114 u45 45),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2086 u45 45),Z2859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3261 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z3938,Z1013,Z1013⟩,Z1614,Z2437⟩,⟨⟨(R Z495 u27 27),Z3443,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1168,Z4002,Z1168,Z1168⟩,Z1754,Z2680⟩,⟨⟨(R u7 Z700 7),Z3644,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1389,(R Z4066 u27 27),Z1389,Z1389⟩,(R u70 Z1950 70),Z2788⟩,⟨⟨Z876,Z3858,Z876,Z876⟩,⟨Z1500,(R Z4130 u107 107),Z1500,Z1500⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 (R u121 Z3026 121) 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z3884,Z928,Z928⟩,⟨Z1528,Z4150,Z1528,Z1528⟩,(R u44 Z2235 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3311,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z3958,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1637,(R u57 Z2497 57)⟩,⟨⟨(R Z575 u108 108),Z3521,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1207,(R Z4022 u107 107),Z1207,Z1207⟩,Z1829,Z2700⟩,⟨⟨Z755,Z3743,Z755,Z755⟩,⟨Z1415,Z4086,Z1415,Z1415⟩,(R u71 Z2003 71),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,(R Z3910 u27 27),Z956,Z956⟩,⟨Z1563,Z4166,Z1563,Z1563⟩,Z2340⟩,⟨⟨(R u65 Z396 65),Z3333,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z3974,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2579⟩,⟨⟨Z619,Z3570,Z619,Z619⟩,⟨Z1275,(R Z4038 u107 107),Z1275,Z1275⟩,Z1880,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z790,Z3780,Z790,Z790⟩,⟨Z1439,Z4102,Z1439,Z1439⟩,Z2048,Z2839⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3235 u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,Z3926,Z994,Z994⟩,Z1583,Z2410⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u71 Z1139 71),Z3990,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1730,(R u123 Z2625 123)⟩,⟨⟨(R u70 Z661 70),Z3615,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u123 Z1355 123),(R Z4054 u45 45),(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1915 6),Z2770⟩,⟨⟨Z847,Z3825,Z847,Z847⟩,⟨Z1485,Z4118,Z1485,Z1485⟩,(R u44 Z2121 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3294,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z3942,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1618,(R u44 Z2448 44)⟩,⟨⟨Z512,Z3469,Z512,Z512⟩,⟨Z1176,Z4006,Z1176,Z1176⟩,Z1769,Z2684⟩,⟨⟨(R u7 Z706 7),Z3661,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1393,(R Z4070 u27 27),Z1393,Z1393⟩,(R u7 Z1965 7),Z2793⟩,⟨⟨Z884,Z3862,Z884,Z884⟩,⟨Z1508,(R Z4134 u45 45),Z1508,Z1508⟩,(R u44 Z2172 44),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 (R u121 Z3038 121) 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z3896,Z935,Z935⟩,⟨Z1532,Z4154,Z1532,Z1532⟩,(R u44 Z2239 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3316,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),(R Z3962 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R u57 Z2505 57)⟩,⟨⟨(R Z579 u108 108),Z3545,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1214,Z4026,Z1214,Z1214⟩,Z1841,(R Z2721 u61 61)⟩,⟨⟨Z768,Z3752,Z768,Z768⟩,⟨Z1419,Z4090,Z1419,Z1419⟩,Z2017,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3199,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z974 u52 52),Z3914,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1567,Z2345⟩,⟨⟨Z421,Z3351,Z421,Z421⟩,⟨Z1105,Z3978,Z1105,Z1105⟩,Z1705,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3589,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1292 u58 58),Z4042,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,Z2756⟩,⟨⟨(R u1 Z800 1),Z3787,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1453 u61 61),Z4106,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2059,Z2845⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 Z3243 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3930,Z998,Z998⟩,Z1587,Z2418⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨(R u71 Z1148 71),Z3994,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1741,(R u123 Z2640 123)⟩,⟨⟨(R u70 Z673 70),Z3623,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u123 Z1366 123),Z4058,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u6 Z1923 6),Z2780⟩,⟨⟨Z858,Z3829,Z858,Z858⟩,⟨Z1490,Z4122,Z1490,Z1490⟩,(R u44 Z2128 44),Z2887⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3299,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3946,Z1035,Z1035⟩,Z1622,Z2470⟩,⟨⟨(R Z526 u107 107),Z3491,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1186,Z4010,Z1186,Z1186⟩,(R Z1794 u107 107),Z2688⟩,⟨⟨(R u71 Z721 71),Z3670,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1402,(R Z4074 u27 27),Z1402,Z1402⟩,(R u7 Z1973 7),Z2800⟩,⟨⟨Z894,Z3868,Z894,Z894⟩,⟨Z1512,(R Z4138 u45 45),Z1512,Z1512⟩,(R Z2196 u59 59),Z2904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466374 ok2466374)
