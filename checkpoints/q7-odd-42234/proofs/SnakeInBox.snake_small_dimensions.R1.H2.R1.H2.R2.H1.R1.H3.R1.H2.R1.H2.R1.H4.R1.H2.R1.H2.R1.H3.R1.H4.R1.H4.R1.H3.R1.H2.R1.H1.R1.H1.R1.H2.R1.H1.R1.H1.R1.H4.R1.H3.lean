import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2115136 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1728691) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 15704662122) (lf 29140078370853) (lf 29140078370853)) (lf 11658617006051033448476) (lf 122610379350219)) (node (node (lf 1695879) (lf 3178761) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 131953878499386) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 954875284611965060) (lf 51683221176352)) (node (node (lf 84022336846697872777953286) (lf 3227975) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3288703017) (lf 119860593524939) (lf 128108608430249)) (node (node (lf 981886983952629915) (lf 15704342533) (lf 981886983952629915) (lf 981886983952629915)) (lf 9076653868811560468630) (lf 14698602707) (lf 69826572574827))) (node (node (node (lf 1613957) (lf 16712130745) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 126454038577176) (lf 30239321546787) (lf 30239321546787)) (lf 8523341879) (lf 6241869901)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 128654538801323) (lf 128657088397396) (lf 128654538801323) (lf 128654538801323)) (lf 98531217821735768159698950) (lf 128108474425509)) (node (node (lf 7896026205551422750854) (lf 3244383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388627) (lf 14832738507) (lf 9150666052578913616040)) (node (node (lf 12684894365) (lf 12080701492) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 119311307415701) (lf 132507192090855))) (node (node (node (lf 6198790635083801870468) (lf 1810621) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 136350717116456) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196232862) (lf 6376087639)) (node (node (lf 46731190509587) (lf 3178789) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218155) (lf 139652607492186) (lf 15906218155) (lf 15906218155)) (lf 40136872591368) (lf 7382818854)) (node (node (lf 101715094462601) (lf 3219847) (lf 101715094462601) (lf 101715094462601)) (lf 99517816152213) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 15436144742) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 122610110881943) (lf 9372026984762366017742))) (node (node (node (lf 1417373) (lf 2089209) (lf 1417373) (lf 1417373)) (node (lf 97318121824393) (lf 116560447045686) (lf 97318121824393) (lf 97318121824393)) (lf 1613893) (lf 122610245099679)) (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (lf 7449600047) (lf 128107668906121) (lf 131407143297191)) (node (node (lf 17044376608787) (lf 12214255621) (lf 17044376608787) (lf 17044376608787)) (lf 279253966913847318) (lf 7583965263) (lf 132507057873069)) (node (node (lf 2214830105) (lf 12215001142) (lf 2214830105) (lf 2214830105)) (lf 105015911276715) (lf 119311441666201) (lf 62129655382064)))) (node (node (node (node (lf 9518817198302440767492) (lf 16712130775) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 16644186232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685107373) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 3326217) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 15772459235)) (node (node (lf 100615582834835) (lf 3162443) (lf 100615582834835) (lf 100615582834835)) (lf 91882494582086001678942224) (lf 5436448843) (lf 136904835899593)) (node (node (lf 2214830101) (lf 16643981317) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 51132995510293) (lf 62129856897103))) (node (node (node (lf 319495) (lf 16711884985) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 139648178307096) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672799) (lf 6241820749)) (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 119861129461846) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 130307766132933)) (node (node (lf 31337759301653) (lf 3178861) (lf 31337759301653) (lf 31337759301653)) (lf 31339638464533) (lf 15906513101) (lf 7449960523)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 972894631594852500) (lf 140203907735783))) (node (node (node (lf 368657) (lf 8523735103) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 109963242962996) (lf 1384489) (lf 1384489)) (lf 4228259873) (lf 6376054863)) (node (node (lf 46732801155093) (lf 3326245) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 136354743648356) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 131407277777123)) (node (node (lf 119307280490633) (lf 1105925) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 14966989007) (lf 62129722712165)) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (lf 1116994424628641944) (lf 122609976631447) (lf 9372026984762097385646))) (node (node (node (lf 253969) (lf 17047683312) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 126456051843126) (lf 128104447402121) (lf 128104447402121)) (lf 55530505150531) (lf 140202699579551)) (node (node (lf 7822230220957683957892) (lf 3309885) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 8560262138234951729288) (lf 9076843046387410583718)) (node (node (lf 10404369013426501156891) (lf 13422362629) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101717107957911) (lf 7583965257) (lf 15906726093)) (node (node (lf 88521290481808) (lf 13422960712) (lf 88521290481808) (lf 88521290481808)) (lf 855787295844221082) (lf 136903762026649) (lf 16175177961)))) (node (node (node (node (lf 1089541) (lf 17114783927) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 98966247473176) (lf 125906229469349) (lf 125906229469349)) (lf 851282596235411612) (lf 120410684874907)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 128656283091016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630151028807) (lf 59930162274341)) (node (node (lf 118209782161559) (lf 3178833) (lf 118209782161559) (lf 118209782161559)) (lf 797232803100295312) (lf 6241787981) (lf 136905372803241)) (node (node (lf 6241361941) (lf 1187847) (lf 6241361941) (lf 6241361941)) (lf 8120639543) (lf 50583239688212) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 1040475) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 109962437656616) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866551) (lf 14832853205)) (node (node (lf 12013723795) (lf 3227927) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 131955757547606) (lf 7315267629) (lf 7315267629)) (lf 1035945575865442438) (lf 1062977070778040516)) (node (node (lf 252219172996694036) (lf 3211631) (lf 252219172996694036) (lf 252219172996694036)) (lf 30789882642452) (lf 8707854109071898132676) (lf 130307900334283)) (node (node (lf 2214846487) (lf 14228185172) (lf 2214846487) (lf 2214846487)) (lf 101717107974297) (lf 52232641372183) (lf 140203907735727))) (node (node (node (lf 630829) (lf 17114783983) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 125356405981236) (lf 26940786647049) (lf 26940786647049)) (lf 34088887451680) (lf 8523603999)) (node (node (lf 83418980840616371454885892) (lf 3309863) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (lf 114912455614601) (lf 131407277777095)) (node (node (lf 119309428007049) (lf 1089553) (lf 119309428007049) (lf 119309428007049)) (lf 828761849185206420) (lf 16040714443) (lf 59930565189677)) (node (node (lf 14966579351) (lf 17046757502) (lf 14966579351) (lf 14966579351)) (lf 4228341803) (lf 9076798002144061571222) (lf 62129856946225))) (node (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 139650191573046) (lf 128105521160357) (lf 128105521160357)) (lf 55531042054213) (lf 1144036915530023070)) (node (node (lf 47830433718291) (lf 3326271) (lf 47830433718291) (lf 47830433718291)) (lf 12819226791) (lf 58829979623499) (lf 136904835916005)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 100617327796375) (lf 132505178579145) (lf 132507057823917)) (node (node (lf 2886000675) (lf 14362484822) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 1117012018962530456) (lf 16175145137)))) (node (node (node (node (lf 565253) (lf 9372063017957162926262) (lf 565253) (lf 565253)) (node (lf 1026919682362613892) (lf 116558433779736) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4228341791) (lf 990912328639266970)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (lf 56630687883331) (lf 59380406452260)) (node (node (lf 118209782210711) (lf 3178845) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 7315628109) (lf 9150666052579048063144)) (node (node (lf 10537361557) (lf 10201653272) (lf 10537361557) (lf 10537361557)) (lf 3825639465) (lf 121510330785941) (lf 69826438291503))) (node (node (node (lf 79790579942186610048679940) (lf 745531) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 125355600674856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833759) (lf 14832804045)) (node (node (lf 7748434236364146507923) (lf 3195163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3984766962290204688420) (lf 126458467762266) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 44535120453641) (lf 1062977070777794724)) (node (node (lf 84122774184073) (lf 3252619) (lf 84122774184073) (lf 84122774184073)) (lf 101716973740197) (lf 7449747535) (lf 131407411765419)) (node (node (lf 4228112407) (lf 14630838362) (lf 4228112407) (lf 4228112407)) (lf 136901614297241) (lf 51682885550102) (lf 140203773485263))) (node (node (node (lf 1679505) (lf 17114718399) (lf 1679505) (lf 1679505)) (node (lf 252227970163572744) (lf 136351522422836) (lf 252227970163572744) (lf 252227970163572744)) (lf 4765294659) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3309867) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 139653681234026) (lf 7449485359) (lf 7449485359)) (lf 128107132035269) (lf 131407143526599)) (node (node (lf 7969822186296669536392) (lf 11274616837) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 8781650092566125297862) (lf 13429720636300764741676)) (node (node (lf 2214846489) (lf 11275477032) (lf 2214846489) (lf 2214846489)) (lf 105016045559963) (lf 119311441764553) (lf 62129789829168))) (node (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 128104984289417) (lf 119859250413626) (lf 128104984289417) (lf 128104984289417)) (lf 117111747322053) (lf 6376005665)) (node (node (lf 30238650327059) (lf 3293509) (lf 30238650327059) (lf 30238650327059)) (lf 1450033) (lf 120410416455883) (lf 132506789404873)) (node (node (lf 120409073901723) (lf 15301640197) (lf 120409073901723) (lf 120409073901723)) (lf 9076653869361651925158) (lf 1080978823225868432) (lf 15906676909)) (node (node (lf 55528088969251) (lf 15302008932) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504365) (lf 6376104027) (lf 2023635))))) (node (node (node (node (node (lf 286739) (lf 135255098540210) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 16107044881) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 122610379350171)) (node (node (lf 1433759) (lf 3211529) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 136351925076026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026932878649892996) (lf 6308888608)) (node (node (lf 84023517438318590189256710) (lf 3260743) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695672361) (lf 128656686547147) (lf 136905372803301)) (node (node (lf 1286173) (lf 15704563818) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 14430134419) (lf 62129856929871))) (node (node (node (lf 1105927) (lf 136905775325369) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 128653061865496) (lf 56627600613411) (lf 56627600613411)) (lf 8523341871) (lf 6241869853)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 128655344107691) (lf 131955623329876) (lf 128655344107691) (lf 128655344107691)) (lf 118211393167559) (lf 130307497681093)) (node (node (lf 1253401) (lf 3277151) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 15906480331) (lf 1925227)) (node (node (lf 14832378013) (lf 12214255623) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 121510330671253) (lf 140203907735787))) (node (node (node (lf 7379382255801213173892) (lf 15839494332) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800968704134) (lf 139649252048936) (lf 819750800968704134) (lf 819750800968704134)) (lf 1144019320927797406) (lf 6376087631)) (node (node (lf 46732801122323) (lf 3195173) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 126459138850916) (lf 11879686309) (lf 11879686309)) (lf 43985364631560) (lf 6912786470)) (node (node (lf 119307280507017) (lf 3277179) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447589) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 10805829783) (lf 15704342535) (lf 10805829783) (lf 10805829783)) (lf 833265998702641304) (lf 135804250415303) (lf 9372026984762366017710))) (node (node (node (lf 1679517) (lf 2089201) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 117659958689846) (lf 128104984289447) (lf 128104984289447)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 117110136348821) (lf 3178809) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 8560262142083443769540) (lf 9076870068535266394310)) (node (node (lf 32437539397651) (lf 12214902838) (lf 32437539397651) (lf 32437539397651)) (lf 34088551759894) (lf 5436448841) (lf 15906726117)) (node (node (lf 270365) (lf 12482723857) (lf 270365) (lf 270365)) (lf 105015911276699) (lf 136903762043033) (lf 16175194349)))) (node (node (node (node (lf 1204357) (lf 16712130743) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 17046683665) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685107357) (lf 122610245066955)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 25841543503907) (lf 119860189937736) (lf 25841543503907) (lf 25841543503907)) (lf 47833655337027) (lf 15772475619)) (node (node (lf 118207768879251) (lf 3195211) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 5167996997) (lf 136904835899561)) (node (node (lf 4093911069) (lf 16644087928) (lf 4093911069) (lf 4093911069)) (lf 66524279136309) (lf 6174711876) (lf 62129856897071))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 98967321215016) (lf 30239724199971) (lf 30239724199971)) (lf 96114251522628260181950494) (lf 6241820701)) (node (node (lf 12013707411) (lf 3326229) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 125358687682646) (lf 3020251173) (lf 3020251173)) (lf 963883583378350214) (lf 130307766132901)) (node (node (lf 18143619768329) (lf 3195245) (lf 18143619768329) (lf 18143619768329)) (lf 33538661720085) (lf 14832738501) (lf 7449960491)) (node (node (lf 8117414157133615939732) (lf 13422362631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 990909030104334484) (lf 132507192058063))) (node (node (node (lf 630801) (lf 8523604031) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 116560312827956) (lf 26940786663461) (lf 26940786663461)) (lf 4094042145) (lf 8523604055)) (node (node (lf 46732801187861) (lf 3162407) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 139653278580836) (lf 15906218149) (lf 15906218149)) (lf 110514274869385) (lf 128108608643271)) (node (node (lf 119309428007061) (lf 1089543) (lf 119309428007061) (lf 119309428007061)) (lf 6936804533563976614036) (lf 16040730831) (lf 62129722712141)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 1116994424494424216) (lf 122609976533143) (lf 9372022478413690945710))) (node (node (node (lf 385041) (lf 3162371) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 128655075131446) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 1144036915530088654)) (node (node (lf 7822230220957885309060) (lf 3244351) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11745452199) (lf 8560262142083443769480) (lf 9076870068535266164902)) (node (node (lf 87421711769747) (lf 13422862408) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091751) (lf 101553901283135817486237712) (lf 15906726061)) (node (node (lf 88521156264080) (lf 14227767313) (lf 88521156264080) (lf 88521156264080)) (lf 855787295844155546) (lf 136903761928345) (lf 16175177937)))) (node (node (node (node (lf 73733) (lf 16577781975) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 100065759117336) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 999920078253867210)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 131954818023496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687899719) (lf 7248584772)) (node (node (lf 100615985488019) (lf 3211601) (lf 100615985488019) (lf 100615985488019)) (lf 1080961229026328720) (lf 7315529805) (lf 132506789159081)) (node (node (lf 6241624093) (lf 1105937) (lf 6241624093) (lf 6241624093)) (lf 31339772715033) (lf 119311307530437) (lf 61030076833871))) (node (node (node (lf 1630343) (lf 1040443) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 116559507521576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866543) (lf 121510733455517)) (node (node (lf 14161207443) (lf 3277079) (lf 14161207443) (lf 14161207443)) (node (lf 4094009381) (lf 136353804124246) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 1062977070778040484)) (node (node (lf 252215324504653832) (lf 3285391) (lf 252215324504653832) (lf 252215324504653832)) (lf 32988905898004) (lf 1695823) (lf 130307900137643)) (node (node (lf 4228128799) (lf 14362001415) (lf 4228128799) (lf 4228128799)) (lf 136901614297269) (lf 6308945990) (lf 140203773485287))) (node (node (node (lf 9887797121271134814212) (lf 17114783967) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163589156) (lf 126455917625396) (lf 252227970163589156) (lf 252227970163589156)) (lf 34088887386144) (lf 52232909938767)) (node (node (lf 99516071190675) (lf 3162411) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 139653412798566) (lf 3288719403) (lf 3288719403)) (lf 128107668906183) (lf 131407277777063)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 14966972615) (lf 62129722662989)) (node (node (lf 14966841503) (lf 10200743953) (lf 14966841503) (lf 14966841503)) (lf 279256166205571098) (lf 9076770979996205891734) (lf 62129856716849))) (node (node (node (lf 647215) (lf 3227907) (lf 647215) (lf 647215)) (node (lf 128104447385737) (lf 109963645616186) (lf 128104447385737) (lf 128104447385737)) (lf 55531042086981) (lf 1144036915261587614)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 12175256455500821782594) (lf 128108608659657)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 941365585509941392) (lf 16175177933)) (node (node (lf 23092294615075) (lf 14630469649) (lf 23092294615075) (lf 23092294615075)) (lf 4094124085) (lf 1117012018962432152) (lf 16174948529)))) (node (node (node (node (lf 1122437) (lf 2039929) (lf 1122437) (lf 1122437)) (node (lf 1026919682631049348) (lf 117657945423896) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8523341883) (lf 999919527894007962)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 119860995244116) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 59380406452260)) (node (node (lf 6715326495144419672198) (lf 3277149) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840499) (lf 3984911095072614334532) (lf 8855486620552901755048)) (node (node (lf 12684861595) (lf 11274616839) (lf 12684861595) (lf 12684861595)) (lf 3825639449) (lf 117112149942421) (lf 110620845065368920025317422))) (node (node (node (lf 79791760533807327459983364) (lf 1702429935492874298) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 126455112319016) (lf 100617059377319) (lf 100617059377319)) (lf 860289795624386718) (lf 14832803997)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 44535120437257) (lf 1892455)) (node (node (lf 101715094462613) (lf 3162491) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740181) (lf 5302214727) (lf 129207851638955)) (node (node (lf 6375596055) (lf 15301640199) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 119311441748167) (lf 140203773485231))) (node (node (node (lf 1286277) (lf 17114587327) (lf 1286277) (lf 1286277)) (node (lf 101716168335525) (lf 139650057355316) (lf 101716168335525) (lf 101716168335525)) (lf 5033730115) (lf 105785658223678075989245982)) (node (node (lf 117110136283283) (lf 3178801) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 131407143526567)) (node (node (lf 7969822190145161576584) (lf 11275378728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34088619008038) (lf 1712209) (lf 132507057873125)) (node (node (lf 2214846489) (lf 12080021521) (lf 2214846489) (lf 2214846489)) (lf 103916399648939) (lf 136903762043093) (lf 508967238280806448))) (node (node (node (lf 1695889) (lf 3318163) (lf 1695889) (lf 1695889)) (node (lf 128105521160329) (lf 125356808634426) (lf 128105521160329) (lf 128105521160329)) (lf 125907840344261) (lf 6241787937)) (node (node (lf 47830836371475) (lf 3342661) (lf 47830836371475) (lf 47830836371475)) (lf 3288719401) (lf 129206509478091) (lf 132506789404841)) (node (node (lf 120409073868947) (lf 15301910628) (lf 120409073868947) (lf 120409073868947)) (lf 9076653869361651925142) (lf 14430150867) (lf 8855504637150434525356)) (node (node (lf 29140078338083) (lf 15435874321) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504349) (lf 6376087579) (lf 2023603))))) (node (node (node (node (node (lf 548883) (lf 17114800375) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 16107315312) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 121510733439179)) (node (node (lf 1695903) (lf 3227913) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 139650460008506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026937276696404100) (lf 6174670880)) (node (node (lf 84023517546408279781031942) (lf 3293511) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7583703085) (lf 128657491853515) (lf 132506789388489)) (node (node (lf 2214830107) (lf 16107044869) (lf 2214830107) (lf 2214830107)) (lf 3825655861) (lf 14698569875) (lf 62129856929839))) (node (node (node (lf 73735) (lf 16712016089) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 131951596797976) (lf 30239724216359) (lf 30239724216359)) (lf 8523341855) (lf 51133398294605)) (node (node (lf 14295127719955) (lf 3195157) (lf 14295127719955) (lf 14295127719955)) (node (lf 128655344124075) (lf 136353669906516) (lf 128655344124075) (lf 128655344124075)) (lf 127007486189767) (lf 130307497681061)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (lf 837769598330101906) (lf 14027432133) (lf 7449976939)) (node (node (lf 12684861589) (lf 12214919222) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 990910679573217476) (lf 132507192090831))) (node (node (node (lf 7379454313395251101828) (lf 2089087) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583082487942) (lf 100067638165556) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 4228358193) (lf 8523604059)) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 128658162139236) (lf 12685025453) (lf 12685025453)) (lf 43985364615176) (lf 60480052314150)) (node (node (lf 119309428007063) (lf 3309947) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447573) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 12819112095) (lf 15704580202) (lf 12819112095) (lf 12819112095)) (lf 1116994424628740264) (lf 119311441649815) (lf 8855513644349823500462))) (node (node (node (lf 1679533) (lf 17114800369) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 119858981978166) (lf 101716168335497) (lf 101716168335497)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 6641530511650192507012) (lf 3195197) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702695) (lf 7969930299079227113608) (lf 9076870068535266394278)) (node (node (lf 10404224882845128286226) (lf 12482723845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091763) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 270361) (lf 12483436602) (lf 270361) (lf 270361)) (lf 105015911211163) (lf 136903762026697) (lf 16175194345)))) (node (node (node (node (lf 1204359) (lf 17114783975) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 17046839422) (lf 99517413531813) (lf 99517413531813)) (lf 12685058221) (lf 122610245066907)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (node (lf 32438613270563) (lf 125357748158536) (lf 32438613270563) (lf 32438613270563)) (lf 56629748359235) (lf 128658297356515)) (node (node (lf 100615985504407) (lf 3293515) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 7315497035) (lf 128108474212521)) (node (node (lf 6241394717) (lf 17046683653) (lf 6241394717) (lf 6241394717)) (lf 3825655849) (lf 6174711828) (lf 69826572574799))) (node (node (node (lf 1122439) (lf 1121531562716496056) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 100066832859176) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309487) (lf 12839352759550854397980)) (node (node (lf 14161191059) (lf 3162391) (lf 14161191059) (lf 14161191059)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 1035941177416278150) (lf 128108474179749)) (node (node (lf 18143619751945) (lf 3309933) (lf 18143619751945) (lf 18143619751945)) (lf 32989107363876) (lf 15906480325) (lf 495455339819909162)) (node (node (lf 1302559) (lf 13422878792) (lf 1302559) (lf 1302559)) (lf 94300641405253634983526424) (lf 990910679573102740) (lf 132507192058031))) (node (node (node (lf 368669) (lf 69826438225983) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 117659824472116) (lf 22542605918217) (lf 22542605918217)) (lf 279256166004293664) (lf 6376054815)) (node (node (lf 83417800140907063963435012) (lf 3211559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 128658296356966) (lf 15906349229) (lf 15906349229)) (lf 119311039013063) (lf 128108608643239)) (node (node (lf 101715631349897) (lf 1106053) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163571364) (lf 13893198023) (lf 62129722712109)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 9076798002144061571270) (lf 1974385))) (node (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 131953610063926) (lf 128104984289445) (lf 128104984289445)) (lf 46734412161093) (lf 1004422578034032798)) (node (node (lf 1237015) (lf 3277119) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 8560262142083443753096) (lf 9076870067985174806694)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091735) (lf 114912858317001) (lf 16175177957)) (node (node (lf 2617548835) (lf 14228267092) (lf 2617548835) (lf 2617548835)) (lf 846779546229620890) (lf 1117012018962530504) (lf 16175177905)))) (node (node (node (node (lf 172037) (lf 16577781943) (lf 172037) (lf 172037)) (node (lf 810742502202318980) (lf 102264782405656) (lf 810742502202318980) (lf 810742502202318980)) (lf 4228341815) (lf 999920078253867162)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (node (lf 10994736881380318609451) (lf 136352864600136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 47834057990211) (lf 7248584740)) (node (node (lf 118208171532435) (lf 3260753) (lf 118208171532435) (lf 118208171532435)) (lf 1080961229026295952) (lf 6241755205) (lf 136904835670185)) (node (node (lf 3394471143134332141588) (lf 1187975) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524279136297) (lf 119311307530389) (lf 61030076833839))) (node (node (node (lf 1122313) (lf 876635) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 117659019165736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866527) (lf 14832853197)) (node (node (lf 12013756563) (lf 3326231) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 1044961022799544484)) (node (node (lf 252219172996694024) (lf 3309935) (lf 252219172996694024) (lf 252219172996694024)) (lf 270246767524872212) (lf 5436465223) (lf 131407411962059)) (node (node (lf 6375612447) (lf 14362402902) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 6308945942) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 17114783935) (lf 1286289) (lf 1286289)) (node (lf 252224121671548936) (lf 128654940913716) (lf 252224121671548936) (lf 252224121671548936)) (lf 34088618950688) (lf 52232909938719)) (node (node (lf 117108257235091) (lf 3195179) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 131957099724906) (lf 3288719399) (lf 3288719399)) (lf 119310502125705) (lf 135805324288199)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 16040714439) (lf 62129722662957)) (node (node (lf 8191210140627843104918) (lf 10201735192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 9076798002144061472918) (lf 62129722499121))) (node (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222793) (lf 116560715481146) (lf 101716705222793) (lf 101716705222793)) (lf 97926090784102505085681668) (lf 6376104017)) (node (node (lf 47830836387863) (lf 3178821) (lf 47830836387863) (lf 47830836387863)) (lf 16040583343) (lf 12175328513094859710530) (lf 128108608659625)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 135801968320663) (lf 1080978823360118928) (lf 16175177901)) (node (node (lf 1351717) (lf 14630920282) (lf 1351717) (lf 1351717)) (lf 4094124077) (lf 1117012018828214424) (lf 8892402629997261095088)))) (node (node (node (node (lf 1220741) (lf 16712130793) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (lf 4228309039) (lf 1810525)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 125358553464916) (lf 129205167055019) (lf 129205167055019)) (lf 98530627489893313900199942) (lf 130307766132963)) (node (node (lf 7895918115861830975622) (lf 3342685) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170899) (lf 14027432139) (lf 9150634525732254580904)) (node (node (lf 14832345243) (lf 11275395112) (lf 14832345243) (lf 14832345243)) (lf 8120639541) (lf 121510599237829) (lf 110621361578709332567638062))) (node (node (node (lf 79791760605864921497911300) (lf 1941725) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 128654135607336) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196298414) (lf 995415378645057692)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 131956025983066) (lf 11611234469) (lf 11611234469)) (lf 43985364631620) (lf 61029808136231)) (node (node (lf 119307280507029) (lf 3187075) (lf 119307280507029) (lf 119307280507029)) (lf 103915996995749) (lf 6375989323) (lf 1071986469458690250)) (node (node (lf 6375858207) (lf 15301927012) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 122610110881991) (lf 140203773452495))) (node (node (node (lf 1417349) (lf 140203773386943) (lf 1417349) (lf 1417349)) (node (lf 92919941079177) (lf 102266795671606) (lf 92919941079177) (lf 92919941079177)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 99516339658901) (lf 3211569) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 139654083887216) (lf 4228243495) (lf 4228243495)) (lf 119310502109321) (lf 127008828350631)) (node (node (lf 7969822190145161560200) (lf 12080021509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34088619008022) (lf 5436465225) (lf 16175177963)) (node (node (lf 270367) (lf 12080783412) (lf 270367) (lf 270367)) (lf 103916399648923) (lf 119311441764505) (lf 508967238280806448))) (node (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 126456320278586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377215173) (lf 6308986960)) (node (node (lf 47832446984211) (lf 3162439) (lf 47832446984211) (lf 47832446984211)) (lf 62125695688745) (lf 129207314784459) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 15435874309) (lf 837756402579759250) (lf 837756402579759250)) (lf 9076626847213796245654) (lf 14698586323) (lf 1957999)) (node (node (lf 55528357404707) (lf 15436226662) (lf 55528357404707) (lf 55528357404707)) (lf 4094074925) (lf 423388948615217178) (lf 1859795))))) (node (node (node (node (node (lf 548899) (lf 16712130791) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 16643981329) (lf 55528894341157) (lf 55528894341157)) (lf 12685107381) (lf 121510733439131)) (node (node (lf 1695919) (lf 3260681) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 116561655005256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026937276964839556) (lf 15504023779)) (node (node (lf 87421443301523) (lf 3342663) (lf 87421443301523) (lf 87421443301523)) (lf 7583703081) (lf 1679437) (lf 132506789388457)) (node (node (lf 1946378261) (lf 16107217008) (lf 1946378261) (lf 1946378261)) (lf 31339772813353) (lf 1744981) (lf 69826572574823))) (node (node (node (lf 188423) (lf 16712016057) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 136349643374616) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672815) (lf 51133398294557)) (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 125909316706469)) (node (node (lf 13745439023113) (lf 3342687) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 14832771277) (lf 61030211084363)) (node (node (lf 14832345237) (lf 12482723847) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 990910679573217428) (lf 132507192090799))) (node (node (node (lf 237585) (lf 8523735135) (lf 237585) (lf 237585)) (node (lf 1035927981531652230) (lf 102266661453876) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 4228358177) (lf 6376087583)) (node (node (lf 46731190542357) (lf 3309861) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 131956697071716) (lf 15906250925) (lf 15906250925)) (lf 119310502125765) (lf 60480052314150)) (node (node (lf 101715094446217) (lf 3342715) (lf 101715094446217) (lf 101715094446217)) (lf 101716973625493) (lf 14027448519) (lf 1941613)) (node (node (lf 14966595743) (lf 16107044871) (lf 14966595743) (lf 14966595743)) (lf 1116994424628740248) (lf 135804250415255) (lf 9372026984762365821102))) (node (node (node (lf 918828892453732484) (lf 2040049) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 125356540198966) (lf 128105521160359) (lf 128105521160359)) (lf 46734412128323) (lf 140202699579599)) (node (node (lf 7822122132367603810436) (lf 3277117) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819243183) (lf 8560226109437932765320) (lf 8781695141208057757862)) (node (node (lf 10404368998033204142098) (lf 12483338298) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107957927) (lf 7583965261) (lf 130307900350637)) (node (node (lf 88521290514576) (lf 13422362641) (lf 88521290514576) (lf 88521290514576)) (lf 855787295844221098) (lf 119311307448473) (lf 16175194289)))) (node (node (node (node (lf 9798992004) (lf 17114783959) (lf 9798992004) (lf 9798992004)) (node (lf 125905692598437) (lf 92369177608216) (lf 125905692598437) (lf 125905692598437)) (lf 12685058205) (lf 122610245001371)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 126457259802696) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 1876069)) (node (node (lf 118208171548823) (lf 3342667) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833321) (lf 5436448837) (lf 136905372803273)) (node (node (lf 4093878293) (lf 17046741118) (lf 4093878293) (lf 4093878293)) (lf 3825655833) (lf 5704810516) (lf 69826572574767))) (node (node (node (lf 1237127) (lf 1040491) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 102265856147496) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309471) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3211543) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 128657222615126) (lf 4094042157) (lf 4094042157)) (lf 1035945575462789254) (lf 130307497435301)) (node (node (lf 144128933447761928) (lf 3342701) (lf 144128933447761928) (lf 144128933447761928)) (lf 32989107363860) (lf 15906611405) (lf 131407546245323)) (node (node (lf 2214846491) (lf 14227767303) (lf 2214846491) (lf 2214846491)) (lf 101717107974313) (lf 1761367) (lf 140203907735759))) (node (node (node (lf 630813) (lf 69826371108926) (lf 630813) (lf 630813)) (node (lf 26940786663433) (lf 119858847760436) (lf 26940786663433) (lf 26940786663433)) (lf 34088887451696) (lf 8523604047)) (node (node (lf 83418980732527781374738436) (lf 3227943) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 131956831289446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035271) (lf 135805726957799)) (node (node (lf 119309428072601) (lf 1187845) (lf 119309428072601) (lf 119309428072601)) (lf 846777897163571348) (lf 14966972619) (lf 59930565189709)) (node (node (lf 12819095703) (lf 17046683655) (lf 12819095703) (lf 12819095703)) (lf 4228358203) (lf 8191327264458147414166) (lf 62129856946257))) (node (node (node (lf 385055) (lf 3195139) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 136351656640566) (lf 101716168319113) (lf 101716168319113)) (lf 55530505183301) (lf 1144036915530088606)) (node (node (lf 30238247673875) (lf 3309887) (lf 30238247673875) (lf 30238247673875)) (lf 16040452267) (lf 1663051) (lf 132506789404901)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 105015642841239) (lf 132505178595529) (lf 132507057823949)) (node (node (lf 2885984291) (lf 14362001425) (lf 2885984291) (lf 2885984291)) (lf 855786745484361882) (lf 977398781112287384) (lf 16175145169)))) (node (node (node (node (lf 303109) (lf 16577650871) (lf 303109) (lf 303109)) (node (lf 1026915284316102788) (lf 109961363914776) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4228341807) (lf 999920078253801626)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 56630151012419) (lf 6778552356)) (node (node (lf 118209782145171) (lf 3342673) (lf 118209782145171) (lf 118209782145171)) (lf 1080961228892078224) (lf 7315497029) (lf 9150666052579048063176)) (node (node (lf 10805813403) (lf 10200743943) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 121510330785989) (lf 69826438291535))) (node (node (node (lf 40134926082057) (lf 876603) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952419553286) (lf 119858042454056) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 140200551833775) (lf 14832853149)) (node (node (lf 14161240211) (lf 3162395) (lf 14161240211) (lf 14161240211)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 40136939708425) (lf 1062975421309026468)) (node (node (lf 252219172996677640) (lf 3342703) (lf 252219172996677640) (lf 252219172996677640)) (lf 103916265447603) (lf 6376005711) (lf 131407411962027)) (node (node (lf 2080595991) (lf 14630469639) (lf 2080595991) (lf 2080595991)) (lf 136901614297257) (lf 5839044630) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 17114718431) (lf 1417361) (lf 1417361)) (node (lf 252227970163589128) (lf 131953475846196) (lf 252227970163589128) (lf 252227970163589128)) (lf 32989107322912) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3244331) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 136355146301546) (lf 4228259887) (lf 4228259887)) (lf 128106595147913) (lf 128108608413863)) (node (node (lf 7969822190145161576596) (lf 10201636888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 16040845519) (lf 13429734148749316948012)) (node (node (lf 1318945) (lf 11274616849) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 9076798001593970114710) (lf 62129789829200))) (node (node (node (lf 1302673) (lf 3260675) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 117660227125306) (lf 128105521225897) (lf 128105521225897)) (lf 97926681079912863791333380) (lf 6376103969)) (node (node (lf 47832447000599) (lf 3195205) (lf 47832447000599) (lf 47832447000599)) (lf 8781505959783715651750) (lf 12175328519692063703115) (lf 136905372803303)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 7010591510958326464662) (lf 1080978823360086160) (lf 15906676941)) (node (node (lf 29139809902627) (lf 15301640209) (lf 29139809902627) (lf 29139809902627)) (lf 4094124061) (lf 1794139) (lf 2023651)))) (node (node (node (node (lf 1351813) (lf 16712130777) (lf 1351813) (lf 1351813)) (node (lf 25841275035683) (lf 125354526933016) (lf 25841275035683) (lf 25841275035683)) (lf 4228309023) (lf 6241869909)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 102266259734699) (lf 126458065109076) (lf 102266259734699) (lf 102266259734699)) (lf 98531217785703672605851654) (lf 128108474425541)) (node (node (lf 7896026205551489900678) (lf 3211615) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550856883) (lf 13758980293) (lf 9150666052579047833768)) (node (node (lf 10805813397) (lf 12080021511) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 121510599237781) (lf 110621361574202983892762670))) (node (node (node (lf 110512261243017) (lf 1941693) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 131952670539816) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196298398) (lf 1826911)) (node (node (lf 46730922074131) (lf 3326235) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 360328107062231048) (lf 7382818886)) (node (node (lf 119307817394327) (lf 3195259) (lf 119307817394327) (lf 119307817394327)) (lf 103915996995733) (lf 6375989319) (lf 1071986469458690218)) (node (node (lf 3468267126628559306774) (lf 15435874311) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614280857) (lf 135804653084887) (lf 140203773452463))) (node (node (node (lf 1679493) (lf 1148553160883421374) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 109963377180726) (lf 128104447402149) (lf 128104447402149)) (lf 40686628405315) (lf 140202699612375)) (node (node (lf 117108525703317) (lf 3244337) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 139654620758136) (lf 7449468967) (lf 7449468967)) (lf 128106595131529) (lf 135805726941351)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 30790016876566) (lf 62127843434569) (lf 132507057873101)) (node (node (lf 2214830105) (lf 12214255633) (lf 2214830105) (lf 2214830105)) (lf 103916399583387) (lf 136903762043081) (lf 62129789599792))) (node (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 128655343566906) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377247941) (lf 6308986912)) (node (node (lf 47832447049751) (lf 3211591) (lf 47832447049751) (lf 47832447049751)) (lf 7583703087) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 15436128358) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651826838) (lf 14295916691) (lf 62129856929895)) (node (node (lf 55528894275619) (lf 15704342545) (lf 55528894275619) (lf 55528894275619)) (lf 4094074909) (lf 122610379350227) (lf 1859763))))))
set_option maxRecDepth 524288 in
private def p2115136 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x314e2b487d698a3026404a8079132a1c541408287076e091a627c2491322253c04c809501161b0435f87d70fb2087422c850f096a14d413e8383189e21c4437888d11ee0024029847501820cbc0c9858c989f0b544c8808b1132233447f807504661274626c41f01fe0d72617cc2f1401312e0ee841f08a931264318a0c988f0ef41434c45818a0cba621c0c90b1d31060f28682987f0fcc2284c3d9322253c04580ef01e62be261dc21d0d8130e61ce83f3065930de3a38694986b2d0c4f04c33905e2802618ca05185f218c6104c2d90c62812615c749166530a630f858a984f1c043714c259116014a611c20516c530864178a0c982b18fc3228c14983f0a044ec4c1d850a08fc4f04c1b8bd6275460cc0c90b19305e38083ab13b1305630989f49827104c1f34b1190da2c42608c4930b65303e064832e973316045cc4909927a2422606c51f090d302e2be8614981302c408d4c07847e0a12602c52b0901300e295848697ff1a1c35a4bf9873e00dc09b4bf7956a176c5534bf58b02186c30985d7015e18dc0be4bf38ba213342eb4b1d8c6e2c725f7c4a50dc52e462ee8b9097c71be43724bbd8c8219fa5cec21d06b52e2e2eb86dd8dba200a590cb8b070626245908955129e00445ce87fb101620144b0898d070a0e344198831105e25744ac896512ea2604203834f069a03741068b0100ce18d44214b9d93122e2c00c8013173a25741cc8959177a1c543888969170e26125dec98917160e0c6024b9d93122e2c1c18b2112aa03b44a789490022301c4128bf7173a25c45fc896117362d945de8bf4973b006400a8be318052e2e4c48b8b10162024403880512c225c44be898d0842192c43389850f0e213a5c5c017002a2e2c4c48bff104e2094590895501da253c4a48019002a00445ce858f12da03840ac8bf300892f8e4c48b2112aa03b44a78bef0af62f8c4c64bff97fe301e4c48c059642255400c8015105a17a4601c58f12d9300634586e297ff26245908955002e00541df8b8a97fb08741be4bfb8bc620b25fcc38d17e625625fbc70917d92fd6022815b02b2067c0e281e68fbb1d1c3ee4bf38e162fb25cecba50dfa2e744ac897d043a08a45b2896097e30c1c12c4bef877e20242f180e10af62d840ab85a70cd2068c0f34b21964226241d48bd097db2e0c4bc48ed913a24cc4764beb84221c1c3594be996ee2572472c94111c92de6207840d16f12f9e24986be97cb1a244014be392920044419883112ca25d418d800f01b62f860bd80b897bf18c44214bd584221c1c344875b0d652de63b98066914300640098b8690ff01d443f88a0964303b45ea80f712c2005c00a8b2112ba0e6c1984b21929e25240088b9b06320ecc430898d106620c4417896512ea26042038b7909fe0d3c1a68bd1074a003c4ac817b01ae08345904bdd88aa2f6e3e9868297b315a43414bd78ffe1cfa5eac0ed12e22f441c78961129200441cd895d10c22e6c4c68833106220bc578896512ea26045bc800f0cba13fc5e9c17b0c352f4600a8013179f079409b4bcd8ad22f2e31f868297930ecc4164bc782f60fba5e2c76f00cd2f0e327884e978311f43584baf8ee62eba5dfc7870d7d2ef610e823f0e2a25f44b484930d852eee5c9896c97731e1c3604bb7847e1b925dac31f08620fa25d9c4a70dc52ec61788088973b005c009871517392ebe3ba8066975b20245b04bab88fa1ad25d4c4790b4922de49e88b6974f0fc42284ba58e2a2e125d1c1d3088522e64a088b89743101c1f44b9f86921ada5cec25512b12e6e405831907660dea5ccc65d09fe186a5cbc77900cd2e562ed882c9727006400a858e972315ec2e94b8f8c7e17425c6c6610bad2e2e198895c97130c641d7837c970f15a42624b85877a20b25c1c019002e1a5a5c0c65f0bad2dfe24886be96fb0c840074b7b9272233a5bcc94f129210bc216808896ef005c00a833096eb129c5b34b7388fa13b25b8c49b0b662dbe2a186be96db129c3744b6b9136240649c89008ca7194c24d85b296d3122435f4b678af617642e94b658632202c1d9837c96c711c434b4b618af6176c2e84b5f8d6a1acc296877100cd2d7635a86b30a5a12025a9c55516a52d6e3df855501112d663d0874496af07d41a94b55900e200a5a9c2f501112d4629182c100cd2d3e05c800e969b08a43604b4b90020f7430a4b49852e0faa5a3c4610b152d1658183e8968703fc07e8af8968302e459fc0bb0b192cf60fa832c9677203c21a866910bd2ce605d8330966f0fa40e98614966b05ec30a4b3388e21a4a598c0f706b92cbe238858a965b08a41ad4b2b90a2200a594c0c3065d2c9e406868b10052c96437800896471adc358870b04292c36004820716192c8603386350c322c7e2c2800e963b18d40334b1b8646003a58cc73f0e8a0b342918066962f226458ac05310e22232589c77f0d812c464358008961f0024586c05310d62c2e49e888a9613225c49e8910960f12242d94b058a46140a581c17b001d2c063b5876900cd2bfe27f86630c252bf63ff87fb15d92bee25385cc95f308bc1188af7801201d4437894111312bd644c807495e702ec05c4af18b06003a577c1110ba52bb611f86e895d703842d44ae995c62b941c8821115cf0e9c5164ae587060d34571c391073a2912570c01d015206640be807700cd) (ReplayFast.packedGroup 6 0x106c646c1e508a1322e34688029913140c30c4c8787e202ec1c18345066a2772640c0f713a92e1e2388b8698f720941434c718ad21f82636c7910d8131663be86c090db18742d54161940205844ec8c5910d9318e6168a0c98bf0d6c62dc24b089d21b60b089d918b608144ee81f5140221b44ea80e1190121b60b089d9040a27740fa8a011902317c1c180bb10da2f3a43dc46f0d2521e6232848b098121b60b089d9040a317c436887b1412316c05d8c6d0b3e080c347812b18c628044a7808b18e219fc34181930a22014c448887911ce20dc2004c7180b2015c3258a0d1086218c3bd4c6d870631960f2813098bf316c43d8a0910da16bc0b089d9040a27740fa8c6513aa0eac62f834d06aa0c6405d89e101ee0d7c126813298d703dc6374c65812e025403b899501c20d440a9831d0632048262dc87b10da05844ec820513ba316c5004c5f940205844ec8c59840a31644ee4c5b8b5e07d42f88c5b18be052c632486d82c2276410289dd140227c443685dd18e227b43a386910b16187462c884290db07d40b089d9040a080c0fc887b13e231b463d89ed13ba280402a895318d602ec1a280e7013a319c4c8894f0116321c235800910d621b444580530c561632643c6930b1632163a38c838c3a210a635ca0110f628240b089d903ea081410189f118da31ec4f68c6713aa0e0c4ee8991129e022c64183f118d6101c1e480bf018e27940f2835700a6114422b888b083209444368135115a0412641c35306320f2263dc9d513e227642c385d913d231ec1e44c8198b60d4a63fc61d08c216aa63ec747108531ee01b838313ba26444a7808b06ae0c640f28137026a02ec04f835307e2114422b81b905f6041445688b110da21d4451889b01a201d40c8855d0d0931e6420835298ef26544a98c6898eb08a43614c718bc217744f48b3313d931b60b089d910f6282410289dd03ea31b44ea85e10bba27a44f6847118e231ce05d858e98e3025c04a815306aa03b4088840713c227941ca8c6f882a0d72636c16113b221ec504820513ba07d41d58c6d07e2101c63589e5017607941a8831913c210542284c6d9402316c1a64c6b87e2318a634c31d001d319e3a784730d25318e1d581e508ae094409b487b90f62804349874918c121ee0b089d9040a27740fc820303ea28044c8894f011601544a9887b13d217942f589ed13aa11cc2358c630b1a18ac029888b10da21ac004809d01ce316c632cc5906a5318e4c8894f011602fc0638b0e98c3219c502487b82c2276423889ed0bd2275401b8b2513e208144ee81f51402316c43d8c5f869a31662038c5890f7079443d4c5b8636316641b89e498ab0fc41a6487b87060ecc4f080f7026905860fa8099012a21ec4fe816114121bfc4148286964b177c2ed89e908e227b20b0c161140230c41b1c7490d25058643d89fd03ea28043478991129e026404a808b00b2015c2308691185e28143bd816113c208fc140827d0e020e0c1d783b513d227744ea8b3308de11940ff820713da0d8c4f88b25037e014c445886d10d6002405e85b7096e04ca592c991129e022c078800910d621b44458053018a2bc61ff832e919f104c1c0436393aa26444a7808b00aa254c2bd856903ca1f843eb86850d060bfc3c1861d0b5602ec0728131013a06ec57b41618d2211844fe82491322253c0b0881306c6233c1c18b2513d22ccc232856913da1f843eb85dd15e21e144ea81ed046a03bc5e5c009119a21be4a0886e964b026c04a8701094e139a578c2ad0d2226444a7808b166611bc2b489ed0fae17743c187810f0a2754506835b01e6104c03a889710da222c02981e11795233e07688130d2207d44c8894f01320254045899512a609f414386d70e022bc42eb89e90c7e11bc2b486830cfa1f843eb81b1031a0ab416c8783162d0d8e34889fd03ea026404a836318ae0a1c38089e9166627b42ee8c5513a921c60f2845686c71a444fe824903ea26444a78099012a022c10e81ed050209f4380838313d22ccc237856913da1f843eb85dd055a0b644ea8235119621b444588c100a608240dfc0c503c204c20b0c69113fa09240fa8991129e026404a808b13e20d8c10e81ed05021c044f4846f08ca15a43f087d7055a0b643c1823511962334467886d10e221d4445886f1136014c004807503c603f40b0864d083e06fa1b1c9f1103607d404c8097012a0d8c07680f713aa2c941c1838b050e054c4ee870101c217b2592c9f103ea1a441b180f713aa03f407f80ed103626444a7808b06b6104c62c83bb13ba07fc1038421083a28344068c5b18be11245e587d70ad215844f480750bce22644f6887108d62c925e5c77d0fa62f2c42f4c5f8fb21f8422b87830a1e31760f18b17962e01d262dc41307e2111422387d90efa210c42f861d0c7e19fa62cc099012e025414381530e0202ec4f485ed0ad203843f089dd088a0cba1b1c9f10b6a18fc3258a0d06c6315e1c1835e86c7203404c809504fa0a1c369885f08260d8a62ac39706bd2c2e0298b0b1195313e15982ad08ad23e607b835e90f728046178a050e921dfc12481f51322253c04c809501161a4c36086bf0fae1f6410e81ed08b2143c25a8535055a09f4627838313ba08241dd83af1182230c46389d513c221b4438887b187a21ac44188f9001200f423a80bf0265)) (q (ReplayFast.packedGroup 6 0x1bc43724d738e122dca6b8c787140935a635088029a87218c6a14d5b8b52029c0074b73813602545b947a38f4627d46b48d5a9adf124c6b6c569097935a603d80590ec61a24280873c9a77207440147a380f2015c02a8953132a01ec02c87a31abe34ec504883d1ad221843e488070de21ac431e85970a02200c3a18d6b96360a7a6b4c07900f621843e34d3b8f46357c41e8d3a9acf0e0c0ae89d49abf01e403d86890d0e1f1269dc9f51a86350402c805510ea18f46af89fd101a27d430e8d670d621bcc36889e91ab234ea6b3cd4100b2015443a863d1abe27f440689f512a6265430e847d0b2e27a44018d3b0ba23586058800e9a7727c43208d3a9abf015402c863d00f61e8c03c86bb0f9228146a089f510ea265430e8d5f13d2358425685971ac627c46b2c64119c9358e40785cc9ac327a4502881b0d621adc38f81f504222774672864113e215ec6818b390b51357e04d809500ae254c23e86b10d6e1394386821512a6265403d84b1001e203c2bd8d5d863a200a3d1c9f51aba1e8c6a14d5d93ea356e41a8a009ab315ec2e64d578d0e084437a86b49a5b34b45004d558dea1ac26a9c35d16860d6a44dc89b00e9354607b8d4f892616da6a6c6ef0d61352e05d8d4981da054a6a3c30713b135064fa805500b2187431e8d410bba179c4f889e90c8220c469d8a0c9a8b21846a14d41906228344ea861d1a6e27c42ec8d4113d1350e4188a0c9a83218c5028d3f8ad234f60f28684983b0eac60e89d8998f27c43208cc69a7733946164d3993c20e4420988751a7234ec4f88d270ba134ee30e809b012e0254687c64119a216d42d98ce513aa03b42448d0f13d134e630e85990af632e44f889d51a6f19046684d358af62bea699c17b192534c627289e899db26544a98cec9a5f11843494d2d82c2347e3a4869499af347c4ca88410ff60fa43fb885107ce34b40bd8cd69a5b01ec03c805900ae0a84280883d0e79347e420887500f2015c42f8d2907ce0fa46958cc11a3e200a695c17b19b134a64ca89531635349e076835c9a4b26544a98b1e9a471ce42814d21901e174268fc737054134760fa8694990332041ae4d0f9a1e055268dccbb06f5346638989d89a1308a41af48759a1221d403d80770c6219b268bc7c90e79345618d83e89a2303840ae4d099a123442689c097012a04441dc815a9a2321d403d80770c6219c2687c5a309c934363bf86be9a13218c502861d10ea18fc67289e90bb2187431f8d0919a22752684c61d0c7e218c502887519ca27a4407899512a634245b38d0b8216003a684c097012a26544a985cb02aa03540074cef817633ba683c0db06a534161e483509a07025c04a838307220ea44f089d5022217740ad4d0182222e4267fc3c501c20f2267ec1e513a933be23085a89933081434a4b4188c2139243ac05900aa21d45a0865f0c792d0643a89ed0c7e016402a8a0d0c7a1604300860319de281464c8cfd0eba18744ca89530fca1cf43ff800f19a227540858b4099fb33cc3be884119f3213c4198413084227944f0831f07d133ce04d8099107a1fd2677c05900aa18f430088750b02283430e8cef13c2205c67c8cf3186533e6506887500b2015431e85810c3a33bc4f0863f19ca27a44178a01102e283467c868b10060c7c67dc83313c933e640b8a0d0c7e026c04a805912a627f43c386c1109e1afc10e84871066104c24489e509ca0c7c2e0838099ef2da42724cf584961f62679c07900ae1d8c344874310060c7c14f4cef941a27b431f8cee99e31d1c3494cef99ca20cc4f2882f140216bc4c8808b0b1619f42b08cef13fa1e1c42786c10d7e0b742148459093a2dae5b5807499df26544a988130d1633b658d880299d7026c04a84a70dfa177c2754ce98bbe20b2673c0c9066133962b4867c99c708141964ce18d161cf2664c11102b52d3e02a89530222045c073487580f601dc339807700f619b430085f713da27c4664899512a62d3c43085ed0be231a44ca895310ea2df44f048758ffe025c04a899512a62c6c0078875016202ac0a9487586ae18fc30e807900ae279414f8875106e28043a2877d0f6627f466fc22f0d8121d64f089dd1322253c04d80950b6a16cc2c5858d013e03fc244845908c2032c00484e710e621d445d88d702ce28244f089dd07160f1420a83f30e261c041ad844f07a628144fe8231106e0c141494cc580ae254c10a4b4f998a01dc03d866d0c0618fc30e8b4e99bb052c0a280b899b7026c04a807b132a01644a984b1090e139a5a7c9ed13e226544a985b50b1a03b405d8b4e99b3265466bc953001d335604b809507060ea4669c15b13a933264f68cc90c7e187404b809519a2275459f815499a3079433f4ccf840a1a5a666c30704ad332e24484e4999318fc663ccbb13e1331602c80550bfe18f2661c3f313c9330603b8055197f02dc0bf4cbd81ee16d265dc0ed0b6932e604b809500ee26540aa815d06da02cc0904cb780aa254c05680e8996b0c1c3ec4cb38efa1afa658c099012a0edc6034caf8b0a05f2656c48909cd32ae5008ca990c23082653c3b706f932964f48ca388e2163a650c3f11085327e0ed8682983b026404a8383072e307264acc95193b058434a4c9b90c2282264ccc211401325e0f28bd8992b28043a48c309927140c30d4b81901e2e02648c3a9191f) (q (ReplayFast.packedGroup 6 0x254045894f0c9616d433e867f01da027c0ee81e302a60a2c50287190f0e0ed461a86c0851712cc4c8808b129e1f34389856b13b22444489893d128221ac44b888d114a002403a8053019a088c0ff828b03e536ae4fc8dab13d936b607685b69b571aec2d7809b012a265403d858b08c211c44f484b109c9369e218838099f321845064b0390c22c0a58dc47109792c0e5068841163627f44338a050f0e1e8c2e3864b12a6265467c8833160627926d2c70f1af9367e10e86c29b0b1d1c6c0c3070fc134c604d80950912124c6984c7986320d3a60dc31f07012c6e3d18d2516352c7e6c089e496371e8c3188b1b1b0a32ac34588070c3a200c4fc89ed12a601642438c7713ba2c7c59789e8963f026c04a8c1b09d92c6e655868b0f46201c03c805712a626543b18b1f0f66283441989e5163631e258fc68b163e35aa6b9c5e51ae5361637e89e90de227e43d1861d0c622cbc4f64d618c96339263ccb1f1005171e4ca807710ea1e8c4f885c7141220242c08c79100636142eb8d610bc62df46044c7993e221d42e38a090f4636146d288750f4627c42c085c7141220246c285d70ffe03b46b085df13d2178c4ea863113da254c4ca800f0d12045c05389f913c2367c5b181f518f227741c4835c9b4b160440485d700f601645f08cd89b0b27c42e38a091ac2177c4f48809132a01ec2448d85095a36ac3438a0513f215a459284bc9b0b171c50487a313e220242c0887512a626544018d850c362c6c6cd4d858f4627c42c085c7141220244018d6100f2015c4a9899500f601642818b1b13ca361441e8d6a9b0b177c4ca807b095a016428187b31b0320cc5064d618b8e28244308953132a27c443a85c7141220243d185810ba2360450688750f4627c42e38a090b0220242e8807900ee254c4ca84431ac236944014d398e76186a69ac30708a934662ec8d34968b1e445a645c793e2369c506807900ee171c3fd8817088621043d18953132a20cc5a289e48b8f27c469c8da7141a1e8c4f0858110ea171c2eb80ed1b0a33ce1c8835c8b8f171c5028dab13fa12246598cf313fa12244ca807b0d8612b41148d189ad7200c6b5873e9b571e8c2c0887500f2015c4a9899500f601646d588031636366c30d85030eba1e846d4c29f0e7d34e63d189f10b8e28142c088751a72175c2e88da916fa200c6d5c6cb0db233ca6d4c99500f636a42f084ac9b53171c50289fd09121e8c318881b0bea134c6598cf29a7334e44f84da78b8e30b26c6c4891a1703b42eb4be1815e324a5c5c9d5022227822e3c7a30c62342c4c88097012a022c4a7861d13da2e2c4f08be11026171c40789fd141a1e1c210884f0ca2193c35f86c10b16163422c80bb15f2027c05f835d13aa0e0c0a94be197161e8c2c0887500f201dc03d80591b4e2f8466c8d3308752f866d38d0b171636344ca80790d16091c4fe8953001e1ffc4f0881b0f46160443a8099012a01dc03d8da90bae122425686c30bc2134c11489d9050a0a041e3834717c210ea6d4c953132a003c3ff87a310ea01e403b80af0c3610ec39d884107d9369e68587a31b1a1f342c0887500ee3694506885f19ae1df46af89f91a5a1a2c39a89fd16d22fd26d2c7ff12a62654419882f13ca2804007817b0c36368e39d83ee9b431e1c3c089fd0d1628026cfcd451b3b10845064d8d8f4616046c6880310ea1e8c2c085d7016233626c6c7a313da160443a8953132a01ec02c84891b1a129c24089e90ad2200c58d84bd08e227e46348d9b0c36140c3b186b10d6e1bd46624d9b80ee01546ccc0b502f936365c587a31a16160440189fd0912206c4ca807b095a178426989e101320254361821d04522764142828106720f1a5c5c7a31a16160443a861d102e2e2c6c68d949b2f03242c84d9596fa200a6c6c81712a626546c687ff13fa205c4ca807b0912171436186bf095a08742f0837d070227541c1841303ca1a146c7c7d308a92e2e40b87a30b0221d403d80591b1e2df45c588030c361a2c2814b7d92a626545be4b8b8222205c2c08d9510062e2c66c868706fa05ec4fc838307620ed44f289dd13b20fcc6714d9580ee015418f832102f9363e3d18d0b103621d44a989950bea129c6c74d9393ca364641b8a009b1f205c2c08d8d9b02175a6c5c6871b130c644014d87863e200a6a1c77d0fad31a64a9899518d2200a685c7a30b0221d46a18a0d1a16173c2e884891026361a685c953132a36046854d87977e27f2685c9e11a8628344a989951b0e0e5c68589d49b0f2784076835d1b0b10844f04d83815e0fa26adc10b19b1350e30e88750f4616044078d630ba203b46a1811113c20e441ae8d458826105466b89e49a87160403b899500f601644ea8d3913c2046c6048397015e186c2818489101e0794342856913d2129c4fe88030e6a1afc42f87d31a83104c22a4d3992a626546c04d0f8efe28023d1c05500b218f46a089f50136025c04a861d1a8628143d18d0f13e11e8e43a89f51a821e8c4188a0d12a6265402c857b101e174469c89fd1a6a120c6ad4d3990ea35044fa8d451412350c5028831141a15ec6b18489101e17444a989950d7e1df442f8d391b03045c0074d35902634d26bfc205066135f604d8095132a01ec25884ea9a87350c4fa4d7b864a200a6a2cd4513e935e6183874918e135de0aa89d49aeb) (ReplayFast.packedGroup 6 0x34ce2c28d329c5f1a2471746d58eda1b526d2c5e51b4906fe1cd81be9cab1dfc5f34df7878237da724c8151c912d8640a8b6097430c6c5d04d8b902a362a729c38b16ed2d6e0198b5a8207009c0814b598d162d62184c0910611033e00a80ce81a300540684209802e0822105c0170415041601381048203009c0804235805208d2119c029046508de0148236847300a411c449d80561272250c02b0941127e015849e88ef006423b4475803211d201dc013007500e600980388ad7024c2b5403d802600f2066c015019939463848ce8887b202421e42bb81320aea689c5e31a2530160108c0499631bfc6584c038042300a604c02f18112dd64098b748aef026c2bb44b1806612c2255c033095512be01984ae895b00cc256448580421212022c02d008915e604d85788ae7026c2b94575813615d2072c01d01c9039e00e80e681d30074074431181320c4218ac09906290c5e04c831683d3025c0f44041805a01020f5c09703d5010e016804296a700cc5a9411b805e046a08ec02f0239047e017811e848700c41214121805e0482240c021090103ae00e80ea8627026418941e7812e079a123c031048d09160188244890f008424344838042120a10dc01f0435085e00f82168433007c10c4215803e0852700c01d1c01393e28f8502981b00846064e4d8e1620b2725c20d05410aee15d83129c930c7c5b04e4783ca0e6c2284e4589fe184a721c4ff0e79390627f868b0f6a1cf271fc03f02b938f610e8e3b89121ba25d9c813176538e639986189c6f204c4014e35841e1aca719c32307d138c623d86b89c5f1d9439e851f0d6138b60e683e89c5702f40984e298ebe1d840334e2785360f9a446c88d00e9389616082a09c4714ac35b4e218ab61a0a70fc6bd06b538760eb86849c370b8416f835a9c33192c65e4e1783220cba70acc7d0fc1224e02989251125384e3a386b69c230d640984e0f843a3836076835e91db23b403a486f90de00225ebcbd707cd382e16b82d506b5382614e83e69c0f0fc4702c0bb065d23de4a088f69c071d245504e01815206640744dff807e054a6fec2a107cd37ee3be8df989121b8a6fbc03f0bd6056a6fac0f7143137ce15e83e69be30bac1f74def905e2a82584c56b161201d26f6c2bd0435173e3fc85ce9bd70c6c1f34de988c21a5a6f3c715105937961f88b3c99d320246744de3901220b26f0c1f504fd360e1918d829bab197c42f49b1936237526efc5811005376e2448dda9bbb30ec1bb4ddb8ab613926ecc8311535375e54d8831154d37564b7800e98b3374c62c885e9ba718fc2da4dd18c9616d26e7c47b0d61373603a888d1101372e3a387e09b931d1c39f4bc58ee22f126e3c0b71915371603a888d11b523f649e88fc9b87092c34a4b61847e0de221fc06300c21dea21ec1cf03a62d821bfc43f010610f21bbc37f0ff60dda5dbc815176d32fe18f880307ce0fb42178cbe9b8312ac2a385550fe936fe31d863900cd09be138826f09d936f632486831b7714d42d94db980c601942084db783a611026dac351069a06940734b5d96ba36ce01086b49b6310541ad4bb180622ec26d7c431183536ae00e80210b5135ae38186b89a8b0b142084c798af6176c2d34c35939a02225bcc1cf0bad2656402880f1565225e2818616911b24f444b486b957e179454546d592f62de4528428b803a00842d5412993f20a2c43a8b030f4627f42e3863113da16bc04d80950c3a162c435846108e227542f889e909ca13b424486d10daa1c0437c858d0b6e16cc4ec8a05024a04a43258a0d10be104c69a486b93fa171c3d1863113da026c04b80950c3a162c230847308e211ac4f4858d017622343258a0d10d613940aa84891b59223605d89e9024627f44c8809b012e0254045894f0b6616d433e867f091203b404f85350312139c0a9849f0e020e0c47f89d9128222344528053019a2266100888b87fa0cb2435c7a300f2015c4a98995101a218c5028d2d0d161ecc41e873d0c0a35aa145c5c70f4618c44f685af160627e44c8808b129e18746d585f102460a2c2c5846b0b1a1afc5b886c30b6e16cc16f8b43013e19341b8c0750202227449988b28517171c24487a30c622c0c2d7861d1b5617b42f889f913da026c04a858b08c211cc273858d05162834431861d0b8e2c0c3d186310b5e27b443a8a091b5617c42f6848913f2162c239809501361184273858d0516283405d849909361aec4c880990116253c502871910d616d432683710d82087444c8c7904fa07d434a875500a6222c49e889700ea0bfc3ef8679186931e64c8808b129e0ed41dd89e113ba030c57c4c35843a264404c80950116253c13e81f50d2a1d543ea8053111624f444b807505ba08c422a845313c20e741f88c7913b9226605d8991012e02540458953132a253c06580c113ba2be41dd89e102a6042400743718176264404c8097012a022c4a7877d0f1601d444c8941111a30d434287cf0fa61a540fa8d4500a6063c065845713ba0e0c1c8815304fa27841b883509a8b07d404c8097012a313c15983830722114c0a9827d13c2104c1ba885e986b022c4a7867903c6014c3aa83050fc121ae05d85c70932126c4c88097012a022c4a7861d01da16c404f81530cfe0e0c1da81dd13c22be46a2835a851702ec4fc84990936048c35d8991012e)))) (q (q (ReplayFast.packedGroup 6 0x205c7854f8d822205627c5c47d0b493e2605185b49f0f22dc6124f858a8216ca7b8c88d1ee22bd27c1c8070dd93e062398b169eff295c3c38a529efb29543c08a569ef707945084f79911a2bd478f858d0b1611cc2358c25018221ba7bbc6f917653dd61018f73911a2bd478f858d018e02fc7b8cc251e9a21ba7b7cf1f18313db634486b29ed7223457a889b10e6309478f8f4c971f03b45c74f698196030c612888f162222147b3c2231ecb00ec12a4f6387e6391a7b0c41514e13d7e19089769ebb20540888f5b8bc2129c2e94f5989523cca7abc08d012209627aac2d905be094a7a9c88d15ea309478f84730b213d46446889b15ea309478f8f4d10e63d3e061858c9e9b119c2c54ebf86ba386c75f81029e13205c7844f4b8186163a7a4c9e113aa344c4f84f478d161cfa7a2c4710d353d0e4bd87630eda260c3c089869e832b1c3c08ac49e7f177c2764f3d8fb21f5c17e8ea89e770fcc79cc1dd08a13cde1fd8f3581960cba799c00d00613cc649a87cd0f353cbe34487670d6d3cb601b84c49e571d4c2b387d69e53081434d4f2780a624743164f25819e229c44d4f238a9e393a75dc6251d753c863d086e29e3f18ac3148b149e3b0e841fc4f1b8de22ffa77ec6291df93c663ab8053125d2bbe40b8aee9e2f15a43c087d69e2b27ec4df8b169e2708146774f1183ca04d2787c9ad138a28a41dc8a709e1b12d433e4cef8d2e33bc1984f0b8af61774784c1110ba13c1e113822315ed3c161f9832e9e07223447a4f018bba169277fc6211dfb158c33e4efb83ea1ae277cc4611def1ad435882cb04293bd6183844e9de704441bd43f987f20804196423984b2095c0f682389de323f447a4eef860e26b2776cad50ad22a42775c90918493ba623b80cd115623ea773c46103ea2ffa772c38d06b53b8e1838399089d3b862aa84aa9dbf1d8c3584edd8d0e1bc440386e29db71acc35a87470eda11f456e8ed9952e3b5e1838c709dab1d3458a4ed38d0e1ac2768c7ff06f53b3e076837a9d9b229c4474ecb8a323092764c56909853b1e049808f0d0527d64fa800d12653b1623b800911f506160d880a3030a0592761c8331d8320e45604ebf9162226a75ec6291d7711cc2c54eb9949e19045264eb7874e0e745154eb59d6a0e541d08a449d6b28ac1c58a2c93930fcc4e44eb390663ac64188a789d5f3abc322864b15513abe55a864115813ab614c87409d5715242a984ea9d53159c2b08b169d4f03dc2dc4ea59d4a28b41d58a129d4b0e5c1ca8a0e9d4707340bf4ea180f601dc3384bc5978a019c74fc47f0d6d38a6714873c9d3b1d144da829e9d3701f4040866c9d3300cc01785d29d2f15242bb4e95944a36045074e938aa612c2748c1cd02f93a3e03d80770ce53a36349893e9b67007c6d94e8b8ad200dc2614e8994862b4c63a8a709d0f19ac2ab8671010607443e486d10ba53a162ab87c91d07020c339466f803e00741a8466b8cde02143354e81810201f43394e7f8fca1fa439e4e7d83a2047273dc1d1024139e610b83549cef02540224e759cea28b41c78a0e9ceb0e941c68a129ce7287407b8a649ce316a40d385a49cdf0c7472fc57f100521d643a862f1cbd39b608b837a9cbb0c7472e4e6b8dca1bb426987209cd30c94017803106ed399e031817c9ccb007c00e83549cc700cc01886ec9cc31cfc4d486b69cbf180431989b500cd397606d8e5b86a20d3c72cc2c9042d395e2be84fd0c0237b624185a493a317944e6c6fd105927261cc8ce2938b10541c6844e9383297c1908946937b17944dcc709105926d639e82c10e8926b60f283a508ad26a615e8214934b10541c68b2c9343080c34a400f930e003a4cec973134126664b1899c9327262c4cc4977931e264a4a4c9831291251e4b58946928b257c4a2494392ae250a4a0c97f128124fe4bd893e927b256c49e493992ce24e2499c977126502264a98088924b2544492402d803600b2011c94b004523ce00888f2929b007c6f642bb85c60aea022c01b0089010600d80408087006c021403b811a00ea01cc08d007100f6046803c8077009401d4039804a00e201ec025007902264a68088801b0034044400f9392003a4d0c9b5001d26764d2800e93332734007499393a2003a4a4c9c5001d251e4d6800e928b268400749439332003a4a0c9c1001d24fe4de800e927b267400749399352003a499c9b9001d24964c9800e80ff01fc007407d80fa003a019c033001d00c6018800e805b00b400740238046003a479c949001d0206040800e805f00bc007405391e6014a004c8f3001123c647988f0919323cc46448b591e622d2444c8f3111122ae47988aa917f23cc45f4075924a01d2486c925121924164928904912324cc448487d926621f243bc93310ed24564998914920724cc48148879266221a439c93910e5231649c88c4916324e445848a79272229a442c939110924ee4a0893a92572504495490b9282242a46ac94111a9230e4a088c2914b2504452489f927a227a469c93d11a5232e49e88ca915b24f4456483b928620ea49dc93f1075227e49d883a913b251c41d4895928a20ea03ac89f00e9224644e807480a72254029488f911e014a43ec89100a5002643e800890ef21dc004487390e600225a1c02716852be60148af89b8300cc6e04dc7816a371a5f0c58517c1) (ReplayFast.packedGroup 6 0x25bc00580c903ca219c007839b21ca25ac2b48b8ea1cf0cbc1f88cf110852e3e3fd880102622e3c34150e58016177c86a87090e2a25ec871cd7f127943861838252a1bf0c1c86bc22904a53e3600e801b1f194336611896a9cf70c1c4e24e659002016c010801d0036002c73d861d21ae43342d4884112de39944a28c1912ae43460ae81590386079a866c97310c2263c73d861d10ce002c00790cd19ca251c2f5894321a242f286ec75d0e79435e4b990d71cf5436e31890d9906224ca86bd0cd0c3a002c4338829104e003c86a8ce512d54356010801b00be3fce2748ff309d9434e4cc831912bd434618f8cbd12c5433e18d895ea19b192c865c861131d4326419898ea18f3d3c10381ff218b032c860c47308d62c3a73dc861131e25cc86089630c9632f44ab805b003a006c00588311266430c73d81531052055273dc8011cf604840e48614a18720040f381c121661852860c861217f263c18f90bd9066259a85dc54f0c3142e60e5843aa16f257c18d8938a16b20042ed8daaa167071c0f350b183ce054a857c2070d2942b61df90ab81c20d3a226c2fb05c23d5422681f521530fc41a950a78a8e12c2852c49909362bda851c40d081e019a850c63f0b650b6e1f482bf07dd07c616d81f10521427e68a83ed05da389284ec2110d65426e18387dea13341c4349509786ba422420f888ca12b0ecc4058b6506f2029c217811ca12710c41f34b0d83fe2c32790c68b1e4142460158b152115423e40786670f7a217a846c1c90235422e29f81bd15e942261ae82dd06bd421e24585b6a10b08fc1db8282a10702f419750818e1a41fe01f84e89d3b1ffc74e507d8742338a83dc7a10dc941e600e80210b5941de2e990758aa612b2839c555095941c623085a4a0df11fc6a6506d8126023426289e6a0d707bc1558292a0d303240995067818621ca832c39b181d418e2648482a0c30fc4196505f8a9a12aa82ec2051a3d416e2308c72a0b3009401489bb040a095282bc09301221f7a5cbc777172d41567ab820513ed414e23684bca0a31a243b1801f00421ada827c02b004e16da826c053122d3ca623987531e513ee63438fb8a0970fcc77a504993922ada823c8070dee20b2822c3030fc1011602290439066296a820c61d194140fe1d2903d83ca115281dc7550fb140e611186c09fbf1a2c3b186f31fbe1cfa81bc5a51f47147c2414b198de63e8a022c833008a2c62818c493097901165218045206140d63a987551e1f2214447404594860e641f9832d03ea0cbc05d886715ba0c1c41b8ad90ec61a243598825148628344e289ad08ae3c3c5388a2903ae202c0ae9011008940ce2b0856703ba105c58b4b199066290c58c903193922b2a817c67d036a1a12814c15f0c35388e3448e231fed2c6658c9028a05b159c28b87d6a05320cc56f88690eda30e40fa9029106e3b0c56c86351fed40a661c81f50eda0f3441b884315b236e47fbc6890d6e1acc7ddc70509013b6e27e8c5f8e861cf4177829e963320cc5218adf074221a41f98ce3159630e47fb863f1f7628a458c8f0b14e2105462f4b19a00e18fc1f983a1065e02ec61c81f50eda28344c78eaf0c62184c30a85ab1086147c0cd8067057e408c506898f0d122c643f28eda9f770fcc5218adf07420cbc05d8c39079a048c0f28e47135a0f2c209841504a229c409a80ed1f76205c7af837a9f77401c31f8eaf0c623eec2d5847d0be53fde4198a4315be3fdc7618a2907420fcc81485dd20573814809502987e60e845148587139e263455a8c39065e07dc05d8f932026179c54b9025019e228c5889027891616ca812c1e3032219fa7fbc3a107e6282c4e7898d19a2079461c832f0d0611444d680bd0a22105420b841904a23fdc09a88af15ea36f40825023906e2b62810c47d2035407e197847f203b02ec2d5501b8af617642d25019813e040a80bc6870e3d40562ee85a6a02715f431885a6a02317ac4dc500f8a321f5a806c51f0c31402e2b48a30a0131acc35b87090901401e2bd857d1d5d401623e85a8a007024c7545001900e202c5344fff82b2056c0cf81e69ffb1bf45d949cd8bd627327fdc73d1ff320f43094afb8bbe2bea4e8c80713a13fde1cf8c4507f22c527fac3f31dc53fce2a385749fe315a47964fef9d2218627f6c3f1065d3fae2f28f8a9fd331e47df8c0a9f8b3f143094fe78eb61ac27f2c8a7019d3f8e35b8fe193521d0a7efc9a90d653f763158fdb819616327ecc5670cf93f5e2c28fd58642200a680c8171a013f4e37786870eda1aca7e8c41b1ec53f3e2b48ce5031a1a0a7e6c5650e961f5a7e5c3f118f93f2601b84c09f8f3efc30c4fc5839a18627e1c6830a2219fa7e0c2410dd93efe0cc80a901c93ef601580251d9226aa7ddc57d0c620a2c2d285a71816184c05d8199015205f428f832f010a01dc1f885031602210a7dcc6f317653ede28584f49c2f1d8c42143fb87f6385a7dacf1f15e93ece0fb83309f631d8c35b4c4587f631127d7c21d0d893eb62ae848f09853eae28e85729f53277400689449f4f3c1c3604fa5824a19fa7d1c68717813e862bd85a89f3f068c0ae41b78222205c1bd40a3836e028c0b34f9d837206cc09a4f9b837a192457a4f9990fa246a729ce5312c13e5e76680ce9f2b22b40804f93813e16d27c8c55d0d053e3e23e86b89e17)) (q (ReplayFast.packedGroup 6 0x43dc4b78951002243f478f88af21e20d6c10e835d01da38ac3f3800f1296007400d801f05f2382c183895b0502444434181dd03ca2bd44ab810302aa16bc2d985ed09361c044bf5111a20a1874005910721ee25bc4a8801121fa3c7c878835d0fce003c4a581bb0cee2bd4228854307e231f43eb51058016441c87b896f21fa43c41ae80ed06b638ac3f3800f0ffe25444a58021003a006c008801f0d0a19f40eb81b503ca078c4ab81532222382c183844b12b60eec4a2832d03da3dc42a186490fae040c3a39105115d444600591070fce003c3ff895112960084008801f0fbe1f8470d85430e8e2bd4882c6b7162a1d4c4bd50fda1e2002c88387e7001e0c14882844ea1ef2004010801d001636ac2d586310c3a24cc342867d03ca190487b50f1866e002c3f3800f0ff620042098421131e217c3be91111fee43f430e90f0a223002c3f3800f1002008400e8569128e44444d88dab0b5618c42ec85e70c3a24cc4b98d3712854446210898f066e1fec209841d12a2252c20f800b0fce003c2b08af5082a24e418d894510be1df488387ff0042004400f91010fb21d1c35b897b0eaa3aa4887cf1f1fb5440600587e7001e25444a58011060a111479a8ea8a1fb10844c783370ff6104c42f877d00161f9c00787df1fee112430e91010d053fde3ef84490d090cde7fb910700161f9c00787ff0042007c87e87470d6e25ec3a48337129144361ed829e866f44241f88357220e002c3ff805b003a006c02f885721661cfc39e83db0a9e14044b383250cca197c20a833702423234885c15312ad44263ff805f1086215c39e854f0c021402883c00b171e0e444c950fd801618fc40090fd03c619fc30e862b21e143f600587e7001e440c02d90b30c7e38ac4a8894b002243f41828c710fc21584882844f08ae105433d89390636441c20f81e5128a24cc57a889b065e0cb445c88a5019e07ec0b288730bfa116c2c551078016251c028863f06ae38ac4a8894b003a006c00886650cbe25cc0908cbd0b6a16cc4ab80ff02aa2bd444d85e7114a23dc4b7858d0b16033422c832d10e607f423b510580160fd41fe90b6a1fb002c3f3800f220618fc882867d21fe43f44995105801618fc3f3800f12a2252c00885610ace400c61281dd212e19fc07f90ff133a197c499510385fe386c3ec50ff9002002c30e861f21e143f6005863f0fce003c40089511296004433286630cbe02244b982d10b6a16cc07f8ea90fae19f42a0861d15ea0a2c78f896e9c57002c86987e7001e38ac4cc8319128a0c7c4b38801004200741f99083065e255c06189b11b5616ac2f386310bba18744b589331aca25ca87cc7bf0111433e2b486849c57002c5c78993072220040058e2b01fa03bc4ce8957219e26c42ee8daaa19f002c71580ef12ae03f44ce809f01da1fec40087ff0042017c00f90bf131e16342c7861d0c3e24cc32f85d10bae184c2f0854d0a0625ac2388fb112f538ae715896f00160d7485f898f100243f487c85b5133a43fc30f89330cbe18540af8415014a24e406190cea1f30d7471590fd12de42fc4c790f922031fec209863f10be1df400587e7001e187c33a89330fae1d1c4218415169624e287fce2b12de43e41ae50fd92de187487ccf4f12be0c6c20a89669c57002c1ae8801004200746d585ab0c3a18c4499841512720c6c4a290f90c8226742ee894303ca38aa87cc00b19a216d487bc9570bba2672876c41300161f9c00787fb1296004431f81bd10be400c6a150db962a06ec57a50bf908a3fde3f38b8f10d1237e41789828fcf002c02d801d0036218c4c790d321b625bc87b90ed12f642fc4b1842106ba03b47fb87e711be03f404f80ef133a163c2c6895708e2187c4a389330bc2430c0aa47e790c6263c85f89630842434c1ad821d0ff61ffc00d801f044208bc4ad897f0df60a043f386e49fef43b44bd90db12de002c8698863131e2544008846b0b1620cc7fb893911ba0c6c78f90fb1289237e4a5801110e6237c7fb50bf90c642fa876c7ff0042007c8764ff7a1ee436c00590d310c6263c3e6805f003e20bc419894912721d747fb831b063e210c4bd894512c60fc4210835b065a113c103824b1c160c2287bd0db12de002c86987ff12a2252c0108011003e187441e86b712f643dc49c831b128a3d3c2c6858b019611cc23590f910e6223c87dc207111543e600587ff0042007c41e86b712f6436c4b7861d21a6162c238894710c6263c417894921ee24e418f896308420d6c10e87fb044208bc4ad897f0e2641ea87bc8632191436e0058863131e2004010801d21b616aa87ac99908360c7c49c50d380162e3c4c9839d0722434a879c29d0e7d43c614589b0a1df10841ad50ed8eda1ada872c5890661438e3d08f76a1ab078434250cd894e25fa85ec0ed1ccb075c0a94db38b6a25ca3d7c7b10f5e02225c7cb8f12be0c6c43090bd131d2e3e7328867171e255c2f190b5104e43546d9896aa16b016c00e801b1e8705740ac810f03cd36ce73290b512de002c2598b8f12ae178c3fd87ff1b6620b44bd83c1219a24f25c7c00b1cca42d44b780c9073621844c78867001e1ffc02f801f21ca25ac2b48b8f12f640243a38f430fad2e3e73290b512de002c433839b01922e3c414882521c643ae02e801b003e43a6141828705ca0c4a5c7ce65216a) (q (ReplayFast.packedGroup 6 0x1afc7a8800f03762f6a869c5dd21a5457640d85af17f2255c4b18385064e254400e801b00220d741ad845501da07740aa81530bc20f144b582491206000c0618f4f0b1e0cc43148471111e2314105490392a2252c0088103115e22cc78f8b15110e240c2b18efd08da3d3401c886f097e08bc29f84a0a2af258c407805b03ce2fe44ab83851296004400591550826107420f913b10be2104431877d21f2003c4a0832d065e337c8ab907912de3cd48ad87d90fbe0ad4801515b92a2252c0088449060a3aa47a8868322b314fc35f515792a2252c00885e10bba25ac4b785691e6a3fdc3ef8589060a12f42488f50a2ab16bc5fc895712c60e144a8801d003600441ae80ed02aa17744b7832d065e11442279151055a027c0ee8f1f115e040a8a9c861131545464b1838508a2077422785af17f2255c193801d003603b40aa81530bc617842ee83c512d625bc1248f4f020622bc196835b11860ab40f68b2f041543e63de90f8a277258c19b805d0016104c20a893907ce44ec42f514f8b0243628a6c48922972efc4a0514985d61cfa8a3cb7b0469451617a8442a2870a7421983eea2830e146264f3587fe3cd2843c94b00220d640f690868caf195c89fc48f0b6544f60eb8154987f0e1420a8c3ea2770bbc04487b9054144e64b185af070a0cdc00580ed024207241ae81cf082a44de1f48938a26b070c09051338dfe20b2843d08710dd44c630e828a9a4720c44c74bf980162fe44b1832702460f1c1c2801b003e0794691835b08aa087417c827d127a0c1c1278987026e03244d89113226224cc30e8cd10c8a44a6431898e9a47002c4b181e50842263c6918cd10d0a44a44d89113126619044ce857b1b561764431896b0ad2003a894cc191a47002c4b18415127210844c7841f083a104c1c2833712a2252c008805f0c3a44c44b79129181e187c314862b133a0fc41fe8933162a203c32f83e70b022bd4309885f0a66348a898c00b22260a2c499857b225625ca896c6491f212fe6005912d133a44c42ef896b225e25bc06481e50016219c412882921d62fe449e513192c6002c896899d225e25bc8988e4707fe0ff4430898f10ce003c40481e5226603b407991350cfe18fc32285d10b0224ca89ac95112960044005861f126616042e985d10aa618fc330808905a23aa43415131a262258a899c00b225a2674897896f019207944b18385026144c621090caa25f176c869512d92c6002c89489b1222624cc895c641197944a64b180f703ca0e14893c0c9026144961fe9090a24703246bf512184861b9288fc2430dd9447617582a0885310a4079835ca23711bc28884bca233008400f87070d71445e86c911380420074884c631220315f42d550f790fa239a876c6f517fd434e2bd8daaa193116c27950339202127a709c49b0d7d2e3e07f85b48fcf175c2ec84ac86df08a41ad833707060e1c1b2c66f12bd0cde00587e7001e1ffc010801f06ca0dbc4ad833712f61ad435b870d0e8e314c4b5433780162e3c4c9833713320c7c4b38319128a30e41f990d306ca1f9c0078801129600441038e1305fe40cc3eb8569128e42c422884192202400c4d88c451b56179c4ab50b192a2252c00881e303ba3aa2819c00b066e266418c8945171e264c18f89671872081c70987e7001e42c430e86910faa43dc2c5896e9c27002c19b89990632251418f896707e6434c1b287e7001e25444a5801108ae1f7c22781e320650dbe1b2800b066e266418c8945063e259c3f3800f0ffe008400f830713921f64709897a86cb434c005833713320c644a2831f12ce0fcc19790c900162e3c4c9833713320c7c4b38319128a30e41f9805d00b610443be90b10c3a1f9c00787fb0ffe252c0108011003e43b44ab836510be18fc41e90250cfa19fc35b910903ba25ec4c182070f0a400a1b2c00b066e26641b2836ea1db391c6688413217f18fc42f50b1a1a6444c4ab800b066e266485f898f216236cc876877d00160cdc4cc831f12ce0c644a28801051625bc79b87e7001e252c02e805b0022104442187470fae1f6417f83052006445620c8f3aa1db002c19b8999063e259c18c894510020a2c4b78f372226255c02e805b082231f4005833713320c7c4b38319128a1f9c0078b8f1326252c00890ed076a24f4183904b1e3a1f8420b8419200543b63fd805b003a006c1b781532166217a6d9c0ed022236ca1b7c00b066e266402d801d00360dba858d0bf131e002c19b8999063e259c18c894510020a2c4b78f372226255c3fd805d00b6007400d863f0822210c3a390ed0efa217c1b2836f88720dbc85850ed80160cdc4cc8319128a0c7c4b383f30fce003c3eb87d90cf20bfc18290ed08a1444e400828b12de002c5c78993066e266418c8945063e259c1d180c91e09444630e858c97871e345e1510788aa062c227510585fe386c3ef4dbb8a6e36ea87ec50f0a22162a878d0b708a206340c4858ca16f064c715c18f0b190cde87e800b220e43c41ae80ed06b60cdc3f3800f0ff620044a580111c5615a44a390c3216e400c07f80f3133a255c87fc5e10ba142de878800b220e078c22883f707fe42da861c21d00ba006c00f82d1044a08c4189895b12fe1c041404e2ba1e2002c88387e7001e441430e8e2b0fc23f2c2274e2b80b6441430e800b21fe24cc8618b8f220e) (ReplayFast.packedGroup 6 0xd741ad80fd043a457c8b281ed045e0cb44bf83f10e020a0443182bb062610cc1f3516592a2252c0088f510c9216cc8529163892a2f2c11a515f87fa0cb487cc2ad089d22761b78dc50bda12cc4b1838512e6002c4b78f352282240c49c89511296104c8ab80fd06b245742d9848921f2250424d8af510fe22e4485816511393ede19681f307fa0a5244ec5b30932126c422800b10c6003c360877f113a187c2fe8fb70b1543e6010801b00be002c406870109ce156c33e861f1266457c332866321f2022411e86eaa2bf203442f88630f7a15d28aec413066e0174005863f0c8216c449986c312fe203442f90f90f7e1ecc0bc82a107dd455e4b1838506de25cc79a914112a2252c008835f0b6a16dc3208f9b0c9222e444d8169120244b48a7858b08b22be424f514f92a2004433b8f1f07fa451e627832ca27f2544008832f22ae1632896c0c3014937164b1836f12e60e148a08bf912ae25444a585e712d6221c20e914f1b8a000c07e835f0b6a16dc3248493228e226a6e2c951129637147cd913f15e937162c38951129622948af912d1b8a45728afc1e3088e033c197515d914a161c4a8801100160134067832f07fa2c5488985631266433e3208682809b01341ff832f08ae06448678308a29f258c443841d06de25cc8a08bf912ae0c9c4a8894b003a006c12483c5229e3e6c57a848f225a42f42dc514f864e09241e2800b110e104c2c3896306de25cc1c288a522ba453c1ff832f22aa40928aec00b06de25cc8adc5b522ab19048a8d1131265453e4b1836f12e60e14005890312722fe44ab833700b6007400d80ed01fa054c06781e703820cbc89bc3f107d1221e4b1838517f2255c193805b003a006c1ae80ed17b6221c12483c502a642d60eb81e7038a349e0e08d2697b70ffc5d3c1e308a1221e1b7897312c60e141ae80fd06b6161c8a0895112960044005888707fa444c49986411dfe16cc58a888f091e122c57a822b10e5221e1b7897312c60e141ae80fd22822fe44a8894b065e221c227490392c60dbc4b98bf912ae0e144a8894b001610541f9890313622e9c2f3896b08a2078c0ee832d065e0d6c1ae844f013e092c443ce0b019e228c454888d110e00e47d6490392062e9e193805d00b60f3420883f312c610541b7897317f2255c1c2801d003611440eb913902a9240e4308963070a0fcc196836f12e610541ad81ed043a450479a858712a2252c00d80110016007c2f6844f05f20ab4705824b1ea2256c32482810b661c0424d894086df258c1b78967082a0fcc61f81d722a90dbe4b1800b17f2255c5d3836f21a625bc2f0896b0106021402d802100be007c5ed81cb039a07040bc89330c7a187c2c5847112f6240c210898f101e217c85a883f10c61adc35c86890d921f1285ac33700ba0f9c7d0ce170541240e5fc8957174e178c1b7810f21a625bc4b183851e9e0c9c00e801b02a60f141248f350bc225ac0d685af06ba240c1ad4bdb92c60e145fc895706de043c869896f00162e9c2f18f350bc225ac0d685af064e007400d8bdb0826074c21a81c506ba0d6c4c78153078a20c412489330b02185430e8f4f120745441fe890297b70dbc0418963066e01741f783e905420fc47d0842117b6263a7d0cbf912ae0dbc869896f12c60e1419780c3065a06b42d789510022349c1ae844f03ae040c15691511e3e22ba5edcbf912ae0dbc08790d312de258c1c2800b174e3cd42f0896b035a203c334885f10c607543be87b3001e075c4a085691a4e115c66f910522b52e9e5fc895706de043c0418963066e017402d801d0036002c0aa81d7216607140e08ba70baa12245ed898f10be1df461f893907de0a843d986bf1281349e4b18385066e002c2288c3f07e244da5edcbf912ae0dbc087800b00b6006c00e815521662e9c8a785d0974f2fe44ab836f021e006c00e8155038207140eb8963070a0cdc005880f131e10844198939174e0fa25e1c5dd1f410dbe5fc895700160dbc86989b086df258c5ed898f08422fe44ab8337001620c44178933129216045e188090bc6200c85a868b078225041b7893c97872f0c4b18bdb131e108402d81e70b5e2fe44ab8385064e007400d800b13263d3c2c680cb06ba0d6c8a880ed07fa05540a9915d0bc20f14225896b049219fc328890297872f6c4c789630842016c0f38bf912ae0e1400e801b1786349c0aa4bc392c62f6c4c7842100b6079c5fc8957070a0c9c4a8894b003a006c00885e30bc225ac1ae80ed02a60f145e1884f0ca219dc327845108aa0ff47058fb49787258c210838506b6087430e800b105e25242d7801b003e211c5e1915f03ba114422a868307e20be42b4884305021fa44c34bc38efa2f0c3cb898712fe204c34586fb0dc9457e4b183851c3610845fc89511296004475f8af501863c7c1fe832ea2af0ff478f513b90ce261a751c863130d2f6e0058bdb0cbe24cc333808900b63a8c19b88391272450c89d5153853a0fba89dc83513052f6e407805b03ce455c1f8913b22a60ffc1fe8bf912ae434c4b785af12c60e14193801d0036002c00f881b22ba0be4225835d06b603b410e815502a617841e2896b04920a048af89330b022f6a8b0cf0f0071457e30f8f4f0cfe191c4814bdb81da382c407833712a2252c008800b1006175c3658489095a25042998863045e))))) (q (q (q (ReplayFast.packedGroup 6 0x24f440d8311043a3ec42098c5a9f630c4419b8379070204441e54ecb8622104c417898f18b710c44b383f318b630e21b2c33707060e841b24953801620bc4a94d499a9216da4a9d051129122764c1877f0fb11b56005889d128a0e7436a489d86220cdc00e801f075e0d4236ac00b12a6250419b801d003e22741f88353128a0ff41f9905113061b54007877f0d820874005898312721a3c8438fb103da0cc41888337001620bc41a8eca9f63092418883571f62430e4668232a10f260c188833700ba0b44150882f2126263a7d8c21d001624e41248311066e230c105882f106a0cc4765c98f12662044218911306f225bc1da80c91285370e16e8dc29c9307b41964b0b961608ca6e1c2d5089d258e1d78378913b1b54828889d1305254e010801f21d92276005800f06220cdc41b882f106a24e44c78933086242d44089113128a25bc6078957076a0dec8758e4902221c344a089731caa25aa411c6891f611b563b6911886230cdc4a9801d003e0c444af913d130e208c4bd8353113a256c36a9118913b002c6e189412272258c44e8b2c9b87208c4bd913d130e008400f8d058dde2ffa411c00b227a261c89c8963113a0c444af801b003e453c227845105f245544a3882312e63414389915d050e08741dd90869a0b227489c800b229e11448aa8947104625cc2278dc3056225444a58011127a341417d896f21860774765889b111e192428985190cf93b2e0058963113a44e48a784511b86113c1589155128e455c4118973127a0bec682896f21863b2c188894b00222214453803b019a163c348846b04aa08844394ecba272258c44e89511296004407b81d9197a0d842db853f044222347658f709047208c00585e106dd455e89c89630016208c44e835d01de03f44ab85e11339430e44e913921e1370e0059155128e227489c914f089e0be489e898722ae08748ae8dc31279341686188230622257c19b801d003e179c682515d8036007c3898280a2ab45948ae887b22a945768a79165113a44e422782ad0d29455644e9139229e113c8b2915705aa114489e8951002245740c68b1511ba4554184896f04963d128b2c89d2272258c1ad895122ca1464008889d2272453c22782b108a2063458a88dd227a0b548aa830912de093c238867b0989459644e913912c6002c8a7844f05621144188895f066e007400f915722ba11bc28984c5049e256c1a883bb128604ac1ae515d8016453c8ab889d227211442278b2f22aa26c28abc963113a44e41ad515583c60b540ee8337003a007c188895f06a244f48618951129600446128b15111a23741848249049e0f248698fad12e5453e188914792be0cdc00e801f215144fe34285370ad544f689c8963113a0c444af801d0036007c89e83f1089e114417c830703ae07944ad89570776054c13e80ed043a0d8289ec31112be0cdc00e801f06a544e600589630622257c20a90b5127144963ea8456a187208c188895f066e007400f882906a142d619b801d003e2fe2843c9431a4f03dc1b048238622257c4b18337003a002c00f8823082a24e45fcc40706a5208e411889d8622257c19b83830cdd221e28c858a9047258c1ae80ed0622257c19b801d0036002c00f835307e211440eb815506df07944a143118622258c44e898f084242d2188c36f0622258c44e898f08422fe44ab838500b6007400d835d01da054c0eb8d2703cd0dbe1b78973113a263c325896308420e14193800b2186208c1e2884f06b620bc3be85b3110e252424486bd210e25fc13b91389047430c1b78973113a263c325896308422fe44ab83850016208c1e0882b127a0d6c114897f224a1df442751258dca1a2c46f50c3913a263c4b18421070a2e72188c963113a263c2108385173a44940e28bf912ae006c00e81cf02a6020c1b7897312c622744c784210c960e1402e800b21860c4413b884f06b616cc417877d0d7a12244a4897f22731a2c37350c3a24a07145fc8957003600740e781552186054a892c36f113a2fe44ab805b003a006c00581e70242110c0aa815305ce0bc4861d0871052221e4b58963113a263c210836f110d421e1b78973113a263c325896308422fe44ab8385064e006c005801f0bd60f1414087011282213c1ad86bd0b65221e44385ec9b8b0c1c481c5690fbd2276430800b06de25cc5fc8957003a006c44e8903136241e430e8dc502aa075c8aa867e9b8b22740058903136241e41b78973108244e2481c90312c60dbc4b98385113a42d46e289511296004479a90c306be16d42db91571f3644fc8a780c30b16421c23691250659430e1b789730016240c49c8963070a227485a84131b8a45045fc8957066e25444a5805b003a006c00880ed06b205548ae81d703ce07046de867f07d22bd41f891471e3d42d64b18bf912ae0e1402d801d00360d7407690b502a937164b18bf912ae0e1400e801b083a382c844845501da44f244ec96306de25cc1c28bf912ae0c9c6e2896f113a09241e290c322ca1074112835aa2cb258c1c2836f12e6226479a91410016240c49c89511296004457a8f511e3e2c5411090fd06b60d7c8ae867ca187007400d86491b7a42f42da489d86de37142f68963070a227420e835b10c6430a44ec95b12c60e141b78973001637144b78f350bda45044818939066e017400d801f113a) (ReplayFast.packedGroup 6 0x8400e801b0016007c337834b128a1fcc09f899d0f62251c44e8db30ade128c273489d9a9225bc1948311066e22741bd4db3862210bc21680888f630dd40058d4912de0d944bd83110036007c23886d512b60a0c11f828712820be45b1858f01920cac4ab912721d904fe33787f30016007c19b801d069625141ba8d4912de0c4400d813f12d61b544ad8283047e25042498bfc827f35247c6866f0fe60dd41888337027e12242db8bfd01da25fc1bd837d048212942178088827f16bc1888021003a006c27384e90ade17c409f815301da04346d98dd1011218fc4c787b1085a217a5fec311066e16dc36180ed17f942f610e82828fe735244b7800b0622205c4b98815128220444c7801f066e00741a5894506ea008400d864b217a16cc608861d0912251c42187eb09cd19be1ba800b06220cdc010801b003e0fc488587f71022205c40a866f131e25cc4a0894522521df43c889490eba1cfc1eb829d0c9637442d98c1101da12244a3837709ce09143f98286a2530d944bd832900160dd400d801f0d8208741419166a2170fc4894800b216a25146a4896f0652442c076889d22ad442e188833700b6007400d837b082610bc72381e722152276188800b01da044444e8942a19704340444375803e0cdc00e90b10652002c1b2897b1a9225bc4a5801106ea261c865895b0e261bec4b5894108e21a4c5b182b503fe163c06180c9019644e428985191e9a13145888881007144e64a8894b00222c54612888322332c4401c848d0981432e1b2897b0016081436a89470df2250434b84731ed311ac1b2897b040a25444a58011066222640648f688dab0d94611897a86eb0ca40058f8d06ca25ec18883370f9a0dd449e8719040a0c1c82e89c9102a094c4a48939043a1a2c1bc842f085a02243da86d486eb1f34194800b1f1a35244b7836506220cdc86589410e2e446489c80ed06ea0de44088817131e455e6e8897286eb0c44005821d04760dd43608bb90efa263c42f863f03a236cc04486671cf9446600587cd21962504188805d003a006c00f84131d9609f410e83731772263c218896707e6303c228895703ae37fa865c311066e017400d801f22313e367c690caa29b077458b4f8d8622202c00e801b1f1a25cc8a6895722ae04fc0a9916f81da37428a6cf8d12e6192c6a4896f0016219c007914f128a0ca406481e5183218ac34181310016453c4a2831110160ca419b80ed01ea0dec209914b83ca252c0088e4708aa0ff488bc2ff20053e360058f8d128607946a4896f229e25140648867001e008400d911722961a0c2ad8569128e177c27684e50dfa45328a5c3370622202c0058d4912de187c49985811006219c31f867500163e344a1800f06ca25ec8a585df104a25ac87584711e5a24f28a5c3111016002c41685cd09121b2c8a551178622202c194800b0cfe1a1431f86450ad224cc4a385810bbe17440768130a17b007400d864b1832374433f90bd12ad35260058d49222e263a6a4c8611a9145b62118425162d35260058d491286453c4a2832906220cdc010801d003607948b6916f12e6444c499864119a216cc341861d0912156c2d590790ff217cc1bd84e7082611447b183f11272210c21887e910d145be005914f128a0c4419b881706f6104c2bd83110016444c14589330c3a3344322898f1ec610c449c516d801635248ad899d0af6250c0f291131b560a2c49985d90c3a25ac33f916b8d0a19142b491699d46263a8adc0ed0016456a6a4c00b0622007400d8d4912fe20548ab85dd12e604fc0a980ed22b5459e671893ca2cb19042da413f86220cdc02d813f03ce07141bd515780b6007400d90d09a93016c00e801b21a2007400d85e70bba25ac4b984930d8608746a4831100b604fc0f381c506ed0ca60058383065226c48ab8993229e45761ce8944a2af0e0c005914f128a455c1cd8942a2af016c00e801b0bd243427c6c3110bc63e32876c311066e0dec07681111a9e25ca194c00b0706453c4a28329073224f2194d0ed13160e0c194886721d5455627f87a50e79453e19b866e86530d944bd800b07060cdc38a896b08e22d8c33789450652163a89ec3110036007c842c6ff210943b61c18337003a007c876513986220cdc1bb837b043a20445dc898ea24f0c4400e801b08260dcc73284528dab0c4440a833706fa1bb4076848909521b5288cc23f16c23b2c13e50ed873a42c61a8895ea0a3184c2ab873c9e371ee4331885e9d970b9c1894d6b8862217a4a9c437087202221b2c021003e0d944c58953130e1db46b5495380160d944c58953128241444c18021003e1f343bf8ecb0d721d1c85890eb1e3542c600f80211d961ae43a390511306002c1b2898b12a625043bf8311076e3c6e65a893c9d970d944c589530e161c244b5800b127a41444c189410efe37125ffc2f10489254e010801f1e3522760f291268dab16dc4b9436586ca25fc00f802117fe1bcc4b5800b0dde1a1c35b86d5127a002c3a38ed7001d0d9600586d5127a0d9440d8311066e008400e801b003e1aec4a9800f060e22743a386b70d721fdc344871f13061dfc3a687df0d7e1b042ad8489043a089c27290b107e20d4c4a28ecb06f20e040a283caa16342c422b489d80161b5449e8953001e0c1c828889c92a7254c8945087848a0e0262dc3270016)) (q (ReplayFast.packedGroup 6 0x391a44ec123064e00744bf813f062208fc1e588cf22750046005801113620cdc188801d12fe205434588030af6456c4b9405d930e1d743d0873c803f002c00889b1066e0c4400e897f102a048c34588030af6444c4998327027e0fc41f98939003e0f2c11f805d07020fa4393c1c9023901764a98310803f002c4d88337062200744bf88150d16200c2bd8973222624cc00f813e8037002c00889b1222624cc09f889d07e20fcc49c801b225e25cc00fc64103ca1c9a00dc00b024600444d89113064e0c4400e897f102a04fc19b805b079608fc0f2801b10d210c45da8381039205fa00dc311003a25fc11f8329066e017400d801f0df60a0417c830d08aa0a84609489d86ca25ec4c1800b02460c9c00e897f027e227400788cf07960d8c188801d12fe08fc00580111362205419483370036007c0f28e4708ae104c17c8381050203b48ad8701026a26744b584bb0af644c434248cf801644f4777893c913b219c0918327062200744bf813f0652006c00f83cb047e1bec14082f910e100861b28c9912f50046064836512f60ca414580c906ca25ec1948d7f06520324008401d80160c4409f801d075e25141da8943004225bc1b2897b06520924064828b00233cd42c7836512f62544008847308e22c54441886d807a2f3a145c3fd040e0cd2010c00b222624cc010896b051625cc3f9c4931a450a2e010896b0016444c499813f062200741da894303ca15ec898916b19a100860058021133a15ec2ec8daa8043002c8898933027e0c4400e83b5128607941d7894506520cdc010801b22b6459432080f519a216cc341861d0c4612242ad84e704ce1c4c145800f0ff2233c8a547af8cc2174236ac4ad0bad007600587f30daa26c42be8933027e0c4400e83b912861ebc4b981e50c8230446a489468e4f19fc30e882920f11b560058311027e00741dc89430766262a286c21d089b03b41c0401d8fe6002c49e87af12e62dc409f8329066e007400f844d0c821934499857d12de1b544a183cb03ca14341a985b107e204c409a89ad018e1c9a226c7f300161ebc4b98b71027e0ca4010801d003616cc60885b5091212644a380ed10da26c42be8933089a255c2f3907909ca055430e855b1c3911361b2897b001624f419b895112960074008812303ca334407a80f10796188c3108f070d8230042268b1690db002c3d789731822251c2d984890042006c2c386d5128617c40f28e2109c91fce3d78973001624f41b2897b0042006c43685870fe61b544a185f103ca22744a38d9f0b66376c3414d9f80160d944bd893d0f5e25cc43687f30daa250c44e89470b0e17c435d802100361904286848909ca13a43f787188fe721b4005893d027e0ca418883b3077225143f989429a9304fc010801b0b661a0c244855b09ca20ac2734d238c8216ca436c00b13621ebc4b9886d22a123b6476842a90db002c010801d0c8230444a38dab0bce250c4368cd08cab03d432a85b48dab0d944bd800b127a04fc19483110762251464c82050da93006180820304a51c9e1b2897b12a2252c008830105f609447c086968a1b1ebc4b9836512f6002c49e8b7112a2252c00885b70d861afc07a80f1044e3c1c57a846b08be242c349850d0e4e13da4c5c93d06521fcc4a2489d892611c47e447af8f5e0c44005893d027e0ca485a89451802262c1dc912f113a250a600c36512f6002c49e87af216a2514102813f0652206c64c83cb21a625bc36ac6970daa145c7b4489d92de1fce06483651afe25ea3d7c9671066263c194896717fa002c09f8311127a2274600895f0762250c35d865f0622205c005893d03ca26b422883070826261c3f987af10bd30064b38365139225ea5fec3f3228d22760058933113a20e44b3489d801624cc188889d12a710c4691489d8016016c35d87f302fe42d44a2800b127a04fc194836512f60c4419b8327040a22741dc912f128625bc06491370669227618888170d760cdc7d88df104891fce1888817066e020c08c90868f6304641c0466f85a209122a4c24505e645221bac55b05f21fd209fc337003a002c00f8375027e003c875893d0fe615244b587b1216115260058375027e003c875893d0fe60c4419b889d131e254c4b98549091216dc5fe80ed12fe0dec252866e8a93002c007830706ca25ec010801b00be139c2ad87e121361d1c3a4877d129215d4188805d010e15242a2885f0e8210c414f49538016003c18380210036017c4a984e709d2156c2f0909b0aea250c3be903f0a92256e209885e92a70c4419b800b0912128c253866f1282367c1bc489d80160dd409f800f21d624f43f98953091222745df90cd1339254e183836512f6008400d800b09ce156c3f0909b0e921df43c38949180225fa44ec00b06ea04fc00790eb127a1fcc188833709122efc2db897f01da12941bd8db311391fce18880210036002c4088817102a263c4b989410f0e2efc249909b0912251c1a5c55b09cd04fe02e805b027e453c20887f3027e259c005914f128a0fcc1b2897b1a9225bc1948311066e1ec44a3834b113a0dec1bc89c9065e256c064823b2196255a44ec9670016453c4a283f306ea3e344c9836512f60ca400d801f082641f44ad828705f2113a337c95306210d2e1ba800b0042006c2b784e70912128c252897317fa250209fc375066e) (q (ReplayFast.packedGroup 6 0x16aa7c6c00b01020dbc3b187770a0633645cb89870ff6200474c85a71f03066430c8e9a97fb002c4a3898706de1db4007876312921d1c3fd88010ffe00c40198bfd0b561aa437489411ed31dfc6294bfd80160dbc3b6800f103633645cb80df17fa17ca70ec00b130e0dbc3bb80810ec6140c4a488010c263da2609c00b0d1e20044c3836f19b2304c70e8b010ed2120c2d585a5001600bc3fd88010066175c40d80df0be5387600588010102252441a8933160a184a609c68f10021f344c3836f0e8e304c4a4843f1d1a20dc23089390b4a16ac18d8c5b8bce0392609c801130e0dbc3a39099001633641b78b0103061ccc4a28769005e1fec40080330bae26743e689870e8e00b40408023124a23cc2f389430aea0e8c69785ab09ce02ec0cc805b00360cc430a8205040e24cc49e864122ca1c042d980f1128212648528b110f163cac6124987907a0dbe00587fb100200bc0198c5b001e304c30e836f133a175c5b3863f19ca251a1b7c00b18b6003c60980810c7215d431889330c3a00bc019802d0c82339433f894703ae261c1b78d9f8bce05526a4c00b0ff620046a44c139b3e24cc70e88611825387600589931086200470e85ab00fe39a43ff80811b3e3a8c3a189491ed320d44994ea38a3e1402734c2bf221936ce16283129b3f002c03e88431b66316c3fd88010ffe00bc0198cd91b3e21845c0885710b6264c7318e1d0b56169c7518e692146103c28f8fee9d47002c400840907ba102c30c851f00cd39a6005899307e225141ce832d03ea00c401683251b7239a475189430be60f2c0f284db08ae0be41404ea38ffe179c1da84830e3e1aca70ec3f101760cfc4a28df1873a0cba6cfc00b0ff6200403e808110d219cc6a4c5db1d31316e00587fb00fa00bc019808118b6210c431886707e225dc4c98d491b3e36cc3398b911286376e1d48c8c9b67200430a8b4b1b57066c0be4d9fa1b225da6a4c42121e9316e318893310c6304e4188976854b0a941674bfd80161fec400802f0066175c5c88b670c7e250c64b8946931f21742eb4987834e18f42d1859f09c9260e15e829e92ff002c4c3496f8b1a26c246fc38b06591cce399800b130625bc4c98cd91602103c4c788de92971a2c3d986ec91bf002c4c18763127e1d740078cd91602060c3a38023124a23cc46f899912961f5c3ec8f2b0ac20bfc1828c2512fe425a46fc00b006200bc4088b8907020df449e841307620c1c81f89428e67002c3ae800f006200cc4bb88df13321ccc3be878712822c3634588150dd9263e1c183a9069e03744a147338e6625da46fc00b12ee3364580807d00fe0d5c221883311be24e24a5c00b130625bc4c9875d001e1d8c49f8cd916021d1c4a5800b07221df42078183006200cc011892511e6262c4a086950f1207d41a980bb01ba038c4a189b103ca313c3c5813101e63d4a4c5c68b101a1bb24a5c75d001e25dc4a589569307002c4b7899319b22c043ae800f0ed21d1c18d8939130620cc4bb49878efa1e1c73189409307002c18c8999063624e43fd87ff00fa01fc040843b082a0e44881835b06ba25fc3be8e9d1cc6217c28089410c7e197c35e85b3133925fe0058183005e00b401188f30fae1f6465a8569060a24f44a3900301e603fc4a1899d077603742f0815892df21844b7497b869e0d4c1de821692df002c017803116ca266466c8b01081e1d7403e807f12ee110c210896f12f60d3c0cc8ba112ad25ee00783bf077a250c49e8973860e40fa4b7c9770636255a4b5c68b12cf204c37647338016336441989390636101c4a987630ed62c044b3884f106218fc499817307da1ccc58e861692cf002c203831b006200bc2098421174226640cc837706a6257e1d7821692af20cc49c4953905e25224a8c659084a213a4a5c00b12ee01f4018803300fe33643be87870f0225044a4868b0dda2c0440a844311bf2e8441881731265233e325867c913b11cc2358b0c86cb18c42be83379086381c2d543298d161e84373431196e2126427b845e8113008400f805f011104fe2db853f0b69007e34a89a1003d02267838af504a60ac458a405f844e3d54360405b81ea16d40da81308043080c00fc1f9161d00761d18c0e803707fc198401181ee04c2005c01b131e237c005836512f60c4409f801112ae0ec44a283b5127a08141dc8993187224e400e897f102a1a2c00f836b1b661ed437686e5094a153486e8720803f002c1b2897b062204fc0088957076225141da893d040a0ee44c98c39127200744bf801f00421d1c720805d00b6022202ec68b0f6e43ca02dc3110022255c0058329027e0ee44c9836512f60ed449e83b1128a081461c8939066e05e483083e8803f002c1b2897b062204fc0088957076225141da893d040a0ee44c98329187224e400e897f0d16205419b805b00be007c1f4817f010a04342808381043a094c183805c803f002c188813f0022255c194836512f60ed449e83b1128a0814830401b9d46002c1b2897b062204fc0088957076225141da893d040a0ee44c98329187224e4218801d12fe205419b830720ba094c4a4821d18b61a2c3d986ed070225cc42f848901da18fc2dc401183ca04fc188801112be42d44b38bfd0652002c1d7893d08a2115c20d830722d1004600d8311003a25fc40a8337003e004444e83810826) (ReplayFast.packedGroup 6 0x7d48c78fa91aee27b459c807900ee01ec80991889aef025c04a858f017603246bb518f8d6201642408cd90afe036c2d390130f452b8604b809515c146360ae815b014e0482375c7f70dd5462e30e8d60a30f20544014fa78c9616d42cd8fa72316461a669c3830756334a8c5c0ed13fa1c044ec864b13f2026c04b8095231627540aa918d08c22c1c272518d817601e403b807b0b1e27b40708ccf1f51462e4fe864b13f2026c04a805901ee278458384e5090e20544178a010d161c044ec846119b21a5c1028e6f13b9461e325809b012a2c1c2755071814e33627d3c59b13fa026c04a86f309d6122432585b29afb18742c54ae18706056c60e89d48b37264404d80950116253c325859b182227a457089ed0b6a16cc2448499093634c427584610e1a1c142c789d9140a3e4c3c3884f03723e9a2cdc1290b352b8635d85af1afa1c1423e8a051a622efa2cdc64b13f2206c57089d5231a41c404b8095214630442da8d3113d203b42cd8d9ea0e341c434b91870d7621142d7820513b216cc24989e91afa1c4c4344ae193f221142d7807700f619cc8c6918b15c2118469885b295c3048c03c807700f61a4c3a3883113ea015c02c884318162b842038fbea31b01642d984871a61462e2d3807900ee01ec2be9189906227d28c3c9dd230b03842d35183896213aa6f5c4071bd53d961af80fd01ee0d6c0dc86c10926386c852888d03f222047b2518186fa2ffc1bd517b86a20d340d2917aa2ff0c6c1a6917d88061014033517b859a019a8bcc87f126d45de1918998a2eb1bfc5c251738ff60fa41f781a9057e019a8b8c3bd077e01028b4c57b22d145ae2c2866102ee18528b4c5db0b49459e2c28998a2b714bc0d48066a2af0c6c85551518b561abc1a9514f8df6452e11e86e4a29327840068998a28f34645ba81d1023544f600c80170d3544ee40a80330dc544e606d80e302fd42ee2be90bb181544de0598e7ca26327540068942a25f0e141ad51298ace18a4467512783c618ac33f511390021fe41bc837d039e0472886c4ed214e13a2885c1a501c943d63bf8a54a1e72ac47fa8a76a1db28ac5298a45134a291a875cb2d1559436626d8c0490570a04415827ca1a71a3c09483a903ca43366508450a197114422b82d7218f0c1458b50b188c216bc0f281230b0e206c4c8808b00f201dc4a7807b0b56169405d85f3026204dc25980f501e242c44fa86410b6636f466890b50a2a188c23a88f511f623f4444849f011200f2858c4610b4a16ac0f280bb026203c42d7881b024617cc25985871322253c858863f19a2145485a847511ea2c4400d89dd01b6336285ac4590b6542c660585ab01523362851c07900ee01ec2be85b30c8227d2830c4610b0e418405d90878b5641e62bf8cd8a0c311640f28991129e04c409b85b101e212dc668851508ea23d447d8b11111207e401e4fef88c215ec2d580bb026e406c25b89e89f931d1c3e88fb790860fc422b4f27870609242598c1313aa17841da89f11e4e27827d8c68f064e026404a80571f623edc4fe86c3043a086c1404fb7870620344318a051a5a1a2c3d98bb30dca2edc4f8821d13c20d6c20990a110bd3ec62448fb113fa20344318a051a5a1a2c3d986e29f63025404d848909ce118434781290706026402c86930d2e1d1c0fa828110c6087450286c10fa2121c42185e707e221c44ea400b8016428a5cbc00b172d3d660058f589e67002c7994bc580162f1203fc00b00fd3a060058e809c53002c7144875801621d203ec00b00f900be005802e8103002c0404031801600c2019c00b0065398e0058e629d33002c74c4dbf801636fa6dac00b1b692ebe0058bae963b002c58e4b5180162d425afc00b16bd2c8e0058b2280cf002c0334b0180162c02793d1411322022c4a787010e2627f45028b711a5a1c8c79384991aa6107420a8af511aa24ec30f91650b163d3c1ac87eb1f6e4292793cb7122822644045894f0d7e16dc361878b06b208bc8af8f789827022c4a78bfd8192079414581371ede220c01e4987835206741f547eba18e16321b7c00b17fa24fc0198c13130e0dbc3a3802d1a5e139c29487ea9c3b124c5df49878016261c400836f17fa3a6c2d58031182624fc3a3807f005a1a540fa8e1d00c2038c4a28c99127a0a043f683129c3b002c01880330ff61ffc60986e91282251c1b7874719b22ebc580800f1ed22522609ce1d104a304a74dc52d0905304e0058bfd06de1d1c3fd87ff006200bc01987e9001e304c4ce8b67128e1c5c2b48d430dd9304e0058e1d13262ff449f836f0fd2003c609863f130e1d1c2c387fb10021ffc49288f30b5e3a6c74085f710ae398c38b86950bce136c34989430b56079466883a90176313c09885151e4e03dc0c18999063203927c6c00f06c6252270ec36f1002261c2d28bfd08c233c449f47eb80160dbc04087eb0ae92ff6005898706de1fec40087ff006200cc04087630eee140c5fe89931a923fac4ce89471c3a16947c686a90c261ba449987f312813876005898710022ff44c98feb128e35244ce836f0ec625243b6800f19b22e5c3bc87fb0ffe00c4019807f005a38742d586a90dd23e0672a89409c3b1ffc2d080e31052209418982851ded2ff6005808106de1d8c3bb850319b22e5c4c387fb100200bc0198e1d1f1a2ff45b3847d1f02)))) (q (q (ReplayFast.packedGroup 6 0x210c61783f1140a1dfc70791a3141a276435f86c10cbe1c34244821d13ea27a413e861f0ad21234248838313da1a0c8d28b9119f90d1e3438689234e465450291ab13e2026c04a83470c7e339466889e913aa17845b984ed168e27b21a3d1ab13e21a1c4fe86891402469c8ca8a050efe1ff43fb834716d217321a3c6870d12469c8ca8a052356171c1a38a0d0fee357c42f841313e227f4500877f138a282466c809b012a01ec8cf89d50752079434284510d7e15a41f8848913d2210c35184e6a3571a1c03d85af09621a248d39195140a27f4500809b012a39544f484e708c211f48d4c58b13d9465604d809900f201ec8ca51a7a34e2814617c689185d469e34389fd19b202743448a010d1e26444a7877f0d7e469c2e387a31caa126431889e913da162c386902d08ee276447a90391621469e34389fd0d1228043bf86c1043a1afc24486a10d3a33643fe87f70132025442183f12346276413e870d070627a4249848d092227c48d285d70c7e33928d2c09d0116253c085811713aa278457c841f03b211428d1c69d10860fc434389fd138a28243448a010efe1b0410e86bf19b202743ff87f71322022c4a78b4d2072089c4f08307074e115c22781b3082642941c0811713e14656431876d232946860bd83eca33f1ff43fb85e102161b528cec68b0ffa1fdc3f3519b8ffa1fdc4c8808b129e1afc36084890bae27c42498653093227a402d87131e0e27628cbc7fd1669464606a85f2a09b0624826856a9b43244c2b54b1f906a27d24e2cb1f138a27e266dc70f19b531ee04d80990eba1fd258fcb1f18c12c9639a8612963f2c7c4f88b0310c228343258e0e963f465c2ef89e9163e27f43458a010e92368258fd1970bbe27a459289dd23222c0c3a3884310c2101c58f4b258d1e465c04c809500ae0c9c696868b2336086c5928697040a27644148c7aa33727c44fe919b13d22efe2498861177e28328cdc68f232e17944128cdaa3330fc419a51979606219c5028861141a463c70751958f961fd28c9c6710ba136866298da119f14646629878719f1383e6d0882f140220cc70789e4a31f1ff43fb807900ee01ec31f864b13e21744322918993ea18540578cd89c1f33643ff87fd00f201dc03d884f1062104c4fa817b1b46186269ac421109d30563fe8c1499a705ec30c4c73848e0a024e2c861141a0d1e3448c328473334c4ec821f141a218c5028307103616bc1ab859b078a0d1c1c1844f138a104c4f284070636335c11c434786ae334c639834713c932e62be880298e716bc1ab859b0706206c66983c507e2276404b8095082a0d740768155017633fc19d89ed222208e21a3c5af0b36087c506881b078a0fc44ec831b068e08e610f8a0d0136025402b805910c6281442183070e8e31c44f484eb09da122411c877b090e428c593423988c208e435789ed18e60d4a1a3c31b101a04a4343880319ae20f465c83470d65334e10f8a0d00f601e403b85af06ae166c1dd8fa907062b844318a0507e627941ff83fd07e24504406805700b234d470787470ef61a2c6694e0f8252210a69ac863140a0fc41c1880d0d0e334c3a386b31086096c66b88590dc9334e4c8894f2206400c3eb87e10efa111459ccb9d0dc92b8604c8097012a237c19781f501760a0470781548b37025c04a80772319144604c8095047e0ed414242398de62dca10fcfa713d2087c3259026843f049c6e880ed0b3627f428886f513b2334c57086ef140a3e9c4f48991012e0254045807900ee253c03d8d350176027c0aa89d501ea00dc32b8b3916f646244398fa9043e0314064888d047227b4181918b0b5a309423085651e593ece83c880296733e9c4f4859b13fa049c28886ef140a374407686f513b2334c69a864b0cae025404b80bb02aa275401b80f5013e2644045889b043e2ce269ac64b024e3744076859b13fa144437a89d919a62b843778a051f4e27a44c88097012a01e403b8055129e01ec4178a011a6a46247d48fb310e60274078832f13aa20c41f8815513ea03a43188e16a3132dec4f080ed1322253c6f689d501e200dc439821f060e08e269acfa713d2166c4fe81270a221bbc50286571ba203b437a89d919a62b844f08991011634d459c8fb313ba37b44ea80f5006e226c10fc2fd043e095a6f6c097012a0ec40ad4d359322022c07d889b0f1e108c4274b399ba203b42cd89fd024e144437a89d919a626444a7886f115e2ce2669c097012a334a59ccfa713d2166c4fe81270a221bbc502865715c21bd44ec8dd11322022c59c80f5006e226c3c782fd109e0b7412b4b39820206e40d88d3495c3166c4fe81270a221bbc50286f513b237447d389e91322022c4a780ff01fa2b8432590270cae2ce457b4ae1872a2b8259cc4270f1e213a570c22121dd14466e88fa713d227e4094851101da025c04a84710b1e35dc05d89dd02aa275407b89e1063220cc5b189e503ea2fe2093c59b13fa049c3458c32824f3e9c4f4859b13fa37440768ae1167227e4094864b024e14464f6807900ee01ec02c883113ea15f46f6448b87be210a093c0ed1322025c04a808b129e11c42d9858b0b1e122424580bb03223e4c0aa89d501ee049c4f084c5102a1444374821d047e2764010825496732ce43b18c3296733e9c2cd89fd1ba203b4570807900ee01ec35886b308c2) (ReplayFast.packedGroup 6 0x1ff43fb89910116253c6af86bf091214fc24e85cd120e24042f0888913aa359c44d822d044e002401e80bf03ca04ba6b3c3470252210c1f889c5141206f40da83a908a1357e16f8d5f037a06d46b386511419359e1a381290e8e210c1f88863140a1f442294d5f8a861df41a381290e8e210c1f8863f0b5e0d944f687f71322025c04a808b15ea22444918f75231e283432d886310be187c50284130b1a1f446af844f0176359a7bac34702521d1c42183f1138a28242f089d51abe28144318a0d109a376a6afc36513da0d1c4fc808b129e1f3c3aa8f1f21aa2c5261ec34713f20d944f6863f00b616bc35d87fd0fee2644045807b01da06ec2e885d7091212b426986bf0d8617842a182df13aa226c4588d5f0d2e11ac61e81051d43027466c4d5f843a0d944f6834713f2264404c80950116253c0fa81ed05023dd44ec405b868e27e41b289ed1322022c4a789f116e2016c4f48b63166611c42498c11056a162c2c786bf0d8616dc88d819105be436a02dc07b0d7612c41a3836513e2016424381290ffa026c04a807900ee139c272805b01da16d431f9165231133f6057861497731aec3fb8079043a1b0412282470efa1c4c1b98a0510be2ee4506405b938a282404b809500b60e0c66c83a9073a275475089dc80b70d1c4fc836513da27c4094808b129e016c67e874710860fc46af89dd080e27948ca90f1089e0ac4873858b0d2e14640b0888f00a61c8c462892f0eae325418386c103da0822873ccfd068e04a43a3884307e20d944f6840713ca465422782b121e2439a8cac7ff0fee104c20a838113c1439e1b289ed068e27e423981290e8e210c20389e5138a1aec04b80950116253c029892f106e1d5c3e68cd90e3217c41dd8ea181a6054a6afc34702521d1c42183f11abe0cb26cec2b1089d357e1a389f906ca27b44c8808b129e058434882b503fe1c8c2c5858f0a32032c061888f184a21cc484861f062133f61a389f906ca27b43ff87f71322022c03c8077129e01ec349869508e611ac66c809d1abe0e044f08cfd1a8f351c7d44cfd868e27e466c809d03ea27141b289ed0d762644045894f19fa276438c802110c636748784d5f868e27e466c809d03ea0d944f6846b08e62644045894f0826357c4ee8cfd13b243c40104cfd8132025467e827c9abf0d944f6834713f22644045894f1a8f1fac44e85891a07064c1974cfd86ca27141dd85f080b70d1c4fc836513da2dc435d81290ffe1fdc4c8808b00f2253c10e86c1048a091c389825f04ce28141bd878b08263364878809d192a1a5402d8693113a0d444ee405b813a0d1c4fc836513da43c43ff89910116253c05d858d0b1e145444e89dd01a60d344ea83f100b6431c2274c958e8e1f44436c84307e2113a1b2c9c514120d1c4fc81290ffa01e403b807b06ca118443685a70176336406a80db13aa3ea41d190e6990f0e04133837a964b0874140486d868e0d9423089f910da058434b486d80b20d1c1b284830bb227c426d846113f204a43fe809b013201e403b807b0d261d1c4368a0d0ce6192c7078831140a27d459287f490db0d1c09489f9138a282434589fd06ca1184349874710860fc434b81f500b2120c2f389d509b6026404a8863140a0ea40f28fc908ae1b04183821d183d0d961a3812913f21ff404d809500f6169464a868b10da0d94273901b09610d961b2834702521ff42d589f90b4a325466c80d513aa271403d80a713d217cc8ce863f1d42218c64b8a0490db01dc03c807b06ca27d41a381290ffa16ac4fc85a5192a336406d8fa901aa27544e28a09074602ec34589fd0036029c04e89910116253c643919d13e217cc02d8641096616cc852849916222204436886323361e64506486d868e271438c824910d9321e1b2834713f204a43fe85a5192a1a2c4e2807700f63a84336886320361c5a1b2c34702521ff42d589f90b4a325466c80d513aa2714504807b00f201dc06d8fa9074602a430c873106c930be31887a28d4b026c04a847d09cd0d1e02c807b0d12140c500868713fa1ff404d809500f201dc1a3861d0d4a184c4fa8c2f232a281464389f1096239544f484e708fa187c4f64c878d0e27f43448a01185e4654502877f00ee01e403d87fd00b2140c1a3861d0d4a184c4fa89c51412026c04a861f13da340c64388430d7e1d1c35184890fae139c2b489e8985f1a941a3861d0d0e27f466c868914021ff43fb8099012a1a743508843185e0fc4502877f2346276435f86c10e1a122410e89e904fa39542468491070627c48d285d68d4b0d1c30e868914021a1c4fe86a513e233f46178a05234639544ec870d13d133f6343807b0d4a12c44f8863f068e18744e289fd00b21a242818cd914021ff404d8097012a022c03b805700aa253c8ca8a050efe39544f484e709d611f435188430cda17c42d986190932126c05480af02f61b042da815308222d0c1d889e08d4b18fc1a3861d138a282434389fd0d12280404c809500f201dc03d8cfd232a28143bf8e0f141a197c4fa861f13da340c360821d190e210c3a386a50fb20a046a34c878d0e27f43448a01232a28143bf86c1043a0d1c30e83f1190e276484d83070cf6115a643c7fd01320254142828103ea1a9c64385aa99fb18fc1a3861d0d0e27f466c868914021fdc04c809500f201dc03d869d0d42)) (q (ReplayFast.packedGroup 6 0x5ec14f5189803e204c37d86e5043a43ba873c5831005436e4f084211f0b01e403b868f00f6213c41988310c7e192c4f289f5025227c42c080be8b372784210859b1f0a436c504880913e2192c42750db8f9a431e422881b10d13e163fc88450d1e01e403b807b0f0e27f409488130ce620c441989f5017e27922cdc7cd108a166c4344f758e8e1d245008ced8e7e210c203829e8b37166c00f807900ee01ec419883113ca27d42c08cec8b3727844f8864b0b3632f44ea459b93e2278421083c10b3617ac4f4864b003e213c60885b30efa27f424486ff0dc53076123827c982f305c60e4ea181760cbc07089dc9b0f205c6c34e0f812e025402a815d02b6029c0744db587220d826cdc6f513b1359e4c8808b129e357e17f90c69a570c143ec4cfb812e0254698858d0b6e02ec076815499e72d942214cd5803e01643be878114021cfc4d49008992303d432c85b4991f150c7c24b358b0a2cd25f8c037074a2fc262bc01f0c2a200c18d8d9a987b20042c180e706a530c629b85430fad30562038cfa971700f409b4aed8dea2bb2570c30708ad27161a18b5c86cb1bb437182670e410d1e692850082c303244ea40bf9a56185202dc39119aa0ea45c5401f803e27f43458a0118620d944f6834713f2016c4f4801f13fa1a2c6158a0080b7016c00f89fd00b20d1c1b284870136025427686cb09c9016e02c807b003e27f43458503068e04a402d8c15017e318a02dc05b13aa0d1c00f89fd0d162b844fc816106ca27b43fe87f7138a3d6c5b189e8938b27141a3801f13fa02fc502805906ca121c04d809513e217b437c8bb9995a16ca570ccd901da042c2da89f0817f007c4fe868b068e34b44fc405b803e27f43458059068e0d9424389f9138a026c04a81230be217d425384e70df234b4502401f868e04a44e28a09017e2ee4506801f0e8e210c43183f1140a016c4ea81e50752303a02dcae106ca27b45dc8a0d10c6281466c80bf00b61aec03c807700f617848cf89e90cbe30f46724c0fa24a1a0a00fc34713f22714504836513da2b8405f805b1322022c4a7869316661a54239846b13d217844ea8cd9013a449c0f283a919a2007c6278589111e04dc442803c97730d1c09489f9138a28241b289ed15c202fc707805b1322022c4a79127177227a42f089d503ca0ea46688629181e1a4c34a846b0b12313c09b888f19b2221404e801f0079303e4e28a0915c2016c1a3812906ca27b405f8e0f224e2ee44f485e113aa0ea403c807700f61d1c42183f1192227942038c0f1f512ee61a389f906ca27b457080bf0116253c5b18b331dfa058415a87231e312b865dc805b068e27e44e28a090d760d944f681290ffa1fdc03c807700f6315c4f484ad16c62ccc2e981f50e8e03b442183f1191e04444f08cf31f520e2c10289d906ba2b8438b8421189133ce4e28a09080e279420a8cf2991f0fc44e28a0906ca27b405f805b0ffe01e403b807b13aa00744ee84071a8e27941c18c8f19a2283430f865f13e9351e1a880a71b69315e4e28a0906ca0d1c4fc8bb900b6016424381290ffe1fdc04d8099012a13b427284890b961afc361821d18ae210c1f88d4713aa357c1be89e1072e08a44ec827d0e2607d4502869511be1f444ee83f1080e279420a844e9abf27541f889c50ffe1fdc1c181e508a2104c8ca838113ca101c1e34d4787e2025c04a807900ee01ec0ad8155070602ec1a2832f1f51315e1a389f906ca27b402c84870136025427284890d861afc5dc805b0b9613b44c88097011601e403b894f00f61d1c349869518ae27540ad81550706336404e80d31a8d315e259834713f227141b289ed0e8e1a540f681f50d2611ac16f821d0d76264404c80950116253c3468cd90eba0274502871910de1e24124827d1106233457a8383007a08cc07981db02692ee602d87fd0fee17445dc87f700b61ff46ad85d0977327545dc8cd8987b187c4fa4bb9868e04a41b289ed017e1ff403c807700f602bc30a89f5025f187c66840bf8c7e016c35d87fd0fee01ec05f84ad0b9a016c35d8365138a01ec2fa919f19b102fe61e834713f20d944f6863f00b6016424387fd0fee026c04c8095096602fc0fa812f0d2611ac6af8ea11ace07e40f68cd913b21b0c24484e70bae2ee408b827d18ae2782750c5430efa0d944f6834713f211ac31f805b138a1aec02c848702521ff43fb809b01320254045807900ee253c03d84ed09ca463c2e88489141a2ee4361885f10c61c6413e836d13c210ec66c9197013a27d43238af89acf12cc6af85430c7e016c2d7834713f204a43fe8991011601e403b894f00f617840b089d519b20274437887311fe127436182df1136191c6b389f50e62184a6afc05b0b5e26444a786bf0d8214fc24e81ed11fe221e750886e825f02fc1b289ed0c7e016c3fe87f71322022c4a78747056a04bc35f86c1091214fc0f685d70b9a17844ea8d6719b2045c4f082311ee504be1a380bf13f21a441b289ed110e150c05f834713f21a443a3836513da18fc02d85af0ffa1fdc4c8808b1abe1b0c24485cd0bc23dd44ea891f1ace2bd43cc858b0c3e196a05fc4b3068e27e41b289ed0c7e016c2d787fd0fee1a5c34a847308d602fc36186c1091214fc24e85cd1eea23fa05fc34713f21a543a3836513da1a5c2358473096630f431f805b0b5e) (q (ReplayFast.packedGroup 6 0x397c5044237982e27a411b803700b628341d4821d101a079409a80ed17960e042098455060e30b25e5c07900ee01ec18c831f1f5227244f2423796fa08da475cbcb046508de03d807900ee27646588fa900b628341d48c1713d20d5c10e880d0d762644045894f03ca336c1c080ed026a06fc67a82dd046e233446888cb16f6236c4758ea7037a10ac03a83f31872150c29f853708ae313c25e8309205a2c52753c08b129e1a0c7e184bb111e081c34b4cf580b6283466d81e5024601dc02a8f6308a227941f883e91b0605fc08e85812361336e20984311ec62792658c05b141a0ea410e880d17120ebc076837908260794098845101760fc41a74c17843a336c4f08be39962282460b801f00b628345f18a05101a2d047538b7d01da0e04209843113ca3d8c0f2845513ba0c1c5c489d89683007c02d8a0d17c62814406809b012a1bb43d98a011a5a2d041b14cb1803e016c5068be3140a203465886fd13b21b94183877d0f663ecc5004cdb99b6016c506801f043a2f8c502880d01ee27c425386e90dda1c043be87b313b228043a48cf51a3d336e1c78cda9d4f122425385b713e1344e23084ec99b7007c02d8a0d043a2f8c502880d0d7642241ae8cdb082627b46898ea713e2129c37486ed0e021df43d989d91402092c7d9c7490fb13a9e0f689910116253c2da813f0c9a226c7b98b7b040608d266dc01f00b628345f18a05101a0d742098cdb0d1e04a404d8095140234b41b1846109ca122425389f12146169272fc05b19f1344e00f805b141a2f8c502880d1a3e280466dc7b310be1bb431f8489094e3a9c4f84be3901a1ea45f14c9181da03dc5ba89f098fb339c4f64c7ba0f234bc2d54c618e9234722cdc34d03ea02fe63e869480b7166c05f805b232a016c2cd8c6113e2344c4058b03003e01544ec8c7b0af631e46488d8901c932462bd880b003e3f5263dc9ed00b602fc7d9859b06ae016c6308f4913e202fc405877d003e3ff44f4803708e23cb426085690912281437b86e298c3016c3258c9113aa31ec4f48c9718c131ee2d7805b017e1df42cd884519b631ec65890db1016007c37e8e5f227546566588fb3a32a27f266dc5af0b3602fc02d877d0d1e3ecc4fe878719b628127d9c64b1016007c37e8b070dc5369633f8d718c3e46744fa4c91908a166c02d8c9113fa32c486d880b077235c4325868f003e01e403b88031b4a16d40768b9b0882101c8d14da5812e025465b8cbb02a535c6405801f1f6532762f490469923016c8ca80be98f727f46d28d7080b7282464e89fd017e1df43c88a010f0e281463d87990f2e2644045805b13e2192c10f91af23861a0c8e081230be612cc2b58911192222328e0c05b13e2192c5048c9d13fa02fc3cb87990f0e28143be8791140231ec10f91af23861a0c33f808b129e27542d98c110d7a27a42b585e70e26244c4f689d923823c7a8e1c9910116253c0f181dd111a30942d986bd092627a438989d923830e9c60051af9f8607944ea85b3092627a42f38ebd13d9463e8c7861480b7016c8d789d4a37f0ac415b8456a3731464289868480b702fc64e89fd0f221e1c504859b022246e402d91bea373166c08885e10bba46e44f451bf812e0254045807900ee253c03d815502b637b405d83b51f520a2c4ec820519321a5c19a91b38a2e0ffc78c4c9d993a46cc4f851bd855e0c228dcd1b913d946ee2248252a37311c42c784710b36025c04a807900ee01ec05d815307620ed47d48ccf13b146be0f291af23713e463278f90a373166c41991b113c93e160c98b14993b28242cd80bf0efa1a3c4c8808b129e192c64e8a050f1e3e148dc81e50752334434187d30f9e115c22a8193084a30dc75451b993d2087c325859b017e1df440a801f0116253c4ea85e713da449c89485b309121b8c3768701043a27641d383071802095c8dacb15110600ea7c2c815003e12cc2d984890dc61bb411f8720993b282410f85af0b3602fc3be8845193a1bec37c90db0bda166c40a91b4993b026c04c87f518f61d1c64e40bf908a1a3c03c807700f63e1420d89e5237246ec2d78673106227d409480bea377166c7c2841b13ca46e48d889f0a35746ac4f851b980f201dc03d8831236f34944fa51b5803e01e403b807b1062200c2be89f4a36746ac2cd51b1803e361a8d7c07900ee01ec2c0857b13ea27b432291ad8c3e19fa8d5c01f00f201dc03d8833106227944fa91a7863e46962c088171005468e02b919f842e0d3286dc31f063201144f2459b8b36436a8cdc755184946563c38c60986f0acc34a459ba32a27f403b807900f620c44fa877d003e466c4038867140a1e04500859b1066279418d919c8b37201c34781290b36276403c8077003e01ec7d48833040a279461b873f10860f6c8cecd251005466e4228a0910d227842cd89d90d1e04a403c807700f6466c7d4820519323f2c46f519b906620bc4f28a01080e465e3ae8842a32b27842cd89d9071a46262108b2c8b37166c502918910ce28228c4d0db0efa166c50289e107224624325882f0b6643bc50086bd18f61bec4fe518980ee01e403d89e10b36281486d877d072220c44fa89f1231227f43c88a010b0201dc03c807b13c220c44fa8421108a110c00f875d0e7e463c419835d13ca03b45d08cd91f520c8c05c8e0707d1463e03c805719b2) (ReplayFast.packedGroup 6 0x218c502804d0116253c696872316822e2c3a98755162a220c01c8c7b170e27a263dc05b141a3c9c7d84bcb80b628341ab8327078a09241c18a0910c628143478129009a27544c8808b19820fc446f8ea1179617742f389f113d245042b4910518f61a4425e84c5091e373401c4bcb812e025403b85a717960552660c68f0252210c3a38cc118f71a3c094804d13aa052c63d4cc180b628343478129009a275400f8cc110aa41e42d3880301aa0dba660c68f0252210c67688010afa33041f44ced8d1e1d1c0949098994b179c2d34c3d81c216aa60fc0e106a5304e0768be38b022e025e5c57f0af604825c5c9910116253c0618b8b0b16227434a4b8b8b121a4a5a0cf3500b6022c4a7828b0b1a18a430f896391262252125c45108ae0b5c184404d809a33d4502410584661b0a026c05b141a326c1d4804d13fa016c506868f0252092c08281e516821b0435f821d17161d1c42183f1080e115c22889e5060e104c20a89d913c2204418c896297171a545c586929683092c02689fd10361a3c09487cd013202540f28fc90d2a1a4c0fa846117161b0c443821d0b56169485880bb13e204dc2ec824d0e2e307a082c68f025201e403b807b1f5204145a081e51f912d0603d807900ee3ea4082824b009a27f434781290f9a326434a869313b207d45a086c3171707948308fef13e12d06230804d13fa206c34781290132025410e86bd0502221c38b901b216227c2082c24b0b0e01344fe89910116253c36086bf1e56041464c86950d261f5c3ec90db040e11642b4856105aa11d447a88fb11962c444468053046603e40df4105809a27f479586bf0d821a3c09489910116253c3a3875510860fc48418e4903ca303c6e18e470a7e06f4848889b214a06fc45883590209092e03c807700f627b45a0877d04963ea45c5874717952e2e02689fd0d822ccc3eb87d90ac20b545c54bcb8d1e04a4650801c849701344fe8b410efa3cac35f86c113da1a3c094808b129e0c9c12587470eaa210c1f881e5181e370c869845721221f543158684849701344fe86bf09121b044f6881b0246026c04a869516661a4c3eb87d921b627a4230846b0ac20ab4125820909ca23042f888fd0b5e12725a0c9ed1036016c506868f0252048c00f809b012a01545a08bcb13ba2f8c60986950d2607d423084e50be234b44078c91107e30f46344c91803e01e402b8cec98271a3c094801f00f2015c7ba4be38d1e04a400f807900ae27a46158b3314021d1c6764bcb93da032465289ed168212cc5e58c9918252f2e25989ed009a206c34787cd003e026c04a87470e92280439e8c0d09ce1c641248c12968327b402689fd00b628343478129003e01e403b807b00b2122436186bf05be1e243bf8a01046e2f2c2598b411f522e2c3a3873f0e7a140432f8581231d2e2e064801b1322022c4a78c990d2a081c7b78f731106076c5c54bcb80f612b25a0c05b141a007c4078c770daf44ec401423780f612c2026c123179627a411b8c9113ba397c68987010df22d040268a0522364652026ce5f14122f2c4f48d130e0227641d5804d094e1b5c4f88be311f227828cac05b141a203400f809b012a1bb427285f11a5a016c506807904860c64593913b8b06336288dc68f00b2121a5a0c6d30da22d02689ce5f046e2f2c4f4805b141a048c347809b012a446c3d487b3140a344c5004c9180b6283464d805b141a32443d9823713da2f2c4f481230d1e206c1d1911b0e02448c4ec511b803e026c04a8059176617c48664c91979627a402d8a0d013602545008c9113b21c044318a051a271d243498d2d1a25433624384ec99232f2c86689e8846f2f2c4f4805b141a203403c807700f608dc5008c9117c608fc4ec90a31f524336102805b141a026c04c905d0d2a28143a387a90df21fd2851c01f1cde3362648cbcb13d201346484ea787e22ed211bc05b141a2f2c4f4804d046e2df4648c9e1071e32441af4bcb9796016c5068cf5140a15a43478129101a07941d486830c7e3a9c3a3874914021ecc42f841321993a9e67a8a050ad207941d486830c7e016c506804d101a1f5c3be885f08263a9c1ad89e09d4f33d4502856903ca0ea4341863f00b6283440687d70efa217c20987e105fe36044ec86850d1e007c02b8059047e1bb424490d322363a9c3bd4cf580b6312260bcc4f0d2908de83c8b26809b016c506823713c20e3c60b89e9043a203400f8cf50dda1b94244804d0df627641108225006e130c260855d08ca3c444c8808b129e03cc0778af6910f15ec85189f0809b087400f805b141a203467a86ed09121b9411b89e1071e305c4f486bb0d1e022c4a78a050ad2397c3908249097a11bc4438a010e92347c3eb87e121b60ab416f8235119a232c4618b1511b608240f0804c910f305c4f48a050ad2087400f805b141a203467a86ed091212f423889ed0d1e04a403d8059110e1d1c39e873f095614042bd865f231d221e02d8a0d182e27a45028569043a007c4068cf50dda122472f84bd08ca1a3c372872104921aec4c8894f0fae0b7c86d8235110e233286dc1ed0d293f564c8808b1f0b45e43cf4ea78fc22834391880d0d76022c4a781e5060a1a0c342863f1862217c3cf841312623e142284cf580b6283460b89e90efa1ea43d98a05140232c62b48c2d8e921f5a11bc2371797)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ec0fa89d5006e095411489e1102e007c6c44cc38726281436b804d13f21c1c193804d13f2007c648c057169f085435b46d7809a1db44fc4393809a27e400f80570ad23244504870b0de227641c98d810e8e2c8a1c9c5af0b8e45a44fe89d9101201e41c989e119860c641d9824523020de45a78413069e0fc477a43938b5e171c8b489ed0ad21b5c4ea83931322022c4a7830703ca36043ef8c4b0d0a46fc3c4878b1f691b5e404804d13f2007c04b8095077e178c0ae8d810e8e1adc1a086d6998727642d783a51e9132b625685d29923206c3e6886919221d1c2d785c7009a27e400f880f10861adc89d833d83ea0fc400f807900ee015c02a807b10060cf47d4841111be361c4f04c918ad21f5c3f0804d13f21df42d785c7003e015c02a830713b21bd44fe87870efe2834500880f0ec61cfc70b8c9108220f6c36b4c4780f601e403b8fa90b0e206c02689f90b5e30642c589d508c2330c5028cad141a311c66387631402349458f4cc7996e27641838c710fb2331c4f44cad88c216bc2c3804d13f2007c02b882f14021d8c35b8cb70429311e03d807900ee3ea460c89d5198628142c58461188e2794656804d13f2007c03c89d9060e31c43ec89e90efa331c3b18a010efe27f4406813b0de61b9418f8242998f1df402689f9003e1ac435b86f3135227f439f8d0e9987162c23085af0b0e206c02689f9003e1db435886ef0e0a27f42f68cfa9983022c4a783071b0231c412c90fd236932b62c5846100f601e403b8fa9183227542d78587103601344fc8cb70ec61db45008cad140932de02689f9003e1ac435b870d04e217b47074cad803e32dc65689fd1a5204ea656c58b08c216bc2c3881b0136025467d8d0d195a17b265bc04d13f21c3437a89e91caa27f2623c461009a27e400f8c3903ea1adc3b18d908b3701344fc870b013202542cd4b4181c216561dd83508a23282403d807900ee01344fc8d571f52007c37a86b503ea16942d585f3017614442ca89e08b370844623459587160cc2145cc79014e2eb209dc80d100504a615982af04a5016e37888071059013672f805b141a0a2c4f08811003e365403b807900f601344ea813b012e0254094815301da0a2c2cd89e08253016c5068a0900f601e403b81291f520e7414589e1102204ec02689d5003e025c04a80bb1682200c65b85950afa15ec0ad8cc713e92d0618f8cc3065d16562ca8cb68253016c506828b13c2204409d8863140a01344ea801f00f201dc02b807b0632200c094883f080e2d041a880bb01c227b42c7858d08c211c430f89e913ea16044f88b8b1bda0dec69688591b512e2e04d809501da04f466585b6968304a402d8a0d05162784408801f0632200c02689d50276025c04a807900ee01ec1a4815301da166e08889f122ca46da094c28b13c20c6409d868f0252166a145c13b0d1e015c1458b41082a27945c589dd080e0c6c8cf4b8b80b628345a0841513ca104c4318a05051627641838a0907220d5c09d804d13aa007c04b809500ee081482e825311be0cc4500821d04520fc405d89fd02a6057440687b30dda360c2e2812096830a2c4ec8a09072204ec02689d5012e025403c807700f62d047d4820506ba352c1984b4180b62834504839110c6281414589d9060e113c1f8845502761a3c094804d13aa015c73c8843017603843a389ed1b0219ec2c6428b94120e44660821d06b62d044f2813b05162774203831b17160d32145c05b141a107c20e8cc1043a28241c8813b10c628143478129009a27544c88097012a022c4a7835f01da054c05d828b065e0fc41ff84451d523852660cb4113ca04ec3478099012a015c13e821b171707d43478129171531ee20388429717101c05f4b4194120e4409d868f025201344ea8099012e025420a835b06ba0874076827d02a607d461c89dd069202fa09dca0900b628344318a050d1e04a402689d50132025c04a807900ee01ec1c1813b13ca2d044f0841506b60d7410e80ed171627641dd8fa918720fcc61f81f503fe0cbc6e181e3050202ec04f815519da31ec66089e899db016c5068863009a275434789ed019e179c451871711961aec11a4b8b93c20e0c4c8808b129e39ec183822507e20fd41fb8c4b10863aa46c24b41809a275403c807700f60ec41da8fa91392276209dc38300b628344318a05009a27544c8808b00f201dc4a7807b1682278440883b1076a0c7c2188fa913b20814183905d04a6280410e838101da04ec088814513e245944fa901313da16d46bf85b70c7e1934061885f0f6627f402f822321492d061e6838300b628344318a050d1e04a402689d51322022c02b8059168227741dd840713b2210c18387470ef61f843ec8c710e4614e42b38c4b17163f54446822911022f2e01d82569717016c5068863140a0c1c045894f083a0894227910718022e1e87b840096830d5c1e6838300b628344318a050d1e026c04a8327078a09245e589ed1e6a2e1c66089e919da1c044fe8d1317161a4c5a084610efe33da689c05b141a3cd44318a05009a27544c88097012a022c4a787490ea61d545a0888f184a02ec061815501da0d7c84b822f0f1221cc67ac4970d7d33b604d809500b24332660c05b141a218c502804d0116253c2388569098a2ccc81a8038970f016c50683831e6a0d5c19383c50492) (ReplayFast.packedGroup 6 0x104c2274b8186320d441a983b107e226b44ea433d803e44ec6c4421f93da0c6402689f900b227a400f809b012a01e403b807b043e27c440b8ddf13ea187c2c584610d62139c36b8ced0912129c5028a011a1a27f210fc341141227b402c89e90136025c04a85af043e20445068fa70c9637442f885b301da0ec42448c48843f0d044f683191702087c1d8833c843f27b45c0805913d2026c04b8095043e0d1c2d985b5091203b4624c4e720b6054a5c0c01f233a1e8a10fc9ed0b5e01644f4809b012a27542f881e509da087c2308c6c86830c6402689f900b227a45818d7310160ecc4f68e51202227c419ec9d503ca087e00f807900ee01ec1a38da4824f0e141964059867a312419e88670dae12cc02c8127182a210a093ca090b8e30bc2d7834080b301344fc833d108a049c259801f00f201dc03d80591f52087c38386ef13b201144fe89e513ba27c45c08d8713c2108462bc229225d2e062bd8480843f01344fc833d10ce282436b801f00f201dc03d86b303ea30e441889e513ea087c4f885811701087e19e886714120e7436b8127096616bc10f85ed0b3a3086650832c9703007c4f885c71b0e210c4f083f111bd0cf6654833d1842007c02b8055185e210c4348b81100e41e44018c6919212e066548a050ad2049c23089fd18ae15ec5c04c57940a0cf44fe807b0966049c2568ca9185e21a42b48461206227c42ed8c79101241c42e9451190862c0c43443418bda087a19ecc9b024e12cc02c833d20f2120219ec127096601642408c21067a28041a089fd140a15a40938461003e14446408b81a06227c2288ccd9013a308419e8a01068227f4502807b0966049c256856908c2007c4c8808b00f201dc02b894f00b231dc5be832301623ea44f089e5053e0e7420a87430e7e14043be8b81220a12f466f8f3b214a27c21a0c1270966007c03c805700f601643d9873d0e7e1204280857d0a210cf6610833d18ae210a19eca0518422184504833d0e961d3402689f90ad2049c230801f00f201dc03d83f1068227f44068c7d13b21bd4359909d03ea3ea446f89e1047e38ec25e4c7d9322022c4a78307074e426c22b87850f0631760ee8c5c8683007c02b80551caa27c46548c8118ee324219eca050ad20cf41c989fc867b049c259805909022814610804d13f2315c421880d0ad20cf465586f506810cf602689f9003e15ec19e86b31b02366a610ca050ad2049c230804d13f2007c3a38ced0d52280463e8cab101e30843be877f097a37e44fe4cab896601ec4f884ab0ad2007c72a89fd101a350c3714ca9824e0164259848098fb31f45064c3399da30ca648cd2908213206407857b100531f63a386d719da281478b8a0098db187461791a898af30bc4f6861d168e049a610c7470dae314c5024511964e34a414f412d817a0cc2093c12d009a27e400f86b10e8e1b5c502851113fa049c6ab83419dae2762093c12713e214444fe8813003e01344fc812d0d621b5c5028341141215a43a386b503ea171c04b809500f201dc03d8fa90fae1df43728cd922763bdc4018bb704b602c405589e102a616ac1c58c7d13a9144600f804d13f204b435886d7140a15a46768a010e8e0e4e3bf87d68683007c02689f9025a1ac46768caa824f04b402689f9003e1ac46768a011952007c02689f9025a1ac436b8a050ad233b4500839313fa16bc25981271842007c02689f9185e1ad440690790b56200c1a085111ded049e36b8a0514121d1c2d7801f00f617b40938a0d101a1f5c3be8bbf89561b8a1c9c12d009a27e400f86b10dae33b45028e5514010d1e03c807700f618fc32089f51a4a315a096c12d14120e4c4f8804d13f21c0c50286f1177e27f2096c39313e212cc02689f9103604b437a86ef140a32443558c6d14020d1c506821f0bda17cc8c58cc501c2421a1a3c04d13f2007c03c805700f6016440687b30e7e1cf44d4829f06360d1c5f24c6d93b2015c10a89f1003e025c04a807900ee01ec76b874d0e9620bc506880d19ee19044fa8c6d1a4a2784401839506360c741a0833913ca04840a98415190133de2b489910116253c7e78683184a077484d87850f062232648c12d009a27e437a89d90dde281400f86b70e8e3b5a096c39313e201344fc801f13fa3244502812d1caa280435b8ced809a1d8c4fc412d9922206c259871f009a27e4108812d00f601e403b839d1f5104b61c989f113fa124c6488a050ad201ec03c8077009a27e440d84b30e3e08447d484c31caa2804138825f0d5607d44ee8a0d025a278465b8c3913c932de408831f08620de2096c07b00f201dc7d4881b11be0fc4198804d13f2385c30e87a30c621a1465b812d13a932461c989f113fa124c02689f90e0e32444f08c7513b1324636b804d13f21c1c00f8c91072627c44fe89dd141a01e403b807b18da1fcc4fa4c6d9022007c6928d8893bb192c6084393809a27e41c98a050e061c1c3778a0913b231b41c183a107560e544ee89d513c2331e18c8817198704448c04c6d8726281436b804d13f21bbc4fe870713b216bc2e38079198627741228cc7199627841148ced101e28346368a01009a27e400f807900ae1b043be873f053e101c70b4ced9c1a01344fc801f0dae1adc89d8097012a200c1a0833902a5332e18c881702220ec41be4cc7809a27e400f86d70d6e)) (q (ReplayFast.packedGroup 6 0x87c5c5801f00ae025426d8b4e812b02644f88587009a27e402c89e900aa022c5068811043e1c14502870d0de627f44ec8097012a383c04d80bb02aa03b41b685b50b6e42fc698877d08c2426c33a858a813701344fc805913d21bcc04d80950b1e118411b84e4813301344fc805913d201543828a050de627f438689d9060e087c5c5801f012e025402b844d022217844f681550176163c2308b4e811701344fc805913d201543848705108a21a202ac07b00f201dc10f8fa9011601541ce839b1412171c4ea40558116026450680552355026604c8c9a80ab16bc02689f90132282403d807900ee087c7d4805913d235cc4f6808b0b8e27544058b0300ae01544308a0d1d1e20bc60c8a010c3e385c4fa8411169634945f240998132022c03d807900ee087c7d4805913d201344fc801f047227b43528511091233b45008c39105e221c4f28a0d063e0cf64088802847308e402689f9003e0cf450286d70d6211846be8c20867b01ec03c8077043e3ea404c832d0f9a0cf440d808b102221a219ec08b00f601e403b821f1f520fcc4f2831f003e200c1f8804d13f2015c02a8d250f463e8465f423980f601e403b821f1f52206c04c808b009a27e400f80570d661b5c6768c3916fa279419683f110d20a848494099809a27e402c89e9003e07d435a847d13da11842c5801f009a27e40fa86b500f601e403b805913d211f44f686b30c3e27d40458b7d19da28044178a0d10224672045c07b00f201dc10f8fa900b227a402689f9003e026404b809513c20e1419e8239182a27b479a8b73024617844f89141185e11842c7858b017618743148c210d661d1c36b8a0501160cac4a786770cf616d40768153078a0a0410e912f132311243f0494f9b7a359c22b408b80f601e403b821f1f520e148a08f351322026404a808b129e0cb41fe8cc11e3e2764140821d225e10742238dbd15e9308603d807900ee087c7d4804d13f207d43578c20985f01ec03c8077043e3ea44f08385067a282411c805913d230544f68b730bc227c48a08f35009a27e400f899101360254045894f0d6a1ac427381f50e8e1b5c244832d188e28142d983fd0c523c7c32486771ace2bd420e8454982b01ec03c8077043e3ea44f0838500b227a402689f9003e11f43528c2f0d6a12240fa8887203a0cc25b9c21f13aa01ec03c80771f5227841c2804d13f2007c0648ce703ea1ad42cdc4610b1d08e619e8a0900f601e403b821f1f52278402c89e9009a27e404d809509da13ac5b9846113da166c25389f10472047c6bb459b867a01344fc805913d22dcc04d809509da11840b089e100f601e403b821f1f520e142758099012e12c42cd83c71ab6055405d833103ea31ca0b0c07b00f201dc10f8fa913da0f142c78e0f02c10cf64f0821f00b227a402689f9003e35cc4338a05182a07d4359833d13aa17ac70783c113b20c1c6198b8b13f930ce19e89d5043e01344fc805913d235cc2f58e0f0782007c4f08c1503ea1acc676886700f601e440388610f8e448219ec9e118660cf44f84c33824601344fc89e1182a07d410f805913d239446758c510785305602689f900f601e403b821f1f5201644f48d7313da0e1460a8ce713a9305602689f910ce281402c89e91ae6087c2f58e0f0782276460a89fd19d627c44308a0d0842192c417884f140233b466a4c1590ce2814183807b00f201dc10f8fa9070a435a2e3c05913d201344fc85c390160ee480845bb88c21ae22cdc04d13f201644f4870d0132025403c82470509144602c89e9009a27e400f8bc0868311f42d5421f843e0d045048511074e2762288c21f070601644f4804d13f2026404a82110e1a0a1a1a0c59b13b2087c1a0838d13c111362d785c700b227a4026902113f10d1e05d834e843f01344fc805913d2087c4f083470b8e144438687050de6276450289fd060e2e2c2264511868e27c402c89e9003e026c04a851109da139c2e185bb18d114461a389f100b227a402689f9003e118423e89ed18ee30544078a0d105e2804676909d0a22276260ac01f00f201dc03d8ddf185227d2288c34713e2087c4f0880f102628348c489fc868f0d1c3fd821f13c201344fc801f0a2230544f68c3308c2162c2c7861d01763124359835319da101c6c94c49809a27e410886af13b2210c1f8840713ca20cc73d8c62986701344fc801f0d621ad436b8ced0422281450089d9105e0c1c5068b8b101a27f260ac511068e1fe410f89e1009a27e402c89e908fa2dcc61785ab0bce02ec4ea8b8183ca00421a3c347214627b21a3c511009a27e402c89e9003e026c04a8b810d62139c24485b3107a0d1a5c0c01f00f201dc03d84610b1631dc6b84511843e278402689f900b227a400f870d0e0a1bcc4ec8a0513fa0c1c1148253171607d435b846108fa27b42c5861d089b210c1f884071cf6279219ece1919f1087e10f90a3009a27e402c89e908fa20445068c33009a27e402c89e9003e1ac43828510843f27b402689f900b227a400f821f0e1a1c1437989d9140a27f41838b8b0a220cf42268b8120b61ada288c811141a30542884b8b8e8e33b468787d8889b27c41a0804d13f201644f486f313fa1c344ec8705140a0c1c18c80790d5a091422683b123022e2c624444d93e227542f8903f1a62104c22685b698930c641a7837907e2) (q (ReplayFast.packedGroup 6 0x474c33491e29edf10e4089838095fb1ef47b7498f8e0208fc2538b6d15fa1b9c3fe91e123ca263a8f4c43923cf04341bb51e5823245fa8f1d1d30cce00328f0c3811a5200ba3d8c4390f61477e1da8e7702a947764e686e895db1a1c57651db9202223a8ecc117005d475e0068976a3ab3fbc1808258a3a7045c2c185d6a3a3160c4bb51cf8f6e1ed450451cd8f561eb450451cb918a223a8e4c66902321b842eb858300f9471e4318ab0a38b0c641d78b60a38712a40068032a38300344ce51b786320ebc2ea51b59eb6015c36587fd0bad3d661208f590bad46c61fb9002a35f220401e51ab850a0a0c1618312a3531ee442f51a386320ebc4fe519f875600dc12a519d8e021b9a8cac6950e922ac28c7c5470955462e120843706f145fe3de87bf141145f673b85ed02b145ee0a99173832e079a8b8c7a7061a1fd28adc31d12ed453e14f8740a0a743f4829513b880e31ec1a780dd175d175611f881506f9173e2e785d4a267187c2c65121a2421852891c57d18164486309817309fa019a88dc5851281444e1dc83b70081441640485db1ab1389e2048e26a1f31c542f283b7105943de1d48391142543d61d48a22a1a720dc41a8a78a19b00c48894c218c3e3082858c815086e344a852cc4b20053b863728ee10dd1428e02084e4a133075c22850958e0212aa849c40d06a5423641c8a76a1171bb437286f309553a7e845840d081e3a7a845c80106a6420c2cc8b971085421e2bd857f1339420e40080e306a541e61f383ed086a05fa838c6f300ed41be3fe86b708fe165c830c84320b7102c204806697571c345d5503ba06a2aa274fc7fd00ce2e5c74f503590622ad280ec835155d33fe1a68cff06a5367615b8d9c9fdf0acc87c4d0f9a1e29527eac3e51ab53f263d287a700193ed606a8ca4803f007c8ad4fb1803e45c27d5c01f22e53e9e00f917a9f43007c8bf400b803e002a5cbc01f172d3d6600f8f58978b007c5e24e29803e38a2006c01f00192ebe00f8bae963b007c58e4b5b803e2d6a5a8c01f16a12d7e00f8b5e8083007c0204043803e010a5a9c01f16a5019e00f80669603007c5804f75865a0cc434b818f0a2e223a7b9c6f90f563dbe25286e69eb7007c4c5800d00661b9a664c3b519913d263ae87409e77007c319862f00cd3cce2bf802e9e4f03840d081a3215620042d34f158592086a779c3b51de53c1e1658352986b007c331866518693aa63528b149d4327341c04dbf803e36fa747c01f0422427435a852d22f539e62108adc9a971fdc3fc8d4a9cdb160c08d4e5f803e45f271dc2cd05960d52716c01f0dfa139c27185eb0081388e00f8b010e7d38562e685d70bc2046a707c01f081610241ec8067163a13f430b49d9803e20541be86e913b21b92706c5511bf3160430d8be30c2637b60ce8b729b9b029c08d4da988660f9c177885e9b4b074c7164d9b85e6090a6cac0650435364e1908b650766029c72d4d918c5e18626c2cd37155535f600f800d0e6535de182903a9ae7007c00689389ae3356c3a04d6d882a359e1c88d529ab70bb414f4d4b803e11f47c586b10d6a39c429782cb00cd350e40391329a631ae4276803f042934b62a6850082c72c5443780c102c602925b6c70116d934a608b83809a4b0c8c4a24d138f7e217a5b9c1c916e5343e4178a5a99f72ccc5284ceb83a633aa67cc6ef0dc933de4188a5a99db1bcc3724ceb8396185266dc17307d9336625185cc99af00fc13e4cd5841208cc46588c0998b10e421b8fa8998320dc5234cbf845208bc10445658aca11bc25e4cab984a440c4464ca989c6139c64dc03f0be1324608a807c84eb007c13a804098fb15147d54c779066291a639c0f7142131b60228a4698d307748014c638bbe025a628c09d1621312616483e6988f05ec03f4c3394b6219452b4c2f8a42140a610c6410cf930561c28c6e97df29ec1028a2e97630e141cc8a2c9717073c21d4b7d8c36184c0ce817c96e702bc0be4b03951e28362388d6c9413007c006802e940b295c87a8a529403151428e857493fb08ec1bc49f981920e6c63249f183ce07a40cf803f02b127b6144874493d30bd43e249e589d213ac292848693c30b9c14249d9839e2d4a4eac03f050d2736179898b803e3cca4a7c01f0cd200348a48031005e0e021cfc39f22450e261c48b308f871d44857421f8642087a375c01f0332019a373c6eb0dcd1f063e080870f85008600b8020913b005c44e489980564292443c75b1c451e8e0148f068e4f0c7c84a46d792fa3c52352c3991131171e3b7906e8a231eb48a7444d8056422a11cc8131eb508de40389cc843f205c73641618f66262a04dc31f21250266175829e812f153425640958d463a6a045c0af211901ee345894880f3007c006894080ef2fbc02b4059815e1c9a02bc01f001a398a02aca41047e2b42026cbb1003f087c02c89e9009a27e400f80550e121c3438286f31412276475b8a0513fa0c1c5c5805713c208a412981f50d6e118423e84db02c1015e0458a0d009a27e402c89e900aa1c1450286f313fa1c344ec830700f601e403b821f1f522e2c02b89d5135a336c1f883f313ca335c4214057809a27e402c89e900aa1c1450286f313fa1c344ec8307043e2e2c00f8057012a27b423e8b4e812b01344fc805913d201543828a050de627f438689d9060e) (ReplayFast.packedGroup 6 0x403292ec19d039605f2806d25d256a403434f8e170812102c1eb80670a3e1d0a958ce5f06a5403695a92b10afa210c204840b07b2403403352b1a56a497460692b10e860f5c42153078e7a1d043fe83e50c314ad692e93070d3e4a9498c92b5262a4a946058e4502fa066c4215319a4ba4c1c34f92a52632074c98a52e58b024b9298cd25d260e1a7c9528413261a1c343848705262e391449e8993001e385c1f892109c8b1614722800ca62f072c03e85850c294c3697192c709014c1e92e9307256a4c3494d931590b61102989c06309054a6e2be86130c2a3e8c94e929aa61b497498392b50afa4a949508fa30fee1ffc03f84db0b4e4a74605885b0afa169c05380db01760bc442183f106fe0df41c1930d10660cbc523530d865e296a983cc0d253e4a8497b92cb0c26155c24380651ae14bde6068e670c32121c3fe92c780ca317a950c2f51d5a35c292ed2a125ee4b1c986884307b21024205923700ce147c23d925d0c7e216c9838442a623254c4bb530f966a4bb4309530d810e393c985ccd300fd4c26006854f19a54c1e34f91a725c6334c04093050dde205497f4cd38b0a334a982c99d128e30444a04d07863a341a981c5d70b9a178c0455301a3ae20cc6b952ff8f8e015a7becf7d14b54b8e28f8480a52f174497192968dab282436a52fd95064bee4198adea5e7298c875d0eb14694b1e9639022a5df20cc53b4bd197a22552963d2a10d3e4bbc2be885b25e6204496352ef90b64bba97cca77197a285297bc0851c9e4a7a1b6c15506da057297ac04515094bbe97792f30b0a4aec03e843aa5e7185430981cb1c9e4bc6043843aa5df4a84356869f0872204496388010b0a00c4016802f25da0df430b929d02fa018c0cd8197090240241a984db0e1a05541e552c79006185430980b525d94a8695092c724b648da976c0811c9d4b1e95092b50afa48dc94e901309b63e8c96352eb86320d42974cbef148d4b9e7d18612a5cb197440b800d1d314b8e08b8032a5c3132425552df94f620cc56552dd815e047296dca7714fa395453952d794fe29ec1b18a80a55f0eec1a752a1a542303492e885b255e4a7c96b8442a5b320bc942ca91250a2b3296bcc0d090a136c96b85810b0a3a0296bc61902f63a0440b8e98a5ab003400752d3801a254a957d2a1181a4aec95752d19e6a3c62964c39d070a29ba950d2c92046303494f92cf1cce4a82967c663259b184c965c5850101399e0068e67090d4b2660692bb258f184c962c85b20454b0e0cd8b72a047408c960c833257f20bc53f5023a0462a1294ec0a925394af6057802ea577161403f52b98ba619ca95bc5bd09554ad60e981cb18154ace5598a6f197a289a958c7fd255f210c1ec8618a55b2b2c56c836315b94aa69548aa51886289a954ceb7065e4a3c95480c9255729845968a32a553283c5968a12a54f2a0c53a801d14294a9617a82ed0e7d4a8e5218adf14b60e845218ad3165a29c2950c85b0c2d4a7e0e981cb0c2d4a760cc817ca537136c2d3529994a6293452a8e5514914a5e2c088170b994a565419293906e2b5a948c15902b6067c074528f94fa294c7b18a20a51b2a0452b8f6314494a2e3bf8b4ca5132a8c52b8c4314494a1e2c08d62a50b304455752838cc6185a940c205147949fe4178ad6a4fb20bc52a8e47144549e693c8a5aa4f71a5c56552799486333c5655277877a0d3293ac64b155549ce3258aaca4e32b743258ab0a4df124c557526d905e2b32935cacf09262a4a934c82f1589499e3258ab2a4cb28fc5638c9914ad498e1a683530776039a930cdef154d497e5558ab106c62aba92ec61724b70f64421525994ae29541b18a50a4af102c033497f92fe1e1c3c0807b128149561c1838b06fa4522929c31b1f7d494640985d2a49f2be41ad524d93620074898524b8fee492603184fd16021cf2923c06709fa38a266dce5f19b549160e781c907dd490e1788442a48307240578120a47f05747268e76a47b1c145e0523b86460fba83ac7fd0d0e174c83a85d0a473089c7b2c7950d812fe618d8bf896d708a436085411eca0d7c1ad8e1b093a06e45b552378afa42ec7278618a46b1f3443452339c0a16aa918c7a50f4e2822917c7b310bd48969128802a45b1ffc1a8522b8d0e1b8c37686f5048548a62c181150bad489e34587b31765489618e8032a44712a48a4916b1331488684385dd2309487e2ee921901c2169c2958dbf001648761068354a437358c2e884a9021e28228b0c1e303ca4582477c8ef085548660708bc298d331a422a52178c3a325290ac6ed0dce1a1c39052138d0e1bd43725211874e3bd28cec4a72339483e0cd8180a41b303427352078cd2481a905cd1916ea19a43338a08a41300bc5f152078cce262a838c68720e1481608483caa4070c841b751e5839a0c7c1f78da5057e0a824a7d1e50cd2199c42d885723fa253c3ff8056a3fb19a433391fd048248043ff80330dd9480612091e0a3fb0c8400682411a5147968f291d323fa10dc21c91c2a3fb474c190885f0dc234a28f2d1fd10be479401985d7100247fe0188380a3fb10dc21c8859010200bc8da51fb87fe115a8fbd1f707dd47e630f8c18a3ef0bac1c04cd98bb233628fac863159d47ce470824aa3e308ec1c051ef8b5239c407251ed84760dda8f5c3b523d12bf63808afca3c7)))) (q (q (ReplayFast.packedGroup 6 0x3b40aa8c8718e64b1c65e92ac84db3f24434932704da3f146068fa309b6404c332939aa5ef2ad46c8ca71197a28a2639d2f914b909b613693271f920db42308d910e2e1c6426d84df09924bdc421847920264a6c1f8800b01764a740d2863f10d2104485d865f10a6215c16282bf1c461ffc9cb8c8718e62964964832e98e74e7c7da800d05ee087487b92c7065e0d7c6398a4ca73f26649df8944a72f029c01752f7a64e11842438c0d00c601943098619274236645b9863f2786057c331865f25ee317c3dd87f70e824e5c421828907e2079c0aa92b3258e4e7c97c52c7a1ee29b45338a130d26473e0f28c0e9b2309b49938fc906da39049638d910e424a6c26d84c9239e4ed43394e678792396a136d327270a3f24136871709b64e342438c0d00c618648118e6702f94f3e62192ad906e288a733c8531b8d09b67e4846104da4b04956426da64e4e147e4836d0cc6197c4068e4f0c324e8473388432026066c26d85f310ae36649ba84830e42200c11e80651b720a8c1dd82f704da48b2733c80d090e1214733806300ca1c043df8d99062e0a8c17b86cd10054f3639e82ef0e854f2e1c583a314254f264198a7aa78f20cc54053c5906629f29e1cc03090e303403180650c323f145b98c5f0fee174c74286730e82021c14f4ead8f763ab29e0ca6714a24efe1c5832ea77b079c6cf53bb8f760a6439f53b9a74e4dd29dbc32100f936463808e410d164b1c7d1848326ee1cf46c880630f6e07349ba53b5a76a48be406922ea76b1a2c720866510ae0584406873f05d6015a9d9d39b0b4d473e3458e4110264d9c5ba86611412473c39f86ed05320262963c68b090e3034963537fa6fe4b7611d837907020ed496e53b18f7e08f437653af90be4ae430953ab841a0d329c3c34f04e20d4a9b9d373246e4e2c2d352b98aa2393a7e4c36d27264c9c43193ab25724d8c389806300ca147c24293770c324e847e2884302be3a440578d9920260fc46dc8fc9270e453c3a08087051219cc2ee93af10662a0c50a8a5d21ee07942108450a75f2a14538939f882a0f4a95cd393273e1be426484db06da4c9c431846110861f9495c84792026002c9d0939b034a104427f82bf1c461fdc3ff93a90ce63a0404181d101aa09141c092792657011499593ad8842297295cd327090e303403180650c2618647e2873d229e3a4405787f7010e4ae29d5c7fd0afa303473f53a98ba6029c74c53a782ee01f29d2cb4d229148161c08379240a00ba9d1d1d926f54e86309938b0c314e7e7d1871d0f4233829cec09907014e6e30a929b015201f29ccd29d06a54e5e60692f70e8218641758b7307014e565398a77182229f29c9c86320454e4640087f907020de41d89136a71f00bc1bd538da46e404c9c5c1cd25394e2624c85b2a70f4e1c38e83af2532097c1bb5387902a200c3668380a70b184c9b98c0ca70720cc541538184820e029bfc00d005e262c1c0537d902e087c74c537b902e174a89ac3912592291272ec15d1cba44d40ac5379883629ea9bbcfa3090614ac3095375801a05f29b9c61325364dc60428e4ea6df4dbc3c3878115994dbe567879115a92f4e5e98080a6bf15f4882880926be174a9b6c31f1016200a9b5c2ed05ce0b3a9b4c58b153a2a8c1b18aa0a6cf204c2e65365863e461a806c29b0e850db6806863106d94d8e383871309054d863258aaea6bf197450453158886074c98a535d90264d6e401932586463a6298ccacd147a2cb453552b18ffe4c92918ca09246213fc3a052878cbe4a1a42ec31b25610db6806836d1806301434f86ad0de61c34382885d26314d66952829b0e7e1d0c27f87c8a633118498c53518b0a4d429abc0810f914d4630e934aa6334d44952935326314d561f2861aa6330c5498c53518c3a4ad62c5926090bb40346018c050e0a1c3437986ad0d3e0db495a8433062a217498ccb1d1c1e0a6c16752b58862187498c436da01a14ac95a869f0d5a0db49a8900906fe15f440588031ebe0c844ab53538c021cf42ab87c8a6a30db495a900d0c6230149a7c70510d10db695a869f0d5a4034295836d0c62402242ec60110ba1cf29a4c34d06aa0c74073436da01a18c41b6511f8d3e203472086f50f664b8488f436d86da4ad434f900d180a1bcc38687052692187420984610b1629d45198aa31fea292a9a6c81110060c849a5c58b13614d2620988552692181442c873ca6934d0c401831d1282264c49e8999268f0e54596534590060c7403e5343902236229a0c0b1005d4cfe5438ce515454cf6553933b94b64b1660c8a2886db4b141b653398ff60c7474c5337905e2a9a98ec353069a0ec407341a9834e06a41a95299875e4baa1b6d31d06d9436694c8a5686db4ad4356869f201a301486c84df0de61c34382836d20454cd62c58a74a66729d4998c833154d0db630e836d263311842c58aa115462a7c519928b14c10db631b852b0c3a118421c84371022079c98c88010b0a0db407480e700164cbe1d8834c86db104c1b6858b154628cc4b98a18a65b0ec49755319a6324c6c401532b808a29dc52e8a1515060e5c5985329839e072c03e832101714c9e3188c02a64b02e403e53238a56120a990c23f0dd94c7e5b9861aa56b4ad498ec63120194c6e1908080a6334c54727800d24ba186a98ac0850396393c30d52b59806) (ReplayFast.packedGroup 6 0x1c0c2c288010ff237cc1b6846110c22094413926f01d239dc91f93fd2522510a91fc1e7247e0474a21c37b105e51065698a97156a29c46a88a28a86b1bc437e8484a86316142be8df308c250c424294350e2650eaa1fc499161d50ee4a2893f199e24f2a1ac26d108650ec2be9431181a16143fe943f0e7a1d0c9be8857286950fea188585287b11847c6cf8d127d50ee2be9431090a161440087f91be60db4380884307e224f44c98945006224fc902820511be459aa1cc07f010201f497f4e799cf229b2a18c57d2862136c2c085eca86f1084534543587be185aa09d413001d50c62be8df30b0a50c4240806301d2118401689b1128a00bc03e858f0192079c0aa8942a8674f4c531543184da50be23d906095c32b545708a3c9be709b41b6831b286250bc29585a31e76397c6f9885ca86309b41b68461285e18742958e5f1a2a05ec9a5542f98f609b2a09ce5512914ece3bf8cb4a6fb02045e2c73d279a1f22136c36d08c209b4a09930d264e210c40e8825104e2f146dc8487090615f480987150dfa4e849d9854f26fa43b4022942d94f6333c517537da6fa19cc9db81d123012f16136930d264e2094421800b0a3e50ac986932704da210c207800b0a3e2f1420688272826121438a942d2742396aa16c7fd18be408aa02c045280a4f1c53d8a2f20ba291a741c0871d0550ae2be93a10b4d50a63c38b4ca84f4e5c8c0530d84da1a7c986857d0c6234ec41285a7284b02ac1b7542394da3fd4516530d84da1c2434f9413261a408aa10ca8515a6290c4d28a70a83f28aca0ecb4d1489506e2be93a1246e393ca0cc0852539505e4d28a44a82b29ac56689a51479345e9e690511a2d504e430826ca8232b0c51d89c914a5503e18c83b31cb54d46300885f25721eec39c8315059d4d3e20a8a68a69b0d4c1a683bf01cd2f1640086191f8a3662136c26d178a18c4602870510d209b45e28631180a1c34379861d0d5a1a7c230934d0b162a929a6c637163a18c430e9335269e3adc9a8934d0b162a7c5198a6125f22cb2a06c83715414d3e206934f281a02ec2c88a9f14662694530540d86a60c749a5534f90220c646c4858526394a265178a7d169a29725e2d28920464a2497e8bc504da1bd43779289269e1a7c42183f1261a15f4a079203278e20cca068a2ea40720549018802a81f48d456e540d94ba10849084bc584da4a245e2870710d12f16421934f07e21ab434f836d0e3e1f9473f873f0a3e4b8c15f800b0afa2f1404c819b034a1854809804514e629f45428a47281a17742e083cb142a0ddc9d68e46a81b18fc6088a76a817262c5048376a8134c6c1c054078b0a47faa02c83314fd3d867b08a84971b16045c65403883629f29fec1d127f9499e9338adea80307242eb53ff906629d29fec1c90c2d4fee9718e7ea7f306ac0334197832e36629fbc0df0b4d414627f9050a7e7192c53b53e1873a296a970c319075e0d32954c19b1b314a9e39f807f0f914a26136869f1086218c94492a927c24b849da819b1b32200c40788530c26147c005880d08c24a9c96dd2db27e32a049dcc83715a94b6e937883725b549be5668a911dda49bc25e52a788c2136c26f847d0e1a4a9a9dac6150c32198c72752a787e243b40cd929d2482079c95352e19022200c19092ed1b561862954d28904da210c1f888630d5a1a7c1b6846115fe4ee431f865f10a6215c97088030e7a1cfc9da851f05760afc734800b00ce0264168807f030606940d0809d064202c495484810e3e161c956812327e22b3c5498c1115614fc69f9913520da4f449f88a8913662ab45268569065e12f40678491114a29dc88a8af4a7e341b49f8904f0b6a16cc19780ff019e228c446849b091e2a3a954c46109b6137c23e870d25514ee69448aff04da210c34f86150c26066c28f806727764ee29fac09f0922123457c53f1949235bc52952ad80860f1c13e52a9a1da4a9e0aa92a725524be49c792ad27d729049e1cad1134a29ba956c01d142639ec507528984da218c42186ad0d3e0db423087f9100215f42c08585273e4f0c6d593eb0c7e215c731928909021c7c6dc92ad27e14fce54a8ad118222aca9f8d3bf0b1e4f6c05d859518e620dc9e753ef955a32f451053cf955e32f4511528987e2118426d84df0e1a11ec00593ef024243b41e29291251231cc9e793e6a7df25248ff80ed0b6a4fb641b8a76a3ff20043fc91fea7d7217c95c8616a78715f43fc826d0d3e0db478d930d0de61c3423d800b27861cf4305885ea787161440087f9257627346b98079127a48149e153e98fbe0ac43eb53e794323bbc51953e595c228ea9f1ca3515c22ac29f0c665010a393c9cf8612a7bf4e9c30a53dd801a05c49dd8066a7b7297c5368a6914d6395453153d194be298c2b493d0a7b30f140a953d7892631d29eaca7714c6105497953d394be304453453d194be40c453453c3934a459a9dfca9f15323044543539f8b0a01f29cdc6970d261d548e5d1cb04114e3e20a8a6ca5f310545304fc98b1e06442c5426d84da161403e8fc8a58f0c1c51c4fc984da15f42438065181a1ff462f8fc8a55b0ebc9c74fc9a04609b42be8c0d264e1614243806302fa185c31f848509be136c42183f10b0220043fc87fd1f920db4230885703ce36e47319295255a039c1a2938f23194ab638c925f0b6a)) (q (ReplayFast.packedGroup 6 0x524aa4dc1710c290eae1d083ab1421077e0ef8b16a8fb1aa41364ae795ce2b7aa35cf3b181550d69848b3492a703a44a986890d6e526498c92a7163a385c205806709fa334c9be52a78d120b249ac92a71c2d4c6634487070fca4a8e4d4873e92a7254c434511d905e2aba4a9c7070e0a526c3fb87fd0ffe1a844a9911d18f62fe430e863101761634553511d94862b645698adf152e48e44bb817b14b64c6431f911d0826074c951842d23ae1974a1a511d94b6290c56c8ad3247225dc04e89cf131a282c1f782db05124474a408a71254608a463a841f0d8215042468af6a63305ec54b83a715a6273c4c68a0b166a186c31a8b1d0c62140c153840905b64dac55380850a6646842098443051251aca408ab5092616dc5ed8c1103763d424a9d27f29361a844a98c7b17f218743189305817616349304953a9361a843ff87f70e0a1c1c074930528fa527c42187ef0816102403385310c1e254c98c911d085e522a88ec3ef223a481298cceb7105e50c498c549f963a180c20482db1b4a4dac969547d8cba4b62982c7ff0ffa1fdca4f9305166a210c30a802f127a25244a0803107b22d141c08998a60b12b43fe86351a6651f4982549f810a021c040817b166a186c58e809705b6110c8e992d8a937526c38380e90d6e52644d48215059252768d08976a5b34b649b0c82f26c1526e38380e90d6e52644d482150592254c8d0c3232341526663d82131639525e2c28992a92b0bcc3e454939e7616aaa38c31b02f651c459a54918afa3cec2d58c5b0b49523e0068992a2ef0c7c8bb4c4998920852a46c0970bad522e216800ca91316942d580e10be551ae8d3946b290f205c8e9947ca90b0b6c79d548385923ceaa40c1f7044607ca982d3050c962672a3fc1a9263951f63fb9479805e175aa38c61b0a42397ca36cd1507da0bb4150546b812e186c0bd803281d303a4318852b090e03a4318826d0a561bcc24053d9952e240c56e536384423d429a8d2691595333e5208ac9199e2962136c0e90a5651c41368486a61b20242eb4fbba6c60912136c26d26191f06005931c8d3f106c7b044c99cee4f621b6ca35155a2d34531426d8f823eec356869f01d20db458e840928d61c341368e27201a1fec9a8426d86da03a458e860704da51b430484c88c0f200430382da89931f04a358fbb28e209b41b6861b02f613243fd885f0102136603f87c48993136426480e90d3e09b4295861d16561564a3c547b8ad22a1aa35d47128d551de72f831b26991f067dd869f28e209b4074852b0c3a0db458e84810992136495387c128ee51e62308d33269551de2ac86050c1251b27ddd47101d214ac7dd5475946608a453054738b162a82257c7c1095e15648eb807923824dbc5f389469be7217418d82bd1be551c631880e8a54f403414d860909fe0b6c95383eaa8df00cc01785cea8db186c16d832325d951ae60280e8a8d333945435467864601faa32ca3315422a7482e8a4aa8c70afc17b546194e628c454789a514bd517e17782eb12cd4d8e1759362a8bb077457a4b4988122d222ffc319263909b607486030bfe14ac30e836d08c209b47d593270c623e34191934aa6bf176c9af545b8aae1f1aa2cc31b1005515e5488a3d14aa308c55053999b564e62a2aca6111f22862a29c41514f53f0640a8fc09e2f1d2478b545194960814519544594aa2a844fc8a22a87b1c849d8c80d27614d8e17282ce9be7397c1f34ae7884229ba1eec39115cd03a6074826d1be60f749874f8d8d3e200a6f9d44507bb210c1ee80e904da102c204806710c22074412851f19a63a6474043dd9f1a0f74074826d06da50f46f9884328a2368c669861900fe02041ef874110ae1f226f9c26d1f1a03a44218df326c6147c30c83df0fca1d026f9c84306da09b47c6943d28a603a46f983f128a21fdc3ff8da319a6264c4a28031005e24f449f8381040a237c4cc4da38ffe183c6d152a786460f6c95354539f1a385c34f8f8d01d209b4a28d44f0a3e416aa27c619289b0f7c3a1544b88f6416aa24c665064605ec8a19308a87b51147c6543598222ad23c8ca3b0f2228f27c6c0e904da4c3c7918cd3129250d413680e91f1a218c9878f2319a650f2a18c42114d53e36074826d261e3c8c66989491f1a218ca1a4f8d84da03a49878f2319a62524a1a80e904da4c3c1ee93b50cbe05ec0b9899d001e25044a48e55128e11eca1843dd87ba3e3434580e904da37cc1b6944b223e5124380848506de200aa25c68b0ff61b3c4218e270e7a102c28f8066a893118488f943aa88b03a413692912241447e19188029f1b03a41ee826d00ba1a2c9b28f8d0dde21a27c6c36d101a1ecc6ea911e87bb09b46f983dd1f1a1be437d8fa319a65112a23cad7158a295451e8a6b040a237aa22c46128753e361ee826d1f1a48dc0bd943ca887154c2ab86ec9f1b0f741368461181a334c7c65435905e25da1eec26d07ba48dc23f81732863019c948c40910850f76379826d01d21a7c37792e30c320f74434526f8ff650e21eec13b07ba210a074cdf308c215f42c2943101d2121438a943aa47f333c51e5009a0ba28b2074c57d286250d42c2858110021fe43fe836d0e161c2497180e90e7a00c44a3802f2236267449e877d0702124c8b382290d8903a63fe94310afa1ab480480630b0250d438492e30e16) (q (ReplayFast.packedGroup 6 0x540ca7587230f9a2e0c763883326aa29cc53a950b88e22ccc5b18efd2a154d56389950326aa2cd42c0899d1822251aa75c61d29d654264198a73165e29d2939c953056249cc93a863f298b1604a6293c8aa0f0fcc1ce844ea4e718fc93995038eba03a42be86311816184c421910109fa1bac9d38409253949ce389875d01d2541c93987230e261f345c1950929fa211c5f395031531542e7e49500aa13192c54454eb963a1d74a759354aa0f18fc3ae85812a0e18c460586130b4a440427e85dd29b23efaa83c63f0b021c8c3e68b8326aa20cca82ca7314ea278ca81c47116c62cbc5998fc90a32540615a8f18a9ff024c0478684a6ab1d748908409061e0a6c9aa91a1136153d627e94f4a9fb024c04689ef0926130aa7dc39d149153e611d898aa9ef100c106831b069953d63f78530a9e7083493154f18102140aa77c039098953b60ff8f7899b70c6c66d8066a9d71ff4302900ca6ab0b3c8d081f516c6251a573c20d059d0ac63f482b115ce49fa891d12718af19f458a853512264caa573c2b12706254c38e82b101d2537c8918a5918ae2b9c18f925703a610b4a4784ff0f4a3d24983915585362c7262bc2b112a61c7407494df22462964573831f24ae4d54216842f0ffa4554a474ae794822b445378ae718ad448e00594d9163a0a6c89154e982f20b6ca355355885e10b4a4784ff0f4a4d543a054e78cc20a740064c9f80a62c5448b8c9ea9cb1e5c7094c9f95ea15ac64f54d78ad619f2995caf50ad607743405123a342264a833cf3b22450ac64a9871d20ce0ac4a6b857d0c621d74074884329b2169480d91010bce3efc0d283cb2216185485d8067014e19cc741840919d609141bb932aa9c300ec12c54d78ebe13f42b884790c5e14c2a69c2a700cd24a6047809108a90ac6833872312a61c743e682b113f625f451d8ac3153e1d7407494df10663af453e94d714a608141d08c99065a0adc7ba42b18562254c833871d09661f343ae80e929be24a44bc89f7153a20cc53d94d3232f416c8cb54d38c3a162c33e850f29a641328d9c04514f524a63ae80e929be24a451988331d7a28bca6b91b31455536e006893ca367275c4cd89590eba1c8c3e69127073a43ec449892d0eae1a4c34a889d01863d3c820832e92531d7407494df0e4612cc3e68833125227ac4b68a7529ae292ca288c99074e0cb435291b30d2d535e3ae800b29b20c6c58e87e5053653847a449298eba1f347638928a9a71e5ca66c5350d7d413630e8b1d0b1a19fc33e82a7209924a6a6694c71d7a2e0c4198723074e24a489394d308262124212842129b61afc30e94d729c714d433e54e18c120fb2a6fc75d09fa15c431a8530a9bb15c429854dba9b2291c522831f24af528c7139256a9b3002c42154d7911a22041d3861d163a19fc66882a7089200ec7bc81f904b15356488856aa9a720cc42794bf0f2e530aa51c3e907ce05cca6442b192a6419c38e863f29460ac49398581278a48c6890829b081246844a042b18c7e0ac43258a350b0248c44198a2ea463448414d8409234224f2158c3a70562192c54c85810c7e534c2c0875d0c7e20cc4238b2d14ea1afc530831f22420a6c24488170812389c1f685d7085a072c91854d38826106c2108a7514c20c7ca68ce2722414ad60f291b90d0a143c34942b18eba0ac4049808f1f6f0244342861d1f6d0ac625992b51342531c5c182b11b394ad625992b4a99f15ac34254bd822e51ba95ad4cd298e2e0c325864f0ca252f495a889aa99b089c3cc86c0a997146434954c98536019aa63c02b00521b0aa51c63f12a6419c38e8ac3147249d42c094c514f626945338817127e045ca5191d2a98b448414d8409234224fa890cb1d224152de27e8530a63b05a489652b59202088a833c95320ce20bca5b92b50c621fa44198c7b14fd09b62308cf104d94ad651e8acd158a26044e189ff064e2a841d38833224e29fc98e884f0f2e1e6495a94bf29854ad623986292569530e58a8b871e722bd298ec31b080e104ca188deb174205cc0bd931d29830af410b54b7905e28f45668953158a26044e189ff0e3a12cc325864f0ca20e9c55794b715420ac442386c12072089ca6054b78c6252dc80d54c19ef252fe6ce89a085630e9c328864f109a108c81c94bd1136268410182b1056e221412c89ad007552f63288f788447001c111849d0d854b4678f919983c61a1229ec53d2191117622e84f2a0cf254c3e6882f13fe270c4c08ac5159a295451e8c99040a0e843a380e9233224a45504f7587421d5c49694bb112524a610283a10d2e326428b805f1eea1e5c49484251b3a4b42494c3a1111a24a487d87569eeb08141d0869708d6326481c86a51eea419c19851998c62440442180bb233152ee06583ff066952e688085e71f7d52de3f4826ca96b0e9c1d48a0ea967036c8804edb9db652ca4a9c95310d152ce1098b1d1c2d52c652e8b4d145d3b6e16487630d123b6c00554af963a210aa53c383294e3a9284fc31b213d4c6656a8c531521254ea3e876d12a64c64a5786890d6e084c58e8c5f1c2e13f400554af8eda254c81153198eda254ca3e90230eda1a2498c86b6a95b179c57554ab821200baa54d49b00cd529e06e835495d715f457554a58bae528e26985d0a943446c6ae8940a92715f4a49549fa2ce35744cc549381c6) (ReplayFast.packedGroup 6 0x562a90c7fb01ba4abaa8fc3bb02ba54761398354aa3710d4a8cc00d1361545e085802eaa2b17c42724fd590b63f5430d55138cbe1784a37810b2949544606f8ca4aa1f1e2c36082d50fb10c461888b10aa1b1a442c7550b845a1b02817c78b0f9e40bc57a55098d22162aa82c8cb111a4504119550381862272a80c695113a1a4aa6fc5a729be4e0a444c88911f553ee7df85a6a9bf3efc91b54bf8b021854a5280af1b55527650085750a961cf2a3fc29b23414d262f385a4a4e72a84557864b119e2544893884f0846400a652c57d194946963258d34a24713f482d51199602210a872c39d14a543363b582bb0616388c3a185510f9138e62c082b099b705cc71c8cda9eeb08349a44e3b9c76210a781c31b080e31ec71dd2af01ba2c02044c08910d138ae2ba84e496af1a348d24b0989fa002ca6c87470ed61a543758b5692a7083403347f1936a419a3bace3b1e750ac62c290cc84db0e2c1ae4251833e06841a7424f90662852111c17324c502261588adf044615f4318932b07e21fa4074808914b64f849194089844618c499587e901d244043f880890e260d24a5980e1068a010c018827c84470ac40448713152e0924891863f12a62b2c56989cf131a282c553847116c62ccc8938efd056a309444788850446296c0ff858f0186032488c422392a60ac456580890e262a5c553912316661f3431f8efd16c60ad44c68a0b224e224c49687570e46088c81140898562254c56f91230e3a12cc521863f15962b4c4e78a0b074e09b404485870afa18c42d5932b2036169405d83f1156a179c51481e51bb626b47e18683026e04c40dc82d704a2093c34b86c1216a14e4781847481130ac404492f524e6254c1588acb293a2c22044c2b112a62b7c38e8a43074e2a9c5658ad304da12cc4c68a0b0f9a088c52d9279040a3264a3f8517063e022439187751eea104ca5f408995be290c1d390e501111dd6a6f92568447448c2038e2b163a180430182230eea4d52a3fcacb14860814569869708d6273c4c68a0b28fd53d62f39184a9771224361547f94e22dac74451238562254c565912328fe52741f88adf2976296c9f0907d065e290c05d826d22021c4c54b898d14161f3455390230e4653d431494faa977448c1588953159651fca4e9273a4e6408aa4ecadf0c3a18c431a800b29e951fe891840905622c74a4e5123a9764cac584c2b1150a254c5658ad315be18743188b1d154e0a9ca7a947f18ce53cc4e7898d14161f34259871314860e9c91c9123299e078c1fb868516121142a67cc25162a223448981dd299d53d65538a8514b60fcca7a547f95be2a9c153861d150a2b2c569947f29e72cbc54b547f954e187456589cf131a282c3e684b30e26290c1d389a514e251fc23992b524f6164451481f501764cb2a3fc61d28fe449c0f183f70d0a114429b841716131064584547f86321874449892d0eae162c34a846b03ea008404e947ea9770ac4a80822326571fa442150e594b62b2c5219279040a4392044cad91596319c52d87c3139e263450587cd011138ae3f48c7a84470ac456c895315962b4c56f89cf131a282c3e6861d0c6218d458e8637154e0a9c6338e2b14b64f84044cf4f165e2a5c3898a4324f2081491c846b224652ec6128b15011223f45888913265619341114e2b85622a9c18d8e2b07da0af459f885c9c570ac4569895315960f3455382a715be319c1938e2b0636057c0bd950329e61c72a81c327054e0f344e7898d14161f34259871314860e9c91c91232a06078c0ca84510176104c6f95503984a2c54a61888d122606f499551238f261afc29f91229c5726345058e2b170d5406a4e92d9a5b22c72a7aca5b27c22cbc1968a97040a1c4c521549d966a25da96cc29b293949fe17683e8995f184c657861687b70a5c1f342b187b60ac493f52318d1a447a158c95307b60ac496c926920461c4c918857d0c621fa40748c7b10860fc4417930914a948c63e6863f246220bc5c189ff2a162a8296cc3db12a649a41ed92d9204553ae6218038a70715f42d252d992a60ac438983db29d62cd49c1857d1816184c0b98fa30fd216948808c7b01ca177496c53838e261f34918882f170627fc5508b6316660ad49c1862b0c523c62a75c61d0c6249a49c1d231105e2cbc5505231905e2a428cbc46b1f910f6e1ed9231232e4e0a939c75d01d253d4a6c51978eba03a43f794f50eba1fbc83043dba4e60ac44a9923107b64f243ae87ef232e531627e8cd3127d1fbe58e86010c064d521edc713298a0f6c54793c512fa27ec3ae80e90e461f3463d8a532a162a7c421910107e20e7470243db8e2653143ae80e907b615f4421910107e21fbc0d294b729b2019c2048c7726130e7491943db8e461c4c12487cd07b620cc4b2950487b75314a638ec707b64efc330930909fa334c4d8530993624c2414e905b23410f6e5c187230f9a3af4a7d94eb109e104c3f2875d07b6540492b54eb8efa1e5c3cc94eb2a0313f46698946a9d71d741ed8c7b0f9a53ac92b54fb965e2ccc5b1862b2a0153ae0e98a4929f6251c87d8f3526122c5421688dd15ea297c1848c4a87b71ffc39f83db108553163ae861d163a18c430086032a124d56204829b201a1ffc1f65231a4e60ac4389895324622b0c5468c11298a2aaa918d355278a446c91853558e26))))) (q (q (q (ReplayFast.packedGroup 6 0x40a62be858510021ff430e8b1d0c6e18143b5874313060afc49c807d11e6498c7d49029187152e67d48b092b194d2e42c838086ab02241e783550c2a184c42887350e5e200c42180b500fa36aa39cd4b927050d5604483cf0f761ee4aa1861d0c622c7415387392b2210344289593041a4d2c1c1834d06aa0c7405d896ea697550c38b80890f721eecab8877d269656669a295958e6a55529a5c00d00f22c249a591c1229224fc4d8892511e61b041ae846b16e22d0aac9c77d14f625944d38a7d1502278c53a8d7314ba06b4360822f04621afc7bc85610a7e19f239cc841163a1dac318861d01120f3c3dd87b90e46550c42285f72b325624ac991350e724be420a8419148a32ae7a78caa8e732fa4153877d0e7224a45288a5314ae267c5258a4d1f5229143608f2b16e243c40d68231162d564e318808910a2216431b861d263e2cac1909595128940a69a5893f124a008cac94739aa0e0fcc61c82f903ea0b3c144873920520f4a98fc7ff0e6a4c7c6435599879e022442887bb0f72550cab887168c2329845228c1914250f3e0449557079e1ff43fc858510be55743088733299753644f6c4fd0e7918464f691352aba104c3fe8723108a17dcac494cb160220fc30854cba54a56628aec515299527b6aae84130ffa10dcacc8b01107e161439188450bee56248ae86118b0a25143fe83f308a20cbc0eb80bb0356057c30889ed07a55666421873f057e0a7aaaec7fd163a18144da553d9022564442f8aff086e10e40268a0917112c2620a9148879f0224aab95430e2e092458483cf11b6545430a861309fa536458081710e6554560448b1d0c6a18dc41e8841041a03a4a9e80850aea12c403e831d06a60d34069827b2a2954f61068cc510be1fdc3fd93bb2aca00349314cc5a6d610ea46dc80f294a37545c5802f063a02bc6ef86150c361cc458e8841041a4daa1e7c0892aae550c38b8723108a17dcac49135198a54f43fb8ffb09fe13f4aae8615274e057c39183cf1f522914168841511b50f3e0af87232b1a4be41e78f37065e030c20a8a671346277c8a495010e8e559aac6c3f32a0e236c16983d2aabb44d45f485f70c3a2c7441e8841277655740d6807d013a32aeac68a45082a32aaac6ccab18724be420a8f350b16299c4d189df1139557600680791f5247048a4893f124a008c4d8955d269554f689a85f7108a1c8cac4885f082654f421d81ad19d6187458e883d108201f404e8cab854e2fa4494958d03ea56645288a5314ae267c5258a4d148a162c75e8b7121e21a44655559992520a9ca8383f305f2114419782cf03120a241e98167117622f4453887d2b322b0c75e8a9eab33531cacc858b1e9a11cc43b8a67045e0d6aaccca9d256a033aa9ec41317d20b44acc861502be236e5f489292b1a3fbc46d8a5114a6267c5258a4d148a3af45b890f12a7a0d7246dcfef1252541c1f98451065e0f4c0c481ef0526236446b88d31126231446d820b06121d4c349847308d22a7c4d78a9914c2566e5b88d6cab33104c58e883d10824dac0fa958caabb2dc4aae558d925230e45288a53133e292c5268a450d2e544e5b8846b1acd331640794a51baa03b4209835d148a3d8ca898a1296130224aab95430e2e204442f84370872563466283192b2218543098e45161224faac8cb1d10824dd610692e0998b204442f8439086e104c39188450bee5624ac8861515fe3914662807926ea470449f800f124a008c47989b118720e74a83818316e207fc10391152b2f0bfc7a855919022217c21c84370826187458e883d054e5644662800d2b2b30e49a5893f124a008c47995938fd626c2ac8c53309fe020430d8741013a057c14483d32b1e0fcc1fb8a5113b6267c525895d149a3af42c6888f162a229c06681e519a20ea422a864d05fe2bd2ac7c3f314ad5636a5281172b170204504558994f625944f18a75148e20ec1ce8ebd21f63cd443e55578afa18c4aab8614ab0f2b5484d8a3cab0b0ec408e5583ab02200c35b8d9900c20852ac0c7ff240955fe56a9211147955f604280830f8955ee53e8a8114e629dc72a8a7e9c871ee47215579a682200a706c5551c192f860578be12aef186c2908614aaeb12b42818df8a14717c48515573a76e200aab8d4a519233244504556f945e435c52e556d841e3cbaab5c4a3250d4a269448a7d15021dfc53f55698ffe1a841a655458d125512ab3d3dd00fd559627f89b4854b3cbc152556389322d0aab0d55f02b6463421b8a08aabf07140e7815aaabb11ac3f5838b065a0f3c6a9555b8f8a217aaacd4a516e6324aaabd3a7253555569d3861aaaa74edc1bd529ba5365492aa8c80f19b1505ea0b8a2aaa9f148430d554da5e628d41ca8a62aa970e9c61c8f1d222a3cdc0fb8f50aa93302c88081cb25395496a928c0aaa8f1a2495295458e7e260c35b554390c60222aa0c32329091fc627f87f0aa7f203c6ea54fd93f653f44f3553d81fe2c5aa9dc751134154d6a9a8a8ca90b180ca42553996861b0a6b5c8111ad554de5558a671702287aa93d527155d54d65618c11155554ce3f58c38aa6320dc9ca552f953e2a645f38a86aa5b4dd4649552b8cbe073c0e5948d0c3554a62c48696aa4f288c5c08a6aa91b203ca52948caa4b4a748804d398ffa05ec69c91a0a9270184a4955238ff60d3aa8ec3bb2a3a) (ReplayFast.packedGroup 6 0x28c1558613102255bc42f841324ba430c401525d9b324c6ca7650c38d3a324e42183f12afe20dc5409211145d098e04484e10c2a057caa180a30556098ca3e868f04921c346498cc50422430c42f87f70ff61adc5cb883f226b06641a950c38e1a51f4aa1868f02be092466294890bda0844920841319d64a7470092a92a3a43dcabd883714d640a65578b31144538062ca835321ee0fc4228957b106e35a60f28a22998b55ec9ed84150525324e124815f0d1e2044ab7885f253a104c14982d384224a62149d57b21b20e741f98c392a0e3fbc1e9883703de0b4c105829311a62302270d54301460224155826328fa2c743bc8dd51ad2138420682130d6e1fdc3ff956910be0d4c1e48cc501a601f2270c0892a86028c155947d04c637546b48b1d0ef218c431b8635251213843fb86b703ea40a2270c3c50e3e51f4044885f25e215d4270925d19251386044885f17c2140c258861b214638040e5917b03ce13840ab4d69963a1de431b8635102255bcace952d062a2104152931b1ad1375658e877928fa1c3410786b70fee217c420841326d60a9417c82772ad255eca8390d884c7022413186150c264af4a4642638112203c6ea86350c6e098c38f94a523b24bc4aac4263908220f458e880f1baa51f410786b72a564dac3ff9487054a4a5c13b82630b8a0df21e7c6312a490aaeaa187190146022415583cf09b3161496584d8995720dc4a443cf8afa16042c287f90492217c20983cf064e1fac65588372b6a5622655ca7b150229fc52e94bf06c60e447f795708fd71fe4017803117110f3e3f5913517d20f3c53d89a714fa278c53a8a5d14ee544c96b47eb86ae430c1e7d41719550aaeaa180a30fd655f438c82490e2e02241e793850c2a184c0af929d09de1544a22924125360aac19395b3070643dc8b98dfe855744d4ac682aaa88b203cacf5385879e550c05187eb0e2e022430e8631163a18d431b82a72b3627a67069558879f550c05187eb2afa1c641248717011220441e786150c2615444f487c523464e1496e92a9297236629c2d38510220d5c80d94a5022203b4a2288372187430c52343cf86ae550c38c8249014618743188b1d26d20f3ca99c40d26e90f3e1e7883700322b144ff89c314aa54cc55055a99546295c4fc8a24ab3f52945b994ed80c6140aa0bc837158a2b5456689ff138626045508aaf282e0e7461c915f16e20bfc88a94eca18729ec4b28a7d1502278c53a8a7f079e1d243e18d1f16263c7ca8781ff218552fe53d8d1f15011faeaa187190492028c38b80890fd60c9cad486150c2652fcacf84ef2b620aacad988372b6b0e4453555b3855620dcac4cac515aa2b344ff8981154229acac484151f923af41ad822f27350aae53d8a7d150229fc3a483631a3e1dfcab882ab0e5956c69c2910129ea02ec87b9527106e56aaad7cddb144956b6556877f156156ae52e8a7717022852ad4c7eb2a861c6458e840d041a4b8415386310c3a028c044952b2b37566c9b455a78b1a29d2acdd571106e562600c8ac5159a27fc4e18aa1155e29ac235959aaae3006453d89a714fa2a044f18a7514fe297453b874908d61dfc66f950f16262dc47bc8b430c9a16d2a95cb1d101e3754a95883d19891faeaa187190492028c38b80890fd64e1430a815f0e72567c89a94bf2b120fc442187472b1a29ec5238a5d14ee55c434a832b01fa0292ac4d1352b1a29d452392d72b1256962c4832eab1b20dc6558a6b082a5632ad1c4152b4320dc535557194f6269c54089e314ea29fc52387492ae152fe30a880f294a54ac5b994bf2971567e408956f1b8e36ac0be94b9887e210a3f5c83d0fd5354e54f89af13d62a646a98a60a5e3021497847eb8c6e18d458e86310c3a550c0518717011217dca5c80872b3a44d4aac93690c3a1faaaacc80f2ab156764089593886e217aa5cc6370c6a18c430e954301460224a5c952d2ade44d4a9593690c3a18c458e85f70fd721043f54cab906e29523f5ccab0fd629545298a57149a126c686552b901e54ac6ea558994f6269c54089e314ea29fc52387491e9e55c679a9500aadf204421c885ea9732c74318861d2a86028c04485f7010a14cca5c9135087654fc42093690fd71fac00c8cab14a2294c4ed899f14962914526846b1ad932ae3f583f3065e55bc97c8419195555be61c83f31252114441b8189158a270ca818aa08fd7006453d89a71502278c53a8a7f148e1fac68f54b981460224408931b19153ece5288a051f66295aa0bd50714a923aea838f7b08a90f3e53d8965134e29f45408a7514fe291c3bf87491a3e543c2c581ff0d823d3c23588ea8147550c05187190ec61a24a3e86b71db626a43a183cf0c0a385c16482149657385c30a82c90336019a1e7d54301461c6404486890ec6390ca3e86b703ea3b6c4d4873f0f760d5475b8b2b276e0f3c814cc39282e294a1e7ca7d150228bc183956e86ab3ea461c8d728147028ca3e87630d1255b435b8b1d03ea084470b8411033618542c2893918722512051c089079e1eec3dc83550b0a40a4051807d1afa210ca6c840f1f0f13f465740a381120f3c3dc87bb06aa15f42c0858510021fe43be954304921c8c2fb95712b1244d403e8be91f522c248a494b9124a003c49f89b11e6a3cac8af8c151f0e028aac4c859005e321aab8c8452b11)) (q (ReplayFast.packedGroup 6 0x192c2c5912708e645b664c844f0eaa45b2ac4c3990c96187458e858b1832449c153958388e65606447888529c1555e05190930e2253b2849c0a321261c3ca7650938146219c38d4f758146424caab87151eea5564abf5557aaae55fa849d0932aff29f4abec83315a55566aac956fa5be55bcabacab5152e2a9cab9c493141955be3c388332adb29dc5f38a729eeb028c1de87151012544c14986350c6e2c742f1800b1ee9424e81195572ade4b7c0519591077a1c54849883314ee2774539509386322ad454b8aa7092616dc84980ed0016103c5cd84fd2ad955c6a5b94d8aadf028c4059334aadb4a7c65755699ba22abaaacc86729d9555e051886729da44d4a9ed52b150a28bca148a5caa5720cca1050a5a14a3602a8ec321127152f67af8802a94b52942ef94bcaa2b11c454955139012160430a8613012e4c0aa84c80b0b02184c04b930d23a600baa76d3c715b952365638787159530764a6829905763072a22caa318322892715c033010238aaa1fd36f0efe2b626aec0a3100a4c7a08fc11f01711f2634486b70426317c27f87c92576357403f47c98f9255129dcc02f16c94e16404931ea66b1c5498fc82505254aa69cb8e5aa51311c454b5287801a24fa92ec1f501764baa72ec0e1077e17a472e513590163802849c34d03ea2d8a149c58105261742700c3b30632509ca0742938b9a025c6f640a381460a4c94a4ded8c2637b430d4dd595a21dfc5f38ab289c31d2c6124293852651f40518a8315a2022434487631c861adc76d84e1148226a44d2873f14de1eec408948f276e525c40144e18d121d8c35b956d163a264c62f858509fa2caa149c0a3252a028ca4b80a30526138404487b910a21eecacc948e89c3028c14980890f761ee4a4795430e3229646ea87bb0f72523c270861502ee264a270cab3150629641f98ac9140e272c30e8631154a380453792c9082a0aac2704e018c6e1eec3dc948f102210e498f95729bab550c38b80a31506022440794a5021e0464649ca2714de27a620a8f628527028c149929491b720dc54148c98b1a1fae06595028d57232410442938146525c14942ab81fa0d72149c0890526184c27e861515fe028c15586ab160205c44c946aba74e559ca4742ab81462a0c0449543055629bc27e815f2aae2a943918ac915b6281c4e589890fee1cc442f93171326210ca6c948f013a05c41f8841114b24b2416882a70fd61aac31595008fd710543a984e10c56309446995a50d2e41ac1e942abaade5674a474293963a1dac30e80a30112555c5528ac91506550c50389cb052655949dd948f132655bc04e8a6f055629641f984e18b1a032c270858a852718dc30e80a30112555c5528ac92a861c5c38c8a0713961fdc42f89930826027413182ab14b20a4c355c58d01965402270c89d024d0aae04495570e2e1c6446d9514852729bc5528a8314b20fcca84812684c72a0ca9e956f2b3a2964a4781e71ec613fc513861b076a042494e8dfe8147550c051826309b2098c2c0857d10021fe43fe80892a86028c155947d10be0a4c15284e10e3e1fac5cb86ab0eee20fc89a83530c2e225c06e8a010a9a428a3f5c58510021fe43fe88430d6e0d0c98b92bb005e460421d44e18ffa0a943fc885f0b0a20043f5821125e21adc3bb883f226a225a152cb1d107a084c35b42938112098c3fc885f0826550c05182ab28fa0a4c75b82a519261d1c2708e012125138653e8a8114fe1dfc35042a58b0a1ff441e86b703ea4b2c95d807d06a90a4e13180892a86028c2c087f910be104c3fe82ab28fa1a3c124870d1baa0a4c861815f00c64b2c44b42638112550c05182ab04c655f427082a50c2a184c42c88510aa227344f4925d226a0c64944525da552066c5b98381251127a6aa180a304c655f404482a50c2615444e682ab10a2216430a84e128fa1df494495830e8e1a848498cb527711a865408cb5145d0a96aa184e101464a2431a8b1d2a86028c131957d05560a9418c8213081a0d4ca0b929d0c350a96044954301460aaca3e82632afa0f3c270871f0c6a18dc58e82a70ef227a430e877d054a1adc0fa86a1106e412e61c8a549c0320dc56a904b14a91a8653a8a471e9e3802152c4e10112550c05182ab28fa098cabe83cf0e3e18d431b8b1d054e1de44f488110c3a1df435094170c3605f404e8e01054a0bd41799580854b0c5412282a52b020fc4209925ca12720dc51e4e0192ca269c53e8a8113c628bc53a8a7f148e29dc99a95a71a1a40e481680cb287d23ae18388ea998b29d452389f914291386044954301460aaca3e82632afa0f3c3be868f04921c3427086150c262164428815f253a15443e289cd05d2424c9438cc5042238043ff86b70e8e4c6441b957a9c033804abd841527b54a1e9bf92a92af6210c3a388372631424e38680890c26025c30a948d250e2dcc2fa81450286066c13e86ab10851386044954301460aac386824928fa098cabe868f163a18d431b8779041e1adc3fb87ff09c2505c30d815f253a4e148498cc4a70b4a649c254178aa2140a9c2c24902be2dcc1498413190d1386706957484c7550c051826309c24a2289ac843172e1aac89a4b9fa202524c5cb8b9f10854a26944883728294dae5678a6d134a28fa92ec8372afd430e5cb88430d6e0b2420844e184c6138430a80892a86) (q (ReplayFast.packedGroup 6 0x27bc4b8950319ea2aac13a8837155d33d687d950103fe1d4c7a88c250f1233d45884f6d811e024422b4b298d721ad45cb87fd0c6e526c4a442758ec63db2131c27504de028c5528a5925f656ec51382b104c63f74594426394b20e0c1cc92c9148220444c98585064204241bd837d082610e421b804d1c8a1ee431b8262aa171934a84c1dd0cfd2cf63c5950a96531c8c1f985f706221a243b18b3d0d650c4656d83f3154a2acc5688a07139626245648b290621540e3c58dc30d810c461f9832f065a081c0ff950306221d4ca80546f8f122bd29e4c45f0b66192427b539395b6281c4e58ac90e9254028adc0c31d7a43ec0ff95030623014c612890f062109d613780a30f9a4e4c431875d22b629f45418a7514ee291c542864b073a37442d9912709361e644d389e312ca1c8c13a8a7b0d123db435881f508c24d5e19692c3a082162a13ac27521f6000c07d8f508f33108c3cc884ea2b709bc9c988630eba1f3405192fb2662410c39183f3073a30e45bb832f1e6e07d40618f6d1066273c50582751595444e75e90fb16e230944468c638f2a317e11886c0856309bc94942759d7a43ec78c950084df028c43395cb0562202413795e104ea0a4c4148c632a2618744208c5f14ea29cc53d893908e20c748894c5f9066317a889c3470b21318e89a95912a11317eae5826f0146219c15888092bc209d414988290b0221845538acb152e11c462f86130c2a25dc0578c6298bf187442085910176456c1a742758b0220242ef85d1105a37b47d88a01181a13b2137c0a310ce572c158858110122184137829318da178caab8275293a317c53e8a75142a291c5398787019211c462985910e8e1874309861510864b0c6314c5f906609d21b4ca491fa2285a13ac8610146219cae582b104de31b440482930bc6555c54292ef2b921874a848f6084df160440485df0ba220b46f68a0106d2303479f911302820f0c045827504de185458e8841107a0b3ca37873b0162377a1b4c8090d12377c058836906490ac643395cb10c2317c15880a318da53b49e29031a0624f22636c6890ec61ac4adb86b28563572c4338861014631b4af082b1077e17acac6882d163a210441e87f70ff6548c1a680d3057a1cfc03f9356856331b462f8867278e0ac44198a7d14ee29743c391a48563028cae595e107660c6415891352b221854309956f09fa002c1a74c6d98be2184ae58867014631b434487630d664ccc60e89a90e7e1df42e1804514ee469452e53338d121d8c3588461106629d450a8c43148d46ce1f9812698db12cc43095cb10ce028c6368c1d23664ccca764c6d98be218443380a32ba631b453e8a9f14a656ec5104c6da93a555c2598c6d076e0ac44198a7514ee2854523864b03ca03241cd8c190b6618742448613140230342738035026d5276ae78a8098bf2184ae588670146317caf095c70146572c62f95e110ce2184a4e83bf0bd6563441688410ff60d3c0698976abc31a243b18edb0d6552764308a292b96317c4338ab52126202c1d98319056244d440195910c26280460687312ae1424e5428c6b14e1317e43095cb10ce028c97a95d1183a424c344876318bd424e43088670146572c97a95d1183a424c5694c1d878217ac41687f70ff230743b186b10d6611ec1078b1d165530761e085eb105a202c3fb803f2b1a18d458e883d293a30742768c0d0e85577e56195dd959e2b346588a8eabb700c4017837c9f4f576c30992e30d6a1ae43ff87771f4d576e3fe8b5cab1b17ac41687f90c262804ac64c6390121744631930c869712241a54e31907e38c400553efa7de29a2aecca99143231ac53055d7abaa210c0cd8410abab148c3bd55d39066570aae8caa72b9a2a12ae3caa72b8e2b72ae7c41b2519573651495bb14b52fee4048bfaab97218481155c994523d8c52d55c795962ad456995c5aae62a5a1cfcac714ae28941cf8a3ea63f4c7c56555c394ee2a1450a8e1914b9338e5628ce3147937d66fa8a98ab83148c35855bf84224b82adec6891b1156ee1f9906498bf1ac435992e3041e317aadccd81060a4582adbd2e32b674f344c18742ab634bc442f55a790be567e0e58c2f8c2a30bc30d559b882a284aaccc3c1202131ae1c78c6aab1b3034271854d096155fe244855b09c542f60fa90bcaaeb0b24033556f81520664073556d878220b2a9ecb3f069d529644c85b28147028c7ba857d0c6220942d38c0b0b4a06640748b0128353dd605188611ee95116a228a56a70b2aac5268a3520ba2aba99aca510e92295296fccb5145545b62c294170c353dd60518f750e124e143e4481d822e46023e4c7030e161c243e494ed22da4bd43c380452ad91f26381947d103a408c3b187c89eeb028c96f8809266a3dd298fca5b14860e7c51452df81463dd438a87112afe424eab794ec9eeb4b7c7ba90932a7a45b296fc0a3294a1c54405931f25bd555e53d8a5115963f4450f52ef94b62a5c5538a291b2f11c46cb52dfa5be028ca5287152aae55fcaba90318f0e54bcac684710ad240c4977558d906629caa52d5570f9a3dd4051871b0966562440585812949562696f933398da45b60228a7c98db1f349998c6d008a4bd44b289e314ee269c51792e90f0e192c18385b3093656248b683f110861d1c350516d860e0e64ac6862b0c5245b2ac6c3070732) (ReplayFast.packedGroup 6 0x1a347eb552b9b021f5c3bf8a3caa370bfc3ec44f38fb21f5c18282ff0ac2546c32691270b66224c029849911b2243c279872d03e21b02a8dcfdd2005450e03f832302f6450aa82c433086a4a1aa4bc5eb0e2a55b21f2c3e50e81509e35f86c1214e126ca8288f4a5f710cca8d50a797ce1afc795849908e935de2d9849b22521e644a8888d1aee30927c3d15f18491f263f5832c84c71f24541826325f53dd610882e4890f1d8c76d95e128fa1ada131c7c904c6296454184871eea30d442b883715ae1a243b1958929953dd63e4826314b22a0c2438f751f0d410e58e86149f0f578494942e5850e0a0c1728246890f1f241318a59154a2a0c4318adb15a22acc564883715ae410c31f8f751f0e121c8534f8795064fac5418a6f1f0e0eec808cc6b144d3e1e5378adb15062b448088c6b144e03745808f87007e429eab98a949f0f3e1c58e820d050e0a0c1858246a0871f241318a59150620dc56b886315a22acc6088a952a562044a4b84878f92098c52c886315b6410ca1383b10be20104853861d090d509e8218811284d410e1d79042aa571f24559826314b22a0c4318ad118222a5441b8ad714de32f451393c31482556461a95892a56034c4c9552b877654ac71d840f001642cc27e92bb1bfe490430c55898c022c7441e8eacaab32a9465e8a2707762b447ba8cbd144e304454a9011007e02ec06e8b010b1a18747c3c84306923e1c14380831b65121e7ba8486a14f1f242f88f7515922b445598aa52ae6429c54a448793ca12c4042854d0a8e32bc2768063090d429e020858b08c2279485384eca84f556418c9426aab30c6472d5043ab22410a808d0112a570c744c95011869e2104808549790b6198c61a91a30e32424c1d885f1008245be25889e4a127468c18c92a906f53e1e2078f870015410e18c9011294e4a74a4b8614a0230d3c207800b294e3e1a7f3c6891fcd36de2ad86848f93404413782630f9229dc523904310c23a0c5428db722de2e6a821c26f0c7e29744338a8110c22a146e9c7871a691f2613188610f9257dc430826f1d0636dc8218b9b01da374a3e4c8612bee1f24430952a8f93098c43388612086424c1de826f1d061f24108824704fe36cc189834d058e1ffc84e509384de2184aac95f110663a768498a2886232d0c58942639d3a2acc5418ad1140e2624131863f25f630d41688311106e2b5c344899310a602747eb8a6f082a450489785b3045e2262abec3b523d90c4674e8aa51506098c2fb92fb10c656ec513863f224e30d441b831107060e649648a41086e08ec1bb81091325554e565876315b14cc60b881aaa0cb419451450318ec609d44c1873e9d3b3a74808ca7d10c255f274ec2630c7e0c9c433933115023a744308a852666202c1dc90310f9240446369022a0632a145408a770c7e40c460895f12b114cce3c38d3514b93a7653a863f14ee2a041938a15183218744308e85150a570c74e8c112b121f2499992be9d3b202c5428e83076e38e4aa98d730882153c30c805906f63a7495f555383a60744aa9533184c64cc431f832710c20114ae695f12be657de4198ab4abeb392419955f39066304454b55f18bd600fc38a8eab0ce607440e38df6ab9b0c9c41995ccabdf1dfc65855ed8ec6551aaf5c00d128d4cc643093308eb71a243ad92a4abd30fcc83289c9141d579e7a79500ab7314a42ba54a7932616149ef4333984a223c58888c501860cbc19983990415443e60184eca15f3af4158910f16290ac63aa90ae84c709bc5688ab315060c9c1318a9509262a947ba94a715b60ac450694c398da2b22a53c26f1506218c97d5405908a50129b9c57d26e54ef601f93bc929f204c4a747c186321f029eec17727b949565049254973f0a945cf526f864649ba9c6c63127194a5e40b9296a5cb19849725161811e45828fec43723f946d640991b4a3cb074c8f253558ed64d5290fc3bb243d50fe3e6943e9edf0c847b74d29864234a2927c35d01fe03f49274bfd87362ff2a36c9292985327e7638c9ea2f7004cadc4f3da0ae3cf2475d29d22f50eae1d588ea9aa725b46a95373a6e6169266dccdb00cd38ae0168e2aa7bb390c9ee52559316495240ec32110391ce63188738a4df1ffc937541b863651b296ec08325b94e369c692b6a52f4b2c94b5161802645828fec7bf23f93d6640b8f58a437204c90d51b5941246d28f2c08323c944ee18d913a9d6b529c75a4df380ca37ca98bc5a328354c0e0e99316a563202498151c98ffa4ac236fc6df2391477e8ef8156a43f15ec90f4df98cbe37e2a88c39d17b54ce64009338a90f18cca88543f8d7650faa24d44916694e0e3fe9486a3c7203c8f14f6f90223dba7dac57f1f6941d63fb9074931f20444c7518b9022462a66cc57b19b133b63438cec8f63203c3d852218b5e4882779c8171de5344e4068d129a53205c6944b6d90262db234fc3cd0d3d4ade31893828a7b142c29e51d38aa64ada89bc81723a52bb640a8aeca1f3202c87c50c98a1643222e3c6870b8d065e0e081969a4b0c6c69245c98b9244da00fc2cd003d579658a8c2515ea578e59e8b10aba740b423b4f798eaa000c7c985890c9a40bc7bc841705fe1f7cae7c67908a9572e15682b5189e19e43f055c79ea6226c0fe88729e73106479c55b7987207d41ce911507e60cbc06580c31366)))) (q (q (ReplayFast.packedGroup 6 0xa6c5914c1daaca13fc3a292cb1fa9303e3b1868910c21c2413a86b108f64a9c4aad05b295d254616d82a091132184279888914b620bc8d28a55148a1a244058fd7128922265f3888912aa13cc40d82631cf225448d28a43060e273c4c68a97070a0d5c65a87df181e28a46c881e50cea35dc8df95c2981f0c1c3ef855b196a1d1c1c28c4b0e1217ac607846108f6416c4218b1d183a0a9c33c8d7708ae0ffc8014c1d860e1f7c65a83851642162a607cd310d7213b416482bd234200b2590c7470c3a19ec4b4c84307e2303a4a8c81b183a25444b4864b148629c45148973196a0c1c4d6880b063e104c3a383f107d20f9c421805913522c747dd838092d3415c8938969073607944fc8c190d063f0c0138b2101ea18742b08d5f0fb23f2c22b4969941e28a45098cb5105e213c653831f0e8e288c209855b1c4e495c58e847b296d25464b489ab14622a5c50b8399196a0c1c32589510f3207943ef9127237e400a60ed0570d1e5314ae68cb5060e192c41789510f3244a43ef8561209e01d449686a50eb122264448c1d17ce292260ec861183935de20e82ff08a9307644484f31036098c52d864b105e213c52a842110ce1a2460e8d77148939e64338add24e220bc4278e7915a922265f38888a7b315a4ae74e399416273c4c68add1abe4f626e8c8bd02d1222640d826309e625544448861209e048c1248e392b9a192c6e889510b663b1c3cc849b00ea224436088d1116608cc00181009c735234347835719be219c71c858b0b1e187405d958d234a2a5a71cd04f1fba2e4c71c86291d8a03f46e885b5027e282c56e864d0cea573e6af87de9c732e4c7a78ec521fa40b44678adc9113218471c8c19188618a40f2839b01920924347948d111204da71cca290c9634d471c55cd952e170c5384e399452284c6e8880b063e0edc0768e3906f610b42178943286a05ec31b80eb017156361e09599007e57c42f587f90c2a49040ac4889807a222423b4e8b89263a2a8d7d1af0269531651885c31459523624c86bea8bb0c7c21893e7a9560dea93ac7031fcd2556279881b04c62a7c4aa948d12aa517451983070fbe51ec93a85c314c221848d28aa6a4eb28cc18387df0ace32d4525868f27ce21841fe83ff24ea2a9aa2ed5cd28b952363c3945d90c22a9a93ac9eb12da224c49687590e4637ba6bbd36d076e38e24aac86715451b1e29a86c689e7219c43084f313b6267c4ae8a53149a292c5288a5714b63dfc32591271aed13ce43388611036098cafb84f315962b0c4bc89bb155649d4a468ac7224e329c41789510f3234d44278ac52006299c20982a7063e495c58e94c483c3078433f44f3abee219c43084f312e227bc4d98aad156a2ac43c3895525a315a462987530eaa49ce3ef82ff194e19443278af525a2357a653cca70d05255643384f315622ab44308ab50f0e57dc40d826312aa4e1451a8399060e2d343ef8a63063e49cc20995cf109d49ce7139257163a4ff24aacab51512255431f8ab1155a1e1c93981e30c560ffc342855b221e286c1cd91252bf9443e38a803f078217ac887958ca4e72ad4327865115622ab43c38f2b136627bc4b88d5f0fbe1f6433a86790e921d549399003183a108c50d839b08a925565588aad156a1e1c40d826312aa20bc69a884f14362abc531841318320c7c92b861d27fb13f4669899c92ab2ad460e911c89e757dc433886127fa13cc4aa8a3b040a2b4c3259127137e25f4894945d0f1e1e3434a87550f9e1b5cafdc1dd0d055176183864b12a2213c3ef8cb508461d54801495595a6192c89389550ad244a434181dd194e1e3c3c686d7060a1d546384ca7909e11243ef495595a6206c1318a8f105e2b3460e8a21183227e407b861d01da29a48008ca689e74ff4afb88611036098c8278955172613cc3258787224e4b667638d7689e7413c1e685f7131a282c52184f30e465174324864d25b21e2cae2c93b15e946668cc8b14a5b30c1c1cc8c990fbe1d1c33c845707e24b64421545da09e449cae2878b0f12326479482b10f9e2c54a2e8682ab8b449c64c8f2b0eaa258a4aad5f727fa413c43089552b8a192c3c3912718223b1c4b48d7692ab57dc9fe904f10ce218440d8263079a17dc2798c1d2bf6192c3c391271d8e35dc59089f912a957f63eb8675183157ee514933d0c3a27e407680f714e2202c653c31f076e329c1bd82f1006210bca1a44f3a09e50fc82b84f30c9620bc89389811aed13cea1f90571e56413c4c68ad90e9213ca653c80b063e329a9fed5f710c2219c40d826327fa28fc1cc9271224e280c4c28add105e2b5473c8c991b3a3c642898519119d57e60f28fc3193d39e62098e79063e389c92b8b1d09fa334c00753fd90ce2184afb9271224e2b744178ad527fa49ac2d953fd90ce21849388acf15ba1e644e389851036098c25993fd109e1e5c60e8a2503ca391c7e183fd193d307638a95f118394ff638a84131cf2202c18f83b7105a389c92b837b06f217ac58e84fd27fa047411d9434abef219c430881b04c62a6454f896d135e2a745538aa30c961e1cafb8a3307320c1c64c87550fbe25443cc900323f7078c8fd55f795461e1cae6c64b105e573455055f383ca00d409a55cd9a6a213c530841310160c7c1db8e2724ae0dec58e84fd19a600baae1d50b200655b6063858caab3) (q (ReplayFast.packedGroup 6 0x20ac137865d10121604972823b128226e418c8b89022e576a4dcd5572ba252744dc93fe96af500c94749b9906625944d389e314fa29cc3c392d092830444656482b84de197440485812b7a1a243b18c6d178a51f430086b716460b2470b439f873e12bc4048581128248c472885df13724dbcaef8b57262220ac9a88b4d28ca28fcaf78a30905720ac31f8e5ea8cb2b545488dc5147920ae25785df0bc6160440492312a2618d431b8b1d28ca416c0738489105551969b792690d7e5772415c5e30bbe010c40492b10bae046c04181cf07d637cc4a682bb048e20aaa1fc97d13f628845fe8a52a7fb519455153cd905e4ee656a8a91192e288a5abc4af063e25041cf8b5693fb0c7c21689fc9b2f49a44178a551522365c51153a58e9232d29bec8091d314d6e1c2838d145540265228a6b201229b2988d31114d54c96421853120b54c465338a6914da57bc52f5069a66a295a7eac38506b93cfe5338a6b0e9229b2728c4af1012160474c49b995a62b2c56e8a972bde2b624a0c39f128226e4930494192821ffc7ea839f095e178c2ef93111ca218d431b8b1d180a416c5cb91a1104a0af435c4e5182f6160459a8cd30cba170428180b900c603aa5a2c637163a30145cb8b05841e1ae24dcc9410ffe3f541cf84af1012160474c817b168a18fc32e8661001a2c149928e51078626e483a80ed1cbe296c5388a43152e28a41c2803720d1394640485811d3205ec5a2865d0cc200343ff810b20ea02e47288709028e4df46698e4f14023cfa992c17b0b024c9408b842d01720fa40d280ea960b12bc404839f0b023a640bd8b450cba1984006863f1faa1c2c72683b726fa334c582935aa6fb2c74420829723414d6e66988431c9e0fc435c81f51cbe296c0938a70a6b329144fc8a129cbf397c921c82f28612d162c085cd0ba22f842a6861a928312bc2c0880910060e7c9218323129245dc49e8977168a250293bc4811ded2ec65228a131762339a921c4af0b02202440192430bc6177c93b53538c6e2c745cb8e34a4ef010c3858323006201fc41491aaa4871604404935aa01b022c30d439f895e160466d84af0b020e7c54f8aa3154e1e1c921900d146649dc5a68d8714c14d362c085cd012e184a977d2ef1595447617482848c1b10b48d5439f8c1a12bc88e839ea64b0c7c4048111077246021cfc39f24ef16043ff927702f64aa45cc83ed29ce34e293bc7ff1012003c74c8031127a25dc4a08081005e01fc03e897f10520df49d2439fa48620242c08803073e4c7c1919177127a25044bf8b4ca48720242f185811d32042c0bd92a90ba22e64a7391a0a23b12bc88e900d895e49dc30688090b0240343ff92430bbe3a640bd92a9234234e41f4829d0cc2110a954c84120b613f46695243895e183480688090b02010c242924310523a640bd8b990aee12b499285d30b9a46840e8829d1411490e3ff92770b024aa40bd8b990aee4c948d08d3907d2253415d8661248609f2992c84120b620fca5b52a990123a64018807f104a46aa806d277101216044018fbb104a20a42ef804305ca253410d80610ed640348668e2309fe5254142527790120c7c1db95db043e05ec08b842f173244a6026837ca23b0f042f188090b0220b438a8e99021605ec2e98b9909593eee2c093248c1b1834344876320b63eec421510f981e4032781ce4b29811836344876509fa44749658bc48a53084493b44af90ce218425744f39ad22b82257cf0322521a3440d826309e6101c781831b095e16140bd91a11006506c15e8821069912be40d826309e6101c7819129063612bc294860d02f205cc9a694c11bd601fc2214e5fa6de213a306c31b28360fb40328061298251da294c31b0766202c9549180895f206c131840706360ef493b834f041a2c7472f941b18f6148cab78529095e3a0430944af9036098c0bc92bb0c1a443c2574f0390ce3c0a98ac42f02262e6a781c8611036098c2798f030ffa336a953cda5088533cea6082170592468266dc31b080e336ca3f8e27006201fc03e802f19e5336e58e8c7b0ed2336a781d1291036098c279831b254e101c7818bf9069a0efc410956f10062e842c292bb00fa110a781c31b254e3c0c10b82cb26b2389a781c40706360ef4106834f163a3c0c63d956f0ed2336c5d092bb2606110a953c80b1fae00c49dc476f8ede373a72fce5f00ce05cca0d526d8ae2139a8bcd28b141d44a640d82631faa13ca88ec6890eca13f49e68d1726a6186c0bd937ca0030c6c72f8fa1069e084c06e80669fab0c6c203886112aa40047ea883d0c6a18dc58e9499269a3e842c2817b2342209c5d08297262a1ae27eac4071faa31ea800c955080e0c6c1d9834d29323f565cb8173213d255634487632932222635b80e90d6513ce4308889156a13cc40d826310ce4474344876312aa21047ddcb1d053640349ac8c0f8c120faa4aace1727fa416a444c4f31112218440d826315a6303c3be886726de1a243b1873d0e7e13f414d8954981f2b4c8d28a6920020c7c607926c8fbb1874227845507e219ec3ee8842981f446c5f248899036098c2798c0f1111369e4c58a09229245dc6d34e799d8e19f429c91790f3934c61fe9002981f1df443388611a622b749b786890ec6303a698c86110ce1df4347877f0f0e50fcaa98689181f303c39e873f25c6) (ReplayFast.packedGroup 6 0x1b642a980331eb619cc0bd84a70b9616f45b480b9105a0fc41a281a5070603ac1e094431a66338c56e8ad9152e35e4521544399c62b7456c8a9719622b2a982d4791c5a1a2c3ff87fd07c6510c0438557010205eca1a83ef0c3a4c142215443a8860134a1c86e6a887510c7ad86e700fe53e61758bc6a887516c177c2ef29f14d76041807d06460fba88fc5bd26b93a062d98a629c5b51e4403911f07c638b42c08e809c5b51e4403911f288601f471655ffa61a2a82afbc5b3156138b6a3c88071006447c1f18e2d0ce620947dd4e2d900e38b24a8c2eb05de3e0a1f7c95107dd510e1f19479100e021ca2185530aae1b8c37f92cb26da090aaeecaab14ce0e2450f5455956a296c538838914514bbe9778a56a70b4e1455852ef95462b1c51f8c2315254b162388c19142d4986a2a8a989e834b14553476185361d8439f4d339e822b2a1f1c86707c5303e0bd8d331669300e24a8b1087c7300c1f187fd28f202040bd861b0a9a15443438b350c3a1a2c3ff8087010a303c4038443260a1bfc37e86cd104e364c6cbc37d02124bbc6cb9260a60b1b9c1b993050171553e3a48a3e9a67553c6994ef59dea290aa25c585264d49beaf8804d16a61b92601d47918061bf41f186870d1649bc78b86351a65300ea3c83e30d0e1a2c9378635180615d4699802d0066139c78b43e3981e0f8ca3c543985ea1f1a1f1c807223e512c1f18801257600bc018807d0886209c1be43e3900e447c401936d07c6185431b943907c2388c03e9144a23f161488f4c0f90ce303aae1c1eb03a9512e4039327806200cc374530d95aa57dc562526f966a51e43fe868b0d0e580478b86ff2bfd303ea3c8c0f264e1604403863520b649bc254930d1b064daa937c6350b02201c937868b1a664daa937c807221e49bc6ef53278b022cd4403936a981f303c99387ff010205ec59a82db16394c9e9939479221e201ca255327ab9e303a716c0331c59477640386ff047a1ba2716d1dd1cc5303e60794792b86577434596010c6a4c9c2ba8d331e2e00cc7165601a8f21a2c3fe8b350c264c3c78b8033140238b2ae1cc0f28f21bfcae195dd0ffa1a2caff8635264e15d46998033005a139aaffcb350c264c3c019802d1402139aaeed479100e577458e8607100649bc887c63520b62c7431b8b010536443aaeed479100e2cd45a59438a89b20b426a828496972d2c40092570ed213f4421944d0c2d2d2e401912116961dac42155c3981e51e4ae1868b1e2e34cc31a8b349e2f01ec4bb800f127e3c5c4a355c3a8f21bfc40395dd163a181c40183232b8557f66298a5eabef283454855dd966a5772af8c6e9139a1b8aaeec6ff100e570a607d479100e1a1c607858110065736191936a981f51e43788687100e303cae695c0ab9f2cd404055cd810e1a1ca4e95cf2b9957462a8854d0dc5573e58e860726ca090aae6cb350061570637285550dd1527634392ffa6a64b2c59a86150c2605cc27f92ed2939303ea3c86f10d0e201cae092ff2b9a255460755cd8de21a1c403942f28972c74303926f100550be44b8173172e50bc3584c0f8ec609d4a2588411352303c3a152ff8d0e4d4ca25889702f205cc97f8b9725764c3c358544b8ec6385ca2586b0ab8351e437888072b8251e437886870c6a2c742409498ab831a1cae648978c2e225c28f95c0ab9b2cd4ae1c4ab00621ba2ac6c55117a5555e1db89fcaa3f55bc1f6551385824682415c80b105553e603f8bc786462f1aa73caab151a2b0c53393d71471515ea2b8ac4a98b53cc56554b78596086aa57c7f91f561852671c82f19c62952a4ed4990d62148c03354998d6a0b2c358549587823932a3cc86104dd51de2c0936aa8cb16045f28f1b07c62e62a01c981138627fc58b536f92f226ec4fb8b16a6d700cca3c527f9012177c6f35129901204441dc9129036d4036186823b050909be433826e96d349fc1f6481daa2e17422e0c81d2bb514962c085cd0ba2025c806439f89d613a4292857484df2da42e0839f04de50829a8d36b15012fee1df8bfa84df17041cf826f0c7e2e6a5b4c5c1073e09bc31f84af10122da42ef8ba525ca4cce5cd8a851ec2572298fc8c104154b9638a92d187822fea728c6950d2e1d1c230957096d30e7c5b4826f0b8218fc5cd8add1452325c54b4b69873e09bc74b85c10c7e12bc40485e307822fec7268b69204538e67ea8a4a96d32da45cd8add152e15a467286830c3a075c6568b01107e0374a8f4cad81d255c25cdd3c5278e20cc9994b6996d22a147b08ad3154e26344e78a0b15ba29c454b8a5b15960e145cd878907e644542278efd224e357a5cdca9715ba0e146298753222a449c5bf8e3896d34ffc9e293c710661e1c4b289a713c629cc9688a7a937326e45b24b5794e6371451749b9809a2e6a4a0c98b235517061cf9023095e0e7c40485c10bbe20ac4a08e0125ea32b441384af101217042ef839f04de198441589b912823804a4e804116ae1e1c5b489e4995b12bc2c088090b82177c415881d1d3126e64048111077226e440e8030928316043448fd71d3120ae1db8de68b830e7c137863f095e202441585c11c021c6c4a083b917f525064a08bc5a63e2a9a4a0d49d008a29cc64b8a148b8312bc1cf826f0cc2197440483b712821704a7c89b986fa0ddc190807f088125061db84af073e))) (q (ReplayFast.packedGroup 6 0x57aa166c57d051a48c403f428d851a0b34364865f0fe218c4917868b101a15f457f86152a92072c354926e8fe30b34146865f0d9215f48bd46c98f661a2c32f8bc50fe22cec8da42cd851a1b241668875101a197c31886870afa200c3098615257202d4a928033280121d640686870afa200c32f95cc859b1b2414682cd0c6254fc40686870afa200c32f86152162072c05a808123690b3631882cc8da3197c40684a92b6244dc98c46c98c622034146865f0afa185436486131f4654940e4916b00662e32364c28d0d92197c406857d0da21ef4607936a8da3197c5e28b3b1eb618c4ae746c98c620a3432f880d0afa184c30a8fa3059a1b24368940125351b2632f8d32859b15f432f880d166a4daa146c6c90c620a341668875245e1ecc345880d0afa2bfcaa484ab0d521b8a43ac28d0afa2c9c3d9868b101a21d4b248e630d5202ac88046c9851a0b342be86c922f74ddc91786312a911b2614687b30d16203433194e90d9258ec3d9868b0956058417587e90e7d1b263318665051a1a2c3d994e910c212ac406943d2be10a36a4586870d920a34166880d10c215f4318861322f65744727548b8c62522aa89c80d010a569aa45c2cd051a21842be86131f4652242be86131f46185443183cf2bae02140328502a6e73adc197500ba016499292aca4120ba2962364c6310d921aa4406857d0d0e200c14682cd0c2a02d48c8c07d2a491aa635480e8a2f715f430a94892a4a05b486150b18afa184c04380831c9e5492364c8630d9135ee042959e8d9318c43644d33901a552442f46c990c215f414686131f46522430a82cd101a4adc88495490be602a40a581992bae217c03286c9216235ea146c86323225924318828c92331efcb1a428da3220a3433286631a650a3643082cd271a17cc33184ab232218fc2c385f70f7e01fc373809d01aa087411e82412212522c73b924108c2120c74d81710a0e210c85983f102a60e0c96b925f051a4e3c9e6428da0da3ef492a8ce50ad2131445090271f9e1a0c3168919123a45ec5888053051a0ad40f9517ba2f61f8292aca5f1cf628c28c8c63110c220343318665059a15f48c88c35001a215ca7487ff2c065224880894527424954919850307e2148c4215191859a2184a8986872c064dcc03f91912201544e406857d10060dbc05580b529150b3640682cd0d161ecc8a194e90fe248bc21a8056a9d32034331866500ad496e06d962c9af310ccaa0807e859b218c3188d79059a15f43098615166a20341b7813b0d9253c442f852324b535e6406857d1af21a1c401914d86460dba6bcc2cd1af23a6c0744d7990c2203433286630c7e15f46bc8c351b4e4a1c00695eb001e252449288f3004615a468f8ce50e921874a448fa922ba1f843eb8fcf0d060e2c1038e0b0f0645326bcc8610afa18c403f817b291646442d2494194ae1ea66388a48859b20342be82cd2c5e4ddc166880d0cc6199479184ab2be21a1cb1b8cd31af10b364069645178a53a44a087a910be10d47ad95cf1eb615f479d808102f6186c2a2854d0dce090c18787f5059a544a4a0c80d2c722502a74cbc5101a0d5c6b58431063e1ef4a748da6ac7315f4b17c6872c72200a4a0d645178a21842be8631256e18548848b35291217cc0bc814b029202049438fa912822524b17800eac9b05e4617564b8be6035403f5649901a1a1cb1d5647847a484ab22d2b710c217cc31886630cca15f42d580d51af1590e5488ed7147959065468ed7147158fe6728a8cab37566c50a469994f64ba434c4d4981623522b1ecded0a0630bc0318b72ac77198c3329442ac730c8c99356378c5e120ab1ac4ab2c6708f43735631a29247048988c6b1ae558be82e893cac5b0c6c42e8403057a0fb2b15c1e5143d56c63de95b0ac53078c8015627ac264632b12c43727014c66a788b7ca0174c643eb87d925be4b1c82e900aac4708fc8d556218632576aa96cce5146142c685887bd0da647a4a96561f83ca2852b0ec4b1073d586e02c8380ac33198c332885b281608ec1bb8379064239f2b0bc17b001d5856006802cac27079c0cf81a30b4d58465848d72a9f715f4a358f3b29f5583e0bb8324a23b25044e6911c93c34bc421d804d13c1583614c830b05ed2bae06a85a88eeb17a42be918501c20efc3ba85e9077e2bac074882cac1722ac48e56098bca2e92b03d4b300fd58161de94f6a823504453e5603812a03a2b00d10b07d5522e2be93b52201513618e8b54a2971edc8a55443895657c257dc80715f5276611f83b713b22d823e3c033006201fc99386e70d161f1a9e6c35b14d94c16518820514913c5e1df82369def0ef4a264d978d0e4c9a6c9c23d1ded35e603f8d3390ae3d6a128c25103cd338e43080ea978b10cc68943e38a4e15d2075d47907c638b434580eb02f2074c9ae40eb90ce03aa36cc6870ffa201c25385df13ca174c4168141008103aea3c8e2d0d0e0f8c07586fd0d9a3c5c36c8bc50cba522c6944bc5a8f238b434380eb0dfa3c5c36c83e31d0650d471687ff28f21a2c37e86871e2e187437f86cd1b26201c4138d968db351e407586fd1c5a1a1c78b817b0d161ffc1f185bd1d062da420394790dfa38b43438f170d961bfc34587fd07c618fc40388250ba6042c9e68bc48b7b110c1f740eba8f238b4343868b0ffe1ff41f18807260a) (q (ReplayFast.packedGroup 6 0xc8c0538b6907020fc457183c71d1e45e48bd836d065e32f45224e8f88fa440405d857d1f16179c74753098afa1ce432f828d1f16179c23e91011f7e1864277866510ae214c6c9885b1b560a2417182eb017621848858843176a1d1c1e38ae31d1e45e4396917bab5a1dfc8bd5179944245e45094e8f95c61c3413f828503ea00d45e78331149a284407b81329b572f1c7474d938de61a1c6768d9320e11ce631893090e713666a6c843f0ef6366478347398c621ce46d5886115ae236c43091010176197c14694ad296639f4513831b10c230d4219865f156637ac1758853070207945379319871e004239cc6310e724c2679188611b562b5c46d8cd313251ce63188dab0e724c22985c43707014c264309294a5db1f4c22b47399b56218461a843314b2197c559828d0afa4adc88487390bce214c05d86191692289caea839b03ca210c8858bc70646029c17592dd870200445374dab90ae36aa29dc53b21913a3e2be85a52202179c7df96009b5718c433286631d1e36ac948c00d195732ac6b94dab851a36ac03f831d2966036c23c923702e2019c783d4d900163c1a28ac5150a1e19f26d5ce8f051a15f46d58fb52522118423c9317246e169c05a817109b61374033865f00b221849768811086e0dec96e83caa5db43dc1e3925924be4b6c34987471e7e210c1f882c505920afc42d907d05ee0a1c10e88f9141d4b6e53394532bb94a46331857d22024e84281852320cf36e44214dab9d1e19948338dab246d419e331828d20ce3a3c2be91010a064e82937c7190082139a833c06308f2316a747c6650cc6197c31f828d0afa419c00691c1250e122c00789490e923a3474794f5197a44c2747c4610cca198c006828d0afa316c0318e8e98b715f42d28c5b2201419e83384330cbe0a3463d884310a60fc482d8409081611e4a48910906463ed45e380bb272e0bac1c090f7065e29345088b81148946d6380827ea0cf10cc8338c47988e2e825e7cbcf142532fe3bf8b130fb20ab465f517b970229a2833c663051a419c281930aa0cf15f423c85230e721862797c2131e5d3e060bb861a9c271a24a4c43fb8afa18547df9100859b15a49f489030d823cac35f82d5184a1244446428d9f020a341fd80a3059a15f431893df1c253e061fd82cd1e4b419c748c6310ed64a42709c57d0c620f3c9bb847f165609d26d3c3190b2b216c1c043fb90c60fea245cda7102245221fdc8610cbe0a341fd8a95186a2b445598adb092615a425e84612212592c95b43fb8c623a5c430865f051a1994331863f059a1c8c2be8587108a17dc42b83d907f652242308e131f46122c9d0942b0be63a4454686931ca21d1c0fa873d265a1ffc2ca94609d2353f46088971136647045588aab19ca0b442b486931ca2457425e8683056a124462e4e5787620dea245c9bf13f62a3c5568acf00f20b442454e138d525782245c56919ca12f47e78683091e077443f891d126e18b43cf900e87f70b341ec86310cca198c32f863f051a21841fd84fd091617cc95b90131cae1a2470b86a91b470694364448b859a2184146863f0cbe198c332885307b20fec318857d0246122c70984611f461a2470b87630d521acc40183f103ea0dbc1908da314be237c5244e138c6215f474891088917161c5298a7d0916118443a43fb8c6250ac2f985870c6215f49d0910908c2048c24583fb152626ac4f38a89149229ccaf5839d07e60b4479c832f204a3e4c06788a3111a1e2470943fb8b0e18c42be93a122121184091848b0bee53f460889b323822ac453b8a4d05a215a4672839d097a13141fd9115092221fc44d891d110a18b401c85191dad368ea7e8ae317d2368c6088ab114ee293460a8569222a10541f984bd225e4fd41974da3a7a229b2245c9bf13f62a3c5568acf14a629f487280790ad20fcc1688ce51e720cbc0c884bd1f26123c79243d990a6215c42d86310cca15f48a1943506de200c92b8da30ed21d042458618859b0f64166828d10c215f431888630c2a184c04b87f1101e4d342eb85dd011607240578f8125da0f3a7c0c57d0c62184c30a817307be35ac2188deb25723efc88443d98c620f625a8c30f041a0a1a2ddc2130b750f66431917b051a15f41668613012e18541ec880f0bae02bc0e4958a87b3218414683d91f02118496d46c9972e019c42182c90d650f66166917b0afa1854309828d166a05cc0bc836f07be1b2442a83d91006210c5cb868c8d930f9c82d84f90d910f7e1ef8b51108545ee043857d059a184c7278615221202a403f516ba9fa25f44df8a8f159a2b3c56185690e9233947e78c2d0fc21a0c8ae8783226f07746af42cd90c60b327c0c57d291244042d285f31d23035449c887512893a3e3318173191134ce187828705961fd2166c6310599251e1dd8e8e859b218432f82cd128e4e342f98d3308c20a3496d4d338afa522488093a101be03545cb88431b7253c2364c0790d9247024a3c2cd1d2e197c146886110b634cc7918cd31292003c4ce8f81128d34ce2be91010b4a17cc06f80d5172e4c941b7807f0c1e0fba166c631059a19941468d33246e214c6e38dab9b5652e47484d33859a197c14688610afa52243f8957b21b221d61f99308859b214c16647f1952a2acc56b8adb1caa2b42166c28d0cbe199433182cd00f2470400686c9a826) (ReplayFast.packedGroup 6 0x30ac9828d1e8e73214c2198e9700b2197c331863f0bee4aec39c80e920c2019428385310c1e12ac03f923b06460aec1758b6907e2200c3f687170fe31a3c3f894fd21b24a141ce8c3b224e324c07685b5155a25c44d98a89156256b45898d0d0ad2392424693e90665324e70280b898772a645518a871caa2a7a3f6c687242a086c3f689fd952a2b5c56d8ac918562a923f6c3230fda27f41c083b501da4ee4ad48c3b0b6a2a246158aaa98772864a3d8c408fdb02749568ae30246324c3f680bb017203b461d85890b6a497a61dc191019e582c31647ed8fda30ec1978cfb1491324e5718871017602e407685b515322a245978aaa98770cbc83448718b1a1fb61978a4a8e7310cc41f807f02f638ca171c7ed05c61cfa34ccc3b0501137601f8d9e89b7179c83f43cf847a0a3601f828080b3218c02c417d84fe253417b411d93b641544eb4059879e0a3439c847900b2136c08e857d0c624f7c0be44db80b20a3439c8479079e199408e817d81b60a3431894d900163ed40f493311601047602c828d0e7211e41e786310e66536202cc059023a0a3439c847908fa11841e788610afa18c430a93df28923ed494d80b5015205c47228b2720262c043dd85d909ba4f740be87f72b250f6601f918280b30f3c331811d0cca00343dd91430cbe18fc39c828d10c218c47da83d900b2136c23e863108c22b8c73e8747108603a41f8817d1d261374815405990c2197c1e78739023a198c332800d051a11f43188fb5228611842be8321194a016452c8a83144e0e6c1f981e5199e10dc40887bb26fe08ec30c873b05ee0be422b4059823a32943318665001a10dc190881110c2197c1e787390f760f64146847d0c623ed48a182d10c7e118439184b30afa21c475b83cb240a0dec10e80ed00b21864398884307e25044a6386c10d323a3c349869719263a4c1028c45141d3a3e5638a1f14724b1c4d64c939d6e2f4476386930d2e3a4c1028a0f1d1e28fa34cca810d321f444a14871851a1ce423e83cf023a198c332800d0f76197c3188fb5194a10dc19088110c7e027423c84610afa161c9bf9619047618641c1960d0e761cc403382f71086060c17c83f1192621c450f4c939d8e1a4c34b8c931d27295c8e78a1099270ad45e8832f10e2324a747c2b50ea61e24612888f11a62234442906b007a04d47ce81af07a5324e51280cf0ea63b324a1c871142905f61e3817d09b729646498a8282fb2b8c73e874710860fc478a82e521da05f4a1643d9851a15f4406868b164e02ac80984c709b61b8a08ec07d023905f6196894527aa08145168c6b141d04762be83d90c62185439c828d08f211f423083cf10c205f40308173290e066ca7d88430e8e176408e89431cfb1a4c4a2d2db14a105f60338e9102f90f66430865f079e1ce4332866307b23a3c73e8e931287204449c80311326250c4a2836f07020fcc2098dda9d27264c571807f238244c4b088b3122913a3e14683cf1d1e198c32f85e7290e2c04074802d2c393a3e406868b0f66398a39cc6310e7132964088fd69703021427f8b7c8e731ce41e7828d0afa2bfc30a8ca529ea524ca59901b220202ec747919110c205e45c0948e9d1f020c8a1817c994b1ce48bd828c98b74b245718a5890eb10dc8f847398cca198c32f83cf051a21842be8631256e44242f383d9274213f439c887529262c04a6c487590ea1a2486181a51c2d21d67498a01017649bc43a881118b521d643a8a8314de40445594c5ba84a200c39a873110860694885841110b6003411d960c90eb2b8cad58875142229146d58a4c8e73509459343cf851a0f3c23e873918b6329423c93170afa18c430a861326e236621e7cca518b61ce431894b300fa0f3a652c86118b64a541468e8f08fa316c98b84610e7221842be86310c2a404c30990b1194a176426e84db1c9e575c042806102fa4ae46e38811078e496412392d725b646ac9a8836328294ae6747857d0e7218c43098e4f25720a3462d93172026136c2638ca508fa118440686e7275e56c4209823f25ae20dc56a83ab14794c26379868729313a3e3188e8ea5bb15346174e8f851a15f439c8e8ea2f715f4747d34907f535e63188b9718f5316e62d87390afa18c498743db88660f6a62dc73918b615f43188c7b0c2652cc29194f098b718c42be87390c2a05cc59a828d261e316a5cfcd670efe523239cc861173e2b5c46d8861173e30d4146873908fa35e474796069b57079498c4d7990c22e7c61a8d7910c22e7c52c8c3508660a3439c847d0afa3e2c8808dab0bce02ec1758a2722f60c8c05388610cbe2acc429839b03ca4b728bdc86113253a3e301862f1e760a34b16925b0b3e38aa5cfc6310e722e7c7474b81a38244c42458397170145e6343813a973f197c146857d1f16179c23e94b31cfa524c3328663173e2e5c42d88530ffe01fc63d8031070258c2747c57d0e720a3423e91011f16179c7df86190cc63a3c281877720cd3a3e39c885b051a11f4880857d1f16179c7df86650cc63a3c006836f07dd3a3e146873910b611f46d58853220202ec2be8f8b0bce197c175917b1d1e43d45118d69026245e4a93517b9562295c51283a303ca00440988a6d22f303b460d4e8f851a1ce442d847d1b560b8c175865f0afa44047c585e71f7e199442b88531b2602ec31f88612612))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x33740fa82e49837127447f890711ee21fcae981dd0b161a0c78f8b211a552ec61ce863f224e4aec34780ed15e6306c5d88561045e19f434187df27d218a4225833295e711645794c1b81da12cc168849d176223fc483822f10fe03e4437496380b2197c0be85f70c7e02d42598279123218fc2da80ed0b662e4c763839d12c62c4c24d849916862ec695d917700fe05ec5b48e070171258e1ce8fdd0c7e16d42d9904f17263b1c21992bb0d1e12cc4b18bb10ac21e0c6de84950cfa300e3ef93e9089618a4afa4bb1873a16d407689630ac21e0c6de909b0fbe07942248a3b14420d6cabe8a6892c703b42d9904f17260b444b1849f216a2bce03f858f02f60c8c579496391fe241c43f950b0372457c78f491980b218fc76384330cbe25b454c8a9f0efe2c4c686849b291a08742da80ed16861fb4530427985a224649f883cf1d8e09e4550898113862abc5628acd14fe412c7ee839d07e625068ad832e84f33b1c13c83f90e92347c1b1905d0f8644f44a089b314ee1fac1ce8f04928307fc82785b511923f7441b8f1f113a29f446680fd04662c4a48ccec705a210cc29d8aa3138e26145588ad514ae2b1c56795f71fba3af42da8b71073a1f0c62b8c9f01da309439c8a25111a28fcabe914114d914ee763853b149629544cf895d140a4cd45298a51149a3ecc3608f2b291a1afc893849b0b6a0c146af90db184a03ec588453b879a3b1c422853b1542260456288719fba0ac475e89628a773b1c13c853b12f22aac56185b30b6a2c4c24d849901da2d0c10e8a670fdb204460d453b8e920d8c3e18c67227a11ac2658aad2b5a343461691270ac2309447e849c8997347c0ff8749227a319c3e18363079a413c2d985b50fd63f7444e8c2501f6234c4848f5305221e0c29d4279935e2a6454e8a9f0e92326468f83630efe07fca13417d82fa4a540be87bf101a02d402c865f0cca198c31f82790de633b4343821d048208f4af88ae3078a4aec03f84891b26200c74084cb098e02ac058835b02b2105463943f9906e29ea13cc27927e10eae41b8a8084f318fc76387bf04f20eac1e7ccc114a90eae16883ab1302270c5578ac514fe412c7ee85b3073a0fcc0ff82071d7a309458a9115065e2bd40618c0287570b441d58701047a1b9c24485b327d90eae75b82f712f226ec53d8a39224e44541fc954b20061e0c84d42f79a3e20dc5f7427985a225b44d78aa114962a7453a82f70f860e7488a867f2c5219f20bec0b50c7e10cc5a483ab04f22b5c56d8a591592417456d8ac90e9210cc3df8a410e0201fc11e817b06462f1c6698b6905120aec4a684ef07e205f41e78383144e079434184570fa61cb21d5d2bb00fe0c8c8bc427980b21efc05a84b30cbe0b4431f8ec704f22a8c4e3898515aa295c56395f71d7a3f741ce87c30912315c39c87f1147d09e602c863f0cbe3b1c3df80b504f20bdc1d58aaf14aa2b142d984890fda28f43f8c7012c651fb61ce8739840a54a46bf43ab80b218fc32f82f70c5610cc3df873900fe02745e382eb0dce12241d585b324bd0eae2d983aa8e73016431f865f05ee4aec380873924be16d42c780ed017650ec0bd832301711ce638080590c7e197c17b858928ce1ce403f817b16d20fc49b993351b0228aa39cc58900323adc315843325762034168865f0c7e19ec2b0807f027602740bd86cd240a2da41f893e3209e16d485a832f2782291468f80ff2b8d0bde259896d135e2a645508a4b153a0d8c8ae8d1f03fe42d423a807f18a223d213cc0590c7e197c76384330f7e4da413c807f013a2f1c17586e709120bdc33f87390b662aba39cc58d0b6606241d5c9b3149a2aac192c89d1a3d0bde2d98a9884f302d4406843300b24da4a33863f1d8e4aec3808eb727fa19fc28a807f027609e40bd86cd240a2da41f8944684f3016495d865f0c7e01fc04e817b16d20fc443882790312267c5288a2b1a3e11ac010427990e20cb405d80b901da16d44d987eb155502d632f863f0e7202d4a989284816b1ce402c865f0c7e02d430e830b0c3a198c32f863f00b22c7431b863521660c9417b8278864b1a1c48c927685ef016432f86650d0e1de43df85ed0c7e1aa437a86b71cee07d44d482c310b60bdc12083c5231a5114a348c73176210541d5952c86174da4763867d1dda0a8c3f6832506151fb65498f0d2bed0c963a4963e86170c5c672830b14910c5e5498b33158d0c2eb1f8fbd11921a52151d47b154509e654a8ce515b502d613c885b016909e63df86630cbe203413c8687177d09e632f8663123219943df873900b239dc2f684ab0dce087412083c50546463413c42a383ce0684a5c4279a5de515c4a287490fd902d6331880d25761efc39c82790d521bd434390c31006018c03082a3062e0bdc1208325016a322213cc6630cbe203433292bb0f7e1ce402c8721047a1fc413c823d00fe210c6dc85030c3205c4208830b28c509e6390823d0f7e18fc3a3843f216609e417b82c1054509e639085ed05f209dc13c918b231a4acc571894518e6250434983f32bb20cbc2c492c48fe31ffc25586ec8e73215c39c453b8e5a14ec349473990a610cc95d80590cbe198c31f8b490e7201fc0bd832319a6140c5b4850707e21fc49184b49963a180c5a447398e7210cc331865f00fe2f1c25582eb0dcd1fb673a92612c82) (ReplayFast.packedGroup 6 0x20fc10b88031cc63ad418e8e759c8a36c45338a45139228b2722ca2f25d24382703c0590012450c53a8e450912381a722c68b0f7605847e0821d14c24be4719c39106b5381e02c865f1b3f428454c4d9999da12aa004c863001127565598a4d13aa28d2695c5b314ed33ee53992e916c5327e5528a75153a292c51989d587e641f2147c2b3170d0026430800882fb400c6c040b59a56264a004c65f001202d402c863f02fa0a3c556897113de26cc54c8aaf156256b45898d0d043a0b9442d885313aa0c648d18379146a0e0c1d88cb52136286c5908cd093ab2ab455789b312e21a3c531836d19be08444ea851508b23b14585c09d00fd27562c780bb17f24fb2172d1270ad23bf44818491193d0ae61dd803f05c90a3e05a817d0d1e0024193805905a218fc1478aa11302270c4ff8ad5159a16d42d98c11224e03b424d8499114a29ac4088319086e0dec1c0887500fe0e0c1d8821d147a02742798a231ad204a407a8fc32bc90a3e0be868f001202d4193805905a218fc4ea8aa31406271c4c28acf16e216d42d98c11224e03b424c88a514da204418c843706f633ec1c0887507060ec4540821d147e28940f295f9051e04a48df8301189e0ae2452ccbd01fe03f457a88a511ee03342c7851508ed275600480b50c7e2c2c4ea8c3b8b6a03b41688811063210dc1bd838110ea0e0c1d8821d1626288451d912719a2079407a830704a618a46de93e505661b5a4eac65f00122c2c31f8ec7172605f405a82d11876275441b8a5d08662664695c17b174127562d985b5172634ac259832727de449c6c985610f06426c3ef8a3b05f2084438683bb13a9364e2da80fd01fe32f482785b315ea226c4528901019a127c85a858e9877413c2d985b527b603fc61d8d2b96e2558c5894c3ba24e2a3c77e848f199e1d3436b4b0b801202d402c863f153e1dfc35f849b093227ac4b68b13043a16d40768b43187629820bec65f0012016431f8ec702fa2ab44b88a99155e2ac4ad68aab24be57bc8938d0d185a3cac3a4846b0ac21f6424e830523b505f602c863f0012197c76380b5064e0b44331817d0d562e4c2d985b5209e12240768b0b15aa2b34562912716e23af46238a6b10220c6421b837b23460ec438c85f100820e7a67dc81108660c6c1c082eb1bd5311e24c80ff01fa579444c875503fb07f434a4b0b816a2c2c1d584332c2e2e82585c00900b218fc05a83270d5616d407685b317263b1c5858ac316e212645898b43043a299c61dc81106324c2a585c00900b2197c31f80b5064e1aac2da80ed0b6612245c982d102fa3b1c68f836303ea11842358b0b1692204418c843706f621d41d887190be201042744b49906e0c4653e831114b92c2e00480b510a62c2a188cb7106212c2e21992bb0636198c02c840717422d245fc9231069a210c0b980e70296051cadc84e48d572a845518a9f153a1d2468f83630efe2c4c8538cb50fb2436c47d83050d5505f6763953522d64a145c18c3b0b6616d48938c6716e249ac24c87490efe2c4c65a87d921b62d0c1828b0a801302d40be9295016a05f43df880d00b2197c16886650c7e00245508ad5155e29fc89385b30b6a12240768c47257656d45358415279e03fc1ad821d0dda1ffc03f868701a62b1405c8ebd0c0636640328cdd15221fc451e8217215239ea66ecb63091e3fbca014009816a05f41d580b502fa197c9f680b502fa002431f880d0f7e4aec7638c890d0e200c18e8e62999f15a42478c71193f44dc3414c9394e63b5c5174c898b6a16cc244904f17261efc893883712c5311e40683192c49258e1688a7b297e1d24615836318ce29cc23587f1145e00846c0820301f6400a004c0590c7e197c76385f7153229d40048a9d0d0e016440692bb10060c744d84009935e25b4406874906c6145485a896308ea23ec2da8009188e10dc5304c47935e25b4076800914c20c649c040098722105407e835b21b600224b1cce51f9e31c431683051f3105f62198c46816b016432f817d016a2b5c131843315b62b4431f865f1566214c4b185b498e7126424d8385212e08bc8a088f51132574c7a549638b66126424d8a07131203b44b1831114dd02d632f817d0c7e02d45588ad514ae2b3c41b85b30b6a2a0421980ed0cbe2ac424c849b00b226144e38a0315460b4431f885312c629b45a18c570e561b024b1c31f12c5315e24d9127228203f444c8af503e607ec628cf1f162a2ec687e867c816b197c05a8bb118374fb45574c0395e62b325d8c0b502fa01643f6863f172616cc8278ec7079e18fc2da82d117622b3453f839d07e6126c24c95bb1e720cbc6b680c306e12ec631f85b501da2bcc589849b093220dc10e8b4314ba204421b951d07012bce41b8a7c8fdb503453a40b58866197c0be863f1d8e02d44ae8a0514a62934a4686bf0d82126c2da821d168603b43f68a44816b016431f865f1d8e05f405a8aa1155e2b347ee85b30b6a0e7424d865f155e270c4c0805915420f3416888450bee24624b1c07f29f20e0248cc89f112a01d4a8581b90c523e1a05ac0590c7e197c7638433257617dc05a84b302fa09e434782d11232258c5568971136656b45898d0d073a449c5a48bb113f2286c5798c1b0ac219f4601868295e712242198af300fe02bc6c180b102124ed41f88a6306da420446f870d007e)) (q (ReplayFast.packedGroup 6 0x197c8e0863f1c0e369c7d44e078b66126c1ce83f32a063bb2587cfa91712536a4f6c6630cca00348a48cf50cca198c00680592a322494479865f238218fc2da80fd0b66126c24c80ff15f22c4c4a48023224e35b46b98b0f250e1a243b187ef1086416c42b89ec961f03f424d849901fe2be475e8c470f161b0248cc009161e246267ac863001d2c3e3328663001a262c019816112920d5c24588371ae524663328663001a218c48c800e96171c0427349198cca198c32f91c100b2546431f9127001a262c019816112922034492802310ae45242da80fd1eb648ac9438d1f1856319c1b195eb216a1c0401094da90a7009c1b8400990c20022286c68b0dfe452a267c5b309322dc42da8c4711490b9654c8cad14e90026431800900b2197c267850d10a61ff43ff868900fe0b94ac484370c7e450c1318ec7013a1fdc1688663123200ac5858aad12e229dc5588aab224e2c3c52691a321261c641d885f11436010464b916f15112c3e1ce8c39222a33d2585c00900b2197c267850d10a61a2403f914304c61ff43ff82e5086e562448c863f1d8e027433187f70cca16d4076837b10ea0e041c18719043a449c5878b0b076217c40f4804122de3a5c2429571160220fc0b880d703552c3e0158a8114fa29ec51784991d7a0c1c010825292331a243ff87fd0fee197c31f80590b662ab4361821d070203b408480af143618644fc8c0d14021cc4ab88a4c85cb17dc42280590c7e197c16880090e46450c1318ec71b32027448c802b1c0e2ab44b88ab114c62aac8938391082a26941ae8db127aa08bc35e82e51e563b949cd8e7d08b21d545874e07805617dc42280590c7e197c16880090e46450c1318ec71b3202743dd8665172616d407691271c0e5624782849b093235b49e98a6d1c760e0c1d390f704a228b40698dfe9c773ecc0ee84191e7203d422a83f114260c1c71d8a2c9e0b18fc53493ef082a034c05c815f0c1e05c458088430e820fc414483d29c0f16d40158ae31c0e3a4e24d84991ada3c12703cacf14d2294c20a80ff1d6a36c248cc5f7108a016431f865f05a20024391914304c63b1c6cc95f70b663a04556897113662aac1c88415134a0d746d886bf224e28349ea822f1dca3a4a429c50d099e214c48c4d9f83ee3d9a429c00910a6381c02c863f2286197c1318ec705a23c340158b0b155a25c46cf8ab0961700ac21b83571d8e0b445c985b501da3d2c24d8b0b1f6a3e1c52b958f222a00741b84fb5870647b475b4f87a24e0d5c1688fb3222a3e1a7d9caf506e233440f286291e3e357c1fa84569f0f03b40ee841901ea1a0c22a8a110faa1f4cabe92de9ddb16d41f995bb1dd93d2e2da80ed00560d5c1688acf21ca294c1f995bb222a0cbc5108f932afa0dc451d85610a82426a786cec72bee16cc55689711366367e5269127073a0fcc61c9115065e07d40618cf5155634ae3b182750d521ada48cc00900b2197c267850d10a6381c31f914304c63b1c39182d1108a17dc4b289a714fa29dc6958a470b6a449c24d839d1231214e6cf85f7108a016431f865f05a20024391914304c63b1c6cc8853130a2ac45678a6d271e126c24c8391249d214e01585f7108a016431f865f05a20024391914304c63b1c6cc87bb10a62ab44b88a63224e0e4420a89a506b60d749ea822f0d7a0b947728a4d090e562455594cb0e8e39f2772ca89072225c41f98127065e4454adb809f19ea1c345554853805617dc42280590c7e197c16880090e46450c1318ec71b322e4c772849b093235b47828853293d3c162da8ae3148a0fcc00e8eed865e44547c983709dcb18fc89385b5172600ac3dd914305a229a41c8841506b603f407f8eb514a6121cac48ac329963af43a38ccf1b261584766c5410fad3ad601583f322be3fd472491631ea1367e2fb884500b218fc32f82d100121c8c8a182631d8e3664afb85b31d022ab44b889b3072210544d2835b224e08bc6cf8a4d090e2aac35f8e939cfa562464a4e7d8d2a1a4c7f785152395367e20a8391222a457c7a887890d7d36664d38a7d14ee29742d985b5093603fcae2450d8012450c32f8059099e098c16886630c7e2a6454f8a75195a204421b8d9f0ffe1a24258850d0926366454391a321261c641d885f100822792286c5b90a1a1b0a6cfc0590c7e0b4432f8a99228629d46568e071b32367a703d58910221eeca658fd70e6536662498a8713d625b4525839d07e630e4197911503ea3e4c44c81ff03ee2a74519870d04e932b64f5896d14c24be41c8835b06ba08bc07e80ff2949133e43184cf0cbe00248a18a830d1620343dd86631c0e090421b8b0d1b322b2473e8a41195a272452c4e7d801209043dd8b0d0d162034372865f0cc64252703c65f22862a0c31f8ab30d1629bc2d98415091205849d8821d1dca2902267ce0700121a2c32f87bb228618fc2678a812bee12240b08fc1043a4e3c53683912799133e42d80090d16203432f87bb22860b44331863f2b1239f453b9127099e298c1208b0d0dca36642448aab141a2a2438089d5195b4e449a144cf8cbe26cc4b8868b101a198c1c8841506b608740b086e51b3212245558a0d15121c0426789d5146a32b418392110e8e1f846258e8f87ea400a73ec0090d1620343dd91430c7e16cc24481611f824ec495d821d05d6388c39f80610ec6) (q (ReplayFast.packedGroup 6 0x2405180871806054441b827903ea412c1088213282a28f458e92bb1022567421b83a7060e0964309877d275e240c01a84b11402139c548427990f2021c0048b2908c2393c2c5861d2576184a0a8c5af0cc621e48278b930d1e0b444f1957b14fe12cc3bf8b1316e2523410e8f870b6a03b4188843710220e04190807e829321e433185af00b20bbc13182d1001217dc5c9904f04f21eecace814914062b3c5408a6d072236c465487f10b65052602c85af0cc60bbc131800904f21eecace81490126023c048905713be278c3f086850722105490b41498bee0b4402c85af0cc621e417780090146098c13c87bb2b3a211439184cf1876413c5c98083010e0ae4326864900ea22546548a671d7a55cc52f814908262d241c183a721ee28b401f89e08293016442f8ee50ff6280460684fd0962002c73e84e30be205240a8834e9953192420a8d6d000a32aa4d0c46b27910ae62fb884505a201642d7866310f2098c00487bb2b3a1c8c8278b93014616d42d991271b32122424c849b1ada299c9e98ebd05722bd46af8b150eaa1a4c4d087e108c228b42ad8ca885730774a8580f501f61a0c30e8a130ab639440fa8021057228b261dd04f13f629f45618a691d7a0e4420a8c6b1b620d74510821d01fe03f465585b316921584247854121361f7c5478a3b05f200fc1dd828496932e4c66e8af4899f2e4c15584cf1692023c4ed89df187e278a5a4c6490c9a2b8c8278b9300ea2bd444a8b4914a230ec5224b4995ea3cdc61c90af2b96299c7a8822f1b61133e82785af1d8e16cc7498d9885572b8c4fd8a7d14d2294c20a8db122823cdc1558cab1d6a16ca13cc2ef27e2198c02c85af10f20bbc131904f05a2020c04380090bee300c5b88b4913fe29fc5628ebd2ae609e4267864d15ea3a84408959d2ab2273421b831906f256141c04ea1972656d45358c3b882a33d2267c32713fe413c5c982d10106021c2da9127099e03b453588112b3a10dc18c8ea084f316bc5b8904f17260b447a38278969321e402c85af0cc60bbc13185f718062dc482782d10efe2c4c82b8fb3064e2d243268075118e234441b8a7b297e1d2486d8cb5197e08ca5a4c77f20ae343424c8b930b6a30ec5a44fb38b5e1dfc82b8e5516e2413c5c982d104f2193457a883714f642bc5234f878c9a21fc57a88fb2ba6162c33a93e91e3d3d9e65a909b0e9a400a782cfcd27b10bbe219800905de3c127a5c6a52006426a782c4332286021c7824f4793fe2b545628a550c9a42bc57a4eed95c62e4c82788df0d822f9c35f8b710c9a3d1c5018eec9e8f1934571904f1726415c03a8af5118e3d1c53390af14893d1e82b85b1209e2e4c9458cdf1e1a31cc5284f0d9a3e42bcae5820891bf27ec5668ac318ce237a782c85f0ff2303c03f4eed94da2b1c52b8e3b9fba444a46fcacd1586294c32686490f863f7458b487990c6016471d86630012028c55288791dda016453a87bb2bc209d4ace8a4b03ea29841f988de9ddb01643f64da7a91a35b243cc059154a198c71d8a750012028c6d3864913d60b444d7864d1136221454f896d0b5e020c0438a9d1c0e1eecace8a612bb24be41c889a518d635b46d892ab007221e410e84b1150e00fc73e8ee505ce2784950828107761dac10d4ee590be1fdc3fc8ffa9cfb28049064e3b85a201643318a9f0012450c4318e0700b2450c550843310c62a8c3bf8e55150e1b0417784332286021c02c959d10be51d43fb870d26a650ba703ca9f15422a8c3bf89af13d62a743558d1f0e9241740ff94270d25369e6d3866300b22a7c55285af05a20024172959d0f761fb26d3c66300b22a7c4318aa322862a843bf86bf0866218c55189eb12da2c4c10e87f114c2204418f8c6199760e023f8c49909362d0c2da46638f7e00246898bc50cc60bb443187f118c22a0c03f92930f3f16143cf4cf59d7a3372630c6490c9a021c2d7880d0f7e0bc44f6843708260b442fb807f013a16146558a6d14ba268c4b089df14ce2bd475e8cdd07062b8c87b831d01a62c9c1a88c6114d533768788c889957192432683911726413c878892911222bd444688bd02ce31441ad82a918d6014461242a987ea113c15483d280a3224445480510c5216347b880cd03da30e2644c9291abe2c541fa844e98a32a0453d8ebd162a572c61ac7550d29258e1fa8b148fe3198c2d780091a2610dc178841310c61efc5e2880d010e01fc04e89ed0fe22a0c2d9848902c24a4a3f8c7f114da277c2d9848902c2322453547f18f7e2e4c2d98ec7091205849f883910b6612242da80ff224e413c35d82d112c60d6c75a8837158a3af466e8a911b261fc42b085412b0d258e4b18a7e8f3f1a2c39f86659c4620f4a4d46638b5e0024689843705da0bc420988630f7e2f1440686bb00b20b440438845154a27ac4d78a75154629841c889ed153a198c332864d0c92226c03a835b16f624d486d8235196a20dc3cf49ed8d0e422a332c5b309120584a0646638e8e1d247a38aa08cbf0c1ca70400980b2198c332800913160034019865f28f2338c0b08caa92331bc434395f08cbf00243318665001a197c67a4371a24e0e741f98f39003a0cbc2da85b30186126c1b88101082e22bc8af8c508cbf002461a89190cc6199403c80590cc61994a8c89ed06ae122c6b98811001a24940118a091316) (ReplayFast.packedGroup 6 0x218c0a4872106160c6c2038be104e60fb47818bf9069a02ec1c183bb1b2e2b1c6518a929b2f549ca9b8c2b1512297c6d58a1684e70c6c0b9817b03ce498c1388273069e4634ab74be1880e0c6c54c8aa11546298454e8d1f03ea0c5e5fc834d01760eec6d58a188617218c02c879f086a104c406814915ce0c5c18587fd0b0a398a266cab314de29641c48a26862f2b543928316861701640a4800910c61e7c209843515ce2f8430a861b0c3a2c7431a9369054e140ca788019099a14cc04e8ae306163ef41928aab13ee2b1454690f10c9a1e142368b16864b11c454889e7149243c41924be182f6020421a95052bd630ac4a44ae7954a25b44f589af153254645508aa314c22a745438a4b0a661d241b1951118e211bc8a08d5e8f3f2034004885f0f7a1e7c3fe8be115ce1bcca17860716392b9e5f0879f0b0a2034004885f10c605245738b0a97c31e7c2c2880d0012217c3de877d10c605245f0880d0012217c3de879f0b0a1df4431814915ce065a658cad7152a32c45644cf9a0ae22842388a0d27b2123c92f479f901a002442f87bd181e1e7c67c86f31b2d33e63cf880d0012217c3de8c0f10c60524b268b0a981b4cd496f4b0b8f7a1df45ad92872c2a2524007874906c632d43eb846129b6156c585479f901a002442f87bd181e1df443181490f3e2f864ca8ae782f24d724cac6872bd6510c00785690dea426ca6d479f8012303c0a48059032e05e430a8ba10c3a2c7415393690f3e2a8ca8a8ac68f3f4da400c81ad05ce1334185866505da075c33c81d50fae3fdc076826d20d1199679f95fc899b2a542388ac885db0e447de86851aee15a48018fdd14910b9e550947b185a2a720cbd5eb250e2524658800e829321840cb800902922acc041808717c205240cb8ab30f3e1eeca9f82e70d121d8c95242e78292065c559879f0f7654fc17682e7001213345418a6f082a218c56d858100b226540418cf91b8e37b45fa85cd1c2a280427e8c0d0bc21994513926f0e623d8c5738a589bdb371c0048863032e0524559899515b613345418a6f082a1e7c67c80a30b02016472885d101da37b45008c0d09da4f0c520803f144e0e3c1ae4e519b8e1334004819702922acc4ca886315b62a0c3cf8cf901461eeca9f82ed05ce0bc42c089930cca1cc43a084fd078e4faa6e3c19700120524559899510c62b6c266879f19f201640438293095a17d4a8b8be299f32b2402c87bb2a7e0bc4552816119bb12242538c37941a2a523cfc197252a133600481970292450c5598581010e0bbe607899284f31a1c67c419785de021c0048863032e1eecace879f014609e461b8581101e54fc20982f105ce371c5678a6d158e4d1c1c88a3f06ba03b45f185d1095a135426685e1050233749464dc79b8e002404382ef10c6065c3dd959d0f3e028c13c8c372a7e104c17882e71b320bb4407858100b201fc33287ff0e624a8450084fd181a3ad400480a31ca23a845718ae707b93a8640785811d423dd42f08a1312e63d8c5168a4515cf002ca6c8ae716393dd62e884ed01da042c01a8f1114253ad64078059095a0a4c2fa810b17c53a864078581134a0d740768be30ba212b41e385e1147257a41e48a2b1cb65364749c0bb22213946407858114d20e441ae80ed17c6174425683c70bc228ec4b98a209b8f002404382ef10c6065c3dd959d0f3e028c13c8c372a7e0bc4173880f0b02016452e839100fe19943ff87312542280427e8c0d1b8e2f8c2e680ed015e4e5c08586150bea49bc6628841163a08341a94dc794ba29f42c080a3091212b43618229145e0f1c2e884ed01da042c01a8f1114290f1e2f084d5050a0a041e3820d163a53626ccc80f0b0201640518a9f14c22a741c8934714660d740768be30ba212b42f084cd09aa0a1414083c719bb07d41068b1d1ca130de95d800905de218c0cb81490f7601643cf80a304f22a645588a772b3a298c5558aad072210541ad807f186e08749a38a3519ba0b9c6cc87312542326c5448569141a11c42628b630d7a00d40fa8698993730345008e7d1936138a398c7311ff1366642a866499bb1eec772960d09fa2c74a5446658f76217c1768665254930de04384b08f3f002443181970f76344c176879f00fd304e5248a0d14a124d653a8a7b141a29ca0cbc0870106002449a819717c310dcace89cd1a5201fa0cbc2ef27e20bbc49a8009032e028c4078581010e2f8453f8acd2b6a29ac20a9347147a0d6c1ae821d01da2f8c2e88c2f095a178426a8a231ad23d8c22a8a5505f20a041088dc700fd2f861778935032e00245f0883714fa29741c88c1297c3203c209885f106e1df4051880f0b02020c0438a7d14ba34345a68489145e2f8c2e68be10236050c0a2911c982734341ae84891825065e49a880f0b020bbc04180870012016468987bf086e0bc4b1e8c2f17c6174494e8489094e17d40cb93f10fda2d7caff41978d0e484c4019225032e13225afc83713c329cc6158a7a926b0bbc0a48c1a920700fc7ba48df8b6e1af41af4879926a1e72331cb93216e309415b8c36899f3e1c3f8431196be083c03342b98c9a2e3a0a4c863029105468278b9313f62b345618a5311be132a0a4c66300120bbc051814904f205449f842798106021c3dd86890ec638bc9dd95672576410a0a8c0590b5e198c17782630292)))) (q (q (ReplayFast.packedGroup 6 0xf3c67c8a9107f200fc38083bb23550fe620a89c3130228f4ac39211044a3a3a1e7c4151c36323c5a442ad855a0e44185c83714b90ab60a48009101a56c494881ad051e0c9c2fb830b0efa0fe43a48d1f06c630b482b88c90fb232d42b082ad05fe226c43f88c5121e082486481ef0e590c2e0a48009101a56c4948885f07f2104c0d688c927da0bde68f8fef0e9244f4633892921e223a458a8785191e2bd2147c05900122034ad8814915c62fa43f682f70efa0a3c94881ad079e0c2c53f83f3288e1c044ac430b9e6a0c2c8af894492b32b8c5f48f350616457c4a28a7f14d640a4825950706b600fc0fa82f91649251646483f911d31d2461691170fb10c2e33288c9061629fc20a8a6a919300ac01385b713651996a298a6686171d2461687c30fb20b5c801428f8fda199418581ad051e10543cfc9e114fd0bde02c87ed101a0524004885f082610ec0d6828f0f3e35ec3fe83cf078a2b8c73a821d0dca1bb473584d72abe2514af482f714fd1e7e40687012a2613363fe944a851f1fb41478325949249642388a50851f2b8c7de892916be2abc53f930d158a2a44a83848f1d7a0bfc5a442738012052413983571ad610c418f87bd091605e41f742738012218c406814900b21e7c209843504e61a1c42c805720e214cc14788c9078a23a42668325156229b452b8389144923a673b85ed231a079c31b819f166a04848be48c9a5965162192c5ed15c60f141928929119226044e18aaf14d628f452a964321e245048978d9d044a4d8a464cae3079a24a44648a4912ba28ac8788be11dad23265718e7711921e1417f87df08aa075c8c6856903ca285a464cae3125239dc7de88c9060e25cc9088455220e0ff40eb81dd231a2bd45e88a17162a1d2c76b48c9925228d45168a3112b243c48a08af522be3c7c58a873988da162a192c96d13d626bc54c8aa114c251ec5438a4b1466426ca8891411dae1e14352874b162d0a3e37a949c84e71e7c21a8863029209cc14787bd001a2c2a147c0590292218c3cf8413086a09cc19284b3079a2b9c1478a03138e261456d8ad514da2b1c51f8cb107ba14cc63390f11d6a319c3e1912f0e720894a67428f91d2218c3cf843504e62b9c02c814908260c941e688c9064e0a3c56489f714ce2b144bc8a39072243c465a8be1a422264e3a5874d170d0a3e1478ad7274a2902147c32708260f3482b828f0a6612944c98981138628f4ada8f2b21e232d43aa8cf29327101c18d8d1f185a0d8c0fa855b08c22fe41a690a3028e052c27248c990c61e7c21a827315ce23a4209938511922b244dd8a6712f228e452895110d4a426c897914113252326431879f086a09cc57388c924aa2b5a464c8e90012218c3cf843504e62b9c80480590292104c192938515c62e4c5f09057181a0ae482788c91fba511c51e958706b60ff44c9c225200523a6431879f086a09cc57380590292104c19283cd11d2280c4e3898515622b6c56a8ac7147e0f7463390f1191e264c1938eb599e637b63a88e5099e751b45c382fb089d32c621a92d493272b54392926491d3218c3cf843504e62b9c20988e915ae2b243c2874919620c6c203899319e62fe41a680d30791364e878946c996329041838a6f071a272c4c48a591dc60ff41ff90a491d3218c3cf843504e62b9c02c814908260c9425983cd0d7632c41938ded250e2aac4fb89bb14ce2b1451c92c70a660ae41c887852422441c22a8d9300ea19e447487e10e9a10026f6ccb1064e218c3cf843504e62b9c02c814908260c941e6828f1bda26044ff8a3d2b6a43c49088ebd170e1d54728cfef0d2937b6203831b1a3e07d45fc834d0792365e0698080851f10d420983cd001a536c1ee88f321e224944a492111d7a0a3c68f4cb18012218c3cf843504e62b9c02c814908260c94571811d19624a1c55589bb14ce2b144bc8a3914a214cc87891410f0a1a949b1835a99632b8c08e841317c214cc4648aaf288e29ac51e8a5521e245041fe8f291c36500a464cae31a3e0d8c0408585166a0c8c0bd861d0b1a02ec05c80ed06ba268c4648a4497c310d40068fa929b641744a44ae7901a052400480590e023d6c03b84a50ffa326c5e94325879a2a944b689eb2a322a845518a61153a0e443a48d1f1fde0c941938be114660c1c9088d81220e159c5c3432594965144897821d15f909ce3cf843510c60524139877d0f7a0c2e006819684e7218c02c83251bda3ad41858cb10012218c1858665064a1e7c21a81490722394402c8ded080e0c6c2f681490e4209cc1f68f0317f2365c1a6432580b21e7c21a841310c60524573832515b62b1c5498a5715c611c45b193690b1e0814103832b0c52114433d89fda2c21312192c30b1962218c185866502921e7c209843520ae3ef4192928715562b144bc8a8d14a214cca8882b91e090c9602c800910c605243cf8413086a2b9c7de8ae3061627f404e8b35064a18749b449fd886a218c0a48081032d0c2e4318059061637b44fe8eb5958e2a4c750c47116c6163c0fa8dc781762fe24fec05910c627f4004830b1b8e05243cf84351ca33d6c72880810b0a05ec121861b25ba1b9a728c0590012218c6f6840706364b2c04095cf28e205ec31a820d1f4258b45728d97877602ec6cb4ded95422a8c54e8a870e922f8476b8a329b8f01642f6879f086a) (ReplayFast.packedGroup 6 0xae468f82f703ea104c20e8bf917422bd405d819902f616349318f1f040628ea267cb930bee1f340a480090f8a05f444b877f1a1a2c4c5b89149250e415c3f88391169a337c11882f71f36132e4618f0c84e714ec42f95cf163a181cac6417d8f8a225c03c415182722b8c004815104e623245c9868f079a052442284cb0a6605f482b890f128a294c5228e551a1a52345898231099d251687890570a662e4c4a28a69291a2784176874b0e9a283e6af95e50fba3d3a4f0d50b132b1874ae74945a1e2415c5c982b91e0a0bb48af874b1abe014c3ef84550fba23ec33c858b216a574a487d057172623b415c88e90c563f742c68a530182523457c8b1291db415c5348e55291a2c4c16e8f870b6a06e447648e9a0ae2e4c15c841d0adb2bd4176874b1da90bb682b8b930fb21f5c87e8d5e82fb00240a4813915c6054434782731192132c2998b930f9a1df43bf8785140a27ec53491411fba2bd444d8b7b0e4a05f451d82ed151e14ec42f8413225e457c11a8f1f20063924342844b0fc10bb67ee9141172631c41768d5f04da3bf42d8905282fb1a940be453b8fee1c3497f42ed896631c418284491e3e0bb2265cb930f9a1f1444b9149001a01e47d489251caa1dfc686948d16262dc411888e884e701644b689eb153e2984525877f1a1a5234589914109362be404e89b082a3016409c827300b22b8c46485f717760524004856d0a66132c209815120ae14ec5618a6714a23954686948d16261074474cb4318e514ee3e6874918561f6417f8eed0a750546170877f02a1132e49482f715862e7c53342f7925243c41e68d1f18ce0bdc7f7806f0c9a132ca36456d8f9a1f142b6889782f210d442f87f92aee52ba2b6d149250e01e47d482b90f861dfc7ee88e884e71f3454f8a611c0e1dfc62f413990c609cc09c93f08a6310e496a413984e604e494a44e1a20e3222147c31915f905b632685b503621a0a09cc28f027214c40b683a9073a3adc2708a108a630a3c3438ca510c605246c592cb00fa25120b6c139051e09cc431805902da2a844c089c313fe2abc53f8a5520963f74add91151446138451e8ff51e3a07dc20b8f512006323cac344e1901a2bb411f82ad23d62d6a0b6c05902721a1c14782730012218c4068149112e02140d6843902da217c3be8531132a138451583071b8a1f74524858b0de63be2270c929119206b41ab856d060e43cc84d890f08aa441c5c986790cf6079427085b51e9e3e524caccc1119215b484d890f132a2ddc79b84172005265665a8747060e1a1c4b28fdd16ae400c37982dd0d6625660fa82528a6325b44d78a75149628cc29883f3060e3c7484d841726e6115c80186792049225e40689450a661ef442f9071082624a415685311192225c5238a4914563b5c6e283070e961e1422a81dd1691225e46489290ada0c1c7fa921108aa441c5c983fd03ba324c5ab874b0f0a2c5a2b6c837145d14c653a8a4b1fea28ca156c23f242504e6147814900120ab41d4839d074e256421c813914aa265451e4139870601644318139112e0c644ca94db1472347c0fa834d06c630ac0058841107e118451884f90ada14c24cad1b7132a282244bceb71f52294444b8c2b149125661c1880d10be1ef4a058959063247141bd810d141d256675b89e1142104e654e8a4b1466347c0fa8138855b016414782730012218c4068149055a4a440d6843910be1df44ac940d15c220dc5628ae714aa471418c8a3d12e6288c57ec10d1cad2b86464880d0872217c3be81ad082e20dc4c08ac515ce29548e28a3d2b0e32d43aa900303c642dc5704ae7939256ec51e8a2313c308fc8f5495994ea25944d389e314fe29ec3a48c67185a1a843ec8561238a357c7ee8a46855b016414782730012218c40686bb0a661ef442f841312520ab4a068959063226544648837147a26045628307242225cc8788ebd08aa0fc41fa8a23111e30940ee83b1110a22341a681f504b23d549ec803a932b46dcac88081259633f24acc9290a6620dc4c089c3158a295482590f103fe44548af95972a0d225e11f8afc82730c648db823f25324b841d78d47027236cc13e42ad925229d44b289a714ee29fc53d92d7297e3af487882f7185611ac7f780530c9a241c24f85b2851f09cc43193f1051e2b5c13988da851f00240a4886304e62034ad8828f128a0ab4571889707b9243e3a683030fb113862708f3c87f3223458880fd027d0ab648795a104e60a3c004814910c62034ad88945055a243cad18db1043a25643be8995112e36c40d683f8932b06b40b68db107f343c441b83f8928b1a1c406800d00ae4c9c3be86f31329243e0a4827300122034ad88d73035a297453f8a77134e2594156828f121e43c41ad821d128a225c517822512b21df47b34959901a27b24a2c35b21e206b44f189a712ca291c0b6915f145e08941108945191e3d42487c1ad14fe269c4b28687101a104c20e885f0efa251444b8a2f196a426c5ab87470e9a1bcc358900308c23f2244bc6870dea4d4c84e890f112d25160d689a712ca291c7ee816d1e9628ba0b6c6870dea4d4c44b816d172e419c364490f82da2e5a156c05904e61fb2147c27310c64fc4139929500b209cc004880d2b62218c0a4828f0fda4a440d682ad138627fc5578a7f14d62b14ada84151d7a0d6c81490f1043a)) (q (ReplayFast.packedGroup 6 0x1c8c42285f710be104c1fc83e52a0a45240068ebd16e2249444a8d67121a12644d043e589fe4b2c1f243f9912e050403c84ff22360f969679121107a0a6c3a042238292002402c82230f724beca8c83ab80fa2cd49548d39221d088e0a4800900b2225c11195190fee1fe427f8ffa844700240a48059112e217ca8c84ff25964b3c30d883d07c90506406922f0f661a2c21a8c1d00ad04e64478c2510e60fe407e9088816b084435c40a5814a01640a480b50272098c0048d6b10c6132c11140a5814a471c052886327e2029405a80090272133c43191f500b205246b584310efa15542a583ab063e10c4408805917ce1b04549821d196e0e0407695a9076a05040a284eb09ca1aa438c44cf8012052443188110a62556a1b8cd6b10c61f12052c4cf014a306a073d10718d1029602c8139016a133c60183570012052405185ff0a661aac4648811014a27fc53f80e706320dc42b6853b10be104c35084e30c0e28f465a8fcb2421181e1d786068d430e0c1d390f5147a251c040821101a648b2271c78b09b2325428385672a56002cadf4371816a002409c84cf029217fc4089559010105b601f91aa82a33af45c9864d1e72542c0b685b50cc6054407d90db1621039e4ff8b9311922954825839d07e60dc47ee911503ea039c594846128e618a433b90ca81cf1f34a818f46814b14cc5c988c90012028c3e688110efe3434589817d0912087441b957b014a0c9c073853b0b76217c51786a108260e9c91c874b1b25039e3e6881100b229eca5f95590e920d8c61681f50d4211842ad92e125322e24271840f027a039a052c837148e14cc589821d0efe52340be905717262324408839d106e3f7498d80a508261ca4176874b141d1ca63e6864d2a1605b42da815101da03d4350837d076a2852052c837162608743bf8b930a6617dc394838101da0292394c64d0b6a03b4a0446ab80b2133c3f64607842216ec7d3453b8632016429d8b1d0c6e18d442082130f820d4c054916c8bff1f3440887c510be10e494845bb842238c4970456d8c3a2c7441e85bb0b1514ee2a892cc89b32d240ee8d8f02d9133e09c80b502921f340048d6b0f8a132e2a884d917a50296a63817d291a415c7ee82ed0e960294af243ab880e37ac5d0817302f617fc139c2bd0541054633a8b20816b054405a886315b502d609c805902a2098c537814900121f3411180b525920e3c1c68a59144e290418d84071b2e4aba05ac009029204e40a8805904c61f341118a6f15ae14cc02c8263156609cc05a8ad0862f08441dd834c816b29645038989075602d2139cab300b22a947ee853315a2098c1e68a07131200242fb82b9062e4a2c5208dd5152a09cc1d5c4130efe523492743178f9a281c4c48ac927260ac463380fd014b030c43e8dd10149088e3e28897291d05460a8822310c62b52111c151238e054411188630755088e0a882230617218c53642238722052409c815123ea0c2c4648c6316e20ae45c98059062e1b04a468b4d10c60f342fb8a03147e2bd45a18af911720d7404e84130996295c18d84071bd62e84725822289973f7498e431790c6280c18b8a570636101c501831714ae2dc415c8b9311be1cac39480f7144a132c11486bd168628fc22f83bb08d60d341088ac6899703f407b888d11462e4c3618499092616c444c912703e60334ae388a4862f2dc415c8b931fba237c3958317045e0d648af8f50862f2e4c36185b118ad0c2e02c82a590c62a8a0a8c13900b205445508981138627fc5578a6b2b6a2b3415c8b71054a29fc20a8da718d60d6c6b68e1b21e20f3c0028050854b0f3456688450bee0a9417bc231083a0d6a152c2b913fe270cae24151827201640a893ed054a2324579830b0efe415c5b8948d162639545c982b904622d0c57a85b511863e1c3a48d1f215e32fa152c96d13d626bc54f8a7514c21dfc6d380730c9232b20a8c7cd027201640a4800902a225c44f789b31532298cad68aad07222d3451a8b13046205f417b8533054a293418d8407062e08445fc834d01760eec50d81e5026203cc57a8f1f0b190c5e68687cd1556497c3a48d1f185611ac65f849d120a231a152c7cd2b5a2ab402c8a9902fa337c1c889b313de25c40a480091e6a0a947a842f78f8a225c8e042a5835a077420f91c104da06ec4ca867e82fb0c143a687d882a3054409c82f71192101c18d8ae900b22eec18b868f064e0f34422817d0efe2f9ca468b7120ae132c47690f1054a01bca81899305d90a9687890571f0e0a940ee856c854b3f0c22a830528d905f6203831b15d201645dd8317064e0f343e68149001227ec534817d057214cc15284cf21e20bb43a5874d170e357c22744cf880e0c6c20988e91742060c0f190b702f64f941089262854b0ae44fd840706360c9c1e680090efa1e1457a889b11ca2214152841321e2133c908897308020adc8ea8ed70075133e51d8211069a2cc41dd8a20854b2e8442f81730fee2e5c63d861d168e0a9218bc40706362a7c5308b1328ea084418b42f782a204e44648059064e1f3435584070636133c29982f707222b9479f8d1d14cd0bde5c987cd064e0bdc72a877f1626132c79f8a670d2a543c65a87d921b60c1466a44cb8efe415c589948d1a1a0ae49458cdf04621fc457a84cb1f0d0bde5c985f7080e0c6c4fd8a691586) (q (ReplayFast.packedGroup 6 0x132a155c05115560024052814102924704531805910c62ac409f8aad014629dc0d68a99136627bc4b88391082a36c497984b102da2a24adb8c9b149a3b9442882ab0ffa5552155d3450b0a26720b6ca0d08e21af47e482cc827f218c5588a77136625c4406922f0f661a2c20983911b62087437686e509561c044ea8a351cf60c1c112934507ea039caae87e10e8e532a028c0a5001205040a48051027e015c3448487014609d40fa816d06a90aa653e8c3914a5053653a8c39149504fe052814100a204fc42c814c84d3357ca83414d814a0024431814900a2015c0a68141027e028c15484b104d220441ab814900120164504800d13164a1ca0383812c2a003cab98b7d1cfa2702154c0090292015c03c826982da1ff4aca416d994a01f20a6c059014a00240a4805100ae050409f877d01462044a8c8a9f08721b04a97821d0d7e12249db838106f203b408683830be22864af989e4827f00240a4805701462044431805910be14c421c84b1001a01e409f845f001a5464b0a893f1cfa55ccaf5413f96fa1ff43a289b51ab5015e408922f0f661a2c21c805680a302940048863028201640a4813f0efa1ecc051814d0d121d8c13a8c6d0d62260c23084b108f61d0c02881ad02da162c30e939f165505b65308a9f19be0aea0a6c0a50012218c09f87b3029205040a688c901461df439188450bee09a44ef8a6914da29748a48a6716e22f9c36081ad14be087435f84890552105ca878b3d05aa089c51682ab070605b487b42abaa0e1d5475e948d16e22e4c67a90f10fba57949cd8f790b190aa60048a671d7a06b453689df1726232457a888d0cc60aac1d382a8855701645168c9b00fa459c7c042a9860e32d422b875503c62c52134cb9304d20ae41c884151b6224a487883cf159e2b0c75e82ab00e608ac17682a885572b3c61d82aa85db2e4c17684f70eaa3baa134c2b913c629f45b8948d0756359a0a6c0590f661df44b689eb135e29d45308a9f0d7e126c6d3413f828202940a48009027e053413480a309620cec22fc68920610cee0a08009014602940a4843b2172132c0d6841310c60164464833b13be29a45368a5d14ce2dc4ab98ebd14be326c73e83dd145a00d45a48307044e095a19dc5f7108a01640a080a50012218c0a4843b21722e2c2678b931192028c26584ef035a104c391839121e224a419d835b079e215422f44cf8ffa47247498cea88bf052421d81ad159e2e4c2fb82a904565284155433b94fa2a0453d8b712ae63af46af8a73193639f4517803505cb08a412b4269828202940a4868b04d21d8c81886a92a8909a6052868b101a053409f8149028210ec209886305ca29b452e8a671d7a09a437184890b66192419d949f15c50cee4ef8961134606b48788d5f2a0e527c5224269829a02944318141027e104c0a4843b05ca29b45338a5d035a09a4255845f0e020f72134c0a50292050421d868b0826058413480a502c2050452e868b101a218ca11833b148909a640681c500b21c0413382690bda5584981949f0c3a184222fd0f11d7a277c4b089a3091212ac2d985b70e0219245168cf51abe25cc4578455020219dc04f858c85cb1a2c406839116720e44345880d10c617dc1728db106ba087407e86ed091212ac2d987011956382c1128e1b08aa28fc33c87de85cb0e440d685f705ca2e740b0433ba68a161401842e5872229ec75e8a81125223248788b93091212ac2d985b7141a1c0432480f701fa28bc6af8cab18a208944418bca829b0024052813f0292050421d90b9099613bc0d6841310c601644b689eb14ea29841c8833b014612c454f8db106ba4aac118822f01fa0b9444c86491686117c23095ed0299132e94f955d0c350cee21d81c517161a2c19d83f98ec6551c354903086771a2c406805914c229d41c895d91b62087437686e50956134c26b870102aa558464f833b01ba2c9c580955d299504fe052800910c6050402c8149245e217c3fb87f90ff604fc02843cf87222dc45c983ab06b6369c11886bd195216ca1d5c415083a5712154cb9313f629f45678a69269e2b0c1c890f11d7a0f3c154846b0b16117c3ee84951abd0aa61ae80fd10ee04e445e816705510aee277896d13d62a7c53a8a61072210541ad92ab06ba08c407e82e5113219246a9845f08c23b7c0a6ca9d19361194543413f835a028c123807d27be02740bb861d0c6e2104711898305762b945dd814d0b1a162c05d80b906a603b408385b7027e3314308835d08b20d7ca7f8af9269d053654f8a7514c21054aec92ab020e09fc140814d03a90146b0891491ae654640068079001e23cc0118925072243c46358db106ba2dc415c823101fa369c02883ce828302940a480090282088e1fc83e5291e10d41118896828302940a4800907560f940a091c1086a132a1f2c7b907c9132e1fc8f1b10be4704111c22300fa1cdc5e343ab87f20d5c218831f1e36389c92b848b163a13f40bc86168447443c5a54141814a088c3dc877d001205240a083cd0e4621142fb88c9075610d42678078875700240a48141079a1c8c42285f709960eac267d149001a2dc415c89250d8208c4ae244cb80f2446c03e9121255251fa111c009014a0fe4111885f0d121d8c707873f22aa385a1fcc7f90ff6448442a8e268447002444b80a5044605245c988c9079a) (ReplayFast.packedGroup 6 0x9fc5f1814902be07140a2427f8b0215345e9415f901e12a43de922a827b0294028880f0012218c2c0814900b204f43dc84ff17322bfc78d83e51bf2057c30e8b1d107a104c166848909460a9c3a0828905aa09fc1738c1314ad0b9e1f983d284ff0a9454e82a3150e327c34284c30aca09248b0413d814a01444078009010a16040a4827f027a0b9c192854d23c60202192d55916f90b9e09e827f00a21a348d3413d814a01440048085029204f4706843b2a7d04f613f80a5010a01444078581001204f40a284a3246238520a2c80f00b217d4292413d814a014409e85e12ad504f600480a500a2203c431827f00b2160498882e706aa104c1e78be30b9a03b40a2813d04da0c94203831b069d0f3e02c800910c61604244854d2bfe12043098d0d0c3a0eaa1aac0a500a2203c004886304fe1c5c2c081492a7e1df42a885552bbe1b043098be30b9a2d3410e8b1d0286051409e8df32356402c51e954f14710b9e5508a9f15461dfc173427f814a01440a484a904fe478c904427f80a2002440780a509522f8c076908f0826016404295b104fe046c87b808b1b9a2cd458e8635067758b4149835d26b10a4e71c8a6084ff12a45f181c5821602020a0c80f00b217d414940a5814a00240a480510b02203c1318141038a028c19d81cf19d62f8c2e88b1d095a131c7098009029201442c0880f04c60cec21c81c5014a33ac58e824704fe05040e78be3095a0fe430e81cb0bee21142d781ad10c6104c24482a706aa4d1459f91c886ab43dc5e8928d251e0f3c3c4878b29fe531c43f89270cb619f43e980e684ff014440780090b020524131833b039e10e40528141038a2f8c25683f921ee01645e88863091233ac30e8413035a27ac4d78a7514c22a7c5518a9d04fe366450c8e1b0f124ad417c84e115e90cee004814900a202940a081c501461604407826300b254fc19d83550d1209d42438c6d0d62377c1fc847b276e2cac9b5960f0c6e0454ae1435580a254fc3be8009014a07140a48581101e098c02c835502322f8c244827f099612cc1fc93b708be0dec1c083cb043a0924362943f1585132e004814900a20714a9f877d10c61604407826306aa04645f1848900b209fc35f8481959e2c0c5614355801201442c0880f0292098c1aa9229005e2e3209fd2f9027d0d560e280a500120144a9f877d029205042c0880f04c612241aa83f9079e117e2c093450e6a3e049b543f9821e43fa1e7c3cf0d7e4d3c94743cf8d7e29f21aac1c509590cee3978ff884ff1afc54f41c58012052402880a50282218c2c0880f04c606b42d780590bee48bc3d9868b00ae104c0e781c519d62f8c2e8861d163a18dc31a883d0912129c1538e230902377c9a2954726d617d41448ae3013a02ac09184c9049209fc16a833b06aa0eae5498b2f158d0d564948be9054e304c1f98f3707a6059c2c588bd205a21f219dc9290676271c5368a93158e3afc2ae8b1a867724a46098fbd07e63cdca8383d305fe1f4c0b3867d117a150c44842d5926a2a0213fca7514c22a8c54e82a3150e292c61f856522c2130a0bbc357129d02960a480510012203c052858104c658f46178be302ee00ca131c00d26d50506407858122420a6c20491a126d5029602880090b02303c407936a80a305240048059014a05040288263101a48bc3d9868b05aa13fcab2827f0e8a2b6c04c86ed0912129454a8059154a283417642d5814a0504004805900a2098c0a4868b00ae29bc917948f039607143d9880d15062acc02c8aa5099613f4176833b05aa296219dd34500165574a658b010356037480842d5a5920b52176c3f915910b561f9832f140e272c15d861d294d0aee3e4858a84ff13fc3458b592aca39fc04c86e484d31e2c62f415184860582028c0a500a2054434487631c8505460048149014a050402882cd0f7213fc77292f110c6016415d80a304fe054453b8ab1149a56dc5564151919200240a482cd10c61c8c42285f705aa2e4c0048149059a1ee427f8ee5082614cc43187230bee09a40a88a03158e295cac7839d1fba250461c415190c614cc3dc84ff1dca104c16682691726028c97880850bee0bb44ed8a512ae629240a8838307523adc508803f23564b2c1b988eb0c35054675e8b930f7213fc77284130a6643c40a887470eaa390c3fe8b8115fe027430e858b2a1611acaf241519d7a543c34984d9169211ac0a886c085db0e747ee83f318724454a83915f12520cbc17f80c31ea22bd40f788b902ce0f4a134cb9313f62b3c56190e514a63af4878911504d10b565c989e3150229ec4388a46859b1ee427f8ee525e24c6c04282cd0ffa1cc457f861b0e82210494e898306a50b3627f87b9010a55943a28ca5163a260c9cc928284ff29d42098a4b193e053409f839d07e6541c0fa83b5065e114417c827f050e02ec0eb8373007e17b48ef42bb814a01443dc8009028213fc772868b2aca05b66ad8744827f292c7b18a1880a301440528009029204fc02b8aad238210e4408885f0efa1b0410e8f6f133904fe028814114ee02940048a63027e1a241c88db1043a05b4051848704ea2934155c1f5236505b640687b313d904fe0a0805114ee298c0a491c1035a016454c80a50012218c55889b313de25c4555813f01462ab415584132172553425883911b6205b45448c9b10b2))))) (q (q (q (ReplayFast.packedGroup 6 0x296c5428f610dd923a67dd905b29462da4221411b8bb62024123882d076e2e14968811b202618c47f481d11b99046e12392d11012176c5c2882d076e219c08d863b272e31e208dc87708f2046c4048cd90116218403388eb05160454058800d11d221045b4837e91d7176c2bd937c91d303b443080b105b63acc461411b81da21842ed857b0c7e07446e6811b0ce2169c04388410886360c5cd88c291cb29145098fd114b9230e52d8a71182a2a1243bc5db0fc621dc3ee42478e16230c12348db82221f72461c5db0af620244618dbf18f2035474c48c38bb615ec40488db0ba6042c46148df81d24ada46dc0650bb615ec40490630f823a62463c82f10622aea42aceb310a9230e2bd8e9890ab3b0454242478dfe209c38a886110ce176c2bd880910aa45a43f192b71b7e210441e960527561ffc1238bad0ba63a1c04b873d2045091e42a91691b7e1bfc2ed87150fc6209c42093ab0ffe0834970857b00865814738886110ce3024041824704fa433481148558dfe1c5438587dd10ee21544048715104e1bfc3ee81172c4122969d5806690ab15ec2ed870b0e2a1bfc3ee887710aa045c98980e4912f404c3188fc68fbb176c2bd88090fb921de2ed857b10ae21c604281d1095a441242bcdcd10ab169c3f6c63909051f8e2bd88090b5247bc05387dda0ee2eb23e4d14716ea34640538115202619c4755855704ca46723e0c5e90afe2baa3b8c75323351cd65388d0915a51cc610980668e5732f453847298eda48f2376c3f31ec63bd4a4b8a288da307d419a448d891a124457b41e18c460782355c45909391aa64188abc89af135c73b46a18c822b3c6088a93292e20142ff466d88f216b2331c68b0dfe2762303c8610bff20c456e45ed9a8608fc2ea86ff028646aa2e2c471185116de92e858e83bf113c22882fb03bd15b60e885248a77163c553453180ce2e5c6e745258cda002433944f98012022227bc61f0c820d2a096c3a30259138e34386f30d610d2e2c58d230cfa11841a544e183ea1a5a26cc57f12ed134e38485e51a95057607183bf0bd23c9c0ae44cf9d5e3392265caa7029a132c6148ac089972b745218aa715962a5c1378e410d16201c6e28a0d0efa1224a65873f1f0655744a89345131512be2438d4328f1121e25783bd0782121a257c3bd078212062408ac0890f296c5148aa701d656ec542448194b628a48fc8aa6878f21a40f28a7101ee16bc1c784af0bca0f1c80943e594b62a141f99065154e18c42be886715ba12047f58a97090e0f944058f5f10061a1c3448ad31caa2b62243caa7156a2fdc4049169105a016ca3e448194b62a141f99065154e15f43188481156a2fdc404916918f220b4a15851f20c64ea2240ca5b150a0fcc514839b1c0a296c54283f320ca2a9c2409013221236e42f284828903296c54283f307ca202c8328aa70c6215f480991091086179404a94bc87cb29c454285af082a51521e7ca7114520e3c07b85af079e0f9422fcc6b15090f964338add1452079420380eb0c62210c1f2843b077a25cc521443b86360d3c7d080e30596019a1f2c0eb080e18c4421857d145214b41e385aa879f219c2098f61063637ac5d0840701d605cc318857d1af20f7c421861316020b04741877b1e0614b41a688290b490f1e05d813086e31f8c4214355846a2334468886f00ea192424a85b286771fec3ff9320864b002453c42ef90ae21640ea42eda682174a173c7b90f6612b216ac6310c8a29e2166c6871c6d0aa615c8ab484ff06cc0d8835c844720bc56e415f8012057c9608009038b20dc542415fa5822b620a6caa725122b2a0a4c38f144d050610986b2814b28244c58b0e81471eecace4057a45e10dc02b40598dea4272028c00d1291002643080a5028201645528051001205344318adb014613fc6fc8489094612a46ae8c372985028e0a68141014a01440a48009291e028c02b84392a7e1df408c8be309122b449db8faf0f61028ea478a83101e29bc0518be3021e073c513953f08be27a452c40a38912057c5688cb31506203c537815f2786290420a80a3291e1604a9f81cf19d6174431a883d095a17845138247071e07941e382f908a9057ea47886315b60164552922f0f661a2c0e782ed19ba2f8a0a6c0a515ae236c0a0c0a500a205240048141086235ac02c8aa50b02088c0a685510aaa184c30d8be30c3a2c740888a272ade37cc60c8a58829b0c7c6b5948f06e2051636f87b082830294537805102920024111814104fe2f8c076814509f2154482d94f1272e54fc8d0817b08260a84b168fd514b105162c08bd2828301442c080090292029411182ee827b1dc43fa40a5814a01442c08009027a05140af8e0d028213fc3448ffa8283002402880a5028a057c042880f029205045fa91e309f253c20a0c00900a2029409e814502be07140518581252e203c431853300b21224251854d0b8a0504309931b168a187441e8c0523021ae41d881f5029a0aa4a6386bf0d860b7c50294ff059a343454089852a9628fa166d04b14fd0716042880f0b0212a436884f917e9057e2c0958d1ad5051609e80a500a2203c004815f28ca05120afce0d25e254fa0a2c0a500a2203c00480850b02052402c827f17c6173407681450bc238549cb90f70116302459a83ef163a18d4209833a828b014400480a5027a) (ReplayFast.packedGroup 6 0x20c44999249025902263e3877d108a0034418882f1266014404483570e521fec925812c8e531f1c424807b291e02241c8835b06ae20bc028800d106224cc3948033131625fc96a80f52a8601e44f286bd11ba16cca3b91c0811320bc028800d106224cc3e3884900f6211439493010efa00cc4c5899922ee2c3403c80890f0e4b543ae89192bb60e0c1da913103ca11541ba868292331fdc3fc8817127a23ae29291208f8f1ca4194c8451412262c0069301109e20c44178413084224cc028899922ee495c8ff838100c61da431a84fd0fee513c1944729908a003431f864b0c8a4704499858104c61fec40b8443106620bc49c94d100a10ca6887911881eb1bec194407b90c203d429291d7001a219c03d95eb0e52201c37e87c68e530034418882f106624cc02889391e4a51e203dc0f523820034433800f00f601e44308e1d23ad01ee394807b23ad1ca6006803313161bde004816113ea065e41a805080f700340cb89b1100e20bc03d883106de32e44994197801a219c007856901ea47042c38c2112660024075895723ad03d607a882501ea178c89885df2bd6003447589b110ce003c0cb947913ea1a7630f8d3e832f03d42ef800d1012219c019898b0f8e246437387b30efa065a07ac8611012003474c858101ea27d2269c8070dee3c820edc4d3137904b600691d7106624e4221883124ae24ca07ac83123ad039623e803300fa020403f802d01ca1c14394876d09d2139c3fe85d90bce15c48e0913101ea04b42d540f58c3a18c469b89f481cb020403f807d01ea1a2402880e50c622c7a072c0f50d0e1ff43fb847d13fe0dbc0198081005a3e2c2d585e701ca15d4273869d025b210ca6c910a81cb00bc03e808100fe00b401880630eee03944218c7b1b660d241a2963104fa460207ac08100fa01fc23e836f005e04b407a806300ca1ddc2988b190d6e1c3403c94db042a31ec49c9301134a210c4cc83431022460207ac12d010201f403f847d13fe47040078033124a00b447985751c56139c2f285e70de61c34898807909f2536c4fa85011a464594329849901e203d43d18b1300a21d8c35b93252b6504b6040807d00fe11f44ff91c1001e249447980230c3a18c46df863913ea0a9ca4c8779261238ac32087090d6e01e42f3948f03ea084c8988fa90cfe078433e81db0ace04b46919003184a1264af149ffa036176431c8e2a93d3203403c880f238200244fa91650916194c00688f3124a348c24c8b430d820ae43208845079a1c8c01189e9030a1e2c4fdc86325a9061633e867f1cf22bd42b388b9121606144f6c4f50bf927a6479892509322d0c36080230c461884431800f0f16311a49ec0610536388a46ec5250012003401988dd26be03ac98048dd801a24fc292800923ae4524210863f291e24f44d89301109e23744bf8787102601e246ec00923ae18fc1c8882f00a243bc75e8421109e386c893800d124a23cc01192d50eba1fbc63d8fa922be309458a8f1911962374349869521b6326411a83090fd61e5c6258f52927b0034a4791490722149400491d7084217dc49288f30c7e161c49e85dd22620794668845508a23f0c0c9862d055e3e6249ec5250b020024006803314124adc92880891279279600491d722921084221882f2602213c028877d0d12443c717905b1c2d24f68eb8671001a24fc23086930d2e20bc419874700a224e40fa91492c2a523c4c5800d0fde31ec7d4838b040a24f414082f9084221b24f0cc4b1aee34c422b49d58b5214ac63c49c38d161e843b0454b873e152c27549c19026172c0e895f0936b1d3482249a18bb60efc0ae80e11e8526768ec91b6932b366c3744993847e1bd440986871a524c9a4bbc7fb0ff2038c8a849638a560d4c0d485a30c7925464058bc8929f421c2d349499582251e3f98ab4928b202c1db8e4c928327cc0048a0a921f192c3208a7100122992482c83114e123a61fb896290ef34b439e48579ee628223e4d5d1177d1bb60e584408dbb0fb41f381cb22891a7e7b0869f275916f67398aa88b431084532428b8d3e0d6a123c5930b424ca20e0c52b00cd06860d081c103cd046e99185a88117176c2bd880910c2091c41692d1170a0edc04587c902360a2c31c8631108216f43ff868b090616a49cb93a9175a12a43388da5204516f62ed857b1012200c24185a9015647ba145c11b048e4b4443085db101220b41db808b0f92010c5c288670af645a463c8fa3112e16f437684a90906018c03280e5051602ac338808306261b7414046ed8af6174c2e681d110ad16f66ca84828237091c2ed8809011615ec376868708fe046c63c8877041e16f403348778d0e15ec3598b970b7b036474c411b9b7e20f471a408b8bb62024123882d076e4b44430811b0dda11f43ee808b18f204564388dcc8117022c2bd8dbf108220f410786b304ea3a643ff811520462da42de46ed848e45a46df883d1609046e2ed8809048e20b41db8b8525a22184433857b023645a42d492b723de18e46df8fbf014e02ac9d48bad100634b431f868d26aa4cca08dc24725a220242ed8b85105a0edc1c18867023621dc4048b67094621845d688e90ce2073421e84790dda23b682d914d07d11bb65d6863f10ee2e6c40486ec91d318fc43b847910c2176c2bd88092026225c3308fbf1e4623a45cd86ed95ba)) (q (ReplayFast.packedGroup 6 0x296006802d23ae20cc49c8831126620bc028857d1d2223aa044c07b291e008ca6d83a7005a46248eb402d801a022449f807b291e00244fa802329b600b47d483a1040a0cb441c8939091608a4897844504a500b601194db005a1d1c6be8051276627ea016c6bb005a05fc05289fa82ff01ec01194db001a45244d28939080e0c6c5fc8c7b19fe02ec30e896e814b008ca6d8a091316204418c83812302104c1d88973226100b60068089127e008ca6d807b00121aec019802d03ea530410b86970d2a0194230850110c6003c38c87490aea014427387412bd61df46e24089801227d401194db00f6523c00680891362029424583950452187c2c680bb02fe2fe40fa8253060e27ea0bfc00d011226c400489f50046187c2c58461106a01443b1868901ca1adc280812580ca0852072c7630d123f8a052c00d001206d44fa4089801a008ca6d808901ca57ac1b7800913ea218c00787f3251647048438051101e2f92044c00d01ca57ac1b7800913ea1aec504898b133220441c0885b0fe6470484386d480470034019898b0112475c0119287024a029403c4125901a09f2052c08923ae003400489f50d7602940bf8124814b003405289b10112475c0198a092382421c4078b670daa2e44394417f82fe01eca478185225e08bc118826d0112475c006800913ea2494479914101fa2264691417f801a02944d88023250e02248eb8fa90422065c8a4817f0fee1fec406880f168201e48e0913101ee353c5d595ea82ff262c006803300464a1c13e8079032e45247d48211014a26c41b780e51d3e2d04af5913102fe1c1c0078d5123821b540f28bcc82ff008c9438fa9042205fc0068185005a262c141828107760be481e913084fb1bd434386e8832f02248eb82490e6505fe04491d7049201eca47800d07220e743998998804701eca47868f001a02944d881850112475c00489f50492249401688f30046262c1b78405001e065c0bf8327073a10fc4218747296e237413e85950c824594691895722620ed48a4912f2206450407e90db0fe20d524abc1850112475c00489f5001a3d8c895848b1271165600680a5136202248eb807b006628244c591c1210e203c5b3936b1722165495648dd858e0c4a21fc00d02fe01eca47839d064e1014007868f030a00b44c583f11e2a36cc197844f08a20cb4140827d01760bfc0ff843f1c8e44c221fc1d7001a01eca47839d014a26c40c28249124a00b4479802314120ed426e815522921c5c2ee912f04da09fc35d91c104a303f41aa417f801a02944d8836f005a28247d4817f07e210fc89883bb01c209440a9443f80f6523c0c28dda82ff10147d4817f0626065c006800f0112475c05289b106de1a3c0c280090492249401688f31316210c3a38d7d00a2389421f877b1a3e41e428381f512722d0413e92e122620e0c8a481e51fde0d6c22890db07ee472a0bfc197001a1014007808923ae02944d8836f0d1e00244fa806500c2083420694d902fe2d0497087471afa44c48a48e8d213e079489584612c62421c80d880f26d62f34af54197801a02248eb800913ea06d404491d7001a002405289b10c72140431d817f1b7e27d49aa8196880b022443191d6814b02248eb800913ea187c04491d7001227d400680a5024b122c0da40a5801a029449c808923ae002441c89f4814b04946928fa9014a163405d8407255e3344898412580f6523c1c880a50112475c00489f5030a0034019892511e6008c4c5883500a205844318079001e16347a7858b01961184897915f045e430494387630d121ac438688dc814b02248eb807b291e0614124800d005a282409289990916204449c80a5073a0fcc00e858d226202ec1da909902a50496006808923ae00244fa8125036b20e449c4125880a01eca478391030a113c22881b50112475c00489f50b1a06240eb80bb001a00cc492802d11e6008c504898b106a0d6c1ae8e0b00a2027c0928161226201e40a9822f07763ea48af8956880b01eca4783910112475c00489f50b1a02ec00681850066249447980231316063c202883506b60d7402881bb013e058403c8231045e255e7b8853f16dd10161f8818507fa0abc7d48d2508aa4abc0f29130830b02248eb81852382203c0068033141210144d8908717222d9c1318729a26257ac31f81e517b227ea202c07b291e02248eb872909160e442098009080a00344fa88f300463cd430f8957088e111434289e113f5255e04491d7001227d403d948f0e52122c1c881852382104c202861f0b1611842c6800d124a008c19682bb03ea4a1c4ab897f0d6e1a240cb497f972e1de43b1840b1bf9255e04491d7001227d430f880f001a1ffc40086b70d6a098c3b6870d0c7e003c46ecce52bd51ca603d81852382104c04491d7101e0924a478a091316003449c961106ee02941c083b507e61ca20c2c4130112475c0048249030a1014b08873390220292202cfa9001a10145d0873302fe067463d41858112475c006800913ea16bc2098033124a23cc011898b11ba24e4245841d083e20d4028816100f2194c2928d2322ca1fcc32087f1093257ac360877d030a217c30f89e91362039494348dd8112475c006807b291e104c504898b16120fcc408837707020ed4394c36f249910160068fa91a4a0fbc0bf8061080a37f2096ce630ff6) (q (ReplayFast.packedGroup 6 0x2a1207ac0330d16018c030816b1a5a0264a258637255218541918da480631a2c3ae87a10e7a1d9437d8adf04a22a5c63e87f522e20be4187803100c6069c52d810720b6210c0ce8fab0886021407a41a780c61fec00594d90352069c135952281eb018c3fd87f90eba041c82d8da501ea44845658ea31fcd041e542869f2a0d03d6031905b1086187431d876680631d743d086fb0d161cf41288c7d0fea0c3c17c917110262ad43b28a7115be0e4439f8067248e148427d8eaf0cd6210c255800d07e203d404c803107be0f5c22b81d703aa041c6c8425190262ad43b28a7115be0e443ae868b0f421cfc37d86bb04a20d2c514803f0a3a0c3c49e82bd0d3e2e74146451d956a1d7439e8067248e147c28e8eaf17710d2e3ae873f0696210c15f924708bf44ac560434b8eba1cf42908067127a117a128cab514e201841288a2901ee0d2c4218b1d1d5e16d21a5c063081e416c34f945484a301840318ab514e20e441248a0b139e263401f87ab14b645041a5884307e2416c542828b18de370c724825086972ad430e8dbf163a2a9c5608eaf06951eae031800b2a411d9e5978aa68ebf1e84345875f0fea147439e4765902a08fc37d87268e6f1eb43d5800c8e67129c9d8920a8e57291463a8a2a8e532e6427f865d0b02184c0ce8b011c811c9e345907a8def20cc41c8ab500122aa236ac68b1c5116566b8885e8a5715f4404916918f2200c7d193a124a618620dbc3b1036d122e6dc8482888b07fc001801b065a063c7cb443f875e53dc6df8c7a838f00fc78481111992071c4f8443d90260ab44c9823f15da2d4c0e793b706f905b6004816d0e7e1cf46ad80651a5905b600487650ece34b40b64405804e00a41af89a286e71c345e0436f999a38f426042c18fa2115a0c2c4390019047e8248a3680f7047c2bf807a823f1aec08f80db00f5047e85680af069e404c2d38fb10c76209c03d961d010a060408f40af880e0c6c430886700f6061435d80af06e60b042bf80db087a0d3c4bd83b31f62209c41480650b52496c24181752c3a0b2e0438442858302bc1b981850d7610fc03d886101120c6c203848b2ade02b406b80a707da2da416582c100ce2c0463d85210a4e1014401873706de111422180851b4a48a42e885df09591116203808910c2219c03d843f030a02bc1b98413091602b4053956f0596035c5808c7b0c3a0c6c1f682c100ce148429386bb080a200c39b836f0b5e0ecc5b29135069a097c5c2927f088a2fdc294c14d0b15111613e8645157a287469f8a8a86df3abc335903b06de4c544dc8b070ab110164058809080902be0c286bb087e01ec433886101120c6c2038529088a0104057852b16d234541658e170ec61a2436a8be526da34ec40f85948dab14a412280ad01660d3c5b288271052165622186b1010a5874602452b887e1114057808910c2061435d8eaf080e0c6c294804100f6219c0b780a9016e2e5c1a78c7b0766209c41488210c7a149c29584ed17ca397ca2040af8112101c18d85290082111421f807b1012160c4018be5059605bc05780a9172e0d3c5fc8c7b104e20a4353863d0a4e13b483a42cb8636101c1f6941b00c20b020c2c43f00f6218418d82cb1012160c40185950d0e06122cac2cb10120c6c03d8583100610fc0448407087a122c05d956f01ae0fb4160941b16021a2c63d9111153d0b0603282c10c7a31ea245c43f0636101c4bd806500c218f4783443d86e601ec2c18809087e218418d840701b6341c2ed808b087a503ca60844307da021c0579192859710fc43082cb20750ca61d9834e85970b2c194844580f60c6c203857f01b6341c1a78213105236fc2d34329880e0c6c044886100f610fc75782cb088a122c1a6834f042655bc056941b17ca202c194448b880e0c6c044886100f610fc75782cb088a0ecc194444594522b4c343944d015a1112165c861087e3abc03d80890636101c1b982cb158228a40f2848b235a2a9a245c0db088b0d3c1d9872a887f01ec43080eb0afa029459a8cd32966336c791437380f60c6c2038ba1015237cc4bd42cb9d5e0c6c165832907660d3c1b9872685970c6c06d8d07069e25ec1d9806505960af4b1686dd02ea110c04385010e8220bc5118cbd14d50dce18d8831143a2ae470c8a6507660dcc8db834d069e5304a8f4405a0760dbe7578d9106530ca41aac83114c90ca670c8831143909f642788310f0e2af2131c2cb042d06d64638ac1032f20d456c418595a620c455c417f81c62c020a7ca21159e325c547414b8b4a169c29686ea825b0024052c63101d5022618d8407077e0d3c069807b810201fc03e807a80f3176c25386fd1a320146755839e805b2a343a48a908047380c54e400d931600b48eb800d0066008c37b8078805b1f1c006802300f24b4c345898b108a00cc3be8b0d0259008e01691d70046212c028802d0652475a028c023005a21248eb4023801a02244cc807b004600b48eb86bb1412262c4178051106220cc499893922ee02948e088170b020e048c082631d3218fc427877d0f0e4b543ae87ef260e31ec27e860f0796416c1f6814f02960a6c9fc40a5805a475c4ee800d0b5e02944d8802d23ae53940448833127245dc4188933105e01444cc892511e628244c585250c96213c3be878712324b541c0875d1c1e210c30e8bb12099) (ReplayFast.packedGroup 6 0x1cbe2ef86fd094e2bec2ab872e8f530c1c3d4476f8e0a1dba4f4c82f1479279620b841907ea46c24eec68b230d1cc63b18689104634ac3984995932a1b8a0e2ce2f038926f65268eb90c96002452d42c78d0e0ef41088059050e0b1c4de49c181ba3e7a4dec21121d10146028839f0b9a173c0428e6c937334fc53949b1ab66574475149998d0e35324c9c5831b0d262e20989728ef303741d8834e8e63258c42144d1801218f206bc0d700f905063bc814084d7155c29242238e620d320e7c1cf0d12338c82d85011c2e154411192a2839f1a243a195b31352416c1118e16838b1a2c3788c6d04ea1d8c057905b0d62210c97182231fc1045e37f92d08213154c0e8800c814f08fc37d8f5f102a029c1c0802f022647343738489022e36b455a40a788263d7c0538109076e2b7c1da8a2914b61d9411f81cf1ee60714006842d150a0fcc6ed41c595b210bc0e241cf8eca073c2179022839f029c7af8109076a28a41c18043082608fc37d87370dce073c14082f92079073e37d821b296e09ac0328dc10fea12a42b94109847e1bec5b085d5039e473401786e7022e0424268918f008634cc10d828289a308fc37d86e71ee60034186900d236a1344a5b87f4814f3d7c1d791b7238a219c2098adf005e04240538a29069e0fc46ed497b876a479a353c6a70b5525be34787232aa625bc34483270d6211fc4ab86312026368c70b496f92de1a244bd86b10d6611fc10780d980ce01f406c863b0b4d25ee34787232aa525be542857d1d85255e34486b10d6656cc4d488219d46154439f44d990422b2c26c893f97ca24e6191807c81a304d409b809f01a11e963d287a7001924ce1cc8d7e924b160c16648c38f1253343eb42cb810a0b2a413c86f08d22c5236cc31b07d91a863fe85ed8e7e15443a145238e7e1d1429185008b07160c03e454b885a454a267c5e9077e03840ac44cb80f617ba220c085010e110222fca5b100e161c3e6845f152e01ec37e8f170bbe129c02086d90a961b8a22fca5b0b0e1f34259856908be2fec37f86f114862b2c6158d8115b21d1c265445f9a7e28a2137cadd00f62a5c13783e5954e0f1ea3c84cf0713187c560426f956a01ec54b8ad315ba15a42f4826f256e2522137cad30926118425e407b8e2a09bc553808b21f21794433807b13a220b43fc8389007e24ccb13438984de2a9c03d89d110ce43e4538808b156a28a41e383e480f701ec52d826f154e43e453885e501162ad41e08a2901ee230c1f292b7202611e47df8389082623b21f2c45f156909be2c384870b0e01ec137947901d608dc1f2426fa4fe01ec757882680f70ef493f886704de2a9c4e8960921f2179456987f90ff601ec4208ba9001509be1de927f156a02bc2c386a11d5e09bc11b85ed079d1a861de8587015e2a14350858728f23b0a413c587104e51e493f8ab5124a219c65d85eb007e1c546fb89f112670214b0e49259582187c99d48278b0e08dc350933d0c3e2b0407583e48d4308dc93f80af25ee17b64338f17100e1c5418c91b7238a08fc6a381cf041a110476582f51dee1b9a288c32321cd088e67180af10c2142c2f68ce3015e1874111882719c617b4111886110622b048fc8a28844717b4111880919c62184433861d07824b942f18e4d1a861a8428894f30c8a24665978a8a8d43338c3508add19ca2a5a350c831157a2a2c55c87870bff15a465345ed99c621846eb422399c62184057861d04464cf46ec8831104d088e6718861015e088c285ccf7149d088e1e08223046e338c4308eaf10ce187448c83e38bfe2af2111c5ed0a16338c420886110ce187411194970ff60f8a221c3ed07ce072c22143e387821c5401f85eb07c602140438443231a45cc1f443e387c6460a2f6c50b19c62184433861d1016525c111ceaf044633944178a968a17338c43088670c3a142c405831f2aae525c2f6892519c6219c55e86a1156117b61e085ec924b3abc48cc91919ca2a2a48ccce510622a5a479c83115a5142e67188611bae338c430850b11d72414532450b99c6187443388611d5e20f42858ac11576162c23083c1084209f455c86ff046e1a2c3588a8b165e2ada285c861206a0f34671861d10ce21842c584611fba3d3c5c98eaf107a02bc4188a0b15ba2b6447583fd0a1617f41548165117a21f42838ebd0c7a2b2c03086891645142e285845b184a242427a8561184123ae50589cf070a163415d8127159607d4385827491bb20c456c4827949e306450e4433886a10cc00646698cd200323f7ca57142234fc52447c79a7e2b723d6c5a70f57036403e4767966a01f23afd1ab010644722bfc57f00f91cbe92889c126cd041e34585231a5a041a335c68b28961616a26807c8a3b191454b45119596191455b44ab907229d21efc7fb0699034e069807c84c300cc4b3826100990f5e2c2807c8697187c532428d8bae174425385f484c3074c5bc4251956e2aec68f8abc81b701f406d857f0b55069e1a7807f81b601f603e807e81030c743fd88010ffe4d1403fc08100fe0032083c72f0dc503d62d685ab0af617ca018c6fb0f421a2c3ae873f0e7a00c428887270dc65744019800d01ea041c032875f01320984191880323a2147425541078df61d7434587a10e7e1cf401887270dc61444ae8800d01ea08743b28a7115be0e44033893d1b62)))) (q (q (ReplayFast.packedGroup 6 0x386450a4593858a1c2c4a2886106422a1440582c5105e29fc3b186890d62164c4014b9980fe0b4a162c86110ce2a145cc8a7d14f62a043c38b9f14f218c41628bab14ee022c8b4913508c24ba434b4bab94fa1e1c1628b99014a18c470e8a730bca43e48098a2f0f560c1c06a9119142a0fc44d642c5973229f452e94b1058a19ce045867314292e7e4188a84973351e44308b988eeb17a4416431d90c20c72208ca730fe629da18eca851d660b16a3c87750bd20c741e080a515de18c495b901328562c04191841101d20b1413a8287007e3e8a3bac77528f12e767598b9b901602942be8b0c97333acc54249f18d16057e0af89f0971b08fc40a8b8b86420e02192c32515091e7e5398a7b08e23f243498a7b0ea61d5453989e312ca15a453c8b15110618743cf8a7b08e2161c3e684c516c61a4c3a384850692291c10294ea86935364ab8806309fa0d225c2c08106a52e063aa82031e892df64308a8496f3177c4048ba500821bf4253895100a12dbe8ec85d6838f0ed42f081c696cb030c19848278d2a1a4c0ff882696bf0c1c625910701ce22343b88d8096bb20cc52e416b805e05ac05c44b5896a162a366c6cd163d2d66a6395e483bf0e940ef426f90ce09ba5a9c321240928261c28a089697002468b428b86ae0a2a257c009095d225e2be889685c70ba41714b4982ea4d7218ec57d06391de618c87788dab1e8436a4b45801238b25a1c57b2aa1152e18f854a836f0c640db416f8f66338203ec16f00f905ae0b5807c82eb05d403e40d581aa01f2055c0ab00f902de05b807c815b02b403e40a9815201f204ec09d00f92d061d290e09673128c2f085ce966b10c400489f09657203c594c5830ba52c962c194588e73187ca8446258c4a1ce2591c6250a1e162a590c47d0afe39c258fc57f100525be04380830a4a028a26cc4d912dd2c3e4198a78801f003c5124ae795ce2912586c68910060c86190807c961739bc03e40b3816601f2584c21d12cd2c1e40a8fd700f918ce8a58632960b1ed41cf4b03ab821d7a10fc21f00f905c60b8807c92df25bc52d417b82f601f257ec8430d721f061f886d08c6700343da8076838716bc32081c324e1109e2138e1b109d181e47e849e899f1fdc3ff9180831702ec73240898316064c33f400f90c22b740448afd0bd2181c55e901301aa003a18ec0df0c66169a0e1c0091579048607083bf0bd239dc0ae8d11099e070c3e089a10242397418e847f215655d41a847c1899e0efc2f48d1103861f0490c81208d53038499643e390722a02075c3871e2502260758a5710c22b7404493c681d721841f18ac70d5203aa57fcc6d01491aa64308add0d52201c4188abd014a15f449f46a990c253b21f1c86115ba201c1f18aa30bd22b949e386a914da0ee418f82371cee1b2ea55837b02b60564aaf80df03cd1aa64308aa315ca28fc56e86cb07e21aa4577c5e9014a18c480980df22311b2e102812687c7161c43080eb95ba4f1c07583e284c3545c11c410b80fa1b2c08592508067201c2c183b90bc63c2457784a90066074c13087ff225100ce10f803284c3178c57784a91e12074c8948b530642098257ed4790d512bee07090d095e7078c3414775877a15f43ba85e901c246143fd92af29060d420d3c7ff034d2bae39b86e684371bfc1db821a95cf108452d490f921e298a572c5e90782350a3d7c5810bc6043c3d7472f8e5e2eca571c6ff076e49fc021821ba10a301c161821a95c3011495f92f4946317448598154941f3b645214a0d942a20ae52e86739c3229da2bbc80722e90d262bb8e97010a32ba191c1a505920d2420840a5941a00248118ce3014a17a419140a5941a002481180a5015e338c2be88670b4a404c230923702e605ec0bc8fbf03ce19cc507808b0782350c137882f15aa2abc5668e1d152237dc4158120941f343c507923f1589283e4178add06c62b2a339c47f172e4182191ca0d0012408c671857d014a02bca6f8a0d0012408c67180a50bb601f42be800902f60c8c59a90bb1d0619cc67583ee941b21840da4a098842113a4ffcc7714b5093e1278a2893f720d456a48c78f721eec006438987122a9a370c80910ce1a243b183390de21b84a3c8861104a173646385830b99231e3b18689012e41cc39e45cd8b9a174c0e88e870ce2153c39e46e1867220242bd8be50de235243ee43398ec6071440482750a22176c2bd882d17ca0ce4a12914d2026255a288c6890ec61ac413a8c6d25c602bc7f042c7906a2b320e2c70b016207140459479058e31b44f842c78162022c28894791d65071604580b128f21c2c96881c50d1221846eb808b28f202bc1638861106a231c560451190c201ea163ca23157647e452a41c5901204fa058c8090d0e02c409fc51100f902c634388090e164b440458867027e1ba476e91dd15da160c397804318da0b1c4fd85d700fa48a4058917f1bbe1a7c50489fe827f219c04588090e164b44253868716ba07d410881c5095235d4021875f07060edc09f8c6d141a339c5238a45082a27c400486e0941b284c50891b314291b8641995c8827f04fc53a41c5894e022c343870b00fa1b840e28861101214448114a09906629e453a8a1523f2291a4ffd5c9150927ee903945a91cb106c53c40b9817201f2089c8e514e100be089802e93e3434c53f88391575) (ReplayFast.packedGroup 6 0x1bf441685df149a3864285470fa25629320edc1db28f2293c5258a110e1e292430f88311a7e30ca387ca530786291451587e9149a20242ef870e8fd3076ca3c8a4f148a44ac50841db945629145298229078628449ad81db0bca1c3c402880915ce349c526470f905a1c3c52b94290a17218452d41db948a28ac9ad83c303b6294c52493d7149a20242ed87e3105a1c6c3f4886501d2142a0edca53045228440ed8a49006e4f5c52685930e06333452b4bd3948a2114573934714a6284441888331a1e293c523868b109e2cc431f8a4d0b02448449e829b081224e436e4b45814a2f4c295c68b106220cc52780790e5e2d1409686e10a552f4ea0f8a52979b373424185a882171ff40854bcb92720f9a5e4c78b28dd2d565aa80ad1cb52f1e50e80c915352e76419807896fb1bfc5db4b6d8d1615fc9b643f9901e19a45a183f900192d5e1dd8afa960b1b0c16f86be96070ec48554aff8bb620244168bc907721f8a334c6670cd12bbe2548d0a809b1cdc02686e695d710bc5754ae38cc219740064ae1808a01e2506c813165126e61da89b893e3160ca8b9250937304444cec3210ba924d63fb8ed08f5f19f433f851318b91e3e3c487cf233240ba394cc250ee2081c34d4673835e05922cfc70109f110f62c6858b1e9e4312162c4891a4501e61628079173a297211bc3b9046d0c964ce8ae2822f0edc21e40b18dfa00cc2ef84a71ffa01045824079858a045c37e8a7300f229d43788a7b01622cba08bc117142a167c1928a768b3f167c08b835710ce0b1440386730bbe129c028804104ca27c45b64673822e219c5408a15016226e22cfc117142a0d5c4338a8101620b14403882d10c22a1450685df1371045e4338a8101620b1408b8a4717f63c5c53b8aef14e5045e2cf82c510c22a1408b82610b023aca08bc2c5100e21845428117064e219c540807915c21a2c19c883114f21ebc39495f1091224d22cfc07914ea02c433985eb14e6167c5978a7a8ce701e453a82c5100e29dc1938123105a0f044308a850c96449c05286730f1e3f7c3be91a48f1f12cc4b2807914ea02c44308a8510ce2a045178307070a0c9c4f18a7b25d228242c583fd2b0519ce4338b568b3f2bfc03cc86715021e3c3398041058a01e450a859f01622df44dc4673858a01e434386f10f1e28544038867038a29dc1928a5d21f208fc15683b700862c0a03cc0790f1e28540458a77064a297487c804300f20b142cf88610ce6086c52e40798f1e01045e38a5d10ce01e45404bc7858a2e765ce8a79175a02925cec861173d2df637885e508fa13a427684a502491e3e162878f077200cc64e89d116af29cc5408a7701622bbe4308d6115091e3e5be8a5d058a2b94517886715020c1c2cf8a470f1e28222cfc2c50b3e2bbc5728f17024101e650a80b1058a1f341928a7700f226e2192ce1922560c92577c2c5142a167c52e8aef145e15dc2ed8a770ce600248958a7895df2854430859f10ce2a0434f89728b3f01fc16283b313a22bbc0218a150b3e219c18c834f25d60b245ab86ff238a3b2c6034b5794e62a042b484611e5a28ba577c3b313a22b942f480e11cee05640ae8d11021a079a32bc57f0b51167e32b859f01b520ae03f85aa8b3f0ecc18c859f069e4bac1648dbe8caf15fc03f85a8831b15fc2d240b1973a02c453a82c510c22a140c686570c4229e42be80a50d1620ac9018a5c90572184542818d0cae188453c80b114ea20ac41f8aef142a02943b182c50d1618743398e19145e29dc5ab852a905702c453a82c5100e2184542818d0cae188453c857d014a1a2c40185070c3a210ca6c832107e2291c52e869f0ce63b8c517479f86723b82339ca85058a2b94339418d816229d416288070c4606340c98a790afa029434588030642020452e869f148e0e142284657816229d432b8a730f3e28545ab8a2f21f2022c4154b57942a07943e682c50492010403c8a770c96386452e8e21058a27441d985e50dfa13b423e94050d16480c2be8eb28f3f0b140588a7513a20e0c42283b90d3e0b140588a7515ca28bc183844f0f1f0fc45778eb28caf02c453a82c50ad2195c3cf8ae50bd22efc16284b316ae1e0453f868b0ad228bc6c087470f1e25944f189a717762bd453d8b150de2016c35982a7077e08523cfc0b114ea12cc3e682c5100e2854021879f0dfe022c53b8e1914ba0edcb11882f0a1a29fa3cfc56912ca278c5178d810f1b0e9401b830703ca04dc5f889ad237e0cac5c3465789661e345ab808b0cae29da058c61d058a161c30f8a7910ce029454080b117721e7a5dfc6512bf52eee2b48d5f27b21f843c7888d0ee12ee63788c6c81630b144338009150a2a0440380b114f62ee478b9497046e291c9748a2f07720c1c52e80bf94120fc405f4bb980122a1416280a50d161cbc5068bad8d162c1a397c6fd0b021cba058c2c50dfa02944338009150a2a044038e172bc20fc45d680b1292e28345d9c3210cc52eb65238009150a28bc1838399141229742e1894286df0e9401b868706de3b9c5f84b9d90ce2a02162c2c516f92c3630f8d64858b0b14a3c8eb0863b202c58642c590c20c741628b9d15092eae8ec87dc824b11f4adc8575024a1ae218eca7d063a28bc52e886715022184a148a84863b0c740458a768b27176c6f1431d8b2629744308a85063a)) (q (ReplayFast.packedGroup 6 0x1e4538831f09b236fc420883d0536389c1f383ed082610bc35092bd12e6259c51444d98bca13641f8905b066a11e405d85ac89b344642bf87ac890302c4a3c838915822a9c5658ad314860ce452d80eb0966282c4c6886715ba0e6497a933b23f2120440583b911d23abc2c5912708e6326418382050eaa5602242c88329c1120652183071596296c10290d714e102c643388070672029434580b11006011449c8078816315fc052868b01d61bf44038481094e02c44ca4481954e2b7419c8a5b14862b2c0758ab5079e08dc53892f519c62b04757838914860c1c1cc8205131a273c33f8c2109020ff422380e7044a4382240ca430732282c4e782bb0b190f3e56e8a5b14521204671807907e63bba1e3c93910050ce607583c706723c5c4338b7886730f1c19c848501490ce61e380eb1e2e0ce41e78ab4878f44d4057942086933b0c03c4339956a3abc6c84121a8f20e22075c12114b603ac5148a9706722ad443380af15ba02941e38c971d5e0d241f283cf090b1a2c5aa4349952e2b7464b863f200e18c450786130e8e3e8c1a443c790ce2b740908a5b015e03ac5148339152e290c1e3857f17550f1e43380a515ba2a5c5dc83e482430294090876301d628a454b8339156a290c1e38add0ad23a2c2428f2c878f290c54b80eb145200dc19c8ab5078e2f3493a44d38f421cfa242c86515a5048652180eb14522a5c565820502410f1e244849309a62b4a090c86717e22b72075c867078e29c4242812114b6290c1c385e906722a5c55a8add014a1364569822901d62b2c34487630ba622247578c108ba7290c183895881d703ac8038c1089b302941e384850242201c345804500f224e458f4485954e0ce41e38a7102462a5c55a8a43141626341c6886715ba02942b483e50a222b2c0a68c211582338c03c92f5064e162c314862b170214ec44788a7019a027c63743c789b22a9c19c8a9710ce2b741e38a9709b2219c56e8569014a290c28885d30c3a0e246718d810e8e12141a492f48a231bc428845d389b214a455345cd81a6396a26cc3b9101639dc2f4815d25ea0c7c365433989b2174c55383390066236a19cca711cee13642e98aa71342296c2bd85e31486029439180eb1596554c19c88df0b99174e2c380a50dc2174c1c446e189b2161c05285e3298a0ce437894790b9b0ce437886890ec6219c40485cc8ba7338ca3c87a925e9136626c8a4310ce28a454b8add014a15a4370814d1e5913665218a97145200dc2ed857b09b2174c9bd80ed0e051c3e5ec8adc8ba7290c54b8a29006e12245e685d28e0707941d281348ba713642bd85d30642277405245d38bb6136440487e31c02176c57f857b0e061c3a26cc4d90dc2029226cc57b0bb6202426c8bfb220a174c0e88dcd13a92fee26c8a4314522a5c01b8bfb0c7245a25fdc489152e2f3623084c089b313642bd85db101244142e981d1179913665218a29152e00dc24488671d922b7202dcacb0de2136402d4b5587660c645aa4bf5857e1d025f1c73f0e86154428048778efa029443b86e287cf0f9c217842d00192d161de8e4c8b27010409241478e1211f42c9814717850ba65a28c0705d2588a432c46110c92f4e04380830a4a2f125d6c86b192e28725d5c3a5006e07942b481371e5a34fc05d8c7e96fb0ee43ba4b4f9d5e1a0a5a2c807210a2df411f83b7180e1ffc1bc82c31d952cde3ff807f1cb52bee5488d3f1445262e69f8a1e92ef02bc5ce45b78b6e1a5a1d5c61f0755259e2f4961301aa05521dfcac3158a1dfc563415d877e17a40ae8afa92a315f45d680091f46120c9bb8bab00ca3a14741914e91d30c7c66148658de23b4a3f4c7c7152d0c96a3c8809064a02923d4c809064b1a2c0408dde822f045c192478d8f1a2da430a86190a9e00323c6c179166d1cae3808c0686a302041a8412588fa1c242f284ed09d2151c092470f9016254438d95bd01491a9e49c917886530c64194452b9b7e10346df821300fe2e12214c31b085236fc109850b80fe0d4a214c31b0afe31ec5cb877701c625dc42e86a710050ade3208fa522c9077e0328777169d076e15b8a4f19ee0adc5278a2b03b6077c529804114222914a0e877d0a16292c4d2912b149a203c4318a050a5610a42ec871900a21224395450b8efa28ac30f870f19a2203c31f886310be262c52b44298ec61a24431873f1352208c13a847d0e3d0ade0ef8a5303b62964515800915ce4d1c52241df83be2844522870f03be2844522935b1456276c4ae899f0852295c183850b03ca25cc20f841d082a26b429582b70f1a063c31181e10c7e34642c68a4a8f1b2e1c80191b91b010ade2538129056e0acc10e8cb502c21df452a8fb91a3e2942295ca1103ca295c4ed895d14921ea43f791b90c461e32285ccf703bd10a60ef886319ed077e52781df148a284400487e883bf293440981db14b228ac522935b149e002452d8bd30efa2b9c508850b0d16377c0ef8a491eee25cc52b41df8efa276c4ae899f006e43bc70d842923aa08744b384890986130449c85390a1e291c57a88e903bd142e52780091a1d076e1e181db0a1629344308a5b168a21945278be30a563df25f1c3c3208e176c5f0c04519c601e2432c86119ed142e5228a110a1629245f0800910ca293c52b8641192d2f865088a450fd3386452d450b900e) (q (ReplayFast.packedGroup 6 0x6a61d381a8858304dc4e942bf8122024c7ab81f51b961aca137c80d1415045e34584d28023045c4fb868b00221d8c358846104de03ac63d861d0a56162c4f540eb84ea0afc0a087630d6256cc075851f25c636fca6c42bf92aa3b6a137c2490022045c4fb815d0d161d8c13a83cf1352002439f87a110d10576345880710c209bc1e7815d0ba6073c288426f900e1a2c3b186b104ea02bcaf089b082bb1d8c13a868b079e26a439f87b702ba090c1eb831c82bb201c34587630d621ba4263879e822f0044345824904de281c403811707060e641d2838d105a276c4e989df0bd60c6473b8803099a057208bc26f140e045c5018091011e0afc05789e308aa3db420d83f1128202440498dcb011e024c421861d10c2003c3228680857f1a3c124811c84df206c08b8a030d1e00443458249012202341d38f6d07e2415c08e8f5704ae1df40fa821d0dca1fec40a83df06a6034c1e4411790ce281c4318a0b074e0044048808d011e095c22a821d08421c9c40a89de803f11c48364011803e0044503401f874e007a008c01f00221a2c12486fd1cee045c4ed838d13be0c6440183d702bb024c4f983a513a6057401989eb184227ba08bc399003f045c124811d1eae07d400f808103530d4c090c3f11ed9007e05d8f57011a045c124811d0092012c034806b00da011c9b7808f026e274c07089eb2a1a02440498b3313ce1be43f08a0280230124025806900d601b4023811726de1a2c124809101261fe43fd8807102a1b3c4098a0713be27bc1ca801f13ce1be450190570fc204747ab87470d2207d409083531086187405d80110b2227aa090c08f07e20b0200fc3950092012c034806b00da011c9b78249011a024c08e8f57098a07d4230847113d600441a985ab003e06a439e873f0a420afc0334011811e02ec070801113a5045e37989e70dde045c501868b012202340498f57098a07d42308dcb0d6d045e37883a7140d036641889b681631a2c871407ba27e19fa02dc1730f19003e058800f10ce2b74052811701b22b942bb805b1452022c34781e500f62a5c2b48b4f256e3e8c44b40d9822e029400780b102422b2c38587630d121acc358820f08fe15fc06c412182422b4c08b800f01621a3c03d8a971292117c2be92b71f4618640bd942a824302c40458117801e02c455384af0712045c0908809292a2b2c03d94f2824309bc05881170782003c6a141178162003c25783890242201c7a08116824328a4090826f8162219c56e83e500f62a5a090c0b1064a1bfc090826e864b202400780b1090e20b2137c86701621c543f44117954e003c0588a5b0aee2e945a29479029a0e242c5400f90ce20a408b880701620294286800f0bca17a4514826f14b60e6c37f80430b0e2fdcb1191ab14e2087447c426f822e003c052857f0b09045e00785e91452045c4ea88670b0e2fdc2f28a9715a609bc22f857d17360c9431f92e707f50c960f2870e822f003c56985e5152e161c5fb811704df1fcc5604117801e219c05288250bca02bc2f4858717ee117caf0811700fe0ca4880883f12a1045e0578e9c801f02c403d800f022e178c55a8a97154e02c4433826f15ba029440386ff0ad21a2c6108ac119c62a145838a711dc20e1410e828a822f045c2f7400f94b62a5c19281230bc62ad43358ac107123594433800e8cd702c4a3c88070dfe19ac05245858d161612192ca5b152e28a42f783250f8d045e5148a970162283c538811728f21f1e1c488670f8d283e51481e5187e2a144338ce307121fa24eacad3145229c42c385e517ee354454b49a1a57a175a444c689111114a64e5898915ed0d26144834889f311dc778849e8997160c7ae445f8c6213e400480b128f212bc6718a8510ce268430e869f14522a9c56e80b11ec6117c26544f9801202c425784f9154e18742f5852893430294318800901622ecca3c44f9941e00241eb89a109f21a1c6c586f526ca4bd24d0cb1d0c6e00244ea89a10426083c15e82c90ffe4bd45c0c17b07d9283e0048a7117022b4c27c8631163a18dc4ea89a128f2084c10787ff15be290c9a392f5082605ec16d44f9801213e450780b097731e4c5a64b8180121a1c5c088690dde268658e89a129312e0600480b10d0e1c2c9a94aff92720fb2507c70b09f127564d08b970d7126860048631154e18745a349958ac2190c33e496783c203c45ac4957902e2d9a146c8130519136634484d91111237e7e285250c25236e2bf852b187921963a384e29043127c77884748e73191c39c47ad8ac21e0c61647a9840a0e8461a865f911e221432f470987ae069405c46e181aa16a2350c2c9034a019a2e9c57d100602ac80944d9841e019c0b8946a89030f5c0bd861922461e3219cca2514da31ac55841cf8e12073c19c80a5079f1a2413a876313521ac41a4c8210e850ce65f081cf92ee02c2075c68904ea1d8cad986b11d4611ec043898317c502c607580b10e12029434484810d66073c0578edb0691073e521886715ba03ac0588709014a0c1c34484810d661ac423d833914b6073c1cc807912ae0fcc22794790d3e08dc1e7448181621d8c05243398d121c243b18bc08163219c05840a9831a36fc204831f05360f9c1f686a1015216a2058ca4315960ce452d80b115a6120407580a515ba0c1c1cc820521c209644e48229006a) (ReplayFast.packedGroup 6 0x3a4403343958ff61fe426c820f0ada183c03387ab01710e2e4338a6c86531c04345863285d3178440e4133844a08c451d40d9905e2aea015c8391509009e30e8c7a804b0ba44e5802513460e442024025804e15fc0124029a9562e22012c8c9004a273c17489cb0266531c4df8815004e177478591fd0095009617489cb01b2266c1d3838b05d2272c013904f210e26cc06c899b074e531c4df8029004a00ac1948f5d0d0e26ac1ca81f5199a13044e384610dde1ad21cac029004a0952194c0270052009482c8255133e07d435440d9a98e26fc06c91b7133e0e544cb83b50baa0c7c194439585d2272c1ce83de81b30364a55899681b30ba406c89ca87170f7c4cb402785d2272c0138133932e03661d483de804f03644cd838b139e0ba44e594c7137e00a401388c91372268c2108db481b3232417489cb074e531c4df8029004a09540fa80d9133e41646668fd3138d03661c589cf06520f944d18025005209540fa838b139e009c06c81b7132e371c09940d9a98e26fc409842d085e003425491d90b06175c32e80d887170ba44e5838b13360e5c4d1839507cb00a4013835e872f0e2c4cd904f13660e5c4d594c7137e009401384cb0e06265a1dec4a7101a1a1c7dc86f30f7a1ba436f95f0872f0e2c4cd8397135e0feca6389bf0052009412a81f5077a271c2c58b2f08c234144dd439785d20e9c4e5438b935e00244db861f05d2272c1cb899f209e26cca6389bf1832265c4dc89a3071610121cbd4c7137e413c4d983e5131e268c17489cb0856265c1cb83de8857129c2f089f087cb26bc1fd89ab07ca162a1fdc0090c3e26da1f2d4c7137e11842388d5713750ba64648867138e531c4df82e9136e0294345872f1f790f7e01280271e210ef62598fbc8713160c5f243299066269a18ecf8f041e36fa174c8611062273a15fc5b3155104861eb81710171041e21a809382ea0fa2048c083010a0f9c221408f957a219c55f408d8e8a041c39f406d921e3a02035c94d296e1cfa034c0650131012e334921a80930c7c33140138022004c787803c808f00440098025162d007e2f480d52025004600889ef057e3b1a008c01f011a281c00889d7008e0ef41e089db13a6022ca3c831d13e5011e0468a070022275c045801f011a281c00889d713d651e44f9804713ce17140e289f6808f0234503801124fe275a00fc08d140e219c0488047003e27aa023c3290022275c0468a070dfe2b9404589d113a627bc0218e1905d2277a00fc091011e024c00f89ef057e1a0a00fc01113ae0234503806d00d601a402580470092071493f801f26dd0246194801113ae02345038091011e0e0c1db812113bd0ca60468389140d0c96195813685cb1764590426f9c3e213a090c42108a9047629585ab08fe002c5c2408d82420234505886304dd023604689df023a108449442c18afe3e2a137ca03011a277c048809304de104c2108a0b0fbe1df442f863f1d8d0486090826f823a24a20d4c07d00cd04860908a0b1282203c0d489ee8243023421089de811b04844ed811d0022275c048808d011e3b1c31f82bf13de53fc7b68455102e18741f883f30826278c18f83e91de63efc4e98135026e03b406489eb0af616ac2d388431006175c26380948243048408e83190122023c04986831eda11541f88413160606dc4f589ef184209ba15fc64104df192c4a0412193a60c6400889d7075e0474046808f026e02ec1a78121023b0e444ef811d141625041ce89db0752274c13789ef036e10c441c89e284df04744a081a9811e024c867411d811e024c0d4811d13dd06a600889d70722277c1d489d3073a276c6658583047606dc422808f012620c434194ff13e618fc30e87670dda185200fc01f13cd0476325868280230b9450383a7023a06a4034806b009201b4023804b00220afc36b411d823a276c090806900d6012403680470096004436b8091011a095c11489df06323d5c0fa808f05810476124808f01260c9c08e876d1f6d06a650581a910c6280a0d4c2e5140e01a4035804900da011c02580110dae024404683a70352095c13789db05ca281c1d38f5703ea0c641728a07074e02340478f6d07e20b061a9834d01760ec416041a985ca281c1d3806900d6012403680470096004436b8091011e024c7ab82050fbe36040d48f6d08aa1dfc1f98759085623c449742e585ca0e2218ed1f913d50b96034806b009201b4023804b00221b5c43382bf94061e1c82b426f8452277a0d4c06900d6012403680470096004436b8091011a0e1c1724011857e276c13781a910020124036804b00d6011c034801128060244049831d140641543ef8f6d0f020fcc50586a713c50c7615f82490352218c022893913c50afe0d480110636057a137c1a906520e841ca89db0632277a0d4c011063a06a40fa83a71ead06a60d489db064a281c1d0804900da012c035804700d20044a0182490122023404982bf07be280c82a86870de6279c12b821d098641b424484610d6e1d1c3ed877d0f0209bc90a42bf857e280c1efc3a1009201b4025806b008e01a47e9936f040a3d5a15fc3a120aa1a1c15f438990c2282a194ca07064b004405241a9802206a418ec0a5140d06a61d381a901760124036804b00d6011c034801128060234047813713a604841a683b113be24a421088351281)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12600781470dfe016c5548eaf105e2aec34583c1028e012475943c18b42213c6fd85b2828f2ae4430881b011e003c10d8a9b076e050c55b886712ea0f040a38a4e87831e1c314862b05621e3410a85610cea09f43cc842508bd086e10d8a1d0b861c4455e8ae515720f042ff8861001e38740458aa8822b045463c421b8b26050c09183270ebe2ae410d808b1552299470c83ce8ebf022c5548867157a0f3c70e8a8b21f2386453243b790ce0eda2e1c05b07821dd21dbc5c315362af404588611552003c1db8a1d07822b942ff8e1d15710ede2e18a9b1c3229941db85ff1c3a20bc4198ab91576012403c45ff80b6206c545886b1bcd170e2e18a1d02862adc02d94971231170e60c8593949e02bc03c88611066003a0a1c143079f218400741cf8efa42fa0aec9a91891050e0a18147815e3aca0a1c81b011e21140a181c5146e05740a38dc51515051e0e28147039d057640d808f014a1e1c55c86f1079d050e02d859315721a1c37881430efa0294717876310ed050e2c98ab90de21a1c4228eaf1552219c02d815d0b860f04a4a959915ca25145db8aed047e17fc2aa81430ebd251669a8a648bff1bc4343886713b22edc576823f063e15541bb8c6d2871170e3788687143a3864532832113b105762c98ab90de205740524593908a2aa452788671036023c3c385ff146e50a45f38a651516073c2e185928bff206c04788451d5e219c02d89e114ca0edc4a285ff143a2eb413e8eb31536104c18f8ecf13f117fe4f08a651036023c3c388451d5e170c2ff8a8a93c3206c0478787108a3abc69a49df8b06175a4edc087010614923eec48716f608ca08ac1150fb9170619085c093af11f488649b39b3a039a4cfcbf51ae121c61ef892d0eb11f8e32a87a88bb7051c2ed857b00b61f8c4d98f8d0fba21c460441478116219c092814700811fa60f181dd0fd10c76386899e85cb1c3481082e5172e0c724eac0e11b7e21044df49d384c60d4a4e7c6671685272e2bd9014938f0c6458149bf877648724ddc4312c362ed24dbc07f0b4d26ce04583c3172926c641e93f7160126be42182cf1b7d070e0e18ab09357286c64b8a888437086c87c8042934f29b4509890f192e297a4d1c5dd0095267e41e831c828f051c092499b8c1e46ba0acc0e10776179c01f94f51e6605621a8c0e1077608441a84997914e0e5a0c2c4370309263e35b90170d71259e34495b30d6d255637a81de92a30c8c35b494d8e0a3e3a4a4c47d0d120dcc072494197b22324638492999a2287a47cc45511e30abc33148df90fe115a464c1dd0e4d227622f80fb0981226e2f385ac913311e480d46dba686204449a885f07020ebc36d82448e13293c6f58a78855b205415643418afe0d020e9c31f001a10bc1f7417982f2074c3188c0a85b71b0456941d38e1224e42be81d303a2521416d8fc48e1302142be964d03a62d2216dc17907d20b6c27e870900cd20269e5832c900f0c84164820d0762034ca5595232301201655992670c82002455f412d99be17bc35f405b90ce016c402800f10622af4404880715723abc6e9812c912720c4007489189820852294c45f0429004600885288f5300444b3478f80221ea232fc0110cbd009600880250f1d1ca600887288f5f009400887ae887b0044012843c911f00940088bc8911b00940088bba904f00440128826911300440128b5e90ff00944f2477180221dc243ec0250022579a222c011088912360128011091921ce00880251f0921be01289e090a70044a9c4829804a004486048258022472a3f8c0110fe104e601280110271207e0128c88901700940088f6a8577004401282ba81cf009407347eb8022009466747e9804a004478247db8022493a3e3c01110a50cce012801106651ede012801127b11e8e0088b588f3f0094762478d80220094939478180223c623b3c02525b11cbe01280111c751c9e01280111abd1c3e00880250fd51c2e0128011205d1c0e00880252a011bb600880251ad91b7e01280112a951b3e0088bfc8d6b00940088d668cd700940088b6a82c7009400881628cc700445c3463380223aa2010c02500220082317c02500222272307c011004a425a226c011089917be00888988bd7004484845e380223c7a2e9c02500223d422c2c011004a3d4a2bbc02500223dc22b6c0252005144601280111d7d136601280111f35134e012886e899b009443944c1804a2c42257c02500222bd2243c0250022226a22fc011004a2232202c025002221fa1fdc0250022224203ac025002201d21f2c01110f90f7e008889280a7004402943978022223a1cac011162908560088c2482ff00443d1414b80222be2090c63129b205fc809405b900e51e409085e502960294402800f173a201ca3c805b072d052e3fc862f17510486052814b1012201ca3c87fb0ff21fdc3b183df1e76414446f84fd00ce0854071812102e215b4a3542159012201ca3c814b0ff21d8c3fb83df1e76414446f84fd11120e5410a43df82961d8c44488050ff6083c10982bd05922e04570414b900e51e43fc87f710ce0294318881f256e3e8c5a586190ed6052a096c805001e2e74402800f10160f7c1aa805b88161fec3fc812d00b50f7e4058805001e0f7c1aa8867100e1fe43fb80a5025a2c045a543df90162014007880706aa51e405284fd072f) (ReplayFast.packedGroup 6 0x4ec437186fb14da15fc6b28fcf0fd62c9c30e8747108639a439f401f9426007c0288a5e81173204407857b0e7a025c9a085d680a30024532805110c629b42b485f91a79014664b830a803f01445348a13006e28b42ec8a63121e022c0048a65003e29bc4b0868914ce027469186550ca6078424c83a903ca33447e1861d0119022e487800914c6284c532801f14de25848b28d230caa194c0f080f109320ea40f28bbd1f8618740458a67011b0234421886307e20e1c536408d92c21d1c3ae869514da313c3d1408b8ec60dca028c037145a0024532880d0f661a2c02887330e02298c16286e280a3284c0048a65003e29bc4b08a5f10c629b42b486570752079469e86830c4618fc3218647245e1c9c6a0403790c601445338763001229940288a6714da022c52f801f14de1a241248569011a203c2ee8a13006e3cb4261846109121ac44c7871f03ea1ecc90a821d233d0236124890f0012298c532801f1a4650cc244880d0f6621bc90a408b803e29bc344824912c2179c23e85d914263a94531890f0caa459469181e101e21d8c58c86b714d207d4329849902fe094c12a82fd060604ac02dc56d0d050146124800914ca007c4b0886314da01442f385d914260f24531890f1dde07944b9865503c233441f8868310fe187488c8a5d1086018c3a3843b196a291417082b10ad9014600f886314da0924347800914ca297c390805114d21fcc8438a63175617745094051801220343d9868b1cd60e84046401f838a211447580af14ce21ac0458a2d003e016c31880a500a2179495b8479024229141e18c99105a1d1c074405190ce29b44358051003e04541aa40af90d60144534801f011601045168a1310ce29b40578a5f1d16298c08a852b0bb502be43381250bca11f4295818c80a3022c516801f142602bc52f886714da03643788a670696014453040d9815e297c4338a6d0ad2007c509808b145a0c1c01b805b06de31c45f884c50d22299a057c867003e022c37e80af19d22de41e140af90c21f0453880af01b10d563e6801f134d03661c587cd0116007c4d383c313a102be0578b5c81170e2c1e0808b14be21ac4308a710f1a0d5402d80d90149022e00f8a1303ca022c4878bd8869715fc02d886114e220bc4198a6b077201e2045c08b038b2184538408b871621141e087cd0116298400f8a1300b607145228b790b06297c69f861d069602942868ae324464ac430a41c5803e284c0458a61038a299c06485df14be11c42c8834b19c6297434f8f628bbf0c9c53083c1003e284c2ef84a70b064d9c31f811319a2338c1a5446588ca1a4a1e0c87700b6223444883c10e2a58241c1886114e20d5443385e5003e029444b901309fe02ecb0e8035179d22464468a63121e4f4a446c08b10ef218443b401f803e21aa43bca7128f20d52435c8610f831f04475401f803e21aa437c3a10e7d21ae532886112091f060048ce30f1b2d7453847758632277210cc5e704311d9e23f88da8ebf203c2c1893e84ff107c13f84508e371f4444781b3889e06cc22b471187220cbc8af826d1c8e0e5c04f8fe48dff28840e38a8e8d9703cc30741938cf6115c0c9886e8cbf1eec33446578ace188469e45ff80ea23822f4c5ab01762bf20e3c583038d170e6ce8e508b3329540648a228b27027c1ae4557a3fa19a20f5c583164d061e050818702c9067e0cf81ea8a47101448b44df88be53521e7c68b26c90f0602d85e51bcd0ee634583c6876f0b4c8c043b3895e03b40df83948747002434587b30dca1b8c252852307430bac12143878e4e115a18ac0c301962242142c6932a1e145423a889d11e909961c88a6c846f287453c83a31889086e32b80bb0ffa166435b87c11085086623e923d0ffa1b820e8c3a11afd05e61da8147a9560df20a1c03f077627045ab40d982f20ca205fd0191162121a054c28305860a12047c3b51c7d0126447909a806721840078049146e050c55b881b00662a6c0528eb3011e02bc5278205017e2ae4a148a6519321d1c06c8a1d17e221ac6f480a881b3016c18f88670bd22df41dc871b0152137c36540bf9d6602bc43380a50092050c5b680bf1b7e20f4420829b00ba0c5410c89ae8067003c01980d90c3a02fe40d808f028601245328a37156e3acc0578a4f040a0c1c05f40d9801e206c0478143009200cc5328ab7146e25d475980af149e30645978307040a28241ff83fd070e162c239865e8067003c4bb803280a311c47f84033828601240288ab70b0e28dc5278033178e24ca019c00f0092016c01983b911d22c3a028c143156e003c0248a3700a22a2c4bb8c23149d01467578aa9001e014455c881b011e050c55b89750f0e449c3b3405182862adc0248a3700b6206c11b8a1d028e0e0c1d98a4f008a0144102807901da023c18f81d1082603641c041d1809225cc51b4147846e28740078049146e050c55b805b10360144076808f074a2e74057831f149e0df410280d9843a4382028c00f143a01240a1882f157627e43458b55149d01260a38861001e01245d980d880932184007805b00922a2ca4b8a1d028e1bfc4338a651c322aa42ef927f094e28342c1805126ce074413286710aae4672024c861001e206c047821b15360edc314862b02862adc4ba80490c9e19444464049828e1bfc02492d1143a079440d8bd9011d)) (q (ReplayFast.packedGroup 6 0xc6c40883b108622ed495e837a86070e5c41488a706051bf675e897500520ec455c86fd1552332c0db821d082606143608451089e367429981dd03c60b6429446fd80522ae44088ebd12ea2dc437d86fd08260dec1bc80ed043a316237ec44f1b3a43c410a845f1b860b6436046fb83ba0d2c22846f1965e01ec01d844b04b11b7e07092ae8cf30c1c0f289731dde0fc443f87e1190a1a121c3c31910c6101c04d8bb5070e53045fc810722710e1e1c3843e88eb145423a45ef80ca36fc2bf847f066d1796421819d15fd165e343859717a62f14a2f8583223d165e34382a100ca018420482bd10861adc26885970d4d177e343880d0f6605bc02e922b0a9a34b475189551c5d0cce0028003073a3cd47a790410665176e4ed959c8b73210c5eb829b1b7d157e89387028a3300cc55f863f109635642e7881701da09b453244818cb60fec491443b8bce04921b3c7890e1509f639d854f0a9a268436c42018f0e09f42da841301da37720a3c56918e2112c3424109813635ac14e86688053051c406855713b610ec014820114f20c7c1c0810902c24af41f74201805210ec0a3880d0aae2aa431f805b149e0c6463040298052051c31f8975047e28dc2408201076228740f2836710c62af4183897311be1a0a1b3c48104020ec450e81e5064e08fc51b821d0052051c31f897510c62af41838b411f86115c62780890cc508062408367047e28dc10e843b0052051c406855713b62aa431f8975149e016c53c815d0a322a6c4318abd060e094c0fb820504022adc343897f0d6e1acc23086f30b16163c5458629204e0c5228cc57f22f22c9c55b8205094b218c12844818876051c4068557155218fc2408a4f00b629e418f8d1a890310ec40681470aae2aa431f83191a3510ee42d8146805320340198abf070610ec51b823f196e29e402d83a9149e00a450e443b80660e9c55f414780662afc0a3823f146e0e9c0a3823f146e087421d8a79101a00cc55f8863157a016c1838a4f0632120442f825308260dac0fa8c552421051e1aa8033157e10ec53c880d00b6293c18c8147074e0ea451b81791439051e21d8a790066016c52787cd101a120442f8437030a051c34581610dca12942a6816f0e8a1d8c41f898325c21c820a3c43b14f2016c5278319101a120442f84130a3228741d881468a33016c52787cd03ca25cc2288a3707e20ab4970850d83ea0942240c05b149e20344ba877d0f7a1efc0c2800d238a0a3c51b8a1d213625cc43f8eee887735ac5e287bd001a10c49178b4887a7205c1c443c38abe1e243eb41d983b203cc098434b83720d2a15dc2bb0b190f06343857f26c90e1e20383af25c210ec0fa876904a10d2681384930d7e16e43c48852846f0ec45d0956f17f106a614e829b02ea003427d81a88287179c0a1815883df03f42f741af901e2c920b3c0f308bd047e20f84ae8147436c1ad40a187761c34481408fa57a0e0202dc3cd011e2394560841514ca204420b8419082600cc55f8c3903ea0e741f9832f070e25d40af80a108ae313c1838a37023e2adc0ff80a30c7e016a051d22f01462ae202dd02500b5028e51b8a65102200cc55f897510be028c8d4877d001a1b0410e87dd046625ec46188cb046e1dc208fc7cd082609d4411870d08c22a2c5ec85690c7e12f4342885f089a06443be83c08143023c2248033157e0e741f9832f03120f344728ac1082a2994408815f106e105c20c8413187207d41c3897501422a2c0b38a37023e1a9413a88230ada1bcc23e87df15722a6c3c486de82cf0f34047841514ca079450e81d700662afc1ce83f3065e02ec1da81c71bfe2aa407681ef0b6902864ba8c710ad20ad43ef877d10be18fc6728519042a0f941ef845f123624b42a0862d16361d62047c033157e30e40fa839d07e60cbc1c383cd22be11442278ff5146e0bfc41b815f011e2adc34482750ec6208c37a870d15722a2c050834907a502860c481af0142059c45e88b907f6223c5bf408f83ae06241f9897503fe023c83583d3035e02840b388bb117a22dc26683e50ee211a4349408f80662afc05d839d12ea236446b88d307be1dc4349847308d211bc54d84cd1516027c05e8c6f143a29942f3808e870f0f341aa885483df16bc31f8a7907e600cc55f839d1d5e3ce43248387157a07bc2098415082e299426c881110be1df41e184570cee19e47fb43c394f21054532841700662afc1ce83f3065e02ec1c38abd1e720c1c1828449146e0f040c18fdd032208dc54d8685076a15a4545803f0bce43421e0cabd12ea15b41ca900f0d0907be0198abf073a0fcc1978c3917b6457c2278f6305fe01d446c81ef01420f4c41b906a83df0fec45e845f114625d406781670ba607bc1e9438b88562ae21c3ca791066218c560436f83ca28721aac86315790d2e0de85b4861727b441d43038b1e3f2406642fd894e277a0b6c16d101a591c838843502bd05b640686f30d0e1ecc19486e3086a05b20e2cfbf0d420fb20c6c63f1d5e3cec8bd412b8de61a1c2bf847d26122f045cb8dbf0f5616aa092c57f0b4a169c23c87ab00cd04862bf89b6822b18c4074c9390901036603a88ee815f1e14257408d906a29aa00fc01f006f29ac004883514c9007e01b8a2d003e179c2ee890f00a3297c0048a651dfe298c4b08d232866122440687b30d16) (q (ReplayFast.packedGroup 6 0x218c0f28abd019a0c144cb42af80be2a6c532833f04fe162c30e82af1086057c3a387630d262ada19fc20303320c9c2098415083a107c3848a790636101c5fc81f50422129453c88450e46041c14e893b13ea14cc257427f80662afc02f8a9b14ca0e44101819912ea0d74076833f07e2101c005827f08a2113c869850703ae07940f18a1d10c60eec6ff8153157a2a2c01a83050e4e11c42b484c310e23b3219fc08100be2a6c101884514ca0abc53c8281156e11c4545815f10c62af40198abf07220d741ad819912ea0d4c9c392af03ea28742de8c3503ca03bc913845115720fdc1178828855f00cc55f805f15360e440cc832712ea0f3418d8bf9255e084450e8ab703ca3af42288455055e42dc3314203833200cc02f8a9b12ea2b0442a81b50636101c5fc8869069e1f343ae838318f618742c6858b08c2080c2d0833f255e084450e8ab703ca031c6688b2f1d7a1a1422884550c9e0abc3e0433f9582168453281b50eba21540198abf146e4d1c55c805d08861e34a6042038066017c54d8855036a2b04434875d18f618740cc840706360d3c1c1858b0b1a3b0c1938975075e0ec451b8a1d03ca031c66886851096143c81f88f108a10666019805f153602ec0cc8855036a21a43ae911118f5066605d8033157e017c54d83870c3a18a431586af14ca0e442c7846103322adc238833f0e8e143434a81f50fba0c6c101834d04920eec50e81e5026e313c00947dd867e1d1c05d83870c3a00cc55f805f15361abc532858f08c2066455b850d0d2a0e44315897514f2057c6d88c6f082a446486d8fef01ba20a40778a1c8a1b101c005876902bd0cfe02f8a9b017600cc55f86af14ca163c1c3861d08c2066455b847115160e4463d884314f20fc41a2833f064636c420a8203043a114422781e505f2335c50e4199833231ec421815f0646208a0cccb970ec6103c0cc909f02bd080e0198abf0d5e29941c880bb070e187451b82030fa20d34286886303ea037455e8a1d12e62d040f28e108fa30fc42038a791cf60d52286c843069a44645cb8baf0a19080e51b8033157e017c54d86af14ca0e4405d83870c5618744ba83450792210c06e874710c644645cb8abd04a22adc1838d812206080c625856c8d5f0c6440886af015a200a357c0bb00662afc0698a1d0752079409880ed10220c641c3861d0d5e0ebc1bd8413086211440af83f101ae4462357c0bb00662afc0698a1d0752079402f813101da55bc0148a37099e0d145da886314f2073c55e46998762331a348c62b0c5219d432687270fc21f7c3aa85e3111d0e1e02f858d1535017e03f86991b7e0a9c31c800b0a562adc31d861d0afe00cc4ba838710aa06d418d8bf91be658b414d8b0110d20d3c0fa820d03962f8c1c18a370f4a1fdc3458f491572140413e869500be2aa47578778870f1a642958ab710c62af41c38abb02be1d2468e8bf8870f1a646df852b0afe00cc55f869114f20c6c5fc8df3070e2c9c106841314ca2ae49a38a368d231c8c4318abd0d3218e40058dbf0d5e2aa43488a1d039e31ac51b937514c91a460198abf0d321874431950b0a562af44228dbf054e18e40058ab70afe25d44df8a37074e1f4423085a90bce2a2c2378ce51b8a3b5c32480250d223d5443947d18d3218e4005852b0fa22ada357c6990a5618e40058ab70d5e287490c84610fa31a5c0fa8b848d5f218c55e86990c72002c6df861d1a7e073c5458a370bb2083499c83528d3315fc0198abf0fba2aa49108a1d0752079403f85ab0b4e047423085d9156e1abc7d1804318f6210c42a815f07e21a4c270886302de115c55e8ab90e2e0be43e883070d3228da3eec07f0afe16ac230811d0d5e31eca6c885502be11e428f8863151605bc55e8d6f15711abe6788ab6823b16ac08e847f0d5e53623e0c3951b411e363778fe68f0f17644a747798cfa16cc29a87ae8eb30e7400d81ff21b643ec81286970a2e1e023a2c815063e27745a491d91eb20e021b0c3611146164c066818f174d0d86456845f20320b7c1b0473b8632002c3bc88a484470ec418c800b0ef2088a32dc5d9200915dea8b8b9089431ff4295847f10550ede34387f701a652ac1d883b687eb204401483b1268602cc06983b6850302040198abf1582218c55e8281143a0c5c51b8307074e25d42508aa90cb6299420a8c4b1b6231bc4d28e7b220e089411080fd15720fd42b6880d0d0e426c3f08803192a15fc30e8c8f0aee2a6a32dcb0307621de454d834f172e02ec888884289432b041408a1d062e28dc2508a8b124a2ae44d28a65036e0614088866716711286560880f0b5e00cc55f8863157a0e9c4ba8ed70ad237143a3877d1086187429586850cfa2a6c0ee81e30c7e150c42f865b0826247c4938921103e10144808f4d08da1e2c25084bc8503218c55e8033157e25d41d481e5039e28dc108835325c21cc405d8a65157610546d88c6f026e07646bb8455043a03bc01a82f905021bd43868ab9151608bc2468d0c839f07944ba89731dde104c20a887f14ca1a0c84d8811039d1cce10e808e85431224915816110b20a84384403b860e312c4ba81f504a609641128229157224945548649095e117c440803b1dae15a46e2873310e6178c3a5868503c6011a399c305189626d484d95cb0a86094c38ac22910e514de29b84808e17) (ReplayFast.packedGroup 6 0x5b48ae85631a7a233c33e84bd143a2aa424485dd0a3105b63c0875717b6078c496842508463e4403a405f9fba3af4599847116c62cbc15a8c43040a178c3c088830ad253ba014c35500be2adc01d8a4f00662afc1ce805b12ea0ac40b683630e921a540ff81bd02fa07b40f882150f5a064422f877f03ba2ae434180290fa6312c53241f18a2a0d8a0f6c03b149e00cc55f839d07fe4094197419191a6242414890c90e5905f601d8a4f00be2adc0b68749037a1a540ff83630562016c0f6817d03221df44698909052214f439641ed80be2adc01d8a4f02da1d24618863f037a1a540ff905d06c60ac402d8a79095e01d446a890b11a20a4429e872d0efa1dfc6b58ab9046a2994406895b225d06f63c2951a8323017c55b8033157e00ec527839d056225d40de817d17b61df4795821482db017c55b8033157e211401d8a4f073a016c4ba889f127605b455c81ed0ee20ffc5ed81e3065e540c22b871b03221f5435f844d0d0107b60b68ab912ea00cc55f803b149e0e7402f8ab7108a016c44f893b15760ac4a8788c3095e06b40ee88c702fa073e7e1867f042a0644578417d8076293c02d8a790c7e06ec0de8d6b1faa29920b6c97500662afc01d8a4f073a017c55b884500b6227c0e78a37112a243449d8abb056200a44068a6502da05f4277816f03821d1c29e8692839f081464c81d1065a063c3b8417d80522994406884500662afc01d8a4f00b624ec44f8abb00be2adc1ce82b112ea05b40be8a8b038218fc917841317b608543b8915d08de146a0e0c67d15e6457410a417d8d161ecc406803b149e016c53c87010652489c371843515521224850922e82db00ec5278033157e0e744ba85610ad2159c545821506522f6c0d6841d095d017e422803b149e016c53c805f0e46218c3b1889f12762af40b68ab90052177a0b6c7630d1205b451b81c102fa15a454583730e1a2a6c5a386b083831d8c01d8a4f00662afc02d8a79073a25d430e884307e2416c196832f0a0e07d40c88275042a1c3415a830518e22a2a0bec17d0cfa1a1417f81dd095e223c8ac417d8fc20d9c3ef416d8076293c0198abf00b629e41ce89750d4a0c1c0b188430c3a01241ff82150ace36041b3909a80930c1ca8184570366078c2b6804882c70fc482d84570a0e078c10a405f9576017c55c8163146e0d540198abf0076293c91c86a5108a016c53c839d12ea4a2c3bf8b13060e299484d821d01ce0c7c40884310ac203641c081b3257a3a9a0b1c863157a092455d805f1572058c01d8a4f00662afc4ba8d0d0efe2c4c0be816d153607040e7874b0ace0e4a0e7cfdd0d1e0e741998215072e2314260820b08b24d5a0e0c21d0076293c0198abf00b629e41ce81ed045e0cc45328bc7076a32da0b6c16300662afc01d8a4f00b629e41ce857f02da066642183f1203e416a0b6c77f1a1a25d430e831d151615a424887e90d09058e01d8a4f00b625d43a38b970eda060c55e8d0d0efe230c1c98b1302fa159c10a88d3121207c422e872c80bf05b45cb818300662afc01d8a4f00b629e43bb905b0e8e2aec4318abd0052299402f8a370dea1a1c1ce897502c6382c1828199043a08f489784131c4a2f2a0ccc80d0dd21b945ad877d035a15b43eb416d957600cc55f803b149e016c53c8863157a00a4532805f146e1bd4343839d0d621acc0fa820f065a165c1f885e50382210a0b1cabb00662afc01d8a4f00b629e44318abd0052299402f8a370dea1a1c1ce81630e8e1c9435987df03ea083c2b4832d0b2e2a2c1f885e50a61058e55d803b149e016c53c8863157a00a4532805f146e20343ec8c710efa2a2cb23816d169241c202fc03b149e00cc55f839d12ea1a941838c4b00be1c943c28d8123f615b202fc30700662afc01d8a4f073a25d484d8cb51b8a064c3a38a8b0256138c5a38a9a807700cc55f832700be2a6c0cc8203108a058c51b83a7055e2af4183827f14ca1f440e783cd06362fe41a781f50792094c091821d04522ae4406825122f200ec1098583057e2f4c150425184fe29940b18a37055e2af41838033157e0e9c0cc81cf17f207d412982291572080c55b94c104a21a5434587b31b91073e1018163146e09fc53287d1055e2af41838033157e0e9c422819914f2057c1408db118de10540e789a5043a03b422a8a1d1572075c406868b0f66058473586e509ae055213fc163146e0abc55e830700662afc1d3820303320c6413f8ab7067e29e40af81cf0d120fd450e433f90220c642038bf908622ed40fa873304a50abe431820284ff09fc50e868f02c628dc1018199039e3bbc53c83f117f2530404d427f80662afc0b18a3704060c6402f8a9b074e06641d8932d069e07d41f886fd0d29058e101819900be2a6c4ba827f063220440149299075e0b4c55c81f5069e2adc203869708e629e42358863157a30d4157841307a210641bd837901da087436081f302c6223a157c033157e080c13f80291572017c54d819905a62adc94c81f506320ebc1a78863157a2d8c54583f10d2a25d415783a9143a071c5548b71067e114c3ea86830d221a1219fc1d7295637fa157c20304fe017c54d819905a62adc18c83af069e0fc494c81f50d2a1bf41b7845084ff080c0198abf00be2a6c193897514ca0e4419f827f0b16163c314862b0b260abc1f88451089e)))) (q (q (ReplayFast.packedGroup 6 0x62c52689bd001204340148a49007e0dbc9f0855521ca03a452b85b5040220cc076859f148e18341bb455586421c042ea80a9201a215a1b7c18b014a20445268009137a0e0c2da80ed06de0df2105c83514a900a60c580291499062e0c58eb7014a08741c183a9142204444ce90e529763adc052823b0222160c40b85d7240e2b8c10593e08317029475b83a90aaa2842014c5af137a30445298eb7014a0e0c2da80ed133900262d789bd1d6e029411f90e50012304452440099d6e029411f90e5043a0ea450880e900124f847bf86c08013002401480a510223adc1d48a11007e0e0c8b280ed06de0dec21c8fff0bce292c30f858d03162ef21b7c00900520c7c41c8a46821b02941ce83a9142204341c191e906ee0e74052842f13fd0a5e30d803281d30e0c0528eb701d2218c9f0803f038e29344ff882f14aa1d7414b836f010a52ac7ff42978ab615c4467905b190503a6074886314b503a64228d0f0bc229342f38a4b137a31dc41880330b6a03b40bd829701d102a611f83210e5602a47658b608aab0c8437e42f58aaa27343e582f50701151e2eb854717e612b237ec81702220ed41be46af905e158a348c7ff102e48022fac1112af90dd60f283a90d060dd422b438581c60e12052c0a518b517ce052880481eb029407a45f1814a399a2cfc0a50b3d0a36052828c802302940084031814a00c22f7c0a524dd179605294888bbf02945a945cd814a4bf202ac0a500a90d960528364879302941e443cb814a0f2a2dec0a51481168605289888b2f0294434458f814a17c22b1c0a515ad0f1605283c48aa702945374551814a2b6a29ec0a5152914be05285f28a330294559450f814a17d2286c0a5154913860528a5889af029451344c9814a2062252c0a50e3d11760528ad088a7029438b4443814a2b2221ac0a50e4110a605287188807029438e43f58d1612b21eccd9d0f01046e2bf807f02350f46b1586848237046c0904393901e15ec00483af0632476403f80b906f60d3c0e5920e8717128c2f08d62870f203c251818517150e162d385ab0bb23a6a1bcc66910b638221b7c71307b1052605290f7029229ba138c80f16760a7400685830cd21534a8b85d684bf097c1388cb6812724e4049412d84d204b20d4c73f03521cf21b3d1c324550d563ce833f880a24da14bc3d70c3a163405d8939017106d620182970db106462f389d682eb15ec40b831f017205ec0ba800d085a0e0412086710fce17420abc57b145217740ab8a71063e3c2c68081110aa6035405c901302ea19c20abc33f15ba28a4007839102ae2b2c1aa8a5b06ce02ec06f81d106620cbc5d78a4303ea0fc45ef88431b7e06440da4367927228a44e58bc308c218ec31c833f15ba0d540ab857b2a2e120c05c8175277a49e21aac15715960c6c9109219080e18c423084e112c5055e0ab827b880e10a20abc00f07220d5c2ee857b14b6055c05d8fed0665055e052876d043217742bd89cb0c7218ec49c951720ea02e40ba961302ae0554264827b06210cfe05292348667037c5cb884305f3168c370402d805a2a4a177c00900510b3e0f188c8857f1ffc2e642af8d0619fc30f947a854308f400740a590360294430800e814b02945ce423d801220e401441159cee4342052c0a5022a08f2148c2ef118d0a065558d65151909fe29785210e8108d65248dc51455045643081150469094651a8a891b8a2ac211ec86119c608d64498032841720c401941f18e4e0e1422b8d7707fa14a203cc079150507b603f811c801f003c56f4191881205b614d8190824b36fc092403b81aa253a019c029006600ec434405b83ea208a01dc029036a00cc55f803b149e016c53c816d156e1d8c344839d03da0fc482d832d0ede17bc0fa827527f6208a0f6c029036a00ec527805b14f205b455b81ed05361d8c3448e170c3a36fc54d88870b1626a423087070d6107b601481b50ec61a2401987430e7e154475186b10fca21a20b6c033005221a40198abf0076293c101816d151600a40da805b14f21d740f885071d7a416c54d88430c3a36fc0f6820b005217642f38eaf19a22872105c03b149e00cc55f839d0afe33ba0f6c029036a00ec527805b14f20a6c3ae81f5040a07b2101c39d21f507c63e6816d151600cc55f803b149e0e740148ac102fa20bc4ba8781042a0f7c0298c9911c2245c48e8a3703e208d450e8203041610942d0844708be071c6de8aa8846b0794367862d00f5082e0198abf0076293c1ce8029158205f44ba82150f9a2a2c101820b0f822efc22f420b80522b04327884f191e1e5c1c58aa8840700a40da8ac1040629943b281c715723abc3cc420380522b0401d8a4f00662afc1ce842705ee0e2c75741f1946e1c4c3e6803b149e00cc55f839d065a092c0fa81e5143a00fc0f8844f05f20c241438e0b076a29920f8c1e5143a077401481b5158216842118765038e117c55c94e5155105f61ff8bdb065e212c812416d80522b0441781b50076293c0198abf073a25d402f8a9b0afe21a43e6875d02fa118423783371b7e07c4153816c83e300a40da8033157e00ec527805b14f225d4560882f00be2a6c1ce857f10d21d740be8461066e36fc14d88410d2a32640fa81ed946e064618782ce82fb00a40198975157e00ec5278ac1105e017c54d88690f9a0e7434b8693040e) (ReplayFast.packedGroup 6 0x163c07682c10efa02fa160c2ef1072291c529895d0d821afc10e849d0c821fc452288111b5d02fe52482ef1072291c160886314ae03c4528800914a625743c4878b017e18fc32389bd0c8217e46b5848709ce12745228a4b0d860d6411791330b1611ac2c984cc817f29241778839148e218c52b80f114a20024529895d017e348c24c81fd038206c40dc8bdc83831e2c3c4888f08be23dc23a86930eaa1f3c0e041fd9a4612643c5913318421ce48938f930f9e15b444781fd09a502fe160886314ae294c3c5878905de29342738a4b2266187c39c8cd1017d163e52482ef1072291c160886314ae03c4528872314a621148b28a4d093a1afc582877d0f12139c52591330c3e149c2c5846b08e61ce431f888f07f622e448581870615149e177800922ca29344078839148e217c6b5841306ba291224ec2ef1072291c524858f09120b044318a5701e22944529895d149a030452585d9139e10cc092876b0a4d0306899861f0b1611ac39c849d09da241c47e80c1080a1dc4a87458f89120b044318a5714a60bbc29988c3093610cc3a38a4d0a4e292c30f89948a4f203c2ab85d920b6356432f85b889db127447f890709a62cf420244e7939e155c2ec843320b604943b585b889ab117c1c3c77118e10bb62eb8b67172218fc5248c9714210b0610582ee8013002427042b59b863d92138c79316fd03c643180f082531ac435b870d135103c652b8a5312ba0bbc0788a490ad21fcc526812902fe1df4502876304e218fc67286830c3e079452585dd142109c6344873f0e7a203c045885f0a1e4b8c138954682ff15a484d87d70fbe0bfc0bf849103be191c243888504ae0b3c0f2902d29dd095e34291b9046b188c393417f8ad21f7c17f93e92136130c25e902d22c2095a094ca5701e229242b482ef0252092411a84c3097a05fc9f487df205a458417f825797b21a1432386430c46011a0bfca5701e2294c11a8d0d14aa1d8c344877d02fe025c39e423585de03c45248a5314ae1fcc526880f091212440bf856912ba4fa43ef82ff03be18fc3238d59095e292c2f18625059e1a120efc5690d063bfc167417f85de03c45248a530fe629344078a050d122cac2c1957882530bbc0788a4914a6295c3f98a4d101e15a451584ed046a3b5c230877d140a1d1c25e868909121cf4971908705da200a078c4e1021a295c529895d05de04a401a80f102fe28ac18381df149a26f412b82591a46459411386bd213632d415a877901ce188c0dc856c83bf04a42708a5701e205fc0208a2b006a04345298ccd101e08741148a4502220e1c594417f806a0bbc39084e1021a00fc3868a1103ca04d409b80ed017605fc2cf8a4b0c3e334431f85831a4105fe52689bd1a4655fc34140f1825200d417784e1021a1354078803f1422079409a813701da02ec0bf8a4d0b1e2ef430e834082ff0bbc40785d91496187c668863f13bd04a617784e114ae1c840868a5312ba077c078870d0252203c2f085d91422292c0f2861f22661ce466889950d0a031c31f855b0ace139c393848908aa115c686841310fe0fc452a885f148e024e04988c6825329344de8d2309ee122452584e70bce156c6208a1081e3138452b810d09661a3c529895d05de28ac18382c1149a26f469191650ca6126429385e7142207944b989ad0caa078407886831f8621fc0bf81290cc5149e52689bd1496163c30f91331842162c8938b2302460f767c98ee88583295c515830705de1c844ae88450bc2176427681db14220f2c525856106ae25cc4d6873910fe291c06c866f196d077e177872105820f7452b8a5309da156c27284890946343452a868905de03940ef850089db28ac52b8d8121361d1c3be8a050d1239821eec2ef14ae1c841608a2b149a348c24484e50ab628046c0909b18421d1c502894914950b06177870d1fe613b42ad85270582292c30f84f7149a203c34283dd1ef51c86230847d1852292a1eec70d1fe613b403185270582292c2c19517226602ec518438d87ba154c1c685bc857f1a1c15f471f8fb2144c3ef42f199960bc40db4671829254da279c18b09e50bb640782ec8b8320442e0463d80ca3c1a08ec57f023917de2fb86708c3317dc31e45058bee1412280c5f70a0106062fb81808067186401946158c2a00ca38ed3a7006505ee0bd803282e305c401946018c0200ca31bc6370065182630480328c07180c019417382e600ca305c60b0065181630280328c6318c401946358c6a00ca330c661006513fe27f80328cbb197401944fd89fa00ca1ebc3d7006516062c080328afb15f4019471b97061cba222c38d1111000600084448e3344f441342ed90020bb2366c149179d07be07f81ee8b830c7c4dd438f902a1b32188c70706210476295811c83b30e3c0ec43a3902e170218ac80d0745005600a831482f30c840bc416b864205aa38bc45910411b862bf86e08e1300644144017802e209232dc0652c59186e00c879e8717199c1c5461787621cea1dbc081076d03ae34480ea87cf0c7c1f343f98af60fe2309c687166d183640888748b3f15ec32d45719ca61682132c2650aa1155e31c88988063218c01840598d0e01622aad5b50ac50dbe9f0800e840320342ab418ba1ea158a086c39d001102a601f8701015103a630980328053185c01940099d6e02941c183a91422)) (q (ReplayFast.packedGroup 6 0x1ef45ad8185064200ba14bc17b027b1c1c30a82970c6e18d4281941700ce1514187813c83a7160418f8d8702f62da40e984e327060a5c25180968b2b20cc03c458f8d0e1bd471a45658af63c02284c6370a1109ee13d8407069e0d34ab784f485e720442188b1f10221a1ca55837b07020ed412282f30bb514a63b382228a4f160c40e42cd8b020b321d1cd8b0745142631a806689eb1b645b4827289e7101c6f58ba12ade0d3c1a983af298106d62c08c7b0c6e18d4033817b0cb606d40699397051a138e330865d00191356315956c895307340c0443781d24e2c01943bd9e46393ca0c861486bf1abc00743158bce2ea2176c1df08a10afe1f789db0c29082e18f84071605077e0f181dd0a5106e6203831b183d06ce1d883190b1a16d405d80ed265a0df40a9825d04890226044808700120c64177812f0366190415f820b07060ebc8b28d2317a20bb43a487550ea6077c1578acd144606e46de84990f510bb669191650c820efc5628ac3143e52343a6874b09361f8a15fc3190762082e40882ef22ca03b459a837a825f27ec1774087811200240978747010620441764083902210dc8d18083010e0c6417787bb0b0647641d1838105d637ac3a0850100c614840c08843068a02e2097c863011200242d7874706320bbc08c820b0efa1f142998315025e1a34640412f804604bc5f6835f09660eac15782bf237e0ef456a8a250e9e187c3429133018e1f021dec749159a030435f43ab906a2b121afc023005a17141d5861f13150c5642c81b6841719a43a3811904150bb618c858319150afe0c583a90e922892157cd690e9208e60f28a24841735ac0af41df8e92288c4b98a3c823319a4408831905de04642bd807f23b202e436d85d70396061421888590a9a060403085948233204418c81df118e21643d8811906f60ebc12241df8cd2160c408885f030a35ac8ec85d71a42128c2a6850f133e165434c80d3137d034625185d68113022459a80d0828b06144088201095247644ef412f8ac615443a4844281a30024044812f028a161c18c810b238a218c40882ef0afe200c0878613070603440d98bd10c8220d46b48a3d144613cc7e191bf0cf2078433140d197a22b545588ac70386289469187510e9e07940f083e50d0636f445487c1097203420a2c8630632042c8e286bb00460bbc30f802306320d5c9b4858d0176396c1d8814502c606ce55787491555058e32082b70b6a348c6b28bbd184242d40ee82fc828b2ac415b8a248047008c551412f80120c64408812f07624f9a097c0090e8e0c640858d8b0afe0bbc09784e308f61184a6c861d0b16286469b8a98825f002443183190216362c2bf82ef011220440a2885f0c7e17241bd8383277204bc5498a1703ca0aba097cbd102c628940978aa282c726ac5ec85b303ba123c0574145801220443a38d8b0d0e0c640a287bf0f7a0034369802f805e0e020a2c57f06321ac460280b3108627141bd410f86320ec4a5585d5057d042e4088201211e217c689814500190226004874700d31ecc3458057086206a45d040578d161ecc39f816f10220c64177880303d602240c280570a0201a49c840898d161ecc39f816f1022153c8d484fb1ab65364585806109a1002600486bb09c22574177810d05da29240ef8a5104161be43808a5714560c1c18a810b149a45946918489106a295434587b302c2087460090e103f2022400290b50d2620e43a38a47035221bc1ab832108620fa41f88163036626b47ca40899a4602245798d8121361dc464786068113348c8b285610ace127c47f84d3072a027c7c481e30c4602240ca410b80120bb4524820b09c2043438084a702ee29140ed85e10216043c2c18238862b00241768a490416138408687010c7e26f42538177148a076c2f0810b0b9e043e076810f06be45fc584420b85de082c00482ed14922034177868b0f66489c37182c514990bf629a849f11fe241c48588b502023e242fe88350a1213d20efc00905da292435d82ef0256292c899861f0b160bf433e8315077a29346918f93216a14d40ef431585de00241768a490de604ac525861f05fa334450884d5062a082a26ac42b007e13dc52642fd85da292400486870de61384086880d0c7e26f425383bd0dd2291410e835f01da0bf21c3c56915e60e1a176c2ef05da082a1c3c9410f06314a11ac621046902be3a6874b03c61fa41ca80ae85db1384259810d00121aec4ae82ef108a1c8c4318a570ad20bb431f86470c8626f49178413093a1d1c6ce83871496187c2e286250d0a078c438438780121a2c95287b310c615ec64083870c3a268c3f7449d98e2314c17f8872870f1cfc42192a51cd10bb643184e1021a295c00487230d7625741778ce517b2187430f81e5149628441608a4d01aa272a160cbd903ba339430e856915e60bbc77f88451a46123c3f587b710e60b8464a41df8c3e44cc52689bd0b660adc89380f1893e03344558906817f15a45ec81df15e6077426a400990c6295c0788a510012294c4ae82ef017e05fc3f985690efa1e2452682c101da47642938a450c7e183c0ef8af3070d0b064318a5701e229441778a53017e1fcc526880f0b8a292c843895d02fe1e2c3c4856909660bb4244856509860b0431f85f91a4217743f742c18ad22f640ef8af303ba31c43aa8046817f) (q (ReplayFast.packedGroup 6 0x36c56586930d2a11840fa811881b715fc06d81491086165c5d785e51f46091a105ce9b1085036e0a4857b1086165c3a380db175e11847d1820b048f057c418833484171a4c565411981b6165c2f29083175d036e2bd85ab01c6091a030c061055a0464203800b108220fc105847901b509960708264841714f42e682ef0802146402b820a88030c640f58082823301841568319087e0bbc0a484011b7e4dd428594c1013606aa041c0830231100618c88430802446221fc2ad001e165c3ae872e82eb0c6440b85d900fe4e8c8ec84a302ea02e425485d088031dac071835312be0d3a1d6c84322323a6c07180f4874b0c64085868c8727002c203857f0eee11fc25089510b550e162e0809b05d638920dcc40702bd069e74d80f480c306e42a882ad0292154c0288597034e01842bf884113aa16f41838081183e2c9c1a8c1f521ae117210fc4832431018607089cb0a32018400582650a7a15fc040821e850f05bc3d987c8843f0bbc593820b8fe61172030d11900c2020436f8217183d069e0dc859705de154c26b820b1b7e210489585190102320428581a7041a0f22105c1b9055a165c03e81e883db15ec1c241e985de06ae41c807880fb101c18d8107223207a4071807d035506e6431800f055a1d7407f86da8343273c1ed84330cd2482caad417981c20c6c0dc86df0c7a085a0acc09510550526295857f03d901461c180510632056431c81790afe052403f81a082930e0c028821f029205e4a5a8051041610c41c9420b850e082a150c7a51e910a1e0a48179296a05640318051087e091e5d78596841705240bc83a9049d06861a8852f0b4d05e60ac863900c6014418c83830d52038410589c72442091c2bf85ab0a3e52ac05c81a102a609740bc837710224ca422081810a4a03a2141c3a71485099623c889a848f05643b38051063203841c18e5a8087010c2298287050608ec6d941598292014418c83830016271c1a7834d01c6019c10694b48293014429482470d52271c1648217048e038402889c70d520b246df89cb0a32103c10581230a520a84076831906ae0c9c12481590afe0eb447188ad013a02e408081ad03020bbc0a442478706014426b83a50b7a15fca998dbf063201fc1a885a704ca0bbc123852e850f010c229828687b30c642bf833c84cb0e942de80510a52099428c83d908010996007805104ca14a629484d7074a2e642de42a180a20a8429685bd074a135c35480e1138e179c164800b1b7e19b2296c38300a20a8418c95331b7e15fc03f8351869e16ac23c800a8543014418c853d054214b42de857f067a0d4490f810f0a32353c22e435180a20a8417783510a5a16f402895331b7e184e29781208a5b014412483a509ae1aa472c89c68543014418c83830542146440b857b07b2200c20085bd0c26133c1d2811109ad1006318857b00a2205c18c838300fe16ac7d191d901d20df411d84e287b301441a8c07f048f15ec18c838325d60d3c1648407081e36fc2d385ab043e4764123818101710a8600782659062052603f857d0c6216bc007805106320e0c1a7863d0b56101c0058fa30a5a00cc07481cd04d6276c8a786ae80a301440a4838307b201e435b82a0828710344df40518d6e05241c6921f0802050c1a8839114e2297c4b082ef10c6014477f82650aaa3cfc1c346b782920e0c1ec86b7070605241ec85948d6f0e445ae44018be60e4448743d9880e455a1a8c14906a20e3217cc78916fd089636886b6819f26043e683d880470bfc3a380cf14d61554011841d10d9033e17f8089019e2b14209841705ba0b8496b86c1063e2b340858aaf0c8216d40768697171a4a02067c2ad01120e744088ac5089e1154a8383f11ad24b5c5da8431063e1a5c10292bd147a0ed41bd4023855a2b143df80230ea61d544c083e511ce0e5c45382ff14d6155420e8d77089e07946b480cf05f2002420089d51b62089451e40cf8b26033a17cc39d0eaa1d4c3a3898103a20cbc51e83f107fe210c10a83950c3a26542bf860f01da047c1ad87cb00de35dc16f87b703ae35a401685e705f213723e5c7af0f8b191c257411f883a047a388c39d17b61c423dfcc2905dd1ef632087f089230bbc3de8491025d1ef6546802d0d2512462488acd06c62b0a248c569097a13145e8817f09221dfc1df878b017e35a457d86970d26191c8dc86232b96011a3dac77b0f591ec60558c8a8f5b019c6df85a7034a210a3d4c6690bb23ab4092462d8c5a0f9448d479f908a165a282c5210a0902d638380b48f1b1a5454e4785839600a23b0c7ff02f60fb23a7c6871aa91d3614e87bb0e7d123666f86c10d7e08c424643418d161ed41a0473b8e761cf23a1c73d0ec21cee27e80668e5f210c07fc8310c61004607f80fd00211cb627e80e88e5713043b847218efa453a1a0c4ff0e790cd60b9803283230c742bf82e5032207b419a810d09c20e6c26b4335863a0d043d58b9710860fc4386847d0d7207d42bf81ed01760cd40048d0e83231c34095803f03211ba6418800e8db731ec2ca46d382f6185233cc8310af919be2c18518839307241c0465f876240022edc45d06e62d342de45d58642476430686690bad172642183230b5515161a7835304220f22281c2ef106a158a156c5630d5e003c0c2c83505dd042e0a2810a805f2034156823f15da) (ReplayFast.packedGroup 6 0xd40058639008609940308863080e057c391823d00fb0bbc32089651502297453983490581018601a800b0c72010c910840d080e02242cb83e70ed218e42be84fd01d200cc4ed81cd0f4a453a021c035001618e41c9840700a20c9c030831900fa0bbc43180950af6155c043807f0216320424884610b5602ec19183450086133c0768c650881025601a800b0c7201f4030811b08f220ac3fe83d880fb036c01a800b012a155c2598507080e0fc4028807d049e20c42cb8a85156a1f3420b8f39041607946de84df0d05036e01a800b012a11e431c84070afa16ac21b84fd02bd025601a80610236025403f81b8810b1574321868280ff205c2bd8319081e101c03f880323b2021405c4095806a101c005840d00c20c642cb811b02be205c2bd87730c7213f407491d90cc2138c15092a1273901f6646824e80c300d4005840707e2014403e82ef10c601842ab81192b3602540f28bd108ae036c4878a6319a219546de8234823311440f288391429018601a840700fa218c028806107e2002c31c808902320254acd8bd105de079422b8121003e107c20a8a731a7e2f643218234823700d400586390c2504662838119101e048400f95af17a2113c228921105fe0c140f281dd03c60b3c8b08a170ada0be4261835b1442122410e894a82332f4408c9211089e114418281e5059e458450b8fad1435036e20a8148812b4e3c540407d806a101c34f83f100c2014403e88332c3e1142044c1b9006901f66ed8a28808315f408d85a6806b014404a8089008203844e385e7010204741a986df03ea530403e82ef10c6036c6df863b0c7215fc41e85a908c200d41c583f90a023ab201ac2ef006a20e434b8a7a806b041c36c81e72482055434b8035158e28e4963825881b7022402080e1023a025404086df00fa218c422835303ea179c4e3872300a2210c2d6894f0e8e118434d8a67158e28e496382b9196a094c64782df0e2901f602080810dbe0224070811d06a653044e380db0c6236fc31c883d0b2e0ce408b883128410106044809500fa36fc31c857f0a5620f40d3831926ea2774020817510c61004214850b057a08340f685ef0b3a13aa0f6c4b10a9a07b2106c575140207b63dc874082eb01f40d3857f0c7618c430e809502ea087a0d3c50500f9052650a912b14ed038e18d8107118e24f203ec0891086446470b80e3034e036c044911901c6210c3a38e1700a201f42bf81ed024216ac00f846101020d4c0fa869b143e2aac3328b3081b7036c044c095041a0bbc0a4808901c2179c0408c1f03ea15fc2d484610d2e0eaa044c20d0292218c177832700fe096c18c808906a607d4131861d0afe0cf41d286951b0a287a131c14904b601fc18c834f075e0d4c131884284b701fc106814910c6025425c857f108616ac23c84530ef5094641a8a231b562aba106c095041a03842f38081183e05240fa825b0c6215fc12885a886e3104c6f5869e84b7083404a8081183e07d407081490bce53d42d6857d04a31184418927a841b025403f814904a218c46df857f04b61764040820d102e47644ab85d10172128c0e685f684b70944318861d043d094603f809504a216bc3c34251812a01fc2cb814910860dc499581a70afe169c2d584c701020d4c1a783c904b61b9c2648c8a848f00cc7918614843f20c40c0ca29041633420a1c597175e210a099c20b0cf9046e2be8437077a169204ac051012a18743188dbf0c7214ac123876b0302218c08d80e1138e050c10f843502661ffc3fd831b050e1282099c051012a14ac0c08863048e36fc31c811b043e03840a189c70afe18c430e8b27094202546df811b183e07d42bf8181048e2c9c028852b10c618e410f80e1028639dc4e38123054e18ec318861d020e389c1ed865b03ce003420992410a66055404e801f29ce1a5434b801906b604cc3d786410c8e1444128411b8302091c04a8dbf0ed614ac28e84010235060604a8dbf048e18e431885970302271c19c83e7906200aa19cc31b1c4e0a6c04882cb0a020a820c0c247012a165c6df857f0c7618c403f83390a3a0c6440b835316160af48ec80b907ce021625481810bae02141fa43e7902e0c6404883e704fa0a8228ec0950a0b01fc29584b99b7e114e040820c867314ac08dc52f0235091e04a852b0c72091c10f80950a560ce4431824701c236fc31c85790c62114c0af44a1a6a24f546b2946088a721746f981f50866216442d85050ab212246918aaf232a2aaa123c0950a560ce4431861d064e01fc123831901120d4c0fa8695143e2a3469f8ac6848f01fc123809488833a5450b8569144910fe0768d20875b36fc2e083db04890ce604a86311062065a123c15f0a5618e41238dbe826f2f4432286470c8614745148a7115a6079469e8131026e03bc25c814b0d8508361068352848f0c6c42e820d841a17c2105c6410c8a2ad204ac0951c2e0eb4910820b0afe1792105c0951c2e082a0d3c31902b30d4c1a783af04c5036e421875d0b2d025606d884302b20c644e381a71902025407a8149063215ec08588110f61069e2bf8319067a02542f2415982b2057a0bcca8d158e58ac5ec415981b6210c18d81790af60564640417981b6210c431814902f21d1c17781a7017619c41238d2f0bc9091e8438641106a4ee208cc3391501036e0a488430e8e))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c6b58107118d063615889710966117c2578487120201ac34a869303fe1aac35f818d000a11a438c81df07fe4bb4342418d92e20274266406b8ee21d4c0128bdb03c60ffc8928ff680c3010417780610a7a14643f9845d106a05542b1405580120e0c052839900aa32da030c06b006a0434020886317d20bbc41a8061151a2aac5638c11058101860358035021a01044318be905de20d4004820300c22a245588aaf1dfe33945ec862303ba0e540aa8aad111e05fa030c20310c60bbc2c38d2322ca037c076806101ea2a440aa8a8f093205b452f831f102210c41c0896f06f6087412286c1076a070432a8a1682db450407e81c10259055640683b880c32a4c56a926b204e3bfc24783cf072a1e04536811f01460182035c035021a01044318be905de20d4004863f038617e432086470c860a045448aaf040615a434281e300d62ab40bf888f072a050e3a9887a80d700d443188450d762f4c59387b30d1648bc24e893d00d60f541f08747062626ba09bc65309321cac14240f585de037c8b28d23182201fa06fc1e30c462ef203fc2ef1dfe2f64160848f0fd606c40574061a28204e2020c07f00c201045428acb01be20e42be40df806a0dbc52d8a8507e60cbc05d80df0bb2169c41c863081bf00d41b78a5b150a0fcc19780bb001e080c2cb87cd25ea092455a8839222a0fcc4c685870c62169c2f38a2903ca3d8c62280e10496105c32485fe808319e40308595106201fc06f85d9006a043403086310082169c05d90c710661d745238fed1085037e4188035021a018403f85870c62057c04a89ff16ee431c419875d14ee29ec42185b502fa080c1f880ed01c20cb419781d703ca2fbc05d84dd1429025641993f280c315fc03f80f50b2e02542ab815720b6018406f861d1b7e334431f883512722b6414d813701221e9206fc09500fe155c82d85d90b4e1eac0a1406181aa018204ac03501ea0dbc56585970f9a26340078a5b00fe12cc55a8095041620d456c875d01be0f3c5698653040604cc51485e7010e33bc7898dbf108207d40b68a428267079409081e10f821a0a06fc20b156a003c691898d096636442f38087040618745de813303c614d43e085150a261a4a04acab5001e263401a8a5b0b0e18c404a80df145207940cb8a71063e05542099511031a391a0cbc1e501ee080c0df80e080c3176401a863101be018207ac0f51062035207ac0f50d5d04de14d8557127a3d243fb8cd90a0103d6418807f006a18c406a80df01ea1764030d01b00c2169a07ac07f0c62037c06a8035021a161c04a80f517a204dc18f8155082620bc93e817d1ad206361fe80e081bf179c18a85a720b6037c0a1415581aa18c401a815520b611e418a85ab1f7e0afa0aac631028605cc1f44137806a04344178aaf14d650c42d99141084e213c3cf826f0a8201d479840f581aa00d468740d58c62165c3ae88430232416a04ac631006a18fc30a81730286102482d8479031901fe2bf803501aa025407a8a5b001e0dbc5428acb07e60cbc1018839131a296c2c3863102aa01fc514863f03ca031407040f59062025406a803502aa03d426b84e11fa201e207ac0d5012a055401a80f506d229ca07ac035021a035404a863100fe03d40af863f0cc2055441981371429055631889cb0aca3e8c21b4137902e18c40f28bd915021e943ae8843064247641f889dd08a20dd42098c87080503d604a8595006a025431880a502be431c4ff875d1086122c19b409581aa00d41e6809501ea296c007836f02ae165c54b812303ca1f34042815515b21d7409b8357063e361c1e7881723b22b4c0ba8cd10c3a210c1f88e4708ae104c16b8935070203641e58267035a1e941ba41758c7e191c2eb84890d7e2c141aa413795b2003c54b81e5010a165c3e68acb131a29c4101817515a60bdc090813702cf073c0b3860e826f048c32384af12560e543ab80c50c46119409b417590260ee20aac8350129054e16e82da8243188495a411d9026207207fc8170e8a10b421791d92386175a07ac831012b035401a85870c6201fc31f866109c603d404a8ad914b626341b78157159633440f287c301c24094681409581aa00d4318807f0cc2138c07a80950d5d03d6318829d0b2e0a843ae84fd20c1025601a810d01aa18c403f863f0b0e343c4178981158a080c0be80e11ad2272c06f80bb02860fc404a40e18cfe3f0c316407f80fe185407485dd1f7e3e8c07a40d581c20354015883101ab03840af863101c2165c01a875d108636e424185ab0b4a035429740e18b2e03843188dbf023a03fc54b8ab50fe6270c569411d81c218c40cb80ff01c1046e7df88ec81c3165c070875d1086416c205811902362a5c55a820b0fe62b4c1e786d51b223e8c06a85aa823720c408cc4fd02f600ca070c35f02322b6441a80e0823320c4070c0e10b5605ec12340e181c2050c1f8803501760252070c173048e16ac2d280df0a5d02a61da80a881b71a1c9b240959be2343a043c3151362418203fc57d206e03a2030cfbf048d01462be81a50336091c2d54043872a047a01ac0350016103420786390726010c070922100c2014418c86a9076207d403f80ed010e421c55580899bd216aa043d16505dd01fe408837b06fa10e410b81e704ba054a028c035080e002c31c804300c24884177908d00a2) (ReplayFast.packedGroup 6 0xf9430e830a815705fc3c580aa820b29dc3208d2322ca037c3f9813681eb15ec17785570bb2273c28081250ed61ea47568c911a4102ae2b4814305f2021a03ec02300820bbc03e8093907229ea03ec04101ea00d4086802300fa05dc00482ef012620e43d982ef14ee348c2bf8489164e058419d821d1c89024e43182ef15022ac44e48d23147e122411f816080fb03d401a802300821a2c431810d00120bbc03e8c8101564d045ba810516ee080c1f1883914ba29cc50a8143012504165e187ed1395024e2b481e51aee0214049407d81ea00d40118041021a00242bf868b0f66218c391880d05de20e453b8a5d00fa348c0a485e7091233bc6138bee81eb057c011c57f0045012e13481ef22c900ee32080f480470104011804b0082008c08281550076177406284ad0cce545c69040c5901e15da043c1df0d0a1a0c3118086807701044318023020a055401d85510a7a00d400482ef09ae042c2a9844308ba050c15881e50ad216840628085072a024c08f8231225d041601d85030081024e0628683010f0e543e2403b8082008c01d804b8aae273c82d84330096024c273404b8aae416c2ec880f10c61ed449c81a08077021c0208863006a012c5f6802300120bbc5468ac3158e05fc1df803b020a042c53340c58c464352043c023010e00ee2ee85af007618e424186e0810f010401a802305de0314043810b8862361c18f880f23b224d41c083cb0476175433482e71ad503160208863006a04340258bed00460024177810b0e4604745498a5f142e2a3c15881e5024209a409986470c8607c431183ff018a17ec0ca411d97da203c1778845023a053c5348a1302fe0be469f878b0bf202fa0a7c5690562053c17c8269028602fc0ef85f90d09053e0a78a210c8e190c0f28d3f1aee195c31186d6823b29b411c8a25159e0bdc042812121f6059c32383b302e9042e02082ef010f022401a80410012043443182ef00962fb410184910046203c23789fb010e18fc3238643058e05fc3be877f10be104c5ed878b2805012e01a810d0082218c011800905de01840258a67151a2b1c2b481050bba047431f8ce517b23bfc30e85a70b4a02ec2308331065e1314159844722c209348974105951a2b1c2b489792c5605e41e880850c8e188431181f080970104011804b00c30c7c085404b8082055401a8041001215c4431802305de01842ee811d009618fc1688203020a2a4c548815b06c618742308564820b080c4fd856919ca2f6477f861d1396159405d846103a227f2030c2ef00c2022641a8a9080c30bbc2b889fb0286021c030808c810f4ee43a4838680c315a440782ef0c7e191c321806110be1df462987df055e095a030c80f082610cc577826c8047010401a80610046021c00480a507360c7c21884d70bce140c7138124810f00d4020800910c6018425980230a320414281844308ba17cc2a885a105de021c2a9831f0862389c04e8dbf0876135c0b6801b03fe02ec044408785de348c01a800910c6122465e84d70bce26c4789808719de16f46df863b0c7221040fa803f053608344d784eb09ca09dc2d190d082db07942c3816d0932348a0b6c4c111ea11d40f08fc30e5104160aa850280470184259804110c600d400482ef021a0634011897115562ac4158901d02aa2ab40b68a63063e10c47138dbf0876286c0f28683039e158446588fd0326326434a86932a1e07fc355810483271d1c4b4416d92e20bdc0ad861d0266286c2f380868267056c0f281330d061afc3e9819282b719fc33e89950ace077a099c1e503c21a0c0e7856d0a6a1b2a011c03500820184086818d079a0bbc422916501da04cc41a8be90046056c5618ac50ca605b4533831f102210c41c0896f06f6087412286c1076a1e2c50f89292c56195411a80d908a905b62d984990ca61fc489587db0d82287c209877d0bce26c404388410b71056e0208023006a04345f48133001201840c682ef22ca03b42d984b30b0e065c0ad831f102210c41c0896f06f608741228249076a05b436081a58b6612640e0834b03ba2f720b6ca2101be0ac40f286550cae36f439387170026115c192869682b7065c0208023006a043409982ef031a0024030815b006a043402082ef0b6612643298be9106a459425983cd001221142c380df056205b400f8f1319de07fc14287530ee20f94009890909823e4c7c486cd06161874043415b8b6612248b280ed27de179c4d880871e2633bc30e8dbf1082056c51d41978082008c01a810d17d20bbc41a8133001201840c6916501da16cc2598587159a12640b6808d063e2044218838106f60874360877d038235ac32a89db14460ed4122402380820bbc41a8133006a04340c685b309120024030916501da218c4068197158a080c06f802314d60c7c2188b8d06f60f2c51e85e71e25008e56282ef22824f3c2f38f13147a1c0401f84db073e1184299869300461d4ca014133806a043402082ef031a16cc244800900c2459407684b310c62614563883504062b540cb8acf0ca604cc51285e7010e26c47898cef0c3a36fc4208a3f02b707d45de867d053600fc0eb855b135e056c13b84ea832f2f4c40683cf0f661a2c0b08c270485063601a810d00c20104431800905de18fc0e186410c8e190c55588350bf22abc0aa8aad031a09a4a818a6307e2)) (q (ReplayFast.packedGroup 6 0x4960da8407175e05cc84f41218c6a1cb208ecc990465046e35f864f1d7a017c0be90fb072a1e0447f81178d561a4a08ac7630e7e1cf44d492e31045044e2b8895c8217449c10a86291fb104161a580d905c2054a07ac7c3042903ce3138fda81df1c342dd40e986420f5c4ee40e7800a37ba06dca8501d609d41558a5a81ab129c4b540c588aa46f422840bd9602014403294d8815f28cca2890e0813300142099431006f0c6c01b40979bd6471427994c1265d025618d80d3255d022e0408924811322b422f841d020102161c88db080ff386c439407d8cb22e3a028cb010e7501366268e1b00930cfc3cd4037836e13ca01ac3d701b500b61098dc680471a545b1802c803f0f5c369400580460bbc00f8005006a00dc28187630d1211f4094873f118e21441b9812b0f76091442c877d0092154c02881aa809304ac2ed4037803e0014011803703d21a243b18049012a117429e85190be63042024c6890e9a20343d9807d167605dc1b34037803e140c011c01f001e165400f800f004620c42be80d480470d7c00fc03500460024422810d000a007c024847d0256218c01b87630d12208c1b9812903ea1cfc3be88c7035a2ddc61c8a7d150228bc1838cb52136094c2b08227045203644d94049803e00d40118009021a001401b804d009201fc11e868916ee1d8c1778a7d14e605fc3be873d0116025c31f8bd903ca031450a407f85de20e42088a7c8093008c11e804880fb1a243d9873f02de2034143905f0dea05841d08321071d012601a810d0046007c01b804d000a1d8c34487b30e7e05bc40682ef12ca29cc01d8a7702ee01246df8639053214042a6922a809b008c431801f07c60bba024c0050d0e007c01a80230012043442183f1065a0cbc0fa80bb0d66272c37a8943060e28ba01dc03b05dd00de0af801f806a008c004810d000a007c23e812b006e1d8c344874d0092208c1b9812910a2231c42c81f5048a014402688010436041c2f383f11011014618f9245070100de2bf8037000a008c431801f032204ac01a82ef0d1e014430e8dbf0c722104153807d058e01fc55795ad06da0c7c17983ac80ff190406f950b0ca619f44fd8567106a260451e940310e21e2c65a407d8b3e17644e784330666046a028c00508fa00d40118009021a0cda01bc0050046007c41e883f204215fc23e82ef1f1616ac2f380bb070a094401b401f800a00d40118009021a007c3b18049118e0134400906f1bca041a024c689127a15fc6df8048803f15fc01182ef0112001401a810d00460024028801f033236fc153861d10c601f4177807f101e021405e88a102fe33943be877f0c7e35ac42f8a6b15f6104c2ee843f1fa90216177897d159e2b342b48ce51a7e2654342863f0c8e288405785dd1e1231c46908a69089203b47ea407f80fe25c45568ab1155e1d2c012817e80fb0bbc06f807c803f218c1778b970306022400f807d210d007e5cb8183107e20f43a3886300fa01fc04c8009246616ac05d85a50aca3efc5da801f06620acc5e8886305de021417b80bd0ad20f0c0a38621010d02f6431812e81331a8c04ac939190102164be8acf159a15a462981bd18e21e0c182808709e2188428d814708c248ca03fcaad15623da4557407d85de19043f991651a4625f403f8ace80a3008c002857f0d4d01363448009009236fc49e8851127d0126344876310860fc482d847f0b5602ec11240418e9e4a8a011c005006a165c3b68049004611f491e8219129a1ff42e4861d063a4bd402282d519a22852011c04907ce012402080050b2e00d40118a8525ea30e438381f504ea057a011c03500460124318857d000a165c3b68843009a36e408693c500a21984271865d1066057c3d2875b0ae61a2439f82e305320bac3fa87ad0e0e17742df85df145e044c34f8b2c80a336e41f8857d0c2a03a40cd809716e6175c2e787f7102e1774188869f008a376c50a404d812a20cc9ca4049808200142cb876d004600d40868049009a11f491e8705043225343fb87fd0ffe01442f48dbf063a210415e83cb02ba0fb42098bff257a20c41be945480a3167c2ab82e513520712026c0490082165c3e68023006a0434002804d0af601444c68a9715a6055c0f2808500fa2b643448d8714e20bdc0488099083e03cc7ea409980ea21e42464091817a03bc098407d906a0122028c831009101364798831128e2a5a024c041000a165c3b68035021a18c42be81988083010401a89fe808300d452d8831006a15f406a8d0e804700142cb8fd303ea008c024804118722e7a024c0050dde1db47e985c7025600d41e0905b1272210c6df858f05860af4492815d01223704165804c804700142cb876d1332171c01a8a5b004620c4020c6ef0eda3f4c2e38687025618c42be88430d920b24028819b0f5a045c3d0861523a602643734023800a04ac01a83c120b6210c6df863b0b3a168c2c781db078a0452002c041000a008c0f440058046010417780050125004e26984c100924c7a002c04105de20e401a804105de0024011810d00fa057c391886317da21142c38a7d15020ac40558a7301ea29dc002864101be194c0d28003000e07fc59e8f2b20721a54009808700021e8c7ce87d501cd00162c38a77020a19048b280df0fe6194c0028f891f260a143b8832f0e8e1d4c48483f11086) (q (ReplayFast.packedGroup 6 0x1f0434181dd03ca077c04b871b14521e545218a71020200fc3608713076a42f45b24007809a008452d810d000a2a9c01b91270b2e001c5538acb1d7a2634101839511060f7c47087cd012e290c0538a71003628a401c842b152e05345978b6319461314195867b0495006e0f2809119ce18bc6214007809a008452d810d000a00dc2cb8aa715963af4893898d156a080c10a88fd0b6616d435d87cd012e290c0538a71055232f4021800703fe006c34b8b630d2a162424f80730ef1010e55a80fd131a080c1ca8215154e04e438484950a761a5c25780890656370c8974021806e00140268aa715962b644c685970f9a03dc0af88371d7a3a840108ad300862ad406881e51452031c0738a4314e254ec91c8b4d0f26077a021cacb15a63af41939127131a2dc40218a29018e290ca9d9239042a198c37d845e80872b4c5b88acb1d7a449c4c68cbd020a033a010c005009a2a9c5658ad9006e03dc75e815f064e449c4c68597024a2ad42da85b300ee29c46c880fd055232f40638043148612546de802102560d648dd40f7800a2a9c565859707060a0c1d48391145229c4053861715a6039c55a85b70b6611840a684890e2600fc93640e78b0204bc17884e281a30f345538acb18ce0c9c893898d0d0603dc07d810f0f822ee45384037800a01345538acb15b226342cb87cd01ce2b4c633815f106e00dc0868d0f1fba1f0c07a83df072a025c4708883148603fc54b86cf1452034455a81c714e2318c1848c4b08be1e4c8ac40d19fba03d445b87c318ce0e5c32680d102d21e5458286c1291a16c4116912d099900de2cb8005006e0a0c1d480c7145100de5538acb1d4220dc5698c670c7e26343e680371452031c521953b2472034455a8581025e29c474493470cd6465c2f540d18c9a2dc420284af03be245c2f1807a806f0c9c5538acb15a6319c4c681e509aa00dc07b8663072a2ad415a84d91bb5031e18d840707764abc89d834d01ba18d44a94037879a0c9c2c085af154e2b2c633863f131a079408f8817006e03ec217842d0c56031c00685910262053407680d0823f2b2c56981e501ee319c4c68a7118c6047c087839504924d1c2268e88823f079431580c70d0a076429b410f8cc60f7c8f940fb864e0f3401b841301f503de3a88c1681cf01345658ad9000a2a9c4c685970f9a057c07b80a70506290ca9d809700ee296a04bcebd1fba07441028053072e032434b832d122e221409b4077902a2a9c5658ebd131a025c75080e7085e10b454b8a290e6e1be4087807681ef00140268aa715963af40af898d0b2e1f34538839101ee16040928d0f1fba080c0298397122e221408f81d1040a032434b832d026f1624378411f931a03fc54b86cf04c228a207fc471165e310c33a94ee81ef01345388391000a2a9c5658ebd02be263455a82a90c92010c4de8fdd040608541ca845f023e382c8978455045619dc21e4043809a29c41c88005154e2b2c75e8ad9131a165c3e683270636101c75080f7148603fc021862b03c643c403d841d0a45010ea9d804302570e441ae835b1bda03f4110830281ff048c6d583c9068d03de54b86f9049203dc514803f07762d440a340f783ca03dc4cd40e7864e0f3404b841321e2033e0f288f91bb50136418804c8133187c2e294d6809b49a4002812b009a37bc89385970f9a033c417898101ce3af404c8a5500be080c5488781193227a436781c714450266002812b009a37bc2cb87cd019e057c4178acd1d7a039c2c08981224e20cc1938099006e10b4271812f031635a407dc5c30cc61142073c12b009a00142cb87cd1bde20bc56687991302449c557956916e23af40738a5504061e04a0180fb0abd039e00285970f9a04ac02680cf1bde057c4178acd0f3255a45578ebd01da449c18f883301ce213c3608413043a13cc1d8837681cf0c9c56685971092039c1c183a7031644ec3c886350c2d039e5b889810b86500c33186fa819f37bc417912713022b142aa943114d62b3475e884f0b86109c3cb934707be04da026d2690256039c02688150b2e20cc0678581105e29fc18f80ff0cc2138c39b8241085a0e0434885cb1f81033e09591270b2e1f345c9882f155e057cab485b301da3af424480cf14aa017c1018a910f021be464c8a3d047e2bac5c640cf825620bc75e80052ad203b40af831f224e165c8db8097080e28f4209842d085e0e9c067800d16661a5454881f51ee60dac1a6404d809a165c3e680051066449c41789810aaa50c45358a7f109e04943be8a551d7a080c877805f0f0208745488c99233a28f2026c6bb0b2e1f340264147a276101c18d941b0c6a1bac1a7404d905e2abc2aa943114d616cc42785410099025e18f8407012d04ae4189269000a165c3e6812b028e04346f7864b108e20bc4c08a5502362b320a3d2690c9e194409580050c7e4d842c08def108e051c4258817064e20bc4c08acd0d7e12242eb812f106603b40c58a231ad23af409885c308a2031c33141478b2e1f349219269105e26042aa8a6b159a170c5a682f71d7a050e03a813783be2384062412f902e332c088821d2976175a095d26926c2160431f8005025604340738833025e044c4178a55286229ac1ae805f01da2a44130828c825f03fc09789b91eba33ea097c28d01da331207acc6701e904ae2cb800502be) (ReplayFast.packedGroup 6 0xc00f80a7074e0ea441980730eba28bc50a861700ca13f4048863f01ce213c4ed8720814f01cc41980a68163117c5c18ebd0429029e1938a7b12ca170c75e80a70f32213c89387970cc60bb2053c63f108e4fcc35f8581102e12245b740978006007c03980e92789024627e86350eba020409080290f4a1fe40e5828e81131d743d0868b0eea1cf430586050103536403181210ffa02f203ec003003e01cc00293fe80ef1d743d0868b0eca1cf402284fd0eea1814a6c407382f601cc03ac63507ae0462039c54b063e416c1f483ed07ae10bc14d800d00ce13fc31b8334805b048430a80278c6e019a00fc0030e46165c3e68005003e26345538acb14e20e440138ad3005a1a7c54285c3051626941178049008601361f98ebd057656943c0869280873af4021404983c60fdc2284043802e00c63c08694805b0e444c68723079a00b452d8fdd21f6225475e83de804f000c2cb8031004e012497a401f80061c8c2cb87cd000a010c026801f0d3e4ffc08681131066297453d8a4714fa00741ad835d165a170c75e8fdd05ee08bc0288781087a213c34987030b121e5c07c8584803f01340028043021a044c00187230b2e1f3400f8849109650dc211842115ce29845338fdd21f6001c36083950f02436c01ac8cd0239007e00185970eba010c08681130e461f3401a801f14ce291402ecebd0b863f743c0869310fa4104ad2401f800605ec1ae80ed12720f5c05c80bb0b1a187400f811920b60fa45b492a680a3193c32883fb00ea22cc47080c503ca19dc80c858c806b165c02680050086043408987cd153a298454f8a4b05262cb42e182f717b600d4070826f109e07740f285b30f2e027428840358c9e192c328803507f6457495a88b3013a040a026c005008604342cb800300924ffc34f81130e461f344198a5d14f6291c00e805f14ee02c453940498006165c3ae87a10d161cf427e817b00ba1d0c49c905b07d22e8c31b801e8087165c001802d0d3e00143e6802727fe0c9c4198a5d14f6259453e8391268e38cc1188ebd0b8600d442791270f2e077c08740358c9e19440a1402d8eba05ec2038c7b0db218dc31a94c8804f165c001875d0f421a2c1a090dd0e7e13f4040800b29b218dc300860900a21d0c15e829906fe0d4c00680d3272e067c0ea400380060d7a003c6291761000e00188dd106a000e0af8027000e000c026809680070f340138003000a2a8456c89810b2e001c3b68aaf006a192c566802d021a29542d991270936124c548879901a202242578a3d11aa1a9414a94810ba500b663d861d0c6a334432f8a22804f057c00185970f9a2b64a188a6b0aaa00745578007004e2b340168a55014e4d1c51e402d8006165c3e68ad9286229ac2aa801d155e1604003876d00e601dc271402792720b3200ec64b00fa213c2d98c8f1c3609bc02440038086001c2cb8003105e00b40268097150a009c52d92f5018e0fcc38384e3003a0c3411d8a2918720ed46f04027905e001c001802d0b2e013404b8a8515a6205c4c680430eda001418c8091004e1a6431f84e30506290c8ec8a2905a20794668861d10861a0c1f889ad08a20c0420984190bc60e04257821d0f261b1a016c02d02bd009e3b68beb2b7e0b4c05a87fd1082009a016c82f0086000c0648ad3156a26342cb80070eda00b40868a5b1fba2dc40678c11152e0224521923901a212bc35285e317620e52068d50b20821bea044c7050eda02241eb91e502f61494135856f0a9e1fd4019830f0a11033e5b88fdd131a18fc3268089148648e42578487110a1a942f183950ba6162c60c846d1b3d00b62cb876d18f6187431b86350b1a00b403340c9800e00d40af40c7864216042cb80070eda04f4383804d012e205c40191d92706151c0b8871d05ea1fd41878d4500ce18d44214097902e0c7c8ec817b012e007c271842d23ed025e42081d28123160440b8d8923b20edc3b685d70ba2143c38280ef098e0e8c35c834304261424421404d86420b32013c3bd086d000e02180070b2e20bc013804d14b63f74048815f0b5e2b4c538839105ee263404b80a714861cd49a386a5169a107c3c984af090e174c2f188b119a2000c08140a78b021db414b870709c605ec053884316d218dc31a87ff0621029e1f88841024e091c77d409795a629c431f808914861cd45a681bb0a861202048cad314e20e444c68ab516e2057c04885b309321ad4209893902f60fbc1f489db1082007a048cad314e218fc0448a4304521cd42d886c281130f5c14b404d8b2e001c3b6804c80ef0c6c2038c7b0c062da2039c597000e1db418d840718f60a5c31b863500ce084c5fc834d01a60f22026c15f18f6187431b863502f6163403380bb0cb5009e5388597000e1db47e9899903ea11840138a5b2586049a013c58b004e057a021c005266d00de4098278804324542b5400786be013456c8835000d006e0f1818f00f6115c228891105ae117a003c005009a2a9c5658ad9131a165c3e68037224e00840868a5b000e2b4c63387c307be0e54470801b02be025c5218043145201cc538831f038e1bf454b821d16661c9416d407394861f346318309189612bc3c982710d7e337c54b8489092e1c4c2f0803f002a166c27440438192328c367401b954e263489380f5115a319c3e187cd156a16d46088b71152e)))) (q (q (ReplayFast.packedGroup 6 0x8455889950eaa0304012c0250d7d0086320912b1a46308406f8b711f261ef406686c111521f3c010402d965e2b3c55689950eaa19046918607021500ae00184070636041c463886305de2034345802915120b141b24029880e000c18d8107101a1a2c19480e3042d007e00b80030c3e0bba00bc4070006003c18d8107000a298400b801f000a000c007886315460bbc00b8995072225b4203831b020e231c193880f06f2217c2098027153e09a42e1815b088a191c22f88c100521d4c3b880870faa441a014c78d0146082200fc86314c20e44551896d05de2a6432082b919ca348c8b2933f091203f400f8a9f034a04b200fc80d17a60ca40a84017801e187400f861d18f61d1c203800f000a000c17786210c46218c1c88aa312da0c6c08388c7064e203c1bc8da910be003420985330146009c54f878d04d2170c2228016804f0c6c0f5401f98f61d1c2039119000a000c1778a990c8232f450c80dd17f207d43c6400f801e057c00ec3190006001420384310e1613ca007c00310c6003a00dc8630005003e00182ef0756000c177800513f6057c41a840706362a8453585550e723aec899861f017626545fc81f509ea1a5461a874718f606742688065042e4abc5118d6909aa35dca014003801e1ba400d800f0b2e000c3ae8005003a2a9c30f858b08c2007c34480270d61007e5538a5b0c3e162c89980f3131a1c8c3e68acb1d761c3c34a82030f01006e00786e90036003c0018597000a0074553861f003e0a0c1d48bd514522b2c5978a97007e1c4c0e384f71569007e0078005003a2a9c30f801b0632165c001875d0b16118400f86890d6226643828ad3152e1fcc1e98ab4803f003c00e802b000a00740078aa715963af489980bb0c3e263400d8319080e0d3c1d881811452079426a80fa8037007c001801b0d12003c2cb8005003a2a9c30f858b08c23f9c013c7050e0e1f9408a401f8b2e000c00d8bd5071a003c3ae87230f9a001400e8aa714e2290c30f858b0e72118441189991fce07d4569870504522a5c12a8253096e12ec17d86c500ba19f200dc00f0b2e000c002801f1072006a00fc0a50e461f34418898d154e2b2c52d91330c3e032c06182bb0b1618bc1fe84730061006e00786e9001e2e7c007859700061d74002840718f60c6c30e801b003a2a9c668858d145202ec5fc92af29820fb436e819d04fe186200dc59700061d7463d861d0636101c00787230f9a001400e898d154e2b2c53886430c8e0e442c5858d165e11cc05d8bf9069e006c0fa86950f02170c8df837103ca53041dd8a28803b20c4007c0030b2e0014007801d00e6007c0148045004e01e2014c321005201cc344875d0e0e31b413a83d70ede56cc107831109fe18dc0b88843005a1a840b58524804f00142cb8003001e0074039801f021a0c84014875d150a291c9f98a7701d2034453e8799004d00a62c0881717c9009e53a8fdd14fa259453b9395000e2dc438284af04ea0e540fa888a803b00a42e680050b2e000c0078029003e007402287071066036c538401d821a1a7c00187230b2e1f340028a8514ba259453a8a4722be3cd4877835d003a087453b802714fa4d1c17b822f145e0144383884f18da1e5c25980070ba61f045df40278f4200da00fc6890eba03ac3828e7f09fa4b8ca6c8f2f004d003e001801f001e00cc03985948067007c00785950053000c03a80030b2e1d740bd905b07ae00a40198ba3053a1d849524033a0b60fac14d8027108500a60bd905b005a0a6c57f401f8b2e000c00f80730e461f340028035131a2a9c5658a850052043452d82031e6a0132014c035000a2a9c0018acb0b2e007c0398a8500ee2b4c02480430826106420b804f224e00a430e80a7012e19f429c86be80531d74a6c802909fa01ec3be87a70f4a0b6c27181cd043a00ca03dc75d29b213f40328073016a453c1758f48809f01cc542841708322b2c56987230f9a18fc014861d0c6e18d403382a700ba1afc29f844d08be025c4958911009e078c3ab8b3300f501762a1835480531d7404080290efa087416d4049806a165c001801f05060ea407b8a290c7e024430b404386322a9c5658073150a01242e1804300ba18744208cd114520ec4a9e405d959626343ae87230f9a536428384fd0f021a4c23094dd0299010e5658ad30b8601cc5428049064e26343ae87230f9a18fc02e82db0d7e0874244853f005201f404b8227045a010a03ec63f0c9a2ad42c0881716dd00a63ae94d90052020427e87850f49017631f831915a61c8c3be80810c3a18dc31a884100ce017416c845503ca28a41d88807069901762a1898d01621e743268931156a0e5407392b5145100d62cb8003003e01cc1ab87230f9a001402e841b26f2108c4b28a7500fa043452380e914fa3f7404488491d7a080c36083950f021d6401a40898c96213408d407d80e6106c53a841b00e6022453e84250846104c3ae807d10921b0435f821d014e536401484fd016a1e9c3d284e3039a00ce9c88032816b536427e806500c60c6405e914f0fee47844ed40a7a24e1874a71809680530c643ae94d9010213f409087a500521fe40e440978c6e18d4a6980b080fb0c64209884d27e61b0440b821d23c101762cb8003003e01cc3ae87230f9a01f404b810d106629ec523896500b9025e04b807d0b2e) (q (ReplayFast.packedGroup 6 0xbbc5308a9d107229d40108a9900531a2c406813e8043218c551868b0f66203417786411a4612240b086e3043a02bc7198701083a2a1c24780be803b0074005800300120bbc00b8b9301e620d430f886314d62b145668f4f0b162b5439c801b1d7611ac4ca87a2803b002c00182ef003a005c41a861f158a2cbc2c68a910856166200ec6bb00160434001800905de001400c88350c3e26045628aaf165e16342c58f4f0c82032c239846b0c5e16cc19683fd18420e5c6dd90328037081c1fe8126801f118402d400b801e000c0f4801b0006002c407831b071200ca00dc00305de003c0d580030066218c007855108860bbc002850d0016203c203831b020e231c1bc885f0826006c2e2853d003a1784293401d8b7a25cc26b401b800600cc18d8407020e002c40788c706f236a40068863001e154417780050a1a187c01b84d703ca1a7429e84a30b060f1c13e8db70ab1004632187c480170014007850d00060bbc28c80110632187c00e8021003600cc431876312de154458682450a7a00d400580ea8037006c0018011001e0014286851905de187c00e85510052359429e40298d0e17cc37981410a62018c1118cd109ad008659f82d2803b000c177800f002200740d54011801e000c17780110356003c00185530a3217cc65e84d7080e0c6c00d83170aa20e342de830700661d8c398802106a10046007800305de001428685530be6110c01f85bd10c61544014845d0c3e168413480110eaa056a008c45d04d214649c48cb50f1216d400881f90d2900a6007800300660bbc0d5800f005a14f42a985190be632f426b802901a62fe201fc00f0a32000c17785530be632f426b81ab006f101c04a4033801e0ab2016c00f00060bbc002850d0a3230842b488630aa1007e54f93471465003e001800f003e204418c802d10c61d8c3448be5080225bc03480330a9200d407584a5001700dc356847b00161cc201bc31910222f943448f2f053e02cc9a5873e806b101c38585c0806702b41694031955a1ce4013402d801e007c0af831900062044002840708621c2c04d8bb504f608dc13982eb011d00ae39c901d004f187c2c5858d0c82348c8b28c21056e42d425a82fc804b187c53b81631501007e001800f05de007c43187630d1200840128027035e187c2c58461104607d4108935110720e3452e8a7d21be28ba013c00305de0094007801f0ec60084431868f004e03ac30f91330b1611844b3882309de08441c684a527aa12cc6919165184219045de84590362027c59185fd031211dc41c8165117e23ea013c00305de0094007801f0ec600843448327079a101c18d8c7b0e9a038c0838ae90e621874463800d0422163439e81a909f6027405d84ef1742019c2a284130306048c06688a3116e009c33f86730bf9009e32090eb121d00960028003001e007c3b1802110c61a24177896d14c22a8c54f8391004a06bc0758a7525f2021495582110e1a208c1518a8708c212f435e817e804b0014001800f003e1d8c0108a9f10c629841c88aa312da0bbc54c8d2322ca190432984990f7a37d49df86ed014229d4519840706360c1c4ac873080431a2440687b302de016439f83a102c233b4045905e803f057c00f8017001e000c17784070636218c574913301762fe40fa8211058e20d456a8a6b21be28f200fc017001e057c00182ef003e02ec899401f8d0e101c18d813b17f202dc27a4019906a2a8200bc00515420614001400f802e0c64001800f004200642c680bb003e07ac041883f02b1007e00c800305de00840078017003a20444b7801f1072163453b8641177a0adc0eb81b31429008600182ef0c3e006200fc003003a0c643ba8057107e2c0405980d7236e274a00cc00500060bbc00b801d0955005e00182ef002e024c00b8003001e0c9c00280210032000c177801f1072297200fc00305de218c2c5846b0e7216345c98ebb165e1c8c42280250b5e203c01383e3132a00ac13480c1095e0fec35f801f107222e4485877d0826061c42f863f061500ae41c8a7c804f0e4400182ef0e723aec59788630f66009c4ca868b0f660bbc41c8a73244e0354380821d074228bc1ad8e23199a300420e8183008d009e5408a93010a087406a40258e722e4c01283e3107229dc320916501fa07f409640258b1611ac2c68b2f07c6265401286f714ed00968958d2322ca037c07e80f08043005c00182ef000a187c00cc4ab05dd005e001800f10c60c9c1778005080e0c6c08388c7002e25e45638a9d14ce187c1c891330b161ce44ca80190b5e203c1bc802710be2b0c2098593003e11642768d3f06c2123200fc3910b261afc36183610296079426a84670e4e115200cc61f0b1644cc1408aab0966190489580df216a001c1ee4017802e000c007886305de007c59784070636041c46380210b5e203c1bc80271b52217c00684130b1614cc00c847308d6163405d8bf9069e07d41c18739005629b453480c10d2a170c012402b863602ec1a783830a660de440785930056052c3618db50b063632015c31b06f2203c54784a30b0651641c5827d144215640f28db68043005c001800f10c60bbc00f8b2f0636101c1938ebb1726162c2c6873908d602ec5fc834f03ea00ac0108a6d121e298c5348995224e3e4c61a87a28043162c235858d17263aec5978695005a) (ReplayFast.packedGroup 6 0x187c4ca83fd2266030c39c82f70ada174c610868519be111c288400d8c3e26542c59133018647e4534803300fe00748168394800f000c0058009073a000417780110c3e162c230801317d2005c41181f5065a0ff41f88c390ec61a24391913301861ce47ee884514da2b3c54082f70e9a001c66f880b0a66003449c8106800f0174003867f0cfa14e40ef40178c3e162c89980c30e7247e47ee89fb132a0b1c41a8a6b05ee20e4257845f1172061c01a810b0ada500c3208685205a145c4c885108023002c002800300120e7400982ef0022005c00f832d03ea12ac012c00104ea1a243b1800310220c7c218880301660e046438548803f000434480031022002c004800507e20fcc53a831f176a02dc40140118002001400182ef00160024009839d17d2298454f883515421a243b18aa3107229d4008832d03ea208c13a80250efa1cf40d492e30a3e24e4386905b07d2104c00f40258d8205fca3a870d150d0046000800500060bbc005800900260e745f48a9f05ee20d45508aa307e20ffc1fe8e170c3a26540ad863f0c82191c54c856d0022121c40785830d0a22140f2844b088e286438f87e1268e0d6c174851700721af425f8a868047000c000800b15022b5421887630d12208c358801984be0572009c00310c60064010800302ee0d5c17780130d7600aa010c0010016000c00287630f66006c017816f1fbe4b8a00ec8af095e040c844401980060bbc0058009073a004c00088450c3e162c230801b011a03cc41a801880370004343800b00061d8c3d980411045006630f858b0e722e4c35d8ad5132a01fc230902d0e4e1edc3ec88651521004e00280030026007400086870016000c00287630f6605bc7dc92e30e9e0452009c003001600240028aa312da0e740008687101a0bbc54c8641007616cc54384890de61b8c3d980188003000c43180010006002c00480210736135c1c1800505de110c00985510036204441c945d00f10086001800505de002c00480010886004c2a8801b1022143430f82b101e63d3c2c5862f0e120cb41f883f300f20c7c2188bb501360a2439981f280371174286861f0aa602942868fdb04d2168441a82bb10fa0ac47a7858b07e61dc4384862f11a608bc14a81f28027000c177800100161aec00980550355004e0018001000a002c00488630a1a1544177861f088616840798ebb23f217147a7858b09ae14f43178013015216f418386330909004e221862f0aa6006c3848695101a1d1c15687b30d161cfc14481f3043a088437287010b790006001800b021a008401180010012009443182ef23f2287c30f858b1e9e1ce48998ac3172620441ab8ac7107229ec18f8431004e2aac0888ef3070228e4963821d0d4a1b0c129845903ee0cac00940278c3e26542c5864122ca304485a80070f8e2cf430d40258046002c0108001000600241778ebb01e62e4c1ab861f23f21ce42e28f4f0b1618bc235883504061a543c089950f1e1e8c51d86ff0061008e0018863000a008454f800b021a00041ab800300120bbc4228aa30046078c3118bdb07fe19fc4ca95030c8e20e406c4023800a000c0058009021a00040108aa3153a0bbc4b68a9f056202ac0118a99003212ac18f8027072a00940d688c71ad6042433483f1065a51448ec860c804f141c795905b0efa0422012c431063e2044441888f0d82087465b838101da044450c83cb03ca04d4124803c80472a7454f896d10220bbc3209165034a03b4360821d1b5e12aa010c00106ae000c17786bb0042008c39c802702ee2aaa011c0210006000400588630012008c3d9872300120bbc0798ebb17261aec1ab884500520ac410a83e5116e242441c861f22661ce42c58995030e11ac185863f1ad648bc0a2802480531aec1ab82ef0e72009c0bb8ab080470bbc35d83570052187c8fc91330e72162c38780271a3e008c55784cb144500a635d835705de4fc439c8061004e2ac2010c00500022a74002800b021a000c15282ef003a00840b084891a462a640a28201245d008610e823f015d007600c82ee8003002c001800500020072008c56d072a00444478681005a1f7a000c8630e46043400482ef0226008400080f30052299c5638ac30c3e44cc39c899505ee3d3c2c583fb095e22f441c8187006a4dbc2e9815b1e9a1894117864109da1b0a01ac3fd065a07ecae584d308b617f2014c0011d7603cc101861f22661ce40298f4f0b1610f4387892f08d61a543ab89950f461b5c534841d045638ca000ca61153a2a7c551801b0156000417b81e30c46037c5ed83ff0d0a115c4ca841f0fa61f5424386bf0d262404355400185ee006c000899502b6191c008845f0ada01ac34287e10e3211242258593065d000600d80ab05ee45742fc8215026623f40008029006a01c462580870fa61f5408b86be806b0e542b6888f0fbe1a0c016c44908961c42014c04b1a45008601082ef107200243d986bb10c600b45638a7b006600a455540338c3e26542c586411a46359485a800709f100b639c861f0b163d3c89980f30d161aec08987231d76017c235862f040608541ca8053002a244c4978033005a18442158a5e805b00b434a403391fa3aec30f8033132a1a5424f802d00d900ce30f81c3156202646dd867c805b1c8c3a387570e7e2654144845f045607ca010c10d0226))) (q (ReplayFast.packedGroup 4 0x6a2004c00700060bbc002850d001600242a9861f001a004403c83f3001d0046006800305de0014003850d0aa6187c008800f80060014003850d0002002c004858b001e049a008c0010006002c0048007001a1d8c65083fd079a1c8c17780050a1a154c30f8fdb0aa21684347858b0b1a1184195801b08ba004429e846d08c60e541ef8871002a236411781f3052a01bc4478c528023000434487630d62002c00182ef000a1c3409480e50bda148421989870c31003615680078006218c002800b000600241ce80010d1e0bbc008913323f2187c39c80c30b1611840038357001a1c8c3b1868910461ac40fa8c39065a0fc470b80170026009c00e8a7712ce285408885210c3206740d182912a8e1cfc4d485f51305007618f84310031004e001800b0012000417780110c3e162c230800d104607d461c8689000e0d5c0098031132629f200bc023063e2a02006c003000e20441ab800b00120e7417780110c3e162c89980c30e7247e45f480010d1e27ec4ca800d106a009c2cc8aaf02be044418f843107023bcc10e8a3d0d86333422c84b709d9003600182ef00260b1a003c00b000600241ce82ef0022187c2c584612266030c39c91f91fba2fa400980010d1e211400b8723104607d461c832d07fa001c006801d004e29743af8a62803b) (q (ReplayFast.packedGroup 1 0x1a243b1800310221544002850d05de0c7c2188be51c4e003c205800b0a6214f4586866e8017000c218831f004200940058018801f0c7c5da8107118e) (ReplayFast.packedGroup 0 0x6218c003800305de002400681ab0002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115136 : (runProg 6 (evenMask 217) (s2115136,get4 s2115136 0) p2115136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h81 h97 h122 h126 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2115136 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2944 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z4006,Z856,Z856⟩,(R Z1506 u62 62),Z2304⟩,⟨⟨(R u71 Z310 71),Z3351,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4086,Z1000,Z1000⟩,(R Z1741 u97 97),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z495,Z3645,Z495,Z495⟩,(R u32 Z1174 32),(R (R Z1900 u69 69) u97 97),Z2683⟩,⟨⟨(R Z630 u69 69),Z3929,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1374,(R u121 Z2102 121),Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3085 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z4026,Z900,Z900⟩,(R u32 Z1541 32),(R u48 Z2331 48)⟩,⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4118,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1772,Z2571⟩,⟨⟨Z526,Z3753,Z526,Z526⟩,(R u121 Z1258 121),(R u70 Z1940 70),Z2699⟩,⟨⟨(R u70 Z673 70),Z3948,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,Z2158,Z2833⟩⟩,⟨⟨⟨Z188,(R u128 (R u126 Z3200 126) 128),Z188,Z188⟩,⟨Z942,Z4045,Z942,Z942⟩,(R Z1584 u96 96),(R u48 Z2383 48)⟩,⟨⟨Z428,Z3488,Z428,Z428⟩,⟨(R u70 Z1093 70),Z4139,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z561,Z3868,Z561,Z561⟩,Z1303,(R u7 Z1977 7),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3968,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,Z2203,Z2853⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 (R u126 Z3291 126) 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z983,Z4066,Z983,Z983⟩,Z1693,Z2421⟩,⟨⟨Z463,Z3550,Z463,Z463⟩,(R u7 Z1130 7),Z1845,Z2639⟩,⟨⟨Z581,Z3909,Z581,Z581⟩,(R (R Z1347 u59 59) u155 155),(R u48 Z2019 48),Z2783⟩,⟨⟨(R u48 Z752 48),Z3986,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1465,Z2258,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3028 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z4010,Z866,Z866⟩,(R u126 Z1516 126),Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3359,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z4103,Z1004,Z1004⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨Z503,Z3661,Z503,Z503⟩,Z1186,(R u6 Z1909 6),Z2687⟩,⟨⟨(R u6 Z644 6),Z3933,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,Z2135,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3097 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z4031,Z907,Z907⟩,Z1553,(R u48 Z2340 48)⟩,⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4123,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,Z2579⟩,⟨⟨Z530,Z3810,Z530,Z530⟩,Z1283,(R u70 Z1947 70),(R u61 Z2714 61)⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1394 32),(R Z2167 u122 122),Z2837⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u61 Z3226 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4051,Z951,Z951⟩,(R u32 Z1595 32),(R u48 Z2387 48)⟩,⟨⟨Z437,Z3496,Z437,Z437⟩,⟨(R u70 Z1100 70),Z4150,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,Z2621⟩,⟨⟨Z568,Z3896,Z568,Z568⟩,Z1312,(R u71 Z1993 71),Z2754⟩,⟨⟨(R u71 Z723 71),Z3972,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u96 96),Z2209,Z2857⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z4071,Z987,Z987⟩,Z1699,Z2427⟩,⟨⟨Z472,Z3603,Z472,Z472⟩,(R u71 Z1146 71),Z1849,Z2644⟩,⟨⟨(R Z604 u5 5),Z3915,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1351,(R u48 Z2028 48),(R u126 Z2787 126)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3992,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1477 u125 125),Z2265,(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z3038 121),Z35,Z35⟩,⟨Z886,Z4016,Z886,Z886⟩,(R Z1528 u96 96),Z2320⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z4108,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1752,Z2560⟩,⟨⟨Z510,Z3689,Z510,Z510⟩,(R Z1210 u96 96),(R u6 Z1920 6),Z2691⟩,⟨⟨(R u6 Z651 6),Z3940,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1382 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u61 (R u57 Z3117 57) 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z4036,Z916,Z916⟩,Z1573,(R u126 Z2361 126)⟩,⟨⟨(R u65 Z408 65),Z3425,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z4128,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1798 u97 97),(R Z2588 u122 122)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3820,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z1952,Z2732⟩,⟨⟨(R u7 Z691 7),Z3958,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1404,Z2188,Z2841⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3242 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z4056,Z963,Z963⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u48 Z2392 48)⟩,⟨⟨Z446,Z3505,Z446,Z446⟩,⟨Z1110,Z4155,Z1110,Z1110⟩,Z1832,Z2626⟩,⟨⟨Z573,Z3901,Z573,Z573⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2760⟩,⟨⟨(R u71 Z730 71),Z3978,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u61 Z1443 61),Z2219,Z2863⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3320,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z4076,Z992,Z992⟩,Z1707,(R Z2432 u112 112)⟩,⟨⟨Z478,Z3612,Z478,Z478⟩,(R u71 Z1153 71),Z1860,Z2675⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,Z1362,Z2049,Z2792⟩,⟨⟨(R u1 Z804 1),Z3996,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R Z2272 u112 112),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3050,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z895 u81 81),Z4021,(R Z895 u81 81),(R Z895 u81 81)⟩,(R u32 Z1537 32),(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4113,Z1034,Z1034⟩,Z1760,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z519,Z3742,Z519,Z519⟩,(R u121 Z1246 121),(R u6 Z1925 6),Z2695⟩,⟨⟨(R u70 Z664 70),Z3944,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1386 32),Z2150,Z2824⟩⟩,⟨⟨⟨Z162,(R u61 (R u57 Z3124 57) 61),Z162,Z162⟩,⟨Z924,Z4041,Z924,Z924⟩,Z1579,(R u126 Z2372 126)⟩,⟨⟨Z417,Z3443,Z417,Z417⟩,⟨(R Z1079 u150 150),Z4134,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1806,(R Z2593 u122 122)⟩,⟨⟨Z555,Z3854,Z555,Z555⟩,Z1297,(R u7 Z1968 7),Z2742⟩,⟨⟨(R u7 Z703 7),Z3962,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1411,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2846⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3246 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4060,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u1 Z1644 1),Z2401⟩,⟨⟨Z454,Z3524,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4161,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1837,Z2632⟩,⟨⟨Z577,Z3905,Z577,Z577⟩,Z1339,Z2005,(R Z2778 u62 62)⟩,⟨⟨(R u32 Z745 32),Z3982,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1457,Z2251,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3324,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z996,Z4081,Z996,Z996⟩,Z1730,(R u48 Z2444 48)⟩,⟨⟨Z486,Z3639,Z486,Z486⟩,Z1163,Z1880,Z2679⟩,⟨⟨Z622,Z3925,Z622,Z622⟩,Z1370,(R Z2063 u112 112),(R u126 Z2797 126)⟩,⟨⟨Z849,Z4002,Z849,Z849⟩,Z1486,(R u61 Z2279 61),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z4007,Z858,Z858⟩,Z1512,Z2306⟩,⟨⟨(R u71 Z311 71),Z3352,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4087,Z1001,Z1001⟩,(R Z1742 u97 97),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z496,Z3647,Z496,Z496⟩,Z1176,(R (R Z1901 u69 69) u97 97),Z2684⟩,⟨⟨Z633,Z3930,Z633,Z633⟩,Z1375,(R u121 Z2106 121),Z2809⟩⟩,⟨⟨⟨Z88,Z3088,Z88,Z88⟩,⟨Z902,Z4027,Z902,Z902⟩,(R u32 Z1543 32),(R u48 Z2333 48)⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4119,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1777,Z2573⟩,⟨⟨Z527,Z3754,Z527,Z527⟩,(R u121 Z1261 121),(R u70 Z1941 70),Z2700⟩,⟨⟨(R u70 Z674 70),Z3949,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,Z2161,Z2834⟩⟩,⟨⟨⟨Z189,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z189,Z189⟩,⟨(R Z945 u81 81),Z4047,(R Z945 u81 81),(R Z945 u81 81)⟩,(R Z1585 u96 96),(R u48 Z2384 48)⟩,⟨⟨Z431,Z3489,Z431,Z431⟩,⟨(R u70 Z1095 70),Z4147,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z562,Z3870,Z562,Z562⟩,Z1306,(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3969,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1422 u96 96),Z2204,Z2854⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 (R u126 Z3292 126) 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z4067,Z984,Z984⟩,Z1695,Z2422⟩,⟨⟨Z466,Z3581,Z466,Z466⟩,(R u71 Z1139 71),Z1846,Z2641⟩,⟨⟨Z586,Z3910,Z586,Z586⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u48 Z2022 48),(R u126 Z2784 126)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3987,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1466,Z2259,(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3029 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z4013,Z868,Z868⟩,(R u126 Z1517 126),Z2313⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,⟨Z1005,Z4104,Z1005,Z1005⟩,Z1748,(R u121 Z2525 121)⟩,⟨⟨Z504,Z3663,Z504,Z504⟩,Z1190,(R u6 Z1912 6),Z2688⟩,⟨⟨(R u6 Z647 6),Z3934,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1379,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z4032,Z909,Z909⟩,Z1560,(R u48 Z2342 48)⟩,⟨⟨(R u65 Z402 65),Z3420,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z4125,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1794 u97 97),Z2580⟩,⟨⟨Z532,Z3811,Z532,Z532⟩,Z1286,(R u70 Z1949 70),(R u61 Z2715 61)⟩,⟨⟨Z682,Z3955,Z682,Z682⟩,Z1395,(R Z2168 u122 122),Z2838⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u61 Z3227 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z4052,Z952,Z952⟩,(R u32 Z1601 32),(R u48 Z2388 48)⟩,⟨⟨Z440,Z3498,Z440,Z440⟩,⟨(R u70 Z1102 70),Z4152,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1829,Z2623⟩,⟨⟨Z569,Z3897,Z569,Z569⟩,Z1316,(R u71 Z1994 71),Z2756⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1427 u96 96),Z2214,Z2858⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3317,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z4072,Z988,Z988⟩,Z1701,(R Z2429 u112 112)⟩,⟨⟨Z473,Z3609,Z473,Z473⟩,(R u71 Z1148 71),Z1850,Z2645⟩,⟨⟨Z607,Z3916,Z607,Z607⟩,Z1353,Z2034,(R u126 Z2788 126)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3993,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1478 u125 125),Z2269,(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z3039 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z4017,Z889,Z889⟩,Z1534,(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z4109,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1754,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z512,Z3690,Z512,Z512⟩,(R Z1213 u96 96),(R u6 Z1921 6),Z2692⟩,⟨⟨(R u6 Z653 6),Z3941,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1383,Z2145,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 (R u57 Z3118 57) 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z4037,Z919,Z919⟩,Z1575,Z2362⟩,⟨⟨(R u65 Z409 65),Z3427,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1074 6),Z4129,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,(R Z2589 u122 122)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3823,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z1958,Z2736⟩,⟨⟨(R u7 Z694 7),Z3959,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1405,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2843⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z3243 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4057,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2393⟩,⟨⟨Z450,Z3517,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4157,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1833,Z2627⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,(R Z1320 u122 122),(R u71 Z2002 71),Z2765⟩,⟨⟨(R u71 Z732 71),Z3979,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1449 u25 25) u157 157),Z2220,Z2869⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3321,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z993,Z4078,Z993,Z993⟩,Z1710,(R Z2433 u112 112)⟩,⟨⟨Z480,Z3613,Z480,Z480⟩,(R u71 Z1155 71),(R Z1874 u5 5),Z2676⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,Z1365,(R Z2059 u112 112),(R u126 Z2793 126)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3997,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R u32 Z1482 32),(R Z2274 u112 112),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z896 u81 81),Z4022,(R Z896 u81 81),(R Z896 u81 81)⟩,(R u32 Z1538 32),(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z4114,Z1039,Z1039⟩,Z1763,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z521,Z3746,Z521,Z521⟩,(R u121 Z1249 121),(R Z1926 u166 166),Z2696⟩,⟨⟨(R u70 Z667 70),Z3945,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1387 32),Z2152,Z2829⟩⟩,⟨⟨⟨Z163,(R (R u61 Z3129 61) u62 62),Z163,Z163⟩,⟨Z929,Z4042,Z929,Z929⟩,(R Z1581 u96 96),(R u126 Z2374 126)⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1812,Z2594⟩,⟨⟨Z556,Z3865,Z556,Z556⟩,Z1298,(R u7 Z1971 7),Z2745⟩,⟨⟨(R u7 Z704 7),Z3965,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1415,Z2198,Z2847⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 Z3247 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z979,Z4062,Z979,Z979⟩,(R u1 Z1647 1),Z2408⟩,⟨⟨Z457,Z3545,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4162,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,Z2633⟩,⟨⟨Z578,Z3906,Z578,Z578⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2011,Z2780⟩,⟨⟨(R u48 Z746 48),Z3983,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1459,Z2252,(R (R Z2882 u52 52) u184 184)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3326,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z997,Z4083,Z997,Z997⟩,Z1731,(R u48 Z2450 48)⟩,⟨⟨Z487,Z3641,Z487,Z487⟩,(R u32 Z1168 32),Z1881,Z2680⟩,⟨⟨Z625,Z3926,Z625,Z625⟩,Z1371,(R u121 Z2093 121),Z2802⟩,⟨⟨Z850,Z4003,Z850,Z850⟩,Z1487,(R u61 Z2292 61),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z3026 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z4008,Z860,Z860⟩,Z1513,Z2307⟩,⟨⟨(R u71 Z312 71),Z3353,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4089,Z1002,Z1002⟩,(R Z1743 u97 97),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z500,Z3649,Z500,Z500⟩,(R u32 Z1178 32),(R (R Z1903 u69 69) u97 97),Z2685⟩,⟨⟨(R u6 Z635 6),Z3931,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1376 32),(R u121 Z2109 121),Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3095 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z4028,Z903,Z903⟩,(R u32 Z1544 32),Z2334⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3413,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R (R Z1056 u69 69) u81 81),Z4120,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1778,Z2574⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,(R Z1263 u81 81),(R u70 Z1944 70),(R u61 Z2702 61)⟩,⟨⟨(R u70 Z676 70),Z3950,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1392 32),(R Z2164 u122 122),Z2835⟩⟩,⟨⟨⟨Z190,Z3211,Z190,Z190⟩,⟨(R Z947 u81 81),Z4048,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u32 Z1589 32),(R u48 Z2385 48)⟩,⟨⟨Z433,Z3491,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4148,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z563,Z3871,Z563,Z563⟩,Z1307,(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3970,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u96 96),Z2205,Z2855⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3295 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z4068,Z985,Z985⟩,Z1696,Z2424⟩,⟨⟨Z468,Z3599,Z468,Z468⟩,(R u71 Z1142 71),Z1847,Z2642⟩,⟨⟨(R Z601 u5 5),Z3911,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1349,Z2023,Z2785⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3988,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1468,Z2263,(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3036 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4014,Z882,Z882⟩,(R u126 Z1525 126),Z2315⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1009,Z4106,Z1009,Z1009⟩,Z1749,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z506,Z3668,Z506,Z506⟩,Z1196,(R u6 Z1915 6),Z2689⟩,⟨⟨(R u6 Z648 6),Z3937,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1380 32),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3102 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z4033,Z911,Z911⟩,Z1571,(R Z2354 u62 62)⟩,⟨⟨(R u65 Z403 65),Z3422,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1069 6),Z4126,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1795 u97 97),Z2583⟩,⟨⟨Z538,Z3816,Z538,Z538⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u70 Z1950 70),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z686,Z3956,Z686,Z686⟩,Z1399,(R Z2169 u122 122),Z2839⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3231,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z4053,Z954,Z954⟩,(R (R u32 Z1608 32) u160 160),(R u48 Z2389 48)⟩,⟨⟨Z442,Z3500,Z442,Z442⟩,⟨(R u70 Z1103 70),Z4153,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1830,Z2624⟩,⟨⟨Z570,Z3898,Z570,Z570⟩,(R Z1317 u122 122),(R u71 Z1997 71),Z2757⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,Z2217,Z2859⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3318,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z4073,Z990,Z990⟩,Z1704,(R Z2430 u112 112)⟩,⟨⟨Z474,Z3610,Z474,Z474⟩,(R u71 Z1150 71),Z1851,Z2646⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,Z1354,Z2038,(R u126 Z2790 126)⟩,⟨⟨(R u1 Z795 1),Z3994,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1479 u125 125),(R Z2270 u112 112),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z3040 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z892 u81 81),Z4018,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u32 Z1535 32),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1028 u5 5),Z4110,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1757,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z513,Z3692,Z513,Z513⟩,(R Z1214 u96 96),(R u6 Z1923 6),Z2693⟩,⟨⟨(R Z656 u142 142),Z3942,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1384,Z2147,Z2819⟩⟩,⟨⟨⟨Z141,(R u61 (R u57 Z3122 57) 61),Z141,Z141⟩,⟨Z921,Z4038,Z921,Z921⟩,Z1576,(R u126 Z2363 126)⟩,⟨⟨(R u65 Z411 65),Z3430,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z4131,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,(R Z2591 u122 122)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3824,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1965 7),Z2738⟩,⟨⟨(R u7 Z695 7),Z3960,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3244 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4058,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2395⟩,⟨⟨Z451,Z3519,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4158,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1834,Z2628⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2766⟩,⟨⟨Z735,Z3980,Z735,Z735⟩,Z1455,Z2221,Z2875⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3322,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z994,Z4079,Z994,Z994⟩,Z1715,(R u48 Z2437 48)⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,(R u71 Z1156 71),(R Z1875 u5 5),Z2677⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,Z1368,(R Z2061 u112 112),(R u126 Z2794 126)⟩,⟨⟨Z845,Z3998,Z845,Z845⟩,(R u32 Z1483 32),(R Z2275 u112 112),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3083 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4023,Z898,Z898⟩,(R u32 Z1539 32),Z2329⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,⟨Z1045,Z4116,Z1045,Z1045⟩,Z1768,Z2568⟩,⟨⟨Z522,Z3749,Z522,Z522⟩,(R u121 Z1252 121),(R u70 Z1935 70),Z2697⟩,⟨⟨(R u70 Z668 70),Z3946,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1388 32),Z2154,Z2830⟩⟩,⟨⟨⟨Z164,(R u128 (R u126 Z3198 126) 128),Z164,Z164⟩,⟨Z931,Z4043,Z931,Z931⟩,(R Z1582 u96 96),(R Z2377 u112 112)⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4136,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2613⟩,⟨⟨Z557,Z3866,Z557,Z557⟩,Z1300,(R u7 Z1973 7),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3966,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,Z2201,Z2849⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3257,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z980,Z4063,Z980,Z980⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨Z459,Z3546,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4164,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1840,Z2636⟩,⟨⟨Z579,Z3907,Z579,Z579⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u48 Z2016 48),(R u126 Z2781 126)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3984,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1460,Z2253,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3327,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4084,Z998,Z998⟩,Z1733,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z490,Z3642,Z490,Z490⟩,Z1170,Z1886,Z2681⟩,⟨⟨(R Z627 u69 69),Z3927,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1372,(R u121 Z2096 121),Z2806⟩,⟨⟨Z852,Z4004,Z852,Z852⟩,(R u32 Z1492 32),(R (R Z2298 u41 41) u173 173),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3027 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z4009,Z863,Z863⟩,(R u126 Z1514 126),Z2309⟩,⟨⟨(R u71 Z313 71),Z3355,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4102,Z1003,Z1003⟩,(R Z1744 u97 97),(R u121 Z2516 121)⟩,⟨⟨Z501,Z3651,Z501,Z501⟩,(R u32 Z1181 32),Z1905,Z2686⟩,⟨⟨(R u6 Z638 6),Z3932,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1377,Z2117,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3096 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z4029,Z905,Z905⟩,Z1552,Z2336⟩,⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4122,Z1057,Z1057⟩,Z1780,Z2577⟩,⟨⟨Z529,Z3757,Z529,Z529⟩,Z1269,(R u70 Z1946 70),Z2703⟩,⟨⟨(R u70 Z677 70),Z3951,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1393 32),(R Z2166 u122 122),Z2836⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u61 Z3225 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u81 81),Z4049,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u32 Z1590 32),(R u48 Z2386 48)⟩,⟨⟨Z434,Z3495,Z434,Z434⟩,⟨(R u70 Z1099 70),Z4149,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1827,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z567,Z3872,Z567,Z567⟩,Z1309,(R u71 Z1991 71),Z2753⟩,⟨⟨(R u71 Z721 71),Z3971,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1424 u96 96),Z2206,Z2856⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 (R u126 Z3301 126) 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z4070,Z986,Z986⟩,Z1698,Z2425⟩,⟨⟨Z469,Z3602,Z469,Z469⟩,(R u71 Z1144 71),Z1848,Z2643⟩,⟨⟨(R Z602 u5 5),Z3912,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1350,(R u48 Z2025 48),Z2786⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3991,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1476 u125 125),Z2264,(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z3037 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z884,Z4015,Z884,Z884⟩,(R u126 Z1526 126),Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z4107,Z1013,Z1013⟩,Z1751,Z2541⟩,⟨⟨Z507,Z3670,Z507,Z507⟩,Z1202,(R u6 Z1918 6),Z2690⟩,⟨⟨(R u6 Z650 6),Z3938,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1381 32),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u61 (R u57 Z3116 57) 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z4034,Z913,Z913⟩,Z1572,Z2360⟩,⟨⟨(R u65 Z405 65),Z3424,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4127,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1796 u97 97),Z2586⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3817,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u70 Z1951 70),Z2729⟩,⟨⟨(R u7 Z688 7),Z3957,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1403,Z2170,Z2840⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z957,Z4054,Z957,Z957⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u48 Z2390 48)⟩,⟨⟨Z443,Z3501,Z443,Z443⟩,⟨Z1105,Z4154,Z1105,Z1105⟩,Z1831,Z2625⟩,⟨⟨Z572,Z3900,Z572,Z572⟩,(R Z1318 u122 122),(R u71 Z1999 71),Z2759⟩,⟨⟨(R u71 Z729 71),Z3977,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u61 Z1432 61),Z2218,Z2862⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3319,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z4074,Z991,Z991⟩,Z1705,(R Z2431 u112 112)⟩,⟨⟨Z477,Z3611,Z477,Z477⟩,(R u71 Z1152 71),Z1852,Z2674⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,Z1360,Z2043,Z2791⟩,⟨⟨(R u1 Z798 1),Z3995,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1480 u125 125),(R Z2271 u112 112),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z3041 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z894 u81 81),Z4020,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u32 Z1536 32),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4112,Z1032,Z1032⟩,Z1758,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z516,Z3696,Z516,Z516⟩,(R Z1215 u96 96),(R u6 Z1924 6),Z2694⟩,⟨⟨(R u70 Z661 70),Z3943,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,Z2148,Z2823⟩⟩,⟨⟨⟨Z161,(R u61 (R u57 Z3123 57) 61),Z161,Z161⟩,⟨Z923,Z4039,Z923,Z923⟩,Z1578,(R u126 Z2365 126)⟩,⟨⟨(R u65 Z412 65),Z3441,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1803,(R Z2592 u122 122)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3825,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1296,(R u7 Z1967 7),Z2739⟩,⟨⟨(R u7 Z697 7),Z3961,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1410,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3245 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4059,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2399⟩,⟨⟨Z453,Z3521,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4159,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1835,Z2630⟩,⟨⟨Z576,Z3904,Z576,Z576⟩,Z1322,(R u71 Z2004 71),(R Z2777 u62 62)⟩,⟨⟨Z739,Z3981,Z739,Z739⟩,Z1456,Z2222,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3323,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z4080,Z995,Z995⟩,Z1716,(R u48 Z2439 48)⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,Z1158,(R Z1876 u5 5),Z2678⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,Z1369,(R Z2062 u112 112),(R u126 Z2796 126)⟩,⟨⟨Z847,Z4001,Z847,Z847⟩,(R u32 Z1484 32),Z2276,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3084 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z899,Z4025,Z899,Z899⟩,(R u32 Z1540 32),(R u48 Z2330 48)⟩,⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4117,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1769,Z2570⟩,⟨⟨Z525,Z3752,Z525,Z525⟩,(R u121 Z1255 121),(R u70 Z1938 70),Z2698⟩,⟨⟨(R u70 Z670 70),Z3947,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,Z2156,Z2832⟩⟩,⟨⟨⟨Z187,(R u128 (R u126 Z3199 126) 128),Z187,Z187⟩,⟨Z933,Z4044,Z933,Z933⟩,(R Z1583 u96 96),Z2382⟩,⟨⟨Z425,Z3449,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1821 u44 44) u164 164),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z560,Z3867,Z560,Z560⟩,Z1301,(R u7 Z1976 7),(R Z2748 u125 125)⟩,⟨⟨(R Z709 u143 143),Z3967,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1417,Z2202,Z2850⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3263 u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z4065,Z981,Z981⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2420⟩,⟨⟨Z460,Z3547,Z460,Z460⟩,⟨(R u7 Z1129 7),Z4166,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1841,Z2638⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2017,Z2782⟩,⟨⟨(R u32 Z751 32),Z3985,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1462,Z2257,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4085,Z999,Z999⟩,Z1736,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z493,Z3644,Z493,Z493⟩,(R u32 Z1172 32),Z1892,Z2682⟩,⟨⟨(R Z628 u69 69),Z3928,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1373,(R u121 Z2100 121),Z2807⟩,⟨⟨Z854,Z4005,Z854,Z854⟩,(R u32 Z1493 32),Z2303,(R u121 Z2943 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115136 ok2115136)
