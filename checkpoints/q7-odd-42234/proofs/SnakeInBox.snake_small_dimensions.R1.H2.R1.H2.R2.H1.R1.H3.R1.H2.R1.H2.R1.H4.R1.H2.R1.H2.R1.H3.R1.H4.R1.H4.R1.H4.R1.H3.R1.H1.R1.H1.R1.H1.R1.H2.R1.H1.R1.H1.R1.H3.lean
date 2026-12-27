import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754603065534) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 819207) (lf 55528894308389) (lf 55528894308389)) (lf 15235326147) (lf 139103322218709)) (node (node (lf 385041) (lf 3424537) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 116559507521576) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 9445746397716005191888)) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819161239) (lf 138552827412566) (lf 12819161239) (lf 12819161239)) (lf 8265082710607389065360) (lf 1925227)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 12685107373) (lf 119311441666201) (lf 9372026984762097385646))) (node (node (node (lf 1597587) (lf 17249050873) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 11274616849) (lf 127005338443943) (lf 127005338443943)) (lf 117111478853827) (lf 69825498701911)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 123157382692916) (lf 16174686383) (lf 16174686383)) (lf 5436448837) (lf 106993846205060452603936802)) (node (node (lf 1253401) (lf 3277149) (lf 1253401) (lf 1253401)) (node (lf 1515689) (lf 139653010145376) (lf 1515689) (lf 1515689)) (lf 14295916739) (lf 1071985919098699946)) (node (node (lf 4228128799) (lf 12080685108) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 1794139) (lf 1007667))) (node (node (node (lf 1122439) (lf 3326211) (lf 1122439) (lf 1122439)) (node (lf 32438613270563) (lf 819217) (lf 32438613270563) (lf 32438613270563)) (lf 118210990497987) (lf 140202833862815)) (node (node (lf 1812127763) (lf 3277113) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 131953878499386) (lf 1532083) (lf 1532083)) (lf 7449747535) (lf 1892455)) (node (node (lf 119309428007061) (lf 3441003) (lf 119309428007061) (lf 119309428007061)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (lf 121510599237829) (lf 1957999)) (node (node (lf 14966579351) (lf 15436128358) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 999920078253867162) (lf 140754200232120))) (node (node (node (lf 368645) (lf 3326221) (lf 368645) (lf 368645)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 5436416069) (lf 53332689952801)) (node (node (lf 46732801122323) (lf 3211591) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447603) (lf 119860995244116) (lf 103916265447603) (lf 103916265447603)) (lf 1712209) (lf 8121098343)) (node (node (lf 120409073885339) (lf 3424633) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 2886000675) (lf 11274616839) (lf 2886000675) (lf 2886000675)) (lf 855787295642878112) (lf 68725987057741) (lf 17181941948)))) (node (node (node (node (lf 548871) (lf 141304359002361) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 15704342535) (lf 99517145063587) (lf 99517145063587)) (lf 14161633475) (lf 139103053717709)) (node (node (lf 647175) (lf 3195163) (lf 647175) (lf 647175)) (node (lf 16040468655) (lf 11275108392) (lf 16040468655) (lf 16040468655)) (lf 129206375243971) (lf 9445746397715736690848)) (node (node (lf 10256524826167014998022) (lf 3359063) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104465954029718) (lf 126458467762266) (lf 104465954029718) (lf 104465954029718)) (lf 5839167571) (lf 7181459499)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 103916399665309) (lf 123709622493337) (lf 7584211025))) (node (node (node (lf 73733) (lf 141303956250849) (lf 73733) (lf 73733)) (node (lf 15503515811) (lf 12482723857) (lf 15503515811) (lf 15503515811)) (lf 954873085387358340) (lf 69825364451415)) (node (node (lf 270353) (lf 3162411) (lf 270353) (lf 270353)) (node (lf 16174686377) (lf 131953475846196) (lf 16174686377) (lf 16174686377)) (lf 761933) (lf 15772442819)) (node (node (lf 31338296188949) (lf 3408225) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711622825) (lf 16643981412) (lf 16711622825) (lf 16711622825)) (lf 14430134419) (lf 7181475917)) (node (node (lf 6375596059) (lf 13422862408) (lf 6375596059) (lf 6375596059)) (lf 1432213954964602910) (lf 104576584825608357357895706) (lf 1666398938913718322))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 15704342545) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 116561655005256) (lf 12550824083) (lf 12550824083)) (lf 7449862223) (lf 131407143526599)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638576115739) (lf 139654620758136) (lf 34638576115739) (lf 34638576115739)) (lf 990909030104334484) (lf 69826572574799)) (node (node (lf 53328528777241) (lf 16107217008) (lf 53328528777241) (lf 53328528777241)) (lf 12819341489) (lf 1810525) (lf 8389615675))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 499757) (lf 119856968712216) (lf 499757) (lf 499757)) (lf 114912455614601) (lf 1585320401457250336)) (node (node (lf 46732801187861) (lf 3457353) (lf 46732801187861) (lf 46732801187861)) (node (lf 846777897163571348) (lf 128657088397396) (lf 846777897163571348) (lf 846777897163571348)) (lf 62128917192781) (lf 8121016361)) (node (node (lf 120409073868947) (lf 3539321) (lf 120409073868947) (lf 120409073868947)) (lf 846779546229620890) (lf 999917878962176150) (lf 140203907735727)) (node (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 1153025970560958624) (lf 105180088500219139439820828) (lf 140754468700348)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358969585) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 810742502000967812) (lf 16643981319) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 129207314800843) (lf 7181475939)) (node (node (lf 118207768879251) (lf 3490135) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279119913) (lf 138553095848026) (lf 66524279119913) (lf 66524279119913)) (lf 6107619411) (lf 131407411962059)) (node (node (lf 12684894365) (lf 1187845) (lf 12684894365) (lf 12684894365)) (lf 12685058221) (lf 136904298930377) (lf 140753663541456))) (node (node (node (lf 1122437) (lf 9482770506747171700960) (lf 1122437) (lf 1122437)) (node (lf 3825541157) (lf 14227767313) (lf 3825541157) (lf 3825541157)) (lf 47833655337027) (lf 123710025195735)) (node (node (lf 1319057) (lf 3309867) (lf 1319057) (lf 1319057)) (node (lf 3557187619) (lf 109963645616186) (lf 3557187619) (lf 3557187619)) (lf 14027432133) (lf 6778806309)) (node (node (lf 10330428900450345598984) (lf 3195235) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 131956831289446) (lf 16711622837) (lf 16711622837)) (lf 1744981) (lf 8389533797)) (node (node (lf 10805829787) (lf 14362386518) (lf 10805829787) (lf 10805829787)) (lf 1564847) (lf 122610379350219) (lf 15168323762))) (node (node (node (lf 110512261243017) (lf 3178761) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167038635) (lf 16643981329) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 9371954918371161194702)) (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (node (lf 33538661834773) (lf 13422592072) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 130857387704486)) (node (node (lf 50031738724379) (lf 3359091) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124557991190806554) (lf 12617996332616565440534) (lf 69826438324271)) (node (node (lf 123705863954585) (lf 16912523388) (lf 123705863954585) (lf 123705863954585)) (lf 17248542881) (lf 53332555816989) (lf 8255266907))) (node (node (node (lf 1286277) (lf 3195157) (lf 1286277) (lf 1286277)) (node (lf 11879686309) (lf 128653061865496) (lf 11879686309) (lf 11879686309)) (lf 972888033719779464) (lf 123710025179297)) (node (node (lf 117108257235091) (lf 3260747) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819308723) (lf 139652204838996) (lf 12819308723) (lf 12819308723)) (lf 123709085573325) (lf 7584129065)) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 123709622509781) (lf 140203773485263)) (node (node (lf 15235080355) (lf 14227767303) (lf 15235080355) (lf 15235080355)) (lf 6644342851) (lf 139103322218715) (lf 1720444884832075838)))) (node (node (node (node (lf 1204359) (lf 17249067249) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 17046683655) (lf 96218610196643) (lf 96218610196643)) (lf 55531042086981) (lf 1826911)) (node (node (lf 1433735) (lf 3506467) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 109963242962996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1679437) (lf 6913024067)) (node (node (lf 10671546515) (lf 3440987) (lf 10671546515) (lf 10671546515)) (node (lf 1515701) (lf 128657893703776) (lf 1515701) (lf 1515701)) (lf 6107586579) (lf 130857656139978)) (node (node (lf 14832607389) (lf 10201636888) (lf 14832607389) (lf 14832607389)) (lf 16980091037) (lf 8265118743802991411352) (lf 1153054011731607728))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 828755251310133384) (lf 14630469649) (lf 828755251310133384) (lf 828755251310133384)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 1482931) (lf 123157785346106) (lf 1482931) (lf 1482931)) (lf 1695823) (lf 827461)) (node (node (lf 119307280507029) (lf 3408231) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416524441) (lf 131957099724906) (lf 12416524441) (lf 12416524441)) (lf 1531270608053633044) (lf 8389533741)) (node (node (lf 10671579287) (lf 15033475168) (lf 10671579287) (lf 10671579287)) (lf 17114325151) (lf 121510733373595) (lf 17181909176))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 129205167022243) (lf 17046683665) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 9371954918370892693662)) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172608782356) (lf 136352864600136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 7584145509)) (node (node (lf 10404368998033204142098) (lf 3539315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399648923) (lf 12617996332616565440534) (lf 132507192090855)) (node (node (lf 15100813465) (lf 1187847) (lf 15100813465) (lf 15100813465)) (lf 17248526497) (lf 68725718605853) (lf 8389369917))) (node (node (node (lf 1679517) (lf 3211543) (lf 1679517) (lf 1679517)) (node (lf 4228243499) (lf 139648178307096) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 141302345474265)) (node (node (lf 117110136316053) (lf 3342673) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416508055) (lf 126458199326806) (lf 12416508055) (lf 12416508055)) (lf 132506252353743) (lf 8121098313)) (node (node (lf 6241361947) (lf 3539325) (lf 6241361947) (lf 6241361947)) (lf 68723570810925) (lf 123709622509769) (lf 9372026984762366017742)) (node (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 6644392003) (lf 121510733455517) (lf 141304358887647))))) (node (node (node (node (node (lf 286725) (lf 140754602934462) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 1106020) (lf 55528894341157) (lf 55528894341157)) (lf 13624729795) (lf 123709890928797)) (node (node (lf 647185) (lf 3490073) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 117659019165736) (lf 11879702699) (lf 11879702699)) (lf 120410416455883) (lf 8302034753247350751392)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 104465954128038) (lf 139652339056726) (lf 104465954128038) (lf 104465954128038)) (lf 8855446076609906966672) (lf 7449960547)) (node (node (lf 6241624093) (lf 3506559) (lf 6241624093) (lf 6241624093)) (lf 12685107357) (lf 136903762043033) (lf 9372022478413690945710))) (node (node (node (lf 1597603) (lf 141304224686305) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 11275477032) (lf 15503532199) (lf 15503532199)) (lf 117111747289283) (lf 53332690001951)) (node (node (lf 927837191354318982) (lf 3227943) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686313) (lf 12080414772) (lf 11879686313) (lf 11879686313)) (lf 663629) (lf 15772475619)) (node (node (lf 18143619768341) (lf 3342685) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515673) (lf 15435874404) (lf 1515673) (lf 1515673)) (lf 14295916691) (lf 7584178277)) (node (node (lf 6375612447) (lf 12482723845) (lf 6375612447) (lf 6375612447)) (lf 69823216705583) (lf 51133398278171) (lf 811091))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 32438747488291) (lf 1187940) (lf 32438747488291) (lf 32438747488291)) (lf 127007083520195) (lf 122610245099727)) (node (node (lf 3422740499) (lf 3359035) (lf 3422740499) (lf 3422740499)) (node (lf 1466531) (lf 136351925076026) (lf 1466531) (lf 1466531)) (lf 5302214727) (lf 7449927779)) (node (node (lf 6789122479188201341064) (lf 3309933) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638710399027) (lf 138554572243056) (lf 34638710399027) (lf 34638710399027)) (lf 990910679573217476) (lf 62129856929895)) (node (node (lf 14966841503) (lf 15704342533) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 999920078253801626) (lf 8523849851))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 4094009387) (lf 109961363914776) (lf 4094009387) (lf 4094009387)) (lf 12101424440460528091144) (lf 1585320401457348688)) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 123159530176596) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412361) (lf 7584145481)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844221098) (lf 122610110881943) (lf 132507192058063)) (node (node (lf 6644129827) (lf 11275395112) (lf 6644129827) (lf 6644129827)) (lf 1153025970829459632) (lf 68725987057693) (lf 140754468700348)))) (node (node (node (node (lf 286739) (lf 141304359002353) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 8338874188302428700867) (lf 139103053717661)) (node (node (lf 385055) (lf 3244315) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 129207314784459) (lf 9445746396616225063072)) (node (node (lf 10256777031044682629126) (lf 3408215) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465551376534) (lf 128657491050586) (lf 104465551376534) (lf 104465551376534)) (lf 6107603027) (lf 61030076801099)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (lf 139100906021045) (lf 136903762026697) (lf 7584211025))) (node (node (node (lf 172037) (lf 17249018097) (lf 172037) (lf 172037)) (node (lf 15503581351) (lf 12483436602) (lf 15503581351) (lf 15503581351)) (lf 954875284410613892) (lf 69825364451407)) (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 8855234388183685070992) (lf 136351522422836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432139) (lf 15772442787)) (node (node (lf 10330320810210796666888) (lf 3440993) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711622809) (lf 16912449636) (lf 16711622809) (lf 16711622809)) (lf 14698569923) (lf 7181475885)) (node (node (lf 4228112407) (lf 14227767301) (lf 4228112407) (lf 4228112407)) (lf 1564859) (lf 104576584816600607743361050) (lf 1859795))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 15704662122) (lf 102816082665643) (lf 102816082665643)) (lf 118211393151171) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 127008828350631)) (node (node (lf 7969822190145161576584) (lf 3309935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124558541550665770) (lf 139654889193596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 990910679573102740) (lf 69826572574767)) (node (node (lf 10625473221738958618640) (lf 16643981317) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819341473) (lf 53332555817045) (lf 8523833451))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 123155503644696) (lf 11879686315) (lf 11879686315)) (lf 972891882211819716) (lf 1585320401323032608)) (node (node (lf 83417800140907063963435012) (lf 3162443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 131955623329876) (lf 828761849185206420) (lf 828761849185206420)) (lf 62128917192777) (lf 6912811049)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 855786745484361882) (lf 972895731106496662) (lf 140203773485287)) (node (node (lf 15235063971) (lf 12483354682) (lf 15235063971) (lf 15235063971)) (lf 1153024871049330848) (lf 105181121517887267174711324) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 141304358969569) (lf 1204357) (lf 1204357)) (node (lf 810742502202318980) (lf 16644104312) (lf 810742502202318980) (lf 810742502202318980)) (lf 55531042021443) (lf 9298167940976811278492)) (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 129207314768067) (lf 6778806339)) (node (node (lf 10671562903) (lf 3539287) (lf 10671562903) (lf 10671562903)) (node (lf 66524279119897) (lf 139652607492186) (lf 66524279119897) (lf 66524279119897)) (lf 5839151171) (lf 131407411962027)) (node (node (lf 14832378013) (lf 1089553) (lf 14832378013) (lf 14832378013)) (lf 12685058205) (lf 123709622395033) (lf 140753663541424))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 14228267092) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 47834058006599) (lf 123710025195727)) (node (node (lf 1450129) (lf 3178801) (lf 1450129) (lf 1450129)) (node (lf 3557187603) (lf 116560715481146) (lf 3557187603) (lf 3557187603)) (lf 14832771277) (lf 6778806341)) (node (node (lf 10330428900450345582600) (lf 3228003) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101716973658265) (lf 136354877866086) (lf 101716973658265) (lf 101716973658265)) (lf 51132995624981) (lf 7584129101)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 1564831) (lf 122610379350171) (lf 2039929))) (node (node (node (lf 6198790635083801870468) (lf 3227913) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816082649251) (lf 16644186232) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 8265145767599913156766)) (node (node (lf 14161207443) (lf 3309887) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 126457259802696) (lf 33538930286629) (lf 33538930286629)) (lf 13893198023) (lf 127008761233574)) (node (node (lf 50031738740763) (lf 3391859) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559987) (lf 1540282755446358038) (lf 69826438291535)) (node (node (lf 15100813471) (lf 17046683653) (lf 15100813471) (lf 15100813471)) (lf 12685090993) (lf 51133398294605) (lf 8255266875))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (node (lf 12685025453) (lf 131951596797976) (lf 12685025453) (lf 12685025453)) (lf 972891882211819656) (lf 141302345490641)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416606375) (lf 119861129461846) (lf 12416606375) (lf 12416606375)) (lf 132505178595533) (lf 8121000009)) (node (node (lf 2214830107) (lf 3416479) (lf 2214830107) (lf 2214830107)) (lf 68723570860085) (lf 119311441764553) (lf 140203773485231)) (node (node (lf 12013887651) (lf 14228185172) (lf 12013887651) (lf 12013887651)) (lf 5033746499) (lf 123709890977949) (lf 1720444884831944766)))) (node (node (node (node (lf 1335431) (lf 17249067233) (lf 1335431) (lf 1335431)) (node (lf 11342766243) (lf 17046757502) (lf 11342766243) (lf 11342766243)) (lf 97926681079912863791333380) (lf 53332690034775)) (node (node (lf 1695879) (lf 3522851) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 116560312827956) (lf 132503030849709) (lf 132503030849709)) (lf 5436448843) (lf 6913024035)) (node (node (lf 14429642899) (lf 3490139) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 131956428636256) (lf 12416622761) (lf 12416622761)) (lf 102157552558725185994768402) (lf 130857656139946)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (lf 139100905971885) (lf 9150562459341049888920) (lf 140753663295664))) (node (node (node (lf 188423) (lf 3227907) (lf 188423) (lf 188423)) (node (lf 828759099802173576) (lf 14630920282) (lf 828759099802173576) (lf 828759099802173576)) (lf 98530627489893313900199942) (lf 140202833862871)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 12483067962) (lf 12550840499) (lf 12550840499)) (lf 5436465227) (lf 827429)) (node (node (lf 119307817394327) (lf 3424615) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711622825) (lf 136355146301546) (lf 16711622825) (lf 16711622825)) (lf 12544200348022960848916) (lf 8389435469)) (node (node (lf 12819095707) (lf 819205) (lf 12819095707) (lf 12819095707)) (lf 12819325103) (lf 122610245001371) (lf 140754200232120))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 837765199746654370) (lf 17046839422) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453701) (lf 9371950412022486253726)) (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (node (lf 11363446580124630417428) (lf 138551887888456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 8121016421)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 103916399583387) (lf 122610110882003) (lf 140203907735787)) (node (node (lf 8264866511433774596240) (lf 1187975) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12416589985) (lf 53332555767885) (lf 1711436586065559612))) (node (node (node (lf 1679533) (lf 3227927) (lf 1679533) (lf 1679533)) (node (lf 7449468971) (lf 98967321215016) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 123709890896033)) (node (node (lf 117110136348821) (lf 3162451) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819259559) (lf 128657222615126) (lf 12819259559) (lf 12819259559)) (lf 132505178579145) (lf 8121098281)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 68723570810909) (lf 136904298930391) (lf 9372026984762366017710)) (node (node (lf 29139809902627) (lf 14630838362) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 139103053766861) (lf 141304358887615))))) (node (node (node (node (node (lf 155655) (lf 1153061708313116862) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 15435874311) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14161600707) (lf 139103322218701)) (node (node (lf 253959) (lf 3522841) (lf 253959) (lf 253959)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 129206509478091) (lf 9445746397716005191840)) (node (node (lf 47830433718291) (lf 3490133) (lf 47830433718291) (lf 47830433718291)) (node (lf 104465954128022) (lf 123159932829786) (lf 104465954128022) (lf 104465954128022)) (lf 8855446076609772716176) (lf 7449960491)) (node (node (lf 85837127663781805736280084) (lf 3539327) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16980091067) (lf 123709622493385) (lf 1974385))) (node (node (node (lf 873787397950718084) (lf 17249050865) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 12080021521) (lf 11745419427) (lf 11745419427)) (lf 117111747322053) (lf 69825498701903)) (node (node (lf 1187857) (lf 3408169) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 126455917625396) (lf 132503030833321) (lf 132503030833321)) (lf 6241755205) (lf 15504007363)) (node (node (lf 31337759301653) (lf 3318163) (lf 31337759301653) (lf 31337759301653)) (node (lf 2039993) (lf 15704342628) (lf 2039993) (lf 2039993)) (lf 14698602707) (lf 8389533803)) (node (node (lf 2080595991) (lf 12483338298) (lf 2080595991) (lf 2080595991)) (lf 69823216705567) (lf 104576584825608357357961290) (lf 811059))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 58827026554915) (lf 15435874321) (lf 58827026554915) (lf 58827026554915)) (lf 118211393167559) (lf 140202699612375)) (node (node (lf 5570224147) (lf 3391803) (lf 5570224147) (lf 5570224147)) (node (lf 1466515) (lf 138550948364346) (lf 1466515) (lf 1466515)) (lf 7449731147) (lf 7449927751)) (node (node (lf 7969714099905612644488) (lf 3342701) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638710399003) (lf 139654083887216) (lf 34638710399003) (lf 34638710399003)) (lf 990910679573217428) (lf 69826572574827)) (node (node (lf 1318945) (lf 15704563818) (lf 1318945) (lf 1318945)) (lf 17114325167) (lf 990912328639266970) (lf 8389615723))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 368683) (lf 116558433779736) (lf 368683) (lf 368683)) (lf 119310502125765) (lf 1585320401457348640)) (node (node (lf 46731190542357) (lf 3342663) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 14227898452) (lf 103915996881045) (lf 103915996881045)) (lf 62128917192783) (lf 7584145449)) (node (node (lf 120407194820755) (lf 3473785) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844221082) (lf 122609976533143) (lf 132507192058031)) (node (node (lf 87650737709102135901454371) (lf 12080021511) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1153025970829459616) (lf 68725718556749) (lf 140754468700348)))) (node (node (node (node (lf 548883) (lf 141304359002337) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 16107044871) (lf 99517413531813) (lf 99517413531813)) (lf 1613893) (lf 9298167940976811344076)) (node (node (lf 647199) (lf 3277083) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 120410416439491) (lf 1859683)) (node (node (lf 87421443301523) (lf 3424599) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (lf 5704933443) (lf 61030076801067)) (node (node (lf 14832345243) (lf 1106053) (lf 14832345243) (lf 14832345243)) (lf 139100906021037) (lf 119311307448473) (lf 141303419363537))) (node (node (node (lf 303109) (lf 17249018081) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 13422362641) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 954875284611965060) (lf 69825364418639)) (node (node (lf 663569) (lf 3244331) (lf 663569) (lf 663569)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (lf 13758980293) (lf 827491)) (node (node (lf 10330428900450345598996) (lf 3490145) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622761) (lf 17046683748) (lf 12416622761) (lf 12416622761)) (lf 14698569875) (lf 8389484621)) (node (node (lf 6375596055) (lf 14228168788) (lf 6375596055) (lf 6375596055)) (lf 12819325087) (lf 104576584825607806998102042) (lf 1859763))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 16107044881) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 140202699579599)) (node (node (lf 12013707411) (lf 3162431) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286643) (lf 119860189937736) (lf 33538930286643) (lf 33538930286643)) (lf 14027448519) (lf 131407143297191)) (node (node (lf 7969822190145161560200) (lf 3342703) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124558541550665754) (lf 1761367) (lf 69826438324327)) (node (node (lf 10625756950164884652048) (lf 16644087928) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 17248542909) (lf 53332555817037) (lf 8523833435))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 10201366552) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 123710025212121)) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846776247694688404) (lf 136353669906516) (lf 846776247694688404) (lf 846776247694688404)) (lf 101553901283135817486237712) (lf 8121098341)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 999917878962077846) (lf 131407411994831)) (node (node (lf 11476983971) (lf 13422362631) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 123709890978005) (lf 69826438225983)))) (node (node (node (node (lf 1335429) (lf 17249067257) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 9298154428528259072156)) (node (node (lf 1695889) (lf 3277089) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 139649252048936) (lf 16040583343) (lf 16040583343)) (lf 981897982156300482) (lf 6778806307)) (node (node (lf 118208171548823) (lf 3359067) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279021593) (lf 15033204832) (lf 66524279021593) (lf 66524279021593)) (lf 5839151123) (lf 131407411765419)) (node (node (lf 12684861589) (lf 1187973) (lf 12684861589) (lf 12684861589)) (lf 16980091061) (lf 136904298930329) (lf 132507124760752))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 14362001425) (lf 97318121824421) (lf 97318121824421)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 3959840803) (lf 117660227125306) (lf 3959840803) (lf 3959840803)) (lf 14832738501) (lf 6778806309)) (node (node (lf 88520954929301) (lf 3260771) (lf 88520954929301) (lf 88520954929301)) (node (lf 136901614280873) (lf 138553901154406) (lf 136901614280873) (lf 136901614280873)) (lf 1531274456545771588) (lf 7584129069)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 2089151) (lf 121510733439179) (lf 25233924152))) (node (node (node (lf 7379382255801213173892) (lf 3326217) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361715875) (lf 16912449553) (lf 129204361715875) (lf 129204361715875)) (lf 8486430125394151096454) (lf 9371954918371161194654)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 128656283091016) (lf 33538661720085) (lf 33538661720085)) (lf 14966972619) (lf 130857387475110)) (node (node (lf 50031738707987) (lf 3424627) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559963) (lf 1540278906820018198) (lf 69826438291503)) (node (node (lf 10805813401) (lf 17046741118) (lf 10805813401) (lf 10805813401)) (lf 17248526521) (lf 68725718605909) (lf 8255135803))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 972891882211803272) (lf 123710025113761)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416606359) (lf 123159664394326) (lf 12416606359) (lf 12416606359)) (lf 123709085573321) (lf 8120999977)) (node (node (lf 1946378261) (lf 3441021) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 136903762043093) (lf 140203773452495)) (node (node (lf 15235113123) (lf 14362001415) (lf 15235113123) (lf 15235113123)) (lf 5570617411) (lf 121510733455565) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 141304224751857) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 10200743953) (lf 127004935774371) (lf 127004935774371)) (lf 97926681115943859833552900) (lf 69825498701915)) (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (node (lf 11879702697) (lf 117659824472116) (lf 11879702697) (lf 11879702697)) (lf 5167996997) (lf 7181459523)) (node (node (lf 14429708439) (lf 3539291) (lf 14429708439) (lf 14429708439)) (node (lf 12416622745) (lf 136354475212896) (lf 12416622745) (lf 12416622745)) (lf 14430150867) (lf 130857655943338)) (node (node (lf 2214846491) (lf 11275378728) (lf 2214846491) (lf 2214846491)) (lf 139100905971869) (lf 9150593986187843141784) (lf 1007715))) (node (node (node (lf 319495) (lf 3260675) (lf 319495) (lf 319495)) (node (lf 828759099802157192) (lf 15033171985) (lf 828759099802157192) (lf 828759099802157192)) (lf 98531217785703672605851654) (lf 123710025162911)) (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 12148170915) (lf 126456320278586) (lf 12148170915) (lf 12148170915)) (lf 5436465223) (lf 6778560549)) (node (node (lf 119307280507017) (lf 3457383) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622809) (lf 138554169589866) (lf 16711622809) (lf 16711622809)) (lf 1531274456545656852) (lf 8389435437)) (node (node (lf 14966579355) (lf 1089636) (lf 14966579355) (lf 14966579355)) (lf 12819325087) (lf 120410684874907) (lf 16711876792))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 1053937981860438178) (lf 92369177608216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4899528773) (lf 1843297)) (node (node (lf 29138736029715) (lf 3342661) (lf 29138736029715) (lf 29138736029715)) (node (lf 11363464594523139899412) (lf 139651399532616) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 6913040457)) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (lf 105015911276699) (lf 119311441748167) (lf 132507192090831)) (node (node (lf 2885984291) (lf 10200743943) (lf 2885984291) (lf 2885984291)) (lf 17248493745) (lf 68725987057749) (lf 141304224522429))) (node (node (node (lf 918828892453732484) (lf 3277079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 123709622460577)) (node (node (lf 6641530511650192507012) (lf 3227987) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819259543) (lf 131955757547606) (lf 12819259543) (lf 12819259543)) (lf 132506252353741) (lf 7583899689)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 11658617006051033448476) (lf 123709622509721) (lf 8855513644349823500462)) (node (node (lf 55528894275619) (lf 15033171975) (lf 55528894275619) (lf 55528894275619)) (lf 13624713411) (lf 139103053766813) (lf 141304358756543))))) (node (node (node (node (node (lf 286727) (lf 140203706269886) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 15436144742) (lf 95119098552483) (lf 95119098552483)) (lf 15235342531) (lf 139103322218653)) (node (node (lf 385031) (lf 3162395) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 123156577386536) (lf 12819243183) (lf 12819243183)) (lf 120410282221763) (lf 9445746397716005126304)) (node (node (lf 47830836387863) (lf 3539285) (lf 47830836387863) (lf 47830836387863)) (node (lf 101167016493206) (lf 14630551642) (lf 101167016493206) (lf 101167016493206)) (lf 1728595) (lf 7181459531)) (node (node (lf 10805813403) (lf 57349) (lf 10805813403) (lf 10805813403)) (lf 103916399665325) (lf 136904298930389) (lf 925807))) (node (node (node (lf 1089541) (lf 17249050849) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 12080783412) (lf 127005338427555) (lf 127005338427555)) (lf 918844288368394372) (lf 69825498701855)) (node (node (lf 139273) (lf 3457321) (lf 139273) (lf 139273)) (node (lf 16174686381) (lf 128654940913716) (lf 16174686381) (lf 16174686381)) (lf 630853) (lf 15504007331)) (node (node (lf 31338296188951) (lf 3375457) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416524441) (lf 16107044964) (lf 12416524441) (lf 12416524441)) (lf 14430134467) (lf 8389484645)) (node (node (lf 4228112411) (lf 13422362629) (lf 4228112411) (lf 4228112411)) (lf 1432179320012783646) (lf 104576584825608357357961242) (lf 679987))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 15436226662) (lf 58827831861283) (lf 58827831861283)) (lf 127007486189767) (lf 122610245099679)) (node (node (lf 5570256915) (lf 3440955) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 139650460008506) (lf 12550824099) (lf 12550824099)) (lf 7449731143) (lf 13208364209366475784230)) (node (node (lf 7969822190145161576596) (lf 3211631) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064487963) (lf 138555109113976) (lf 33539064487963) (lf 33539064487963)) (lf 972894631594852500) (lf 69826572574823)) (node (node (lf 53328528793625) (lf 16107044869) (lf 53328528793625) (lf 53328528793625)) (lf 17114325151) (lf 999919527894007962) (lf 8389615707))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 368677) (lf 117657945423896) (lf 368677) (lf 368677)) (lf 119311039013063) (lf 12986944728738600452128)) (node (node (lf 46732801155093) (lf 3424585) (lf 46732801155093) (lf 46732801155093)) (node (lf 846777897163571364) (lf 126458065109076) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750395977) (lf 8121016393)) (node (node (lf 120409073901723) (lf 3506553) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 999917878962176198) (lf 140203907735759)) (node (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (lf 1153025970829394080) (lf 68725718556701) (lf 16980345020)))) (node (node (node (node (lf 548899) (lf 17249067261) (lf 548899) (lf 548899)) (node (lf 774711505958748292) (lf 16107233392) (lf 774711505958748292) (lf 774711505958748292)) (lf 46734143692867) (lf 8265136760400524181660)) (node (node (lf 9961593105864873607174) (lf 3440925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452267) (lf 131952670539816) (lf 16040452267) (lf 16040452267)) (lf 129206509461699) (lf 6913040483)) (node (node (lf 10268893331) (lf 3473751) (lf 10268893331) (lf 10268893331)) (node (lf 31339638497305) (lf 136354072559706) (lf 31339638497305) (lf 31339638497305)) (lf 5704933395) (lf 109412288176132714901618730)) (node (node (lf 10805813397) (lf 139269) (lf 10805813397) (lf 10805813397)) (lf 139100906021021) (lf 136903762026649) (lf 132507191877809))) (node (node (node (lf 565253) (lf 17248952545) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 13422960712) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 69825364418591)) (node (node (lf 1187977) (lf 3260715) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 6778806341)) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 128658296356966) (lf 12416622745) (lf 12416622745)) (lf 8043744303020015894674) (lf 8389484589)) (node (node (lf 6375858207) (lf 14362001413) (lf 6375858207) (lf 6375858207)) (lf 17114325179) (lf 122610379350227) (lf 1728691))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 16107315312) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 140202699579551)) (node (node (lf 14161191059) (lf 3211583) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 123158724870216) (lf 31339638579221) (lf 31339638579221)) (lf 14966989007) (lf 130857387704518)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (lf 94905178115550791936065562) (lf 1540282755446358086) (lf 69826438324303)) (node (node (lf 10805829785) (lf 16912449541) (lf 10805829785) (lf 10805829785)) (lf 17248542897) (lf 68725987057755) (lf 8523833403))) (node (node (node (lf 1679505) (lf 3178773) (lf 1679505) (lf 1679505)) (node (lf 12684992683) (lf 126454038577176) (lf 12684992683) (lf 12684992683)) (lf 936859236700815496) (lf 141302345490653)) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163456660) (lf 138552693194836) (lf 846777897163456660) (lf 846777897163456660)) (lf 114912858317001) (lf 7584129097)) (node (node (lf 981886983952629915) (lf 3375485) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504365) (lf 999917328870719638) (lf 131407411994799)) (node (node (lf 12013854883) (lf 13422878792) (lf 12013854883) (lf 12013854883)) (lf 5033730115) (lf 123709890977997) (lf 1720444884832075870)))) (node (node (node (node (lf 1597573) (lf 141304358904033) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253702) (lf 16912539772) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 55531042054213) (lf 9298167940976408625308)) (node (node (lf 1302663) (lf 3293473) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (lf 1053955576194228418) (lf 7181492323)) (node (node (lf 14429659287) (lf 3391835) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058262794264) (lf 126458870415456) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 6107586627) (lf 129207851638955)) (node (node (lf 14832345237) (lf 10200743941) (lf 14832345237) (lf 14832345237)) (lf 16980091053) (lf 136903761928345) (lf 1153054011731607728))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 828759099802173604) (lf 14362484822) (lf 828759099802173604) (lf 828759099802173604)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 119859250413626) (lf 3959840787) (lf 3959840787)) (lf 990906280989769924) (lf 55531981545509)) (node (node (lf 101715094462613) (lf 3309923) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614280857) (lf 139653412798566) (lf 136901614280857) (lf 136901614280857)) (lf 1531274456545771540) (lf 8389533773)) (node (node (lf 14966595743) (lf 15033171973) (lf 14966595743) (lf 14966595743)) (lf 17114325167) (lf 121510733439131) (lf 17181909208))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167055019) (lf 16912621692) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489704943750) (lf 9371954918371161129118)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608782372) (lf 131954818023496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 1071983720075411622)) (node (node (lf 10404224882845128286226) (lf 3506547) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399648939) (lf 1540282755446259734) (lf 110620845065368920025317422)) (node (node (lf 15100813469) (lf 139271) (lf 15100813469) (lf 15100813469)) (lf 12685025441) (lf 68725718605901) (lf 2072701))) (node (node (node (lf 1417373) (lf 3162391) (lf 1417373) (lf 1417373)) (node (lf 7449485359) (lf 138548666662936) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 141302345490593)) (node (node (lf 117108525703317) (lf 3211601) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819308711) (lf 14362116182) (lf 12819308711) (lf 12819308711)) (lf 132505178595529) (lf 6778593321)) (node (node (lf 4093878299) (lf 3506557) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 119311441764505) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 14362402902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6644359235) (lf 139103053766869) (lf 14093884496544365527102)))) (node (node (node (node (lf 1335443) (lf 141304224751841) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 10201735192) (lf 11745435815) (lf 11745435815)) (lf 112713432342723) (lf 53332690001999)) (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 119858847760436) (lf 132503030849705) (lf 132503030849705)) (lf 630859) (lf 7181459491)) (node (node (lf 7895918115861830975622) (lf 3178845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (lf 14698586323) (lf 129207784521898)) (node (node (lf 2214846487) (lf 12080021509) (lf 2214846487) (lf 2214846487)) (lf 9298010295745849426076) (lf 9150593986187708924056) (lf 1007699))) (node (node (node (lf 581639) (lf 3293443) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 15033573472) (lf 1400875) (lf 1400875)) (lf 113812943986883) (lf 140202833862863)) (node (node (lf 5570207763) (lf 3178809) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 128655343566906) (lf 12148170899) (lf 12148170899)) (lf 6376005711) (lf 6778560549)) (node (node (lf 119307817394325) (lf 3391851) (lf 119307817394325) (lf 119307817394325)) (node (lf 136901614182553) (lf 139653681234026) (lf 136901614182553) (lf 136901614182553)) (lf 121510599237843) (lf 13429734147099646853164)) (node (node (lf 12819095703) (lf 15435874309) (lf 12819095703) (lf 12819095703)) (lf 17114325179) (lf 999920078253867210) (lf 140754200232120))) (node (node (node (lf 237573) (lf 3293453) (lf 237573) (lf 237573)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 5436416071) (lf 53332690051105)) (node (node (lf 46730922074131) (lf 3162439) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363464596172608667668) (lf 117661971955796) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 6913040425)) (node (node (lf 102814874558611) (lf 3408249) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 119311441748119) (lf 132507192090799)) (node (node (lf 6644080675) (lf 10201653272) (lf 6644080675) (lf 6644080675)) (lf 17248428193) (lf 53332555767837) (lf 17181941980))) (node (node (node (lf 253969) (lf 3408153) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 109962437656616) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 141302345441441)) (node (node (lf 7822122132367603810436) (lf 3375445) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12013854871) (lf 136353804124246) (lf 12013854871) (lf 12013854871)) (lf 132506252353737) (lf 8120770601)) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (lf 12685107381) (lf 136903762043081) (lf 9372026984762365821102)) (node (node (lf 29140078370853) (lf 15033491552) (lf 29140078370853) (lf 29140078370853)) (lf 14161584323) (lf 123709890928845) (lf 140754603065566))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31a615c831f0609319e42488a698cb1ea445a897d12a1318e3b0879298c3190c62fc4910b8d2de64c88989075e0edc1dc89a301461f243e9864d139e270c4078b790ffd31761c28b9698b70e143f04c598846150a62bc80f0fc131562ee853c98a70cec3dc4c51916a213c4bd87ee989f1d844004c4d8c121f7a625c95f189325cc4b84c47905a1eda622c5750f79310e2ba87ba98830c7c3de4bc9805e00ac5e44c3f865230f640a87b898770cc43dc4c398a3a15aa61bc57f0f6d30d61d78b68986718743f94c31979e266a617c2b906320c12616c6e9133530ae323856e917b263c4c387b512ba213c4bd87f30fe2132445e4c2985520faa611c51f1845309e24985c6984b20843f04c238bda170245ec755011d213642688bc98430cec60fc2a90475307660889009837213c4bd87f098331b6c4dd4c17933e305616d8c13916e30464228c0f92be1ed2606c39700f9302e15c831b060d302629c8c0790962412602c8210f75300e29c8c0185b62ffe4828bfd925e22ea5fdc97312012fe63e789d297ef25745fac97d12f52fce4e3873113752fc62e787da97df1fc45f6c97b109e25743da4beb858a0b0c01248a392b6228a5f4c82117cf0c943dc4be58696230e42788c297c70abc5f0c02d00560b6a5efc3250f752f764d38bdb88922f1a5ecc58b0f6d2f5e30087de97ab24344b1898097a70cc45e8c82b0f712f3e37a89ba979b112436948e390ce256c4714bcb8d2e1ea25e1c31917852f262858538978f14742b9856a978b1d843cc4b91972222da5e1c39507d52f0615c831f060d2efe41487b6977b203c5ddc3950fc122be4a488ae97730abc1b982d6976f1cdc39c8068976b1f4428587a8976712bc3ef4bb18a3a15d42b44baf91d625ac46c4ba789b62e9a5d6c77709b6028a5d5c2590e412ea63ac8720974f0a540514ba590221ffa5d1c6a700492d6e348870e8e271c4c58c87c5163e1f2c5908b5b1743203c3ef4b9f86160c0c195811e86b31ebc1ac85c096b71c4c58c87c5163e1f4458285fb147e26e42fe807d071a2d6a5cec535085e10342054b998ece202c3ff4b5b8f962c845ad87e0972325cc4af494f94d6039c550493d929e24f25adc80b16361c8c58a47138e262d6c5904b7f877e0d925bdc3c30c9e201a389cb91163e1c4c5bd825704b2094451f89ff13721f345bf8b05092612442458b7d004a028c03e8169059217f45ca4b5b877e2dec3898b91163e1c545ad88008e6b215c39a4b918e262dec12b825904a228fc4ff89b90f861f1c5908b05092612442458b7d004a028c03e8b9102d20b241e1819906c92d6e5ad880916392e561b281c30b812e463898b7b04ae096451f89ff13721f0c3e38b21160a124c5ca802516a705a42e047138e261eac5a98718970f105c29a4b83971a24225a9c9b913fe2dec12c871316fa2c143e38b1f0f9a2c845c3875b0fc22c6c4048b5316391cd639a80688e272dec12b8251147e27fc4dc8b830e262c843e187cd163e2c140b3816902c2028c5b8807d0e3217ec26e85be8e272e0c51f89ff13721c4c58f87c7160a059c0b48b7916e21c62389cb7b17060d845c887130f612e465bd835f17222c6c38c86a3162a1b6458b4b8397322e0c2e38b050f9a2c845cdc3bf100d2e664ff8a3f170e2e0c2e38b050f9a2c845bc83c3172f0b041b24b83970e2dec12b825904a22e0c58287cd0f8e2c8458f8b970e321fe43f04b978f5a1f843fe8364970728fc4ff89b90b8a2e5459087c3163e2e0c2fe807c970f2dec12b8259147e27fc4dc835b170e2c841c28b1f0f8e2c145be85c7172b192c32480a297271a8c3d84b9190161d6c4004b8f81c214da5c6c84f11fd2e2e42789090a9d2e1e5bd835b04b2094451f89ff13721f0c3e68b1f160a0e3c03e8b838bf617145bec52d0a5600925bdca3f13722df45c187ab0f5a0da45c38b7b16421f0c3e68b1f160a0e3c1c685c5171317ec03e4b7b970e2df45c187ad06d628fc4ff83c316f52e1e5be8b830f5a0da41b58a3f13fe26e45bf8b2107860f04051848509222e1a5c1c9ff147e2e0c5908b8916f21c6a5c4cb8316422df44ff89b907860d9c1b582c70592009438f8a3f1372124c2448b87960a1f1c58f838f071a01f25c1cb7d13fe26e43e68b050e3e124c5bf836917030b1c164802496ff1f0c58f838f16fd2df651f89ff13722e0c0c58b8102ce05a45b8871b16f22c845bf8b7c97032e045c1cb8302d20b2458283630f9a0efc5904b8393fe26e45b88b8716e600941638b82970f2e1c0b6818d160a1f1c3f38b1e970f2c143e68b2107862e16160836297070d8c38d81bb147e27fc14a80a309ae2df25c0cb050f8e0e1458f4b7f947e26e43e187cd163e2c141c6848b00f92df651f89ff13721c7c38e86a90d5600940b48163160a1f345bc8b2096f71c745bcc7730ee2028a5bbc865107301a441c885896eb20cc0084b738d52124c38f4b718d521aac0124b6f802201a4419896b10ad2db61c687e696d7124432485be96d30aec1bf836496ab1eb45aa4b678892159a5b2c417159d2d8e21f848d08152d86008808f106e25b44324b5f90ca023a5aec84712e92d6e406880b16a62c6a5acc21d0da52d5e08b856a96ab088c3694b538dda2c525a8cb4f16522ccc36c8b40969f2d3c59186e1164d2d3e36d86ed16612d360b5801300f9) (ReplayFast.packedGroup 6 0x356a6b1c31907d5358628988349ab70ae41734d598e52356c29b84131ab1357e2e487e69abb14342878b6e9ab714f429a87290a1a35664ec8991014a037c0728b6e9aaf17dc3ef4d419a8635026aac7410f29354e05a80b30e4e1e6c4128a56906f25b441b4b7796ee023a6a8c70f093e11fa6a7c72714ad353605980b11a65352e07182d898d7039c6354d499486351e6a08a4a978b02d4059880b1789351642b80689a8702d4059879a9a831c8c5274c4b98961ed269fc725149d34b66968a4a9a7b142469dc0e70a6d34e618987b49a6f153c29c8b75885e10342374835906a2dd269ac4350a9d34ce1da83e89a63039c16c4d2f88de28ba696c727148531862928c609a57023c3ab886b124a252a24ac7b1081212542da87de9a5325ac4754d2787fa12b42154d258a3e1702691c825189b1f8462683989a431a3c3488b330eb22cea68fc321181b088c11d43998732303268ec765044e1b4268dc3210605345e68b8d198c0a1f7a68bc7df0fc2181c60644959766125268ac6fd0dca2b642248b32982311446084d13962a15ec57b4d119a222b3c2bd8aca9a2315fc2c88af49a1f12d42154d0d99fe343453f86f115a1343637e86ef1511342e05880b5146e28fc2bd86889a131d845234d078dee2cb267fccff164d34164d486f71379340e3ef87e1072e2e22680c30f009204ca67fcad70dee2a3a67eccfb15a61bdc5454cfb8dba1b7c53f4cf98c3a2c3a67bc5250b8e16fc2b780d10bfa05aa67ac56908ce15ba679c1b3037e0f9a5c4c5fd171133c61da880299df0ce40ec814a99db164c3444ceb872a0ba2674c4470d9d339e15c8306987315dc61c4ce58ec21e42666c6390d01331615483e2994b0e841824c878f360a243c84c7f843208e263bc21b060d30c63d78304982f0ae41754c118ec61b3a605c229060d2fe666289c297e71b2c2b74bdd97f6257a5c6c32b0f752de635186ce93132fd44b748e98b061ef202fc9cb00be00044cb832b0f7123463ad8ba480bf272c4748bf311a200044cb8821102a20ac02f48e9939600044cb89af0b061ef4468c0010656265a45ec621198222de5ea854e914f258c48648839706153a14bc97d1211017e4e789d3138e188402f87bc835b2e343f7405f8b1e165c4d589a718e2177427589031956198a000c103190e272c6058001190e272c081805f0f6a06b414b89d2835b1e84016802b0f9e1f0c3e689a3139e26cc60b838b0f6a257c422890118e206b44d54849811e0e9c434894911a1017e0008c871396041c081805f13a61ed414bc3b5185e267c016802b0052257c4b28967108a212442588b7114e220c16d82df02660ab41b681c5060a0c2c1908215133608cc14b86fb11d20f9a02fc02b00521ed44af8967108a212c45b88830266017c4cf8be3134631d41908c3080bf1ed44b28849114e2574427897b00be263c0168029130e0ae4617831907420c1c3f987f11982085431681cd112220d443188bd011e26fc13b822318ed198628f87b08003321c4e58103135e0004330830d0626267c63a8c2f13462de45fc4661990e272c3da89af0002040c64389cb0cc2274c5bc87a1005a00ac4af8845116e0b6c63f46618f421e7c017802d00561f344d987b50a4a257c42288b712020b6c29c899f0cc226aa474c819138d19864c480270f9e1f343e589a31366270c15d87b116e203cc0b480d8835b17dc3f340018206321c4e589af00020c4c608802f005a00ac45b890117c60b6c4d187a718ea14e419089ab17ba266a000cc871396040c4cf82b906320c1c0008315199a266a000cc871396040c4cf89af185e0ed44e983a100be263c01580290002261c3da895d12be25944b3884f108a2124425897b120223a444187f3026606b4330810b039a30b643b896b11212f7637486ff17b912fe25f8ca4917b0ae445e83a1060a0c6c6164ce3865a31e2614c32d1851338630087e897bb2f744df4cdf853a0f8262ac02f0056315265dc2bb06fe0b9a436c32d05520f82330c02f005600a430c86610cbe187429e89b3135614942b4856f0ae610bc65d4843811e210c4364cdd86e60d32601c5091805336e288861b0b4d33663d6871a993f149464f4cd7920225cc4944cd58f4e14e2669c8b9069a211c4634cd187f61152365c6cb0f61333e3a987ee97e726dc40f882917e5302e18a83131336267c6058ccd8446306660c89be99970ed46174b5d96ba22e2664cb5d1205331e18687b897e72fcc4e74cc58e4e26ea63ac3ab18e9330e11186d096ff0b045bf4cc18c421fca65fc4db0f3132f63ba87fe9977118c4d34cb988921b3a65bc223181532d63f78cb397ea249a658c02d005600a409982df195f328443f4cad8522028a655c847125532a648287db109625da5c6cb8d12f5329e3128669194b13043f74ca386621eea650c973116d327e3188568993b13fc3cd4c9b92ce32664978882992f11242b64c958e9a1b1a649c4250a8532464238960910f25ac4434c8f8fe613243f84c8d811e05644328c8b92da2222644c9cb190f0c945f489cf0f7220ac5f94c858b161ef2641c8210f713206160830507aa0d9263fcc2f133d3056016802b182931f62a784c70fdd31ee3a487ee98f30aa41f44c778466266a63ac2c1060931ce2c387b698e300bc0158c6a98df0db43f04c6d90461f7a635c5090a71)) (q (ReplayFast.packedGroup 6 0x2d405980b1012a024c4ed89951b7e293c337830d109e1f6c1b683e10f2a0eac5158373144e0ae417487b101e612545b88782909f295c3e180b5016625bc427897b1b0d36f63e180b301620fa41f583a106da1fcc5cbc9890fb519be3378dbd0f6a294a422c9890fdd19be6df8a4f028a36bc52b8a5b0f8618642e480b5016602c404a809112ba257c427884512f625c43f787f30fb61d041d0836d0f2e19bc32b83e10b660c645138373172d101605a80af0de610126dfc1451b5e36e66dc8a569b7b051452d8daf14ae035c28e86190b92025404889db132a15d419287bb0cde195c2d8882b149e36f415c87b11b7e0f34634811b16e21c945254dbf93b6265417480f316e2290c3918a4a9b7b295c3e180b30162289c6de897b109e25bc3ed836d06e60f841d58a2a9b7b295c3e180b3016201b403587ef0fe636143a087470742292c52383e10d461c841cf83570f6136ee5278db98e62290a6dbc6650fb636d662489289b670c943de4daf81ae025404885f70c02195a5a7c025092a0b0c3d8414581ae18ec0a28a4f00d601bc32286131b5e294c37c8a2f0c76051406b806b00de19143098daf14a602d4057857308e611245a74db1829e169a6d7c8091b5b15d45ef4b9d822e30e22d7c0b501661e5a0a2c64500d601bc31d86131016350a06bc06f00d6035c0a2863b0c8a183a0a2c1450c3216bc5278b9d1b5702d40598d7f0eb21e6c523881d1b5336645294b97972e28aa5ceca4b14b61f2c5ce8d9f8fde1d046bfc0b501661e526bec0b5016620743cc4b9d92f6213c4ae8b9d14a635fc5214b9d816602bc3da830d1afa290a2d7ca5b01ae2e7451f806f00d6183c2d885c90c3228cc2d78a2f1b3e294c3768a429b4f1d043f74d9f9b3e369652386d91485368e049806d00461aa439087b10582096a2d7cbc3124e24a4427884512f624042d78a4b1b0b1f2c6c245af8b5e1fbc3a087470e321a8c5234da18586096a2d7c79f0b5e14d2471c8e3011d367e05a80af089215fc2394d9d8afe1ef26c8c0e705b52f0e2758662973b19b43378b9d0f6e294a49dc96312752e7606b8631147628cc285866d1786289c2e48b9d1b22287c6cac0e7183b307429b4d91816202bc6a9c1170646052a5cec0b1015e0c341898b9c9a9b1a8c38c4bc38cde211c0a24b9d943e045c0a54847816602c45e1414581ae01bc03586170c62185206bc0950122035c0a2865881af01bc03580d70c2e18d430a40d7812202540a286530b6228cc51b80d7108e354c1618a530f5a18642e489db132a0b140128b9d0f6a0c346a64b9d8a1225744af884f108a24244808b9d0a9d354e19288090f71211e06b87b11aa6211a6a6c80f1a99211e5238a33146e18642e48a431746211c5174d539726354c5214d8b876a20026b8c90b12e6254a5d1c509086a105c2a78b830a69211e05a80af108e101c200846e908f02d4057809513b601bc4ca8457085611ba19ac8090db21b7c3dc8a4f1446362c19f8335108e287c0738a26892b276c4ca86a5174505163368d95146628dc6c88a53092a18642e48145143e365c3da8315144635c46cdca471b331b6c5214d97816602c44af8845120225c46ba80e7144e0c641f483eb07560db41ca8a2b14ae1f243ed4d33816602c41868d32828b142405a80b1015e052c0a2833901b6288c6ba88ff109e24242a7842f0dfe363a6cac095012201bc035866f0cb2203c30b4cab995625826c8c095012201bc0358bdf0cde196440486169b1b0b6c45d884b909624146ba4883910635d26acc909109e249c33244959466172430c8103146e14242a98909109e23fc29a840d092a2ed651785af882e290a24ac0b5015e11d2202c475145d035e04a809100de01ac2d786150cb6183c40680d70fc10ffe14b895c81af16bc06b806f00d6183c33686150122025432d880d1b1a28ec3d787ab146628dc30c85c9076a0ffc50f8405060a025424a8d911212213c47f8bb51a7a289a5dac509012601b41c58a2b04b61c7c525890b108a254c484884f11fe290c3488bb5056a1cac6ac4d919002025424a836d0126276c0368d91144e0e2c12d871f14960c2c18d822d0ec2293c3918a429b2314240738d7517fe364206bc09100d6035c0b64d91816a02bc049806d061a0b64157854f145610bc1b5825d0ed6291c21a8d8f88e628ba202c09113b6034c08f43ff946602d405880af13b626546c78d91028a05340698025065610141ff8a5308da364e51786f31485363e51b80b1015e363c18e814c9b1f142405880af01b635d417188ff0296213c0818d8e9b2301ac4ca80cf0201363e48485529b1b008c00f85af00de01ac307863b0a5d362e05a80b31b131d6c3cb4d879aaa1fba6c1c36d05ad353e28485349a8313ac69bc61b0cc5211e52588471a6e20246a74d379a82292a423cd830b2228fc2c58a331496296c3e58621108e34dc5278d858e8a1fba69bcd7f1495211e28480b5015e25ec4c0884f108e23fc4868d3696eb2dd42a74d83949628bc3778d7f149d360619483069aff1c9c6a0881d14ad35f637a86db144630345234d7b8e8220943cb4d7986da1f9a6bbc3350f7135d628485369ae7071c3344d71816602bc1868c0c9adf08a436b4d6d84521b4a6b5c4970b8d35a640587e09aa7292c3918d53149d359e40e879a9acb18843f74d5b863e) (q (ReplayFast.packedGroup 6 0x291c684c57f145e1b745214495812a01bc24a86a31a1101b651b82fd14a62e042bf89db012a359c203845500da1a8c6a44d67866a28dc29280d717fa1ec25c0c2fd14a62f7c17e8a5310422e02440c96311012ff65fe8beb0806171a6a3c8150f752e0617e8a5301ae2e0432e882d1a1534ce3d385369703295c51b82fd14a601ac03786170aea0c943dd882b1b75239e4b188e685fb28dc06b80b3015e01ac0378d3305fa185c6cc8a471a3e288c37f8a2f120315cc6e542fd81ae02d405980b1015e0bf43448579145e1b9c37f85ae85fb0bf4480409382fa1992036c3350a4a035c049806d132a276c04a806f089e351c3d88b81176a171c24b87591b421c6a6a3c6c91afd34ce51b82fd149e20946a14d09804203446b54cf790321ffa17ec33505fa17dc6dc4bf38f961fc238bc71706d52ed6048806b13210bf65da83350a4a035c04a806f05fa045c2b7844f17d62fcc3d885c70d46125a5f5c99513b62faa5f9c1170a4a2ff45f98323060d2ff6048806b05822646162816a85fb0cd46dc85f113221ecc29280d7016602c42cf84490ade046c24a8bfd0fba1ec417e82f507c12ff606b83350a4a26443d98db90be2167c224856f023612543c28091132a276c5fe87b10a4a15bc08d82c1058633dc249802497fb024c04a87b105fe0bf436b88030efd2f763b587fe932326445dac6e1148d2d3e16087b09323035c19a85250ad2046c2b3899513b6113c5a7490586720f82202c0d106c90cd606b80b5016201ac0378335080a183c30a88270d111016521899114a610143768a4e880b290c4c88a53066a035c4ca806f176a241451b853f089e11242138404978b202c3b087fe920b264452989050c0228fc51d861b0a222ed45218335016a02bc6bf8bc50e82296c3e687ef1302258c486854f085e1bcc6c74bb7816a02bc4ed809508e611d42108456976b26446cd8a5296ff02cc05883a11b0d26464c8833517bd2646410890492e302d405987270f2a1d64525490581ae0cd4035806f0c26290c52b80b501621a243988901905e293a475c7410e31222623b871890cf2f7429a4857886a2f0c33ccd890a9d14fe28e8566866b035c29f865d0cf20cd451b8d0b0af2364c5294541920a2ff416c43358a7e19e451d80d700d601bc2e485110a82294c2c38591146618545178a43082e14d447f897d12f60cd452d87cd0c52369c6be86ef149d0cd63ff8857066a291a42bc7610ed6351a419c747086a22dc3f7452f803e008c29745419476035c035806f106618a452d85411b9e1852423c867011d150651d88330c52296c29f86790b0a180452b8a2f016a02cc2a08dba906714fc51d85110cf2276405289910b9220cc52d87cd108e1ed44af896112ba25cc4b1897d120225c448b8953130224242d285a70fde1fcc2a785530502131c0d583f30182023c432896d1112216447688571466180452b8d430fb6293c0bb8bb690af35d429a8175093a055c24083490e161ea2423c83314b614fc33c8a3b0b92215c3008a33108e287c2c98a2f061a1f3428880b3016223ac4b189810fe60e841f448eb9206243429a845d0a9d211e1898847144d215e186853f0cf217246de8a56906714fc33c8d330a7e28ec28886790b921ed44af8973120220cc3008a330a6a215c2c98bb490af28cc6cb8a1e906728ec288895d12fa24242a9854f12be25cc4a9891712e2276405289910b92295c3e387db0b4a169c24f836d02ee09a426183f3029e0304034885716fe25ac515883311d60d1c00884810d3e1ea22a0c7990dce342229fca3b00d601bc51f860f0c2614fc2c6858f145e294c2a08dd114b515062c78a530aee28dc2c68a2f1bb21f342e485110c3615046cf492d811e21a44a4887d021115064c0897b12c625f448689270a9e117c331453f947e14fc05a80b30b921504529858b0aea28bc51b8dbf1ace296c3e6861b0a22024c036899513b6293c2758663125624a4496896312e624bc48689171306153c2d287ef1b0a10d423b87411496291c3518da30f621c845c08da08a8315046ea8a5a8a83287c2a08a3f0b9218743e68ddb0ae628bc6bd896312c234e45138de1125a24bc4c18dde9bc302c45e18a4f104a0e5461486ff1445377e30e87cd0fde1d046bf8dd89af702d405985c9125626045e187ef1af6293a6edca3f0c3a1ecc50f8a370b3a144422c8ddf12c624ac4c08dda9bbf02d4057890d0a9e10bc2374ddb8f9a330430e87ef050214444ec80a50cca198c0e384bf011e2194431896d12d623b447a8ddb12be25744b9897d122e24242d2854f09360fcc2768d85090137760478869129222540e54ddb816602c46608d390742289c1ca831907c1376637c8a4e9baf0ae43d84dd581ae373a6e9c92b0cd5374637386f9148e2f145274dcf901e33c26e6c92f1259372e28e8b669b9300840b48d6a9b8f1d6c40343618f5e124c2e3836116e5371621781030aad370e3d687189b831e7c2a94dbf902a02cc05883b51b0f0c941f445af8b5e288a696c7c906e61f6a2d7cd1f148d035e06b8a571b76361c40c80d71b0e295c2d7875b1a5936be1df88009b130a5c49341459b12292a06bc14501ae025404885f70c02194a6c3c14501ae025404886590bda196a5b8c7470fdd213e3c087188cdf03e40a64145828a296c6d78a570f86035c28e86190b92) (ReplayFast.packedGroup 6 0x2354008485591aa2152047c925011d20fe492883e912f249444b48999292226242ec94910b921064a48840907b252441e48f1929223c2447c95b111d21a64ad88689077256c41d489f92b6227a43dc95b10f521ce4ad887290a7256c42946a192da1a82476c96d11d922ae4b688aa913b25b444e487192da21c228dc96b0a3523364b588cc915325ac454487792d621da47dc96311f5245e4b98d96922b25cc48b48c592e6231244dc97d1135235e4be891490c3235c43048c991ae2322442c8d71109246e497891a922324bc48847a992b21ea247ec9570f5123ee4aa87a8913725443d446a192621a8244cc9350d41223e49986a090d724dc350451b91f6146a434c8fd0a35079644c81e490c3226c0f24185911e0612047c86b011d2176434808e80d32184034485b90b601a2420c85d00d100464208010907f20fc008483d907a004241dc83b00212eae3558baa9c871ed458e4da1808e36826e4c52d1b9139064128d02976f162c5db4c81877e320264ac697192938fe19f8e029b4b0b0c6d24dfb867e37ea6ccc3231b3134763538d1c9a2b1bec68a4bad808e2eb214cc0ab05312ea63518ba8839702a40e541cd81520732076c02b01d908160168204821700ec08541098076042210bc03d042d10ee01f843a887b00fc21e441b805e106a20ec02f083938f63538b58809b00a4026404b8052012a276c0ad09d9013e014804e81d700ac0754e3b8f861fc271cc82118b533460238cd09a1f00dc6874457808e115a229c04708a511560238454885300dc21440578082015a282c0b50a09140605a85008a0702d428140fd806603f207fc03301fd04060198100855702cc15540538082014a02ac04100a9076e05881da974f011c5d3411f8086047a109c035042508b6022822c885700dc2154427806e109a216c0370859084601a8210841f00d41074de9816237a26ffc0331bfd2df62568b7c9a4f00dc6934e378582369a71ac82518b538ce028814a9797114436b495392e6254c5e54e3189221c62717c4dd099e1e62716c79309a21e6a715c4910d461db438c4dc187563702714ccb30cd1389e64887b49c4b01440a64e2397da125245cc963117124fe3148ae090cb25cc49f4187830e0f9242cc7c31c361d3c047886512da2164397872d00d138860de83649c3f03740964e1d84a20d8a431c863011d35a61c28d688c7718ec4014e1b8bc60dec3ed4e198c4e1fca70bc0e306f60b6270ac18105b1217e034892510bd384e3148e118a22153a707c5cf15c119f633e879a9c1b06dc1f44e0b9892242a704c72515dd20de41b801099b333641b148db92b6236a703c44916f1381612b8362921b258c48685529c07165c3df4e01885e155a6ffc0cb031204026fec051028537ee0288597029537e62cb87bc9bef1c9c5744df589f61e6a6f9c57f0f7d37c63a687ee9bdf09641b14405859210126f6c645100d37ae29287b09bcf379c5754de98362061c0ed4de78e622bba6e0c2c106423704576830304462b9c3dc882b15d61b645724de585521e4a6f1caeb1bc336ac5774ddf8d1e2b926edc4f70f2937666d58aea9bab14445704dd1905e13fc3cc4dc186420b04181822312c32b9c36d8ae4921325744be890912c2258c4c08dc10fdd372e08183089b7f1a8c38d4dbd85161c6a46fc96b11bd36ae3988ae49b531cc45754da784460c0a6d2c2290615368e3da83ff0aad024e4ba892b0bc6024c3ed4d6d8d4e35b26d0c453099a136c3ca460b8c16182403e46078c0a181c03e461f8c3e19a425e854e9b3f0f541e683029b370bac173819501fd36661d981130609365e4a987a89b27105c5664cad808a32b2037c3bf00dd363e3b48d87878220026bfc033006e151a6becab315622adc6bdc50b170d35c61e388029ad720446294d67995e0b626b2c2870f2d34be28e85750a8934261e3864f100533de50980a2978b06fc2b74bb58b82170c2048496973f1a3c3488b2e90c725ac4314b7d87fa125a5bac7a91ae2153a525c033006e15224b8c76119ed240e4b88a4e80db01ac5298a4300da0cd406b80b5015e17242f885f7147e28cc2848b7d148e1bb43798a4f145e2f146bf8a5b0e821d643108a4b0f961fbc4c08963120624345ba853496fb01ac6d4484b855e0b5a035c84b149e01ac6d24a2b824635d24bdc8090ffd212e4158d428b6b20443db44958f86359217ec82b0f2d0246073884b12ed01be160830a80d70bf406b806b092a0bf419a86a300d62ed43d7899513b62df42da8beb145617dc037852b085614b46848a3f00da28cc284854d0122172452d86211b56293c3e7897b0fe60e841148b9e92f702d4057898112f6258c4be890d124e153c5e1842f1a5d2fae12c871e976b0cd417e86a301ae2ed2035cd0905fa1a8c19a80d700d601bc30b851f176b1ec45f584930b8e0d845da4d498eb21e52684c335016a02bc4ca806f0bda3424517859108e611d4221842a9a1301b417e83350be2295c2a689db012a116468487591b7534fe4b189029a131a8c367845317bb124c38c4b818e62295a24ac80917b90bf624a882b05fa295c69f8a4a892b0bf45258d43149e1c9452b42fd9a9220746a1406d866a035c51b852500da15bc24a87b105fe0bf43698a4685fb28dc17e8a531a122e0224aca3701ae0bf4529833500da2e04292856f092a)))) (q (q (ReplayFast.packedGroup 6 0x14d422c841308793ad62618ea5122e0ad441d88ef10b61cac2404ea58d1e1a547524eb38f9e1f545894eb18986127c24048df8986236620d88d911be20d434d843c9d5f0e8c4964ead858608b2753ca3d136e27f41578bfb1942245c3498695198e0abc16d884b01d203841b6836f10761f8c42d85c91d053a7628582af0b963a9c48589290a9e154c3318665097a017c0cf8e9d061e30b42d389191a7e3a8c47d4c2d833e05440aa81cb185a042274ec0ad097a00fc100850b1d5a1a4c34a8ea311fe241c46b884d0b4e1694425815102aa126c74e4ea38d2a1a4c347803f0a6a35d420b80e11d453ab605682010a160abc47d88fd0f522464603884d0b4e16946ba884b02a2126c073836f1d57072c754c84111293a9e2e5850b055e2fec48a8917179214d46ba85a70b4a1a3c34986950d22105c20c80e901ce03840a98ea50a9e0a5c49386630cca12ec478c1cb090223c444a4ea5807e130c751c43d00222392750c9f5146a26bc6638e8a9d3717243ef4e8b855e2fec650891705b6212c349869501d203841b788351a8a3a162ed8e83883214d26c6c8031b193a0654f861b153939ee5718ae10c362b7a6c6ce771d3e39e47408aed13962c745488a1116522c3c5618b4715fe2aac2e5850b055e36344c0897f130634fc47d89151b9a3a6c6ba4d8d95860abc2e5820114a2284452989cd139639ec186832314ea039c6c64e819d223a7c73c8e771d020c3419187b512be25744b38bfb1942245414b8bf51b9a1fcc3f783a507463a0c1578be31d0a2a1c5448a81144227845418a850a223a2a742c7ef19422fec7508ae5146227c45708adf14ca0804288854f05b6245c26380dd0d263a12750cea101ce0b6c1008b1515ee2c1c2e58d749d43277450e8a6b1d2e29a274fce6316913a761b78b6e9d0339e47408aed139627345298b1d152228445288b29161e2b0c5a38aff1556172c28582af1cf626044bf89831a7e23ec48a8dcd0a6e3a6e34986950b4e199405d817501ce20d40a98e999122072a73dc2af0a16172c10087f30fde0e941d18e7b061e3a5c49589291a7e229c47d89150a6e153c34986950b4e02ec2638b609d2f142c2e586630cca12fc42e8895039605cc0bd8e958b4e14dc749cd3f123139ee3f98e93125624a445c89151cf6212a749c7f307460e9415786630cca12fc0e28b5f07ca23b41b683991096126445a88d711361694349869109013a0673c8e811d2329f437a8aba9d1f322c5af4e819d023a245438a89150229ec5418a85055e14442e58e8d1d1e2602746c5cb0fde1d043768a8f1d1a24ac747cd3f11f61abe35785349d1b198c27087909d17172c4af896717f6245448b8dcd0a6e169c2d286930d2a198c05d84bb16c13a261888e878dea2a8a740c7b512be25744b38bfb1942245414b8bf51b9a1fcc3f783a507463a0c1578be31d022a1c5448a81144227845418a850a22153c2e585a50aa6245c26385350a6e0fbc05c8e858d2a2d82741ca9b154227945128a9f153a172c285854f0a6e19942d38553098e05ec05d812316be21c40754e818f6a25745fa87f307460e943f789671b9a0a5c4af8915055e1bd45728a0114822c5457b8b070a22153c2e589170b4a131c33183f90e16126c5af88ed090139fe28885529cfb199465385db16ed39ee1a285a69cf31f3c3e68ab69cef39dc73c8b050c522bd273cc61d0c422bca73bcb211606186c5894e75849a1c72739c54707f615aa738cb1d0b9e2c3a737c64d0c9e0072736c4cf09b211ca735c9cb163a28445288b4114ea199433181c9038e139627484e516ed39a6499872712a9399e07d839305d1399659085cf1625398e59686f5152939860db81da9cbf0a3c14981f69cbb089c36b4e5b96521c9c59d4e5984b21c6a72bc4d50e3139563e487c5157d394e02380430ad5394626c84569c9f1f1c3e28b0a9c9b2cfc3938b2c9417282c59c8727164d392e26e87811c93027432c4e47806a00cc17546558d560af43d846518caa027c3284e458f921f0c5634d978a421aa43d84c5d8382047a5fec6a50d9d286e37886fb1651285e15e87b103d60b9a509c0af00ad283e6428d0c94171c943988b24940f1cc45944a0382360c124ffc7c70f922ada4fdc26b0e3527de69689f38e622a8a4f7c043008a0c224f5c047008a1b5a4f3c2011771278e2d8871893bf0bac1748275041d276e249840a931b209c68b497d8f5e2ff2012c9c9004925b64d8896c92d726b44b5496393a2258a4adc9b912b525664e6895892af27544ab4955938a25524a8c9a912a125264d08948926f266449b4935938224d2499c9bd126524c64ce8930925f26944974925936a24924b9c3ab18b9028e4ca80a291ab265446a40418062010202bc03100ad014e018805280ab00c402a404d814e0132025c0a70095013e053804e809b00e4026404b8072012a027c039009d028e4c680a2803b0074051401b8036028a00cc01901450096507802492db27dc012496b93e600924b1ca170049256e4ff802492b3284c0124957943600924aaca0b004925464f780249293279c012493793be009249aca07004924ce50180249263278c012492f93d60092492c9fb004923564ed8024813302640124097812e0092023c04700490116022802480830104012409b81360092021c043004901a646a80688023) (q (ReplayFast.packedGroup 6 0x3bfc100830f05b622ec64c8f0f9a023c3661b8acc9e170abc7858ae1161e0c943dd85830afe1f7c5348acd160e172418780e70402105c16d8bff0a793c2e75987f307460e941d08be715da27345088a510a16172c1a28a75022e0c8c18283090f5e0b0c16280451e0e160474b8ad9125634fc29a8f09882e2ca2783c56b0ad2113c2258657013a08b21a2c5cb0a160abc18780e71a7623fc48388d7109a169c1a282d89e0b0c3c600c0e7180234ea77cc9831b9a25fc48a89811a7e0abc77c8aed13962844587850b0b96187447d8d3b0b4e16940a8815502a62ca477ec3f90d221a5441b8011112623cc0e58667093612ec2404ef99df23bf45834f038a1a143c41a4f018bb63b8a77fcd8314d13bf63db857f0dee2b3277cc9811a7e3be4572850b0b9634ec5ef858314d93bee5e18a729df3260469f8ef9061a0c3c3dd85830afe29945318b878a16172c5c34ef98402260445c8ef798de212a746c2af15022a1428585cb0c3a3bdc5488ef9151218742858e8c9df326044c18d3f1922373429b85350f6a34e4331866501b611841868a5d038a29fc2c08147822e051a77bca850c3a2a042e5850b13c2266c51082af1dee23fc46b8bf51136169c2d287f30fde05540a983f9074613144238a890d2a20ea77bcef90f760cf477b4ef98b063bde29b8ec181ce29726c1c5831719146628c883a97ef237c7608d830dea2fda77ac4a71071360e6c18dad168d360e6d68d829de71c8c5864ef1948a28145bb4eef8dfe2b42776c51d0aee3bae08b85689dd31a7428b89169dcf072c3354ee598de0b62771c4e70cc53b865998ea715153b7e08b83049dbb0dbc0ff82d69d1314244c089831a7e229c74488fa97172e2c4ae4edb8e0e169276cc747196a2f0a76bcbd50fdd3b3e07385cb0a6d3b3634b874d122e3b164bf87ee9d63136c2294ea3935228bc626494b899a140246fc6510682237c4a58bf7965626f45218c4c929719441a088df0a6239dc7598be712962c4458f8aad168e273c5808a9316961444753820117ed252e4a589b11d99252e7628e771d663a8c4a58ecf1d613b561d28ed387462dda767c2af0a22226c4ae8ecf16923a9c54a4ecf855e144448b897f11fa244444d895d0fe61fbc1d087411d9e2a4436d87b516ea154c545830d085e040c3678ed18f5a0c12767c2af0a22226c4ae853104023a9c4e58ebf855e144448b897f0fe623f448d8911113622d44938ecf16e93a9e18887b492973a8c73b8eb31d4e252c758c9b5147631324a5c94b1d7d2fde4af895d12ce328448a829717ea37342a785531d621fca4a5cd8306221ed45fb894a9b0727345298c4c92971fcc1d082010f460abc298894b194224547688c4d016202cc52983e70622360a768c7f3004e273418887b512ba3b444b3494b8fe60e943f786910d261a3c3d1890b1252153c75284c71d36252a768c2971b9a153c767ceb10aa53b3651b8c4c9d97048c3324ec986da1fa2763c10306093b1651389a118993b0e0aa8b6e9d832a4c75fc99d1446313275ec30d05b13ade2c78b8c9d6b21cc42d4eb183563a9401f83a30fde131c42e886310ea225475a85a70cca05447584eb5855e17442e68d4506de0b7442580b9061e03b2758c34503960c3c4254ea793aa296c626494b807e0e8c3f788e3011e2f0c4a5875691c700fc1d187ef098e238c21e4ea5815a02a43344ea3937228fc6264d8d87321f8246fcd8d07420ed446f4ea1962a2bdc30d8b069d3b28ec00e801900362492744cdcd0a9e23643314c2d985a169a6c9c41b002223726bec877021123661fb84bd0a6e14d4070845b094223624d1cacb11df165c5c648df9cee23bc75988df1d3e1fcc4c0897f130634fc4538c911b9a268c6c98e9d1d4214442a785531d122a046be8aec9d1324545e485cb0a6e169429a86630cca05ec05c83f3093a105c0568e889d432bfc6be8a829d3b2ca46be8a889d1300fc75a4e43855e245a6c9ca85161e35f674487b493472a1c58e8e891c8523be73b8ab915662b1c4d189e915762a5c55b8ab50b9639e43f98eb70a1626045fd8915114e35f46a78d750b4e169422c841301d2038475248df9cee3acc46f8af115ca26ac4f88ae115be2a6c57787f30a220abc4c0897f114e23ec48a86930d2a1a443ef85c90b4e16940aa883b11de3ac42a748df9d6639dc46f8af716062a0c5798a9d15ea1fcc100850b1d4225fa46fceb30a12237c5898b05160e26cc4fc8a39150a2a7c58887f3040226044bf8e8b1a7e0c341878a690fbe1eec2e485971b2614d246fc5091d3a26ec5008b1515462cb42e582af0fe626044bf89831a7e229c47d89151b9a14d46ba854f07ee1694331849d08b6038446f4e9d8a123a745578aa1133e279451287f30b9626044bf89831a7e229c48a8dcd0a6a35d42a785530b4a199420b8419082605ec05c8eb49d3b1ecc75187f316423a7454a4ea3855e14244c0897f1a7e229c47d89151792153c75385cb0b4a130c7514ea7963e2a1c1008ea69b1b2f9c6c64ebb8e462d0a752c54f0aa63a940d2891702ae0ac441d888a9d6f2acc55c8ab70a1639e42e58a2913d2242c494897f0a9e154c33186650fe61fbc25e819f0502210c42e88e511f2223475c85a7123234fc6be85351d6e116420c874709d93ae60cf80c102e6055a75bcab3156e142c55c85cb1afa) (ReplayFast.packedGroup 6 0xc3c18685dd1a5a25dc6e6896f17ea25d445c8d3f07460e94157837318aa21fc4d18a1d13ba218c4488a6d04021bdc16e8a6301d2072c33286211be6299a4d1c96f17ea25dc6e6887f12ea229c45c8d3f055e3cac10086f705ba03844d186210a12154c752803b1d5d268e6c189a29e573cac31085090aa6198c2a7889b007623627b3c5dd1a5a25dc6e6896f17ea25d445388b91a7e0e8c1d282af06e62f844258f251dba0b640fd80e101ce3d9c31085090aa63a9401d8f309ecf3d8c6c18f6593ea28d47984f63943a27747984f5d87460e941d087d706823d745438a2113c22a442ee8d2d12ea25bc4bb8c9117ea37343da8d39061a29747ad8f618c3218845418525022e0c142b7856905860b142c0893114fe113c3738a8a9ebb0e8c1d285a11eba27f44db8a3d163a0c443da8f5f86220abc1b9895f12ba312465088c51a5a3c2c4258f2505b212a40fd80e10a66351442d883b1136221c454869d02b209241a74f5d87460e941d087d706821774696896f12ee2fd46e68f51061a0c441878a1114a229d47ac8f5b8cca1fbc33181c509820f941f4886304e622441cf817103953d664e683a10c32188457f8525022e15a4182856f0b020b0c16289ef15b2113c3758b329ea3177469689771b9a25bc5fa8975192222e469f83a3074a0abc1b9884b1e4a3b745f082d903f603843da8a1114a23cc6208887f8c4a3cc2208c86308222d7a052c87f014a3d427abc4e50cc53d467a88aac9eab218c5af8f0f1eaa3d3460e4f5581ca037c208cd45082220da7a9c6950d2620da7a8ca271342340a791c6211e4d029643f80a5163e28fc4dc8d02814b02947918a929e9f3c3c69d8f4d8a1a143c41b4f239e323c8a7a5c1a90392197c0ac850f1e093d26060810a9e8b07b412d4eaf874a3aba79fc5250b063baa79ec20116553c8e5f38b469da71ed44af8ca11dba3c944b38dcd12ba2fd43e781fb05aa3cfc1d283a30fda09da052ced310fe02943e78f22814b02947914f338a122c0a791ca5b13aa340a052c0a51e45319e08b8c669def2a241898a5d0c3218845418525022e15a42c086f314fd02960528be706223d1273ec525116608a42b786431e3d319e2c084490ad522ce11484511e3d0a6620b8538814b2f9c79180a51e8a1ed44af8ca11ded09de79981cb1cf9013615787b512be328416d80e701c23b747928be112ce37344ae8bf512ca319c46287f10fe6189c31282771e7a218c5af8851112222cc6a28c8b1e1e072c0ac866b06a2139c27481e1009a0a64119427784ee09ec13f823306a2056437f888b10a601327a3c241069d3d0e132834e9e7709ec5bb40a5855e1684016820103f607fc7a287b512be25744b38bfb19422fd46e68f25014a3cec79f82d50fda0e941d18e7d1e66072c0738f3d097e333c3a786630bb63bfc42f886b922e14e41f8886a9e7b1ed44af8bfb1e793cee4c589d91a050b563da895d17ea1fcc31286270fe2257c6508f25118a2fec0fd802d055e3cec4628bfb03fe07ec100802d055e176c7878eff10be2d7c48b87510eaa09ec43583f106960b5429c40a5932602946814f3b9e763d0c286853507e2245a7a1c83d1076223442381591e853d164e68a531a053d0e13d83509e7307f43da895f19423c9446282af1e763d0416a8f389e831ed44af8bfb183a14f478184191a893cfe3da895f19423c944ae8bf517f61fbc3f886270c4a0e8c79ec863108e2d7c6a28f0f082220ec79dc50f01c23072208c50d082214d279cc34d1dca0d2a79bc84d12d23cd63da8b289e67224444988631e1e3cc625f86629e5f3ca41244f2d964e1d145924f2b94da360c57b4f298a1a1a7447d4f278a12154a792c2af06e203a416c4f23933a288c6814ed390fe2f9c7698f169e4306dc1f34f1f803a00640224f1d85b205d41a64f1b893e1c3a78cc6f516553c5e5498f159e222caa789cc8b115609241a780bb02b13c4637a8b469dfb072c3334ed39aae3b4a772c27b19193b4e4d68a331a053ace26a8b7c91bf26141a6487f90fe29ec5f38e87155521fe43f88df1d372c745438e8d8dea2c52745c50b0f6a257c4ae8bfb122a2fd429a85a70b4a1fcc3f78153093a13147694bf78eb21b3a46fcbf710fe2b8c582850b150e2c7c46f8e8b1b0629ac0738e8d1176301c74d85369d1b0abc772498591922612745c30d061e1eec2c18a6a90ff2fdc46f8eb310fe274c50c8a59152a2bc4589850b1d1a2d2418887b512be2cb41008e8a9d1b2bc42e5850b152a2cb415782011e0a360c53c487f97ee237c7598e8d10fe3bf430e8f0c9e1f177c2ed88389e170c4476ec2af1db93bf674683111dfa1ed44af895d12ce2fd46e68f0b1e1b1bd45834f0b8fe60e8c1d28ea50fde24545fd82af0a16172c1a28e97122e169429a85370cca0024044870b093a03a44784efd9d1a0c4457787b512be3284572831104023bda43fceb310fe2bbc5888b470c3a3bf43f983451b0629da77ec61d0b96142c4e78a15055e3be64c0897f130634fc47d89151b9a34ec2d285a702a205540a98efd165521fe7598ef91e1618745708b0f10fe2c1a77fc1fb03fe357243fc61d055e0804786887f1e0a3bfa43fcf0d0c3a197c77f8201147227e44d9830f01ce3a2c43f8f0e9e1b18741578f111dfe080418780e705b622ec603853d082e3c32788c65f0a66))) (q (ReplayFast.packedGroup 6 0xb7441c884116be21d426380ed0172155a7ccceed022e191c321830506121eb4161871b05163c7a7b8ca751f2e294450889cb07460e944ba8093040634b42f08f7110713e5e30c86211dda2bfa7cacbe707513e0e1d183a5055e0dcc3128f829f272f7c7c8c5750b1e299a7c7c62510fe12fc2f08eab0cd13e3638482489c3f00ac0148001025d119e57483250e8212e4667874915ce2bac35186cf0f221c643df84ab08ce140243ec3a3074a0abc31286210cbe21745af8cb1111a21f441c8265069e05647a48e1e9f1727c475b89dc9f13360c56f4f8794ca3cfc56f43a987523cd44ba4f8586463d627c1cb5f10721cb478943a99efe0ea479ac8b91922279c79a4f8195da03b453a80bf017215dc2a98afe9eff2944770c6f514810ea615783a91dc200ac014800117c23c2e45d8c99025d3b861d48981118e34b42f083731c360e8c1d285a1055e3b8401d8007007228443da895f12ce328464c8edd1e6e04c442f834f0cbe22c43f7870504913b862d08bcf109a25a445a8981118e0dcc69685e10b92386c1d183a50f6a2bb478587ef10b22cec7708f718e7a2ca2770c9810fde1d0446383a3074a1684157883910822d7c4468ccf1dc21a8c38d823f069e05647b880c711353c2e1d183a5055e0dcc30c862516be20e4132834f029e34925e7c981118e34b42f08e1b07460e94157837310963b7479b81fb1072217c1a78b5f1162189412488590fdd0ea669685e11c360ea45e78a7513ba265c60ac3a3074a3c2a1d4c2af0c423df41d48c1513953df601f803b1b4628421d4cd2d0bc20dcc70d85a107513dee4258edd1ef307ec5b743a98c42231c1d183a5055e0ea410188391dba099445a834f052e05647bbc5150182154a5e7cd2d0bc2386c1d183a5179e2bfc4d789f51e171ed44af8ca11dba20e45af862504052f3e5e78f0b1ee7284437a8a00979f2f3c4e54f719072217c5af89430e921ab439f4f37855e3b7416c8841017622340ac4f0b874a0e8c70d8d2d0bc23c2c10188391dba1cf479b4203930224ac449820316bd3c2e1d183a50c3218947768b5f15da20e446ccc131e150ea64c0892b111a221c42e88910c4a080e25f81cb0cd106be2d082af014a0dcc1a08e4504062c844e98a1914b22a542ee8d2d12ea25bc4bb8d3f114e230c6e68f6506220c3c5a48a791b062c0c2848d4f1aea2e3c47d83f101d206bc1a6834b03c620ec44581590c46067433241af875206bc44bc1a10cc90ea66ba80e91a9e0fc45c78509055e0ea413c834f02b2222c443887b1076224408486950396155446c866a87530ea44698897011e072c30f4f658bba3d7669689751172279c5964203855e02941b983411c8a080c7ae89b7147a2a1c74d8f6501163dc41878a6b1b062bd4284862f1ee61fca7b8c2af06e63dc43f9898112fe22e44538c49118a0b64696834d01ce14cc0d28a6b0aa6360c57a4f71855e0dcc0d4862f069a2bd446388b905b2039c6c18a6a9ecb3a6c54385a11ee2331c51e89b7055e0dcc7ba8f650fe13dd6157837304f60d2c46388b913ce2c527b8ce9b150e28f44db89fd0b420abc1b98f6d061e29ac6c18af50a123dc47b9c98112fe23ec62488c51a5a0d2c2f285e70e12078c132885f116209227b8c9fd136e28f41b987f1191e21740478863111a22c47b78d2d0bca179c6a2873d16293dbe157897512de22e447d88c3069a0d2c0f1870d0492018c0ff815901c20b727b6c2af06e63d8c6478f65930225fc45c8c49118a3c9476e8d2d069a17947b388871a893d8e157837310ba218c4468f631a5a17942f38d4517cb3b741328be511693d8e157897512de22e44618f6706993a367468b1c9ebb0abc1b985dd1a5a25bc4618bf5069a0d2c3f887f304f63bdc2ee8d2d12de2fd43f986250c4e1fc41b982af11860d2c13d834d12ee37344ba88b91a7e168462a8b8f1eba28844f0885d16be22340ac80e905ba14dc0ee8f4c9ebb34fc5c787f30c4a189c30c87f104f6330445c85a1055e3d8c1878f65143a27747ae4f6b81d20b727b2cb8f0b423d9479f8a351ebb21745af888d1eb93d966c189f49ec734fc5c787f30c4e18643f8827b198222e4157884b1e4a3b7416c81fb01ce3d8c79f8f649def189431385dd1a5a25d464886b315223bdc3da4f6983ba0812359c5a10d653d9e1578f2505b203840ac46b38bba34b44ba88b91a7e0abc1b98c550d660c445088a5116be322c5c78f5d82b203a4795c2dd0a6e31f60fd8f4c971f143c5c746b38bba34b44ba8d3f18aa25dc6e6896f17ea324445c82af06e61ed44258f251dba0b645088a5103f6038479842038682029472283a507463d741018a870d660c3c5358325162a1bdc7018ace8d672a1c157837318fa29ac07382d9116a22ec4268c0712f234b42f285e71e56142444d85390d662c52795c373055e0b6445d8c99064a28f44db8b150e7a20e444981cd1a0234443df4c7d950e28f44db89fd162a279c45a884d052e2fd44bc8d2d0bca179c39e8d4510c6360c57a8509134718b463e48bf898e153a45bc62d116e333a101c3a3074a0dcc2ee8d2d12ea25bc4bb8d3f1172229c5fa8dcd1346080c4f0899b14421ecc157887f10c62d7c45f831701ce34ec16e8f4d03fa2a22101c9e1133628841d183a5055e212c79282d901c2039c5fa8f2b03fa080c79849a39ece) (q (ReplayFast.packedGroup 6 0x278451082af06e6189c3128f3b12ea25bc45c88c317ea0b641a6834b0fe202ec7724f3b8c422a0c31286271e3a27844cd8a2106e634b42f08ee30f6a36b45484ee3855e257c4ae8ca1118a2fd4425834b0fe2099c79d470d855e0dcc1a08e451dc61c341868311061e359c3f9898112fe260c45c88a7118a37341a6834b189216841578373068239146968e1b0b92178413283f51f162f7c2c78f911d4a265c7d943f58b42272c5088a5114ea216c4208873111a3e241fa8afe9f13294c4e6851f1dda30e43238643076233da7bfc01b12b1359e3108f9319633e5c53a470d9dc6168415783731e3a21a438688af9e3a0abc1b98d2d0bc22f9465887f3130225fc4c18881117223146e68be110960b641a6834b03f602ec752883910b6217c4574cb19a5a197c31086190b920abc1b98cb11efe029c51a8eed1a5e2ec450e80db0206359c0984f7f9a5a197c31086270c320dcc5f285e11e3a0abc7c48841000a00ec01c89f5111a3bb40ac89dd069a04c444088c69e3b0abc1b98f1c915f3cdc47b887311623ed2434c5a1055e0dcc7bf870d92ea25bc44088b911862fd45f0884b1dba0b641a6834b19821fc43f981fb017609ec313815911162234439887b115e03b408582490e1a23ec43480091f3202a405381309eff168415783731a5a17845f28f7f1f5e1fcc4c0897f1306220445c88c51b9a2f8442582d9069a0d2c41c8d45108207ec05d8f3711ee22a443a8fb5811602340d2819d01da09243928669026201242764faf9a5a0dcc30c86210cbe3ebc658ccb1135e3bb44cb4faf898e3e243da8a109dc716841578373135628c44f88d7d1dc60c3c5328d8315be1884660898112fe22e44538c49118a34b470d834d0bc23ebc7d9cd451082216c443887507eb3ddc076815905ba06940fd85570aa60fd441d4f1d9c3625d44b788b911863c72771c9f1146226ac2d082af1dc63e8c7cc87f313023ec645c89e715c93e8e70d8b5d1c2d3e663128627055e0dcc7c4897512de22e44618bf505b20d341a587f101ba3b927c4c6250c4e0abc1b98d2d0bc22f9441c885f16be250c7c487f1130225fc45c88c51e6e0d327c4c2af06e61d4413d874b06961cfc46388b913cd2f961578be49dc728c44d582af06e63b8c3108cc1130225fc45c88a718923b7416c8d2d1c3602e42f08eb59d6a03b2771cf8914c935f651889ab0b422bb418887b5098f0abc1b9895f12ba312465088c517ea34b470d834d0fe617843138f3688cf06bc1a080a51c8a119c2638ca797ce2a4243cc9771b9a199230fc5e11dc5131e2d08f95061a0c4c5408a5d1f3e147c4f0899d14420e8c1d283a10fae0d04101897512de25dc4538bf51b9a1fbc7ad85c90bc2178c61c8a83018b031465384c70396155c2a788910a2a35f2062c3a3074a2174421889511f2072c334878b09da117c2ab854f018a3aba101ca8114ba3e7c28f89e1133a266c51082af06e634b470d85c90bc2080c3f78981130622e44538dcd18722a0c30f88711072099c7d9461f90f2224c5af81cb0c3d30e62bb8c388407386c52e8f9f13c226744cd8a2314421d0442c8a8d1f322a0c10188390e7a2a22101c87904062d7c45384c70213155c2a780c502113e7e30c86211dda2a0a7cac9e1133628841d183a5055e0dcc7ca87b512be25744b38c49194223145fa8c991a5a386c42582d90bc2099c06e887d107221046a2885f0fde2d7c44688a9128621643a481590e7e0d3c0fe82489f2b27844cd8a2106e61ed44af895d12ce31246508bf51b9a34b470d884b0bc2099c7d84467835e0d040528e451f2a3e7c233830f061a3e6e7c583a3074a0e8415783730fae0d045ef858f0b163e4450e899714c618847cd897512de25dc45c88a717ea37347ad85e10bc63ec47d181ff10e23ece16e80b901d93e6e3108997143a0e8c1d282af06e634b470d85e11f6620e410188b9114e3e6c65a8fa29f37217c4a1883916be188442c87491f361cfa7d9c73d14d9119e7ca830f061a29946c18adf0c4228c44d58f8b07460e941d082af06e61f5c1a0846712ea25bc4bb88b9114e2fd46e687ef1eb617842f18fb103fe0b7405c80ed10de21dc4318109098e155a05cc0b90a2a154a7d8c8391f1e2d7a233c621146226ac7c583a3074a34b470d85e11f5e20e443c889304062d7c0e588a708ce260c6e6861f8cd2187c25e85150212155a233ca3113561fbc42c84669f5f1cf45724fad854e1e6a7d5c74d16653ea63f78ccf0e822ccc3518fa78f261b4438d8285054e08a412d4f9f814a0d0472281af1f2a0c44576830f14ea3e5c5288a11061a0e8c1d283a1055e0dcc3eb8f711172229c7ce896f12ee2fd46e68f5b0b9217842f18f809f3b0d04722830d06220c3c5768f71114e22e453a8f9707460e941d082af06e634b470d85c90bc23e044938bf51f3a1fba7c0c30f062229d45288a1113962bb47cf858d15b23e8c43888391f023e960ff82dc9f47224c5af81cb1f43138c3344f9f86222bb428f830f14ea294450889cd13960c3461c8aff1f3e080439e82dd107221044498b5f10ea072c07685150c3d3e7e1888b289873045c1828c3906120b0c162854307f601127cec3411c8a0dcc69685e11c362bb47b888a7117229d47cb8a511422294c4e689cb07460e941d082af0e82216459d8f9915fe2ca47cdc2010e7a) (ReplayFast.packedGroup 6 0x3b4c02640619ace25f40304d6799223a9c7c28a7492fb18846218a7512fa2bfa621c3110f6a2e44792497d8a4a03a41b883a10c32045c2b4858114260c8c29281170ad216042b7817112560c1416182c50202050c0e2866b030a053c2e3840312a227bc4b184eb104a2722030c92b0c421f3c4be806100ce310c57f89f506223052621c5250c3223645088a75022e15a419185811885236618888d8988724ac1d186250c4e218c44881cb0cd6310c1888b4715b213ac4128b409887019c03087cf182a3d624bec3a30c421894313897d160226bc4fa882510c6310c57e4c8d89ca3b9a4bec97d005e00ac4e5853d06222ffc5f1497d87461894313897d064627744e9886318871394513c8911dcd25f64be8a11142a209437d8a0c92fb0e8c1d086250c4e18644c48863107222440e5866b09ca139c4be89d394ee2094539497d8a4a045c18285690ade16044be8adb1352390456b49b786ea09941a54989874a0e8c5af40a597ce029438548f18fe60e8c1d287db0cc621fc1ba84a316ed1c2e5558e8714f50fe62558500835f289c00c801d003625220a9c895033e072a052c0a5035e1c2c54a815315e2310c54a8e651eb9054e7328d2d12ee37344b788d712ea34fc5898a1913a62c8415783411c8a3d942858311061e23ec5a48a79191a16942d3815102aa054c1fc86650cc6072c25d889111e21a7c41a470b835e0d040528e450fae22bc186870b150e28844f08a850b9e18747cb8d2d07420e941d1897512de25dc69f88a717ea37344c48a81136e2a4475b8a5d0f7615d43328a83024e39fa4dbca87150a18744f08a21061a0c4c7ad49898c3a0c342858d3b1eb51c2e45781af068202947228311061e1c2c4db8b05163a29ac75b8c8d15c61fcc2ea8988936f0d047228f97161e29a47468c8d18263dd24c4c9891a591c2e457830f062206bc1578341014a39141d283a30e1627f44db8a3d160a2c745358eb7191a2b8c2ea850b1a5a25d44b788fb11ae2fd42d285a70fde13140aa8b5f1ea62c52385c8af061e0c4418681af06820294722870b1ace14c47cd4e8d9d6e29a26b3c8af061a0c4418780a5035e1c2c6b383a3074a0e841a08e450fae39c45088a511a5a25bc4bb8bf51b9a3d6a707c51d022e0c2418282c3058a3c1c4f7470b87460e941d083411c8a1f5c24d8c131a5a25d44b7897711ae2fd46e68e0f0c3a1fbc3858a3113e23d6a385c61d1a7e0e94157850b11f616942d384c50e160fe40a888f18a6a199433184a111e1383e4fc8a3914d23d6c646cd831ced304e2ee8e0e89370e8c1d282af15da2c3c7388a1114a2142c30e8d2d12ea25bc4bb88fb11ae2fd46e685a50b4e1fbc262870b07f20544421885d11e6225424081cb0936199a457c1af055e02941b983411c8a22bc5438a211336278454285cf0c3a3e5c69683a5074625d44b789771172229c64888d717ea373442582d90fde1ed4548832518262a0475b87bb14ba15d43328a83024639fa609c50b01c223ec2d281df191922be4578be71d1922be0d78341014a39146098f97136628e426387b5161e3e5c51c89f913663c7479885311f5e29a47cc87f312fe31244574faf9f2e3ebc4b78bf51982360c5794faf9f2e14c44574c1397ce304a74ccea510fe1994431817b1d31304e1d183a507420abc1b987d706822f3c2e78d2d12ea25bc4bb88b91922235c5fa8dcd17c2212c76e82d903f61ed45088a5118263e7e7d180dd1897187443f866316be20e441b849b0a2e1692609ca511422187453a83231eb52f3e5878c4b147227e44d98c131c4e2f3a798c2af06e63cc47cb89b313f228e457085dd1a5a25bc4618bf506961fc43f98c8f04f6189c7b14f978b9e18747bacd2d13121fca67cc5dd1a5a25d44b78c9117ea1ed467c87f29e633cc457085cf1a5a3ec44ba4f31855e0dcc2ee8d2d12ea25bc4bb88b911ae2fd46e68be110963c9476e82d903f60384798861d0a161fbc2d288fb098a1c2c1fc8f7500231204479806913ae00427bac49b0cc53cc607085dd1a5a25dc6e6896f17ea25d469f83a3074a27e451c8f309dcb3d445708aed194f173c4914c8d898a0fe45b04c4386220c3c6218b4881830694060815898873adc53c4923989634b20d7c1af152a119c5f38b489243069c79b44678dea2cb20d7c1af0b420d040528e4508ce2a1c5718921124628f44db89fd055e0dcc621897512de22e44618bf505b20d343f887f3191e05d405d8f7503523232621c2af06e634b42548be50bd205e40c0834d05b222e4463492195c62484491c311061e2c7475b8a6a92430e944918be7163917a62f488411241248e62583730dea28f44db82af1a5a389c463870d0302226660982d88e1b12a415783730bd2247c4918921110e01a476e82650e5e22d41a781590016003406386e91132226a233c1af0b420abc052837306823914233870d150228844cd8ee518861fcc4c0897f117231244628d2d1c360d341a585e104ca216c439889f194e3e461898f909f27006c4984f9184ca3e4c07682dd03ba3e427c9c00b01760b747c8c6bb0409310e186862115063e2c6218a909f170c4c7c4cf9f14b93b964cd8a21055e0dcc78e8ee50fe626044bf88b91892231442582d91a5a0d341a5826103ba02ec2f0885b10be210444f88b1111a08140ac87271e77022c1244ee59e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8c16d8ea5040207ec6b3885f0112333c3a78eff10d509de13b8dd28cbf0dc470a43d18396139433442778f9e1fbc3a087f307460e942d082af0bbe09dc5a389cb1422294453a8825168236143a4874716762d7c42e8b330d46322c787889512fa0dbc0ff81cb15fe142416a82dd01c2056475785531216231468a42d58f9e1fbc3a387f3074a22d445d8297113637342a7866907ee13ac47142778f9e1fcc1d183a507421fbc18888d91d4e257c4b38ca11b9a2f8c75282771316276450a8f7d13ba27d44128323141a30ac3a38a0484c717243e782af0c32189c312862105aa28844cd89e115222a0454185250b7e17040a78dff07a229741898d3901ce257c65088c505b20dbc787898904c61fc21e8c62115062674511861907a1098e1a8834d04c609ec7878b5e85ab188431286190b921f3c15782d5061e197c57789ab146227c45768adf11b23a9c292895f0b823284462814f135e20945758c9b0fe20d4437087410e8a08fc5738dbf15d1326e4c4887d895220e232fc30f0cbe039c43e80a714a204cc64d8ea690fb0c3c31086250c4e18642e485a10f9e0abc0c28b471396284457f85250b82053c43e87f1104a2d043a58b5f1e1e0dbc6698edc90fb061450889cb0bb6177c18786250f9e2624787836f1dba22d445d88c3193221f216ac6210c32172416a8a33135a29946a58ade87a3149408b856907a215ba16ac6210c32172474382d5143a28d429281170ad2160437f8a2c9d0f27345298a7515fe352e29281170b7e17042b4856f1bfe0f462c0840309a6284c22a81170646050c1e88c2a92fb294c4e683a1064630aa16ac6210c4a18642e485a106222364753895f19422f8c78782d5009a27744fa8525022e15a42c0897c85ab0e844c4898b13ba27d41918525022e16fc182856f05860b142018046830b18943138d6707460b52026c3111d4e257c6508be3009901862d087cf055e029403081850fe60e941d18d4b152628844cd89e115222a041898d3901ce20944af8967151e32846e68f2505b2198c1b784e49a971f3c3f983a3074a0c3c1208aef135628c44f88aed1a722364412895f12ce2bac6508dcd135e3d5a120c30f0f9e1fcc1d183a50fde0abc0738e7d1a962d1c4e58a11104a2d043a4898919163a1c1b781ff1dba3c1445a850f1e9a230c120834f00c60562743ca1113960c3c0738e7d024239ac4958d3f11723d3c0fd82da9a970c3c0738e7d0f9e34e46b389671b9a21fa0c2c5a10f9e0abc3138625030a28844cd89e115222a041898d3901ce257c5fd8ca10a7a3c9416c82db06de352c3f88f391511352e3128ef5131106160c28dd2935f0abc1b88d4a830b0c3c31286270b421f3c15780e71cfa06143f882d5168e272c508882516821d2c4d78d3f11722e3c76e8f2505b607ec20849af8f9e18642d0830f01ce39f416a89cb139a294c50888c70c422bfc29286270c4a2d7c7438741055e1d1c3a28b3316761a8c7468371135e0d2a746cb3316761a8c508830f01ce39f45af8c8b1256231c4e585a1055e13943358e8d1e9626bc1a84e8d9156322c157820103f609247a68f4f06a223fc0ac889b001a1a8216ac0e7061e189431387cf055e34e46b3895f010e328416a82da9cfb02b405480a70cd604cc440892a830b0e8c073830f0c4a189c1578d67168e272c5088989104a2d040c28d3f117234ec63e82da830b189431383a31ace2844423887b01ce0c3c3108e7d06e20724792818511763d2464c812c9cfb1f3c30c86270c4a0e8c6b389cb139a294c50889890c422bfc29288c71cfa3a1e157825f06de07fc5c48f050b823d340a78f469cfb272c41c87331651359e073830f055e34e446c895f12ce2fec6508c9917c60b6c0fd8f55007600e409740618f9e02940308a931442288c4ce89e115222a0452e8e7d0fe61fbc1d083a507461d041918825151e36143a48747151a218c54588910d4630ac6b38a831a7e229c2848b8f1d5e154a73eca5d0c3218845418525022e15a42c08e6594fe1be44128a8e944f0e841918f6080c302940308a271ba72bbc57688250df62baa513cdd314a2289c7524dd38f9e1fbc3a087f307460e941d08893168e27345298a1114ea0c8c4128b411b0a1d243a38b3b10c62ccc44886a31ace34fc4538b8f1d5e30ac7938afe9857149408b830506123694162822b13de39f42278c2a9acf0abc463892b0cca072c1b881731a2b0d3c4d7c23f0e35224e3e787f307460e9418888d918863a9c4af8967194237345f182770cca198c50a81cb104a224c50684e91071018615780a50c3218840308aef15da299456f83110a4a045c3da856912be259c2c08ca11b9a284c5648323104a2bac275866b038a050c06d82db04022b92030c7cf014a01843f889af015a02a45288cab8cd6289e6558ea680c301846b380ad0152374a118c23105b926be4d78c911d4e188457f8a750c32149408b856f168e209468a8b40935f1d0431086190f9e0abc46389af06e2310c1a5834d168e29d457f823f029e149408b85c10b8e15a42b785fb0806134c2c084551b7e125a4d7c5a1135e29d44cb89dd009926be49586210b42289c57f89af13ea0132513c6250c4e18642d08525022e15a42c0897d168e284456c882516821d2c2758863144d25f61888ea712be32845f1804d0dfe27b2026c3110f9e) (q (ReplayFast.packedGroup 6 0x17842f18c391506080c4ba8977114e373406244c797da01342638679194e2a1233cc9e1133628843e785a11f2a1fcc64786270f6a1f3c78e837312be312469685e11dc5131e02685ad0f9e131c1d48f971afa2b822d6c5dd12450ea63e78ee51ea20ea2263c04d0f9e16b430e85cd179e1ed44d98a39098d173629887cf07523c7429887cf075221a22d6c5310f9e1fcc1d48ca7179d0bfe3478b2885ab080459442638a5a0b143d840678ba2019a030c6650cc6067c0e584e91d5101360268981192201845498ea7168d0186052804d00c220945a08a1b152101864be89810622389a026c04d00c22c7a0ffc2c3012b1aac3d84061963a2a1c03080a480cf05442d3404d809a14c43e780a5012a1fcc3f783a10e82098c5488b47139627345298a1114a220945a08d850e8e2cec59986a305fe29d4191878b161e19e457f851110fa1f3c3f983a507461fbc3a4885d112a072c288898911da21c46c282af0b9a0b54033836f03fe0b74076800d02aa02e4240890b122a16b243ec2af0ba20dc40a885a70e36247411f88c9069d173628883a50746217444a89890f9e0f4441c892b1252173445389150b4e154c0aa8eae8f171a8c28f85f7185627643d882c5058621f44f542ff8f9e1fbc052882516821d1c5998d8516761a8c4e68a910e8214c43c589d9161e238c28e87b1058a0b0c17f89ea91c70c3c3e787ef16821d1c52889cb0fe60e941578aff0a2230545f181ff1dba3afc45a829711c5305615781c905aa26ba5f1caff0a2204843e787f3142229443f78b410e9226243a389cb07460e9441c85cd1cd624ac45388fb11c7153c1fb86fd11c52766351851f0bee1ec42df82c50586124c4f5478b8d462764328851d0f620b14161878b13d5098e1318a379e322a4a4ecc51f0d461ec416282c317ba27aa4e9cf3d05b5098e052826312fb209448fca8f11271bb4544487d9cae124c32c886b837a171217fc44f0ade0bfc36b478b889e1b3a272c4e51df919e62bb8e0e8bd708ac36b426384c6029224ec2250605098e37d86f5104a2c9a120c189019603f2099c7cf0fe60e8c1d282af06e2197c74c82d8812b01343e780a50c32187404a8a91168e2c3c4e68a530a3e17dc2df81330fe220945a087451676122c13141338c32187458785f71a4a053c3108aff14a2284431287cf131232c41878133055e0dbc76e88b511863d0a099c30f0bee147c5288a53139a272c09988bb193221ac07181c9025a34040818ad90ae615a2099c30f0bee294452989cd139626bc43540959e2e025418987b512be3284310861d009a0abc0528133150a2a0c24e85731cc904ce04a83130f6a257c30e804d014a04cc12088250df62c32120c8c50c321f3c15785f71a4a053c120413391b20c4c3da895f194226bc5f186210c4a189c30e8531014a04cc2f589f91312209441c8b0d0e662c1a2f5c313135e2f8c157878b093904ce18987b512ce3264054805d014e19e409981310bd6037448f887702151e2e2fb851f14961884312878b13ea28dc4c4886b90721264131478b8ae61bec37f882515ad127628f85f70a8a036c6bc82d8812b188430c804d0f16025430e861910d6188430c8f89093a28747768a34893b188430c849d06223a9c4af8ca10cbe2f8c46288d90c321724692814f0c4a1f3c1578c9b0481197e157865e812b187430c80a5012a21ae73b8eed14d102563108619012a1e2e53b8eed1601025628f86790c3217dc69285bf029e025233cc0ad015232ac51040958c42186404a8a831dda297204ac6210c32025424ec9dd1dda27d204ac3111d4e257c6508be312ce373446288d90f9e0abc04a82419af20d3204ac6210c4a189c30c87cf0746262442e88951156292c1578825048232341b8884b05b20d3c0fd80db0492152438084ad16fa0254131c3990fcd09064e98eed15f90136052804d163e2a1c0308b1c830b045c6188eea80c3209437d8b1a809b1f3c15780a500c201343f987ef074a0e8c0c28a93144227845428a911502142c2e58825151e36143a4898911da098c1898d94830b1f3c3f983a3074a1fbc0c2830f04822bbc4d58a3113e22bb45708d39104a23644af896715d632846e68749135e262441c84e50b9a198a120c7cf0fe60d141208b0f0bbe176c43541859ba61f3c3f981850b96177c2ed89b313f228e458783111d4e324460a41858f9e1fcc1d183a50fde0abc0c28b47161e28445288825168236143a4898904ef23b4131c50b1d2e24ac4948d3f11f6245429a85a507e2127424041859d4e224c4b38dcd1d49013630e86270c4a26cc4fc8a39150a2c445708b0f030a23647538c43009a259c1d189891b9a21747878895104a072c58684e50cd501863e780a50b42018413187f30fde0e941d18277152628844cd89e115222a042ef8825151e1d245af8c8b1e1e19e41898d39172221f233ccd85151a1f3c3f7874715161a8c51087f307460e944f0874910ba22544ce8a230e820e8452e81cb064630ac54185090f161b3c334842f0cf121f61b782af0f6a212c7b3895f04c223141a742778f9e1fcc1d183a50fde09dc187897d15de26ac51889f115da34e446c882512be2bac6508749135e21f45af497d8f9e1fbc2ef85db10d62d1c4128787168121ae073830f0f9e1fcc1d183a50fde0abc69c88d912be259c5fd8ca11b9a) (ReplayFast.packedGroup 6 0x80e3988b1480c7018c02680a5105609dc099ca8f0e622a22031c277009a0294101806310561f3c7cb8373026608c430c86270c4a18841e885dd1a5a25bc5fa87f110e2175c455c2af12de230c1a5827b069a25d445c89d3011e21745af88b1111a3dbc2878f4d02b207ec7b543d1826608c431086190f9e3e5c1e842318f9e1fcc4bf8c491a5a17746ec41338f9e3e5c1b982af04621fcc09985dd017213965ae8d2c82670c3c09987cf055e3e8c7cb89ab13e23e62118c30f02660abc7d18373130225fc45c8c49118a274c05c8bb91dba34b41a6834b15d607ec2f0872510be3cdc4588f3a81730c3c69840639056018c30c861d0c4202e411883d10bae1394438c9f913ba3cfc4fa45d79472287479f8a3489cb186430e8621098e0abc1b98d2d12ea22e469f86251312139439c82af1a5a0dcc1d280e90c4a0e8c42e889512ea22e44e989771b9a3232263ca73098e2c32272c9d31e550f467c38ae0846317747c38c1281730dcc157830f026602e44f885dd01ce34b40b9cb5d05b104ce51885dd01ce39f205cc7cf055e0c3c7d1861d06e602e4696897512de22e446189d317720b6476e897c81731f3c157830f1f4618942f085dd1356274457540638bae0c9409983d112ee37345e783d112ee373449187cf12de2fd43f78975114e22e41d183a502e6018c1d48e99074217746098a33135a2bac53287490e8e26245738871185603b405c8ade82e70f444bb8dcd12461f3c4b78bf50fde0abc1b989751172274c461892102e61394074823089cb1f3c15783731172274c1d183a51f1e377433241738f9e1fbc15789d307460e945758d850e92262442e88ab112a13940b987890ccd24862f1892082670f444bb8dcd124625bc5fa897511723b740998bcf93e2277450685dd178637e44f6492394621774491413386e60abc45c82d913a604cc3e787ef07460e9474c89218bc2177476a874915d50f461d183a50f9e34b470d85e10bba26ac51889f115d61ce476a88410e9222543f789831b9a0f422ebc3a3074a0dcc3e782af061e3e8c490897512de25dc45c88c311ae2fd46e689d317720b6476e87ef03f6039c06e8a3113e22bac6c2874913123b5478985d7189524863e782af061e3e8c1d183731a5a17842ee85cf135628c44f88aeb0e4a1ce476a885f0e9222c43f7898112fe22e446288e3977224844714a278a3a147c73b4a0f8a26153a4ecc73114d9274e015802d05b9274639c8ed492fb07ec7c14923815a02a4333491d9a5a23a66da866282f7173c696417380c60abc0bd817305ba238e1a781fb049123265e1887290fb1cc452048738e622b42435c731164521a62c787bc8f171cc45004679864a311213bc04d014a09dc4108a9284ef01340528203104209dc5774345865623a213bc9cf142a1f3c15783451622187428585cb1df2172c30e882b1686295450a8276868b20ac5a183450cf229dc2e683f48d6714242a74679930222e4157830f01ce274a1a2c3450c422c042928621160218644158b4307ea15fc595856708921b6459a434590562d0c3e787f30fde36141d083250e821d1c59e8b350d460fd452b89d10d9e1b442218447045208ac4b18f1f058a046418242778f9e0abc3f987ef1b0a0e941d183450e9209dc5af45cd8b2e0cac3de44c79e7e2bf224dc8d7124d0fd637e8ada87530abc1b78fa484070294026882b064a283a032c86b0b7d01363e7804d00ca2a4458e8203061a0c3c1d48aed07ea2c3c24d8f9687eb2c742ee8d2d12ee37344b78bf5118625d445c8d3f06e61f3c15783f50fe61fc41a6834b191e189c13d86b287eb29d45288a1113962c743e782af074a0e8c7ac8e9910fe0b7429b8c7d13110ea60328a91009a080c1878b1d06e632c41d48e711a5a25d44b7897711722fd426343a980ca2a440268203163a0c3c6588531061a0dcc3e782af075226044bf88b9114e31244628d2d1c3617242f085cd136e0fd41a645cd80ca01345488203075225fc6248b1d0a623e721d4c065152201341018b1d061e32c41b983a91a5a25d44bb88b9098f37343e787f307460e9450882af1d320b5416e43a980ca01345488203061e172458e85e30bc21f3c65887f307460e941d0853106e60abc7ce8f7112ee22e44538dcd1f01080e58e8a9106e61f3c15784c707522bb467c85dd1a5a25bc4618bf5069a0d2c3f882030fe5131e5288a1113962c7454883730f9e0abc2e68b0f1ce218747cb8d2d074a0e8c4ba896f12ee22e446b8bf51b9a2ee416c8edd03f63e7c74c40c5906e2622032ce9b014a01343eb88310f0a0dcc3e782af098e0c441898a2113c229740628a810bba34b44ba896f12ee22e44618bf51b9a019430e8a85144e1fc41a6834b040709ec77b40c5898e0c4c18889e11442029402687d710621e141b98f8b018a2a142e78d2d12ea25bc4bb88b911862fd433c40c58a620c444cd8a2106260c341b987cf055e03144c0897f117231244628d2d1c36178410189b7069a0d2c42d8873113e3e42101c5310f9e0e841d283a3040503161888f8b06262784510830d0f0a0dcc0628d2d12ea25bc4bb88b9118619e66e680658f9e1fcc1d183a5055e21fc33186651d32262443182dd113a224447a81cb00c601940b984ed069e1bcc7b440c58f9e1fcc1d183a507421fbc28f853114ba27844ce8a210b92))) (q (ReplayFast.packedGroup 6 0x154c047c3ff0f69017e1fa82af014a197435087b30262023c1e88c470b2a161c2bd85910182265c187805e81830abc1b982430f9e06a418789dd14ca299c53181cd0c5e18a406041a9855e0dcc12187cf10e207341f8897512de22e44618bf501720d343f889dd14ce06a431488aa87e30dcc1578d2d07e217542f285e7116a02e44ee8a670c5e237a1f8cd2d0bce1f3c39c85e510be22c41b987250baa0abc4618bf51b6a0d2c3a5800704910f46047813106e60abc32e8c470b2a161c2c8824308660c3c53289dd132e07341f8898912ea34fc45c83d10e723cac39b8dbe88670abc1b982430f66017c43881cd086622ec4268c9912f20fc401d803913ba039c097443387460e941b982af01723c945dc82d91dba27740fd80e114760fc46648410839b18b437e8d10811f04c450689c7149a073462385950b0e29cc575830f06e61f3c157843312ea25bc45c88c317ea2ee416c8edd06960d343f88c8f03f603840d4827b108e023c41d88b11e5d10ce1b987cf055e34b42f285e717ca217c41c894308661cfc4f388b511862fd41a5834d0fe2323c0d4827b16bd10ce3e782af075222e479482d901c23dea1d4c7cf118e26046ca41cd949a271c506813106e61f3c157865d074a0e8c62385950b0e15ec2c88a7315d62bf456b80b901ce18b460188bb10c625d464c88911a5a34042f381cc82630dcc3e782af188e16542c3857b0b221e1c12181310fe626044bf88b9114e312446289d31a5a1ce41a5834d0e6e1c940bc8841111a0ea41878a6514ce17546bc43a9855e0dcc4e9817910be22c442d8bb905b207ec05d82490116021c79b883b0baa168c56f89d1159104c61578373048604c418789dd132e2994533843314c504c6157837304861ecc32e873100be04c44ba896f11722fd457280b913ba0ea45334243815228745188caf145904c6098887080bf00ac014805f17c23c2c4cb41319a5a175439c82430e6e0e9442085d7112a00ec01c89dd13ea07347938131110a244a438c6fd15911e1e1b982af14e62bac57e8ad70172039c28488b511760a5c603854f08ba14e22ebcd2d0f9e1ce439282430e6e0e8c51d85d70e9221c44c287ee84871f3c32f88b517ea1e1c3f740c1818225bc4558c1a818314241b987cf055e34b439c85e70bca1cc4392884110b620e44468b5f0e9626044bf88a711f623141a5834d04860564060800d0aaa10d44474dbf81d23b52657c0e7017232bc68048df86e61f3c1578f6d1e6e237c3a54db586e61f3c15788c317ea0d343a58c8f03523d8a6cac34b0e0a1fc2386c95f189234b43e784a919420c4432f88c50dea0e941d18ed50c563d7c3864d7981823c9a219c509075226044bf88a71892153c21983f08753175c28487cf0fde36143a3874907520fc407089751d5e2432618c3a3074a0c443e788d91d4e310c7af85d51d151c2e2e48d2c8d430fd43858c3087e30f4469643a993120dcc3e782af07520b740fd8201147634b44ba8d3f11f614ec1f886a09477179c2f28ed48e171bec503414783b20c8c0a343f5814a1c2c1fa8a3b1525342e29c8b7f980e23f251dc81f1af11f8e2848a8087eb1c2c0528b7f0fc62d0c1fa8c46936b147c2f6854487eb16441fa47e3905a186432e8c470af61f8c68589b11a2d1f8e62385910b0e165441686190c5228ec3f1830f133226d23f1cd950fc622ec6038db51332345a6dacd17135a26a4284829981ce0a624dacd0314d11f8e6ca87e304020db442547e39a2e1f8c2f889b49b2b26f468b4c0380921424073830f055e34fc44088b911f614e409782db135e3b7420a83f1020a3de25bfc70b055e02945bf8b2b0402311c2ca85870af6164453b8aef1602300c56d4b7f9afa20b41578b7f130222e46da8d951a2d36d645c82af137a080462385950b0e26644d6830f1b212dfe41687cf055e1fcc5bf8d17135226f41008bdf0b2a161c2bd8999135a26c4601c30f01ce105c6014d9580d6035c2ca8587143e28cc76480b89afb20b46b3c59117bd1c2e3858a931ace02926bcc99d1446345a6b3c99d144626323a5c7cf07461d2c3f84d4b84022902669c1d906460f9251dc0b1016a28ec2f8868681af334c05880b501ae1a2a698c6011a2b14742a24c8d83b2323267cc5f10fbd334e05880b50d1132ae01f803b0aa91c2e618870b014a1bec52989cd1319329e03488f886e30abc1b88f6a99370db41f24c3198622d02646c57d1aa530c637a8b2696cf15e45b3470b968e1bec5a140a5814a1c2c4158c309917178c1bb87da893b0b0c24e441d883a236c42d4c3188ce30c44f9c9f3155131f649580930c3e3512515c8a71a7e28ac7934c4b9302260c69f88a71b9a35d47658f269863119c0528aad1042119c55580a5155a29ec41286fb15511c2e233870a9857150c60ac3fd095a109a491c5c104821522233c0a5009a119c4914be3968a2f3e3988b2c88cf2a542338b49165a1cc44158b448d3b1a7439f487990f234b25aecdcd0ccd2746218854e924701340528b4b1042248a4bec85310b5248e0268e9e9243142c29a48778862283a084c877106a10c408442778a3a15cc2a1404d814a0134415827691c7080c58d41e383c63e32438c85f11620dcc15788e28baf1f3c45a884d17ea25e43f78d2d0e920f462f285e713a109de02680a500c62084118cb1b163e) (q (ReplayFast.packedGroup 6 0xbcc4a189ad18a231b60738345133131464de82ad0062005c00a8013006a0b6c100899d067608f41548bd698873c2c16d42f385e630c64168be697ef0cac4cc42f385e62f960098015002e2f945a6cc8312c5215e3e789a486bb142442b43538e460092179c9b106a627544dc8013002a005c5f2896306ba2fdc15687af0f5a30c42fb8d7f0b1624944d487cd0a2226f4621890b122e1a3c34889c112aa2d34229876d05e61b42621cd350a9e27042178b4c986326b4284830d0b920ab400b801500260cac49b89bd057225246008329040224c24cac2b913410d4e16089b117ee004c00a801717ca258c1a988090f5e01c403a83b5100213744ca87770146192c3078d7f0b16114c3dc8b4d8f5a0bcc36949958026005400b8be512c620244d88bf706a61ebc0388075132a192c3078d7f0b161ee44e4c017002a004c1948d05126126564d880170026005449a8bf717ca258c1a98e5110120ed440084dd134a26e41ae82ad006e00c403a80a30ca61da43b985f70a0627144d687d30d2e14245ba843508de254217dc2fb0dad0d4e404897b10060a541a98775078e028a1a9c353134a25ec4dc835d0b920ab43d78071002e005403a8013126a2654492860f0a221f546bf858b135210d469a88a712562f0c4e4875b138a1a5c5ba43539012200c1a987e086bb1ebc00b801500261864310861b13aa2494404897b10060a544ca83c306ba30c4051499592f6202440182950f5e2654039807100ea0f1c0518b4d1863135c2e34c1b875e20544014c038ed22ffe1e2880097ef005c00a801313a2258c5f2c9bd064a005400980170f7220ac5ebc73100492e4620c841316dd28ee44d896e93a7071433249d190421f7a4c2c76d1b8525e626a85c492b700cc01881cf0226050a4a1c7af0aea35fa489c5711a290e7607c82e887370e6c1ce807c91b3142c76748c389fe11ca455c3fb08ad223e1b2826f06d51c4e3898ab88f0f28fc00d801912b51c363518bf68cb71a5415889168c770c7c181460586e6175416c8bff0a6d0fd640d863a87e31a94353895484c3088c19482388213037415982d881af20bc18787cf055e13fc08480e701ae080416d88b5117621345fa8c0712d21fcc30c86810b923a9c29b8b470a1617c458740d7905e035c5948b2b137a09847534109821222aa130c95d17ea1fcc3f886190e821a043c38796821313fc417830f0f9e09841fa810907e10fd61b6884b04020fd2130c8b5109a2fd44b487f31d4e18645a386010d0104261308f1080af042409980a5105e015c32d8b290c0a250c2c986f715b1181632d8b2906e61f3c15789130c0a223a32dc65d0dea3a9c46c89bb140229043868c31122510c600d801d0085015e09980a5068204243eb8431105e035c1d0865b00ae250a32dc109026602944bc865a912307640a6462b83320e7a2ebc62b199d10c6084837302661f3c15780a51186175c218830f039a2ca4447882f0c0b13fc4484431874218141d183a507421f3c75389850b2610c24c2c95f189234b42ea82af06e632844e989dd143a3d7a2ebc8c302120e8409980a512f2175c37a86048baf20bc2eb497986e61f3c1578341061e073405c89cb1422294459488b5109a223c4178bf512f213fc6968e5b0b9217942f3873d0d023b5430c8fa88c0b20bc30244318dfe20bc21848c3814a244c461494394ea1bd453649139156161444748df8eb21b42461c133014a20bc1d0865b0bae1bd4302465b814a04cc08483a11156196c447c88f15b21bdc594488f8dea3bba32dc65b111e17244ba8d2c91572bb437a8ae4911f0c3c79a465b89fe20bc3e786810d1618640e9865b116a2fd43f787410f21196e30c830f02420dcc3e782af13ce0b6406d89b50a96151421087ab0a0e1474291865b18ba24cc26e84d51b4a1c645918ecd164918166698a748863334c531424389f233320fdc56b09b23342084c133014a042406241df882e2caa084c82917cd031609982af014a090c0ef836d0212285452a89cf168e0c44753895f12ba328414b82d705b207ec06d888f15de07340708a770b2615f40ec832314262b6c58081430a12040c79385550c5a10c4062410982121812448c0b9116a224428486f715fe15e456c4891913634843c8460594a627344118d168213208c1b683a5055e0c4475388d90dea257c4ae8ca1052e2f8416b82d903f6181462180e701c228044de8a41148629b41cb83990b2615f40ec8607093213f45688af70d0e351430c81088c0b31b430086050be20cd44d6839883bf077c78a488f8b0a1bfc56d4787854e181a1ffc62915ed090e09987cf055e02941ff8243139a294c5a3882303be0db41cc860509fa1a04345861907ae07643cb8a750e82314405c424387420abc1a0831104860db40e6878714ae29dc417805783b20c8c1f48273073e06640ca868b029a13fc02b4787855e0c441b681cd0dea208c06b89bd14da0e5c3c381d90c0e21c627e868a8f0f0e64018803313320764191814c8baf334c53642438dea090a219c50b0b4d0ffe09983ff139a294c5a38d2315d90fd61fa8b2a87ff02941ff8aef146626b44c643ff8266029478c83f590462f5a1f8c26116550f46153879684c3208c67042439656077e41187e082670fd402f8132839b039c69c8b9105b106a60ee8261049104c60ef82048183) (ReplayFast.packedGroup 6 0x31d44b9838506c60c0c0dc828b006637a41f283e1104a0aac03ac02504461b6449a4037804e0ed46e78b4d03820c12019c0170026005449b8ca117f626f466989491352018c01985850af226b44d8811f0a12039c63a8539134a0abc3e786b705b500ce41380170026005449b8cd3129226a40318027006600dc03a83050206047c69889ad01ce26540964075904e0054009801719a625244de83ab0762269405182af0f9e13d434086010be201d201bc619006e0e841d588570fe500de01380370062004c1828303023e159431c846d014619d4448c28507d101c64d4895b169a22440384b4d804e0ed46e7880f060620041498b4c80e326e400a8013002e334c01389d500e20c1408181171362374c79189251afe25aa1fac3b507e936f61498dbc9ba714446e94be586060c1c1d9811e935326a45f289cc935326a437989bc97e71d345f94dd38c52154a688c4f90f2132960818ca493831f3431487f2933b202c40144678a22186c2a9407193aa0eac4d287cf137200540098017129201c42334063802a004c00b830d138227344e2894900c627546888937061e30fc4ce4d11861a009c1da8303102a256c61f880105e300541788e8a969b137405149998bba353a031c7eb002a004c00b830d138227344e28949169a24c418789991a2226e4031892f1ba626f46df86f713512d364e089cd061a26f400b80150026391c01287311699391e18689c8938b009c72349c1861a26f401880350db62704636899d044608e2038c95b004e01c400b801500260e841da83ab076227540b580a30fe633043f8861d12da249408b8c61060e2714111874d126922462c988909d5f1a6434d883a9d5316fc74dc4dd0e31068e3b88649100d06860d081a30fe53a66191811718e93a5e08b857d193d3a36148822c9d170a4c1164e879032362a73ec5d50f8e1f6a735c50b0baa14da732c8090fc1396e2ee8d2c9c4f095c1b54e19913e0812178c77505e1385612b83c106d5383e40f8cf89bff0a3c1b5412d825a0714342454181ce150469e4dd39c72258a688c5951a2136fe19e8017002a004c2cb8bd70f7f20ac3df4db58e9e218a6cac8250fc101d64d68013002e0054492850b01ce01c403a860f132a23fc483889b109a1ac635882da9aff00dc0198d798bee348628f85489a2f18743e687f30b4e0e840a783648d6f1adc48b4cc5904a3312688c33d112300cc018889091971c9401248978a163442311c623112d0df642088cb06f93456027812e9a23039c3024d0591362572680c38506c5334e0138033006a0e541764cd186fe0d8a636c6f513792fde14482aa94971f3c1d28e18932b005c00a80130b9217c4492850b0a6d264e41387e09317060c0bf8d7486af0d5c12d42f38c6a200a178c77701450b8610f83b10611009e00b80150026009c01282f312b21bb44de4027802e0054009802705c220944b142e1804e0b8441789b885c30b84636830d17ed0b8617882e113aa1f0c4af8c490fb60b044d28373132922be12b871a85e31ebc00b8015002617242ee8a4b12d50b8640c802797ee005c00a801305e6256401389d505c21d8449a86db13790b861788800804f2fdc1868017002a004c1798959055a1ebc4c9898b004e22bc1708a4b135a33444b187b512be25745fd8ca1137a34044ce832d0672252449b873d01ce385c16d8cd303fa17947a04d01937a005c00a801305e6338637a895899a70c344c9898b002e00540138013065a0ce44a489370e7a039c6a282db03fa3c0c44d86b70a7133463ef82e185c222be00b801500261f0c3e7896318b624ba170c5c9002e00540098bf7061a0ab4636895f12ba22bc4d689bd05c2258c39389550d5e14244b68017002a004c17989590f5a1b6c37989c112a233363ac8cb88d5f2fec357891699930b6c628c6bf0a790b8600b801500260bcc4ac8bf7061a31b44ae88af135a0ab43f0836d05c225241918c50995f13b40e4866a98db005c00a801305e61ed44ac48af802e00540098bf718da258c3008017002a004c3f5830d0fc2316c17089a512920c844574c6d97ea1ebc6bf85c9002e005400982f312b22fdc18687b512be259c6488c491b9a1f6c13489bd0e4e1cec4aa8caf199231b43f74cc991ae2fd43d78d7f0b921eb44c9898b004e1d043f682810e3211dc66489b90cca21fc04981a116ed33262e48017002a004c2b885ed1362249428885a4995f1ebc6bf8017002a004c3f98c6d98da15c42f689b10c522492636c9bd0f5e35fc00b801500260bcc4ac89b90c4225b42b986f313512726018803513912fde00b801500260bcc4ac8031006a26f437a8bf698a3073449b4bf7933a2726154823c85e70bcc4ca49438af622ee4168ca285eb1a4c34a883485e7004c00a801705ea258c41087b905e61edc2bf89c88ce70cfc3dd42f585e6250c4d682cb002e005400989bd05ea0c343de87b90afe160c2bd89a9126e26e420b80e70bba14f4160882b1a7e2694012897513ed0bd64de82f3128626b401b8031117615fc23a87b70f7a0bd40738bf685eb0bcc4a189ad055a1ebc00b801500260ca4498820105b622e44ba82c105ea26942b48d2d0ce632ba45dc9bd05e6250c4d689a9082e314445d8c0718da34144ce83290f7a15ec29e8caf8bba26e2636c2f3128631b44d64b6f8e7a1a4c34a8b6e98a3)))) (q (q (ReplayFast.packedGroup 6 0x182466c37b1199015e117805680bf1fac02f4605855e1812099c2cb026526de3e489b6809b1fac0264897855e225a6eec0a91bb939ce2908e729de326fc7784c8b8f92322a4dec51d1379019e3ea80669dd31f447744f1f89ba395a2ebc7cd0bad39763538e5c97d71aac5f54ee38ed61a82170c32105c1078e13281e292b70a2c7a2435789a63b8a0f9c1f306ad07a60f4895a87e31a8c1f84f1d88e2133423a4f198e622cc278bc06b0036006400e89349e2b3aec59e4f1399d23c4200ac0d100293c460358019003a006c4d44f0b9522088c5994cad80d632b24dcc01b13713c1e5778b4b1e462c02782c885120d1f961c287e4980317746004eff8f3a1fba521c2b906320ed4181406b80d6290a77ec31f05d13ade16387b09b8718742e786629b7f18846c24c7b85820efc1814bb78aae2f546604b818572045c18e830694b7045c1918dba81fb007c07e4a578572269475f801f19a5294e3128c7a949f189466742eb81f20ccc1754a47865a0b9a51fc58f14670cfc3de4a2f902a3ada511c4031b8516be0818466828b07a4107406d84360c0a035c06d14ae16bc527806b028a296a2d7c06d17010cd600f833480db01ac0368a5a866b079c4d240b3876a346a058c0db06da0ba2057c3850fcd01ae0358a53016602bc37a86db0b5d01ae19a80b100d628bc62986f714450cd60358a2f0dba291a05ac02101f901ae0358a330b1602d419a8dbe920720845ef4335905630dc5db40b580d628cc2c587b701632084481406b80d6291c5f4890280d702c40358a56816302d419a8a3f0e621774527882b064a1f0c05980b107d20fac1d0836d05fb2e5c3f840b5816a02cc3a0874705fa293a77cc6251f413bde10782e68c770ae431d490394ae1cc44814ef583ce083a773c2c11bd53b9611e823b03ce0842771c40308a93b7628886291a693b4e3f981ab0aa53b362f387da9d5b179420a85349b770c147568308911322242d24d438d5e106a19acdbb066a350c5274db98a561ec245fc3211b4d132626488be93470a5c5fa89a296a714b45a94335866a36e26ddc33514ae20bc6dd4335904e0cd2764c4930b7d0cd63ef85f106693afe17580c91349335618981cd01ce3352746c1c70cc93a2e203845480db01b45d04e5382d20da20a2c8190289391e3d683210609329e65384ec9c8323dc276406b80d627426dfca4f0f6e1cc44108a569b7b05a42e24145816a02cc39381449b3710042134d8d874230ba6bfc7410da934c61d087f29a4703e42a248ab88e622ac23a4d038756339c0c48b6899cf0c64174438b87160aec1b14ce18a6e0b3c3da4cd3860e3a341824c73804203fa636c387071201f2626c7db0e6e0ddc6a24c399236260a42ec51d0aea150a28cc5170a3105d648a87cd0b4a10cc3f984c5034e02ec0ba828110ba211c5af888d10763d4c0ab82b5122d2f963ef860717130e343f04b8384421b42466c37306f20e9c4668d4489c7187c331866509c605f45bb4b4d901e287e3bb8bfe941f20944f7c2a90f3527ae27f882f0d15275603489450e7d25e628f89791a4924de50f801b003a006449b44e989d2176c27a49cd8f5e2f924e4c2eb019e26921cdc3ed141d004e009839a8863004c21849c5802631324dec013187122ce00988b29373004c78f40998026026204bc013012d010e00980429363004c4f7409b8026026a022c013008926b60098e52808f004c02349a9802627aa305c0130c15181e0098606934b004c6cd49a18026348a4cac0131a050e660098398931b004c720498b80262e2203ec01300f925660cc818d06cd23563e686290fdd0f564c5802507aa25244ac43d587aa23543048013104236321eac7df07aa1f9a1abc26f06ad252600987ad008a011c370894887ab004c1e683d513dd262e00988d51a45256e136825a8d6f004c35b49498da624d2457c013008a010c18c8ce68327064c0ed4857872a365235bc7410e8e27ac49a46a18d461b5a300c013131913d6310866285bf13fc23742db8a1214e4100846d08260b6c16f82b3131620ec134885a89cb0c841d58e3688db07f415882da85e30ed4096c3210611035e4168c72818b13945dc40a38d461dbc45740278ed6200200bc80b100100560dc811e802726f40138017002a004c192832112b21bd44984075886a01ce288861b0a9d01c6323856880c711542b74035823a0c2a019c37b01c60b7a018c62d199d009e0138033006a27541da8305060600c40318801100607041784063937a005c00a801310322f5a01ac031006626f400b801500262f5c00b8015002600d449840379b7a08b201ac9bd006626a400b8015002600d46df8c6d12b100d601989a9137a005c00a8013126e00d44978c750206338400b8015002627143df89490b1616442bf89ad137226c42ee8f23170634f201ac0331352018c00b8015002600d44e689c50f7e25242c585910afe0abc1b989ad137226c42ee8540806b00cc4de80630f6a257c65089e7138a2682019c9a900c626f400b80150026258c6698949006e275464189590f6a257c4ae8ca117ea0a5c038893700662694157803112621a840528201018a035c16d858501ce26b2018c9bd0062005c00a8013006a08e44e480748067005c00a8013190625644de8063006e27543da895d17ea0a5c03889671932257c01380730756) (q (ReplayFast.packedGroup 6 0x11bc255840a9cdf08247b84ced89fe33b26c5c76b100d349e10682ee8ff70544761477b9a4e11ba1eac2c505860f5201ac7fb0c9e19346c587fd0ff200d43bd87ad1e2100d6327864d1cde08ac01a87ad0586417436b403584560c2c01a85651cb939be162801904563e826c5c7fb0c9a193c6c5811b058a00641e28fc69b17362c3fd864f0eee1d843b58e6f204e41623fdd00f0ff633c2807c01f207e403c1e283c72051403e81f82c5100e1b347d047fb8ff6201c7ce905b1b4a41742b7900f0f5e011418547fb878a0f1c3fd902720523f3404d86a520d20c0436b5075910e055a839c11706460c2200bc769002d3e562b98f94a0e3087c185506f843e0c22836c44316a9419e19390669bef37dc572506b8e4a2ab2834c01d0896403a833c3c720cb044c18450639fd62bf2830cb0720bf3bcc585505d889e011a82dc11d20254166499835312a900d601a830b1f42404c80f9051008500d61e38034a0af3c943695055823a0ecc185503988a20ecc1d89038a0a71cc45a55051889e1b5a827c321200541361d58364a097088c1909044a0932f6c823c11b203d411679b88bea0870e643f0503da07a2d12336c66d0fbd255e00c801d12ad410626e81c3052a006a81ed03d167d40fe08d85290add40f63918b2ca0770ecc65682b906320ec42188306a073006c81450378ede1db421850358ec61d942185033913e216a818c727164540be3b08819100940b62498fb4a0570ae418d8da69197232c4aa5029889e114400c8046a04f08a4353801b0eea2f2a4b6c01d0032006c4b65025845622cc2b743938726076a811c7311669408615c831b1e95407e35386a5008540764d280ff203701dc10750198e4e2b5280bca770e4e29c280ac6d104563c4a7f6c4cd08a52bee7f68afaa0271dd43bb8430a023284c0a5500f9cde149c2b7500d996a199a805c50916e9402614282aa83eb1c7438c81f504b536d63a88db4a00f0c8c63a50059b1e20043b38430a007088c18345ab8baa16aa1c8c393072201f2800c50b0b9630727fecffd0b813ffe28f8d251ffb16fc0b0848b00f93fee3d587189ff320ac61b4ff7871a38727fac58b1fe70ca43de4ff1939a086c02245b58b1616d27f6c72515f93f961e28f9c938b20844e24fd984120b9a758c6d11d621b4a7ebc51d1fca2c047f68afd1fae2be43d58fd90da21d647f7cafb0e4e2bda7f6c51d1fca3fae580873115ed095612a801a9fd3182c3f34fe7901e27127f2c51d13422bf43768af69fc71ddc4004fe18776006a7efc383070201f27eec38f071a01f27edc47916ed208e3988b0080d7208c0354fd98a3a3f5c57c85230a4225b410e8a830dea2bda7ebc51d1fab1b6c57b4d2b87560c0a647c7f1191e34aa7e9c24f06c52fc62d089ff17e12f965f28a890dd22c8a5f2c6db0dea2a2a035c06b17c9271603589c4916701ac459401b80d6006a00cc06b00310076035801c9cdf01ac737460b80d6182a303c06b0c0d268603589a0932b01ac4ca460180d618021ccc06b07312636035898c931701ac4c54bad80d62eb2029c06b00a501560358054974f01ac5d3407d80d601f27e8c26906f934162848d050f693f3e3b184470da93f3603589b90032007400d80470da93f2e03585f90bea01f27e4c27504213dfe035801d1efd33de03586490c9633da7e3c8011e4a0c2a7e2cbed138131b60358c6c9f871a9435389309f8301ac237846b0b2e014a7c9c06b003a3e4a79bc06b060e1b4c79b86d0831b06347ac4e21838638827dfc07b04213ef603585ff0c0601f27ddcfb916961f1c5894fb98f861f345884fb796861f0c5a24fb58e3e1c64147825a9f6701ac00d8019003a24ba7d8c7190e3a1aac146825a802701ac2fd80130fc13ebe0cb82e89f5301ac41089949f4b0cec3df4fa38046123c12e4fa182360c2a7cfc021023d3e763bb88069eb306e47ac4f9b84a21c6a7ccc6db15493e5e14387949f2b11142b34f6b95523dac5514f91905e37927c7c1d90d113e363928aa69f171d9c3ff4f8987720edc0d74f87854e0faa7c2c06b0f261e4415384fd0c0e0e643f44ca78e7613b220cc5dd0c422e8c28487c3130225fc4c18d3f114e31246e68d4f1aea153c3ed84f5083205fc21c873d194d132e19f8e2487f3132c1fc4f83814a2a5a7c0c1c306093df633a87969ef3087c68d4f75945619927b8c21d04713dbe11586d09edb245c4bf87f69ed71cc45564f6997ea235c3f987ef0b4a0a042628d2a9ecf0c941814f658922124c2294f638e4e2a9a7b0c4af092d3d7e2e385bf031a05aa7aec0770c2d3d6e560873115753d66068816a9eaf01ac4018f370ffd3d5636e86d915ad3d4e3988aa8886301ac00c84309827304c57185d516093d4626584ab0a053d3e69385c70b7e063425a86169e97087c1814f4986523d1e1b581ed04593d16146871a9e8707047924f3d878a3cf27a0c64d1e7f1dc43ff4f3d8ee6200279dc06b0036007400c89629e7311c423984b108553cde0df8ba69e6b10342384f3195ee1cc457e4f2f80a208f2795c05104753c9614989b89e2b04742b449b980d626e2501cf1516551dee035864f1cde006c00c804500860c2a02bc2cb00ad017e117805e8c0b142c30241cd86260732099c7eb02650136165804c8ef30b1450146118ef202843bd460d8c1a01e430840619d4a) (ReplayFast.packedGroup 6 0x4136160904ca37b3f2c6924f8b8c923e2a279c4f30f2d2e265c487de9fc30ef47f04e538592394a3c0c49308161c6426d8780a3773f2c2a451b98a5617042df8161090e01f28dbc16916a6223c1b285c71f9643f40cc84af0c2d2d8e5b1809a87b31a041ec86829eff00647bf51b58a5614b404b4e059e8a381287ec5ef21f946ce2be8f8ea3630d5c2b74063803a10c403151af89221d7438c51ad911e3f2a8d5c48d00393d7603d8f5ca353268c77851a789f20f428d2c52b003a059c2e351a386420fa28d0c7af0b6e223a8cfcae309d62b2258cc81b19e1086658c8b14840f0864103519d808e010c2b6519b84de1c7a062ca8f16862c9c5608aa914e6080418780c4a3333f7c1b3482390462bf28cbc28f05161b5a6f5c2b91bd5453e195914ea32b41f458cc7271631291e1068a46a32718cc31b801ca0334064568516fa2de2c628c8c2a906420f828c7ca9b04022a028c6c5091a69462e393907aa31314ac0328ea9217b44dc00e4d8f9022363a7b1d0bd12c51c5e7b18aa28b771eb42dd87169bdf0b1c6f7518786b61c7a8bac2c722e9461688587eea21f1da440c910ea237010c022911aa307059c1b5518185921ec28bfc6a3169d45f626c84dd0dad45ee113801aa2f30b1c871c0990136025c8715177a2c22baa7e9c07d07023f4a8bac25906d5431686283f0a2e70aec1bf839ca2e30bb40a082e6a2df1774574516d82ce18dc2e1516b97d6026c3c0c719226e1e028a7d14f023d39260508e4884b7096c38e51698a3e445c2a2516784560c0a8b2c09f2145213e89b8ea9109d2bee2848afa9a8f0c946a34c1790d62cc20f5c2b9063e305c3d881eb13bd458e89c8ae6a27f44fc58051619686177458d5139a2722cd24c8c7af0b8a01944c842f390260bca8afce450fb5457619083e2a2b7044c21843d587aa1ec209bc303026e0c2a8acc9b908620c22523c391148d455e5608133155145560688042a2a72b1455c85dd1565453e0e0914ea2a342045a4514f8372170a799cf3315e13aa62488ea89d37124474d514d8572291a8a5c273073d45267928308a28f0d2c8a2c1a702b109261a7834d04f2092288ec7c92239450e55a913f1a5926c65f0899e83170c844d841878316061a85dc7af1cbe42ea8a0cea5147944fe57a85dd15bd44f67888e5d135144ee0648042a273177458b51378e320a3c38f51358e3a028412d4e758ee639d2899d12722631dcc897c255013144b65808aef155a31ac53b4207840e07da895c7db0f923d6a894cac11a5a2aa2893cf3b17af006c5eb5125841a0b9a891c6310a7d448626b8b7ca23f074c4f5511d86e60d3a88dc30d0611095635582550e3544662b587b102361aac02151178b7e444c2e251158eb63a1a112c3050606010c1128430a22706f48514c9f8ae2327a888cc15084e12d42df510f85421e5a886c6490c9639a2885d10b0e8e1d14597510b96621d3459c51098bee280a883c2510e3d4416322909a86bf0d7c2e34b899712262a881c5b10e3213743c05101952a2abc05c8a78a1ff2b245718bc315d543f62f9807ca1f72bbc2848b00a1f30c6c60b50f795b62cd43718b42a1330ae484c50f595662bc40998a9a932b203c4ca50f39eb62b1286cc2b921b143c60df81bb012e0b1406c50ef80363cec00c8bd6a1db0e441744d65852a3592875c2230dad39a679d801d0036006473450e992fe38ea86ac52521a9439e0dd80970a5a1702872c07b1f6936f62968dbca1b7436c5a550e38efe3c4286fd0df158943865628b4b21bf04cc55649979c3e265a465c8cb12c543760528ac6a1b72cfc3928b44a1b30c644ef50d790562f7a86ac643003a00644d650d38ad214fc218811b0896011a868c3290f75433e3488abea06340c459750cd87f6114a865c0190049432629690c797ae258a862c3531265430e15c8ceaa18314ac296809aa17f00647348f3aa17b1c9c49950a38196428a72ace55158a1f4c59e50bb8a5614b404c50b987820f0c00d50b1a10a42c285bce450f9e2b1285ac7f30fe242243a3908a9e8b0a547a250b397c62d2a858d093169542be5a590ad8e622d12855c82f0f2d42a602690a7958a429655d8727157d428685080a51eb5428e0c4816aa13f427c55450a1814a2b1266ec2af19b9427e55286e3153138265748e0915d504060a4814b031e040284ecaeb0a122bf284dc5250acd42661c8909786320b9a84acab50a122aca83dd07b15c9424e3e187cb16790e76197839ca1232cec5948727168d3eae7d58b3aa11f2c943a68b229c9b39345a5508d96962c043108b1ea0fb41f457b508b962e188457c5089968a2bf43108b1aa10f2cc421a8ad6973f2e7c59286971645420e8418b02a10b1f0c3e28b3ea1072c844cc8af0a1032bfc3108b1ca0ff1a9c3d8507d8c422c5283dc5dd16290cce17382ed066603fa83ccae515d21c8c5754f8d955a3e345544a039416280a83bcb3d0e462caa834cb29126b2d043988b46871f0e3c03e46b78d6e1d1c3a283f11269416e15d8240a0b31c9479d4bd797ae24ca814c1bf03720daa813c5f91a5d403e03c807b073d3e3e4178f8e9d9314ac76449578036255a438c82f10e13e8625884b50d1517f614e85f187620fa21f3c98b072e17f42f889730756059c1f183e70646076a7b8c51f12f22df42e248998a92036c44c4ec3883e))) (q (ReplayFast.packedGroup 6 0x434a7bec01d21dd017e165805e8cef19dc7be4b63a1822d8a873c1c321cd30ce3e68c328b571f1c2d54d378b9634da7c2c82f1f0948163b99204a4671904919511d855e4472891c571224533763e48cdc9adf1a9c6b74f958a3a3e522fec3210bf9051e2be81469a070ae468148b3845622ca911c819244542ee3d590baa1870c648614fa381423e8a85bc7eb216d28ee15785dd0f9228ec6964f2f86723cba932c68f1659495605d824880c33ea403052538f3638b42805243a3da22d2745c7ff10063e2c3b48e8aa3ff47fc900c6eb0dc62a3a8ffcad70dca29fa8d8c82d187545be58d9177211249945394d618a2a358262ac7390bba188462a8c8b2401426e8b1809114dd30c6392916e8123024469644cb8b2e132a339c5950ce5018661880609f5f20b45c64f5b8dee2a0a33ec2a9047608f40f38fc90cfa0faa030d16100c13a2e292857f00c606ec0df91b10b8d01860c48061063e0ca492940618312018411849a586620cec8504061831247e40c480611399131e5a58b01211a47fa030c18900c226940c4854d2142168474584c70e621b8c5684e8b8a4a15fc2b48567213604742228441076243ba4d2cbe306ba37e46f185dd1eb6499c41187310c422aa4539912910f228ac4ba40618312269403089cda4862caa4d2c1890f7a15fc50189a5057249524d2c5250caa1ef42bf81891eba40b486382bf0f623a2c257861707223eba030c1891c8a2f8c6f189cd24ce208c39880610c42271c52689a50572106485a918507423b2432a83050b82034486352678bba44d457b8a6d20fa4996625849480c30ae44e689a503123d747ad8be31bc6391441187310c42271c5268419216a46141d080610caa40b4182913b031a12bc87649cd83122f8c6fc835c934b0ae4296852b139a48fc4d24189864a2f4207fc0cb031203fa931c5831465139e2738b76a4c31a3c20b9258a47b48f455d525f89661e6a92ec6eb1511496e0528abca4b32dfc29a525785ce033407f44c795d62c9c56b9177098e2aa4894841701ce25d469f853ca4ab3b2429285bf0f620d5c355856f207e010a929d25121c23d6c9278bcea4a3455c5a2524f8e6249360998aa2a4972d0c3a38b4aa26b2c9c3a38b2c9d171aac292818d0ade3a2c26d9134a493147c2f685870a85432e00d90caa48f44ec4ef5245882e2b72921c6d91685484600c9210a2c320546784de780c2282a1aecde715a22c9c5728b1520f641f41ae8af69bcf1fac4118de70e62458456b9089174549063928b249ff71c9c59c4061866207ac296852b218e018452b81e713990186295852d05720cc40908d99044a12447fd89bb164e2b9458a907b20fa2bdc3a38495130225fc4c188a7189237347918739191601827fdc8231bce1cc44e38a4d1636106424a87411ff52e362ca8b8ca47f079c02248bd886a22f291ecab515662ac455c915324791f8e3f18a82844b0ae481d822483d70cc432a82b903d61ec466986a9227548f63108ba2a477423c596418d8b7e06342e35221876e488291cc3c5100d05ae04f8021091a05ac2e3514d823a10c23eec98b0fba453291bc4db09ae102c04d5235813e02743be5233903635c2918cec91eba40b25b9c26d16e548be8a18a9ca45b1dc4718522b865a082417750ed865a43b2905c3b7241548a615183e097af007400c8bd6a44f0ed440352259016355a911c769076e2012910c3c71efd487e1e18097236f14b48db521d895e171a90dc1af06e63eca8e1c7c9238548666928d210376428a90bc3c7078a3e2c7bf51ed8fa647b290ac81919e140161609004a4270c444f35005877e40147e3521180360074499520da41a2b428d6c5b32359483e8b78b3ca41b2c8c572918d15ed482e1e38f3aa413075c343520786720fa2902ce590131480e28f85c1214615228c4c6a9092646228ddc0772375276e29589daa403018479351ff8a123b1242ac85511b933e64138cf8a3fb2a5c1898a609d8b1f3c7218ec4a3f705a404d4e438f9e390a7f8c5251fe1426e84d844106421de403690c69fe314ac2968ff083ef09640fb51f99662408e8118b22831f063c0c882e8a3ef11dc25b51f5817e03b28f9cc4922bd47c61bf904c9a47163469151ef858e0da2790c1c31e410a361468364a3db0abc44d51eb91fe34f27bec2a10ebe3df23c3c01d0f0d47a600f80fea10342045d18afe9be31f2c6f851e78642479603687790315478e55c82af1541478605680a90cd533161d0839906423312036c2c300d911fe7ef847ea39f1cf48e74d5d8a7a14d40748d5ca3bf0e1c8a6c20d2299477604d8496a35f1aac8d7825584aa006a816c0230d5240b212ac75f04a9476e4178c28a3b3122c5f543e793160a9c1f351d782ce223c8de51d58d522f721afc35f0e3939663558e58a36f0b248db4d7380d220e447c8b5f09da35ca7ffcfcb1ffd474e7ef83ab058211fa7c9c0191f250e3e23f8ff7071d47466678ed50fe5473e6458ed49e3723d4276447f86ca0d8c0b0847e8e271f3c3894caf91ea32ba766c31905721114220903b0ef208924edc6a913b511fe128807c86f70dec766414584da05121f9cf1b07e610ec23f88ed11c147364178ced83b233b28e5d03b060947260798d20a38f179c2f28d44a38b043c02151bb8a3e03ec8dd51c386e60abc1a551c186220c5452f51bf9fbe) (q (ReplayFast.packedGroup 6 0x1cc47d48aac8dd72a8c55287bf0dba2a621aec7c90f9e2d2a17fc35d0dd62d2456182ff155645443e78aff15da14245998b290f3a2d1c4c6839521862d0406d87470fde260469f8d5f0a6d1e7657f85090f9e22dc58e8a1114a2272c2ee8731210210643f78a4b0fe61d5443188f50f3a24a465384f48f3b2fec6248e85239d1bae1ae8b2908b6265449a445b9032116c7c58cf7244249c222dc819242e200a1aec2ff06ba3ea40c491f886bb1bac7d4818921e63ea422d8189139a3ea48318fa900c22f8c1ae879d1bf6379a3cecca51f5208c45f187c9057201847258e490662499c39889c7149a45bc20c910b216a0e8463481c108623afc26a81e90e391d26415879088b70184324864b102a0cc41da863b08b64562375c0610c322a5c54e8aa10dd62aa43a48aaf0f9e1d1c3f7898112fe260c6248dcd1f52229c69f8a9b155a31542ee8f748e93018454b86eb1552192432588151f1206bc4008773154e3ea483546eb9c1219243259273035d1af64c088a71e4519de162811e88b70a4c40042ff8d7a18640488aed15fe2ccc561850905fe18dc31986351efe2d243e7845b0d2e2cec33b8b410e8e04cc3f782e11302040c4864677905e0a843af879288b72bfc5998635169218dc3198f7f0a12186422d91791681116e2848e431216463456c882f08b50bfe0488b3305fe024486a43db864e41ba048c6bd01220f6c33b8abd0d1e2aea33bc6350c6618dc30c8fa90dd62cd460b8f17105a0a8419283b1173e19dc1f446eb9f521e94165868f108a499437587490d1e1e8c3ce8af7164e20cc56847499f5e01541658b2b15ee2b445368373231a242c65080b90cfa2a22375c82d0b221efc868813287b71af404886350c6618641ed87a915ce2be42848abd166e1f3c15788fd180e1bac7d787bf14de2b4c635841716451bae55e8373166e1f3c157889b12de390c4bf8a45137e28145988ec522be0dec39c87f309521d2476a43db8d7a024431a86330c6e18641ed8ac71f522acc7d98ab5216e35f4558843520160ab419283b10606087c3758a7c87b7024470782af0d7a024431a86330c6e1864165884507b62c045a585090f9e23f4488918d1afa2b6a3dfcfaf0f7d0f6e16586370c6618d430c884507b61f2441686191f5e298419d87c10ce2164402a8c6512da0a741f48cad04753196157850916ea10d4843917915b929863e48373055e0b2c0998f3318ca44021edc7c9059621141578faf07b62bdc3df850911fa244490647bf8b2213fc7d2805311550f6e16583db12da131c56580550cfa3d6a1edc7c9055e142436e889b122e25bc4bf8d2d06f61cf42e485e507b62b7451689a713da47421edc82d0b2213fc4f583db0f7d21169378aef1bc62b94150882d108a29840ec833d0be1298602a8cfb0cfb0cec33e8fa4908b0a846e8875f1bed131e414845b89fe321a048c6bd098e3ea40488af915ce2c5c55e87a30c320b2c89c8b35108a496c84d891d1a5a37ec4ba8ad31a7e229c4cc845b0a9d2116324864b102a298478b40918d1e3ea455d8dcb1c1a1e7430c809116062bf45808747108a450a048cdcb0d1e383416580a51bc618640488dfb1c1538361658e099c120292705cb2b20f648341b98e0b22bd3826415833b055238bc32c81c31c190246595907b012229b26e5c6490c962054347921114c30edc4008773173d131e2638af915ce2af458b92790f533ea459a44c78d7a18641658a610f52131c55a8b0315fa1f3c3a387ef12fe31249178fa91601131e53084c71f5243ca263cdcb0f52298430c8fa90a12131c93c8b1b22f22c82263d24b098d372e5308ca59f52378a3d4c64b0c9229843d48ac11f6620541db88010ee63ea455f872515891ea653086490c9632943d4884d867a30f23d4c64b0c9218647d482af102a1ea457a8b01227e25b45338373076e039c6968879100225d40e2828911723af41f447a9855e205428487a91e76482c4008f250ee6395448b890b1e4e0c946e547a98a120abc1b987c9122e1ea4485884d1e4e040c93c8a6b0f0e02e41708a86994b205493783b710021dcc7d48e0894c3263430c9277156a2b1484a8ab31572454c93e8ac71c8a3294530927b2479329669d88ff17ea0a5c44d832519823c9c1568ca4a4fb192432592731f6549ee19e85970f7d49de165927719f149e62848a3a99f320ac67c52778c92192c93ad273064a0ed48ac5273876e49ca937c019003a49ba939c81124e31da44004dfb8b2e01447368659038206dc6fd49518032007400d8950a4df006c4b5526b84e61e5a67ccc53014933b6289843716e91af60308b3305fe1af21edc3db0f351af60308b2924d601845618cf9055e2ccc5a387c906e641a45768aff0a12226c45a88ff105e1b7456c8ced14ea039c63586bd05b949b62c981d10d0949ae0308b3305fe018486acaed21aa2b0a934c0e90bbe14da86acb1d15fe14245998a3b168e43544ca8b4922a245e63a38ec4a1ab2c7457f850914762d1c4c68b4082eb142c0ba48598ea22162850c7eb2141313639c8c4ca16b1fac85a4ea5859245e2681c64721a916ae28585aa87130e2468148f19d4a23c20bac02b02e90b6e63882da9ae73a946b94f698f9a3da2271cea509c531363e48c4c8cfb20bc33e40578fd6015a45bc439116d089618c8224a2f31eb48bc50d38a3a) (ReplayFast.packedGroup 6 0x20843f2409180c20244292838b071a46dc7a78213085a38ac268442d80c20244292838d236e084c7a7838b085a134675b8f5d21c6417420584af0c2e25648cb825c885b46dc292890d0146101600e801b18a90e360308091071614942fd8fdd071a11442b3856f0afe1014109842c871b17ec2928ee70d463724109438b8a4a2d4c5a782138d4a1a9c62a409180c2084c04887ad0d4a1a9c04d8169236e2d4c447898a8123084c050809f00c20e2c2238f1309a20e3404891b70a0a008c71e8d0f1f8114168608f4f16c50246048838d84260184050809f07163c4c3b6844716a638341c6438b842601841c58e2b140610b60308e2b0142027c2fd898b085a46843d882c705923a9491b844d235614121c5c2131c1a37fc03082130716280a706c0a1013e14ac8d585be9bff084c2148dff1fda134c7064dff84262d4c030838b071b3a941c6809a9a0f2b746838a94871b08a46b78da50606135c8a7438b96a61db47648e590135084e0308213236e3dd410991b700c2415c1c5838d20d6110c75290e30f62089c2db8dff0efd0e368db890d0146007400d804707190e2e1098a03236e018448680a3003a0e2a835c6d30d9e0a4c3bf50578426280c8db8061121a3b241c680471e8f39643b7801a871b415c89e438b88a644f43b791268427018410986a306b217ec6e48f7486b301845a98f748427024410942538e8a2ba2109d06b00c22d4c1ac8f470f5e14ac87182270efe094c85d8363071a0e2c10942278da2089c0f691831f9941ae7c480609e8f1ec42df85c11e8e3a921acc3590f5e0e3c24587e7230e170a1acc7b106b21f9a7c4c3291c6d3dd635386a521893d5e5728af7165a41f43594f478806059c745c6d31e4a1b3a704c4d709a61b3a179c6d109b61b4a048c091131501ae22980450da50186031806b0c6a01841df82f28ce720a4339406b80c601ac5c6c57b188d01ae0318d7d00d51bae4ec8a76850b07c45014091a3422d3a035c0630f66024403186eb105201ac15d837f06620ba41d5837f16d20f940ec80fe80d70eac375806300d62e34050809d1f5e0a1267eccfd1c122b42142c325050a31d48db811e971b1bac03188290cfa0b041928b8d18ea0c0c00a8f468cfb20a433e867300a9382692e8b229b7300541b54b8996562b6c4c6c6f715250bf63e182fc8f3b43f48dc425396a6094c12591b901311bae03187b3131a024604880610c6618dc3ce86ea931b018c4c686330c6e0a164168c4707560c9433883e9194a0a148ac4b7b802a1702530c055047927664ec8a72941343f47fe498d80c607c450182c100c607c43d28a090f5614b44c68e09092245aa4c6c52d218e1eac4c6917494130b043d28095218e05a48db85c7092238224c6c5bd22d5243617f8167236e45d404b42ff813a027c48641f1903e2e22031c2ff0a4a07c4322806100c615fc8828569088a3d5c4048811131a2824218406385fe07c4322806310223a2c3db435f875e200a031c2ff03e219140308a6106be0bfc0f8864500c229844c6852500c628264488a02931b027c5bd83c3131a48d21afc35f140527de1508792934b27dc894478190e62b5a0f8c18911060bfc0f880610c8e190c7d48a091ff226943c04b7781ce0b72504cfa905fe07c403086470c860c943c0882b0c22360c50482a1076236e2504c9511f261bdc90847819efa0ec43bc849d218e1aa43c049c3938628245248b769c1f26ec5008a4116ed315602380430add184619d8bd083e30eac3088e3905820c9417f8edf194a1de42928b4f03e2372c11687a5050a0a2c1b58de907d220ac501461185fe0c9463a811d07561de4652852518aa383c03689b90316123422585c70b7e05847d48617096612d426f89db0c2220ac4f74de7822e0cac6f38ede9ec30a7c7adc21f04753d4e59a86dd16550a3614683689a071f6c8c5920e812b0b1c04a4c558652383c68183291c1e31527a5ca710e4e29b2281c47308e212c42814f49978232b46344ebda3fe2cc454586fd15a539562e38f610b81315632186470ac626e462a45058b7e137c2fd85049a07190c323801b1a05383e16083bb1e9538363f384b71fb9382e3348cb31be138261dd83bd1ef909d613a821298ef045c63b4e0584ea38126fdc57f21a1379e65683069b97010c02283069b730fa41f188238322076a17fc18905fe2bdc7d4882282e705cc3ed4d9396fe34ea17fc18905fd3606596913509290bfe17f88839f52280a17fc7b305fe360440a835f1122220a6c0cfa91bc627343d982ff1f5208c41a083ab05820c9463a847f020612645f185dd0f861884791890b114e2fec624892b1302024c63887db2282199424a8cc11fa2068414088cc939b273459a4c87892243042e24883990e01ba427c50911051e062958493109e1e0489b91031e9d357e8608b4e99f70ac46c9406f937210c40374ca7911e0972652c2c10605215602788550835321e32583c3100531960e4866498ab0b046c04a6190122e22519cf531559224644882c902d238524c6c16722ea0274325890d243d24d62cb8a32921b124c8d248918ee6095c90286a909261c821afc649034612443b88bab21820d7a422c81d17111efe16083051e920c2a3d4c7ef0e8239623d2c6a91b711e76198882d188e0ae481d83030ce222448ac46eb80c218cc55186eb1552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2244246876b0d46147c6908b93222e0334249809903de1b42448c64b0c9222442464e53857e0ba2201c4d308063952719c3391c65226618988989ca32d0c5548373158137b62018e50894b129425086629b7b2cf43488b2a88b72aa43768aa287f7014c237406b81aa0fec22d806b01aa0fec5998ad90dc62d026cdcb350dc22d0a62fc77109222eac62f49238a3e248a6c3cd61122d2db62fb8b6c99db1dcc91c47758d3233b21fdc775222a2eb41fd4d71a28a0d3a1fdc06b16620fec8114891912201ba3fcc31d06091dd63ba8b190ff12eb637086e715ad1fe63fc85f50bee3f2c5d68a02854b0a94106823c993f13846aa4bad90320a9c92947f98ff21dd490a48cb8db61b9c56847f98a3e1dd42df8c9f00d61dd428f85bf0b822eb41fd88cb240648d43fc48cb875e2d4c0b081672356232c163801b09063f4a64fd121244d2eb63ba83fb2446280a3bac48d244a0354848848d00d6192c32483551e2e1b9c4a843558ed220644fb40d187ca452c1f4406b80d603443228d7881a301ac24687611bda0f1c0358355091a1d846f687750bea034428f8bad1f9a14047cb4bad8c8a0284228903f1ae11dd6246835500d61d846f686450a3e16fc60a921886ab01ac322877481a3191428f8c9f1846448c06881b908a2113c5d680471ca642e46f6406b80d60d546bcc76b1b161a8c7188fe513530ee478843558c92192c4d4806b0d461dac745845300420d525eec6f915a124163778b28900f1bb4595406b80d625c424647f9a432201a3cec80d1aad123650183fb901e355a035c06b244a192432589a91cba0e3640c8a1e80d74424324864b135201ac35283fb0c9619247e68019004a0e344aa43fb8c9201ac35284530eee0a12035c64b0c9201ac28f8bdd1d162d8c1fd91171af2280a1c6c6490c961fe4246406b80d61a8c3b58891044e38c46c583c31e21089e324864b1e2101ae28f806b044e1e748888c15071a4692113c06b0c92192c7598227219a3a2c3528d9b1b7a02647e687f90fbe4432035c06b0ee91ff61528794871b1a941c647758f3a2e6c1df82c10eea475c037429b839e2412035c0d50a3e1924325863500d61d846c38fcd0ffa0a6c69085430b3a0b0411581368b671bcc37a8a7e85373f2c2fa829b0a021e52035c06b1406203c3f2406b875e192432582271f9617d42d991ad23321eb4164824b194e01aa72ecca7217d394e0c684971caa01e47ac4bdd8c92192c5ee4d9b8bea366c7454e0984421b526c3cd871f9937fe40887b89bf31d845d24dc9858641fa6b8cf5f23563a948ee4ca78c92192c00e4c5f8a3e19243b884911c62171c35491fa866f163c19b87bc98bb19243258f7c9837305438e448d9aae416206ac81501aa192467840d5891a03543d68ca7102a00641db88011e4a3d9a246cca7102a147c62e864918361ffc26b8f5e81ab205465380d51ae23cf400d86491e7d035628f8815194e12343d880d518be35c66ab8d711405317e79e80190c92317a246cca70a3e3174324809b091a306c7af4c5d945e329c40a9161076a0c94322880118ba45226b8cca7102a3e2c93a4d5f876a0c946dd4d1d902a2f9a653c8150c9635c25c1c76f17052f762298e8a972f088c194904496c738242018e8a8eff40744ef43f1808e011404c842d0daa1a8c3bf409181220fc43258c1a87e3024403083f11022363c7c58a098ec23f324d4c0230036114c3bb8e5c908b0cdc6fc42278d4e0b1c00d90b90eee089a1e0c3c11fc51e761e08f9c871b1dd422686ce81230624048428584561b52048c06101221a8c441409181220e3441582850c6e191c5a787af0f6e1ee4710833d07a63f7c6fa85988ac3027404b82c905fd134668e801a850b01841c6882b01220d6474582850cb215845ef428586b2134400d8284871b02441f8816703860e348ba91b5169d14163e18b970fdd0fc6030838d1f52028c7158f7c871b38e4501435989b2137436742ff994e0daa142c6372326006421641f185160a3c368409180c2024414282ff03e21a8c35386a50f5614141c683f085ff018414286a306b10a16048806105fe0a14282c8290ec63442142c06101220bfc282828484a7094c57545058eda38c217fc09100c20bfc41485050f3a008c68e801b02ce395429287b70b22114c6b6479d80c22d8c5a7450590521d643868f9b14121e7429287b70b22114a17fc2ff06b30a1404842ff80c2024417f81f11fc224347a342ff812207c417f852b21910bfe030809103e20bfc1ac80a300310d661aa876f1ef90d565ee89a885ff0bfc8c0809681230184048884506b21eac35386a30a0a05a45a9838d0b8e3d74050848306a90e360b48dc916a50d6603083591bfe08a4179435980c202445b18dff0ec6382436785c7089a47ea048c06106b2028404887ab0d4a1a9c351809b02d22d4c2e384af1c723d741aac61704ba0664729409186b20e340488061140612443b68baa812302441c68061058e1ec41ac8ea51abe0d542db87e69abf357c2e14ea589ae134c6b74d5f858e17ec4c58fdd049e0da21c6cd5f06b301846ff87ab0d460e341ac81691b9348746e44dff812201841d6895896c714ac296842c92b33a2c6568ba70da102460c480908a0b1a9435383f19ec60fc2268c2a10eca1e4a216c045008e1b4a1c6cf7500c10e2e4108c528427) (q (ReplayFast.packedGroup 6 0x2c748a885dd109d33be67789609a431b6c5734cef97ba1424677890b17f614dc8b185dd19ef1b6c5954cef9eae1acc36d8621166d22ae11a88aa98ff11c463f813f01de07542c98597021a0ce40288d2104763cbc0f38ccb05ca0a944188d6298ff043419c8dfd185e0ae41e582e883ab043419c80f503aa37f2455c3b305350a9619c8051054a01f419c8051055213ec795846f083e0112238c10d067201440a48cef19ee38cc07781cf1b8e39d463f8ee31af211c46bc8e75021a38cc0e780510672052407c8221003a3ce2238c8ab08e2140c25882a500f935e60868e3300a20ce40a480ef1cea073c63f8d79008d3b8e2b68441233939d673a8cf700a2111c23984ef00fa3b0e10682a31e5d39d67f9810d00a20ce40a480ef16a20ce402882a909ee08ec797847303ce10fc0224dc780a239b46e34e25962237b658387311619371e0288339021a38cc0e78c7f19de194c6bc8dc698ff082463f801a9b8f014419c810d029203bc0228b808ca7194c03586589af30b8400e4d2389661f9a67bc33901ea0f7e0ea8e24866704e46e385368273142c2848af2826b082415e839506650436089810d0672014409a8d23027210c421f810f19ed04e619c80511af104d6086833900a203bc07a813507be44ec09c8471087e10c46bcc29d1eb50f7e0118cf6827344ec20f839100fa0a8c6bc410d867201442cb85930b1a16041ef8e6f0272027c773836d072a0dfc1c88e75021904e6028833907be088409c8431088e37b41c88d1f05de08d436987ad21d937b61ef80511cea3b8a110c221053a08ea086c103021a025c80f84431d8611bc29584fb1bd93b9e09c83df06720144737813b05de349c218810d037e025c80f83e1088608d43694ee3888e3ade277846e9ceb0f7c19c80511cde107c8e24ded9bda39a65958b430dda2d1a6f6cded12ea229c7348731161a2c6c2338afc9cd32c1c58a846715ed37b6609912a87bf165c5a8813b067201441548f2f1af20e4410481390b2e043c021841f16a2014427d83df08dd371e60985cb162135e611d830107c1349e050809d053a08ec65683e09a470ce40288e2508e611c40ea84b109970e44693807c87bf0ce402883df04760ae46cc810f043e10c421f8cf687bf348c1ef84cb1a41348e6bb8d2185522d4267bc0430412086c11c4cab8eda280a653c10d18bf073c6fe4c259b4e088c79b4b73872a30925b5c7ad21d527ee5b9902c932b129420e497195e24914596489991322bb24aac9fb0f251dde00e90ca8c97056412446498e5a1cbc42d4635803a006400d895480d701ac31a8b18871f1ddc3ff40d5839e481a037c247069501ae03780d500d60184324864b1c560e3a324c06f0c9201ac4b88060921b059c72a4405881a14f20d1c019080901be03789950c9224340d18b6b0f5648b25b5c4910ee201ac5b58f5d1f6131360ac81dd069d26a639c91c7189924364ca864b01aa0e3c1da8dc716a10e3e6c5876b0d4626a2037c9950c9603541c783bf03462434037438f932a192c06a83bf0582068c7fb838f00de262c24581670b8526564ca80d519e220645a84995932a25c606a8971140531760ac834e97bb2c5c36d8b14975b1a9c4ef4b8384da09723fcc2b902261fe25b2c8931682286e1038b269127286c4498a9093c71dec5a08905964e1bcc56b477b8ef6241456c48999e122b623e9cae316ca2c523bdc6ed17b9192e06a922301aa26546768a028c9303546e746459ea21dea1aac7d30d222dd206ac64b0c92035400d8ca70032011c1aa806b00c20d4e90889b91dc62554504835286ab192c32480d50036329c00c878700d649bc67b89951e7601bc7d98225076a06bc88d85ac81ab0d54322806b01aa0182448c03b12591e763518b828c8b0d543b98e870c8a2d42246c5dd0a12257c4ae896719222fec14b8dcd012635d43598f271956198c33284bd091919161aa80d58d461dcc06a438d833e24b21aac06b06aa018440a8a1e86ab0d545a88b4d071a280a246c19f02463772234c8cb15a611963798b22880711a43ca43fba33e2baa066cbad15a61be4598406b819a4454035424d89ee1e42066c0cd242a01aa113c4030b8d059636d8d3914d90336325864900d64894734835500d5032e19380511ec101ae066863500d6308c2c28165019626d20b2c48d019a18d43ce851f0bda2dac76481651efa025c28f81ff0919059604e9130819b0334126848d0a3e089c0b29226844f033411342078dea2a3a06ac1f10e350336246824d040e03545a886490c9600643b9806b0a3e1a8c5c989e3019a151423286ce849b123432283fb0a3e317c12643fb80d6081c210848d0a3e0fec7f3806b040e1084899848c8c8b1234103806b08423f9c3258649226231720b2c771003205942e3871104c5081e246820701aa35e45a843fb83fe025a126c09f09223d7a113cced0919081e7f382070b623f2c2468e7518b9081e4488fe70c8a1234035851f044e226469191bb2392348488b849309163d446f6807d0c961924246806b07f643bc04c824d0d560af41034e5d843e02ca44cc8911fce192c324806b01aa147c2a1858d1cba33dc79d8fb3035e24dc90d82af1131397624687730c8a089c448851f1a42445c6f68f51092601ac2a1858d0c9619241fd912f019a03241e29070844f1234351876b044e) (ReplayFast.packedGroup 6 0x2bb42ea8b0e98c71d943b180188d0b1a1c34284ff0b3531563148b10988f209c1cc83e497ab42a486e48df8d46237a5b6ca8315961bdc57b49b9827a01524d6c26b05551006200802321c925b60328ea90ca525ae88b905b0b89258e18e8ede92af0a04271495393822f546e9446d83fa002c23682d702fe3ad21f6c8371e9a0fb429c42818fde0a043f94951867231e24a1ca1d1442294471f8a2c926f0f1c00c493386623012497c41714c524963fa87f30f9a1d1c58648c397ea235c68b47e58b961eee5e1801d99ae35ea00dc8151e7a3d0468480248033006400e801b00823e4c49980250dea3dfa3c3c4a50a6918d60128f7f00821ba47c942f1985e0292112c5851185062e3e88952808300947bf818b008208920c5c0251efe1ed4020c95d17ea01043c382f112ae007400d801903160eac1d0892f0f9e3152218c87f1bba1992178c43113720bc21f8c2a91032318a1a9c2a91ba1011e154882f19390106300804105523df2020c01d0036006402089b9064208ea012c0470f0e009462341af9ba618a476b41a38a2206ba012c43113721ddc0c4801d003600644ab83f1034625b400d801d0032011c3c3858712d614242c889510312009478b80611d3a06be3e686291065011e02381af06a63c5a0d7c047086226e436082f11abd011e00d8019003a0624012895707e23c5c3a38019003600740c483f11e2e068c4ab87bb12a2197432986c10c6a06bc0d1896d0312006c00e8019008e0104284896b0b16140a31ac01d003600643e187cd0f961f3c4b189250c6a24bc030851f0bee2db47fe41af834625b4310801b0032007421889b90fde25fc3f28bc1035e390c48b892f055a0eac18547e58d1e48421a9c01d0036006402383528f77006c00c801d0312009437789328eef0c9435bc3b50611068e21889b90d6e15ec00d801d00321ddc0c483251b960c243d781a3076a195c1f880608d6f351c00e8019003626b42928e9d008e10c42b686190a0e1ddc4b58189004a255c32b86b7105a360c4a187bb126e06bc19d80e70f9a04cc3f7892f130234fc735853712c617243f249498b16435a3bbc5750eed24c62c888c28eef14744d64225861a007400d8019008226e41128f170dc21ba43bb8c1f12610896186801d003600640208431137208944988c1f004a25248014225803a00647538225035d315600e801b00321fcc6608c330c3225b4492852518a934be2a384b51a5d325e2bc8c969a87077c4908b10928b15940e08e8a91bb039429b473f85720cc431d8c2f045203220bac7cd02ea1fba383c2b9196e411c5cb469d8e622c42322c82d0b57164486843fd83321aa425a83fd233601f2207c4cf1c190b460358b0d222a2c2a075ca3900d6296205ecc4917f61f1c2858e7d0a6a09a40bf84a71a8a2104034887511ba251420780bd01d60b44322869d122d02f600680bd1a85103e5fd850b0a6a129c3e38915082e103c39f864501d602f405d89170e0e16aa322cbfb0a6a129c5c78645106926d62c389b49bfb39340358d1e9bab0db42824dc796961874588477f98d2079c064c9df01921dfa693c4d5054510b63d5852b0a5a10b410e8eb09a4718a43594cab9e6601ac09cccab02722b7a68fcb0716221c9c5854cef9cd614e40efc1df15b532ae09c8dd4994f18f42bd856898ff3eec5a5924b0fdd31960bb8fd08e6b208439a4c5f8f961f345854bd7a24a01f255ccab915622f0c56041fb8aea14740fd47358aea43420fdc1fb17611cce39987348203045c08048e5852e01d2457c223179917462e88c649157304c5888b1f0b962bba34ec2f50d39191632d82b10e7e1a7c48b4471885e3cd221ec32b10d10a963518b968547070432941d5908623942848f270a9e24b4006843c827f08ec11c82a3042104361548d1e808b0ce4028810d03aa01141108e6f1d8601f409f82a9183e3cbc23889b9039e050c07782a5088648fa238c4fb0ec61e5209fc4710b1a22ac761810d008a014419c82210b2604fc15f80ef194e00646fe84470c8a22bc11d8bd706fe256c62f871d1405317e02880450672088409f80ef194e00644558caa97af0ce409f80ef1ca522be1eb82e8827f22ac022833900a239bc09f8443218d04fe45581d51d8601f4022833900a239bc110810d218e39d462f8471027e0754761807d00a201142c685930c8a22ac19c82210b2e1a9473a86d3115e0b9411a83e107d60ee441848af91563b0c022833900a239bc65d8fb5140522ae0ea8ec300fa011419c80511cde08845eb8c7f01de22bc221841f08dd04d63d687af08150116022839503aa11c42c6810d0672014445582a3053a01f463f80ef026a22bc73a82b922e208d41d9830898ff0e54086833900a233ac6fe922b057e073c73a88ae9157011486181d51e5e083403e833900a208ec022839508e203bc09f923f1a4e22ac73a4bd7872a348a022c33918fe036c02282bf1b8e0ba2022c10d067231fc06d8dfd039e0754265805119de0824022823b05520a7473a896301362f5a73ac41f1d6e0072022c10d067231fc06d8dfd039e07542658051008a107c73a8cad1d6f10fc75b4e75821a30ba6e3cc7f01b6043419c8dfd1af30f2c6174cef821a0ce46fe82ef07ae3cba63fc4710b0216342c98597021a31fc2178ccb19de2bfc6b1cfd515f133be6778aed168e))) (q (ReplayFast.packedGroup 6 0x36404b43ff8032194c3b48ba482332b1c1578aae8087046402143e787fe2c1a1e9c81d0fbe1f841cc881d0f720f4c92f439f902a36ba1c6c93710050d6e0ec882f07d5093e15c83b50606093c2298805205e1d9c792822d03a6079c1f4909914ae1e3c2ff8686849f488c2f88675221d050e6018f16802f050c53d831314ba0c3448f824f150a0d6c53e80a510320ed400b8a83180600d452d4017876a2a1c2a6838d1526373c00b8e80871b144430d87d50b9e21e4696897512de229c46b8c2d08cd0d6e1278a8502862a1c53d831314ba0c3416083ab1dbe2a0c30d851106b6340454985cf071a242c1cf438d8f8e312448a87db0b4e0db40a7836686b70eac1868a7b06262974160891f1d3a0d6c8b38d9906060064631822922360d8e2268bfc86b70c3453d831314ba0b041d58e9d1dbe2a0c1278a8515160e341ad825903da0d8a1adc3ab049e247c0a18a7b06262974186835b22350e36145825706c70c2463d8a8d02062a543e8874d035d0d6e5458a8505823b7c541822d061231ec0818113152a194437380190f9a29fc27b843f035e1d043a684df091e2a32127c14314f60c4c52e830d00d6029453e82c107563a740a1806b014a29f41d5830d0582247c1f3835b209a0d8c0b3845d17ca459c1c682a7049e0064631911b081e1e521c6d167060608a412e435b87ce050c543806b152a29ec0528a7d07560c341898a5d05823b7c1b68fdf070a2a4c1c6835b0916181a1adc51f00d616fc2e280650cb213741ad871d0c0d0e363e18a830c4228844f08a810fc617743ed897512de0e344bb43e782862a1c0358a9514f6029453e83ab061a0c4c52e82c11dbe2a0c310891f144227842e483e715261f0c2db836d1fbe1f6c2fa897512de25dc54087e3071b34fc4538bf5134637345c78f2705020e3433245b7828601ac0528a7d209a16dc5f28fc3169d181e546872715110f9e41283e688bb37bc8c4911a87a332fc400439f9d8e119a0a1ca7b061a0c4c0a1882f123d0bf616083e105fa09ac1b142fd85824024181414394ba076453d814305fa0fa41f282fd04e62fdc804839f10022a521cfc2fd0266329453e42fd876a0eac54a813314f9050e52e81d90be2050c17e85891f7a0a9c1f483b3003213e41cbce2f0d110bf652e81d902860e5c54985c90be22a04345801909f21174081811715060e7c03d8077054e18541f583e900d60db41d08a9505fa0f421cfc397152643f4542860707ca0db40cc8e7d073e25d44538dd31e4e2a5430c87671735181e1d083b512a62a521cbc3970c0d117652e81d90be21a2c00c84f90286172453d8a9308ba0f941f583a1076a0eac1538a9514fa42dc87e8d2d150a25bc5fa89c10fe62a0c30c91b288bb2a4c52e81d90be21a2c00c84f9028617241b6845d07420ed41e48a9521560bf63a082fc88bb066452e81d908ba0fa2345ca5d028607641d98113188e0f941f4819908bb09cc466414383b217c453d8d1908ba00641d9811307ca0fa4139868b0b26284c0a18195119b401c1cf468b83b227ac808445d952607644cd8a2109f23424345868714fe15f42c486190c6618fc54187e315022a1454a8fbb0baa117448c89751302169c2d287db13820a0424f81a71199117669f88a70a6a11746914d1983b217c4623801909f21a1c26e8f84872f0e5c7c34c4783b20ecc68c8c468be30a842f84f1788a633c2144c3b51b9e48cc400863f05120062740ce870ec21d9c1518dba9a1307642c9868a925f24bc532446f9e823cf46848018880b10142374dbf953a3a04310806b155d1af635e8dbe987330e42d342bf8386194a15ec2bd057e025a229c63f08a53c4607f82e89c17200c4009235197f137432947fd8c3a382a320c8130f6d114e320801885930b2404b429f88a63fb465f410f8446369c80181bf1e6e40d480f86a70daa046c087829f1fda01543fe821104710a7e11186d51f9e006414f84031ec13c2619390649d6f3f2414d4eb180461a9c7584ead8b0e2efa3afc75d0ebe00625e5c76d1795149e2948527012d389e1908c749c4b0eec7134d43867a3012632c5cb16252f265aa9002816324ac4948d3f189233bc0588e7c84270cec6ce8eb7042602441a088731e123ee47128bc917863c048a089c716863b5c69f897501263f4473e4bc98a163ee449589291a7e312448a8d431af62f247568e7d0b4e29046324f098fd63b9e30e8d170d3b1a74586487395ae21cc56d4ee38d3a2c1a3ddcb3115a61eec5914ed795ae35ec5934ec38e8e2352327c64f00313ade0488e390c192d4e7648b53012d3ad6858918498ff31fc59a4e9d821e0c12613caf115c62b841fd8dc28a5714ac6134e7584b247ba737c75507461fc231ac82f24110ede1dc83b70c69394e2218603884211aa07dc0fb0c061512538ca790e8a29c24c9c3951325390e1ac8e8a93931ebc4e44b6396c62c1a706c61d15c5372e567861d15b9345e5968b150c3a2c1a5ebc76d0ede00621d6c3ad00311b5e82e86d7130a32b22cfcb4915fe06bc587452d8a5a14ac04b45698ade15a4224859e978b39e43f74b638dda2c324c2c1c317892416351801916c6261204cd03b2055025e04b80988ef71dec482409b865a399c1c88bd68133026c04c80188a97152c2a4851d0b39335e3ac8795095635320aec15d0b89327611188de98f3) (q (ReplayFast.packedGroup 6 0x38b400c4bbb88a6200a5dbc6a50d4e44ea2bec57d1dd52e9e4048800974b05b43d848f18f8623c2109c65d04250cce29883329717424c68144198e6210625bfc7eb1d692cfe3108bb695ab03cc88c4a178f66015a4c9c2bd248d25ae3d7896a93171f3c737442d8a4a10b24b1c2c318ed15860b1856086c30d840b5492d85823892433c2b912c51dee3d9877a8a471dac6a642c5a0da03ca0b6c521058903ce161816c812f03cc04b415f82be025a0b1c163012d046e08d809681e303c404b40ef81de025a0b4c169012d033e0678096858b148c04b416d858a025a069c0d3012d02de05b8096804300840b6401f803e05b208fc01f023d156e2b287070ab61f4a413ca850baa2a023f3c4450b0215b23eec0a1013a194c67647739036182e79e8f1685930b2453c44cb9b8e31fa1aec32b14e50b265318a6b05923bea012c8151e7a1ffc4018771077200921a2c813100620043b98452859329ac30e8a6884c7098c0ff8096855b177469d426d86ba3914562426b8a122e2c3da424ba2ea41045d542278a12268a0d8c50910ce1ed20b5c2c7059102be00c876d1e25004e0578aa9072a1f9c15680af15520e545a089930026182c8928a1a80272bac15680af155233ac2e480db072a2c6c69988ff17ea004c62b8b44802702bc55482ad19d60e5417381b100262d045938b510dea369c5474013855a33ac0cb83950f420e841d9892d076230cc3f990a300322bf4586861918c21494009816b0fba285c11392470add06c606d8bbb104e203c58d8b45075617243d382ad0f4234045b4826d029e262c3058b0d15d6187474a40af96821e9c15687a1149a283415782b315820e141d589731a02053c62d8827101e2c6c5a280af0b92132c135824b07c207140d88de90032048476f84b915fa4224332892b124e229c5fa855305020d143f944cb8b921e9c3d0898b0c162c34575861d0866246469f8c9119c102be15780ae80ef01dc03d832d041a495c26546d78a9a197430d86d7211102be0578ac0925b0e841d58cc10f9e2b02246c95d091a2fd4140464184d23aaa0c1c32b13c505f60be81830cc90d160d5892c86570cac59885cd15ae10f45758061161a0d142c1859515fa2c6c2e5861b17462c9a1a2cd43065610f40308b0d0b9a2b5c5988ad512160d1457e84351dba01cc5a2864116352b565fd832b087a01845868aeb168617542858121149a28344e380bd0a6d21a65a187c71f6e1b5e0358b0c867f441c7e5432b887a159436b886921122c6c19f8bfb125223fc69f832b168a2bf40908a0d15d6427456a882116852b5614b8f2317ea1f0c04985dd19820a044d1866503563772434c82d06550cfe19e8869067d1de6045808d0ead0cfe1958821168615944168b1b15fa2bac4cc8b27082e173456b432b8656380c19f8d0c8daf1b5c5a1833d19051b5e40a8b27076a009c7fd41118222407a2b2c32b022e15943d78c0b0a4d159619585831dd62d5c228856503861b5c3d68de68acb1de42b246d78b062d5c2288eeb0386379c5d382c3058a1b5a563d03907661b4c72183012049159682e85651b4925660e1895880e3018403888831c561e7400c4ab99056379252dc5751fe5274660683cf2055247e758813e8fcb28fc7f9858b00aa15d43f248eb98c61b52108c21100f6494a130c32904c101c62928583022a01c240ec61111051f4e1948d9d1b920154130c2610fa630323f2c329044609846068eb10fa709c410847138b222efa30ac2230da915762278bfc867f0cfc3dc438f900632f41c783c387860062294ce4f123e2cf2129cc5f167e1f445894101833a149c3d7832b020231dc50941018b061474294832b020106765c6819d159e094c58b8ac70ab70cec2ae42538a3a2e340ce8ae3154229ac073855b16421c4c2af850704622b8c3e98b150a721a3c47f889b1c72478a0cec51d0ab6067457885250abe1f945898a7911b22fec494881d15ba2d14275866304a62f3c6e342538ab620846298d06833b149428e855f171a0674475874104a6274457087cd0c2a141c3d590ff1252222648a888891d72b843e6861513a232d487f419d8a4a14742ad855f0fca2e340ce8a6911d627462e489d1115523ae2928acd161a13ac2838d3b17f624a433188eb150a0cec2ae8d171eaa2c22475c6f7160d067628385270a4a14742ad855f0fca2e344758a5b033a29cc37e8a5c833b18742e587cd01ce236447f890717f62fd446b8885125216942d391e10cc619945e184bb033a2834547830f009204bc05282811d1e3ae252dc7cd0b96187453188d911fe2fec5fa892915ae02946c28ab90f522b52475c61d0b961f3428e85070f560cec52d88ff17ea235c2d2847711d615762938e3d0aba1ef2475c61d0f9a1fbc47591848fcb2aa454f8a9b15322abc30e87e5154529f630e87e48abf435c2af8611171a156c1928c75014a29f2563ca870dee2c5253ecab114fa1bdc55d4a8d8f5e1eac5cb4a8b8dee2caa52dc5370a6a039c497c92f14d9247e3e88b10919b1dc43b980188ab720545ef855b22c120766328af0900b23642858b7e8fc729bc5848b171d9e2a923c7c21d179911ee23d8fda8d170abc47e42998532297233ace930b49196600c8113076636ea30ace0d15c116de566850b15911176542850b150110fe6ab8060881f027c04e878281b3) (ReplayFast.packedGroup 6 0x32b412684f7079e1e52201ca0b050f0c840c7c2231f9e0b146d39003037e006463182871ec2100c70440778fae116403b87b506c6088c0c781b987663c220c7c7d706c60c340dc8a0a80ef1ecc7f787c31416257c4ae8c4917ea1fc43f783a10c320f9c83e862d031e01dc41781d31512254419082230373015460f418f8582059c44782ff184643f46d2916d176a044c0d984ab0b361a0a03bc3a1164a1cb43978a41137628043d987eb14162aec41781d31daa0ddc02b915f0e2e172418c8e030ff21a140dc8d248097026c87681970c2d00c6170832114160aa403587d7157242442a08795105e21347f8803110a633d42b78055099a115411e85011c06008c7df403184323d2c27087d71c9a0b841908a0b1fde012c279901909f613dc7068019033600c469c871705720e4404d886d00ee063c03e40318fae3934842895d12ce32445fa82971b9a024c1408663097a12a43938d5700622cba426ca0b055201ac1708ab90a8220bc3ca87d721220c84426804b20323cbc79584f70436383400c80451d6d012e7f782190fae393402584950de6423a426cc75109a214e32386430031213674b82190a4a282c3eb8eed0ade1e546fb84cd214e379c38b8b9f0fae062c8488373055e282c2ee81cd147634b45f28f4b0a0e142428589771fde347c6e682a9022e0b843c9879509c2198c30c8cf508cb406446584648f2701ac3c184db0c8615ba2a0c7931c5a1e0a0c5ca0b10561f5c43b83630c0e0b2c32e884d1e96225403588531a3e062c7f78dad0a81213642680a4912b21dc165865d014921de3088a0a8a83225c6fb418b8432173c38b8373055e282c0c5901924f625247a585411bed062e157818b0e4e279c59788e51169062e2888b25164601d40c5890a90a7282c0528811143e1d846fc8c4f0f220f1c2678a088f8b27bc5f240bd8baa02f2381c06b17a6024440e855d814a34320d5ca41164a1cb44dd872f0fae1ed464887c50432024c6a289671b9a257414b8bf5141612f40d5855d1c9a138440c8ce48d971884750806b1c9912f6592872d0e5e1f1452089bb14161e143eb809300d2351447c855d09da12f425f80731bf915765208a01164a1f5c33186690b9e071c68f806b1c9a36d424a44d1854e3ef2231c82f18c634440f2445f8312282a1d4c103064a31d205cc6070fae0d8c7f78509164a1cb439787c5148226ec500889706e60abc68f80b90a8201ac45a88b90bce393441c89a313120ea2169c44f207203cc365830a848b318c10bc55d0235079663189f70031072e2278451023a134408d4127864e049a088c1cb0ad6159c08a81111c85072e3d58b590a4d049e08b8bc92006113c079404b8432260437989bb024e178c27989831b9a4504592864910a61cbc45388770bba265422c87d711962c8c500897f10ca239c2e784a903560d8c117830d14160aa40a981210096072c0cd8c630f2a1384231842f0c29072e3978841112a01a44798d4510ee1f0c6da81cb0cd23be422f8d570a9e1e8c6b082451aa1054e02a8c0c824f06ac27982190f8607944c0897f1306229c6248dcd0de61f6c8a0861f0cc6199422f89bb04d205f42ab8841024e054a0f2c7d703560d8c27982190f86282c3f7874103ca198c27082a90f2907963e1821909e61fbc6ac87f307420a043eb81ab06c60c3422c892b125237344538c490de61f6c4658b25140226ec5208b230e0a1c0c0f28c8b1c6e2aea0f2c72d04d21f5c1b1822f0f86355c3248d451daa0df471e88a31ac20b4c166821703c906ae27982190f861ed44ae896719222fd46e680930c3e389443f81aa9c4b13cc3da84a90f8625745fa87ef0bc606ac6acc74f0de62c920d5c7c30f6a25745fa82810fe6259c6e682971aae06840d5866908be155a6abcd57164a1cf44e14d578e5e1c9c70744f38a9a18848ca436394060c346ac8e2b057239146cc8c6309e630bc8b38303003208a41b191c489e7280c7228d591c4a181c6ab90911c560ae46cc8c63207639bc1268e4e87930e441e484f29cdf38946ab90911c56391481d8a031ab20ae46cc8c63079e376c3038e4f8dfe4062722cd5717ca42424f5c59313d538f63178ed29aaf355c715ce250c0e0c34501871706222f448484e259ab2280c5958a931c4a2ab4188909124f61bdc56d4e2594062f4c51b90909c1b0ec41d980189c070ae48e54de7a076219a6accd591e96181c18a8ddda12237260c48a029ab32a4c53b831521220c3c5568d5797a6280a5c1c82f07220f941f181d7054e01f21b3c8190ec236ba145c37f05760e2418c83ab18ea0c0c6a68367051607b45c18cba9a9b35340dc801e9a9b45540dc80209a873cdc1814d3b83b220bc4a84d199f5a3ef2686c18917d243ca684c81f1acd1f4e38387d2972f2e5c6758faf05860ae402a8260857f135415f42638d46098a5e0c31f057208a41818bc11a0706fc08f4ced8d461ec48c480f292db1a8c1318ec9092625b2675c2c50549338e29c8f05025d338607987b083f7046c0fd4cb58b9e320e30d8d5900e931fe41088ee98f7076419183e898ef2b14136806b13fd319611182c50615317e2bf8c4087270aa440c83b51996315c67181b30725315e1da915c988f18f408a8c96985b08a402144a78bca129c0d84c0b8c4e06843324bcf8c4e3a3205ecbfb017a39aa5e6c3b10766)))) (q (q (ReplayFast.packedGroup 6 0x3e546fb907b02fa04a40e480e5032634fc4408e6b1a6614dc29e8d1f1e52141c42a8793020604aa0c9c1bf14161f5c4ba898117162fcc1b683a110d904a60d581bf0db641ec6fb8b250e5e2904500818b210a1f5c726845904322fe40dd86491a8a236c0e28129038e218c0ed89751302064a0edcd3f1a6614f4794841a838b11640dd8a0b0f0a2fe40df86db164a1cbc520883911ee13b46a281ab20f6062c03b923b140242143eb8e4d0432403433586271252249c4318c4917ea064e5c5898b1fa105f60e28de90326076c2e181711a3e20e472087fc80df0c842c0805112c6032c6a98527039e3bac7368018806306ac3eb818b1c9a13cc10c8459037e01dc5fc81bb14161e145f286db05522c94520923b0e5e37c47118983061a3734018836d0fb205f427a86651072071447b83e109da12e470640318fae01dc0d58be5037e1b6c0c58e4d043213cc5928df112fe312450582a90a9a42143ed8b8b0b92173c68f851f00621e542078cbf00de1e0c26b85be80df032c5bd82e080632fe40df86db164a1cbc0dd8a41035608640c590850fae39342798df112fe31243ed85e3107235142e78d1f00ee2f9491d8e231302260c6e688c5114e0c345008a0b09c213dc27d8669038a07943c680311c1a46440818fdf0aa6155c85287a71ac210e44c4806e83cb0aa46f28541052a0fa20cfc61b0b9e067a0c5ca0b103201dc3e28a0b031620640df84f7076e200a0c5c1ab04321f5c0358d1f0b9e14a45058819037e062c27084cf076e07947f782179806072a0f2c6190a9a194c33181b7125624a46488c490f6a1f6c1868c9a8317282c40c818a833f257c4ae896718920a5c6e687db04d2067a0e5c64d0c9d067e48a85110aa605f433291e1122e169c0cf80c31a8a0d1c83a4143905e050a0d5ca0b00ee06ac27f8464837f01dc81841ab941620bc0c5c0770f8902e67178e0c80ef1f5c50580b908b201dc0c581bf0c0e117c0d541bf99860aa430a86a51b4106ee39d872d164906c626c84d30b7d062e0d8818b089e03cc50581bb1166072c18541bb831606c408e8da50a4e0b4a0d8d039031701dc6b7821700ee35bc29380b914161f5c2b7818b1c1a133c0d8904f0c0e1bfc3a4909083631eb417d418b80ee1f5c05c818b209e0c14303832503571bfc848418b8f5a1b3a03bc7d70316424403b8fef017206ac079844f0dfe1bcc5aa8a88835702e43eb818b2122282c63180771fde047482786ff0c0d062e5058c6300ee3fbc08e80b908b22f4c2af8717194e08640c581ba80ef117c3eb8a0b0ec239342a68c630eca1d8c3a080b921221bcc03b40b99416406420182451fde06fc05c809f0ec6093467484f70f2a06ac23187d721220d8c50582190f6a25745fa81b1103239320d8c7c319820e841ee8ed08357282c05c8763203220ac12640b9a03206fc2018a0b01721a942218bfd1d161d840d58bd3036202940ddcd0d05820ef41928304836324c417c805283571f5c505844317fa1d8472687410d4a3a2c1228fef08060d8c84881ab1e96388c10c87d71416110c1228fef08060d8c27f859308d6394c2068df70362172488f41ab8fae282c2218bfd0ec2393484882451fde1d040df840306c604843da805312be25745fd8bf5092a38ec10c83a105be08942068df718d630bc38b40b9941640640f280b918c60a1400c40b988060f3c0298f4b048a1f5c3038a0b03761c5c1e3845f212206ac1128df70dea02e455d41ab848a1f5c20183630c0e34e44af8ca103561c9c4f38abe835708647f787d70d9606aa1e3cd6d077a15820ddc3190fae282c5e990911ada03cc0df82451fde100c1b183050742070c1e381bb1c9a3f1468f852d1ca9079680c81e5079f0c8c07981bf1c1a0c1217cc82911dd07962179019048a3fbc3eb840306c6181c7a581e504320be484887b512ba259c6488bf5052e37340398d1f00d6393427986f509790be61228fef0432282c5e987171292062c6868a0b0fae37dc0488509055a347c47f82971a460d9c72641e58806014c0798a0b0fae13fc0f282f92122131c2c888291d5a006423a81b71f4210aa17cc619141613fc21781bf048a3fbc3eb840306c60be43c888170f6a3934842895d17ea0a5c3f9854f074214441858d1f045618dc00c41e5941613fc201805301e61f5c0f2909105f20c06417879085f306fc3eb840306c6282c3a087610d9a3934842830b07422fba0f2c4ff0b2220a475684751a1e1a020dfc1bf0886111c2178103048a3fbc3eb840306c6282c70681e521220be423184ff105e074c0e087910d0e1e6c8178741054e393484290fd035e347a17cc1031fde282c3eb82a3205e39342798da283cb3834079882b064a07946168302837f040c1228fef0fae100c1b18a0b1ada0c0408981b3037e070402180530d4a2ff436987410ec20be47269085079e13cc48481af0f6a347c8488c850e050f3e49884ff044a0b7c417841f07ca1a143cd8b8304e63f7c3154301941635b420187d718c61b3c36a8bfd0f5a2edc11582f9060245545d6801905fe1c5c126882f1d0e2f52122ca0b089235b41e7811d04890f3e3eb8a0b079e100c2248d6d0a4e319c0298f4b06c62f6c2b7856b1bee18642bc857f043242442ee87b512be259c5fd8dcd185e198c38b84e101ce10121e7c4491ada149c4c28c630daa) (q (ReplayFast.packedGroup 6 0x10ac1e9894916962bc46558c01055a046447f8091052e2c4c19285af18e910ae5f490b283d7341c62f8d0703d6211418f8bd3190a107c81e41eb9a0e07ac2bf893316963fe45f141eb965a341c0f5927b168a2dcc82941eb96060f3c5908331165a341c15c84270c7631a408181eb1626119c453898108560cd619a80c888572c842c5894912662d1439884ca83d7341c030851f129207ac81e442786620ecc2158f9f084d10ae15c8331060e334c19a81e70b16356c1e68ca2884f047c4c9441f8d46033a20ec0db05a50f3e1e78d06819f0c7c15c8bc1019d0f3e6b38829168a2cb440f9052877744d459142f7877a0eec00c4107820e04145b0425b8e82096c1e78a0312f62e9c40483c503861ee400c82f709b21b52206c09705d1100e3d686a70d4a025c5d643cf880640f212dc3cf17d2096a1e7c40d0e620f3a20dc7ab0a4e1b3c368845122f5103e1988c3c8807100c206ca0b17d22d0a202c78909e9100e3a28be9167a1cc479643f3885e384a1eec5cb1dad0f3e5918b250e862c9a1e0c5871175096e59a8b430e862cf20c6c18d03f70f042fa91d2831b01ac28f81fb0b9217b42fb8fcb0bea2c6c12f818d04c603cc598825b21120f3c52381ea879f2d0c5608b4506ba0cac52689c7141a2aa40628e51123a21e47fa85050982071c0e48ad70eaa139a12dc51f03f617242f685f7031a098c0ff832b0aea046c56a8bb109b2191c7a484551fea03120c6cb4300d62d1428f8d970926475415c87411ca2141430c9089031a2ec20fdc51f065607ec6cb86a91d92124c4c88f1f00ca25ac81389b50ca507ee1e7851f04c601ac5a2825b03f63fd40f5915684b703cc28f81ff00d62d14195885d0a92445c04b913b0922455c491865306523e020fdc51f04c607fc0358c15084e44440fd807b1c96392412d43c185821e941e043cfa49226d42c3851f03fe01ac5a291690926305404b8ff522ad0f1e9258b348783147c5a781ff16a605a449685c512f2006487385ba801b37b41e380630aea15ec2c1857f001a0fcc49785750afe160c2bd8063078e00341f987d71f760f045a28aeb0c3a0f3c69f8e6b04fa036c169836d1cfa25dc6e684610cc50f3e495897513021f6c13483dc878315d42bf85830af6018c1e3800d07e61f5c7dd897109d618746e1892b125234fc62489150fb61cc4134873707821bf422e43c186da00bc2d385a502ee0fbc1e08a3108390f0646c8e6b01b60b4c37e8a7a801b1f5c3068fbb15ae372c56e85b71592298c00683cf125624a469f8c4911b239ac3ed8a9901b60f02006cad70e4a00321e7c66309c210341e78d3f11b239ac54c80db05a60db41c88e7d12de235c8fb85a4879f24643928731079d00363eb8fbb07e627b456b8dcb134e28b456e85b71592298c29a88ff17f634fc5fa88d7125225d404984330b4a198c5e787db0e6e12ec3c482691a8a1fd44438d291daa1204006815687e70fcc57586fd15010fce3eb8fbb0a1614d447f8bfb1a7e2fd4494897505921f6c13483dd152a1bf45a243dd979e18745e18a0d138e255a1e7c61d0b4a370c5e184a507de12ec20d8baf09010f1e2bd854d16361cc468940638fae15d42bd83cf22ee30c42bd85750b060f1c60980911a1a018c1e180a4879f15d42bd8583078e304c5e98284878f304c29287d300c50f0e3518dea87830db416943b78eb21c6a1c7ce630db6327459b4345868a0a342e085c509aa00621a2c16717290aae06b8b410b122bf47eb82aa85f71ebc2a142ab822e052477682e10c720062139c3b50646076463d83e504e60aac5fb8bfe837b206c0de42f981da002c92a42df8cc20242169c2b91df90a3e30d8ecb08cd0a1605280911a1909f6586835d11b22aa2122cd0d216604cc7b542258bb2216a0f2c07d1f7a1a04258854283b71ffc5ff8452837706ec6a341c580622caa067c7b113be2724067901b18e506fe347841718121a2a0ddc3b50af616544098345037e06ec40081e5100648d4229863f051e0b046dc8fc6837f0d1401881bf0f0a16440ed90f7102607120edc813037906fe40981bf03b606f459841db8b222b5c36e8b26837f0d141e981bf00622cf20dfc1db044a0f4c59a8345037d08964098c4e843329a40738ae083b71b0434b8591068a076c11783d300622e220edcd0d03b616543f5857b0b0e32ac03583251ad60f4c5498a8114ba209c10c91ed23d5086653d8a570c760ae43bf41db868a00c40ed41e59026363c5dd41db8af6204c58081c58cda200a0decfe3177506ee409838f0782114a0d5d1571a1a1fac92790e083271a8c1608b4f014605b45f582591d4a3f8400c90291b49062e352811a82fb1d9c1e1880282cb110430141498c7a3c52095c1bd0f7d0396322867c80631f5c018845f212100c60df88cb035608640df8077173e1f5c22c818b1c9a421401886db164a2804520923b01ca257c4b2895d12ce219449e8bf51b9a293c6f88bf30c3a189c0958f4b029209f413c8c9507e61c3a0a4c1bb14161e146ab88630bc632ba095c07717ca00c47f7806f141504a6078814881cb01dc5f280311fde06fc50583210f6a01bc0b2871701ca383470190212299039638b8f4b037e1b6c592872f1482282c03b8be505521ba40188fef031642143eb8e4d08b206ac10c8bf903761e1404f80a1097213dc3ca84dd09ae) (ReplayFast.packedGroup 6 0x1cc43e483730fb61ce439288c50b35163e10c8a068ad7312407882190b26272c2af878515da26a445488870f920dec5a4856b06e61f6c4628ca1055e017c2c782dd0a660384265891703c60d322c9c56b1892157c3c287310f921ce41b987250fb623142c1859315e2017c2cdc58f02f2447413c81dd1c3222b22c7c02d18921cc43e483730fb612a439c872501e22314157884110be0ffc44688a11162245c1028279018e163a2c9c583005a312439887c906e61f6c25487390e4a03c44628ca1055e0dec4d4885f110e22a4450827909960b6418882050016163e0ee9146899731243e4837b06e61f6c46282af0a66038448b8159034e132a2c1cc490f920dcc2af87d70f0a1f6c2e484a90e721c9407888c519420abc165884b05ba0c3418883130056060400b884110be216c446887511620be429980e1122e132c1d081e31432436c589918901e6369c7578b3683c70e8c1d281e318b9132e8e18cdd0996078a2b5cc490f920dcc10c855f0f0a1f6c25487390e4a03c44628ca1055e168473e85d918f22bc44d589f11082217c42d88751162017c28c884b05ba0c4c17c451998921f241b987db0bb212a407888c5055e14642b541a98352470a13cc7c906e60abc1a6911d04f206a22b5c3ff122d076e40d876b03b5157e0bd881b1e2e157c505817b10363cf226bc0f118921f241b987db0bb2135c32444c7989214c439783730e4e1f243ed85c9095219740788ca1055e2f845dc82d90cbe17a406d86491dd2151444f858909ae001c4ee84c70409135e25480f1118a1f241b982af09ae146448b455f806205ec40b875b03b5135e3e4869f0e5e135a2a0ca1113962d8219ec321047905ee19e806b189205ea26bc8c51dd21c2426b45198b4614640ee911c89af1fec1a7433d80d60cf4232d11500610cf6624837306821cc426b423f85ea245a10cc465189200c427981bb118a08643e483730fb6172411f833d0e6205ee58a817b160d140639e8739164d0ffe1339033026108fe0dd88110b6a23443ad88010742070c8e1823f0e3a306c26a885d07fd086610c84f380d611960728b2d08ca42b21acc35912b113a64008d5f0ee20a8a26bcb1b17e22c3219ecb1b02f62c32072c33d01ae039219ec18901ca31241b98341067a1cc45058b1b17e2063458644cb8116056219ec33d0fae03945918b27009a3fd43718872867b31243e483730fb617240728341162a2fc45838a0b0a3e33b2072cc4901ca0cf42658e5b1629132e0728c490e62135c4158c4901ca1cc426b821900c20dcc3eb84cb0d462e2a26bc7d722ee34b2265c21900c2312407283730fae0d045c587591f4d0cf6072821900c231241b987d706822b943988b8b15d61a8c3ac882b1f4d039619e8ae5067a3284165873115d63ebc0728a6509e60c3c540433d994213a41b982af061a0cec19e82d909e6039c53642199892132c650837304323ebc274830d0676135c279c373055e0b645dc82cb13ce3b048c744e9905a1ee226bcc491cfa2b9210cc82d19423ebc1b982af0432331c16c44cb8fae22ac69643b78d460eda0a3c20502621cc45068d8715f903c62658a3101e2294465084d3028e2ee40fc84d71a96288226bcfa506760aa42c7858b14c1134e43e8a4c828f20ac0a38a5901ae314c0264147945e184450e830f144103c66508373055e051c06d82d90626287402e80590102020c02d807f1c1e0b740fe81f9061a484c51084cb1462275c4c788c518921f243ed872700621cc435a85c9149a245c15480f11472168c28c88ad049103c68c480f1043608da0a3cca100ba0164040808300b601fc7079213144231243e48373055e0d0426b8a3917e228f42698313143a051c51a8511122e1a3c3488a4514923274273c7311499134e1a083731892135c51c8bf1147a328402e80590102020c02d807f1c1e132c51887c9055e2ee435a89170a22134c51a44d780ba0164040808300b601fc70784cb146231243e483730fb600c42e491890a3e020c040807f00ba016402d82630db63bc2269c70b1225132e6248d2d194217742ea8a3d1472132c52884d301ce3ebc50e44d38a620184041808100fe017402c805b06e60abc16e8e0f0402288440e84cd8d462e5a265c5d51472177451e8373055e073450e84cb0a123a5c51a44cb855e0dcc2ea8ca10f92245c26580e105ba1ad452044cb8f920abc48b808100fe016446284cb111622b40ac81e32239132e3e482af122e275c4c784cb1076196c52044cb8d262902098c6b50261131e18783730212279c4d78a011ef5130603589f8897b0a8441781d91aca0fa225dc52718cd02d621080b50a8d12c66cb8096894b05a41b444658c2204620ccc2b9212d06565fd8c4906f61e7c934415d8a5a06640ca815d09260362231d16722b60c12230ca85153e017c55b41b186420b8418288531c1a06c42b7444f87ce18a434e44279dce08c220fce7723f211745b84335866236743de8597083e0ae4213863b066a31a220fc41f089d11764558139130234fc29b8de0883f0cc43de85971b3a107a22acfbb012209b2227cb73140510ae49f8ade8737260c6e68981114e34fc6a78c7109d20e6c5c78cfb1d110f3e29687b08233341c08c81eb8afe36ca08ccd07165a046493d8c7f215d04665818a95165a07ac55782011a0e0f3c5908a79061e))) (q (ReplayFast.packedGroup 6 0x3c46291c319ba07742d1808a8083086409880b714220104007802d01e2231462487c906e61f6c13384a9017e015c8e181dd018e08bc10089d50e12003c0168c490f920dcc3ed84a904ce03c46a2855f055e0b2c26b8917014a3c0c2cd40c798921f241b987db0952003c133802d01e2216c10c8a11055e0ffc28c808b122d015e007802d18921f241b987db0952099c0788041016e02fc42088c110ea08640908ca1055e015c1ff831705b2245c29991f4817f08640988b41118a32843e483730fae0abc165834102e2178c0bc865f163a0d34186882f03b20e8406840b78082003c4628ca118921f241b982af05961f6c2e480b7018e178c1bd81790cbe03b41a6911d061a005c1d081dd055202fc4fe8ae3137a2bd40848b14818f31243e483730fb612a40078267005a03c446282af1082216c42f888d113e22c40a3804d045e0ffc48b814f03c6022c00581dd06960d3c1d281588117003c62482670f920dcc3ed84a901e200b442f88b110b6227c420888d118a0abc10287270492031c0ac808b034e06a20a7c7c906820014042800713fa08145f887270c95051e007802d18921f241b987db0952099c0788841111a351405b8041118a0abc165865d105e076407683ff0302245c00b89510742470c66e81dd018e168c2f48159010a3c0a05bcc490f920dcc3ed84a90082003c016813101e20abc506805f03c62c3405b8b1b028e14c41bd83ff122e3a5c84e414782622c6c50683410abe0b2c9288c490f920dcc3ed84a9001e099c01680f1118a0abc57585e902f2447415581dd164e0426133802d118a1f2439386b50492245c45885150a2620fa05bc13100be28340f18b0d0fae0d042af82cb24a231243e483730fb612a42e4800f04ce010401680f1055e197470d917710b6351428f889f164e07f45058147231203cc08b81b08083003c0168131043203c44628ca118921f241b982af00822d045068a7300be1f6c0f18313039a385c08482670952210442d85e903c2223444f8d390e4e08144ae81dd17ea0d3c5258158808331241b98341029e0104026822f016e08945f889fd03c5089662487c906e61f5c3ed88ab0a62013411784a9001e099c01680f1118a32841578a69160a0c4c70b81091a72210442d81e112ba223444f872717ea08145258c4c816f16840208c490f920dcc0a787db001e2fec0188701016e41ec35f82250bba3354535422599420dcc53283130212078205bc51f0a6231240a787c906e61f6c2e4803123121c04020804d0b420aa4254800f04ce00b40fc80f1055e0c840798237043602dc0f089dd14d629b470d81fd0d6a216c41d89170a26299c08d81b083c331243e483730fb612a40078267005a04c407888c519420abc1898e171082217c2f489d5111a22c469c81fd049225740ac8bf51495010662482190fae053c3e483730fb612a42e4800f04ce00b40fc855f01e223141578e71163a396c70d885f1162078454883ff0552245c190823704362ca484881fd0e4e462412480b700810786165822f0149053e0078219044a0b5410c822503c22a444178321029d08960f0865d194231243e483730fb603b4112865f0301089641782cb061a053c00b41818f920abc078800f005a31241b987db09520ffc48b850704ce217c458865d118a328416c85330bd2078c2d1800713e2131c12440ed801e312413387c906e61f6c254802d026203c44628ca1055e484c50b831119ba0b6432f89d501da14cc0c041e3801e312413387c906e61f6c254802d01e2146411241e189f220bc3c8875d006106062d185e8829f0aa470683e903a6011c00c80551ec103b610c88c50f920abc48b80570e12470a05fc82f18f502ee0218018801f3284157837305ba31243e487db03021724254823f01b600ac425855f043203c446280310e0202ec29980bf03c603b41898125061e28445a48b2915da2a4439e8c9d10be2ccc4588041069a44741248ed5001e07843a9814f0b4239c4489859e829f1d4c6a287a30bd2146c5278439130224ec36340419082223457685070b92053c2d185e902b22c3c32e819b231217044bc91af0ca6010408d82e083c731243e483730fb612a42af80f1118a0abc4378875110e210439e8265136e2cb41a783a50b46056205dcca1055e0dcc16e8c490f921f6c0c084a90056212c10c80f1122e02ec18980dd14222dbc59440bb8f920abc48b8c4900621c04650837305ba1f6c0c084a9047e00ac42581310abe086407888c5059609e45948a01165a27541888265136e005c64e834f164602ec34d8699107a20fc44688751162078c73e80ec84f331243e483730fb60604254802b01e22314157873d0cb6210442f888d10ea22c417c82490baa132a11fcca1055e0dcc16e802b109604c410c80f1118a31243e48b41141a1f6c18984a9030200c459385010e02210442f8d4510ea22c417c853301c208fa098c21901e223146508c490f920dcc15787db0e4a1ce425487310ad614c42c185d90262212c16e802b1082217c43a88b105f20c4c59441318b06231462483730abe1e1439287c90e721f6c25480f10bb200b442f88b104f2168c4508731055e245c098805f1659160e2b5853118921f241b9855f0fb612a439c80f119420b2c2c78583005a164c1178311014a197c2cdc65d0bd1164e2c785831892) (q (ReplayFast.packedGroup 6 0x27f450086d90dba1b7c50689ed13c20f4c6bb85b51c7e28544f289f1055a2772002c0eb007e00f405689f90a2200ec3148559121e24f464a88a71302242c48a8c490f9a02240048007000a261c0c089fd01ca28341e98a150b9e16942d382330fb61cf439d8177002108ce05689f90a2200ec01f86290ab2229c4c0890f127a06044fe80e5141a0f4c50a803d192a242c48a8c49130e07820c0c03f015a27e4288803b0c52156445389810a9a06043a38a0d1052280436e86df13da16ac4f041e180b21f1c2e787db0b4a169c134849f02ee27520eec6290c3601040dd89fc815b02b4075ca110db62802056c6c1015a03ac50680ab103e10fa0adc6d9140103ae7568060815b01ac50c89fd0c4202b448788a7127a260407281891419039601e803f0e8e3bfc36340ad80d628644fe8621007600fc2ab40ab8f162852054c0590a9e213c48585d317f6328416d40a78572088c815831b196e3cdc5db82e8810727fc3ea8b10810336fc550407f84b209440b1815b091201f2031c8250102077403f80630fc102061e98b2880ff0f4c56c83d30dba2cca031c39907a613ec59481dd16661b7c5078a9080bb3154580405b9a5a0dcc4ba88b916ed00b633e802c809f1794741402980b200a44be804e80b308cc5288063015228e4030807f0102016c041805900ba3bc40538a211fea28b436e8e0e8153039416a8a55015628d403f808100b6020c02c805d00c63bc41198a51014e288405480ad0b421f1c0f08a3d01d6173c333892b1252320c69f8c49145a3fd451887db11b20ccc1b6841d1449078616a8a5500fe020402d808300b201740318ef1015628d41198a510376296431481e10b0e16445188a2d0baa2e8c52041e18466294416a8a5500fe020402d808300b201740538a2106521f04707882909cd039616a8a55046629440538a21143a039451e867309a503960558a35046629440318a1d01ca018451c81e114b218a451882d514aa175403f808100b6020c02c805d1de2029c51080a9015a34dc641892b145a34fc453859700a2266423886b283c328740728a3105aa29541198a5100c6018451c85d5014e01fc040805b0106016402e8ef1015628d405481bb147a320c40a894281cb08cc52880a7147e2882055c07f0102016c041805900ba018c778823314a2029c510833b0156296440a8e0f1be61b7451640ab8466294403f808100b6020c02c805d014e28840728a5503c215ec05541e181ca29540538a210466294443e8a4d1f4a20ac6c1857f00aa00b2072c0a7144208cc528833b0106020403f805d00b2016c1e987351f5230146ce8a4d1c1e28c451c857b145a29f451e4063846629440318a2517a6293416a81e080c7029c510823314a20ca43dc882d046629440538a211fe60b6451a827905aa29543e187eb147a018c1558929074203947c48a2885b3029c51082330ab62942055cfa501550b560538a2104660e2c52842ab815202b40758e29198109e652c823314a2029c61f8a2084df17fc438415f82be01f2119c083010201fc02e805900b6383c11980a714421bcc36d8a2d058a2912119c05b00ba01fc040808300b2383c0538a210db608cc3798a45149a28b411188bf1f9e3832133c4d91c1903ae30d862101d509962228ebf0ace0824293424f8f961fca124c763013108fe51180f2847b0bac104816c84671bb4520422581e6108417d4211858234aa0f8c2b9072a425a0f1c319049e33c422981d90be1078643e8a54814f01fc040805b0106016402e80a71de207843748a5083c301fc040805b0106016402e80a71de2078452a83d30dca29320f0c18909a503c600d80308163142c05840a780b6017403f80810106016470780a70dea2942053c05b01060174040805900fe029c4e180f114aa0f4c5268723148103c6053805b01060174040805900fe270c3938a4080c728f452c914123c218840318a34814f3b8452880a717a629343788a40814f078452a8083010201fc02e805900b6029c055ca4d0e62383a053ca41015628940f08a5511be085405388a501e228a416086a30756413437a8a5105be0c944158c75030f061c6a640ab876e28943518083010201fc02e805900b6383c05581f103e502ae13788df12b6078452a836d11be085405388a518921a8c37a8a5105be28e473e81931461029e10080ab014e08cc188830f0dee294450e927b1459078652081dd0de229320eec8250d461d6438c8791095606fe1cc8d948363047481b41a98842151a0c0c9f911aa27d20bcc04116922cb41c786ed168905c636d8b36829f2cdc36d8b2c828f010474f41318572339a08cc2bd013504263518ccc81db074c33d875f21550346197835a818f09441b440b7865a32ea045c07d1f7a324a02bc0e7037d0106596818902320e2c857402d867620ac1548c211aee08f40f38210801f328410c855f00822d240078a9524262cb2007c0c7016e08bc2af8041001e00b407888c518921f241b982af06822c845f887db04ce12a442083ff111a245c02b808b001607746b840c78abe01040988b45105e0aa40638a79179a34ea063c55f001e01040988b4503f2011c154812100aa0cf205fc2a9234502de2af813100822d1410c8b49118a328462487c906e60abc3ed8c8b02f2197c590834d06260e8469d8a7880af31243e483730fb6) (ReplayFast.packedGroup 6 0x2cd4030868f0996142c685421d8312087221cc4bf04f23c6a17ac2f50871087633c89cd087a11cc5498c530676321402a821d06762744130447396861bc45954447963e22ac6e38bc283cf079c11640659022313a012c0310c320094032804087f32a341314065a0fa019468687eb0e6242245e98cf880cb1fac73b861901221cc4844882b129201921dcc0e101d212221b0c92d00310196032851f1ffe02543af825123aa0d8438e84a507f249aa06ac3b901a90ce607b833888430c841efc2c518490ce619c83de84e30c9c8e283068473111c27b8472843f014419381290032087c11c807d084a11d425985428477044c719412980a20c9c26b807d1e3a108411c821b238a04a211cc23904e208ea26bc42509de11d2168c73b160d05f626582d116222024273817d004a14641cc8bb30a46135a28cc4cb05a23994588417d960e05f482f42d19bda05f6265878505a22c1c1e98518825720441a0812b02f9061e1928c750756061c82645198e4e2c42289c727160d132e0208b0709962c4439881891619132e27387b307a62dcc2654501808220ac63a84f5866a06aa274c1030d79139e273838b1621139e3088dec89c710bc59f417d9a1a363c0be87fe82570efc40084dd24e640140e0812a857f200415f871889af006c79e81bb076a13a2265c4cb08c1134e0dd83d3076a373c5ef8ba71c16072c2b182930eed132e71c8b0e826b04d40b544c785763342260c0a1013a194a24dc0670936174225eccb912022f6c3b18944896313fc3c844978caa12c2088c2c302211236079811b19a50b8e1718480878b082487c43bd812e151219fc6a30eda1c8217fc6d715f908f63d7823c85c723b4155421d843a3ac20f6c3c5126d05762468ba0828302841908e0d19bd027e10480b680cb050404f851f09261aa419f80648283027c0118167013a0b041de82fe81fb09448cc409f82ce027c8de816b077a223a04fc09f02d6147c0e181c1235a0574032409f8a3e05ac04f890d038646b4032849700f2059c1b5856103da388428f81671ee215240e081c301fa0b8c18440fd8a3e059c7b885430a9207040e180fd02820c220aec16706ca223c245917502ba01f2255c52d02d21712254cb1d15fe454430d806b161d1286033846681cb24ac072449f9bbe2b9a246c6092085122616a81dc88f72c9c1e98b2a81533eec0548832889f09e40ee40a9889e418a002c0050151016602c854088e301644ea446d80b23aaa1cdc005073502f600280590179041e0028059020d119e02c800508f510fe002805910910fb600283ec88730164399443180b211b20bac00500b205d20eac00500b2075220ec00500b22e4220cc0591351105e02c8890882300146b0440f80b200148e7437d80b20df2202c0051ae50ffe02c80051ab90ede02c8005191d0bd600282f4873b016420c438f80b23f421adc00500b23da21a7c00509c50d3602c8c7c867b00147a64317800a3c0a17dc0591e1d0be6002805913110bae02c80051da90b7e002805908210b6e00288f085b3001441b42d5800a20d2155c00500b22d7a141c00500b2211a13cc059000a218a139c00500b2210a119c0591081086602c885e80d3016403441e380b220e20eec0591a8906f60028e8883530164002885883171d7c38c41818e8237520bbce3d1b12188a0adc5b31dde2a22088c3071a060c0a047c581011d020e0418c7681f30a0c4d640eb8f66224c50d40e5800a0a04049843081571634055839c815b1f0c24640ab857a1ebc07c81a8811f13fc7c784bd011318e431e801880e707644f54007811e01ca002ca01000a283400386ed1421021e2248321115e2f246b6818a800b0014502808713c22804044828713d9022600386f31421021e0038f72810b366401fcc63202900ee2248581022100e61da81bc8013206c0f18272800f021c4fe8009052e001c01c89f4801300244f68d7d11fe00244f689fd007601ac207881513f227945ec89f111b223bc4ee403b93fa00244f68a19007627941988c3b190a00fc4f8403b93fa00ec5f4805913e223fc00389f50a1249a450c8621124e25bc0428987142a11542ee8999055a13d43ed86650942190201fc00713ea188401f86b3114e2604493882b1042283450a85dd080a125201dc00913da162c6d94039807600fc2ab84670c4200e2043c00913da1c4c68480ab1419002600486ef1401002600389f5000a281401d803f141a0f4c50a8009143201ac6ff89f90a2207742a8890b06620d9c4f2821913d1002602c800713ea00240028a0d1d5a27f41e98a150112021c01d8987007e18843e18557114e24ac4c0861f092a2804049873d1072251c3938756801300244ee8a01015a27f437b86ef13c219cc50640ad93e2280420b800713ea142401d803f0dde28341e98a15133223fc14b85511e46077401cc4c11431002601c830d08b2048402a8007000a2814500800913ca0c3c4f08223123d00e600389f513e2142401c803b1402105c67180e713ca00261988bd10dde2832003c00718a627840038c3713da1bdc500400581d6002400289f514021b7436f89ed1bf6278201ec21719e100461938962801303ac003c00710562832003ca010e62208450a4005800a286407580071022056c5064007815a27e4288803b007e03ac0ee855912162fec0028a190376))))) (q (q (q (ReplayFast.packedGroup 6 0x340dd80410a621f5c0c08101012206aa080c17d0baa142c0c0817501621f5c298800d03761154020865d13e633fc398882d171a2f7c536924d1a260f9c0804181816205d400685310fae0d640be89d91ed6142c2ea80e719de34fc4ba8d2d1cfa34341b6882d030d05d67d7800c827701840488bbf0af600c4351875911be1c344aa895b1eca2ea2080cd3d005a23fa058cd7d001902be19283ab030e0c1418183831a9a45d4496822c801b34740c4800c805b2fd446b87f3005a1fba038c61d17ea235c3f98281149e169c0d3843e805b0a042d285a7034e131421f400d84c2003401280b1005a02bc2988061027205f402087d708aa3dac83180710062116408087ef050204ec4ba896f1a7e229c4d1827d11b238f476181d482771d042ee87db1cb60db46868cd9058237bc1928c750422095c1b2822d126a0052080c53100c201043eb84550bba260469f827d0e620e6a057c041001a00b429880610162009413087d708aa17741d090b51302260c69f8dcd04fa1cc45e18f6b0736418a016c02d0a6209842ee8041001a009405881010fae0eac0d5402d805a1a8c018402d8fae14c41308041001a02c42ee802502020c940ba822904562f9c22a813b005a14040be8103015e010c22186cf0e8206bc79840af815e00c209dc7d70a620984020800d016217740128101064a05d411487bd0b32029468682c1200e118c8e2813b089a0bf40c086ce82eb010465281aa8203010419487bd0446040468d83090f5a0b1417981df022604f411080188203139468682230742383417989a50d4625bc12d8bf50fe902c608080b11aee40ac1e680a68163040400682610fae14c422a85dd016226044bf8d3f18921f6c1b682d31ab6036c29b83330a0e2bec04889fb04c502c600685310fae0cd4080831f05720094130804108aa05d40d687f30fde0e843a08a0b18d218ec23186a304520f3c8e2817d0ca2123c22684df09c202c46e141ad863e0ae45e080c918d20e846608fea82eb0c7c15c804106561fcc5e083a1019231a2080c53102020cd475e41018a6201840be800d004a09842ee87d720c601c449a86eb189609843eb90630a62018409c817d004a010422a85dd216a12541d08c6902063c8c02e83ba80e317743eb887305161eec5d18d80801b098402087d70a6211542ee807105960ae418f810100c205f430e800d04263674686887305161eec527892501620e8c1d28ed90cca3c0413c89c706ba2c9c0e4873d03b90036030800d18810406038826100821f5c29884550e0e15940f58175020205f41458d310e7d05d60388261008218742658101878600c2038c2610bba14c4038810112ea25dc69f8dcd02ea15940f58285053201020bac10112de2fd44ba8d3f00e2098402087d70a621154030817d04fa142c30e817516e21f8a080c071020205d40d6410184c217740f5810100621a8c5a789a51a1906b613080410bba1f5c29884550fb60db4030817d0a1618747b586eb2142236447f904d11ae36c2038c26100821f5c29884550bba0ca46ce8101054a1f6c13480710fa601840be861d06762b4c56b8a9914c61d1c0d688d886770984020853100c205f430e850b0fae11542ee833b138e2cc41ae827d11fe2fec69f8bf512520d345278281179e09e219dcbc3125634fc76c87e280e31f5c2988455008209842ee8565065601c43988ad11a2e0b2676c8b22854b010429889771b9a0a94195807110e6109c5e142a592ee37344ba8d3f0202010429887d300c20a660be827d0592187446c8bc315310a2e2ee8981130634fc6e688c907b902f607380bc84c30624471421d873e2054192835f042231d426e8f4283bf156c2cc8ff282eb029474c8d0c82c70ddc17540cf853229fa00ec601000b062400e81eb043a001468e8b4b003a00b6048835909e900165808b43003a2cac002864506762c7c36c802d1669017648588a717f626046a78537082605d2016c01d043a2bbc68e8b4b19d60b1480184e91679001668e8b4b00ba2d0c00e821d08aa2bbc19a8aad019e29dc0738005078e107c0b18d66800b087400e8d1d066a2ab457780cf14ee039c5498b2b09962c0487d8b43169601741878005085e00b410e8d1d1696017400e84550fde35f422e4163905a11743f740cf8b9a0072054c16306c900b63a08b7904b500760ef8b89003a32740678b34803b2b6c10e8aef005a2c045c481df1a3a0fe4265850b16562d2c5a1801d099a02a459a402d9712498c01640cf805a0fe456d821d15de2cac68e8673163e22ac6e38ba324c62c02016c1df165601540678b8904c22cd436c802d1685098615282c304c1033e56d821d1a3a0fe42658b2b17a600745c682b903be10f415286a3043a033a0efcadb165626340ef8ac505820ca4145843d1fe62a34801907f1372098221ecf5315b50a2e0ef8ac507f20a2a0efcb3d1656077c5e98eba83bf0874577843d1a3a0fe42238a931b7a2cf4265850b03be115455682af23da496447f88ab225a16547f9443d888e2a4c56d8b2b08ea2ab408082af087a1594239443d843a2bbc0ef8a770fa6039c21e4475888e2a4c56d8b2b0e0e11ce36e8b34888f2a2c56d43f9843a2e241acc09100c220741fc8223054a1a8c266879d246224140e08359025900765a18aef11560074223443d9a3a087422a8aef1656) (q (ReplayFast.packedGroup 6 0x1cf458340c184262a7c05f8b1102fa057c587821f04fa2c2409e87b512be003c55b81851f762c4c3518263161a1d6438c895d17ea094c45580c10e360bf458281a91892386c38089b3043211c4469829905870e9c1db429984262a7c05f8b1102fa057c587821f04fa2c2409e87b512be003c55b818504c62c347dd8b1312ba2fd414082991ced094e13e8b09027a084c54f80bf162205f4587821f0f6a257c0078ab7030a098c586875918923eec35187db06da1c6438d825900fe41320d4c0bf05a22c420c2c3af1b1505ee4af895d18922fd40d487ee827b2c1c09e81c1038605f413e8b09161e1bd43798a8518ca2b3209ec17d02be02fc588827d16122c3c09e817b0cae11445b1870d006105ee13e817b161104f60af827d030a2c2205fc27d161204f41298af3051605f4587815f160e098c5868825017e195c16186f515090b0e1548e2e817f209409e81c3036e02fc13e8b09027a094c579828b0426057c0528c5b156d0a66084829885172d340e5425382be09f4584813d0a9a06160bd8650827b0ca413e8b0902fa2c3c1098a9f02be2c1418f8b13027a2bcc0c28311150a13941118e7904a60a2c7068b0716c63f3c14c428b844622fc0968b550206138a129c2531302229c13e8b0904460e8416188bf020638045aa425384fa2c242728e7902be2c140be8b0f19820e8445f8b07058a0a620c2c13d15e609f4584831f16260ca40be8b0f04262a7c0af8b050f6a25745fa8297030a1e843d382af19820a0471e89a3087d06160be8b0f04fa2c243da895d027a2bcc18f8b1306520614586825309ca1bec542425397ea2c346c28b0b052e09f4584821302be2c1473c8461178a3304111874107421a846e2812c830b06144d08ae0830b05f4587827d161204f4579831f065209ac21781851616094c6828691160d061613e8b09063e084c0af86a3193a1d6438c80a51ade1c6c55b807f12e504f60be8b0f04fa2c2418f8b1306520a2c0be8b0f04fa2c2419d87b512ba2fd42728321010e088c73c8b070fe60ce41d082c300aa04f40c2433b84fa2c241098a9f02fa2c3c186831106262a145348223022e258c8398527207215ba19cc27d16120c0c19082231616307c779432984fa2c2430c815f063e39dc583817d161e09f458486f5150a021c14c431f901e2d3465e838c86071a8c1118bcb1c1a22fc09680f3023a40dc82842ed86fe0aec17682e9065a083a130c6a90e3108ee03f87188427098410983031616327411d43038606098c42b8b0c8607084c0be8b0f02be0c0c5798701160a14a410f87b512ba2fd40bd8b1319820e84815823a807b206401e430384260c0c0be8b0f04460a2a181c2b904c60bcc82a8b0d1c1a084c22888ea842705f41098b0e85e70c6415c830285870e840be8b0f061604b461782c1150a2a7c50b8ab6818305f4587821302f6057c0be8b0f162603041d082c316223eec10f87b512ba2fd471d87f30e8239dc81c8d6e858703041d0817d161e057c58986ab05861ed44ae8bf5052e008c1ea85071fae289c2a787f5085e1d046b742c3861a0b0c1148f3681831aac01182c31b4a08a40818303061a0304588831f156e396412c82f2818305f4587815f07aa141c7eb8a2701810c7e186817d161e1ed44af800f06322a7a0bdc17b156e0d9c586831f1dc505ee0af831f162205f4587821f0f6a257c0bd8329153d0cce8be82a286530ae41da88bf04750c7e1da880f004e313c8304175876a203c35b81c102e90bce81490368227044c2be415f82be0bcc5864301852a0a160e184dd0031057e0be8b0f02be2b34023828a82bf05f41428b0e80ff095c128807f003212147d1815e85fb095c128819b003212147d1815f237d0bce3008ee285b71cec0f140ff81fe4132169cc2f071235345b4421384262c2205cc2b9013617fc067882f10e21a0405c83cb00da06d60b68c59036902e615480b907c502ae0ec858904de19bc1c891db0156284a163ca1319190a963a5827908310a663798acc843f05f4587821f05173c34542423b950a05f47868b0e843f2c1c186817d161e1bcc36d8b63159a063c58441299bd24642065c58d067208ec0658051043e04a43d585210a3a140c210845681971634065423b839e08ea142c6f3160d09f60be8213161d09a669f88fb059e35d20bfc17f06f9098e3c2826182fa2d8c587425b933a2e640f6422189fe0c02109c6db160d07de583806b165907ae3da895d0f86268c253844e83a30b1c0fb41b582da0ef2072cc91020203920d7c2a907c630a46f281b518c504164af89150fa2173c76d819e81bb0acc08280dd188506b60848030830f1f0c49589751302024c33187db05b6128c1c7418185722e4a0bac3d119e104ee3af8790825f076418e837f07560f9441782fc819704a4065801882270044293410192ce37344ae8bf51815033e18c84fd09f238345c140498d4e1a940778bac801b00348d8804881630744089814a809302c400687d702ea04044148c53027605f42858181019e2b445368a890092039c187860519de34344838885075204ba067c181027605f42ea850b020200344148c5302ea02c40c389751a7e033c37b8a631a7a2e345b6418782fa17546968e7d1a1a0db40c34181820200344148c5301622a8c54c86f714f504ee080800d105202c4298813a8203) (ReplayFast.packedGroup 6 0x31845fd82f712be2da400e40258a5a01ac136802700d609b4160806b04da01d417b852b004a0dac12b8852804b0014016852d16022bbc035826d0f3e2d1c06c86a9092614ac30c807505ee0d945b483fd004a102c488842f12ce007413540758a561aa474d405780d601060028aef168e2c0406d8d7517f6257c136879f183a47c400ec00504da2d1c5568ea7002e139400e8d9a805b14b4035826d0b8a122c249816b1fbe0d12013c16b01b1009629686190b62153c21789db026a036200ec005168e327467b8b3480371da400c400d800a272c5618b3b02aa05441094005803601d400286a3001a0cdc0138bc105722e92002c01b003a2714002401d803a0092013c00d0532006a012c189182d0076131801d0312480200ec01d0a0e009c5f48025000a003400d80310572026c24b80ae804f006c0c482630a2202fc44186e3031900960c48be920c5007600e800d00360cc45f48c450312418a00ec00d00360f0419882630a9a10d468e8041003a0e8415c830502061554453898117d200140128189001a006c1e0804104c608744198b1b0dba06246c08004803b098c2a68189001a006c1e0821d003a2c6c0d18833017e00947d48004803b098c10e88bc80370b4c0068bd3001a3764129400d805a006c00e8057001a06ec0c4882d18a643d200dc02d1a1a009c13e80270082062402b801b04c611640168d0d000a003454d8aeb07f62b8c007892912fe03140128c2721ea361448e842d15d217244b640c580ae098c22c801b018a498c0ef40c58312015c002800d05fa009e40a801b076a009c03ac45f05a1015e00d87e5031200b43d9805722ae086440a815d0f6600b48ab821903762c6c03580bf065600142e780c480af015c131802d1a1a1ecc03a858701a600140d58025043201ac05f820309d6173c47489a481a701d42c3882102ba06ca03ac02d138a351c1224057803600b46868b8d00ae001439a80a500c30a2c18f405781e200b46868b8d14b6029200dc05710561edc00d806100ae1844035802d1a1a161c05240578036015c7d4800500c2098c0c686e310d5015e00d806100ae034c118807481a7035c0304075803601ac02b8fa9000a01040168d0d15420094279897f16fd015e00d8fa9000a01ac020826308b208740168d0d00ae461484f84f312fd015e00d8fa9000a197403086790049006e3d980bf00ae0b2432e8075153604e4069861d0432205400d81fb09a6280a0fdc01b07a63722069c0570592197403a8a9b0272034c00280f100ae01d454d800503f60b22069c65d02722b9c131821d07a6208457580d300361f7c02085c91db10bf601690f483f700b4686800f1252197413184590082309c308804c827300b468682af15ce098c10e813915be39ec0fd40758f6601d468e821880eb271433c87eb059219740168d0d000a33e416480bf04c60bf43718263005a34345548afd001e01d217ec0bf0592173c131802d1a1a2a9457c8b31001e24a46a042c980ae0b2417e8ae3046315d448190d704610bf62bd805704c6116406b82fd15d63e9467e42fd9b560072164c05705920bf406b8a9a85fb015c17e80d715cd0bf605f81bb0082015c17e802d1a1a0074007890b1dba098a17ec0d715bd0b2602b80bf04c600b46868ae315422c5c57a89c50a220014012800f121634d202bc0bf04c60874016800d0a16001400e882100ae2c5c8f187df162a172493040579a3a02fc2e580410c3a0b24020861d04c6172c006800507a6142c10e802d1a1a35ec5fd892917862cc41ae805715510b260068263043a0b2423d427d87160292131c27d04c62b24169c00d05a32fa400242639a3a09f413182d1005a34346be80a485a3098c0c4833484c718445f4826285330cc4622427d864a321413e88211d4509f6002832517a21e020acc08d02b1094e5b98004843b00b468687b30faa1f3c05f806b043107ee21a849f16e9074603580be80931eb402441b3805a15720cecbcf069d064e081895282571aa47da40d387a641e203ac90b00e902be2ba8d2e812b12b42a440658a3e0bdc64384910bea3f2c2e38fdf04a20c041b487ad1c6100b6032802d03f60ca2016c21d005a094a048c6ab03a100b604882c1005a1844018882b015d00b61928c7501a61f5c05f804100ca109c11885cf005a00c428e82c11b2e025408d402d864a31d41d587d700821f3403282c10682418c01885111b2e00b44b787db06da37bc8aa904c81a7035c032409180ca064c018406581220ca409582fd04fa0c941088c7500ca4714354803701220ca409582fd064a31d403291c505821aa43d884091b320b42032ce39000a00341928c7504220eac048832902560bf40328041085604e405f87c704fa0b041a08015209a24b41b5836d045a2e4c5e880d301f23e7c0d983e9105a22ac016896f0fb504ae1948e3904fa0244160832507563a6419c82d3033a2d3c5c9829880cb38e4002800d1bb20efc032812a867300140068ff91bc50ca671c8dc885fb14bc0ff42d1a06e1c6214cc0950d52123213ece39000a00346e04263800a00346ec42539c72001210fcd0d158508660208b48842711f423c848883db078c72041a997363eea0bec86703da045c32687e68183111400c40bf817e2c4406085131615057e0bd8625055504f631387790fdd030605f8b110182))) (q (ReplayFast.packedGroup 6 0x20946f240059bba32240bc81890d221cac0068219042e072c1d48005076e03143e5885701ae091c7b683b906390d2e18780d2848f32240c486910e560edc3e587290a1a091c015831703ba177c36f818b07721fdc4c08d3f117231441b84247863a091c41287cb07721fdc4bf88c506950ee64128cc506be1f7a1a5cc6f06950ede3e5850b0b9623ec7b6891907460e9425085a4875b177c46e43a9855e215c06b42178396085c6ee43a784a6444c05f439f9d662df48b28382801b072c6ee800d042f2684078400d9bba072c006821701f90c7636f818a801b072c0c481d10b9614440bc87d11bba1cac348854d04061ae46a7925911fe235c2d284331ad2087c15a800c851f00c41478bbd16550a3e0188bbd00ad037e06f802e839705e40ae8723018500b60168bbd020900b60e5802d076a313c50140498d4e1a9415c831d238a400c024402d805a072e08286a30ed63dbc0e5426b960205441358aee839700e43b58523244e332c0e58d2683df18640f7425b889235b425d42179016085c12d41ef8baa142c444410587520e9c55480d7020a07bc3da839f074e485455441ef874e00f4554410583a20ea41d38aa9222a2a9c0f78aad007a2a844cf8a9d010204120f7c9671b9a257414b895f17f60ea41d38aa9154207444d08dcf007a2a6c54e81ef0b9635d4191828f14bd0ea63b981430c023e321d3c78504e50e7e18681ef903213041da839f0ca60a8c0db8309060a0fa40f782a9189e08b21cfc3b510321d9c40041058a221cb4082426d85960c4c136800f14ed0e6e14b8bf50a1218846ba89a31c7a0a0417d82aa87271a9c1148d4284cb15e4044826500310a465c0829110cd044e044811280bb18a402e40038562000a056c62101590e3e3d68bac871b1684309438b8b42195a1c4c5a10c1d007e2d0801e80431684010416f8b4205ba05fc5c5017d0e0e2e080be82d305a405f437d8bea02fa1bac5f9017d05860b080be82cf059c05f436b8bee02fa1b4c487017d0d7e2fd80be86bb191c05f43598c6e02fa1a7c633017d0d3631880be868b17cc05f433b8bde02fa19cc5ed017d0cde24880be866b190c05f4331890602fa196c493017d0cae24580be865314b405f43258a4a02fa18fc51f017d0c2e3eb801d1c350c063eb801d0fb50bf63c280ae80bb144402e419f8f8e067a001c003086106be19681ae85e31cec207416386ea058a05cc32d0171016e157805a85a70d044d240b58a4202d2168c3cd07910b261918658821f03cc087427198323222045c585011500ae01583b8820f03cc13840018002041a15fc143072500be017841c85330ec47bc40ab865e02aa0b2c57302c90a5618c8e02849b1d8c1264289901a0a22145c76319d10a16256840080ff096403f427d8d4e1e3a139c45b01ad09b68fe821e84c728dc0a84017802e062a115cc630455094e2df80be8497170c05f42458b8e02fa115c6151986101c3d6810e843b1eb4353822b0d4a087211dc7cf0fe508c608b83da843b046c1854005800a3eaa109c00516c9080e00284a883f700142a541df800a15a202cc00500b1004e00280128383001434241bb800a278a0d9c005113106ae00288928353001483441a3800a3c2a0c6c0051961062e0028a908313001458e4179800a2cea0aec00516810556002883082a300145a34139800a2b6209ac0050b3903f60028afe81e3001457640d7800a2aaa069c00514e903160028b328187001459440af800a2d42054c2e107620bc2041c281082d01d673f851101863ddc47e891b0b4d01ae2bb80f71ce5019626081f48083114c58c402d9032280a00ec01d0a5201ac858402382d602a200ec005003a02fc3e38fbb00461dac59a8b470eb61b844344023805a00747dd808300821aa438d82570396114c15f871909aa0a8c0118c808083001400e80bf0f8e2cac5a38fbb0082148c02b4041803a3eec041802d004605ac70a81cb08a613541518c81010636bc7dd4023800a007405f87c71656008c5a3808300821a8c02bc6db1669010611d871a805b00740d48082804b09cc4a64023803a3964041401d80d609b400e802302d20964355871b003a01ac136802302d205ac0b38161004a2fac2de86ab23b23aa403e80191c0a397a011c01d004a462200ec06b003a0194011401d80d609b40b58041003a39d4296834500ca00b200ec06b00ca0104035826d1fbe122c5d5801c808301ac136816b00821244388871506d63d141d6404180d609b402085c717d614b2020c06b04da05ac02b84dd049614b425585c921fa3f2c180836b04ae214c15180d9008201963e1817880af094444782950e3e1eac14285c6804b01ac13685b900ae05a4354871900d609b402b81690d5216e40b390bd00d609b402b81690d5216e40b084db0049015e2dc806b17d609b2016c02d00d609b402b81690b722eaa02bc06b04da396400e402d80d609b43548493005a008e011801c805b059c0c58027800a39a2012c9db096a441c03e401d80d609b400e802d004e0092016c52d190e171417b848b092605ac23f402595de01ac136802507560014035826d02d61e845a38b6906ca2ab41b681cd238a29da012c6a9092614ac03a81c121790076035826d005a009c00e8024804f3f2c03285f501f9007600280db0b9201ac136879f168e2bbc02b8537183a) (q (ReplayFast.packedGroup 6 0x6fa01dc141007611a40024141807603842348062826b074c1d983e8807703844d0813501c20aa44128141007609f42248df50a4e0e640a98c630f32382427b801882a733cc79081de82830384075c2a901d504d607082a9008e03ae190812702a503860058135000901065fd891724d20382005c0eb0016203c1da806100820a241fa92331cba0b8463d867680c3373c40783b5100213740308141246a1df465f8231053a17f44118c568283203c19083b51b9e200426e846f1e7a23343ef82a3036e0c1472383e503e61c7c257839880c30c846e78061044605d2005c00b168a1bb4596411580be2e4c1d98bd7047d004e3e6835c8017002c593811500261bcc56b80450425004e0058b27040e002c08a832300262c9c300814102c202bc57e8b1b05fe2ce434887cb155213941118ac102ce2bac84e900b1d8a10bc6bf41678196060a0b0c127015d050608a80af06460efa09ac303015d04561098115072a029c0574115842618040058b1b14e62aa469c895d17ea2c9c190801307822ce43e58691113602bc272811505fe2bf484e824f0a220dac1d08351117e0b1409a4115810e06ea005c21300160e5437680a70dc22c8a085c29103ce2e02005c60100161bb40858abb014a02bc191822303760b140288327027d042e3708b23018313941094011822e004408a82e1018101fe11d83a101de040c79386ef1595004600885810a4e2d5a02fc8bf044603bc7849037047d002e30081fb0dda2c545368aa315ca039c189900100162aec109807f0281002e69c8967193225745fa895f19422fec18980e713761f3c02f874b149626bc1578a53055609e414181cd1b222274428887b06de081470782fb0736002c29e810b082a345203fc385075625cc1608def1fee340412b807f02c105061908385075625cc1608de91a020504914806d04b905860b3816102d20ca400c807d0d521c6426e835e84ef186430e83250acd07ee30086ed162a29b45518d3912ba2fd41de8b251b0a186430e907d144e0dac0fd827704a63e545be43bd8dda18041e080a5077a2aea1e0c0af06420efe1d181ba847f1ebc351823e877b0b041d583851fee3fa21ddc50b0b96230a17ad1c1002d0386070853882671f343148e3d13820a041d0843f117e04ca070c0e105e900ae01586b085c7187428587cd12be25744b3810117f624545fa835b1b9a0eec29a85a50502175c1f782e28777176c3c3412397ea0a0414b8bfb0a1238f479186b3122e3a14155843f056e0ad4379841707da10e4091866886bf0d7c0d7429f8d4a0a7a1dccf9915450e0e0b3835907050ede192834d0acd06c61db81b10ede02220d8c3b70362325a1dbc6a3089235bc2f5852701122d9a1d4ce07015d0e8e35183de873f0d6400c4025804a1d5a1b8d115000908fe5b5823f0f61090658a86f3159d07ee1b8838304a615dc1208c1503f50e2619580bf041f083c0b3875e864f084c193839286e30c7c615825286a30c7c1a88544867f3a9419f435d91aa1fbc30e8af486ab0d243314351863e0e9c1cf85428693186c30e8b02836b30cc4e08af482df06d403e40d9847a01e415c83c50a92108c08d91e501b243c40b7431d826a04440da423d8a3a05b411e8111843604420d1c6dd03450c4636e80c484df07642c4826e857b01cc2688c7a852708a408842678f4e0d242d342619dda26f41338b9c849b0cdc12942478d563bda076c33b02b20e4415380ed07d508ce15e8fd9012d08763d686ab0d52103210bc32b0e3d083e1008e5902d108061968260822b073c08a40a38e620572011c0a30d46396438c8337065a0cac17b80191fbe008a0f8c7ef193e198a08ac1150b0238ca00dc81901aa20641548de51c5a006a0e5c337069e094a072c95d17ea18742e780e4835f0cac12941a585960c4400b419ba2ce45341824005800a18046ee415986760d1403e40ef844604b2074c2a105261e5a041c4f9069e1a1a002c0050185019e3d387a101fa080c0418552804318740c3401f8f4e1e8430e8c390fdd00166ee81cb000a38d410f400d8042007c0774005801a072c6ee80050312086430e83be800b05e46ee81cb001a085c1d485310d22001403380d702b203a20cbc35d066a00620acc825072a07c486183bb035e1fa40cb838900f6083c77a8b8123d103a610c87cb01fa142447e89111e4e040c6c687cb11f6260411d406784321f2c39587290d22062464483bd00ce1d3c3a880e901fa142447d868b118e301c48892691e4e078c17582ab034a0d42074c7510e9e1d043958729191203a40ac8825048e062c100837103c60aac0cd86f70272093465c8e0d043a00620acc691248503a628583be80cf0ef410c87cb0e561ca43488c8906aa019c07483a30a1e143418e87f703fa26044bf88b9118a21941b8835100d208cc479888d02b235421d1c2190f961a447b640e98d22062464483b680cf1f2c395818919120e8c1d283bf0a16172c1dc80d300ce2364233867480cf172c28580e91232019a1dfc82507750d5610c87cb0d22062464480fd0a120d5447d868b1eda25046038b5b24d2130c17543bd84321cac348818919121c1441283b707771f843ef835f07310ee6093818b0dee096c09c40e981d234fc45c853b0d7e0dc218ec18919123db43fb83171302077469f88b90bbe0dc435f83fe848f) (ReplayFast.packedGroup 6 0x2cf4351842121be0b041d5917f02660ca41148def04ea024200dc00b1ed6004600d83710036030c01180c5040a008c00d80c500c60864027818901e2035c061806f005e0044026402f801600742a68459018603143478219061a05442ee80d701a60c3c0c582a9005e20146c98325000a01b4005801d0a1a143c069868f02a21774644800f00b624a449c897f03f207f45e7887f046e0cf402c821511c21d5421d86c680df002c00e868f02a206242ee8c89040603f4284839d116e28ec3f9828102ee10fa011c01b018601bc0058063003608640a8802301e1013e00d804f0272030c188801b009e030c037c13902ba00ae190802a809f006c031804f01e1013674c804d043d013e1b8800b003a054406180d70312013c06282190dbe062c34785dd005e01bc069801101fa142435c925880df002c00e81510312177409080e702e60db41b9821f075604a4826402f80160c8415481510bba035c06187a7055e0ac4159821f00de0ab429a926901a600bc028825f1dc901be00e88ff1a7e01c44ba803103021f6a036c21f169e0eac35491e4809f0dc4027405586420202027c00b04320544011c1890bba030c0028109030603f402e81928037008c572801b037d008e00d8023061a01540278aa280ab008c186801b01b6013e0d284690057043402a8223037208aa011c00b003a018c3c28023165641ec58a8aa30f6a16b44af8abb189200c43ed8701222a0db459682e302d1008e00d8023222a0502011c01b08d2018c00d87b512be036c3c2802b001e090437985dd0e4e2b74558803105c6008a015c00b022a006e015830d00362a6c57281a50102348200dc00b0056018c186804f165641ec58a8aa3021e069418982a9010229b4591806f00da006c596406d803a2bdc58a89bb20fa06f43f786c50d86402a027c00b00c600ac186804f034a0c4c1548103222a20641da8c5700da3f2479790168207018c015830d009e0694040805702e200ac1868063009e06940408313020600440a3c6db14dd040e0158063009e069418680810206043c36d801d0bba0aa457c908b0a121abc494897f03e1043e00e85dd059e0b346548d3282071b6c58b408188421a94087404f877204145578081009e0b041628f828103096c04382f4809f002c5508aad0bba267c0408a9d030e229c37a8f2314f6040c827402b80562b940058aef15361ed44af800f1566370437a8a808057002c00e80630f0a058401589bb165641ec58a85ad0f6a2aec4af8967189206546e687db00620db41bc8701222a11c42518b2d1b8605a2015c06302c211640158785009e44540188056809f002c00e87b512be25744b38bfb189232845fa8dcd00ae1cf41bd804f13621b6c58b9139166e1cec080887f199207b4073846d0cd5013e00e800b0f6a257c624837b0e7a2fec3d382b1056600bc36d91390a6900ae03181610056074488a876110320d9c285804f028e0734607414780161bd46f28a92809f002c15790a68057018c0b087b512be2fec6508147009e003c39e802b035a0752015c7a30d2a00aa0eac01d1a0a245c55a850b00c3008c018404f828e013c03186c102c21164043800b003a2c7c5a587b512ba0a5c5fa895f211a43ec5808f0704d60a0432d8917044e38f41fb800103a9013e031806080571a4c027802a828f007403187b512be31245fd81610f4e0abc15882b300c2051c39e837b005e14d429c85dd0062253c12d800b2106079c89f41478016139456240618016051c0848060828f002c3da82630dea051c54380ad1505058655087b500162ab40828aaf006202b454e81090771044e41781d9191a17c40898a1280c705840618063018a07cc102c6dd027107ee1d5821e83bf034c18781de83e7058403180c5018607ae36f81df808e062a0c0c36d02d3083c826416180c611a4031804717c9015e005805680c706041b8806302c205a409382c682c3060406181df03d6058409c41eb8016077c0c080fd043203c4061815103cf060c0c985d500b9077e0c08004839b007400790cf122d06fe3798ac8836700743da895d052e2fd471e81ea830306cc0a981808367060403187590d461b3c22180f30109064e3ac86a303060fcc36741838eb21a8c36788df088608a4079832917250606018800b165605d402f811482eb002c1314169988e319c631841a82cf04e40618161993a057637b818a82a732740ad4141806204fe00581158de62b6a070caa301b71bcc54c40238eb2008a03fc00b0389018e4178063018601dc0c580050dee1d64258813880ef20bc1548321026a08aa031c063193a056c3ac822080c7002c0318055021a01dc5c4406380be002c030c03104c5017e41782a9044610841908353026a1b24475401d803a002e300800a80771b7c37b80c5097a04e2005c05f10ae017c71a803b00be20940058061076a313c5f2406180160294748403b8076017e00582128083011c234400b80160aa44128d950732497c3ef403b80c60012005c0af0016001430080610016086401d80fd008201fc08a805f0f5e0c7c1d08193209d01fe01d83210746088c02a811102da060409f40418c0200ec19083a30016018410c84e5043e1f3c1018189018603f4644815d01e206cc284807f17f614e406d90c301ae0abc020407f921625fc03f403b81c200ec15488251bea)))) (q (q (ReplayFast.packedGroup 6 0x1c9c1a087850356069c0ca827902da05cc03f8cb500d100ee39381788057000c08a80c30146000c0618011005603140618115000a1a8c084803b0122062a015c21903121b7436f81390316032c00280d30056035a019c115001e25fc11d83a123cd00ae38086df03161b743c2811519121aec015821f0082048c4ba896f11722fd4019806882470454644802b043e1cec39e8785061601a44c18dcd024612e41608e2705324532091cc890f0a04540f68dc2811b02340e381ed0ccd01a6040861d0b9e1cec39e81ab034e07b403482ab124e048a0e2c92b130206ac0d381ed0556048e0b9866680571cec39e800f005625fc04081ab14960bac1558755028102461548090803b007409141bf803a099a072c01d01c906f600e8cda8017002c1c64075803a01d20bdc01d02f506e600e8438820300740804071803a01c20dac01d1b6d012e005804a8363002c1b141ab803a293a0d4c01d044d069e00e82808343002c6de419f803a1dd2013c00b004d065600e87a88327002c7ae4185801642320c1c00b03510606005900e82ef00744d14173803a06820b8c01d116d05ae00e887e82d3007447d4161803a245a049c01d0125057e00e8cc082bb007466741558016273a0a8c01d0fdd050600e87f0827b00742d24133803a1fca093c00b02a904560058150821f002c53b410d80162bba083c00b1685040e0058b1e81cf002c5a540db80162b6a060c00b160102fe0058b2a817b002c54940b380162b12034c01d0c3a2fd43f988d70e761cf42e78069010223cc15581a7016601c2020c51d00fe083c17b83350081020639e82da805700741b982af0bc6038c0b94003800e02bc005800316561194015405b863e0ce4129402b8056002c00e8003162a2cac5968785000e2c8c55189bb0022016c83e8af70f6a388c4af895d211e1d346248915001e2fd455d87f30f520e840b6807f0a22078203fc06d041e3f7c8cc836504a205ac03e832d06ea02fa02dc00b00062c545958b2d000e2f9415487b500b61874040405b800600443da895f0a3a01fc005800316562a8c008800f00de2aea001c00b000e000c36d805a8007000c00380ae80071b6c00140b3803a145c2e784810b5101ce00e85cf00e1014e1078365051a0bdc0cb8041866e0912001c053000e2cdc6078bed003a0044298800700821e145528003162e11a42b98be5001e2af4039828106420eac13b844123c901ce00e800700821e145528c490e7a26fc58b873b0616003c0f189470e4e04f43da801d137e078c467878502be0b0a001c01d137e2c5c8458af90f6a257c4ae8967192232845fa8dcd01261cec39e828103ba01cc3d3841103fa000c16b86f3080a1f6443f4073803a0a5c5fa8e3d235101be10791bf00db0df41c4405b966a3c6400584651669010600380af0057001c020802a80a7001c02b404da39a01cc15e8fbd1c1a0a9c717402b97ca001e01581d1009a016c58a8053222a1a8c3b581bb0d9e381c217800715ed016e01581db00a7002c0e2804d8dda00ac026805b00da06ec58d89c703a200c439d86ad0ed60ea40298afc80db1194015405b809a00ac0ed8030809b00ac0ba800b07e22d0a015c02b0f0a01340dd4055801641da026c02b00aa1cc4026924100b31a8c21040558016201c015404d835600aa017c00b140500ae026802b00aa008c3da895f001e00ba02ac00b00b20136109804d02ea004418f80310d461d641008ce0809b01540268b27193a01fa026c00b00aa016c5a5804d1689016e3da805b0056257c0078055005e0aa403786c100da06b4048c0311a921d6466b894b16f101b600e895d17ea0d740da87ed01021c9c0368af4810300744b38dcd12ba2fd42e781f080df257c0078063005d01b600e829717ea144431488d5134638f4140802480c700c43ac8f9080b70154005805980462d0a02ac055165a002c5938b2b0d820044018870102b6042400d800b003a2bdc314851116562c542e787b502020d6c4ae40558022002c13182130dea056c35680310e76266c084801b1506014c543401b905e006c27f8d1880a7067c3da402b80162a8c55687310055013664e803080572aa455180230dea29ea011c0550055006e2c28073223e014c63182391ba20a8400c4011801600440d48011015e002c00d8aef15ca00446d4401b80160074008801b00462cac83d8aa3009a069418984e514da43cc09382d315ee25d4284826900b61dea026c00b003a2cac83d8b15164e1ed42d6895f21e6065439c873700621a8c0268b2d03ee06143b581ee809b002c00e8b2b12be31243ed836d006225745fa8a530202383c140861d0099008e008805900460694111877b009e0b14059402380c6004400d805900da0744011406d8e62271c58d87b5200202f44af40238022016410981bb010e008a031c00b0022009a02dc68d084101660058a328037002c008801b1bc501368bf83291bde096419f8fe08037002c00d881b0022182c501401b802202bc00d80110375006e00d8011009e01340058b2b0f6a257c00780c11575013e005830d034a0c4c2728421058a088c1d186a70d4a22fc08383a114ee29e41368a7314e243a2026c01b0022008c00581b11405008e00887b512be2574011800f04261bb4017c4e51581008e00e800b052e2fd40088b43169643ec5808723044e) (q (ReplayFast.packedGroup 6 0x1864597882f019e03b434381d30275009600083190572399c0308be505fa11a404d823d00f6022c01287b480c3000418c82b91cce2be418f80af17ca11a4154809b09f601ec0458b171aaa388a02dc5e706ee0c0202bc00100620c7c19c81cb0632013c5c182a1065600641ac805a809b0e8470681330c320932023c6db157900d60058e7d02fe39aa019c001009a0c640234011806a0044019405597e62c92019c00106320ae40578be508d200cc14c85790212028c13280890ad90146154804f8002033c4178319026a00e4018404d80020c942bc81491d9a0eda023c0ed012100e63af8796806b006c5f2800105720a64057846905520424022814f0f6a259c64c8997192211a40578011008e00d40188325032e15bc08e8038808f1ed44b38dcd12ba2fd44af8c4917f625a436d8abd162e2b9c39e85dd1916292c0b5873b03c6077435c86bb0d5a0aac178853502821e9c18b827b04fe218201cc75f1bb60062015c33709bd00460088be4804720bc000851d0ae203ec0a480231c1a0ec431c824321a607942ff820b2131008e00080cf063214742b880fb05e62e0c03d81e501d20222008c0230022000415c85710a3a03ec01e80b9053200e484c81070056015201ec001041a08247de816e8023008c008803980020c6c2b8851d02920ae414c809b011200642ff80d90a7e13c422583d904650046011803100020ce41a6805b00220cb408c40238046006a015c37d032e0042011c0230a3a00aa01ac00b165a2c54010c5cf004100960128b16805700c4014c001057207fc6cb809721b1008e23480010ae60ae404d8109004610945e3853f023a0e2c267846a804700042b982b9053204240cb853e80170b2c0004007876a22fa001c3811c39000600180010305000e0058023007200d401181050016000c01580068007008c1da81050016000c01481a4806b002c0118105076a00d400181a5044622fc07790670f5a404c199922680470004011827280570c4c0008a730df2298a011c00300160004027877a8037015c05f40178c5e0e9411d4011864a06ba005c0af0003008c005800100ee005c00891c10696035a008c0010016008c03b882f061a076400885f1003616241378a13029a02c407b8c6300e1008e015837100560864000800b0046005c06b830f01a60624008818d00de087c74c806101f900ae00580010046069408280010016008c0d282f5061a029454b82c10422401c11491c50d4a0214070400b8056050c005402b8002002c88a810500560694002402b80020c3440c83b50552315c1f48191001e3984401400f8552206401e921501aa38bc329400b8016003c01580c50186081406b81df000100ae005800f0022030c01583110271003e00783b8805720bc026400f8016000418981a5001e29bc0008313034a0144007c82f055234ec0ec8e0d09f200442c483968017002c0238219031203f4101806901a6035c00080c50022030c36e80c319120454007821f00560012007c68f055e003c1b9819f12fe04cc0ae82f905e225d445c81690a2a0b640fe82dd01c60202034c00b008e03140618205040603f422c80c30022062410c80d71912045400080cb014a087c0d8802b8d1e1e1403485cf0a2201cc39d873d12de0c2c0158301038a0b340b44047877200040d28313002211a406580e48017002c03580c501860004186803301ae034c187818b008e0812035c3b90016000418680330201014636d8a6c8067023c089400b80160624062821901ae000400880c300a2034c187818b013a18740198205021215cc0b28bc70a7e13dc0354033a3ce00cc0fd409d81ae0004069830f0316081408485730a7e065c14c80f3044a0dd405a4051861a045c7768577173a136408d838b013a06dc0e1814b061236ec028822f034604e208dceed032e045c74c80a9043d042622084451c1a479a005c3b9000200440058101862603960a38a6c80d704741c5400b80020c3408b8eed1d3209845ce84d91c1a3b7c079806b01ca065c164801900160aa40c0829a81cb0b8405481a5152d028e0e9882f09fe028a06ec50b0baa129c3da8fc502e2257c0b191f2814718f42bc868881230c941a681cb04a60d5c196856f023a095408d4063905e020c70683e8804b173c4b38dcd193225745fa8c910c3a03940a881a7020205ac70f802502f6061a000c0910002000c06181150022018c0c5801b0dee04e2048c0010006030c06286dd03d604e203fc383041e072c1b0407180fa469c00c404187562e12000c00301860454051800306e2000c000818280571cf439d830b03c500a616288be8003000c01580fd040608640c480d70022024406180c5000a000410f86df03161b7407e82030432062408a8c890e7a1cec35d804112fe260c62489151b9a0c2c0148c8903ba221c10f81390f0a03f41018189022a032c03480d30b9e023406e8157037901060998195074205b4020807f0616178c288807112dd000636f818b0dba04e407e82030432062408a8c89055e003c485897f035604cc0d3815101960bc436280d312ea155c0cf88b9000207f45dc409180de087c030c6c10f0a030c08a8c89000a1c9c03086a30eb2173c288871908ee04f448c89151236229c4bf8977034e05441858081128e13243ab406f80460292034c31f00dd010639d873d03ba) (ReplayFast.packedGroup 6 0x28ac1a181b4803b000c01181090532065c02a84f7003a001200ac003018a005400180c3063e009c0148178804f1c9c0034015802a000c10280c2802b00b4035401380063222003c1150007000c0138007000605d405f86f3050e036a001c031007a000a003c00308d22f94057800700360124031804b00e613ec02681650029000e0038011000603fc02f40098012004c00d820f018e002202cc3a102bd00f601e80770029010604082aa807b001c017c0110082051402c4015800e006c006802f00b6004400183ab209a0054096823507c60f846f4867f007901de28e80070022003403b8b4e800303b40004077843a0002039c2ed0001002e005818680e3033c000406981560002031c09f0001017e098800080b702dc00040598332000202bcde70001014e14a8000809b025c000404b81360002024d1df000101160228000808703240004037a2e60002017ce67000100b618c800080572da400040238572000200dc2bb0001004e1c3800080230dfc000400d86360002004c15900120ca403f40098002083c12c8e750d56085c63640038002001c004812f000e000c004801100020cbc1bf81d1186a0ebc263814501f20bbc1f080f5039e0032008c12700020cbc1bf83ab07c603e40204003801205d4004815b0002001c004832f06fe0aec1d580490062000c6f7824705d200dc09b400f80020c941bf82bb00a500260008007008a139423440078022001c004804b0026006c232802a8013001c0ba8001000e004c004800b0026001c00781bb005a0132007c013000e004488a81b0800f004c00780010572001c15f80ae801f004c00780010572001c011400f8286003a015c73114e60c5454740138026084c015801303760164017402b802602ba011c0450199004e00980230056010c05e86f5017d010e00980230056015c0ad402b80020ae4111904b05520264124861500863f3c6cf829e8047004c00880230056006c009802302b606b4009402b804601240ad4023810e03aa00dc0bd062a043a009c0130035006600082b9013617fc05c823d00460aa4417813500c619c402d82e100320cc412590a30055016e08f80151f3e44ec04a824a8027004c5f2404b95120c5453640478002013c02382b9105e0a84153804b02b201f40e0806107ae00641988f110495013e00080cf105e07642f8804b0d0e0cec0ac8391054e0342025c34f073d004e154804f002500ae6bc813080272f940a7800b00b6012c02f801117ba0d242e7801304e2061c6b180e51a7e229c6e981251cd62582009c0010572026c02d804b069211a427d80310002173c154802b1c1a1e543a080130a0a260c1b68dcd13a621b2025cbe508d2016c02f8011061a012c018832b00f60aa4015806880df256c11b4069822204ac034404b80b6017c008830d006201bc025832d066e01a600082b90532044405d8294809700041c8806900960e9c098404b80020ae4025406f80020ae404d837d063a01ae00082b901360df411e82a9084a152403782e5046e086c035809680df000411e82b901360df42128549046601ae1b483a680bf00040228468802f0c940508335066e005c126405b97ca11a400082b905320154154802b00610156000914d052900ae27b875d0f2900763ae802a802f064c0fa4011802e01ac008401780b6005c08386ed017d005e02d80bf027e016c00b810d017e1e1407380b30022007402a805f0dea02f202ac50b017e040c30e85cb0f6a2fb4171895f18661a4448a81bf02c1007600e805f02e9007608687b512be25744b38dcd17ea040c05f878501ce055401f81a100aa03040c2815f0352007202ac00105720c641c9832900e2021c02a8bb7071d005e02d80bf002e04fa02ac0a9032e01ba00bc01100020c640248055031e100c149816d002d01c6000831905723044563819a80b7016c018406f80020c6415c8307185e15bc1d988b280b7016c0dd805b02a60042035c00b0059016e02d803080d3000419482091391016e00886a30842016c1094065863e00a2030c82f03a60d640e0405b8022015e01f80308087029c000403f80020ae418c83930d461c34145803f0886010c14a404980020ae4024808480ab412425e4011802202ba026c0010572290c6cc804d00621f7446682c9045a489c3558e56802300440009115051d01360be8000808f0004417831900f2075c1a28b8301063832012c00106320ae44338de702161d7416882e68043002c01040179bae0002008c01b0002004418c802516462cb455d8af71376011c57287b5015a0374284895f12ba2c540b88c4917ea016c4c5801703660a9412f872f164e056459280cf009e0a840268b8300fa38341a78634809b20bc0ac832b03ea12dc3af828508520d640e9926d0381011e0008011004a2cb459180470dce2b440268585015e02e45f2404d80162bdc31489bb162a173c3da8c91030d011e00083190572399c0128b2d16460c7c02383390f6a25745fa804d0dc2015c593404d8742013402a4047801626ec0088af715762cb45918b1520fa388c3da87410ea61d54847895d19222fd40498187002e17242f08e0f04be01f4195806504a5009600083190022011c36d89bf166e2be40128ae70f6a129c056850912be257458b8c4917ea05dc39e805b002e0bac0d982a51f8a04cc0a087511662))) (q (ReplayFast.packedGroup 4 0xbac0b181c90369002e00180070026030c39e873b001625fc4c18c491b9a322c04680408017001c009873b0e7a292c09981b905e20bac4bb81c916b9002600180c3000200340628003043e1e14011800900961264005400d800600ec003400b8006001c0098219031218742e780c30d1e03f4288802102e2229c0b48e1100ea34d415a843705aa0b6447a82f909da057c65983548013008c025807b001a0aa414c80550eba121438e81e900dd0006001800900160014016804f00e220bc000803300c2011c01c40098006002c00780090009003e0058003000a00b4034801900c9002e0098003000e030c10c80c50312002c00b80f1003a0e7407e800f00610076001801d041e003c015805901f9005e0058017005d00760018004802f000c005831f0036012c0368004802b00dc00883ab209a04a4017400b800e004c001821f03120314061868f0432005407885dd0e7a005c07e82030a120e74005816902e2292c0d38d3f114e0adc15a82df075a019a00bc007003a0054018802d0046005c02b80551c1a014c24e8042803b001c0018189002a03c42ee821f0186031400e8139000a009c07e82031745009e011829900aa005e3ae8016803b000c0098007031203c42ee80c501861a3c10c804501a6007407e82030a120e7400581690476) (q (ReplayFast.packedGroup 3 0x241a0801b0022005407883bb11fe25bc39d873d0069002600180070026030c00081890b9e086430e800d018a1a3c3c2821f001203c428580170016048401280fd073a01740b88f2300ea292c0d384168017000c009800701e2142c10f81890c3a173c061868f01a6002c010850502d20d1c00f40178006004c0038219031203c400b81390a1618742e780c30d1e011401080d31a7e05a424d8e6b12420ad439e80de802f000c003801301862e1c69f802080130024007c0030316031400186df0185002e0018013000e087c30e85cf01861d4c3aa873d0e76002c007823b12fe260c6248dcd033a2fc2007c013000e) (ReplayFast.packedGroup 1 0x400181828003000c0008005007e059a000c00306e2003c0008051000d000600380130006000406182190312)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  intro h32 h44 h52 h54 h58 h59 h64 h91 h96 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u116 := (R u52 Z2647 52)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3259 u123 123) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,(R Z3965 u114 114),Z860,Z860⟩,(R u65 Z1676 65),Z2367⟩,⟨⟨(R u7 Z286 7),Z3434,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1130 7),Z4037,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),Z2482⟩,⟨⟨Z472,Z3708,Z472,Z472⟩,⟨(R u91 Z1365 91),Z4130,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2059,Z2700⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1509 96),Z2258,Z2857⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z3303 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z3981,Z931,Z931⟩,Z1721,Z2388⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u96 Z1198 96),Z4055,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1918 6),Z2511⟩,⟨⟨Z527,Z3746,Z527,Z527⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4146,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R u121 Z2098 121),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3908,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1534,Z2276,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3327,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1009,(R Z4001 u114 114),Z1009,Z1009⟩,Z1774,Z2418⟩,⟨⟨(R u1 Z379 1),Z3585,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4086,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1968 7),Z2594⟩,⟨⟨Z569,Z3805,Z569,Z569⟩,⟨Z1428,Z4162,Z1428,Z1428⟩,Z2154,Z2806⟩,⟨⟨(R u71 Z730 71),Z3928,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1575,(R Z2325 u125 125),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3380,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u52 Z1811 52),Z2444⟩,⟨⟨Z431,Z3644,Z431,Z431⟩,⟨Z1296,Z4114,Z1296,Z1296⟩,Z2011,(R u52 Z2652 52)⟩,⟨⟨Z616,Z3860,Z616,Z616⟩,Z1471,Z2201,Z2837⟩,⟨⟨(R u1 Z804 1),Z3945,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1634 96),Z2343,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3291,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z3969,Z873,Z873⟩,(R u65 Z1684 65),Z2372⟩,⟨⟨(R u7 Z294 7),Z3443,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u71 Z1146 71),(R Z4041 u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1884,Z2486⟩,⟨⟨(R Z495 u27 27),Z3716,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4134,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u57 Z2067 57),(R u54 Z2707 54)⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1513,Z2262,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3307,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z939 91),Z3987,(R u91 Z939 91),(R u91 Z939 91)⟩,(R Z1743 u114 114),Z2394⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3517,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u96 Z1207 96),Z4059,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u54 (R u6 Z1925 6) 54),(R u121 Z2531 121)⟩,⟨⟨Z539,Z3759,Z539,Z539⟩,⟨(R u91 Z1410 91),(R Z4150 u114 114),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u121 Z2106 121),(R u54 Z2759 54)⟩,⟨⟨(R u7 Z701 7),Z3916,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1559 u27 27) u32 32),Z2300,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z161,Z3335,Z161,Z161⟩,⟨(R Z1027 u5 5),Z4005,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1780,Z2422⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u121 Z1261 121),Z4102,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1978 7),Z2632⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,⟨Z1440,Z4166,Z1440,Z1440⟩,(R Z2168 u122 122),Z2814⟩,⟨⟨Z752,Z3932,Z752,Z752⟩,(R u96 Z1615 96),Z2329,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4023,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1832,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z440,Z3656,Z440,Z440⟩,⟨(R Z1318 u122 122),Z4118,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2025,(R u52 Z2656 52)⟩,⟨⟨Z625,Z3864,Z625,Z625⟩,(R Z1479 u125 125),(R Z2219 u123 123),Z2841⟩,⟨⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1638 96),Z2351,(R (R Z3210 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3295,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z896 u114 114),Z3973,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1698,Z2378⟩,⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1892,(R u57 Z2493 57)⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨Z1390,Z4138,Z1390,Z1390⟩,(R u57 Z2076 57),Z2738⟩,⟨⟨(R u70 Z673 70),Z3900,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1518 96),Z2266,(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3311,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z966 52),Z3993,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1748,Z2409⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3524,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 Z1225 57),Z4078,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1944 70),(R u52 Z2545 52)⟩,⟨⟨(R Z552 u44 44),Z3767,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u96 Z1414 96),Z4154,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2117,(R u54 Z2764 54)⟩,⟨⟨(R u71 Z714 71),Z3920,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 (R u91 Z1565 91) 96),Z2304,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3351,Z187,Z187⟩,⟨Z1039,Z4009,Z1039,Z1039⟩,Z1789,Z2429⟩,⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1275,(R Z4106 u114 114),Z1275,Z1275⟩,(R u71 Z1994 71),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z590,Z3833,Z590,Z590⟩,Z1454,(R Z2192 u44 44),Z2821⟩,⟨⟨Z772,Z3936,Z772,Z772⟩,(R u96 Z1623 96),Z2333,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3413,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1095 70),Z4027,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1849 u116 116),Z2468⟩,⟨⟨Z451,Z3666,Z451,Z451⟩,⟨(R u91 Z1349 91),Z4122,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z2039,(R u52 Z2660 52)⟩,⟨⟨Z633,Z3874,Z633,Z633⟩,Z1487,Z2250,Z2846⟩,⟨⟨(R u65 Z834 65),Z3957,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1650 1),Z2358,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3299 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z3977,Z925,Z925⟩,Z1710,Z2382⟩,⟨⟨(R u71 Z309 71),Z3485,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1187 u32 32),Z4051,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1905,(R u57 Z2502 57)⟩,⟨⟨(R u91 Z512 91),Z3737,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4142,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u57 Z2083 57),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3904,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1523 96),Z2271,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3320,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1001 u116 116),Z3997,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1763,Z2413⟩,⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4082,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1958,(R u54 (R u52 Z2553 52) 54)⟩,⟨⟨Z557,Z3786,Z557,Z557⟩,⟨(R u96 Z1418 96),Z4158,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R (R Z2141 u44 44) u58 58),(R u54 Z2768 54)⟩,⟨⟨(R u71 Z723 71),Z3924,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1570 96),Z2311,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1048,Z4013,Z1048,Z1048⟩,Z1799,Z2433⟩,⟨⟨Z417,Z3632,Z417,Z417⟩,⟨(R Z1292 u58 58),Z4110,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),(R u52 Z2648 52)⟩,⟨⟨(R Z602 u5 5),Z3841,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1460,(R Z2196 u59 59),Z2833⟩,⟨⟨(R u96 Z784 96),Z3940,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1629 96),Z2339,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3424,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1124 7),Z4031,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,Z2473⟩,⟨⟨Z463,Z3696,Z463,Z463⟩,⟨(R u91 Z1356 91),Z4126,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2045,(R u52 Z2664 52)⟩,⟨⟨(R u6 Z642 6),Z3879,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1499,Z2254,Z2853⟩,⟨⟨Z845,Z3961,Z845,Z845⟩,(R u1 Z1659 1),Z2362,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3260 u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,(R Z3966 u114 114),Z863,Z863⟩,(R u65 Z1679 65),Z2368⟩,⟨⟨(R u7 Z287 7),Z3437,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1139 71),Z4038,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1880,Z2483⟩,⟨⟨Z474,Z3710,Z474,Z474⟩,⟨(R (R u91 Z1370 91) u123 123),Z4131,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2061,(R u54 Z2701 54)⟩,⟨⟨(R u6 Z653 6),Z3885,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1510 96),Z2259,Z2858⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3304,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z933 91),Z3982,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1724,Z2389⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3501,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u96 Z1200 96),(R Z4056 u114 114),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u54 (R u6 Z1921 6) 54),(R u121 Z2525 121)⟩,⟨⟨Z528,Z3749,Z528,Z528⟩,⟨(R u96 (R u91 Z1407 91) 96),(R Z4147 u114 114),(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,(R u121 Z2100 121),(R u54 Z2754 54)⟩,⟨⟨(R u7 Z695 7),Z3911,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1549,Z2283,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1015,(R Z4002 u114 114),Z1015,Z1015⟩,Z1775,Z2419⟩,⟨⟨(R u1 Z382 1),Z3589,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4087,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1971 7),(R u52 Z2595 52)⟩,⟨⟨Z574,Z3816,Z574,Z574⟩,⟨Z1429,Z4163,Z1429,Z1429⟩,(R Z2164 u122 122),Z2807⟩,⟨⟨(R u71 Z732 71),Z3929,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1576,(R Z2326 u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1065 6),Z4020,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1821 u44 44),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z433,Z3645,Z433,Z433⟩,⟨Z1307,Z4115,Z1307,Z1307⟩,Z2016,(R u52 Z2653 52)⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,(R Z1476 u125 125),Z2203,Z2838⟩,⟨⟨(R u1 Z811 1),Z3946,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1635 96),Z2345,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3970,Z876,Z876⟩,Z1687,Z2374⟩,⟨⟨(R u7 Z295 7),Z3445,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1886,Z2487⟩,⟨⟨(R Z500 u27 27),Z3718,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4135,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u57 Z2070 57),Z2712⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1514,Z2263,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z3308 96),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z942 91),Z3988,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1744 u114 114),Z2396⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1212,Z4060,Z1212,Z1212⟩,(R u70 Z1935 70),(R u121 Z2532 121)⟩,⟨⟨(R Z549 u44 44),Z3760,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u91 Z1411 91),(R Z4151 u114 114),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u121 Z2107 121),(R u54 Z2760 54)⟩,⟨⟨(R u7 Z703 7),Z3917,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 (R u91 Z1561 91) 96),Z2301,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z162,Z3337,Z162,Z162⟩,⟨Z1032,Z4006,Z1032,Z1032⟩,Z1783,Z2424⟩,⟨⟨(R u65 Z399 65),Z3602,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1269,Z4103,Z1269,Z1269⟩,(R u71 Z1988 71),Z2636⟩,⟨⟨Z578,Z3824,Z578,Z578⟩,⟨Z1450,Z4167,Z1450,Z1450⟩,(R Z2169 u122 122),Z2815⟩,⟨⟨(R Z760 u32 32),Z3933,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1616 96),Z2330,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4024,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1846 u116 116),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z442,Z3661,Z442,Z442⟩,⟨(R Z1319 u122 122),Z4119,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2028,(R u52 Z2657 52)⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1480 u125 125),(R Z2220 u123 123),Z2843⟩,⟨⟨(R u65 Z828 65),Z3952,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1639 96),Z2354,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z897 u114 114),Z3974,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1701,Z2379⟩,⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1895,(R u57 Z2496 57)⟩,⟨⟨(R u91 Z506 91),Z3724,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1391,Z4139,Z1391,Z1391⟩,(R u57 Z2078 57),Z2739⟩,⟨⟨(R u70 Z674 70),Z3901,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1519 96),Z2267,(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3317,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z3994,Z972,Z972⟩,Z1751,Z2410⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3545,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1226 57),Z4079,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1946 70),(R u54 Z2547 54)⟩,⟨⟨(R Z553 u44 44),Z3769,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1415,Z4155,Z1415,Z1415⟩,Z2124,(R u54 Z2765 54)⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 (R u91 Z1566 91) 96),Z2306,Z3052⟩⟩,⟨⟨⟨Z188,Z3353,Z188,Z188⟩,⟨Z1041,Z4010,Z1041,Z1041⟩,Z1794,Z2430⟩,⟨⟨(R u65 Z409 65),Z3611,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1280,Z4107,Z1280,Z1280⟩,(R u71 Z1997 71),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z596,Z3835,Z596,Z596⟩,Z1455,(R (R Z2193 u44 44) u59 59),Z2823⟩,⟨⟨(R u96 Z775 96),Z3937,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1624 96),Z2334,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1097 70),Z4028,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1850 u116 116),Z2469⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,⟨(R u91 Z1350 91),Z4123,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z2040,(R u52 Z2661 52)⟩,⟨⟨(R u6 Z635 6),Z3875,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1488,Z2251,Z2847⟩,⟨⟨(R u65 Z835 65),Z3958,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1653 1),Z2359,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3300 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z926 91),Z3978,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1716,Z2383⟩,⟨⟨(R u71 Z310 71),Z3486,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1193,Z4052,Z1193,Z1193⟩,(R u6 Z1909 6),(R u57 Z2503 57)⟩,⟨⟨(R u91 Z516 91),Z3739,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u91 Z1403 91),Z4143,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2086,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,Z1525,Z2273,(R (R Z2911 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3321,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1002 u116 116),Z3998,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1768,Z2414⟩,⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u121 Z1249 121),(R Z4083 u114 114),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1962 7),(R u54 (R u52 Z2554 52) 54)⟩,⟨⟨Z560,Z3787,Z560,Z560⟩,⟨(R u96 Z1419 96),Z4159,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R Z2142 u58 58),(R u54 Z2770 54)⟩,⟨⟨(R u71 Z726 71),(R Z3925 u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1571 91),Z2317,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1051 u69 69),Z4014,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1800,Z2434⟩,⟨⟨Z421,Z3635,Z421,Z421⟩,⟨(R Z1293 u58 58),Z4111,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),(R u52 Z2649 52)⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,Z1462,Z2197,Z2834⟩,⟨⟨Z787,Z3942,Z787,Z787⟩,(R u96 Z1630 96),Z2340,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3425,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1126 7),Z4032,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,Z2476⟩,⟨⟨Z466,Z3697,Z466,Z466⟩,⟨(R u91 Z1359 91),Z4127,(R u91 Z1359 91),(R u91 Z1359 91)⟩,Z2049,(R u52 Z2665 52)⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1500,Z2255,Z2854⟩,⟨⟨Z847,Z3962,Z847,Z847⟩,(R u65 Z1670 65),Z2363,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3262 u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3967,Z868,Z868⟩,(R u65 Z1681 65),Z2369⟩,⟨⟨(R u7 Z292 7),Z3439,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1881,Z2484⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,⟨(R (R u91 Z1371 91) u123 123),Z4132,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2063,(R u54 Z2704 54)⟩,⟨⟨Z656,Z3886,Z656,Z656⟩,(R u96 Z1511 96),Z2260,Z2859⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z3305 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z935 91),Z3983,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1730,Z2390⟩,⟨⟨Z315,Z3509,Z315,Z315⟩,⟨Z1202,Z4057,Z1202,Z1202⟩,(R u6 Z1923 6),(R u121 Z2528 121)⟩,⟨⟨Z530,Z3756,Z530,Z530⟩,⟨(R u96 (R u91 Z1408 91) 96),(R Z4148 u114 114),(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,(R u121 Z2102 121),(R u54 Z2755 54)⟩,⟨⟨(R u7 Z697 7),Z3912,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1550,Z2297,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3331,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1017,Z4003,Z1017,Z1017⟩,Z1777,Z2420⟩,⟨⟨(R u1 Z383 1),Z3591,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4088,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1974 7),(R u52 Z2600 52)⟩,⟨⟨Z575,Z3817,Z575,Z575⟩,⟨Z1431,Z4164,Z1431,Z1431⟩,(R Z2166 u122 122),Z2808⟩,⟨⟨Z739,Z3930,Z739,Z739⟩,(R u91 Z1578 91),(R Z2327 u125 125),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4021,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1827,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z434,Z3651,Z434,Z434⟩,⟨Z1312,(R Z4116 u114 114),Z1312,Z1312⟩,Z2019,(R u52 Z2654 52)⟩,⟨⟨Z619,Z3862,Z619,Z619⟩,(R Z1477 u125 125),Z2214,Z2839⟩,⟨⟨Z814,Z3947,Z814,Z814⟩,(R u96 Z1636 96),Z2346,(R (R Z3208 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3293,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3971,Z882,Z882⟩,Z1693,Z2376⟩,⟨⟨(R u7 Z296 7),Z3446,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1889,Z2488⟩,⟨⟨Z501,Z3719,Z501,Z501⟩,⟨Z1375,Z4136,Z1375,Z1375⟩,(R u57 Z2072 57),Z2713⟩,⟨⟨(R u70 Z668 70),Z3898,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1516,Z2264,Z2893⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u96 Z3309 96),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z3991,Z947,Z947⟩,(R Z1745 u114 114),Z2399⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3521,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1216,Z4061,Z1216,Z1216⟩,(R u70 Z1938 70),(R u54 (R u52 Z2542 52) 54)⟩,⟨⟨(R Z550 u44 44),Z3762,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u96 Z1412 96),(R Z4152 u114 114),(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u121 Z2109 121),(R u54 Z2761 54)⟩,⟨⟨(R u7 Z704 7),Z3918,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1563 96),Z2302,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z163,Z3339,Z163,Z163⟩,⟨Z1034,Z4007,Z1034,Z1034⟩,Z1784,Z2425⟩,⟨⟨(R u65 Z402 65),Z3606,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1270,Z4104,Z1270,Z1270⟩,(R u71 Z1991 71),Z2639⟩,⟨⟨Z579,Z3825,Z579,Z579⟩,Z1451,Z2170,Z2817⟩,⟨⟨(R Z763 u32 32),Z3934,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1617 96),Z2331,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),(R Z4025 u114 114),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,Z2462⟩,⟨⟨Z443,Z3663,Z443,Z443⟩,⟨(R Z1320 u122 122),Z4120,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2034,(R u52 Z2658 52)⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,(R Z2221 u123 123),Z2844⟩,⟨⟨(R u65 Z830 65),Z3955,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),Z2356,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z3297 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3975,Z898,Z898⟩,Z1704,Z2380⟩,⟨⟨(R u71 Z303 71),Z3472,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1156 71),Z4047,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1900 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z507,Z3733,Z507,Z507⟩,⟨Z1395,(R Z4140 u114 114),Z1395,Z1395⟩,(R u57 Z2080 57),Z2742⟩,⟨⟨(R u70 Z676 70),Z3902,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1520 96),Z2268,(R (R Z2908 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3318,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3995,Z978,Z978⟩,Z1754,Z2411⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1234 57),Z4080,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1949 70),(R u54 Z2548 54)⟩,⟨⟨Z554,Z3771,Z554,Z554⟩,⟨Z1416,Z4156,Z1416,Z1416⟩,(R (R Z2138 u44 44) u58 58),(R u54 Z2766 54)⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 (R u91 Z1567 91) 96),Z2307,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z189,Z3359,Z189,Z189⟩,⟨Z1043,Z4011,Z1043,Z1043⟩,Z1795,Z2431⟩,⟨⟨(R u65 Z411 65),Z3613,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1286,Z4108,Z1286,Z1286⟩,(R u71 Z1999 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,Z1457,(R (R Z2194 u44 44) u59 59),Z2824⟩,⟨⟨(R u96 Z777 96),Z3938,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1626 96),Z2335,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1851 u116 116),Z2470⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,⟨(R u91 Z1351 91),Z4124,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2042,(R u52 Z2662 52)⟩,⟨⟨(R u6 Z638 6),Z3876,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2252,Z2849⟩,⟨⟨(R u65 Z837 65),Z3959,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1655 1),Z2360,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3301,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z3979,Z928,Z928⟩,Z1718,Z2385⟩,⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u96 Z1194 96),Z4053,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1912 6),(R u57 Z2505 57)⟩,⟨⟨(R u91 Z519 91),Z3741,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u91 Z1404 91),Z4144,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u121 Z2093 121),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3906,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1526,Z2274,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3323,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1003 u116 116),Z3999,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1769,Z2415⟩,⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u121 Z1251 121),Z4084,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1965 7),(R u52 Z2557 52)⟩,⟨⟨Z562,Z3789,Z562,Z562⟩,⟨(R u96 Z1420 96),Z4160,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R (R Z2143 u44 44) u58 58),(R u54 Z2771 54)⟩,⟨⟨(R u71 Z727 71),(R Z3926 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1572 91),Z2320,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1053 u69 69),Z4015,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u52 Z1802 52),Z2435⟩,⟨⟨Z424,Z3641,Z424,Z424⟩,⟨(R Z1294 u58 58),Z4112,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),(R u52 Z2650 52)⟩,⟨⟨Z610,Z3858,Z610,Z610⟩,Z1466,Z2198,Z2835⟩,⟨⟨(R u1 Z798 1),Z3943,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1631 96),Z2341,Z3200⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3427,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2479⟩,⟨⟨Z468,Z3701,Z468,Z468⟩,⟨(R u91 Z1360 91),Z4128,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2051,(R u52 Z2666 52)⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1502 u32 32),Z2256,Z2855⟩,⟨⟨Z854,Z3963,Z854,Z854⟩,(R u65 Z1673 65),Z2365,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3263 u123 123) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z3968,Z872,Z872⟩,(R u65 Z1682 65),Z2371⟩,⟨⟨(R u7 Z293 7),Z3441,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u71 Z1144 71),Z4040,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1883,Z2485⟩,⟨⟨Z481,Z3715,Z481,Z481⟩,⟨(R (R u91 Z1372 91) u123 123),(R Z4133 u114 114),(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2064,(R u54 Z2706 54)⟩,⟨⟨(R u70 Z661 70),Z3895,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1512,Z2261,(R u54 (R u52 Z2860 52) 54)⟩⟩,⟨⟨⟨Z35,(R u96 Z3306 96),Z35,Z35⟩,⟨Z937,Z3984,Z937,Z937⟩,(R Z1742 u114 114),Z2392⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3512,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u96 Z1204 96),Z4058,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u54 (R u6 Z1924 6) 54),(R u121 Z2529 121)⟩,⟨⟨Z533,Z3758,Z533,Z533⟩,⟨(R u91 Z1409 91),(R Z4149 u114 114),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u121 Z2104 121),(R u54 Z2758 54)⟩,⟨⟨(R u7 Z700 7),Z3915,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1555 u27 27) u32 32),Z2299,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3333,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1022,Z4004,Z1022,Z1022⟩,Z1778,Z2421⟩,⟨⟨(R u1 Z386 1),Z3593,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u121 Z1260 121),Z4089,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1977 7),(R Z2620 u59 59)⟩,⟨⟨Z576,Z3820,Z576,Z576⟩,⟨Z1434,Z4165,Z1434,Z1434⟩,(R Z2167 u122 122),Z2811⟩,⟨⟨Z746,Z3931,Z746,Z746⟩,(R u91 Z1579 91),(R Z2328 u125 125),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4022,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1830,(R Z2459 u64 64)⟩,⟨⟨Z437,Z3654,Z437,Z437⟩,⟨(R Z1317 u122 122),Z4117,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2022,(R u52 Z2655 52)⟩,⟨⟨Z622,Z3863,Z622,Z622⟩,(R Z1478 u125 125),(R Z2217 u123 123),Z2840⟩,⟨⟨(R u65 Z821 65),Z3948,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1637 96),Z2348,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z3294 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z894 u114 114),Z3972,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1695,Z2377⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3454,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1152 71),Z4044,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1890,(R u57 Z2490 57)⟩,⟨⟨(R u91 Z503 91),Z3721,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1389,Z4137,Z1389,Z1389⟩,(R u57 Z2074 57),Z2726⟩,⟨⟨(R u70 Z670 70),Z3899,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1517,Z2265,Z2895⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u96 Z3310 96),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z3992,Z951,Z951⟩,Z1746,Z2401⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3522,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1223 57),Z4062,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),(R u52 Z2544 52)⟩,⟨⟨(R Z551 u44 44),Z3763,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u96 Z1413 96),Z4153,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2112,(R u54 Z2762 54)⟩,⟨⟨(R u7 Z706 7),Z3919,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1564 96),Z2303,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z164,Z3341,Z164,Z164⟩,⟨Z1035,Z4008,Z1035,Z1035⟩,Z1786,Z2427⟩,⟨⟨(R u65 Z403 65),Z3608,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1272,Z4105,Z1272,Z1272⟩,(R u71 Z1993 71),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,Z1453,(R (R Z2191 u44 44) u59 59),Z2820⟩,⟨⟨(R u96 Z771 96),Z3935,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1622 96),Z2332,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3412,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1091 70),Z4026,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1848 u116 116),Z2464⟩,⟨⟨Z450,Z3665,Z450,Z450⟩,⟨(R Z1321 u122 122),Z4121,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2038,(R u52 Z2659 52)⟩,⟨⟨(R Z630 u69 69),Z3873,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1486,(R Z2222 u123 123),Z2845⟩,⟨⟨(R u65 Z832 65),Z3956,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1647 1),Z2357,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3298,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z923 u27 27),Z3976,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1707,Z2381⟩,⟨⟨(R u71 Z308 71),Z3473,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1163,Z4049,Z1163,Z1163⟩,(R Z1901 u69 69),(R u57 Z2499 57)⟩,⟨⟨(R u91 Z510 91),Z3735,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4141,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u57 Z2081 57),Z2745⟩,⟨⟨(R u70 Z677 70),Z3903,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1522 96),Z2269,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3319,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z999 u116 116),Z3996,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1760,Z2412⟩,⟨⟨Z368,Z3564,Z368,Z368⟩,⟨(R u57 Z1235 57),Z4081,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1952 u118 118),Z2551⟩,⟨⟨Z556,Z3773,Z556,Z556⟩,⟨Z1417,Z4157,Z1417,Z1417⟩,(R (R Z2140 u44 44) u58 58),(R u54 Z2767 54)⟩,⟨⟨(R u71 Z721 71),Z3923,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1569 96),Z2309,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z1045,Z4012,Z1045,Z1045⟩,Z1798,Z2432⟩,⟨⟨(R u65 Z412 65),Z3620,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1291 u58 58),Z4109,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),(R Z2646 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3840,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1459,(R (R Z2195 u44 44) u59 59),Z2829⟩,⟨⟨(R u96 Z781 96),Z3939,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1627 96),Z2337,Z3158⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3422,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1120 7),Z4030,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,Z2471⟩,⟨⟨Z460,Z3690,Z460,Z460⟩,⟨(R u91 Z1353 91),(R Z4125 u114 114),(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2043,(R u52 Z2663 52)⟩,⟨⟨(R u6 Z641 6),Z3878,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1491,Z2253,Z2850⟩,⟨⟨Z840,Z3960,Z840,Z840⟩,(R u1 Z1656 1),Z2361,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z929 91),Z3980,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1720,Z2387⟩,⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1196,Z4054,Z1196,Z1196⟩,(R u54 (R u6 Z1915 6) 54),(R u57 Z2506 57)⟩,⟨⟨Z522,Z3742,Z522,Z522⟩,⟨(R u91 Z1405 91),Z4145,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u121 Z2096 121),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3907,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1532,Z2275,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3325,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z4000,Z1004,Z1004⟩,Z1773,Z2416⟩,⟨⟨(R u1 Z377 1),Z3581,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u121 Z1252 121),Z4085,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1967 7),(R u54 Z2560 54)⟩,⟨⟨Z566,Z3803,Z566,Z566⟩,⟨Z1421,Z4161,Z1421,Z1421⟩,Z2144,(R u54 Z2776 54)⟩,⟨⟨(R u71 Z729 71),Z3927,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1573 91),(R Z2323 u125 125),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3378,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,(R u52 Z1805 52),Z2439⟩,⟨⟨Z425,Z3642,Z425,Z425⟩,⟨(R Z1295 u58 58),Z4113,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,(R u52 Z2651 52)⟩,⟨⟨Z612,Z3859,Z612,Z612⟩,Z1468,Z2200,Z2836⟩,⟨⟨(R u1 Z802 1),Z3944,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1633 96),Z2342,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3433,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1129 7),Z4036,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),Z2480⟩,⟨⟨Z469,Z3707,Z469,Z469⟩,⟨(R u91 Z1362 91),Z4129,(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2054,(R u52 Z2667 52)⟩,⟨⟨(R u6 Z650 6),Z3882,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1508 96),Z2257,Z2856⟩,⟨⟨Z856,Z3964,Z856,Z856⟩,(R u65 Z1675 65),Z2366,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
