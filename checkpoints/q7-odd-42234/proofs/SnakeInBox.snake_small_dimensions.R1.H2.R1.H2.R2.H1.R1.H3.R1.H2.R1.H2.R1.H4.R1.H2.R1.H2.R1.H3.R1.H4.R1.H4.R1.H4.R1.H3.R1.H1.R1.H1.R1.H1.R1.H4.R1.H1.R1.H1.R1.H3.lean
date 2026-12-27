import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2464131 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 15436226662) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956079) (lf 6510321697)) (node (node (lf 1695919) (lf 3440955) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 12885491776) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 66527500754985)) (node (node (lf 1269787) (lf 3195245) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 139654620758136) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989319) (lf 62129856929895)) (node (node (lf 35736342749209) (lf 15436128358) (lf 35736342749209) (lf 35736342749209)) (lf 33539064422427) (lf 104576584825608357357961242) (lf 16712007864))) (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 89464347790445215167578120) (lf 119856968712216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 17114325179) (lf 15772475619)) (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 15704342600) (lf 12819243183) (lf 12819243183)) (lf 15503843527) (lf 132506789404841)) (node (node (lf 120409073868947) (lf 3375481) (lf 120409073868947) (lf 120409073868947)) (lf 12416606375) (lf 53331750412361) (lf 132507192090855)) (node (node (lf 6644080675) (lf 11275395112) (lf 6644080675) (lf 6644080675)) (lf 855787295844221098) (lf 53332555817037) (lf 17181941980))) (node (node (node (lf 1368199) (lf 3359011) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 125355600674856) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 1044961022799544484)) (node (node (lf 117108257235091) (lf 3424597) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446953) (lf 126458467762266) (lf 62126769446953) (lf 62126769446953)) (lf 120410416455883) (lf 7181262891)) (node (node (lf 85837127663781805736280084) (lf 3359103) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339638497305) (lf 6241820693) (lf 9372026984762366017742)) (node (node (lf 1351717) (lf 15435874311) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 121510733455565) (lf 141304358887615))) (node (node (node (lf 1679517) (lf 3260715) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 131953475846196) (lf 129205167055019) (lf 129205167055019)) (lf 13624713411) (lf 127008828350631)) (node (node (lf 10671562903) (lf 3539297) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (lf 630853) (lf 8389484645)) (node (node (lf 6375596059) (lf 12080685108) (lf 6375596059) (lf 6375596059)) (lf 16711622825) (lf 6510256153) (lf 1153054011731607728)) (node (node (lf 125906229502117) (lf 12080021521) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138589) (lf 69825498701855) (lf 141303956250817)))) (node (node (node (node (lf 286739) (lf 3293449) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 16643981329) (lf 15503515811) (lf 15503515811)) (lf 11732417495893935505438) (lf 7181475939)) (node (node (lf 401425) (lf 3309887) (lf 401425) (lf 401425)) (node (lf 3288719403) (lf 125357211287616) (lf 3288719403) (lf 3288719403)) (lf 8412670172895966150788) (lf 62129454227497)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608667668) (lf 14027448519) (lf 62129856897071)) (node (node (lf 53328528777241) (lf 16107217008) (lf 53328528777241) (lf 53328528777241)) (lf 94905178124558541550600218) (lf 122610379350219) (lf 8389615707))) (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 128653061865496) (lf 97318121824421) (lf 97318121824421)) (lf 17114325151) (lf 15772442787)) (node (node (lf 12013756563) (lf 3424585) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 17046683720) (lf 16040452267) (lf 16040452267)) (lf 5436416069) (lf 136904835899561)) (node (node (lf 981886983818403986) (lf 3473785) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819259543) (lf 62128917192777) (lf 140203907735783)) (node (node (lf 6644129827) (lf 12483354682) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 68725718605901) (lf 16980345020))) (node (node (node (lf 6198790635083801870468) (lf 3211559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 136350717116456) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 61029808365607)) (node (node (lf 99516339658901) (lf 3391835) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645356941328) (lf 138553095848026) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 129207314784459) (lf 131407411962059)) (node (node (lf 14832345243) (lf 3473791) (lf 14832345243) (lf 14832345243)) (lf 66524816023593) (lf 14765695124) (lf 9372026984762097385646)) (node (node (lf 55528357437477) (lf 16107044871) (lf 55528357437477) (lf 55528357437477)) (lf 95507501207548606221221916) (lf 139103053766813) (lf 140754603065534))) (node (node (node (lf 385041) (lf 3244337) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 105565599039546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235375299) (lf 1044962122311188646)) (node (node (lf 1302679) (lf 3342691) (lf 1302679) (lf 1302679)) (node (lf 3959840803) (lf 131956831289446) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 8389484589)) (node (node (lf 10805829783) (lf 12885991488) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 8120967241) (lf 811091)) (node (node (lf 8412526040113556504708) (lf 12886089792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971885) (lf 14967070927) (lf 1157563659344281792)))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 17046683665) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117051) (lf 6913024067)) (node (node (lf 1450129) (lf 3440961) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (lf 56629748359235) (lf 66528037642313)) (node (node (lf 102815008792731) (lf 3441009) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 14966972619) (lf 61030076833871)) (node (node (lf 87046200935750735069642768) (lf 16912523388) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559963) (lf 122060556427466) (lf 8523833403))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 128104447402121) (lf 139648178307096) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238779568160) (lf 6778806309)) (node (node (lf 29139004465171) (lf 3457359) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 126458065109076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 1080992019110461608)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 104465954128022) (lf 5704933443) (lf 140203907735727)) (node (node (lf 12013838499) (lf 1105992) (lf 12013838499) (lf 12013838499)) (lf 35738222026781) (lf 53332555767837) (lf 69826438225983))) (node (node (node (lf 368657) (lf 3375401) (lf 368657) (lf 368657)) (node (lf 10994736881380318609451) (lf 105565196386356) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033730115) (lf 13208364209916567142438)) (node (node (lf 6641530511650192507012) (lf 3277149) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 15704342624) (lf 106114751766697) (lf 106114751766697)) (lf 129207314768067) (lf 130857656139978)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 12953526453) (lf 14966907031) (lf 13577312605488242360368)) (node (node (lf 95119098552483) (lf 16912449543) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 995415378645057692) (lf 141304359002353))) (node (node (node (lf 647199) (lf 3391797) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 12483035194) (lf 3288703013) (lf 3288703013)) (lf 55530505150531) (lf 62129454243941)) (node (node (lf 84626873552489231146975240) (lf 3457381) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12148170899) (lf 131957099724906) (lf 12148170899) (lf 12148170899)) (lf 990906280989769924) (lf 8389533773)) (node (node (lf 12819095707) (lf 14228168788) (lf 12819095707) (lf 12819095707)) (lf 106115288604825) (lf 1549304248150851608) (lf 1859763)) (node (node (lf 56628003282983) (lf 14228267092) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401697948) (lf 140202699612319) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 102264782405656) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117039) (lf 15504023779)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 14630469704) (lf 7449468967) (lf 7449468967)) (lf 12027736542807803314182) (lf 132506789404901)) (node (node (lf 120409073885339) (lf 3359091) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 16040845519) (lf 69826438291535)) (node (node (lf 864779649745649808) (lf 1187847) (lf 864779649745649808) (lf 864779649745649808)) (lf 105015911276715) (lf 120960977551514) (lf 2072701))) (node (node (node (lf 319495) (lf 3522847) (lf 319495) (lf 319495)) (node (lf 8560118009301034123428) (lf 11274879016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421873) (lf 128108474425509)) (node (node (lf 46732801187861) (lf 3342673) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 138552693194836) (lf 62126769446959) (lf 62126769446959)) (lf 58829979607107) (lf 7449960523)) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 12470404363979179180050) (lf 140203773485263)) (node (node (lf 15235080355) (lf 786439) (lf 15235080355) (lf 15235080355)) (lf 68723570860085) (lf 68725718556701) (lf 14093884496544365527102))) (node (node (node (lf 630829) (lf 3522857) (lf 630829) (lf 630829)) (node (lf 129204227498147) (lf 12080382004) (lf 129204227498147) (lf 129204227498147)) (lf 5570617411) (lf 128108608643239)) (node (node (lf 1237015) (lf 3375457) (lf 1237015) (lf 1237015)) (node (lf 7084346957107568115856) (lf 17046683744) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1679437) (lf 1071985919098699946)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (lf 12953526441) (lf 14899789974) (lf 141303419314353)) (node (node (lf 125906229436579) (lf 10200743953) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021045) (lf 1826911) (lf 141304358904001))) (node (node (node (lf 1433735) (lf 3178809) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 131953878499386) (lf 11879686315) (lf 11879686315)) (lf 97926681115943859833552900) (lf 66528037642343)) (node (node (lf 828750302635278484) (lf 3457383) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550824099) (lf 136355548954736) (lf 12550824099) (lf 12550824099)) (lf 6376005711) (lf 13429734147099646853164)) (node (node (lf 14966841503) (lf 1089632) (lf 14966841503) (lf 14966841503)) (lf 9150449853405299277976) (lf 51133398212635) (lf 141303956185273)) (node (node (lf 96218610196643) (lf 1187936) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 6510338141) (lf 3326211))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 15704342545) (lf 15503532199) (lf 15503532199)) (lf 69823350956063) (lf 12986944728738600452128)) (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 116561118134336) (lf 12684992677) (lf 12684992677)) (lf 954875284410613892) (lf 57731273269289)) (node (node (lf 32437673631771) (lf 3309933) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782356) (lf 139654889193596) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449862223) (lf 69826572574827)) (node (node (lf 53328528793625) (lf 15704342533) (lf 53328528793625) (lf 53328528793625)) (lf 32439015923739) (lf 104576584825608357357895706) (lf 140754200363192))) (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826474012186542088) (lf 10201333784) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866543) (lf 15504007363)) (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 16107044936) (lf 16040468655) (lf 16040468655)) (lf 1035941177349128326) (lf 136904835915945)) (node (node (lf 837756402579759250) (lf 3408249) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416606359) (lf 62127843434569) (lf 140203907735787)) (node (node (lf 2886000675) (lf 12080021511) (lf 2886000675) (lf 2886000675)) (lf 855787295844221082) (lf 68725987057755) (lf 17181941948))) (node (node (node (lf 1630343) (lf 3227941) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 126455112319016) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728417) (lf 125909249589412)) (node (node (lf 99516339626131) (lf 3178841) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 128657491050586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509478091) (lf 61030076801099)) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 12544200348022960848916) (lf 9372026984762366017710)) (node (node (lf 29139809902627) (lf 15436144742) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311925) (lf 139103053766869) (lf 141304358756543))) (node (node (node (lf 1679533) (lf 3309867) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 136351522422836) (lf 129205167022243) (lf 129205167022243)) (lf 15235326147) (lf 131407143297191)) (node (node (lf 1253527) (lf 3228003) (lf 1253527) (lf 1253527)) (node (lf 3959857203) (lf 138553766936676) (lf 3959857203) (lf 3959857203)) (lf 761933) (lf 7181475917)) (node (node (lf 6375858207) (lf 12482723845) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 8120868937) (lf 1153054011328954544)) (node (node (lf 6641602578041397330052) (lf 12080783412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472885) (lf 69825364451407) (lf 1157564759124410560)))) (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 16644186232) (lf 15503581351) (lf 15503581351)) (lf 12953575611) (lf 6778806339)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (lf 1026937276964839556) (lf 66527500738633)) (node (node (lf 50031738707987) (lf 3309935) (lf 50031738707987) (lf 50031738707987)) (lf 101716973740197) (lf 14966989007) (lf 69826572574799)) (node (node (lf 53330676293661) (lf 16643981317) (lf 53330676293661) (lf 53330676293661)) (lf 94905178115550791936065562) (lf 122610379350171) (lf 8389615675))) (node (node (node (lf 303109) (lf 3293461) (lf 303109) (lf 303109)) (node (lf 101716168335525) (lf 131951596797976) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751483038) (lf 8634112179769926238370)) (node (node (lf 801725406134829203) (lf 3162443) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (lf 7047094345) (lf 136905372803241)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 12013854871) (lf 101553901283135817486237712) (lf 132507192058063)) (node (node (lf 87650737709102135901454371) (lf 12885426183) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1548349) (lf 68725718605853) (lf 140754468700348))) (node (node (node (lf 684626317392527492) (lf 3227943) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831861283) (lf 138549740404776) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 13208364209916567371846)) (node (node (lf 117108525703317) (lf 3440987) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 139652607492186) (lf 106114751783085) (lf 106114751783085)) (lf 120410416439491) (lf 131407411962027)) (node (node (lf 10805813397) (lf 3506559) (lf 10805813397) (lf 10805813397)) (lf 66524816023577) (lf 14295793812) (lf 1974385)) (node (node (lf 55528894308389) (lf 16107233392) (lf 55528894308389) (lf 55528894308389)) (lf 95509714830349899919622172) (lf 139103053717709) (lf 140754602934462))) (node (node (node (lf 647185) (lf 3260721) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 12482838586) (lf 1417261) (lf 1417261)) (lf 1017924579749298371) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 136354877866086) (lf 1482931) (lf 1482931)) (lf 14027432133) (lf 8389533797)) (node (node (lf 12819112095) (lf 589829) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 6510157849) (lf 811059)) (node (node (lf 8412526040113757855876) (lf 589841) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100905971869) (lf 17114587355) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 17046839422) (lf 31338833174565) (lf 31338833174565)) (lf 12953575599) (lf 6913024035)) (node (node (lf 1712273) (lf 3473729) (lf 1712273) (lf 1712273)) (node (lf 4228243499) (lf 138551351017536) (lf 4228243499) (lf 4228243499)) (lf 56630151028807) (lf 66528037642281)) (node (node (lf 120407194837147) (lf 3457393) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 16040714443) (lf 61030076833839)) (node (node (lf 106113677910169) (lf 17046683653) (lf 106113677910169) (lf 106113677910169)) (lf 103916399648939) (lf 999920078253801626) (lf 8255266907))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 128105521160357) (lf 98967321215016) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779502624) (lf 7047258149)) (node (node (lf 46732801122323) (lf 3490127) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 58829979623499) (lf 1117020816129425576)) (node (node (lf 6241361947) (lf 3375485) (lf 6241361947) (lf 6241361947)) (lf 101167016493206) (lf 5704933395) (lf 140203773485287)) (node (node (lf 15235063971) (lf 14227767303) (lf 15235063971) (lf 15235063971)) (lf 68723839311931) (lf 68725987057741) (lf 1720444884832075870))) (node (node (node (lf 630801) (lf 3408169) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 12080185396) (lf 102816082665643) (lf 102816082665643)) (lf 5570601027) (lf 13208364209366475784230)) (node (node (lf 7822122132367603810436) (lf 3342685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 16107044960) (lf 132503030833321) (lf 132503030833321)) (lf 981897982156300482) (lf 130857656139946)) (node (node (lf 14832345237) (lf 1089543) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 1818822) (lf 141303419363561)) (node (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472891) (lf 1135028616763703452) (lf 141304359002305))) (node (node (node (lf 647215) (lf 3424565) (lf 647215) (lf 647215)) (node (lf 401453) (lf 125356808634426) (lf 401453) (lf 401453)) (lf 55531042054213) (lf 66527500755045)) (node (node (lf 88520954929301) (lf 3359079) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532083) (lf 136355146301546) (lf 1532083) (lf 1532083)) (lf 1695823) (lf 8389533741)) (node (node (lf 14966579355) (lf 14630469637) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 1794139) (lf 1851570)) (node (node (lf 56628003266595) (lf 14630469649) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401632412) (lf 17114587343) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 105563317338136) (lf 57728185999397) (lf 57728185999397)) (lf 140200686117023) (lf 15772459235)) (node (node (lf 5570207763) (lf 3424579) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 786504) (lf 7449600047) (lf 7449600047)) (lf 13893165251) (lf 136904835916005)) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 1335331) (lf 10200743943) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 122060489179290) (lf 8389369917))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 116559507521576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744829) (lf 128108474179749)) (node (node (lf 83418980732527781374738436) (lf 3162451) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 139652204838996) (lf 35737416605737) (lf 35737416605737)) (lf 12175256455500821782594) (lf 7449960491)) (node (node (lf 4093878293) (lf 3473789) (lf 4093878293) (lf 4093878293)) (lf 35737953542185) (lf 1744981) (lf 140203773485231)) (node (node (lf 12013887651) (lf 1106016) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 105180088500219139439820828) (lf 1720444884026638398))) (node (node (node (lf 9887797121271134814212) (lf 3162411) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 125356405981236) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 131407277777095)) (node (node (lf 10268893331) (lf 3408225) (lf 10268893331) (lf 10268893331)) (node (lf 8855234388183685070992) (lf 126459138850916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448843) (lf 7584178277)) (node (node (lf 4228128799) (lf 11274616837) (lf 4228128799) (lf 4228128799)) (lf 12953526425) (lf 14899789974) (lf 1153054011731804368)) (node (node (lf 99517413531813) (lf 10201735192) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021037) (lf 53332690034767) (lf 141304224751857))) (node (node (node (lf 1695879) (lf 3211577) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 136351925076026) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 62129454243913)) (node (node (lf 828746454143238280) (lf 3539303) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550824083) (lf 138554572243056) (lf 12550824083) (lf 12550824083)) (lf 7449747535) (lf 13429788193594112835628)) (node (node (lf 8191210140627843104918) (lf 15301640197) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 52232909905947) (lf 17181909224)) (node (node (lf 11342766243) (lf 15301640209) (lf 11342766243) (lf 11342766243)) (lf 35738356244527) (lf 53332690051153) (lf 3350935))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 16107044881) (lf 11745419427) (lf 11745419427)) (lf 69823216705583) (lf 1859683)) (node (node (lf 139273) (lf 3277117) (lf 139273) (lf 139273)) (node (lf 846773498580123812) (lf 119859653066816) (lf 846773498580123812) (lf 846773498580123812)) (lf 1026932878448541828) (lf 66528037642341)) (node (node (lf 50029859676187) (lf 3342701) (lf 50029859676187) (lf 50029859676187)) (lf 11363446580124630417428) (lf 100949364644900102929465414) (lf 69826572574823)) (node (node (lf 53330676293663) (lf 15704563818) (lf 53330676293663) (lf 53330676293663)) (lf 94905178124558541550665770) (lf 104576584816600607743361050) (lf 8523849851))) (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 125354526933016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866527) (lf 15504007331)) (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 16643981384) (lf 11745452199) (lf 11745452199)) (lf 4899528773) (lf 136905372803301)) (node (node (lf 981871590655615122) (lf 3424633) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819308695) (lf 62128917192783) (lf 132507192090831)) (node (node (lf 3422871587) (lf 12080701492) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 53332555816989) (lf 140754468700348))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 127558718357668)) (node (node (lf 117108525670547) (lf 3277145) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 131956025983066) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410282221763) (lf 61030076801067)) (node (node (lf 10537361557) (lf 3408255) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 121510330671253) (lf 8855513644349823500462)) (node (node (lf 55528894275619) (lf 15704342535) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311901) (lf 121510733455517) (lf 140203773386943))) (node (node (node (lf 918828892453732484) (lf 3178801) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 138550545711156) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 1071984270166999238)) (node (node (lf 10671546515) (lf 3260771) (lf 10671546515) (lf 10671546515)) (node (lf 3557187619) (lf 139653278580836) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 7181475885)) (node (node (lf 86441664369572614550798358) (lf 12483338298) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288703145) (lf 5704851481) (lf 1007715)) (node (node (lf 8412490009117514285188) (lf 12482723857) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472877) (lf 69825364451359) (lf 1157564759124345024)))) (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 16912449553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405487) (lf 6778806307)) (node (node (lf 1187977) (lf 3375425) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 128655746220096) (lf 4228259887) (lf 4228259887)) (lf 1630279) (lf 66527500738601)) (node (node (lf 10404224882845128286226) (lf 3375473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995733) (lf 16040730831) (lf 69826572574767)) (node (node (lf 53330676293657) (lf 16644087928) (lf 53330676293657) (lf 53330676293657)) (lf 94905178124557991190806554) (lf 121510733373595) (lf 8523833451))) (node (node (node (lf 565253) (lf 3424537) (lf 565253) (lf 565253)) (node (lf 128104447402149) (lf 136349643374616) (lf 128104447402149) (lf 128104447402149)) (lf 1581121) (lf 1876069)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 14227865684) (lf 16040452263) (lf 16040452263)) (lf 7047028745) (lf 1117024664621465828)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 12819161239) (lf 114912791199888) (lf 132507192058031)) (node (node (lf 11208532131) (lf 12886007872) (lf 11208532131) (lf 11208532131)) (lf 35738222026805) (lf 53332555767885) (lf 2089087))) (node (node (node (lf 756683911430455428) (lf 3309863) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994520702001000833058) (lf 139649252048936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 13208364209916567371814)) (node (node (lf 117110136316053) (lf 3539291) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849705) (lf 15301640288) (lf 132503030849705) (lf 132503030849705)) (lf 129206509461699) (lf 131407411765419)) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 120960574849172) (lf 7584211025)) (node (node (lf 55528894341157) (lf 16643981319) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 139103053717661) (lf 140203706269886))) (node (node (node (lf 253959) (lf 3309873) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 1071983720075411622)) (node (node (lf 2214797333) (lf 3391845) (lf 2214797333) (lf 2214797333)) (node (lf 12550840499) (lf 138553901154406) (lf 12550840499) (lf 12550840499)) (lf 14832771277) (lf 7584129101)) (node (node (lf 14966595743) (lf 1089608) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 8120967193) (lf 679987)) (node (node (lf 1368103) (lf 1187912) (lf 1368103) (lf 1368103)) (lf 7084401006900703232156) (lf 14967070879) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 92369177608216) (lf 31339370061863) (lf 31339370061863)) (lf 12953575583) (lf 7181459523)) (node (node (lf 1204243) (lf 3506497) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 139650862661696) (lf 7449468971) (lf 7449468971)) (lf 56630151012419) (lf 62129453998121)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 14966972615) (lf 69826438324303)) (node (node (lf 106113677893785) (lf 17046741118) (lf 106113677893785) (lf 106113677893785)) (lf 103916399648923) (lf 122060556427418) (lf 8255266875))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 128104447385737) (lf 102265856147496) (lf 128104447385737) (lf 128104447385737)) (lf 11806208975238511067168) (lf 13134550210374361710628)) (node (node (lf 29139004497941) (lf 3178833) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 131955623329876) (lf 35737416622121) (lf 35737416622121)) (lf 50033081278531) (lf 1117024664621465768)) (node (node (lf 2214830101) (lf 3391869) (lf 2214830101) (lf 2214830101)) (lf 104465954029718) (lf 6107586627) (lf 131407411994831)) (node (node (lf 11476983971) (lf 14228185172) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 68725987057693) (lf 1720444884832075838))) (node (node (node (lf 368669) (lf 3424553) (lf 368669) (lf 368669)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 6644342851) (lf 131407277777123)) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 16643981408) (lf 132504104607917) (lf 132504104607917)) (lf 1053955576194228418) (lf 130857655943338)) (node (node (lf 14832607389) (lf 139269) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 1818774) (lf 132507192074417)) (node (node (lf 125905424130211) (lf 17046683655) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665325) (lf 1135028616763637916) (lf 141304358969585))) (node (node (node (lf 9961593105864873607174) (lf 3473717) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 368677) (lf 126456320278586) (lf 368677) (lf 368677)) (lf 97926090784102505085681668) (lf 57731273498697)) (node (node (lf 101715094462613) (lf 3408231) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466531) (lf 138554169589866) (lf 1466531) (lf 1466531)) (lf 5436465227) (lf 8389435469)) (node (node (lf 12819095703) (lf 14630821978) (lf 12819095703) (lf 12819095703)) (lf 136902151184537) (lf 52233044189211) (lf 2039929)) (node (node (lf 10846892702916925472774) (lf 14630920282) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9298010295745849426076) (lf 17114587295) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 10201137176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819325103) (lf 15369789635)) (node (node (lf 5570256915) (lf 3490115) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 15301640264) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 3424627) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 1712209) (lf 110620845065368920025317422)) (node (node (lf 2617548835) (lf 10201653272) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 1810525) (lf 1711436586065559612))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 119858042454056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744801) (lf 127558718603460)) (node (node (lf 86321931657363) (lf 3227987) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 14630518874) (lf 62125695672361) (lf 62125695672361)) (lf 12175328513094859710530) (lf 7181459531)) (node (node (lf 6241361941) (lf 3506557) (lf 6241361941) (lf 6241361941)) (lf 35737953542169) (lf 5704933397) (lf 140203773452495)) (node (node (lf 15235113123) (lf 15301640199) (lf 15235113123) (lf 15235113123)) (lf 68723570860061) (lf 105181121517887267174711324) (lf 14093884496544365527102))) (node (node (node (lf 1417349) (lf 3195179) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 126455917625396) (lf 102816082649251) (lf 102816082649251)) (lf 97322144410151951708749891) (lf 131407277777063)) (node (node (lf 10268893331) (lf 3490145) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320592) (lf 128658162139236) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 630859) (lf 8389533803)) (node (node (lf 6375612447) (lf 11275378728) (lf 6375612447) (lf 6375612447)) (lf 16711688377) (lf 6510256201) (lf 1153054011731804336)) (node (node (lf 125905692598437) (lf 11274616849) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021021) (lf 69825498701915) (lf 141304224751809))) (node (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 138550948364346) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 62129454243881)) (node (node (lf 828750302635278472) (lf 3391851) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (lf 5302214727) (lf 13429788190295175299116)) (node (node (lf 1318945) (lf 15301910628) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 50033349713947) (lf 140754200363192)) (node (node (lf 127004935774371) (lf 15302008932) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244511) (lf 6510338129) (lf 3416479))))) (node (node (node (node (node (lf 548871) (lf 3227913) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 16107315312) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 6913040483)) (node (node (lf 270353) (lf 3277119) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 12885688384) (lf 1433647) (lf 1433647)) (lf 1026937276495052932) (lf 62129454227529)) (node (node (lf 50031738724379) (lf 3162479) (lf 50031738724379) (lf 50031738724379)) (lf 11363464594523139899412) (lf 14027448523) (lf 62129856897103)) (node (node (lf 35736342732825) (lf 16107044869) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550665754) (lf 104576584825607806998102042) (lf 8389615723))) (node (node (node (lf 73733) (lf 3227925) (lf 73733) (lf 73733)) (node (lf 89464347826477860678565896) (lf 126454038577176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 17114325167) (lf 15772442819)) (node (node (lf 12013723795) (lf 3342663) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 16912449608) (lf 12819226795) (lf 12819226795)) (lf 5436416071) (lf 132506789388457)) (node (node (lf 981886983952629915) (lf 3449251) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416508055) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 6644097059) (lf 12482723847) (lf 6644097059) (lf 6644097059)) (lf 846779546229620890) (lf 68725718605909) (lf 140754468700348))) (node (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827026554915) (lf 131952670539816) (lf 58827026554915) (lf 58827026554915)) (lf 9445602264933595545776) (lf 1892455)) (node (node (lf 117110136283283) (lf 3359067) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645491191824) (lf 136354072559706) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129206375243971) (lf 109412288176132714901618730)) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 14765695172) (lf 9372026984762365821102)) (node (node (lf 29140078370853) (lf 15704580202) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 139103053766861) (lf 140754603065566))) (node (node (node (lf 253969) (lf 3211569) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 139650057355316) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235342531) (lf 1071984270166999206)) (node (node (lf 1237139) (lf 3309923) (lf 1237139) (lf 1237139)) (node (lf 3557187603) (lf 128658296356966) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 8389484621)) (node (node (lf 10805829787) (lf 12885426181) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 8120868889) (lf 1007667)) (node (node (lf 8412526037914533249156) (lf 12885426193) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472861) (lf 12913153249393756454942) (lf 1157564758855909568)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 16912621692) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 7181492323)) (node (node (lf 1319057) (lf 3408193) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 131954281152576) (lf 7449485359) (lf 7449485359)) (lf 43435608825923) (lf 57731139051561)) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 13893198023) (lf 69826438324327)) (node (node (lf 87045020344130017658339344) (lf 16912449541) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559979) (lf 122610245001371) (lf 8523833435))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 128105521160359) (lf 138548666662936) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568176) (lf 7047258211)) (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (lf 99135754491495030974873608) (lf 9150666052579048063144)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 104465954128038) (lf 6107603027) (lf 140203907735759)) (node (node (lf 11476967587) (lf 589831) (lf 11476967587) (lf 11476967587)) (lf 35738222026797) (lf 68725987057749) (lf 69827243532351))) (node (node (node (lf 237585) (lf 3326247) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 13208337187768711561254)) (node (node (lf 117110136348821) (lf 3178845) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607919) (lf 15435874400) (lf 132504104607919) (lf 132504104607919)) (lf 129207314800843) (lf 129207851638955)) (node (node (lf 14832378013) (lf 57349) (lf 14832378013) (lf 14832378013)) (lf 11511308769138242289688) (lf 120960574849172) (lf 62129856913489)) (node (node (lf 88255274378863047984037892) (lf 16644104312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187757) (lf 1135028616763703500) (lf 141304359002361))) (node (node (node (lf 385055) (lf 3375413) (lf 385055) (lf 385055)) (node (lf 368683) (lf 119859250413626) (lf 368683) (lf 368683)) (lf 55530236715075) (lf 1908841)) (node (node (lf 3825410069) (lf 3424613) (lf 3825410069) (lf 3825410069)) (node (lf 12148170915) (lf 139653412798566) (lf 12148170915) (lf 12148170915)) (lf 14832738501) (lf 7584129069)) (node (node (lf 10671579287) (lf 14227767301) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 8120770585) (lf 1666398938913718322)) (node (node (lf 56627600613411) (lf 14227767313) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401697964) (lf 140202699612367) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 98966247473176) (lf 31339370061861) (lf 31339370061861)) (lf 17114341567) (lf 106993846205060452603936802)) (node (node (lf 1812111379) (lf 3522881) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 14227767368) (lf 4228243495) (lf 4228243495)) (lf 12027628456416746422278) (lf 66527500509225)) (node (node (lf 120407060603027) (lf 3539313) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 16040714439) (lf 69826438324271)) (node (node (lf 725166411895472272) (lf 139271) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399583387) (lf 999920078253801626) (lf 8255135803))) (node (node (node (lf 73735) (lf 3522845) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 105564391079976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208974138999439392) (lf 128108474425541)) (node (node (lf 46732801155093) (lf 3211601) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 136353669906516) (lf 62125695688745) (lf 62125695688745)) (lf 58829979639883) (lf 1925227)) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (lf 104465551376534) (lf 6107586579) (lf 131407411994799)) (node (node (lf 12013854883) (lf 14630469639) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 68725718556749) (lf 1720444884831944766))) (node (node (node (lf 630813) (lf 3457321) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (lf 5033746499) (lf 128108608643271)) (node (node (lf 7822230220957885309060) (lf 3342687) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607913) (lf 16912449632) (lf 132504104607913) (lf 132504104607913)) (lf 1053962173398221003) (lf 129207784521898)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (lf 16711622837) (lf 1622166) (lf 141303419314385)) (node (node (lf 125905692565667) (lf 17046757502) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665309) (lf 1135028616360984732) (lf 141304358969537))) (node (node (node (lf 1302663) (lf 3522869) (lf 1302663) (lf 1302663)) (node (lf 499757) (lf 128655343566906) (lf 499757) (lf 499757)) (lf 97926681079912863791333380) (lf 57731273498665)) (node (node (lf 720660063086346376) (lf 3424615) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466515) (lf 139653681234026) (lf 1466515) (lf 1466515)) (lf 5436465223) (lf 8389435437)) (node (node (lf 14966579351) (lf 786437) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 51133398278171) (lf 206716307046456)) (node (node (lf 10847144907794593103878) (lf 786449) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9298023808193998979228) (lf 1144036915530023070) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 116558433779736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12819325087) (lf 15369789603)) (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 15435874376) (lf 11879702695) (lf 11879702695)) (lf 15503777987) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 12819308723) (lf 53331750412365) (lf 110621361578709332567638062)) (node (node (lf 2885984291) (lf 11274616839) (lf 2885984291) (lf 2885984291)) (lf 102816351084699) (lf 53332555817045) (lf 141304224522429))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 11275075624) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 127558718603428)) (node (node (lf 99516071190675) (lf 3277139) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 125358956118106) (lf 62126769446957) (lf 62126769446957)) (lf 113813212455107) (lf 7181459499)) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (lf 66524816023605) (lf 51132995624981) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738221977645) (lf 105181121531399715324264476) (lf 141304358887647))) (node (node (node (lf 1417373) (lf 3244331) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (lf 13356277955) (lf 131407143526567)) (node (node (lf 10671562903) (lf 3514795) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827363070096) (lf 131956697071716) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 663629) (lf 7584178253)) (node (node (lf 4228112411) (lf 12080021509) (lf 4228112411) (lf 4228112411)) (lf 12416524441) (lf 8120967253) (lf 1085498367650955440)) (node (node (lf 125906229469349) (lf 11275477032) (lf 125906229469349) (lf 125906229469349)) (lf 106115557138605) (lf 69825498701903) (lf 141304224686273))) (node (node (node (lf 1695903) (lf 3391803) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 139650460008506) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 66527500755017)) (node (node (lf 828750302635262088) (lf 3178861) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 29140480991253) (lf 138555109113976) (lf 29140480991253) (lf 29140480991253)) (lf 7449731147) (lf 1957999)) (node (node (lf 53328528793629) (lf 15435874309) (lf 53328528793629) (lf 53328528793629)) (lf 33539064487963) (lf 104576584825608357357961290) (lf 17181909176)) (node (node (lf 11745435815) (lf 15435874321) (lf 11745435815) (lf 11745435815)) (lf 69823350956091) (lf 6510321745) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2464131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3456c878715ae1e4c55e89f9137607f43e08b5d0a26165c1c887a483fb2d2c59d8ad10f262af40fe85130b2107f65a58b3b15a21e4c55e8b5503fa1ff61ca859483fb2cec568878d15b21e1c56b87cb0fa62a1c3e78ad516aa1f445698b6b13f225e41ee806516961e4c55e859516762b443c38ad707b2296419f83ab0f1a2b643c98abd0ece27e44dd811f01061cfc5678b1512461ff4438830103822cec5688793157a04845a589bb12f216443b981fd098a2b3430f802296d72cec568878715ae0f6c5aacb4b16762b443c38b5496cb094c1d24b5d884a108c0414b4b85e62cec568878715ae1e4c55e85c713f225e42e4806507b61e3456c89bb16960e841d1825702422d940114b4b96962cec568878715ae1e4c55e85c713f225e42e4806507b61e3456c89bb084a108c0418b5d16c60e9c09089bb12f22dac0118b7116de2b325b8c61f0ee52dbe3c38ad70f1a2b645b686db15a52db639787d10f8d2dae3c38ad70f1a2b645b2cb650f452da64768b67926e248a47cc91511f12d963e88ad30ee6187436d8acc96c70e742cd4b4b96762b443c38ad70f262af42e389f912f2172403283db0f1a2b642c68b4188420e8a59dcb4b15b22d0459d86cd0d9e098413189f9137625e45ac80830a1e1334288855b0046029c3b94b59884a17d43e64b4b96b22b5c59d8b4104c2098c12d89f9137625e43c78b4b157a134426784c90046020c032812105f617245ad4b4790162d1a5accb3b16820984131825b13f226ec4bc87850f122b6455e84d1099e1324011808300ca2d6409082fb084a2d860aa83a296b70e8c0bc859496b32cec5a0826104c627e44dd89790f0a1e2456c8abd09a22d740118b4982421652478c80111e12d1e377805a96772d04130825b13f226ec4bc8b4716922b643c2878f15ae2af408f81210232020c59d80650da2171c28c859096932d045a3839f16921b2c3b94b49968227e44bc839d04c226ec3688b3b0f9a046c5ac4b47968e2d242cd8abd0f1e2b645a7c4210f992d1e4dd89f9169e2d242cd8abd0f1e2b645a3842505e60e8a5a4cb4f1682098412d8b49157a1e3c3c48ad915ae2d6c36887bf0f452d6e3b887a30f860e8a5a4c9f9137625e42cc8b5d15b21e1456b8b490b9201925a7cb4104c227e44dd8397169e2b645ad8ad70f122af42cd8b5d8be217bc0414b5b969e2b645a0838f072e0e4c13083d307b22a1c52c8b5d15a62d7c5678b5b0f9e1dcc36587c896bf18843b94b5d8fa21c8c3e44b5b95aa0cfc1d587670cf21ddc49187fd10e20c0c05689f9137625e43b986cb16761f34055817716b317cc0414b518c8618f435481e2969f2d041cb825b13f225e43c2878f15ae2af41ee8b589693171c2cc4b4193f225e45a08b4f0ee20e9c5a88b4915b21e143c78ad7157a0f741ed8b598b322d5e2e3806496932d445a08b4f0ee20ea44fc89bb084a2d225a8cb41169e1dc41d383a913f226ec4bc8b4b15b2109421180830986133c5a84b4f937627e45a78ad916ae2d1c3694b57969e2b645a089bb12f210941d283a905f20bec01186d713f225e426884c716a32af43c48ad707ba0f6c0324b4f968226ec4bc878f157a1b5c2688b4b074e0be417d802296971e1456b83dd169d2d064fc89bb12f22d440a38b41023e048459d86d3168e2b645a78b4a96832d045a8c9f913762d4409080a505f6046c55e83a10f1e2b6421180831696143c288855a96a711b42a54b51937625e459d8b53167a008c17c8b5096a72d4c0928149157a1e245aac7a915ad2d4e55e878f15b225e44dd842502e605bc1d08b4b05f2008c232855a96a30e84369817113f226ec15780830a262d2a5a0cabd0f122b5c3c78ad9169627e44dd897907560e440a3839507a60f6c1ec8a8700ca296426384e909862d0408d8173004618a436986ff0e461ccc5698acf16a22b543e787ca96a31d9c3b2833f0cf21ddc4908923100a1ff447988710c9a0c040f681c1037d2d0655e878915ae1e3c56c876713f226ec041873b0da6186c31087a1159a1f443e78ad3160a2b5419f8b0b1242248c40287fd11e621c418081cb168228fa5a7c9f912f21e143c78ad7157a0f6c5a6c4c900c92d2e4fc89bb12f21b5c36a86270c52008c090811b157a1e3c5a38ad896832af43c98ad1024a02945a0833696931b545a3c73b0e72020a5a0c9f9137607b45a084c303fe020a5a2c8190fe3016c3f8880c96831d9436b86d50c421bfc3268ace83fb0e5c08f8121137625e40fe8023167a2cfa0fec9f913762d040df81fd15a21b4c36b8513055a020a0fec1ed07561a143b387650f0e2b5c1e983d9150e296419f8b0b1242248c40287fd11e621c418081cb147e07f45678b438e0219325a0c629167f1b6c56847eb8fd6003a59ec62709a21b5a59dc6270c52008a59cc00f00b61fac497880a966f24bc3f54b339666205a59ac8ab166724bc45a4b3187b61ea2597c5ef0b212cb617683cd07452cae2398a9a9653132c2354b27801e01d43f7893110312c9640c807496471bac5694b218ffe24e258fcad5155a2c762b18a9a9637118c58cc4610da12c5e0718556962b19e43bb4b13840619a2330c661066d2c461808b0f8382190a586c47f0c852c2e34287769613074c18c4b07819a152a582cb0515c22bac3388af8960b2c1456d867915bd2c16339868515d1) (ReplayFast.packedGroup 6 0x155a685c4291a1317d43e54d07939e020a682c6070c122b9a40bc92f102d340e23084d49a0300c401a854c920f24bc4834cff85c60c0267ec7cf0f8d33ee0f6864e99f3098c36b48c1924e230267bc4d10da123be49388ee905b249c4164ceb99d6252267ac7d70efd33ce3f08be899e31f845f146cf8d9e166a677c6a50f0122a649388a898f7123463d4ced8c3618f2675c8f90c9531be00f80a518dd33a630d81df0c85339e3c687b499cb1b3c1d44ce38152048a670c2f30ee531ee63d86d099bf0dc42224b95972a1eca66eccd30f6d336e64987b297732ee43bb4cd985d61dca66bc43b0629335634d866699a72e543bb4cd192921d44489c9151225333e1788772999b0ffc3da4ccb8d3a18f240dc81b00e9332634c863c998f306421848dd91be2372662c61b19870bb43b94cc1803e04846374cbf89a2166c1cf8b3c997b18f432d846a99771dc43684cb98d3632de30c863e966f1e2c1dc879c90af1e2c42b483b801e2cdc41d4cb58e0a1eca4a0c94112862432659c7490da132c617683a2995f033407f4cad98361e7264cccad141632644fc4cad9956276c4fc856b13d9236e49a88da9957023c0468ca981c60d8c07e4ca78e02183c3254ca58ee606ec36b4b4b8c522d2a651c2f3074132860568b52993f30641804c9d818e0c6a64dc09301221d8264cc56913d91b2e36583a898ef1e3463b4c978d361d2264ac0b70609324e4a388f7924e23da648c2e10ee53236047808d06720d146464c8f8c421b42646c9db1917038c07e4c89803a007c3154c8785d6321630c877299070eac3ce4c8183960c2263fc2c1044931f60de877298f71bfc3254c7986c22e8a63bc7030f6531d62e1859098e70eac3d44c71841219b2637c4d50b3531b61ff8bb298d71f443d14c698fa21e82633c62b0ee5225e4a684311007200c44b4c658e1e192a631c35705d60c52630c70f0c99317e3e787a098bb170c3d047ef92621fba62dc18d086d2d165a2807498b31b1c26e84ba98af02d4181480b867e0b8c1d683008fdb202c02d47eb8fda1faa62ac3c30f39314e05b830298a3091412585810afe041c08584b909662ce2627c3ff0f7122ae49788aa87e31184273848887df0fc402f83ee989b1f7c625c7a3177a0f9a624c3591747080c11e43e787ce2e8a623c4eb0c79311639682070ccd310e1ac832e98832d742694c29894230a261fc4ef090530f624f86650ab61cb439580e9010530ee2778488986b30d461d8a390d122a7261dc6950d0e290261acc3515bd30e630c8640986f1e843d183e516ad30d6551868f148d30ce33a867714712d5e2e48b569863105c3e54c2f87c60c5a609c9290eed21de43b8c130eed30b60ea8c2b8c3e18fa614c72b0cc9309e30c863c900b2504348880512421dda612c47f0c79308e141806498430dbc3bf4c1f86721dfa60ec3390f01306e5c9893298330eac3d14b8b8582089a443c97f171625ea204c075081220744848886982f186c3b94c158c3618fa27dc4f909f5304e401892c90430bb41e683148ff701d43fd882098230ee41c34c0f8ee21b4a606c1210b35302e22f84a298131c643d94c0786ae1e02602c3d90f51300e09083a890b3200c42c4855924e2152600cb210f392ffe03284810c852e2e016802b17152ff620b8bb096432c844394bfb8e0a2fe6303864a97ef181c3274bf58c0e1c14338864c979f102c5e74bf38406199a5a0c2f316812fc62f98bef8e7a1f1a46cc7b3172623625f6c2ab01052fae352877a97d31a7c3bd4be786ae1dfa5f2c871111d13ee27d87b297c70da43bf4871926e21c2476c93711d92e5e58a8705172d2f7e5ef8776924b1c3c32947ff8ffe24925f0c865105f24bc4174bdf924a249c4484bdd8f6e140c3da4bdb80ea043c40c8831926220c25e9cbd310dd2f663d9829b08112f5e5ca87b697ab1c2c3d94bd3900a25043db4bd187b20e8a5e7c2f306612f36240806497970bac1ab833090af0ecc3ce48019002215a5e4c76f10de250c48c4bc78bd2133c2cd4bc587a61e8a5e1c6a317830dcc3be4bbf8e521f225dec5cb0f412eee3ce8bb9924624d649b8934976f17643db4bb58faa1dea5d9c5dd0f6d2ec61758351066125464a88856975f17b42ad4bad87b21e8a5d5c1df0c7d2ea637f8666974f1f743d14ba5900621da5d1c3e500c92e86491893710e20c125cfc2eb06a60cca5cec7dd0efd2e6e1b68780973323c443a4b978f6a2e564908b93928625025c8c8f312412e3e2d1879c971b124c3254b8b8c0e18d24a8c915125100964a8802505ee0bd4011484b923e212a5c4c35d0ef92e1e1c2887d900a21f25c2c2e3170700ac014830497030d743bf4b7f8d361dea5bec60f0edd2d9e5b3887096f70bac1ab833296f30f8c3d14b77906a2186484886096eb0b8c1dc830091e7250c4794b7389de0192239c4730c692dbe0aa85d509d21b5a5b5c3df00c92d7627487a09677145c59d4b558e7e145c0414b4b84c61b6259dc2af010507f659d8ad10f0e2b5c5a587a916aa07f45a58b3b15a21e3456c878715ae1e4c55e89f9137625e41ee83db00ca2dac2cb84c116ba1f325b5cb3b15a22d540fe878d15b20e443e64b5596762b443c68ad90f2617ac55e48518e022b3a0fecb4b16762b443c68ad90f0e2b5c0fe87bf0f411e96479894310a107f65a58b3b15a2)) (q (ReplayFast.packedGroup 6 0x2b7a019c0330c8136a65188ad91b4f15ac5544da58a3217dc03e81770e92196c2ab4da38c52368617787729b3f1e2c3c28a7e9b3b189c3b94d999b32366e6cd85690ade288a6cdca9b0ada28726cccad5145a15ac55248518c461992046c85115a10136046804c9b2f013407f4d958dba1bac56e4d79959a15b45124d2f938e1bac56685a3157d345e01081bb09a61b6261ec9d70baa151a5fdc03508fe26fa4ebc54b02a6151a4e9c0e70661273e3c4878b14dd272e13c86d2938f2cdc4e1c6eb14b526fe01f8041066926ee0308122936b010c020866c936323940da832e935b190c48ec1af123926a63498776934b0d8c50b49a183962dd24cec363144925962c486d092870c6418b828303c924de26884c90b1212142a3493185c60cec0e58300925f0bd417b88d4924f1344235491f831a0d1c21b491d84f6078a48cc623187924563388bfa80472624011490992e22452480c969121123a64c8890091cf25e447448e5931a239a471c99511c9237e4c288e291ab25b446f48c992c22352463c959119122fe4c088c6917b25f445f488b92ba22f2041c965111500f6017803c809b00bc0264049805e0122025c02f0095009e0428037004d006e00d8082803300640414017802e020a011c9cb004524564da8022921326b4011490193a6008a474c9bb0045239e4e7802291cb275c01148e3938e008a46fc9b1004523564d280229193267401148c79386008a45fc9bf004522f64d08022911726a4011407980f2008a03bc0770045010e021802280830104011403d807a008a03dc07b004500fe01f802280b7222c02d400f9116003a427c88b109d01d646a80748fef23543fb480991aa2022415c8d51055226e484889a9023242440847f992121fe23fac9090fe921ae484886a9083247c420481f923e207a3f9c91f0fe5210e48f8842904f247c4134807923e201a45dc931120122b649888ac90bb24c442e48259262209241bc92f106d216e497885a908f24bc423476f924e1dba22ec92708b922ce49b8d16916324dc464487f926e21fa44ec943113906ae4a181aa9133250c4634165913205920a0c8990281220e44c8882903b237c40e481591be2052282c9150a091dbe48e876e913b24643b7461791d2185a44dc8e50c2d210647186169073239c30b4539917e14e241bc8bb0a71207e45e85388a0b22c4282481d9166141222ec89b08b9205644e845c835721040d54165907205920a0c837028101d640f80749023207403a405b902a016a407c80f00b51fe6408805a801f1fe400747f78fee003a3fac7f5001d1fce3f9800e98a31e546284cbd8c4632f261ec01b187934a63ef8c369a3f181c68f4d1b8c3635e2627c791189d24963078924988b010c6944bc18d522f0261fc2f51a5d30ee1ad8d1a97a30bb45e84b558c4a311224cc04316a90b1e04482c6858b022416242c981120b220c7c087031d06460438190817700a405d42c381120b0a0e7c02b039d07d601c81f483ef00e40fb44978076125a23cc03b093111de016847688eb00b423a4047805a11e2013c027008d14ae045852a98171e143da4bc58fba2f12410c369104114b60218c0a894700d461f4487806a30ea16fc04309450b6e01a8486809b00f40264093812614b2068c03101a1034e01880d281ab00c406a409181220b6a16cc09105b1065e04882de809300f4024404b807a012a047c08f032d2cee0218b3a890700d424140d78062035a16ec09105b907ae01981ea8333023c0cc420d80820832244c0350911121601a8484891700d424541e9806607a20f2c03303c9079e01981e683c700cc0f14167811e059a681c4e71a050fc601a83f09b27063419e84309b2305542eb8d8f80c60fda6c6c7df1789362e26786d69b1317a42c84b7d894219b248dc93712362df26c3c4cf0da114363ae850d0ec5361626786210e6a1b426c1c6a30f0135166a28ab49b03146428b855a9aff24845c98c769afb0c04439c92710e535ee0ee863e91fb24dc47e48198cde1e02406c7851ae21c5403a88191262203437486e700b535e636884e70c7935de0b983a29aeb096c1d04817902e01d26b9cab70ad22a5a6b8c5b51adf0f1c3ce4d6d8bc21eda6b5c0b5078e0c0a6b4c13d0605204e02d88d51025359e54b8569155935962d18aaa9a6734cc5574d6388ca1b426b0c6a90f011fbe3f7800e981f303c1d048a1923e22826afc261074135760568302913f24c444f4d5b8b3a1ea26acc1b7036a0e826abc27b074135563708ab29aa71c3c3d94b338a562ccc03a4d5184c60e826a7c2ed074135362ec85529a9717ac3e6416782ce050c0cb4d498db62aca6a3c6ab0ef9350e1ac8d43179d351636e8ab29a87038c6a0ca1f1a7f2ab42b58a969a6b2ad469a8ab89a7b13343684d3b899a11aa69cc6210da534de15286d29a6b1bac5574d338dd62ad2698c203065d34be10483369a5b05d40bc85549a5728fc5698ad914e20b041ff842e9a53107c59d4d278b9a172c0324d25887e10ec1974d2380c2018c1f64d2182f210aa68fc6730eee2e443274d1d86320c540a880d29a37105406f83309a3329dc1d98a8c8c8300d43204d1792361dba5f4c7d517d12fb60208bec9a2b1cc421187c89a2700c401a854a9a2305d42aa4d0f8d4a1912686c7d519321f243e385f30bea109c041803f0086) (q (ReplayFast.packedGroup 6 0x2afc57085dd1bf61dfc625894d1512200c1ff83ad1b2626724b6c96d0bba25d44fa8ac9158e1dfc6258a8507fe24c41d68871111e364c1b18a2092db376c5e9896d15fe2a4c6f08e79954e37fe2b58a2e92db376c5e98dff1bb62f4c718896c9cef2e045494e719bd200cc6ed8a4b1482277c4ae8a3d0bba312c51b83ff075a1edc4a3894d0ffe200c6c98e751492374c73887769ceb37bc50a4e73849e21844144e718d1628e2737c6db148d39b64ff89c1168939ae34b8a9c9cd315a454e4de980662b945268b0314ce37a4498833b174a24b47348e2f9c5e2c02734cdbd0eed38be717877e9c4f247c7134e678db62bf26f8c8ed10e218d46508304806737c40198e658bb2398a6fac63f1bea2a1a731cd991cc3038c2aa4e5f958e39762b48a989cb7185472cc5351165395e0f881ef164d00ce6f880331cab393456c4e53875a0c0a726cd7f1601392e34b87769c8f35fc56c4df58382202a6bfc569155100ce6f88ddb00662b5c4bc89f9147e2b5452c8c4106862b446bf8acf0d021c3c5cacb950eed35fe6bf8df5128e38fe3ff8e178eee1a5c54d4df593f21edc63b83ff15a639345434d7f8cde1a643bb8d7f15a500ce6f880331937280457f4c8d8eee1a5c5534a018ad22a9a019c03314c60b562b48a528067376c70b8c8d0066251c4a6887311ee1ffc40182d5149237d454883ff075a394c19d842f043233fa4c2c48d162d0b566e186811c8900ce32387b70f6628041ff86ff0e1e326c3ad875d1c960b544c280331c7d323670b866f1c8e251c4a6887311ee1ffc4018c8d1ca60cfc3bb4e53875a0ffc4c68a0b1492310419d8af3085e33fc1088c60991b391c4a387ff1bfe344c33787771ba632346254e479bb61edc1ff8e46930b186c4c28c4c9c9725a46208a8c9c2f376c7258e4707fe0eb43db8947129a21cc3ff88031c82186470b833f10161ddc21782191b85385e1d68a490676385a720c3ad15d6290c720833f1016394610c842e9c9f15a454f4e4d8c3200cc614863d188e12043b183e705aa349c3d54c47988e024a71fcd27188e38fa725cddb0cde391c1ff83ad0f6e251c4a687ff1006390434c8e451492384457c4e49858210ba723c96d0ad237fa4b6c96d150139163bb8e438686370a720caeb14860d0c3bb4e3f87ce1eaa71ec35b1c77038c1984e39876a38de0e383009be3376c3bd877f0d4a1a6c6f88ac915ae29945258b0315f62bb42ee87050f660d741b1894d152628bc40183ad1c670b0448f4df18ef61a6c352866f0efe344c6ed8df10bb2154c2468e3315b2284c5268afd15de2aa4620852915ee183c380864b11e624346d4875106ea0b0454a4e339c6617744fc8ad3159e31043828ad10c1e192c47c89490f6a0ffc71ac35d150d38ce4fa8ac515821c146208ac30c1e192c47c89490f6a0ffc1ae8a8498833104716cd270f4137c63bd869b0d4a19bc6898ddb1be2299c5198a5913c6298452e8a5314021c14294894912261d441608c4b14a137c63bd869b0d4a1dfc6ed8df115b238b470c8a009be31dfc6f88e2f955215ac713c363146137c6171877f06721dec34d86a50cde344c6ed8a01128e25144a4894d10e623dc43f8913100637c45c18c991a4e31047138e2f0e1e38143078c610c9600e424685530aae05dc2fb84f31c660ffc1d6830319fe0e141c3842f033a0a242188089013611640ac8b269c671dfc7158e318ad637ca717caa10ad60d8c5144e278d361a943378e0f15d2290c7138ae70ad61c0c513875106ea0b045454e2d86720dec1ae8a87075a34aa715c35d1501310630d87a3050609f432186d30dae11fc2898c409c531dbc2bf85811c0a184426d84f5020e12f445587ec9c4f1a6c3528e0f0a522ba26f8c77f067215240568df1060528063db87b307fe2802712c61915062ad43ae86670c7e0b5410481e29c472acc63b8ab49c43186c36887a10f462d7470d4e1f8f6e0ffc5c48a509c3b186c3d087a30c7a13bc70dc1550ba13866401894c9c2f33fc70ac1c10c7d384e352863e9c230b0419d842e9c1f1a6c54f4e0d86ea1e0a705c947128a2534439887f1006382618183871b2610c4096809702b2381e08780bb104e20ca702c60f0e1e22cc4f6c9450f6525b64b689ed189528065008705151e281c4c48c4a940326045008c4b1515380e30c869b0cc9380623f846a9bff37d45484dfd8a12024a6fdc97d13fa1edc1ff8c4b151137e62038405168937de3b883309beb26345058c4a9be71dfc1ae8363143537c61d587aa9bdf0d8c3bf4ded82162ce26f5c827101d37a64ca8a1318962a526f3c69f159d37961f387a29bc70b8c4594de186ea1dfa6efc6db15f537766ea810c9bb71e443cb8aca9bb30bd410648a7801e229a6ebc83d031d2f4e1ff8bd3126137564188b24915b22b425e4dd39ba60d2419f8a329ba728dc1a18a5092630eb44984dd18f221e3c5374dcf84aa1b526e6c54b08be155a6e5cad50b462b1a6e4c5f30bea006a6e3cdb108ce155a293c5270a4a2d126e2c0cf07c20c5a6e1ca3f0ad228e26e0c34d008a089a6dfcad90b462b2a6decae50d1a29326ddc2a9055a06fa6dcc2070cd936de13186d29b6b14443684db38f161e1c53b4db1808600fc2ab4daf8f121e1c5614c618c1e31826d6cad10b462b0a6d5c1730245365657b86e115c919066ca8af10dc2) (ReplayFast.packedGroup 6 0x1ed26eace0b146e0ffc3db8c1f129a200c4a2887f128e21cc1d683ff133e256c4ee857319fe3a246ea886a9d530ffc43587b69d130eb40c284309bab0ed44ae89df05c609b41c28c3707fe28da435c94710e63a144a68803128a21fc17183ff075a37542178387070a33fc1818073012e067c0878833106a210c43587f9039e1bb41624e8585c60edc05c83029c1725744ef8c369bab2534401894510fe251c43982e307fe0eb41c38385060610bc04b810f0512375264dc03319361e447448b02993700cc7428e0b19353a9e00d801700813a96181812f070d3a8e418885d049e0e2c04b810e9d4324743694e9f83da087a74ec61b0c853a6e30c86990c7d3a6657686210ee60bd417b8cf711d1382e7448c5d1c162ada74bc18f0c05382e51d8343136627bc4b889f11c1617842ef84d90f42248c4968b5710e221fc4018e8715060f943d14e8785c60ffc1d68e8690ef072c346887719fd3a564398e9386063a4605685489d0b00cc2b98e8514962c0c747877b0efe3a4c74a8ae30d4a1a6c57d8aed0e0a1ed41ff8e909d2b1dfc74883ff12620eb4438888f1b260d8c5174e939c123a461ae8a929d1f0cec7474e09929a200c4a2887f128e21cc17183ff075a3822747c3411be516f602d88d30b793a362b58aa69d0b3a14744cc5d15753a16171857318ba27c44b88a3b13de26cc70585d90bc2177c3d085c716ae307c61b8a8307fe0eb47448e850f6a2244447887310fe0c0c1c38385012e04bc745c29517b53a261d682e3128e25144a6887310fe200c743c303070e10bc6c98431012e04b415a80bb104e206a742c97113e21e8c1d583e705022a0c1ff842f0f6a0b0437f8ab50ec237f42a94e0b92e227c41718573186e2a0c1ff83ad0676382c3db4e07812e381a15bc5111a0500ce01982b71d07296452a8e7f8aba294a15bc033056e39fc58f4e81974a24b470b4e7f80660adc5568def1ca139f634d863c9cf71a6c31f4e779106253273aca871ce337845114e51944638e62b28a9a9c4b1a6c3528e23959e1c1456942b780660adc55d8e230abe2c02711c4db157516c62b08a3089b715841becdef14610ade0198ddb06fa0adc26d85dd0abe2aaa2d6c5b10b5a1fc2710c34318330b8c71c44db8abe0df41a18ab909b2248c490887117261edc3d983ff1832136c5574c198dfe38845598e2318ee1c3c55886991c49136e1a181cb183113663bb8697152d11de17b8772856f376c15b8ab915922bfc2ee84770f6e0ffc73b44778bba167c297898f13a20b8c4a38945129625343b788b111ba200c2b0857f0b02041c085810909b22b8c3bd877f1be61a9419c83ff075a10bc1608afa856f376c15b84db0bba2aac7288ac688ab115423b4e518ac233766f78a2093eb2e6418244db9bb61edc1ff83f909b62adc4c68a910ac228b44cec0e306b623fe198833505ea0bdc02084f58aae155424f849b0bee01f410644db9bb61edc1ff8e1d0f6e0ffc6f342b7929623744a288b1128e0b8c1bd82b7156e262c4e68ac70a5e167c2ee876f0ac216042bf8605020e042c08484b109b22b8435e8af31c421e8c3d086d702aa09f415485d104ca13bc0d7864289b3116c5e986090c1a1fbc007883d115e063c30184db09ea12f215bc94912260b8c4ce85dd0bc2177c55589b713e625d44fa8cdd157e1dec337869b0d4a39445608ac515321c14294875104e60b0415b87a3150a205c1f388ff09b21bf2728c9f3136e25cc4a388f7128a19bc34d8ac11532183c6328c61116612442998e5699bb251c439893119b926764ce8e35955637c62ae8a9899bb2a142b08de11441267666e899d1be2379c70ec5611be5379e6f3877e9be325344018945116221fc4a3887305c60ffc1d6833b1b260e1c67f830308620e142178b83020e042c0e181c7010e0b0415a824f10c6217c415881301761684297857f0ede116c3f989bd138a27243528e1c933b26746f8483b9076063a6f8c2e30ef61dfc6f3852f1c0a15846f48375144a1a6c5134de995121a6c5454de786ba2a0a4cec94d1006251c47b887307fe0eb419d8d93085e33fc10c82c1042231843bd877f133a1a6c3528ae899bb307c0e58cc7928e21cc60ccc1919fd327e2ae8a1c934b1574540437d94760df44b6c55f14910df651e8a3b06fa28dc3bf83750ac228521bec5dd07fe0eb43db894d1006364c73a40339bb600cc1be8ad712f227e451f8abd159a29644b68ad506861a343bb892310e224c46258a8692db0b8c51f89f912f22b643bf877b12da2b446258a8707fe24c41d68bd310de21f45c98387070a1ed42bd82410dfe227430286d292db19bc19c82e3147e072c3048df1111e251471a8ad906f60ffc1d687b51a561c3c6f3437d8066376c6f4837d1466296c4b089e314ca295c2ee8c4b14a20ffc3db894d10062694531868d12d926963bf8c9f031a269264fc77f0672331a4fec5370fe525b61ff834919b90df66f480331bb60b8c738896d06860df457189fd12fa2afc2ee8c4b15120ffc1d687b7128e253443987ff10060c04728877686fb0d0c3468777124621c4498837d0bba25d44fa8ac918962a121bec1cb06860b8c3468777124621c4180892117261edc1be8c9f159221c418280ad116215246f8859d0ed2160264fc1cb068621c464f4dfb8df6016c482496d9bb625b457189fd12fa)))) (q (q (ReplayFast.packedGroup 6 0x240c41a8c090e16043c16386f90012072c31781f7043d3b461718c1906061fe404b8835021d12b64a38881166e16cc1dc8d71080a101c17185f90f662034256838b04de204c3fc8863049e3876004800d0a7112b62028407013a043c4198835100e212c40f88110ff2003460481c7183209cc0fb88751002087610f821d095a009a1f2c03307ca2b645268e1d1d9f0d0c19d834116022a546f08a309c3b16bc59b893910e60b8c1dc855f06062c0405b837c87cb00cc1bd8d9f1c3a0f9451f8ecb1d9e3b5417183b91da21edc4a3894510e624d41818541166d3b4617183b902c20e1c4408ec790e63b1a767cecb147e15cc7688ed513ee25dc17183b91dae3b3c3da4ed785c60ee438687170e360a545698ad1159e0e14310869f110221cc67f89a1038218fc5664ed19d9628fc4fb8977137215cc7688ed586760d0473a4ed385c624e449988730ede21f41c3838503521b141278055038e043c05983069da30b8c1dc8ecd17ba3b3e4a3894510e624d443f8e8518322cdc1c385b71cfe20bc3f64ecd85c60ee44088817106a3b3459b85b70b721fb45c3cc1904de2e1c4374ecd85c624e4499887310fa39fc1c34ecb947e0b8c1dc8ad5068621dc5668e171246248443f8b93070a1ed435d82410dfe235c3698ad09c2f2b5470b8a3e87cb0b8c1dc85af166e24cc43e8b93070e0e143da87b70bc232ac2ae8561147224e42b983b907ca0a5443982e319fe30641818e7f038614f441a876f10c21b141274ec181720c1a655c5d90abe15846554e7f85c63a1418180b3021d38761ff8e7f1c3a2e045434df387fe37ca758c5af166e24e443983ff05c60ee47584e7f806a3b0230ac34305c60ee44918921126a21c443f8b371c4233fc742830309c6070c059853f0fda203c3f9889d105e216c30a810f049e0e2a01ac55f130100ce019803514ca39fc62e8a549cff39fc52c4ec994c21c1452e4ebb8c1a182c3f74035806600d456b8ebb18ba2ab275dcad9147e27dc4dc82e30ae63aec54383ad06763b042818ec7860602dc762cdef14453b0e31f88d78c32186c56785e78e1e2b42281c3ad07fe1e44171886f10fa2e4c1c383850f6a1edc0b082950a061fec46b85e69d832c7456a4ebb93f225e461b4c9b95a61c0c5684035993600d475d8ebf8ac228ba298c5310a661fba75ec1b504c93aee2af8def15fd3ab63db897d8bb2398201acc9b006600d43c885b10f2225f226dc4830c8500d601a84da9c170eb4756497d8abe37bc58044db8abe136c580496d85ea0bdc4714035806a25b44be8a491c16374a4bec96d006a0d0c19d897d15213ade75782090ab617a47534eaf8412128475349818aba2a924b6c035130225b2755c0850112089a6eac26f0715331e1478299043d26062af897d931a282c61b496d806a260401a896d12fa176417183ff075a3ab42af8cab9cc228b24bec57312fa1edc1ff898092fb25f44c0c55f152125f64a3887318323a141718b83129a200c4a2887f07fe0eb4744842f070e0e1467f8303056a067c059855f021e2734435c833106a1fcc4308dd5049d00d64358e8f00690f9619d8df280bb32ac4ed4035970221ac663803507ca17643d8837b0dfe0b8c3d187a10756348c2e48cff07da21bc438828104fa21f44478387020225f437f805d151e1c0c3828a8d1a722a2a02ecd93085e0b0402e497d8ec2024c283859a87cb21ac01a87a3075633fc4378b931c3a1eda01ac1c103963aac3d187a107ca32645ab803512fa1914687869b13121c144c04eab9d5e072c75b85e10396070437f837b0f461e8469185c907da0a047558a891d663aec31f8a8f0c323ae63828a8a9d571e8c14087a10b920eac3d885d903961bfc1bd8eab10e2223c6c9842f1d720b0475d805c9d571e8c14087a10b920eac0e381c303961bfc171857306f63a1418180b3016e3ae475d805d05821c0c386842f111e21fc1c3838516ef043c5bb824e80bb01747558a2a9d771a943ae4eb980ba3aac5124eb78f6e0ffc759877d06c6158450d4eb3951237a43528705151d3abe1718eb31d6e3aba75acadf0e062b72759c94710e63ae2757c5731d5e177c75a4cc79d66331c75d4eb39d663aee3da8e1d87fe3872759c86b1d66177c2f082e3128e21cc75a8eb98f461e841d583e519320c0c5ab80b71bc2256275ac94710e63a144a2887f038e070c01582e30ae63ad420283ff13ce26ac40d8b250f460eac18180b31d4637543f94eb5928e21cc742894510fe071c0e181cb05c615cc3d183ab06060e1c1c280b3016e043c41a883110c237cc4a68803128e23dc0e08431085e021c15a821104322c941278c61137a32e44e04eb39d6a101c75987b29d6f101c759c94d10063a24171894710e63aca75ac57310d61ecc757c947128a21fc4a688031d5e21cc1718eb38f460eac758c303016e37ca757c8731d0a0b8c5c183ff075a2f4c6c9842f19fe0c0c1c3838505820ad415d81c30166043c419883510c2093c6ea87f3133626f44e483630d4a1df26eac5310c2a1dba435cc1f13be25746ea85d90f422d5c2e485c705c60dec43586ff0f62382c51b83ad1d562854756c0b71b262f941814eab8aaa154c07080dd0246166c287846509aa36c46f2c62904b21b4a435c9df12ba37543d08b5704d6171c2f0899f12b627742b9886b1bca28da435c3ff10d6) (q (ReplayFast.packedGroup 6 0x1c1455a4ef59ae6101420382e3077216bc59b855f127224cc563898b139a28244398899172617742978cff06061ecc2bf876f038602cc27f845b164d3bbe1dc82e31ceb0c0c0568e71966e38be2ce854887cb0f9456c8d7f1c5d379e6d38a3097b7181c33b8634919f057c76846c5812e026c1c588b305262cca1f2c3e50ae60dec0198d9f0d8a28fc4678b8706860cec1a08e7515a92e1e4fb897713720b8c1dc8de715aa2e1c49c893310e621f45c98303070e1ed43db8bdd025e025c76b816117b52e1e17183b9166e138c5c385bb026604f41c38e3f860621cc4404de7955a27dc4bb82e30772220c6f3893310fa2e4c1c381610f6d379e17183b9166e16742718b871d2a16ec44088d382660e1a467c3ff150e233c1a183411ce22b52467c3ff150e101c4418b8115a916ee2dd87f911a1220e441889b9c7e24e2441caad077221dc4fb897705c62cdc2ce8e951102220c09e8e810605220e27182e3077216ec46788d311a220bc02d8c1904de1ba44378ba5071624b408787770012002c04e868111362272362c3e50ae600cc1bd8d9f11061b146f383391dde1edc4a28935166e16747788339147625744ef8dd3068a28547308dd70bda17a4209801b002e3bce00c888a9ddf0ce47778ef18efe2922777c3451dcf25f450a4de792b6277417183b9103a379c3db8947128a21cc49a887f19fe0c0c59b8387070a09b40cf80970b66203c40987f91086218c41a81cf021e1b84745c06f049d379e40e899f13ba0b8c1dc85e10bbe3a3c49c893310e621f45c98303070e0e143da80971d151b161bd8d9f1bce1b1419c834306760d0477387b7128a24d459b859d0efe282e5488a0b1459341e18380970175282e505898d1cc2375c2f685e90826341a776c01911c93b9e3bf881f92fa28b2362cde70ae60b8c1dc881d0c923a9449c893310e621f45c98b8319fe306418189a1070e0e143da87b70386025c14a85e1021e20cc41a882710c202ec127870f0d8a1dbc40f80071dd227ec5bf89fe9d4b0b8c1dc8b370b3a3a3c3db8e95128d207617183b91d4919262b982e30772192449c893310e621f45c98b8319fe30641818387070a1ed43db81c3012e0a542f0810f106620d441388610176093c362876f103e001c774856d141119262b982e307722cdc2d98b870c923a3c3db8947128a3824439887f17060c0c1c387f9015a025c41480bb0ada2072747c5f9166d379e6b98e8f1bcd3a966b88939126621cc43e8ea49bcf26cc4f7896f0ae60b8c6f387b71dce3bac7744de79c12379a775cd71164235aa774c5df0bc20b8c1dc8ee9127224cc439887d17260c0c1c383850f6a02bc7454ee98bbe178417183b9166e16cc5c387f110262c944818ee90f6a251c4a2887310fe3b441c34ee985c60ee438b82950e1a0e1437c888110e626825c3c2e3170d37ae6f580ba9dcf287c2b988390bb237843db8e091505220e1ff88831db728dc6e18b811491220e1f2837b0066367c44183390efe3b6a772c0ad060d3b8e26484849dc31a945c44edb80660dec6cf83e511060d041a1833907f22adc516897d1db624cc5c987b31dbf3b7c4c68dd69d233a441834edf8dfe263473080e30aae0cd4198877105ea0bdc4b2804115e6127c76ec70f15d53b6e55b8a2d131a0fe459b8ed98b3a375a6f9c1c7060d375e07183310aae0cd417a82f70a8e117c0204883804a21061ff8df30ad6375a406c3b910e633fc0e189a105c60c0c60c8b83080a101c59b8d710b663b443fc880f0fda20a442d88170176002c04d876f16660e2c441894d0f66302440688409baf38ac3bf4809880a101c17183b90bbe2022599c6bf049d22964d58de11335009632483b905c6009449c8873060602b449e88dd12662e4c3ff83ff080a101c2b9881d0eee15a423c869300ae16d409a89af109f15a4427860309f62cca427c5d91cc2366a41cce61143d2076548804d1b320d6c28fc0e301f511e62b489af077224e44398cff03860b8c1818c19170624f446e8933172621f4202840708f216cc2fc8ed10fe21fb43d9838b164a216c38a824e88f315b41ff8405080e11e43f8883d164a063c2ef84fb0c0511e62b683ff080a101c17183b908f21ecc40e851f0e2a180c7518dd6903b204459288291d4602ec04d80970ede1b141c54479880a101c17183b90bbe11e45924809964a1fc423cc6e71d450096202840705c60ee459b8d710b3a16cc324802510e61ffc5c18cff18320c0c4d081c30fe2204c3fc80ad114a20a42fc85ff0d7a15b405d800b01361dbc001847916491af62a48ab688f31ddc2b4868108f220e440686bd0f6620744a54649941218be2b489ea804b009430bc0eb1b3100960128d9b145912b667f8c19034f070c59c4025966e16741ff83f9077200940d389cd135626cc43b835b01c626f419882f505ee2fec2a34025931625bc4b3887706b6038c4bd8331004a087623f8546834f251c4408b370b660ee46b88405080e15cc17184ad0bf21ecc40681a7071609bc3f88813164a218c481870b049e1be40d48bc91341069e3d983ff080a101c17183b91da221d44378801113a18bc0e386f704e6069c08780090016192460488390c2e202442781f70439192603a881b1072201c324821c834f20cc41a880710962044604821d034e07da317c7f110261fe44248867164a) (ReplayFast.packedGroup 6 0x185c516898d00661f9c427c04d06b6038c47f843d01f914162d2884e896b1fc43f68b250fd61c2c25a85049e5b0ffc781c3ad1b2538865008c8d1c42370a720c5150bed38861be89470ffe0d0c3bb85690cde1a3434086931a26251c3ff8d9b129a200c43980331cc2038c2ab85150bee05e447f835b1c422a2c1ff8e409c432a7430c863f0382202c7814c8d86fa251c3ff8e2114962bfc1a18c8c9c430df47108617145a0dec74a4f118f220cec70445bd89c616f2710ce211b853a562e185490182032c2a38d011cc217a4071855708be3c440214e21928e170c171834318e63a521bec37d15ae38842ec86171e5739845114f2985ea3c9e31487729e4b170c791c5951e433bc42a44f1f85ea2dc2710c9f912f21e4401987b70f660fe41ff8a870fbe2b4c3828acf0c2e3c7c511484f820e16021bec37d109e388457f4f1f86b63be666e88fe80170b8c43888b1060e02ec005810b097a161a710c7910f6600cc3db83ff15221f7c57c870515d631dc5798621131a1bfc710877305ee0bd477c89b49e3b18842e187730b220bdc17a84d1136938863108f1d0ee60bdc17a8e2113693c763108f1c909f0df458f8033109e1f8c2b68a2f06b63984517879113221edc1fc88ff145e1e4450789910f661bfc3db83f901c6375c66e83310b122bb43b886d10e1e2bd278ec77305ee0bd467b89b49e3305cc0554f139de21662427c79106fa1ecc3db83ff07f200cc4278a370fbe291c3828a430ada28541ad895d11fe25744ef8cdc9e1b05cc2cc4ef9893e156c195866c9c4336d424f85f7133b05dc2ab484f963e1e441be87b707f21ecc01983430ada3c4c3a586930e161f9c3bb8923125621c446e8b851c423c6478d85691a26213c1db8ef9133a276277cc3ff080a101c1fc8e1f102220fc7868e971442167477c484f86861e443db83ff07f20b8c43b8303015a213a74bc5271d2d3c6e4a9899d13353c661a186930eee248c4388f1785c63c02789c03306fa3c4a0c7c18f1e2b204441f4f138f221edc1ff85691e053c466d582f50b321dcc3148d029e1f39844ec4f0d8a4e1fc40c785a10c053c2e730899a9e1308141974ef1828a0284068437d963e0df47788afe9e0f0b8c1d68d93070e3c1643f888e9de317642ee8ac70b86165440f80eb0aaa3bc42a44dd585c60ed460c886f10fa37521bec56d06f93c0e54087df15453bc6073814501a10df658f8569154e15a42ee80331b8617643c883431e061ddc349837d15320b8c2e18f010b2a21bc080887d1de10df61ff837c9e070b8c491887115323c062e18549015a3bfe63983029ad30b8c6b44ef198e60e1a75bce6114350df6730837c963f3adc58f44f581c633741988335187e0bdc27a88e69ad30edc6b44edb89c61fc2767c85d049d315e17183b718ad382e1718e0a9d93157c51d4eb7806a35ca66ec0e306620cd461f82f7041626fc75b849f175d0df65178a1b0fbe28aa019c37d0066299c52c8ec919ba3b3c4a643bb877609bc1c24ecf900637bc7788a169c3f101c2028b2499bb0df4019837b1b3e299c7648a591d9e16cc2da85f90f6e1ecc70f8407080a0ffc5288cdd14b627844d1895f0dee1bac76d4ecf94b237bc50b8ecf127e200c778c77f06723bbc1ae8a509ddf0ffc4204edb8fe22984592869f18122972767c85717022942764c37d1d8f298c758c2d514b13a06272809299bb2e24352869b1d9121061d9818d08610f964f1801700360064464437d80660f944208a4d1d9e29341dc8dbf166e24fc401893910e62b644d08ae51afe2c041be8b81152a247c1608beb15f921061f2837b0066367c420833919ba28fc51e8ef707f23bc44ae8339068a23fc50a4cdd90820f94019834306823a0466e8eb09d8b24d459b4cdd86f6367c77b8cdd158d3ac67628ad49d03210419c877f10820ce41a1834107ca0fe44c68a2d11ff038c47f4d658b5e3592420c3e500660dec6cf8841147e28f477b83ff1db521061f282e300660ee41bd8d9f10822af47408eb110de2e9443e8b93127e0e1c3db8575166d3ac6740889b1d622ab417183b906f6367c18189a1015a2b34738893317261ed4712877a9d632af417183b90b4e2cdc763893891372af417183b906f6367c56a8b1f11362cdc777886f10fa2e4c1c385750f6d3a061bd8d9f07fe2a1c5c086c595aa3a0456a889b077233fc0e181c105c60c0c60c8ad510ee2b3455e8405080e27dc4bb89b9166e138c2d587f110262c9443189030bc63ac436284ad1cb61be4349870b17293ac649189450eee1ecc3378ec28d8b21fc362484187ca0dec0198d9f10823bdc72e8ac71dee27cc4db8973103a3ac46f78a211dd23bf63db8945126a3a92420c84107fe0fe475882e307721e6423c85a3166e24e44398303134202b4497861715223bee516835b0a92152c27785d5009a053c07f492f8ad2213e54e854b08fe3664540892f1c7911e620284070a760b8c1dc89b713e62b1c77d8939126624f443987ff17262374181877708f21a4c02b85b5026a213a77dc3ff150a25d41fc8b370b3a15b45108ef986b6375a758c2e307723ac477b8973136e27cc55585af166e24cc43e8b93070a1ed43db8bdd052a17847664ef78b46177459b8c1b0f6d3ac61ff8ef51d622aac54185a30bba2cdc49c893310e62e4c4d087b3155e2e2434d86a51562))) (q (ReplayFast.packedGroup 6 0x158454145bd956a2a3c1ff8e0a88f31e44171853b08f216f44e8898f159217744698a9307fe0eb419d87b7128e25144a6887310fe200c67f830318320e141c38f2d085e070c083810b056a25a2469c4790b7a26440198e8d109e28ba44dc34118ae30643f845bd8a76009401987dd0fb616f44698947128a2534439880313d2226c507c3ff125f0eb4708489b8a761f743ed8945128e21cc4a6880313d2252c46e894912260b8c5428a1b0bba23dc43987dd06c61e04337889b009a2a0429487510a3e02b450783070756356c4974a0f8cde072c1088de914172614328489b86c61e0475981cb009a2a04294851f015a0c1c1d587a90b3a226a4f4c87f0f220b8c56289c9130e2a3c1ff83ad067610c4217830319fe0e1c1c28c1903160ad404b81c312d302ec411885b0fd6396c12748d38b7a1e4446983ff0f6e17642ee89379cc22882469c033004a1f742de8791150a25a450d85dd0f6e0fe41b188fe8d8b1e445628c6d151d185e1ff87b68b7b00cc01287dd0b7a25344018f2d0d8916f61a087db0fba16f43c882e30f6e1ed45ee85dd0bc226dc4f98a85158a0eb47968f070e1a22444088873106a315c18180af021d16f63ee84d987fe1b1223cc0250a7600cc2b984790c2e13644a2894912963c4448988dd15261f847468a2f06ea2bec43f898f141a15cc29d879105c620644be893719560134553892f0b7a0edc469493792fa2bec4c886ff0e061c1457a8aed0c421dcc0268aa705ee0bd449789b50b3a2c642a3492f8a52226e301888382fa322a26cc7910f6e176474684d88c2f11e42b980250a761e4417180330fba1f6c2e186170f6a251c4a48f1110e6244c54788830a9202b44f48efe8c2f00cc01287db0fba1bfc2e18d010ae614ec3c8837b11363c4454786170e061c141b18a8d151615243c08f1d0d36032c06089371b56166244dc5c30f6e17642ca85491d2a3bc2362c56b1501185e30b8a8e88f3009401983f9080e10141ff8479128e25244a588731226237436283390682226c5498a2f0fc22bec40c892f12fa283c1718a0b076e0c1c09e8c8c941f085c5e94a0b9956263c50682e31416283a655c2bd17a72f4c3a84a0f868228bc549898f141a274419c85270ea2180c159821702fa11141d58307015a013407f4a0b8ae614ec2ce85bd0a9202b41da489b86820ce41ff83f905c61f743ed85c314362a3c4418549015a226c4f4c9e918e60c1a4f4c2170ea214a454043b585c60ed46f9489b93d225a444d46c58066009423c894b11ba2524489894510fe251c43983ff1e2e2a4c3f0835d15f6206450585d90d8a1362505c3ff152628344e882e3080a101c1fc85730a761e44746892f1416283c1db8303191b04d43018bd38a522a9a507cc1905c62e0c2938e970ea2180c41e82b302fa1fc422286df07560c0c67f81c31d45282e60c82e3170635a42de492f945e283c4c883f90e0a337457648838d2a2a0230bc5c30e06185a23cc3ff07f21e4444184790bb23adc3ee84d99cc228ba23cc7b308f224bc26c8a92931b18843b986d105ee0bd426889be925f344c3d987dd0fb627a4547836311371c1466e8a8a91070ffc3c880eb08f217643628f2515251b163ee8e8c88f31ecc37f86c50b862a4c3f084788d8b1ecc26c8a930fb62a3c63b86178e0a2a3454586210ee60bdc17a890109a23c842cc44d98dfe1f843ee847995f631dc3828e9915e90df67868590804b11e40128035956e00d456a402588f229241be80330f321f8c0128341145a0ce44c68ad50f2213643248ac689b311e4524837d00661e643f1802506820ce421684d9128a24d459b859d1415185641380ba89b311e4524837d00661e643f180250682207c51683390f221edc3d983f91dbd009656a8a490f2213640128ab70b5e2cdc4998b9319561eda26ccad514920ee43cc82e309b2372c59b893910e60c0c05686171df511e61be879108f226e44bb89f7147e0d0c362857311062ab470b8ecb080e101430a46c58f221b1444d48838a760d0c3c88573170e101c44144799c8611e2324cef707f223fa23ccdc30abe35cc1be8479128a24d459b85a30c9111e66e1855f08f235ca012c7911dea00d4012447980660df43cc87e3085a11e42ee86499cba136629d8791004a207429d8791004a192223cc53b077221dc3c882e30f6e0fe401284790b462cdc49c8873060602b4497437d80660df44a388730ffe136456b8a3f15aa0d0c3bb866f0d1a1a043498acd159e2b4c30c87df1be92606321883b923a1b5a37ec91d0c7d13661be86fd09b2260455b44d9928e1ffc76483430abe136237ec37d128e21cc17186fd0bba38845248aff158e207c1a08f008dfb0df44a4891305c600cc6468e2114922bfc563861717a62bac41d833b15221f7c57c86fd0cfa1c1415e87510a522a9241dc7911412273457f853b129a200c4a2887f128e23dc43982e318321bf43ef8a9107fe0eb47448e87070e0e142178cff060601cc083810b0386086410880bb18c239ca37eca2d141227344c589451162251c47b87910fce2be4216867d0e0a38a470288b30a0a20ec30385a11026240c37e4e298ed22614325483b929623744a288b1128e1e4445985050b0238a430986110216042441d860297a729244a388730f2200cc79787df15220eb419d8bd319fe2b840e08e9a9e5f) (q (ReplayFast.packedGroup 6 0x181c2fd8817191a24e447788730c6a328418345fb8e32124c6758c0889b31e441a084d91df9001e012847900661f8400385d90bba17ec56289370bba27cc4db89730bbe1e4417183411dd63ba43248e1f127221cc378889a8bf71f8436288c512ae177c2f085dd0bb20ee43c882e306ba3c3c78585fb166e24e4499887310fa2e4c1c383850f6a1c3438180751022218c41a8975021e0154097824f03860c1a4bac009012e0ed412745fb903217647858f0f0bbe17841dc879105c616742d985b50bf6152405689750f6a251c4a4887312260c0c18382170ea125d63868705164a1e0437986eb1ab61fc24abc5d910c123162ef85d907720b8c1bd835d10c23c3c78588c5166e24e4439894f0de623fc09586dd0dd61e042aa855301c603a40738a29144a048c068869b178e14b42a549538dd628924a7c02900560c1a47fc6f11bf123161fc8d130b3a255c2da85b30bb23c3c2ef85fe90c3398451546c58bc217743f083b90f220b8c1a08eeb0b7a1b147478939126621cc43e830316ea30641c38385015e070c087883510c22e4c3da870d0e06093a362c3410f220b8c77583b906ba17e459b8939127624cc439891310fa2e0c1818b751832070c362884f8ad626ba362c7b1080a17842ee87910a4e202404488190ea117fe3798df8808f070c404400788f200940198007008e17fc4a28935166e168c51085a312ea213a2ffc033004a11e400380470f221edc1fc8f1b0bfe1e443d9870b0f6e10142038c77004a11e40038033008e0d74216853b07721dd43248939126624f4439887d11ba1b1446185719022387c462885d0ae204b40c748c38116021c30146c587f2168c4ba88ff144119263c88b371ae216cc2d186f312e627cc6fc45ff8066009423c8007008e1f843c8898914562b141ba8648808f1f841dc82e3068216f40238c6d0dd61e443d987050d8901762d18b36808f10b42b58e2a800f009401987e10a7611e41dc879116ee01744a38945129221cc45488f7126a21fc4898b371ae216742d988c30de61bac1ae85ff0076253c4cb8007006e203c45089af008e14a434a84ae8bff1e441dc86f30dba2cdc2d9859d1ae20b8c4a98ea5070a152405683070436085c4cc87050bfd26662ce8549015a0c1c0e1802b133217fe2ff87509333090437f870d049e218c4098a031a7227fa4a9c79107721bcc59b859d1a0235c417183f9080e10144ab85490a4e02b418183070436085c3a8870b0e0a37a2293c08b0a4d230e1718987140a28ac1ba8549015a0ed418183071026086c10981cb12062b7c37c8c610f021a6c574405d8fc21e443db87b307f20d7402e89531332266c4e4870519ba270202ec79106ba1edc202840707f21ecc3f0842d0eea281c63b870b0e0a01746898de9127224cc49e887310fa237446189d919ba27fa461c405080e0fe429d83b90f22387c40b885d118637cc2da8571025b01541718135025a0c1c6fac38b0386093a6f9c817118614ec0c78df30ae3180c29485709be7344c2ce85b30a92255c05683b50fe137a63c08d13166e35c42ce85b30de61bac4ab8e6d0d36375c51249579bae255a6b9c6eb1539356e4bd869b12fd32ae3758ada940f1e443d986ff0f6e0fe45038989145639846eb80e319ba0cc457487710e1e25945784c8d966e35c42d986f70fd92dde23c83b905c60d045bb8c6d928e251443989351ce92f4e0568e2e96ef009423c80330fc21e443d985bd0e0a1bac1ae86c493d31a6c3c046c58ad61e047078a9c8b7b15ac5514479804a00cc23c8a4b0fba28dc1ff85bd14761b142ec89a51cc228524d2c33d1c151b163ee8a37075a0ffc4cf895b13ba1e4417187b7128e251443f88b1070a09043628a3d0a5e167c3b7857f18a2181425886d714891b1651b879107fe1edc4a688031e5a28544cf895b13ba15cc36283391cc2038c2f6804d01f603f4469c14b03311b1617183ad0f220ffc3db894510fe0e144a68803128e21cc67f8e8904da3aa22dec47914960dec2de85d90bba28f42e185550b2a15240b780a51de2032c09145bd88f200cc0128a4b0fba28dc1ff895d0f221edc4a688031e5a28542de83631cc223fc07185571a5a39022dec94d10063cb450a82e30f220eb41ff894510fe0e1c08085c30b3216542a4854708c214440608d031e52222a23cc025006611e42de86c5157121ae1b187808d8b157455345bd8f220b8c3ee87db0b7a1b144b483ff075a0cec160842f1122223c446887310fe2e4c1818cff18320e1c3db87b517ba04bc0e181610bba1c3438189b713e63a8c59246c58f220b8c55a8ac51392261c5028a8f0d8a1774297859f07fe0eb44a288b310fe22c4302838518a215fc1208af109621b5a2dec5730b7a234c4a38945129a21fc401886b141e25a22d6cb25102216b441f8e9690d721cc3c882e3156a27244c38a8f07fe0eb419d8e89085e0c0c67f8387070a306415a8097038621ac73f48d38ae61e4417188d3134a17844b483ff075a0cec16087b5085e1c343818891111e21cc43f8c19060633fc1c38385012e04bc0e18b76934b1e443db83ff12d3269454148d38f222a3c51583ff1d5916f61a085bd11a6253440189e891a70d043c889690f6a1c145e9887311a60eb4705893119fe2ac455781c119712f4e44889e99e5a234a4c8c2f705ea24024b4c3ff11a7) (ReplayFast.packedGroup 6 0x86c2f185750b5616a470f8dd50fe1086e2ce85d9157a03ac7914059804a14ec0198007004e1f941ae83f915a62b5c51f89f712ee26e402c8947128a25244398935166e167437886f30dba1bac5688acd1536086c511861b0a92151c3b980c105ea2fea10dc405080e0ee41718341113635ac5ba83031c3e16ec40781c3015e148c3f9848f096904b63758acc80b31e443d986eb159a38943c04027947e27dc4dc879105c60dec3ee87db150e2b4c1ff83ad067634ac448888f111a21cc43f8b93183233fc1c383850f6e2f743da81c302c20a5459287031d9d001e00380271476157451c4027800e11e43cc80250f2200cc1bd80271dee28f402c8a470fc20fbc51b812d0f6e176477380eb067a2104791888f0b3a3b12096c7e1146e28f429d895d13be0ee43c882e3128e25147048873126a21fc19c833d166e0e1c1c28a150b3a040412085490a8e1e0405680cb0eb20c1c0e0828500ca139c2cc40598f223bdc02c87b70f6a176438187050aa615545228a43093e18843b980a705ea222a02cc95b13ba0ee41718947128a21cc49a887f166e35c41c38385077616742d986dd0dd6203c3fc8813108620d44318059021e002404b81cf060d0166037824f0a92067c7724027804a001c23c879100660ffc51b835d0fc2291c02c8a1512fa1e040138b3712662e4c3d9870514861a6c3758a4080b3001c2b58a38804f291c1ff8405080e0fe44cf895b13ba1e442d985b50b4628f4013894912261bcc36e86eb1bf2149c4098a4514821c2c436861b05861dcc3a882f705ea2fec337863c804f291c4ae87b318ee1bfc3828a45131a290a003c479077200943c882e30066001c0138ef700b21f84096821b0b5e2cdc499887d17260e1c3db8bdd0f6a05842ec8454843704b43c88ef715060cec70482bd0f6d04b61dc82e304360d043c88ef7150604b470487b680b31e4477b83b900b2090c2ec85e10bbe0ed42d78b3712662e4c3da84559e163c3c171893310fa0e1414a8387127221cc4a7807510222c9443188351da614cc298810f03863b021dac05904860af62ec883884870ee43c882e30f6e251c4a2894b10e624d443f88dd129e2cdc6b88387070a0eec40c85b30b5e3594120880f156a209c36e86eb15662abc30d8b3d0dae132426d81c11a0d01663c88ef707720b8c02c87b7025a086e2d78047042b2c8459b412d868204b43c882e31dd63bdc4b789b31dd101661a0812d05c63bac1dc8947128a21cc49a887f129e011c5ba8c19166e0e1c1c28ab5038616cc36e88131da2218c745402787fe009c4b440478682314a013c7e1004e176402c821510723c3c78585d910c20b8c1dc8b37127221cc499887d1276244c3d8804704361bcc1718b37126621f43c883b9080e02e42ef8e1f10621774059810f071624e4439894f101206a429e876e84370c1c10d82170bfa15743a88aa2808f0b8c1dc894f0bba1e445ba830318323a1402342158b5e20e202cc3b905c60d040968059136616bc05b8b37031f2c84181412d8ac227ba02cc79105c60d0477585dd0772016459b8939126621cc43e894f16ea0c0c60c804680b31e4417183411dd6177c2d985af12de17fc55a4027877219241ae8215127a237440c80270b4620743c8893317261ecc171893910e6253c49e88dd113221f41ff8405080e1dd4096852f0aba14143b7857f0b5a203422d86c300b222b470f412d8f221ecc43983ff080a101c55a8c770e1615c2013c81d042a24f446e88190f2224cc5c987b310fa24e4439885507fe101420383b905c604b402a8059038e0ed43628455016615744068e1f0ff6206c0c788311172201c4258603021e009c295838b0e0a0af43a7824303ee088222ac3f913e225c455a8a1f08aa2aaa362c3f90b5e35944f88971156a287c22ac70519ba2ac2096c215127a237440c879112662e4c3d982e3077224e4439894f10fa1b14096874d00ae02e418381c30396157422a880d1c3d1156460889f0a621dbc22a85428e9b1e443d982e3077221cc4a783ff080a101c2ae85ad901a16b4551412d8f221ecc171894f07fe10142038ab518ee1c2c70f881110ba20fc74b812d0e9a180a362c5b50d8920764d9855d135d20664f785af118520363858aa28d8b16cc2d78df90e162ad210ac405080e1e4459b8d710b6616bc2d1896f13de26cc55a86f30dd6149c6fc8aaf0e161ecc4a3894911ee203448988190f021d4434d8a97042a2ac424986508c930ee43c882e30682192449c893310e62e4c4d083030f6602dc55a8aaf06ba1c144f48ab08c931e4417183411dd610141dc8b370b6616bc2d1896f13de26cc55a86dd0de637e4409870b10c61ecc4a3894510e621fc26ccb75119e37d2003c47907721e64012879105c600cc29d80070fca13642ec85dd0bc2192436288c5103a3a9449c893310e621f41818e07070d231619d8eb68d8b1e441a08ea50f220b8c1a08eeb0bba0ee449c893f10e6200c4a7884113ce26ac774464987fe2a1473085530aaa286c79180e7068216742e28b3701a224e42a5887308be26845ba89011512070430f8e1289b314ec1dc879105c613643248ef70f6e251c4a28f1110e624d459b859d1d4a152419c80ad060e072c3c086a5151119261dc879105c6101c20283ff12ce279c4d58a1b06c61e0433786a50d3e2a245458a810396))))) (q (q (q (ReplayFast.packedGroup 6 0x16742d785a314aa295c5298213142e151c2a4846d0182032c282852309f2140c52e87810d4a084452d452393c62584337868f0d06296c52e86190c7e11fc24088c903ae0192282ca170b3a152406580c10a8e0ffc4f1896114b21bfc27c850314ba1c3c52f8b1b119218a436986d104b22d32281c69f0f0113e619c84b58c0210c2109c3471ddd08463038bdb0c9a0844109842e895f009452c84af14a6176473084b489eb16d41de879c89b30bd478444af80660ebc3cc87e5004a29840768a670f2229645198a530d2a013425787b7128e23dc26c86eb14b615ac50b83750f021a6c52e8a0b06ea07b40718c8b087a0cd226cc79114c21edc4a2893514b2294c37f87030e0a297c52e86210ad6285c1ba855d14aa1e0434d89c71a5e16742a38b191dc61b42257c02514ce29641d780ed00661e643f28a6114a60134294879112c20fe41ae84af0f66252c46e856b142e038c645833101f605f40ca82f70c063b6406a44af804a299c1fc8a59075e03b401987990fca298452989e312c21c1452e84af096b15ac50b44af86ba3be2256c0e306690ebe0128a670f222964519803314ca03b43ee87db14a229841ff82c1075e17642ee8a5714a61a5429484ad19a21ed2256c7db14c2299c37f87030e0a297c52e86210da21dcc2688555014e23240dd86d2875f28cc52882c107fe1e4452c87b71296253446e8803095a285c1d7833914a614a402688830c0610cc1d8c59d18e50ebe1ff87910f6e25344018949122628cc16089e11346257c217843507620ebc0c28a530d2a14a43a886ff0e1a1c0c382870b14be297459286210da61fc448e86ed1cf6296a256c347031a10d223cc61303de193222dc46108ab139c24240ed9d8e00960198007004a29347238b0101da0134554845b08aa2aea22dc55d15b1115656c833b152a1f8457e834114620ce45548529132a398464585d902fa10f46eb859d166e0ed646d860281db293456c80ed15ca1bac0e589a115fa21d45d288f1127e2cdc6ca8de715b216bc55d859d132a38bc2a380c108da2f6c57787210c421dcc58d86d3037626d2076cad901da2e9449f8b370b3a16bc55d8aa90a9215ac2a38a3108fe0304471861f057b25b43b940ed95b203b456c8aa9057a17642b58e6114610af67238b01155201343cc8ad9057a1f94352856b10d628c215ece4716020ee41718303015a2aa456c87e115fa14a42b58e2f14622cdc1ba80ff127a05f402cc8dd0c05009600380331606009456c80590bb239846d442958b86151a02cc05901db2aec058c55d1551016652687dd152a1f6c57e82c106760eb402c8871111e247c21b8e27146205f40268c8a80b329343ee8a950fb62bf4160833b075a28444ea899305c60c0c67f80ad0386002c6ed8acb0a92167414a888f111a225443f88b111ba01640c581070162141430183870a6a14941fd83fd164d016619d83ad19fe070c1718303142227544c980ed00b10a565268a13123e10dc7138a3102fa365a02cc33b075a0162121c18d017503b629d89d5132614dc29a87f510522aa42b580ba80e7200c470405985c622642bf889d0b02116c08584dd0959009e080838a804b001c58080071c8d002e2e18548800f0b8c0198791004a001c4dc897713ee28fc0138ad70772002c3f08a8707fe0cec02c8aad00e61edc5ee87b51dae0a540768939126624fc439887d10063a141c3843102c23c540c840ed8f220ffc4bb89f700e61ed419d89b9166e169c281893116ea2b340e086a51d8501ce19d83b905c6251c4a2894d10e624d443f88031d0a2cdc1c384310b4e16dc0ac8ed080b30cec1ff83b90f220b8c29d80590bb22e1c0398b37127224fc43988031cc20c0c21880ed1445016619d83ff07721e441718c6d0f6d002e0038033004a009c56b8a3f0f221f9456980590016090c3da870315a21c1456786210dfe1bac56686d31c4a1bf214ac3b905c60d04023886f174a21f449f8387166e05842d38ecc84872ab41dc89f712ee0b8c4a3894510e624d443f8b37070e0e141dd85a70b6e16e436e86eb04822af43fc881315a22b3441a88630c362cf436b84c909b6070418380b30a7e043c3b7806f035306a4599400b8016176412183411e55090e005853b07721e443758b87159a01cc59b893317261ed4712821786ba1e02039c2e30b3a15d42a48387015a38fa005c53b077227dc4bb89b90f220b8c3db8947128a21cc49a887f166e0eec1c383850de21b7437581330b76203c409805b15a22b343f6810b0aee209c43188af0c361dbc0d4824f0fd601cc3088acf0d3618fc0e08b750682002a02cc033004a001c01387e515a60d7402c8aad042e086e2ec8e391e55085e0038aad004a0fe4019802715ae0ee451f89f912f227dc4bb89b90f220b8c10d80471446085c4998b930f661c1427a8ace842f0b8c1dc8a3f155a26e44bb89f70436011c51184050f222cdc2d385b70b721bcc36e8df90e161ecc4a2894910fe244c121804d15361a542918751042e038c18380ad01f5090e409886307720b8c26c421b8f2221bc5d28b93127e1ecc59b870b0b6e16e42ff405980660094003802715a62b5c51f80590bb2086c59b893910e622a479583b913ee25dc4dc82e3068235ac1818c19015a2a6c34a804511fe140427c8b53095d086e2ec8f2b13ee25dc4dc87910682) (q (ReplayFast.packedGroup 6 0x3cae1798421065d3c9617580e306aa0cca791c0e306b63762790c2eb1a3a3b3400e8e9497ab177c5ea4f1d8d523c5278dc5df18113c5e066836b06313c561bb87809e230bcc60b4ba983da2ea2787c7e11c1932ee2328cba9e1b06bc0f24bfd81c62ff2785c0cd0a993c26066831a9e0f07ec1974f05886210dc14682c49e0310443e44eff803a06b468e4efd8e36302c14b8ef499f723dc67d4849909207da77dc87106113be61398277086d3bd6303864c913f0bac44f4eeb835a0792774c34910193b9e23282de9dcb1f6c3d04ee38d562e6a770c13908613b7e3a486d2857f16e43ce42b985720afa6ecc3311bb20cd276cc69b0ef93b5e1ac8d3097171a54022834717153b4e3c287b29da313442c84bd78f220ffc5eb4b138d3a2c4a767c2c1086d3b3618c809f1a393b2e23382de9d9309cc217422f866e08bc1984ec782420e9a761c77106b20cc2760c8b70a553ade65084309d67118c2444eaf82421662756cc930f693aa623184849d4f2c6c2424ea5819a1522751c6350ed60c1274cc47d0da2145c2354e9788163a5c0a28b2c9d2f0d4418b4d4f87b2353a22acb1b08a93a561998ccd06613a3e00f80d29d173c141c24e8987aa0f5c0324e8788461cec3e64227851a089a742c6a3173539fe3ce86f1077a1fb273dc61f0c8539d62f6811d0b2927f629a89fc9ce70f6c3d14ddd8b0e15fc0af81331bb938fe4778873119e18d271cc6a1040308043334e378fa61cfc20c87c89c5b0bbc1788db0851f1ed45ee815b051e2c92714c05b120a1be24edc631119d25864b08594926f276c00c801b002e231a15fc2bf16890046008893691c300444704839802220e24a7c011129d202600888089897004462548ff802223fa41fc011107d375e0088dd69c4f00447574e2580223a9a5ffc01117fd31060088c4080f3004403c4077802201da01fc011007d26fe00889be80f7004403d404180220102021c011008526d600889b49b8f00446e34d278022349a68ec0111a3931360088c4c986f004461b43e780220f9a694c0111a512d5e0088b5696a300445a8406580220192710c15502920e9270bc4e709a5384614082dc9c1f051c0914db1802236c2705c011007e010c2ad4e0984f60992702c0111c09381e0a4812496f31f7c5bc4e058dfe1c144da88be938f0c5c18d836d03c92666310866c92f307c4663864c92b307141728304805f0d6419a401581d20cc2009c3611a8d004600a8013002226644e3899912f215844ac8363005d085610a8b749beb188439b89f89be71ccc3e44de98fa21f221dfc3bf039a0c2215dc2df0ab5072615d81c9043d37562f287b69b2f03a419b4d37841a0ab469b4d5b8e1e339a69cc46f0c1618d2697c4210f9134ae3e887ca9a271f743be48758d4621d2683c6110c261fca680c5910a321b420aec7390bde1f320adc15b02ba1eda675c7cd0ea61f2a66ec35b19a3038c5e74ccd85560832664c35d1739328649a888e991b07b419b4c73852e31ca645c1a5033a0c02639c28b085d31b608f859498a70f6418d4c238ac2231a48dc787123530662d387890f392fee16085290ea12f361df8e3684e30efc1808271085d2ee62d78b36974b09841d44b879086073a280c5010c952dde13084230751071e1e1842e834f071c0d34b738b3a1e725b5c715102d2d9e04b810c96a70a941334b4d8d4e19125a1c7df0f4522162ee878f0f6e16041fc810107450f2e1e587f9110926660098011002a2662599c6dd00450f263fc888507912c661fe8e8894271e442038d6c941710d409b842e940f07fc209833493ff07341df830093f3098436949f18f2233324f1c78518a9277e0bc81730749271e472856311a926666898908932b03840cc403186ee1dfa017c031005e147a4c6c6f70c16183459c498981fe03ec0b4819892eb1b6c011497188221f5c3e549698dd6008a4b3c89d12652586288859892bb05b40cc495b86de255e0668316929f0fa41f58064926f1e8c3d083e907d62dca47fc7a30f4218fc0aa8c2291c30f6c71648db874609f41d448cf8ed60c02462c421074107f60fe879714e1230e0fe8a70915b27e400c801711cd22a630682e51165227e1ab832e90ef00ec3f88876913717cc39e87cc912b1f5c6f048838c46189446f48778a02058c592487584060d8411d4861815e0b9c181485d87860cf443988ef06120c0405a80af0ed60b9431a86f50dee11bc59c48418fc23b8241fc5490a9605545e648399b8a2daa40cc60f1685203634687769013006400d803e900f178c604474f868621da3a6c7210ccd1bf65dc8b368d8b15542ab85150a591b0e34087768c93145c296460184fe18fa2ffcb9917b517f62408cc88b5b178c3d945718ae228ba2d4c9230eed15c62b78aa68a7b2d9c181426d833e09b412745338342073a298c6dd15e5148e34b8aa28a0b0cf462944f988be1212257c037007226f40e58222875f022c0448750844f1c343da42119d56072c4fd40f58ac62ad2076c22704460a2c163403386860cec548402586f600cc0128a67146629641d780ed095e1f8452882110bb2177452b80f510ae24fc40182131cc2285a07ac59d0b5e29542a485550a8e154c04f8f2301c2032c07a81230a06164c287852c84231f8452883ff07661e4452c8a330f6e251c4a2894d11de23dc49a880310ae) (ReplayFast.packedGroup 6 0x403c82f5045803a409c822842708524052822d02705ee1f343318f9aa01f403c3e69045187e411c2ad506180820cda807c42708521f048099015201e01ec3118ff3065a19b2807c809201d417e3e587c70852411459d8558a0bb0bd403b505b81c60d6c19a505988fe415e30e863ca0ab07fc19b50538a96275c068505181c639841af904f9b9241360ff8334a09716742a34d559aaa2aba7f9c01b09363fca824c0df0669411e24f8042a08b03a47fb5043917a25d446f50419b2e0cdc7cd8ff71ffe40c401f503f8ace158c50e4d978852365a81ec35f009a03da81dcf470cd12c4e30c8b12a07303a420a8336a043128420a8413204140de36e8b02a06b2b94819c6eb160540c624f866ca05f102c1d1502d81ce3ffa814d02915f940ae00b801b11c540a68128af6a04f039c2ad50258db62b92811c41517da0bac1a884131ece0cca810c0192029407e39b87351ecd0ace1598760a03b210c407501b8bea03a4331855aa03313447d4501785d60d4c6984b339666237a80ac49f0942005c02150138412189400c873d16f9404617583531fdd403e3358f3b0cae156a806c20b1c4e156a805c6db15b540267b384271e8e1f32803c6eb15d9401611e823b04fe0b72801c2eb06a63d7a800c4810a8d3ffe3128623007d347668e80d300be07927fec6e115413fee36e8aa2812309fc0484ff98416109c1974ff78e7a1cfc7b34ff583c2190a7f9cdc90ab5236646c860284cb1b5436881bd04c92dae38b8b6a9fe334543e4872f1ecd3fbe101833287c30f841ef80649fdb16542c881190992019276dc3c30f0a224449c8947038e10c462a8273051e04e476d4feb885e3fa65f283009aeb0f6c6ba4fe786c21e027f2ca2906962a327f1c7950f2629ba7f0c7a30f42172c4a74cdb8e1e336c6304fdf8fba312a5e4c9310c0e2f227eecec90fe20a3a12fc25f00313f6e69387a89fb31cfc3e443d187a20f3c0324fd78f523f561ee8fd387b601927e8c7d118d23f3e3d183db1a4d3f36205832e9d9309dc7644fcb824a01940b883db1f93095c1d04ef39de6189c314888a9de71b4436b82a90e4a3bca5c7c573139e2e3a7e3c0c10a913266571868d1495004664c801091c332644704839993220e24a7cc99129d202664c88089897326462548ff993223fa41fcc99107d389e64c8e2697ff32645ff4c419932310200ccc990031005e64c80168037326400d4dc999323722693cc991a4d311664c8c449233326448c4c4d993231321f3cc9907cd34a664c8d2896af32645ab449999321262024cc990091012e64c804a9677326459d406599320192703c3a7074205c470341cd839a09dc180466b9932389400b801b0032010c3354fc5993217142e080649f8703340a7c14f0a913f0619f8b148207203c081881a9f4b32647d24861867a21827dfc61d0c3e2392776cc9900363bb27decc991f7a17d42f980169f7b32642fa85f3003237244724fbb8f923d1c19b4e8999323a227dcc28302aa0fca7dbcc9900ca2d5c26285909de7326400d8ef29e93326419986691e92199a7dac6dd15cd3ece0a48f689aef05e46bb4fb18f76324c77a4faf8b8216627d6cfad16061e245654fad8f0a1e3c5644fab95f61e1457e4fa98dae1b4415482649f4f326400c80170036020a7d1c6d11f461b527d2c04b046d3e8e31482a704c93e8664c85c7129e1e8a61bcc990fba30da6a3c3730fc2351a78cc77102ee3c627cfc50f08ca134a7cec021099a099a7cdc0e7066d3e660ea8dba9f2f1cfc3e64f6982de3da27cac6990ccd3e4e12d86d29ef73dec5304f918e1e297a7bdcf7b14b53e3e1d98c189f1b1b6c52d4b678dba297a0b0c5850afe05845b34f8b8e5e1f1a7c4c1ed1de9039607280769f0f05d40554e818eb6141e2838e809f0b00945274f8384f20b627c0c1ff1885149e0c285269eff082c3334f7d916625143de4f7b8dd629927bcc2830741306e60d86169eef1b8452f4f7589d213527b9ca8f1ee31bac5444f6f94e6072c51a4f6d80be175a7b5ca790dd629ca7b4c0a502453d9e64c801710113bde5588ef7159d3d966b28aad0b4e2af27b1c3f10b3616440a484ef0bad3d8607085549ebf07fc1974f5d82a20fda7adc361075206d41064f59854e1b4a7abc1771e8d3d562138f509ea717cc39c87c69ea31cec3e44f4f9932006400d801711d13d364018d929e971b443204f4982ea2cea7a3c2ad1c493d1607485549c4b32647124ddf9bbe2b8a7a1cc990bea372400c8017008200fc19b4ef78ac2289a4e9c2fd1e811d0e1078ef6800f0bf400344bf8c4e12fa3a0c2f713a5174e3a080810e85173e2e780610ba53d0610780249def1eb40124e9985fa00921ddc78b077539b63c58ef6800f1eb40034e578072395a25fc4bf1d31345e3b88d1692ff25fc73646178f22185a5e6c33b179913d63c584f49cb71e4c72d4f3f8a3236d26e0c6971b8131963078c649c731cb471c48078f1e201a6dcc6251b7133e63148cf8940f0d6450348c585e623120d4c26f0351380630e8e009d7b0a9475e4ee78a1e3b9a704c1af1c11220e31088829e7b326400c8017003624026efcddf15e93cee64c8017003600644da4f399492080c5754bed99322fb2712c0191c493cde0f186428f4f0f4c3d34f3586a2105c1974f33803a076468e4f3185f21dca797c0af0609))) (q (ReplayFast.packedGroup 6 0x26ec0bc9102937713ac22a86370b263b448a091490905115627589bb21d6362422a859321d6440a759cea91f513626887859488ab13ac15784551b1126ee1f890db1b1226ec2c88f3f0a323acc0318fa293770fc44dd8598a293018c7d44d89855e373c7d144eb9b1213ac31b907f07361dca8a3c07b11ca15a445651459926356a893cb49224e16427e3c0170a223aba6cdcfc71b3544de1f08c9d85e2327241cc2eb06a220e418a4d458f3a16bc6a25015a25a2c0a275c4eb226e164c89e9014a2871d1c79d513d8826440a89dd13b14f9405689b84eb0b26104c80a911b2279450627384610905446e2aa911b0aa544fe53a870514f144f67b3852d0ab5405689b90150aa544a653d8b01000e298a275d1371b1218dc894842b0102340c27587a90b32051c23b8122a13b374c3bb44eba26e44a4215859305420a9c6c4863b09d611fc24080790a92031c06283ef050a0192275d137225210ac6c484eb0d4a1aa484e513b800e2992873c6dd1569427615590e716f644c2275d13b225244dc21582a1055e02046c484eb0fc61d8484e90f715fd427689b842b0102340c15082ab0c760fe4337913d213a038c19982f70b32048c869814301f142760258237004a42745348a7b067e44fa89ec3f90cde0ce4192913d06be14c489fd12f004a42743bb8963134e279453487ff1db544f61bc869d0a5a155a89dd129226e10ac1558f251b313b361758ecd066544a62f59128a2732a3436e8a8e96672ccc474513780fe340c86d513585c60eb41c3513388be154a898d0d1225e2d9c0039040a25f009453f512d95ee1b7457e4b85970a258a894cd890c6e164c3b985950b2202a48934d899b12164c83f8121073644a2895c7e30ec21ab2894c77308c636c2893cd0308c201ea892c2eb06313dbe7b78a4e9f233e4452e512386a2250a890ca9d0ad22b3288fc7e1170144762aa85531ece446e073849b008544661b0877ea22f2a8456891158ad628a2872d0e50c2d444e57a870f15d944461b5831689d713ac0494d899b1241fc0b8910fa1a61522886c599221704846d850f392d223a26c4cd8907e2436c879497592ea22f2879d0f30bd2006c16d50f387e216426c4cd8907e2164c2cc8121073601e423187729b1343cc6c44c2f85d630ba884c025220f29dc53986db14f136261f890db220e36244dd510787e21662882c6e1117926ee00d801713761222881c5e92203006c00b8db0a1ff383c3d450fda1fa1e443c68a76a1fb29fc3ca8af6a1f7051c3d450f387e243cc2cc50d38142434a6d9cdb314fa1e5457a50f98a622bfa879c07d21e543de55c90f58abe2b5a879c2db0916007c4dd50cf80c2018c1f94593a19e164c87590f1883a0062877ca890786296a876c2f92149433e2c990eb219e0062875c17902e21652874c2c11511439e20983250fca1dfa872ce190425438e55390dd9bfe2b5a86cd0b91b3142c68588af2a19f433c3148f58a19f01f486c801d219e41fa86cc5930042436486e861f0c76438c00c811f02f2165c68184c90905438e17c82ab21c309740df50dd80420b6a853d0a715d11e1e3c390dca1bf367c3c88a7c9eb30abc7ac50dda1762c0a86cc0210906018427390d921b705e40b88596a1b300740918598a1af29f453990d58dc229da869c145024543460128a7ca16f1f843bf45938b2642dc03f801d12c2433e09181450a9130461718c108b27164c28785110aa5433636e8a8c81ab03ec07e814b01a9432e5678a75151629747818a26a19329e45478a6115a6269451550c78dba2b422c9d0b70bd2164a862c3e70f51430e1f090c186a20c522c9c07f004200742c9812300c2120a85fcb0315ea336c57650a1a1422aba85bc2f916e242da85ec6350dc2297c0e58a44a16f17a485b50bb8f0a1e3457a50b986ce255a85bc5910982008424250b595e642ce57090b18dc22bfa76ecedd15e542be56e870f15b542b6580908ba1162aea6cacd95160542ae56e8adb21531e3466d50a78db62b9a682cd0515ba183c56d47878f0a1e1c57b45318a622be2852c6250ee5428e3d487a107a61f9a850c5af1599427e5578ab30db62ad284eca6516cf2d9c530509b8c3e3cc26efc6411bbd3e365308f8d14bd42665708af90dd62bfa702ce050e0a1c0c44188bea12f0bb477850958dba3d3a4b4c9691179424e03284c90da142460ba816f0751423e2e2854887eb018403183f48447072c19d8222a11b19cc77a8b9197221dda845c55f15b1422630c85570aaa421e28a8ecaa10b07c4841c7130c9940ae00c902aa1030b5c350823c98a70bb4629507f92c2340c2cc507d8ec21d6c14e82790d4e0b6283dc4550da141e62968552a0ef1ccc3e650758ee60bbc1788042a0e71dc418c5071960e03342a484ef1a4e253c837c1db063941b62a98555094241ae0708f668a4f149c21a50698c321a743334ded820e37b2833c5f50be63892832c0db06f1418e17b905f85ea36c2822c17305e60ea46bb827d04cd410653b90138dba29e27a1d00f101317d42f988090f861efc6e48f430ee23cea6e4c5f50be6371c1058dc90ee20bd4823866c9b93082c19b90410aa236e26e3c2f7002e082c7cd4809a01e17cc2fa880901ce0bdc00b84271f75202680785f30bea37243e48427202620246e38f3a9b93403c2fa873f1b92404c6d8500fa08a) (q (ReplayFast.packedGroup 6 0x482416d520b88b61214904c4ef2361481e56d8a43151624c452e45ff839617fc498512585d60d5c89287730366250a8add15b15a5481657d85af15a5480e18d831506de034a671c59906fa338a900c803125d306e60d8856a3ff367c3ce51f99dce154a8b1c3991a9539ce3ce9163149e31545344d4b9ce6352c28b82dea38b458c8e28a4ea3cb43f4897802523ce479451a8a4f0e060d0c8fc8b94a3fb38644f843f187e218dc8fdd0630ee53ae63c886171d721eca8fcc5d90b21468e5678a7123462a1a8fbc2eb1c763c828faca6b07fe2a028f8c7b723e246828f9ce251ece0cd28f8c70f23b947be2ab91ed8aaa47ae28a82dea3d30ce419a51e794f2001c53051e594ee001c52f51e3814a00fa8f0c02514e1477e53e8a710b5e29b28eeca7507fe2a2a2cbc17702de165a8edc01721b623528ecc06501961522680c4cf1a010b2e12a82cb0509097e12f916c9d733ae454751d785d60d4c18a51d5804a46ac894411d80fe04742f6859492db1dcc4b682f505ee020c00388c8a2db1b4c7a3916d0e91474e2ca85990bde340a8e8c385239f057c08751cd84e61d428e5ca1f147638cc54151c995163b3c52151c787160e1c149824ea3731e2c8dc51c5878629a28e1c2f7233b0d644df519b95a2206456750e9a1d229026dccf3b1b7226d229ec53d0eed366e31491b287e3366c35683f1233535266a48aaea33746748cd51c18da20aa436b51bfa1be2e528cdcd9b237e0fc4356505d83a206fa08ec07d0e9204727d7c07d0e91122653c8b3714c1121e17b905c87e3361431083f108b612148d286d11f5e018439b817323350fc63108d85090e12241f880630dae0df412f8fa8a37f366c6ef51bd83b60c528ddcb23159936266c4907f235215228dcc3b9071546ce04f8db0a2ab18a412f86d29b3745546cd919109ce0b6c8d8d1b50a910476089811d23620192832c337065e419401f4d9ba366366a5b4cb6917b546de2ab877301ce18a401f51b58b2246a42cc51b388b61acc3908c8ea363379403b51af86620cbc01f82051ecd46a60b990d29b37366c8ced19d2352116c24282db0b3201846d580a10015366e6cd91a4a35b17a42f685570e823d9c26c8db09b37116c24282db00c213bc7d78dab1b3642d28d5ca6b0ad229c28d4c5911b120fc28d3ca7314ee3dbc3048634a34b116c24284ef0b21468e38789f0a34329dc1ff8a8ca33f072c532519d8b86121a8cdc017024536262c88d8900fe340a8b0d1610f3a1b8468c5199a3321c143818ae6a3332ba43878af0a3070bb48c151978d4a12128abc7e70f450e661cc9157232b118c670519384b61b5a8c8c6a70909463e31b918d8ee6462e17d82f91b61462631b8772a30f356c373871712fd455e1cc9157230b18dc670518385f2079a8c0c17502f215628b7c5530bd2454e00c9102a23b17ac7398b3b0f8d39ce2f585529b170bb48a94c979eb2096c36986d7099e1d2222ac1751ecd0fbe7398b5687330e6464b863707de3d646c584551e7e05e400d4d8b87320fbc64b86371eb245bc7e2911d02f2362c88151658b121b4428c8748a23b0fbc64b86370732128c2a28fc51eb245946c5911c9f4f00947d347c594f62cdc5314455803e134422a43ef992e18dc1f7845f0f8945fe2b58a1ea2fb00948bdca7122f3157453545b195b216c455d50758aba2b5241cc45f20e9164e0bc85e917da006c157866c87df20e464b863707de1a6c2f4877305be164a1f7c3ef107217a416f9074a2ef2a9c89ec56915ad41d658b8d9887df325c34c9177073245bc2e18fc5107205e431d86370bd22fb48a182af054e0a84336828520ea44f41f751778bd620e2820cb67208144f689e8413229f17a400c4839a26620e25b3cb3716cd45360a98155063520e664b839909de45bc2e1914f229a398c31d883922eb1aa4898501394ee404c53e4839907245728b9c2df0aa545c61a99124a29f0e6464b8637229d45361cc8c970c6e45bc8a685c50d3245c42a9514f884e453a8b8cee70ee6338c2cd516f89460e62861c2eb218545b60df8078a2d729b455d800714a945a6175831aa2a30d54892514fa29e45443b951679ed629f28b2cf2922c9362e12c80190c52362a891c2eb224545960ba817100ee0bdc0554969803225a28b1c3b9076629424b4cf4f002e25a28b0ca7310ae2a228afc4f90aa5325e1cc84ef09f2155c7548c96a2bb1f945f3515b825a2b5a8acc2030cd9455e1cc915589de12128a8c2f505ee01ea8a7d14d1a06005c22ac4550b35453603f81711a06166a64bc3290ee526ee3ee8de08f8b1dcc2c9c3290aad13ae8538ada88ab05240b881228733164c2758455229e18dc7ac89bb08fe43ac3e28c971f8e01ec46a90db0d4a1a6c3a486d30732305a3e2cc970f8a1b4c1cc8772992f16541cd8c16937745340bc845509d6453c31b8f591f8e45442c991411376146400d88d5192e436a8a9ce890635453e22a914d229e13ac2c990eb1f8e116c4dd8519003636c28a8c5eb2299453e22a84eb055e116c4dd514d88aa13ac2c9914b9da245265a48e0a9f47010c2ac49bb8daa0e742cc445588aa26ec23f859321d613ac31b8f590c7612046c48f3f002e23547d38fa30856238c41c83e521b6443e3548006a1b7005c8a34fa3937643ac2f58d88992f1a9464b49bb89d6115431b8f590b26) (ReplayFast.packedGroup 6 0x1abe34f86a50c56338212fc1f907e20e643aa86af169216442ca8fed16621ff408f83970506097c3e686c90ee5097e2739197099e0fc43a48629245a097a3a4c4e7232e133c03c87490da618dc87946af8eaa0fc41cc8e870d5e0f741ed806509ce4432357c39907e23a1c35787550bd60e641f88e870f56381422d87ab87320fc474381f90c6e1a6c6808c13182d1abe3aa81f907e21a9422d82db0b320e5c36a875318ba1aba3aac3f1073235443d4875522911d263a4869b08b51d562f5875507320fc46a887ab11aa38121cfc6d7073e1dca46ac58f16d11eae3aa839907e235440fc86370d3632cc2c783a30eb30bec6d8475587320fc46a887a90d5f07e435283f108b63abc45e86ab11161a7c45f846d0b2e23240e58bdb11d62e4c474807b00f200fc02091a50bb20df48cb806300c20e646ab41f983f223c41f883990cde1abc46a8e8711c61eac3aa8ce51d5e16641be807900f60e5c36a87490f7e1e844b44755965e139c7ea8e870eb21d5487947ab91aa238c1cc83f103f21abc74387ab19ca1ea4702ceaf21e51eae47888d511c60e641f881f90d5e3a1c6808e051d5e482c36887bf0f5643ca702c1f911aa238c1cc83f10d5e3a1c2c787a916d30e8c17d90f291c70e641f881f90d5e3a1c2ec866f1c0a2da48c884e71d5e1664472839723d21b5437f87230ea6238c3d08b950f0a23a2743ccf90b1e2382672c7710b1e3392702c6af0bb207e41f883990cde35445b4919100c2018c2738eaf06fa1ea44728041007e01e4474807b23d21ddc4908b931aaf355c3b883369aaf4874849902b0dfe3b4a6a8c2f91aa12da647886b311ab1abc0fc88f107e20e6433786370c76340446a86a716d22cbc2738fd50bd61d66597858f11c234042ec8c130752096c130806502a2355c3ac8fc69aaf239445f802311c623a48f487052441304e17d839300f23b7a5b4c7a91c0a17ac2ec920b0b1e0e8c17d88e50046238c47491e91825235631d86370d5e07e41f88597073219bc5b487a91aae2354702c2f904c635640df48d58bd61764702858f07460e9417d826100ee451c46a4e059d5e0df43688ef311ca232447188e90dfe48aa6abc1f916d21ea431b8d010d5e176447883f10b2e0e6433785eb2416163c4708e0496d318dc35781f907e20e6459784e722820bcc597858f0752096c03281510a912cbe2cc83970dad238617c8d568eb305dc05547558be20bec0908b771f8d1abe0fc88f107e20e645a485910b2a3fb459884e7099e047c12d87590d5e46443aa83a105f2484a3aac25b023e2d243fe82830eaa45b431490f28eab047c74389688d5f1d642cb81f907e23fb412d8595023e164426788f1073211b433786af11c20e8460791830eaa0a12470cb490ffa0f3c14188e10c5236dc6dd801891c3239446488bd117e222c84e81cb16d11d661f881f91fda096c5a483990eb20e8417c8e0a8eb307e41f887fd182d07e691d9233246a0fc41cc9241056e16641be8b2f247a0b6c3d488e1072e1d4c3ac914f03f20ac2597c3f124820adc1be923305f20e64597825d874209748a74b2fa47642c48c88063246a2cbc3c3859707e2490415b859902320df42ec9233073219bc1cb83f705ae365485a85e9003207e415886ff0ea62e5419c844b20b6023a858cb2f246a165c1f89241056e0df491d88f124660be41cc866f21620e846ac891d037a4382858cd950f0e17642369243243e42f48585243856e16641cb8d950f0e0df417c85d9003a1dcc0dc85e900320b3c15886ff216a2e5419c91aea48348d48d250bda13a248c4768d05243e42f48cf8634846707ec1978233037d48fe8cc87b2965f48cc91a83f10732474c08f923b247a116c59780190e6209740fc82cd056148f691a88f10d6548ee91a88f10d5943862f490e0a47316442ca84e70232019291bcdd3172948d61f886371e6248ce47883f1073219bc89385d9056e3abc47288bf11be47a42f588e324631c3c3c68b94a3d300fc02091e891e30fc41cc88f11b0a37d491882f904c6006408f83a8a46323c431083f1245e36c2598c3f116623fb2702ce05245f0bec3b94e0591ca232401188e3111623a4702922b8f0a410e1a18b949827381491048f1a4560fc482191a508b60df433785970d423abc478848500c607ac17c85e9245923c623688e5119222f446f888b0c12072c1a1863511e2304a821d22b07e241fc09090ed208548b631290e1040e0062915c3f10c6e1a6483f81210ee60e5417c87a9166548a617c921aa33f467c52552258db6237a90dc07900f601dc8a1521995f61c0c5815205a40a2ad2767caf1151a3b3c5224d5784c60ea22cbc3f107320bb490d859709de15147e28e891aae362a2cbd21b0a92031c1f8922524320bb41cc845b234a17a42cb497592ea220a85cc2ed079a42e2913ca890dc22a32912d21b1d4a366290dd21b05b5488e2d78ab2a43f2b845208a89215e487a2cbcbcb06ae165c8d750e1a1c20062910c7851729487e1a48b94a43b1c8c849521b87e2486631b8cc2a42333e403d920b8da247043a443f1a4220fc4905521784160cba90ad1b31d29484e03c8968a4230fc416d520f94d629c4906c56b1431458e8da907f1a0625b603f90d287e30fc48b186370d5225b431b8cd8a4130b7c2ab4cb3a3823404659516387e2458c34d845b090a)))) (q (q (ReplayFast.packedGroup 6 0x3e147228db3004a24a447c8a75146a29dc1a1870f18ca2e546a6c48d1a99336e5218a5d13a629d2629c3d1181b0bcc8174b539f8a16524d6caa7152e16bc54d488b8bde3e2a2c7c39b0996166a0fcc1431116163c30d864320860fbc45f902b03f22d5c3d483dd00ca1324757921083f3186c1418c9703f21ea245fc61b0d4e1d4c75043ef87de1e822c7c58f111622fc85185c3006922fe2c7888b2162428a3abc41f21e1163e72a8ce10c72187c30e8771111634a4353866f0b1e3efc3ab89ad18a51d5e579878d15d630342ec8cdb03da419420f841d0bd2005a2c7c88b0b1e42c4602458f99c2187c30e8771111634a435381430cde374c85e85d90bd242c43d087a90eae0f741ed806509e2163c45f8b53083e424a5a9c3a916a6419245fc8df246222fa85ec61f0c3a1dc485e90bf16921ea42ca8e0f00820e4419b50bf9d96171c6608f76a17b01ec5a490b18b8609a2763c2fb1d8d410e60281e116ad222e788888aa057134423586d11ffb145c90549ada3664222445c88b028626b430e861f21f209a484491b30a953e8e30e8e0f1f4526b64d6888b028643e413485470c8607747e24fed891a329a733c1211692236c1d1859b1f8a055427485d6935b1ad4445c1430d4e3ff44458cc50c3642b44fc902b023e107c47089ac91173ff430d89f9215a3fb444585ed1dd926b6321891d1cce078a445cfed1ffa186c35381430cde222c32181d90bda186c4fc90ad0036476a445c61b13f242b44d68b3d0da61b5c37f858f111605e417983a89117176400c8f4f002e0f943c2904311153fb67fe86a7028642c4662861b215a27e47768643023e186c48e8b3d0dae42f42648fed123a42f40f1806505f205541d350bd8506075c1d382fb11c93bb600b8eeca1633ff430d81432162190c0f08fed1f8a09a2858cffd0c361a9c0a189ad215a2cf48b949f98e4e27e26afcf591abd3de67bc81e28577006c7b382baa15b133c39286d09ffb395460685d90f0e1a9c0a1866f0bd217b47fe8fd3163d3ff67fe8aeb15e6336c0f682f319c23efc7cd9093883a005a7fecfc91b3220e43878cdd246d3f4e5838d989f932a7c2b48ace981b338430e861f181a3f1e8138f7683df236c7e241ab83860b940f781aa9edb018c7b64f779c1e156a779cabb1dcb02c456c4cb199620e9c15382669dbf383c3b94ed382b6461a606cee7181a010a733c2830749383e30e861f007d36265758c6515e50fc634d8dde8733006c08f859a8287050c27783f10732457a609ca910786298a599caad0a522a5a1f8c63b0c6e0fc41cc814309de44cc26d4b3184b62cf23fec7fd159907e68c9825b0b1a133c0fc88db18260e921f8c143073213bc1f8915e90732a842b48ad087e311fc8c783f0891709f436b4399966617b42f485eb10722cc40a1858b0b1213bc1cc848b090618dc34d86a92312006c9058d8916ae2d9466c8e0e9b130bcc66c91749667050c2e18b310b1213bc73384f91d522ccc6c44e8787a20e92733c1431f8a17a441c858b07321a6c8c4847f0a5a0fc46c481f905f601e2707d17d22d52cce8e08dde966320e40a185890bb213bc1cc846d0cde1a94355869f232e13e4754848b0a8a170c59885ed22de37343b991c119c244943c38d9506461dfc3f08b3296631f545984b3f959a2cfc5694b6985520a9433640f581ea2a8a5b2c3db16c920e641c814307320fc427784830b163f140fc875911b507e617c82570751050e0fc801f08c2117c23183950286154a471c12321a6383c02f89c68ffb1b8456843958f5216641be8773072a383a0a1c5eb0ffa238c0fc846108c6097c0a1839916d2377c31d869b0d5245d41ab91f69c0b0da418a4dab8bd217b400d4d898bda45ba6b3cab91d7e2b5a6abcffd153934569118ad096d311fc6ef48e382863b940fc846108c6097c3fe8db302861aac34f86a50bb2008400f846d0cde447c471848b00c2018c8678ce31b5607948e98d9524062cce2248025128e23bc8d34b318bde17c43e487310035238e0fc846108c6097c3fe8d88828707e40a19132895b0b5c1ac8444828707e4230801f0ffa050c2cc837d21fd0c865448a8d0db62a3a134c8e31acd050e2f5839903f21ff4230846304be166400f8dab028601846c4848a828711841be866f028609a434e8c8723ca14c486842698bb219bc35a85e90036405487c9199237e0ce46cc81ff0959050e23f863b0042007c23085991b56017c134814306fa383c8da85d90cde1a6435385e900360c848568db3166229ec57f8ab715222b542d78c1a966311244a387ff22d24272224d1f10f650c861678449088a1d4c158832123112cbe52a81cb14752c763d4847b1fa523c60ff82b091c7157c58e48d5839629223fed19503f11eae37090a085b7142c28c876084bf0df4680825da382006a0fcc1f907e2097c12e82db0b2248e427383db232e46146ef42db84ba097c0fc83f107320adc7578599072a0b6c3d087790ee636c40dc832e8eab1e347338ae48e931f5468a42db87e2097412f82b70b320e5416d91891bbd165e3c390be85b7097c1f8859703f2097415b859902323abc352919705b6018c1fb87e11bc21abe068854884bb097c0fc83f107321ea412e912724720be47e4425d856e0df4357825d056e3abc59946af856e0df4357825d85f20972364cf7714b5) (q (ReplayFast.packedGroup 6 0x50c7e9904b1905259666890df1cca1ecc3db83f90dfe43c458f88a30ad246ac6cc8617150e0dc48708e631bae1dc44b24cd1a1e219bc7bb90f9128e1ffc3bb85691b320ce452c833f19a22a1a87cd0f121f244f2856c8e1023e42b287cd0f11cca1e143d987b70dfe0fe46db8569212633dc4734f77963e3ddc45150f1963e3994451866f154e43c47e98a5321f2251c3ff87771cc6366419f85ed01c62a048568a07220543e63c287b707f247d473183591b3217a42f691f303fe416a7e9c1431fa543c64518aa70f0a2a7c58f8e650cde3ddc5298a9b21f2248c49089350dea2e4c37b8d7121e143e652987771b320ce419f80e3179e2a02878c96b13d61fb45538785135e30243d987b70e360fe440b840315020bcc1ac90e19c7636624dfc2f308160f444df4f779eee0af67e282bca1a707148e34cc78dee331a14bcef5052e1ed20e8c25b1d8e074447250ad8c5242b48698018a03300843139018a1a71c9c8aa4c7b8c4e134463d846a990729c459b8a58807b076c64181d100f200f285fcf691dce156a0e8c1d104b20a12041ca6b10ae2a0201ec08300ee01ec01e804110ae08dc1b28f3ca0bb132467c4f878992054c0324e6785f6399c7c380169f13379482e86ff1f113dde1ea82d304b6076c14248b7916e3dda85ecdb72163239467bc62719ed2d8e5b186d4a127048417d8e67178e0ea4817c5ed04c2005a6dbc6291b6d404e17d8e669f7f10342078eec9f6f107c20e8eec9eef2c9429581850c053c362b68a269dc333745274d899b122a1a6e9c56d143136262b68a1a9a53021c044843499d3253c3d44cc789ea37e245ac8b50a552d9e74482ed137f0e8c1d08119137d230e3c888c2851b331c605828d052e087a493c627124d2c3e3c285df0bc22c943f885b5078a1e720f8c1f10e363bd24dfc25b00c926c64968803124624d41e28ee10f39264601d80390c9d22ae0738554857f0f1c15f48a381b61aca423c27b1e1913c6451847489772e4c91f4291a0460cc2122c349069628520fcca830ac62a020c3c4c921890476063854c81b7036c72a4103820626fa06dc11d0286061c0fc80db0c36190c4d88aeb15f21c141488a7b149212ec1228024897729ec57c8a9122ae27c41ff8103129a4804531429183aa07747d48b57051713243d090c50fcd09161f189be82070a0c30d81d9129e13247d440db83f2061c08e81430cde15cc87e919913622bac57c8a7b15e6183c06d842d15aa040c1078aa50a5209144a38945129223dc47e89131b12318436f8751239a1244249828b0586219442388ab03ea12ec12586c6848b0d64216919921fa48fc3da85d907f21d047df87731322190c0ee8b571f6e018486241039362047406d8b0f03f244a206dc9b115e607e453d818715f22bac8cc90fd0cde2a441ff89f1128e25144a4894d11ee21fc48988031b1231840f6810314c60bac06d81df22e233645b88b9f0c3a46ca06dca9115f204740a1866f14920b043a8851d22ae0eac4a7842f0866171c2788339068e05f42628bdd145a076418980f901b62392081ca09139a262c1719135075a24bc1c28291034609140fa8aa510961b7c2498102961f0bac1a883e3062a26fe0f08b570f5126c608e88bf84d216de2e182bd8286151a0c3d013023a07e469486a7028619bc0c390fd004a258c4d389e514f629d45278a3514d629dc5388dd3213a1c3c3078923125224845ca887111f217642f085df18ca11e48428b25091a12448138f770fde190c17381c1113a026c18241878c36190c45f87a10f460a0c5ab411d830e047480a861b028640ac15e42338b7216dc3f6411d828640bc8498ce916ce424c817861b15d6061c57c870503f229ec57f814314c6047419c8359152227c45878944823b2d9c817861b03f22bfc0c381430466251449a87c50b3a40ac6598d01099204747768f5909b21d044df4233a12640bc30d8b6715d6061c57c870503f229ec86f81430f6a27c41fc8a910e8242c44c889b104664672858c61b2055424e817861b16ce07e453d800719b2298a817cb67030e43e25b3cb67202733647eed0891da7187430f8ea181ce36c272bc0db007d2f7617586430632187430f921496cf2d9c0c381430c361dcc17a82f7205636c24c8c2f523862642587c871161d2d9e8bb81f9030e437c0a190131cc6176491f8269128a151c49a859d16cd061e5ee81871c8b186c66c4bdd83f21a9c5ee9128961f2c3c5ba4bdd83f21a9c5ee4d1987720b8c1c24bdd804a46aa46fc343069a285a0c3ce45030e2c0455486a717ba0d542b78a30830f3914353818715fe2a9c5ee83550ade28ba0c3ce4503f21a9c0c38aa514f62bac579870f149228244c5866f17ba336419c835106aa3efc5488a2d012a27c41d983ff128e253447b88031b12318421884930922060472b41878d4e19bc0c3877706722f720c3c66f1b6640bc496880312422e4c35388df15ce061c5eec2eb19b2187430f8639242a41ca0c3c33906a20d5454591dd144e27c41d98431030e3b245ee8ed291bf36cc4908b93125223e47508983138a280c496880312422e4c491893505d6336430e861f11be039c74a833906a20d5468c8a8d234228a48ff842f0862061c2718fdca05f24845c9892911f229d453b8ea18e1e31943d9848d0bb23f1c66c4e458cde07e4353912f2252) (ReplayFast.packedGroup 6 0xe9c0a98e67247213540108266a47313441318076a46f1aa45d552358f161e44581523386da3582918c6eb14f948b6213922ca09b0d7c82651dba3b6482a3c1c6ab0f053d462b08936883310647a8522b802e006c915522d8faa1cc43e4522b80322422914c7db17d546b63528bb487fb0ff489a4e7f8de639fa804c0e9201146968d68552825300740945187803a46925eec63717b9372617d8dc8a20717b4881473f884e1cfa822c1792089164e24f8592a0e30dac83850ff8e9643fa7cdc2f71f353a5e1eb8e96988331746204e7f8f1639fa733c1211ccd0a3e044828e88830d442204fcb990e461a094cfcb025139de3c88e76a34b0bdc8d24bdd8c322f728bdc35122f537263b8922899630bb46584969803625a239fc73f1b91411603e90449dfb19cc77e474385fa1d0a0f8c67703e1458e2a291628b27188c2c950858c1e42125d9c78f176540f681e80f89ceb0d5473a4fd38e763f4a87fc64721fd06ae30981aaa3730b8c8dc4c118f163042638c62518e13e6630f8f989d2f0bac74b4e278416389a8abc61f22ad30be1a88c2e9f3b02047ce45fd8c3217f286fc7ad21bd385e2308e1683e71fc43f68b2503e61faa4b3c2e30b5e1e2c4b38b36a447021c044843683e71c240f9864ca443100438d87baa43f0b14219521d812e471a909ca9b1502294c7968a1ca193432453c41038c36040c31f4e7787fe27c473b9134a40311a431550c9951e0ffc86451ff850247e63b1850d01253bbe3e7877a9dbf039c76f4ca190ae3284777444183be475c220823ea3ef47dc341867b148d47de551867d147147d68638ad2a3e7077c8eb51f183b230aa8f4c70f12362514673478386ee1e0a8f2c27f0ec5476e8a0863ca3a7186c31f863d238745048dfd1c11c121b5a611cc2311cd46be1b787808efb0d5c3be51a78142051406950c9a1922ad28d2c0e71d29465e0a19186a32b2a245398a5b15ca2abc5668a2507fe26928c7ce191e5946267768a729ccb1f6c73251878d520d5c5ee8cd89da33b442c887731dce18a42ad9027007d46168f38afca3072bec3828b029f5f01fc7d74da18c3e368287fd1990e022bda5eec63917b939ee0ec8e7a9feb43fc7fa517d8aba2b4a799c2ef1e6522f600b88bca2f70bac81191aea2eb217449c516da2da15528b8c35722e145ce8bd8a6ca2e3368c17591250ee63a5431391b2a2df157456b516d8aa63b9c7d951699f22299a8b0caa10e1e2aa2857d0af15c93ece2c88fb30b35457e0ee8284a2af075c321514f8a2613528a4cad1031a28a28a3c1df22e1048e03f801f0996048c2cd513796ae44ce3cf912b83b6475a893c07f00fa1d12637c0a518de166c2748594a23b09ec59e4e9d83ba3a7287fc7710c720c52688c7cb055e344287cc6d304fa0fca878c16b02ea03f2870d06b0aa9436e4948fc0a17b0b4422250b18286152a856c425202601da850c4e90b3534663c58d18913b1e5444e4ff185e63fc2825c34313413fc62108ff11f7522f600c801b117933ae2f58cea83df162c0f75007a3f2164268acd1515e93d3e21387c89a2310a47a74ceb99d644742f58d109b6736cc8b090a10dc234527e9cdb700f12f860878be10589097e31384d104bd26b6571847315711b3e09086cf1d8d020e55389ad0105229e70580dd0aa9125e45384969f7f225c6ad4fa18db628a27c4ca4f068a28627bbc25b1d8d27b63c88de313d93c1e64989149df7048403d4de38f22378a776c6db14ed39d61758e611e4a38ec2f485ed17d939967d087a0837f06fc55a4e6395a61ab62b68a2a837f159c51540db84c606fa01ec03d01b61ab26f2d00715d1373e0a5814d062d00f601e8e549aa7026c05d4cd1891a2fda644c1ed2119320e17c83a698f70a743b04c6d854e0e8a44ec2e3113922fe77d8922915b006c45645b78e4e373a01ec03d0b6e22fa58fcc89245d22fe45f803492cb1e346a948e596ae16242c583db04b6464c3b883a6917f22fc01e48a386b21f143a0919c8a730eb419f842e857b29c41718a5883a318d427086fa807b036c01e81d1216904e609c8f0483a300f406d912122ee1b8441c403d92ca074453d8ad50cde228c5528e6515fe1e1457580db15c2181c2fd8a09139a262c58f853b0d6e15cc01e8c6d128e251447b893510fe0af40a186f50dee13d440987f910c614e4531854d023a033c8da8c7b0992019447282590c520bbc7c44539906a0b8c6088d190ede0274087853900de00341274c6d95aa19bc552878515d6181c2fd8a09139a262c3db861707f22a441ac8741057a23d43e288e5028631ea3e2c2f51e0d0af649a86f5198d00f653d87850cde16747e285c118360b4c5488143057a251c4a288f7126a31ec3e281db226e00f215ec7b30f6e1bfc1fc8de506b21d0485841d18cde259457580db15c2181c15e894711ee050c63d81d1212642b447241d19146036c58f896515fe1e1415e8945126a19bc5758ae10c0e251c47b814318f6074464187250e4e3bb40bc8c6c9907228c06d8b1f12ca2bfc3c282bd128a24d43378aeb15c2181c4a388f7028631ec0e88aa51b6e23940908e751d5e2f1c86d84c901263efc166912a83a316747e2879d05a60eac0e842bd92ca2bfc3c28b1f1cca1ecc3db86ff07f242f409082fb11b60af24b2c0db22422c7c8788cd112ca251449a856915ae))) (q (ReplayFast.packedGroup 6 0xcbc3a08bcf19c2383c0dc8cbf041a367414f82a50752059c22587e11bbd07fe041835d179e03a42058741065e324c7af87c51c4a4674265849b0b36164408c8c370bae13b4277851b124e174c3f082d70d561d8a0cbc0e306c6452471d40d7859a07fc11e4083832e0f6c73280d722da17641ab8ee3118e43f44648d051cea3c840e087810cde020c2248d948107251c4a288ef126a36cc4d6808291930d5c67748c7832e3b8c722917091571aac78a43db832e2e7c06b804d07b521764fc91e08d9f31b41d343e58ec61d6c15182d8836706cc4fc8565144506ce4fc8a9a81af31bc0d980d6873f02fc6d841b385da1dcc9248357230e3c840d98cbf0c3a449442391a724a1035e7798dab073e065c1f7878718de0bcc67083e515622ab45418ab3143e28ec54b8ab914aa0d1c0c6868307863efc1fc885d0d9e048407380d71eb5217655c83c3136627bc4b78aaf0f56072c8ba46cf8c3a187c48443e598de0f945498a8d0dc22a2430e861f120224dc45543e58f0e31bc6b386cf14be1b8452d861d0c3e23241f288aa8d9f394430285af0ac231545138a1d142a28a449c8b1f0e1e1a0c47b861d0c3e192c463848d1f8d0e7e6378197073e0fbc6d58d67192e0bcc6ce86cf156225bc4f789b315062abc50f8a3b152e2954597890918660d1c42e909307f23b6a367c2f31b3a325c36785e90bda231c2b088ad01ae239a49bc5ed0bd20bcc79e80d712010f962f685e905e60f9406b88c8918f17b42f482f3126e035c46346cf85e636746708c971da236443678c229b5731bc9244d159b6203742ab43ef8fb60fba673c0e91ecd1eae3ce87ab1a29325e17c8f2699270d847af90a698df065c5cfc36122c92c7e51486e1144927e64fc8a970ac228724fcc55d22fd0e7e30d9243228227e41cf859b0b3236ac25145b199ce1b6c19344eb854e2ac2234c55d15450c9e2ae8a9c854f157454f4197864e013415387e5032e2f9c1edc4eb07b50c9e15387e522310a9e234804d054e065c8b685d909d60c9c1ab85b1134b1ac43c045b186ae465c3c043278b620c9c8f090c923320c9487e923f1292244c01288e394d62fec51a44eb9cea038c1b1918701a911a61b08197054e43f48b685ed0bb2429c6b087810efe07fc68290290cde4664275923f128e23dc325848d0aae039c07189a5226e0bac766877303a618ac47184690b312696814919521921b6c8178ab2864f009453442a7832e0c9c15391710d6221ac1edc025241d0ca69068a6a854f0d840cb832722da17a42ec90a70f0207fc15383291b460bac5cf8d9d01ce32fa194d1950b62432458f89a507b62b3c4618328934b2ac44d28a6c963f29a454589a58f220ca21edc9a507b60ca24d2d1dd144e29744d28a74865319bc38286070f66251c47b81430c9612344938557236e0ca48d243db8f2245e2153c0e3209a155c15382af1dce3b2c36c4327a2da17a4722861b23a61dcc905814305ea16243218b5105061ea2192d1f715d2290c34a8a9e8563099c1d242538b363dd42ca4197992e065c6ef8fdd19c1065e64b8c6f163e31bc64b85d31926065c19241bd951642a45464197a14e10742f48ce105e61ac4765877b0f02155c12983270f520f6c0cb82b1037a4802192cce10aa6119c6d881bd0aaa0bcc35890070ef61e043cf83250741324e6708c6f192e0d843c0866f1ebe429c2a9848d08ce36c43e283f919262ac455d90431565324e6499028a14f17a42f691529ebf0bcc20e8f5e992746642a9848d08ce36c43e283f9192640bc8539043a28a3192817cad119cf15745504c9395b62b746328c9319cd094e5ab858b0f3e094c1d34c6f99c2187c30e87712086325c6d8812118de17a42f68017248a035a75fc61d0c3e36c406e908881af048492480e7083a02ac1d1815101ad31be2a9855518de143c2cd4395872a1ea42628fd4992f325c75f902f1a693afe64b8ebf0f324844313862921e6424c0908bc7083a107c4b45255850607aa908cebf192e1e649088f31245e43ca908c79919653afe64b9211205e456c9248ebe9abf0a0c6af524985e6398407183631c7617a43ab8e94a05f33841f7877124aa04849248bc7074e40bc36752558c52189c6d852498f3e3f542648eaea4230bcc67083611b3a18a465f87410242039c20f8bc722932fb41994cbf807e010419948e585f20bec6d8825f11ca32fa64bcc970fca305c17d82f90c361dec6d881432055325e908861b1faa325c3d44447a492464a0a6c44b088e0534047418f831e1e72767ca8d22923b3a929c4210f8948061cb859924021dca928c313074d493e176862904c627e436987250032047c1d3905d1d11459635587809eef0f649278f77008200fc5bd4cb389a232cc81591c122ca3d8a927cb57180949360f0863ea423186c26491c1241632cc8b284bf0b360484908504387b20bb41ab90430629492e32181430c7d325e5ab825b2326325c924c58d0749491e46d8266857314a415c432f85e60cba15cc2b90ea149161b08d60a4871a9467652418be210943e5523d8f9e0fba5b1cb6305f604845bb50ad823e238403e85f1215a3f4e268839896c71cec1308fd30c4e134436c415d8bde0574267873916c535de17d8d7711b63d740554f5b85e60cc47ad8336a4771ecc37f8db6a47301f408f85950b3613a46c88f6d0bae) (q (ReplayFast.packedGroup 6 0x250a00bc08302ba005c2f88425248225c483b87cf21da047c21285f100fa19a4176859516b23db4158401782ba020c00b869f0faa1d2444587290cd5005e0ae85eb02ba020c1cd8017072a1a6c09083ef0031112e6e781988243020c34d801702ba0e6c09086230caa220c011807b19fa4252090c017010605741cd812100363cec45e80230e664892090c15d01061cf403d8b2919fa3d8a00bc08302ba0e6c00e81211692005c2cd873d099e130467e85d68737108c7cb439581060e54312815d00321cf44c187cd07360e5400c808302ba0fbe39e8cfd07dd0f6e55691cb15690e560ae8083072a188c30c8883004601e403d86db11790e56020839509da3e5c00d43958e7a1274332415d810605741ca86230c4a18841ed811f02f2164a1edc083072a1dc40ae85e9032e0f6c00b841d1b8d0f6e312862308950e56041839519e60f6a2c9c07d00ee0bec334458f96aa00621edc15d0bda0f6a2c5c785195a1eca1edc08302ba0e541ed8c370b161a6c6fa8d8512d1162e1ce84ed1806127c8498c931b610f6e1ca8bc501060fc404190ed010605741ce84ed2286163c4738bae872b057404183950d3e0e741ed8b550bda00621edc08302ba0e542f6869f073a13b41ed8041002e163c47343db8d3e0e7400f8bae873b145428c8664872b3cc41ed839d02ba17b43b988e501060574917921b2286411c2c98b69072a2d941d28b5711d23f521cad22f0b160e52474c4c50b310f6e04190ed0106330c1ce815d07b61a6c5e18df512d2047c474807709a21b440a1865b124d2f0e1ed83f101052ebe8238c0291d305dc0bc8d768cd3491c1d442a385460a7c333458f854a0aa433343ef8cd2377a1cec5e902b90b3e5518703154108f675a8ae482bb020c11e83ef02ba189431082cf02422d241cc859b1eda0204260858e873304841cc8b4882bb020c11e869f1852020c11e869f11d20be41f7815d09da103c1ce4b599b2216524bac0611b1d23a6041823d0d3e23a439589830cca166c24e8efa91d308f41f7815d01061a7c276840f02ea047c1ce859b05f601dc2328bae8baf3db42c7c5d704ce0554763423d847a163c04186250c4601ec090859b0a1e409a3d3cfa1145519a626787351695163e798858e84af095c1d3458f82ba08f491787730b1e01ea11ec083047a18844ba87a702420e668508cc0847b05741cc823d081e103400c423d847a020c334869b1bbe0e6411e82f901060e74649466982ba08f404184ed081e0f6e3f2877a873b330c91c439982ba020c1cc840f081a0e748a14399847a020c1cc869b1bbe0e760ae83db02420e7459e8e0a87b708f40ae859b0b2a13a426885d71eb2054c7338e0a873308f40ae808309da0e64156811f0106330c1ed859b08ca37221ccc11f073113b66018bed1676199a1ccc083198616542cd8d9109d213442eb804102a60bec3678e66847b020c670861918d90576041815d0d3e0fbc8098c9b185243b411e8398859f188c312861911064414474423d8fc20fbc80980830d3e31bc0208bc31eda08f400d82cf0e5a1d721ccc3ef2026020c34f8c6f00822f0c5ac84650732166c39681190cce175c14f84ed0ebd010602080430cd12f0e2c88595023e300c232804296b30fbc7b680830d3e19a4332872d1e8e099c08f8cc31b220e92594c49d165125d6041861912e926b63ee8bc28f4f020c30c8c32888f1f743d3415d81062d64659844720263d8c64d815d1b0a26b20aec083088e404c64d8b591ec632cc0ae89ad9e623db490d904708d613a42eb8e2116d2099a0aed01302ba37d400d80191c15111e0418cb3088e12842a944478b8e111c3108cc11935111e2e38447198226b2659cb49135a326e31186251c1526b63b982f9135931be809815d1bea006c00c804318dd0ab63348665055a1d1a649cdb70e6e0062637d03b1b7131b63108c330b8e33044ba4c3381062d244ba4c2399362b62223c5c71faa2d5c12d844692eb18943118974980719a47a3866496b3020c30c909b0ee60bec4d6d0470aa5260e289850f0cc9240633385170cd10e6e2cd8121073624043b94953a2c22a7a49bc3611ebd22b64568a2e92131b3c76382f900f1240630e861f00f5239e17d8c0291930b6413c82810741231e30d9192915b254c51542bba1360bcc670861d1c1e41820ffc15b086105760ae811f2026238403b415d80fa01fc7e94083810605743ea8ceb0ef505760ff80830bd645b491e815d010617ac8b6923d115a07fc15d8b631bbd22b603f8b59084a42b4893415d82ba377a1edc07f247107fe04185eb22da426c91e85eb084233848098fa2829b35cc551408383fe020c1ed814d010622b461b8dde915b020c61b814d03fe45b42f685e906ba0cbc8c3913122f6217630e8cd887b71f846a38de119e2217205bc0b7060d05360418c3703fe45b42f685e906ba0f6c46387e11bc222b41678413029922b64568f512455231e4b484130e821364879862719650f6e041835d03fe45b42f685e91c8a186c3b9847705ea0f6c46481431f4e01e420984d1124e154446348c98c36020c42081ff22da17a48ed48c7866a0a9415686d88ec71b842e9c983138a280c5a2451b92f626f44fd8b448897308c48443db81060cbe1b98d60847b01fc03e811f00ee0e6413384e91d0d07fe041840b03fe2f14179835d1c76) (ReplayFast.packedGroup 6 0x404e2e1815ca017017c0a989c6a00b0f643d187dd05da0f641b78315235e05ac11a804c910b2e4c44c88849a131f5c20cc4191ea6006420d8d08936b46bc0b58f25046201321e5c5dd0c2d0c164da8a9c84ef0c14180813b04ee0f2a7fccbb10049260630d89809fcf0cfc76d41c78f6a38640e34bc985c62f2200cc01922013e6e3bf87810d561f921cdc39b0a953a367468ad6807f038406e858f007d26762a88177180526561ce899d1805112e104812081ff0dbc79d80cd1f6203ec07f87dd132905ae1b782eb195238ec0b5844a9f331bac56440419626127c101869d0c3224046d98f9b00820bd461f8f9919cd2eee5dd877689170554313848a9fa705543138643091713bc230848b00c93f0e3f08de09f6727cc00d8a10999f333c6d08cc31b6211fc768821c9f633cec32a8b071d4a3e9e27785d4873713bc2a4422b9c06127c30c869b197206b4115839a9f47017c2ea4fa18ad62a82512ca250ad62a727cac5dd18353dd658185dd159101ee312807700f201ec3354dbf9b7e2c0a090c943013e04827b8c1b315593d7655f8ac91cef1b845614e658d3e301a729c5151a5a452265fcfad1606460c3d947b991b63d741d146af94a63dd450b44f980863f9a062c0c51b610b7653c8a73122a29d2021d1190fba1f3c3bc86a30086038c7308b170d8a14544eb829512ba17dc6548d2d04620cd212bc78d0f1e2b0a0dec2f904ad010e35191190086151c7b291331a4d039e56780d18ad62a7a021d1190ef2034417580431a4e1e7c8de4043a2321f3c3ee86a90ef21a8c36280e701d2010c2a982eb0a92033c0de894f03e746f403241bd85d611ec0a18c05197e17dc3e280811a41010e27c845f0a5a010c2e580810f8a301421540d18d461b1435480e701a2154c27c80610b961aba068c6a908b63c4c35186c501d244643bc866f0fba1f3c7b885d91b4a17dc04084f301a215242e58d27090a3aa413587731636113467082e121fa40a41908e65233234140de80390f72394c2248947129a23dc40182dd24263dd4014833d1e5a0eb473b80af016a488c55e8ad315a2042436f81f29ca711244a3894d10e6200c16e92131ca63dd62b58a589ca70cf472942dd94e215ac53541bda15606f47ba87b881a3039c02580d100c2017c2428ea905ba00840f4823706561dca7bad0a923423ec23dcd1dd159e297453a87b91c323c0a789c00b0b863c4a7b8c6ab1ed31f6c3bd4f658a96414c04f801f23dd2d1e3768b46887b32a421e8e3a8927078403244918922124c5934cb595a62b3c55e81fd196a2b622cfcf6515922b5c2cf8ab89ecf1f0c82744d5930613527b1cabf0dd62b127a8c5f30aa5206657c8aeb10322bca01ec01b00793cbe1a282e71e5d3d1e0aa85489e7b3c740268f3b819e0dbc7e180fe974f0f8c5d34f3186c2360c0414f279dce4702790c77122b13bee00d8a6e9a2f154c2ab85f30bea029c01f8f670e76345a768c61b0c8607840ec8fa909d20192766d11d20313b1e00d803d0286151c0414eb58ad22a8a745c01b2115272e4e5875c9d0f043c8e34e7f88421f2a73aca37069a286a737c7311e9d399e8a692029ccb28a451286db1455394680d8d9684a7047c1294e258c321a643324e2195162a7c5fd8a429c1729147378a409b93043c0cf838a84671bcc1198e7e9b8f043c1c540bf817e451a6dcc6251285149e50585268f2b0eb4171879507f60924745892e9b67080c8344dab8d221a4c51c49b58db62a82343c68715f22b7c3458aa28d0f26d43438aa496572ab45958acc9b2318647ca49b58d0a26d26c7cacf0cf22b4a6c3c63f03ba01926c2c5af1ce535de567867f1535359e1d6874e9a970d5c1758ff896672ccc55a42d398662a7c3488ae881ef052c07b428585a60a12656ccad0b3523c613388c4840b109c10282f5066d08464f0821113b90b3616688f0923f2b7c5668a25148243a448f8a8898b729c450c8c5b14d134765718bdb149533ae39d86d299bf2b8c5fc8aec9983109c82a40a3814636c2659d163001532b6287846504a505c689381710f992e865d0877699372bec53083b914f101e6311862500f1324e0e08c1498df1f4c6254c6da39e0e2a619c6790cfe2a8a615c7ff184b1ddc5e1cfc9175f19cc33f8a9c96ab19e45aa4b6980ca1ea4141863e96cb402c5744b63819a0c725acc42720992d563488a9e83af075c6154b299f6615524dac69115391a1e3438ae080ef188c312807692e3186423f909b0ee60bec02047378326337a2f5c68b0d1a28e21ccc0930ebd053e83f854680371cdc2f585550aa6128424f801b029e1ccc5af9077014e36c46969154829f3ecc26a825300c23da200dc7370bd6154c24f84a121da006c1cc8db080371cdc5af87330c42325c5b182fb029e26d400d8fd2911718643b9869b21da0bec4454969831610c2474c2ed1b160f5413d83a691cf119442848e58c461dca45ec6191cf9222e612804091070bd485247498406401239bc5eb0aa645b42108ce108ce352a2f8c1cb075a0b8c7f545ef8676285200dc5ef0be2006a0a7c5ef0e72133c6c3859b0c4e3bea0a5c1990296053a32ac36f160e175e0a1878089db2a3c7b88a928983116c36a449da40e29d21f7d0b10ef5080639b8200873718fc31e81e300c6120a1cac20306c23d2469842b19306119460141219a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b7452281cb0d1218d419d89f49a8312047eb4543951a1e3454a425794be1e3453340a59e8e095c5d2854301492e966d78ba515e9029612b8f4706461f3c0524c9f8f9e1d167e787a0814b0bcc2108e7f0f92146489387451f760aa446283a907ba0294092425784ae2bdc3c98aca992b2a845fd8a4494671b7456145ef9466286c2f78a16946728cc1a0833d146d28ce5288347146531762f98f8a974b1e4c5644b818e721cec00c46498fae2e0226dc9f91ee1029e0d983230c360c2c34d80a70106391426d87cf1282186c77389810c921b424a0c5530aae05dc6d28db50bed029e185869b182e029c2a38f6513ae030c76840a78d3611fc36280a720bd0c2e0d98c15128220ec3c08c17061606c4051918b00162e9241dc61b0c7a30548e99141018620ea4a0c61b0c7a305423f847d08c2474c0618940836713e43548f151a8213e43548f1503652f262b08c9e8fb717744b245438f9e3f62239ca931b3e2a0c6c28a8686471f6c5c087db17ce150c3ed8def192a11cc62e8f690d3e1aac9148bc90efe0c8c7b24fe3804a28d25e4cbc914d9150e3ed8def192a150c6a04fd38032037c20a8dd89c271e8c6918e12992b14ec64a81b29ea72e4c1e54c958fb637ba5ccc53b036511ce62e8fd30fb611cc5f38f5288e731747e987db1bde3f8c7b4905724524124355902d0eda1da43378341039641a42398b99192941a67e987db1bde3502821d0431555415e54c852f152d412655f852f155d40b651e852f14753f8e50f852f14413f4e3ed8b810fb648a47b4869f1bde2f9c7b285430efe0c8e36283230f461dcc6918ea89eab15ac5134bc995561e5c5578a6d14762ac452a8bc9150531767b4869f0fb6317404145438fb6150c3d14f5394ae14bc52a4f19950a0ffc53740ab815636c203bcf1900ed3d2653f82e314cd3d1e7f18a770f2e2b0a47fc8ff0f413a0e3eb8f0088371f2c20d80189c3729143708a409a17001c51a42f185de0bc23accf531eaa342c00c44db8eb2136a484c6951211260e8df89831c2d384e3d08e1b0f4503260648355062d2fee34a8bfa9c0f1f745e04d3f89260c52178c2ed05e23ea42308db096bb186c70944db8c361e8c3d0815500ca0a0c7e984da9283186c36b91bf123a3f5405887a892132fec4a089f08eb31e845ae84ef130106ee48486cf03761d6265ac2030d4234c47f7902d1e912ef61af9048974b186c31e863f237e24745bece170a261b4a17dc61b192e305c31e82fb08fe36c2393c7250e4e0062238c7ef08e21fc2599c6d30a261b5a595c73516f923061ac8bce8bf710745d245cf81963d1a2a1cfd50fb62ef224bc4a1073a154a22bc3750f010bfe03f808108550ae64be87b2843715740fecaa31ae62a9a058c0170b9e030c74182b90162086c15c801701622af429785cf1a7e1f3c0fe87db0b3a115c1bb8781153635846c1866f159a2cac5678607196a251c47788c10ede11cc17f854288af06cc15c40b193f20ae400b85cf1a7e1f3c3ed859d06ee35846c18457016217746f84457802e02c46f8878f08ae0a9c703923f07f248ec179905688af11a4297878f128a22c42bf894711ee15744d7896b153a2a7c303891511521dbc27e845705ce125a15cc0170b9e34fc3e787db20d216744d989ef12de2a0c5568aab156a2aec3c785dd1a820ddc3c08a97166635846c1866f155e2ac430387050bf623643d981850316252448986ed0571425e1bb8d82a0ef13a47cf4d3fa0ee34fa7eccbf11fb2108e212842300313f665f887cb1fb217d400c50958e762e6a69fcd3f0062287a849c56b14a541de01881b2a0d3005c5e285cea0c30f441d150578e8236746d84dcf8f0e48fa65fccbf15d9023e6e7808ea0ab083c175835720a72f743b94c8384c6320a72cc6111cb126762ab899d0aa5413e31f863d03c21204032504d94621c0c5144c03873a300a821c5dd155940ee54d85dd1551103e20780189203411c336918117d9199e33389010e8d40be3b882ef05e2486a814c70315f107ce1b28dc507c207ca813c6a105ae37f681387210c421d7c6fe8664a04f1c843af84e5191d40660898598a017080c350874c8e5b2adc2d38ac68e571cb439580188e9b18843a6500595fe162c5804f77957e1a2451e4ef7a36a425c2cc4eaf86aa38ea733c569150d37ae2b48a809963152c27781550ba932760e2800912b20c0409d8dea890f36cc020820316262cec0ba8333093e121a5cdc5f50be6006214dc7b305361eda5a4c61b138f1e8431e88ff89de23fa116c361148906be214801881872d2464e83d9200a06bc08e80c31692271c04f801d234e32c4176864706ae2dec8b88315045a2e6a703c7bb1c0e1eda5a4c2ed169204740d7801d0ee6305c65880a5211132c61ec8cb100be399a061d00505da1dcc0618b490c323bda061c2ed035e1dcc08e801d200a0f6464e89c7234e030c7338cb10c423bda733c0630ba230124e3c11d035e007417683d9138e018c02f85d119d132760d780c709f244925d6c357062d2d260d783d9018e32740f08d270a9104760d7801f003a2eb43e7815d20262d24757811d1eee0ada0d7c1af1809381e3c78705158906be5d687cf200a0bb41ec90131c0e06bc693827b06ae0c520d7ce67035e09ec6d890192016406e30e8772a03336c40698065062e271c277877920ad) (q (ReplayFast.packedGroup 6 0x3af22f2c5e508061eda23bc62108ed037e1ab82eb212e37bc066895b009a03ec79d8caf01be110c0cc488385d6220c3b98623018d1df68318c848b6f368c0634589835a078a008c01103d2483a008ca6b002229c42ae8a6c8023162400842dd88fe47ea008ca6911c629c400885b7009a3ec4907401185d616dc16e8323182e01e46478a7f0f9e1df40088fca91c716dc534804d146a0b74527833b11e629e416088e3003629bc59c8a7d0f9e37bc78f8f6508fe23aa59cca6914e247145c7893f1006316c67a843691c729a42db8a3511e629e41608a4f067629d4535868314e20b7453f87051842238c53e87e5122e47146f7880318b523ce16e86a50f020d8c90748eb9d421b122c4d20f05ba162453845b7a48a0b72251cbab228e47c4194c61d018d0b7653882dd09461f546f78328894729e453982dd167229e416e875923110b7616e832314ea16dc537911f094628d42ebc3611f35128e53e8a7114fe177453986770dee128c4da920e8947083c53e8a710b4629a45398ba313ca269c5278f6f238a39cc19d82bb127224cc37a876d05ce0b944398e3f1132128c18445b794e60b741918a7d21aa45cc16e85d70c4e13448d88fc50da216dc39390a71e89175e79485931d4215542f482de85bb29fc8b98a7514e6181c53c8f6b0ce229f42eb8a6f00f2170c27c8547167646c42368f6f09a218d42c988eb091a23cc16e45d79ed629f48b98fdf14fe29c42b985d7128e23dc16e848d162e483a2c4c5890d4a3c3a2c4ca7906ea29d444a8cbf14fe29ac02687050a5226ec3c08a7d1746162453785dd0b46236467ac17d1951162604f916d1d8e186c2c491bf249532fe1ba8d471ac23dac4dd8a7c99671aa431f4c21984229c4647ca6f14ea29e451a867d0e0a10b42eb89491226238a610c0790b86300612f8beda0c6305a2ebcdd10bba175a473c8e71e8d2e8e53e84d50036273a145cdd121be1eb487e85c30eea0a2c8d84b458bbe176c77d8a7e967745c403c4b398f9e48c2584c71b1201286637a8efd168927d6386890188021ed2473c01b21f923960bb901e894700a425140d583d2035243ac01b1a2d1eae85d87aa90a3418c83247798f5a373a3aac01b2055164e83191b682e305cc0b842ef8236164a03dc2ef00f5032617580c88bf70bcc2fd474185d63aba092c733191d031e0638db0822b04546d8411b823636c205ec0bd1b6103060608db0814302846d84095812a36c200fc01f0249007600e812488530bac21485f50be62fb419887411c1e3362214c75508520bac8048330885310a45f64755817e3ccc88d40bf85d63abc0718f250852109c7f99067201a368410680bf1b611d1e5158a1b142a24bc50c471d83aa3e9232bcf75197d179e8c58c168baf1ecc75c913e8b2f008c51545519272215463f447788ee3ca46d845438e821f146d84117822e36c226ad2351b3e29f2262c771066606e474a40d581c60d8c026918702d60352011c023156a45f4551443d95f61e247d5801b1589010e02680ff1841008e21e8023160e2982011c43d1bde0d8c0f480e31cc22c5c4eb851505be008c67a8f6712ba01346544023887a275c6f78e6106c61e04011895d0fca32a4021804c80472bf407183630f022e745e78023221e29e225dc0cd22a110f60f482f781c61b1217ac5d509d21b447fe89408463464c7e2402395f607a411882f505ee008c17a87710d6222540718e61162e281c8818da508ca3d2a118cdef03d21ac41ba80e3087a08c419944a38b0215fc097845116710fb64a287b68617038c1b182f3009a0c2a1cec06f00e21c72185c33101fa03ec87880cb0331037606e8ffe8577300418042ad861601e20f4c3631cc22c5c25081e902f20ab43b8819683d31d040f442ad962e12847308179032e2cec17a82f7120107a68238551187d075e27c80d2813f1e0403c801b0d4a405404187810286151c2ce854b00f2006c3bf86a50fca075c337809f22da17648538f650826416c0f681e92082165a0f4c6a5014a12ec499409f88162f3c04f82ba83af020c3c081430a8e3f1403c801b0efe1a943f283df1fe90576066898882472b3c2f38ad8823b25946a68c6481a71dec3c083730fc902a635183611106012c43a8ba304fe07a203cc11d00f20fb4069407980f2171c2e48b5706460474041801b02ba1a6c30c863d03ae1dcc054839d055a117c25140a9803602a422f8123055902a626a8db10152166a1f6c11d07d901e608e807907db0d8c04189bb212e038c58b89b50f02013406a865708ed034e19180d280f301e41f6444786c2360a1f6c323023a034e4fc8b3e80f301e408e80830c321dcc05485990b2a0adc73e407980f2034c3d481470b31034e03c811d0106006c0ae8ce301a623946d840d380f20474041801b02ba338c852407b86da2c2203cc32300360474041807b00f213146d886250f52057461b8d23205e1dca03dc01b06460474041815d0d461a6c88487a10ef20c8c08e80830d361a8c3d4801b19d20fac26280d3205e36e43b9407980f2239c03d84d48563127c42840798a261d1c8a7807d00f20ac2189c15105060c4c1f6411d823a32cc14a42579a82151a08ec5c3023a151c005907f1de20d8c2eb40a5814a006c3c390fd2026111c2a180c3002e0c8c2a3800b08da02b46a084f904ae1d9c3b2875515e2) (ReplayFast.packedGroup 6 0x28c266ac3690fc9326e0608548992b1b4c36b851309a5297e1d0841f083a0062518cee515ee2bf481b8abb146236a452f84f91499297e4dd820f009a0bdc7308ca913ae2572518caf715fa28c434d902494632b644358de69107031c18b45658ee2189431180c71b710b3e2a485650a9505762b58a3e811b0574167808d18e2220c36e8a2e91071b74746415d859e297c0ae8eef1462369c61147018fca2dfa046cc9b14be31c464a808d11060574777408d99aa05744358c710e0228a47d0808c99ab3ed46384cbfa31e0f2a52fcc71059e1c0c56887ad14be4132594c3690f010b3e435815d82ba32fc3818597059e1eb45944cbf82ba466464dc1e9222d2ca62b58c2294bf15ac1674a4589f2136a4dfc56b14410fc636d9116847b0c14551415d847a057437f8cfd0f9e3d3c5cd423d95fa2bdc64a869b0db608f20aec3f102b9258654285a315251c1e1b7898882bb46644418c7112c2377c3548c95003626fc0468fb5009a02943808a8d1b5a15ac514870714be05745944707948a0b0462a83c3067624ec49f8913100610dc0c581850e0d05761b78f3d02b9325687f8aee937f31c444189bf1f692ca62ae8ab2937f43fc046870112c2225488a4961953e1c045504329865218de31b854a91072bb457d870115e911de441912487df3ca423b82f312c236742e18fc50b82442c57d825b137e0e9c1f783d51ef511de64a859d0b862ca423b8f290b273a848f6859296532bec00d8afd1b3a134467b82eb0dfe326c2c585d9165132560118bb71b3a13446718ef7211d2ede2a384771e5223aa4b0c2f31b3a25825b9d18315d92d6e5b3924f07f22edc8a5496199c23ca48a5910b0bf616644b0801921d63392288c7210da50ad615a86cf0b2a16642888018856b047c5ad41c786760ad42008717038d16b62f2881716d616b21f7cce115a61e6400d87e5087a2a3c2cb80230ee20fbc5b98c9487df005c17e80231de20fba657c1430ef532563b880170a920f0c2ce8fc518aa236c49f83f91e992dce1e182fd0f323bc43dc83f9083e10746c98019111e258449a8b72991f3bc43dc4c718b2e16f45694c3f8dba3b3a41fc5f503c220fc2a5831708fe38b22fac5f50631307e05d800924391c2e3c7870b0bc62e525b3cb67249e13242e0859904be442a601d18b19092eb61758bac961b187458643e9980608ae69383e90455300e3df85468653187c19447bf890233a2115cd2703c208ac18d85f58ee22c34716422b9a4e07842a2864322ae0ca2103c0631e6d03de07b80e11cae3fdc66a8e03040e128400c40f796fe27a430c85550bea2e6c3df8cd5190a08ac10380a301ed1c262b085968e0f325438387090de21bcc2e94a3394662b1258fc14514d92b0e2d5880e88ab0abc22a48d38db62b0a3fec62119c10ace159843681fb03f46ab46c9880635b2327c3c50b6a2eea07ec79901fa42d42b487fc8acb13bc75442998c9e0a6432541ff880607fa287c35512ad0ac675b879c81fb0ac407e82f70d9103f628786410aca22ac07dce6106c6038c02680fd01f605b4469456598060ac458f8f650ac9300e28786411dc601343fe816b180530261b183571ec925f63c08c0706c63d92287c7990a1e42d488f864090ef1ba44b28d5b10ee3192359c5ab1add198e16284348a1f25f43fe44398a2a143c2c842b19aae19043cc82b11b2a1ff45f4856921690ac6158849f20c610e433180e9066e080c70d8c3f1aae1acc0f486c9963e15ac3fe46b38f3242d42b78b1f0e821b243a182ef21ad198e21c82b1093e418c6ab86410f32389c19b86b301c61a7c6048b1e88730ac425084391a5a006221cc41d0ffa355c32087990ad242d4732801108721b22196cc711d420cb4311866c8563198c6388d570c821e642ab80e31d422c7c158869f181315bc85a46638ffa1e64331897d2169198e320872b01d2399436487fd08720044179841f066e198c2ab4bab809642024bec5691aad10e621c8641176a302221ccbab1c360b8c1dc837b11ce1e6421c8c1f1eba168c15d81cb0c821a7c6ab897d1805307e5d582fd00360092604ce991757355c5d58c038ad62c7a5d5c8ab0c812cee3ea802492fb19043cc8363175635540418f5d0b4e300c604897d21de3b8c59d4c0986c642dc3204c0386c6300a4bec7991b2a42bc4be858a980719043ea877e975719043bf87810faa1f84355804d1312009418580109673009400846b3893e163e25080e90b1e3a822b2c5651aa903762ab855301c20374601403f893e128401f450d8dd21b8428d4439967230243a08b39175610e407190210aad10e66048c1f05d62eac59c83391bbe1d047928ccd035a335c7928741199a06b461082eb0a1a10e418a450d8d66143260fcbab16723f0c6ef4c0998122eac6ef8e1b0d920d0c85a87e1183d316e209841500310a4617582909843408c3a04c09954e377c59c8bab1f8644f485a4bab96722eac5258a9306920cec85a8b3b14c92eae59c8e1b18122eac5444c099c362ce43708a8d17570d2419d90b50d922cee026816a9313033479d898896732ce470d8b1f068e489c59c8b1f1c360d3485a911f1bbd2ce66ef8a4b145e0d041a3834d14ca2a4c67890b494df1f643948f0094db29b40b7801c94db478c0b7801e92b7026c121450198121c6428048f38d3a00f2471c74d1396))) (q (ReplayFast.packedGroup 6 0x9e43f8e5b0d7e009a02ec57713fa067c8dc404786720cfc1a28a871446105c6eb40279bda0e2a009c013004e24d407e804710fe0fbc3c583b90f3a1674239824f0dd62b3402e8abe898309d480e853288e71f5439187c907f2346412084c10a8d004e0238013126a0ee43cc8d1687df15d4023c0130036257479880130036257402386a31b4a21c41dc82e3125d011e0098da510e20ee417180830a8e050c4974027802624d4922895d0036009c3528047049f2b4c02e8ac4808f24d43c583b9002649144ae879d0b3a1e6400d859f043a418c36e8c171b59009e009924512ba006c43889350f160ee43c08bb5067231c43ce8b750dba070460a8dac8027141443883b907de009c54387e1008e2b341278cff1daa004c51f424f8396351c51f404787de14140138841150d009e1f7850512aa21fc49a878b07721e641718d710f3a138c2ce80470c5a093c0e0802b04ea343c5ae8813108a001c1078d47039e25840cf802720fd093e1f780470d4a0ee44388c1d19fd011e49a878b07721e742ce84e31ae20dec5c783ef0e96011c282895510e20b8c07e86b7049e2a2455f897b0fc238a413a8307015a15340a18b88849f24d407e86b70f160ee43ce84e31ae20dec5c783ef008e14144aa86f7049e25cc54288130ff21f84431882908e6072c6a38a3c88e714ec43f88710f160ee41718cff060e307c1a080131479093e49a80fd0f160ee43ce859d008e21c41718e91126a1e2c1dc879d0b3a097c37b86b709c635c41bd8b8f12aa21fc171802b038a204c3fc8863106a471c7948095021e01bc203824f1a310fbe023893507720dec239862d0dd619045698b8f07de2b123d5c06f021d11ce49a878b07721e742ce804710e20b8c2398acd15a61b740038ad10d52186c31f81c11d2111ce23987990f5a001c35480d28b7b16f42cb4473926a1e2c1dc879d06f62e3c2ce8047157e190412f8bb6808f24d41bd8575010611cc4cb804717722b343d5861915a61b7456888bd2386492a3d5c8411599011e23989350dd6238c3f089350dd6238c316857501060ee43cc80470c421eaa471c799240a2cda023c2e3077221c42ba8083132e24d437580470c5a0ee43cc837b0f561c84471499788e615d4041893507721e641bd8aad132e18b437587ab156a188439087e10d3e238e47186d2932f24d43c583b9010621c41bd8aaf117a1a6c30c863f038233fc19c8ed90fc2470c6a240478d3e1a8c2cb8047148d11ce28287ad126a1e6417e837b08e515d649a87990b3e2cda282c57510e224c43d682fd06f614147f1492f8f02152419c8d5c8a0b2e7c282470d8c4214422bac93505c621fc1ff83bb13c6138c4aa8c11026621c42ba8b8310262dd468c8845033e1d0c0e745758a0a0ce419d857519de29022bac50506724592282c93513c621fc1ff8c110266138c68c82e307762554438878b0772265c01480971026203c3f6884510c6209c4178bd30a0a1bac2ba8cff067a02ec7c7853f021e01bc0d488b28aeb067c2ba81ce8a0b2ad428285968aeb278c09983ff05fa0dec10791e70dba24bc136888d00de1c345c9810f0aea313a5e9c93513c6138c43f83ff182204cc17183bb12aa0ee44388d1917a6265e181830706760cf4015819f0b2e204c3758d4092ab21c449a83b905c636d44f789551412265c4f38db913c630042ce8a050dd61b744fd8a030a92186c0568303060e0cec0e08cb313b936e67d9805d13ed30064cb89e712aa282443887990f5a30042eb89dc98030ffc035806900ce014c043804f00a20ee4498833b13f62dd40e08b5d1d36174c7df897e932f2554504887118021f844cb8b751a8e27740e58beb13f5300649a8a050f160ee41bd89f7171e1e7436e89f30dd616745018c0113f5265e4cb8a111a8e001a4cbc8951a8e27641a089dc92ab21c41dc82e31b7e02b4181834513b20cfc4f38053009e01a4035805100ce36e428d8307038a070419c904b13ba1dd46da89ef132e255443f89350f161e7437080fd0dd618c42ce8a0511660b5c6f389f30aee27f442f91c69bcf097c6b780c103f608e26e7c6eb140936fe49a8db51ce227ba6dcc7751b6a27bc43889350f160ee4171837b1b7227cc7d9879d0b3a001c47985490c8b02b418381c12496191430d91629b733b142d189f69b6b24d459b85af13ed36c60f489d88a6718c42994d559aaa31526d7c3ab177533361758f25199a38ea6d2c01b12ba2e7c6d24da983b60bac18c8da79b3a031a6d2cda500363cc44ae4da59b4a006c57e8ae50b8640ca6d2c01b1b4a49144ae4da5803639526d0cdf50031367e4ae8a4d06862c026c2c545107d00f634c803c9adf1a8401e4d6d876e471a6abc2eb218135562ce854e9a9b08ac785448b8a92152c24584849a8321140e74b118ee20b845884d179f5a36fc3ce8b0299fb05540a8901909a202aa67bd21720d60cc2674c0c10a9533960108629192921de3738876995f0a0c0a880648147186c9258ecd0017006c3b981b10146002c2a587e5195d10e61ac8a070662429c62d84390ab5338e0f8871b08023ab25bec61b182a247431e8b7d0dad335e0628548919323243af4b1d8a92151c0658b1c90771a6c41d4a31819a20fa4aec04d1b523b9455d8def03d20bdc1b18b171952038c73089d7098a14544ae82df18b61f84010905b1a6e) (q (ReplayFast.packedGroup 6 0x240c01e88b30aee1d0c002403d84ea18c435f86f8800700f443f8871126a1e2c1dc82e30f3a167400185b5057e04cc6b4838706720fe46eb8aac800724d43c583b90f3a138c04d82750056255443f82e30ff2203c40988351086218c003820f098222cc001805d000a00240cf83850716101c0874005813624d413a878b07721e7427189550056204c431880f10861fe441a887f05c6073c37091c7013a043c037815f04d9000e3c5837b000601b400289b9039e2e3c3708e86807b08cc009803d15f22724515874300ba159c06b403d926a0ee41bd803d000e083c02381a1171e26e402e41a1944215b455e4047800e026c0e081a10096011a0d0c93500261e2c1dc879d0b3a03f412f80071ade0b5c04d81c106b2418c11c81fb1d4210e206bc9350f160ee43ce84e3013609d4015895510e20b8c1a28d6b0ada16ea01ec93500261e2c1dc879d013607040138dcb007a274c52482d706b202be025823e80bb026c49a82750f160ee43ce84e30056255402e8ac2807b00f46b788d515c1026e43882e307720c1c0148cff0466255443f89350f161e74271813d015e18b404d80d70ff238a441a882903420d1445986bf070a0e2c0af80970a0a043a0d0c2e30026026c4aa8233126a1e2c1dc879d09c621c41838029015e18b409e80d71c520684323829319fe0ce41278a91035228b41a08a491e722eaa127c02700262c044aa8233126a1e2c1dc879d09c621c41718307005202bc316813d01ae38a404d8cff06720ffc19d91e91492121c57541a981d6009c0098b01126a1e2c1dc879d09c621c41718307005204f44aa80d70fe221ec0d48cfe81af21c417183b9060e24d43c5879d0a8221c417183b9060e1e2c43f893504de0e2c04b81010776057c04d80af0f3a04f414980ad19fe1e641bd80d706860d144598dc301761814411882f021e15cc5c7859f0d4e18fc31e81d508fe418c0558e571445035e43882e307720c1c3c5887f126a09bc1c5809707761e7409e8cff004e004c5808ab707fe035c05d882510f606a63a1834e81af0a4c05780130dd22bcc30d82e310fe0eec0138b0107fe2a44202887107720c1c3c5826f0716025c080815f013602b467f833912aa03ac1a0804b1492011c353900b03aa18f406b8aeb08fe22cc309861120c6093c05584f301ca006204dc87105c60ee418389350f161e7409e859d015a33fc009895510fe14fc04d83ef04de0eec1c5815f0aee043c419882703510fbe04d853f027a167427180ad00521fe441481a981760d1435e40ef9d4202aa057c87105c60ee418389350f161e7409e802919fe02bc29f809b035203bc05d41a9926a1e2c1dc879d09c6009c4aa887f05c6208c414882f0ff21bdc13783bb15ca0e2c2038577021d02be43882e307720c1c49a878b0f3a04f4271802919fe004c4aa88b303520d1405789cd131a2b820d4c78b05c622cc49a80fd0d6e21c41dc83070f3a04f42718293005233fc11980270026255443f83ef15c226f45728e29068609bc1dd8dc320160e2c56d80970c2618443fa87f7106a20a443181a90a0b306405d43ef926a1e2c1dc879d027a138c014895510fe0b8c37b88a90ff2204c41a882910c6307c8e385a70a090a4e11983b910e20b8c18389350f161e643ce859d015a1524902423392aa21fc43889350f160ee4171879d0dba1bcc27182330a760fbc2d5829319fe0c1c01487f9102620a443180ef183d0a4e1f7887f126a0ee401386dd0f161bcc3ce84e312aa16ac015881310c60a4c2bb88450466167443882e3116614cc10787431b3e3a4a1f7c02705fa3d041f78575126a1bac3c583b90f3a1bcc36e887f11790fbe1bd82fd126a004c01386eb0f160ee43ce859d046614ec43882e3158e2b8489488f30c8a1af2119c93512aa004c3d5898b004e2adc119885b105e1e2c15f8b0107de0ee43ce887f10e20b8c3a1872d060e14fc0598505116606a41c347ab87de24d401386eb0f161bcc1dc86dd0f3a21fc2ba87ab15761d0c45ec72d026646e4149819f170e217a396c02b126a1bac3c583b90f3a138c37986dd12aa21fc17187f91026130441a884510c622cc0e78293013a1cb23d5c575005624d4375878b07721e7427186f30dba255443f887105c60afc1198813105e216c42282930a0a0c0c1a181cf00121cb60cf91d08a0b24d43c582bf07721e7443f82e30a7e02cc459810f02be14122bac9350f160ee401387990e961e742ce84e30de61b744aa887f10e20b8c67f830706720d0c1a28029027a370c3fc8813101e20d44148863183e14fc05988b30a0a0fe40d489d5202a2b2c12f90631a62341c57741a9880a101c0d48dc68a0b346460887ab03510fbe49a878b0772004c013879d09c61bcc36e895510fe21c41718573183216ac3968abb12de26cc3fc8813101e20a4431874300ba33fc1838345183d017649a878b07721e742d584e312aa21fc171805d07dd09b61368d1885271e2c1dc82e3070e46e4149826c87df1304459424f939a262c59341a192362baa023c6a705ae0d6411f4027803624d43c583b90f3a009c55e80131cba372a013c01b002624d43c583b90f3a372c3cc859f0b3a0dec5c7804707720dec49a8b8f12ee26e43c5879d0b5614ec271895510fe21c41718b75060609d4409880f10c6209c02e88b303422a6c013856f183d) (ReplayFast.packedGroup 6 0x144035805300d2013c033800b0ba6083c04480850116079c5028693041242740398929125a0704489880110061d4411292230dfe07b41d686430cda279422f8c0283cf079c74d823913c206a44f3813300920b840e0824f141a0f0c7f49222849f08e410780490362078c141877118d60094110cce113c9079e11c89e10092083c11081b103cd06a60d080490ee20144035805300d2013c033800b0ba633cc0d48a0484730bac02441a984721b6c36e89fb141a1a6c4e34133809206a409942398fba1b7450641a9809206a41618a0883530d0c099c2eb13c10126028805300ce01a4035804f190a146c0d48a090d1a01240e08293049e283464281a9141201240e0805100a6019c034806b009e146c34682390692279c0998c2e849f0144029806700d201ac0278c850a36002c3b141a980160144029806700d201ac0278c850a360144035805300d2013c03385d30dc2283419186db140901260d48a09009227841108a0500a201ac0298069009e019c00585d3190a0822110c34300a201ac0298069009e019c74d851b03961a3411c420980d601a40338053009e014436d851a83530144035805300d2013c033800b0ba606a45068323041106a6028806b00a601a402780670016174c081c06b00d2019c029804f19721432024c1031412083c11089d9009206a413689ea8353040c504800b0646093c50289e7021e0d1c48b88030352318a127c3e31c09043e028806b00a601a402780670ba61d2c04683af0db619bc08742218016040c504805100d6014c034804f00ce174c1b785030413281436d8cb913f506a61d583e32446279a081c103067204cc18c4103820604ce4f585630ade0822081c1030cde1a34087ccb713f5040e0058103141a0c6c1d583e313ce2f7c911410380a201ac0298069009e019c2e986e10dba27ec74d8a048017043c081800b16520682005c10f0c42279c0998a090692002c4fd81a9140a3a6c0e082390d2e27aa0d4ce1500e5002e0058a0d1b9e02244f3813314120d24042868d021e06a477441338016040c10789eb009a09b2081c00b141a01ac034806700a6013c0288133140a040c375851a8207040c08786210c7d04ce08181331d3627ea099c9e100162834087874d03da04cc42989550ffa2792099c1cb01120214110868f13d5040e310820f00d601a40338053009e014448e81030a3604cc2888a048267002c127410393c2083c48e8103021e188431e41038c42083c099801b00ba2cf48c681028267188436986d70e6a385a081c00713c901ce34981331351002e087807313f630545a481c10016279c3ee87df141228143498103052727841a182398eee04ce4a88eaa820727dc1f187a90456157c4f7400b80e627ec310810f0c7a10b4005924d05e23212005c20f021e01cc4fd800b1692188460a8b7d123a006c36987210fcd002e60a86210646040c5be891d167a002c41d41038c4218f460a80c30206260a039c10f0526282460e810f0526282416c89e7026628143448089010e0c5406189e513ee08e421a922307fe0eac0398fb28473043c3108089010a22444498855122608e2039c0c313ca021c04587a90f4616743e7803d0bba0ffc30180731a510c56087829314120b644f38133140a1a243168621041e27841088853100221544388893122224c491183af13ca0eac37f8f930f5219943688b5720ed0b666898fdf06ea27bc4fb856113b10a4e3108293068633644f0429382662814344810f0c42022404287771252244c4008239875e2ea41124133821e083c1918a090d1a04cc3ef89e70692043c04480850eee06a64948801044a07b43a641338c421c8436986d10eba1d6c4e5829d09ca0b641f38b42821f043c1bb8a08821f0a4c11c8339035218841078349069a0d0c4f389d913c20f8c61782eb062a30ec423810f0266196c3694377852608e41bb89e1174e279c1a38db086ef08e4161c3411b610a4e028805300ce01a4035804f0352146c50682bf0526282215fc62f13ed0a4e34f8dce84db27dc2ae856b13de3ec44ec4239847228244f589f70ad636c211cc26d1252200411c426f9e4a2762136c05100a6019c034806b009e06a4406851a849f1bac50642338c4208ca11cc089010a19bc11281ed0352083c108862116be38b4119c49f0cda154c4728556841327bc06689d883531a6c0d0c9eb141215a44fb41338c4219b480f8332821f188432e820904160e7c69e801881af089c161409d9606444c66f409b9cae02aa036c003068616a202ecad91c9a00f6779803d15fa25740eb84f90d5240d2023c377019a255c75286550a96173c7d3403d973e2572002c46508be32f2001c2fd004e009401e820f004e000c04d802b12aa21fc49a878b07720b8c1bd8ad9171e1e7413a84e30ff2130441a88b3008e0014004819f18d900f60138003126a13d456c4003926a1e2c003820f00060afc02e4003807a24d43c583b900061e742ce887f10e20b8c107805d026635a41c38339068a0cfc1fc8a1b1bae2a0a02ec93500061e2c1dc879d09c6026c13a802b12aa21fc17187f9098220d44598047080e0ffc4d5805d000a00246e44047926a1e2c1dc879d013621fc68c8c11033e15dc002403d926a004c001878b07721e74271809b04ea00ac119895510fe0b8c54883ff1a3230440cf81331026)))) (q (q (ReplayFast.packedGroup 6 0x11c229fc00b1939069e0058037034d124601b800b0921149e00580371fcd09de00582768a3700dc2934511801637ea286c00b006e331a1e4c00b0791141601b800b116d13960058037161d130601b800b1bd912be00580371db5128e01b800b16d510e601b800b1bb90fbe01b89fc851f00dc14743bb806e3aea1d7c0370016387a1bbc00b006e37e21a6c00b0b750c6e01b87f6801f00dc0074319806e1fd218ac0370fdd0bc601b87f285b300dc3f542c3806e002c59242bf806e002c40d4293801600dc40b426f806e002c3fd426d806e002c4084075806e002c03a423980161fe2111c00b1025016e005805a8443002c407420980161fc20d4c00b0fd9068601b800b18a1064e2f58e6b148102de05b8ba281c3064c07080f8833329b42ab404f9cae03e201dce610e7e013a01bc037137100e61ac8486806f08844dc8037138207a40d440378412068401b866f0ef500de10481a1007200ec01b86050c1e181c4e289bd04da194437f823913aa1c145f589c8806f08240d08039006e264447d885904da26f41378293133e06642578223068226ac706899a852708241b0820903421dfa137c209134606845f3426d91f6216410481a1007200dc3bd877f0d4a1aa419c89c9133e31fc1ae89aa849f30c47378b9a84731f1c3e48f59173508961b286a703be0b5c11f91f10c7e1874839839f009508264e68209137106864dc81a104432734104c569135d068601c8037034226f410489d5044208944e486eb0ce22fd44e888fb0fba21644d589b90446267c27c881c844b088410481a1137a0c8c3f089ab007200dc01d824f17ee23ec42c82230bae267a110c20913aa06844de80390076268c11089c90fc226ac4dc82250e1e271411c8bf7049f19d44d7423993aa191c47c89490472269c30b83cb0bb245b44db423985da0c8c4e887850c8e325c3b98627047226dc2ee87b707f23a845e5423981062d6c88580c70b8223a47e24225864627443c286070c8e00e401d865311f225244f887b50f6600441fc85dd136e020c3708b671389088610489d5034226f401c86eb0e0a2fd44e888f90fba030c4a489ab13e2269a108c6d304c643e2104c7d5034226f44e487cf0dd627420f3c5151ece0b7a0d0c039006e49144cf81a11346079c4ea801b0f9e1f543eb89b713a226e44e489ab0f12168c33e833b0aa231520f3c1a1248a267c323803900761eb410489d10f0a079c3f08025139226e400887050cfa194447c89490f6617642ee89b70106154c8038ee71f8a1b7446389c483cf27443c289a30f5a267c01c803b13560cec0f389c90d4a00940088211124a27146768b5d123a186c36b84610bcd084635289b9134626ac4e8864711ea24d462a859d0b5e26cc4be821d213623aa0f3c039006e00ec382867d03cd08260d089a3248a267c01c803700760c8c3ee89c913561c1433e833b03cf19443d28c7e834326e40d081a9909e266a0d0d245137226bc02680ff0aba26ca0ccc199139226f43378039006e267c11184af068226ac375899b137627420ccc9bd0cde00e401b86ab133e088c257834113561f8445241118c3e187467440b7939e1e5c564406b84c6096c08d8111098e0192034c323154a0c8c3ef8c4b20ea2ada033cac506462b1a029cb37077224e443980b680a33a04368404f973641b2005c2bf1412002c4ee8361057e282400589dd00d601a40338053009e01440d0878109f21aa43558199141906864fb89ef0aba27aa0cccdcf0a35052e08a80648267145462d410f8d4e128a081ccbb20c503c61798fcc81170bac1f190c081130bac79a400b834227ac00589ef0aba27da005c00b13ed012607486c480170124107804d001628344dd80879cc232a40b6814a809327ac2b589d88017083c026800b010e01240418e6119522c5c28a80d502da19242fb404980160124502808706c6083c0268b1705ee398465480e31dce275c28a816d098a06647e986dd2382280a043c9eb13b215ac4fb40498092447c4f340739a1203f2024c00b041e0224043842d009227840398339068e2764026898913de020c4f9808b183224fc401843307f21d02045c34713b20ce4005820f0756318c6668085835a3c92039c04913c2002c1078073244634a41d583b307f227941768c63113e06b41068081054a297a039c04913c22244039866f180d01ce42a882d13c2022404280871d5608940e081ed05d60d5c5bd831901b202b4078826e8093019c034805100d6013c029800b12fe083c17e833b0786488c44888550092146c33b82108093012450183c30676488c448885500ce01a4028806b009e014c005897f16ba0704755868313d501261e1833b2446224442a806700d20144035804f00a6002c4bf850d0d4a27ac3418eab03823f7431f400b80d601a40338053009e014400585d300920b84099823913c206a44f380731412022c1918a0d0786488c0818891038235f2045c00b00e62824052823900921dc4028806b00a601a402780670ba6083c043808b140a023436d810f13f606c434d863d03c6018c02f8209141a01e45b481e713e6167450889f70bba2362104c00b00a201ac0298069009e019c36e85d283cf1f3c47f410f80e628240058a050352279c11c89e1026601243b8810f122e200c91183ad044101ce0d489e70472278409980490ee2) (q (ReplayFast.packedGroup 6 0x179c0a187548ab318643a64513a28e3a52266c1ad041903de07b87d5099a1cbc3988b9b1a21133668680f68093006c6ef84cd0e721cec00c8b9b0092154c2a38f651dce3b2c3a38da319863ea2266cddf00361b1428984cc89e3023437f86c509e2144e27784e91eca152c3688da30c4e031a278c08d0dfe006c266cea7187903de55390dd01ee225454940f7954e2b5c28980f7085a03ec6ef40f781ee133427882cf0c4e18a406044f189e241ec0248b8089e3006c61e854709d21b448e0873917364382266c42d01f5049623f821d0e8e2d4207bcafb09e203dc57186db15ea1884399907b024a151c00d849789d2275c2ea40f78ab21a6c30c84cd009a1dec24b87d7133a127c07b90e28ab32a9c56b84f10f4a37fa28dcad70a27157455c44f1957245bc55344cd8d523c5487144618c3a330a21dc69b22da208431c8cc286cf351c01242cb828e29b213dc3ab07662eb4008842116822c7c5e5425984b20f8c7ef87a91a4e0b2c13d8d9906870d9c5b142cb84b20f8c3d48d2718de31341a187711c5a1b4c36b8faf08c2144c00c82cb061e152a1a1c25907c63f7c86c42599fbe03846cc41879bb6374453f40f39f3e0b7c28b86d081c3312c6378fdf068603cc69385cb0b861e7c0c380e123a9061e12d9193192a3e7c266875d0aa503ce62587a9087610fc6eb40e1868603843d485470a920f9c23d84e7194a0302070c3710686061c6378c4b1a4e172c12c879f05a203842a280c108e613c400c85f71eb2470485e8f9f01e61562278c4150e6d11ce24d8d3a81c30dc42a580e108e6117c58b44739cae325412a80191e7e15521a1c61b0c4e18a4060873f19d1061e2e18187236106f645f8776801f1dac17282e70c6a003c27841298b96349c2e18fd5025206f212cc5cb1a4e170c12c8ce482a70d0c0a9430b844621b20a9c68d03962e82052c3c30612233c18080ad0c6a1d9c2368d5480cf054c55f80a5158a234c033830b15921f3c3ac430b814a1fd2108c629042102960a983231eba1df451e80a514ae0c2c5428153157e0c8c56480670faa2af439187c908e6108400844738676072c4d0821510de16746b2887d08e50c2e1918ac900ce054c55f8d091ced029603387d517cd019e55e803d0efa054c0338fad014a1fcc19186b110d502966e887fd0149019e3be830b0022009428d8ac51be22aac3be80670ec62882033c03d02a62afc3ba851b00ce2b245628e6515820c2c008877d147a25cc2f88a8521ca1bdc67183471942177c2f085b30b6a159a2f8c51b19e22b12185c30b0a362b143f08de10fe50c2e3ba851b00ce054c7ae85f11be22aac1798d9d0efa1ff46708629061623ac7b245f19be22aac3be87f10086288228dc153157e3e646f88aab1fbe37c45558a850be2146c3f98df115561df418545f18efa28f41a3833b1442010c52b451b807a3c64008877d147a2a1416081531eee2afc4b985f115821c1467189f11292253448988030ea21bbc28d45f1807a3c64008877d147a2a141608153157e1fdc2f88a568fef37c455580df0fe51df63be87f914423c5435587f68d8b151c2a486c520f62c6c6cd47f98fe22af23fbc7f509f22b223facf6302a7054c3bece351579110623287f482ef1aa478a804b0881054e3fc877d150a1f743eb803d0fc21fdc354817702a600443fd800714ad054e30d869b0bce087423f82f502a6152a0bbc7f90efa2a143f087dd02ed1fee55e87a50fe51fde3be8a8515322af422b89be8efb10b43fb80fba48a03ea262c61f0c32131214fcc2708fe1df211fc91d1ef108ee0ef86a906da08ec11f829f1c22318a0bbca33159105ce21087c90a3248b47f8817702e63d6a3fccabd1bde1fca3fbc7f315791fd624d920a8fe728843f8c56b15310fae0a983eb062d1fbe15f884b03e91fb64f48cd516fd0476488890d11ee2e4c08e47eb8e9a49143e3861d08fe33647b247c7a0c63a8474a47ab8f4a030430e8b508f4b0dbc518476399e20134383475d93be17da3adc5f720f11d363a6847f18111d366048f1f11d51d262e58d270f3e47fa1b5c0cd1a4e1e7c1b544c58c3a395c262474780c63e8a39fcea90b961522396c2eb0a1d0dae1b5906e8df305443d446bf89020f9a35ec24b09810a8e30c8c7905461d2234ac01107fe3cb43a3468995aa17642ee8c75158d1a0e24f8e008ce303341b581df0be919b637f8db28ccb3c7402584411781196e32d8a9a8cbb2a6c51f869515a5196e3418ace8c0318043af4653819a0d5441f44938926430a0d7c427035d19460ef8b4c8c8b0c4c321463198521cac7bf80188c5f1bfc36841e5804207921cfc08d0c610df630e861f073d094e37f8db3233108c617982530031053e0a7811f00fa429c656807d214e154a0a7c14f09a2189c118837c84a7107c33441ef96022b948468aee829f047c0a78b53231634b446d414f829e462c0bc817703de18bc1be414fa31601fc129817903de047c0a74631a0522bca317c11f0746236c26488e119fa0192302d09b0bce0bba2f5c0e316b23ef22e9c0e5015516ee37486e7035116b62c3858307de169411045a985e20afa263c4c70da1169e1e089688aeb1aa40fe456f85b206a22b3c2930351002e0058e288abf002c43b4037806e002c2d64409806e002c2044551801600dc50c454180162d1a238c00b006e) (ReplayFast.packedGroup 6 0x5c058868d0842167c5418173156a115c49f8803119e29543d2827b07b5233e0928a83155a1bac1e18aaf01f6472a22bc12500ce1e2462a879d04f629520b9c42108ae05ca420c0b1108210b445b4841917e03dc0928ab321ce0494541884101f922fe0588bc5116f035426d4709992e111e31387c6816322dc058844718be005c384859399c2325c3138592916f0d8417988b7196a03dc0928d43116e0d840b98f9a916f03dc09292451a651c269228323167e0c8c84f803d00ce0c8c0468bc50f1e22dc384855d179222f61ca8a9c916f2b3c5738561144e03ec09280f706462d9245ac185080610c2454c02900560c222b7c01114f512e601e8b00896712e4259856e914b1b8c110481d903a152243dc33f13fd04ee0e58153060204ec2a0487785d60ccc77f8e948f7f1efc2a6461f84123b022fcc61b0da61b44283907c834707d40d1800d18b1144e1798ce116be189431182ef1d42403419b40c986aa0bac4a780c91a7d12d61ff84b50bf2185a1bec61f0c320df472b83550a2521d6066911090bb0bcc76f833690b71ea4607825b1a4d216617382f0873b17841ce87b28fa738dc5cd441b8fa638dc5f7841a805f18841018b2b18b63b5c017906301d2407c81847d98c4e1b42035c06b0da1093e3ec824e90a723145a7884f84c22e6a094c5cd025120ee0a3801c8a3314647d785f69063394400c482d8922192a411c1ed1b2d208606080c706f1207658e80c085970b2c1d4440f97ae1dda1f2ce9b23ca0f920b1c2af02f2146400c414b8d02421430785011ab625940b1840880d7098412d806b0032130c7ce814a881b1034207481b8de2159a222c6f5041105a62058bb11d2e29b4596408f86a20bac62d8445011e05a4148442f82ce12b2144c6070a02154210cc2cb074105661d682e3067e251c4a2894d10e61ffc43f880310160c0c3bb8385226a10c4138842f043204d41448159012e2f82033c0671579137e3a8827509be0822033c0671cbd205e3e88e6f173634ac5b681ae81b70be406d42998c0e2fdc14c87ee902708742a485470182032c240861f16d1146e3c78c5516420f0c15d821506121db417285810afe162c09784ff0a3520461758b5e901f12046a642db85b637a43988b9b1a550b6e6938281035e0b6c5b64245848a39d23d2c74114a912d64a68803096913ae3588eee81cf2b3c27587a501ce289a3d2c7a50f9e37ba3d2ca8b0f4a297478e8a4306762ba4567801b15822bb43c485a318aa0f0c49c893b10e6244c54f8bfb011a186c0798b110ee5201e03a886c8ff715a44a947f7807a1e643c282fd0fee009400887b707f20bcc3fa451b93c624cc44c87850f6e100c14d83c30a360afc41883ef0b021b143fd47f5991e15243fa854a8ff7063c3fcc2e702191fde3cc85d68feb13bc2ea814916c11fce3ea87588f071e0c540804d150e049454180870fe1179e2f386d48f072a043c18a870d563c543f8c56b14351e0e7b98783152a049454182fd0fe203ec7b247f1951e049454190cd01e7120423f801b0c361dcc07988748f071e6454387ad0fca38c4540477d84c635444ba8ce48ed706042018fbe8ec71e1449c894713c61d8c2d585ba8ec7179440382928ebb1b4c7c1876088af1f545df444b8dd62a745fd8a40824b115c0928809024a403c22b44299a962e6c21481af0e7a1d52214c35705d6111c5e5889f0852112a3aac1af065b1284196855a8e7f1bac48f445788ae049444a80e306c614ec6f780d5162e079c73044579792115a380c85d0f8d05ce3ea81731cfd0496092911f0f3214ec22b855d0ac2175c06a8a1c8caf0bcc3d98c171f210c9e2ee8b9311321edc14d8f1b0b02057c204421b865e0092092c4570f320c9c09284692466086a234c35705d6301c82986b0824b115c0928468864f0c9c3cc8b991bde195c3f241258f32049438043278a76136c22b80230dd63c7419346c5812e04bc086446988d215746b9463989f6180a22bc63908ae1f8435fcde11731115e8dd8b990c720dd43c088950d4a00f422b8ad28d1b3a0c3eb835d1cfe03c45e785191ead18e629d84db0a7618e4569868d0faa1e0c06a468d8a761e642eb80d48c7304b407d8b9888af14ec26d87990e96115c07d915a88af18e43a5879922b62e643d684570d52195e0128cdd002118e63758acd0dba2b4430d9237147e0da482a87808c6f1afc2a345f182360e8a28dc5e505360b0a07bcaa70a3603dc56b45e7899e006207bc0f71cf113ee27d829311690bd623a8634832f442c2fd8143978e006208ec1d70bae050c2a38f650b820bac0f940f785ea425c07b8f150d562dcc57d8aed023a2b8c581819705e613541cace61162e17642468f070f65065e17a8f150d5600c407b87e51876398458b8515032d0bd617a85e705e60e522f3c0f721a10e561b18e61162e038c7298e3a85eb0d8c08e82eb010b033425d80851285001630c839517e62c4c0029062824b1a6c10b411d823a1a9443590e2823b2a9c28d8aa7023a049422b90dc824b049430e861f211246cc31b41258d3603dc08e812505ea11fc240814301e6250217ac69b023a03dc67081250a8e275c32182f51d9a2fb2092c35d23f63c7c66c809f0249047657d8aa701ee2c0c5498ad70fca1dec5bf866f0d522bb45b98a4b12122fec53e890d023a2e4c57a86570c36))) (q (ReplayFast.packedGroup 6 0x5c0088acf01a22b4c0cb8a5920aa301a0c0c01700222a1c096803d07fe1e440218187147e0d1c4bb8acd08962b3c33b8ce301a22b4c71182c113e2251c4a4894d11ee244c40189150ea210d4505854109ee0604149444b959a005c0088a87025a00f41ff8043030e28fc1a3844b057a29641d681cb1fd60b042818ad28897140c5698acd0db62044568412d8efe1f543e78ad301ee04b43bf87cf01ee1f545698781030e010c075869b074a431c3c0917117ba33620c3c187008603ac1b08f7107b713e47cd41878086061c1b09245008603ac07b8125155a1e046c186ab0091061e0758a44810f000c4a240438086021c1918a23150e005c008909709f200c40d98acf01062ab43e78acd00ce061c01e86070a5e388c4f889470ede26d415e4043810e010c1ed844b003603ca225c3db07ef005c59c43db936a288a021ca2300860f6a0cbc197141d0f6e5118087002e00446f787cf0049021e0438a2301ee3c7445583da810f288c07b8125155a013404343db825a165a1d2c5ef064b0e94068801318e1066606883390bde03ec4d24013809a22dc04383250f9e004c35740f38f9e005c7094013802e004407b83b31eca11b40688013111e243c61f80f309e2112c0cc432581a20c921d2c0d114a21e0c07b87cf1bde136c192c77f0ef61d34358432186ae01340b580d109b61e04358832919b108b6068804d159e2ba454f8321064a08b452e432594862b3c545801700220eb419d8e33239233d4513432181a22ba45678325002e0044448888f112621cc4898e21011a0c8452e849d000603ec05380f686432a7c567804d045b05ac7aa40d181a21a9400b8011235a1e041ab802481a30c8c07b8125009a005c00880d115062ab451d8083152e2abc6b28857127221cc4988a5502d645fa068c323045a034213dc7f1150108b607b917101f9034600b80d114b23e143ea877f06c6115a068c0170022034459d877e81a3005c008832301ee1e0c1b18c0908da0664512822d01a2289a116c32301ee005c00886e10bfe3f8c3f9822c83332b3c51f85ff1599065e38291fc82e7152c03187aa82d315242a5847b0ba905568c586cb2319053e12d83a1074a1dc48c59193167a11940cc40c389a6385c274854c803b139c2a3401785e6005c00e814f01863674794819681870074061815505e6005c2ac877282ab0074179877302aa186404f4155803a030e03c80fd01ed007617980c3084200741b0893724a60cc40aa866914da017c0a388f082ab0554061842105e600741b08331002e494c6ce91e323662d04658854882ab030c64f8016803b030c00b8c9f003a09ec06184210d1a0bcc3a3816902aa0e4444f8bcb14da0ea4152820d16be19a20b4c42105e623145a0814914da0cdc152820d16be099a00ec27b018605cc210868d002e0bcc0948747064243b40b48391168205c40a4801c872305541fb416981861084179889f02d22f2a190cd510c52098c5b7427b8186108434682f318be09ec1908db704c62e048488bcb0ef90c8600b80c305e609ec6ce8c5f08421a3464d8b5f182e45c43fa427b802e0bcc13d877306423a8423185468643030c00b82f318be10843468bcb06620d8c3fa427b818605cc21082f321da09ec19b82051ab23d6c0a38171003909ee0618c5f08421a3400b82f302d23cac44f8363191e15220b4c1b505963562054d0970151030e06187fd05e605a43b986231d4215542ab90451c81051641781a88187051407b801709f2051407b816904f60c8c358886b0b26005c1798773018618ac2318f6484f7051407b82f3002e05a43b98619178a03ec3f5416985e62dc48768017028a03dc27c8169002e0bcc0a280f70252030c191803d00ce0c8459f85dd04f50c8606d92550f5109ee0b4814501ee2f14061832304f6495406d832102d2051407b80c3064609ec92a80db07220f6c70540db8c52036a1c8c2f307ba0e44536833687b705a40a280f701860f6c3148c8324aa036a1edc14501ee030c1918067007a1e3c179923f167e2534401827b07560f6c1d483f91f1a364c19d8e490b2d0f6e1798c7c84f7005c17981290f5105a617981b90ee5051600b827b07b60d7420580f1179e05a42cf8657036a33740748f6509020f441d2801d028a05242a4465787b60d7400b859f04f603c46b08169041a020403e8cdd0eb63d922cfc3db06ba2f3c07e851b85e6367464b8ea087b70f6c07e827b05e63674670862911d6005c28d8ce10c520bcc6ce827b19d23d9228dc3db19c2005c1798d9d0b6e0b3a1edcf1104f60f6c3cc803d00ce47d42ee87790b461f946f7878f22ba146a1edc27b00ce1a9443583db02462b44567860f007a288c54d8a8712ee1e643c78c070bae17bc52c8a3f0786071c32d876b0ec621cc47b886108f220b21edc03d00ce168c352886b04f61e3c60383db0a37251449a845718aa1e0a22bd093142d0f6e3528c07007a019c2ee801710d609ec3c787f70cad09ee058888b002d02c63fe80fc802f210445f80f7024a02c4179801715060d746708b5f0e11005e21688bf01ee09ec01e88410162049451d896f002e019c2cf904307b6295419d89e3126624fc5c988991006146c46781c1165e2ad45ae8aae87b722fc13d80b122ba39941ab884105e6301c5f380d50d4a1d4c43b8db7024109ee45f80f7024a) (q (ReplayFast.packedGroup 6 0x15ac8ad40498d521992021d11f0009008e002801119e200140088ba70046136c0088005008646bc0bb869b08d1010e6f784da8063332400240118062001400b801100e60124021803100f2425c26d4079808603dc092807900e700143eb803106ba105c76c8df3010601cc07b40838c8200c46798004808700c400280170022010c07b84f9004a01ce3e9841a8087010c00280730062005c0088799004a001467986a301a5010e0188005002e004434d80430fc21f5c0eb802480872dfc018c0050062006c0218d4707ed010e01880170036020c8b690a7000a30dc1fb811d01c6281a01ec217000900c601e8043000a27e4018832f112a0232018c03d008600144fc8375173a03dc0188017002203f468483671a690236018804300f3005c8b54043800a332488f8043002e004403c821b007a004c2b588ac80f3001466480f7223e038c58b8e6105ee47bc7738519187a008423381731e95010e3248004807b00143ba803d0c9212e201ec005002e00443d68cc9223e086c8ad4031824a03dc00287dd0d7d004e00280170022004c54b812501ee0c8c61b8aa300ce415c018803d2076010c5298079153e1c1401289ed1c0e037a03cc0170022010c0098a97024a03dc0188005009326b40124043800a004c54b8125174e03da018c01309b62254002402381ee049469a4013800a19244b58005002600f454d802319e20da45d38aa30f0203dc3378031153e07f4382832f1472010c3d98947128a23dc23c86f10092019c2d188b1126a004c00b80110de613d41108b8f07de16041bf8e59098101260028369107e033c3c08329199e027a021c0050bb2177421d80668063001401e802319e22e9c07b8aa30fda35ca011c00514a6008c3ee87e100621e0400b80110aea001a018c005085a38aa011c0170022294c002877f06e6001a009c01700221dd43cb879100f10016021853b0026001406a89f8800b010c009853b0092020c033801700221e5c09280f7000a06cc0188023025a00f415387050aba22f2018c043024a03dc1b0853b0092020c01880f3055901e6033801b097101260f480430a7605aa021c0130086012455881e913f1012603c8f4300f202a402180050062004c00b801114ba2a2c07383ad011a289c0c6833d009247245f2849c811b0014435812d0d6101e60548043000a005c01e807923ba023443580fb06c60f6c358408d8062297400b80112196223c00180f709f208b203cc0050062005c00880a703d201e407b87e5238a2dfc4e18003111e1cfa03cc00503d2029c018801300f2028c0468457002600f403385dd04f600f40028013002e004434a8e19189d028e3108b5f23f6127c119832b0aad01e60028031002e01e478982950146116a054c00518e1010e06880a90c8e010c024c12d000a13e492280488087004c0218647015203448bf812d86c2038c58b8e6103ce1dfa068c0a906c200c432380050026005c008803d07b61e4455a8a551506020c3828067197e287c07d8395155d02a6018801700220094323803103320c92021c647000a2a5c02180f7029a00c400b8011248a03ec1d280248087191c0028031002e004427c804301f60e945298a81154628e40cb803c808713e4323800509d6010a053d09700960d8400280310d460a8c05440478982070a021c017002200c4012400580862fa400b801100620094021869f0062001405440438646010c2eb80d080872ed435580d08063010c0ed803111560342018c1db235e04b435481db0046004c053818103b60dbc3838781019a195402682350062011c18e8e2d0b9e05a20edc043025a0db411d81db055a05ac27c8048855b0f6c0b5423b9dc604b20edc12d009608ea0c3c01b00cd04b60218320814f029c4da816a814f26d4021812d09f2029c8b8412d97ce010c09687e5030e0f6c068418780860db4068412d86ae1f54021812d002e1e040c386b103b6074c13e854b0a92116c2778eb284fb0c3c6d341878036005c30d863b237e125c2a3412d802e04b463180cf0036005c867830d07e6367413e8ce5018d04b62fa831d219e122a06fc607153900c6018836b1d49010e0f4812d00860c8c04680a7030e05aa021c12d01be1a6c8d7804302d5070e2d685a10b05037e09683230026037c2de418789f211da06fc1e901bd06062d88d4881bf037c0b5c9f90025037e4088017002204b40b587cf007a13e419180df002601e403385dd030224345c98c4f04f5060661a83050a521d441f890e882d73f84096cc070d461a6c026816b025a11dc214412d9cca4572021c69b0c3208ac3b987bf1c5a0c3c23f8c388027005c0088775150e04b452c8187147e060456981c3159e065c25c8043068e004a0e1c187008603ac0968a59147e2a1c0c08ad305820d1c4bb80170022191c7a1803d0f220ffc5078891111e224c42a887310fe000c4898931226a03dc566869b055a2a6c32e80a700ce01145c58ad1011a041c63f81c309be1e54424412d86ae04b20c0c18701a2005c0088a87030e0c8c07b8181007a0ffc0218a3f068e1a7c73282bd14b2000c4a284350f76176448c85530b1e155221ac69f064603dc00b8011086a21cc4988b75159a070465b4435802e00441ff832301ee0ecc3c58881070a090435d870d15a106065f480d0825b06044f48187147e0604096803d150e) (ReplayFast.packedGroup 6 0x3f94092423b9932046211acdbd097108ce6bc80d4845f370c0ae422d8e5608420b1c0e302c5086e758833f01190866224862f0f65058e1018fef066a1dc4831849f2062058c2ad42178b36019a108c6a117e61dc465a420b81c60d7c19941e98ee21894105862303d1081633c864c835b047406f815d0cfa06b20f7c7910f6d07a6750833680f3395c03c4005800a3b720f3c0051041076e00281ee83af001434441bb800a42ca0dcc0050bd506d600290048367001434341ad800a20620ccc0051f6d065e0028c128303001484c417b800a21420bbc005225105ce00290a282df001479c4033800a00ca0b5c005103d05a6002837882bb0014524414d800a2b520a2c0051315050e0028a90825b00143f34125800a2bca08ec00515f1046e00287e28233001457f410d800a1fa207fc005154903ee0028ab681ef001453140f3800a28b2073c0050d69037e0028aea81ab001457040d3800a2c12068cee70da1033e50384131ff1030e364829b052502f653285a314b102a6764866280e701cc0214035800a00d2053c00515fe29f45718d671495009e0a2810c803724d400d8067238a2e3c538802714b1027e0658dcc8027004c752408d9bd62a1a039c0e30aae39845cd88090be63b2c7934043800a366200fc07308420bcc00d804300fa023419b8205054a082c1d083a918ce051c00f408d80e6038c04680fd0ae1023600280732169010e179801b0842023404f8c7d0085028600290b4813f19a404f8218811b02845cd82f308420cdc1018073169e03f4571808d15d902861798421066e01cc3b981b9041a1964311865f05de2d3c335850b1bbe29bc464407388420bcc05083370152356446282a500e63214106407381420bcc21083370152356446282a504ce018c02f8279014e01cc5a040a785e6108419b80a7045e361c30e860500321cbc5a7850b0ebd02a6179842101420cdc05481b5054a0e5c3344073840623040b880731b020062054c2f308420ea405080a9016f2e6c2aa40a98142051c1798421066e006c040807d0416007c90440a7841a1ca47128699169e1454822866a81431084179801b01420b2c1d040a1800a426c21082f30036027c04082a9054a0a746978f2b01420e8c69280a71d421184071897506f21a9c1cc40a7800a0bcc00d84212136027c1548d2f054a02841d18d250fd10286179909b2036478a04fc66904ce017c5364043a122010a041c0050a61010e1d0883b075100f617384b2802b00545d2801b0f0d00560028765007a019c7d680b70f122bfc02186ff17021cec3998723084a2bb421e8679002a2b8c041802105e61184532809f066e0cc40f6820d06b2193454988f921b5027e01e8fad013e010a041c03d00ce1e247d68043016e2e04212801515c6462c04188e10746028484a87cb02f6331405584430f71020e01e80b723163eb40218b8102de046c01e8fad00861ce405b80670f122e042128083002a2b8c67c8e170c8606b419b40838c52189c08d815480f7462c2f8401580f6029c00a8005007a019c3c48fad00861ccc5768aff0e4610f433c862d0dfe123404140a7807a0bcc05b40a1807a02dc8c58fad00862e04848826301c9027e0748b80802b00f47d68043016e2e0421283390029023600286ff15fe0cc419b83391911020e5c88cde80f700f47d68043212a154a021c03d1f5a02dc03d80430c4e213c3694043808601ec01e80b71f5a462c5bb8b9a8087001403d803d00ce1e240218aff016e3eb40358627014217cc5cd82610daa030c87b406b80d61b4a03dc03d1f5a2d3c05b4079817a02aa039c0050fd21f22024c0050fd237ca021c03d1b6e02da01ec01b09aa010c024910b04c618a4369804300361354024910b2316047c08c803d0c52417468080650032357c6dd4049808600f412f40438036135402484d1008616643c284b916623f147454049803613548c5804903760e8c1d38c8304b60ad40a1817902ea166c7c380aa8093001400d80490f0a3952024c01b00f601cc26a807907aa3a241eb84c90422012203dc073003613541e783d109922d2c024c049221901e6039801b09aa462c2fd807900f602ac3dc838f083e179a03dc01b09aa01cc750807996962384267875680e7006c26a918b00e6133c36683a908aa058c2aa40738b36006c26a918b02c60ea413090a68087006c26a84d10b32010c024c00515fe3f1487b40438c4e464a01ec01b09aa1634021910b0c4e1b4400d84d50086442c313858d023e097400d84d50086442c313858d0232145c01e40438b1a006c67c84d4807b249c277919300c900c6130841d0599008e3c78586802f00144c58a7b15e6042c08384b280272c1c27788751e2e41c47448fb880230fbc4524005806200f40088023159e004c0028017160e3d52002c03d000a00441b487810086018c02f83df092644ac3584017807a00c4002801100462e9c07b804315d20da43c086dd15ce005c0248d850a8a1ac422d82cf00f63ea2024c0050022008c5d380f7006200f40218ae90a92033c0328481195500f6002801100460da44f48e8508ed00c60218031041e191c01e86b120aa0042018c0050022008c1b4803117c62e9c3c08049019a03fc1cd804d046a0f841a14049808600440028a15009222b2018c01302ba0014008836900621dfc021801302ee))))) (q (q (q (ReplayFast.packedGroup 6 0xf406f80050cea3bd45fc8c8b092100f667085130c4a07a4311832906c208c2013c0f7029a03ac1a1812509721e346c9888d17261edc011c5d903ae0d8c2738ef10a9d005e31680a1024a0b6c1cd86e50dc6053400b8023004e01bc06c84b90bba050c20087bb128a22c44a6880311fa251c092878d01e615bc0a180fb024a05141798199042203dc01e83391c7501be0a684b90bba050c20087bb128a22c44a6880311fa251c47b856f01f61e340a2807f01b203cc179821101ee00f419c803302ba08b406f80ff0cea3bd40f6820a807b21cc30480010b4e08e4110883507de00f4037421185e60f6428740d981d6010a01ec03d0edd01be03786c7048e0fbc0e187f90edd009e011862d0142005c2b7814d05b612e42ee8143024a1e3437286e30c12051406c84b70f66251c4a2887311fa1b1c013859d0b4a1ea4602823904460eac07b882910c6093400482e5033e0c04183833d0175009e092878d0bba1ecc4a288b1096e01c40a2857f0b06084429b818b004d084609285dd0f1a236429080fe81b3008c07d80170ade053416d84b90bba050c31680a1024a1b9437186db01b2037c4b2894d100608443c685dd12ca05140c288d9128e23dc12480fe830b062c0c28566849319d42538bf88423050c0a2859d0b4a1ea4602822304120eac07b886d0586100c0c288b5086600cc16240d98c5a028400b856f029a0b6c25c812507361b9437186db0c120ba41c0824901b10596179821081b3050c0a6818b097217743dd89471296253447788dd1006180c06c807504de21b445c852b095212ac021863503820e0c07b83c10396487a06cc14d097217740ab810502ca03642aa83110aad0e0617485dd02860514111820910da0b0c0ab8403030a1cac3dd89471296253447788dd10061414301856b095212ac079863503820e041c1c3d905da3c221c0c14301ee041c0e5866285d317740a181450b3a16943d48c0504120eac16181570806061439587bb020e225a011c62d0142005c2b7814d05b612e42ee8143024a1e341cd86e50dc6051437f8715000a1c5c35c802304920ba42c1859d0b4a1edc3d48c05041225341d581070586200c45a42e9829a177445883ec84930fe4179804304232c5c071866119c1008e09286b905b612e438b80050e2a1bfc31680a1002e15bc0a685dd02861e341cd86e50dc61b6c0a2810100460fe42018bd109460afc07b810710ca06a42d2818b078204bc108857f11962334439880319023c12108c2f3028a0fbc670819b03d219a2011c101029a12e42ee80fb0f6e251c4a2894b129a21cc45888dd1006008c6028d270582033402140238bba050c0a280f7020e169c01182091b260eac3d4856b0b3a1412083c0f7067200cc108815c8047177400085a70412088416183ef116a0ec42bf4017829a0b6c25c814305d20b6c25c814307fe0dec0a685dd0c5a0284092878d0dca1b8c304814510fe22c401181070d820e9c00b859d0af21ea41d58388820f0b6c25c814307fe05342ee8145024a1b8c37280230f76251c47e88b110fe1e3430486c7008e092c2d281c307060e0412480fe804722c443f85dd0f1a1c5438b86bb0d72041c2d2820905860424011876d0719005e2c080171ef90e9e3b6857d0719011e363857f049614d402341078f1a1c5438b86b90b060424083856684931b8c3728221041218241c283870d820924125810909820fbc161846f091e1172188c4a106dd06861ff878d03420ba64a283ca83430b8c43f88b1070a44d40d0824b0a6a130216dc62d073602843e8808901f60a963d182db18d102260a6855d01fd005e2b782e9002d01861cc83a705aa0f5c155808900c20e6c59f86ad07360f6c1194061884e400c03e808105d6061c39d91550ee6189c75087c7066e0a946a786d506d2018427481270f520c440554089884e400c03e80811bbe1cec3ac9155021a02241a884471a6d0f6e36d8ad10ada28a21d3c3a707af2e6c1d4ce6100850e9e16a807301fa205c15590e2874b36ac2918a46865b06bc39e880906590e6e092811d0db603521ccc2d505d60e641cb8bf1035d0e661cc87c10f861d521ccc2d505d60e5e404889b0f9a3e5c418438f8ad211d21bfc60f18e6420a1bec60f0e222e321bccb1b05510446088863c85ab296416a80f6859301cc07e42ab9e4a0aac3a040d781ae0b221bac3531b5100061728000861b127c186406b9b6e01aa156c61d05590dce2b985d486df15cc2fb436d8ae617421b5c57309ad0da62b984d2824f15cc09340678b32019a1b3c59100cd0d8e2ca806686c3442c0334117822e019a1afc4cb00cd0d762e0806686b7171403343578b92019a089c11300cd047e08f80668687170c033433f8b8e019a197c5ed00cd0cae2678066865317a4033432589a2019a191c4c900cd0c863cc80151ae10c763cc80150f390c3e3cc801518a90006000853e861b189c22040378f1a00da182c6f50a190be6473844885ef168c7ca405385c6014a177c35b1fa50b3e3538d86859b1e3c2f242cb805a11c20d3c02b034d0b0603188e8856b104c7c042ad9c5a0df2154c62708e50a9e311903085230d4414842a38c321592100c6210401058e1af8162853b1ca46c8412985f204a213ac2750a650a566bb814c84f7363c0a642799f1215ba131c8390249097e8d5856e84bb) (q (ReplayFast.packedGroup 6 0xfe46708e61162e059484340278aa6155424f80271cad048e5668a9b0d161ddc5ca892102462e4c3db83f902c90cfe2ec83a881830d0c02185490a8e1ea47ea847b0182009c0d64307860e2a1a199c627098d019e1918067048f091c08f87268663153422d80668627116c75486d6862305440a382b70a990a96152894f0b963a94021430795b20ffc53842b780ce0adc1b142a18542468c56842e9803a0172168c7670eda161211ecb3f0ad208f2152c72d00850a862ee82f8853f29c461189f0846f19142a6417585d6074c0ba416f83da05bc33a90a882eb07ec3e28333046e05d4150842a853b02340a142858f1e17745ca422b8456026c2408d27218906f631e86430cde07040de420780ca349c37c854883371b6c09241339cc2375c0998b16803b2ecc1a1819b040e0f9c1e9828b0f6e176400e8366840f2ecc103427f847223420cdc3430f5a066a133c32b06cd00860108081097e099a126c9950aa5092e3b886290c4e220a123c2311b6e0d82118c3250fb108ae30c8cca8453098467542278dd60472112c2d1079e096c8af407b9bea18846db86d106560c94191840d00320f4403d421d864216d41da41e38c421cd40f1420786861ea20f3c0dd007e1552089c11306c5078e19586d081af17842ef87af0f621d448e68227100e035a0eac32306cd05ce1a181728387007c53e41b9a42e339c19840e59f8e338205bd06303ce4852027c04f0047005c06a8023097200d40728043035a02dc07390588363418c7508cc11736156a0a4c64319c2077469387a90626153205bc1b91cc1013e01184b9049e008c25c8017006a0934072804e80f32c1c23f8e2d160e3a942778373229a05240ec8078809f061c06a817d024a1e4c00f804f0d4e416461690631d42330405b404f829a04642d181430ade0ecc0ae81a101ee00cc15d81c1161a03fc02781ad962e47ac73041a18ca6010a0bec7d10549039600b80d50c32008c25c817d01ca1a6474d829d0e5238940d08509188d0686300875f04521622072c17d002e035430c80230972061c041811901ca068432181af20c606c410381e300be0a0c3d4836d0d060cb444d836a8343068431d81ad20c606be1968396835b2c3401a41a181ca18640c3863f190a418c0d8847f08fa078c02f836d16d1039630c869d185a36cc1018b130c7a1cf422f8499035e418c072833682fb008c25c82fd0731008e0118034825724641978630808f080c33340238f5a005c06a81250046011c08c80830dd21b9c0be856f034206b409586a719b200920d6c0df023206b411280f7000625146ad83f91da63b0a0d6c7ad004a1dc41238230825741643d68119029a18f4240812b004a38b482783511b8904ae06f878d028a089416780f70256000c10489451ab63c6c1d741a18d320a7a0bec24b0045013e2b580f2808f008c00b80d5024a1e340a6804707a61d143d487df0b3a349c1a18129023a0e7c2ee80d9247e251c47b81a103ba03fc58685290ad62364079817d01820dc402741a1835a07b4205885c81b318646704047808e008c00b80d50c6e1ea2023c56f0046005c06a8125049a349c11580f7008e037c04d874302b9026e30c869d1af5011e0a683430bba349c135822b01ee16743c681450c1e1c3c626811d0dbe31dc4a2887f116223f402388b30d8212dc0e183a7076e0dda011c017024a093404d80d90342037c0028311128a21fc30780f301aa05ac011856f1d7e3382011c11902861e3406a814507fe07541158d27068603dc13583ad0046001c1c286df03ba090408e82850d4e1d220eac0d5043a15248318b710181068606c80f30136046400b80d50f5a049430c81a10e8a04b434c89710c79068606480f70c32050c0a681450ade0eb40ea859d1a4e0d0c13585dd03421b7c08e869905ba18f20eac0c90f5a1e843d4812d1a463a6c6578548833704b43d0409b802e09340a68125028a020c37486e703aa16743cd85a30b6a0884413884301b214ec092878d01aa03cc32980f704fe037c3078311128e2514439876f000615bc6a983070606070401982f3161a073c0cd80c106c2026a13fc0f30f5a1e6408d85fd0d323a6c8fc827f23b1075609286e70dd2020c0a1801701aa14ec126814501b203cc32980f7032e0c3c49c893310e62e4c174815d0d4e0c4406f86190bfa3a6c167863d03820754095847f060e025430a8220862305ac4b242e982860c3c4998b930f1a00cc15d816b0382259474d80de84230d5c10842db86c202aa126c043002e035417080e321121dca064c80f0191092e66e804284932c34063424786a2043c6c28e7b190e1c02118c3511b8a40042494211867e0192105c67501fd075e0eb814c81130cbc1948018802f022400b41e9868203ca0ebc56101e5005e316839b014203ec6268016838722c447e81c30afa15dc02341c3916221fc1c586c10496070a011c78d0f7a3df44a2853510fe0e1c35e8384802f18b405080fb05b6005c1a18023007b152403f803d0a8d01fe1b391a900cd00f615b8d0312da0d8a011c3430f520eac6028fd5004600f4079406f8c4a188c060403d868618b42a4854708b611ec1b380c10652009c2968b16804f18948c64023828612e4075802707f2100c200802300de251a011c343024a00f406f802312c901be07b833d10e623dc430814501fe) (ReplayFast.packedGroup 6 0x62084c8df045d009e0138109006900b659a852a805700ac155808880573c9407181ed19a2156a014c02d005200ac751895e8213009c134410186921b0a073c6a10eb903963c785e309fa15fa06ec169037103460d281f480ef2c2c4918871052604ec3f780771915026e0e58e9e811b045c1b140478c321a746d98041055e011a037c0e70c79009e013806f02fa023430d8f4301361dca037c06f0972053415280f70286009c0468c410c3604b4068856f05c60eb43c883ff01ba0f2c4a2887f070a090436b86d316661d4c82c863d09020da206ec0d1004e023430d83430f520b7411b40d1804e3c44046c04f00df01bc046409ba0c611fc82c814901cd01be04d807300dd03065868bec8137026c152806f05aa086c01380c101a203743a58b550eee248c438814f05c60eb4405853d038202b40c38f1f161a418c75080ab02e2049c2e690fa81bb0a94037809b018203440138eb50fa231a46358c5d1a4e172c141828101262c343b082df0e622e6c00c91811a55034647382d5030e086c4bb82bd14e22a6c567829515a20eb43bb860f124624a449688b310e221fc72c88f9100614dc405810906fa0dfc1618315033a466c40b8ad281833d0c037409b804e0a9403782d50436026c06887330181034630d8f931a4e034204dc2a5004e01bc06e8fd105aa061c04d8a9f15462a846198fc1125223e412b8ca70b9604a424680431ea234541b58e00813715a404d40dd81b2009a04dc06f054a086c01380d9013603067e882d501a2030407382fa81a3186c3d483ab1faa12042a680ad0379030630d81871a4e172c12d88c71d3a2ccc23f836881370a94013821b00de03645678a9b1fa22b4c3488777125223e4568919b194e07b4246909b0136039c82c842102f5026e84d82571a4e077458681b080df01bc5408e6700df01bc06e80d1013603047238027054a086c072886f12421ddc12f80430cde001c4059059185a070472b90890c7d0396152802701ca17743c78b9307960a8430d82191dce2c5c6e940e584360af45388295075a001c3bb86a7124624844388b930602324c15040c180de037401380d101360a9410d862d06861ea41d58d23018205644918929125a0394438887f11f2200c5548a7f225e3d24577867f10162c6410786a70a8e070460a88e706220adc57b806502020dfc1be826b07160afc0cf8b8682b30d0c3bb80430cde204a072c2a5013601bc1a1802701a21ea46918921172603942ec832f01120be4393861b0da6095410340e586c60d9c0a390be81830a94037802701a20d0c3d48d2301ba1d2c56c8a7111860c1c2a3800702b21ed423f91910c2e235c5b485d9028e0d8a037c0e51afe0a94013821b0136034406080e5047e24845c9878f0bba1edc3d981cf07f21bfc30d806f24761b4c7c98fd507ba0e4c0d7423f8eee010c337823da0b206b20e7c1cf01ca03043ed8262839f039404d8e4e835f2ffc68d86a7047d042e172885881cb026c152821b004e0a543bb8929124223e45c98f11052a2b3c56c8ad112ca31942ec848d01c9026e15280270c3203442fe869920b2042c12f8025013630b41678d2719ad042e013869920b2300a06ec2a505a90346152821b004e18b429d805d025a31043a288e701a20ffc06e82e3075a1d0c08582e9128e25144a6887310fe200c405830304e215b489a83850b4e067c0e78097108a20ac05d410b853e2b4c4028a9a81bb0a9475840d194e229dc53c8a6b0e061a4414283430f41009e085802701ba010c7308b17035a425423380d082131e5c08483fc81bb0374027416580e6013a06ec02700e60a9401380dd02162b6c10d8add102e034c56f8777125223e4653848d162e08ca06ec0dd0119048e17183ef0982217c6b6822081bb0a9401380dd0436042c0398122829f15a4535412385aa239c6828165029e248c4388b85035e0b541d6874f05c6061c29d8871116621ec40583030a6e14d40e283ef063220a4091814f10d202b41d6892b125a23744018b191e0a10c41fd82bf0a4a176c7178602835f205c8834165902e2cfa0a7c7770ad219cc54f41238316256a085cf43004d040e0818f2081bb009c0858c9701ba010c091814f0a5a117c2f988a6829f34542a990951635048e3a28c970a8e33a44eb8d270f3e0aa4211814e8217013c0138fd1008608f43a28c97103a349c2e685cb0f3e096c0a7831308460aa467440dd85e606ba03bc3c10a8101be3db87b307f21bfc42d402780ba009c15280dd00de050c07f80f701aa15bc0a6807706720cec19e815d01e6058c58b80e31cc2037c246851506de0f2c33a860702f2251c67d833480ef0a9407b856f05c6050c1d6814d00862c5c0718e610a2a0dbc0b6903d015a0c0c7a9886e80df0a74152802701ba086c03780770216294c5358007197e0f2c50e894702c630aa085c2a5004e037410d806f0ad201da081c1030ee501be10d878f0bba25dc15e8a87159a29c452c830700de0eb43bb8923124224b443f8b9310060e1c29c8431021615ec14783bb1bc50376013807f868615242a3845b00fd01de5438a7100de103a013c05d004e010c67087fd0c4e06b2037cacd0d162a6a013c04f01821e3c152821b067e010c0918165128e1ffc3bb85690cde2ebc54f802701ba127c250918d06de01bc03b416580860cfc060878f0f6e))) (q (ReplayFast.packedGroup 6 0x74553400d801a023c3759120801b007403d8afd1606067c00e807b15fa2c0c006912f025a036a03dc01d002a01ec006819d014a2bec54783c315a606cc5dd859d096a29e407e8df5022d03b60f18da081bb00746ef40a5814a003404786a101fa010c0f382010111029603d80a515be007457180db8236029a052c01d00f6067401380db186a2bec5238a8f0eee072c49188ed126a21c405240db803a01ec08d808f014f03f431087210da61b442838c7b0eb9026600e8a0080f701ec047802f01f900a63508028811f00748bb407b803a003403d8ae315be00940968a7280f7007400a800d033a191c0478c3515f6261c8c28a4715a61ddc0e589231252248449a880117261b8437b86f506420a3457881a9120e0e7414985df0f661bfc03d408f804a003409f80fd011e097a022c01d131e10b4085886919ba28bc0228dc104e603b2006c00d02c6010a014c2d71bfa03f2006c19d001a2b940c9801d15be2b8c07e87210c4229044bd80270eee01b449187ff14e624d403586d100522a2418784af0b3a0fe417987b908b6153a014c01d002a2b8c07e862115be1c84520806d14e601ac56685a3033500360ce8027001a08d400e8b03149a2034491893511da21c40e58029014a2a52014c015003a2c0c526880d12461b8457b862115fa1c8436884b1126a1bd437b89930d66088c43689291002072c29d842d01da2aa400a880d124623b449a86f50dee1acc11c8835044222c4438806d039634e4022810b0002054c18083ef0f360582006c19d004e14ec0d880990326005437a86f70c8e1ddc4918921125a1ffc476893510e222c40018b9310061acc0148223041206a4436883d105e00341e184af061e0b341fc84010b460b0c27985e3172a13fc0538a351e0a0bcc0c880eb01b9029e00a81cb19020c04362876d0b0d003600a86f70dea1ddc49189350d660884450822310da21344908b931252200443888ed001a28da04cc01d002a06c40ce80270a76263c57d823b1496467c5498777014e248c4948921125624b41bd88ed10e222c44008b9311ba200c166809701b606e404c818b027a17740d24097802a015c27084e309ba18d475187690c1a182c0b085851066025c17840db803a2a4c525823b04d61b9476481c903d62bd41fc81ed01b6188439089991ac605ea04cc01d002a1ddc4908b93059a24b44018923116221c4476898f035e06e41e089db19020c0431a8099025e04d43b682e505a210c42c084510802178c2d441b9803a0054166898f0a2206a42518901006d06be00e898f027a06ba0d8c193002a10b40ce8647004e14ec3bb892312522484476893510e220045c98029027e1acc37086f70dea000c1118221109a21b4444890b1142003451f85dd17660e745ec400d83960a34163821f03ee0034000860d1b820bd209fc01d004a29f466e90e2827b04f409f8308835f09fc2df41a5853615a431c419d803a296c53286eb003a2984532819d033f402c07e419d9f0a00740588a64833736bc6064173844e03520b8c01503fd05a600a828880ff0d6403f415999ba03ca0a7c42f181904ee5118cdd14e101fe03f804b040608b420a8bbc825b023c07e40e199ba15ba05cc015078e16e405c818e8193005438d8296814300541e38bbb027a14f2048c01d21e9023e390807a81170074050407f85ae1a846244069803a365200ac01d002900f634780fe804f09a401a401d803a00f45bc8026807b00740138d8d004e00746268817007a01fc7c2908b000e45ca01ec02700d2007600e804f01c200f4013808b03c207641a882eb07c6186c3d483e9042233840a7403d803a013c047807f004e022c1f1803d0122042426d408f803a035408e80c9033501fe013807f189a01fc013826900d101fe00e804f004e01fc04740e1803a013c064c12d011f00d400ec01d004e31bc134403d86a20bac070808e803b391c00e8043007a032413441038ce209a201ec26902760d0c00e810302e600f2081c343004e040c3d483e709020c8c4c0413b84d204ec0218169025a05c4013802502b205f67218ee082e3308c52c865d02e2390c6694159874a0564142416980860074081825302e2251c47b817d02d205c44a388f70ad22a840b18a9f1fda2c5a0b4c169004d05f65688a9b0d22058c58b8fed159d05c63c782b882d308ac16941598e06098a0a7c02707c6186c3d48fa907d613a41b641499c3a1fba081c0270456096200ec13b004e00741f181030085042615584cd1e4903860708c5b19ed040e396826881230964013408f86a20bac0708c5b011e485c04840e18c42211c599401d821239a408480e1003a040c3c8802502c646642b48395153d040e07081031dd904260708b3e8207040c00e40e184d2038400e410399ba009a00ec4db0466007459f856d0f4d0076013801d021201fe12c802f004d00760a78149003a00946e9401d829e2c2c4908b93003a0fe40a48685004e09640138ed702061bfc142807e82071884081414f82920a2c0138977144629c452c8025068a2c2c491887118ae053c0178ace829f2c2c4908b93125223e434286ef0c0e2e5c28086ed06ed05260a486db04c50526179802708160f4c6ba8fda82773ad4569412d81c2010a06bc52901ad04a685c826881c3038401341178112045a093c325042d045e1338363023e) (q (ReplayFast.packedGroup 6 0x1404064915b004e14ec7bd800f23062e542f0826d050a2bec10290d1041e0524078400f803a034c3bb892300061bac8b38cdd1cc500260068fc9003a003c00680270ce61ddc49188ed126a221c0048b0314ce2b6454a8003061e365453f859d0b46091c1b18089003a248c58180030bf629fa004c01d002a19cc3bb8921172624a447c800914ca296452886f70d92193c0b44009803a1d2c0168ad71526002400a86730eee24845c9892911f2032430385010d920a4c43282c311760afc4968803124621c4476805500ae0f040c58f0503962f6c18086fb0216113c6324009802a19cc3bb8921172624a447c80c90c0e140436482c3104a24b4401892310e214ec00481cd077e0b9c1218ef880130054339877712422e4c49488f90192181c28086c90586209449188710a7615b4018800901762562018c01d002a28bc339877712422e4c49488f90192181c28082c3104a0afc49589230a7600c43b68d5302a6261414c4031802a082445982e702160b2c58b84dd091a2052016c74b006214ec0164031802a19cc3bb892310e224d419083c7150e2eec05481cb027900b633987770dee24845c9892911f21ffc0b4802d150e100c293402d802a007433987771246181c47686f70dea016c457822310c608844138921172624a447c81690352000c0648501116221c42f086c9172a1edc4b28a8d14d21bfc1fc815f04a248ec179802d017a064451b824700620e8c46d8391022d00b600a801d000629a417988b302c2042c123844d0f7203ba007c00d004e003c04a802d008a2b6433986f50eee248c49a8321000629fc47686f7110e24a447c880100d203a409b8a4d08160bcc04d8c4315ee07b4389908c826f181c0e5897881d300743398777124624d437b83210dea088c43182210352000c6ca80150c0e19cc3bb89231166209c53f892110e223b429d86b704a202f4526809b881623040748727026d01a620582e10ce61ddc49188ed110e24a447c88010c0e088411182090216242c22688a3149a01a40e58979089a19cc3bb892911f2026c16184951a3e2fe40f686ff066e36dc750409b8d6e1d2c0ab80710e4e1c7c6db81db1d423232022c0150ce61ddc49180030c0e23b449a86f7001a221c4908b93125223e44588871004e14ec37a85011dfa026c19081690442088c02d823903521784413884b10c622bc5ca87b712ca094437f83f902be056c05e817b0322011407e4191802a14d42d184bd0b05011600a86730eee24845c987b707f214ec70e824700ce07d41e88d1f074611643b88045106d05ee53b817b146902f63b68153017a354a0bdc01506b2150c22684bd0462168c2c1415b802a19cc3bb800d124623b44438607126a1bdc0018921172624a447c809b064205a42f0842d1166058400a82e1004e1edc1fc815b01fa091c033906082c300542d1832682b70b8471e8dd2813700543398777125223e44908b931dfa248c37a80030c0e23b437b88710dc229c4568809b014222cc0b482230352055c431872704a204ec20580bd147e04de1ac80310a8604c61bc8018817b072c0d58bdb1e5e114c16c409b802a19cc3bb8923000629c449a86f712422e4c49488f91002026c1e386b31776091c2ce85fb022d026e0018a7108160b8477e86f50ce610b43a581690442088c0ab810b10da1c9c22682c71b6e3a844608337013628fa016c015001e025433986070eee248c4768935001a221c49588dd12422e4c49488f9116210b43a58a6714b21bd4280815b017a13d42da8a4f0dc203f43ce83ab026204dc0168247181900b600a85b50bba14d42c18603097a15a4016415b802a296453380950ce600343bb892311da221c49089350c0e003c21688b305c202f427a85b5149e03f43ce83ab110a04d612383a30d9e1034044832b042d02f600a8a5914ce19cc3bb86f712422e4c49488f902d217845098b95149e45a400a801d0dea19cc1e48bbb0b3a02f406dc117048e17ea04ac00f001a04d40068a5d159e000c53a8cdd1e19011600a8b9524761bfc04a83250db2085c1308088801f0074006802714ca2c0c00780db003a011457640db803a29f400e801515da19cc3bb89211726181c49488f90a02032456b8a1304da248c078820f11fa1d2c29d813f0d6e036c70e8299091a2c5c87140db8a6a036a09fc01d002a2bb428082bf109609bc4578af522261f6c0d18c6081e3007457686730eee248c3038de314fa01161ac840b0a863d7c0788bcf03da03a484680190dfe0de4889400f802a0074581800d15da19cc3bb892911f224845c980c90c0e14044008923116221c44768ad714ca263c216874b004e14ec525919f004a434468e84e104ee01140078097848e314c033c35d00cd003e00e8015131e10b4270827705ce1db42ee8bb30872114404b800e827300741648aec81530054339877712422e4c49488f901921bd437b892d100604e40ad840313620c2c0544139802a19cc3038501019205a403a83c510da04e45dd413592463092096c0150dee19cc30385010dea15441bb8dd481b7007400a887111da181c339898f04de0afc482810b116607341f781c503a102761f78868808b007457a8aed0dc62f6c4c7880111f202742278045001d025e00e8a7d085a263c022809704ed029600e80a515e900367a1800c814b248444e81c280f7) (ReplayFast.packedGroup 6 0x942b78115009d025e0a684b9012e050c033856f016a013c028c6a719da4164240805080cf02a4001894500cd025e25c8097029a15bc046c04f00f31a9c30d8ced185a41642408079059e17642ee835b0119002e00881410296002c577805715b2299c54a8a4d225e0f0c34081310b4602da005c141004a052c0058011024e2b3c52c805b12ee2a1c51f810112421ffc5c9815305e602dc3b18c1715a1049e0a080250296002c00880c5016a24845c98127016e24845c985dd0ff603a205bc2f319c2426c30e8ed3016e0b6a093c5f90dfe03a406985d90bba0fe4123812702a9002e008862d0e96293c01691c514d2258c53a8a71146a1a040808131124624a449085b50b6621c447c8b9302a6157c53b800b0c3632445e6414b9c8e0504012842d04be04540ab8acf052a2b4451f87771252248447c8b930295055e062842d04be04544908b93125223e41318569045e052c54f41159e220042062c7770ad208bc3408a9e80a3462c353861b00a20b3c6168727022a03142e9414180221a9c073c23d0085036e2b6809481a30d6c1ae8064812f102c1ac86a720b2150a00ac40b194500460008165001f000408b800f002202d400080a9097203dc06a8027002a025c4a2800301b5025e013800101aa12e400880b5001e00540a184b9029a02d407340158e9602a40cb8143029a03dc0a2853b01be19dc00a8947128a2534439893510061bdc37a8321012e08e4319886710520c041848f0505ce090a00ac143029a037c054819701ee019c2b780a9028a0054027400f802202d4000814d01ee003c068894502810346054800302d215bc0688124828300040a68011016a003c0a184b901cf03dc03380db8ade013c068c7210c4237d436880510a0e039a033c0a900060ffc30b888f1e0605aa007c0010972035401380df001e013c0548197028603dc0338945126a0c3c2ce85a301b5019e0a184b90152051400ac0150bb21774033824706c6085c1ad8325065601948c5819911b5005637a86f702ae057c91080e9002a061416186ff0352025c10e893f0a3a200c15940978dee1bd41908208807b01fc012400f81521b8400740298dc20492008c00101520354113800101aa004410580df01aa02a401e802902b901e60548003128a07bc1fc88a280e30bcc46082b519cd01ae03881830c3e180a008c001009e000401380d50022037c25c814d01ee01e404b85dd029a02a42d187210c420354014806b0da2057425881cb181a0eac0a0831d0eda24cc44c80d080f30004054856f004e035400880df0052009200ec01d00f1030e00e8372802b0054061401f803a007a024c01d009105ee00a84fa829700540a54169803a06ea0b3c015172d058600a82b082bf005478d415b802a338a0acc015038d055e00a86c882a700545844149803a48620a0c015057504f600a89f4827300740da4137803a07f2098c015177504be00a818e8247007489d411b803a456a08cc01d1ed9045e00e8180821b00748ef410b802a2e52082c01d219d03c600e83f481df00545ea40e9802a1eca069c0150f69034600a857e817b007457a40bb802a1eda05ac01d023502a600e8118813b0074549409b803a043204ac01d145d01de00e8ab880eb007457d4069803a2bb202dc01d15ad015e00e8b0280ab00741f94045803a2b8a018c01d149500b600e8a7c8023013c25c814d01ee1adc0078097002a00740a684b90bba0dec35b8607085a04640a28011127224cc49f88f71726140406487b7005a102400e8119078e168c0bf8105028202d40ac402d802a17745c987b711321bd437b85a300b6002445782c302be06441934011802a007408c814d0b46191c3ce83ab08160bcc66e8c0d1aa20e840b38261095a083419b90391d421c9c098400f803a005430380f7023205142b7800311ea251428080c9142601d41618863002a0ee417186f700120c842da8933031e0aec43e812f21a5002637b844480034484006800902720074004800f01ba0004086875880030074007802d15ae003400482d5004e007400a853b030e037435b86730eee248c4768afb0dde221c43f88710c0e00c402b801114fa0b8c62b88b31cb2000409140118ce61ddc49488f9002100c600e86730eee248c4768afb110e24a447c81870a76037435b80310dda0054339877712460b8c72c8607116623b4377887f0442048c45081c5071e18d2018c01d14fa004620c8673002210fc28d8bce805b003c00480fd164600540c386730eee248c49a892911f2168c37584890f3a0eac008c2f310a61bfc5c088231de9003e00e800900e61d2c303867305aa061c0068777124624a449688ed10e223e4401888701fa2b5c57a80a50dca1db40078a9300220f040c5837f060210dc0e581c5013a0b12008c01d030e19cc3bb860700e602944918af50dca21c40e1880b038a0042007c24f0013007400680091bca005400e800d0012034c3bb892311da221c496880312422e4c49488f91ef6456c02e86070a02032400784ed0d920a4c15f884b005a460c57d8b95040a15042ec8077078239840688e33115900b649a86f706421542007c01d002a002402e800d01a61ddc4908b93125223e406486070a023dec8ad842d001e460c5ca87b50bc200b41bd8408805b005400e800d0012034c3bb892911f224845c9805d0c0e)))) (q (q (ReplayFast.packedGroup 6 0x4400c86930d22338454b801b1a16293200dc00b02c640fa00cc00f006d0046007800b001a0f0c003821b000218643bb81311246000c670810c801f061c003821b0002002c002800f074a121c0208047063e2d7a007c00b000e086c00080d90a76061c00683c3000a1ddc0988923124224b43ff893510e2000c5c98803115229e453f86f10de61b74257813d02e246840368b5f069a0b84050400d800e0014547800d0d222a02006c00704361ddc491800314d2002c3fe8005000e44e2005c00d000a047405480070016026c3ac8018801b023c005800705aa086c0008033001a00f4006800b05aa003c003821b000200cc7e0801b12450036005800705aa086c0008033000a29e400189230019003e0058005000e0b5404e821b151e2a2c58a8923000629a4028801e801b0b4c3bb400b800a01740058117029a001c0a180f7000a019c039856e8017002c021400780223d0c006807f0022003c01c815d005e001a008c07f001e008419c800d000a01bc07d807700221314012802280ef00340eb406f80fe008400680a9000a047436e81250c36305c831847f00de0044021406f800a01ba010c00d01be001408b8005001a047425c8705029a03dc054842d00ee15bc0018743121e251407f80e901a619ec06b400f80423d0c0074025882e004482d8e3d036e34da010c00d00fa023426d8025001e008403f4025801e061c006808d01f614bc054814d0b46001406f811d01ee15bc1718215004a259c05c80b30c2202440ae86f1034d0246006814501be184c308831b108a083c13a408d80fe02340068005023a02a400c800f0042010a046c00d015200140078187029a168c07b856f042a070403f811d0dba0304092407f801a02a4002817280fb001401140198dba0492007c005001a003c00c807980e605da00cc00f0072006203bc005001a01ce0548f11010500be66e8176804b0b8c1dc812e8033010c00684b9000a047406f870501ee02a407580190ade000c4a2816b01d1006600680a9000a047400786dd1e220492006c0191e86010c006802519ba097a006c0050032003419c802f090e0372036c6f3064203bc40d400d803200e400640538e16206a028cf11000100f653a800312462d543bb4037800a03d2019cf11003d00660218019011d008630d822908222e6c3e68f611701006600c800505aa33740108a7104f601b451f4021803200cc00282d5030e168c721802080670064012817d00320094075813b19ba001402e8019004a10b48f38cdb146a19f4382816702160fe45a285e11e460a1c20440218ad20b4c37e8a6a8033002c008c41720a2228a005c08f000a002c8fa80050ad23fec131400b800a2c5c18681ac800f237c0f480f6800b001400580070436041c390804e800f001c0b280070016001403f822f01ee0d04079803d01c1001e002800b00fe390c16a40058016001403980070436013a003c24f000b002c00880f700ee001c0798341067a05740a180050042013a002c0110972053403b80070032177405485a301ee002c079833d02860d040ae8279077204e4002856100f203ea00cc00b067203dc079834102ba0cf40a182d70d4e0534054803704f2023407d85af00a60704057400780ee00440a680df097203dc054800b0032001c0198143016a057417b804f0ade014401a400781d60534054842d19ba15bc0038e6d0006083c2028407128a0d3c0af829310f1006600c803480ef004407b800b004e035402184b9067203ac0718e61162e05ac28a801906de01f40b6817901f2375c71d83351bee376406582f3036e083c07f8ee7018605bc0318fa9024900667308b170a2a12e4075816b01520ce404480190066050c0ae8f5f0a5a151c2b7859d183500660718cdd019e15ba008c01100321aba01dc1fb0e3900660088018806f102c093401980160d14511856914390046134800b04360ce40718e6119ba04cc58b851518b638ec831809f00220224177801901860b5c07887368023086c50380cf1c86293a005c01102ca002a008c043002200ec00540118086002c04882d500e6061c00f80e3002200dc04e80bd00d200b401883ad0c1e0b8c3408101014a14f429780ad012e01da01bc011001601cc00f801b12461ddc01b80c5159d00460498010812f37340d640938d4e039c1344091849e002a038ccdd09b500fe0488076806f1a0433f8a388017002c01a8097001709a4038809300b6296401f8a8707862b644bb800b00222a6c04c8a3f016e1a5c7258ad1026224840ac85ab172600dc2dd40998022002c038803f016a044c01f809315b2016c52c8a71060e000c4a2833f0175024e1348d7f0132004400585fd00e200fc05a86990c3230a404983e50b46177405a86990c320444089c6990bfa1864614805106d61a0c6014111a38a162c37f8bf280e300440058111004a01c412f411184d2002c00885fd0c320b3c1ad8699185238e40448113003100fe01f826880e31a6430c812b180500fe008800b007e009403840b78e1a247474d40718d32010c12f8971022100fe134801100161a6430c85fd059e010c1268371032a032c01f80f88017002c05b80348043089430d840b00e204544518b3300420f42093c8c100e204544518ed307a20d7c24d847d08d504562058cdd029d02de134800b8016025e00880f7012e) (q (ReplayFast.packedGroup 5 0x47cc0a88055050200ec60b825d006600e436e81be807300048a391f302a23a3c08284830ca100ce12480008007000c01c402b800e00dc005809d06960252003c02b000e02fc000402b806e002c019803d0056158c0fc8349147100f6000803300160bac19c8084806709a40008033006f00dc021403980c2001a01bc00117fa001a015c02b1505001e13480430002001c0058339009a033428f4007808600040818007023615a409b40218002405c808802105fe1152015c3491475001e01580070002002c12282ab0e82348473040078056002c003809d069609a4000809500670bac009400784d20004015810f000d004e009800080633af47d2402581020ca4195802504cd00be00081f31d4a13bc583402d8002339c148402b8002010c0718c211cc214542ab402582320992010c00106a6080c8088163054e012c0ba8ea08017023c00580210047321c000402181fa028c005c08f00860004010800b030e007413440218592002e13480010342002a00fc61b0031006e00082ad00333364000400b84d2002c0348057008a016c30386730eee24a449088f91726032400c800f01b5006602b802d0eee24845c98a13125223e449188fd041e04fc00280010eee24845c9805705d607cc15a8011050a2ecc37f83f90666228a008c35d01120752005c00b0086003e00081090975003600082eb1e52367406391228017002c2168006801700045e18777125223e41a982eb001a097c00583ab23ae0c5c07e800103a609f2006c001001a3624545802b1511003600082eb03e60ad41ae808903aa03f2005c777026224a449085a30b5623e45c98acf12ee2b640968acc800f03f4002c00106a60bac6ce87731e5216dc1258ea106ea02ac0a3805480070bf4000c001000612e47a1800a8007000c3d68005000201e400080f70152002c6d98041001a1bfc1fc856f010e034a001c005022e000616a8003000e086c000800500ea01ec348877712422e4c49489130016003c7a18056801f002c03d800500ea001c04e87ad001e3c4400680bd006205245fd805a801f001c04e800b005a048c33689f0801b36cc5898c450081000e003821b0002002c002800d0022000c4918777074a1a44020832d1551000e00280030dba003c0198f112259003e0058007000a29fc53b832d00910036003821b0002002c0078005002200341d286911b662c4c02086ff07f23114605808714d5003600683c3000e086c3bb81311246248449685ab10e22e4c40186f3115205c409e80528023002c0028011074a058c7314011800a001c10d800f001a0f0c09885a315a5003e0c3800b000e086c0008619001e) (ReplayFast.packedGroup 4 0x13a001c053007a102c606842f00050036005801b001a03f40258047002201a40168c5b00c2136402b401b800200340458047056a00b4008c72500490036008800101aa006c006812480371b8400540118002002c02380d500b60ad40088028802b00040a2400b800202a2004c009058500060008042800700f400a884700d9000600d8003000200fa001c00300ba019c020802b1dd60132000c2690016000400e400b800602c4005401d8092000c00e803706ba0d6c028803b00c9007601980030092002c02a811f0039015602a80d10661007607680dc801709a40058003008a004c0074001803a0002036cd57000101a6610800080cf1cb400040618522000202fc2a30001017625d800080b707cc00040578242000202ac2c10001014e85c800080a3362c000404d9e4a0002025c351000101260668000808f0bac000404585da0002020c3d5000100f61e6800080770784000403986ca0002019c01b007200fc0008033019a013400083550a3d00e613480330072000406680030a922c1c27780c31b16121402f81e4807309a40008003019a00dc000835b06ba03f40328247058100de7528000806709a4015c0010006002c1768012801700040948002800f00041e682ed0269000e000800b067200dc003824505d600ac00181df228e))) (q (ReplayFast.packedGroup 3 0x57437b815b001e03cc10990e5031a0d1c4478161126a138c2724003800e000c0384007804e001c3a5800d0002057425c814d01be002400780f280130004005801501aa19dc2b785dd0b46181c00b80e90b161bdc37a8947128a0eac1de88ef11ee22c4036822103e211e432581c107de03945ed84a50011005e000800b0ade17742d187190e3615ac004c0010016005406a86f70dea005c4a2894b126a237427a806b0011005e00580150dea1bdc50980bb02f60c141bb893d03120162006c00101aa00340008016801b011c02d806300720b5c01782b5005a1c9426186d51c1200c2003c00b001a001c07e40118002) (q (ReplayFast.packedGroup 2 0x140048002800b002c0018005000e02d40534007800a000c025805f00310016002800680131ff402740078042000a002c0010006409c027400380020594000804f003e010c0008003001e00d2001c001000a011400180130069001600080150016000c0a1856f002212e41ff83b301be03540a68035000a) (ReplayFast.packedGroup 0 0xc00580010106000c000801f022d000e00080350006008c00081650002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464131 : (runProg 6 (evenMask 217) (s2464131,get4 s2464131 0) p2464131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h91 h100 h105 h107 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464131 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z4004,Z931,Z931⟩,Z1543,(R u44 Z2448 44)⟩,⟨⟨(R u71 Z313 71),Z3593,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),(R Z4090 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,Z2656⟩,⟨⟨Z580,Z3811,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4166,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1976 7),Z2807⟩,⟨⟨Z745,Z3928,Z745,Z745⟩,Z1436,Z2299,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,Z4023,Z974,Z974⟩,(R u91 Z1573 91),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z399 65),Z3635,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),(R Z4108 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 Z1789 107),Z2680⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,(R u91 Z1350 91),Z2016,Z2833⟩,⟨⟨(R u1 Z802 1),Z3946,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1476 u125 125),Z2331,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3477,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4041,Z1004,Z1004⟩,Z1628,(R Z2591 u122 122)⟩,⟨⟨Z451,Z3710,Z451,Z451⟩,⟨Z1181,Z4134,Z1181,Z1181⟩,Z1880,(R u54 Z2710 54)⟩,⟨⟨Z656,Z3880,Z656,Z656⟩,Z1389,(R u44 Z2130 44),Z2853⟩,⟨⟨Z845,Z3967,Z845,Z845⟩,Z1493,Z2360,Z3246⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3522,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4059,Z1045,Z1045⟩,(R u65 Z1673 65),Z2636⟩,⟨⟨(R u107 Z507 107),Z3764,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1216,Z4150,Z1216,Z1216⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2758 54)⟩,⟨⟨(R u7 Z701 7),Z3908,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1410 91),(R u44 Z2236 44),(R Z2909 u118 118)⟩,⟨⟨Z889,Z3983,Z889,Z889⟩,Z1519,Z2392,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z939 91),Z4009,(R u91 Z939 91),(R u91 Z939 91)⟩,(R Z1555 u27 27),(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3611,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1113 7),Z4095,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1744,Z2660⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,(R Z1295 u58 58),(R u71 Z1991 71),Z2813⟩,⟨⟨Z752,Z3932,Z752,Z752⟩,Z1452,Z2304,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3417,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,Z4027,Z978,Z978⟩,(R u91 Z1579 91),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z411 65),Z3654,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),(R Z4112 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1810 44),Z2688⟩,⟨⟨(R Z631 u69 69),Z3862,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1360 91),Z2028,Z2837⟩,⟨⟨(R u1 Z811 1),Z3952,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),Z2337,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨Z188,Z3500,Z188,Z188⟩,⟨Z1019,Z4045,Z1019,Z1019⟩,Z1637,Z2607⟩,⟨⟨Z459,Z3735,Z459,Z459⟩,⟨Z1189,Z4138,Z1189,Z1189⟩,Z1886,Z2738⟩,⟨⟨(R u70 Z668 70),Z3884,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1393,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2857⟩,⟨⟨Z858,Z3971,Z858,Z858⟩,Z1502,Z2365,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3547,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z4077,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1685 65),(R Z2644 u123 123)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3774,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨(R u57 Z1234 57),Z4154,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),(R u54 Z2762 54)⟩,⟨⟨(R u71 Z717 71),Z3914,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,(R u44 Z2240 44),(R u57 Z2926 57)⟩,⟨⟨Z896,Z3990,Z896,Z896⟩,Z1525,(R u107 Z2419 107),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z4013,Z952,Z952⟩,Z1564,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3616,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1122 7),Z4099,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1749,Z2664⟩,⟨⟨Z609,Z3828,Z609,Z609⟩,Z1307,(R u71 Z1999 71),Z2818⟩,⟨⟨Z761,Z3936,Z761,Z761⟩,Z1457,(R (R Z2323 u105 105) u125 125),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z987,Z4031,Z987,Z987⟩,(R Z1610 u64 64),(R u54 Z2548 54)⟩,⟨⟨Z427,Z3684,Z427,Z427⟩,⟨Z1158,Z4117,Z1158,Z1158⟩,Z1852,(R Z2696 u100 100)⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2072 57),Z2841⟩,⟨⟨(R u65 Z826 65),(R Z3956 u100 100),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1484,Z2342,Z3231⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3508,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1028 u5 5),Z4050,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1647 1),(R Z2619 u59 59)⟩,⟨⟨Z468,Z3746,Z468,Z468⟩,⟨Z1200,(R Z4142 u112 112),Z1200,Z1200⟩,Z1895,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1402 91),(R u107 Z2214 107),(R Z2884 u64 64)⟩,⟨⟨Z872,Z3975,Z872,Z872⟩,Z1510,(R Z2377 u112 112),Z3292⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3564,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),(R Z4082 u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1699,Z2648⟩,⟨⟨Z548,Z3780,Z548,Z548⟩,⟨(R u121 Z1252 121),Z4158,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1952 u118 118),(R u54 Z2767 54)⟩,⟨⟨(R u71 Z726 71),Z3918,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1418,(R u44 (R Z2247 u43 43) 44),(R u121 Z2943 121)⟩,⟨⟨Z905,Z3994,Z905,Z905⟩,Z1530,Z2424,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z964,Z4018,Z964,Z964⟩,Z1569,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z376 1),Z3620,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),(R Z4104 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1770 u43 43),Z2674⟩,⟨⟨Z616,Z3833,Z616,Z616⟩,(R Z1319 u122 122),(R u71 Z2004 71),Z2823⟩,⟨⟨(R Z789 u112 112),Z3940,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1465,(R (R Z2327 u105 105) u125 125),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3467,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,(R Z4036 u100 100),Z999,Z999⟩,Z1615,Z2571⟩,⟨⟨Z440,Z3696,Z440,Z440⟩,⟨Z1172,Z4121,Z1172,Z1172⟩,Z1869,(R u54 Z2703 54)⟩,⟨⟨(R u6 Z648 6),Z3876,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R Z2086 u43 43),Z2846⟩,⟨⟨(R u65 Z834 65),(R Z3963 u112 112),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1488,Z2348,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3515,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1037,(R Z4055 u112 112),Z1037,Z1037⟩,(R u1 Z1655 1),Z2624⟩,⟨⟨Z474,Z3758,Z474,Z474⟩,⟨Z1210,(R Z4146 u112 112),Z1210,Z1210⟩,Z1905,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1406 91),(R (R (R u107 Z2221 107) u108 108) u123 123),Z2903⟩,⟨⟨Z880,Z3979,Z880,Z880⟩,Z1514,Z2382,Z3299⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3581,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),Z4086,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1718,Z2652⟩,⟨⟨(R Z576 u108 108),Z3789,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1260 121),Z4162,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1967 7),(R u54 Z2776 54)⟩,⟨⟨(R u71 Z732 71),(R Z3924 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1427,Z2285,Z3096⟩,⟨⟨Z925,(R Z4000 u112 112),Z925,Z925⟩,Z1534,(R u44 Z2436 44),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z933 91),Z4005,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1544,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3596,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4091,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1741 u100 100),Z2657⟩,⟨⟨Z583,Z3816,Z583,Z583⟩,⟨(R Z1292 u58 58),Z4167,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1978 7),Z2808⟩,⟨⟨Z746,Z3929,Z746,Z746⟩,Z1445,Z2300,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z975,(R Z4024 u112 112),Z975,Z975⟩,Z1575,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z402 65),Z3641,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1146 71),(R Z4109 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1795 u100 100),Z2682⟩,⟨⟨(R Z627 u69 69),Z3859,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1351 91),Z2017,Z2834⟩,⟨⟨(R u1 Z804 1),Z3947,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1477 u125 125),Z2332,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3491,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,Z4042,Z1009,Z1009⟩,Z1629,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z453,Z3725,Z453,Z453⟩,⟨Z1184,Z4135,Z1184,Z1184⟩,Z1881,Z2712⟩,⟨⟨(R u70 Z661 70),Z3881,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R Z2142 u58 58),Z2854⟩,⟨⟨Z847,Z3968,Z847,Z847⟩,Z1494,Z2361,Z3247⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3524,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4060,Z1048,Z1048⟩,(R u65 Z1676 65),Z2639⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3769,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨(R u57 Z1223 57),Z4151,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2759 54)⟩,⟨⟨(R u7 Z706 7),Z3911,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1411 91),(R u44 Z2237 44),(R Z2911 u118 118)⟩,⟨⟨Z892,Z3984,Z892,Z892⟩,Z1520,Z2396,(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z942 91),Z4010,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1561 91),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1116 7),Z4096,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1745 u100 100),Z2661⟩,⟨⟨Z599,Z3824,Z599,Z599⟩,Z1297,(R u71 Z1993 71),Z2814⟩,⟨⟨Z755,Z3933,Z755,Z755⟩,Z1453,Z2306,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3418,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z979,Z4028,Z979,Z979⟩,Z1584,Z2537⟩,⟨⟨(R Z417 u105 105),Z3661,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1153 71),Z4114,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1816 44),Z2691⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,(R u91 Z1362 91),Z2034,Z2838⟩,⟨⟨Z814,Z3953,Z814,Z814⟩,Z1481,Z2339,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3501,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1022,Z4046,Z1022,Z1022⟩,Z1638,(R Z2615 u59 59)⟩,⟨⟨Z460,Z3737,Z460,Z460⟩,⟨Z1191,Z4139,Z1191,Z1191⟩,Z1889,Z2739⟩,⟨⟨(R u70 Z670 70),Z3885,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1394,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2859⟩,⟨⟨Z860,Z3972,Z860,Z860⟩,Z1505,Z2372,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3548,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,(R Z4078 u100 100),Z1057,Z1057⟩,(R Z1687 u105 105),(R Z2645 u123 123)⟩,⟨⟨Z527,Z3775,Z527,Z527⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4155,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1944 70),(R u54 Z2764 54)⟩,⟨⟨(R u71 Z720 71),(R Z3915 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,(R u44 Z2241 44),(R u57 Z2927 57)⟩,⟨⟨Z897,(R Z3991 u100 100),Z897,Z897⟩,Z1526,(R u107 Z2420 107),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,Z4014,Z953,Z953⟩,(R u91 Z1565 91),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3617,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1124 7),Z4100,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1752,Z2665⟩,⟨⟨Z610,Z3829,Z610,Z610⟩,Z1312,(R u71 Z2000 71),Z2819⟩,⟨⟨Z771,Z3937,Z771,Z771⟩,Z1459,(R Z2324 u105 105),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z992,Z4032,Z992,Z992⟩,(R Z1611 u64 64),(R u54 Z2554 54)⟩,⟨⟨Z431,Z3686,Z431,Z431⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,Z1860,(R Z2697 u100 100)⟩,⟨⟨(R u6 Z642 6),Z3873,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2074 57),Z2843⟩,⟨⟨(R u65 Z828 65),Z3957,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1485,Z2343,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3509,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,(R Z4051 u100 100),Z1032,Z1032⟩,(R u1 Z1649 1),(R Z2620 u59 59)⟩,⟨⟨Z469,Z3749,Z469,Z469⟩,⟨Z1202,(R Z4143 u112 112),Z1202,Z1202⟩,(R Z1900 u69 69),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3897,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1403 91),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2890⟩,⟨⟨Z873,Z3976,Z873,Z873⟩,Z1511,(R Z2378 u112 112),Z3294⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3566,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4083,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1707,Z2649⟩,⟨⟨Z554,Z3784,Z554,Z554⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4159,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1958,(R u54 Z2768 54)⟩,⟨⟨(R u71 Z727 71),Z3921,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,Z2276,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z911,Z3997,Z911,Z911⟩,Z1531,(R u107 Z2425 107),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z4019,Z966,Z966⟩,Z1570,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z377 1),Z3625,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),(R (R Z4105 u100 100) u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u107 Z1783 107),Z2675⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,(R Z1320 u122 122),Z2005,Z2824⟩,⟨⟨Z792,Z3943,Z792,Z792⟩,Z1466,(R (R Z2328 u105 105) u125 125),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z4037,Z1001,Z1001⟩,Z1617,Z2583⟩,⟨⟨Z443,Z3697,Z443,Z443⟩,⟨Z1174,Z4122,Z1174,Z1174⟩,(R Z1874 u5 5),(R u54 Z2704 54)⟩,⟨⟨(R u6 Z650 6),Z3877,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1386,Z2117,Z2847⟩,⟨⟨(R u65 Z835 65),(R Z3964 u112 112),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,Z2351,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3517,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4056,Z1039,Z1039⟩,(R u1 Z1659 1),Z2626⟩,⟨⟨(R u91 Z503 91),Z3759,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1212,Z4147,Z1212,Z1212⟩,(R u6 Z1909 6),(R u54 Z2754 54)⟩,⟨⟨(R u7 Z694 7),Z3905,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1407 91),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R Z2906 u118 118)⟩,⟨⟨Z882,Z3980,Z882,Z882⟩,Z1516,Z2384,Z3301⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3582,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z4087,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2653⟩,⟨⟨(R Z577 u108 108),Z3792,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1261 121),Z4163,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1968 7),(R u54 Z2777 54)⟩,⟨⟨Z735,Z3925,Z735,Z735⟩,Z1428,Z2289,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u91 Z926 91),Z4001,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1536,Z2437,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3341,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z935 91),Z4007,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1549,Z2488⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3602,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1105 u118 118),Z4093,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1742 u100 100),Z2658⟩,⟨⟨Z584,Z3817,Z584,Z584⟩,(R Z1293 u58 58),Z1979,Z2811⟩,⟨⟨Z749,Z3930,Z749,Z749⟩,Z1450,Z2301,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨Z976,Z4025,Z976,Z976⟩,Z1576,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z405 65),Z3644,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),(R Z4110 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u44 Z1801 44),Z2684⟩,⟨⟨(R Z628 u69 69),Z3860,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1354 91),Z2019,Z2835⟩,⟨⟨(R u1 Z806 1),Z3948,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),Z2333,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z1013,Z4043,Z1013,Z1013⟩,Z1634,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z454,Z3729,Z454,Z454⟩,⟨Z1186,Z4136,Z1186,Z1186⟩,Z1883,Z2713⟩,⟨⟨(R u70 Z664 70),Z3882,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,Z2161,Z2855⟩,⟨⟨Z854,Z3969,Z854,Z854⟩,Z1497,Z2362,Z3257⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3545,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4061,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),(R Z2641 u123 123)⟩,⟨⟨(R u107 Z513 107),Z3771,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1225 57),Z4152,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),(R u54 Z2760 54)⟩,⟨⟨Z709,Z3912,Z709,Z709⟩,Z1412,(R u44 Z2238 44),(R u57 Z2923 57)⟩,⟨⟨Z894,Z3987,Z894,Z894⟩,Z1522,Z2398,(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z947,Z4011,Z947,Z947⟩,Z1562,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3614,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1118 7),Z4097,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1746,Z2662⟩,⟨⟨(R Z601 u5 5),Z3826,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1301,(R u71 Z1994 71),Z2815⟩,⟨⟨Z758,Z3934,Z758,Z758⟩,Z1454,Z2311,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3434,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z981,Z4029,Z981,Z981⟩,Z1587,Z2541⟩,⟨⟨Z421,Z3663,Z421,Z421⟩,⟨(R u71 Z1155 71),(R Z4115 u112 112),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1819 44),(R Z2694 u100 100)⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1365 91),(R (R Z2059 u100 100) u112 112),Z2839⟩,⟨⟨(R u65 Z821 65),Z3954,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1482,Z2340,Z3211⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3505,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1025 u5 5),Z4047,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,(R Z2616 u59 59)⟩,⟨⟨Z463,Z3741,Z463,Z463⟩,⟨Z1196,(R Z4140 u112 112),Z1196,Z1196⟩,Z1890,Z2742⟩,⟨⟨(R u70 Z673 70),Z3886,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R (R Z2168 u105 105) u122 122),(R u54 Z2862 54)⟩,⟨⟨Z863,Z3973,Z863,Z863⟩,Z1508,Z2374,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3550,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,(R Z2646 u123 123)⟩,⟨⟨(R u44 Z540 44),Z3776,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u121 Z1249 121),Z4156,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1946 70),(R u54 Z2765 54)⟩,⟨⟨(R u71 Z721 71),(R Z3916 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u44 Z2242 44),(R u57 Z2928 57)⟩,⟨⟨Z898,(R Z3992 u100 100),Z898,Z898⟩,Z1528,(R u107 Z2421 107),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,Z4015,Z956,Z956⟩,(R u91 Z1566 91),(R u57 Z2505 57)⟩,⟨⟨Z368,Z3618,Z368,Z368⟩,⟨(R u7 Z1126 7),Z4101,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1758,Z2666⟩,⟨⟨Z612,Z3830,Z612,Z612⟩,(R Z1317 u122 122),(R u71 Z2002 71),Z2820⟩,⟨⟨Z777,Z3938,Z777,Z777⟩,Z1460,(R (R Z2325 u105 105) u125 125),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z993,Z4034,Z993,Z993⟩,(R Z1612 u64 64),(R Z2565 u58 58)⟩,⟨⟨Z433,Z3689,Z433,Z433⟩,⟨Z1168,Z4119,Z1168,Z1168⟩,Z1863,(R Z2698 u100 100)⟩,⟨⟨(R u6 Z644 6),Z3874,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2081 57),Z2844⟩,⟨⟨(R u65 Z830 65),Z3958,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,Z2345,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3510,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,(R u1 Z1650 1),Z2621⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,⟨Z1204,(R Z4144 u112 112),Z1204,Z1204⟩,(R Z1901 u69 69),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3899,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1404 91),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2892⟩,⟨⟨Z875,Z3977,Z875,Z875⟩,Z1512,(R Z2379 u112 112),Z3295⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3568,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4084,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1715,Z2650⟩,⟨⟨Z556,Z3786,Z556,Z556⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4160,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1962 7),(R u54 Z2770 54)⟩,⟨⟨(R u71 Z729 71),Z3922,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1420,Z2280,Z3052⟩,⟨⟨(R Z919 u27 27),Z3998,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1532,(R u107 Z2427 107),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R Z4020 u100 100),Z972,Z972⟩,(R u91 Z1571 91),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z386 1),Z3629,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),(R Z4106 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2677⟩,⟨⟨Z619,Z3837,Z619,Z619⟩,(R Z1321 u122 122),Z2011,Z2829⟩,⟨⟨(R u1 Z795 1),Z3944,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,Z2329,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,Z4039,Z1002,Z1002⟩,Z1623,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z448,Z3701,Z448,Z448⟩,⟨Z1176,(R Z4132 u112 112),Z1176,Z1176⟩,(R Z1875 u5 5),(R u54 Z2706 54)⟩,⟨⟨(R u6 Z651 6),Z3878,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1387,(R u44 Z2121 44),Z2849⟩,⟨⟨(R u65 Z837 65),Z3965,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1491,Z2354,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3519,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4057,Z1041,Z1041⟩,Z1661,Z2627⟩,⟨⟨(R u107 Z504 107),Z3762,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1213,Z4148,Z1213,Z1213⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2755 54)⟩,⟨⟨(R u7 Z695 7),Z3906,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1408 91),(R u44 Z2234 44),(R Z2907 u118 118)⟩,⟨⟨Z884,Z3981,Z884,Z884⟩,Z1517,Z2385,Z3303⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3589,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z4088,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2654⟩,⟨⟨(R Z578 u108 108),Z3803,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1269,Z4164,Z1269,Z1269⟩,(R u7 Z1971 7),(R u54 Z2778 54)⟩,⟨⟨Z739,Z3926,Z739,Z739⟩,Z1431,Z2294,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z928,Z4002,Z928,Z928⟩,Z1537,(R u44 Z2440 44),Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z937,Z4008,Z937,Z937⟩,Z1550,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3610,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,(R Z4094 u112 112),Z1110,Z1110⟩,(R Z1743 u100 100),Z2659⟩,⟨⟨Z590,Z3818,Z590,Z590⟩,(R Z1294 u58 58),(R u71 Z1988 71),Z2812⟩,⟨⟨Z751,Z3931,Z751,Z751⟩,Z1451,Z2302,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3415,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z977,Z4026,Z977,Z977⟩,(R u91 Z1578 91),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z408 65),Z3651,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1150 71),(R Z4111 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u44 Z1804 44),Z2686⟩,⟨⟨(R Z630 u69 69),Z3861,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1356 91),Z2025,Z2836⟩,⟨⟨(R u1 Z808 1),Z3951,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1479 u125 125),Z2335,(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨Z163,Z3498,Z163,Z163⟩,⟨Z1017,Z4044,Z1017,Z1017⟩,Z1635,Z2594⟩,⟨⟨Z457,Z3733,Z457,Z457⟩,⟨Z1187,Z4137,Z1187,Z1187⟩,Z1884,Z2726⟩,⟨⟨(R u70 Z667 70),Z3883,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2856⟩,⟨⟨Z856,Z3970,Z856,Z856⟩,Z1500,Z2363,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3546,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4062,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1682 65),(R Z2642 u123 123)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3773,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨(R u57 Z1226 57),Z4153,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),(R u54 Z2761 54)⟩,⟨⟨(R u71 Z714 71),Z3913,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,(R u44 Z2239 44),(R u57 Z2925 57)⟩,⟨⟨Z895,Z3989,Z895,Z895⟩,Z1523,(R Z2404 u43 43),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3375,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z4012,Z951,Z951⟩,Z1563,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3615,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1120 7),Z4098,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1747,Z2663⟩,⟨⟨(R Z602 u5 5),Z3827,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,(R u71 Z1997 71),Z2817⟩,⟨⟨Z760,Z3935,Z760,Z760⟩,Z1456,Z2317,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z986,Z4030,Z986,Z986⟩,(R Z1609 u64 64),(R u54 Z2542 54)⟩,⟨⟨Z424,Z3670,Z424,Z424⟩,⟨(R u71 Z1156 71),Z4116,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1822,Z2695⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2070 57),Z2840⟩,⟨⟨(R u65 Z824 65),(R Z3955 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1483,Z2341,Z3227⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3506,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),(R Z2618 u59 59)⟩,⟨⟨Z466,Z3742,Z466,Z466⟩,⟨Z1198,(R Z4141 u112 112),Z1198,Z1198⟩,Z1892,Z2745⟩,⟨⟨(R u70 Z674 70),Z3895,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1400 u27 27),(R (R Z2169 u108 108) u122 122),Z2865⟩,⟨⟨Z868,Z3974,Z868,Z868⟩,Z1509,(R Z2376 u112 112),Z3291⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3563,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4081,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1696,Z2647⟩,⟨⟨(R u44 Z543 44),Z3778,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u121 Z1251 121),Z4157,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1949 70),(R u54 Z2766 54)⟩,⟨⟨(R u71 Z723 71),Z3917,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,(R u44 Z2243 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z902,Z3993,Z902,Z902⟩,Z1529,Z2422,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z4016,Z962,Z962⟩,(R u91 Z1567 91),Z2511⟩,⟨⟨(R u1 Z373 1),Z3619,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),(R Z4102 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1768 u43 43),Z2667⟩,⟨⟨Z613,Z3832,Z613,Z613⟩,(R Z1318 u122 122),(R u71 Z2003 71),Z2821⟩,⟨⟨(R Z787 u112 112),Z3939,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1462,(R Z2326 u125 125),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3458,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,Z4035,Z998,Z998⟩,(R Z1613 u64 64),Z2570⟩,⟨⟨Z437,Z3690,Z437,Z437⟩,⟨Z1170,Z4120,Z1170,Z1170⟩,Z1866,Z2700⟩,⟨⟨(R u6 Z647 6),Z3875,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2083 57),Z2845⟩,⟨⟨(R u65 Z832 65),Z3961,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,Z2346,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3512,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,Z4054,Z1035,Z1035⟩,(R u1 Z1653 1),Z2623⟩,⟨⟨Z473,Z3757,Z473,Z473⟩,⟨Z1207,(R Z4145 u112 112),Z1207,Z1207⟩,(R Z1902 u69 69),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,(R u91 Z1405 91),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2902⟩,⟨⟨Z878,Z3978,Z878,Z878⟩,Z1513,(R Z2381 u112 112),Z3297⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3570,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4085,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1716,Z2651⟩,⟨⟨(R Z575 u108 108),Z3787,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4161,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1965 7),(R u54 Z2771 54)⟩,⟨⟨(R u71 Z730 71),(R Z3923 u112 112),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,Z2283,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z924 u27 27),(R Z3999 u112 112),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1533,(R Z2432 u112 112),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z4021,Z973,Z973⟩,(R u91 Z1572 91),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z396 65),Z3633,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),(R Z4107 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 Z1786 107),Z2678⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,(R u91 Z1349 91),Z2013,Z2830⟩,⟨⟨(R u1 Z798 1),Z3945,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1471,Z2330,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z4040 u112 112),Z1003,Z1003⟩,Z1626,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z450,Z3703,Z450,Z450⟩,⟨Z1178,Z4133,Z1178,Z1178⟩,Z1879,(R u54 Z2707 54)⟩,⟨⟨(R u6 Z653 6),Z3879,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1388,Z2124,Z2850⟩,⟨⟨Z840,Z3966,Z840,Z840⟩,Z1492,Z2355,Z3245⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3521,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4058,Z1043,Z1043⟩,(R u65 Z1670 65),Z2633⟩,⟨⟨(R u91 Z506 91),Z3763,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1215,Z4149,Z1215,Z1215⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2756 54)⟩,⟨⟨(R u7 Z700 7),Z3907,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1409 91),(R u44 Z2235 44),(R Z2908 u118 118)⟩,⟨⟨Z886,Z3982,Z886,Z886⟩,Z1518,Z2390,Z3305⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3591,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4089,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,Z2655⟩,⟨⟨(R Z579 u108 108),Z3810,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1277,Z4165,Z1277,Z1277⟩,(R u7 Z1974 7),Z2806⟩,⟨⟨Z743,Z3927,Z743,Z743⟩,Z1434,Z2297,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u91 Z929 91),Z4003,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1538,(R u44 Z2446 44),Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464131 ok2464131)
