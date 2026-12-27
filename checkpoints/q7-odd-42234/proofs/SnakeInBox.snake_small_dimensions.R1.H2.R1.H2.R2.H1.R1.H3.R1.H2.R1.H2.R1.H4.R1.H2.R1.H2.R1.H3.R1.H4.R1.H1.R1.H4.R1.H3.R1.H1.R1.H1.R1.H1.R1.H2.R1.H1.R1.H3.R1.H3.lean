import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195187) (lf 155653) (lf 155653)) (node (lf 100616656707747) (lf 136354072559706) (lf 100616656707747) (lf 100616656707747)) (lf 55531042021443) (lf 1099008066820260004)) (node (node (lf 139273) (lf 3375481) (lf 139273) (lf 139273)) (lf 7449600047) (lf 6107603027) (lf 7315693645)) (node (node (lf 7896026205551489900678) (lf 11274616839) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437260579666835947542) (lf 8120901717) (lf 1153054011597390000)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 12013887643) (lf 17114587355) (lf 17249018097))) (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 3288670245) (lf 139654620758136) (lf 3288670245) (lf 3288670245)) (lf 127007486173379) (lf 1071983720075411622)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 14698569875) (lf 69826572574799)) (node (node (lf 7969822186296669536392) (lf 15435874311) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813337) (lf 52233044189259) (lf 16712114405)) (node (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 14967087313) (lf 3547567))) (node (node (node (lf 1630343) (lf 3539287) (lf 1630343) (lf 1630343)) (lf 11745468587) (lf 129207314800843) (lf 827433)) (node (node (lf 117108525670547) (lf 10201636888) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 9003002018649834406084) (lf 132507192058031)) (node (node (lf 1286173) (lf 12214255633) (lf 1286173) (lf 1286173)) (lf 66524816023577) (lf 122610245001371) (lf 136905573990584)) (node (node (lf 15235113123) (lf 128655075131446) (lf 15235113123) (lf 15235113123)) (lf 17114325151) (lf 1153043565163184288) (lf 3227927))) (node (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (lf 1417387) (lf 14027448519) (lf 129207851638955)) (node (node (lf 47832447049751) (lf 15301910628) (lf 47832447049751) (lf 47832447049751)) (lf 1387139475112869908) (lf 122609976631495) (lf 1974385)) (node (node (lf 1810589) (lf 16107044881) (lf 1810589) (lf 1810589)) (lf 136901614280857) (lf 14832853205) (lf 210015244632126)) (node (node (lf 125905692598437) (lf 126458065109076) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 15772475619) (lf 3195173)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 131956697071716) (lf 127005875314855) (lf 127005875314855)) (lf 125908377182403) (lf 1099008066820014244)) (node (node (lf 1187977) (lf 3473785) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 5839151171) (lf 132507057873069)) (node (node (lf 48929945346069) (lf 12214255623) (lf 48929945346069) (lf 48929945346069)) (lf 105015777091735) (lf 14564384981) (lf 203416228479026)) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (lf 1581213) (lf 14967038111) (lf 1157564758855909568))) (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (lf 101716705222823) (lf 1035941177349128326) (lf 6913040425)) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 51133264076821) (lf 61030076833839)) (node (node (lf 1270031589472165906) (lf 16107044871) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 66524816023607) (lf 12765570287955625001034) (lf 16443547829)) (node (node (lf 2886000675) (lf 125356405981236) (lf 2886000675) (lf 2886000675)) (lf 12953575599) (lf 14967054497) (lf 3244301))) (node (node (node (lf 237585) (lf 3178845) (lf 237585) (lf 237585)) (lf 11745452195) (lf 128657491869899) (lf 991273)) (node (node (lf 117110136316053) (lf 12080685108) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 9003002017000365523092) (lf 131407411994831)) (node (node (lf 6241394717) (lf 14227767313) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 9224371956933029675162) (lf 2089211)) (node (node (lf 55528894275619) (lf 116561118134336) (lf 55528894275619) (lf 55528894275619)) (lf 1581121) (lf 6913040483) (lf 3424537))) (node (node (node (lf 9961593105864873607174) (lf 3195245) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 14966972619) (lf 9224444023324234301610)) (node (node (lf 100615582834835) (lf 15704563818) (lf 100615582834835) (lf 100615582834835)) (lf 101716973740197) (lf 999917878962176198) (lf 132507192107217)) (node (node (lf 6375612447) (lf 17046683665) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 121510666338460) (lf 141304358756543)) (node (node (lf 8412490009117514285188) (lf 139652204838996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277955) (lf 15772442787) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 131956831289446) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 131407143526599)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 14430150867) (lf 130307833233580)) (node (node (lf 84628054252200188107210760) (lf 14227767303) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 855785096552530086) (lf 14564384921) (lf 2007219)) (node (node (lf 10625612834976808796176) (lf 119858042454056) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12953493661) (lf 140202699612375) (lf 3219847))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (lf 828759099802173604) (lf 12101460473105837752328) (lf 991335)) (node (node (lf 46732801122323) (lf 1105925) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 12544182333624451366932) (lf 69826438291503)) (node (node (lf 10537361555) (lf 17046683655) (lf 10537361555) (lf 10537361555)) (lf 35737953542185) (lf 122610379350227) (lf 206716306915384)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (lf 106115691372703) (lf 14832836817) (lf 3162383))) (node (node (node (lf 368669) (lf 3318163) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 6376005711) (lf 13355938164705535475786)) (node (node (lf 7822230220957683957892) (lf 12885991488) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1499315) (lf 52232641470487) (lf 140203773452495)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 136902151184567) (lf 1810525) (lf 25502253148)) (node (node (lf 88255274378863047984037892) (lf 126456722931776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238511067168) (lf 7181492323) (lf 3195163))) (node (node (node (lf 1302663) (lf 3342703) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 16040845519) (lf 62129722712165)) (node (node (lf 118209782161559) (lf 16644087928) (lf 118209782161559) (lf 118209782161559)) (lf 16443187381) (lf 999917328870719638) (lf 141303419347121)) (node (node (lf 6375858207) (lf 100065759117336) (lf 6375858207) (lf 6375858207)) (lf 9150449853405299277976) (lf 69825364451407) (lf 1153061709118423230)) (node (node (lf 30239321546787) (lf 128657222615126) (lf 30239321546787) (lf 30239321546787)) (lf 13624729795) (lf 55531981545509) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 136355146301546) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6912925767) (lf 130857387704486)) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 14698602707) (lf 69826572574827)) (node (node (lf 119309428007063) (lf 14630469639) (lf 119309428007063) (lf 119309428007063)) (lf 855784546461073558) (lf 136903762026649) (lf 1859795)) (node (node (lf 10805813401) (lf 131952670539816) (lf 10805813401) (lf 10805813401)) (lf 35738356211743) (lf 140202699579599) (lf 3416479))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (lf 828759099802157192) (lf 58829979607107) (lf 925797)) (node (node (lf 46732801187861) (lf 1187845) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827363070096) (lf 121510330785989) (lf 132507192090831)) (node (node (lf 120407194820755) (lf 11274616849) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 121510733439131) (lf 141303956054201)) (node (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (lf 12819292335) (lf 17248788641) (lf 3293455))) (node (node (node (lf 1286277) (lf 3424613) (lf 1286277) (lf 1286277)) (lf 7315234853) (lf 6375989319) (lf 131407546245291)) (node (node (lf 30238650343447) (lf 14362386518) (lf 30238650343447) (lf 30238650343447)) (lf 1466515) (lf 12617996333166656798742) (lf 8855513644349823500462)) (node (node (lf 1319069) (lf 15435874321) (lf 1319069) (lf 1319069)) (lf 106115288703145) (lf 6241869853) (lf 25502253148)) (node (node (lf 125905424130211) (lf 139650862661696) (lf 125905424130211) (lf 125905424130211)) (lf 106115691323553) (lf 15504023779) (lf 3211553))) (node (node (node (lf 1695903) (lf 3424627) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 16174948559) (lf 7315742765)) (node (node (lf 118209782210711) (lf 1105937) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 48934106603545) (lf 1153054011731837104)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 1466523) (lf 12913148743045081579550) (lf 17249067257)) (node (node (lf 56628540203047) (lf 125358956118106) (lf 56628540203047) (lf 56628540203047)) (lf 15235375299) (lf 130307497681093) (lf 3522861))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 127004935774371) (lf 139652607492186) (lf 127004935774371) (lf 127004935774371)) (lf 5704884293) (lf 1062975421309026468)) (node (node (lf 270353) (lf 3408249) (lf 270353) (lf 270353)) (lf 11879702699) (lf 5704933443) (lf 7315693613)) (node (node (lf 7896026205551422750854) (lf 11275395112) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437233557518980268054) (lf 5973385241) (lf 811091)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 1126004372394033306) (lf 14967070879) (lf 141303956250817))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (lf 89462576903014139050622984) (lf 127008023044291) (lf 7584145509)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (lf 91882494582086001678942224) (lf 8043744303020015894674) (lf 69826572574767)) (node (node (lf 7969822190145161576584) (lf 15436144742) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136309) (lf 51133398278219) (lf 16712114389)) (node (node (lf 2617548835) (lf 116560312827956) (lf 2617548835) (lf 2617548835)) (lf 69823216672799) (lf 17248805085) (lf 3383707))) (node (node (node (lf 2751668233) (lf 3359067) (lf 2751668233) (lf 2751668233)) (lf 11611234467) (lf 129207314768067) (lf 991345)) (node (node (lf 117110136283283) (lf 11274616837) (lf 117110136283283) (lf 117110136283283)) (lf 3691405347) (lf 8117540287063797563540) (lf 140203907735759)) (node (node (lf 1946378261) (lf 12215001142) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 120410684874907) (lf 140754200232120)) (node (node (lf 8338730055520019054755) (lf 131953610063926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551833775) (lf 1153043564894748832) (lf 3277079))) (node (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (lf 15906218155) (lf 14966989007) (lf 9224444023324234498250)) (node (node (lf 84022336846697872777953286) (lf 15435874309) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363446580124630417428) (lf 122609976631447) (lf 7584211053)) (node (node (lf 1302559) (lf 16107315312) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 14832853149) (lf 210015244501054)) (node (node (lf 125906229469349) (lf 128657088397396) (lf 125906229469349) (lf 125906229469349)) (lf 6644342851) (lf 15504007363) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 136354743648356) (lf 100617059360931) (lf 100617059360931)) (lf 116561454579844) (lf 1892455)) (node (node (lf 1319057) (lf 3506553) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 5839151123) (lf 130307900350637)) (node (node (lf 48932092846103) (lf 12214919222) (lf 48932092846103) (lf 48932092846103)) (lf 101717107859607) (lf 136903762043093) (lf 2056437)) (node (node (lf 35736342749209) (lf 105564391079976) (lf 35736342749209) (lf 35736342749209)) (lf 1482925) (lf 17114587343) (lf 3162371))) (node (node (node (lf 1220741) (lf 3178833) (lf 1220741) (lf 1220741)) (lf 97318121824393) (lf 1035945575865442438) (lf 8121098343)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 51132995510293) (lf 69826438324303)) (node (node (lf 87421711769747) (lf 16107233392) (lf 87421711769747) (lf 87421711769747)) (lf 31339772715033) (lf 12765570287955625000986) (lf 16443416757)) (node (node (lf 3422871587) (lf 126455917625396) (lf 3422871587) (lf 3422871587)) (lf 12953575583) (lf 17248805073) (lf 3260685))) (node (node (node (lf 368657) (lf 3195229) (lf 368657) (lf 368657)) (lf 129204361715875) (lf 7315497029) (lf 1925227)) (node (node (lf 117110136348821) (lf 12214255621) (lf 117110136348821) (lf 117110136348821)) (lf 1482931) (lf 9003002018649834291348) (lf 131407411994799)) (node (node (lf 6241361941) (lf 14228267092) (lf 6241361941) (lf 6241361941)) (lf 136901614297269) (lf 9224371956933029609626) (lf 16846250203)) (node (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (lf 35738356162593) (lf 7181475939) (lf 3490073))) (node (node (node (lf 1302673) (lf 3342701) (lf 1302673) (lf 1302673)) (lf 1417381) (lf 16040714443) (lf 9224435015574619766954)) (node (node (lf 118207768879251) (lf 16107044869) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740181) (lf 999917878962176150) (lf 132507192107185)) (node (node (lf 4228112411) (lf 17046839422) (lf 4228112411) (lf 4228112411)) (lf 7084382990303170461848) (lf 1826911) (lf 140203773386943)) (node (node (lf 8412526040113556504708) (lf 119861129461846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 8634112179769926238370) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 136354877866086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5839052867) (lf 131407143526567)) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 14698586323) (lf 131957302001836)) (node (node (lf 84628054252200188107194376) (lf 14228185172) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855785096552530070) (lf 136903762043033) (lf 2056419)) (node (node (lf 10805829789) (lf 125355600674856) (lf 10805829789) (lf 10805829789)) (lf 105565197271196) (lf 122610245099679) (lf 3227907))) (node (node (node (lf 73735) (lf 3490133) (lf 73735) (lf 73735)) (lf 792726454291169416) (lf 1663051) (lf 8121016361)) (node (node (lf 29139004497941) (lf 1089543) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 12544200348022960848916) (lf 110620845065368920025317422)) (node (node (lf 120407060603027) (lf 17046757502) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 122610379350219) (lf 141303956283609)) (node (node (lf 11476967587) (lf 139650057355316) (lf 11476967587) (lf 11476967587)) (lf 140200686117047) (lf 17248788697) (lf 3211535))) (node (node (node (lf 9887797121271134814212) (lf 3342687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1417261) (lf 7449747535) (lf 13355938164705535475754)) (node (node (lf 7822230220957885309060) (lf 14227767301) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12282388643) (lf 12617996333166656897094) (lf 140203773452463)) (node (node (lf 1286299) (lf 14630920282) (lf 1286299) (lf 1286299)) (lf 101717107875993) (lf 6241869909) (lf 3113068)) (node (node (lf 88255274414894044227608580) (lf 128655746220096) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1441187618644951072) (lf 6913024067) (lf 3277083))) (node (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 8781650092566125297862) (lf 7584194667)) (node (node (lf 100615985488019) (lf 17046683653) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 1777753) (lf 132507057660081)) (node (node (lf 10805829787) (lf 105563317338136) (lf 10805829787) (lf 10805829787)) (lf 1564851) (lf 69825364451359) (lf 1153061708313116862)) (node (node (lf 30239724216359) (lf 131955757547606) (lf 30239724216359) (lf 30239724216359)) (lf 14161600707) (lf 7315693605) (lf 3195179)))) (node (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 139653681234026) (lf 1384489) (lf 1384489)) (lf 56630687883331) (lf 1071983720075411622)) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 14430134467) (lf 62129856929871)) (node (node (lf 6789122479188201341064) (lf 14630838362) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 16711884953) (lf 1859763)) (node (node (lf 12953329821) (lf 136350717116456) (lf 12953329821) (lf 12953329821)) (lf 69823350956087) (lf 140202699579551) (lf 3449251))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 12175328513094859710530) (lf 7584129065)) (node (node (lf 86321931657363) (lf 1089553) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 121510599237829) (lf 132507192090799)) (node (node (lf 14698143899) (lf 11275477032) (lf 14698143899) (lf 14698143899)) (lf 66524279119897) (lf 121510733373595) (lf 140754200461528)) (node (node (lf 12013854883) (lf 119858981978166) (lf 12013854883) (lf 12013854883)) (lf 12819292319) (lf 1153043565163249872) (lf 3326223))) (node (node (node (lf 1417349) (lf 3408231) (lf 1417349) (lf 1417349)) (lf 11068532859376786292772) (lf 7449731143) (lf 130307900137643)) (node (node (lf 47830836387863) (lf 14630469637) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 12617996332616565440534) (lf 9372026984762365821102)) (node (node (lf 14832378013) (lf 15436226662) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 6241820749) (lf 2089087)) (node (node (lf 125905692565667) (lf 117661971955796) (lf 125905692565667) (lf 125905692565667)) (lf 17248559289) (lf 15772459235) (lf 3244321))) (node (node (node (lf 1695919) (lf 3506547) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 131955422773392) (lf 7584194661)) (node (node (lf 6715326495144419672198) (lf 1187975) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 30239992635415) (lf 8120901719) (lf 1085498367919390896)) (node (node (lf 10671579287) (lf 125354526933016) (lf 10671579287) (lf 10671579287)) (lf 1400987) (lf 12913288357382577569822) (lf 141304358969537)) (node (node (lf 88858040197222780681601030) (lf 126458467762266) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8338874188302428700867) (lf 134706081079461) (lf 3178801))))) (node (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 100617059377319) (lf 126459138850916) (lf 100617059377319) (lf 100617059377319)) (lf 6778691653) (lf 1099004218327990436)) (node (node (lf 401425) (lf 3424633) (lf 401425) (lf 401425)) (lf 11879702695) (lf 5704933395) (lf 110016382146554406048989228)) (node (node (lf 1253401) (lf 12080021511) (lf 1253401) (lf 1253401)) (lf 11437260579666835849238) (lf 66526426865689) (lf 811059)) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (lf 1581237) (lf 14967038159) (lf 17249018049))) (node (node (node (lf 303109) (lf 3457353) (lf 303109) (lf 303109)) (lf 97318121824421) (lf 127008023109831) (lf 8121016421)) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (lf 132503030849709) (lf 1744981) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 15704342535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558569) (lf 52232909905995) (lf 16712114357)) (node (node (lf 3422855203) (lf 117659824472116) (lf 3422855203) (lf 3422855203)) (lf 11732417495893667069982) (lf 14967054545) (lf 3178765))) (node (node (node (lf 684626317392527492) (lf 3391835) (lf 684626317392527492) (lf 684626317392527492)) (lf 129204227498147) (lf 119860593516738) (lf 8121098281)) (node (node (lf 99516339658901) (lf 11275378728) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 9003002018649834406036) (lf 140203907735727)) (node (node (lf 6241361947) (lf 12885426193) (lf 6241361947) (lf 6241361947)) (lf 106115288719541) (lf 9224371956933029675210) (lf 17114816747)) (node (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 1153042465383121056) (lf 3375385))) (node (node (node (lf 647185) (lf 3441003) (lf 647185) (lf 647185)) (lf 11879686309) (lf 16040730831) (lf 9224444023324234498218)) (node (node (lf 84023517438318590189256710) (lf 15436128358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387137825643986964) (lf 118211661586583) (lf 62129856946225)) (node (node (lf 2214846487) (lf 16643981329) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 121510733455517) (lf 1720444884026638398)) (node (node (lf 125906229502117) (lf 131955623329876) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 15504007331) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 139653278580836) (lf 127005338427555) (lf 127005338427555)) (lf 125357547602052) (lf 61029808365607)) (node (node (lf 1450129) (lf 3539321) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 6107586627) (lf 132507057823917)) (node (node (lf 84628054252200188107210772) (lf 12885426183) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015642841239) (lf 119311441764505) (lf 2007267)) (node (node (lf 35736342732825) (lf 116559507521576) (lf 35736342732825) (lf 35736342732825)) (lf 1482909) (lf 17114587295) (lf 3187075))) (node (node (node (lf 1351813) (lf 3375445) (lf 1351813) (lf 1351813)) (lf 101716705222821) (lf 581701) (lf 925799)) (node (node (lf 29138736029715) (lf 3539327) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 12544200349672429731908) (lf 69826438324271)) (node (node (lf 10671595675) (lf 16643981319) (lf 10671595675) (lf 10671595675)) (lf 66524279136297) (lf 12765561280206010400794) (lf 1117027413064843444)) (node (node (lf 6644097059) (lf 128654940913716) (lf 6644097059) (lf 6644097059)) (lf 17114341567) (lf 14966988961) (lf 3293453))) (node (node (node (lf 630801) (lf 3277149) (lf 630801) (lf 630801)) (lf 15772016811) (lf 7315628109) (lf 61030211084387)) (node (node (lf 6641530511650192507012) (lf 12214902838) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170915) (lf 1761367) (lf 140203773485263)) (node (node (lf 10478164982626875818004) (lf 14362001425) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115288719529) (lf 9224362949183415074970) (lf 2056427)) (node (node (lf 55528894308389) (lf 119859653066816) (lf 55528894308389) (lf 55528894308389)) (lf 1441187619047669808) (lf 6778806339) (lf 3522841))) (node (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 14966972615) (lf 9224444022773874507946)) (node (node (lf 100615985504407) (lf 16107217008) (lf 100615985504407) (lf 100615985504407)) (lf 12416622757) (lf 972895731106496662) (lf 141303419363537)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433594024) (lf 52232909938767) (lf 1153061709118554334)) (node (node (lf 8412526040113757855876) (lf 125358687682646) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14161584323) (lf 1876069) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 139653412798566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5839118407) (lf 131407143297191)) (node (node (lf 1812111379) (lf 3391869) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 14295916739) (lf 1957999)) (node (node (lf 101715094462613) (lf 14362001415) (lf 101715094462613) (lf 101715094462613)) (lf 828762948696850582) (lf 16711885013) (lf 2056403)) (node (node (lf 10805829785) (lf 126455112319016) (lf 10805829785) (lf 10805829785)) (lf 1564735) (lf 140202699612367) (lf 3252619))) (node (node (node (lf 188423) (lf 3539285) (lf 188423) (lf 188423)) (lf 828755251310133384) (lf 58829979623499) (lf 843817)) (node (node (lf 46731190542357) (lf 1106053) (lf 46731190542357) (lf 46731190542357)) (lf 8855234388183685070992) (lf 12544200349672429617172) (lf 132507192090855)) (node (node (lf 14698127515) (lf 10200743953) (lf 14698127515) (lf 14698127515)) (lf 66524816023605) (lf 122610379350171) (lf 141303956283577)) (node (node (lf 12013838499) (lf 105565330604086) (lf 12013838499) (lf 12013838499)) (lf 140200686117039) (lf 14832836769) (lf 3244303))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (lf 3288703013) (lf 6375989323) (lf 13355938164155175485482)) (node (node (lf 1237015) (lf 14228168788) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 12617996333166656897046) (lf 9372026984762366017742)) (node (node (lf 14832345243) (lf 15301640209) (lf 14832345243) (lf 14832345243)) (lf 136901614297257) (lf 51133398294557) (lf 3113052)) (node (node (lf 95119098552483) (lf 131954281152576) (lf 95119098552483) (lf 95119098552483)) (lf 12953575609) (lf 7181459523) (lf 3490077))) (node (node (node (lf 1695879) (lf 3359091) (lf 1695879) (lf 1695879)) (lf 4228259887) (lf 1712209) (lf 7315742821)) (node (node (lf 118208171532435) (lf 17046741118) (lf 118208171532435) (lf 118208171532435)) (lf 9002839869819446395028) (lf 5973401685) (lf 141303419117745)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 1564827) (lf 69825364418639) (lf 1148555359906676926)) (node (node (lf 56628540153895) (lf 136353804124246) (lf 56628540153895) (lf 56628540153895)) (lf 15235342531) (lf 6778560549) (lf 3244331)))) (node (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 136355548954736) (lf 26940786663461) (lf 26940786663461)) (lf 56630687948871) (lf 127008761233574)) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 14430134419) (lf 62129856929839)) (node (node (lf 7969714099905612644488) (lf 15301640199) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558581) (lf 1117012018962530456) (lf 1728691)) (node (node (lf 12953329817) (lf 139649252048936) (lf 12953329817) (lf 12953329817)) (lf 69823350956079) (lf 9371950412022486253726) (lf 3482023))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (lf 1342097980676988962) (lf 120410416439491) (lf 991333)) (node (node (lf 99516071190675) (lf 1187973) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 119311307415701) (lf 140203907735783)) (node (node (lf 14698111123) (lf 12080021521) (lf 14698111123) (lf 14698111123)) (lf 35737953443865) (lf 122610245066955) (lf 140754200461496)) (node (node (lf 15235080355) (lf 125356540198966) (lf 15235080355) (lf 15235080355)) (lf 17114325175) (lf 999920078052524192) (lf 3522835))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 7449862223) (lf 131407411962027)) (node (node (lf 47832447000599) (lf 14630821978) (lf 47832447000599) (lf 47832447000599)) (lf 29140480991253) (lf 119311441748167) (lf 9372026984762097385646)) (node (node (lf 1286293) (lf 15704342545) (lf 1286293) (lf 1286293)) (lf 101716973658265) (lf 6241820701) (lf 69826438225983)) (node (node (lf 125906229436579) (lf 119860995244116) (lf 125906229436579) (lf 125906229436579)) (lf 106115288670369) (lf 15369789635) (lf 3277089))) (node (node (node (lf 927837191354318982) (lf 3539315) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 1728595) (lf 7584194637)) (node (node (lf 7895918115861830975622) (lf 10200743943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307581975) (lf 5973401625) (lf 9445818464107209818288)) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (lf 12819259547) (lf 14967070935) (lf 17249067249)) (node (node (lf 88859811084653856798556166) (lf 128657491050586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 130307497435301) (lf 3211569))))) (node (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 128658162139236) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 9003074083391570215076)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (lf 12819243183) (lf 6107619411) (lf 132507057873125)) (node (node (lf 18143619768341) (lf 12080701492) (lf 18143619768341) (lf 18143619768341)) (lf 105015777091751) (lf 8120901657) (lf 679987)) (node (node (lf 8191210140627843104918) (lf 98967321215016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581229) (lf 17114587351) (lf 17248952513))) (node (node (node (lf 565253) (lf 3539273) (lf 565253) (lf 565253)) (lf 101716168335525) (lf 963883583311200390) (lf 843877)) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 51132995624981) (lf 61030076833871)) (node (node (lf 1269787) (lf 15704580202) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 52232909840411) (lf 16443547861)) (node (node (lf 6644080675) (lf 119858847760436) (lf 6644080675) (lf 6644080675)) (lf 12953575607) (lf 17248805081) (lf 3195149))) (node (node (node (lf 756683911430455428) (lf 3490139) (lf 756683911430455428) (lf 756683911430455428)) (lf 15772000427) (lf 128656686538946) (lf 925737)) (node (node (lf 117108525703317) (lf 12080021509) (lf 117108525703317) (lf 117108525703317)) (lf 11289650596080848748562) (lf 9002984002601856041108) (lf 140203773485287)) (node (node (lf 2214830101) (lf 12886089792) (lf 2214830101) (lf 2214830101)) (lf 101717107974313) (lf 8191345281055680184474) (lf 17114816731)) (node (node (lf 29139809902627) (lf 139650191573046) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588483047582) (lf 1859683) (lf 3408153))) (node (node (node (lf 647215) (lf 3457387) (lf 647215) (lf 647215)) (lf 1450157) (lf 13893198023) (lf 8781713157805590528170)) (node (node (lf 84023517546408279781031942) (lf 15704342533) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387139475112755220) (lf 122609976533143) (lf 141303419363565)) (node (node (lf 4228128799) (lf 16644186232) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 14832803997) (lf 1720444884026638398)) (node (node (lf 6641602578041397330052) (lf 136353669906516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644392003) (lf 15772442819) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 128658296356966) (lf 127005875298467) (lf 127005875298467)) (lf 125358554259588) (lf 13208364209366475784230)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 6107586579) (lf 131957302050988)) (node (node (lf 84628054252196339615170568) (lf 12886007872) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015642742935) (lf 16711885015) (lf 2007251)) (node (node (lf 10625473221738958618640) (lf 117659019165736) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12953493677) (lf 122610245099727) (lf 3195139))) (node (node (node (lf 1613957) (lf 3391829) (lf 1613957) (lf 1613957)) (lf 6789194545579406164104) (lf 4765294601) (lf 7584145449)) (node (node (lf 46730922074131) (lf 57349) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607917) (lf 12544200349672429731860) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 16644104312) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 12765570287405265141786) (lf 2039929)) (node (node (lf 3422904355) (lf 131953475846196) (lf 3422904355) (lf 3422904355)) (lf 106115691372719) (lf 17248805025) (lf 3326221))) (node (node (node (lf 630789) (lf 3162463) (lf 630789) (lf 630789)) (lf 15771984035) (lf 1695823) (lf 61030211084363)) (node (node (lf 7822122132367603810436) (lf 12885426181) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 52232775720983) (lf 140203773485231)) (node (node (lf 10805813403) (lf 14362484822) (lf 10805813403) (lf 10805813403)) (lf 106115288719513) (lf 9224371956382669815962) (lf 2056411)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 1441187619047669792) (lf 6778806307) (lf 3162395))) (node (node (node (lf 1695889) (lf 3309935) (lf 1695889) (lf 1695889)) (lf 1941677) (lf 16040714439) (lf 1941613)) (node (node (lf 118208171548823) (lf 16643981317) (lf 118208171548823) (lf 118208171548823)) (lf 12416622741) (lf 999917878962077846) (lf 141303419347153)) (node (node (lf 6375596055) (lf 98966247473176) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594008) (lf 69825364451415) (lf 1153061709118554302)) (node (node (lf 1368103) (lf 126458199326806) (lf 1368103) (lf 1368103)) (lf 15235326147) (lf 59930162520101) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447494) (lf 131957099724906) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6912860231) (lf 130857387704518)) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 14295916691) (lf 62129856929895)) (node (node (lf 101715631349911) (lf 14362402902) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552431766) (lf 14564368537) (lf 2056371)) (node (node (lf 12953329823) (lf 128654135607336) (lf 12953329823) (lf 12953329823)) (lf 35738356211759) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (lf 828759099802173576) (lf 58829979639883) (lf 8121098341)) (node (node (lf 46732801155093) (lf 139269) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497320592) (lf 119311307530437) (lf 140203907735787)) (node (node (lf 10671579283) (lf 10201735192) (lf 10671579283) (lf 10671579283)) (lf 31339638497305) (lf 121510733439179) (lf 136905641107641)) (node (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (lf 140200686117023) (lf 17248788689) (lf 3260687))) (node (node (node (lf 1417361) (lf 3391845) (lf 1417361) (lf 1417361)) (lf 7315267629) (lf 7449731147) (lf 131407546245323)) (node (node (lf 47830433718291) (lf 14362001413) (lf 47830433718291) (lf 47830433718291)) (lf 1466531) (lf 12617969311018801217558) (lf 9372026984762366017710)) (node (node (lf 10805813397) (lf 15302008932) (lf 10805813397) (lf 10805813397)) (lf 136901614297241) (lf 6241869901) (lf 25502253148)) (node (node (lf 99517145063587) (lf 136352327729216) (lf 99517145063587) (lf 99517145063587)) (lf 17248559295) (lf 7181459491) (lf 3178785))) (node (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 12396716465226540220432) (lf 7315742797)) (node (node (lf 118209782145171) (lf 1187847) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 66526426882133) (lf 1153054011731837136)) (node (node (lf 12819112095) (lf 117657945423896) (lf 12819112095) (lf 12819112095)) (lf 1466539) (lf 69825364418591) (lf 141304358969585)) (node (node (lf 56628540137507) (lf 139652339056726) (lf 56628540137507) (lf 56628540137507)) (lf 14161633475) (lf 13134568224772871192612) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 139654083887216) (lf 26940786663433) (lf 26940786663433)) (lf 118211393151171) (lf 130857387475110)) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 14698569923) (lf 69826572574823)) (node (node (lf 7969822190145161576596) (lf 15301927012) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813353) (lf 1794139) (lf 1126034062429536434)) (node (node (lf 7084274890716363292816) (lf 100067638165556) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956063) (lf 14967087321) (lf 3514795))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (lf 1342130966160039970) (lf 129206509461699) (lf 8120999977)) (node (node (lf 117108257235091) (lf 10200743941) (lf 117108257235091) (lf 117108257235091)) (lf 3557187619) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 981871590655615122) (lf 12080783412) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 122610245066907) (lf 1153058410180837560)) (node (node (lf 12013887651) (lf 126456051843126) (lf 12013887651) (lf 12013887651)) (lf 17114325167) (lf 1153043565163249824) (lf 3162391))) (node (node (node (lf 94568470151300) (lf 3457383) (lf 94568470151300) (lf 94568470151300)) (lf 11611234469) (lf 14027448523) (lf 131407411765419)) (node (node (lf 47832446984211) (lf 15301640197) (lf 47832446984211) (lf 47832446984211)) (lf 1387139475112869924) (lf 119311441748119) (lf 9372022478413690945710)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 12839352759550854397980) (lf 210015244632158)) (node (node (lf 99517413531813) (lf 125358553464916) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933327044768) (lf 15369789603) (lf 3178789))) (node (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 5839167571) (lf 7584194605)) (node (node (lf 7896026202252887867526) (lf 10201653272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437260579666835947558) (lf 66526426882073) (lf 1153054011731607728)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 12819194011) (lf 14967070927) (lf 17249067201)) (node (node (lf 96218610196643) (lf 131956025983066) (lf 96218610196643) (lf 96218610196643)) (lf 5704818755) (lf 1099008066820260036) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22dc00088af07360e7446580e705a22cdc3e08319118e1e545664ac5958a2e5259ec74b0e3d2b1646b850f175e235c08580d5158a234c3c088eb167a2b5a5b2c34b0e812b5e013802316e92b1646b80d5117222c42488aa30e4613b423687810b46162447584c100fa0fa42148ad711962c245624ad78c8e18e446188df040e2b5a085c4fd02152c4e09e83828217042c5b84b0d8d0e1bea085c8d702162df4467410b82162d92566c7b500d22b342278bab0f46228458488e30d5f1abc3af4b09917222c400f8211041e2c4a085cb0d1196235c08580d5000222bc584816d01ce1f043ca87b5175e0e5459b88c709e622dc457839d00d22b343d188a117562e6c3af4b13962601f25cdc6a117352eae2b58571175613aa566c02500462b32584cbad161223ca5d6cbad069613cc3928740961b2c345b2c4f316ce2d92586c10b161a0e6c5d74bb385ce2ec65218754961b2c345d7c77911e52c365868bad918e1e0459d88ea961b2eb4461878116192eb62798ad896bb2d7459b4bab8932236a5d4c33b06822e9e55e88c6974b1f2c3cf888b0e612e8e1a88b989487290c4034ba1948620c25a2cb45173f2e644674b9d967e234a5a2c31b06662d144634b9b8f0223aa5ccc3a716992e5e104861897172e2c4634b958f0a233a5c9c59917231b443b64b8f8c8a230c5c6c20915c52e2e01280230042044c1738b770f8d2e2645c88b10e7e1c3c38884eb09da0c54189818508da2e1e148807c970b20cc3aa879f1139299e53388a097070d2c5c0c7250e7d114e229875e96ff0e241c3805e96fb140c4698b7b8e462c7a5bcc72506b61cfa5bbc89710092dd62588ab508fa236c5b9c57d09d52dc628388ee90af225c42b4b6f90aa1f2a55ccab90ec12db62c3877096d71a943074b69901a228c40d4b678e461cea5b2c50311a52d8e3cd88848f9f223c3e74b61910a221c40f4b5f8e4a1cea5acc8a10f46206c1e74b0996b214145844b5d872a0f3a5adc76308ba1d825acc77911dd2d5e38a84ea8fa322443e84b5595aa1d8a22dc4d308b61d7a5a9c6a10ebd2d4615883de969f088c4614b4d85a20c4a5a5c7231693145439d4b4786962d16392873c9677009401182e71006201459d880696871de4479878111d62cf459f88d3168314543a04b3f804e008c59c4b3d905a20bc4188b3b8f461e643cd88a1103a22643b083cd0dca1d4a59cc47f09612cde164834b06252cd63848803114621d2599c3650e792cc640187a311421d7a597c34d062d2cb635e876e96572c9c3984b29884613c2593c755164b220c591c89711292c863cc88950ea92c7e2878b1d8f0a1cea58dcad310052c66391850b0e812c5e285873e956b009c0118ab4962b1e043b0869f11d52c4e520858909d52c46391850b0e752c3e2c384eb0e1e1cea586c64711d52c2e2b5876296132be44694b0786b61cf2582c49109d92c0e37187509603009401182bd05c60bfc57fca5310052bf624887630a122bee2b584ea95f31244284858709d52bb645b88af0e6222043d188a10ec61d8422e8aec95ef009c011888111061e8c3cc88a1105e12c446984910a1213ac2b585870ec623ca57ac50909d52bc62498af095e71e8c4408730959f0d545674af18ac21522577c2e7118d2bb6358806890171e844054aeb86ca2ba6158823695cf176431e88de95cb0b8c402879911061cc2571c2c9068e0c52570c79f10652b7e419885510112b7644b882e95b7143c3a04ad98e4a0d7c3a04ad78a1e1c842ec87410e7618641af87790d2a231c4798aa10ec12b564408ad391462282568c59109e12b3e1688314959b200c1734acb90fe1faa564c3510e792b1e3cc880505cd2b161688319117222c41dd83b900f92b0e1a8873e958301a43d98abf8f221f440944abd870a233a55dc83b1573221c4534ab78f061cf22b6c4870ada10742694ab5890212c2559c6bd0dfd29fe53f880495630b241a58314955f143c556c7810e752aae2628aa982c2017a553c51b0e7d2a9606184c49547124428584ea95430af445088a70f461e6c401881b10220b841e7810706012a7e3008a9d8d1a017a54dc40b0c092a262378a8895331b4c237807c952f093c3364a958b9619c43294a938d6a19b2548c7250e3d2a3e2e586750ca12a362e586750ea61944545c89311462182544c29500f92a1e3bb876c950b179400e4a838e3a0de42a44a818bbe1c7a53fc8971105217e439885e94fb07dc0fc8a4b9496002253dc3c10b361dd253cc13d0a9129de06e830094eb07d417f4a7389aa12bc538ca67106d29be2f0871e94db1e44058878f001129ae3cc882f095d29a627984ae94cf1e8c4164a658942127c00e4a6385ae0b6400e4a618cca09bc02f4a5f8522070a52ec7b314b7014c3c887a68f171e2c0044a598bce110c3354a578012014c3c5888f0f492956447878a94a7228c4064a51888216542a24a4f8e3628ea526c67b0ea5292e034878f11221eca524c791148f1ecc0344a458ea2290e3cd88989483126c24e801c947f080c30e4a3d81e213b251dc2090c3928e6168871e946f10242634a3586521cc2519c9ab0c5626ba518c335136928be4da8a2d867e2622515c9e10c562792514c4fb1371289e51289b5066a267a512c32306522682511ca231416284c3118a1c9447288c502862b1411288e31286371421) (ReplayFast.packedGroup 6 0x2cf636086fe9677022c047894f0a1e170a58ac057011e1a443804af795ee2822587c02d005e18d43208b0991ca2384582c5d90c092c0619b8afd8086044a57bc64113312bbe313864113292bb6235845f0dfd21863ab88930f46218443a86510a4a1c22573c6c50ee52b962868b0495af15ac3ce4acd89ee2cfa563c201062920964398824957b1afc30b4ab58cde17fa533c20f062929062088620916f239c33a88de90572b7444147cb8aa21d5223bc41103de187a17ec39b0ec1088e477822305fa11da3dfc7bf11ad11de18d84770e850bf611188ef0f960bf240bc89914991f2e3e58b9490030f2c3a847cb8636000445f80d5063a0cc446588c3074a1c443908313062a237c1ca820911c61e043bc88eb11e6293458a83cb95a6224a17ec8ef04460c6c463872500020e9445f422391de088c00088bf0796231c17e88d70f961fbe28d87428f970094011835711960af417188090f3e20cc3e5873b09e614645ce47cb804a008c17188090f3e20cc39188d30f7f13d459f47b38d6e2a1a17ec001117e144c3a18001117e144c1e588c701aa0094011835706ce232c46782bd05c6200c3d188a10e761c3c275856b161e1e74479422391de0f2c46380d50f66088c3c287810ef2233c47588f316760e5456642238796231c00088bf004a008c1ab836706d2232c46788c3057a0b8c40188050f461e6443a88a10fde207411188f30f3a0e6c2688b010ec21c240f781f50d2a171c30c88e284470094010877711d60a8411182fd07991ece4778001117e235c28987b301aa0f2c46387410e1e1c8c27588d30afa236c2a9802500462eca3d9c001117e0f2c463802500460d5c1b383691196233c46182bd05c620143cc881d0f021de447588f305420e6c1e6479d87361d8a3cacabb09a51e46443883a88ef000428d88be88eb29c4269445d914620da229c3610e4a2a9a1e5c001117e0d8439283a58a361d02163c3611701042e1b0804f8a261d02000c3cb11de2ea4000400380d20e943db886d102d000602780dd11960f2c477810b01aa0004479802500461cc44418799100a0ef40018aee80030f2c477810b004a008c39888830f322014173810b079623bc027873111061e644178b3f11a622043d188a101ba232c06a88c705921cac00088e300060e543b1856f11b6124c3a78ae70e3d000e1648313068e192446140018216013c1e588ef0e62220c3cc882f167e234c463872b01ba232c16488810f46228443a80db01aa2af43d987911002000400183950ec61d84268856f0d4a1c2446d88e70b8e124c59e40038592299a000c00300020b1a228c7490ee1013e08583cb11de013c19d802500461cc4563888281cf009401182bd15c9013e5d383cb11de0d0446b810b01aa008c010804f01ce23cc5d281130312290439840e7809e0f2c4778341118e117446582c911ae042c06a80270046008400088af0e622204441888911161e8c3cc879d0f3e228441788250f96044c0c4816501ce1f043ca87b5157a238c57688d3096a12c455a855108fa236c2be8474809f0f2c477845d1196231c06a804f11e61df4475862b171e238a027c3cb11de0d04463845d11960b2446b810b01aa013c45b80270046008400088af0e622204441888911161e8c3cc879d0f3e228441788250f96044c0b280e70f7e1f043c6879510561ed455e88e315da234c56b84b10b4e11f4278841108621144321847688a311442294aed89222bf4284839509d60c642c28b08957b0b24576839514cf0c4c1a386331185290657c88d30b0e009c0118021110622243cc879d105e2094533445d918e29041e588ef0216035406c845d1579213e447884e88bb0cbc46b80270046008439888831112222c3cc879d0f3e20bc41287cb0226062422e88f30b0e2be44698a67896212d423e855108eb13c42e0841108ea10c222ec32f0e62220c3cc882f11021e8c450880d11ae0e6c57b8afd0e0e234c55a845c94832e9c1e580d902160354477832f11ae009c01187311102220c3d18799101a22844178a410a12234c2588ab50e0e1174479877d0c8623aa22ec8b7115e0e6c3b0876305fe11742bc827f0f77214c3cbc0690f2e1eea520c8ef065e1cc44418799105e22043d188a111ae299c479839b1481299e57c8ad711a5290656b8afd11a50f2e52080dd1196042c06a83cb06362d1418d8a67118e0ccc5cf4a67969e2d0c59b8ab1172a0e5419e88c30412238c3bc851511e6234c58a8a67167d2d3e39288c706662e525a1c31b0e810f2e52080dd1196042c06a83cb169e0094011851511a62d1c5a188c6969f232c5c188c7004a008c39d872311a62d0e5b88b3e8797232c3c287810ef2233c47588f316ba0f2c4638725166e0d2c1ca8b4287970094011802105ce2cec402839507961e643f782d106260c641aa81ef169d2dce3928b6496bb1e1446780230042044c3e4879b103e2d745c54ac589322dca520c8d701aa2b14520850f06362e2439f88cb0e4a0c844634a418a1e2e5445c88b1003e0c9c199833d1196231c4618b37156208141008a4109da13ac236818500f92b1646b850f15892dd638384b0958b035408588d7158a2d9c469802500461cec3928ad7118e2dc6419879f10120b9a5a6c3e908512b1646b850f15892b361cd8b4d11952b165ca8baf158a05b41ca88d701aa)) (q (ReplayFast.packedGroup 6 0x23c04688930ea219bc3808c4d8c86258a625c89f10160b7a624c6dd0cc5311e4a1896b128e3116618879c9887022c044831b06460cbc49f89370a1a31060648124987f023404583df072a30f66188762985b30b44b1858712d615ac2a8808f011a168c61dc7010dfe19bc34a8c398ea230de1e5875e986b15445934c2d985a259c3cf8c350e4e18dc4ab4c358b0e25ac3cf84910ad6154416888330f462284615875e985b1e7c391850b185a30ce2d1873e98632284617c7a3106530b602b805506a20d2c1c94c2b97ca1a7c4af895b0e9a29ba614c08b011203c41ab8122984f0af41704c25857a0b7a611c08b01120c6c1948341128624dc078850d024530860788ae48cbb19741c14c1f83c608e260ec0b705c5306e4538c19910e204260bc88710b93056127866a982703c41a7812294e7022c044831b067629ca608c69f0d32256c4af8c0f8bc2198a539c93701e2048a417c50506821cc23cfc79f00aa15f42b4479f929615444a7859f14e61e7c4178967128e13dc5af8b2a981b20fc42a88128bd7005c00c85ea94e311fc20c840509a629c42564a8591f622f42f18a84980f176438f4b5f8116022418d8341024624da417c5a31296253c3cf896714e615ac2a88b5f126e20bc4a784f7011a0224398831b06760d0c49f893b176608e44ad81e30c4a255a417c4f708fe0234045888111061e8c3cc8837105e2fec5ee8943016e24fc1a28be1874e0f7a5cfc08d01160c6c1978b9e96bf022c044812306c630123cfc5a3129e252c0448a7301161e7c091893709f211fc2b5855100aa1cfc3888725127e15a405b858117ba25ac41687a3106e22845fd8be09067224c3aa479f94e6253c4a5856b0aa2022c044831b0b462d7c49f8c07126e04741b480ab12761cec4a58c0110121e7c4198c0b89ea2f7223ac47517b9301e5af893f063611fc27c80b717ba20b441987a30f3e20dc4048bfb12860d5449d873b18031c844ab8bff839a0b9a58ac8330f3e20241704a7381aa252c4a7847f0ad6154404580890b46300449f8a7312ce13dc26a8bff106e02ac05b87a3126e220458a812494e7252c2a8856b0b46300449f80d5129e11fc603893709f202dc5394c07927e022c0448055117a301c074835701a20492603c0d51296253c23f808b011201ac47d894302060af400b809b0142028c092831b06d20d9c49d8947180e204c3cf883f181313d426a4c0780da015c181830103ea0e541cd895b12d61d245e983830d8e0942600c08b011201ac47d8c01180e259c5c1810106c20492603c0d5129e11fc045808900d623ec27b84d5106e1e8c41684ad180e0404092835d1809301e60182cf180e10144ab872905ea078c6024c07868e3016324893a9807022c044806b11f603f408183490249300606a894f00d623ec055809b02062e0c4b384f717ff11fc5394bfd88ba22025fdc0dd09a92fe603588fb014a03f25fbc82d01ba1e8c41b84d497cf2f9c1704107820e0f3a5fac2cb0e3d2fce20284ac97e31a5437d4bef8b0217025f6c47f09592fae046808917d30d545be4be788ba200a5f2c6990ebd2f8e1bc871e97c3250c18983950ec52f7e1af873c97bb11fc2574bb3811a022418d832f17652f6e107862097b3083c30e4bd7888e153a5eac50f129d20862f5871e8f431e844104bd38e921dba5e8c08d01120d5411c4bcf843a0f325e6c4890f152f2e16682cf0039203640688a30f892ae617f8ab910212eee18d830506060e6c15e8bba885f135c217810e8fd300243f4878f91221e3a52eca5d00d12f2634886fa978f09541e94bc5857a0c025e1c6a505f92f06046808b066a0c8c5cf8946977f02cc1704b39816e2ce25dec3bd0edd2eee49f8359128d1e963d28052977315ac2e04bb792d61a644b14bb3846e08244a14b1586361cc2524c209169d1e9e23f8733816e12ba2fdc4f30bf61ccc4b387a7129e1444284893712962e54394893f067602dc3988729127e257c4418baf0f3219e4402882f112a1d54170855d0e0e2c5425847a797661e9c393894a8f4f2ecc394893f0bf61ccc4b3895f09e623dc45c808f011a01fc32189630efa1e1c4b58947066a1cc44408883175e1e8c3cc866f0cee19e445088950df61d5434a855d0ebe1d8402985750aee0e7452487a6976b0cec3984bb38bf61ccc5cdc967172b18f44ab4b1591ee22e403f840307fe12ac02982e705c21e940d282c10f152bce33a87528bf702342fd89670e422e522fdcb151736023c04585c10ad613cc559896b011e023404486430c92258c49d86ff0e021a542fd875f0472228418d8af29567023c04686430c62258c559895a975f220c3c6c799112a1d4a3c5c78d0f152e9620c84d2973715442d98b9b174a259a5d6c88317571e645d4c8950ead2e7e5cf8942948b29144184ba7974e222a58ac08d12ae2c5431b8962974f2b842574ba589e6023c04680890c86192431e89631276255c380866f0bf608e43ab831b11321e6c4428730973f0ecc1ef4b9d816e0b825cdc08d0e421ccc5cac957162a2e3e31c896290df01a435987b910a221ba5c5c4930a912e2605180fa97030d345bec209046d2dc624c84910ad12d76360820d0c312d3e1a68310957b109455e4b458936108c5a2861709e21b0435f80f900f92d1600d84230c2e18743608212967f2bdc32386391325) (q (ReplayFast.packedGroup 6 0x2996202835b948a12b2174c2e914ca1e041ad4a658f3212ee047808b0b850d6e4af89630ce6015c34787b500da22f447d806f0aa21d443bc8785112625ac36d894711461a6445087610736250c5f5874f05a224ec31d89570e421764300871f0c3206c453242e980de1e643da82e90e321c4c54242e98b6617ec3da879900ae1cf41ad868f17a21d1c3b687b50e8e015c45e88fb097631a44ab85ff0c02102c174801b07d2079c113861c897712ec2ff8c6912ad2166443885897a3015c347896300da01bc36d86170bf61fac26688fb00de109c1f485ff171f18e44ab435b8bf61cf427987eb0f6a023c0468551189e1bfc34a86bd12d6158428d894b126e11fc3a888991126221c4518831114212bc3b080b7127e0d2c1ad8c7112852cee30282e985d20774532871e910b0d5c4a147c9910e1f223f5c7eb110a2f544b34a6387362d9244ac3cf16d20c023f5c799129e22144b387b5093213ac06a84e91676250c047808b0aa2170c3c087790f0a258c4b5894707362d9449f872514c61d844528897112a31643a8895f0cf61fac4ab4a6392c6126402b88bd11f61a5434f869918ee256c4af84230e96298c5c7869296cb0af43aa831d18f52cee4a7888512ce1ed43cc85510ac2143c59d894b18521e1449b894716ca1c9449f80b706661d5444c8887100e0b9c60081c517a224ea5b2c94719022d9449f4c81816e0ccc3aa8899110e20c440382e10e0e31fe28184ae910b253c4428c350f6a1e64047808d011602242b0894b18fe170c28889370c621924417895b12762e044a34c7f8f6a15844a5864312c612643cc85b30f0e13ac4a380f1105e24da442cc7f110a250c3cc808f01160cbc49b85110b85313e047808d189d31fe442864312c61e64047808d011615442e184f30e62220c44b88950ea2313e3378700910b250c627896b0c86258c047808d0aa231fc5e5894b0f0e251c1cd85010e62220c4428897110e225445387510ec219bc5f84c7f8c86258c1948787128d31f6586895698f7226460c8300950b315c542481590462052531c71f0cc6110c5314c4f8f6a1d1c32189630f321df4627876c98f324dc07889428cc319841c14c778d3e1a644ad85e112bd31c61cd8946988717646024c118d8e1db2402c883112e201415e8b9c980b0b24394871e979715843da4bbb880a12d25c7c8bd11f61ca45e5871e95ab07341714ab385022b02539cad50ebd20ee34a8c108f6b1e640478ab30116170c3da8a731076259a539c9570f022e3a41dc7b51729204610186188f6b2acc3cc808f0116170c6158ab300aa15a44a9883b0f3215443da89671876259c24884eb10222eec49f4811892213ac06a808f0116170c3aa8899110e20444428a730c861cc44b185070f0e24dc4a380f112860e6c5e24a73988629cc4a14bbb81aa17644b38727180a023404481e30c0208e4119866f068e07bc3a88943113230645dd4c4787ae0c423dac491011e022c2e187270f021e14551894709d210443da485d8d2a1d823dac7b50ea91fae1658c748f6b03544b187b51686311a3dac893114622844b1875b11ee01fc4a182d118e2256c34f87610ebe05c41ce857100d21ed443f87eb10ba257c63ac5db18e71d3438f485d8d3e226c43988671132221c42e86730ba22dac32981a90c5e07ea638c2d100da01bc2ec871f0e821d3418586db0c31311e44988a311422264443881107360c143b081ef0d2a1a6434f895f12b6176c30c483b8f32023c559808b0b8620ec615cc4112d520ee4a98799011e2acc04580550b8615a42a8894f0ade1d6c243872700ae01543aa88991126221c451883b11421d8c3af83950d2a31c44b387810f0a258c1c98c4705a22f0459b8bf9185531c627d84d30c6210444ad8c6f8bb2185a415c82b095931b624884e895670154559894f0a1215a2635c5d903c61812559c0551566259c28a856898d31af45c74c678d3e1064632c7950ebd303606e832717f60e6c60683008947005c00d84a2987f1ed40344ab392a630fc2b7896b0b662aca61fc4f30aa230fc5954c63828604a261fcc6312d60c6c2d980550aa215a428b8c3f126e0d044a34c638b66015463185690a2e24dc1a08b9f973e251a631c4f318c330d43984c5f877a1dc262ec3ad0ee12ece1a18bb31275316e03588fb0192030c07d4c039806256a62cc6730ea1315e00c813d17ad3156545865298831de43be8c2f989a259a601c5d912ad1e662d187989783022c04483610a3231023cfc0d509b11e663cc896716961e7a41bcbb105bd1e8e2698c2f106d1e6e1bb866a8f331e644a38385127e30d43cd894f0f4630b418d85a317811e663cd894f0f9622543cc8883180624fc19a8c2c98071f2c44a879911061e6c4a7879f0b3e30b4194834116be250c49b80e90192300a629c72b072531461a48392962f2c5c627c6bd187718c44ad4c2d89f61cc258bc08f011a1bfa52ac00914aa1f5a3d1c79b0f3e01bc03585610b391e6e3cf85a30f461e6c4b38723162d1e6e2d18c2d1286161c4b5879f0ad61544621879a8f47168c61689430b0e25ac3cf856b0aa20c6c58889670f37167c3d189630c6e255c248879a8f47023c0468c3a8f37023c04688fb117a1c9c62787a311421d7c3ce8695128e0e143aa893f11320af43cd880705c202ac37f84c712c610245318c2a989f) (ReplayFast.packedGroup 6 0x33be24a85e70e3d32f60c180fc98af060c0814b698bc6185a5a2c63b0c8a282a023c089008d29c65388989064e25b2538c33d064a25c2499c6730cf6281a497c97901ba26ea0dfc01b037e24ae222866c924f131c0af84c0924703dc189491f84ba199248dc3eb19c1245e33d89a89227010401f862091f306cc47c490f92de0d5c4cf490b85ea09ac0f449078926110c299840d0981240e0e682de91ff110c1fd48fb8cc6098c33648f984be079a46ecb69079922f62f18b44916b1d3c62b48b189ea29c200ec8ed0039224646c8890911f2354447488791a2221a43fc8cd10fd21f6478887c90f723d443d487991d221e243bc8c910ed21d6460887490db2394436486991c221a242ac8c510a9214646e885080fb22f403e484b917a212a423c8bb108d00ee014803a806322cc0184819803e2062451c02d1979225e1418cee808f00a402340458052011203ec8b500f9005600a807c8027004c03e4011802201f200ec92b0039224648b801c911f244c00e4887921e007243fc90b003921f6497801c90f724cc00e4879924e007243bc907003921d647f801c90db248c00e4869923e007242ac9030039214648d801c909723ec00e484791f20072039c073003901c6038801c8083010400e403f807e007201dc03b003900c6018801c903322c400e407580ea007201ec03d0039014e40c805280d3214403447ab90da1eaa3c9c86d0f25002643f80088fc721fc3f147c190fe1f02422c89110d1210e448884a9053224441447f391221fca3f0c8910fc11fc644787f08fcf223c3f347b7910e1eda41fc89710ed208e44b88448f5f228c3d747f99146210a12dc82304b5026641180988f9b208c3e6414d90aa05323eac855108d1ef642a883e8e1321f438447b990f61c223dbc8790e111ebe43a870884b71fe412d414d8faa053204cc7bd013101a63dc80688f571edc03440538f5e014a3d4c7a900a51e4e3d5805280131e4c0044a978bd21d3454b4aa186422a82654c74d19512d1600a8b4499ef1c842ff4a7d806e29f264dc0411935315e2508c5696d717445b54c9980823262651c2d319451826390860899230d3c6484bdf8e4a2f7a5aec5e516b9039e19180e69533010454c40e5806a0392549c5e115250a8e04282a28323020c0c8418f8106063a0e9c02503a5074601281d083fb00dc0fe41fb806e07ea528c74b14a133d62f28a3e95071c5c5414cf38e8a29ba65ec25f197933be0468cee9853144c61447b38e8a1eca642c723190931ae3948c6a969b01045a64b89807a2e22213c041084d10ae020842a8853010421440478076011a53dc74914f511ee047847a819b00ac06640cf8056033a068c02b01a10ad604682b48567023415942b9811a0ae20cfc08b033d011601d80449513010454440fb807a03ea07ec03d01f9040601e810081ff00f407f4217807e085a109c03f0425040e01e8102881700bc20540d38056034a15bc08d056d07b601681ec843300fc10c4215807e085252cc74b14b11036017840c881f00bc20741eb805a07aa0f4c02d03d1079e01681e6997f00ac65f4cf18e1e13a2677c25d056d33b61688ca499d710943104ce98b8216ec0ce851c99cf11c423186fe99cb1be4232870099c711042f086c90cc533863368663048e1a4a66fc6bd17a521ce1b28cac90cf21cc4334cdd975e1cc266dc1e10471336616f8807910e201a66bc56f13b9218e44b886299ab121c4ed4cd38d12017a3d8c7b100d13346140827f05fd1eb602988510f59333e2b78ccd890e134a665c6730ea533263c6880e998f2c8c41c4cc5882213a2661cbe5079631623c7c78f0011330605582e0997f02740a880d0997b06cc0f54cbb8822185a65cc0dd12e932de5f28cb58f1a2292301c6030e1a1822659c6a50ebd32c62b5875e995f1c843a04cad8e421cf2655c48713b92dfe4a588d516fd32a61c1815314c1329e3a58664994b08241884ca3841e0c62650c3a3193f15dc3b14bd98bca2f6264ec0dd09fa135a64dc42708c211bc37d4c9987762a2264bc73114fe0b7a623c3db188d32563bb873a99270bd40ae80ce99230ec4076831295372a6c647c02f0c0921de43b8708991b07643004b87807e2e1a645c6c5077e1dba644c02b005e131a643c3f1088d3216248850b0989320e40582e0990306042784c778a92152c1fb844698e317242e58a0e8f63223c3d84c6987d6111a5cdc02b005e13223e1c2e91735038e03480e30f6e21b43e14bd5877a0c625e8c2bd14ed2ea633a8750967719bc3a84b0d8c4e256a174c7b50ac20ba2442cb2110b50ba644287eb05d2256c3cc808f011615444a58b0d0b8613cc28d89371142256c23f8419011e0234380866f0e7a2ea444b883909ae037431a894306aa24ea586c78105d2256c450c62d12c52216174895b0e42189c4ab4831811e023435a8b0c85d31fac3cc82e90f6a1d2c5e8896b0ac2252c23f85e1099a023c046805711f601bc2a884f517aa1a5435a896314ca255c3908c690b661e143a089470eaa22644498887114620c44508b3b0ec224dc1cd888498d31c84047808b0b86146c49b873d170a2cee45e88fb095e12b405b83fd167624fa532c67b14c930465d084ac9803221c4184bd58bc21d2c30b8427093e110c33686630a9e0e0438f87210d261e0437f4bd18ef23042542c47f09ea)))) (q (q (ReplayFast.packedGroup 6 0x390c007800d001612d443e82bb005600a41cd8e5f09e61cc4440888d14a61e8418083cf01aa062408d4e5f805600a409281210312035444a4e5d918a38e61588238896b12d471c4e518a922142725c50f16f31e145bc4e4980b600a40168e37846a08e414282b69b030da439f4b0f805600a46c044b59c961c44007800d001612d418d87410a26392443a44b58e221c6c64788e11c9638dc46a84051ca220245708e5d161e231456d8e4b1c6e235438b871d001e0034005836906aa21d428184b50aa2154c428857d0a92143c70684ea961f1c445874e5d8e22392c71b88d5001e003400580b71182144c3a083691ca72c3c42a4e518e221c6c64788e11c9638dc46a82bb001e00340058e51016e2304289874106d2240c42a4e5185760b82725c2bb001e003400588d91c96394446a82cb10ee394c43a8e5b11c210147154e5b8e221c6c6474e598cf6395e17088071c59394e388851b1ca61cea72ac66f0ea5394e006800b001e394c1b488550e221c6c3c0801d191e18ec4704e538a36002c0158029024a04840ca82d10205394638e87110a2a3222727c55b14ad39363de8c9c9c9738e418d87111c960e944604e4b801600340078e498642390a5f3c47f09f202dc5f38bfa981b13e46064e4790fe0b244644e45884e18823bdc3ad0ef61dc2721c2d110fd3906645807c95bf2b7c2564407880e100452b4e3f8cde19ec30388e09c7b1ebc4494e3b88d2153271cc2cb119138de38e87110a1632226e6c5091b9938d6345805e9c6701743484e31883610745254e2784d6389a717c47f09f2370a716c8990ea538ae23f84f9016e2c542584e29890e1eda713c1530725389613083829c471c8c2654e2184f206a411e4e1f8e5238760f1860098f70e6c15e8c7b0ea5386e0c683d29c330c0424483990f61385e38282de920f1d2c24987bb0ac205442a489070a992aa6387870b1552152270ac5cf057e1eda6a7c5e11a9d384e34187529c230d2c1884e098072296c7044e0f8b321b443ba4e0d82f603ea705c5e30bca21e2704c45902e2291a244c30104fa0c0a209c4890826135a703c20906aa08d2702c0ad05820b826c4c7831b11380e0098015007938060ce81249bff15c43574dfd8d6a18626fdc02b005e132a6fcc4ed08da2d326fbc50709fa27d26c2c5151b0937d62b8875e9be715bc4f64df187d2102a6f7c4810a5537b604d80cc9bd70abc37e4a7f8a0a02dc5da8a7f05c137a627b8d5e98cb10546324de78c6e264a6f2cbfd0e61378e05b810e9a3f1e1468f4de182221f344204ddf8e461c844ef4ac38f0a2b0a536c4830bae29b26eec7270f75376e2588dd995c21ee25cec3331739375e2638dd587d210323ddc4930ac213122bcc7bb0af1374e1f88467084d37463af8be50d3e283a6e7c5890b0a356a3ccc08b011e1fac2e044bb8976022c04787990b89373624884c4982706742888c129b9700e401a84d69b93174441f4dc79a5a1d8a6e2c3390662275a6e1c0b70961370633f87529b7f09643a94dbd8cf21d4a6ddc4c11b730fac2064db7890212b26d5c4131b5536d605584c89b6714342624db1900e0b826d7cb23101d36b6390840b0c0d36ae24484d29b532c8c57d4da78a16124c3918c85098205441f48b8b0a8e1d2c23384469b2f365c2a24da58d0e17fa6d1c8f90cd5368605c8bdc9b3f128416a871e9b3b28642e58a0a9b370b4c6ccc5e90e3d29060f78a409b2f05fc2a64d95842218826c9c4330cc505460a8809d019936462268a5a9b1f24fc0088015002621da691c7231a4521362af87931099363600988549b17004c43e40e781ce232a6c4c7211591361e3528a129b0b0d44391873e9b0702ac64240218a1614644bb400180460084000810e9b0303c40904d7f838e295a6bec409098135ee24c85131a8535e624280b1095d116e2ba845a8f2b15d43ca86ae9aef17843104d75935e1a7c4d54d73935a1a644d74d71816a044a6b7c3fd0c0935b639085d918de108c54d4afb901e2294180876301aa2bea6b5c47f13ed35a616982d510f5359e10784251ab51f06398888315ba2e9c25a8d4b080e1e92072c30119a21f040724d658d3e27426b1ca090d32281a6b0c9d30d3227526a6c3671a99120e24185d50f6d09162f48245194d357e23f84d49abb11fc3db4d5b802a004401f4d598d0e18026abc5db0d16181a6aac5d90c01354e2348c689aa309ac0f34ba7974e1cc26a7c6b50c2d3536289873e9a97120c242878a9a93123c0044d4792b2248452e4d45892214346a1c0f109d5350619c87309a7f0ff469ec6050bfe09b40f34d3b85420f3269cc0f1062534de23584449a6b008c01282e29a67084c698c01b03622a6a697cabb0ebd34b63d088ac9a571744352883f114a1d7a694c46f084d349e24a840907f534962ec85fe9a471464690c3570e7d347e39185191a3d254e4a980150022004c4284d1f86ce1cfa68ec3570e791f063e08c3e9a37101c2564d198fa2291a68bc48709a9345668a833f066a261a68ac98b06722682689c5990b360052688cd0107ea13b2687c98b0c762752686c24f1951342e4e08675137934260bf813e9a0f0a3c14981c29a0b08343104d03849e334c3324d01808200f42764cff943619d45064cfd8d2e1942499c933142e19d45044c8f805a323a67dc02d00560bd267cc2cd0e3d) (q (ReplayFast.packedGroup 6 0x26273bc24d070539c63d487e303a117c636885f096432c8440e4e6f852a0f1a03ec27f00b2002c1ca87710ede162c2c6858100f9397e12683bf070539662a885be9bf70e6c15e831d114e22b44038c190f420b7c5e782fe987b154c2b78c3c9aff0af418e839901c20c02684c1cb1afd10562ba841509a533461b4874097ef00bc0158e5e97771d8c5ad85788f7317443dc4b159b521d5252acbb105c101f6684807d051e0e0a217c47f09f202dc71582e11006202422e8b6f085d23060f8805b00b20b6c1c945a9816e13e458a87a6876f140c5dd43ad890213e43d3856f17ed07c6006800b001e16a4478838510ee23341d688f51182223c39182bd079222cc017802b001e003400f800b076e14547378785098e37ec3dd887508fa12442a888510e7e23642b7836501ba215427e804317f620e44208b77104620fc3e68815177e14ac294810f022239dc18183e7012a06440f88a54918316a447888c119a22382406c10f101a0c0a668c7850e42003c006800b10e6394a460c5a911e23344460851b1cdd3346466800d0016003c2d488f1070a21dc6688e438c822152700c0b71cad334605b8321057a003c006800b06ca38e472c801c8b533344007800d001616a4324885498af2c8c72a4b9b8d561ec2472c02f005a18cc47243a387460c040b787628b5339c42a883ad11ea2334191800f001a002c70084f30e62220422e863d11c216a428485170e4e236443a8b9b08fa124c7218bfa8b5323347388e010c7a238419184f30e62220c2a882bd001e003400588d50aa621442d4874f04fe016c017802b00520034005802d06c60674288811b11b2040c62b818108fe01dc09d883f070615242a585c704a21c3c32d86069c03003c006800b1c0221d42838e791cf718f44704e798646396e6a58e5a9cef0e8c06c83009c030d8c7004e758e622ff426b4e719ce22332739c643003939c6191802f001e0034005802d1ce2223c31e88e10e4e2c14318886c9ce314045954c8989223222737c3671c0139a62ad87509cbf37ec38784c295ff2bfc1704e01805600a470043b7805600a418d832106462304478851b1c010eb61d6877f076e2f4a726ce4d1025391e3a487749c8310a427843b79c8e1d241db4b09805e00b431b862b1611239658288e4876f0edc2c68e409c8f391c36286cf1cbe39a2736c7af110139a672386c50da639a2735c623003939a6007800d00160074436862311c1391e03e86c30d9a391c72fc05b0d1e396e017802d0c05391e03e800f001a002c361801d11c21b44311886c9c831dfc3b84e3f8a1213a2668c3851191323e3d083cc91d30f3c0a4814717b912d614f83cc84ff002c007800d05a223341658877096a21f4191827e8f8316043b845f18da601f213fc7c111062c8c3a9800f001a002c13f801d0e221c6c186c02f005a38fa13fc30d0e3a1c44017802b001e0034005827f111e32242d984c884ff323c44687a11102294c569888316ee2c8c186878711a223a42f888f5001e003400582bb117622cc00f82cb05a221dc46687550ea60e6c18082ff05be0f3c0a4855b0ec22d6c0b2827f04b22972647c30d0f0e23443e088e9801e003400584b510fa0cd41948e4687430e8466887608be31df41864359849a1992186ce5f1cb623842f88717061a23d43b7876d030a0aec38d800f001a002c441835911b216042c5885100fa1114243828d0cda20fc2e588e886b317c438b876f0eda06142cc8e40861b0c3418d835911a217c472f888114a6003c006800b096a21f415d87110e36323c47086250c7e23944628619172e07bc4668e6387360bfa72fc30d06361f022f8c30d063617c43e0ce691cc517c61ac88d10be223d434a888115a60b4417e88cc8be3003c005800d0d7a21b425a887d0e221c6c647862511c10d66734830d0636003c006800b096a21f415d871d0e221c6c45d88b3005e007c0168e5f17362354398888311022b745918b771cd6181c4708e6d118a0d641b1887710ea384c05b8bbf05c617c40e4855b0f8139b6470800f001a002c25a863f10f939ae007800d001612d443e831b1a9719bc66e45f1863622ec459800f001a007c005835906c621dc43a8e13016e1e9417181c91a961ebc2f884b09cbf397c734c00f001a002c25a887d0e3a1c44017802b09e6399e2638e658a022352731c00f001a002c25a873110f9397e2a8800f001a002c25a887d061a0c6c5954e438ade2142186c00f001a002c1658877061a223c72f8e43110d39860f98a469cbf003c006800b096a21f4388802f00561c742648551191213cc72ec33516550c36721830c9c7300a40168e389c87003c006800b096a21f4388871b005200b464788e10c7e3972587c5010e610c36006800b001e0b2c43b88d1096a21f419a82bb061a16a653f8874861b0034005800f059621dc4688e4311ea398425a887d066a2c3c186851111210c3658788d1001e003400584b510fa1c5c15d802b00521cc4440888d14a611743d085a9023603546f4856b0ee20e541868301119916a638b8189079e0e542d48770961f2344007800d001612d443e8717005600a4092812102ea035458788d902061cc418688810ee211742b58de8961f1c5c15d8b6d161e0e5472f88cc9cc3003c006800b096a140443e4e43801e003400584b510fa0cd415d8a7f1182) (ReplayFast.packedGroup 6 0x2c6ad4d038016340a686c00b1a1901ce005807280e3002c038403d801600f203ac00b00e900fe005803e9a03002c680404180160102489c00b122534460058d10953b002c54e4ca9801632a2669c00b19a5324e0058c92953f002c54f405f8016017a530c00b14c12fbe047808b17dd3a2e0ae84c49d1315bc3af4e878f420f4a73dc00b0e3600fc020862b1cf539fe322863710aa078c4344e79801639e273dc61d10d939e634a869f122621b2733c577073e1d9a732c00b007e0104312886d1cb7178435a861a9cb3135c22c84d483e313540f8810c9ca70d341d38cec9c93002c01f803d05760af45ea887e9c8703e41894d858f0a361271cc72315592fde3a685e10d960d625a0c17b01f923d62b78be48dd31ba42e048f1839e0b9a470c0d50631087e088821f07a123662ac87548d5f02dc173402981f20c6200fc0b305cd003e2ba86ae801b121c47a400b803e2384007800d001623644788e43003e2384007800d001600a4313886c96131a943b048f58ade1352476c4790ded236600f8e7a91ab18ec42a48c58e462d0245dc3bd17a517c639185150ef21cfa13fc39f14b901f62b78762805b146c090402980fa00a40168e06805f03c428884ec805711fc26b401f80fa003c006800b00561ca4390887710fa00bc00e801f17ee0ce446282091c7106462a284710cc5016e1e48392803f016c007800d001600ac390887d005e1c9c46a807d04fe0c6418880d5063617c400f88d909ee3224441888115ba2c8c22e8d5f0ad623b407e834f0232045c3c48e590ea9007e005800d001e00ac2f888f500b601f413f831106360c6406a872110fa00bc00e872711aa1ca443b85ed1176007c0788875016e141439888831102222c5918b7715a62dbc6e0810d1c9215742ad87a914b61f8c3ec816903220f2453f8b091ca30b9c15f821b03a105a60b381690ec53926015800f001a002c390887d00b601f413f831106361c9c46a8505165517c6015800f001a002c390887d005e00742f88e398c5621b2476c00f001a002c015872110fa1c9c46a84f70e5221dc387870b00fa03b40bd8875016e1e9c74085511ca117c6015805b00fa09fc188831b06320354007800d00161c8443e872711aa1c342f888d908fe13dc73a84110c3917c6015805b04fe01f418c870b0e1a03e42f8862109ce1dd202dc00f001a002c015872110fa00bc00e88ed00b6191442a405b80b633ec03e8029005a3924183823299f70a1c15b48ed874e01f2468c34f11d923360788511158900be015872711aa003c006800b0e4221f43948877005e00b4301866f119a234419a88b2991313dc39848cd801a002c007802b0e5221dc390887d119a215419c8bf780160034007802b005a00bc301866f0e4e2354390887d1167140466e405985220852015cbf7116623c4015807d00b601646c48392805701f413f802b005a0d2c17a4bf780b600bc01686030c0a176c3474bb98ea62396591881c9167003c006800b1166239442a4b0980fa09fc188831901e20dc2459c00f001a002c4598887119a2c2400e48ed81e22e62466c07d069a38e2459c00d0016003c4598877066a396c279802f005600b430287191ccd2326315801c916701f413f802b005a0d1c17a427384fa09ca186c1ab1cf109ce13983cc80fb003c006800b19f601f4279830d10fa22cc72d88e091830b14242883e9167003c006800b061a18f443e48518126295a22fc3ff14ad0c36007800b001a2304464827f005600b473241f183122ee203ec00b001a003c46088c919f601f4392887d1912220c591845f0ea901f6005800d001e2304464827f005600b417a8851003a01f4186875280fb07c446888cd00fa23d41cd8cfb1182232444c889f16c61e8464483cd11e20a841af88c490a333ec428875511322d8c6448aad11e1214646088c904fe00ac01682f500160034007845f1ca623c222fc8cd0aa22fdc46a855b0aba07c4468807d11ea0e6c67d88bb1166007c6448883110222345918ad30f421d4c3b08b5b0ec60f3c1e6827702d2095c52e407d8016003400788c1119233ec0f880590e923a242a88bf711aa154c73f88510b023a1c43e8c89111a1e8422f8e8b11da1df403e4e8b8016003400788c111923a242a88bf711aa39fc2a9885119f601640f885811d0e21f4644888d0f42117c3a98e8b0cf61ca44704e878e921de41638e8688bf003c46088c90ea619bc2c0874919f607c4468802f005a3a3c1e788e103121ca430385bd0e32176c2a2845f088d3a3e67d81f111a21d4c1e7867b031223b43be85be9d1b03741824e898eaa39fe67d8899113e2d8c3d08c8911e23a2473f4e8b801e00340058e8b061b19cc33d830d10f2176c4704e8b801e00340058e8910fa33ec5d78c889d1323340f888d1073623d43a4877900f93a1e2df877102ee067a742c4f917f533ee46088c903e22344466827f06360ca467d872511e1399639282f51ca70d7c7294c8984fe00ac01688c11192399417a81f111a2003c006800b0e623a14462835d10ea13fc6444e658e5639943984e858c7e23944704c89905e2244644888e9d07154c3aa4e818902154c2574e7f918223240f888d104fe00ac007800d001600b439282f506be21541e682a1155a23b273ec1cb05bd39e60d182de8fd31fa40fe425585be09541e640998162))) (q (ReplayFast.packedGroup 6 0x254c2a884cd094a023c0458c1f0b0214742de4ee78cfe3372766c27707993ae606d857709a9116e22e8ad308b5307e60f896a9d6f128409e874f0a9132c647b807f073a0e7c5234c1f894a1cbc1eb84cd0a3a186a5f8c67319b912ae49b84ab12c61e043c38967128e2c9c4174bb391ee01fc0078a4717430e743588760895724dc59384ab12d61dfc3bc8947105e259a297c731176618ac4ad44ab80d601b403784ab12a60f5c23f893709f21294586864314ca259c4ab82e90e422ad429787511132300425687a707fa24fc30281e31077191c49d452f961a19bc339895f0e9617fc205849f0886151441d8cb0895724dc255896b0efe1de44a389671d9a20ba255c3d7126e13e4046808909561e143c3896712c618dc4ab8ecd0e6219245da831b183d12ae1eb856f08fe24dc27c89470a5e255c25589670f0229944b144ab91ee01fc4178341095514be49b83d709f2251c5d0893f0116147c3da808f099a01bc035875b0b3a16f42b784a50a3a1ca41eb847f126e13e42668b0d00de1e044b18c6712b62ad43ce875f17ca250c34a895f059231bc3a68a9107e6109a1ebc937011e022c036806b00de253c3f583d712ce143c75b85bd0ef21e142b5857d12d6251c4a98553090214bc4ab85030902154c5d0893f0e422c343a0834b12861e7455ac8a7114a300459184ad0ea20ff455a4ba18aa62e5605b87998eaa2e84740452f9d6e1e044b1850314c90f5e1eb8b9489572e9c441888115a614bc3af43d79dce1fac4a7808f011a022c036806b00de0f5c2e087990ad615f44b589531d06224c56986430ebe2fc44b143d7926e14144a784a5161a01b4035806f07ae3374398888315ba2c8c5bb8e830eaa254c2ae855b093212ac49f87291d7112ae28288f700fe22e42558ed89dcf24dc3378ee687af24dc18d833b06860d04197893f1276251c4a1872903c60f5c164892319253b9e282808d0112337418d833b0686307e49f8c1f12753b9616b884a9dc7250c770c39b14ed3b7e22185449dbb212c2138bda9db71f5c0c74c79811e022c2de857d0c36253a539c2d1161a1c7c5398bf919452d7e1948b5f068231e276cc33b14fe02dc5ba4ed787ea10a276ac25707993b4e0c583ce9da32ff46444ecf8e623b364418ecb96463a0a764c5570eb1300e7418952961b2c344b386310c7a300a763c6a51d8b30c43af4bc980da01ac03785530b02254a5c7c64312cd0d6e339835a961b2c344ab85d912b6228458689570bb617644ad8b8f09e60ba4047808d011601b4035806f179219bc28a87810a1e17044a586ff129e15ac23f86df174a2fbc41c895316463a462a987509793023c046806d00de1bec38087770dbd2c36586863912c617b45c7808d011217842f28bc90c26190449d8e910e7208da5e4c08f011a015c5e448e591ca0f3a5c7c4bb1d8e2e3c25d8ec51d8f1e044b14ec58bb6257c25d82e9011e022c33985bd0ef215ac65b896a9d8704f42a64ebf89823aee1f7840c9d23015c5ef81eb1d213ade28784ba8f33253c2c387988c3713ec30d4eb3811a02241048353046d3186045808900da01ac0378123023a0d741a980ab1b1e250c15e8e5694e70b443a68cef0e3e125c42547c395a62d4a30dc63112b6186c2ec8b948c372e54318895b0c3603543e1873111022b4c22e8a731d6e1d7c34a8d4b1d6e13340378c610e4e17fc2048cbb884e185a630c94b08fe32ec2694a738c62256c30d80d518c21f0e04580891d65186e318895b099a0234045808900d6186c4a587c31912192418d8bb3127624dc11b81250246082475f47c38f86220c5398b231d751f0e30d894b0c62256c266808b011201ac34a87c3191218f4324831b1766255c49d89370bb22e5c760c12502463afe04d81028f871a5423f895b1102117426a84d71d6e104463787c28c372f2c30d4ebd8ea23ad633786fa8c3718c44ad8eb71d7a135426c847d0e0e104475f888114e6294c34a84cd0c7a19244ab893b0bb21c9c5cb861b0982250c0f784091d6a0c0a75fc63112b61334046808b011201ac398864906362ecc75a893b046e24dc00c82090206048a75ec08f011a20e43c88b23114e190c4b1875f0d2a395437d4ebb8f963ada75cc74f17e93ade047808b0ad616f275ac08d01160224036806b00de0c6c5d989370246049404d81030192212c1078d8f046e0ce449d4eb38636048c5d989369d6311fc5d24eaf8e5603242624ead85621be2755c3550e79016618a8059062530563a68c149d4b3a9417a4ea987160e3402f4ea78e520b342ef82f50c023a960ae8ea384de017a52fc5e90cae09b452f8ca894af0b5c16c887e89570ffc25582e705c209640d282c114ad3a8627c87a68fab1f544554d498922352274fc7210bbe181a6a4c7230a161302560c16100bd2ace2468d488a5f208c2948def0ec6115c0b5809502862aca0a2c52f0a5205ac0a28ac09d3b081c30c43b58da60ed43b74e9b9286004c008801510fd23063b08b5b02d209dc523486b91820b0c004405380a621ac34245ef8bde385a71dc4931c762e2a74cc0a5197921d649b8013002a004443a4e97857a0c7417f4e958e3a0c4418a818101f93a4e31689ae9d23023404482329d1f0a7c52e4aa98dca0f4a005c00b1551373e0058dce9c07002c7014e35801638d2555c00b1555359e0058d669ab7) (q (ReplayFast.packedGroup 6 0x14244a7851512ce15ac28b893709e614bc4408ad30ec60e544458b6f11062c8c28f808d00fe22e459383df06361d4c33e867f109a052c0a48113021a010c06e893b069a250a174c103129612ec28a8967189a040c4a584bb0a1201ac037808f0116087c2e0859d0a2a1e9a10fc1031796252a081c103043e023c045806d00d601bc23f8481129e1fac4a985110afa16f2081c83105d2251c10f8b030a36259c044888315ba087c581851b12ce040c2a887b518992eae3b1885d82da13523dac2e9128e20c410f8b030a36259c42e896b011222045698511094a023c046808b0f0e33a42b58763072a0f7c627831b19b90226046808900da01ac03787310c6218f4324831b12b6255c49d8b810472250c0f183231b1d040e41884ad1756087c581840512ae14444a78bdd0156146c4b38c4d043e146c4b3851110620ba44a384a5011e0234045808900d601bc3c38b2719d21cc43da86310c920c6c380895b1276046c3438b81116a040a5d5c21f1606146c4b38511129e20c4047808d0ad6169c321842d12c61c04269866f16bf2eac41c4b0390620ba44a3885d12d6087c047808b011201b4035806f09761e143c3896712c6186c3f585bd18f215ac4a98553160612bc055812506c6191449d4b03905a3004569889916061d7a418c2e9128e13cc25d87850a02259a174c21f16be13cc288894f08fe2fac4418b230f262b7420182e88f2715743aa42e997d622343d0821f16be14444a784f308fe21744b582e912ce220422d8ad317c2041447b807f1172300c418879314b61ec43ee8cb11766063c3b0895b04ee0f4419f832917dd2fae174896717d630ea418c8f700fe220c4408b2315a6116c3a987b10d0619e433f839d12ae257c4b1876110621ac44ad4c03843e2d7c288894f09e60ba44b38be1020a01fc45c87d70f4a063c601833f065224ec4a186311d66256a601cc8919ba223412b8e868807156c20184ac96bf21744b582e912ce0f2410f808f011601b4035805700aa01bc30d87eb18f216f44a9856b0aa612045af8c030f3a31444a14c0390ba25ac17489670c361fac035806d00de31e44a98bf98aa630c25afc61b129e2d7c0458089024a02ac2808ba685d321744b5821f094a2c34047808b011201ac03782e90a3616f42b58c4106c21c9409280bd18060e541cd894318520b24188859d0e9e1c7c29f849f070606e44254be190ba25ac1cf83c9043e023c046806d00d601bc60f8c0312ce2f843b188a7114a1e445b18b2317d6256c5fc894f0fd6144425d8c790f12254c2a98ebc9807022c10f851b0112129442e896b05d2023c2de856b18820d8409180d50ec6229c45287911806253c23f8c0898072c8c6014c4180da01ac0378d8f18820d5c1b48943127637ec3ce4c418116022402a81250246026c0684c1f90ba25ac1cf821f011e022c036806b00de1a5460f896705d2146c25d85bd0f0215ac4b18765114e229460c87911646300c4a78c411b1e29346bf895712861c8470cc3570e81310623f808b01120d8409180d51811300e04582e9011e087c28d85bd00da01ac037857d1805307e34a885d12d60e7c10f806d00d601bc3b088a7114a1e445b18b2317c22fac4ad8bf9129e1fac2888c7918052fe623f84f717492fae10f8beb129e13dc3988a35067e2fbe4a18eb312752fae10f851116be2c3a5f0c85d12d6087c036806b00de15dc2b9894f0fd6254c2888c7897930ca41824b9f853a3a3a58bc39507992176620885c960f1df4626493f811e022c4a787eb0b0e16f242ec21f0976146c4b38c4d043e12ec28d87a7962e259a255c3b30ee110be60083d791323a0a10fc42f12d6087c49b83d709f212ac3d38967105e2e7c39847a7885e25ac10f83d708fe24dc27c808f011601b4035806f05d217045f7856b1792254c765883917f6250c3aa889918021e9c5a3893e8957087c4418b2310ba15ac047808b09552176440845d110610bc4b5821f07ae11fc49b84f9011e022c5fd894310ba17043da874718bd2176591842f12d601b4035806f0b02300a217c21f011e0234045842f12c621742e0856b160e1d7c34a86fe960f087c2178963114a2c8c627875290bb129410f84bb07ae1334174851c90770e5442e442f87ae087c25d84cd094a10bc28e44ab8f961702217c3d7043e24dc047808b05d217042558947085e1fb63928b06885f01b4035806f1b1e1fb44a180dd057a0c8421747ed811a022c1a88be0895724dc27c847f0ad6319c4ad806f00d6129403684ab1b1e228441d894289570f243ad84cd0e4a01bc035859d161a01b402a874f05962a44250849f17f214fc067884b084e12ac17a834b0c3a0f1c0dc838289570b2c036806b036606c41c18ab1078d087e1eb847f126e13e4255855d0ab6307c4b387790f0a1e044b5894712c61fb44a188a1043e24fa14fc49f0e3d087e1cd832701ba2c3447b807f1172087c59187530cde19ec33f895714b6387c49d82a1079a207c40d8c190f22116c1828eb91cc1087e1cd832701ba1f1c407881d1072229418283cd17f6135c72c876104e60a7c34f821e91430c9c05b82bd15fe3b823f6cc1f12ce1e044b187ed12b620ee5f5883a8fdb307c4b387811141087e03f88f711721e9470c82c30f5a1fb452d8e09148e0c140c5821f03f9307e1eb872f00d601b403784ab0aa6) (ReplayFast.packedGroup 6 0x1c844d48a4d135d32de3928721135219ec2b58cb69aef15ac391872513461c844d4869508e2357c6bb89b30ebe22945918def0aa6269c2c18d8f0d821b2c705c9330ea537be3a88ba90cf626b435a89ae9aef11c42c686d31b1d357e3928d5b8e42351e68289a89a4f09bc0f54d118d7e341631389aa950f1c943858777150e1dc436286c30782363a674ce3d0ea1338e18e8331131132c602a877118821db2650c46707e21112645c9af0c5a26aa63ec0550022380a63dc1cd12bd31e607784ea98c308141884c5b80aa1c44386824d1951314e0ae839298a30d541c181b90429313e366876c83e30af423f80dd016e13e41908a77101e204c56e8b6f0f7a12bc2a881f095ff2bfc53b4c4d8ef21c2c5b680550e1e1c2c287858709d61db46788c4183022a2261dc29314e530be07c84ea94e701545394c2b8ff237bc093838294ff0cec53f4be7864e3b825e8c2bd17cd248e1908bd08daf0b5449146d58daa01ec36b486b8e0a21aa614c5051db1309601c8e3098470c7463d4be786422f9a25dc3ef0975307e4718d46982b0cc473e4c118e323442604c6c11d39300e3a68e5e97df17946824beb8e92322a5f0c5e918292f763a58ce297971b1c6bb4bc18e421cea5dbc5dd1a4d016e233805a8bf317e475d4bb3814238325d8c5e11c152e3e02a8013002200544364b878e161c34543846d0c2d2d0602a8013002200544434b0d81422d02583c0550022005400989129607060c18c4afd933608245094ad180aa2e1a539c0131ab525ae3e6883492cf2ec44af49638dba1992470c8e109ad257e18e8c2492b70fb4248840a92af0b5c38f42e398223a0a056c0ad05c5253e16c871e9297137439d494786c21d024a1c4270c3906fe16881be927f005c066493b816e0c8417049378e4e23da48dc0c906ba0bd247bc51919a122e63a4871e90970e6c74b483185a231d23fdc24f0cc91fae24c8ad08f4f0804188461b802e0342151c399079d09d61e783d304ea0a8a2fdc33b19b914be00b81b119250ba615e8302843f006c21341bf877a0c42086c0190199040e6188760811f0064206408d84ae0f4a045c39f0ec502261ab80fc80ff0b24708406f893228e2036c8a70f22357a035ccb50ec1016e1f8842880af05241e74055811230ac081894b00fe259c28a87231686022c10f808f0206252c03f89670a2a16f42b587230eb602342978b0d00d601bc02a8057129e1674249874f0ebe229c60c87ea80af022c10f808f0206252c03f89670a2a16f42b5808d00da01ac0378c8501561d7c45388a5100e2c8c02d8943037e087c081894b190a12446a4872301121e0428a8b0d00ae0b2c0618c5b0e3e13b43a683e90d1e212c20681dd0c01016e081894b092202243c089630e462c3451c874d02190156081894b126e2f0402a805700b501fe046852f043e040c4a5808f011601b4035806f00fe253c2848c230b7a15ac3af88a7100e2d8c39886490a0e18c431e893b126e256c4ab8eb30e4e250c6e680ab019206fe6138d8e80ff02243ad852f07921cbc3c486e1011a040c4a588f700fe186c27d8517126e0d0439888831102222c4468b2315a62dbc3d0875f0ec2399c2ba856f073a32c43d888430ff606fc3aa844d0abe014470d814b02922bf415141bf820617ec4a5408d8a5e0224081894b0d2a06fc38587490e9a25ac4af869912c61e044b3808d05d2253c30d84fb0bf7145c49b834119b90ba6297821f0206252c6118dcd05d224dc2838cdc85d302ac081894b00da01ac03780c905d2363a046c08f011a3ad2174c52f0206252c61185091cae0af44a180f10c92318449d41bf811206fc4af82e912ce1de43c08bb685d306fc4af86950a5e0f24044821f0206252c586808f011a022c39782e90b7a15ac2fd894f127e308c4b587890d4a256c3d387310c92141c49d89370df6185c33784e718c11e9e081894b09222c34441888116462b4c3ce894314721c9c57989568bf7022430d8b0712d50ba60df895f0a5e0224081894b09e6145c49b83410e62220c59182e912d61df4665896285d314bc081894b0a2e24dc1a084f30a12253c398888108ba294c56981bf0bf6257c34a8b0d00de1a9435686ab0f4e256c17489430e3e125c24a8edc85d323dc03f839b19420ba452341bf8d2a06fc044878112ce023c046863d18f91fae3d3871e8f6b121c2b78ba48f4f0aec1688ee2837f14bc1e4808912c606fc4b58779171d06fe34a8089043e040c4a58b0d011e022c035806f0eb61e2428a87230b7a06fc2ce84930f76130438f809f09763b920dfc08b043e023c2de810312962c34248857d037e1c7a297c089128e1e143c38c2e837f1d3410f810312962c340378711037e0b64260884b0977102448d42e991ee22e406e832f08260c0416182c50f1d0436665895e8113087c081894b011e023404584bb0b8213cc28a856b12ce0ba42c0896b021a258c3d389470a5e02223d3c10d12c6023c045821f0b820ba42c0896b0206252c25d851512ce145c49b856b09e602341a087310a5f220c4408b2315a61d7c34a8e550df90436047808b043e1704174858112d6040c4a584bb0a1214544b38517126e15ac279805700aa14bc4408ad30ebe1d8c5f2869f072a257c4ad874b021a251c3ce894318a629ca086c08f0116087c2e082e90b0225ac081894b0976))))) (q (q (q (ReplayFast.packedGroup 6 0x32de35289ac990f1e1c7564c458fce1f7a5f9c643135d2a1631889aa921f19244c347a38b161006361876c82670a9437e400b8e4a35dc4d78781001503d607a807080171c343928d77135e357c20089ad0d6a186439189a30e4226a400586f70dfe19bc14281331b1e2af46438a85134904ce02a87251aee26bc20089ad1abe1ad400586f719a61a243d1890f0f6626cc688856f134a143c0c985c2801701543d1870d0e4a35dc4d78d5f080226b435a86191a9e243c3d989b30e46268c39089a90e1e1c2c230800b0cde334c0998cb715261d4414588991b1e04b4600854f134e15bc24089a5188a2fca099c0550e4a10044d68d77135e334c6af8d4f08c2243c387870b07e211146db8549025e04cc6c78b5d10ed36de02a87251aee26bc20089ad0ac6334a005c0550e4a35dc4d78d5f080226b46a784610e1a1ad4487870b0cc6199437c83f104ba002a543c18101511e8e39287a3134a143c5434d119a22269a543c055150e1c943d189a51aee26bc20089ad1abe1ad43868d4f0846243c388870f09d603d40c08d0d1a012a1e6af87251aee26bc38687a3134a2af420089ad0d6a18645688a86988b1c946bb89af080226b46af86b50e1a353c2118abd0c32243c39189a30e1e13cc28184eb12de03ac0778d01041a363a3d1c7250e46268c27a8725080226b4487872313461c3c3858c450e4a10044d68d77135e357c6a784110e46268c23f87a2990f243c3928401135a1c8c4d18553196e11044d3400b888a321c0054d11825e002a682c17b03020e0a678c47f09ea2992622c5510aa632dc4d38c870a912e1e1e08770921f1c9420089ad0e4226a45c38c45121d0f2e3a883cb0f39311636586bb135630de31189ae970f1c9420089ad0e4226a4388870b0e1a30dc337867b0cc619945c389af08d233c46c78183188a34144cf831306a20d5437c825d0565341602a87250e161c3420089ad186e19bc3328e31136638442b582470eaa224c569879d13420e2402f4c458e4a1c2c3868401135a30dc337866308d233c46c781830e4226a433d89af170e38c44d98e110ad61c4439a878306262684622899e99e31c9420089ad0e1a1c2c61b866f06b130de3928e31136638442b58401135a1d444498ad30ec60e5462d890e985708145a74b87830a1c9420089ad0e161c34331866508d20a346c74a8b8e6e08da543cc5b1b1d10063928a871c221c844d4867515161d5c3928a87080211c46bb89af0d8a363c2cb89a70ed61a5439089a90cea172c44d889310ce30ac11d865295171c9461b89a508022a1c6bb89af0eee1c2c3b7818515161c942008a870e46268c708856b1aee26bc39089a9170e22c44d54c378e4a10045438d77135e1ddc2cc859b15172fac6c74a878e4a35dc4d78a8708031c9439089a91a0a1c946bb89af0f021c844d487231346383471e89b319e226942008d110d2a363c61b89a702761c3c385854f0a9210cc2a88a8f15162ea261bc5530ade30da678c7251aee26bc3c0872113521c8c4d184051c1a38f4325870f0e161c3455e850f1b1e13ac678817b02ea03bc21185bf12de154428184471752153c44c89a7180236da72ac50f09d138363928721135234143928d77135e1c844d4870d1c1938f602a8725136635dc4d7864b0e421c3472a8e610d4a26ac30c890f050a1e0437c8e331d45243e392890f1c7a26942c28d8e9cc338442b587250e4230dc4d44e5f8422186272ace110ad61c9439089a90d2a30da615c7230e4a268c708856b0e221c2c6154c37986e2ea2708c7250e4638444d14e3d8e4a243c2c489a49c631c94626890f134938462a9890f134e15f44d24d778e4a1c846adc639135132de392872313461c3c38585510aa615144d34c8780aa04f409a813b0e221c3422084431b1e017c43b824b196e329c1358d0688031c9439089a91ab601543928721135219d42e5870b121e1db44d98723134611fc49e89050e1e321c5d48ce91136219c200875f0ec22a3c32985750ade15dc219827b134e291c2a287f30ac635dc129805e88031004643c64b190e1544387890f0e161c9439189a30aa6269c2a284330e422a344d44c878e4a1c2c487876d136626b439189a30e1e1c3435289ab0c2e10042a88553134e15142338c8688031c94385890f0eda26cc35289ab0e1a185c20886ab0d5a1c844d48723134611fc49e8905175222643c8816d0802291a0b6c5770ec605b426d44018e4a1c844d48ba9113230042e586750e46268c23f8ce9118e241470882c505861e3c20084f509593846392872113521c2c487876d13661a944d5870d133e2e5c6f74d778ca606bc11e4d5b914a2c8c5794cb780aa110c09a813d00be297c039490f8e4a1c2c6bb890f13661de42c5858d0ede0efc6c7490f8e4a356c6bb87250e4226a4386860b196e1e0430b841108da243c2c18d8f1c1b30246f7c641130d243e392875b0ad61c8c4d1847f099a24f439089a9120a269c2ce855302c637bc4d685cb0cea2ea4674889911261e4456984d309b61d8c27984f905f2243c3a14def8aa61b84325886f11263a0a437cad30ff21d8c3af85290502115c4374cb78e4a35dc2b58723134611fc39089a90e161c344d7867b196e26b46f789a70aa61d4444987f90a5210cc6704def8e4a15ac2bf85831b1e37bc4498ad30ec60e5462d4def8e4a) (ReplayFast.packedGroup 6 0x15fc2394ff9937a0c8c4d44ff7848e19aa7fac3750a9d3f760c28fdc9fe71c7c16c82d71a013fc62c88f9d15121db27cec5911f393fbe3a7854b048e329c33584410db90dfe1bf854e9fdb060463e4feb938219cc4e14fe98cd6098476c4fe78ac63b627f2c9e31fca27a25f6c4f517d93f9658489e09fc70d1c7dd4fe1838601ca7efc50509ee25da7eec07902fa31a42a74fdb9d52363a7ecc9c3133227546fd89ae9faf05f403884a10a913ef63a78a791f7a15127eac01108d23b0e3a784a11d8501be3a7806e9fa70c3410e4fc59f3e11fc7e24fd189e213a42898bb29f9f1b6c5834fcd8a0213ec4ed4fcb9f8e27a26b9cd7313653f261f5840a9f6b13ac7da8f9c9f2b27cc7ca84da9f8f13d44fb4fc58ce627c2000c001117d3f0e50d8673143d3f064f0862d13c93efe4e8862d13a93ef663483eb00e93eee16482f49f6f14247db4cb7996e26aa7dcc9c7064626ca7dbc4eb18da31f47dac0f7083e01027d9c3e9084d3ec605080fc9463004400e4a25944a271418e89d6944b28945184faf8b2a15147d6c49f094201d27d5c49f094201ca7d4c50113c53e9e65a87629f431c4c7d04fa58492070a7d1c3bf0782004a2a5c295051a19922a3c5470e2a152a7d0c7170385369e1e283c30025055e6d38f0882430484091815701a13e7e4f2847f13e53e7624c84e89b0f361c50c4f9b940e1a945024f998efa16ea7cbc5e50e3d3e5620c8a109f27287c7c8c62d142931c66388a070ba228127c7c999141218fc50e478d92661e3273cce790d3e1a645d8886c9cd739ac4344f8d85220f1a334c55313f5199e33487130ccd340e3a68d029f170b641c14edf8e96127c76f4a79894229e27c4c7190bb23e1e27684eb08da3b5a7c2c5890b0a3d060098f409f070ebc1ef4f81892638ec634854c9eff2fb4256848113d53dbe3638f6e9efb1c3438d82f49ef72c8c6654f798bb23dde0ec8a9a9eeb0ff46354f739dea14347574f7189d213ac21280ef18f93dbe3a287749edb176430c4f6b8bca178c43f4f6981d20dc27b3c38304c209427b2c03f06313d8e16980709ec3081418c4f5f898e249c0664f5d840a0c5a7adc5a71eb53d661a98f589eb7168c2604f59878a3d5e07683169eab1af430c4f5388460102014c3c500513d4616883109e9f0d4c023811c9e9b0ee40094f4b884a32641dc83bb0ac93d0e79f8f429e9330ec30e4a3b8bb228ea7a3c0f703d13d1621985289e87061423882951e83004400a887a9e7f11c40c28295002535c60c68d709e7b03dc24e84f09e770ec456882c9068a0ebc63e83149e731b2c3648c7c9e6f1afc3608c7c9e6b1bfc37b82690565344e2cd80f9078a01dc65186151a2613c424e80709e67323c44f4f318846109400880409e5f05640cf4891802a004400988909e5b08446b384f09e571e8469d4f29846e08d413282b69e4f0b241a38c609e4b055c7904f2382b20584790c47b0b7907a62f285e30079033e64980cf00ba07a278fc461084d3c761598c9a9e37145c5554f198e52077417a4f178da21b4c63e4f1582c21322789c0470245344e689849b09e1391e1de8e469cc3160c73046118e32184427641bb837606d41194b9b8d5a2e6a788cbeb0ede1b0c63e4f0f84120c52786c50517690e3e1c8838f1db136466428c4582ba3b62306c60d0a9121465c5860d826a3b6210ec273079a0b7c12a821d03fa31140e845d3873618342e9885084af207c44c88a7079a0f3c3a9875504ae23040a48d909e17127c250886c9e13142c6364f0786aa1d02782cf0512e60ca44b84f0586820cbc4da4851863a0af43b088a7114a22b44038c1916461e8417f83010eaa1d4c12a82e1061a052c22688509a531864694861c8497092c0094f038da61dba780c1db0c013bfe1c483871db110d621a8a5c9dfb1c5438c86651df709bc3494ef98c9e051277bc5cb15e619d462a4ef5892218c44f787191dee187424a8ef49def124431889ef092e125444882030c92263a77acd290c313bce38a87190da21dd4236862094bf297c4c986331409297e312863f1329015602a8a5e958301545604ea780aa3a9a6e7c0551b9d380e02a8e029c6b015471a4aab80aa2aaa6b3c0551acd340e02a8d029a1b0154686401380aa004a008c0550021005602a80149a2701546894a9d80aa2a7264cc055193132a602a8ca899a7015466948bd80aa22f254cc05515312a7e02a8a9e808b01540224a8980aa2a22530c05514c13bc600589b10e52282a736c47f1cda32222b2c05514e6004400a80130082187a02fc0550aca017a777c26b03d53bb624882d10e922be42c3850901ee03e43ba84e908de31f4147838302a604fa775c3331c09362e02a80151b153ba63a58662982b1e3c52d82bf18293b963b78c3b06313a9602a81e30e523a9470f4ee3943e0e6c4ea4ee188f6170a76ec0550b0e1d245b6876d07822a2427484ef093a03ea754c0551d513b6602a805e8dd31b9c3744d8d80aa00546c64c4180aa0c5430e8c410c313af604d80fa9d6b1c6c30e8b691d670a4c1094ea380aa159c02f4e8f87361d9a743c3650f061d0a73ec01b087e0942730c05500be158c09785489c7b03dc18c4e3183b2341a43bc2d905ae21da708c07700f6109c706c01901f936de36987748ddf16fc37785bc9aef1c3430b4d5f82ae067a688c6731359)) (q (ReplayFast.packedGroup 6 0x368a89ec3690e8544ee897832712dd44d64c288bf11fa24d44bf913504ad44e61328700a26f077454d51358ba21eda6b7c1c51add44ce24c850f09d639543a38779196144c63c2851b06ce1d0a726c51b12f610647268a769ddf0ac411b823903623bba897c31d064225ca86cd0d913bd44b63db82569d2b0ccc05b8db19b62095a649c2c90942127c74a9001192544ae4b99129816e0eda893c6351325449688a8a10a24727b4890c63b131d447e4d4863b130d44766ec84aca2370c7c19b897091bb237474b51198f0a146c0ce83671dc201e47605117802221a288ac627141133e62ef8cf8a2273fec34b8a1aa223124c2b085150981210620c847f03ea2102518c0131461443e1b0851b195d43ce08080a8929f00448794841993a0374195894f108144362b180d0a21713d427e8974a00306c401f4f3b85923cec8005109803203ea65bccb713653e6e7cd8a0ca20f13dc4f245378e3214dc6704d5d9aba27d2882c9c9134230744b94fe383c63f8a881c9d306522702880c34901f943fe237846b07f601d287ec07900ee1b62255c77f095543ee28880fa9aaf07846ab4cfd8ba233f247dc44111f543e60bb8181024542963a390a4a1ef1d1c1e090cf00e12a1e2208a86a1eb3aa44d84f1185a20ef47888ee4a1e7004c00a8868a1e30f0c3b7419b83361702877c3bf1a1a01ca876c247194f329c38d838291ff127c47f50eb87823e8c00a8011111d1da6075803c86ff1d1c3b4837e96b32d6458450e9827a01d2873c9d1066a26aa543c8fb150d439636b87a7205d438e1918bc4a1c3093c0e150df8bd2070a86ec33512dd436e7378ce0a1b3188c4f250d78c4627ca846c70d2119098616b8260929f205418245eb8bd6253a597c34d0f4e1b5c59747a785a61e9a86ac2dd0961434e2f3844311f542a67f390a8950f1d2c4284a7985b229e454380109dd31d2c2f384431dd2423c83b50d18e961c6429b8ff69a1b17a416b8d0ca19f0b6453c50cd9132095c13fc39d04fd432e1dd83b91b15214602f8850a193020c04283d09b1b00446c650c784ce0aca862ceff139123fe2f388fea187021404183d280af22343d088831646015c3aa50c188961d4213fc79304fd42fe1c789cea17b05a41e750bb82e6053e0a7819ea1370af441f4ba99c421952547c86316462ea484d8a8ea17314042838974a16f01e42c18c76a16b03a401e50b3929a24542bc434386720d0c4b750b189f63372857c7630ebe411434f9042a15b09bc347505da0ba2882855c05f171542a60ac85c0a10f111c7614fafa10e3eba853cc191d2d42962ca8400a1471b0c3b94f4d87763d32850c3a301c9427e5f0824f0386110465382930db920064008760a13b127c306509b8aa210cc2a24a79827a29e47128fe6a133054c76c50978e1e1c442a48e251581362e0088d8aa12b13ec4485093863221fa848c71d0705295e1688a56a11f1aec1268ca6a11b152c844508b9c4a3b62844c6bb18b53ba622086b91dd1420e75489b29e7b3cf48415087887a01d2842c43d0029420e83c84f0a10319e466e507f83ca3b6283ec26b072541ee24c854f027a090c1208041083e41da83cc5dd0bbe00f283bc49f002a04ec2a750758e9e1c7429c8e249f3b2db42d98f9ca0e719d44e75071808200f427741338d8a04ca837c50113c141b61238ac0a0d70b5c1218382a0d311c436d50678afe160c00a506593ca27cc4e18bd11301418e320899683231d2c0c8506189ea140c4bb505f93be140c4bd4d97889a1d4a5f2c7631b2e2f94822505d938a0e6c4eb505b939e1e744de4a2f945e0ca4196898aa02b13ec4e54d9793a61e744e04191893e365c0c89015002941663bb8beaa0af3fec3af878d8f1a2292330c9c113e22f444bf45418e361d3c2a08660a0830b5c8205055932a1a944cb50539ff61d7a828c9c10736274a827c13b0705413616b904b8bca3e941068012a093285431a899c98ab19cc62a8ccaa08f332c50f50459dc6270a821c9d1073626fa820c24f070540fe4e7867513a540f6009820b1f4940ee314898ca07304ec2c18546a06f332c5084fa59f4a004a81ac4fb13dd3e662c08f98a0671d3c5f080751dd240c680a86dca04b409407e502f80e601d40388e6a9f7708441884c498e9640540c88c48836f0b241a58fbb0e3e06dc48547c18e8e1de43e0502d81da31f2815c4990afa15127ffc311022a0c626fbcdf71ffd40a62368428a04f128480e40a1814200f2688cd11135d40960c1902484c309840e1502582f6151a6b5cd6b13d106463a58190a047031c78d419188820642597c03d007e2cba6b2cd6513a940863a584410afe15127f0cca718763f8436e4bfb93de2fec4be501d8e3a0c64539901d007d407e7ef89f513ce13e44c14fdf9fbe276c27f8974a03b1c741058318a0371c746838faaa0332c1c5f78912a02f026c01e50158cc60a3c335501386460cec4b84e6b80222e3c0098e6aa02307fc0e1500f83aa070a7b1c2d51ec5380e7018fb1840a0c4418c83531f6140363888ffca01715f46365009937a188c4e150078c462752802c46b18d1400e276809b1a0109160978139048a3b627b4c31906223da401e4245848a01c2800c313062200f41058c7c9fff13ec4bb4ffd84220c62701c0111c0629cc18c4ffb9ff61a7c34c8a0e9ff728443528a1688e7) (q (ReplayFast.packedGroup 6 0xaf418e8a5481a3409409d874f01a2422c0b185b5072a355c8248ffb2389355e09d80790e9e43e47f381e122863f722dac13b0e9e444c07f8187042f16d485b4163a04a034403c80770dba058c876840b1aae085c8ba839504ee01c425082d918e909de4208a712092176c3a7851f05ae093c7548665038619bc0e287531132224c44f880715a61e84857876116b60f346ba827712be42cc4db8b3912e145d6876813b22263e140384d57a1da176c54d8d5703b23f9c75b8070a1db01dc03c9164a1174094068813b0e9e43b48ba90491ff6422c1ca91c58ec2229459187cb216d422e812813b0e9e444c07f81870326471438e908aa38b1d3c2a485b9178145d609d80790e9e1cec87c85b91fce22d40f080ff2286061c7eec54f1fba111c2ee8604a1f304ec3a790b6a1db01e403b86dd02761d3c8e2819302ee38d48768ed881a301e428d8195238a471c023917521f206041b0811d1e4a22d406851758a36471c09d874f222645d48e491cb8e3a38947f390b6a393146c8e3874f0a9e1c7c4ab8fc9059634f28e3c369195d471603c80770dba04ec3a785db08f616f42b18fe71c6a091c7f78ca6a04b04ec03b874f05a20eec62883831c4a444c0768fe7204a457c85b51c393922d944d14c37935630dc4d451c180ba1a4a52ec8e7124a257452e51bf91be24744aa8a5ca37b010401e84f0a3770c8460e51b986ca2ada8c1c0f106ae460c69c51b7854e081411b49578bbe255a7e8c3f907ea3f428dac675135946ce07c8c7c9fa312647e8854ea3632bcc1cd82bd063a36a2253c2bd07360c7457d8b2316ee20fc2538754a35f19bc7d3512ba256273a6ccc2d71b3146b6313897aa35725d455089a2a353126427484eb00b646428d3c2bd1d29469654e85fea3470da4027410b8e4a042a8adc35f22b546865588ad1166d467e5398f28979b2f345088647132946761aa8caca33728545068623143d318616883b918c1466618e8325130d465e18e8bc4a32b07843015193816e20328bbd177208645dc65990509637267c4e089bf12e232cc58d8c1ca3232ecc2a7518f87720eec735518d893213a402d8544a31730c48575189851208da8c3c135230b09bc1c94ac781e22b1a8c1cad1062945fe01e803f0629163e28984991af603c4037858f1dae13b2624c5db0e9e31248bf854c80db01b4659518198023a828bfc1351c692e1e3a78b86a2fb1ddc5ef517b877a1e9a8bcca05141218bc4c951779ff61d9a23ac47f08e943de60180131f4643da86cd0d913c145d62ef85dd003a2154317886ca2e70174347517186be3a925eaca73002a31f474d8a5717a90dfe3368fad06fd45be1b5873ca2db037c174516b8e4236928b4c1350705174e15e831d0ba644b25c3c597170d459e15e87b6a1df0f0487b4c03a1de0b6409e8c02a1ef04ec7c290f6a22f0efc7d183c1002a445a87bc0770b2e43dc8b2c443207943be3a786cf049a43bc2f384430cd943ae1df90ea98a30b441898c510631458e3b1875f072a1a54686512d857a0e6c18e912c853f179c14f48338f5e20ca8b0c9e10c4e277a8afc443049e01c286bd0d713d9457680389cea2b7078c7538239046a0a1410c4da58bb636928acc62f13153d761a98f5ca2af172438189ed141213d4633515595763ac22e9c5d31cc53bbe1b28eeea2a727645ce8984a2a3273c5ce897aa29f0a9c37c514d9d4226128a3c011002a451a253c4a705c1452e1998970a2930da465651478026223a89dc627137944ce135860285cb1e943d4878b0fc602c417082e50662074253cc74f14f12bfe15e8afe99271264649405585ae0152846c70b211942763a7909ca2271d3c867409985820262854c6e12225064622181909b232b046c84e3d85aa38f283bc6c70e8a1de43b685810bc2162c3b7818515a21884583828d1e7732843364be58eb62f9253cc13d14f1174e01b85d29183021446048dd863a23723e1c05d215106de39281b68f2b15d43e1441d883a1e52649c70f19250d161a28f3a9f6301dc7d84fb59f5a3ed27dbc4911f6d39ae00a8e6a981b11fc6064efd849e3bf2792c15f1e49015612780549e231d247884f9d8e8e3e7281ec74f20ed3f162528fc49faf06147eb4ff18e8e3fc2813c49f204d3e96169903c9ef30b5c7d24f4f80363de2306c74d0c19047e7a7811e9ddb1d2c7304eb580363ad2242c3bd1dd90266242809895571c9c55548fb8e9623ea758c4f51d6133e63948cf8a1df1b3c87751138c16444a84bc70b212d06462f381909fef1d347fb4faf8e8e3eba79ec7191e79402e284900a9fab3f5475b4d9184de36425edc5e517b53dce2668f729c63177c7184d678422359a681c5e91a0544461e4913aa08315f4899501b8e4644427c2c74d2081289616d8a249e871c6480d4df78e5e37da78cc5871f093a661668f189cfb01ec73e476b8ed63d0a43bc2cb10ed138e2718e98a28b0fac2224ac184de2b028a1c719093e2a6a5fdcbfb137d32e665c89da979b18d431689988917122c5e64ea783ba3a9a57fc0b706422bfa8a0c51b227921064e889c9139626d44b98841131535be0f1835f1d4e08e411a82a704312ce605b84f91802201c59c8d6f05cd386628d8e18a27f07144af48bf92e222fc47e8935063a095c60c87b70ba63a5a0a7c5c1029e151a6d1c74b0bb61a1c2ff86011f92) (ReplayFast.packedGroup 6 0x4504022915b10da19841538d21026a158c2b5874f17a238047378f8d229e08dc119866f063607140ec8b1b1f561c14383854d086601b2700c0d10a7218243c09141008a456c2c1857f10da198469081350e9e3d943378e0080db01b44698949122227244db912d134501b63828fbf057a25bc4d589a5135a037427c806c9f7f26e44df89c11d621a943288863107138062b5878122822f4443682a70e761cf42d2831b0dfe0a3c61d838304660aec0e28b1a97a327a44fb89c713662f444c24b1b963627244db839b23561e7258dcb1b1f7e269470089769f7f3efc4b98bd113413efe23f839b181a44d44be4f65854e1e0438085a51781198634385db211d182606887810c12198423c8d9f1d86158c7f38a9d04ce339277ec2ad19c93b0e79785c08cc3034430485390cc23aa47614ee99d6e0924120909d00e53b0e6cf8da38f0245ba6cfc7811275355e83e8a9e8cc319843a78781228201148ad886d1a42158c09a8c769a430a9c54e8ed9229e078461d823290db2d0444891471e823a6c43a88a11b1d19868b586871dd2102a304c78100f201dc39d860921f21b7c2b185b1153a1bda304d16b21da102a29cc0d10f0234748ce8b470e76368c29c857f0b06167c29a83b90c12138c81346098e9e28e41c085dd210d14e60688781233a3474812853900f611e479a846b029e158c7f38a9d0e0209943048a9f07de102a29cc0d1204a1e048ce8d1d0a720ee429a45398e9e444c1c080fd204d14d65c785318c6a3632068ceff01a215fc2b5874f0cc2154429a8fe70a623e4c8c582d1231e3892298c6611fce03442d185630a6614d4298859f0e9e21b429c8ca78bb6091c71a866a90db0b446908b830e7e38940698309015221b249dc51b0e751986068856b0cc224ec7c98ea9192716d486c90af1082229c452847f1646322c15e87b722ae28145268a1092771984068856b1276415c7c94c4985a20d545678ad1062524ee168866101a215fc3a7829f231e24ec2a085e91d8640ba4b1caff1309198606885830ad631240228c9312c619848ad8bcc8cc33e4c82988a516463f046538d1120ca332c3304ca7996a414a4b1c74f12c5324e62480d10b0615fc649849f0942138c80490269927324c653486d85a21c7c2ee895710d9329e06882d10afe1d3c4ab871f0bba111c761886c9927176c49d4c498a36471c5e6496392c631d46cc8c4905b2110c4364963893e128429f853d10da2a5c7378f84927703442c1857f0e9e0b4451c8d9f053e14fc4b14841a1ae27ba3c6c2bd1275150e4be89810c4625ea068ceff01a101563a78eb70a8a4084306847300260154135909e8a7315447c98c31108233da1fccfe70c1909de2218edf1fce2b047fb40d181a209dc1fc85b51f7e16d429c849f094240bc2a18e6f1df9150e250849f0e323e1468685430d2a40cc33786dd9fba1d4c4498ad30ec217ae82190450736329a29cc74f1b3211cc16c813d219e3adc1ca85511d52355c05580a901aa466c3aa8899112630645698c8b232e35943b04473a05e179c221840f19c223fc87f842a87f309dc0688c931fba3fec1fc849f094240bc23984a10e9e1b742a185390bd51b761688383049206e462880891ea117ae38c8547026a3b64135826104022f321fccc9304ee3f747fd83f908e70e543c6876087f31d3c51c8c9304ee17ac36a82d101a20fe481781c1037a0e0c18c86dd1ea10fe61fa83f90a9e15145e683551c060c4c2398b0d0b6e3472649c2d104ee1d3c14f853b0e321284817824f19260e548c78441206619b4337869500d63f72785d15d13a1329e31189ce9927128481787191f0a04d42a19033230a0d2c70c8c928a771d3c168829f1b3240bc09e90cf0a9e11048c74277994e0e5429d855104ee30c47c98cf79ff61d82653c53b1fce154413b874f222641d44ab838110da17745e681e10a6e18041fe866f194e27a46b58fc7143e0d6c50d4ca79b5a2106821862d208914ee13b853b10823adc653849f0e320dd467b4dad9ff601aa67bc5471f9233dc02e81db1b5a3aa48c24cf78d1e17fa653c49f1e1629c6316801c908314ec24f871d1d6e09dc4368841026a127c38c8a7120fa46146d64a718e3a1c648b88bcc90831d3c2a38e2507063f240d9868f1d3d1b761ab8b0c8a7709dc3a789571f7a3adc43685dd0a6e42721c0c95705a228e42ee90791ec909de3a785db04ee158c7f38e3521a23fdc1238fef12ae110429d8443194e444c03986dc84ef176c75b8edf070209dc09a85431c6a40ca13bc3810e3a3b7c2058eb70bb603443a78547088211ec4b18cf7072a3e3473783c7049a152c7d581c30cde38d40ec81590b7a146c824884104ee1d4c5388893113e2b4c3d090bc99ef176c3a783830cb633da4b1c96320133d34436c01d0c5a21b24b1cf85007a40721c0cedf1d6e176c3a790210a9218344ab8c7507021a2c03989628a6f181413685fe81a3409406885b50a6e3efe7ee8e0b11262b4c17e8fbe9fbb28543138a0c85fb3fec17e453781a201e403b86dd0e9e43b48ba8fdd201214dc2b18d99205e29e475480d2a01343b409d874f0a923bf47eb4fdda2ea43b406890250b6a01e403b86dd0e9e146c79085510a6e36648178a79017a02ac6ab4f2182ee01e47904d57a1b2355c4e589d519e2273a6abc163191516d680489be82c7)))) (q (q (ReplayFast.packedGroup 6 0x1bfa239c70f0e1615242a78fe7055a2bb221ecc7d189110ae3c0914084ef0d54630406f8e221c3484b9113026a09dc8c2907d213e40ba02ac06d0e421c9402a856b0afe160c7c98e6b1926415c1dc871118b6093461d853906320c441ab8cbc80ab01b439090d90e2201547ee8933108236b423f8c0d072a0e6c3a99097222616d444c813b0f222f341aa806f0626104406a84f509ad01be03687210e221c3c38683551c061e9c817843d081e0fea02ac06d0e421c94388870f0e161c3429d858f0a96444c306847300aa34340378c3b0855163e2c7854b9df6152a2c7d1130c1a11cc02a824f1a1a3f9c0378c3b201d14ee03687210e4a1c44387870b0e1a3b0c02a85631fce091c037918f2226461483e82771fc101be7f382470ac611048c2866a80db01b42be850f0e9e01bc3c28d4d158646a2037c06d0a761d3c2be84990a1e13ac72a87810e7e016c2a7806f2352045c2e184791dae2f8a037c74f0afa126472a805b0a9e1e04287806f0b1e3b5c85d84790b8514ee036857d1f821d3c287918d0aa214ec36e83951f7e3f7236ec06d0afa126472a8fc10e9e143c8c685510a76296402d854f027a1b745e64a598b6a3ba47ee46dd85a201bc1aa87a707ea45fa29dc06d0afa1d3c24c8e5500b6153c09e850f231a3f9c83d8fc11b3214ec81785b51fa22964336866f0d2a1b727e0c4990e9e255c2be8e550a1e13ac8c6805b1fce153c09e907120f20fa429b45398e9e14e258dce6f16360f1a17ec2fd1ddd194e2e886528a971d3c2a58fef1dda0f1a7dfcc3119ed3e2e7d38bd09ecb00540098011003a332c43c4eefa00e2742774cffb0bd6040a761c58320493a162ee85df00e539862ff85370d1d38064e589b512e611fc7424b13a06e283a47fc5dd0bbe01d247cd173230918362c191748a730b64589442b85ae3de43a788f907b345a483e42af88f215fc37f82af07b23f9c2e043dd90ea22445c78d8f1d36363406e84f9016e0c8402182bd03ea2032068caef01a10a1e8318a06842f1e041578fe70b820f7439e406d9dfe01b20ffc57f0b0622fa07fc7811dde4504022406d9d5201b2068d127140901b60ff80ff01a201b43a78781042e1aec1478295052631c429c8d2722c22bbc70089bc842f07fc07f80d100da085c2158395050e349c2b58781235e1be2215c21701a21e0421585a50e7510ae0ff807b0856034403687810dfe1bdc14182a50d221d3c669840f026a3e2c774453985a2347418c8291961a0e0a10bc1ff00f610ac07f80d100da1e0429c8d27081e398414382910df2085c3068ec322c11836669868911fe158c250860c9d8731c45778e0091ff01dc03d88ff0d1201cc0f685e91ef1398676187811cc216c439d4e619cc204d476c82a504593ba668688ff00e53b0e03b87810dfe0a947f386608a7301dc3a7878105a234741dc911301fa0c6414582850706461c37c41ff80da03fc0ff85389c0327b44e788df123a25544d4847f2259368e6859051073641ca693ca0d1a4319044ce4c519c664612330cec30a3616ea0ffc57f0b0607fa29ccea901fe03443c0866122de034403680ff0cc21e048128539072a22fc23c8f350d2a11ac0a7855102063f7245fcd8d0c82253a29cd02505a21d3c3c0911301fa0c646288a73026a11e48c2839304ce1c020ffcd8d129e18a45c740ff81a21e047559141008a03fc2b5857f0b0607fc153853906be1d0c11b85a505261bfa29cc0d10f023aac8a080ff0ad615fc2c181ff008a01b429c83951cde453c3378bd1117e27244db89a31972308a45fc2171c02348445f8c0d93a2189c4e748bf88fe30344be88bf12dd14e615385830afe1e0439d85a50dfe1c0461d8e4d04660b5c69341ff968222448a38b8f1e823a6c1cd84f508fe2e9455d876281ff03443c09141008a3aac07f8077054e14e41af823704723e340ff81df222601cc541cfe7213914e606880ff054e01dc3c09141008a3aac0368539072a39bc7c6914f046608dc136831b1fce1a44306847d1b461cea29cc0d101fe1e048a080451d5601b439d873d06362a0c09a91850a712a3606e89728a730a9c03b807b0f024504022874f229e1c0434a86bb187639342d882330e3a0aec2a281c508663f746388ee90a72278c54689de9dd327c454689ec8a73085c23f87af100644141cd853895072a0c5608e618e9e3ba4848854895070a9c3c0914f0e0239342d88a829c9b01dc03d874f051e30ec1c18233026a41f207fcea901a21e048a08eab01fe21b423c8ec30ac63f9c156918519c903fe068807901fe1b7c3c090f90ac63f9c156822da30a1be207fc0d101fe05dc1ca878122823aac036874f045a1a247f38e610b7e11f439e831b1b4508b606880ff21da03443c091411d5601b43a7873b0e7a0c6c72682ad045a08a47f38e611d6e40e47eb87190e3a457c0e14e4d872a04ec3a787810e0216c42a4847d1b47368c4b1c9e913ee271c4b189b29b47085c6d189e111a6252448889c913be268c2e4912c9b47368c700c8d7129a24544e589a5234e25da6d1c5391a430af46a345398a72238c490895913a226ac74a897c8a73189c7264217a27626fa07fc13b0f024504755874f222645d407f8187042e1cea036c0d10a7201b43308ea91b452c6e14386fe8cc3367c0684609803634f2036c0d10a7218242c1857f0f02) (q (ReplayFast.packedGroup 6 0x17942f1871b0e321d3c10b88b5084e07a45d8803f10f621a4443861f0d2a2a3c4528761072a0e6c84942178f021d3c03c807b00ea1afc23c90cf1e6a0f1c1838309159d034e02a814f0bc217642f285e30e361c6438682170f0a2ccc06988b5003a235443440d38e9e015403c870100ea04f48678eb7074e158c1c280472232034c879421780aa053c2f085e50bc6085c45a807300e21b6c2b2421780aa053c2f285e30e321c343a7807900f601d409e90cf1d6e153c1e3846b08ce187c183873d0b661d020a7c74f00aa053c1ea87810d7e11e434886ff0dee09a47f385450b8216ec2a3870f0a36085c85d43d59dfe0f52491c9f71366271c491898491f741d47f343fba24627ca1eac8fb0e1e0fec02a814f07aa198410181b1167e3aa447c8600927724ec4f248fb80aa053c3a783fb05ae3e5c390866104062cfa380c4251ca90fee02a874f029e3eb4348854f027a01d421083fb06f21c7c390840e85bb21642fb82dd0f6d1b764f4914d13ed163e4ef8c4922a10f563a78ed708821b2447d8fad1fce15120a7c74f00aa163c3c08ac50e02005c00d82d716ba004c09d8bd70e1e126439e873b0a36053c213861d17b206e41c183d50db91c0602a858f1cde2b1445a8d7b0aa236b45418a8b0e9e2a443c0826715821be438086950d8216c400a903d0e7604ec1f890970c3a0e541dd82130856040c4b14ac58e9e1ad46a78a6107f22a0c24c842694c3091c34486648b1f2b1402a849914c2006c2c78e9e958b29842c780550e9e006c5eb813b0026083482682d71f2e1c845488e6b10da0a24562826b226207b41b28045046d2b1600d874f088e15142a785630276324a545cf531ca929862c7874f00aa39bc5f188b5008235ec1f483f11fce40f42a780771cd6298453c838700aa158c73780550c321d3c548837920fa2cfc1448e4d04620da40224a798e4214da530ca91040e183459f49439ac62832306c7211a79163e02a860d14c2250c24c8e6b07760eac53c86950b1e3aa402a8e6b0036005c0bb8181072a01540a780471516146c790910d02392a2e4b18761114a3f6459187530cf6277c4f689a9137a2bfc4bd458f80aa1264387858e94f3126400d8cba94c345d454549438c1a093c16b874f00aa0fe47cb805d0e42250c1ca8e6b027615242a88a6104d61a540e182031e91250e8ba8c0d04da4132306c74f00aa39bc1fc8a9100ba36bc03b90ed0c1a01c453c81810756034c4a18513158936be3a78e6b222630346d6868b088600543658ce092870154737874f15220fe402e8ee9048e43b430680711fae0e5416c85510e3e298434a8daf12853d260818efb943e267431d8a0c9b5f1c8400581ef0206287c4ec89c7141a19ec74b8daf0eb13ba67748e6b230a3032774c3bb0c193b5e22086c9152d3b0e235846717b53a7e2138be29a77276469d899c8b1f006c00b858e9cdf127c2508dac9cd71cdc5688a890c3138ce14a86da9b5b00fc020861c9af71d3c2a2854902761cdc1f8804095230b2c5484d4783b63b6265ec015002646f2649d07d2099318615088dc989326a415e89bc981b444c8ba8bf7002a004c0208a5897c7187430b82930db52a2e68686cb002529667a4901892771a644f1486d8e9e186410681b9209e15923bdc35519d91cde30e8c3b0c2d053e2138cf5029d1b76754836a8b1f1764213858f15351a4623584670c2d198630c846f0c39163e800861c829f109c01f861c80ab01540a787210e1e1d1c2c087790eda1f04330822d88d63fd20a7c0550ef21f041e083bf045a053c852858e829f01542c0822d0e8e1de43e0877b208224ec754814e8cc30f041df858f929e189c5c7414f877a1d1c2c0876d07820e5403786cd08d61194499814f0aa2158c6a3819f0b861d6427988991802163c1ba854f08fa12bc05b91ad12f9163e4db8cb923850df6888914a845b01543e0877920823aa411690a500de146c64a422d80aa16043e083c10e8e1dec3bc876d208201b428d806f0d9a11ac232814f1fce08b424f8fad0816076c47c8e9e845b153c09e837d11fe1c7a037c3c1077e0e546c790eb17aa224457f887480db1de439d40559dfe0154036870f0afa395428787210e4a1c2c8c6805b0aa208b48d4806f0a9710ac068406f8e161c3c2a7813b0e1a296486d806e845b01b438580550afa1c3c72a805b0a9e04ec287918d0ac61c846bd819f045a1e042e1847908e60342116c06d0e1601542be870f1caa016c287918d1fce41ec27587210e221c34116918f061e3ed480780d0845b1c2c2be870f1caa016c2a7813b0e4203441aa8473083e439202aceff00da1c84068858f045a160c2bf856b00aa1e0403687210e4a10ac022886d054e19842a58f8d1cde08cc8a7826d0d21152e15387210e4a1c44726854b1c66453a330d089211a0e543378f8a8b1f01b4116857f0b0614ec239c277087908b6036872101a211cc03680550f021c9421580450b1e0e544b186610aa2158c7f382ad02061a54116466188561e04387870b0a9204ec85d83c71f1a16fc1538a8a8b1f10ac3c087250e22425c09d81352176152c43684790cc2170c7f38737055a08e41368ce48a970a9c726822c88e711cc036853b8e420342239c06d1d8601543c087210e1e1c3413b842b087a11e4239813d21762c342e08acf1fce080420782ad21fe) (ReplayFast.packedGroup 6 0xdfa7acc3231eb112263d487a500123e3c06f84889fc71ca47f14fe19d52268a12fc25f04a13f4630782ff083621aa7acc2bd1cd92a6651d82091f9e3d6454c4fcf84123db2015c039006a00ac48a4f8f8f621e2c06f8e589bcf17941018660968b3e3c5a28de713353f1e7e08a1d0c7a28227e0c643150d3efe2028a0a9f6b18e44e74fa3953e078476c4a2d865228b27ccc2c90622440418c4f8b8e8e14e2722c5d91c893dae2ec87369e931cc419183851b1d2b8e6c78ae31b19038e01a80e29637178458d4f218c6218f45024bf58e522fd2782c6310c862842573cae70a9d3c061e087749dd334543984e0384160a5a649c3c304160b4c18c4bd78cea283a48dc72b12352bc65128a2713612b9e23383f117ad05f687e817d0ee91a5e50985d10d2e315245cc5d9117121462f286188b2b26b466589ae845b1654428822d18062b9c528d0ef1b1516562c088510ac2124c528874715e21654601813b18bb18c45c7424584ce08ca097cedf0a9204bc669824495cf1b342208a97192521462c0859509261d1c2b0854500b6402c2c088510efe1d1c62e48518b0216541168851142618b45738a1c90a316045738e03071616043a3885095cf1d1c578813b092615842a2877d1dd211e42239085077e2b9a774c77d0e8e2bc42b08f990b82145c85d4e038b2a380c3188a0e9d772c946654e03892608b42c085610e8e2bc42a2813b1c06165475d4e0385a2391c1de846b200a30ec1888e0306320dc408a851709853aee5138631142240d45f84cdb8556336a74fc5df1e013a761df87709cc32a74726d07d0c0509b6156823904da1bea6dcc35d1d4933ce09c8bd6997717643488c691cc12a467828730950f18e450548b58bc6179403845979c9a187a2cac747116a17843638c030b2a2a1c7b783c1160d16562ca8597160d244e39385d90812255c489871e83ff178c0ff48b58b021d1c29c84930ac22bc42a28eb70276421445a844692270b646d648b58d2217947d745f1943219d45054591840e3db2116c5f1045a16447848423084a142c39184930e8e38cc48988b51a0117c62f88913845a1c8c2498cf30d8e17843a38d9918060b646498913197645922f8c5f11b721d1c3918493045a176438f8e3315220b646d6840914f218142ff860d00be089c49b84c91eaa45cc0664db9a03636e411687471d3a14e420685e303fe40f274ed01b045a16542cb8fb31d761cda726c5e3084d38ce16b8f969c030b4c7cb4daf84123ca26c0c3c30ee935ee198896c95030b4c5404cbb8b2a165c00a4c9389261d1c649422d8ef208b2649c5950d9a1104543854f0bce43a2606d19f187646223d9c5190e46251a116c747045a1c8c2498d9918062e1c3d985810eda1b345c78011002a29c25f7c7231819199e28c836a8bf336e42fc86668f6708b42c087b28bf336e42fc866c845b124c3a38bef0b2a1dc4116876c981b14646c04bef89261d1c2b0901b0b0231a42a24bd18e8e16545c84b1b8d963a7257fc4270e6d2b3e205860c958b08241aa8c4119492a3e34c8cf113e1258e34883f10e6d033e067890a910f38044e447c18cde17fc49945658d9619b201fc041007e01cc6d6861f0bc21b6a037c08900de0f043e0406f81120154037877720b2429435e85648b1f163c4d4453f877e3c0a29cc3bf1b6d07fe36884210c2d01be044874f00aa1de42c087c117220efc7d180150022007404487c10e9e01542c0877917220efc7d18015002241046d6870d0bb21cf439d91170a3601bc1af863b1b1902263a7805501a602242f185e50bc207fc09d818507b111ce3c18ac883ff14e402a853f011217642f180d30afa15fc23981ff084e1b04108861e8a733bfc02a80d30a7e022438685a50f0215fc58d8887002214e41418b3c910f015406980890bb217942f1856b17623dac43d8869110e0e6c33a8fa690db007431c88688b3f30648cb453f80aa02242f085e50bc6034c2be857f084e14fc5688e330c3d14fe29f85650c3e01cc14585388a7f41a4147853900e50f6603b807105b23d9a1c0cb5d0025022677f80d300aa0224157838116ba160c009438180aa034c04482af07021ad46a785831cd6258c2b2438180aa022406985830e9e39bc54882af1cd60e046d68011060e14e21c0c2af0e6e00541f48c090d8223543c0860d18a21be2157c46d08e2185a0a7c9f31f3e134a044c14f01a61d3c02a80890e3a127c24c853f055e0e0403b818507063e140dc86db1c890e06009824907060a542138bee855f022473780548113053c069874f00aa2a4404482d7055e01dc09d81851f0a1b6c43642af85ae1d3c7358013209a09241ec408980aa1d3c548814f01a615f42c187371cd6167c4b18307011214e4390838100820fa469e85ff0cde0aba545c51b238d0abe2b58a8b0a360aba545d1c7055d258e3a786cb049a19b429c84430081167e2c19067002236b2044c055029e034c2c18e6b0afa1d3c7e783070a72167c1688a391f760224806459f81a615ac2cf8e0a91ab0a2414286188b4b16942d5873a8b3f224c5698be507ab287c31c8a0c860f0a2c1478618855f2f4465a8be4842f167c2d1873a829f15fc069c055029e1c342f185e50bc217640698781042e46e415788b500e601c445f42af8e9e01d435f82af219d085e3c0870d0e76143c39e85e10bb2))) (q (ReplayFast.packedGroup 6 0xbfc4078b2305f107fe04c81ff0e8e1604368814f0efa28747d6887d027a2b9c6378a8685f3053c50c877d1996287204cc14f0132362c5c38099029e362c17c813b11990be6116814f13ce27d423f82f90132053c6c583c10efa16043a386d90ee90be60a780991b161df450e8a191996226c43388990e8e16041e0813b0eea1a5447d8a0b0b962a543db823b05760e0a0a7c57b013216043a38b8718be053c24c8b6d0eda32f45448ff108d61fac2889190829f053c2bd8099170e21e45e890a51c9d053e0a780990af6213c17c90a51dfe275217cc14f013208b42bd8b871122451c5ea8b4109ee0be44418f4885f315ec04c8b87045a22d48a3889108fe2e3c5ea8dc9057a3f6a0a7c099045a15ec42788b50e8e160462f8b870eb6147c62e844f214a27944f989c309ee28d444188891102217c529845d1646258449488eb13e63e7c50889c309ee37242e8832911fe21ac20d814f1cea214c07082f90f2e1aa417d48ff8f263374474c6770cf21ea217dc4f708fe21ac7e8841b05f639d2427c8b511d23bfc42748e9845a160445a874718be3aec3708a2b11d20ca451748e999123d0a45acb870b021d1c5e8876d002a004400986bd1ce515ee3bf877d159a15ec3a3858101321264466813b197a04f44748a2708ce40ac2a8841f008222d43be822d0c8627942808a231cba33e44d748e98b021d1c74e48b58e8e109470783bd144d21e600a8011002621e22bdc77d11d2393c474877d0af63fbc3be822d09ee28aa2bdc8e90efa3fbc474877f0efa15ec4ea884f8c5627422bdc8e9116a1df42c0874711fe15ec18d833506520cfc4d789c313320ef48bd90cf1f5a01d451185dd17e915ee474877d11fe28444758961045a22d42278a2b08fe1d6c28f873111062204591845d0f262cac2ad8cdd0cf21e944278419029f053c73a816f0af523fe3be88b511d201e42c0874717e20c6c19a8329067e28bc1de82d10626433c07e862b144628cc4ca88ff1b7128be31589be91d323a41168fcc91d322d436887470b021dd41ca8e47089e1dfc3be822d013228bc4f188e7124a257450b89c113e2274c881847f146a220c4468add16461e844748bb10aa239a42ec8403148139a64998750976328d44418add0da21d1c2c08775072a22343d088e9164611fc22780791faa2ec45208d818cfa39a2520ca35111a1e8425a888114a6296c3ec8f98945f160445a86d11c8e1dfc3be8a2f1372272c6c089f2945f22d42c086d11c8e1dfc3be8a2f0aa22cac5208acd8c862752520c3290c86270a517c581116a1b44723877f148228bc04c80791faa379c7d74a41813222d403c8fd51f5e17940d08f0108fe1b443a385810eea0e54723844f0efe1df43ad851f0e62220c4408add14a61174566802b17e2270c4b089d51482015c07080df080642043d487a50012213c2bd8daa9f33432452080e101ba2e7c0c783d0948339d452083049e031b442c08e470efe1df41168f9c916b1df404c85810e8e22d436c8f010022005400988c991922e3a45ac22d1f9a22d263bc9e309ee27c245ac0991f321d1c2c083c1219e22d409d909718ee472c51c4c7781323e643be83c10276402463b89c30c6e23ec4de5009878204ec3bf877d13aa18dc47d89ce98ef28d44418b230f9604ec2c0874718ed3e764f289c91b0226da7ccc77f0efa08b48a38891002200540098bd5168213dc43c8d8100392ece544846b1fe21fac2a78511077a2eca74ec3bd1c8e11ac2378f9d20553a167f38c7691f7160484b877d0e8e31dc65d88fb0a9d39466a886069b6f11fc66585d11126401c3d74d818ce60ca466e4c058da61db204cc0990b021d1c74e4b1387fa180a466c4990b021d1c2a48ae70b6613a204cc0990efa28742c087470a7222ce3168a12813322cc1e180990e8e16046c082931c7a36dc4668499045a1dfc3be81bf06362c4c4f28961142e27544758981105e141466e8883144619d433b867916462ddc7428793180a1ea44d783710fc63942589c099116616043a383c31b6e360414981bf063623347cc8b129ca329fc05b8e50a00307441734f99845a19cc7c5d0b919b922ce3be85810e8e14e44598e4f942e2c4e3158a0e91671df42c087470a7222cc3188a10916718ac3bf822d0b021d1c29c867313c226fc4e883291165289e24c85810fd643ec27440998e8e16045138d8105260a3c1e18f8b0efe1df403b82d1219e06fc18c83831f320c6c06a8127026a3ec41c98253013216565098a1d0c5e266a04ccfef045a28ac27b847f191239d4441888d00722b745918acd0b2a2c4c04c841b20022c8c6658dc90eaa1e4c4b082bf1c9d289e7c58a27142628643be8a1d0ba2271411689e7199622646ae9007857a43d27fac8991995289e7c5877d144e3fbe4f98f438c5627ba513cfef0e8e16041df90cf1f1608b43bf877d145613dc5118e851e86289c398888316463fd44e08ccb13853fd6116877d0efe3e2c51584f70e8e3fbc2c08a23077e433c7428f43144e1cc44418b2316263fd4800c62b142d3fd627b8a270e62220c5918b1308fe372466e82bd1a213d0e5fa8fab03ba3d0a7f7c3bf0e8e16043ba4f8b8b023e2a7c7c6c521e1344e1f884268053344c0144f6f8d1a1bea76bc2031ea932f60088cbc960f06e4109437f8e8e3dbc36385e107821db458384411dae) (q (ReplayFast.packedGroup 6 0x22b229ac01300220054298801d1e8239e40208c7d09de15ac74780150022004c680849912a631f423e870f182229644478531065a00fc8178553156914c600a8013002220cc29a894f0a6221d4558893710a92ac60088013002a010429a894f17662b7a298c013002a00440208535129e2ecc5c7883314b222446b785308a6b2ac474d8011002600544198a5911222d9c43a8d6f1b1a18d45c780dd15d601046a788791e8214d45a08ab11d363aa433a8c231b1d35be5758f41106614d45a08ab11d3600540098011108e206401887810a2a1d0c1af8d8f192b0af42bd4b678f0220cc28c8b6695d720cc391851519292b7e31a8b8e90671e0400980150022223c4198869080a2ac474d832d15be01bc4a9848115d62e3c2e48d6f1e8245f46c782bd0aa644726b7cadf1ade2f7c6c74d6f95be01bc4a98015002600444198869111e10145758b8f0b922ac474d84810a6a2d044238819006244b2575c48115623a6c1968013002a00440208a730c3a2f7c2e3870d1b1e1cf415e83690f5e21d44168dc295bf004c00a801110663acc4344833802600540088ab1008200ec5d98b8f1066363c6b785309067004c00a801100822ecc02a8953111e154c00980150022223c0208bb300aa254c2408ab11d362e3c390853516820cb441985c70ba22a6c43c81c522d6257c1fe8ade90672ac474d82bd106514d653980150026004401d8aeb0026005400880411d66253c5d985349d6717b445f4e7f8e422c7a558cab11a831c8c3c08b4894b3142c52c4ab19a820d5455888911b1a19044a78e7b8e422aba558c013002a004473f8d4106aa39ec43a8c7d14e62ac46c780411d662ecc45f4eb39e82004c00a8011111e2e3c02a89530ade3acc05b832d083211d2759c05512a6004c00a80110aa6223a73fc7771e2139ee1ab8d41802a004c00882d122fd31861cd831d057a36c2572c39b18c129c60638199023929662488d0090fb362c00980150022010463e90950a02141c4478ae510e90cb61968b8f10fa18c46c5487d865a2e3c0098015002229c41968b8f0c4e253c279886d8f022f02196c4f3002600540088041065a21f452c870d0e761e0400a801100260d160208f6b10d90cb60088a73002631f400a804109e64254608861c85f71cc417d8eb316810bee18d80150026004401d8a73065a2e3c315863305f62ba442a432d863600540098011007631f4539832d10aa2ba411a801d1cfe39ec6c783231e1e21fa196c015002600446a0832d1b1e0d1443f4eb3802a004c0088731146a0cfc752c3351d3b0be443f4e65802a004c00886371cca0bea552c1830e5603f42718aa490a7214c6444e7382c215a2451c5171ad5225e4518897045d39a61648ea49c9f03bc0758381007938f627381830e6d38c61648b8d1e8e2b12714c5d918de37e6759861c9b5b1c1c19d82e0833f28ec21182090bb219847e78e3d1b5a0b4c6518e312365056e2dd85c302b6067a6f4cef5098936e61aa8cae8d4f10dc35386509b6f2b040b085e707d63fa26bec4950e4e10242648ac10c0d35ae3938d7c99f314543dd4cbd92e2267c4db84f9016e3a0403789ba981f1d146074cab871a04fa485cd4f0d6a033e3a68ca10cc5026e485809b019d317638c849f094236b41018d2897cf35ac04c884e97a3109c78f807b17cd213e5e8884f13b5314e4fc867513f9300e49789ea97fb154c4004bf193760e6c4e64be78d7e3cd25e8c84f19552f3e2a989c8967b235459e4bb398de1afc7b54bb18b12143c2754b8792d6044a5baca51169a01e475e4b2b9c4a314a2cfc79d0736167c4534b218e9e1532571c9b3184e271a047c49109da13a40c1808e952b290475e4a8783063af2528c50b092237e45514a4180f2060c5a68f08811f023c07d4a3389221c8c2638f5f01360064518caa3205213b2481c98506420af44038903133928be7148a02944f28345138a2b8c7a2882513c3d505b6289c4ec80ff1a4d289e11689e90792289c2158d26944f201c600898522a602dc2818b74923f02dc28184b091ff03c409048fb8e26006c466c1b11a5123262eb883e916b1c443868ac490f71a4422342ab846e08d415581ea90d717645cb8a3b07622a22429cbfd1bd1213e240847f13d51fae38b8713194a082462040ad86760b040564747892a125c43d46d989d603bc65e46b781120d7c4d989e906aa271c1b48985016e0d944ec8a030aa6058a354c71d0e2235f2344c2a116420f322d4c39b0eaa095c44f880718321e8416f8bcf1cc5160619985530b5115ee199839b17ce0fe660c825682cb059c0b2830086ff272c27b89c8845b27a42028a0c829f3efc4f34099845a01bc04c837f029e02646018a50829f02641bf814e83ff1a2448f86f8829f02640ff85810e8e053c35b876c83ff02640ff837f88821b342c08747152e3eb41fc854f21a643a217dc01514610be663e8a7315c507fe3be8099029f1604601837f21ee43bc00a8011119102660ff8099029e0be48528a1c85f302640ff80790b021d1c17c849916da2ecc3b642f983fe16043a38c5f029e27140a7822d13ce286404c81ff17a20be44fa41ff829e1df450e81ff11650be66db8a1283ff02642c087470da21dd41de80990da2053c4e281ff0bca379c30c81ef200e053c3bf89d7138a266c19287470b0202643688775072a) (ReplayFast.packedGroup 6 0x2ac635a85e11561170e35a85e10b862ac652c86628b8713cc66986f30326170c2e28dcf03063a8c0af811b1fbd2a0e5418a2094b329646a74a838d6a1be453bc68714e718f45064a598bc232847378eed1941295e1048890929f154c50148bf93ce154c50046c18d821afc008451d8a3a16fa265cdcf09e1130e261870f099522462f08dfc856b3b14510425d84ba0ad2447c71518f121fe2c4801090f31c4c55e871518da13ac07580ef07023d4a43bc77d0b0e1dca43ac4fb1ce921a600c8f5e90ab06c410941df9236077c78d4849890233a2423c07d1576003240cc7f911251aa67e7819f041228ec5448181062a108c7b140cd8bb20b44562401d995e0d7c18d8db9238e03344d0871100da25cc15d871b05b20b5c354801d139a1ea41f489c90bfe181433781c51d22290c60e40cd995e0d7c4d0871100da27644da91c712e60c6c06688191aca272c06e89d912e60b6416b86a9003a27343d4883309f2272240cc71d1caa13b42c48b888f531c7438884091ebd1aa616b82d9003a02242b086a8819b26d43ad82db05761c74388871b0e8233d41b4861d0c2e25cc0f786950f520ba455c8c1905b2229c00e875f0ad613a44e58e8917e2022454187bb00ba03323d4c0d509da03744e5457b806a00dc17489088adb1c4439f45318ebe0a043b1443d86c62d421aec0110b16313a196c58901f50bee4e38e8913710be627f873085bf0b6c2878515137226dc0378cbd085e26ea162c99706aa27020fcc3c50021010603d83c6807727744f289b719721a7c419401d80ea01cc038801c806334a41f9861c802b18e44de4011803a362c00886491b19004e2ad86770ea1004600980150022010453982df129e00b45c787a902423d0400e8d8b065a1cc401d803117a900ee0098015002215ec447812110923d02018c88114a600ec2988eff16823a5c0fc845d11062ddc59181211e82005400980110f5202644a9832d108e00c46bf856d0f6210f201dca7300260054008804105be253c0168b8f003a362c19682fb111a1e844408a5305f23a6c16f894f1b1e078c3d48013002a00442bd888f0a6204847a08eff16820cb4423803b103231f4539823504660d7414c887507a2062c57c889101ba0b140fc830485f3086c17c47a99dfe2d0410d801d1b160054009801106523a9216fc53102423d0404c89531dfe2d0410d801d1b160cb400a801300220bec16f87a906523a723d4c01d1b160cb466e801d1b1619d4732887885bf22343d0888316ee2c8c423881900620cd472482551cba1d4c02b855705be17bc3d481c9156620fa2bdc1211e8202644a98553003a362c1968b2705f514c60908f410132254c00e8d8b065a0054009801105f6220c591853102423d042bd8849912231f457c457b9dfe2d0400e8d8b065a0bec4418b2302423d0404c8953090e0e5400a801300222f543a48397073215ec43c88491c923d946e4877d19be2e3a424c015002600446c7887719563d9a2bdceff168200746c581211e822f54194832d05f6220422e809912a6004c00a80110082211c0188a7317962e3c2b687b10022004c00a801d1b1604847a0809912a60cb417d888316462ddc21e8d8f108e20643aa8cdd1d0615642ab866f111e1e943958683129e176c70e443d908e20643aa8e490ea615642ab82df04b21e92090ceff16820054009801118fa29cc21e812089a7212422687a50abe0964357443b890e15bc0a284d307ca10ea090c12116c600746c58eff1682004c00a8011108e20640188fdb0a6b0cd412b42c588ba294c53b80dd0e0e0b141618c2509ad14c6741888e887b0e541cd887f14ae0c62090c01d1b160cb417d403f84ba08ca016c5d90c39007663e802d1b1e46840098011002a14c400e8041007e36340908e29117d048601f8d8d0026004400a8531003a18ec434403f805a363c01f8531002a004c008803b06be467a016c535112204847a0803f168200540098011108e00ec40c803118fa215421e8e9b057a31842bd80ab10ea0da4016485582423d0401f8b410026004400a8531003a31f45398d8d05420cc442a839b1bf639e43b0485590fe295c18c8e79072a0d161a287608b032c5c18c4345991e22b2090c03f168214d444880150026004404c89530242145428d888f10ea3f6c724858082431de401f8015002600441a288550242363c005835f0e7d048600a8013002200ec63e82db14b221d41b48bef0241296600a80130022392404c895316821cec29a8891002a004c00887230b02223a1a2c01300220054298801d068a22fe3178b8e807f00fc3c287430e760d9439088be906700342b78d2e87bb121c41943179d9620e201fc013002a004428a888f0a361e1463e8a73007e0c5c1ee403f8a62005400980111e8200fc29a8891002600540088515111e11fc298801d065a2e3c02a8953106715bc63343dd8a6a00540098011007629cc3f6834507ba21cc1b282aa868b004c00880150a620d1229ac50f0a690c5e1a883b3062d14d600980150022010463e84ef0b0e005400880131a0212644a9804118fa13bc2b5870f14b2223c298801d065a3d0473c853516821e146a68e4b10ea363c05b875f114e1d966008e808a6b005400880131a023d04298801d1cf2010463e84ef0ad61c74539853510fe407418a839506360d543b28d8d1e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26cc3aa839b1e65225e15b8047093a041424884990e1e133447f89891202262c4c6893913220af467185531b3e225c4cc899d1d0629541cd8899112602c40818c1915a61a8485048ff856e011c24e8ac50c8e23fa562c70f155d23fe248849913fe2754475892912c227944e188970aa6206450f449d8a26124424e835711fd225e387851300d9206615e85a9866216a2272c2b70e1e1e146a644e1970a12ba26ecbef0e1e33d426e874088df206429542b78e1e2c7c287849d09362fbc3878719056e138427185890b0a2abc379874109ca124424d8bef0e1e3a3c1aa846e89cb0dac7a6901c88df11bc44b919a856f11bc27282b70a1e124424d8bef0e1e2abc3a0836b1d1e1adc44bcc370a8616d4785839b15421b6e5f7871d0e2a1c6467b8761049e1a54608804119510ade272850f08de12745f7871d0e1e1c6444b8aaf0e820dac1018619056e1b6c5628b16856f2fbc272870f0a1e1d041b582030e321c74022803f155e127444b8b1b056e08cc562cf2320f9225e03c8e9a82ef05dc77044e5912e2fbc5ec84e51e96328a535c71d0e322b1244bc50f008a124424c8bef0e3a11f438c8da70f022f341aa82011b72225c0e181c5186e43642a180b71e160ccc28182e710122b842588e81080a27e22aacd710aaa29ac3e34d7b9d4a25cc6bd896e9d4b3a9419b833313153a964d0833d130d369e287849b1b4e13bc07c850f1d4a3cbc2df4ea5892212647394da78852118403c815a88df2fbc38a870f1d4a1de428785870eda3b746d3846f09de0c2439f44018b321002752c7150b0e3a92759c0b702c53a963bc87709d3b04b41c14e9b884a03ec277494b97de1c3c4a58cf49ab7356c4d74e8f8bbe3dda73cd111225e268273bd1a3008a456a737c9e10ca6278a167c2c9059e3d4c6c74e658e9a3fca725c7810a1e3aa41b58742886b10dc21a491f92da101448f4e4993f212044ef408f89da023c0c18ebd098d38f632089889c6f269c24089a29c3b01e403b86de92c7178c4b140f3815201c201ec0f3007938464f7856f13f537ce6f989f89bfb0a4c14286f89bf3265c33a89929bef3bfc68a4dc985523e0a6e1c40512e9363e6fc86169b1b01bc4d34d6997be01143c282398bb20d7c0f18e1f047209a46b44d8b8a1e01b26b7c50f195d35a60f18e369ab3006c2ef91368fab1f542944d3b84ca0aca697c2cd059e01c2652c58b1949341e2ec860d1c522b3c2108fb29a03128c4ab4ceb89e61de428789e907ba276a66fc7850fd933262ed8d58994b163400842d985b201c2515c46d0ef7060c008426d9c223d9a0c0ca0d1d521dec6b480e906aa28aa074c209194a3c3c0c08c411e6e07a42f2861f01ee03a478f804504da07ac11a477b8412178c30c86c1141a0eec3bd8a2a997f0d4c7ab47478036179469442e9941a0ba439082db1956124c3a38cc906363bfc65f4cc9849e176c2ff846b228a2f8265fc66f0d0e38d450f8753113e1e8469d87a9872a054c7c242e98e9a0b6c18d8a0d0e4224dc1aa898505d2366463a82d900e214543d442e9938e176c38e84910e8e27dc12781d901ba18040e1866f03de33241744cab8e9a176c6cc8c751a7a0b6420480709943244c69e46098cc218746948fb30c111ae635c86bb0021323e0bb8175063132064c089c313e6037427c8846808301e40204c7d934e26844d9899f134a268c2b78553079524be49789cd184626ea627c6bb0d72313c0084c6786d201141194c4f82ee0614612cac10dd111ae38a87190cca11ac3354c1d8d9233aa608c719093612644954c0d8e4231d25f7c49d093601c25eec76d0ede2fac0c2801097ab0d345cc4bb38e9a0ee473b490b818e242a5d7c425055e3c22527ca4f1e1d2e4e34f8e88971f0b5c2518f9696cf2e4c5b38b8987820efc0084b6797261dc4781859b8b3600423dcc9c31422285c15e87b896af145476c84c51ad60306060807096a30af48dd4b419dbe3adc0384b27997e2caa03fc2c90696016403b8181042a01fa22fc4810a063a042568403016a02bc22f419b8f0e066a3d1c77d0e2a1e8a0eacf2900ee303201fc1d5007e403a125c011041a092c3658296962f17941068d070c312bae2f1842315c713a42c28adf89da38f42744ab99bee27d427e8982956316245ab8a8382ea16f253bc72b1582131252cc72b20fe1802065c72b0196242e2b384c48eb3261434c897e8de70abc39b46f1a172260c28189e685f30be44fc422b8bc2328411546379d02154c52246218d921b2c00845c38aa627aa1d5c3ab002108c67a9862104622b4224fc6190cc21b6a1c6c4a1093e01c217cc63713fd08c60c28c8080eb1a6450e4073856208c2038c07100ea01cc008422b8cae185a097ca2104560e342f08c091122080c53b86b50bc21bec2db85ab08f2004417c8e6f0e9604ba1c6c6f1055a1ad42f0838d0e9a1994331824f14b10e36153801117ba0be62f0890a8457295c4e386b50bc2288454182b1055a0a9c4ec83291db208ac0088abd08f227dc37b866f175e0be41c68199130908ae35a85e1045618621c6c731191213cc4f48ea30b8908ae52b8a8305620a9c1568203045208ac51089c713b20ca40f7874d0b8628d4441888116462ddc5298ab10cde334c3798193071a2ae43ac89f70aa2373c2e04ab9938e26cc57182e90156035406e811b1309) (ReplayFast.packedGroup 6 0x129c4c04d319dfe2732683c0b70a063a025fec9a71aea2ff44d14c818d0e2f32080c7531846224c06a8fa715a615ac3b08aa302012fee2cb899e974b23ac4948961143e129c4d7898113863b8c4ea91a713c929165228f7e831306241e9476f974a2fea39cc7210ace2d5a1aec7450ef219a41e083bf06b9070e0ee81c28cd31de43a287710ede1b3c652465b8ade26e41cd89ca8b8316f439c85c0879726fc4e889e10cd238441e540d381a6287a29ec66913c1040634f8e1081a7279464089fe81530764808405f8152017c03740a981a615ac7548e35026a026434586870bb615f47f385830afe00441268d070a7a110c32b82d919522ecc0ae8ad10cb6287c51089f71f7234e403880a901aa04044298d3113d134e67bc81d90c8a267232dc0d30b0615fc71a81350d163f9c0088d070ad6196a698c5171bb9341e3a58a971f56153254bcf851e7e2a5a32dc74b0cde110c32d82d907060e547d3405f9c6a04d43a5868b0e4e124c02f854d08861f0e16c8c7481a738d409a81610a8e11043a580990d0e1a2c85580d31dfe1e2423d87c299b311fc27b845a9837156c44687a111062ddc5b190cd0f6202343eb84d3031d20ae27b847f1056322216cc2d705b1129e28d8d070112306c02a89ff1422129c41c8cd913e61ed450f806d0e424452683cc1b13ca13d44f98cd9a262042c4d78cd9189a01b2253c089183601542534cf5885e3a02639c2cb18e533664ea8a1f0112306c02a89ff13ca154c2408a1112c224a44758755113230643c885d313860d5c66c839505a20c4c69c80d513e615bc7ca4cd991d6258449489d5143e306c4f2808900aa27fc2408a110aa61d5444c8c190ba6270c4498ad305b630f43b189f30ad612746a14c1b8a322d9c4e18c1b135e3bfc4ea8cd913fe1ece04c8a1f0e46258449488eb0f661eea66ccc1b135e2d9c4e18eff13aa022450885190e46258449488eb00da287c66c89f3090e15bc85788a71832174a66cc9c3073626bc18e82bd12c224a4475849115f62c8c7144c1b86c214640448a110c4e32bc5044b178e9a28e23f7c4bb08190f5e24087b707ad1ece0558c6087f30fe474b4453864a0af466c42c78e9206fc1de87790ee22f4c2c6858b187507a660d8a74811302240f489f308a613d44f240898112300422989e511320b1c7418cf488a7114c3c287b31a0e26ba044c089001626bc1b083a48113114c3c282c7143e07a44f987ef14121c8458b89e5011227fc70c9045187902261638088962f275416d82c7143e07a44f9851911ee32bc1ab90451fb22c5c03e89fe8fdf1fbc4f28d0793aa23dc1638a1f05b607a44f98b1713fe15bc5b389c31fb21e725b3c7231c312c5e28c8723058e287c4b0892911d6124c3dd874f015602fc6308b171472270a3f7c40503d227cc23f84ad094a0b1c2a98cf488a7114c1ab87ee88a70b1c0f4913108a628243f7831b06d20d84475892912c2287c4e18ee313aa26bc15e8cd913312a2668e8452858f02644ff877903d227cc243851b20ee0b1c5e08a17126626bc50485cb0ea6226467983570e85114e5e091490e42176428c845314cf341c6988608894f279476589fe83d3129c3bc84a70e922d9a075c0eb03d1129e08591310462270c4d782bd143e299c2898961125223ac4ea8ee3063a2a246578a0904ae2bec4038b231c521d4c4f285ef094d2a2611889c3135e275418e8ee3057a287c4b0892911d60da44cc8a890bb2369a544c3690462299c2898a8911d624a44b08a1f135e08c44e182bd13aa3b8c18e83691332144c5e08da7941233660e68c7b99b2095a544c7351332270c4d789d5063a3b8c15e8a1f15f62c8c5bb8a8918f62822544ca1f138626bc4b0892911d6369c5448e298eaa31842a88d8295132a244d74da78036108c7144a89a27e2a6a533ca6706c21392533c70f0a2632bc36bd1a3167d08c61ab80f104621c745338bee84630d5c2898d43147a109436b818504621c6c8c146d78dae369a118c513147a10946a1818523062a2416982d5046139e67358661055e0c3c7964da79ea6139c6514d4d830a39aa67ac08913fd33ce8b389c2982301bc28a8e391641055e0a881568bd717ac7d34b2180de14543918cf9027224cc0558ad90e8230dc18d83551cae0af42da42ab8e8e0aaa09cc06f0a2a04e2434c355182108de73c8971133e0ccc4da4235846e08d43a382ad03d5165e4d0839b1365055e3a78f80827304e4037872315b223dc2498cf9203615840a89005164104e60378157027201ec10385970c31055e56c88f70afa15840ab413980de1c8c3a0835506ca2b6447b8493013221a4389871b0bc604e41e3840d098e12860a88b2a82732c5c2f2871b0e2604e425081851ecd21a624986190c2e080c6798079084e3ecc4344cf3813200447c682af0842444c03848f78e4623da671c07b040e186430f870d0bc6468c2134c4b86aa22d43f58e01008a30467038b7d04ca07aa114c61904521bfa250c4a1003201e4679437d8ea60df46254c0586aa22d43a042cf859a0b3a5c8c8d504652c5e2f185e500e12b162118b6891ff1dc45c88c05112f0f04008449d856e2fbc38e8357093a2b1c0234817944e205c50644e5856e1c3c8d182b7008e12742728513092212643878897133e26844d38987064a367c4d782a100da268c2a989a1133e)) (q (ReplayFast.packedGroup 6 0x293c2c08edd0846030c4644a4f92661b042c08edd0b1203e42788bef0776328a464c9330d7a33fc46485f10d82160476e80f90d2a185418a831906360e543b088a716c61cc432484f30a0e18f40398992919324cc36085811dba03e41188ea9056e2ec22c0c93311921af467f84cd0d2a1e046a0858106aa22d439e48c992661af467f84cd0d821afc34a85f109f618f446445819e4637e4320806f18a637cc2a98ec48997187c10884ca88c324cc35f807b19fe11845cb90c688c340fc2f884fb08c21cc444687a11102117414c807b218e178c2f2871b0e321c4c49986bf0412187c236858101aa02840068ae718a51606104858088c324cc35f846106820cd46f38b971d6e3aec2f190b5171923264648a4f0e6211841048ae901da32fc5c683b11d760cd481f4ae988c20c6c4998eb7008a0d04574903e949f220456987610ebe0e542b58df305a204ec7128e84919323244408ad30ebe1d3c6f948c98e620c6c3f584608dbf1be467286de8de72f5c502454b8a9624ca36ec64f0a510a9e211842501f20e0407b413785862322039ceb701d610943088d0b054e3bb418d8ee30be204dc1948ff90406273c0eb80728c230d4c52742a79d6e0a9c21585f0854f3adc0758423084a19bc26686110dba1bcc2808f230b121b04008838118120a9c05f870d0df2168c6f446f38ad61cc44408ad320b6161c67f46dd899a1b72308c4cd1d6e24cc79580eb1c9e184436ec4eb1dea1b747918c530a023b3a308c93301d610943088c0910fd184649980eb1c9e19bc3088c8681d728fc27684e901de03ac3794a3f8e3228fc5f74f2b8a223ada09bcbef12663adc72784230636293c6858eed0be23fe469780bd026e03ca776d1a30a26002c743831d139d3b8e68589330d8200446718ee30be1393e21184251c9d3b8e19490bf1ff1293e0788a4f1e1e108c06146839dc6281c3418a5c9dc719e433a91be975715dc5d54edd93e219d44f644619dda37e47718edd063624cc3378ebb063e0ce468585f10f06034439e870d0e22324436086f71cbe185c23080109e47278c33a89de9e230ebc1d880109ddb0e3c771cdf91dda3b8c4e74f018f0224ca776cdf90cea274c771c3311d523aea691c7811a453b766fc8eb7067a40fc6fc8eb7066e0e1475dd1b513513ade4bf867512f53a96752817b002d3a96050817b00313a6e27b8a349d1f142421284e8988331041884e3186460af41d14e23873614d2045c573011510f60ce878708792926388870d041229241a68c40989738c46254b1d86aa1aa22fec7230a2a2c72179c51505e607942fe8ea31c453a2e391860114b207940ee87389c6b359c18c4ddd8362079a6c5c0d7015e25ae258896b021d2d4e2ba8b529aeb142c6574d6b9cd23f8c75385dd00e132c63bc858715f232c47844765816e1d921c8c72907222a7a65ecc8911062c8c2ad90c11055004e3c980130f4a09fc5cd8760993f0e7c64f4c818d4631761ce8760989b03dc2784c0f994a1dc2606cc4d1b152ff62f185e5202d04ae01e812b01e52ece28b84c516af0b5405f48f591ea3dec4524aeb8a22350a563c13f0e3d0fe618e83f88aab02d42aa4895857a2252522c0c31ed11dbe266876e89972fbc2654967827e2d5a344c3310d1105f60bf817c8e7304fc39c47a980363a3a357c3330d5d1a9e2e886a68dbb126462e42d385a62b1a1ecc13707b11b6e5f79002859b0e347de41c3859a070a25bc49b15d5121604c8484892f0b445d943dd8d8e303a16ac4951ad504fe24a82d481870b4c09f4071818601c2098c13100e104ae0958070826f04dc03840f781ee01c205dc0bb00e102fe05f8070817b02f4038413d827a01c204fc09f00e1029e05380708147028c03842d5892e01c204ec09d00e104fe16a8070814b02940384091812201c200cc019027d005e00b813e81f7005c07d40fd802e03f21e5c9910aa626321becbcf139908be0ec8045045d017e0ee8bee807710243e1401d80be1a1c33785db1d523204080801d06ba1c8401d84a72262386463e837d038a18141fe83cb14063f2c4f4855314890f2e1e5869f096e1d4c4498ad30ec20e6c17d8bf086fb0df41e5869f07ba12de4e689cb179e15bc61c43dd8ea62264449880715a6257c17d89ba86fb280c4e389e913b2154c4b3432d997a26e201dc03b233a36e43c284f3065a27944f08ceb13b90cb639084b7065a34e44c2897d07ba25e2196c4b7109e0df42a9832d0ea226cc44c8c010db90df64d389cd0ea60ccc59c8898865b154c2b78637156a02dc6ba875e80770cb44f489e113b625d427e803a865b4184196837d096f27ac4bb8637016e26921beceff1bb90cb64278a15140627dc2a989b3138e261436e8419105a117464e401d99021c840808e350d0e19bc6c58b1f0a1e35bc6dc86b7003a2fbc3d48cb50db50076640850f02021c846c58687163e35bc35b8db900be468c754866f0bb60cb430281c5096e30346dc82bb06fa007225bcbfb17f90cb6287840b00320fa472a832d09d9040608087211c6a159c28a8e8a8203320439085db092e125403881d90c0a12dc0368c810e42176c24b849500e2076430284b7195e0d946dc893709223aa402f86870cde17b408082e9136504066ee89a5137227cc4e5839b020137766ee856f125e269a6eeccb5215d369e27e83dc9a73) (q (ReplayFast.packedGroup 6 0x76c0d882b90c3206d412585af09ce04740ae861a8497143c27581170b8106d62ec8a9b036a1c7c0ed85a3081613ac44785ff0a7e092c34741f190c6148c67e417783e205dc390806c82ef1d2429e81f10ef20a4435e86d30da222dc652817700210a4629e858d0e46002c1638ca50d9e1b1463880731c5a1d6c6068be70f6e0af4148801519e50b1e3ad8c0d0b1a1c8c5f3800b0a7a0b1c0f887790ee20a5439f817700221b342328c7100e616ec2a8912519d20af41de8623137d05de03c81768e7f14f414a86c3112d16360f8806c8b17029c410453f852a3fb229ec77906bb1d245e9876d077e3292163c35d05231de43a483bd058e317c5e98b6d06ae1634652858b051e0a421aec35d10fa05a4361911686bb14f404c89f918921d2429f835d18e2382c44c87b71c92121c65889ec8a7b07c43bc87250e7e0d7c4c9853d141214fc3178a048a7b07c43928aac88a314843ab41f188a20f041df80110ef21d24652876d0d8611941de853f072a146c28a850f0a7a27cc50889e51302270c31a81f113322f7c645453d8a7e143c28a87b90a7a1f9a3dcc62d13c114f629f850f08a20d7404c85150a361d6c5f383bd09e614f43dc862d141d1ee63168c5906b625f44df88990f2210b464e46698aa62d7a29ec62d0a79114628785150a3613cc3bc866908a21d2429f8bd310fa1dc487e8ca50b160a3c14887b917be2f323dcc7490ee215ac3ad8be70ede1ef447f8e930c5a1ee2148c74905a20a4477248ff813228444d58a0f13c225f429e8ea118023fd2195d11b12de0cac4cf48ed87d234f2472cd330c11117e2a9845e916f1de445b48dd92f202dc4ee487d8ef21d2482c8c0e88a31de443e8ca508a122de7818c0e90fb143c43e905913e521f629f850f0fcf18b44f7453f8ef21d2447f853f19491a0e2f0872305a22c5c3a68bf7027e2f841278ec31e9a00446828ca2846b3aa41aa820904691a061d38f508adb225c3b8449d8f0214543a1446388aa2ea45b5440f857e07420bcc589185d01ce03981791e4217c2153c39f217905e677f903f1266118c76e868118a605e4685840f1d6e0c9c3418ebb056e0af415384811e461c8c285849d0e7615b43bb8cfe854f342c75d82bd1d6e01cc63882a70f6e3c8c44c849d0ea91a0e2318edd0a1e2b64341456d9a163bfc6d18b148a9723943aa449d892201cc2a88c851a922dd45288a871ca9103e039854a82f312742318edd02f224cc3c08b11081d1276231850f1db905e62318edd12661f9c24e887d0856350c1ab80f1147a011c091846d02f2460c3c0856c90fb1f9c75d868118a6118c76e80731d6e28cc7918799816e154c28187988fcf24cc3c6c7811705118e2318c530d0301cc02a87231e022d22231c4630d0218d46fc4681890e1a046858463083201cc638893308563adc64e88390f22229c3c68cff22fa426c75d478d9dfe368c03e46818d02002c03989330de71e0475580d08d031a04231841900e624cc34183550c4e152c75b878118223aac6298ddf016e154c23a856f058e33fa341c07301a11a0649984f509fa3c8c6918eb68b3716642cd446380e61bca153c2bd166a1e32039c2a7126601cc57485f0854f314c34082a71a1624cc23186bd19fe1a5403985f107361d844528b231d523aec6fd8e83154237e479188f71d6d118e03985f112661e0403985f1126619bc37c82991a823aa4791806f1d76314c2a984631d6e140c5ca46819dfe40fa231c0730be224cc7548ebb054e342c2318cff1b3e44c4386903f1b4618640f788dc88c724cc03985f10cde1ddc37b87770e9223fc2318bdc80e724cc0398cff05871af40b4c77d0e922fac652876c80e73bfc81f82a71a160ca46d1816900ae01ca0b4c169114e2d8c039ceff207e0a9c6858a3509e624cc31e84fb0a0e192476e8eb71bf203ac727807282d33bfc1538da30d022d6c0b4806100c61a0a0b4ceff054e368c81f8d0b065205a451a82c3111a1e8476a41699dfe0a9c6d1903f1a161e745ad83290d021f9c3418c9f0ae605a40b78edd18a6225475d85010a0e3c8c75b85611ee51f9e77f82a71b461d8481f8d0b0f3a15ac13886ad0e5e23b427d8fa910fa3b7477a8e8e85873bfc81f82a71a16368c3b08329146a22343d08ecd054e342c77f903f146a2204529879d1b462d6c194860b116e1a04341816f07462f2416187a50fce19240fe48ed89e613ec28085071dba3c8c75b85891dea31e23cfc14916010a9e77f84611bf20a9c57346818d0219dc503458188221d3c51c8581084e0fc481c8545002215ac1dc879f2019160623684670a890a9e47689330b020a9c76e8461165a178c72f801116d20fcc208801b1d523aec5278cff0cde2e34385874f18a615bc6a08aad1c323c8c2798eb7016e2f5e2a98474971b0eec1688e5f1472431c7b386f902f61cd41894b2d884e2f6c30b861f0e26084400883bb07b123b649985810cde1e044764ae99a8201ba230ca4f054e3b742c089330cde2e5c464871b0bc6326c21384611d520d540744a4f877a24cc3a4877d16590a9e5748a4f0846030c4998b8d1ace0a9c18c4b8d95d203e46518bef1762293c21180c315d203e418c820915ce37e2574cf4b149d21fe2c2887e949f24cc2c088c91bf2293c573c6490be1132e5ed8ac501ee132a527cd77155d2326104861e8b03) (ReplayFast.packedGroup 6 0x20e43c88b231046095c77c8752800f1a64003804f127623dc4cb863b04b6358a027c6990eb6013c4cb8107096a32bc11f44b58d3212940278007020e12d403788970aa6265c1b383571ac2414434444b58eb6002c4a38d7284b7001c8988d610d32257447389251ff61d6c34a87210bb2443c30c8e191ae607bc4e0905107f1013e0038ffb0d2a0da412d8ac5009e144c26e80eb0e1a338c21286190022080c143c0f51761096e003875b020e471c12d41078a36001e34c8ffb0eb6001c49d81070c8e265c56c850f1ad2096e4a18b21151e154c44b41cb993e2aec75c4107800e24ec34c81070aa623fa083c00712761d6c3ac8d73016e1a644ae88e7124a3fec34a810704360cdc0e58d610eaa318431d889914aa27046b18c010e0e1c842ec86190966083c69f41cb8eb635cc083800712761a643ac878503961d0c5e083511266250c4e08751039a22644038b5083971a643c2875b0eb235cc083821b000e24ec05b8ffb0d2a13cc287890f13e20a1c7e28ea10e4231bc4168ac90822117464e89c0820f001c49d875b0eb202dc34c8ffb132e041c0e58d610f0a32b43a189430a1e2a3a0e5c0b712ba239c492833318c21d5452a89c111321c1c6028c0114d1041e34c899712ba239c4928365058a31846b040078d321d6c3ac895d11ce249439185fd0a2a35843a0831b000e072c6b98755113e1e8412d82c5073631840838b6484b71a843518699124a25743ad87591ff617f46b087230a2a1d0418d81cb1ae6001c3aa889f0f4217d43d587d31132201c70288930ff21a5410d82a10c761a241b58e1b1ac61d7409485d90c320b4443e820f112e027c295848713e108fe31d894283971a6439185150e820d7c3238996800f1c8c7fd86990a2a1d0418d85fd1ac2129435086a3000e0d2c1af9051132e0a841e6881d10362c8c56981cb04b6370411f425b82821d4c705866f0bb2296211fc95d11ce223c42641cb8cfa1d4a0abc5e30bca01c2003c5510e461a6428a8741063617f46b0875b0eb2257447389250d421a8c6b986e31132227c40387a11c0a19fc0ab88970aae17d42ac8a5d173e01a452384b50fee0e6c1628c150396001c11f825a82af1c8c80d815719f119fe372867d0cfe2aa470d818b14b91b8e3718752921f18dc47fc06f13f922e62088cce916f3784006489793fe1a644fe488f8116297242cc859111e3fec0bb8a14911f05dc85448599ff615060bb8a1e853f1d2c39182d1053e1502229c9d11242256447189bf2086114a2a0c72309261d2c58b8d9b168204f424b854d1c7600447eb85408937143c24d8e5509da162488447b3963a312a1dacdbf1c2d0d163bf83b5181d0a6e198829b073a1ab41a24221838e072c198896111d624a411085570ab234243d284390fe208f421a88a5115a218c3d08655173617d61cf8ed2886b022c3d88b9b1be908864b088eb1252072c19887551126227c56987f90f42022c21a82211c3510d621a852d0a5204a42b88d18858f14543918ac3058e085c4ff42c7942e28242e58d390a2a1c8c56189d5066605dc50f807315e622644498859100e2b4c702808b0f660ff416384c7015617d417342c78ff22b4c16347b38bee07347838998858f287c4b088eb125211f42488e1513e615bc03e8e890a621aac523814508721e3a10bc9d505b6129c037874f0e46085c40385152036158467c82c70f6605444cc89c31f0236e448342c780de1c8c249874f1a720ccc16d84a70a2a406c2b08cf90f6602ac0a889c305ce3e0451c81cd0bb6282210bc06f0e46026450f874f13aa34e419982db12c223ac49484a704ae0e5482282d10147128467c409f8a161244390809f01460b5480b84c4813f142c248872109d613b4236888f081229440228f891a9a085c26280c1013e3b645d880111ffa0b1a10bc721042d223e248850b09d61c8410b84c08147124439080a3098e249c08690168147102424887210aa205dc7518567042e028c78447b985ea079455542f58e4e1ee417a487d8e9e01bc24987230e3d20862b7916317c91f9e16c88b88f731c6c6be8d2e8c0f102430347798e920e0a3b6c513155a06d239fcecb13451b3e652856c8b5f16bc48789b08b5f0dac4c386cf0b5d1b5e2a98a648d9f25bc36789a30a2a350465789af0c7626a2367c99f09fa0374252817713662fec4238d8c8b5f16bc4d245bb8c8e26ba2d7c36b1c9626bc2878caf223d091631a89aa807f076c2ef804501f601e45a68caf0c020dac13481bb040600fa051c04501ea03dc0518237058e3e4c06a8c75048a322a163c5d9195e3cc446a836b040e08ce0f08232848b2d3403d82190b5e4114163907d048916be7fd8cf71002229c7f58c1917891636248810b0a1e3aa4588858d0b46159c5518f091bda375a2c6cd491baa042c7548dcd0a1e057429e453f8c4618ec4ca453d821a24fc36d408f811e3952291c38b1d450b1e16389890c5e26fa163c2c720860e6c8ac42c79ff620043398a0f0c5e265a085c10b057306d436b4291857a0e6c6d4875284971d3425b85e11fe506d6272850f238e1cec5e685d915c612dc212847b036a092c2d18ea309d603bc14887688497143c3a085d9096e13945718425190a092c06380bf0b123b64148c1db209906d62878741238e2f342ec84b709ca2b8c212847b0e762c7c0238acf1536)))) (q (q (ReplayFast.packedGroup 6 0x225e4ff8e8313c9223e4ef855313f1221e49688ef1495087e37b86f90c32185c23c88d5043e084a42ccea31b6920d635b874290170d9465747e985b60cac4c4832112d91f4e3918741098a0c6c66047c186a62c323dcc645143d1db65fb80108ebb12940374759871a1d3c1668d530a991ce62ee80bc8dcb03c418c8ca304221a7400846e39f7640b418946a38e9e158409d858317151a762888bef02f11a6e05f84c6860b006c2f483048d3309ac62242f393960bcc443465b8ebe196c3b046899be6188c708467f8d3e3b12335c9e51986278a32dc65b17e119a64fe855313c5187e66b89da8baf40c433145c78e9a0b6438f42ef85de32122e0c0c90f7111ce2f08e6487c3178458b408f8922142c391808e81a7034c50f8d4101a6287c1f0886d1a4d0f864ce83e10c6a28521f0c99d0a362614021850f17ce27dc27989e901a6287c4b488f312623aa44d98d27016e0cdc39085d90c121704059883518020ff43e6880b1132362c4b580dd138e11cc10789d9159e35c435783e1038a34246aa855b167517064fb87211366182471783fd01650ba64d98a0d05d232ba2a0c0bf098912d64f4806f016e140c67a8a0288ef1ce476c441393d201bc4a78cf087ab1c8c2c6430b81de2ec2182c6651a6e19aa179c56f13990b1e2a9825b8ade3b1211fc07b00ee16720f4c75b05ee26ac4d289a717f6261c0f4807c842f19cc035c39b00d5027e11f89b3042e226450f809f13ee096c4f48a270c5a1c8450a85d9058e0bac4ec86b7195e146c4c2833316710bae3c2887284b71454391823f1366085c44c825b0f0a347c5618bc11666271c4818a0c84b7027c4fb8a1f1436085c44c862d0a2a1c8c11f89b30f22306440389d904b6267478389c7057a0bac5068b210b9628ba175c9b3138e257c15e899d13ee23cc4988caf0636471c4c2892309fa381406e8303072e104c0d187e8813f287c11f82eb0e46163415c8045163e3e4c06985d9013e080c0ec8b91093d0bae11f8217113201bc50189e9136630045138721036a341c4c2423f847e0b1e4ce825b8c8e287a11fc3d503fa287c28d8d691f21088631c8a1e842f411c50d41fd86be32ba027c0db01ae292a01fc00702ee1a540278859007e286c34e869b03fa085c4ec908302ee27dc339896911e624c466582bd063a226472b8c19015635fc52382210e4633e451785c70baa175c30c878f03de45b2110c8f312622f9c4f48a6d0f6d085e01f800702ee07f417b88590d2a17f43c28cdf07aa1c842ec8c6f10e6186405988e500f63eca0fec17710b2001c4e381fd06a21e1439e8cad1492349a0fec177000e271c50d8859009e1a540fe800b1c3201140db80d283fb05dc4e38ccb113205dc0fe8515180a034a0fec177144e3f3c06941b79c0e2e5c104835516fa1c6c188826519f5055e2ec8e1e816718140d8860c807f00fc0ab83650166001c0bb8d211285055e01f8785020f143c3a140b39cfe00fe01f8d6f007e2c6402780070a1e1d0400581771436289c7fa403f82ee02cc42c8695158a001c28781070e462c44248858d0bb231bc30c8baf08f6055c551830b036e3734751803f013e29dc745403f8e46131c74f8a77007d06de1858723202e3af40d88175160a12fc2e041578b46162478c8dcd1ace081c106807106d5041e02780070d6e034e323899c81670d841b4800702ee3bec390876c809f1504003c04f1276001c69c875b016635cc05b8a1701a6270c15e806f112e120428186371d0219346ec40d381a60d44027893b000e34e43ad80b31ae602dc7fd806f1ca62e6444b80d5020e13cc2878e8113e620b422e800c820f001c6578af681a7013c49d80071a721d6c0598d73016e285c3568ffb1ac22e94199806f112e12042a98e8314aa226438282c11802201c25786af09e6088460289988167013c3ad8007094e3fec34a80b3020e0e14822806f01a635bc1768d6c820f001c69c80b31386041c4f980dd009e24ec27c893300de225c334800c820f1c9459f835f15b502ce5b9850f009e02cc4998b7309e624ec0038ffb0d2a041c30b861f0e261c6410481b7015618dc03789fe820f001c2538ffb0166041c1a58b470f0a0114213807b1b5e2cfa083cffb0d2a178c5cb8b3e81672dcc279834b0e4a013c0038ffb0d2a31bc2ec84111ade27cc05983e90f821d4c0378899112e1e4466740b3800e013c392834b1ade3e7c4f98b73168e16cc2d38ffb0d2a31bc2088ea7197613cc49d810701662cda083cffb0bb2013c49d839500de225c2a98ab500f902ce06a80a109ae151c41c8ecb112d013e02785fd1ac1013e39180071ff61d6c34a804f1ae614543a080b313e62b142488d2f0196163463785d9180e3a2c76c842505e629dc53c847b097e01c4558904a8167001c3ad83c9009e35cc28a8b73208a270c3918ffb0e820c6c69c869501ba02cc44b84870ade01f44538c190f220c1423b84da81671d6c3918ffb0a2a1d040278d7319f20bac0ab887c809f14540038d3906660f243918a170d5a1d6c4b088eb12523fec3058741009e086c1aa89c3208a3254630825707f227cc0598807061a07f42488291159623a2027c3c9000e1c8c7fd8741042e225c69c833305b6285c35586ad094e258447589290d2a0dac1638c6f0bb21864208820f1a7a027c1f489f30122121c2b784fd199e) (q (ReplayFast.packedGroup 6 0x18c02580650092013460f80810106021c20c84fd0862209c3e68b4302250a261e8810500c2018c0258065009201340db8c1f08ee253404289650f0624e40bb89690ade0a242798515129201142a984191b4e22c423a896112aa02dc3c0919d22b624f2144c08512ca05dc4b483d108ee2534030806300960194024804d036e307c1448553129219fc6d389608cff021471c8964851302144b2828912921c8c33f8aad12c119fe042896502ee25a423b894d00c2018c0258065009201340db8c1f18622e4a144c08512ca0184031804b00ca012402681b7183e1e0c49c867f12820d546dc8743237e1e04144467f87a211dc4a684f9010a25940bb896901ba0eb4423893d07362de44a243d180c2018c0258065009201340db8c1f08ee253404289650f0624e449a869d129201544a8855307a225a42b7842b0cfe258234ec08512ca1e0c47b893888ef1e0c49c808512ca1a741af893d06aa250415e8369126a0c6c23b89452186207c40e880716460b845ce80ab12921f2c642469d8d3a02144b2806100c6012c0328049009a06dc60f87810a1e25846578623237d1a76042810712c911de042896500c2018c0258065009201340db8c1f0f0624e428782eb1d0e46fc144c62312c106de35b8783127202144b2828912820d5460288b504121cf428d87850f0201145f481b71e510a2604289650d3a25142fe808512ca25244878289129a1a744a28477010a25942a983ad12451a7623b8289129a02144b287831272020c1cd831d079e12d440d80dd15a624d403e88f7121d0a2623b8783127202144b2850f180a2b644a0893d0512252439188f71a8217f4248823712c22514148867304962572144c08512ca12941448553121d12d618e8894851302144b287831272143c56c893d180a2504032806300c20134024804b096a1c848df869d051224d234ec08512ca1e0c49c842b226225844a2867b063a240a144c081010602dc1908503170e0a2225ac08512ca1e0c49c850f15b224f46028941163e468c4a28eb312690a26042896500ca018c030804d0092012c390800b225246fa0dbc289036d11de4b483d1810a05dc4b2408580960134030806300ca012449d8943096a3bfc4a2883513823bfc4a28783127211dc4a0806500c601840268049009602144ac893d1036387c0ab8ad30bb6307c5e18a5c810b02140f78477128225641cd90a7103d044638c870f17de06c430040cb8e1a179434d40859dfe1a744a68945010a24d428383d11dea14240888bb5127a190c065873912c1044625a80810106222c4468b6f0f4204444ac80d515f225a21e8c945010a24d428388ed08ee12d43c189390102020c0438949152218f4444888b12aa20945b7802d0226104405b84311eea24f2042c8ed0d3a11dc4a084b5010a25242808731111a1e84864894f128502164a6851108ee250477a8085073625a42c387490a723dc2042c51108ee250425a87831272021404183d1103e206c60c8ad3145e03548718301127a0aec0ef4a2f95f213ac585896891db01940318061009a012402588ec929f0e543c18939087a253c4a2495988ee250425a808501060e6c1e848ed8c62307a018c71900611a76032806300c20134024804b127613ec25a878312721cc4440888b15a62dbc34e89350c62190c4ac89610bb23db47aa869512d21d84517839511d928be23b8941096a0e6c8648a279a5a1d824e0c9690d9f1d243be816917d61b0c367494f872a0e6c4b487490efa2fac607494782623b62476c43d12891a7623b8941096a020404188ec88ef12d477f89450d3a11da3e0c3110f820c6234ec69d09f6253234ec69d0a0e24d234eceff128a12d43c1893906a603c41698bef0d3a2bac2b585870b0a25a40088f5d072a371c864447788ee1cc20efc93f03bd1ce63c189390c7a18c44aa8959153a055a25ac73912820c8c19484b48e731ce449a833b068212d239cc7391287190c4b0473986361ce449e8335128a1e0c49c83a708791ce639c87190f0624e431e8e6912a924fe48d81d7027d1ce63c189390592077c49f863d12aa1ca46ac87391cd124fe3c1893900ca018c030804d0092012c7f1893b8c7a46fa0efc0c90e56077a3c1c06100c6012c0328049009a1e0c31a8c1e906b19bc48147c78846126a3c1c04b009a01840318065009220d43c1864712c11e0e324896512761764754893d0f061f1c6cf8d41155e251449a8949129a2ce440f90c28f073aa449e831b066232b43c1894492771c843248964924744c449a47c78102020c8988d41126a252405b850302261f1c56e8e81121f01bc4a849039772430a476c0dd022120d632091be902f07bc44846b79d5224f225ac945071e24f223bcb612185104e2f08c72874b1c444768eb485d324647448914845b15d42b889ea8323179c22181911fee3f9a0c0c38919a5034e28280b7174d027e8418181013e034c35b8721045a0e944c2422d813e12d20c0c0d31fba027c11689e90826287c3c0842b17be0ba40c089851366143c4e382bd064238ac4fb4413882611dc4d94413813e28340698ad90a1e104c4fb4477813e205a174c0d30f0220d2110c7230c0207640f08476813f35041108515141a23fc04f8ea905d123fe28a886c91e71c9c54e868d2045046e023811a91cf01148db46ff88f2339437f8ce71849) (ReplayFast.packedGroup 6 0xce083892d065a24842ec82090cc200ac48a8ef50d52067c1848d4d15e900ae083892d006600d448882ab12020d8c47e8505005624341a0873111162dbc08783210156241403089091fc60b3a030c107125a0184498802b121a24441b188fd0a0a0d04398888114a600dc01a839080570b3c155890112220cb4490832f1102294c22e834500560d34354432f865a24842ec8911020e24b41b188fd0a0a0aac4808f0d0e62241418d832f071d0b3e08382cf12590d962c486c086c70d94155890100c224c44888107125a0cb44908037006a2204529845d00560d8c308890d12120e461cd8bc886c72444196892105562404440845d00560e4448e8a5306c61aa41a24391820e18f4496434592120d142f74365820e24b41b2864312510d9615589011222041c496832d12421404398831b0c7a24742ec8365121a0cd41948905071f39a44844365865a24842ec8107125a0d944848323120a078c1c843658bb208245cb886b197e1b021a2c1070cfe24b2015c107125a245427b802a8643041c4968033006a14146f1406180c20bce48082ab820e19244964061820e2444196892105562454754890500c21c643878bef1e9e3b5c7e34061865a24841798423020e24b403088fd06760c82030c5870a2213ac03087690da6081c4284321820e24b42808099123212041968921006600d405b896b021e10143e2891d14a617642bd819f078a39e2179c107125a0cb449085870a02026448c8481006600d451f84e90a2223f419d80b712d6043c20287c5123a294c51d857a85572444083892d0556242431784cd020e24b427b8ed100550aae2668911020e24b427b802b0f7a222c644832d12420aac48683b30e920d12155c107125a0d0447e8107125a0cb449082ab15320b3e31e891c8557041c496890106720cfc1c7423980920e6c48a88031036224c01b8035115e212c2cf87550ea60af418e84b5102615bc0a48ed5089a0b843de884d095200aa083c1070a2a05dc4988239065a248431c86470bfa2474480890d0bb2088433783a48473041c6a08928820f08e447e8107123a190431c8901085624a2083c23911fa041c898890c820f1c8411c88fd020e0cb44908a8905561e0449442ab847223f43908ea9120a00dc0bb851b1c3224c48e3890915ca240211cc32d1242041402282cf06360aac65687810f0a243419e8333120208e448242ab859e0c6c0828045020e0cb44908ea9120a0ccc19b8321121a2404484820905550b3e0838915122213d4179847f006600d405b810f0f8a11746e54107859e247423b810709fa23f41968921086200dc019803517be252c3d989051622242411b8911057a140c8c9410788621a6c1b281068d3724041678641123913f621882cf123a144c89e84778c822402218c2cf123a05dc3c087850a1e24c4494890d0cf60e9431d8900874b0cb44908035180a2b644848c2312090b3e1968921059e2c74480837d0f02191c494437d8a1e2f02167c2cf123224246b7831b1d5224142bd880f16462ddc3aa8e83184e15446c18910859f35bc19689210bb20df41af82cf10f90df619689210bb20264498890510fa01bc16c82d709fa0e92196c477065a24541be84311622244401b8033006a1c8439e873b063613cc289863511fa24048ce8bdf1212241415e91928bdf15ec2f7467f864617ba2ccc599214518be1918329071f0e3c48246058b0a2baa169c35305a50e3e1c7890c8bdf0e3c482458f859200cc01a81e31fc6246c05588fd0a0e043a218c37d086224743c08623125110c621889010c5e24a41968e7b122910c619689150862241428781fc88630cb448a843112621c8430584fd1222015448c85530b1e2c7c486458f806a298c484850f1b7113f601a850b1aea12446dc880b063624242bd890d057a298c407855116ee1f4a218c32d181a2452196c32d126205dc1be432d86fa00e41968919090e00d42b784db0f22229c26682e9007200dc1968919090e00d42b784db107a217c5b589250c161a5434f8929086211de313891c88631e042ed801d22d61bdc23c874d228a198a1e8ceff12190cb6196837d8c6224b2196c60b065a18b4494432d9a820152179cea912090a260bb809e850f177c2ee869a825b091c0968ed882273bfc041c70f0bc2020c30b86c90226143c56f41138bc2020c30b8695116a05dc39287231a9e2e9404f8085114a2c8c089408382ee1c8c45a872500161c84388809f0bc210440418287051222440f7887d109e0bcc1968973139627244e6837d07590cb615e82371096203c5918b77107e1d4c2f7858e85e726e44b889b7137602dc27c856f17ad0a2604f8ba505121a5430c81ef10fa021c44c8c0118321e44179884b06590a260db8ba4850f020c3878b1b084610940088045050e16242878bb101ea05d41018ee10e6a3ca2143cb1b00222244101870f050d020e45a81770bc22c6c041861903de10ac391872500161c8404f8ba50226226460c801510963ed2089c7230e42044a041c7230e4a1c8404f86950d6a1b245d28011010606de04288a51646044e03780878eaa2934447408580de196a041c70f0615020630283e91535019653289bc80c73aa44d340618b363dc2026c723158d012e2ad8d1a80930a244a8808512ca06dc02a901b07fa1c8c67c80ab0a2a0f4423b894d00c2))) (q (ReplayFast.packedGroup 6 0x8d407f89bb114227321bec51313f63aa44d3842b0f0205dc04f8c051d0e26ec1be89cc8a2708b431389f885eb036447b8978840f35241038c8481b3041411689f902ee145404f8b4b0f021e144ff89cd0cf6188c4fd8ad9180a269c4dd8bf1125e308c55080d919021a6a144c3f10bad08b611682890f0a2732144c28905ea264411687810bdd0c9e6a88d5485eb018c54582f5079208b446d804511ba174c4dd878106aa27fc13b8daf0c5a27ea17ac2f50a2a36e217ac937008a0c9c4d382f522b50c9e4bc89bb064e0f245f888db05b60af42c789eb056e142c6d485f283ab01140ea437d92f2236c2c785d313d62c4446e422d8a2625e41168177013e1fb44e68bc109e60df44f5851513ba3aa439a45138e421f2428989fa8f934524406422d937646744c8822d0bdf191c4ff4403814a1f0a116c177013e1fb44e6919d13221c8446d873d0e7634745a3831b09e625e44d388ff155e277442789eb0086072c116889918021f244038e2f080635c470286af07fe17ba116c177013e27ac42789dd134e1c8439d84f30fda27344c888db0ea61d543c9844d10e60a6c3d2886b045a0d12439c6e10e4217b446d89fd00a61d3466482531a02079a435c29b0f4a12a463283448a272f042898a888fdb1cbc43587ed13f521be1b38aa690d72804439880d8c6a26422ebc41f0bad1fb650088730fda1c845648cad06360d9c5e084f3134e26ec15e89790bb2264439085fd163e23746018609008607bc406485186c62b2c0fd484d80f61b4c722484b8bb2233430047eb86aa1faa103ca9514a1080e5d78203040e373c00880f5154514f600883b902ba1c5c29e8ded1c6a10a23c6c5150f1920f606180f700b10c3e5208a5084c305d40ac8393002e0984187906a819314641b080c88b8312446d9407180e21312064c0c90b823a6409f483580f601dc57f4827827e171a29fc53f133218a45084825827e12441078030903f108c5db48198e8e04fa40ac4eb1e4a37b2409c63513dd16ee3ce898a84d316ec4c3423384d208ca3a3c2030e8d12f602e8f6f04ca2a7a17ac1e315b20d7c63584bd05e90f0e1a38d6a83f30f0c0fc480f969a17fa401cabd0d82397c0084759827a1d6203ac03f00e902f62ee85df01791f1616887c500211f364bd84ff13d91f2e03987528f8b0eec7b341158232045426347b380e61d4203ac07514311ec639384930e9e10243e18f808f5b093c86f47aba026325a3d2c6790cee0bca3cbc76909d51e3e76589da8f170c7412b8c1909f91e0e1c882f28e7318d44c64735873603744508847134d1c9646989750b1e268a35bc34505e508e611c8a04893b0d7c24e46a991ae174c4d2469d908215bc34489fe8093012444340538092014a002c0050092388a027c0050092013a34dc00500922eea21ac005009210d233fc049000a306a001c0050092000a1fcc00500920fe2330c049000a31ea317c00500922062009c0050092004a2f9c005009238a22f7c049000a342222fc0050092117a29ac049000a14d221dc049000a10ea203c0050092101a2e9c005009231822d4c005009236c2269c04909a5163e02480051929122600280490911160602488e881c70124071448b800a122a172c00500920b922bdc00500923a522bcc049000a44b227ec0050092174a26bc0050092433225ac049000a15e213fc005009209fa12bc049000a095a254c00500922e6a23bc005009221ba229c049000a30520a2c00500920512218c00515650f4600288c0878b012470443b380922132072c005009203921d2c0050f1d00260028008872300143c5438f800a01245234363800a012461f4345809200143d8432f800a01243cb432d800a01243d54069800a0124034432180921eb2184c04914b50bce02487a485d3012453e42cf883213d423a42ab8092001446b89a5131e272c40c89b884bb012400289a9137a312446f89cf0b52264a11cc9ab08a626520efc63d0c92264a087c74d0609041e362887680733a8c6e640378506097201ad10713e500ce4ff855313c900ae015898f0c8a27ca015cc89131a19144f2400587a20aac480802b11fa041c496803312120ca401b8035000a246404c893107362f2440a888d0a0e1cc2002c049020e24b401989090652240401588fd000a22bc75489050af60af44078b2316ee1d543a9895f177e155c12c85f31ce100ae0158039120a0b2c0ef40398072041c496803312120ca419689210af6306440a88a7111a043c49482cf12621cc4279823901d6393c56b84ea847300cc4848107125a0ca42bd8a5304710b3e0878929065a0b0c490410f820e190c4964039820e24b40198909065200ac01a803908fa1c7477a893f120a15ec40987bd09f6135a019c02b020e24b408788fd00660cfc19a8901120a018616481de8067018448a80331262026448c8487020e24b401a803910e9043e0198931013224640308915090e041c496834109fe37946e54061806624c4242802a80670bcc1968921020e24b401988fd0c22245427d832d12420b3c7e78695006623f4308891500560d4c6b58905020e24b419a8a3b0bb21cc4030888080670b3c083892d068200cc27f810f0056041c49688810f8a2ed42c78904821f041c49682cf006613fc266832d12423f3c34a8a3b0bb200ac030cad308ba0ba424985610b01) (q (ReplayFast.packedGroup 6 0x186430b81cd05162f441f8866d18a102160bb8113015e038c3c0851b03961d0c1ab84a500ca1c84898809f0d2a1ad40428073114a2c8c748888e839b186430b821300362f42091c19501da048a089c11303970194066853a8227019438780af0616038c3c080cd008e146c388870b0e1a129455e913115c639ac0088e4f167a13ac2d68b27023903fe2c2870081c701940668721167d0336057842b094e18e4057842b094e0194390851b02ee027c3168a05022630140038a07137a44c410b89ce815f01940058721094a01bc11a84810aa602bc4bd905f016e1382057c0af019a129403782350aa6038c44c8c01076d033605784a500de08d42a984811b8610bc25940af894a0194057806f046a120400580b7080a0334748889905ba172c2e4897f022625f2066c065001602dc39080af00e6044c313897c815f019400580af0eba08d424081cc815f01940058721094a25ec82f80b7015e3004740888e815f129444c8e83111d019625280af01fe1d7411a8553039601944bd905f172901960e5875d046a120406680650f023aac07f81cd915e22646008641123d072e3ae82350aa6120407f80af135225bc202850305c50336252806f039603fc0e685030199073611a85530902072c07f80af039a154c24089a914ca26ba0e6c4a515ee021c532889912f6300439941cb81fe011403280af094a01bc17a82350a861e6461b40ff9c320196032878510de01943c28b3301fe02bc59f40ff80ca02bc07f81cb06561fa44c341cb8eba08d42a98481015e129403280ff01c622644498c01100e30640e581ff039a25ec82f8732839b1c14569848102ee027c37085cb1c7a172448f83a3039a11dc5568b510ade221a0ffcdef1351072e24087b7189238f415e8dee81c71d744574065894a05dc04f80e300ca1e040e5873b0a1e0eb411a80550e96178439e86b51a9e0dac0ff82291fce169476f8f1e8397367c032c1cb015e12940bb809f174a019428d810b00de08d4668825c80cb05dc2528ba500de12940bb809f046a021c2408553075a2264591850f09ca3004895838912e2140c03241cb815e12940bb89a903962e94144896f0a0601bc11a8e370dad0a2605789a902ee12940e58ba50cf6042c0378c7c836f26ac314898681c7038c05784a502ee027c0e5810b174a001c0db41cb9b3e038e2528177013e038c1d6888e81c702bc252850f155a038c2a9888e81c7356c0bb84a5174a027c3aa8b2309ca143c7da8389002902be2528177013e1d7411a8553015e038c287886d05120bac5d282ab03961d544498ad319ee18b482141cb855602bc071850f10da042c27281ca8557038c287886d02ee02bc252828905d632bc08584e50eba08d404f85d915c613e40408695038a154c25287550556267c3cc89708557224c5698899100e08dc3b0839b17f60af4882428981c6143c436810b015e0a242cd836b195d0a2607182698a1e09164368bcc8397143c43681770bb600743a685c70512126a071c0af0eba08d424084a502ee027c07185bb039621b4279851b048a15bc18b876e848b1294057875d046a038c2dd820d9026263a0e5c4a5015e1d7411a80e30b762f32071c177013e0bac54583ac815f1d7411a80af0a1e2abc6dc8269155e143c6dc8e190f3203364b686471a7102be2b68e1905ee1d7411a80af01c6154c8ce8781055605dc04f89a512de369c06689aa815f1d7411a8553090205dc04f8d7b01c6261c4d089a512de140c02181cb0aaa083405782cf105a224c5f6875107fa19bc6928244859f15bc56987f908b61f7455f852a841b15bc24082cf08ea12bc4d584110419038e11a8553090205dc04f80e312e6272c2b78ea102d620b2071c55309023a0c44c889318021e44569808b01c602dc63f40e38aa612042528977221630f420a800d1af20e7407145bb8bb2299a2cdc5d9163e21f42b6c785159113e62ec8f6d18de089c04043ad8a3e0eb44d089a512de267c27c8734875b0eb44bb897312e20e6c61e43ad8aa602dc1d68e8302c622648c089b8875b272c1d689b4855727cc4d784a7112a260212ec5530eaa224c56982ab04ba15bc31d85bb13110e2615e839b063a2bea151c351074e0c4c18883891d4a3e1424b821482cb059415144018eee1d245f584010b3615b2371c2d10dc505ae56987f90ec61d7c29885290a5605ac22b8002812b025463148af9d0608d244acb851d41223e037823485eb29ac3f582f4910f143c4bb4015802a270a43ec2eb0bfa299a3eec08b0a620e3a3d6c2010f590cb60c7832d0fb9098e34191c123090836637882d0d2a2b4c74441bb83b63a7c1318fa081532c4458c80450b4616142c4820700220c1c46a820d03860dac0dd80a890eb0a2c583487383620852434c3bd1a1920362108c6e8d2f286434b8a1c87831d2403b83c11ecd1fce2ee83eb0bfd1fb63918e330bb232823e4c7f3071d114633988651132114467e478382a63a9234dc0b101721e0a33fc74918bd0a1e38c82868be71c3438c84c48bdf0d4c85a8314850f1c9c14345d7811a3372289cc8911022b4c64f888316461e4c23f84f708b62d8c72e85350ea60e7433f437d870a273211ac235132208b432089f885eb38044344235845a27e411a863913fd08d628989fb05ea05dc04f89dd045a3aa421589a712f20df428789eb008a) (ReplayFast.packedGroup 6 0x8fc1b3820916061b02174c36905d227ea1b4c23514023bfc4e6862b0c4a27fc4fc86bb10fe031211fc23514021b5483482f9033e08fa1b3c63113f50d8616789fe867f0d3c371432b95821712185c2bd074104b61268247025a004473e894685f70ea41d541e395e627e2030c23514020cfc1948341132226ec0308978817b0bec18d823514020c2c18b89f903c60e144e68329068226ec4bc80bd1cd10c5e11a863d14010c2e11a8a0113220cfc1be42fb85f6269a180c27d10a10bee11a8a01066a34c2062c235140227ac0628991067e30b2062c2fb046a280419a83290682269c4dd897903c603147f142fb846a280461689ea85eb0e641c742e988e20824365877b0631074e31989fa834b08d450089cd12f220bc44184a5034a27341748235140225e4417888316461e4c1a089a70e5217b40e282351402236c66e866f04b2355419089fb0fca18cc0e942eb8d9e280a174c2351402156c7548e5d134d0b8e27b855b066a20ac398844b17590b7e070830102e2214a16bc2bd0e6222045298ad30742220c5bb8b23107e0ed43c9830105ae25dc65e8e75078a214a16bc8050e610ae616b90e0853f1b047b641438bc21e243918826815301f44d2407183062a0a036c13f0e5601c200ac06d13860054323898880db01946a089b6802b01944db8d41002a050c03289b70a2a2b642fe8d41053e01b42ec804504420ae43e3849101fe080c1198ea30072259c05488148573050c03289b70bfa145456c899f02ee271c0368971136a0a7c3a0831b0bb208843378753113e1e842fa889315a622644038d411386086c4dc8747103232043ca838f0fc20ae42b08ea30cb61a2c01f42b98bda14543e98967098a0afc12980ab2001050e14f81430a2a2ab42da880b03fa03444cf429f8e46050a036c1430a321c8c0368740828701944db406d86d2262439185190e7601b43c089c30c760a244de406d86d226241b0899f06ce26d40a189c30c7626f428c89bb000e1764391806d138e0a7c16a82b90c1226e441a82131042212c62b88a4853f1c8c28c806d138e1cbc2a88ea30eaa14dc44984bf09722b4c15c829f00ea0bea080c755148604020a1c065136e146471c4101906e0b9c38382bf0a5614a4762814308ae040216ec2dd0aae154c469830885bb236c4ee855b0611059644687a11102294c0b242cf846a190c50042ab846a140450041a593ba02dc11a8a0106762ddc2808add055612bc25883ff034a1c1417041a593ba15745bb8b23046a280419d88db107e0694160839109a61d4a155cb7713ba08d450080b71b5908b62e189da817b02f47be41f18792001a062c729018a02f454f412985a62fba080c75511261fe43b1839f0a621f741b187d1086214ac04a8a55058204a2068c00713a2040402a851501a23c2c6dc915913a9040606880550e4623fc37940d1800e274402a81f11316034447f8629139d034600389b503e20af40bb809f00aa145439182db1e160a2411680d10202176c0ff813f0f86102472841ff8e9a07fa14fca370f8507c600389b5057a015428a872302ee027c5568f0b059e0344144822c81a3274c6b289d513a2233c0f8856f01a2272a0f8c67320a634ac61c81f1114903462e8856b0ae615c42288c6d182e1edc208860f091a123c174400780aa14543918177013e03640688a0511c6001c4df8aad0ba62844055867b0f76308c2f580d50ad62a8c708400780aa0364003829f046a03444718a0502ee027c28a87230e9a0b4467782ab155a0d5450883d50cf6293434488411132224c7d384870f22385456987f9072a0e748b1875f0626024435080d5028a1f7426d83e50749088e55d8cce81a3036406880550e461454556800701b2088c78385b4853f158414f422387aa05dc04f85150e460b6c1118561120e038c253862311bd088e04f839b10821cbc11a869d090e167c111878a858b30440bb809f20a60f5434e42ab81b20342003c0d901a2036402a85150e462ab4608823502ee027c039875311262b4c0038e8907aa210206cc177013e015428a88ff0556086c49b8db9195e0b3c00382c501b2284410b89be859f04042ed822081b305dc02a8515055636e449b88ff013e03644c089c3208a0b3a06cc177013e015447f82ab043624dc28a8db9195e0b142e8800705b608dc3398ccb042e226444d8893113e232c4b8880710ce2b4c3d08eeb0bea0a2467e91771902036421c84370a4a14841c78ce9057e0e92162c2c520a225fc167caa119ed062e0c5839f16b1072e44c88a70eaa1d4c0e585590f490aae02a88ff17990a2628a87230ac2406c3a784930f620b544ab813c843f1d3465341ff849e0c12071c39b0ba61e2c055847d09890156032805513c2038c10f81fe84bb0e6c1fc421f80ca272410f822980ca1ce210fc72100ca27740bb809f043e00cc34f8229136e46746758db88453019446982db07361e2c3b0884f234646aa10fc72102ee027c16d80650f0221b42158eab155e0b7c39289da83ff01948b041cd95de277a0e5c08b1bfe0d12089c1770226027a071c177013e1d5444c879100ca01544ee89e101c6277c31689e510da044e279850f0f6a276a071c0650c4e2782066c6911a2502be0498300810b1c647c340659d520194386870b0e4202bc28d80cd01c61e04089913103961d0c1ab8085043e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe027809f006e17b40018d850a2a1c8c37086230cf601fc60280071c2230dc1c58ea3013632d46e8409b85a233bc03681d70f5901fe04f86e1009e14fc33d85ed0006361428a8b730dc2004c001872f22460164131807480b332d4744404f8bda000c021cd4107a900de0018d850a2a00dc3c08eef180a343a01bcb4b0007000c06c80651bbe0194320898c8007019401b80db000607c44d1400381b6010c03780030e9a013c16480d905a20d2c03f80591c1a100c04d40db80de000c3a6804f0592019406c898d0bc2036c75486b514c2079c664864113bd036e03289e50c8e2632021c06501b226346cf8042806f01bc001806501b20b444e482a300de000c3a6804f059201944e48351173200dc85a82d10bce1c7c1f983f719222adc79c8c6f19c100de03289c906a22e6434083a700de000c3a6804f059203641688b0d092e0e0c10a8a6f156e029401b8e0d02ea1e141ef404f80061d3403280d905a2013c4e4835111a20e1415b8b1714de09da027c2d100ca000c3a68ea90792268c0038231056e29ba001c17701b201944c680030a1e2ab402740d781a2268a027c0650087191c4f2400380ca3f84037801301b2213c04f80650c3e013c4ed89e3000623d44f2400380de004c2ac80d900ca263446982f70f0234744ba910b00860cdc06b88b71066211c00686ad0d56059c41c8003164621ac3a940d780de004c2ac855701b201944c688d301aa035c06d810117462f3a080c86b0ea6226444988070f222b4c22d8dab08a61f72027c06513b6027c4f1898d11a619ac0b587811a3a25d4885833d1d52268c14d87551132224c3c88ad30ff2116c6d584d50202071c027416b80ca0bdc0b589c9112636243d942dd80f201dc3e242cf80de2e3a164c4a31b35088e111807c8557029418c42779b32179c41e40d980ca2dfc06c89c90f022f7c75589a3116a001a06cc0d900ca2dfc13b835521b222d46d78e19008903660328b7f04ee01944e48fe1233a1c841aa8e190f0203640228dae804b008c01282e684fb1cf41aa8b3e847f027c510405985920c542978058846b17a43fd41d39f92198a057c2d1147229bc2f285e307b203dc7968318812f025c05741a58bba181a094c2c10011048613e8002818b122c3ef40bd97de093c23540639f0a05fc030c153002d015e0bf83c080270b3c4ff82eb00260c5c4fc8057137608d4500806313f619244c8801f833e3d2c51d401380c227f418b89f913fe3bfc11a8a01003e273446d89eb018a220c4408b2315a6336464f8dbd0025018e05e8eff046a007c4e68a0111b618cc4c8812100c627aa090c31713f23bfc11a80571376007c09089cd1402033c4bc882f0a0a220c0d28b771d521abc4d340cf82522baa030c9ff062e27e403082e880c7144c03140618d0e176c35a80cf18dd015e77f89cd13fe0bac1cd823514020ca400f80570e6222343d0888115a6220c59184a50f260f3c3a983cd0eaa3b5416e83d080af0aac00fc2351402277402b801f14060b3c4ff82c306cd015e77f89cd046a280419a8060803f08d4500864313fe277418b89f91dfe273411a8a0100ae26ec1cc89910242236c00f89791a8a0d4c0628b6304ae0e546768366803f3bfc4e689ff13ba0c5c4fc805713760e644c883c3134e08d450088db0a0e1cc472e8cdd110622342268b2316ee1e8400f83b31b7a27f452b8366803f01440c6801f177e09d415f87fd0fc2074202bc2351402190c4ff8eff139a08d4500832913ba048411f8ea306c208d45008eff139a0e6c19488db00ae074a1b0c23514021cc431e863109e613ec28389f913f60b544f58ef512f21c9c16c8879180d015e441888d00ae2c8c3d08ed50ea508fe11f855100ba094c11a8a011dfe27341cd832913ba236c31e89f90e4e2a7402b8731018a13cc2838dcd1d3e0b5405f897880af220c02b8b231b2e0eca11fceff139a074e11a8a0107361d5444c889f0c7a18c440387a1047e27e2090c23514020d9c77f89cd06d2280c11a8a01017a074c4f584fb0e62220c59187530ad60d844408ad30f3a26ec09083991322295c7e78460873308d43248a0086d31b3c1b04299849a176c654406180c2269a0e9c361017a161c5018eff139a04842b581d313762fc43ce88a5115a2c8c3d08753079a19bc14c81e38df216ac37d41d390fe078c1688369046a28047b08319132208440e94369824208d450084e709960d9a1b2c2d105f31e0c1c141e383c60efc18b89f9046a280477f89cd140615ac0f183b913760e543b188a7115a1e844038631047f0e644fd41e3830a0e54090856b1dfe329443f895314060f1c23681e313fe08fc4fc8235140218fc3128991119227ea11fceff139a2d5406241e3846a280409086e10c8a0be431589911f9e27ea090c47103c60a540c281210ed5078e11a8a0103c6280c65286c50da627fc31589fa83c7078c4c88eff139a08d450086950ad61d7c45386450c7e18cc5b189ff13f227ec1b280c483c73bfc11f89bb17e2078c2b586951dfe273411a8a010ece22b43d088a716c6201c1b489fb0d6a0e6417c41e3847e26ec2b586951dfe27345f88767114e22b43d088a51646201c4fe82e903c60e6611a8a010c160ca446d85ed00c60df61fc82bd1fa50ba64fd82350c62280211fc23514021d6c34a856b05a21d7c4538b6305d2) (ReplayFast.packedGroup 6 0xc0bb809f000e00746a085151d5200ec391803f0b3632bc1b581b5094e182402780b30aa2102403a88f9109500fe00e804300be004c0bb809f000e00746a0803f007601641fd405f803a35040bb8723000e1d3c2498561203638cc16687590afe178c1f48be280773aa400e85fd0076007447b8723000e000c0228d410b1a1f1c2ec8203044208cc347403b803a23dc0018237000e00540bb8d41013e00fc01d865b114e306402f85d9044201148b98ed9046607bc0b382bd134a25bc2cb8e8c80bf000c0bb809f000e00746a0803f0076196c452804196461f2a01dc01d000e0a2409c401d80ca05dc00180151dfe272404f839b000e278c0378013009a0074754886d134601cc01d861f1f4d00ee0018015155e1c3c8d88dde803b000c00a8eff1392001c4f1803f042e279200bc177047d001e003806516fe001c03289c900060054003806f002601343a6803b003a018c2ed8721002e042c25b824b1536017c15b4017807600740018015000e01bc009804d195e0c6c0bb809f0736005c30587210bda0194469874d13b60b3c03e88a7115a201c3d0837d1346104c1af8040809b05dc04f839b00ca13cc287804c80c7176c35a868703a645aa00ec01d000e019411489e0803b00ec00e85db00ca001c5bf8e1f01ad00ee032800700762dfc03190d900aa1e045ef89a280c7000c00a8177013e0194003803b16fe27241cd88d300de178403189a307f207bc30c869511221d844f288a51646021a031c065000e2dfc0418003002a05dc04f89c9073601bc009841306be2b6426e84f3009b146c4ed8cb9108d010610980308077019400389df131a000c3a6806f0082278401d863b13c900ee2f086b50c2e00ec30c404180ca001c81d89de807721d479d40178bc21d341268bf704561592004c7b70a5a069c1f38008800f0104003813f1f0a124c0a9801702e6043c03185150b7e1e147548f8502a6026a003c72300761f0c2e385e1000e3a8c1c38100800f1c8c3a68d99000e00ec04e87c3081a132201dc0070e461d341bc8cee800f1c8c3a68d9900760104001815119de0b2c00386590cae09bc560804d08123b6477f869303d6057454986bb0dce1bac26282190e7a319c333404d8e46050c26440078e461d34020803b02a233bc047800701fe013476c40078e461d34020803b02a2023c67782cb01560434391874d19de0b2c003803b0d2a000c00a81770322347c04f80a3002605dc04f856f16620b2c001801502d6022447b91988113004c0bb809f1a3e146416582bb0e46000c00a8c27011207a455691c7186d02260bb809f1a8223dc04487ed122e01620b5cd1f05960aec00180151342034447b87ed1316273c18f8ad4811f057404741679cc60c0c54689ca82b311c423285bc811f1c8c020803b02a2023c1f58f14811f1c8c3a680410076054467785e70f35001e01d80410e461d3400184911b32001c047813102a1023e39184910a16249c02e840907d2408c04741518e9a0542003c0071db1054616c865d0b8d001e6c887230e9a12446cc850b0082091c00384c1190a0544026c71b05b20fac7fb4007808212442858d910e461d3400180071c4a1c6c16c8ff71b6e0fc427684e90936045461940078922142c1c3838b0e461d341bc8cef18ea11cc003403b80760ddc02640a38d52272a026c7230082343409f874d009a31d405185151d7d028e836803b80823434391874d0076028c0a8ccef013a0e0a051c0a300760104686813f0e461d3438d82cb05b219b41f58143898214640ae810c814700ec02081611db209bc686874d0cca3aa477f871b0bce0274595403b8076058477f80a280770104686813f0e461d34264803b0bf1028e0208d0d027e1c8c3a68ed90146171c53084bb01ff145426340a39d5217842ed800680830dd43a680a30286093c1828eff02863aa48c281590146043c12785e900361d340018177008211144958a97189e11ec07f410f849e2b0408741438e461d340a1837319dd050e77f8723027e171c2f087c302033aa4003c723000d03fe28a85bc81473bfc75487230e9a124c2b0854d08861f0c2e385e1000f14540688aad186d000e00382d10e9e000c39180ff06a20d5c1a580a301fe0d2c00383570e9e000c39186a307720044080815119f104062b08e3a81ff231400140db8f063d9a06cc1610725026e8c281fe800f05dc003407f83721e0c3bc4075827e1c8c28c8540806f17a415c40078026000c28a80071a8200dc6028b3e806f000c6c28d410a2a301404f87230bb22dcc4128cab007e00dc304820f0166102403a84c50aa2013c12d89f2809f191c027407591f2030483e8600809f265c4c7856f198500de001851516e6301441287ed16ce176439182d102f203fc25b8ae31cf214f46b38039063206ec07b4007800614540038db90489001e0018d8501a2001c28a8b731351001e001851500261c8c2f680070e9a01cc01b804f155a32d4162404f800e1d34001801315de00de2f6809f0fd635040218037007e17b40398058806f44844f940078bda000c6c28013013e1c8c168872f009e01fc0038d4113e615bc01b87531f4e09f4449839515a63a2434a80751a1a33bc0a14037800619bc3418072800f00dc03f809b0006361400381b700fe026c001878d0a7d026e00185150e46301455686271421)) (q (ReplayFast.packedGroup 6 0xa404c8749077a0d9414786cf04921c6405283f31b2a288a02ac07700f60ef41688749013222ec772828f06c900b60168ca50cfd00b61688749077a00b404c80db009e08ec014805500c21a54019405585a202641de802d0e92036c03f81bf0636013c0e0871f047600a402a834909c6391c34a806b002203e403284a280d701e436180fd126612447c5405580060b4404c83bd005a1d2406d807f037e0f6c02781c10e3e015411d81b306e203b47bc8ef30066000c01486c314be1a5a02ac3bd0f4e0d4c2718e470d2a0d1c18d82d1013201fc5a78749009e070411d81b3048600a413080d900aa03e4251806100cb3bd40398cdd0f9a13fc77b897e80c3000c50c8ef71415015e03c847b00e101567bc80fd09be0562016c029077a0b443a48099063200b410482011ece1b3c0be80198b16054c00c402d85a20ef418c8749005a1c7c0de82150c2600ce6528e46805b0b441de83190e9202640168215037201541c186cf02f900b616883bd0e92328c7b380a721320ef465182d10052026402e801900ae391c35e8b3e80530b441de802d06321d2401481b905160dec7b340298d9e42b436782d1077a00b418c80290412000c78288b3143900a600186cf05a20ef43a4838302a6049c016831306360c6404c802900ca01ac0be8055003230ec7728033013a391c2b585a30b4e01842f980630b29018616883bd005a0c4c18d80990eb618043938be700c60182035c00305a20ef4016831900ca1b3c014874907060c4c18d80990eb6328c2ec821100660134300801107fa1c9c02b817317ce11ec73980630b7a286450e88bf13ce13cc1ad4065877a0b443a4809900f201ec02a82150da217641578e4680530b441de874907060c6404c802900aa019403d8e0f042900a6168874902fa00a453d406585a20ef418c8c3b00b3161c723403385da3542016c3bd05a21d2404c82f9005a0ef4168874901320164147816900060b4404c8749077a00b402c828f11760a2c0198c47037e0c6c723856b048208ec06a875b0b46169c2c380651e4e16441a98b2b0d2e138c5558be7203e1cc44418881164611743aa84d504590196001831b0132019485a85dd05aa018c30c869680c700ac4418b230eaa018c44b406580060c6c03b80d50132004c7068371109a01b434b901f0056220c4408b2308ba1d5468b822c806700b404c8ea502aa0284093874905a20ef402c828b037e0c6c14788bb1c8e15ac009875b0d9e169c2c382d51f622f9c030802b1106208c295803300c719141e54061800602640098a19143a22fc2378cca80b33d9c128805d1d4900b61de82d10e92026402782490059013e6828054805b3aa43a48ca50956391c12182d101320ef403f81bf005a03b408b8119009e0042016c23b0d9e1d2465284ab1c8e0b4404c83bd00fe06fc18d802d21fa016402fc48501f900b61688099077a01fc00d8f170da200a4213802c80b3000c34a869721720264398888300b219a44e98e5d135901664318b230132004c3aa8553006619cc737405580c20e0a027c0d902b1013630185ff0e523542021c665025a198a01dc299003b32943ba4017865e21c200ac8770b321b14008400b8132004a001ceff000600740684003802a0194001800b139214544d0801d093a07f478540158006002c00e89d10c6a262a005c0651d5217f44d140078366097a001c065000e007400b85ed21b2001c00e89e111a601bc009803b109e000c00a8177013e0e6c3c5800b009a2ab2003c0070c4e005a010c7c90479001e00b8007003a283c6a08a110ce20f24001801502ee027c65a82fc802f1cbc00b8003002a0e6c0328ddf0086229c45288ad100e30643c88b230f42013c02a805900be0af43aa831d1bf63a5c69a895f04aa0df42a88aa103ee13f40e880e3018a008202fc00700e623fc6884059800600541cd8043114e1e440278055000e01cc064801d008a456c5e68003002a0e6c02188a70f22013c02a800711fe01ca02ac00700e6019400e806f13ba278c4f0867313ca044c436404f800600541cd8cb5008701943ad801d000e33dc3b08fe511fe3e6a01dc01d000e000c00a803b0086013c200809f00e60154248850b00b2017c4e78f9b13260e6c192880105222c642a882ef1351017e021804f0802027c00e800300b2017c01d8ea90471017e0218007009e100404f801d00be18a482a405f80b2010c02f80630c52262a031c04f000e00ec03980030802027c035801480bf013c02c80550a161244003803b00e600740018401013e010c11c904310021544757820680b32dec02ac03b00ca007402181cc809f010c00e803b0a7e45e2021c03b008600740328b7f0a1e015456c89a280770194027803b16fd013e00e826900761c8400e80031cee019406b403f8ed23e2201dc03b00361774204803f019224dc306403f8a1600ec16a87210922102426389270a46043201dc03b0bbe00fc0ed872104de180201fced909221c8401d801d0006142c4938a51061e242c07d403b9d5200ec80b8769003a000c01f8eff01a216ba01fc4910a161c842628551003a001c0018015101603440bb8aaf196e165c04f8d11100100ee28584911462007601f800700e600fc3378ea90076007439185d91a4a1804204869904d6079c77f884b01b2321201fc04f0bb200fa027c05f0026) (q (ReplayFast.packedGroup 6 0x8fa157c05f04c6096c11f42638efa19fa118c69504c6000c11f81f90461098e6928fb318dd08c63be87728347159c5b88e3e82af07a476c41479dfe051a06bc787038204ec0fb81970406071c06b41478142019475480db028e002c04d806f047e068c02c85ed00ae0af403880750cf219dc12b825d0ba6201c241830d01720b920a3ceff02ae01fc157823f034601642a9806f0cea01cc240806500ea19bc038809b046218bc77882630006193c69283fd05721e943c988990a9630040a384b285731ab425484350ae61f52131c09b047e154c0814157855e08fc03981a300b21204032806f00ea19bc13180030c9a055c02b82b78af20ad677f807084c70abc0d180590aa63bfc131823e855f1b3c11c41a39d5201bc0508eff047201c4393805701b6068c367823e8347019415e86790bda01d4337839b04ba174c3308257038a068c60c8d55009e2d6453a814703a21f8c2c042ad984240a46a242a3807a0c6214fc87b01fd09a616c81c100220e041838268837706ec45e81fd100505fe104849e82f71c2c38883d91ece108c0bd817f09e10a6e2ec8c0885330ab47b742918c6a01fa146c0b914a90a2e2ef8c8c804309ec01042898e4e177420485fe84fb070c51c427784fe2c22137c13d002509a609e838284c7026c0814261857a0064032425f803208fa12ac65504a310cc102424f8ff21b72126c2d118120ee410880830621092e19b8054848b17947f9409980ae0c6c04c808701d201fa121c6430c922662019c033003108e6037867300c500ce33787450bc21b1c332824d0d8e00ca11ac2350d9e26ba11bc58702d629ec0968010846b190c02b42338a121c9c27487c305aa0fc410c8ea2846328b4032832500fd08b6568829e845717941078c40822b0454114c63113a1088643f80ce803b1c0c00e4043829e010a10fc6d11019032e2f180ca82d716140b5421980ba087a10bc51f0b39085628f85688427147c22442078a3e1112009c54d002508162a2801284071524009413d827a004a0ffc533002504d609a8012827704ec00941fd8b26004a0fbc583002507c62bf801283d715f400941e98ac6004a0f3c5610025075e220801283a7110c00941cd871a004a0e3c4990025070e249801283831d3c00941bd8e96004a0ddc5e30036108c6c7401d8e0a00720dcc39b0f1506de2ec8608836b0c8c18541b38036212a021c74d0085008e011869a834b030c2f7412b818604aa065c7190195009e0138406832321fc7db417d875e30aa0bbcf11067d05ce248881882d7124474741698bc230720b3c51714e1056624a88a282a31d34530414f8e9a08d20a1c7270349039e07380748273177c0e140d18d9e0342097c37f00e104b63a48538824f40d402741199452019208bcdf700fd045606d8d1513420cec4b98209021e0c6c06d8d15159a044e36080e8821f0eec65f410b8a8e004a07fc54f002500be07882d317de2bac017887f040a3d7407f828d052a1c6c38b80c307e219b2080c63121cd03a610488c91eda2e5c1fa871b01d103fe0788353062903ee38d85e50422178c07d40fd8bba177c07b40fb81ee0c62001c0031b0d036e0018af08093000c02440d98006367206bc0030a390346001812e819b000c15a40c980063f1a062c003157102ce00186f0814f000c0a740a380063f02050c0030be1027e00190ca813b000c6ae409b8006417204cc0031449023e001901e8113000c57e408780063712041c00306e101fe001899a80eb000c47740718006275a037c003143101b6001836e80d7000c1b6406580062712031c00314390186001872c80bf000c4fa40598006279a02bc003136101560018982809f000c509402d8006282a014c0cd0c2d00762e685cf091100663a4802d00c6000c02c80290032015439680990e920b441de8061005a036c027807f037e090c3678933003a01941a9805721fa017a02bc1bf06363c5c06c8cdd09e6015a032c00306e2297c0768f1680b3000c04c874905a20ef4030802d01b6013c11d86cf005228646ce805880c732942554059800628743a4801d0d2a315202ac2d101320ef40308749005a036c03f81bf05e20062016c06100320ef43a4809906ca0a2c0df82f10006015404c874900c20ef41b2828f1c8e1dfc2d385a30516092401480190e1a1cb403184c300b242d41f48d9500590166001802900321cb402a80990e9201841de8365051e391c02c85a70b460a2c3bf8063098601dc706840c80c70b447ff84a080b302643a48061077a0d94147805880831cc4020888280c3000c16883bd063200b410480290d9e2d12016c00300521b3c511401980520ef41688749013200b403b80610632324c145821100320e0a030c02d077a1d2404c8365051e391c2c38003005a02643a483bd06ca0a3c72382490476015401482d10d9e168c2d3893300c21c7c03189f51d5226c434b875317fa178c44c84c5216a300445f89e71d42260a031c003005200b404c8749077a0d941478e470d9e24cc02a85a70b460a2c0df831b00c60d24552806480c7000c0168061005202643a483bd06ca0a3c72386cf126601543bf85a70b460a2c0df831b05a2018c7d8835316561314032d01f19b9018e001874905a200b4030871f01320ef41b286cf00aa1dfc14581bf06360924522837107de045403140618006) (ReplayFast.packedGroup 6 0x14f2061c66f028e3bfc02e8033000e0284088813300b2097c02f804f08321c9c2b5806f1966229c3c8863500fe0f0c1458289021a030c3da84d903e2070409e80d5013e2cac07941338d9e08fc02f8033022215ac037804f22aa32ca088c0331dfe017400380a1009e04443be823f00060a4411f866f00be04cc38587290e4e01641638203040a054c7e48e4c8267017c145812b05121fcc02c82c703820812095c05f020e3a2416388a700b21e4408687b4822300cc337814700ba001c050805f009e006411f80030832017c0888059058e0704102820302a604ac76c826719ca111a095c3eb22663b62088c05f0e4e0a2431a807f0516041c2b78e89115604343de8ccc821b13cc2a080c4820f070409e8202814b1dc45de86c303f1001e05080070cde051c0198107047e000c3878719009e17fc1f6810d014a0a2c148410d8e1e1c64300807b020e08fc38e804f021a044443981b100be089c09f81cd062601641ca8c3c821b1c3c38c8601020e08fc38e8319072a1d844528b230522076409f81cd1d060162003c1471dfe19bc09581330022027c38e87150e1e1c6430080071a0a09ac086814282670ee438e87150e1e1c643008155051e0a4c09941558e1e1c642ff83ed02aa1bd4205813f0492380a0aac70f0e32180438e87150df60a0c142813387060c441768e26825700cc0a3804f1dfe19bc09583b90e3a1c3c38c863500fe18042ff8dfd03b20fb4155412b8022027c083871d0e1e1c6436f86010bfe099415983ed044a076415141078e2a1df43d18f8f03f2303a078c6c1172e397c00884791a761bea019c0a11dfe051c33780f100b200cc6aa86030e161c3c3888019047e04ac03b83bb1be22f640bd8f6700be041c09d412b8d8237c46374033814217640a38eff0cde09ac095813300661b040818b971eda34943948ddc806719bc0a38eff014204ac099805f04d603c402c8077000e050c62181dd0066073411f81078aa6041a0a1c07907260b440aa413384d603c42ec8abd028601dc2c480070266349438887290726055604f8e9c826703e4205895b165104ae3858d2504d6176409583e9147618747548ddc82571c2c69280f1081504361768312820717643608b9718de397c7d984211e3903c62ec8727051220946aa80c304d61a6438f8ed9007223ec69488350256082415980110d8211e437d405d821a08fc02e84790aa23bfc0a3866f0142040c00180f103e21614099410380f61afc2ec8c6f1f9e1bec21082b304ca12f43018727081503c608680a1047e017403d80790aa2051c337800301e2079c751872702663a7c0c840f180de051c77f805d021a0284027823f000605542d985b90ba219dc33c844f00f61544038807500b205846008791182e040c24087b7031a072c02f81ab08be0154110834901e23c4a0d5c1a103562fbc6628b6a839715bc758410380ea01bc77f807100ba113c086823f0cf219dc027805902c230042a8800302ae0e2c11f807100ea015c0668103073a0e7c25a834509ea36843d2418d847e01c402b875505820afc0668103113615cc1ce88670042012421c865482ab19dc33c823f08f2113c03c807100ea19bc0aa805902c21e440c6805f09ea18d43da807f1dfa055a0c6c55100f211e411f8155089e06340e381c10c0a01540d185dd0bbe3cf409e846701fd068e0e081c7099a17b411f807114723bc419980cd0206062c1ce84b4831b113c02c8bf900ea01c40458b09073a0d143d281410429058644c88a704ed056e24085d11802305c3db845f095a06ac2168b6a82ab15440f381331a8a14240ad413384b6017a086c05d08f219bc3be80b98d861bda02ec551028e19bc02e85a30b4204340f38ea301421c9c0aa8161017204cc6524161a27235520aac56b00de161c2c48155047d043602e856b0aa204342c38589047e051c03780a102ab050c763804e821b01740a3810d02aa329435e80a104223db20aac14700ba15ac0aa805f0aa208fc083c06f020e01620aac55102a9043602e85a10b4615ac2a88147021a0556005815702aa08fa086c66f0d9e02e610b8e1d0ded01760a38263021a017402f80590aa201bc08381570eaa051c037810702aa15d42bb8899180201d4168809f0382389409d801104e20d143d28ea900ae02e460541558eb60b4404f81c11c4a04ec0088241054a033434a800304220a5a083c47f020d04e62988434820f15bc12d8755049e224a02ec05d014102d627783f3085101760a3810d00b2154477f807100de19bc02e815702aa00440a18271020e013c11f800305a2027c0d180f101fa01541188311027202d20a6c5b70df102d603a80b5082213a4279814d00ae0d1c148414d8eca072a09cc01117de09247d28161027241f205ac5d1110a2dac76286790ae215cc03483450fee1e947108793016a063444d889d029a219c293865484630a4c1428dfd03cb16dc37d41a38632082c149828517de13ac2d985b10df905560a380f9021a19bc77f81a30326055404f81868347017410a815680bb154402e8b7115d6015402c807104d63aa43aa8057113202dc1998c01100e0b843838b130965050e2ec8802821b15440a3866f03ce159c75180a1046235145b8850909d6068c0bc80fd10061c9c2148b4d0286131c0f2810c820f07e408342318e4e08c4157426384c6)))) (q (q (ReplayFast.packedGroup 6 0x9c0538245114a00dc03f8041056e0192020c3530412044c074883b197d00de320802c803b0b0c00e863d13bd00762808115006e009c00e804100c2144476781bd0171038635a8b1b0352030a00ec115006e071400e8a0d13da26f465e8f5901c21cc4441888116462ddc5698a5319b21e4c1da81b5237d00760e28115006e010435a80e70e62220c4408add1646294c22e8e130f2607b44fb8be7138e012c15e8f5905be00720f6c73111062c8c3c98e1316c6220406b878703be352c75641c584d6010206bc0d70303272c00289b881af11745298ad308fe32f466c8bab0612135c1c781b5136901062808040815f071405740b983d6071c07b4041822a00dc02040af83d6071c2754037806e0842033c2b1017100de052827900cd009e1618061004e00dc01680af0bc21ad4320818100fd02be0598037047e01d402c805700aa02dc00380af00ca174c03882bd01b200b401380a70c8201fc6ed847d090207ac06b838702ad035e0e082b10f0e081410180d715da258c1c0813c815f00dc02a8059004e01840598057016e18dc0f581c7015d00de01b80a5022a07b446989e9136e02cc3988b63000a43120f6c115006e18f44bd8c4914fd06060d48ac517de171a01bc02700c202cc08a81810d6a178452b83e102a22fbc0f6820f006d060631e897b00e617ea057c1c1015d045631e89a8804f009c0528115005a015c02c8055047e017c03288a100e21e1c12786b50c8201fc0c08eac849f036412f4115804e045412788d313d225d44ed89b70b1e4312127c115004e0294047863d11be096c5064115804e0454052808f12de2694127899f01ba39d439884111102294c77f89a117f6396c0f78bc884b725ec4f689bd08fe037416b4115814a098a013c08f00c2096c08a8071005a015c02c805500be0ccc05b80270cde001c52b86b507c201fc0a78bff039a20245708e80804f02dc19987531cae226415f82c11802201c7508e2f11e21574013411584d6023c08a804084b7096c13b82798f0e0ac41a68197022509de01682718c8201fa12dc25b04d7295c0ef425b811e011412d82b11701098e047804084b701cc12d8cdc84bf017c02a82bd00b202dc23f8c830e11065e0cb83b107bd075e0eb82030276004212dc343022d095628089e4849f268c23f89a48493120466a41f382d61424248881483bb0c2419081dd071e1f9417f81f303a1039e07388c683b30b440ec424590ae2b7441f90d50bed090618d81151a2a3c3c0768112847b2e5c10486950d820c6465f80d5011e20ca11cc13b03ee080a067c1eb019d08d64f089ab14fe25f2017c0710666021c02a802f00fd08c60e381eb09d1048623f876117563d64090422783ee0042070c57701c2214a00bc0170d6508962ec8fcf033e0a540bf421f87fe04a2083c1cd020d085e69281731225084e10f8213103d07ee2ed81fa82530afc09441bf846a0c6c0528331011206fa057ca390bca02ba07bc4e909d6108c1228768815f28e405785e307720eec07b8f3109e106be0d7813b0d71045608a834121b908561dd818684230cd408a415d83d6070c6dd820481532fec0544013838605740a980130991082e0e182031eb6004e0098d53040507ee1ee86c7005107e6313804e82e305c442e41dd872e0bd20ecc605013e1b920ebc1d7040907162a98848835f04d40d58d03027902e605c843c835706f40e985e70cc506a62f28810831b14440c641a3831605ec10282031f9204ec30181d912c6041a061c51110fe2fbc061879681b71d340eb821917c2036a0a3c5e10d92051a0d0c1511db1063643f86d88317070c39382890516041a06fc0eb1c9e13aa065c50d01962af4735404981c2037c024417b8e1e1ea40e64155884a03aa0a3c1d70cc504ce2ec8abc81b7055c0e681d703e20812061c511096d02e60ce87870dfe0bea052ceff01b5028609a801280cf0b6c19c811680bb106c1c840338bb228ec7d985fe800f001c11c40159f7646cc1894007828e19bc77f805d0066001c05080c30266050c02c80670efa0294389870b017207e400a80f9101e13c205cc77d08f202e20a1caeb0e4e14246e6817905aa13a46af842908f216f2033c033047e000c33781471dfe017400380a1018601bc33c813315d6015433b85ed009e01c403a814300ce201c60b815502f62dac2088f3d034615742c086350fc601fc70f80570d5e103c5ce417b80ea062c43382f702f5062e44d88a904fe1d820bdc1c1040a10cc2e8817b0caa1fdc3fa827903522b2c03481fb067a062a0aac06f028e3bfc038805d0066013c00380a10cde030c33c813315d6015411f80030286019c60b88070ba201d40aa88a51646218c3c987a50fe2105c5b5817b9c42070412a415b8ba211642314155889e17b403787610ebe0e5422c82d103822dac10281ef18d20c6430180fd038a1c7c3578ef080cf19dc33c85d100ea219444c88a702c21e4c3b0875f00ce11543d283c50caa1fc40e08e21047a080c5b581a1035e216c09e8b770bba2e745fa8056828708fc33b867900e201d40a188a71bfe05820a1c48115d601542e880751802305c3db81430356117a0a1c55300ea13cc0ad4133809e01bc2b5858703d608fc65988a502223b2c02c41118b0a21fc2c487270a12373426082d5169a0ab427686db01fa2a041058f7903ba) (q (ReplayFast.packedGroup 6 0x14c4718a0f13a227844f78cbd09ee322466e888311022d8c33c8b2319b209fc29a40538bda1b84034805d00a63f34398405391062224440888d16c62b745918b7710c6217c56987a10f7e1e4c3a9875517420a9c22680530d4a36f465987a502c21fc40ad405398ee27c4029811319b2175c082832c80bb233c4e5812f13a611fc65e8c890ba21a9420e8883111222047368b2310be2b4c22e82bf05821e4c6de812105e601745b540698dc2234c4e489db13c630b44418881111a2c8c56987a10ea61d546de800f1742327c226806907661ffc0a4863304e904f60288eff000207ac0e3863111c6283c4e889e1161e14044418b631cba337456e80050aba16044df8aeb12fa08d410f8c28822725fc02982590d5d014677f81c1000200542ed8687004e036c06c815d002201444f788e313a2278427b8c891cba2d8c2a8853501d20e5406bcf850399014600a8eff01b2000434380db0382176c0ae80270c9617b40288fcd0e62035c0a3811281af220c591879315ba1efc5b188811f9a1a1c06d81c10bb6057400881f7004e05ec0898203027a055c12980d680a31b8446989c913b60144616415d8d760d62089c68701b600440fb8112828f057409e814682bb3224319898e828f220c5b18add0f7e051c00286331311051e319898a827b125c00881f7032a03b410a4113804e07044418b6315ba2c8c3df81130a6a1d541ca85511f0a07340eb41138382272c4b98e2f1d420ff42a88da50e1e075a028c0511105036634380db004e176c0e081eb038e080c07f81e902ae074c0d0824705b21ae46828e4080cf1e1c158819700cd02be22a84b48003005477f800100ae08fc0278071015e036402f806f000e000c20c87531132224c44f8807182e2b4c3d08b6b0c6a0a9c3b0800f04e60c341cd885080030004009c6311429000600a8a8501b2004c057811311162dbc4418b2303ce070c0e084a5027a03140008631141e25f44ca8dbd0eaa1d4c22683b302961e7a09ec72712ae045206cc1e7038603a439385db0d0e1ae40d585c68027079c0e181c10e4e046405780c50e62220456980d9027a004c54e413d83ce070c07481c10e4e062c14582890ad607c409e875f0022082c34a914e82331c9c479828b022b1c9c5d941138e6213ec10640678d0e019a083c7a51d920bca00dc1c102760b7400d829e81d73b2c4f440df83ea097206cc68701b20a2416c40d98e4e1a1c63a828b027d00fe54e8fa3051600fa056c4910e4e1434143892723490056367810700e608fc02b802d003a3bfc056801504e102b603a823f00e2019404d82bd01d6095c00380d90f6e1d4c6118fa708fa2c8c268805f0a120e2200ac0731dfe007452b801501be001c02f87530ade224c7d38ad3072a1d7c34a80ac820f01cc07dc1f9005903ae03a881704b9037e075801c802b0b44248850902d607640bc809f002a004407d8c090105032e37685bc815f142424881e7038207ac118805b0409023605783a7011a107c59740ad85a22e5c10488c903521c4c2f187c106320694136408d85a22f540be91b280a32c8c3aa8753089a208c5bb8881111a2d8c569845d0f4214d40078c9f17420e3c1a28829108621143eb868500a2023412c855f031e02b427f843a80e701cc79040af8a120b440be80ae80cf1e1c35c86f70df211e4033407381920b0c03940a3837a17841048a39020e05a431080110772316a050c1c1014101ce0518072815f21fc636407394e601cc06440a7837a03a4050c1470ed901ce0ef8eff015e00740e1811503ce070407486c101d601cc2f080cb014e334c049c029014101ce00e807319ba13cc04981eb02d6037a049c119018a0af408290150ea6308c72b88991126024c60c80e595a60e6c3ce876116b605bc26780e481d7070c0f380e90d8207040758b970a121c340ae40a78a12029a083c2d1027603e40fe83bb191e061a06fc4b701bd03ae0e08b97119206a42f18dd304dd03a60e0823881c30e6c1be40df83ce070c0e08107040604ec1c040cb83821ad40a381ab17ee053c1138106815f04540ef863d141a02bc4e78a09003a032c2488509014e01cc3e58cdd1646141c1c4897b0c2226f2065ca0913da15bc616888311022c8c56987cb14ae416a057c1df0c7a2824506811504f226f400e80af01c227b477a8509096e029c50380e90e62141c4bd843d01be10340c280ca81d3220c4408b2315a6294c46c87511b7a06d47188557237e15c4355875e81c302bc85840a7896e1ad46a78b1b03523cc443f80f509d501860308180802f117456984870ade3a2422d8bab0a62005a03ec45d15a613ec24380a702e201f205cc08b086a12a462e40af8cde01cc35a8c86814f2b4c03084a91d11019e154801080c3117456984fb090e01f47448bab082a0a0400b404b81b209843d7401d803a0322011c787033a304c6e48221008d0076011802d003a07e2020c05506660ad201bc55d0519009e09a8cd3035d008e790801d8586007402c8057005a009c0118511006e019415e827701d60384727800701b202ba01bc61104e1008e00e805900be13d400e805900be11fc11f8057005a01d4013804100c2029403282bd006e01fc033809b00e216a412b85790cc2300470a85cd039e012c011406194ae09c2020c01d01b2001c02c805f08fe08fc02b802d00ea) (ReplayFast.packedGroup 6 0x3ba444188810e7e2b4c5bb8b2300a21e3c3a988d9004a15bc00b81390f4900a62ec8b9714760d4c64c8cec803709e43c3819d069e372400d807902ed006e2ec86c1002218646378479041e108437b90b5153a02ec08d400d8042005400785d90c16000437087271dfe0034018806b003600a40a08d56805300a411f86491339006e023801a8063003477f8015001e1c9c01085d90c1600042f686e102e63e8c0a08567023203140738029047e26cc4ec89f7138e261406887311cba121c06e82bd1436220c440855719ba04dc0b287ab14a6117433c8e5903b900a606280e70052015c038805500be163c0324029818a039c548888311022d8c5918ad3015201846de8107017201f44e5401b8052065400d40298bb21b0439385171d82066454e8a9f1db23a7c13284bd027e053408a400d9dfe00543938021001e176401482d1001a0eec018808304560c4c69e8409007900c603c87270bb23e8c5cb82090066159c0c9831903061ba2006ceff002a003c2ec802100520934393882505a2031400086c1002218647e78c6f08f2083c21084bd1a7a3b640818131018219bc07980d5001a337411f400d99ba017c3a98cc7001900a641287270bb2145c47982891aaa06cc85a80f1017e065408f401b80ee1c9c023801b10aa06da00dc5170e4e176454f801b0306059a010c015001e3bfc01080310b1200e40598043117a020c16c804d0b5e00a407380650136016a014c015001e000477f8021006200e402180830b1222f416c804d0b5e02cc398888316c600a4075404d8776390a021c015001e3bfc0108031007202cc021804d01ce019404d805700b708fc038805500b20af42bd404d802a003c0008eff004200c401c80b30e62220c5b18b2300863a0c4d1800513d1010e1dd819e8073162403b81330bb214440ca80ef031a030c277870f1e9e020402381b1023a3db430d815f019616fa018c0150266176436080110e6e39ac1c08ac518120c1c16c8031153a04c420583830e1634f2018c5d91be20132010c7270922142425b80210b1213ac0ba80f50036076c622803880371c9c2ec8d5500361bba010c509096e1c9c09980110702008454e868d018200e2010c5d918121c9c193400f800200540078057047e013c77f80710006176c343874d0042017c2b78487006201642a982c71d061a5444986630ff23d12018c07500e2015c11f805f090e06e4032856f0e9a1a1c2ed84190062010c02a80c50f6a107411188390f220e745bb8823114e3bac74481450d2a364a021c3bb00f20b443a685db0a2e0654076811f018e2cac02186951db2033410c855102b2081a018c05f08321c9c243856f0e9a176c343815d00621ae40088ea3029e198c227813f086610fc234810d012204ac3da82230d6220e4411814480431d342ed868702ba013c03a887f00d201642408e83037222640328c0100b6008427985111d0202dc02a405b8e9a057435c8011029e198c05e805b087e3132034c0750e4e12442848a3900ca037c071807f0ace3e8a001c04f00ea01bc00380030ba21d4c44d889310ce2b4c32986a70ca2022c6598b0904f610e4290836302522182009c0070c6d003e0008eff001e2a1400986e1045218c447189ef024e01763988e5d19ba22042ac801700fa1e92029c9f713d213dc01f4051825e3b3c4e4403f8aa63972007c013150a003c3188649132900c62ed86b902a1003e77f8001002a18c447189d1007e00c44be800f0a0e410c3988b6304ad00fe00a803f13c241bc767400f8a121c9c00785671f4603f4042403f8a221c9c2488119015a159c204803e806327844e8897d0aa6141472e402996463a0c002c9c911a600144db402180f216240bc80f90169006e3938567153d003e24881110285000600a80010bb2014403a8057047e008477f800f0052017c038805503ee163c03280270062006a028c015000200840078029018a00c43988c3501d100a601086c1006200a40f381e902ae014454e805300f60042018c1cd03862d7401840298d82017401081f10051003e77f80210382003c034807703ee04ec01880e901fe07a47e48e60806305ec0184069801e1b040288053002201a402e81e902ae2a7403dc2a503ca1be2034c3810399017636085d900223bfc01081c10052024c54e81e3054a0e4a029c02100f611e40f880310052055c1338f6e8063176438781cd0062083c472402983821764014820480a31b040bd805108f207c4029829902ad014e0e081a3040604d454e405185360042010c1c10bb207ac0e38abd004206ec028813b01d20a7c0f486b5034101462ec822d04d1008601085d9157a071c0f581c11812004409d80e901fe07a40ab8fc9153a4652010c1c703821c9c0f3850912261302007c7270386079c28b88f3098a355408a80c71a8d000600a80010382014403a8057047e013c02c8eff00e2014c02f847f03720194168802700de001c00185d10ea6226444d8893013a219c56982bf0ca6327c0078761004208ec1ca8253070604d41c9402785a207042ed8687004e036c0ae809f002238947c28157039a03a2029c0511dfe01c4027823f0382005426681eb038e03640378007000617443a98053113620744528867054e1d843af8651073a02ba029cb2310c61d5c328855104a101460098a850002005477f8051027a))) (q (ReplayFast.packedGroup 6 0x2dc02a80ab1d06227c3d0800f00c600442c38511025a004c03f806b008e0a840c48124802b000c0008063003e000c00787270022003411f87490bb2015c0038065057a085c0b9866f1226395c29b8858801f000c02b800700ca0af4008800d047e002c00080631dfe01c400e802d0cf6293472b88991126227c055880718321e844af81c90e92003c02f848700961edc36387ef0b9a0d7400a8775072a2e241e69197089e0a74024400f80063bfc0008063005a18ec03f801d000e003411f801109222be4284858702d608dc78b84e901de185403681d4800f000c006823f001e001c00840158b4e168c261400f800600040318057005a293444980110c1618ec044800d047e002c007805f090e012c2f086c70e8a2f2c6e98ce0801f000c00e800d090a08fa006c0010006018c00a801b001a001400f400d803617b4001801500be1d6c00080631dfe01c402b80750022182c032809b0ba6095c4038c1906fa35fc40e881b16462b4c3a987551b822d4c6408018800b00442ec800300be00040318eff00e201d45cb86950052003c02c808f08fe001441c87911646229c0068016801f000c00885d9172e1a5416882091476326418c80d50052017c00780c5106500563ad8eff000601c402b80750022182c00a80650136097412b81ef100e006c2f68f6d01c21a54513401580060004031801b002a007e323807e8037000406440198cfa052c35b4003800600045f94015803e0042003c2d1000d00161688fcf041228ec64c841111c1000e32180031dfe084400089e5002a287c00582551d9d000e321801900063bfc108807300220014011800111d6287c4e189f300160af424384fb0e62397466e8883110205942ab85590cde2c8c5bb883f14a611740fd895f076a069c50b85d50911000e32180030032124477f821100e61c9c0088001143e006c10987e68033190c00ac75b000a008c77f821100e617b4008860b000223ac82289c304ae0af42e9825d100e30645b1830d043a465c04b87311036042407240039dfe08440398003002100160118eff042201cc00880150042001401282d100a6001e1de80190d8e001a002c021002a004477f821100e60004393802505a200144fb84fb19ba19bc7e1874d07c233bc09f8be11d86081a012c643004200540118eff04220044305800111d627cc27d805c80433bfc10880730022000400f8242802b0004005802f002a1ee44ce40159dfe08440008025004200bc0158b631102008c00a8645004e263c46184f705c6336477384d6805f070416880250042002c00880231dfe084403985d900023f3c1048a3b0052326418c808f0f8239741c18551060e05fc515865f0215009e0108025002a19140118eff042201cc008898d1f9e28ec0148c99011e397466e85510cde19cc013401580463bfc108800111d627944f9803519120b8c72e8cdd110622044468b630aba2ddc5698cd90f42095c1538014804f278c05080a70276035a00ac4d7073a0052010ceff042201cc0008021048500960088eff0422003c03940239dfe00045664021838e002c00880010146089200dc4910b0e08ca003c7450075001616880190e920ef4005872719de001c09f88691f0a1b340a9820700090046008800100c618b402740179902399c5a9838e802b175c12c83450d5e3b6a008c0011e09000e0018010802714440aa818d01861c3c7a7401183d600040f3872703e63732001c1c70bb21c9c28681c112ae3fcc07b800303fe207a007c1c10bb21c9c13e400d9b8236043c98308800f20c400c400584323b62001c72716ae1702000c001014a000c3058005000e015c0388099010e0ccc360807f0112043c02a400780020014052800305a20902002c0030002029413c8117000a0d0c1258056800b0004052800304f21e1c18d801b033a00746e48517008e049409180c70d82004476c8479065637aa001c6cf001a015c0008041000a003402f804f047e015c00080a505ee3bfc043807100fe003c20c800300b213d423f841d002601bc00385d10ea622644498791182e0274569816d16d60afc1808b088027016400988390396009a009cecb004d000e00980030386079c08c40138e4e1a1c2ed82890516180409f80bf03c23c6a007c0fb001b2a140008eff0421001600080a5002a015c11f8005010e01c4017807f0666000c0678054800b015c00080a506361e1c0118055066e01fc1588197001a019c002800f008a02cc02c91b719b602dc43f80111db2004c23c81570335003602b8001063602940118055066e003403f4015950a000418d8101014a008c19d863112f9003e4738190801b023400e4005840208ba000c6cf0002008400680171dfe001411f89d913ee27a44e38e83164a3a6a002ceff002e00340108001000a016402f809b1879001677f8017001a008400780010c1600542f680051f9a3b3a002c2491346276c4e488d3136e001415e856f04ba15e41cd88070f3a06b4696821c802f0034010800f0002005477f8025011e00c40198017047e26cc4ec803f13d100ce16882490bb22e5c1048a3b19320c6420880d5047a39d411f40318492017c4d2897713b6154c06940259dfe003c0068021002a00040148017047e26cc02989d8802f005400b805900be3a0c27a82c711321a543c888b918dd005e30586e11f9a) (q (ReplayFast.packedGroup 3 0x21c199807f00aa18440df823f000a0322003c0010006018c77f807100ae01d4006823f0016001c03282bd002a01642408e830aa600dc44c8893113e058c41b8c190ff21e8405b80b10026017c6bf800f00fe0a841e9818f0fae1f6c3e780950011003e001800d047e002c00a805900ae001c03282bd00260f5c02f8e83113230042a9821b001e0f8c5f6400f8006015c0038065057a3bfc006823f0016005402c8553106e004c1eb81a700e23a0c44c8c1900be35fc0b180b1016e227c3d08037001e17b403a83a507221f643ef818f178e0742009c003002a016402b80011dfe001c0328071001a08fc005855302c6) (ReplayFast.packedGroup 0 0xea900023bfc008860b0006015c0388007014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h36 h52 h58 h59 h61 h62 h64 h93 h94 h100 h102 h112 h123 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z4137,Z926,Z926⟩,Z1701,(R Z2589 u116 116)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3858,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),(R u57 Z2070 57),(R u62 Z2770 62)⟩,⟨⟨Z525,Z3945,Z525,Z525⟩,(R Z1345 u59 59),(R u36 Z2237 36),(R Z2911 u116 116)⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u93 Z1471 93),(R u112 Z2411 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3619,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u52 Z964 52),Z4166,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1784,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3880,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,(R u121 Z2109 121),Z2814⟩,⟨⟨Z577,Z3967,Z577,Z577⟩,Z1378,Z2278,(R u121 Z2974 121)⟩,⟨⟨Z792,Z4050,Z792,Z792⟩,Z1552,(R u112 Z2463 112),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3724,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u93 Z1032 93),Z1892,(R u52 (R u36 Z2663 36) 52)⟩,⟨⟨Z454,Z3904,Z454,Z454⟩,(R u57 Z1226 57),Z2164,Z2839⟩,⟨⟨Z633,Z3985,Z633,Z633⟩,Z1394,Z2317,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u65 Z837 65),Z4072,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u93 Z1576 93),(R u112 Z2485 112),Z3425⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3801,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u94 (R u70 Z1091 70) 94),(R u71 Z1991 71),Z2745⟩,⟨⟨Z493,Z3926,Z493,Z493⟩,(R (R Z1292 u30 30) u58 58),Z2207,Z2859⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z4007,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1417,(R u112 Z2356 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z884,Z4117,Z884,Z884⟩,Z1640,(R u121 Z2525 121),Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z4149,Z933,Z933⟩,Z1727,(R Z2593 u116 116)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3862,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),(R u57 Z2078 57),Z2783⟩,⟨⟨Z531,Z3949,Z531,Z531⟩,Z1354,(R u112 Z2250 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z739,Z4033,Z739,Z739⟩,(R u94 (R u93 Z1510 93) 94),(R u112 Z2415 112),(R Z3312 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3663,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z982,(R Z1795 u100 100),(R u52 Z2651 52)⟩,⟨⟨Z417,Z3884,Z417,Z417⟩,Z1198,Z2130,Z2819⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3971,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1382,(R Z2297 u61 61),(R u121 Z2981 121)⟩,⟨⟨(R u1 Z804 1),Z4056,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u93 Z1562 93),(R u112 Z2468 112),Z3375⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3742,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u93 Z1041 93),(R (R Z1902 u69 69) u102 102),(R u52 (R u36 Z2667 36) 52)⟩,⟨⟨Z463,Z3908,Z463,Z463⟩,(R u121 Z1246 121),Z2168,Z2844⟩,⟨⟨(R u6 Z648 6),Z3993,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,Z2325,(R u121 (R u93 Z3144 93) 121)⟩,⟨⟨Z854,Z4091,Z854,Z854⟩,Z1587,(R u57 Z2490 57),Z3434⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3811,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),(R u71 Z1999 71),Z2750⟩,⟨⟨Z503,Z3930,Z503,Z503⟩,Z1297,(R Z2217 u123 123),Z2888⟩,⟨⟨(R u7 Z695 7),Z4013,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,(R (R Z2380 u102 102) u126 126),Z3247⟩,⟨⟨Z894,Z4122,Z894,Z894⟩,(R u65 Z1670 65),(R u121 Z2532 121),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z4154,Z942,Z942⟩,Z1746,Z2632⟩,⟨⟨Z368,Z3868,Z368,Z368⟩,(R u71 Z1153 71),(R u121 Z2093 121),(R (R Z2804 u102 102) u126 126)⟩,⟨⟨Z552,Z3957,Z552,Z552⟩,(R Z1370 u123 123),(R u112 Z2256 112),(R u121 Z2934 121)⟩,⟨⟨(R Z763 u48 48),Z4039,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u94 Z1519 94),Z2420,Z3320⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,(R Z999 u116 116),(R u36 Z1821 36),(R u52 (R u36 Z2655 36) 52)⟩,⟨⟨Z431,Z3896,Z431,Z431⟩,Z1207,(R Z2141 u58 58),Z2824⟩,⟨⟨(R u93 Z612 93),Z3977,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1386,Z2303,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4060,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1566,(R u112 Z2472 112),Z3382⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3756,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),(R u7 Z1967 7),(R Z2721 u61 61)⟩,⟨⟨Z472,Z3914,Z472,Z472⟩,(R u121 (R u93 Z1255 93) 121),Z2183,Z2849⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1408,Z2329,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z868,Z4096,Z868,Z868⟩,(R Z1612 u64 64),(R u57 Z2499 57),Z3443⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3825,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,(R u71 Z2004 71),Z2754⟩,⟨⟨Z510,Z3934,Z510,Z510⟩,(R u94 Z1308 94),(R Z2222 u123 123),Z2900⟩,⟨⟨(R u7 Z706 7),Z4017,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1427,Z2396,(R Z3260 u123 123)⟩,⟨⟨Z900,Z4127,Z900,Z900⟩,(R u65 Z1679 65),Z2551,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z4159,Z950,Z950⟩,(R u36 Z1754 36),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z391,Z3876,Z391,Z391⟩,Z1163,(R u121 Z2102 121),Z2808⟩,⟨⟨Z563,Z3961,Z563,Z563⟩,(R Z1374 u123 123),Z2265,(R u121 Z2942 121)⟩,⟨⟨(R u112 Z778 112),Z4044,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1540,Z2425,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1003 u116 116),Z1869,(R u52 (R u36 Z2659 36) 52)⟩,⟨⟨Z440,Z3900,Z440,Z440⟩,Z1215,Z2148,Z2835⟩,⟨⟨Z619,Z3981,Z619,Z619⟩,Z1390,Z2309,Z3097⟩,⟨⟨(R u65 Z830 65),Z4067,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1571 93),(R u112 Z2477 112),Z3388⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3778,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1076 6),(R u7 Z1976 7),Z2730⟩,⟨⟨Z480,Z3920,Z480,Z480⟩,(R u121 (R u93 Z1261 93) 121),(R Z2195 u59 59),Z2855⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4003,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1412,(R u62 Z2339 62),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z875,Z4101,Z875,Z875⟩,Z1621,(R u121 Z2516 121),Z3470⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3837,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u112 Z2045 112),(R u62 Z2762 62)⟩,⟨⟨Z519,Z3941,Z519,Z519⟩,Z1334,Z2227,(R Z2907 u116 116)⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u94 (R u93 Z1460 93) 94),(R Z2404 u48 48),(R u112 Z3296 112)⟩,⟨⟨Z916,Z4133,Z916,Z916⟩,(R u65 Z1685 65),Z2573,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,Z4139,Z928,Z928⟩,(R u36 Z1704 36),(R Z2590 u116 116)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3859,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),(R u57 Z2072 57),(R u62 Z2771 62)⟩,⟨⟨Z526,Z3946,Z526,Z526⟩,(R Z1346 u59 59),(R u36 Z2238 36),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u93 Z1480 93),(R u112 Z2412 112),Z3308⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z972,Z1786,(R u52 Z2648 52)⟩,⟨⟨(R u65 Z408 65),Z3881,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1186,Z2112,Z2815⟩,⟨⟨Z578,Z3968,Z578,Z578⟩,Z1379,Z2281,(R u121 Z2975 121)⟩,⟨⟨(R u1 Z795 1),Z4052,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1553,(R u112 Z2464 112),Z3341⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3733,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u93 Z1035 93),Z1895,(R u52 (R u36 Z2664 36) 52)⟩,⟨⟨Z457,Z3905,Z457,Z457⟩,(R u57 Z1231 57),Z2165,Z2840⟩,⟨⟨(R u6 Z638 6),Z3986,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2320,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z840,Z4073,Z840,Z840⟩,Z1578,(R u112 Z2486 112),Z3427⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3803,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1093 70),(R u71 Z1993 71),Z2747⟩,⟨⟨Z495,Z3927,Z495,Z495⟩,(R Z1293 u58 58),Z2209,(R u52 Z2860 52)⟩,⟨⟨Z686,Z4008,Z686,Z686⟩,Z1418,(R u112 Z2359 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z886,Z4118,Z886,Z886⟩,(R u1 Z1650 1),(R u121 Z2528 121),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z4150,Z935,Z935⟩,(R (R Z1741 u100 100) u102 102),Z2594⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3863,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R u57 Z2080 57),Z2786⟩,⟨⟨Z537,Z3950,Z537,Z537⟩,Z1356,Z2252,(R u121 Z2931 121)⟩,⟨⟨Z745,Z4035,Z745,Z745⟩,(R u94 (R u93 Z1512 93) 94),(R u112 Z2416 112),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3689,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z983,(R Z1797 u100 100),(R u52 Z2652 52)⟩,⟨⟨Z421,Z3885,Z421,Z421⟩,Z1200,Z2135,Z2820⟩,⟨⟨Z607,Z3972,Z607,Z607⟩,Z1383,(R Z2299 u61 61),(R u121 Z2982 121)⟩,⟨⟨(R u1 Z806 1),Z4057,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u93 Z1563 93),(R u112 Z2469 112),Z3376⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3743,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1043,(R u6 Z1924 6),Z2700⟩,⟨⟨Z466,Z3909,Z466,Z466⟩,(R u121 (R u93 Z1249 93) 121),Z2169,Z2845⟩,⟨⟨(R u6 Z651 6),Z3994,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1405,Z2326,(R u121 Z3148 121)⟩,⟨⟨Z856,Z4092,Z856,Z856⟩,Z1595,(R u57 Z2493 57),Z3437⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3817,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u94 (R u70 Z1100 70) 94),(R u71 Z2000 71),Z2751⟩,⟨⟨Z504,Z3931,Z504,Z504⟩,Z1298,(R Z2219 u123 123),Z2889⟩,⟨⟨(R u7 Z700 7),Z4014,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1422,Z2382,Z3257⟩,⟨⟨Z896,Z4123,Z896,Z896⟩,(R u65 Z1673 65),Z2537,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4155,Z945,Z945⟩,(R u36 Z1748 36),Z2633⟩,⟨⟨(R u1 Z370 1),Z3873,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u121 Z2096 121),(R (R Z2805 u102 102) u126 126)⟩,⟨⟨Z553,Z3958,Z553,Z553⟩,(R Z1371 u123 123),Z2259,(R u121 Z2939 121)⟩,⟨⟨(R u112 Z769 112),Z4041,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R u94 Z1533 94) u126 126),Z2421,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1000 u116 116),Z1852,(R u52 Z2656 52)⟩,⟨⟨Z433,Z3897,Z433,Z433⟩,Z1210,(R Z2142 u58 58),Z2829⟩,⟨⟨Z613,Z3978,Z613,Z613⟩,Z1387,Z2304,Z3090⟩,⟨⟨(R u65 Z824 65),Z4062,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1567,(R u112 Z2473 112),Z3384⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3757,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1057,(R u7 Z1968 7),(R Z2722 u61 61)⟩,⟨⟨Z473,Z3917,Z473,Z473⟩,(R u121 Z1257 121),(R Z2191 u59 59),Z2850⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3998,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1409,(R u62 Z2335 62),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z871,Z4097,Z871,Z871⟩,(R (R Z1613 u30 30) u64 64),(R u57 Z2502 57),Z3446⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3830,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),Z2005,(R u62 Z2755 62)⟩,⟨⟨Z512,Z3937,Z512,Z512⟩,Z1309,Z2223,Z2901⟩,⟨⟨(R u71 Z714 71),Z4019,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u94 (R u93 Z1455 93) 94),Z2398,(R Z3262 u123 123)⟩,⟨⟨Z903,Z4128,Z903,Z903⟩,(R u65 Z1681 65),(R u52 Z2554 52),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4161,Z951,Z951⟩,Z1760,(R Z2643 u116 116)⟩,⟨⟨(R u65 Z396 65),Z3877,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,(R u121 Z2104 121),Z2809⟩,⟨⟨Z574,Z3962,Z574,Z574⟩,Z1375,(R u112 Z2268 112),(R u121 Z2943 121)⟩,⟨⟨(R u112 Z781 112),Z4045,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1541,Z2427,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,(R Z1875 u5 5),(R u52 Z2660 52)⟩,⟨⟨Z448,Z3901,Z448,Z448⟩,Z1216,Z2154,Z2836⟩,⟨⟨(R u93 Z622 93),Z3982,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1391,Z2311,(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R u65 Z832 65),Z4068,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u93 Z1572 93),(R u112 Z2482 112),Z3390⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3786,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1079 u30 30),(R u7 Z1977 7),Z2736⟩,⟨⟨Z481,Z3921,Z481,Z481⟩,Z1269,(R Z2196 u59 59),Z2856⟩,⟨⟨(R u70 Z674 70),Z4004,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,(R u62 Z2346 62),Z3211⟩,⟨⟨Z878,Z4113,Z878,Z878⟩,(R u94 Z1626 94),(R u121 Z2519 121),Z3471⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3840,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R (R Z2060 u100 100) u102 102),(R u62 Z2764 62)⟩,⟨⟨Z521,Z3942,Z521,Z521⟩,Z1336,(R u36 Z2231 36),(R Z2908 u116 116)⟩,⟨⟨(R u71 Z723 71),Z4025,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 (R u93 Z1462 93) 94),(R Z2406 u48 48),Z3297⟩,⟨⟨Z919,Z4134,Z919,Z919⟩,Z1687,Z2585,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,Z4147,Z929,Z929⟩,(R u36 Z1707 36),(R Z2591 u116 116)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3860,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),(R u57 Z2074 57),Z2776⟩,⟨⟨Z527,Z3947,Z527,Z527⟩,(R Z1347 u59 59),Z2239,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z732 71),Z4031,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u94 (R u93 Z1508 93) 94),(R u112 Z2413 112),(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3656,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z978,Z1789,(R u52 Z2649 52)⟩,⟨⟨(R u65 Z409 65),Z3882,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1193,Z2117,Z2817⟩,⟨⟨Z579,Z3969,Z579,Z579⟩,Z1380,Z2287,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z800 1),Z4053,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1555 u29 29),(R u112 Z2466 112),Z3372⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3735,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1037,(R (R Z1900 u69 69) u102 102),(R u52 Z2665 52)⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,(R u57 Z1232 57),Z2166,Z2841⟩,⟨⟨(R u6 Z642 6),Z3989,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1402,Z2323,(R u121 Z3142 121)⟩,⟨⟨Z845,Z4074,Z845,Z845⟩,Z1579,(R u112 Z2487 112),Z3432⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3805,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),(R u71 Z1994 71),Z2748⟩,⟨⟨Z496,Z3928,Z496,Z496⟩,(R (R Z1294 u30 30) u58 58),Z2211,Z2863⟩,⟨⟨(R u7 Z691 7),Z4009,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,Z2362,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z889,Z4119,Z889,Z889⟩,(R u1 Z1653 1),(R u121 Z2529 121),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z4152,Z937,Z937⟩,(R (R Z1742 u100 100) u102 102),Z2607⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3864,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R u57 Z2081 57),Z2792⟩,⟨⟨Z550,Z3953,Z550,Z550⟩,Z1360,Z2253,(R u121 Z2932 121)⟩,⟨⟨Z751,Z4037,Z751,Z751⟩,(R u94 (R u93 Z1513 93) 94),(R u112 Z2418 112),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3707,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z988,(R u52 (R u36 Z1802 36) 52),(R u52 (R u36 Z2653 36) 52)⟩,⟨⟨Z424,Z3886,Z424,Z424⟩,Z1202,(R Z2138 u58 58),Z2821⟩,⟨⟨(R u93 Z609 93),Z3973,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1384,(R Z2301 u61 61),(R Z2998 u126 126)⟩,⟨⟨(R u1 Z808 1),Z4058,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u93 Z1564 93),(R u112 Z2470 112),Z3378⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3746,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u93 Z1045 93),(R u6 Z1925 6),Z2701⟩,⟨⟨Z468,Z3910,Z468,Z468⟩,(R u121 Z1251 121),Z2170,Z2846⟩,⟨⟨(R Z656 u30 30),Z3995,(R Z656 u30 30),(R Z656 u30 30)⟩,Z1406,Z2327,(R u121 (R u93 Z3149 93) 121)⟩,⟨⟨Z860,Z4093,Z860,Z860⟩,(R (R Z1609 u30 30) u64 64),(R u57 Z2496 57),Z3439⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3823,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),(R u71 Z2002 71),Z2752⟩,⟨⟨Z506,Z3932,Z506,Z506⟩,(R u94 Z1306 94),(R Z2220 u123 123),Z2893⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1423,Z2393,(R Z3258 u123 123)⟩,⟨⟨Z897,Z4125,Z897,Z897⟩,(R u65 Z1675 65),Z2541,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z4157,Z947,Z947⟩,(R u36 Z1751 36),Z2639⟩,⟨⟨(R u1 Z373 1),Z3874,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u121 Z2098 121),Z2806⟩,⟨⟨Z556,Z3959,Z556,Z556⟩,(R Z1372 u123 123),(R u112 Z2261 112),(R u121 Z2940 121)⟩,⟨⟨(R u112 Z772 112),Z4042,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1534,Z2422,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1001 u116 116),Z1860,(R u52 (R u36 Z2657 36) 52)⟩,⟨⟨Z434,Z3898,Z434,Z434⟩,Z1212,(R Z2143 u58 58),Z2833⟩,⟨⟨(R u93 Z616 93),Z3979,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1388,Z2306,Z3091⟩,⟨⟨(R u65 Z826 65),Z4064,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1569,(R u112 Z2474 112),Z3385⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3763,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1069 6),(R u7 Z1973 7),(R Z2726 u61 61)⟩,⟨⟨Z474,Z3918,Z474,Z474⟩,(R u121 Z1258 121),(R Z2193 u59 59),Z2853⟩,⟨⟨(R u70 Z668 70),Z4001,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1410,Z2336,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z872,Z4098,Z872,Z872⟩,(R u94 Z1614 94),(R u57 Z2505 57),Z3456⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3833,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1118 7),Z2011,(R u62 Z2758 62)⟩,⟨⟨Z513,Z3938,Z513,Z513⟩,Z1319,(R u36 Z2225 36),Z2905⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u94 (R u93 Z1457 93) 94),Z2399,(R Z3263 u123 123)⟩,⟨⟨Z907,Z4129,Z907,Z907⟩,(R u65 Z1682 65),(R u52 Z2557 52),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4162,Z952,Z952⟩,Z1763,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3878,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1172,(R u121 Z2106 121),Z2810⟩,⟨⟨Z575,Z3965,Z575,Z575⟩,Z1376,(R Z2273 u100 100),(R u121 Z2944 121)⟩,⟨⟨(R u112 Z784 112),Z4047,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1543,Z2434,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3721,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1025 u5 5) u29 29),Z1889,(R u52 (R u36 Z2661 36) 52)⟩,⟨⟨Z450,Z3902,Z450,Z450⟩,(R u57 Z1220 57),Z2158,Z2837⟩,⟨⟨(R u93 Z625 93),Z3983,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1392,Z2313,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u65 Z834 65),Z4070,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u93 Z1573 93),(R u112 Z2483 112),Z3410⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),(R u7 Z1978 7),Z2739⟩,⟨⟨Z484,Z3922,Z484,Z484⟩,Z1277,Z2198,Z2857⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4005,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1415,(R u62 Z2348 62),Z3231⟩,⟨⟨Z880,Z4114,Z880,Z880⟩,Z1630,(R u121 Z2522 121),Z3472⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3841,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),Z2064,(R u62 Z2767 62)⟩,⟨⟨Z522,Z3943,Z522,Z522⟩,Z1339,(R u36 Z2232 36),Z2909⟩,⟨⟨(R u71 Z726 71),Z4026,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u93 Z1466 93),(R u112 Z2409 112),(R u112 Z3298 112)⟩,⟨⟨Z921,Z4135,Z921,Z921⟩,Z1693,Z2586,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z4148,Z931,Z931⟩,Z1710,Z2592⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3861,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),(R u57 Z2076 57),Z2780⟩,⟨⟨Z528,Z3948,Z528,Z528⟩,Z1353,(R u36 Z2243 36),(R u57 Z2928 57)⟩,⟨⟨Z735,Z4032,Z735,Z735⟩,(R u94 (R u93 Z1509 93) 94),(R u112 Z2414 112),(R u112 Z3310 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3660,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z979,(R Z1794 u100 100),(R u52 (R u36 Z2650 36) 52)⟩,⟨⟨(R u65 Z412 65),Z3883,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1196,Z2124,Z2818⟩,⟨⟨Z580,Z3970,Z580,Z580⟩,Z1381,Z2291,(R u121 Z2980 121)⟩,⟨⟨(R u1 Z802 1),Z4054,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u93 Z1561 93),(R u112 Z2467 112),Z3373⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3739,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u93 Z1039 93),(R (R Z1901 u69 69) u102 102),(R u52 (R u36 Z2666 36) 52)⟩,⟨⟨Z460,Z3907,Z460,Z460⟩,(R Z1237 u29 29),Z2167,Z2843⟩,⟨⟨(R u6 Z644 6),Z3990,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1403,Z2324,(R u121 Z3143 121)⟩,⟨⟨Z847,Z4076,Z847,Z847⟩,Z1585,Z2488,Z3433⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3806,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u94 (R u70 Z1097 70) 94),(R u71 Z1997 71),Z2749⟩,⟨⟨Z500,Z3929,Z500,Z500⟩,(R (R Z1295 u30 30) u58 58),Z2214,Z2887⟩,⟨⟨(R u7 Z694 7),Z4010,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,(R u112 Z2368 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z892,Z4120,Z892,Z892⟩,(R u1 Z1659 1),(R u121 Z2531 121),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z4153,Z939,Z939⟩,(R (R Z1745 u100 100) u102 102),(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3866,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R u57 Z2083 57),(R (R Z2803 u102 102) u126 126)⟩,⟨⟨Z551,Z3954,Z551,Z551⟩,Z1365,(R u112 Z2255 112),(R u121 Z2933 121)⟩,⟨⟨(R Z761 u48 48),Z4038,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u94 Z1518 94),Z2419,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3708,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z998,(R u36 Z1803 36),(R u52 Z2654 52)⟩,⟨⟨Z425,Z3895,Z425,Z425⟩,Z1204,(R Z2140 u58 58),Z2823⟩,⟨⟨Z610,Z3974,Z610,Z610⟩,Z1385,(R Z2302 u61 61),Z3052⟩,⟨⟨(R u1 Z809 1),Z4059,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1565,(R u112 Z2471 112),Z3380⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3750,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u93 Z1048 93),Z1958,Z2703⟩,⟨⟨Z469,Z3913,Z469,Z469⟩,(R u121 Z1252 121),Z2177,Z2847⟩,⟨⟨(R u70 Z661 70),Z3996,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1407,Z2328,(R u121 (R u93 Z3150 93) 121)⟩,⟨⟨Z863,Z4095,Z863,Z863⟩,(R (R Z1610 u30 30) u64 64),(R u57 Z2497 57),Z3441⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3824,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u94 (R u70 Z1103 70) 94),(R u71 Z2003 71),Z2753⟩,⟨⟨Z507,Z3933,Z507,Z507⟩,(R u94 Z1307 94),(R Z2221 u123 123),Z2899⟩,⟨⟨(R u7 Z704 7),Z4016,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1424,Z2394,(R Z3259 u123 123)⟩,⟨⟨Z898,Z4126,Z898,Z898⟩,(R u65 Z1676 65),Z2548,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,Z4158,Z949,Z949⟩,(R u36 Z1752 36),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3875,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1158,(R u121 Z2100 121),Z2807⟩,⟨⟨Z559,Z3960,Z559,Z559⟩,(R Z1373 u123 123),(R u112 Z2262 112),(R u121 Z2941 121)⟩,⟨⟨(R u112 Z775 112),Z4043,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1539,Z2424,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1002 u116 116),Z1866,(R u52 Z2658 52)⟩,⟨⟨Z437,Z3899,Z437,Z437⟩,Z1213,Z2145,Z2834⟩,⟨⟨(R u93 Z618 93),Z3980,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1389,Z2307,Z3094⟩,⟨⟨(R u65 Z828 65),Z4066,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1570,(R u112 Z2475 112),Z3386⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3776,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1073 6),(R u7 Z1974 7),Z2729⟩,⟨⟨Z478,Z3919,Z478,Z478⟩,(R u121 (R u93 Z1260 93) 121),(R Z2194 u59 59),Z2854⟩,⟨⟨(R u70 Z670 70),Z4002,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1411,(R u62 Z2337 62),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨Z873,Z4099,Z873,Z873⟩,(R u94 Z1617 94),(R u57 Z2506 57),Z3469⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3835,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R Z2035 u48 48),(R u62 Z2761 62)⟩,⟨⟨Z516,Z3940,Z516,Z516⟩,Z1322,Z2226,(R Z2906 u116 116)⟩,⟨⟨(R u71 Z720 71),Z4022,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u94 (R u93 Z1459 93) 94),Z2401,Z3295⟩,⟨⟨Z913,Z4131,Z913,Z913⟩,(R u65 Z1684 65),(R Z2566 u58 58),Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z957,Z4164,Z957,Z957⟩,Z1783,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u65 Z402 65),Z3879,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1178,(R u121 Z2107 121),Z2811⟩,⟨⟨Z576,Z3966,Z576,Z576⟩,Z1377,Z2276,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z786,Z4048,Z786,Z786⟩,Z1544,(R u112 Z2462 112),Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1030 u5 5) u29 29),Z1890,(R u52 Z2662 52)⟩,⟨⟨Z451,Z3903,Z451,Z451⟩,(R u57 Z1225 57),Z2161,Z2838⟩,⟨⟨(R Z628 u69 69),Z3984,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1393,Z2315,(R Z3101 u123 123)⟩,⟨⟨(R u65 Z835 65),Z4071,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u93 Z1575 93),(R u112 Z2484 112),Z3422⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3789,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,(R u70 Z1089 70),(R u71 Z1988 71),Z2742⟩,⟨⟨Z490,Z3925,Z490,Z490⟩,(R (R Z1291 u30 30) u58 58),Z2200,Z2858⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,(R Z2351 u48 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z882,Z4116,Z882,Z882⟩,Z1638,(R u121 Z2523 121),Z3488⟩⟩,⟨⟨⟨Z315,Z3854,Z315,Z315⟩,(R u7 Z1129 7),(R u57 Z2067 57),(R u62 Z2768 62)⟩,⟨⟨Z524,Z3944,Z524,Z524⟩,(R Z1344 u59 59),Z2233,(R Z2910 u116 116)⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u93 Z1468 93),(R u112 Z2410 112),(R u112 Z3300 112)⟩,⟨⟨Z925,Z4136,Z925,Z925⟩,(R u36 Z1695 36),(R Z2588 u116 116),Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
