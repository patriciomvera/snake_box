import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (lf 96111964126363120197550110) (lf 8389353501)) (node (node (lf 810733705035423890) (lf 3473717) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11745452199) (lf 1917034) (lf 11745452199) (lf 11745452199)) (lf 55531042021443) (lf 13060772240729089523746)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091751) (lf 120410416439491) (lf 68727060930605)) (node (node (lf 1008894837821505688) (lf 123155503644696) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399583387) (lf 1794261) (lf 2039929))) (node (node (node (lf 368669) (lf 3244303) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 123158724870216) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833775) (lf 69825498701911)) (node (node (lf 87421443301523) (lf 3309885) (lf 87421443301523) (lf 87421443301523)) (lf 11216124835161333678124) (lf 125908377247941) (lf 127558718357668)) (node (node (lf 10537361557) (lf 3391851) (lf 10537361557) (lf 10537361557)) (lf 31339772715033) (lf 13758980293) (lf 132507057823949)) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 1761367) (lf 2089087))) (node (node (node (lf 1204243) (lf 3522841) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 138552693194836) (lf 3020251173) (lf 3020251173)) (lf 11806208975238511067168) (lf 123710025162959)) (node (node (lf 18143619751945) (lf 3211591) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 118211393167559) (lf 1117020815994978472)) (node (node (lf 6375858207) (lf 3252619) (lf 6375858207) (lf 6375858207)) (lf 101717107974313) (lf 7449862223) (lf 69826572574767)) (node (node (lf 125906229436579) (lf 125356405981236) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 136903762043033) (lf 17114800369))) (node (node (node (lf 46731190509587) (lf 3375401) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 136354072559706) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 1843297)) (node (node (lf 7969714099905612644488) (lf 3391829) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 128107668971721) (lf 129758144315562)) (node (node (lf 35736342732825) (lf 3359103) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184553) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 100616656707747) (lf 128655075131446) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808193998979228) (lf 1794139) (lf 1144052860462170336)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 117660629778496) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405471) (lf 8389402701)) (node (node (lf 1237015) (lf 3408183) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 2080894) (lf 16040452263) (lf 16040452263)) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 981886983952621714) (lf 3440993) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465954168982) (lf 981897982156300482) (lf 110016824881924623630434348)) (node (node (lf 2617548835) (lf 131951596797976) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 1761475) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3391763) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 131954818023496) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548574) (lf 52232909938767)) (node (node (lf 118208171548823) (lf 3375425) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 1026937276964839618) (lf 132506789388489)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 15906480325) (lf 139104127590605)) (node (node (lf 29140078370853) (lf 131952670539816) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 1540282755446259734) (lf 210015244501054))) (node (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 125358687682646) (lf 4094042157) (lf 4094042157)) (lf 12953575609) (lf 140202833862815)) (node (node (lf 10330428900450345582600) (lf 3424585) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959840787) (lf 40136939708425) (lf 59930565173291)) (node (node (lf 14966595743) (lf 3449251) (lf 14966595743) (lf 14966595743)) (lf 106115288719513) (lf 14966989007) (lf 13503584176538449985582)) (node (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 136903762026697) (lf 17114734785))) (node (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 1835104) (lf 3288719403) (lf 3288719403)) (lf 11880144576919061954627) (lf 6510223393)) (node (node (lf 7969822190145161560200) (lf 3359063) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524820) (lf 8560262138234951729288) (lf 68727060930667)) (node (node (lf 10625756950164884652056) (lf 3473791) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9150449853405433495704) (lf 12396716473473078771788) (lf 1657386792662171696)) (node (node (lf 100066833784994) (lf 139650191573046) (lf 100066833784994) (lf 100066833784994)) (lf 35738356244511) (lf 14967070923) (lf 1144050660901912768)))) (node (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 1572928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117047) (lf 12839366270349736509468)) (node (node (lf 47830836387863) (lf 3359035) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622121) (lf 139653681234026) (lf 35737416622121) (lf 35737416622121)) (lf 117111478853827) (lf 1603336999258325028)) (node (node (lf 237595) (lf 3228003) (lf 237595) (lf 237595)) (lf 1515577) (lf 1679437) (lf 132507057873101)) (node (node (lf 2886000675) (lf 98967321215016) (lf 2886000675) (lf 2886000675)) (lf 35738222026805) (lf 981902380739608722) (lf 16711884985))) (node (node (node (lf 385055) (lf 3277077) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 117661971955796) (lf 129205167055019) (lf 129205167055019)) (lf 1581121) (lf 69825364451359)) (node (node (lf 963857191877664914) (lf 3522881) (lf 963857191877664914) (lf 963857191877664914)) (lf 1080961229026328744) (lf 47833655337027) (lf 128108474212521)) (node (node (lf 2214846487) (lf 3408241) (lf 2214846487) (lf 2214846487)) (lf 66524279119897) (lf 5436465223) (lf 8855504637150434525356)) (node (node (lf 10773132750418941878306) (lf 100067638165556) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 95507501207548606221221916) (lf 123709622509781) (lf 17114718431))) (node (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 136353804124246) (lf 7315365933) (lf 7315365933)) (lf 12953559217) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3244363) (lf 101715631349911) (lf 101715631349911)) (lf 29140480991253) (lf 1477224663142154248) (lf 13355938164705535279146)) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (lf 136901614297241) (lf 16040714443) (lf 140203773485263)) (node (node (lf 1026919682631073957) (lf 105565330604086) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139101174472861) (lf 123709622395033) (lf 16980582593))) (node (node (node (lf 99516071190675) (lf 3309867) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 138553498501216) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 15101272225)) (node (node (lf 50031738707987) (lf 3490135) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 50033081278531) (lf 59930565189709)) (node (node (lf 106113677910169) (lf 98966247473176) (lf 106113677910169) (lf 106113677910169)) (lf 94902964506261946789871642) (lf 123709085556937) (lf 16175194349)) (node (node (lf 26940786663461) (lf 117660227125306) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956087) (lf 6510305365) (lf 3195139)))) (node (node (node (node (lf 110512261243017) (lf 3293453) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 138551351017536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309471) (lf 53332690034775)) (node (node (lf 47832447049751) (lf 3522875) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695672361) (lf 138555109113976) (lf 62125695672361) (lf 62125695672361)) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 4093878293) (lf 3424613) (lf 4093878293) (lf 4093878293)) (lf 66524279136309) (lf 7315529805) (lf 130307900350637)) (node (node (lf 11208532131) (lf 109962437656616) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 14564368581) (lf 8389500989))) (node (node (node (lf 1433759) (lf 3408153) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 1736788) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 35738221944865) (lf 123710025195735)) (node (node (lf 18143619768341) (lf 3195205) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 1468220762757857351) (lf 136904835670185)) (node (node (lf 4228112411) (lf 3359091) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 6375989323) (lf 69826572574827)) (node (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 136904298930391) (lf 17114833145))) (node (node (node (lf 1269907) (lf 3162407) (lf 1269907) (lf 1269907)) (node (lf 15906218155) (lf 125358956118106) (lf 15906218155) (lf 15906218155)) (lf 7121298999747529801888) (lf 8265145767599913156766)) (node (node (lf 119307817394325) (lf 3178833) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608782356) (lf 119311039013061) (lf 130307900137643)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 1712209) (lf 1080995317913600174)) (node (node (lf 30239724199971) (lf 119858981978166) (lf 30239724199971) (lf 30239724199971)) (lf 9298023808194401697964) (lf 8265118743802991411352) (lf 16712081633))) (node (node (node (lf 99516339658901) (lf 3277107) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 42336097181763) (lf 6778806339)) (node (node (lf 120407194837147) (lf 3490139) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947558) (lf 120410416455883) (lf 68727060930661)) (node (node (lf 123705863938201) (lf 109961363914776) (lf 123705863938201) (lf 123705863938201)) (lf 11584825526706189451290) (lf 1080978823360118984) (lf 16175145169)) (node (node (lf 10920724719606218145800) (lf 1523770) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823216705583) (lf 6107603021) (lf 3293443))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 139650460008506) (lf 128104984289447) (lf 128104984289447)) (lf 96114251522628260181950494) (lf 6510256205)) (node (node (lf 954848893111279762) (lf 3506485) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819226795) (lf 1966192) (lf 12819226795) (lf 12819226795)) (lf 46734412161093) (lf 1876069)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 129206509461699) (lf 68726792429645)) (node (node (lf 1008911880453079196) (lf 125354526933016) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911211163) (lf 1745091) (lf 3080313))) (node (node (node (lf 630813) (lf 3260687) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 125357748158536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551833759) (lf 53332690001951)) (node (node (lf 100615582834835) (lf 3162431) (lf 100615582834835) (lf 100615582834835)) (lf 11216124835161333661736) (lf 954875284611965122) (lf 129757741613220)) (node (node (lf 12684861595) (lf 3309933) (lf 12684861595) (lf 12684861595)) (lf 66524279136297) (lf 15906480331) (lf 132507057823917)) (node (node (lf 29139809902627) (lf 125355600674856) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977645) (lf 188022797295686) (lf 69826438225983))) (node (node (node (lf 1543675923) (lf 3162395) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 139652204838996) (lf 4094009387) (lf 4094009387)) (lf 11806208974138999439392) (lf 140202833862871)) (node (node (lf 10330428900450345598996) (lf 3227975) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3691405347) (lf 117661167575234) (lf 1117024664621220008)) (node (node (lf 10805829787) (lf 3375481) (lf 10805829787) (lf 10805829787)) (lf 101717107974297) (lf 100949364644900102929465414) (lf 69826438324303)) (node (node (lf 99517413531813) (lf 1474612) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 123709622493385) (lf 17114800353))) (node (node (node (lf 46732801122323) (lf 3408169) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 138553095848026) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 6510338129)) (node (node (lf 7969822190145161576596) (lf 3424597) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 8560262142083443769540) (lf 130857655943338)) (node (node (lf 53330676293661) (lf 3383707) (lf 53330676293661) (lf 53330676293661)) (lf 136901614182553) (lf 62128917192777) (lf 62129856716849)) (node (node (lf 100617059377319) (lf 131953610063926) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 6376087627) (lf 1144052860462170304)))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 119859653066816) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117051) (lf 8389402653)) (node (node (lf 30238247673875) (lf 3424567) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (lf 11953868503918762827842) (lf 59930162274341)) (node (node (lf 1286173) (lf 3490145) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 1053955576194228418) (lf 110016824868412175078228012)) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (lf 103366643761306) (lf 1761427) (lf 25233924152))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 136352864600136) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751483038) (lf 69825364451415)) (node (node (lf 118209782161559) (lf 3408193) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833321) (lf 1026937276964864197) (lf 132506789388457)) (node (node (lf 846764701413228692) (lf 3309935) (lf 846764701413228692) (lf 846764701413228692)) (lf 66524816023605) (lf 1062963875027697860) (lf 139104127590573)) (node (node (lf 55528357437477) (lf 136350717116456) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311901) (lf 14564384919) (lf 1720444884026638398))) (node (node (node (lf 3422740499) (lf 3178785) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 1753174) (lf 7315267629) (lf 7315267629)) (lf 12953575601) (lf 122610245099727)) (node (node (lf 88520954929301) (lf 3457353) (lf 88520954929301) (lf 88520954929301)) (lf 92484965266054652776169490) (lf 44535120437257) (lf 61030076801067)) (node (node (lf 10671579287) (lf 3473785) (lf 10671579287) (lf 10671579287)) (lf 136902151184567) (lf 16040730831) (lf 132507192090831)) (node (node (lf 810742502202319010) (lf 138550545711156) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557138589) (lf 119311307448473) (lf 17114603713))) (node (node (node (lf 10182836931263069331474) (lf 3195179) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288719399) (lf 128657893703776) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 1585320401457250336)) (node (node (lf 1269787) (lf 3408215) (lf 1269787) (lf 1269787)) (lf 101167217803412) (lf 8560262142083443769480) (lf 62129722712141)) (node (node (lf 10625756967207516225564) (lf 3506559) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9150449853405299277976) (lf 114912858317001) (lf 13577312605488510795824)) (node (node (lf 100067236446375) (lf 105565599039546) (lf 100067236446375) (lf 100067236446375)) (lf 69823350956091) (lf 14967070875) (lf 1135043461647171776)))) (node (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 128655746220096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117039) (lf 12839492374438240419868)) (node (node (lf 47832447000599) (lf 3391803) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 125907571876035) (lf 1603340847750348836)) (node (node (lf 2214830101) (lf 3309923) (lf 2214830101) (lf 2214830101)) (lf 35737953558581) (lf 5167996997) (lf 132507057873069)) (node (node (lf 3422871587) (lf 100066832859176) (lf 3422871587) (lf 3422871587)) (lf 35738222026797) (lf 1744981) (lf 136904835801273))) (node (node (node (lf 647199) (lf 3211543) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 35738356260913) (lf 69825364418639)) (node (node (lf 963870386017198226) (lf 3547567) (lf 963870386017198226) (lf 963870386017198226)) (lf 1080969475564880044) (lf 47834058006599) (lf 136905372803273)) (node (node (lf 4228128799) (lf 3441009) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 6376005711) (lf 9298240007368015970476)) (node (node (lf 10773348923201055662114) (lf 102266661453876) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 95509714830349899919622172) (lf 119311441764553) (lf 17114718399))) (node (node (node (lf 1220755) (lf 3195173) (lf 1220755) (lf 1220755)) (node (lf 11879686315) (lf 138552827412566) (lf 11879686315) (lf 11879686315)) (lf 12953559201) (lf 140202699579599)) (node (node (lf 119309428007063) (lf 3293515) (lf 119309428007063) (lf 119309428007063)) (lf 33538930286629) (lf 1477224663142137864) (lf 13355929156955920744490)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (lf 106115288703145) (lf 14966972615) (lf 140203773485231)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 136904298930329) (lf 16980517089))) (node (node (node (lf 117108257235091) (lf 3178801) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 139653010145376) (lf 4228243499) (lf 4228243499)) (lf 1630403) (lf 15101206689)) (node (node (lf 10404224882845128286226) (lf 3539287) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307680279) (lf 12175256455500821782594) (lf 59930565189677)) (node (node (lf 123705863954585) (lf 100065759117336) (lf 123705863954585) (lf 123705863954585)) (lf 11584834534455804051498) (lf 132505178579145) (lf 16175194345)) (node (node (lf 31339370061861) (lf 119859250413626) (lf 31339370061861) (lf 31339370061861)) (lf 69823350956079) (lf 6510305357) (lf 3219847)))) (node (node (node (node (lf 11275534473) (lf 3326221) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034107016) (lf 139650862661696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866551) (lf 53332690034767)) (node (node (lf 10256632915856673923090) (lf 3178813) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 62126769446957) (lf 139654620758136) (lf 62126769446957) (lf 62126769446957)) (lf 117111747322053) (lf 130307497435301)) (node (node (lf 237589) (lf 3457381) (lf 237589) (lf 237589)) (lf 35737953558569) (lf 630853) (lf 139104127639757)) (node (node (lf 11476967587) (lf 116559507521576) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 14564368533) (lf 208915598770236))) (node (node (node (lf 1695903) (lf 3424537) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 128657088397396) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208975238779568176) (lf 123710025195727)) (node (node (lf 13745439023113) (lf 3227973) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 1468220762757849154) (lf 1117024664621449416)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (lf 94300641405253634983526424) (lf 7449731147) (lf 62129856929871)) (node (node (lf 125905424130211) (lf 117659824472116) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187741) (lf 123709622509721) (lf 17114833137))) (node (node (node (lf 1220629) (lf 3211559) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 1785946) (lf 11879686309) (lf 11879686309)) (lf 1597507) (lf 9371954918371161194654)) (node (node (lf 101715094446217) (lf 3211601) (lf 101715094446217) (lf 101715094446217)) (lf 11363446580124630417428) (lf 128107132035269) (lf 131407411765419)) (node (node (lf 35736342749209) (lf 3441021) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280873) (lf 62127843434569) (lf 1144046262788145326)) (node (node (lf 1324083581899038754) (lf 123157516910646) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 9298023808194401697948) (lf 9150593986187843240088) (lf 16712081601))) (node (node (node (lf 117108525703317) (lf 3375413) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 46734143692867) (lf 6778806307)) (node (node (lf 102814874558611) (lf 3178845) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835947542) (lf 120410282221763) (lf 62129722662989)) (node (node (lf 123708011454621) (lf 116558433779736) (lf 123708011454621) (lf 123708011454621)) (lf 11584834533905444192282) (lf 1080987069898670284) (lf 16175145137)) (node (node (lf 10920724719606218129416) (lf 128655343566906) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216705567) (lf 8389353557) (lf 3326211))))) (node (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 128105521160359) (lf 109964048269376) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405495) (lf 8389402709)) (node (node (lf 954862087250813074) (lf 3522869) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16040452267) (lf 2031736) (lf 16040452267) (lf 16040452267)) (lf 55530505183301) (lf 59930162520133)) (node (node (lf 837756402579759250) (lf 3342687) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 129207314800843) (lf 68726792429613)) (node (node (lf 1008911880453079192) (lf 1245208) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 104466222637226) (lf 1745043) (lf 25233924152))) (node (node (node (lf 630829) (lf 3293455) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 1638472) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7084410014100092207262) (lf 69825498701903)) (node (node (lf 118207768879251) (lf 3277119) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 1026932878649893058) (lf 1062977070777794724)) (node (node (lf 10805813397) (lf 3342701) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 14027432133) (lf 139104396091597)) (node (node (lf 55528088969251) (lf 1376296) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977629) (lf 188022797295638) (lf 210015244632158))) (node (node (node (lf 1812111379) (lf 3195163) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 119861129461846) (lf 7315234859) (lf 7315234859)) (lf 106115691421881) (lf 123710025162911)) (node (node (lf 10330428896601853558792) (lf 3342663) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3691405331) (lf 117661570228418) (lf 1925227)) (node (node (lf 10805829783) (lf 3408249) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 14027448523) (lf 69826438324271)) (node (node (lf 125905692598437) (lf 128654940913716) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 136904298930389) (lf 17114800321))) (node (node (node (lf 29139004497941) (lf 3424553) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 139652607492186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644359235) (lf 6510338081)) (node (node (lf 7969822186296669536392) (lf 3473749) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 53330676293657) (lf 3408255) (lf 53330676293657) (lf 53330676293657)) (lf 7084382990303170461848) (lf 12396644407632502292552) (lf 62129722499121)) (node (node (lf 100617059360931) (lf 136351656640566) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244535) (lf 6376087579) (lf 1144052860462039232)))) (node (node (node (node (lf 1597603) (lf 3211529) (lf 1597603) (lf 1597603)) (node (lf 128104447385737) (lf 123158187999296) (lf 128104447385737) (lf 128104447385737)) (lf 106115691372719) (lf 8389304397)) (node (node (lf 47830433718291) (lf 3506487) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 11953940561512800755778) (lf 1603340847750594628)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 1053962173263995074) (lf 132507057873125)) (node (node (lf 3422855203) (lf 138548666662936) (lf 3422855203) (lf 3422855203)) (lf 104466155389082) (lf 1794243) (lf 16712016089))) (node (node (node (lf 1679533) (lf 3195157) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 138551887888456) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588483047582) (lf 52232909938719)) (node (node (lf 118209782145171) (lf 3440961) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607917) (lf 1630279) (lf 136904835899593)) (node (node (lf 1302559) (lf 3342703) (lf 1302559) (lf 1302559)) (lf 31339638497305) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 55528894308389) (lf 138549740404776) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 14967038103) (lf 1720444884026638398))) (node (node (node (lf 10109040946669330530323) (lf 3211553) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4094009381) (lf 128657222615126) (lf 4094009381) (lf 4094009381)) (lf 12953575585) (lf 140202699612375)) (node (node (lf 101715094462613) (lf 3162443) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 1477224663142154308) (lf 13355938164705535475786)) (node (node (lf 12819095707) (lf 3506553) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 13893198023) (lf 132507192090799)) (node (node (lf 1026915284316102818) (lf 139650057355316) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472885) (lf 136903762026649) (lf 16980582641))) (node (node (node (lf 10182981046451145187346) (lf 3244331) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228259887) (lf 131956428636256) (lf 4228259887) (lf 4228259887)) (lf 13624713411) (lf 15101321433)) (node (node (lf 50031738724379) (lf 3424599) (lf 50031738724379) (lf 50031738724379)) (lf 103366241058964) (lf 8560262142083443753096) (lf 62129722712109)) (node (node (lf 88521357631641) (lf 3539327) (lf 88521357631641) (lf 88521357631641)) (lf 1531963) (lf 123709085573325) (lf 1657386792661942320)) (node (node (lf 100067236438178) (lf 109963645616186) (lf 100067236438178) (lf 100067236438178)) (lf 35738356211759) (lf 14698504347) (lf 3162371)))) (node (node (node (node (lf 145138219417609) (lf 3244301) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560081976655523119240) (lf 131954281152576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117023) (lf 12839492374437837766684)) (node (node (lf 47830836371475) (lf 3440955) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (lf 117111747289283) (lf 130307766132933)) (node (node (lf 4093911069) (lf 3375461) (lf 4093911069) (lf 4093911069)) (lf 31339772813353) (lf 5436448837) (lf 139104127639781)) (node (node (lf 6644097059) (lf 102265856147496) (lf 6644097059) (lf 6644097059)) (lf 35738222026781) (lf 5704818709) (lf 136904768684216))) (node (node (node (lf 647215) (lf 3227927) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 123159530176596) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356228145) (lf 69825364418591)) (node (node (lf 963870386419851410) (lf 3391811) (lf 963870386419851410) (lf 963870386419851410)) (lf 1080969475564880040) (lf 47834057990211) (lf 136905372803241)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (lf 66524816023593) (lf 7449747535) (lf 9298240007367613317292)) (node (node (lf 10773348927599370608674) (lf 105565196386356) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 95509714816837451367415836) (lf 136903762043093) (lf 17114587327))) (node (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 139652339056726) (lf 11611234469) (lf 11611234469)) (lf 12953526433) (lf 140202699579551)) (node (node (lf 88520954912905) (lf 3342667) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 128106595147973) (lf 131407546245323)) (node (node (lf 14966841503) (lf 3375485) (lf 14966841503) (lf 14966841503)) (lf 106115288703129) (lf 16040845519) (lf 1144046262788374734)) (node (node (lf 30239321546787) (lf 116560447045686) (lf 30239321546787) (lf 30239321546787)) (lf 139100905971869) (lf 136903761928345) (lf 16980517057))) (node (node (node (lf 99516339626131) (lf 3211569) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 1867876) (lf 7449468971) (lf 7449468971)) (lf 1663171) (lf 1013431976446263456)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30239992635415) (lf 12175328513094859710530) (lf 68726792478797)) (node (node (lf 123708011454623) (lf 102264782405656) (lf 123708011454623) (lf 123708011454623)) (lf 11584834534455804051482) (lf 132506252353741) (lf 16175177961)) (node (node (lf 26940786647049) (lf 123157785346106) (lf 26940786647049) (lf 26940786647049)) (lf 69823350956063) (lf 8389402715) (lf 3227907)))) (node (node (node (node (lf 13423018121) (lf 3162383) (lf 13423018121) (lf 13423018121)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 69825498701915)) (node (node (lf 10256777031044749778962) (lf 3195197) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62126769446953) (lf 139654889193596) (lf 62126769446953) (lf 62126769446953)) (lf 125907840344261) (lf 129757943210180)) (node (node (lf 499741) (lf 3506533) (lf 499741) (lf 499741)) (lf 35737953558553) (lf 893005) (lf 139104127639725)) (node (node (lf 11476983971) (lf 117659019165736) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 14295802005) (lf 16980484285))) (node (node (node (lf 1695919) (lf 3473689) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (lf 11806208975238779568160) (lf 140202833862875)) (node (node (lf 31337759301653) (lf 3293509) (lf 31337759301653) (lf 31337759301653)) (lf 3557187619) (lf 113812943986883) (lf 1117024664621449384)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (lf 94300641436780481776779288) (lf 6375989319) (lf 62129856929839)) (node (node (lf 99517413499043) (lf 119858847760436) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472891) (lf 136903762043081) (lf 17114833121))) (node (node (node (lf 29138736029715) (lf 3227943) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 128657491050586) (lf 12685025453) (lf 12685025453)) (lf 4765294659) (lf 9371954918370892693662)) (node (node (lf 119309428007061) (lf 3293521) (lf 119309428007061) (lf 119309428007061)) (lf 11363464594523139899412) (lf 128107668906181) (lf 130857723322570)) (node (node (lf 53328528793625) (lf 3473789) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280857) (lf 62128917192783) (lf 1974385)) (node (node (lf 1324087980348203042) (lf 125356540198966) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 9298023808194401632412) (lf 9150562459341049888920) (lf 16711950529))) (node (node (node (lf 117110136316053) (lf 3391797) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 55530236715075) (lf 7181459523)) (node (node (lf 120409073885339) (lf 3195229) (lf 120409073885339) (lf 120409073885339)) (lf 11437233557518980268054) (lf 129206375243971) (lf 62129722662957)) (node (node (lf 123708011454617) (lf 117657945423896) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559979) (lf 1080987069898653896) (lf 811059)) (node (node (lf 97318121824421) (lf 131953878499386) (lf 97318121824421) (lf 97318121824421)) (lf 69823216672815) (lf 6107602973) (lf 3350935))))) (node (node (node (node (node (lf 141841429446674) (lf 3547567) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402121) (lf 116561118134336) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405487) (lf 6510256157)) (node (node (lf 954862087519248530) (lf 3359031) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226791) (lf 2064508) (lf 12819226791) (lf 12819226791)) (lf 55531042054213) (lf 59930162520101)) (node (node (lf 981871590655615122) (lf 3375457) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 129207314768067) (lf 110016382146554406048989228)) (node (node (lf 1335331) (lf 128653061865496) (lf 1335331) (lf 1335331)) (lf 104466222637210) (lf 1794263) (lf 25233924152))) (node (node (node (lf 147339658756124) (lf 3326223) (lf 147339658756124) (lf 147339658756124)) (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751548590) (lf 69825498701855)) (node (node (lf 100615985504407) (lf 3350935) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 1026937276696404162) (lf 136905372803301)) (node (node (lf 12684894365) (lf 3162479) (lf 12684894365) (lf 12684894365)) (lf 35737953542185) (lf 15906513101) (lf 139104396091565)) (node (node (lf 55528894275619) (lf 128654135607336) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311925) (lf 188022327394326) (lf 210015244632126))) (node (node (node (lf 3422724115) (lf 3244315) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 123159664394326) (lf 3288703013) (lf 3288703013)) (lf 12953575613) (lf 140202833862863)) (node (node (lf 10330428900450345598984) (lf 3375433) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959840803) (lf 1646665) (lf 61030211084331)) (node (node (lf 12819112095) (lf 3424633) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 14027448519) (lf 13503521126143666798638)) (node (node (lf 125906229469349) (lf 131953475846196) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021021) (lf 123709622493337) (lf 17114734817))) (node (node (node (lf 46732801155093) (lf 3457321) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 6644392003) (lf 53332689952801)) (node (node (lf 7969822190145161576584) (lf 3490133) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524836) (lf 8560226109437932765320) (lf 62129722712165)) (node (node (lf 10625612834976808796184) (lf 3441023) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9150449853405433594024) (lf 12396716465226540220488) (lf 1657386792662171728)) (node (node (lf 95668787273890) (lf 138550679928886) (lf 95668787273890) (lf 95668787273890)) (lf 35738356244527) (lf 1558297154224209946) (lf 1144052859925168320)))) (node (node (node (node (lf 13020446866) (lf 3227913) (lf 13020446866) (lf 13020446866)) (node (lf 128105521225897) (lf 125357211287616) (lf 128105521225897) (lf 128105521225897)) (lf 106115691372703) (lf 8389304349)) (node (node (lf 30238650343447) (lf 3227961) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 112713432342723) (lf 1603340847750594596)) (node (node (lf 4093878299) (lf 3195235) (lf 4093878299) (lf 4093878299)) (lf 104465886920854) (lf 1053962173398212802) (lf 139104396091627)) (node (node (lf 6644080675) (lf 139648178307096) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 1794195) (lf 16712016057))) (node (node (node (lf 13691617436) (lf 3227925) (lf 13691617436) (lf 13691617436)) (node (lf 129204361715875) (lf 139651399532616) (lf 129204361715875) (lf 129204361715875)) (lf 9371806279240076607646) (lf 69825364451407)) (node (node (lf 118209782210711) (lf 3473729) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607913) (lf 43435608825923) (lf 136904835899561)) (node (node (lf 2214846491) (lf 3375473) (lf 2214846491) (lf 2214846491)) (lf 66524279119913) (lf 5436465227) (lf 9298240007368016167084)) (node (node (lf 55528894341157) (lf 139649252048936) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 999917878962077846) (lf 1720444884026638398))) (node (node (node (lf 10134659219) (lf 3277089) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 131955757547606) (lf 7315234853) (lf 7315234853)) (lf 12953559225) (lf 140202699612367)) (node (node (lf 119307280507029) (lf 3195211) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834789) (lf 1477220814650114056) (lf 13355938164705535475754)) (node (node (lf 14966579355) (lf 3539321) (lf 14966579355) (lf 14966579355)) (lf 136901614297257) (lf 14966972619) (lf 140203907735759)) (node (node (lf 1026919682631049378) (lf 102266795671606) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139101174472877) (lf 136904298930377) (lf 16980582625))) (node (node (node (lf 10182981059645553156114) (lf 3260715) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 1614019) (lf 15101321377)) (node (node (lf 50031738740763) (lf 3473751) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 1663051) (lf 68726792478821)) (node (node (lf 123705863954589) (lf 92369177608216) (lf 123705863954589) (lf 123705863954589)) (lf 33539064422427) (lf 123709085573321) (lf 1657386792527724592)) (node (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 122060489179290) (lf 3187075)))) (node (node (node (node (lf 145140366901257) (lf 3260685) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118005452542083208) (lf 136352327729216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309487) (lf 1826911)) (node (node (lf 47832446984211) (lf 3506491) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (lf 125907840311491) (lf 130307766132901)) (node (node (lf 270365) (lf 3391845) (lf 270365) (lf 270365)) (lf 31339772813337) (lf 663629) (lf 130307900350669)) (node (node (lf 6644129827) (lf 105564391079976) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 186922681532436) (lf 2072701))) (node (node (node (lf 148439304618014) (lf 3277079) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053937981860438178) (lf 125358553464916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356162593) (lf 105784551419033653416149022)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (lf 1080969475564863656) (lf 1468216364308684866) (lf 132506789159081)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 66524816023577) (lf 5302214727) (lf 1957999)) (node (node (lf 95119098552483) (lf 109963242962996) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 123709622509769) (lf 140203706269886))) (node (node (node (lf 1237139) (lf 3309861) (lf 1237139) (lf 1237139)) (node (lf 12684992683) (lf 123159932829786) (lf 12684992683) (lf 12684992683)) (lf 12953460897) (lf 9371954918371161194702)) (node (node (lf 101715631349909) (lf 3457359) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608782372) (lf 128107668906183) (lf 131407546245291)) (node (node (lf 8191210140627843104918) (lf 3391869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184565) (lf 8781650092566125297862) (lf 1144046262788374702)) (node (node (lf 30239724216359) (lf 117659958689846) (lf 30239724216359) (lf 30239724216359)) (lf 7084401006900703232156) (lf 9150593986187843240136) (lf 16980385985))) (node (node (node (lf 117110136283283) (lf 3309873) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 1613893) (lf 7181475939)) (node (node (lf 102815008792731) (lf 3391835) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 12175328519692063703115) (lf 68726792478765)) (node (node (lf 106113677893785) (lf 105563317338136) (lf 106113677893785) (lf 106113677893785)) (lf 11584834534455803985946) (lf 132506252353737) (lf 16175177905)) (node (node (lf 10920724719606218145828) (lf 125356808634426) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823216705591) (lf 6510305309) (lf 3260675)))) (node (node (node (node (lf 13423149193) (lf 3211535) (lf 13423149193) (lf 13423149193)) (node (lf 32438747488291) (lf 117661166649416) (lf 32438747488291) (lf 32438747488291)) (lf 140200551866527) (lf 53332690001999)) (node (node (lf 10256777044239291965458) (lf 3277117) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11215908654132681343016) (lf 125908377215173) (lf 129757943210148)) (node (node (lf 10805813403) (lf 3359083) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 14027432139) (lf 139104396091621)) (node (node (lf 93469629776035) (lf 119858042454056) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 118761551593620) (lf 16980476092))) (node (node (node (lf 13825851550) (lf 3490073) (lf 13825851550) (lf 13825851550)) (node (lf 3288703019) (lf 136353669906516) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779502624) (lf 123710025195679)) (node (node (lf 18143619768329) (lf 3342661) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 118210990497987) (lf 1080992018976014504)) (node (node (lf 6375596055) (lf 3473779) (lf 6375596055) (lf 6375596055)) (lf 106115288719541) (lf 7449731143) (lf 69826572574799)) (node (node (lf 125905692565667) (lf 123157382692916) (lf 125905692565667) (lf 125905692565667)) (lf 103916399665325) (lf 119311441666201) (lf 17114833089))) (node (node (node (lf 46730922074131) (lf 3309863) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 131956025983066) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 9371950412022486253726)) (node (node (lf 6789122479188201341064) (lf 3342673) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608667668) (lf 128106595131529) (lf 130857723322538)) (node (node (lf 53330676293663) (lf 3539325) (lf 53330676293663) (lf 53330676293663)) (lf 106115288604825) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 96218610196643) (lf 1490998) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 9150593986187843141784) (lf 16175079617))) (node (node (node (lf 117110136348821) (lf 3424565) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 55530505150531) (lf 7181459491)) (node (node (lf 120407194820755) (lf 3277149) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835849238) (lf 129207314784459) (lf 68727060930637)) (node (node (lf 864779649745649816) (lf 119856968712216) (lf 864779649745649816) (lf 864779649745649816)) (lf 105016045559963) (lf 1761493) (lf 24831082546)) (node (node (lf 92919941079177) (lf 136351925076026) (lf 92919941079177) (lf 92919941079177)) (lf 69823216672799) (lf 8389353549) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbea59bc3f1063e2cda3b1c763088131961af845898c70f8c3d34c6196661e9262fc935115d317639b87a698b70f8c1834c5992d21db449ac9371269315e3548726967f187462148e791ce2cfc16c4c5587d61e9a629c6e718292ece5d987a4928f024c18e8c2b07e2251c17d4591801200342c84821904200da485c90d12152c1e58386ce98a31b9434f4c4f8ece25864b08963125d313603e80e898972ef43d24c4986a2039a623c2b905ad31161b3807d06d1310e56587a498831d6c36e4b23964600da2dec5bd0f2930fe03382da987b0fc45da8c3b85f230e64b3888b9292222a59cc1ad05ae2ce458b4c3781560d240734c3587220dd24a3c8f1121a2232400c801128d30ce0d682de98630a740fc4c2f86721e22616cbaf128530ae04985a4900b169440288f098530a743b44c278e721e92612c58f0209308e1a7830a98432f4458b4c1f871e1e7a408c02709e623344084c1d97a21a3a60dc78b15fa1a3a60cc1651741305e398879e982b19dc3474c1387d62d42608cb1f05bd303e19b8788916325b421e8807900e22c2404c961101224543474c0d8e72302e31087a4956f2fe455b891898130d141734c078ac61d9a602c5630edd300e242868c9803024c5ffc3e505f52ff6372879e97f719dc37884890d192fe6377879a97ef19dc264c6e70d19031626480c497eb001c42d87f192a61fc256dcadb006d2fce126824708852fc615c82fa97df057c1f7844097db019416c4beb80ce165a5f4c39108792f9e19582bb07220b5a5f2c811004d2d5e5ab878697c7121c3464be197a21a32472c3310f0d1fbe472868c8fdb1fbc3f64bdf80ce0b623ffc7ff12ad2f7601b8747104a240c49547ab87d61eaa466c95111990f6e236852109510f661ed802907b10c0e0cc830305d52d1e1e88b4697b70d1c1834bd9865a2f5e00980c89273202449c877e97ab0d7c0be80e690fb0f34174486390c621f25e9c32b0f0d2f4657e8782979f077c10b4bcd83c20c2a470c59711c21ffe3ff8bcb928a1e0a5e4cb790f05232e49b88ca978f190426085ae978b1b9434e4bc3893e167a5e0c3f717112efe1f887a691d3202447485a2977b2cc44aa4bbb8b821e525dcc6e50ed5218e4ac8862976f18845dac3f10f512ece59285a2976325244764baf92c623a25d6c29d03f52eae01b84011753208c49488a4974f071c355869e913b254c44e4b7f8a662dfa5d2c2a508b124161db82e6904f24143fec0370ffa209a5d1c39d06e92e862b1866a973f0ae416d4b9d8ac6134a5cdc3450f292e66390802e90cb25244324b97966224525cac8e5162d2e4e31287ac97231b943cd4727893e1a72392c7250e4d2e3e55b887e971b10141844b8b88360e1a5c4c6210f512e1e3d38acb9596258241ccb7d10712e16143803e900320044844b8396fa22aa402c805129a1e1a5c0c6250cd62dfe29a87a496fb256443e4b7b968a1e9248bc959122d1c9e393802e90c32b3c430483f921a20fa443c88712c622a25bcc801128d210e4a8884296ef251c4a488ac96eb22b45b9c801128e1e125b8c6b916752dbe3d485410f4d194e329803e96db00dc07a881f108b254c4224b6b877a0e1a5b4c78716cf2ccc3d44b658b4614fc3d24b638e7e1e925b0c80912c21ea25afc3c3070d2d76250802e90cf0d1418448039006219a5adc72b005d2d6640489610f492d5e4a28b5592b2255a5a9c40b15892d4630e87a8969f0cfc1844b299652221a5a6cb1f05ad2d2e40489610f4d22164038884969325143c34b47879e00ba5a2cb330f0d2d0e3c4894512b221f416d4b4186820c2a48dc80511cd23962cb891b126e239259fc90d11052cf64ac88e0918f2cc44634b3b86b61e5259ccaf111012cde3c58b358f4e2cce4a18b3192c62582597c947129224ca596c8cb126e252a42ec94110b92cae1b9889190122242594c809164f250c3c44b2591da25244b34b239042230e4a088c29643127c3514b1f8f122bee57d887c963b0d141854b1b909221be494886e96330aec1ce82d6962f121c3484b1587960f2401740b9857225844b38809100221ec454888b05b210f405c82fa962723344a888b696231a8434f85290e4600ba587c6a10d3e14a42514b0d84661b8a585c6770dce1b3a584c6770dde1b32583c955123f258c48f4b05851600fa581c52304b200ba580c22d07192bfe20f841d007d2bf648b8afb92b2251257cc98100ce26fa57bc1a10d452bd6204838695e71a34578c80312352bbe04982fa95db1944327803e95d71ffc43e82d895d31a8c34e86af03952b4600381af15a12b9e2c78ae58b1a003a571c3c7158d2b8636f86e304c6148c0174adf8342067a56ec7530ea200fa56dc81f15b3009c3f9c7f310251fb63f6800695af141c3704ad580c601a4569c00715a3009c3f6895110212b3e4b18886959b00dc2b28ac995922072565c80912861e0a564c95111b12b1e38e871b005d2b161db838695870fdc3d34ac18df22afe1d3879a957b121c5104abb800e00dc3f88953103d2ae640f8036956f20044ad4ab58efe1e1449c896312852ace1a680e6956316242c5800e955f06e41754aad863e1e1a553caa715452aae19589d0954f2a9455381c71553274419a8992954f2a94191831f038e265a552c31105ce2a8e55089d1065626c2550c319063e26d254fc121005d) (q (ReplayFast.packedGroup 6 0x2a5a6d4c67d1275369e350869d04c2072a6d2c9ab1b0a2a4a6d1c29d087536865428d6d1349367e05583089b3b0e646cdc1a905ad36660fd81f9031207726cbc29d11ed365630e8a689b270a743b64d919516158c5134d8f919a2f926c6c6a71b06158c54148e991d2250a6c5ca3b184e28f26c4cb250f49361e403896c9b0b0a74193843a9b071ab45124d8187ee0bea6bfcc2b13c535f63ea8a109af71ce459f4d798b96138a6bbc6ed15b135d649d8bca9ae70a4c3b64d718d1e2ae43788ad89adf0fec1fc8ada9adb0cbc3c24d6b921e2bec5e94d6981120c226b3c0f115a5359641788149ac70fe43d2853f164612da6b0ca690c32296a6afc2bb1275352e6a580f29abb1fd44234d5b890212da6acc3f918e1355e41a88209aab24ec4b24d5382ce1fec4274d518a6e12dc00388c491a31fd44684d4f937a18644dd4d4d8c3229a26a5c84515713526416806a9a8f2e043018ada9a8b351419a832b132135164cb832f1369350e4b38b791a831e1469fcd3f06460cbc4d84d3f93220c644c9490f8722243a69ecd3d1a7e295c3158a469a7f18743108a449a7b29cc52a861914c934ee16082f89a7329bc2fa8a609a6f15242a984ea9a6b08cc5cc4d338ac2157456d4d3180fe0f2c1744d2f9a5e264c19c89729a5f0c94191896e9a5b278437789dc9a570ce400981fa9a5329cc2fa8a649a4f12843514d25850a0a240cf4d238466337c36f4d2199be1b7268fc5530989347653585f514b9344664a8d109a370fac1fb89d0992b1ea46868c949a2b345468cca910dde29fa68bcd0d13c6309c4f04d159522343c53f4d1395e61bbc3464d1193d62ed44e74d0f8cee1a3267cccf915161bbc53c4d0d87ee1ea2685c9f913be0b041fb83729a1300e43ad4d078aaa1d6c32dc0390cb9195e32d803b0cad34163b987750db9340e0a980b09a03126c2724cfb99f6264c18e896e99f70ccc18d897299f31ba437c8a7696d726ac4ff89c9128229ea4b1c97f012627624acc5f5148d254e056830892a326fc2fa89bc929301f407149138012244a4a0c39d0df224a449ecb8f0f3524de36e88f90e6923d60cd88f4925306b458c491380ee244617582e904be0732487c2bb064e06b416b490d87ca0c6c21d49038b9223f6356879491f31b7412c86e291ef0594199844291eb09540e548f1857233ea46ec40516d5229e13e8cf8804f229c0134007914e001a01bc903006d1fe648187f891af240c46e48d39206234a40bc929102d1fee49487fa8fef24a43fb48239282208a3fac9410fe9223e4a0888e90ab250442a4835928220d2417c941105d203e4a0880e8d03254c34048cf92a623f245ac953119d21ae4a9886a90a7254c429482d92a620b2451c951114521a64a8886890b3254442c477f92921dfa234c95908d101364ac804c9167256447b489392b2224a44cc96311e921e64598898908322cc4204829921a23e2412c90d11e1150e49b85428eff24f43bf4681921e1a02411c9110d01206e48986808a87235c2a14469916a11a2165c87905950136414804c806f209401b4817904600da013c81b004d205640a80268ff7205c01340078ff6001a3fcc7f9000d1fde3fb80068feb1fd400340b9862e02e2641c349190532e612a8cb899ff0d5c4824ca786a6329a639c52118e533f6357879499f71df416181b10d1d33e612982b299ef0594194843c99eb00b41f04cf38032039a678c56b09c933be4b087a699db141436e4ceb8a0a155a66ac31715dd255e4ab878692430064074487f929221fa40fc9591241204e3058743006e207c4a9881319aa1bdc37a802699d312743524ce78e2e1b74290869c92af255c4a24ce580ba030a671c74d19c31d2c01f4cdf8e221c4c0174cdd8dca1da266dc22b0709207640e803699b3096411b4cd78ab219aa66ac79b075e0eb4304802699a709ec13c82f899a30ffc667c6270f51333603283af05b132d61478cb49997046c16c4819804e240c40c4cc98c56168a663c6e50d453316374879a998717d45194ca199421d9a5d4cba9006d330640687f18fe2001a45ec90311791fce14f80270fe621d245dc941117532fe136826b05f132f611883849173254c45c48ed929223b42d24cbb8dce28ea65cc19b039d32de00c80de996b056422c4cb3833a0e12658cb25185532be5de879a92af25644ab879a995b17543ca4cab8ae219d2564cac9006d32a61198384994f071c48241818286047c0c045bd8d7216f2652c6b90f29328e3b48ca18f362d544984c9f893a1a725ccc38d070a048c570472f8e2a1b7a391c72317311cb6396802d0e5d327601b881d10e5326e34786930cf2122a64cc2c107ee0dd264bcac30f4e32561f589d0885300ac0148730884f10a401c842699270ffc648c6350f51323e30f866b191b14c42d14c8b889e111c1834c89805600b41eb4c8782aa10aa642c2eb05ce04a40414c83881e029c1844c81858231fe1f282f89277256449d877e98fb06ec34f46538caa194a63dc421007d31e615d82b9139d24fe49f877e98ef104c01f4c758bde11d42854af38cee2a0240ec951103924fe579893e98e711b4285492792a2249a638c0370136208c494883698df0aec16b4c6d8dfa1a3a635c29d0edd0b8e17186a091c7252447149199292246241dc949107531a64ad88c992922322633c95b1116) (ReplayFast.packedGroup 6 0x18944cf8a3314c20b547054ccb9b9226943d483eb07f20fec3d28d47065a332c5208a3f140e239471c87d5128a28f46c5891716fa1cfc5f68ab915b2144428e851b168e39fc6e58a369cff1c543cf4ccb8c0e180c542881b80ce0cb43d483f907f61e9415d88e51c72251459e8b7d05b606b40d18e7f10321d0c40d439b8736332a740c1671a6619aa6e4c9a51d023722709c51d15b137263108e131b913a1e43582249c2718846fd86251c1738e46df8e751c150b5631286271cfe0fe416a4e0b865e35b44a28b7d1c26382a742c1a305b53a0e38a86a29d033a0451c4bed85760e6c5f64e819d023a0a5c1c2bb17053a0e54282d580ce0cb415d88e5128a2df416a82da9d03189c31283f91cfe18846fd4e7f9c7237fa6a3ca391a8e2a1273ec3791c23087436f4d478f520fac1fc83fb1c7239f46b6894d1216351a705c32f1c22382a73ec32f0f0e2bec6ed4e39865e38e273dc39f0f3609141b94e79826e326273bc7411ae539d61fd83f9157136061608d809ce70fac7374e7186e60ddc16480f49cdf0e5c736c165087939ae29f8d589cd3224c7304e4194c22d5c58f8b731c81330e3028cc2826f04dc02480f49ccf04f409980c69ccb050430f8ab89cc704e471d4e61808a0de449d82731c8d397e15d839d0f36147459588ff0222046c1ba82d910fe2252431c2bb073a1e6c28e886311fe045c08d8ccd1072032247fc6110ff623fa431c1a91b3a092c43181fa9cbb046c72dcb1f05b1396628e8611120238e40134e05857625144a18b7d11262cc463783730f4e093c7024e53881a00fa728c5e105760e74728895b12aa21fc4488b3105b20dd43d480450c4e03d4423882f1ca601b2728c5e105760e743cd8609165639443d4896712ca25ac41d887f1126242c63782d906ea0dcc56c8be50ff6068c0228e3b11b621a44188031006604dc097806d044a1ba433580c70026159a72bcbe51086395671e80f5026e1692729c6250c4e0aec1ce8e5112b6255443f889116620b641ba83730f4e01745b64e518c4a189c15d839d0f3618245958ad910322ae44918e510f4e259c4b2887f112638ec1ba4e5185760e743a282750e820dcc383889510fe24a2595c2bb165535966b2806c9c9728fc1978d138f0a0aec1ce894512862df44498b310c160dd43d486090c4e38ea409c6c51a25027e1f583f907f60aec1ce8e4b0f0e25144a1894d16aa2df44498b31107e182c3cd8c6f05b21824127805d013e2b643fd8be510321e9455c884910d2248c409873f01ea1c1c1bc81a70449392e1ce8787128a250c4a68b5516fa2cc4485860b0f3631bc304824f1c95393e02185a49c972b647258ab89c9b06a416e4e4b8c4a2dfc3048e499aa619aa723c6c9044933962c08a38813f0fe41fb83fb057618943108665102e2ae4424883715b209141bc80f5013e33926d0cda112b639165bc8787150936866d08b790f0e390e2c08a3e9b4317847208885129e3682720c967112a182430583f907f60aec1ce8c6f1b3a38ec0d18ad910320de455c88710c4a089440987a49c7f31bc6ce81a315a538f602485a49c770aec6ce82d90ff6011442480f49c732c7c6de4e37903221c41124e358576256c4aa887f0efe22441ba8373032e1b2c1128021035203d403182dc9c670aec1ce8e3116de259c4b2887f1126376c6ce83750c1a38b44218be49c630aec1ce8817103a2124718879b0c1a183c5f28b2b9b3a0914595887a9c630aec4ad895510fe224471683749c5f1b2c1124e2d8576376c16c806301e92d963198b649c5714fc2d14e299ab21692713c32f05760e744a2894316aa2df4449879b1b7a31bc6ed82d90a3a068c0318be5102a1fd449c884310d219f407a8e25844a0de2711c677138938864e28739138d387e45a8ab89c3b19ec33c87f09c3718842d24e1994da1ce4535409f8092027a70bc4770d4138560ce82349ab30fec6ac4e1385aa2f9a708c787128a2df46ce8ddb129a242c4a18b3105aa0fec1fc8d4697070e445c14e0f94360f944f44e0d95961ea26d6c7830cee36b26fcc4870b2d351e6fc81671a8d382e3c3894516fa36744a18b311296200c3d387a90c4e18947038dfe9c130bec4f24e0784de09e40fb4e0584ea2b6a40dc93b0b2e118440d42d58f0e250c59887a90c4a189c3d3894516fa376c4498b3d0352068c0d682bb0c0636fc40c8ab912761d1413a881b08c20dcc16a85969c07118449d4e0181d60dd26ffcdbf157137f65bc88949aaf0bec6698d57013937ee2c38a509bf336fc4264df79bc608926fac587149537ce2438692963703d458d82249be3161c5274def8f5237b61f58a109bd729e439c8a769bd319dc5264de78b0e2822437c847109221bc1128de58fea378e33e877e9707019c67b8b8305b1378611486de9bbf0e446eec15f0879376e15d839b1bb301a416c4dd7802607e26eac84510d608941bc804501e9374e4358ab89ba31c643514dcf8026134a6b8c6770e8a35c26e6c1ad163e31ba6e5c1ad0d2537262c38a3096db09d45b64dc19b820dd26e3c67909e937163a287a69b871ce45614dc190f225b26dfc6070c062b626dec32f1b3b0aec6ce483d919620f26ddc0ab06920c226dcc19b0d4536de05580e29b6b0fac19a8b688e131c246d9c027124936c66a287849b5f1e145998d0c9b5b24ec4a24dab8d66))) (q (ReplayFast.packedGroup 6 0x28f458f832f073a0aec16c8ead00b626240be8db71b5e278a6dbc3491b6d2da6197839d05762da451e8d6d128a250c5be8baf16620b6475685a51c9e168c3d48d0d1cd61e925b4c32f1d822da4197839d1b9a29e415d82d900b6160452f8eb3178628a2759c32f0f0a25144a18b55175e2cc42d187a5023617fc2598ed09bdb37b44d24bdf86522f7a6f6cded05763af477f87dd0f9e2a5450c83eb07220c9c7594ee187d63b82782c57f14953c0655c8e7518b120f67808ab88907019c1968ddb1b4205ac2af848317b220f46e7482780ce37e231bc8270c6d3c0e33e8aba9e03387449c4eff9dfe2a0c5088eeb864e3baa77fcded0fba3af2629c1ad18a53bf63738a809df7309c5404ded9bda2692322c8d90ac919063228641007d3be65fb8b97184d3ace7598ee09def0fe477ac7410f4d2d6e3948b5a9de7121c5fb4ef1865a0c544c58c3713c93bb670e893a986f05f42dd8c369dcb1ce43d34ee38aca009c46f4edf89121bec6e54e51865e2d226f6c2bb1d7a3b7c7738eed1ca237b450b83eb1dc537b63c2894f100e37b47724eef82763a1a728cee705762a4c50a83eb07221e144a2894316fa224c5988d9d17ce0b641ba837316de1e9c0d1813b008a09d401b8ab90fe221c47284eed9dce3ba45088eeb87d63b846c387a89dd32a4c6da8a149dcf0cbc1938a169dcb3b845084ee39b4a0e44759c8ad115622a443f88931662367463783751d660dca770c3911b45369650b83911b493b7e3eb8a869dbb017470e4edb866639ca62cc7410526316276cc7011daf0a643b74ed5873e3b4e380879a9da30fe41fd87fd1ade24b41cf87471d9f1bdc3cd4c5998b21e9a766c09b0b493b2e199816508813b26236852109493b1e45c8ad90356326a75ecebd13853b161f58e6c9d8719f43fa4ec195f635b275fc4b10b450276021809c9d7b027c5444e959d2a05a2723c1971c8d3aee43f82d89d5718343078eab1add3ae62b2876a9c530aec1ce8ead07ee18343078d6f1c0a018c7144eb78baa23f2665c81910e20e7415d8cca9c5b0e7443d88851662257c3d2879b0e7e18343078e2c9d6b0fe41fd8e751ade3a646ea409f813e29a2257c3f907f60e7415d832d1b42333458c82d91cea23fc40a81a300ba156c3fa84af0a853ace5b787a7034604ec13a8e8795721ce47434ea9853e1dba04fc09f1d52398a758c95516621e9c71ac2bb12aa22441b98275006e205c43888491c693abe34f86a30d5a128a6f3cde714153ab61968bde9cc7181451c4ccb9632398c6654eab85321c043b44ea9813e3a9e2c08e378bea296a6b1c7a907f634346b18d590b5138b63808d6e9be31d0471b4ccb86f2068c1124b838b9a2612437c3291705027e4d2809f199621bc5434c4981121692437c2bb0fa21f344378c4914220fac1c88327053a10ec45688ab115221fc4498b3105b231bc6ce83750f521e9c5b7810d034604ec30e87410e72375455c4c49947a17c452f486f8bc237c44b3896512da224c403886f1d4a28422e0c0ab0b823122437c87f057628f450a83eb07220c9c6ef843b05b231bc1ba83731b3a0a4402281a310de38b26f8c5e1057637c46f7862714220fac1c88327053a1e9c21d87410e7222b4455887f1126367416c8c6f06ea0dcc022810d03462c6a6f8ca1507d62e246f84e8b8ac61db2665c58119962a1a6d0c32d17da367456c4ccb8b26027c3e887cd1b42332c4b3896512da21fc4038e8b1a263a961f58d8587223612745c893057628541f58391064e10f421d82d918de0dd41b98d9d02c60a4402281a300da20ac43487ed1ca336a41124ccb9ca20fac66587a89ca3344c04f4e4d87d61ea26d0c09f0fa236844b688071d4228426d0c32d0f9a1f446d082bb0f521e9c5b7861d0c4e282c52f83911d423a2c3a088ad102e21fc4248bed05b2017407a4e4b808a0dea720cbfd0ed1381615d83991c9936861f58d138fa2284204fca8514d2027c16ac32f1349027e5a282d51a26027c2fa899e813f178404f87a916de189c3c2860b073a25145aa879b0c123812689c2d50c0a344c6d085f51c95368666186051b41344e16a8ea50c3a39447208d129ca3182c2c98da11ca13a962c987a91b4217d47204ea390d208922a1cad917ca2ae43f6873f09e2150a750c3eb1d3f0e4467b4e9d8ac6045c33542d585aa3a6e5658a8485ab0b545344e998abe1bac3b34e97843a0dca749c38f17f90b5616a8a849b7b13d42f34d8b9166179a16ac2d5150d297600984ce85ab269416a8d8b065e29746de8d8b1d25059e0b38e95902e213a748c5170cd529763d483eb14ba3a42749c7a907d63a466be8a8294bb0cbc472894516fa2fb448b8e390f4a1ea43ae8c270e7e1fa42c08a5c9d1f07941834a5d9cea2b642f9851b0a22147452e8dcb168e39fc52c4e8d968e39fa740c12100a202026dec785128a25345be890b1b7a1e9439f87a907d60fe41fd88170736213c7404e8b85760e4467b8375112622aa744c58114b5382e5a3879e9b932b1c3cf4d8b9a8e0b521cdc2bb0735351e2c08ccb8afe34f25b6c57f149d0b5616a8a6890370aec16c837506e6018c09d8b6c85ab332c16a881b133e17c44cd481b8f520fac3d28d47065a206c5208a3f1466281c47287d51c72251451e8b7d0e7e2fb473a85f315b1206e2f88a610c0e180c40d42d58c3a) (q (ReplayFast.packedGroup 6 0xcb44c5817d073a1e6c76a86ff0cea1564721860f15b23c02463c681095e0e7415d88c70c5e18c443c895b12aa21fc4488b31163236741b98ef70f4e068c74348798c6218bc1ce82bb1daa17942ff860106ea2b6443c8ab912da3bda463c4af0a86298446389551052390a463c4af0a860e7415d86610f36397c37f860f105222a443d8da505b23ab402d898b02fa225c09d8635027e0dd452888951b6e222c7044897873a0aec7198e3b1b823bda414c39d0576224459883751dee2dbc09d8e308d0312bc2a183e307ee27944148311065a262c6cf8a510c5612bc2a1868112ba24d43d18a610b0e29443198eab1c85221637c8766905312bc2a18829110a257c340ced5112e29843178680912f390c71486331bf520a62a183eb142e0fdc4f2839d05762c6416c81a300b620a44aa88970c5629442bf8a3f1d5a2c8244bc89105760b6402d8d9d07d6285c1fb89e507f20fec5308581147e3ab46ed8063131605f46db8a510c6639d449c8dd50cfa1fc2414cd9d073a1e6c1cd86ff1ade18bc3198dfb14c1150e1ce82bb065e1e144a2894316aa2df44498b310f363b5416b8ef707361bfc37481a30a860dcc6f887a68a870e6c15d839d17ca332c43485e51c4912be1ce82bb0cc22a4c1978dcd1ada38e44a2894316aa2df44498b310f360e6c28e881912461c1c25784d186e61b1c3d344af928a2d541ce879b0a3a2df4197839b07f60fe46b7862f1c4e39620f9cded073a0aec75e8661095e07cc5b48d6309a21ea44b3896510ca21fc5d88b5511261e6c76a837306ea1bfc374811115b22f94419884318b20cb418a898b0b76294444b8e5489a3358c268832d131617442dd85c71456294451f854312ce25945d88b550b4612cc72245439c5a0fdc3d2873f1c0a3914031895b1ab223b2268cd63073a0aec4148b1905b2068c2a185c30b62171c5158a511316004c634873f0ab612cc3d288c709a131a61fc83fb1cea11e623c88208a870e7415d8a3f0a863ab452885bb131511e61ce85c30b8e28ac4c5805d1b421fd437f855f08f21e6c6348dce9ac70e7419787851c7220a44a2894316aa2cc43cd87a90f4a3bdc1cd86ff07f61cfc56d4b69873a2a4c1978dcd1ada38e44a2894316aa2df4598879b0f521e941cd851d1ade20643a189230e0d12be7738ee91dd620a450b878512862cc43d484af0f492c864c5817d1b6d07ce6f6839d05763af43308b6903e6358c3d4896712ca219443f8b5511261e6c76a837306ea1b9437f86f90dd23164197832d062a294453d898b13ca3bc40be801f1b6e161c02d8a6105ba17ec0d08b21147d316608882bb073a2c6416c81a315b22f943fd88db10d220c41128031006a0a4c62c82711c7615940fc85fb00263b026b1c3e307ee358c188832f065a29444f28d9f1315398625f800e9ac70fe41ce88291b3a358c4b3896516f22d5444987850f3629441cd86ff0dd2332c2fd857f147d358e41487a5150a12be39f8d9d073a1e144a28b550f360e6c37f8d6e83e73af46f68b69073a0aec257832f065a262c0be81f30f52259c4b28b5511261e6c76a837306ea1b9437f86e9043a04445f28a8d10d21b7c37085510efe065c11282670eb5225e5d880ef01e21dfc04d81970b5211943f641f3895e0cbc0f9887b110a38b4598895f0f4a3b5439f8681106f390c53041f387f20fec257832f065a262c18a8311073a0aec44b8a3f1ac6259c4b2896917622d5444989350f363b54722860f0c1a1ba439f87fb1032212441b88711cae17ec0f982dc9caf018c76641f38576068c0f982250eda0de429881370b51358e15d87a50e7e381402d806301d2356400f84c71c8a256c5d8877f0b5211946b14e459daa38a2702ce051c53183c3068d6e912f12bc197832d13160c441ce82bb0b261604530889712ca25a45aa8893126a1e6c76a85ff0c021b9437c868117ca1fec53d873f10d220c471482dd00da00047304e29834207cc351876d093e156c51548978f4a1cfc44b805b01c602242d288eb16aa250676a8680912f3814340c5ff0c0235ba257c39d057620a46ce84af0a861ea44b3896517622de4449878506ea28fc307860d0bf6395a2a1c8970a86259c5bc86808a872c640d18d9d1282150c340c7850bf628fa2a1c7a50e7e39d44358c2707f20fec15d839d05b225144a58b5512761e6c3408465073617fc3af8e690a85225e1fc8d9d073a225c4b3896516f22d5444987850f3628fc307860d0dd2332a474c8e90f09225e3d2873f184e0fe41fd8b190346367473a889711d625143c28e29147d2dae43c895e912f0aec1ce82d911260e6c6ea4829873a0aec43d888511222cc44af894f0f521e94613879b1daa1e1439b873f151a1b9437f8d6f022239f2257c6610b0212bc3d48e4512cd12be15d839d05b2016c58c81a31b3a164c1b6882912ce25944b48b7916aa1e143cd8b6b14c20e6c2ff859f17ca1fec24f8869106228ac73484af00d920a61fc8b190346367415d839d05b2164c4a087a5184e1cfc7598e6b1cea20b443582251d820de444a88970efe20a434084670bcd3b0607880ed00d939ae58c81a31b3a0aec1ce82d9073639aa759c7a50e7e309c58c81a31b3a0aec1ce82d9199a39ac15d8ccd0e7e0fe41fd8d9d0bfe2b6a735c3f907f629843c28e75128a224c6ea4b6995260cbc5b48a4f0afe) (ReplayFast.packedGroup 6 0x1ea27aac7730f6d3d4e1a480ab17193d4614381e69e9f0a741d38ca29e9b10ec3cd8f4b96aa22aa7a4cbc912653d1e0ba867484d709dc13541938326062416b426b84d610ea2b4c2c5127514c629885688ecb1d942214f4587860bb2745c29d1d15366e1d18d9a97eb12d45fa81da9e870e8c16b8f41848e10ea79fc23107193cf642a81b29e770a0436f4f3990ba076a79bc28b08593cd6118841d07193cce1d383f105720c4c4b3896d10fe222c40382d705f207c4798c3a708753cbe15c831307de026417d4dd9874a3762796c78716ee10f2795c6330966168a5f4c31307ca2fa2794c7a916de18da411c3a710453c9e30c8c2a9e4b1d0c40e4f2396fe1592790c8b71016005c033848a8a7714ec2f3413f87fe0bec09f87a89e3f1c0c28d8dca9da70eb47694ea98a2e3aa278ec3ff011e0bea78dcc2d0b4d3c661d98f178ff6227a78ac81b11fd1116175844505d93c4e22f84f29e2302642d24f0f8ff6227c1d84f0d877a0e12785c3b70709377e1f48dde999f0fec6674f098662208a5c9c73f17253c1e39f86330f593c0608e8eff822e10f2778ce9308753bbe39f86250f493bae14a8cd30ed1087e319821e9dd3078c206830c9dcf1ffc3cd4ee39bf6198c6134ee1835e0e8c16b4ed187fa334c3d34ecd84621b7a763c3f105f13ad634485969d67165416d4eb1865e06b433b8c1a9d5b06b460d4eab8112056406f4e8782ca10f44568b79181d39f633c867b0fd939ae14e81f69cd319e433d8ad29cbf056472cc78d0ce924f649e82d8921b0a744864e55835a0a746b188ad0875391607480e5028a060a721c48909022b4a0a4c149030538ee0d78c149c731c6438b802e9c6b0d74719c07d05d138c62398547098938b61e983d5005d38a64ad879a91cf019c47385969c4f11ac2624e2592762222704c2fb15d72bac4444e05870e095c1c64dfb8ece37de59787849be30e1c1c5828319b137b60e3869e9bcf0e9c19381ad1ac5319e1f882b918ce2afa6dbc6f9053a25944b48b55126a36dc3b74de58cee1ce43468de39852375648b89309b9b159476388da9b830bec46383ef103936de37c879b07520eac1cb8da50a2e00cc29785310a6a14cc47f8be51852210c4998931176222cc2f380f3009216a26d2c79b07560ea46d0c5171dc5358e48c887f1ab31a3c665c77d05ad31a63d58961185131661a28b1d060e013c20c80b098a3106c1c24bd98a26122a5d9c1c7171f1c6438b82e705d604a40174b6d8cf60af43bf4ad1834e2b425b4c3ad16971c143cd4b2b8cf60af449d4b21868a0c1a57dc355120923ce0a08ab8918f0bec13b82fc912f12c42d3487980ba0afc16c486387d6284441487df1d79212e31787a4908336a471f483983ba0a840fb482982d62692411c06711ca2bec16c447983160904112421f8e7e12cc5d941f3896e169a0d1c18f036505ae6f68ebd02d611e40f9821f03451a065a589548347068c19384ae8b63044447f41a3834616c44548ee1095d16c62fd88288907068462841a3873a0aec33084830b62256c4aa887f11222cc458c8d9d06e60dd477b87a703463bba2d8c8791cbd120e3178b6f177a397a10fc47903e6087c2d8895d126a1e8c2fd84831d5516c672285fb090718cc3ee83eb1bcd087e23c83eb043e16042d8862b090516c63ee8a0a843f1f7450341f388f2087c2d881f3073a0aec411895b12aa21fc4488b3116320b646ce837306ea1e9c5b781a300c61a02411c39d05761e6c306860f1656206456c892310461c1c494887b11222cc41b983750f4e2dbc09d82751571208e15d84d110fe378c16c80631c7d134644a896709a116c60f9839d057619842d8895b12aa21fc4488b3116320b646ce837306ea1e9c5b781a3008a1a0609d8275104200dc3fa88711bed16c651e8e5f0c562db22a1c84111e511e623c8eeb095f1f7450844838afe1f745044479873a0aec10f87a912ce25945aa88930f3639ec1ba847903e70c9c0f944798222147440c8923102a21fc1ce82bb12522c6416c8707034601146f2421f87d607ce3ee8a1482d737b41ce8ebd03e612bc2a1868102d6120c23c832d131616ec2e38a51147e18d43198eb1073a0aec3cd8ed50c1e183437c86e90ff6205456c884915723bdc4b389650efe224c1b98375043e03d400188228907150c0b5839d057618ac43c8a5112b616ec2d8887f13163ab451f44798a8605ac1ce82bb0906256c4aa887f11222cc44148b1905b20dd477b8b6f147e068c09d84791571120e2a1816b073a0aec3308e5f0c1e1834414887b1d5a225c4c586350b7629420b5c7a3090605ac196898b0b76171c5288a3f0c6639144ae89351d55120e1f583f907f61984317862b1cea2074528884b0b6e16ec2d88a2b131628fc2418b8f1c8905ae3d1839d057605ac4ad895d12aa21fc49a889116320b646ce81a3107228fc7568ddb131617442dd8a2b14a218cc75a48398b6231a43198a5082d70fac1fd839d057619843cd8ed50dfe218c722860f0c661fec528884f0b6e16ec0b58a2b1316019c756883917b1218e3308a3f0b86171c515898b0026218a340c4af0a86185c34088c706220cb418a8ee713162794590862b14a23bc46cf80ab003e103c20685af098200fa590c4af0a86185c1ce8a610b0e294431a86331642255459887a71c6a390a590ca611dce)))) (q (q (ReplayFast.packedGroup 6 0xbb2583c67717f21bbc58350c98f4e2dbc5ee4fdf84a23f7a7a0c24d1e81075618d82c303aa3b1a863c89319314316113838499c31b74370828519c1430e5318f5b153943062c18585217f0bac0dc800ea17b049c7194fd78cee3f5a85dc26105d942e6328803ea16f1fc456c82bd1b3537b60e38ded0d4214a47db50b5952e0fc450a50b3863e3a8c3c24e739ce63d2c7f650b180f20d5417450af958e1b7a856c1c705d542ae20e8385050a1eda854c3f10f59429e37086dd050a08d2852c261005d428e00580b0a10b052c84250a1824a05fa266c4870999017e02f8e1ca13f03f41c5509d864a26c284dcb311eb5216642c885098f7108c63d509987520a6c21d509797ca205440e885511e23baa751c94f100e250c567894511262d541cb82c11fda3b5469d837506e6147408886e917ca09ac0c88ea298ef105463b50959d7a26ca849c1e317b52ef662a8bbd1fd9424631d803ea11f3fb45de8e4ca11b0c4c5ff508b93ee06b44ca508986260c9c4c9508793fa1be44fb508580aa0412737c31d07ca39ba841ca39210318145344cc3998628d42fd8a56a0ff151428f857aa0fb0c2418587b30846155c5c2507b83c60c1a7b1c06706523d8a83cc34f071a06740f35077843a1b8a575caeb15dd41d6262907389d213ac29284a8a0e3006410d4e3b851200fa451c3a71145218e166886282d707bc0b54de58dce3792414c7a110511d5e3798e3a8eab1d5401e87568ad31df42b448a3875e228a72bc0671cad218e0f788629cab0c9c72a416b8f4205aa414c2cd1051027e3d0809e90470cdc4114c678626319a756c32f1d593f0e33b8fc29b370c9c6cd4d5188c63542774c3471dd12f6622f8bd89c8f09147234e15850238527c5c19b1f15151e274854709d93dde02a8f76a0df072c351506d86a23ada835c94316623032834c3f71a75419e02d82e8a0cb00240e08c84a0c70e9c623c313188d418602e82daa0bf3d243b3505d88ea142282dc41b060d41660558343061502060048080a0af32147f080091ea1415656c88f2927b0e7449e505380ce0c5c16c5051872e2432827c07d209b0d64175504b873a1e6a824c1c706a60b9a823c3f11f4507d66f981f509a541161cb8fed1e962432821c19b039941061e1879e9e2f3c5c1da503f84661b7a17ec09705f940f61c78ee6a07701f41765039874e379c714503783c20c1a81ac3590b9601f44904cc1802a018c660503380120664642503185720bf2817c3a90f3524b633d81890d1d1d264968748a05b19dc3738c1ca057157439f8dfa96970e7c5a5502983423072813c59f204b160c2524cd585723352811c24b04a2110a810c627203f0fd43d4501d80860b6280dc1d1033d40661a880b0a02f1bbc33b8bf90d1e40561c7901383420b9a808c1990399403e19a8784a01b1bf45f248ed91da259a677c73919de30a20e7c21b043206640e7500b8c3a2ed257bc6e515ed40262e38c4ca00f18042ff8ad8a00b002408250038f52400609e85a49fff201c2214ffd86a21e527cec2951f393fee34e86a304161b0a7f2c31d00ce0e9c15c8aeb1fc93fe63a083fd0f4d3fde1d4870112ad3fd603382de9fe709243b74ff1812218d42d24e2b8a8238aa5b2cbaf16622d927f7c1c105d92eb6009833317592f1623b8bc49fdb0e5c3cd4feb81060bb27f4c5330a821d9a7f3c73918a93ad675a8c3e9fcb0fc45774fe3853a110a3b2c7650cd53f86175804f19093f7e125843a8ec31b943b0879f071e10ea7eec30f040a0c227edc78315fa1a427ecc10307153f5e377868e9fab2df41d7811b05bd3f4e2b184870ece37543464fd1927622245774e85857a3a127e7c3fd0e821eb27e6cb3116c50b2e3fb82ca9f9703a4073804f0169389e2758e2709d93f262028fc702422b127e3c33f05d13f161e183849f871b9c3664f519ea20c2a7e0c00b01053efe11986e09f6f0bac17381291f6d3ef61738fbb877e0f040174fb985d60b9c34f86a1025214a47dbc263005d24b63fe892c9f6b18843d285a30a7e12da77ac26d1de93ece1ad835d0035352e2f381390222352a7d8c91910fe332c3484c038e06300a451c39d075a10044518be48ccb19947964faf8f4e2dbc09a826f157115a62b482c30fe93eb601389250e0d3eae3438cca9f531e1457e8bf69f4f01dc03f81069f4b015c6814fa385720c4c17c4fa1860e0c2c0a880b09c6313b471884e8810b014c0424f9f94960bec04989849f3b0a6c56d4f9b88ba168a7ccc52909493e5e31587a49f2b14842844f9384ba0aca7c8c3371d0d3e3e09181049f1b18747064f8b84aa08d27c4c62b18c13e1e18c82b9169923ce29988f29f0b0ba4176835b03993e0e0c881da9f0318d41fa87ac95a312242408ad08a7b169c29e85a495a706ac0d28ad29eff165c0d68f7d09020b6c16f877d057e047434787f504a220527bec1a7057a0b6a7bdc3470619030e04980c29ea33d441844f798c5636d27bbc14b01613dd63158c269ee70e8c0d782de9ee318642d14cd781120c3a5d4ccd709c9100e5d484029edf0b241b94f6d812218b42d24f6b8c621ea2032c3af00ca0b7a79dc1e705123cea7b4c47d0cf21a427b3c28f08753d9631585a49ec705940614f618e6e1b7a7afc2951a653d761fa8ada9eb718ac3d44f598c3216927abc7510c9e1eda09ac133026a) (q (ReplayFast.packedGroup 6 0x2a743c18afd1a292dde8cb8a751fb62a121becb77001a0df435986a7094d0df65bb803d0076003400483e31a321aa434c86ab094600ac8b691710c2e192c31d917520821f543cf8087085a0e3c1be819f060a0c0433891a91536286c539898f1a8a3a1a8c7d18f153945c65bb8d190d52161c3b99170a33f3a6c3d3516d8d52193c3a7858722e134665bb800d08ee12a41ed84a7005600b47df86b7234a45b431d85eb1a3207440cd904107160edc3f24d198c2e00f400483e323461e7c8cf8d18a347185c8cb83e306fa067c0f584050fca41048d191a996ce45ea8d1d1a3139945b60068b7707b61dcc8b651a78f0629ea8d2c64f0e9e45b28d0ca85134a468453a51a3953626bc53f91a1835a3f6a68cd197150e34643d4896712322de43c18a8d102629ea68cca9b135e29fc68c8ead1399467e01e803b05ce0bb40418afb068610b25bbc58116ed46761ad90eca3370d6c1735189a2ca2a228c0d181149145965348621149536ae54b8a4f0c4229b25bbd16516ee003400483e31b561ab435784a32312007c01585210c9618ec7df91750fa241040a480870f1a1e3c0748a83232b2a245088a69149626945408985181a361c8774e5583d6067a6d5d16516ee00341f1847709520f6c25385251f7e137426f84d50d721d548c5864b0c76465c8ca91990fa241043cf838f1b5637965418a75142226946f28a809b57129c54b89af14fe36ac4e68e551435466654a8a9d14a62a3c53e8a710dce1a345cb8c0ca32b465c30b9194a32f2bcc53a519599f20f8c8c9d18f0f52259c8c8c91922d71a3453a51658b022ddc1f191650c96153c31d8fbf230a41aa8b2cb7707c645ac2c3918909ba135426d918b0a0a4594835d191152a2a7454c8a53151e29c48358782a32345cc8c6878312862cc48c78b8914d1463e53986051485463651f860514dd462e7df87550aad46262c38b77001a128c8b885211f7e1d528b2c675089a45928c3ca510c4229ba8c2c79f077a1fa28c1c1e1033d46063108a66a2ff1814533517d95e2252c8bdc783150945e617382ed06b2020a8bbc6771fb545765248a4f17ee29325bbc03d001a106c327916b16ee457435686990d5e07ac2c0819f09460e0c29085eea2bb1604006864f22d612a41ed84a70a4a45b426e915d22eb420c5435173948e1814518516ba2d613e4867516b8bde0dfc3cf4b778b0245ac34c864f0816106c01e83e30f661fac2c3917109ba136c358849d0cea07ac0ac819f06fa089c017812502f20bb45bb8a87150a35143c2894d129e20fc403912f140e28244bb89d100ce030a5bbc9b1136a25c44e489c713220c8c14e844116ee30ba8b8c00d0946148429284c30aad45be44489450f0627944c58cd514a1459e8b389c8a2d7193c00687b322d645b62c084a9094e149426a8556a2d716041ed5169952a28645478a7d06563ea28b3c9b1138e27144e08aa11f51459627c800d22c7160425486ad219e1f8a8b0c3c7005d457e31f81470ce945761458b050cea051c3d9803f0eaa14147df44d989b21494251515b8a2e23fa690c02f09fe34828acc6df0e22337c84fcfbb213d455e0a8814b07194556143842ca2a7052c02a80b4a2a32a1c8a7c5fb14b50f7e015802d07bd45360748cfd003d36ae3728a7f07b612a436e8525152213ac3738daaa20b00bc58a910496af0cac5ab8ac0a29700e401d8758a2931aac6f65147859224e28a2c1bb161d37de19a829d1bed450e0e182ee9bef37dc6024d6781da359a8a0c3351b45192621186490f6d44fe3748f4ea27b029c1b54de398a61b9c6f14b6b96d60dd289dc101007d44e61ce8cc4a26f078c1875135884600fa899c1e3061944c61528210a25f0e9c21e512d869a007c070512b82ca29ca894c405070d2c162aa815516090a5e7a0829703f5449e10e8ade9ca7103c729512590aa2052891c507214d448614e8ca2a23f049c0bf511d872a34ca88dc45b09e92dd65ba90ee8a63133c29884d2a233086410b825b0565445e3a887b6a22b0d0483d511380560494888c5790ce9443e642808300520732886c1c105d5442e21083068ce3007c07280df0ce2175a42cc41b0f6d09c60c4827104822162884c25907093c963a28f24a20f0d245c64f1b9e361e0a882c07905d141662e890590156367c6418bc7170907c61d3826b08760b5c7a181f110b3076c42c81b29c270e9c456895b12ce3cc421e8abf04963ebc08b8e1291f31b8c47c8e14a207163c0074cdb878a336a880c6b90b920d3c3ca50ff86823eda87ed0fd12ee0c7c4b950fd866e0c944e850fb930e0cdc50950f99f42078400750f7871e0e445c589f8a1eb067c17390f384ae08e2878c1bb0d4143be14e8ecaa1db06e4173500783821a8a4a0c94512862d54598900712821cfc425500792862cc477b894516aa3b543d48b6f0c62401c55c50eb80361392859c3e5216543a6117803ea1cf0f8c1f289d7060e0d041a1899d12fa0a743de88f7148d2c7e1958b1f17cd43960de83d305d9438e1f587851bfa0dca870c1e10d85349e87083d307aa349a870d0d721bf2d6c3cf50dd8c9200fa86dc74515b543661c5814d020d435e03f82eca1ab1d643db50d387760ee401750d18d461284867c79f219b0f1c1e2802e9a4f00bc5ad8d269a1300ec68450cb961a1b7c57182630a461cd2622c2e7188a) (ReplayFast.packedGroup 6 0x2c54041835505cd489615d8f08a4470d04175522193e2024c4ba521f962a0b9a90ec19f001d486e4f78a43105226e290cc557007d2dd619b8b74a42f26ac54989c9227e285a90ac34305d5484e1ce8397136948466a28cfb142d483e249800ea41b3eec176520b93c626a450a8f33138d4826359875aa40f47f4251802d214d07c60c981f0a40b2a143c1894516f22d5454489c315022a1c4fc82bb073a13448255203a3de2a22900c6051476331451e51c593fe2a6c8e289aaa3ff23845204e219c4227328fec52108da128a8fdd1bb067e14841758ba30bdd44e65018a91152e44e44e64c7998f2270a8fcca01153a20a44e551f793e220a44dd51f595221ba454b51f393e230ac4ba51f195122a143c2894516f2224c50889c3186a384c5004c35857630d28f7c9c3105227e28f6cebd140547ae01e8424a3d311b4007508ba11626ca8f3c9fb13ee27c44fa89fd0c423be28f2c04f001d478e8e88a84a3c301dc00740ad815a003a56fcadf1c99477e02a80b0a3bb252c4ae87831fda285a758cebd13f627dc50089ff132a26cc3778eb0a3b73fb44fc51d986b20ba28ebc103001d2aae55589e50626285a555caa115554706503831f13a946b68e091bf0f52259c5bc87852359466653e8a8f0cee4662264cbd10f52259c48c8b790f0629ec54684c915252f4654d8bd123ab29fc5488bf7152d0df61be8ae69db72a6c76d89cc974701445d151b3a32e33e68c68783128a245c67c518da31a2a6267cd1d519f246ca8eaca7d151e132454a51d399f21e6a8e8cacb1d0d46fe68a8a9c8957136c29284aaa327185c706516f805600b41ee446b89aa11ac2534edb94fe2a4454b89e906323ea256fcd871db5105667c916f14f90df62c0837d001a105456f869915fe43cc01f810102aa17bc63984ff0466128c36f86a90eb543ce143901b845a067a56fc41506fa00341f1847709520f6c253802d1f7e43cc0aa803f170a08b420e8adf0d721acc8c990412035464e30b9197151229d43d4896712321a3467c916f951e1b9c54a4adf82aa00fc1168b8515bd2dde87e878495bf3efc56f8b76a2bf0c4417350f39f7e17bc0808383007e2e14203841d033e06845bb86b90d661ed66f28a88882b0df48c984db09aa137c26e84770f6a1a64358849d0d5a1aa48798c73239e00fc8af8155239e00fc0a6814702a20f8c2d784150eb61b7c114802f22de109c705918f1d0e259c4718b79237e3af46a089fea37f2c54173812b0622016c3c58597147d45be20787e8882b473c01f814702a20f8c63d841503d6067c114802f0fd61e7c7168129138603848b78b3d237e28fc5f5898aa39f0a2c14186dea38b05ac4e447b586fa464c006847709520f6c897802b21e60684004803f020a0a2c2f786dd0c2e1ed42c3865d238a1acc3ee84270f9e465c1f1840d15121ea44b3896512322d5434889f714ee29f45078a79072e33128e6c691122a2cc477d918ea38b06845bb51c1922a2bc4598894b0f521e1454d47b5801204143da85eea327003425384a30d321484879d0f3225f05540a685eea1e700fc5c28283033d428604f8a01132a27dc8d189fa97470484082444d8d5646a21bec58106f90f7e15d8ba286fb0df401e803b001a0f8c23b91930d320f7c27c85050a8a153c75784a309ba137c35886a9214210ac2c38e0b20d6113433a50a187c6470433a87bd0f96056421290f3214247145438a851a8a1e0c4a2894f16aa201c8e689eb225e26ca8e6d1cd142644e44da51cd872e3cb28e5c9a513f228446c289c2a38b27f454a8a15072e4712850c2e705da0d0c85050f3884a43cc093819f02fe0c1418080e52393016c8e3ca3911c22a128e2ca931352285419a8f2ca38300241f191750f3e38b43df842521e6067c18283012386470451f91bfa37e36c28e1c0e501ce049404351c1a37e36c44ff8a1714de262c43789c8a37f253c8dec807236f29a44fc8a1113863a7c4c251a593fa28544e38a6d10de2622325ca3d138e2fac4c443dfa3261a641be803d007600340048477234a10bc215864b1d5e0d2c01581050bde185c31d87d10d5e0f7c17391a99d7a27e21efc3e307be443402d8a890f52259c47185971471192e1be9193007600f48d2842f08561a641f191a9236e192c31d85550dba46d424e8e0b20d546ee58a91b9867e0b9a8dac00d094643848da51b78076003400485ef020a00ac091811f0946137426d86750f3e45d28dac19f005a08e28d4c03b06fa00f48d2842b2326003400483e30d521f54251802b020a17bc30b863b235146968c9869906fa00f401d800d00120f8c32791b1020a00ac01481210246047c3cf8eaf09460bb426e84df09aa136c35886a90cea155c3a88239033e07ac18283010822039c8418a99152a29c44d68a19131a35145ba519386fa00f401d800d00120f8c23b84a907b6129c0158105236210ac8d286b30bde185c325863b0aaa1b748cb87d1233233e48c951b38d1a45fe8bf8a36a34b0df401e803b07b6002400684a9005604148d8842b07c646942f7864b0c76155436e906b088e1e7a8d8c64f0bdd46961ed803d00760f8c8d2842b0bde185c31d87d5235346a48c7437d8b020df28d7d1970d22204c4e281ad134d46b65468a7b10262a628d5c3551c65468e3778eaca2e3250c8b6cb311d0f45943d44d199536))) (q (ReplayFast.packedGroup 6 0xc0c34c868306fa11dc75180390ca24a3c86a86c50b02161c2c787b7001e49fc3e58d1909ba136c358849d0cea0ad436d815902de05140cf802f03d608f41328309071e0c446d98a99152a26b450c8783053a3ffc4a74db3950a1e0c4a7880712ae14746d9929b94223f8c4d2529986f20dd413982249b6728f43838edb1b654a5e4ce8a4f1fc6282268cc3030d320df425186c323fa00ac8b786e10bde45e410e80eb23ba346293fc03906061a6423b87eb24fe1ac424e86db033e07ac94b918c8db71b6c11485ef01f200ba94bc783128a2cf48dd8c8324e21e0c4a28b3d2522398c51a929597d6260293fc3030d320df423b84a30d8647f401586e10bde421410e91dd01d6050c54385d7150a1e0c4a2894b1126232c93f8c7925224964949c9f50c0a27ba93fc35324fe419402d80e711c2004450e8a3d173a28d2948c9b90c0a26fa86ac651007200ec86a528f8ca20df47aa4ea38b023a8a946d2132517270c1d389ea9d470c0c34c837d22ea18f42c787b723ce04142f78551007d0416082802b023e128c26e84db0ce92f464f78a3d13aa281c5e88ea2a5134954573528583ca0c3a8f3cd2515cd33e63c18aed985a16924ffc06711c1132693d803e86070c0c2c083db099200ec01c8aed0dba1d6c264803919f216041ed8aed0dc23e2c2c7800f033a087425484a7030e137c288879f071e161c181837d08ee19443df85ef0d7a32247c980eb23ba07bc166821106220d648f389ff14a2285c4c589e505820f941b88aef111622528f3c783128a245c4fc8dfd0efa0b044ea89e313ba3b6c7ed868d0dfa461e89281b0a2bb28541f289e297a32f444ea4edb82362382576ccf90b1e160425583db095200ac25384dd09924a0c26f8587060611dc576879f0fd20f342278453010e03a48f390f9232e31e476d92851aea461a576c03900760df432890d489931604254802d00560f6c2c784c90dba1b8493e90a6899333e42c083db0b1e12a401581050bde185c3cf830306fa11dc576863d0fae18ec64486bd232e132488ac3410fdd2bb667c858107b6163c254802b020a17bc30b84a709ba1e7c2c3830308ee2bb43f483cd089e114c8f38087124243e48cb84c895db33e42c083db0b1e12a401581050bde185c25384df09ba1e7c2c3830306fa11dc32787bf0306322435e919715da457404182e10fde3f2a576c9ff14f62a345768a930dce445449f82c113c9457635e8783128a250c48b8baf22ba169404480e11fba3be48cb9287a4ae277a8f9d1f313fe2a6c52889e5142e262c1608946a3e747cc940c94316ed47ce5988baf1df2325452a89e91856263a77cd1f3139d2f461f28a0689932f44264928107ee27dc4fd8ef913f94a165e88e9ba4823a6a940c9dd13c23be44f151e78f3e1fa45e883cd1d7a479a67cc30308ee33e42c0858f0952129c25583db005600b426e84df0dba1b8493d90a724fa4a04941c63f24d94a0601d8f8b0b1e160435e875b150a19442f787eb0286052c940808701060d4c07352818f06251459e80e124fe420c938527f86a60baa93ec10521d215542f7527b8dba0a14370527986320cc44b9527793f249d668689dea4e7077c0cf52719482272c5f5898ca4df06dc0cf51a78df22a0a67cc30308ee10542c0858f0952129c25583db005613748cb8cf924da185c31e91a6a4db17bc33a8143020949ae01f91df83c60c1c187834d23bd497e92f89faa4d3070c17351a797a249043d2896712322de434691a6a4cf154463950918c7e4242932c2eb05da113c8b7526391260dc2930c9eb07e2273a181c30324bb16041ed8d04a4b30e741bc5255a1d21b7a8eec14b01fe0c3c0ce800ea35b18845bd50a197460bb268cca850f0625144498c7913f20de41bd921314320f944f3430386fa11dc8ee85810b0e163c25484a709560f6c26e86b706061f543e98d189d630c3c18383431f4934665448a85134a27e48b28db514210c0e01592590c2e495430b8d19060618fc31d87ef150a0c443ef91ac8fdf0c1c00781e5007d0c0e30b9197001e3ac48508309060e0c0c51c805b11c229ec5468a990dde1fba92cc5ef020a42140a186750fca3ac45a79258a4a70fdc4ea51ada35a1e149259253128a245c92e4e9b9d361e92850ca85232e428418891ad0f0a251448b8a7513860cfc92e924aa4ab495468c525f87ee278292ec813150d495654292550f052a865508aab136149564a28943122e2cc454392550f51496e54388131501495669683f724a9496654291970f06251448b89f9150e34b492bc2c11275495692a89f69a5b34b44ee5255902627ea696c9e11a5a343a926ca850f06251448b8a87249a2a02929c9f707d6283a928c9a513f2218c4e1524fa10a3f72926c81314e9492e4fd83eb1425492668d89f8a3bb0df423b85811eaa18f43dd87c923ba2a1a923c1ad139537f63c18dfd06f1477692291dd22fd491651d860514d54776377881315e2252c8ee878313fd490e1f28a0ea47f48fc920ca830e722a0291fc7a712d224d43b68a82a47b0d5c174523b8c76155a91cc419082e00fa91bc7b30aad37a66f48a48a1b71bd486d4ceb8c9e1d446755235a39e08ac919c6df0dc214143ad52319f7e003a917c233001d48b64f086e913c548ae113800ea3ef47dc52a52298f064712913c2ed05ce0d0c0414445888a) (q (ReplayFast.packedGroup 6 0x421643390850bde185c544924114721e944b388e30b2d4ab6682920291db160447652ab98522842476c0ff0d5a1a9c34c8d0506fa3abc87388eca5534a5c54448ed80561abc35386992552480c35691fd0d5e007c353869906ae4a9417585870b1e020c476878d22e70d5c2298fcb06ce039a476c867190602248fd87dd0c2e2a245438a8322e623b477d52a980561abc353916f254a480a953c7ef1cda0d447d252a58b1e05b2682cd050f7203fa487ca75134a284448789c29a0b1604682526593f2481650891c587ca277a871d17314a5341607f844d8f8645d2181d081150d05b617682e706ba020a07fca8502da341418180ff0f3e0df487191c5094238b45a3844d0fd147168e291fd094600ac90287d5151249462c391d0a49f28444fc91651c99481654492410d86431c3c1894316621e9430b924f0bdd438e0b68d0501fe1f4c3eb91f915113416181816d01fe1e7c8e28d050d56439c2508a85151227e43cf8b471c5a0e3c4e18a11252e0aec19590e316e608744b38c5d0dbd34163cf91c50d861f4c68285211c5a46a28e2c6b1093a1aa47168b47238a35143c2894f100e2a2411d9297239547c641491b598aa26d282bc5a11e09373e6cf905681ff160407f4ba39512494490240cd860e033418740ff81fe45d2082d245151d03fe18181050d52128c8fe816d0d5603fc34c8ba30fbe2a248fe8a851a8a1e144a18b311b9e185c3854dcf8bde03ac8f84ba3a4ca2e8c2f78a890fbe185c542878312862cc4385d2970f510416385816d020a46d2596cb2d1b9d4a8e5659114a40348046628a6ca5431ba43b45261992e49843d351159a2e44544fd420394d21e945618202a49327e4914cac313bd04162c3810489ab49045bd410582da03fc385837d020a160426a51f9a482463e3c18943166244e694b87a689ab47f4251852500562a2492084c30eaa2a1462186170bde155c84284558b1e39b211dc9fd1052271a0bac9fb1052271202ac055001d04160b680ff0e160c0c34c849f0d6212743aa87e32376486c8fc9229128a250c5aa8b310c0a44e492087a50c2e041475e89f4820b136c26a84dd06fa05d42f786750aae041408f845508a6115c01f8055005e0c34140826482eb136c26e8c73007a153c33a817b02fa11542298457005e099411d8009033a02c418640ff860605d4355816d0e161aa41be86990b0203fa707d2490ce3383c50140ff807631cc2c38039094600b429282390ce207ac0cf800f01fe17bc30b863f231e2a145a7c78312862cc493b467186ce19c43ef8b4f1d7a4a4e9498a008ce300ac1b3916f0fca18fc2f780eb01fe050c9138675010e2a242ee8671062247c694b91f082eb1c2c0b6830306fa16040ba51b595122a14863d24113be1e0c4a18b3120d72b0c4fc436782a64a8a101c62113ad05d601d8c7300721a6423b91b525421ac4251802d0a4a08e43f18175151249042c3906b150e46343c1917313be250c1fb8b31181627d20bac63f02ea0d9c2f780eb01fe052c0078587033e17741028203040e037c22c805b071e2a24542878313be23844a290c713dd4a8e0a585eea5431b0c26e84db0fc60d9c5438587231a1e0c8c79173128649045988c0b14d146d601c869925421ac48da9102a5431f8c361869909ba136c24e83672376486c8fc8ebd0c0a27d288acc2713f91c2e2c0870a9fff0cd45a2470b86061c2c35491fd1a091c2e0b6911502da1f847ff84db09ba0d9c181849f0d32163c881870b0a0a18ec08285ee8e1743a4385529f87d64a764fa862113e147468e89297942249fe1f589f8a40f0d0417351158b02439e8fe84a3240e1b74370927b0056002493e803b0eb53ffe0b687e29e8f1b84853819d17b51c2e36f8e3b24390d9e31f8f46856b0dcc09c80f482db0c0c15a87bd0f761e7c3df869906fa11dc2c085870b1e05b43858f8f173a185c327836709461b0c6449115150a1e0c4a18baf147223844ef805b209a36ce5258c2b13090d9e1c7847709ba137c358849d1c5a2a146d889451286253c59e8baf100e29a47ff80b5138631e41b391c30c9636cc86acf0913093ffe73680891d4716945254e6d807e4a140074b9d8f6e499c2f7470b86061a641be8f570e161b742f487b68e17479c01f416d86060ad43de85870b02163c3cf838f0f761efc34c868306fa11dc01c865121aa003c7c987b70d8a1cdc0b684a30d8647f42888c890dc217bc10e819d01d647745428783128a252c4a1894f112624d44658baf100e3a8c385904d06b2016c10888e1002228745ce8a3c8e170b343cb90fd0e1627c45278a0912fa439c736470b9506277c51c870b0496158c3318c2b12f11c2e4708edb0ff61c2c4188c2b1c9e01aa751c9f5141a276c1f282c106e105b62c387370d8a00e42c0879f071e1e5c34c868306fa11dc358849d1c5a1b6c370819f0bda07ac542812d1b6235144a1894d129e2ebc48588071d46029c0ab815902da4a5c017823d1ffe323c93f89fd147a28546ff83e71e5949fe6d8894f100e351494d4fff934229b47f18a0c9d4736c44a6883f128a2cf41b58309011234647518a31141226ec7b1897c9d4736c44a7880712862ebc4a58935128a2cf432585a51b661c2c331824b8eda092c3b34db392f6266c6cb8a068e173b6c3018663004e1d9c492870a9a3328d494a89be856b) (ReplayFast.packedGroup 6 0x1b44124867d1021052634c858f02f60524580800f01fe16048fe84a30a4a00b40158587098613241be90e722e745cc3ef83e0a2e745f48b1ccb320361dcc91d50e78b0247f407f8fbf22fa1324251852520fb161c26186c319d618ec8c587cb138641f454250c5903e1b3a83ec783128a2d545438fe3950228445418ea3874e3312580c58122ea05262c0817b094614942c384c323fa1a642c780ff02921f4c3de917d11db1b0c9188755247619b6675800e8293163c00785870b0203fc3cf83bd0992163c0bd84a30056021c29291fd0d320df423b866d0f761aac3b9801f11da17ac0a4838d033a2c0407080891d46250c8bd4ea38c2e2ebc7514b0186d60c1c54491e315e328441f889de91db007c2c38581071e163c04384c30bde155c0809209030602d407092110b022a245428db121ce251459e8d19142205944c2466d8b0247f407f8fbf0f3e0ef4264858f094600ac043837d08ee1b0c8c28b9d2172060c0cf8205040e03a45428783128a2cf44e18a3917d626120bdc58101fe127486791750b1e003c354849d0d62136c26480ff06fa23b40bd863b0c7e2c020bdc4db01fe0df433a916308a605ec33648ed8c7a19d43db81590f9623b47df85ef01fa00bc1138385071e2a1c5428d450f0a25144a78b55100e45cc5458a131fc6269a476d2670bda1ed6119838c899316042644793876e46aa336d0c5005d132607f837d0f6a132426e84a70b0e163c251802b0d323fac820866d0bae176435386af0f2605b468382eb071e033c5738867239a42e48f4819e8cdb132426e84a70d32163c33687930ba63212336c37d01fe1ed42c784c909ba129c251802b0d32144426c847711da1aac6838af1001e161c2ee91fb20822a1c336907ca3f70bb406e82e6a0fb0e3c2c385dd22fa17bc1c0819f20fa00f40f592150686033c184507d951200fc9048267150a1e0c4a2894316aa2cc45d7879b150246fc37b811b144a292c4ef8ad91e5634166498ab895e318f47aa48ed8b0e177482084c30b1e3fac361917906b2413402d80cf2462003c8be91fb071e18f483e8d04899303fc1be87b50b1e410423b88ed0952129c01584c90d66003c7df922b071e465c20a8a750d1a2bc44ae91d3150d48ae1c2819b02d92e760808651173947fe5aa91d2899323b407f837d0f6a13248ff4ab7956e204a8ffc58f001e41047df847723fe3382605cc0b1499482601f81e5203548066708fdb231933868bf8a7c899311dc07f837d0f6a4104476917d0992338492651ff950a1e0c4a2891724b5132607f837d0f6a45f447684a9005611ac255858f08ee1af4264800f1f7e06e48fdc755247633aa8bec1010c7e17ba675d01b03be00fa264d0410c7a17bc33a81010f9605fc2648ceb19ff06e45734ceba32e1054826805b19d645f43464ceb94f6238451b44c999d61322476c0ff06fa1ed42c7869911da1a9c3568eaf005614940b68cff208245d285cc381045a2e748d890b8a3d307ac0ce8d25071a17ac3db4cff8b1e4104918858709861f0c3aa923b071e33fc2c791e90c7e4a9c8e651e999fe0e3c3e1858709861d5491d858f0bde04043c787ef239b2a249208a8113be47343d383f1142147364b28b55150e45ce6628a82a037406c01f48ed81fe410447691749a0f163c91848ed81fe0df43da88ed0b1e1a6435484a30056341c292847722e618ec31f8b01001d45ce2c78feb0bde19d4080815902fe47248b951bf91c228e28b9c2eb05da4854188838f15122a14873ca1113be0fc47964feb876e2bec7f54d07a51e03fc1be8ae71eaa193c580c5eb160200fa476c0ff20820df42c788ed0d86329c68387e29bcb1b7493d875a9a0f03fc1be87b50b1e410447686c30d32128c0159179071e14946839231150a1e0c4a28b55020a48045434d0786fa1ed42c786c30d3245e41c78ca7208211dc31e85ef0cea04041c0817f0dc2413402d80cb1fba34164ef8d051bca341c8ff8a989bcb2a4c4708a3c9a0f33144ad8b79150a2ab45084d05951a238451d48ed8d3212747dd920d070a0e1c9158a9e8f6b14841ed8fbb0d320e141c3920d02062a7c11391e881ff03fc68288ed0f6a1e7c3e787d11a0e322425286b92351341e2c087b511da03fc3cf83d51c5a14841e987d10f9a341423b84a70d722a246838de4a10b386c52541759d7a05d411d89f7132a26cc4f587391bc541ae1b380b08cb700f432d4dcf94ea2fe454047b58b021ed2683d27b0dba429c370858f241200ec93e47b58f6a03fc47684a70d721acc95647b581fe23b425386b90d66137c26e84a91a0a0df48428477005a0f6c3da8d0706ae2a246e782e7034207340cd85870dc227e48cb841514ea459449f91cd0582278a6e7c38f1b9e105454392410f36256c4aa8919166241ac6964dcf86ae49ec37085870b1e3e2c8b98c849a0f0d5c1ed847710ce2c841b3901123f6373c17386171a0e0e3c36e91991506474c4ad895512322cc477d91be8f6b00b4015916f254a07340cd86e10f69421607f88ed094e1ae435984dd095634141be87dd07b612a4016802b22de0adc95281cd0336066400486e1250649b43aa863b051a00fa476c58111da03fc35686af0d4e1a64682837d08ee3abc8fe802b005a1f44873879f0f1e0e3c1eb82eb00b6421454489f92482325c4b6880715062694508890d13bd))))) (q (q (q (ReplayFast.packedGroup 6 0x16341c191df22d144ee12c8263070a2a241f19241233d3b364e18abf1421341e3ba81ca943b28743028a2098c72a1c2c090828ef323d41c241cb81fe3b340e586a30b1a1de473f83c7005e13fc683477984be39fa0e5ca89150a03fc351925b1d9a03fc35190410ef249043aa86c311ea072c0df8199230a1e7c3eb83c71a8a0adc01787850ae2250c2958b3109f2318c89d477b8812101c01f477995122a1435580ff1d9a1a8c82088f50fa61f548f481bf03321e7c3bc87730ef60f1c017852b09f244ec1f1858722e236c289dc38d051a44ea8f4c6ab1d9a03fc0e5c6a3208223d40e5825f1fb22b92766d1e91d9a16342c792310a0a17b457382330f6a1b7c8e7875aa4133efc119819f0a0a1b7c144875aa3d32a2490491e89d37185c74d525d8c2e12aa8f4d1e9248e496e0dd8ae6a3d33b348d980ff23d2040435188f5071946ce92091b3150947a69238ecd24b623d41c2838d024646bc01781cb033223d4361875523d200fc228828ca3d303fc8f4525b91ea490412f8a8523660e12923c0ff0d4547a62b584f90a5546ce1f191b30f4e10146a14ecd9d9a2a22882c35522093b3654280ff23da47a476692430d5603fc923524d87c61cdc59a52478f061a8c47a86df0e6e2cd41f1803f02020e32766c74d1d99490e282874b0db948ae3ef8a10a3d316048f49174a4330a04186521183822b9a280c501007d482607f91ed8b1e47b28d9cd451b622de48d95201870e0e2c1418236a3d31f7c2c786ab01fe161c8f491ed8d4616340e0800ea3d32a245428db1128625145aa8b791a8a46cc5438a81147228444e18a4b157e1bdc37a860f07ea0fcc8f1cb6515b546ce50889c31c262a1a86dc13521b546be12f83e0a3433e1c4ef44a7894e285c1d389c8a33331544fc5191a3a22a22338cd1b0ce146365bf876ca31728d42b18a1ca2e73eec0b651698eaa130c90c42ad855a434c132417582ea47b207fc58d01fd459e8cb9190a2c7276c30289d4a1431ba45404f8f9f1e428285cc7790ce942d630b8e9b1511373e19189d49a5b490c4fb4ceb8dce19dc39c8fd299c326e40d6899a895712ac3c14c6196ce1e12625caf10f512f863d48b01184e13625ceca0f176a2772554caa9063e0c8c4cb4b0194262ed44f0491d835a269248dc783128a2d546e7464b94ea13263778a8089574904630420b83c20c1c105819e895349043d244a7951a2a6455b8a7a88a71e144a18b311512490483e437d93c20fc45094149844e067a07fc0ff0b02163c58083db24622c042c084a90992052425386b90d66137c26e802b07b6163c2c3837d0c96114c3e8878f0f9e33ac043818301d242d2235cc531325114e23b85870b02052458084a70d66192c48d91990b1e003c20a84c9095200b435c81d10056021c26f84dd08d60f6c25580ff06fa1e3c3f3845302020e1c2f7838f0c2e2a243cd92411895114e2c391970b1e1604670838f08a61e6c074895b016224643bf83091a5a0ae4948491b8c96163c58085810292129c359800f095200b426486b903a200ac23583db095603fc1be917d17c23382325c1490b022c0425386b309be1374254802d005603fc264837d08ee2e743dc87c3232e16042c78087082a1e3c3e283e114ea060c1c283870d1a03a410e85eb122a24743db891f12361cdc0828b0b0c952c062c081490b1e03fc35691fd246205242c086991d5e00ac2c386ad23fa1abc353858f09920df458087d10f721e343c787cf010e007c85c8ceb86ce470c67550b98306453485ac0b119d70c2465cca8915062bc48ca4b018292160434c8eaf0a4a00b401585870d5a130c8fe86a701fe13241be910316021d542c08cb922e933861c38cb30bd6462c80d4cb9a2fa48ec80d8cb317c31f741f04b018b021132476c3a7142105262c084c908ee052425388ed24ba1adc5804b6795e22d9a580c9c3232e4682476c0ff0b0205241ed858f2462052435e80ff11da160423583db0956163c264837d001e2c048c2875522fa48ec675803f19720824100828c960311dc264858f029203fc476800f232e1af43cf83bd071e1604254802b010e129c26e83db06fa1ef485c8b9d03062c040cf81a10416416c490916715562f847ed8f8713b92c0635e820503c224848b38aab16022f8651f898b13ca0ae44734b018f06251459e864b14ea3ea454048ed8b0205241ed858f01fe48c41be80ff029223b42c084a9005a132425386b703a200ac23583db095611dc8819173232e33849008b01235e245449c810525220b3c55b4b01a48e26b2476c5810292129c26f84dd08d60f6c255858f099203fc1be84770d7a23b400792310eaa46cc8be923b007e33ac11681df04120a32476c58107b6163c9188581095200b40158477173a440c8cb858111da33ac01e864f16022a6453d918d13922a343e58ab7074e285a580c41516022f846704b018cea1f2c0bf83e1056632cc1088311069a1e148b3894522d2245c49d82b91a5923b62c081a1197248041c287cb07c105ee4a2894b16aa207c49a817a89b342d44f141498b1e003c07f84c90d32052426e858109b247f42c385d711da130c8be84a3005a00ac1be8b010fbe161c2c085d722fa0f848b150e7966241f657887a6960316048fe80ff1f7e132483e48ed8b0e130c8be858f0fa61ef4476417b998a1ba408e87690d9e) (q (ReplayFast.packedGroup 6 0x1e0c05f8f149ab7381c3d3826d04ee07da05fc7df14220cd433084c70b0e25145aa902f1472183c4a7880712862cc44a58803149618cc31a92b915b24a3c42688c105220fcc22087a702d209e40fc80c1017e23846ad8f1aa573183451c502f8e0a40ba95bc6250c4e2ae43058ad8a56b147434652b3845600ba958c71125593bfe4a7880707563bfa957c17b14e94ab627f852a9bbb2b6478b8ddd1571410e12a9042a54f183c7ae481390262a02947c6351572468e3078ad89027468c0bd89a514ea4a3c5e58813150e4a443ea87a91ffe2842409c2cd122e2d547eb881317f206ac28d811d1596227e3fd889f17ca1e943d487431e4a35bc1fa83b0a51f29d48cb85e10f0625149478a87254b1f4c78a52918faa0f8c94b8b5f01fa1c94820528f8dde245c5aa881f1fae204c5fc824d034a146c08e8819004e2f9443888d525062c2436987451e4a088c3138397245629a2941c5391e2549f648b8b55202d496e29480fea3472a040bd91a3232e26944e18a751d5a1bcc2c08a390faa270c4d2832f14ea06b4508878512862cc44a28b7d122e496c3a1927d0f520fd46b88069074a0b7a93ec7430f0a253c4038945122e1e8c93e8f011ae149f63139266a4b728443c2894316622dec3d3814107e6496c3e99164a4db050c08f817ea4b717842d0925b0c4a499e3e98a68a4b737fc31b51a3950e05ec5409197134a270c8d18a74a467165416f522994d247c62b18a24a3d3394c18451b5a1fe45bc903519f866a0cdc4b750c792862cc48cc4f238ffe412a5e4cacb0cd905ee0bd8a888397431c73f417b950a341c0bd8bc90e2a1a8c0d081cb1e46071c0dd81c5214e13fc7059121938628441958785128a2df45f389f89e47341c0bd8bc90e2a1a8c79181cb2242467c8b4c3cd1cfd448638a879f218e23d436f8db10e6e250c59891f113f1431e12f8715038238b427f90a697932a14863817b22422f2419f83cd05ce1a5c3cf5121a18e3c8c0bd916917921f5c358924122421b943c1894b126a28945418c0714d14486683879f191608043514bc99792259c8904bd396f2270c5e98a10a36746d44d9512183963c8c89051699e46072c0bd9169233f1f5c8d451699b6244ee4a18b3122434a5c33650c7a18e2a12884c9fd1586278a863cf230396431a7b0c03b0c7e31d20e5c17b03962d6c1e380fd1e461c545428acb0cda0f8c1c34f23950a05ec38f81cb0fa61f5435589f9134a28446da8f158b0e45920bdc17b15112cd6307860d17c92b261cb912082f72a1478a817b15921e0c4a28b55038e481c1c78d07150e331c3cd4ac99ec23c540bd8b350d862b243c14bb38146003a564cac9150e25145aa8d0723da1b9434b87171fda46ec5084ac992862cc43368a8712862cc425483fb07f249042638a832142252c49a894316621d9c7f485170cc62b24791417b9e2a05ec59a8d0717661ac44fc91090f052e3e34b8b8ea213431c54389431662442493b85410f46277c4a18acf166225144498b55058239ec8f68e39021616045418741134a28e4191860d027e2b6a884c943166248a25d9cf1502f62cd468386c3218e27e454381c70d461e0c372894516aa3fb45d98353142140f679d903d03ca48ca57bcb7d16aa412c57b8b18a1b725145aa8b79073a412c3728d9c9ec305ec4fc4f1582f62cd48f789f90f06341c4a28b5513862a1c82586e50b1a1a8c5d1c1bb22052cd65448d07166a2e8c38691ec966b2cd45424d9d912a259c1b987a7043a3d8259ac17b0d5617844fc8ebd0cc21e0c4a2894316aa2df44498b31150e26944e1839d2096218c1978d9d0a3a2cd43d48b6f07363c5281ec19d1e753fae1ce82bb06e53f7e197833912e12e8e5448a87174605ec3558feb150a1e0c4fc894f100e250c598894511262d545408fdf0b0e292c86d87430e8a44243cd851d0dee1b1c81e87a906ee18d40888adaa07b1d0c81e8d6ea2130e3c90882e6a1b731543d28a110fbe459281ec60f19c93f7e188833f0686284494b898518aa0e5c7f6843d02c23f7c5b790da9fd72a143c1894516f22d544fc8a8113be0b041fb8feb09a21e6a7f5ca8112862cc44ef8ac3058226941918acf027e3c944a2889316aa0fdc73d83a117ca18346724d078d2a03fa5d1c17b0d562e8a0bdc1cb02f638e46838a849d37434c8944d07950e03f4372903d0b1e1634917838a888b17bc36c838a82f705ec68381cb0d2e1f8c22287330056163c2c08fea888b0edc016802904b23a6c7ec8581088942d63c28b330cd920463c5894316622a24336d2410f4d05ee54281cb0cda467c68386b102f6101474d87330a46161c372858f080a2b9c4088cb3071e1e0c4a28b550f362a1a408c30f060e0d24835417b8dca2a248d98e9b0e66144454385e10b0e2a149208d3f1a822dec4a28b55103e1e6c525838f023a18cc1c2821d1022271c0bd89c490230eb454084678da21b3c23388109d370ee4884466da33e341c0e586c30cda161c202913b15121ccc29185271d3645a42c6820b220519b668390b51a0e1b0c3aa81cb0d2e47a439985230a4e163c2f781010b1a161c26185570cd947a65428581150e072c8cf8d070dca2a243618a39047a07bc21889df0f0649044a2894b166a2d5449a83fd0f362a0c08e860d0fe61da28cfcd070fc545c64b28b551d9a2a1a8b4c5ef0202) (ReplayFast.packedGroup 6 0x18ec31f925b06220d34630525b9f9600fc20b92aea3e72f4c4b350559422404e19589c29b3b0fac1c882bb1b3933fe54288fb02f602fc35e8cff079a0d4c80991972571404e47d8cff079a1f5c0bd80bf0d7a0d4c35d84c720aa1e7c372858720261e0c4a18baf1662307433c8a8314d2459452589851dde1e947da8ff121231d045915055879a3d7267fc0bf0fd2160447d858702f602fc35d86bd24b61e0c4a18b3119fe490482a83c324c20d0487c5055a482465c3c1894316621e7c3728429183a0684903926122f200240818df099ff05ec2c380bf0d7a1aec47d925b20aa424467f83d5240e47cc30b92c18b1a00ac95e83d505ce0bb410280750242458600785ef0db2067a848c02b257a0f5401480fd22c20ab422282832121496e1ac928f20aa465c95c8e2d24b638b42b880190ba2139495f879d0a554afe27c84fb09894ae63cf86e5256340a41735055958e03fc82a879ea51f17441ac807902f2248282ace2d0f3a3fce2b892ac9ebb1e7c8ec8079158d3aa61f18fc491f723ec544492796aa1e6c307893b075220540c68855036123ee631817b14ea3d7405f817b150a1aec35e88fb0b0e3aa43c189c3150e2a0c37c86610bc225144a18b5516622ebc3cd8b6920961e9477d87a9071e04744fc87370e821cfc1f18d351fe62614493859311fe14449574ff386be05f42e8801901d2039c2c691e49d532a143c1817b017e1af47ae86bb150a2a1c54186f911f6161c525894512862d545988baf0f361e943d4811d0e821cfc75489850b02249e52592b90b4a04f40468adb157238744934ea986a605f42e880191893312407348fb950e2a0c3308431098e07bc2f085870f06292c31a86330df225144a5894316aa24d4598879b023a41543a0881d10e623ec7f985930c2200947544ff3949618cc31a86f9129624d44a18b31128a2d543cd90550e82207446c8a3925724a3c2b28ff2a0ab04743b487670f4e092477a851720a944c60ef9130a54f009c4808612a1f316342c790f8a52308cc0cf4f5d817e05ec542929114ea2a0c5438a1114d24a9c3c1894512862d54598902f0f4a3bbc3d486090c161d047ae52a794d22a1c3c186f9128a252c5aa8935205e198c30487670e824ada948c58125214a965ab8a10a523198405f817b150a1aec2638a8314ea2a1c51c8a110c1a161c37c8a390f06292c4a2894b12862d5449a8b3116ca40bc3cd8da50ece1dbc3a08433251e1ea2092c125024e0ba28a3cbe5228e1fb2937c711213d49460e6819b15ad02fe05f8a88a49b0a0c1c35243857624e2612cc250bdd48ce00480829afb0d4c0e18210817f02fc542477393f206de6af89c2817f05ec53a81b7017e1f4c3ea9250817f05ec05f86b7036e1dcc8cb81ef144a2a04919858114721e0c4a28943122e2cc45fd8be30f4a1ea437987450e861f4c534860715b60fd46be5233944a160451c84870f0625144a5891711962f8c37286f32082270c3e98a690cc636fc269880d13fe0052690c80d24991dce5428d21036e1e0c4a18b310ee627e47268d7c8ee71c3c57382330ee61b7a89cc2d111c1348695281b692a740dc4a9800e913f0e44195843a899b27d415d89be836f2a140bd80bf0d6e06dc2668a8714ea465c5128a810dde1e0c60e89451286245c5aa8b311806249c5fc811d113e0b3c49c49278e0a3074126879a899b160454286c5036e05ec05f86b70eba34845128a7514722a1c4e18783128a252c4a18b5511962cc45b4860f0f4a1ea413d860d17ca249c3a3853f0a6a133285cc2d10b2d348669081b714721e0c4a18b310f5248cc94b4d21817e1c4c0db878312862cc43d287a90e6e0f8c2b9802b1a4106de0db8a848e271c4c94841b78b0206da264cfed142106de0bd8a75036e05ec8cb80bf0d6e1e0c5438a39128a245c2648de197c628923bac1c322f106de3ba8581150e1e0c0db8de1017e1adc92190b92105436e5b48be4a173448c07f92a7005e163c30b89f9001e44e40b790b90b0e17744e182bb21b60fdc94b8c8313bd490e6f080bf24de420a89cd2432271448e0069122a4df163c30b858d01fe4a9c0178587001e1dcc92181b90d6e49540b790b90bba01e48265139807e1d3492a4de18b0206dc89c8a87017e1e0c4a18b310b1a440c1148de10e6e4a4c561916303c249ba89cc1b70fbe1e0c4a18b310b1a163c0078de10e6e44e2926c01509a506de30b81b719be03f43c1894516aa2a1c372879b071e111284fc4ff1f7d06de2c081b722e92b5e15684ff0dc10ab684f802e836f03fc05f92a70f0606dc017858d0b1e03f4926800e836f1e0c4a18b31254e08ac56b858f001e06dc6f0926f055a1cdc0f0907ca49b08cc3da924d0dbd4a9e2ba92b0a5230efc155822b0386099205fc0bf150936d6709881387e64a9a05fc581017d1b0600b81fa8ae73eec957407380e6003a05fc81302f61b0405f89a514ea15cc38780ff257e1f4c3c1894316621ea41f192911d7a45844fc45739b6a1c4427f857301fe14aa6daca87147236d450892338fbe0c0a6dac335201e36d44a2894313f2245c5aa8b7d16621ea41f192af071e3eec3cd89c31f5606b49198690a57f1c3c27f85730a5545869578cdb22c14af6716879ea577019c0b452b3903a19ac2b3c8d90acd4abe1c3838501fa4aca05fd2a5255e05ec36089a5150e))) (q (ReplayFast.packedGroup 6 0x5ec68387151ba21a8c8918ba282f7021405f87bd010a02fc3df80bf02f61d4c3a880850b1a16042c78783128a224c13487b30db627e400781b925822b1c8bc92bd071e13fc2f786e101d608746fe82c106ee47144e846db8b0e0d0495790f884d302fc042817b0ea21d4c2c3858f0b1a27e41348aa1007e003c36d879f258e2b1a36dc18718f21e0c4a78807128a224c5be86c50bc20e3c49d926506e6270c66583750482396c0888045025e2842134c75104d22b1c36a85ef01f21ecc93542698ea61d443cf87b3191200fc00786db041504be21d843d04d204bc58d417b810a02fc3df80bf010a16042c6858f0f6e05ec2668ac7001e06e496044cda57a13fc36e417b8f06251444983e3099a31e455089f918ee1b94563879d02f6284263bc79f0dbe0e3c74b48fb8a364ad2266c3e30842108c47d86e5158e1e744fc8a11202605ee0858783129e201c4a28917128631dc3be82c7057613344e089b90d1e1a343018f4102f531de44989c3072210f472d815900b604ac07585ed20ee0dc247dc79f0dbe23448748257046919264e18c351421135e0e19206810b02145434205868602c20b7c58f0aa22b9c2f781c11f1d0216631845f010a02fc4fc87cb0f0625145418b5515021ba426440cd9f1e479c2f785510eb1021605f86490ea6318c95c845f040a1b0c26b85811a0e00fc2c6858f001e4b2435181c10b1a163c00787530e6e1a8c0d08f8b037e066437084ff0bda00bc0b787cb0f6635146d883d902ae25144a5812b16fa24d402d8085019e033433a8c790ab20b6c4e389911b2626d2324c0bf18c64ae4102864911f62a1a324cd070072405c34b8e3901f216342f7858f0db2192472a800e91f702fc63192b908be081436184d71a0e1edc3e583e320562e1437286970b1a23ec2c78f8f22c123ee6d88945129e2d544038cff13fa26544d989eb074e450226bc7510a0a135a468c75119d9081654380bf18c64ae4683858d11f6163c1028753007e003c0dd92c90d4508162c780bf18c64ae4683858d11f631dc3db83e320561b9434b8783128a250c5aa8acf11a21924897800f0db2067c0e98205171e33fc63c8aa105f2273a468d02b0e2e2e1446890ff084a0a0c90e48d18f0625145aa902b0dca234247dcd07007600f43a88505202e163c37185ef0f6e1b9434b87cb043a03ac1f18f8f11f628043c189cb14320aec4a2839124c523ee47d8782a1d7176c87552c99c724b1e36a80f90bdd37460e28dd098ef31dc3db52c59c7240aa961c505126d4ae654380bf18c61f2c22f8a8314ea28444fc86f90ffe3fb2957c03f014e3f72956cae104ae0f7292bc14702a2039a8a3d25713c542a6154845889af15bc01d85572362309426b811f0ce942462c686df0466440a815d1cf202f1b7c7c586a29c230e5c5aa88931fda0dcc3728e1092530cbc49449278a36093408e8f0f124e23fa75aca0f14ce29244ee8eb513053fce48789f89fb32f8c51c4fcfa02e29d275ac1650185234667f88d09c17107469a800e91f725145aa88fb19ff484c3cd48fb928a2d54468c9b3157e27aa22fc581147202fc22f87bb060514ce052800e89c301c4007445f8f8e02fe05f8a8882f712048a340bf82f629d454284e119fe02fc0bd85e108be1b9454189c3130a0cc43c289451296250c48b881f126a2cc4299919724822a043468dfb0ed23f0c61387a70a2a2dfc77a8f13116a23ca299ccff138613844c283310f0a250c5678b31128a2df405f8a8311f6117c372853314d240ac6728a69158e0cc454190a913f22b8c07e84450fd2185c89489df05723f3c78e90908a672b1c08589c3130a1b943cb85e10cc233941988785128a2df459e80670a661df475a45338f0a251448b8c1b0d1a06bc24492a688bf138467f817b017e1784705919724822a0c4e1898515020cc437387851f5237ec60d8b7b128a145429981a7103e3f0c49d8f1308be0afc4684e0b81fe138467f88fb02f602fc35d89c3130a0cc43c289451fe6382c27f8fd89c17382c3f44ff396fa2cf47f9858114722fac86789f90576357c3448c3ea4b746144fc50a986620aec6678ef71dde42467848c3f049a37fa7ecd2ad0ad63792624c22b1fb113862708a848c730a040ce81ec89c305ec05f86bd0d7623ec31c87d709c2161c5d4d165095513863eb8a6915060d7c2638ba909c2172c26e85bf0f0628e48b28a4b12862cc45d785a5011231245638177196e016c47084811dde3a1c3d28fb5027a4242624d2ad1c152ea63eb8a6906be00642c3916514961e0c4a1894d175e242c5d480ff158e05dc6244ba98b4a02242d180e7095a05645d44639950a02fc31c924119fe496c05f817b0d76131c67f8639232e2a0c92085e10cc228444e18a8106561b9c854525b9422270c1958f1516f542a67d487851bf62dec4a285150a66207c2b286cd11b223347894639950a02fc31c87e89c03097c12e821098c3188485446398c720e3c67f88fb0bc238045718c609c0305ec05f86bb0c720e3c67f88fb0bc203fc7f990cd18c3160450889c314724a5c4fc832b05761e1472d8945128601a45be8893166231543d48b6f103518e605f87e919fe23ec0bd80bf0d761af46e481790f3e18e450889c3252e27e4195839105761e1472d894500b6224c700812a8c7305e401585d1003203f422286170c72) (q (ReplayFast.packedGroup 6 0x16c673d85b106e933be709888b2119321619480671d76384a634ce4d1abe2592612c58f0b1a3e843248c84810701440908082819b0d8c3ca405f8b02017a042c9f11462291c504886f12f9017e042805f0f72033259cc9c10dce2712569d02b13212b268d28a3c956f1d4463d40cd810a017c3e7805f010a0334498c6af23521f4435386af1a0e22344988a8315122bc44d28a691422363414e923e92631c548f6488d9a0e0d142c7858d001e0704832910d0d4601e45ad40cd810a017c3e78587111a033463c805f010a24c40f786b90d6a2a0c4fc8a39151229d44ef89c314d2292c51283f717821f4410f896712d225b4508891910fe222c3bf8935100e0e4418986031e023d0c7978fab212d24c606691a8911b021402f87cf0b0e29d404289310d720d3c44680cd00be27e451c8a89138629a45259165144a121c2b187d114224a5c6f7886f12ce25ac4c2893f91c623245d8890b0b2e24fc2694931819a021402f87cf23512236042888d0d6a2a0a446c0cd010a017c4fc8a8314722a2453a89a513860aec35987d5144a28444878391064e21fc59c8af30e1e3672066c05f010a1f3c066888d12621ae41ad858713f228e45448a7514d2277c5128a4b22ca0fdc24385631712259c4b588e311922ec4485859709a636cc49fce1b0cd6016c0088eaa92632234066808500be1f3c3e686bf098e27e451c8a8914ea277c4d282c107ee161c5448a6914964594743896710ca2ec43bf86031c3630ac33c867b012e1f443f88a11101a0a7418d8607002e2b4c0fd488d810a017c412c7cd15050336042805f0f9e1f341a287d1142227e45418a39151229d453483eb019a1ae42c38a251496459474384870ac6259c4b588e311922ec4485859709a6386c335805b0022022405d815901be2612066ca751512021402f87cd150627e43e88a11068a1f3c4d28587019a459454092410dce31a219dca4d1c3629aa09dc6e719dd03363e887cd0b1e1634704800f0e362b1c3ce8fb705d2066403c8fa080bf160402f844d0109017e51c805f1386309454489f9010a033453a86af1051033654389f9184a2a0c04286f92096256c48c88e310521ae451284871be61a340d7860d0b2e183c0318e6880bf30945438a8913f22a0c042805f15024904374917502761abc066413b810a27e46128a8315122a1c02f8a8124821ba451c8a7502761ae41ad8a2524fa121c4988965156e3a643b3811d073e156c6b787a6827702144fc8c2515062a24543805f150249048ba86e9019b269456484ae80bf30945438a89147227e4541808500be277c16083f722ea033435686af1b06161c4d28a4b21c2042c80b821f130a0c845778889111a222c5aa882512ce183476a8ff11dee2b6a066cdf5147229d40428c2513f22a1c02f89df22ea0cec35c8a25090e2a0c37c82c1151224fc10f86790cf63e445088bbd019a423c7f687410276256c41088e30fea01142cb4f918fba021272fc0090372321219dca87150629d437c89a50fba4114508405f859a30945438a89147227e454180850f020bc47c88a750df2161c52591751cbe07bc35c87dd144a284494b8487177a423c7f6860f0c1a087c3a0863512b6257c56d88211572246447188072132223c346859700be0cea72fca87184a2a0c0428f9114ea1be454489f9134a1f745089297072e0a747f6895d12be24d44038c6b087e156472f50f5864e2842875c28703d943866838e3923d941de0f38b20a02f0d742e9807902f245327c8cd07068a2e3c8f64e55890e28ba704d03d163a2c840a88dfda39e10aa6e8c1a100b60baa612c581010a2e563ec917496d7121c17482e700b606845ca46498332003a285cbc11339117e92989ee862b00ec01584f9184908e618a89c8810b0214542420b923e24ba0bdc09700c63822066c2c1072e3fb41f28b6a810b117c0bd80cd0c92452c573808502de07048f38758810b021405f845f02f60334683864915ce37f439b858d0f7e1e0c4a589351f2200ac28585ef01d6048c3cf87b30dca1a5c8f38239202e082c6e84dfd8e5606fc35146498b0e160404280bf08be05ec3de80cd1a0e192472a86c323da2d6c34b87290f3a37f417685ef18ea01e483f854d21d539563db858f0b1a1efc72a81c715421a8c394879d1bfa31d2324c0bf0f6e0f8c22f80850f7e1e0c4a788070c92472c541502b985226d2324c0bf08be02140bd8783128a2df43db83e3019a1efc68386b10c9227e44e18a111f2203ac5f3802b005231d40d0803d15ce2a8411c90e1033d405e4d292ab1505404e4fe8995185227aa285c5510a1537f63cf8b5b0d2e37f27c8cb5b0f3e1a8c12f83d69bfb04841764dd1942227e44ef83e50c912f4e0e392228c932f4c4fc88950c91033622f86bd02f602fc2c7858d1bfa1cdc8a58dd115ce06e40664dd18f0625148cb8dd118f224ea6e8c783128a207c4a1919713f22a049218dd11382003c585902d03c2449a6fec58f0f0625142c691971bfa395474bd28713f1395636d800f068206e40f090f489af0f4c26b4dfd93f2270c3c18943232e490a6e8d243138d33b650a902d141d31de509831f13c12c6e7c88988954300ec8f546db88421eda1bbc4230f6d09a616b89c282f7021422f817b0d7a02fc3df87151a0e1a8c0d081cb1b6227e4508894516fa2f9c4e1417b810a) (ReplayFast.packedGroup 6 0x1f348ba50cb810a185c6ae8a69149627e450889c320b2196c5448c871c9a259c4b28bb11c36022443392869fa73a3c573493186b6021432d8931038e31740f682131f260b9a6aec5b1150913ce7e18bfb09e531a61a691328b633f4c6348d5d13f21f743e7877d0c7a18ec31f86610c2e17842d8803f151228445438267252e423c3d4860d0c1e25945aa88931cf63fac40c88711c8d19be3378fca9abb3f4c634863d0c2e27e45448d5f12ca1f746f745b18576281c5218a4107220fac8478e4d0a3a25945aa88930b6131a67e986170bc231a43be8a691472292c4fc91750fa228441c887b915124a5c726860712ce25945d888931c36168c1ba837308ca38f409b81971ab942c638a82411f161b7a634cfd3147231a43e8830298d327e430b8a1120b231a4544508d92ca393282cca39205729a430290178f722a1a7fec313065225ca7f8c5270af53f4e0428a849f9b0aa40e28946889b0ae42264c258b0e30927e4c3cb21613ee61e08fc89037150440d4d718e8635c20b7c03b02dd2f863d08be09f4b18cc7e648638f42218a7d0c03923bd3e560a691dc9f2308cc865416b859a05aa22ac58d08a93c4e1a190589d5744b4071493d857624f2705c7531c1535f61548d7c9d0b0aec92c4e25865e3a12289c51325052aae1668aaa9b070cfc43e4cc18a263c4a64bc5ad1f4911b62368f94928f0d7c838493f848e093c5f986670edd19c61f4815f1e59090638a869e82eb011494c408584821f3c2c38f91048202143e88fa100be325c0ba8ac9128e2a0c4fc8a3914d2292c94b9165144a29d433885631d0e121c1ae8967127e25aa338cfa1048202143e88f91192e05d402f8ac9128e360c3384947928e02dc5418a4b13f228e453489c3252e45945128a7502d63a1c2b1848712ce238c4648bb116da165c2698ebf19812b2638a869d1d561a7a4a3c5d9128e3fc43ca417580be05d4564835d19592b261208175192e3e443e88d8313f219c63388ffd1d0d05d67c8805f159205d48d44ac9992e09043e88fa1159227e451c8a691422292c4e1886f1309251e63c89470ce23892564cac913f9325e7c88a8890f71c540e5869e82eb0d8c6564085810a09043e78fa11f22017c0ba83510f2a1754544924110f6325c8cb8a75147229a45418a811fa6289264bcc5d04e2071c7a880a315c921ee7d08f9104821f443e7808502ea0d4402f87950baa2a2492089c313f2284415d8ebd18aa259443d8bc482eb3e4404282410fa23e8402f817506ba2a2492089f913be325c1608965178a3b1662e8ae6978b465c49d42718b1a2c3a0bac9f91f423e4412087d11512490480b8671192e1a0c4b3896510fe222c4498a111386277c1c8816b1f46311c1388d0a810b161c0428d8313f209043e78f91010a2f1475e408584821f3c7d08f91010a40ac50140859f2205d412087cf0fa23e843388a891d0e259c4b68bb1100e35fc7dc8a09148e25f40428ec521de0e3c4ce81c723353ee67c882410f9e1f443388a891d0e259c5d8888b13be261460080931c362832674c79d19d238b2712cfb91d0d35fe52789891b5635fa0bac58702ea360c12087cf1f22465c3e88fa11c4a49048158c971ffb259c5d88ffca05727d44f889fd12ea273c4fd8621196230327fed1651b6736cc4ef4ec59412291c4eb897d063a3b12712ca551406263c50d89e90582389460041758b0e3e4412087cf0fa2465c7d08175205649045e2902b18f23ff44a3504583921a7a815ca432056280a564ca1507d62b22815ca55131e273450d8a7310de2a5a80bd241232e31e47fecd55192d3fc61a791a89fa71b9c7e94fb9a37a25b27d0c7cd0481251e4fa89f113d6280c4ba89cf0c42251a7c8c7b90481021604289ba8483161c1204d8d98ba071c10d8217054a07b268dc5230d3932160e3920698bb07047dc4bdf8f8a2a22120c2410fba45d25cad27115d7146c953444d80ce0c5c5754241950e45d402f844d04820d144488c24848327e4508805f048245d422687c30fb22ef44738a891a36277c54189a50582414445588a91c222cc462e48e7838e0d6c7dc444d889a27e2441c06711c621fc5f58d8d05bd11365089213089a017c120917511062e544e1889111ce20a45e2c34f21f1239e15d8a4311ce263a448c5d31ff9220e5ca844d22ea09045e289f91422017c9098c791472270c54489df11064a5c4148313130a224470985d306c6022443f8c4705b2068402d869f01c605e471c4bc593f228445ca844d177b2a245408a8324821ba45de488387d6321243dc58f0b1a4514007486f87220aec0b2832910de2f7c1f483e710f6220c5be8baf121622ac647844315720a6c6df48e780ce0ca44738bc512793aee0e08b0e9d5747f4734d27b1f161b8270bcea11b0e2e226cec35d1d6d36360d08e1699df25dc1f28972910f221c6004241950e161c120489185820c4c6774241a2ea1f7453a89f914722e548ba8d8d150628445258a250df20e5c2438fed0c1e18344ad895512322cc44488df30d1a1df43e18a89043e4a5c77b908f06e618d41208ada9b1b2e548ba805f0b9e36345418a111ffa1be47f6895f100e173c4ef9051019a26926c6d17514722e545418a111496261437c83970f36256c4458c0113be1f0c5449297190a270c6c1c345184932161cb82bb19093006160831d1801)))) (q (q (ReplayFast.packedGroup 6 0x1f3c1f08101010e277c543872b232e2a24920911323a60e3c2c7917d1ec213ec015800f070e0e2c0cd83e302da1e9c4b391330efd444e4aa8b311b7328445dfd241177d2e8e080926b22f91cae043803b00721d6c89681738b1a04042c7912f22062ef47c8838a810f055408080870e56051c8978f6102e6147c72c472b8202163c8be8f6123fa13ec291800f1b720e32043c1550f9e0f84043803b00721d6c080858d174607ac8818697942233ec119872b0dbe0e2c0cf86e5071e068434b8a870f36256c43f89c3188e220e4ea888312e541ae3da800e974716343578ba3161d05ce080917d1ec247f468d4087807605542e9817320d6444400f927124ae05441ae80e12226163c043527182aa174c937c1730202055c1b3926b8cea147c7b0511186c633f2835c03b101244421f0c10100721064828838d1c0a163c1c380a70b1a41ac0078bbd033a3d84590802b07c1499654b86f914fd498e03382dca4b300ac0148734a4a70a243714317862e30fa153c2a724a3078c10c524d98723442923d24d071548fe057803ea45f1e6c08286ef22fd488e27584e90a4a15ea5ddc35d177524c6357835b126148765338a6d14423bcc535521387ea34ca904c6bf0f2947b60f2800e994b0d3c65241558b0e05528f5ca8f1396286454a8de31359477e4b491dd926a28448e58a80a0f7105c83d51cb950626948e2c6e718512ce659c89c697e30c4c5f8515993ba278437389e2a2670ae44e150e184be0742867c233207a3efc36f83070a0a0a2c3ad509184c2074282cc26307c12f360558bcc987730ec3d3465b92ce2ec46d941558cb60552404c80915cd40ae07e8e3890131c5c84f4155949643840aa474d9e9623da0aac15514711d2e20d903682ab40ac0aa4543858a1fd20aac7e71512055457385430f0207541e18a690e9629d4004919720821b94214816d0342066c7e283e3101218843a64ec38d1e29d23a6d2410f591d2e3c081d50a863b0c57382330e9a45643a5803f02020e2c9378fba8e9b1d3411891589d873b0c3c0913303a93b0e0aa878103aa150c57387e7046600241e18fc5233a0e2c07e8ac702da48d49284c618056318272bc69f0d4214a48b98c6180521cca473c1c1252105563c081d50a8605548ba48e3a4221a7a446c35d0ed520d635788e68ed73eec7de82e9039201e4017472b838208cc90487190e2e0ab20aac7b90ed620d41e1904116b61ca439580fd055a2d7c6f8822d085a055401d8c74906b1dac1e18345111a31748208b5b01fa37c23b5c715208103fe35180ff0d3d150e52585431472270c82c876a832f187c31188210ffa235466086d10d9a065c761476b94221e040ea8a890ed645d439b87cd212249023b5ca6922ea2a243e68a83106a1dac3aa87150b1a163c91884ff219d20d6310860718c20fc415c831312ce25a44b5896d10fe222c5d889351216201c7978fa305f6180c7a18097106a0a545dc4835902a168c56d84b5191e1fd45dc843903251dae310860713be42445408c0d12ce25a44b5896d11c62ec449a890b100e386c2d18603011220d472b8f9d0ed60fcc5dc91c515cd2ee621d8441071e19a45dc879ea38b0c44193830b03c2269272bc15f012219ac4c2856320da289241ac4b3191e28940b2906d13091dae2d1860715b63e7441086ed106a230c3b58e570ac6165c7cd84b6a1231c5484851a5874634ca8b0c50520f145367ab8fb1a25a00fa7bfce05046d1d963728909115a19a43cf838f0ec93b7e1f6829508813a4e2b18f9d0ed9202e4058be5002e06a40fd480d81fa0e322a1c9c314ea28445258a3920b245d43c081d5229a29a454486210c0e150c4d28327053a2034749890912663b7c3018c050e821cfc8b04e93890e06b448c8fb11d2637ca406c9a515121884303880d12ce30347bf8a80a2c31bf43af8adb216f057c3354f7f95123d8e73c8ae69dbf259c499829d0c423e043d6876d18520fcc37e8d32901b0a740d683271232238c432887f17623b7c7bf81fb0b46018c03380171016203473e90b708ba1a422a1ca691512188430381ef0a86158c7b189091266259c301866b02be45843a0873f15b60a6c37e8c04a2c31eb421b876c9ec7121c48c88e311922ec45f5859709a63afc0318015101639f43f681a7162d150e5348a890c42289489389850a86024c04489df184616340f091028a873d8c2a185a4a29b43845415145852a1da2899d0ff22472bfc896803f1e6b448c0818f34a25b04043da8ae6a24f1754066c6b90199448e3a982311c16141c37150ff8a0a1d4483ccb0d15cd41461849079061d39e63d487a507c6382639b8d34995b1acc6564bbd8a0e48ba042c9f9010a18f431d8617138639e43e78a1115122a1c1f5908f0f521b944b688070fb22a0c5de858d1bca13fc75781c7134a382482889dea1f3173c47e4e79942239e4865c7cf150d39e653a80850c7a2a2430b908f0df2321e3ec8a8283ab07545424931838e21ee62e827e83971c540e5924710f509fe10d821704fe07b20eac1d50cb71f448ba41d5810a185c6ae85e1219629a451c8a4b13f228444e190e1150640ac32d8a8922ea321c726896712ca25b44458bb11126201c70d85a30c06181c044846510ce277c04b8e7914ea24c44d281d5121a1fd41c988149cf319ec73e87f517ca211c1c98e78a1c3) (q (ReplayFast.packedGroup 6 0x17ba3bcc08702aa173c65280cd082e10641f1906d06a21f3c01f86970bd32a2420a92410bd22a1a34bc50515ce2c3486787370dca2a1c54485e98f4e25944b48b55126a1e6c50883a715a6271a066c6970ef205543e789df151203348cb85e915e22efe336896516aa3f3a2f4ca1913962efc15c8d54819b2a242f480cd04621a5c406838f0709203652589df14722614578844d138517a60668039007a1a5c3bc808702aa17a44ef8673150e2a245788ecd04620e142c7858d001e20346928d348ce7173c35c801906c6389c3398fca819b1a5c3bc808702aa03343e78a3913be31cc35c81eb150e2a244c28af114963abc3368415248225a49058a11126a3f945694c7382aa021c06686970b9e3814639803f0c7615bc7b08da7070d3d8688f86748b6328641f885b08a0315bc25e8501247531ce2e7803b0c7e04042c780b302ae19cc2f78f6118e63e42702c1550f9e44b401f85050b1e16340078ca90f6a38147df40cd8d2e1de404381550f9e277c06681eb150e2a245788eaf1d9b465c20a92410cda259c4b4920b0efe24d415c8ad29d5f163c5728ca9046620340cf40cd82aa173c06646978ef2055404386970f9e2ba4544924115d210540aa85cf194a3abc53a4ae9807200f4118858d071a040c5744eafa3d6284454189c31e9e269234bc5cf0d2e1f3c1f0803f0c7615bc2c780b120a2369e93686748d2f173c65283510f9e0c1c18483e103ce32cc0518697071e03f482c903d082a29d4544924123d61e6c8ee895c8ef3055404386ad0f9e3e4c6d38f931d5e05543e780870d5a3b3480c81eb0b1e1de280cc58f0f9e0f842e780b120a2115493685eb1fc715bc33a4ecd9d9a05527c9cf931fa7163c01c803d0b1a003c0ef81bb20353f3e7f189c29f27021c0aa87cf0d5a3b345738fcf037631847c986a1196612740a4802e9f9f31f45734f9398c241627c8d2bf09c53b36896803f0c763e42757c1550f9e021c3568eaf1d9a369e6d381030ab1369e6d3822d070a0e3440680fd20b21a7a6d3d20f1b4d3b3683681eb0d5a173c3e78ecd007e18ec2c787791f2314140df47799f263f3c3bc8493093a1a6c7c8800e8ef31de43504fcf8ef21a7a7c9cf930d421a7463091ae9f27124c24e800f101a1a7c7c8c1490e65203647a880d235d3b3631f912d24dd3abe83686ad02aa173c00c83631d5e00e42c780b523853abe88c81ed037632cc7c9821a810f05543ec808686ff3eec1bf85230bdd05b61c3838501fa040c821816c9cdb32bc3d44e0581fa4162448c26122e519be080858f22fa3d845de86de8ba728441d389c28ab315641c645b194a629044e5844d131915662c7822d15c9021e0aa8781010e02162d887dd0109021e0aa87dd010d09c61158e390dc1021e04386170ba615644488a890bd210544ef8a8714962f84138896712ca2ec46158a81130a0d7493e8a748ab3174c04386170ab22a242f48415150e12a4138896712ca0d1448c8b551f9e2a022f4c7cf02a9174e0aa80870c7e185c2e9866f0bd22a2432d84a884e309c4254466f82aa021c2e9863f0c76325c91c84548ba705543e780870c7e185c2e988912222007c7028a89150e2f845418a111cda0d743374e6d92ca2d544e18abf1d4648b479989a69c0b18fc31d8351007e105c7e9489182aa021c31f85590bd316342c785eb0bd2003c5868f370f6915660aa80870c76163c2c685eb20d5021e0aa87dd010d098e15c9052837f16342c79231205617ba043c08702aa1f3c0df8a3904c6156420a8a8915e219b44b38a2514ea121c8b34559950e16342c7800f0466156479b842d0dc63e442f692468ab3163c2c687b51a6a32a42f68737071e48c43728a890f36439c4aa426382aa1f3c0df8a87010e098c3aa8415151249042c6858f001e15641f18e050f4e0d144b28c2516aa224473691d28ab3163c34b85ed0ab11a5e1c6822d033a414480c83068ab31634261858f248217bc07e8ae9247615642b6802f044e0e141c791d312ba24d43b38a8284c705543e781bf150e16342c7800f0466098c1f192390a0a48c437186e50e6e2a243d3869712ca0d145aa8c250f362244736c38f233a1afa34bc7a704e325945aa8ecc84c7163c00781550f6a32a407e85ed24624164590834503c2309435f8890837f05543e78697010e098c1f18ae7037e10b487981c103762a249208a871c0a1e9c850920a837f05543e7858f07c62b9c2c684c30eaa48e413880fd0bda0dfc91d856d005e06fc9138eaf0dca2a24702d24122e21e9a138c58f0f9e17bc8fe854509f209c40148227037e0e2c757917320b109c601787330d3a1a8c72c819b024e0e2a131c58d0986163c34b8755010e05543e78263001e09c407e85ed1c0a0e14113822d005e00fc2b6923a9c0b0e3c8e642718bde38141c691fd045a066c01f86a309f21cca131c58d0986163c0aa827101fa17b45728ae9247615b401784a3044e06fc1c282630d452ba63f78e6d06a23dda138c58f02aa17bc1c68ae7045a066c0ce803f20a209c418385450162034472c46978b1e163434b80fd0bda38e4918469782aa20242c684a30b1e021c3e785ef0a0a15e48358ae922aa3cdc2168231239e2b9c923819f1c7206ec09386750ba61a5a889c13508792ba63da85731c0a0e3436c8ae8a0d748e4835472b8d42098434e408782aa) (ReplayFast.packedGroup 6 0x193404d8a4a8ab3071c4ef831f0f0e250c5d78db306b2006443d409b95022a0c04d861719ca15645dec78312862ebc2d28089129e201c4a6890b1296200c133842106120c3c6d383110686074c5348a11130a2694303816501220a740fb8603191e4a6c1268ada8ab3193467286170f06250c5d7894d1216252c49a85590136099c5de89df098e1e0c4a18baf129624d41668a69142236cc3038c490aba1cec6c9876d134a0a3c0e386b106b241c2624c78312862ebc2d28097013230ac2d18ab9104220b4461806b096e3e6c4704bbd8b4616945088a6913be02642edc607144a180c25989930dda2b6a2acc64d14962a045418a750b0219343c18943175e185c04d85a50112168c2568945177a245c8cb8bf708ee156474b84210612369c1a186bd0bb6006c27449938ac612cc6028ba30cd519c64c989f481372a14541864d149615642c08a3914d2185c3c189451286224c5d785a31386181c5408617175e16942f08a1120aa27e41c886710576490c4378e5b08ca19fc03187f10fea20cc423809b026e0f946244ecd85720c3c4ef4ad184ce2a0c4e18a81147229d45258537a05a069c3c18945122e1b9c5fd875717ee0db44a18baf103e168c2d28a690c0e2b445f2809510d223346ff82230e7614da757c73b1b2539665358a67137e314c4d045eb94522f8c53c45378da214dc6874559883a17ac2ac4bbd977a284272bd21d1469386611b8c509c13108494244a7894e2a62153c34d00320a9a702c9451b612aae5558aa3139137ae35890f09b4f108489b4da3a4f242744b84d55a29605343db4cf386be33ca061c165063a030a589cbd91626330229bc5371981349695e8e2d2175346e1768cf5a32e0684652cc1d14e93206547867714f92c7654189f9163a277a63aced51e964262639c34306110aae15581c30435319619b898498b31e1c4a28b551f9e2a1a624ca11138630d44fc4c2596b600bc3cf825f0d3d2efe1c791d2977b1e0c4a5894d121624d44a28917232e28945408a69150629d42b186e71d3a25bc3b7866b11f61cec5d1c15f1f392e5603e82ee91230cac4484b7186b237b258eca1121662a1a574ca832142255a572d1ff12892b5e3c18945122e45aa569cd451cb5264e4ed8c81141925be373905e923b26fc4e38c05136d23f60b88c648ddf2a3453d86ef153122461d38e5a911306b44e4488799de25d2441c163087920360b2898290130f9444390ee8fdf3ddc1874779864e25ba396c5cd22211b662e48b708d2f46f44af4673a27e2a02337d10f122117a609281828b9f28641f889e68b633dfc1c6437f86fe28f21dfcfd7077d15ce6f58a7e8a9b00ac67a4501941a276c7d189be889b089c1c544459436368c4d743e1943e28845148c0d144d0efe6f98a2686ff1ce451d42ad9c3229ca0dfca4914fe46042d1416d82da03f45ad869d0f3e05ce24e90cc82db17bc63a85211a35021604287c302a9021e1a7907a810b161c0aa8781010a05543ee8086819b09f41c2408782aa1f640668173037e05b41f182ad010e2a2453a924123be19b2043c087019a06fc0b683bf055b05543e782ad06fe0f847dd87350052312444843e189fe45f479b842d05061b8a156c80906fe1c6415682310db245f4216437fa39e48d456b842d0b1e2ef48be416d837e05cc066837f02da0e3c1e18fbb13be2a1c1f091d312aa2cc46dc8a8887c32a1c2c783e10dca2a24578879b12aa1634598800f1c121e9a1f0c58f213e2b921bfc0cd010e0dfc1dfc6ad0b1e05543e78ae70382395a1bfc8090ae506fe0b980cd02aa021c2e787cf068a0f8447e81bf07c6105c91c863b0ade0dfc3aa8501077e2a241a2866d12ca2d548e9838f05ce0ba42c786750c9231640658b1c877f2a7453e8a95143226b409d8a8e86ff055431d83450b1a14142c78c2515ce48c41bf82e705d2066458e80cb0ce906fe0aa80870b9e0d143ca88fd0f9e0c1c184816d1f760efc2b890111fc20bac05180cb1cb218ec01f87ef15d2123c27d872d0a5505ce0668155010e173c5b840cd810e055406683e30a9a06fc222867302e61f3c2f4417382aa021c066854d088a19cc0df87cf13be2a1c0b9844d1386284455f83a712b621fc623891d14e9113637291ce82e710b401d875b02e511162a680cd07c6055433085e10f9e16c422685d3101906fe2a680cd07c6055404387cf0d2e2a1c5448bbf07c606fc8e786e51c7203f4923838f0f36256c4af887f100e2b9c87c90f31386284418881a10ef106fe40483e3085a07ac01d863f020216343ad866f0dca06fc22291030db20e3c87c819f0f360c440d0895b12be21fc40389c314221de66238f3113c60a744c9469782aa021c2a680cd0b9e1a5c3bc8fd308591de631f8147174511365218a55143627a44e6898f074e113234bcfd3101217840aa8661019a0f8c2a687cf010e19cc2d886ad085a00ec31f81010b1a1d6c33786e522fa440c22286d903760e3c87c819f0622074c3cd895b1116270c5088fa3110516c65298a9d1432279c4e5898d0b6233541d283a311122cf45ca46738b9e00641b19257085a00f4339454d819a0f8c0aa80870b9e32943e7854d0bd2106420b803f07c6163428286970b1e2b9c1809231046642440cf454d82aa021c3bc85cf194a033420b84190d5a006c01f863b0ade13ac33a854d24da))) (q (q (ReplayFast.packedGroup 6 0x415429b855882070f0c7e28b5f01fa040c1029227033a15a612a82368ab31e1c303894b126a2de46ee86eb1f3a1db433187648a6f1e1c4a7880712862ebc20d862302be1694044813d15ce0c3c21e838f1965005e5428017076b1eec54140179502026c00b805f149629a43c18945129e201c4a18baf159e252c49a889313f228444ef8651240a0b0418f81971a7600d439e82951dbe075c7808c35178a1db433389a50bb6270c2ac8a24802f005c525429785361bb43b440179a5a14dc50883c3154e16043c5894b12862ebc51c8a69129e201c49a82cd06da1d743cb816d0136277c79881970a5a005c14b8f011bba1bac3768f171f3a10ea14bc3c307c635dc5af810b02c60474081929b038e45e200bc78b12862ebc0cb894f100e2b3c4a5880307860b341b6879701361cdc39e8ab9104220b444e880f10ba1edc1f18f010ad22a948a08b75076a094414b8df7002d2a964d281db038e0b0c1738aef06b226122b4c78b128a253c4038f0112862ebc0cb8acf129624d417c82ff058a15a4049806b11c2180c7cd87611f3a198c3b745379a5a28442c0875d1472465c1e18f4b0a5a14dc18f8aa522b240a44ee45378f06250c5d785e114d20f0c3cb89df14ea065c816853703420f8c1f68f4516be2ae4090810322f236fc0d589a49e971d740b6809b1e6134b65088aa301361e1c4a5894319ca29a45d7893502da3d2c2968d2d1ebe1e1c4a78807129624d42968943175e277c78081971bba1bac7ce8bb89ebf277c3038d77832e0fb455c8ddd0dd635da6eec7690ece145c7ce4d2d813605b45518787128a250c5678ce514d23d2c296894f100e2df439b873d1386277c15c8f2f15721edc1f18f431b7d14de3c3894f100e2514780891706da40b45fd8d2d1e8200c431185371bb93d2e3ae8f318eb200fc788c41f0f6d03fe0d080fe84171b9c39e82211852082c5854d738e7a35ca766c94d1216250c5d786230b4a04c43354c73814e31ca61ac2bb0722377c61a889f2486396c02282950cfa19fc55d4eaf8dda0a643b44e97903a1fb404b853c9beb0b041f28cd31c56193a696c787129e201c8168f41128a245c5fd8943175e252c49a8f011a5a2b6439e8e2b157134b6373896f1ebe1da2634c9fb07ca2782624cd2d13b92b4656889fa97eb43341c54bbd890e238255eca35157a299a0b6c581010a05b2588c9f513b60f945064ad193da3bcc4fb416d9bea05b463146c19622071401741978c463c420b6c7bb02da1efc508416d832e1b040b68a828d8300e401e87530e2a4a220b6c5810b4233940b681d5032e29a404d805f13f22a042d08267007200f43c189451296250c4a78b7d126a201c29f865113be1b6c2108e3b08a919464a18acf129624d44a2831f07ca0b0463f82fb1276025c04c867d0cfe1fc442d8ab903b61574757453f886241544e182bb0722377c9218be71cb619f433f81a100c61fc434f8ab90dca157439d876688ab163c10241979506178413385810b4233940b6809b00be07540cb87530db629a422a84cd8f06250c5d7894f100e2b3c4a5893513f2277c301831f07ca0b046008c7f05f626140e98099012e13342d1864f0aba12cc29f8d930eda28944d2828f00320d6410c464f8c9e2ae222ac783128a253c4038943175e2b3c5be817b88622a8c63c8a6913f2277c4e183e518fe3cbc1c8817b099a2fd42d14197950616042d08ce502da0754218809b0bc2065a102c307040a0c3a0cbd1970f06250c4a2881f122e099c5408a6913f229d45fb92430dce2f144e182c10592277c36d8bbd0e6e065a0b6ca850ca2026c360873719ca3cd43c1894b126a1154133803d150229a454186230c3e181c2ed8a2502da26946148d930dda34ca2edce991d251156672878312862ebc328841d01361b041428fc5007a00e471d87371e6a16942d1808908aa1e0c4a18acf14d22a0c4e189df1d9a3cbc2ed4455807200f422a45db8f0625344858607150225144a5893516fa099c01e85db02da26946cd8d331b251b0620e87b68ca3339420e8f350b02099c2f08783128a245c56882851f8a19445408a7517f61b02568c41d127f026c3db46c1950229a453a89c30c46187c3ab860715b519462d08ad082db1ac40b6464f9e021932266c61f0c460c7c3c38945129e224c4038f01102e2ae440e884901ea133416083710c062f921b8c393087608fc1b8464d9f3a2b641c9843a899b1e1c4a78807129624d44fe89f70c06387456c893f0dfa3072181c29d0d81026e328864f007e339404d87bf0605026e2c091750f7633946248a110136133474b85810c2e3cd432681d51e62292c2108a690f06250c5d785a501120bc44a78807129624d41338a8320aa270c1c882bb10de377c72d89851c9e31a463889a50aba14fc6c94c4981363cd44fc44cd94223d2c541864d14961604326809b1e6a07544fc8a690f06253448586170c0e250c5d785a5128a253c4038acf129624d45be875304ce277c18f83e5058234ec04b809917ea270c26686030dca264c624855d0a7e37ea5fac3911e8636140c98bf51bfd3d2e2c086170c9a026c79a81d51e631e0c4a18baf0b46292a74bc4210c9a3ac42c7858d23d9369e7f689ee8137339404d83029ad7451c4fe409b8f7e026c2c087bb22e921ee51f8a0713de28dc4dc8d6b1335026e2c08085150a) (ReplayFast.packedGroup 6 0x160c2c2800e8a6f01fc1a28b9b05d61a642cf44f786ae34c2279c72d003e12d603f835d0b9a42f4074446785d23ef403f90a488ab076c42d885f0fe200dc30f84b50b450c564458e1283ab04cc09882fa83972a1492e817b800e2a220b7ca9125462a32081ca431caa29fa003c581010a001a02fc31d1315001e54280070f9628440ea816f21fe001c31e87c70f7a072c02f8751062a27e40bd82bb0206270a0bdc1d502de43fc4fc80070c7a017c3e587511eae0f8c18a87bd0f8e05ec82a810382064b0a0bdc7871c222512081d0ff0a0a00ec46881030b1e1a6c0bd416f800e1f1c54180070f96284400381d508aa119c3e589f90396001c31e84cd00be19842c08a39007e05bc4a284f316aa0aec7f689c30dca1be44718a7482df1e1c0b7905489e704b41cb8945129e2d5449d88071fda3b54306860f0dca1be456c881514ea213442a88e31386448482a8823031e06cc0b481ef253513363a986da88cf3cd429b4455800e1f1c0ea8a83000e1f2c3de91230bc21b1454389df1422115416089f888ab0c7c3c2894f100e250c5678945112627e41cb83e518ea31fc5ff8eff06e60dd40c88049025d07560ea8a84884b25d413189b286ef0c7c4ef41d58b0e2a0400387cb03aa28421b8c997067225da149c293103907560ea80070f8e2a0a0eac1d503961ba43ff91da840b3fa4646876683ab2a0452580070f96284400387c71506072c0ea8311063e277c20d905b0ffe33141c78cb315cd07560e586e90b0207542968a390bc21e1c7fb8957128a0e3c1d5881f0c1a081439b87b3070a08742334205800e18f442c89df0b02072c0ea852d14721834374895707563fdc10283ed04d30fbc56d420583aa072c2c08787128a2d542c78ae7030e1ba44ab83a7000e163433087c70a5a28e43068943159e252c49a83ab071e3fdc1b687970bc2081440a885d14ea09a42638da51bf61dbc635873d1f3a076c04c82fe84d3270c0e08b0f05ce341c3618ffb18c245e2102cb551d46331437489170cee40b47798d0f124e369463541d5800e1f1c0ea863d1e61076614e81d71d2a11020eac5870b02001c3de87cb0f8e07540ec820504d235744e44269950e2a0c54086e90f0625145aa8cff25163312102c0070c7a1b6c1448421007211520ecc0070c7a075436d8289050a1cdc21087bd0f961f1c01c858f20b60e3410283111f42316454692171531075654280070f7a1f2c3e38b1d000e1f1c3e587bd03aa18f40ec826915461e1c4a28b551f9e072a134cae70382479a0ecc783128a2d545438bbf2155075620e80070c7a1eda0e5c0070f7a2a1a0cbc677141d001e2c08085000d05b662f90ee800f161c00340f99422289474589a4800f1604279800703a9026e07a818b06f100d676a8b34800f16048ba8007006a026c38a88d08137026c0b6800709e600d40cb87510f7e1edc550858100be03e43df89f914221e0c4a78807013605b40cb87510f6e0f8c3df852d0f7629a454190551386180c0ec41978a0a1d4401d86e30b1e3e2c0bdcf8f236103e650389ef0f06253c403894516fa0f8c4dc887b04d203e419582bb0722227c0d0834d05b210f414782130436016c0ac83050032175c75540f9946a281c4dc8e9f12f500d65258007013613cc0b6803502f6065c3d985810f7e072c02f82410e2a2b2434e849d0b1e124c3248e7f184a00fc07c81272206055c18381bb227909a64f78a07163e26e20cbc03502da44d40cb41d99bbe181c7ce889e832f001c01a8783128a33945be84f302f6026c0b68a69007e16343dd8a830f7e065c27f86d522064af44fc8a111fe6270c81b886f069a26120cbc5ef01f23e5456386e082f7026c0b68376806b001c04d84f300be00d43df81cb048231e455181a10f0e25145be8e7f071e09a201ac7bf000e026c3dd842509e6339402f87370d8a17844ef8a110f06251453489f90582250c5d78197129e201c567894b126a2df418f83e518fe3c045418a750c0605ec01a81d909ee0dc20bdca83099a05ea27bcddd09ee1bf46c7442589e6001c0b6809b127e339402f90b109e61efc3dd816d084a1e0c4a2894f100e250c5d78acf129624d489784ef02da109409685e106e2061c573437194d228444fc8a8313be481453a831f1e02224c3018df506e219e42408469177212d47ce437185820bec04b87f7076a212407a83708a6f106c8a644f3800e05b4279875115fe3ec2279c09b02da3c448b0803e876b20545f287f51d2e025c46342c981ea0de20b7ca11007e303c2118c731309040e90886a0800f16040039174802f465c6b58bca800f1efc54283b51496040c00b809b0eba05b45348a110a6e14b42c08a39150227e402f85e10f0625144a58943129e24d45d788070a7e270c003860309e60b2414b816f0f6e0f8c7808ad90ff6230441885591bba3e7477845598f06250c5d786231d9a16942d18563012a024425b806b08ba2382164c7370e7a1edc1f182c889e70c4476242c9929e201c327894f100e057c3b18ecc800f207c48b8a8114ea2f145fb8ef305920b1c24087f1000e1fd446088d5096e13cc2d1873d0c46208229fc89316fa2a04166832b057630d45e283e70a7d14de3ac837786ee00fa081ca4b0b0205b400b841b0eba026c42c914b02061d740b6809b10b21d6429687370b0228e45348a811422)) (q (ReplayFast.packedGroup 6 0x160420c407187860d7417480791c660214038841905ce066c12a87d10f72021c3fb8039046e2b1c007802f00761f3427e8c408fef041c923842d070d10661e187f6810f0f0c1ae82e900f20b9c719808500e2106412a819b105a410c0438f5d046d10661e18fc507161064083482d87860d74174807916b64102411c3c305ce0ba4489904300fe1fde86c8fc480ef0f0c1ad919d24d20ba4233807700fe1c6c6f881070072053411b8fc48eeb278477989dc8ecb288c3738a268ec732ec51b475985b60b5c08c82511e311b6e3158d4b0b46118c27a46d58656384a35ccf650c563622275c62109d51a662b88d008cdf00a411590ae8ccf2fbc76f91a5088519763ca86b50fcd17a61ae85c11b3e051c2f44659838e1a6c327c01b09d919261a78cfc8c47188430c89e9000e27622eacdd1019116fe50689db130230044fa45af9a522a722a9ca4714a617d4522404f9222013c33744eb99622eda0cbc37d07e2065a274c3e3070a383a17fcd3b24420bfa260c963148912fe516848714f912f64ec83f11415123e50c85fb140d11c635a8b3a88af276c4d8897313a23a844e7442fa4d200ba209cd871d3d0a962e6859e85071bec806427f828a0612104c1c9005d080638f8c5683fb06b437c8d6282df19fc49d40d99c6a01f471680cb8936167a054ce1524a502963fe88c50b4a168c6388003096d02860178b5b193d005e0b780a50b7e172c2e885d501420d7c00c80cb079a1f5405486b1002e188c017807101b2070c6be827f0daa481c875401786be21f405f83cd06be03640fe82a51dd21164143828b0506101c20982111a7a0684857801683fb01c413f800f01b202fc1e6835f03fa080417380bf0f7e34f401d875b0342082422c8409002e2b1c154c4fd0db90806038827f01b200b41e6835f020e47ec1048459079a1efc2178f5d240107f69138201168102a6065816f014a172c00c80a9055200bc0fe807104fe003c22b848f08e6139a0fec35f10f902a6065835f10fa05bc4a381c3005e06e41af80190432032c1e680a500e203643248651015207f222bc3cd0a4e1e7a0fec48f007e12f433341ed800e175a054c1fd015207b2207c6b116e105be050835f00f205dc65b40cb814a172c2e891748153103c47e40a581420d7c00c80e517aa0294679807d00e205c4054816f08e2115c25f80cb0bae055405f8e2709d2488c29282ab005d032e050801906be03940388cf302e211c422b80ca897f39842d7447180320d7c05080e500fa016c0528bd508e2055405f84bf055200bc2b5869909d912fe050801917aa0d7c072807d02aa02fc10c894703322b9a238c0a9014200641af80e500fa2f542eb416f814200641af80e500fa016c0b78d370aa6152435c869909c90c166618a4082df00641af80a119e605c422b8bd502de0c1222bc1b9226200fa182c01906be028427080e482df1624067c659000e1972054c0a9014200641af80e500e201f4052827f019711cc00740a980320d7c05080e500e201f4052827f001e0f345ea80a90eea00ba054c48f09d2139435b856b1fe21e7a052c35f00f2028e0bb89208143028405480a5019e0d7c00c80a30b12003c0dc9131007e1304272856b243d028e05080a9015602941af80190146032c0bb816f007e188c247800f037244c20b7c03d217e003424781ed1afa00ba051c0a10afe05bc23b86b9019e0d7c8e48920814305bc35c80cf06be006405080a701460c14238805b00f2032c27584bf0c9e115c34cc477238d193e2b78571007e103436a44578032033c0b786b90112115c27244eb879a09fc91391e5038608240178459091e394c25e8cf0897f0c140b786b9017e022434c447181420c140b786b9017e033c044835f1242360c0be8698860b0d7c18240a186be0284182c07d218102860b786b9017e033c044835f003202847e5817d019621f434c40bf800e02fa050c16f0d72033c044835f003202840b8892100f20c1422bc4ad06cf2a1478d8a4a860b054436a86b901120c148f2848f09ca15c4293851f06ce1a641edc3cd0f3d0c160a886d502a61ae435886b7011209fc65583db09ca41fc18243db84fe02241ed830586ce1a6213fc1b9079a45e20b7c0cf06be00640b7803b0152029c0b88d8d206a09fc006907484ff033c1af816f02e2248403c90350152029c00c803b1c4e4794182827f09d2070c1728471005e15c429383670f3e175a0b7c0cf06be006425f892109d605bc01f84c1097a193c00480a303da115c10c416f819e13ac1af8019054a251c10c81b903c605bc0528e60897f033c1af801900fa01c403c80cb0db6479418284e9097a12fc01f80b5054a494236dc00d037231745e7803f0c9e13048394305a3ca123c58a802f05520c1236acb15215200ba333c56b09cd033e1af80cf05d2199c00385bf0b9617442ea8089079a1a668bd8943175e330c5298a711eb2298a333c5bf0ba217540448a4b14d22a143c18943175e386c54443058ca2086422c830503d9194601e8039054a08645c2845889d70d7c00c892109d613a40bb85250c472c548a1802e82df07b401e80390c45005e0b78a75150a40b400b464f801e02d431ec1b903c2085a311c4c50c3f002c05a45d799862a1a2c7c29107ce3b2a2c6c331057e4182167c9171fae2d5433b8bf9059e24ea2acc1c10a7f) (ReplayFast.packedGroup 6 0x2a607c8a68810f01d441a87190e2e0d145c78fb718ba2f547a8805717fe003c4468475010e10840548d2c810f08d401f87510dc501d671c87170a6e3eec4468087068a30245c7807505d1021e29b87171e4638e438a84f7010e3a2a7a5c62b13ae0fc4504408780fe1714043920c89ef14dc38b8fbb09ee3d2c79187151ebf14fc2eb4f4b8466070465490f3085913de38a8f231c7213dc7a545379c723d5c27b8f571e4638e438a870d1ebe14dc2e287e69ebf3d7c3f34c13950627e452d89a5130a2844534829d18253d7e7078a8900fe1b942e2859f0afe2a1c34d90d7071e303c7364f578e2a3c8c7454f4b8fba175a79fd08f14213cd64458aa39546292a798c715150d3c8e2c0886f017e1c5438687e30e321c5c3728f351e622a5454989fd1e7e3c8c4e34f3f86223cfc6f689a89e7f0cd419c8a15220a2622798c58710de001c38a87e31c72042c4fc8a39150e2a24525917b128a250c5aa8b3116ca3cc279ac5871472292c38687151c72042c00387e310de2a0c5428a890f0e25144a18b3116aa2d944fc8a871e633bdc3068ed515b635bc6484f17837649ca788c7b5160a2c323f1ce3901fa2b9c5e780070e2a1c342c080850e2e434c3f14ef182fa174433a4bc78b6e2f1a774c61d095131362d086610c3231346d54edf82ce4aca3d6c3fd19a61eb2766cca9156131360038a5e988312d40174145803e31041ae85cd189a05142c2857f01693b1603e92149d77001c3e18eab94be17d45364315862a3e8a3a3c3d505d100ce01880330e8d039e18480e701ca495c03d81829d43153c5864e4580fa3912063c5c9018d3a7e0b1866a91db2bc44768e6c9d2f26d41f889cc8c47276c31189d699d7287c5248a47149a33ac5274aaf805610a495e43d786b62aba172c12904be0b941eb4e9592d6242c20c4287850e07aa745d151147107f61938ac1074e07f44ad4e618fba29a26facdf51cab29a42bf8a390be238d62c38a5a9c471d041254e1b9bea15fc2c387cd0bad38462fd8a389bef22ac7524df58f9e15fc51c858722a11de66fa89770ef225c26facdf5065a0ca44cb4df5936a0ccc4c84589956243a42c44de394ce29ac3738a6c91a7271c46989c0986b30d45214dd1a0ca2ac26dfc57f0f9e28e42bf80851b1d36962f88a5a9b1f095452d4d658afe28e2681c309060e35946814d8d8c56292a22fc45f14852ed60eb89a48827383c4f88a4712fa26ec50489d708262ed26c4cf5b137510964e7842513dd361e71189c09afb0ae44ef4d77a016296a607cc0f1495247614e875d123935ae6f189c291a726dc77989b88a7314e4111887111a600dc318851290031e0c4008ba084a7116406682530709033606682b09acb00240f34d5d935226547f389a69a9f0f9c1f483932239304e1f58c131b0e3b2a696c4cd15623ac2694c9bb1a9e188400389cc8d73024c35c4d07801a3aea03ac07517fd33fe34e8497005d33ce4b38e8699e301e41a182e899cb187461346478c8e437265dc20905cd111650d83a70dca1c3471c8a97157e257c403844507c632a409187b4818f1e5435987e680df031c064804300dd32e67b982db1efa0b7c15f83a51c8532de472894516fa019c37e88e100ce0cc47be868b0b1a0b7c08e8e4298cf19ec0ed4077807601da4b1c9631416319c4ec447f8fe211fc56c4cb18dbe154437045898b12161c63fc6df0dc6148c2844c75874e3fd25c6c3471719316620b8f3e988317341ae807d01c930d62f88a64983313149114c0f8c56296a216c38b070a0534216431785720c5a5ffc34518ba071c5ea8f51173616ac0584bd5868a3d4401c815120ed2f3e119838a9797276c68689f4978b16142c1800f093e37aa5dfcf77016205140954b5d8d3e1a740e48b5c9773263c39c898684c309840e64bb7a2122a5a39ac2610e692e1653f8a670c3a2962204c40907092dc62fd8a4496c31ce45494b4186a634c458a842e967725144a18917166244548ea4b3594a629544f88a4f128229122efc59f0afe177a58fc51f0db92c3e0be85d119e52a9e52185fb14c9298651f85fb14c12a963158a62954727e450889df180226124c5ca5f14da17d454a493f84a60ac2493c9f10582275a489c3431b3d241e7ad8b251ec923f60d380011efa0b5c08c8d6491c7286c0038a0a91a31fc422e8596918f1e9413d87a891831ac439348a793d23e5c4eb42e38d5a240c24f82e30b3d227e4d3834f13c121ee7ad8a4a8b1704240c2812a80ef00f4216407180ee162c038482d96c2241a038c7d114220f0c03b807100a60ba2038c0710f9e1ee41a2882c90df1604042484d810a1fda416ca89130a292c4ef84eb14d101de03b8823810a1f3c3fbca5b08cf28e412ac5f114d101de82083c300ee2d6c394807f08ce3d143c880878d36167a03bc08720821f341e182550fee20b403b802f0e6201fc1198f8480ef01c429485270b0201dc00d88230f1e13b2416d0410f9a1ee43e887cf00e220b42bf858100ee208c3c78b9b197120b6563871b00fe409a3fbc7cd0fa2229c03883c30f221e342e482e708ce00740cd90430e3608dc140821884ab41043e687b90fa21f3c1e18fc50716053412a82e90b023e9a20cc985150629a460c8a2484ab0e2c0a683451f661e3c3c8842d007a3fc42c1857f0b02389c7d38f990b3d021e820802904b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258661489611f2d258e15e81b292bf0fd4889495d868638ca072c07301c925467c4878a923b30e45e0416f858605ba47cc63520052236446814b0011223602a814b001520d64a18baf128a22cc36d8e3d000636f240dcbe5050606bc34947b7804a147428b85991b9634823d8c319057204fa3c8c3f10da91e3e318901e8f1b1a24759415182a202c23bcc627216d1c362b18f9d1d261dbc3a0881d05051c263198b628b8305642e0465d869e1972368cd691eb11a862e687948d371504137881c8d2f1bf40d58df28ab315646934695a32e2ad2338c60f0c1a2f944098f250f4d196e37e83a3035e356232cc3f5192119563a085d987e61e9a128c32f1c4a0b6c16f8e430efa094475645cf865e372c34891770e1209447d5459d857e018c16d45999c3a1a3c34681a708fd162e71c8b5c8b131b44369873d0e763c0a0ecc31b03b116166ed881a862b0c4c18a44138f42104a2b0c5a11b6515261668ad28a03053c6aa4197865231d2083c2f1032d03ee0038a5a801f03ec007405980b2003a029c053001d0146028800e80af015c00740418082003a005c00b020d002600481068163002405840b5801202d2266c9a5130a28945418bad142113062478a0a888b3cc4658436193862a1451c8985142243dc91289f886af06ec10882130d6200721a5cf49180d0ace01e8039019e133211ac07b1785067e00c8ab2830b3c8c38a80751d15042638a8f23030a01d60668bc50d5e01d479187191c721c5438686e50afe16142c1872d001e06ec35085990b3a192467e831106c204243e18a87033e254210ac5f5137d067e00e819f07b24a342c5879b0072256c4af82b311162ec4403821503a619c44ef903124420bfc2608cef1cde3c9c504419f846a08cc3a88b99033e0f8c0e9834b157e256c4458fa30a0217d44ec434b941617d45064109819a1abc2c28583001e06ec350859919fa0d84324872d0afe01d479187150dca2a1c54481091376275c50483f10a910426084862b12c626f2084c65b189503362228f57019a15fc1ab40cd8e2a2a1c38687171c723c8c08484451eae0d2c2c480cd0ac201d4372857f23ee173c31589bd105227ca2e7d28d195e1c2a2c4c5c50b0615fc2c2800f023e162433a85790a8a152c58645898466162409180f7070a197c5828ea08b131ed4788854f2471047e093811f179d0d2e066870d0e2a04243f340cd8e1a1c5c71c8109088a01d438c87dd23520d2c2028e9b21a6047c06684588af7453c51c456182122a22222c4450fba3c8c38a8a8709e738dc53444458e2a3c8c08480750dca3a2c2b08e0f08e613cc2bd89af14360c9c222853e8af71c5408486e51e4601d47458af10ac32a1c5088a89138615261d38e6d0a6f15fc60744f78bf6290a279c5cf153911ce74b89b086cb277c4d28a11121a27e2152ca0b141a17d450c423580120034705803f15fe11ca0c2c7c30bad04263e181091e461fda084c57f046a1f0c03a8f231c721c5438686e506ae0a942e685850b06166400781850f1a003c3e180751e4638e438b87150dca1f1435087790336042454341858f8a262c0c28a86854b1c343e18715046a1f141ab80751e4638e437285850b06003c15286950b3a1e541a8898b150e06141b28475883634d21b2c3d9177e0d94211858a86cb1edc18788f90a9e11b2152ce3906ca01ec15243658b06161411a87c50e1a1f0c1ab80751e4638e438a86e506ca160c2c2800f150e262c0c28475016213cc20d83e3251a1a5c3cd44f38f1e0c2223ac03908461edc3c78d02830b042c39b87530ea231ec01f812d08e606149468ca11946158c2b0855d1f3a2812239c0f70f690d96007870d0f8601d47918e390e2e1c5437287c50d421de40d0819903362a1c08487370ea61d443d9803f061e455c94689c30f36256c4ae887f126a31bc809418594da26fc4d08f4f1419042637185090076153c0c2885907b20424095805b06ca17d44df893d13e90d964de893d13e50d5e83686ad0b92127c00d8e30846b01d471c87c5046a240c2e4849f06ca0c8603d859e846b15fc38687151c723c8c03a87c30f8a0c8403d801f06ae08d48a9847307b204aa239d1530b0a160c00780b502a21ed2210ca691eb2296a1abc70d0e2a38e479180750f861f1419085cd150601ec3728159024e047c2cf8695093216143ca800f06222f3c543928d0f36257c403929a86431b9419085528167015c0594321950e35845418db311d623bc5aa893514222afc48e8990846b01ec2e680e0810f33ec4bb89970642274203ac0751e461c5c38a8835010e08d47dd87c306ae3d7c0e088e71a6a43cc0f543578ea61d4436b803f083e0e1211ac2350f1e2e3a11ac235010e3c8c71c87150dca10841ab847308ea3d7c0e08d0721ae15fc1c78a871e6a38a2273c1c1033d11d63e1807488e701d43e1842106ae20d411a808700ea3c8c38b87150e1a11d42398aa109ce17242eb44e78036389c2bf85d688e71c3438b8075010e10841ab8475106a08d400d84730f2234dc3c887b11c4e19542c44473906a08d400d808700ea445c3db87910ea61b5c713865903d6067c5584421906a08d400d808700ea1c5c3868fb70f2a1f1462e869b15621f0c29f85d908ea139c23984c51a3e108223ac57b0a9210865509116846b01d47918e390e2a1f0c6ce84f30bad) (q (ReplayFast.packedGroup 6 0x62c15a436196aa183c82588930576018c49d80f502720d821f3cb55073a00c4825851d1da633144498b7d057631bc16e833102361fec40c8849106221c40ba806312760d8454482c987f20fec72382c886c33fac1ef85e51c8d0a965aa839d025e00c43ae904b0a3a3b4c662889316fa0aec2f085fb0c02298452187fb103220c4438816b018231bc16e833102e903065aa86010177412c28e82bb0efd00c6097889316fa2d541ce879705760b341b6800708ae16bc825851d08da02ec58c82d90736093c3fd8819109220c443880c109820a94662818f01d6011401880f50bf63b0405b878506c22f42018c03107d211e47f542a594be09fe2fd8a3c81832df45aa800716c6115c2d7846d01760e6c825851d1632093c01389250cc2164c47f80c1142a0a9413f870681832d541ce84570b5e2df4003846d01760e6c825851d1632093c40c887111263314060818f873a0aec1ba8e8504e611e2060cb5508ae16bc8258b7d000e2d8c23680bb1632093c1cd82bb0a3a164c33088ff1276063c6b3839d16fa2d540038b6308ae16bc23680bb20962c64127839b11260aec28e87fb1062206443882d90b2633140ba887908ca215c0d18787129e201c4a588cb10061be456c885b00b6380c52e8af721660a746c2844307ce03046cc4af7941e1214502446596aa115c2d7904b16fa001c23680bb1632093c1ce839b0a3a206442b81a308ca38fa05dc39d20961b943cb82cd0656351450a84c10df2283c2bf88c1141202ec502477f845224ea353c57f14c116be3e58b6289071be451b42a596aa412c28e839d05760a9449d446d825e2a12152c67f0dee0a9222bc7c716c50f6623686a2854b224c6d486c91ace0de213fcb7d073a0aec1958456825f04bc0bd8b5520961dfc3e187c11d561be453385f514b108a61279125034504be0978a8882f704bc0bd8a5b025e08a413f87c3065109fe3cb8a650b5e171427b4229825e2a2400387c309061a9c75582a516aa0e740978a890f8a1f0c3cb80070bae160c825851d0dca0db416683d911262df415d8cc51da634742bf853f0566061c5ef831106a20b641cd8af700b62064250887118724a6410e819d045203ac1b9802f07c604ac13f830e97bf14fc0038795196230e489a84a1060e06643514795843a067462d837289072df45aa8482854b2df45aa82a509071e54188904b09062c62152cbdf025e224c5be8b55073a1e5c15d86a70d5e2a240bd904b0f861b9428e8ebb198a3b4c67782d921120a92677cd1d0f2e175c2c1836d00b6046c2cf88190ff6128429f8871109230e40c39299043a01141b98b11027217d407a4bdf825e2f7a194c5f514d104be19487dd0f5608ec19485c5025e2df45aa8a1520961be43728a0f19de0c4467e882899df0b3458c81a10d3e1abc4c547ab8fb20ca23bfc5810475179601880f4865329a4753823b810a15ea097c23b0bca28e42c08329086204bc3418b7d059a243a097c23b0afe1f6411d86b507d610c43d08797059a0db469e85531c9a25b4403812f175a46da097c32916aa2afc15d8b7d073a04bc18884579f5624ea097ce4d12da201c4b38bb111162d5455f889307d63fac11d83290bca0e745fc83df0222147415d8e7b08622df4166836d0d423ff42df8457185638f447e85f5025d17962c986050bf602143ec8a5689a31b246af432996aa2afc11d875d11260fac1ef81110a3a3fac15d8e7b073a2064491870709a21b243bf423b96aa224c1f583df02222afc28e8feb057639ec5be839d19de011440c881517ca215c438882f10862a0c560823b18de0ca403685fb01ea00c4723893a8477062c0d9811107d60b341b681ef04763a8c6c28479115200c43a08b3101ea17943d54cef85b20b74193818b150620645608cee83471a1c0d14485893e170c2cf41158d261a3c2428ccb1cfa04541248be499f70d347bb4b2f93d20c8c4d74af582022bd24b7c4b71e35212e2e5884a8e671e0c597876e8e571a743958732858f19ec16389388abb157439d896e99df215c0d948a1835a0cbc1818c6d049239f4405430390322054450880f06060eca08ac11502320322657c00d187112f63d284bd0f4d208e04288231d1512f67a584bc994715c424e84ec9827304c5444ca188ee3a0a5ffc5830a7e08cc61c8cb117fd32460a6800898eb14fc1198ae1179d30e636f86e10aa214225ffc54d178748e41c2465f807a00e432f468187e21a047514abb86b633f2048c091011a2aea5dfc38f1b2d2eb61a886a0971f4904544901724822a243e18b63800e13ca25ac35d0b9a12d4722494982262b6a471c9db14e60ab456145b98b6a16e40aac1551985225e39c8fc283c7394c01f90a903c63802425c355129111863c7881d1e4a212a1c4ccd9071109be3b3876f048e09bc3f940ff8c32188447140bb85761e0c4a28b7d16aa164c8258cc51da61b9437c86ff141e02ec08d860105ba03fc50540bb85761e0c4a18baf1296232c4a2889316fa2f9440a8869105e215444b817508c202ec6ba489785761e0c4a28b7d05b20b7419781b3031e35d20bac06d000205d2230c2bb066221e416b87ed031e2ad205dc4b108c2225c05d84ce8c5b18a4316882095a71cfc3178b7a893312643514ab3805a1ca48374aa18f9e27660428e8a937b1be453a49978df23fb24c5c8291369) (ReplayFast.packedGroup 6 0x23645f285651dad072e5988c930c560f9c2fd8a7c832b250c598894516aa2cd409b819508be3d6c5194195959e2cc45b2819513e617ec500419599260b046868ed10c560de440e803514bd04de53284f7153904b60be81cb0ba20654263801708da277c330858119561f7c3eb812d1fc600fa096cb15025a2bd43c289431662252c49a8945026e280450189f1132a27bc4fe8ff916ca18343fe8ab911be159430784c0826f2b3c59888930bc20d541608a891b023b441fb9069026e2b0a0cac1cb13be11b40be85d119562a241aa8b150a62099c3c28943159e2cc44a288930bc227e41608d8120d20fdc561813f026f02245b780e3102e00dc03c884910e224e40178195047a38bc087c37306f6043c09b41cb93be11b43c086170c7618fc01f87df03f2072c3eb8a9d1b5e28041db8407197907e61aa863b0c7e00fc3ef85d102fa3f2c008861713be11b400b878115121e144a2894316aa2cc468687a50f521cdc0fc838f162a0edc3cd9087222a02fc67341f987c61e144a588030a6211644f88995051e201417b81f88a63101c1c2827d08b1134647c8baa89833b6456c40b582fa15fc42581530c3e02d402b446d88da0c8c4ef446d802e2692232c34d1799115e161854287cf2ebc2d2809716622d943d488c705e620f21efc41f070e03dc6e4439d9a5226fa1cdc03900762f0c2164379954a294a1b0cab103321a7a19ec6e71bf50cb60e382e685bb0c1c67d830e859305f41a385d10d622c3c00c89211f9a029c651802f0252194401f856f1a6e3bc215ac03116910abe7f0829383722ac2122c1c7031d081682781a3837214fa0c7c3cd237105d600f87d1096905ae12087150d3a39a429092bc82733bd414f41118ed2081414940f580623942060c6010bfe206205ec69f017706ec29f409f922a2554347879b03420e3c8cd409b965a30ba018c0311512026c0f780bb0c1e05d204dc09f01362df41668d450272068a05dc09f01362df40f78175073618041958a0b0b02281a04fcb55025e026c825851d017a093c05d88930576285c1f58feb07be044440c89231276093c34386c90e0d026e05d809b017a224c5aa904b049e147404f80c11fd605d40d684d11f59030605e8b552096147404d809f0576218c3bf409f825e02ec549860b0fbe29ba04dc09b017a068405d812f11262df45aa82bb20961b94127851d031e0304305860102220e6c09c8e85062226940c582af0fbe295c05f821b128e0044510809f0f06299c0d9894b0d4a215c465847711ae14c2060c0bd16aa412c28e82bb02721dfa04fc6871275026e05e80bb025e224c5be8b55073a0aec04d8a93131205ac82580c106623c246668879049e14743fd881511fe0ad4424885511ca2fe40d9894303162cc41bc8ccf01e9026e3ef8245013e07bc16480c116aa0e743cb85d70b26027c0f7904b0a3a02f4127889316fa0aec4bf8a570662333443c88e50ff6205415a8943109221545fc809a859304bc5aa904b0dca02f40d080bf0d3e0b2204dcb310366333c04d42c98bc209145aa87df209602f459e864b0d8a16048bf868b0592181494a42c996fa0e744bd833110f20ad65aa904b073a147405e824f0176224c5be82bb066233343fd881911fe3eb4424887111ca069c94c894301ea2cc4667424596aa04bc3ef904b0a3a02f401882bb14de182c3bf82cd03de3af20d1c39b02eb0aec05e8b55209614743bf4139817a2d54825824f0a3a02ec5be8929065e0e6c1228fac8183030405ecb7d05760e7416e8c6f0176224c5aa904b0a3a046c0ba8683017a1fec7d68849106211b4198893b0d920dcc1bc8139008a068c07a424596aa412c44982bb1276218c3648fea817b2df415d839d05ba2d5408d904b18de00c40978893048a39ec1bc8139008a02f42fd926301ea211c44782c915360fdc1f582b485932df415d8b55112639ec05e818f00622f9c1b690810fbe4a5c50d40bd96fa0aec1ce82dd11262d54825824506f2011473d813902ea046c0c78c6f06221e5c236832f17ce0c6419889a500da20ac42180f50bc217d405e89db0fbe274205ec0bd140e1f7c2eb42b590c60cf20bacb7d05760e7416e8b550236412c28e8c6f025e24ec0ba833100ba29ec152ce7d21b505d615d8b552096192c3628b7d073a0b740ba8a74834717ec036417596aa0e7408d904b0a3a224c15d8b6916561fec40c8849106221c40ba92990bf60d820c7c0bb150502f629f81bb0f2a460a05dc031025e224c5be8b55073a0aec8258cc51da61b9428e86f90176164c0c785e10c02068c63782dd15b21fec40c883110e205d419880bd065a2a6c53d89ab11821a9c5158a51043e39d448341a3831e2d54018875d1da6412c28e86011032215c15d893b034605ac544418f8176164c5aa8031209614747698b7d059a0a940c781ef065e3af41cd866111fd063e15283e716aa412c37c839d1da63314449818e854b04bc05d8593106d02ee5aa812f056a00c43ae8a3f006a21a4421860f15360a941ce904b11262df415d816b01760b74031836112760b241ba42b5854a2d54018875d20961be4769839d198a224c1f382b5148605ac0c7c0bb02223a140c7818b1e7a21b205dcb5501750ad61f38b5520961be41ce851d1da633144498b7d0576183c01a8819108621a442b818f06c20b6419781b30002))) (q (ReplayFast.packedGroup 6 0x79c44687b48a47410c4418b210f661b8c36f85230e69220e0cc81e690f3001c60482eb025245bc95683dd1f6e1d4412b905d0dc121b6554878489bf137c2cf45e58bca29b2431c1231119212e15f8938908f188430c87f381f62a2209ad18914d2001c52d8619149502ee3e887d7017604d438a8ac70e36065403f90250bbd0f6e1aa8b94826b0f6c05d41158f7e1f5c3e887d5230a1c54563871b1a6201fc5a084491e8a410c7e240bb8fa22a143ea87d701760ef42c087bf0fa2461473f86e514b6045454140bb8faa2a0c05d87d70f7e1f443ea81350b022a1452d89f91d7a007435d81150dca073e0e7879e82bb0cc44c241158faa1f5c42587d113861aec09a801d130a04540e7815d021637220aeca25022a10c40ae836d0fe5073e1e78451089e073a3f9c78312862cc453485630c3a2d4493b873310020f8c1a38cb484df2cfc534415d822a07bc1988ad30f06250c598894b126a29a45128563180e18745a887330e8220042f987f302ba09bc1248f87175504561988783128a245c4a6883f16fa29a45128a75134a158c0d680130e66163408a41358f7e1f545418a890afe02dc3e887d7086229a45428a2522ca292c3c188011286045c5988fa518861d0409a816681771f443ea88471cfe1b0c5a384a101763a0a425c7bf1511028e03d80a2908f1c5434e884389423a3241eca7f15223ea454b48378b3e016c351879f03420e3c6084491865e12422b5cfa914d9028e1af80a28a8f1e1457e8692892306b45a1425b874e0b7c665805b0d2211dc2cf419f814e067a072c019069a15ac01785470922096c0f08bb301c9096e10b825b043115ae24d856b09d920d61a6892090570ea481189568e9b1d343cd47ef8df20a747a647e38e7e2ae23cacc6b1baa372a3bfc3630d4103360668bfe819f00f401c80ce8d371a6c5f2470792fe18644c046f5950e29a44c289a515be2842215cab7085502b60568f508d9347845ea90a28d73127c71846a7846614fa352c35d0c3d1a1e1ae86a10936137c620442b9a1210aa32fc6e7141d03662e480d881b7127c48186ad1c62167c5e280da8bb7058c0af85da8c7f106c3f78b8a8c3f01f4886853e8bcb3134527423d936a26c411e89ba8b7f01f41ac90ac88db128423640db81b6006a299c5871261038629980e08b0f1aac1a08dec8aeb0f8c5a84209841246ea2a1c5750a551506803853e8a6324cc4848ba11746301227bc07b0255025604a87ec89c7172c2cf44c1866e0cd44c1820513450dee5c7837a891b00f41a38e53174911b639086a487cf06a41d68f868793312c544437b96c22a321bcd27916990cee37b86f517c908e669f89ab0472279217bc1c115f50b162df8a4685630e94441427d95e228444d28a5b1e663d6a121ca4b14b61ae44c2423d89d625c207fca0d01fe28220fcca7b1fae2a320f9cd1f09c505461858151060d07b663d8306837f1b8c2a78c7e816b02d42c381bf0fae02d42bf8e8a837f06fc05a857f22e9038e270853301c500060008d568093224c1608ac31a1a0fdc6c08ed1027e15046ab8037009221c449d8c9906f6090c71741cb968a49da0dfc0b50b0e1f541ed8355032a1b943df83cd08da21f4173807916b606848cb8785128a250c48b8b310d1e2a245c284a8816b02d43df80b501961f2c0f6412d89c20ba2088c27d127d02d60968581025a02d44ef846d06aa131c54481110f0e25144a181bf21c604140f98da916622b3c7688c93175e2ad45b2867f0ffa208446281cb0fe907ce8718baf166207cc51a908114e107ce3108b8905e616920dfc1bf071e2c541db84ff0f0e2514449929305820fdc6d783750c2e03ac2f741bf8f0e250c59881bf146228d43108bc11ec64a4a0dfd0670f02438c3c3894316ca2cc46498945167a2ebc263859708ee146c0f982c125262bd40fc81bf017e1f8c34e41f984ce0ff401f87a70a0a1cdc83c41bf858a0b0c4108ab908ae234424081be83e71e1c4a18b651662324c4a28baf159e3b4455a8e03103a1ff455c88b7118a123470e81cb812e07ca088c111032b0f347e48dc8822311b405a878512862ebc1e689df15120d540888a4d067629ac04c862110fa01e486f83e714ed044600b846d0faa02d43c2894d1216250c5d78b31129624d41e689df151202dc21884c70f3e1b940ca83fd07fe072c39c81f91342291c5b281110ece236428b856483f31ce477141cb949e29b46d58a3d16ca180c3038ede832b3b946d587a8825b02d409680cb0faa175a065c5cb00fa46ac0658b14826f192c4ab412d816a277c2368017025a0f248d58136825b02d44ef846d002e04b409bcd3d06aa1e144a18b31026e0f340ca8afb10fa01e40e5879f16b61ea48218ea8832b1e1469e8195039730d4539419592862cc46d787a90f4a231c5e589fd13e627c44f783ff0e7e1ce43fe860311aa20d209bc7810fc104b62e5807d0196441205ac9df08da005c0be812d0fae04dc01685110ae21f7c77886170cbe0ac405a83550f0a250c0ca8b3106da0edc0e5845907c61ea455341cb8f0a250c5988a6314a62a7454a90c31926231c5698f751c3e20d209bcb15235604b433089df08da005c26387df06aa1e140ca876b026e072c5188a450bf6294a0e5c78512862cc44a58935192628e45b281cb133e298c52f8a590c1a183c7fc86f9103a) (q (ReplayFast.packedGroup 6 0xc9c0c9876f0f2a24cc23b851b12322de46b1868f0f0a04741d1877d0cf619e43c68a85102a0b6c3fa8a3900b601745c1859e832706b419381ef08621b9437c851d0dfa2a1c0c9893310ca39ac3cf838f022709ac0894193853a06b419381ef08621db463586e50a3a1bf413c8a850f0a252c4018e6b1c0e307c089d29b05be064c08981dd10ba205213cc6e508621e7c3b087b9071e09ec544929b05be1cfc1fa894884d32a0c14e8a75035a0c9c21888ad115e22a4432887f16f224d45988e6b0f0a1db46358279150a1b9437c851d0dfa03345438a690f3e1ee41c78a8905be1cfc08d902115b5023e53a8a83035a09a4047832f115a22bc43f8935188e418c1818c6a865f2a0c1348a75086203340478a69053a0c9c5f7832f110224d43b68c6b0df22a1c3b087b907e22a22197ca8304d229d40f78431019a023c53482b9053a06b46cd8c4720c60e3c08e8a870f3e1b943dc876f0f2a2a24497851b07e20cbc5988b9315b509a615c82f1064e0b34541829d03de2a146a089451296253c48b8b7d126a201c6cd826914ea06b40fe8491188e2a1c1c7836f17fa31aa1b7c11b0a2e0dbc0138be5120218542ce85950e6909a61668a83150a0bc40f78d41129e201c4a58935128a2df434182690a6a450462383f107da0fbc0d083d90a2e0f221ecca89000e1b1414e876d18d61cdc3a486e50a5a0f6436e426985720b3454182f103de35044a28b7d1b36253c403894b126a2d54193829d15023a8c543852f0eda31ac6b992410e76147454480070f7a296c3b08a690bee09a2297c2cd15060bc40f78d41128a2d545408ea3150e253c403894b126a0c9c14e836f14d214bc61492410f7a2a22297c75f0f7a2cdc54443c994ea2a1415c82cd15060bc40f78d41128a2df46cd894f100e250c59888b3064e10c429a9141253624342a483ed07de044c3fd8ad915b62124297810d11e60f2400385e714b514d61c783a71cfe2a1a1e4c2f108620f22047c29d064e10c40668a6906de22bc49a88ad10fe06b40478c4720c630a4181c38f17fa2a1a066c0cd2195023e3af8535035a1a0c28b82b9064e0b3414e81ef08622464432887f1116358c6f3868f1b9607ec703890f05b6366c08e86790f1a132c7908dcd1a660c0c0478dc086df19a4221811d0ccd0cbe19381ad176a0fb473588611f45096e51c81eb202d07ce3e180d594d202060038a5b0f72020205fca69000e296c040c5f5150d01ee4fc82b5138501962e1807b14ea06b4263859306621e144a2894b1286245c5aa8b7d10062cc45b48f1f04b601942c68ad9004e2f945088e7d10b621d445f86910916001470182b910721f2c6ad8a8880f70354543807b093e02dc16680bf14d2170c2cf8bc50a7e3a044d286a30102066c09480f503e502fe06a8a870f020cbc05f8e36865f01ec39340d580f6035439341f3871627e206ac6a90d6201ec24f8331059a1e244a7880701aa29a42e1883681ab2a0c4d287810cc2035475e925a81ab1efc3cf8bbf142101ee03d81f30eee03544c281f314d22a0c4728943175e2cc44a2881f11660cc437284c70e2a2d6c3948a81021615fc5258c0d1512001c52d86191eda3dc47ac808d178a14fc4d281871aa2179c2c485f301d608741978bf513f10cbe5be82bb06de21020f9c0d5130a0cc42c081f30e2a15fc3de8a89181e13520f9c0d5130a0cc437282cd150e121402d893d13f21b942428e810f0a25145aa853f0f3602041c78bcf18c1035624f85cb0b3e172c24f83210eee08d471c8a83065e172c24f857f0b061ae406a872b0ae207cc655432f8b9608d471c8a81093e0c84543858114b61b9435889a5065e1e144a289430afe2d545988a4b157e3dd450888998f962a22190c32116b508067538a8680f7127c391820100f6138a100c2010c9e1dde3408e888c9f1aa424f85c30aee2f14327468186522a1a153c0e5054e00fa339d0cd1cfd14de3bb845882f70334508412f846632a42a68cae819b08ec3e18a89019a29d409787d915061be42c0853711d904be3e18a890476160452d817b13f24a5c09789651eb63c120bdc23b019a05ec2c08a5b14ea0e9c3e18a8906da160c33987d9069e2a0c2bf86f91582303c525895b12aa39b45d88b6d166222641f183f31cf21e9418480410e7e02246a5888f0b52118c3f84673847603340bd858114ea0b343cb89a520721b945ff427d964a33220bdc0cd04761f644378a5b0f862a243258abf12aa2cc49208f971e0903361d387c3151208ec2e287d9019a07bc396864919fa09f4920817b15061a044ef427d8d5e01d405e417b913e0df44c380b90cd9033613e823b0fb21f0c54482cd0f2e2a0c4d2817b13f21604066867282f705ec6fb4673a48219ca13ec23b0f862a242c089df04fa3c124b8c9c500ce261a4a3c04305f524fe6f08a749263292c494caf11eb5234e46989c4850f06b418b41eb8b2602148a741e983d207ac14382891a6924964ef831b1349248e0038d8e92431f04541491d9eb2292a232c46515610436022810d01e5235e4e9900b14091bd637a89f887430e846b748c5872637fa45bc9691502284449a91cb14e9223e3c788c7157121e60f0929083af1d040eb8c3a8acf2dfc2b347359cfa1a422b3c81d0acd1b8e48e8d8081b7172406d4523800e148c60482eb10f204a420d905b10ce) (ReplayFast.packedGroup 6 0x3345438a5b0a1a440407345579dfa29d2286c075019a2a1c3e8807103a2284453a850d1349074694890e103a200a46e4450d950e1f345418b8f1ad62a0206ace79095101d60668a870fa201c40f080751422270c06a89a489632a1c3e68a89171e22dc2544075819a432c4118a870afe195c0ce8199001a1f3403a80db21a21d54261879d0e522f0c2be850d0aad01d641180750a7e08cc1b844af9cf214fa066c0cd09e50c0e2fa879b137e0e9c50640cd8fba05ec06689c31046171432487d90fba296c544834506062e3c29f81c105ce187c372845d134a2a0c4b08a1088bb3c144114303904601d4353853f06e2139a066c0cd14e909f613e875a819b321c6fa8a89095e1a0c41187dd0df20c0c0668c0f138611748cb8efb1662027a22ec53f082f06e443c43038df22a243ae8df5095e1a0c41187dd0b8a198452d85930f02292c4d280cd181e25844e1837b17361afc29f84c71b6e39e2103c085040d02a64b4893501522a0a13ec41708b9095613e8f5a843f4214534420794b607ac865825481cf081c28e87b915121e5c86587d10bc201c42bf8d3d104a087c39f87411422270c5348a75144a292c01385f70dfa0c0c4d28adb09621e3c0738966843f28943d2896714d225a449a8bb10ac61db453a8a111386292c07c8295043e3afc07342078f722a243cb90cb0fa21784038857f104a34f452588ef121e1cfc3a08a11138629a453a8a25004e17dc2f984b1134a039c48489331325039e1a78bb116da16940448091184626145d685cd040e039a487c7a512d224d4914876691df0c0c13e87a486071cfc5088a6914ea28942fb85f30ac633244778bb1126a2424181490d8be228e2480c32b1dc11cf639e914491db06b4756849105ae046414148bf861640cc7a848af86563afc3f887571efa069c08d8d70913f207444f860b1d222f9244fc609256d011e0238946885f38b4678842e91030fac7d78439108a2b6411f8e7080930d0c7168cf1197500065b782c100020122332c3eb168a1994726482f8d122382035c8151c8620bc035487580fa4762431c29d16ea365c1c78d4f17fa1dba430c51b09151fd615f87f490b734cc72448419f06043a41cc2b9127507361db82ed05d20d4c0e647b78dee0e7c4ab4795867e0c1a3bfcab1046632c2395c2c11b591c9e563879d21ad1c1e65487b5029e0e96091800880430cac3c2894f100e25145be8021074a37640348c11057a0afc470848708f6045c3f6844310a20a740d946b586561e144a588cb128a2df448b865b090e27fc47080630f6e4a9a345cedb00d21a2c65c46a98ce20ea476746679ee6165c28d848117ca1fd415f8dd88c3f3eec30ac4a10a81173e1a1861e8b670d0c5af85a781063d1218ac863071907c61d38315057207c22cac3c31eb916261f18ee48aa3149c58f4549810644a229ac11711fd068e0d182e68a5f3bdc40e8034854f016c351847711c103962e580a3033e0a9c00c80e50b0615fc60c42a78b961adc153419f82e2067a169c68f05a61e6a17ccf3910410b0e49682c305f111f678980b488bb0a141448c59070a218c187445790c60e12220c76d0ed2093c28c8ad887df1204344845712710fb64a18baf129624d47158fe9191a37ea035c5971db601aa1ecc78712862d943068ada86f30ae41bc43c98b023c143c38943175e168c2d380930e0d0dc637086df1a12154471d436f8e7a2ae2197c01b0d5a17242bf86b886071de438642918d6a1dfa13cd19f06e109a64a7880712862b3c1f781d5087908a6114879a84a72dc45184251903a0ea45f241fd8672375a0c9c17d06860edc20287df04a5023e52d8f151c9901b653486a500cb02146d28a38804f009c06a8a84804f07bc1668431004e2df47024027811e147437280270eba29d40d683270f0a01944a28943150e245c5988baf00da28e42ce9267035a181c2e7859504a101b63e987bb0f3e29a4544838f05ae3e1c66582bd057e1a44810858114b63c146a38b3f0b4a38ac4638f9b012231c2032c51d064e1e144a7880712862ebc4a28b7d122e06b41d3870505ae332c16f82bd057e1a4402d811b1c8611dc23f88151472167c41787f500da11f422e8a2500ca16cc5348a4b19ee23dc2d182911cc9044e7448a3881ab009c3e68a870862033453485f518c6296a047c02714ea06b419381ef059a10c40478d6312b6044c5be89450f3636c406a4113835a0c9c6658ead2072035654287cd150d023e53a838f074e2a1c3e68a851d5a465c387879e804f29d40d6832703de2a0c14e808f0326145c06a8a850f0a25144a5894f122e2df440188070cb639ac0fd8113023a009c45f81fd1d5a372c3be867909961e3424541fd83de0c9c0d685170f0a25145be894f100e245c32d894b100639ac08981fd0605044e218811281ab2a0c0f783270862033453486630cd2035454482690dca1be43af8a870f3e0e3c94d8b59115109a62b186690a2e0a740d6832703de10c4134811d0746009c45f8279115a24cc2208c2904f6484a13cc1ad064e246443f8c9b1b96165465c4269a536358c45640d58862033406a419395060a7453a81ef035a0c9c2188269032622045be8935100625143b68c6b0f0a381c37286f90a3a1bf45428a870f3e1d843dc838f15124a6c39f83f5022e2b6a0c9c269011e2a0c14e8a75035a)))) (q (q (ReplayFast.packedGroup 6 0x1dc0428a5b01b203e62f8817a81b301dc51c4087810a296c0bd807500e227e4544861d0be204bc4bd8a3d07d6059441681f080ef036403882430db2172400d857f01f201dc1a28b9b037e1acc0a88199033a07941758c0900fe2b842158867016234243dc852280ef090c06c86d90afe01dc06c82430db2021c2bf807500e21ee40aa8a8880ef05ec543807705c7001c71b407780ea01da12dc7b91825090e03882430f722a243e680d900ea351c12d4077826a01da12dca111d2a1c2a121ca871d4e05ea03bca8900e2383c043807682ab383c09a8077a49a01da06cc07501b212d403e823b02aa007a11dc07d0b9a0d74350807509be12d206cc25b01b1081e0b18ba281b305ec06c886f14b6243403e815587ae14fa0a2ca5b121a05ea06cc35d00ea01c4171814510de055406c823b0b222b1c79d8bd51bfa2c820aac07502aa175a0a2c07506ba090c1038cad028a02142eb424380ea090c0bd42e380ea05ec70d87e704870364032423b80f21d1a111ca8703d601d4182420780ea1f9a0f8c66b0be2462a0dfc9110d923d420bac03112c9036606c817482f701d45344155975a173403a84b500fa137c00f409f853a01c44fc90ef11ee0fac1cb9017151101b670d801f00ea01c44fc8a1114d226945418a250ac60a74036815502f6270c2f4809f130a2424499833321de059447b858f18d60fa41f590230a3a106408e87f30c362b6a0bdc075134a29a4508807113f20e441938d97253617044c2415580e227e445688ab013e270c0188dbf150d027e432883b00da28944d2807514d2284470d801f0bd20d144c284cd0666059400985d480db06fc4d28a1113be01c44fc92051c362a0c14e807514d2027c7528ecb1386261403686bf1775027e454857f166202146bb407595421f6403a407780e227e44ef82c11f3d01d6782858100e227e486587c31512171403a80771576284452d83eb1eb625945aa8a83132e29d203ac7c3151201c44fc882913863c145088075134a2a0c35287c3151201c44fc90cb072e0fac14e858114b63d6c4b6880708760ccc4c2407594222a0c03a807113f2432c3e1809f151101d603a85c50622482203ac5c500ee01d450889a506360ccc4ef89851d8a257403e825f0d0e167a03ad0cb0f862a2403a8a1100e227e4541809f872e0fac4d287ef14e901de1a790ca80eb171486582e3069d01c60388a6900e201d45438ea702a901d604f8d1280e301c486587dd02f501c604f8a110fba01c43ed809f142101c604f8a1100e2270c54381550f8a2a243c98077171e37d403a89df10de090a09dc19b0ad1027e09d809f040d04ee04f8a3881b7374c111409f81b62a24003809f09e6405a06dc09f14d237d409a80db00ee2a040f88a830dce2e3c525807513be0fc425484eb027625a44c289a5126a449c6038a24813f036c03b8a8103e22a0c3738af3086201d44ef87c3219605ec5448db913860fc4598813b013e26920f8c7d90f9a1dda06dc0db037f07cc54440f98b921ab435c40db837e432c43787f71bea292c03a89df086206fc54390cb00e237d41f887cd1d0e25a449a896711162a0c66a8077171e37d453a898514d2036c39680f8837f01d44ef83f1086206fc4b3896d10fe201c11d89c3062607c211dc351047601dc32587ab171e0dea1a8c1eb147229d4218807513be0fc40df896516aa2afc1a889c306f7160403a89df1bea1a94121435183d601dc3c0837b14721f640a341bf80ea37d403b866d18961f6409a41858f9a27620a1ca091e4e25da084cc2b148d01de08490cb03d601dc51c412f940e17c4506407180e2270a084c84d00ef01d403b81090e6e15fc2c08a5b0a7e32a43da812301d604bc0a187d10f722b1c5448d471f7e12f42778d8b12c9051e7538a6882872a1c2c08a5b065204be03b853f0f6a160465481230012050c38385c50f9e19d43ee812f1f76149c28f8fbe825f1ed46548123025d047e2aa854b0ce9042603b8d350a7d01de29f81470b060e0c2c08c91005630e403b87d102121dc40c29258821315fc03b840b0b022a240a38c910ef6047c52d8583070603ac58681bf09de15142868d3d0bce22cc4b28e7880ef051c1c185810b0632440158c39029a01d41a88c7f00ee1f043dc8108828f16040a3853f04662f3c2228caf207e473c658877b15fe15343e6875a888b14fc5e784470a7e2f3c57186e5071e15fc0a383e320b211142be87c10213042492c457d950e04d47368a88888b14fc2c08233001a01d43e1807718fe0d443b88d08828f160c0a383b7247a2f3c02941478b02296c0388a8707c601d429f8bcf071e3eec1e08c750e6e2c141a88147083e2a243d3896516aa11147df851f065214362e28674888b2e44543435195ba3cda1a7c17b138501d6411858100e9054e0d08ec2819b00a40918e1880eb01d420d87c50f72054c066847519521ed41198add0246455c433812fa0b204ba0a9c8230a7e01d43e0841b02a60c3c7048cb320a2048c280800882a701d43e0841b1046039c82d835102a609f62bf80b082a7452c0a9885881cf067418a8cb2819b14fc4114075904601d429f40a98832284203ac0cd150e1f443e690cb104601d40738d470afe036c1a780a90466111413e872e81532a1c3e690cb171e02a21a7c34f0e5a0542054c7cd151202a425440e79046) (q (ReplayFast.packedGroup 6 0x21c042809f043a039c03680a7153229ec37789ab01721e6c39b895b10b2246432981f91d622222053c0070836019404380e720b6033c1c3844f071e0c44042809f043a02240368a5b014e0d0c64b88590e6e031c01f80af0b223c1409b89ad1432403c4a180a9175e10547ac87c714e1031e39b874f018d029e02380070836019404380e720b6033c1c3844f0622021404f821d033602241b580a70156406c2c88f050f0a03344a18859175e185c2d240cf800e106c032808701ce416c1888085013e08740cd808900da052c446901b0056048490680cd10b2185c3298c970b220d24069859f08ee033c3c28aed1e09033e02384a6819b011c03687370e9e105454291970f0a251440f86cf134e29dc75689c4813f033404f8b8a819b106c81b834d192e216439b8311000e021410e806d071e02e409b8a86818f105405440b9808e2a645468b0714f502a63c28957128a2a3c64090c4813f011c20d9037069a325c42c800701ce2f6c042819b02960b74936901b0b561d3c08f87ea810f16c4043845680cb106c003830f00ca07842d8809f0a020164066800a813f2e343e3841b06120d04188806d000e296c543864b0606256c5bc878500e9019620d830f000e296c0f3819d00ca0e3428087c70d0101b620d8055061e01b46598c510502079c02a841b061e01b46598c51050208dc016802901520c241888a8706822e342e9809e8153106c18781e71fba1b02036c41b00aa0c3c036819d05020e042d8406d80da106c1c7805506120c44543809f808e2ba4542406d88360e340918055061e2a1c391806d013e02a43298f5506c102a602a8e091561027e3e3841b061e027c0f38289019e216204fc41b071a0c3c003819900ca053c7aa869e80db1f1c20d830f03c214fc03b40558836001c02a831507090156036841b000e021c142885900aa1f1c04f4055808e001c20d806d010e0a141408055070e322c82d88590c2e2a1c3f58643008e0c4404480070a7e2a143c28943175e1694129409f8b5a033a02ac06d000e015454385830af5027623786a2810f16c411b8029111901b620d8007010a08b40364085a2ae0192036c06d0c8e2164003841b01ce416c04280a701a2034c08f803e810b01b43e3864710b22a1c8a5827d0103001c2bd406d950e01b42bf8077800e330a03ac047150901b654380070836039c82d831100da1e1c4a18baf0aa60224038c007084101b602380071a7101961c283a50719011e41180651cc2011a032c0470fa20802023ca11008e027c54440478102277c03889f907ca021c03a8cf3010e01d409a808700ee031c527808113be0214189806500e231e44458ec713f2360404480a9072221fc63781a7035e0f9416c804700b623240bd806d00ea3434209896d01720d8c4038ddf05622fa4135809d1a660564893883301be287c23f801109a5031e04280a90102277c189807113f20e4443f8c6f034e222c0328c791d8e05ec03681ef01f102a6054808113be05ec042831300e227e41c883e500da07bc043806518f201d4524918117821b8c61e896712ca25b404c80971762224c403837304d6064422a40a98102277c03889f9018e34340548966818f021c06340a98102277c042831300ca01c463c888b1d8e074c43f814513f20e441f2806d010e01d4686841312da02a44038f66828b02044ef817b010a0c4c03889f907220f9403681ef00ca31e44238bc112ca30f44498373032203e65e0896d100e0c4c1c8826b12ce2ec4371809701321152054c6af00e227e41b18213034231ba043c57f010d02066fa80811472020407c408580ca270a040c07700ca2a0c4e1806d220205ec04280a901022a22054c07113f205ec5088a4b130a4a5c70b408582f601d403889f90e5a284409a8a4b144a29d42b1808115120fac6f7886f12d225ac52d8935121609542f985f70ef212cc386406d83e6019403a806c80ef1f3454381850f822a2403b8291010a15fc032817b00ea01c44fc8135047a05d464a408580ea2a240328a870cba16d409a89c300e227e45088031211901de03a87c100ca01b603891a880cb0194036823b00ca01b4893835d1d6e01dc0bd808514b628e40f58a870f722a2430e84b080db01b4043c085028901b60328075096a081400f4065815215fc03280a900da021c43787b9044504be3b28a28810f15fc043406d815201b43e684710b722a1a054c06d00ca007403b807113f2027c54480c701521f3454385330c963cfa054c09f00e22a24063870b12d6242c03280750151031e03a8134813f02040bd406d80da1f0404f806d1c362a2403a8071026a1bd2036c1f31512019403b807500e201b454192972329027e43787cd00ea01c412d406580ca031c04f83451206208a063c0650d5a0d6c36c832d038e02146748222813f277c032817b00e227e45088985134a027c541880908b9027e3e68a8703d60cbc51c406580ee05ec03889f9232e284453a898500ca277c902831d013e269406387cd150e192c73985f50fe5031e5408b8f150605b48e2409f80e227e4160835b0b7a3f445254065930a05ec04f86d900c9027e1a28a75142201dc0bd807500e227e44d2809f150e07ac32583970e9a28e414e8921018d027e4d28077150228440bd87cd171e2a0c8e58c5f013d03e604280f914b503664068a0e80ef) (ReplayFast.packedGroup 6 0x1e2c4a6890b01f63c145088a690c3210621e4c50713bd031629b879f0dca1eec2ac87bd01f601d40df80c519ea40ea062c78b12862ebc2a2805b1e0a031430c8560818b3c143c5894d107e28844ed89810a120f2404980c48b571e2c4a18b311b2a1c2a2b4c5ad0b6914de2bf879f0ab215a44ae85ab0a8a14dc07345ab8b562a222daca1314123dd450a45ab9d1201d40df878b12862cc42d545b1a4823e5a2d6c5ad149a293c7f389f08b5b18ac7ad8e4d24963dd44fe45ab8fa649042c8cf971495163e3c38943159e2a8a2b4c5690afe284403a81bf0fa6163c544452380fa171c291859e8b1f1e2c4a18b310afa3a242c0c62b17c115f652689d7149e15ee1f88ee48ad72d447ad8a468ad315643cf80e70e4a1b9403a8cf521ad156e8cb8ca48aaf299c53589f50e56276a271c07d09c5154e0dc920689af1ef41a084d7240e06e417484fb24020dec0058e888a8b05b4291c46f1f3113066e4807f05da0ba40dc8136837f0c442918075037e15120e1c979066e28120dfc523062214cc0e18075037e148c7628559005a0c4480884c10f76154a2aaca1b066a26ba2a9cf051a8e0c2c0448cf889c7126c27144c18a46070c2ac83111d8a00b4808904300ea06840158e891e0a0c2c183808907c6241c5448c7b09822b1c65844c1a32e0dac60e84c0837f070c01680750a460c440df83c30aa63b1403e85cf0b8e08140d090111e0a167c744830708ee14842948e6907c61ef48cb85550983130450745558d222a2484d89148aa701d42a5c523062215162998278837f1f4c0e1802b00ea148c188895d05ce37240d081bf04f2071c6768337131240b44c141c380ea148c1888e2d12ba0ba4173807f005e070c13c453780fe1c92299c57f0a7e0814298c1e102a1148e02c820501f3249455480f88a3f05048004519871e433421d843d0a2205860b08f9c8a1f1f5c03a87d514d64904744850d8c3a2dea284ca6b0ad6299a283d197058235d2090c783024114165a88e8889ff17947728a4c89f743b48f044f9850a1b82182c0fd09f2348c18244f985121b72279c6070c063c62275c2310ea61b7a273cff90f4a23cc3d343b982fa12f43bd84e7077242a2273c4b5050a434c26fc45d005d12f614884b59f7e0a02258c7410fc5129e7fc8cd10fc61e9224cc6dd050a00ba23fcb3116ca341223cc68d0d2619ec126918688e3156c39f8c4f0e110a7e3a0829e85a7245c5aa82d288bb03f422bcbcf0501113e3918177077614da18cc9df00ea0c644e144458dfe2b62099c3e30f06253448589431662252c49a8563086210bc5d08159022e04cc22c828f0e661db437e86fb0e82216a217c6270c4a1e8c3b6824b1dea327409c43d187a20282215c6030c421e0c2b18e9d1002252c4a18935175e3e942d281311aa6388c0b344139f2e231c47c8fb51c562c8a15bd2411f2e3a22146c15d138507961c68101060a00fc6f581e5056e0a32116c6b118fa2ac2055cab1045a4a140f28e8f0156104a210c3430ed5105646384608827139c78b8134881b002c0284221856219d2077c89512ce0dd41b980ef01da1b1c1108be50f5e18bc40e4409872227e21f4c49d1c590f5e17482ed038e04da139c21d1e15036e13980da876b0f0c17482e701060e021d2c53f21a200340cc81bb026a015a1d0c6ed0dd62f92042cb3116ca02121cfc49923c10e6e9198fee8707002c00484e087030e2c923813a86f700e409d823c86df0f0c7e28b5f01060ba4176834120850dae2ab8a8286d3285432f8a1286cf293c52686e914a50d8e52686e714910d863b18a3c86bb26047ac897c80af054402b830a812b214442a881d0c5a16947cd809486b7158c74f85310e76301a199c5f306650d4637686eb02c6176c56c836e869f1e2c4a6890b1742057c2b18e9f01f617cc4a7880712862ebc4a589350f423dc425989931d261d2413d87608427193c109872318ad0d1634e86a30d6223d2199c5f71f390cbe04b87f085471da428c876c82f305e433a413982720a8a196c2bd11f90c9602c8eb4863b1df43c6431b805a3492138c02904e100262f080088017178400543158bc21422189c5e10a1d0c168eb8a5a81fb03f452d41018202296a181c5ed14b50b7627d8a5a856318ec52d42918a0a296a145c4f914b50a262838a5a850b13fc52d428195ce296a036c77d00d9075e1fe81d684fb1e5c917426b873e0e8212dc28b0855078e1a381e284ab0cac32d4253963a01d2121c33917ad08f6204839a847710348494239868610ba051c5cb014508d619f91e884470d0431e42138b9608d2100c5c3195507e63588fcc83e7170c34c41f18e3241120f5d05500e9074e63b80d2837f43ec06941858bde296a0bdc3251309011e0238aaa82eb011c11c416d808e177a0aac04706cd053e0238c44828b011c8c24137808e0da209ac04706d504860238a6e81f3011c50b40e7808e1fa2069c047151903460238a92819f011c3f040cd808e1f92063c0470fd502e602385dc815f011c4e440a9808e1b0a053c0470d75027e02386bc810f06e49394085a042231c40e406d8cf219ec1da40658d6e00642e88e2680bf21a43f684791ed1016602390fd13ca017c50b40558f8e1eec05f40078836001c032803900aa0c3c7048281070a0e3402c812300150196023841b019e0e1c1c78065000e))) (q (ReplayFast.packedGroup 6 0x27447b885630bee2e8416081d50966059c6a98cd30495017e03a81bf003638b42ac805709c602543dd90570f7a0f0c1c780c50d8a017c588824701b2275c1f289f081b303ec30c80ed07ca0d3c4e9405f837e01d400d838f078638b42ac8057012a1eec27187bd018a1b1482b878b129e201c4a18acf128a224c48b80fb0a2210ec21e80d9143e292452389d7149e27c449381631a7632fc14d837506e62f94078805e81b306fc00d838f00ea38b42ac805709c602543dd87bd0f16253c403843d08760f0c06286c512862ebc07d851101b2058c0af8f7101da2a0c8a082950536047c56d84b31445047e07d878b12862ebc7ac8acf058e277c69d809708a903b607d861913fa0d3c4f640d98f16253c403843b12862ebc56789451126299c4fa8a6d13b60a6c16082691aea0dd4076806c818b1e2c4a18baf01f603145888c4918d23c144ef8dad05e63d62062d0570f16253c4038511087610f40628a4d1492291c527855d040d0316271878b129e201c21e894d1216252c49a8b7901f614442ab86190792057c4fe89fb13ee27b42ae835106b50256508801b00ea015c82b83c3037e031406c83430f0e250c5988baf1d1202541f1811f09820c240448f5914aa39344f8411f94e60fac4fa40d9803638b403a9057018a156428883c3071e06fc7078e890f0e25144a1894f11262cc45678baf100e15ac21d8a7f13d2280c52a8a73058209a41b985f71aea08fc03640c5803638b403a805720ae138c03e855907860e3c0df85c7040a3a24291853f0b3e3c143e9801f08ee3b240628ec50686066473480e9060e20f40ac83e3116215a2062ce0f018a1b7439b8de51512047c93081591161031641e862b16761e1202bc01b01b2015c3de87bb078601d40df878b1296253c49a880701860c6a02bc0c500ae006c1e18075037e1e1c4a18b310afe1422062c057003615fc1e1838f00ea06fc50887871286031459887f307d64a7438540c59286253c5988807087a493c895898e80af036400d8e2d032215fc24d85c3018a14fc2cf85830fa61c6c1708057033a0dc20c8c7d30afe082c0c842ed811a1b6a162ca9707d627f2105c01b07864aa2100d27f1511064600d8e2d0a220e3c03a81bf0f16250c4a78b31100e3a240a1816102fe056c50d8f5b1411056e21d815b087905864be8f5b131d056e0ad816082ff1e2c4a18baf15a628bc52a84b30c52168a0a1ca971eb6293a06cc01b1c5a156428883c3071e01d40df817f01f61eec100857f028603645888887048e2ddc0b28943129a253c5d7890b100e110c10589d71eda323c199414393a228343c38c2d028503660c882c516ee250c4a78acf175e201c21d843d053605940af816301b225cc4be835d00da0bfc17a8d74858b2ca41624191963629b202fc19100bd082e1f2820a848f45744fe42018f7a05fe00d8e89078601d40df857f1c1e1e2c4a18b31159e21ec50d898f13d2280c6008a54818b38b41ea849b0ae214fc744800d0f3a14ac189854f007605fc10040958ad62a2200dc0c5003601f417681a10ab2172c03a81bf0f3e167c37284770129082e4ba8f2713e1006e00d8075037e1e7c6e48e7f0e1e01fc10587bd048e0bb4174834120861e2c628894b129e24d4403831b94222a0c53489f9134a218c4c242478832006a105c01b1b9201fc3cf870f0dca39fc0628075037e039c2e1859f0e4e11dc0b7c1a1012b151c53a401b818a082c3dd8559003601f4271879f06361cc200dc20b0ab21eec00d82ed03420dac2ad8074803715fc105879f0dca15643dd80c500ea06fc04a91970f16251448b80c30036027c53a868d08ee166c71840c3868214ca04ac20b0f7a1b9402d855900ea06fc04a81370f16253441f8325232e4ac204ac20b0f7a031403a855913be1eec26381bf0b2607bc02d9281159e1b948cb878b128a252c4a6894f126a20fc4038325183a2a8c07d805b232e1b9448b8a69175e050c061868d159e247c166816f07c62bfc161852d1e8206c442b88bd17b2292c36986cd04ea02520b7cbaf0dca016c1668fc5070e096454f851114d2050c061816f048d030e4c380c31499091e2fb9187048e2fcc33481650ede2622105c20b018a40ec0d0807d09ae156443a90430b96257403a81bf20ae167c74484770a6e13a45a2856a8a6f2a448bb8a7e8a2b3e5c3d2861d148d082e105855900ea1e7c3728d1a89af170c2ac853f0b3e439424d87d3182d135630e84d4841715fc10542218f0e250c59884d6841701fc105822101cd142654484d78e1615ac94f80fe847b16042be8a0884431c943cf420b818a131c03a81bf0cc214fc1108e890ab208f43e985530f1625144a58943122e24d45988baf0ad2286c5488a7f23aa263c52a8a97135e280c3738f6d07da082c635881d0a2a191211ec1bf00ea163c110c0c50b8614fc03f90410fa6156428484d70036088439885290a4e027c2764221844e113411e8bc324da00242b782208a1301d43e98e891e0a2ddc4a18b310b022a22283c41f0015130630c861d14a90316062879f0e1e01d40df84c10f7a415c07d86c514d228945088a83149618641a744c1818a39fc3cf870f1b9201fc03a81bf01ce148c3c5894b1006130417682e903420d0426644c1818a39fc3cf870f01ce148c20cc4c10a7d031629b87bd018a257403a81bf0f76) (q (ReplayFast.packedGroup 6 0x41e3c18945122e234c82a81070cee284c5138a8b1476008435a415f80ea1e0c4a2891711a6415406289431662252c49a8a0f14ee288c5248a79146e15cc74c865916ca04c632a8021052e2b6a083c78312862cc44a58935128a207c5be891701ba0da409783611842093c28e868b254d037634781af034e037402b8a2717c628ea02bcc271dca1ce47f4814100ad03762f58a3c81af274c4f189e11de62752062c103107902e651d8a3d1eea28c204ad233010637c201ec3c30f3e1b9400d8783129e201c4a18b31129624d41668043007a1df46f486771522284c513837d151628ec4f08bbd03a62b3c17d8eeb1e0211fc57780971a9100f600d878312862cc402183c30f3e1b944a289170d1a1a3c08181a1047a0b9c7a280b9012a2abc1e1879f0036031406b86750a4e15e4398803d0502089c21640c5a4660a0205cc0dd0171010e5078a7714fe29e42bd89dc803701d450880430036057c82a80c51386041c09887bb178a127c3c389451296253c5be8935100e27e415d839105b2016c2cf85cb0635052e02a8a828263006c062815f20aa29a40a5857f0f0a25344858943175e252c49a875d149604c4512414b8afe006c0af80c514d241543c3894b1286253449a8baf12161eec5148131149d041e00d80c513864154021814b093e041c38a84eb02c63a0c460834515ba1ecc0d08883033a20dc1ef85cb13be0e3c1bc419da2ae0c3a083c0430296127c00d89c320aa041c2bf90d1034220dc3cf85cb071e0e948d04107820e010c06287bb0296006c07d90550afe1e1c4a18baf0a7e3c1430c8f59011206746d9849f0b960c820b1c715207e14fa0a5c107018a1eec00d90550086052c29f90d103761e7c05490cd09421a72098c0fb0bee04c20a5c7bb16b6042c51287871e0a252c4a1894d126a2ebc485813181f618647ac8f7102622a0a062ca11018a3a24544801b02be41542d540f183420902062c04301e21c7c62b80c4826b2d1428a40c5820e3a2400d815f0086415407881630afe1c7c062878712862cc426084af151103163c38943175e2cc44a28b7d09822a245408a251496408428a87430be617dc75f88c715b620841d1809f05ae0684868409f857a1fd2021c07514ea284400d815f20aa027c06289c301f6052c3628785128a250c5be8893175e29a40df82bb072206dc48082d90cf604d40218f591e0906fe04f89f88297465c3c28773128904d633c87f910e24a642f98d66813f01d40ff81bf0a7e15fc062815f013e074453a409f846600343dd801b083611d462887b515ba1d448668ae30296131424d8fbf061e0c2483f81e1026a027c6bc41d1818a057c782801b20aa1e1c4a18baf01f607447b88a6883a3006c29f81ff02be03140df8f050afe41540e887bb138603ec5418a1113be1e1c4a28943159e29a42fb8baf0c322df448b8255095a3cbc6d982070be601b20e8c1e903a1081e2e581ef0032081c3728fbf0f3e41fc68090cc840f1e1c4a18acf129624d44a2891707da1a3428d909683ff01d42bf815f003641543c38943175e3c1406280fb0f7614fc0ff8f590112270c0ce8a75040e277a0cec0fb08360c3c0ce8cb3071a0f1c2808008840f0ae46d68a8083ff41543c3894f100e250c5d7894b126a251448b836d138603ec3d08a0d14ce29b45358de31cb207fc6d683ed0e7a260415c8f6d13b6100c0f085190c7d06fe03a815f018a1eec00d80fb20aa3c145088a690c3206fa0ffc9c314d639646d682b913b60d343a541d59bd224ea0dfca83144a03ec3c2894d121617dc4a18baf1eb23dc44a58935026303ec2f98ba1069e12cc4c9813106a1031654481d5018a131c00d815f00ea351c29f90551e0a06fc3c38ebd12862cc45d787a91a2216941f181e119ad0756544801b02be0314263836d1a8e01d40dfce8920aa3c143c38945128622cc5988baf16ca231c3d488f9199206664108167118612da0c8c27b0f462ebc59888b31992147c5b2882111863ed40b3c00308c6352a0b1c01b1385041e0af8a68818b006c0af80c5151201d4744857f02c5031654480751d120db40af857f1a8e14fc00d90551e0a1e1c4a18b31175e2d942b58e79118e23e440b88a5018a26d420082b9020e2ad2062c15f0afe14fc6a38e89003641543c38943166239e42b583e31e0a2ebc7b28089018a0c3c0f089c3004f009c4d240c5a0aa1e1c4a18b6516622ebc47c88c7157215ac28a894516fa245c062837d02ce2e7445786771095060e182810119c5059e46b8a2082c74154110415f8f7a057a076c0ed0f0d057e3e980f180ea006c7448f0501e22a2431591f30e1503c65448f05003614fc744862b01e247cc73c40f18c5603c20acc9c1138a2ce468740ed92862cc4076870b0f4621ea08fca8923e64aa433640ff81fa2d6a078d24120aa2dea076cf970f4e28241f589f081bf26ec4e689c51eea271a06dc3191d1214fc782862b168a39e206cc319216903162398d88812b185c5f040719e0a14fc3158e7880bf32a429f405781b62c2a00dc1bf00ea006c1e983d50ab2015c03e80950f7a017c7628343018a0224782878b12862ebc03840c586120c2c2119011030607fc06f405f80ea06fc00d8e2d00ae138c04a87bb20ae1ef43c5894d1216250c5d78acf129624d407d80b70a220f0c02f89eb1412281450a8a0d01fe) (ReplayFast.packedGroup 6 0x252c49a85f9063211cc0108be51f3a11041d18140837f1cdc69a8ab0821b00f4030801507d62a0c3c189451296250c4a788b3126a2cc45d78807021a27e20afc1ef0151043600d871507e60fac1fa8661008604347cb87a5143e28c431785f9102e2ae44278e7f20820e3c4dd905500423e74220814188864aec608410d80861c541f186c50e6e1cfc2588d35116a39fc86685110552292c02086da80c300541f58a83007a04344fc83e307ea0fcc03080dd0cc2006c3c189451296250c5be893516622bc40bf8e350f4a05043178a23136e20843fe881d02be17e482a88df090206dc04f8dd88283006c0bf878312862cc44a589350cc21e5c0a0419d81fa00ba0a0ca751386121c010815f0d69043600a83eb13f2006c01e8a83002a0fd439b873f096228e43d18a75144a1e0c4a288b3122e22d442283f307ea20741f583e30d8a121c66d80d30bf22ef476d810d0506179c6e38be280c30fc41f983eb07ea006c3c1806101ba0504512417f87860dbc0b4ccf11b9105064a1894b126a29d452584870281057e2fc87a51db618bc40e8f9d05061da20a0cfa51db62074075c2831bb9037600d8a3880c31e0c4a18baf128a22cc48b87370e7e1e8c258881d108a22d451c80dd13ee27c403089ec81bb0f8c362815f01ba287c2fc80a505da169206ecd350bf2037436e84ef0bce29d40868bbc81bb1b145638ae3070e03ac007911b0bcd01862438bbd1db6393c141817e802b00f400d8015170e1c5439b86dd0dbe47f4741819b15621c5439b86df0dba47f4741819b0f06250c598887b050100565c38a83007a006c51c801514ea1e0c4a18b3100c21e3c71a40618e821cfc40b884f103a12c42d08661033a03740308335066e0cac0df8169028106fe3308f2880c320742d0866100c227b479481bb8f0a253c40385f90bfa193206ec1bb01b905a63c184870bf225144a78edb122e201c14181691f3a11e421f40dd903a03720dbc283034f15947ce876e833b0ddc39f8741103a12c406ec5a10cc22894030c785129e201c4a28917090e3ca42fc8edb15b20a0c7a08df2802b29d401e8a83003628e400a878312862cc40d340158f06250c598894b1196251459e89170e821cfc39b86c50cc21e5c2588821119e203c46181b701ba0cd419b8015144a121c26984cf0ebe157c5f18df90cf2387403086131eb612ea06ec783129e201c4a18b31128a245c0ce886b103a1e0c4a7880712862cc44a28893122e3d6c7808283037e27b4163864d004a122411288e101ba1a320dfc8cf10a6253c403894b126a251448b86b517c637cc309867b1e82157c63581b0836f06dc0ddc335066e26140f58595134906de3c1894f100e250c5988945122e19840db819d833a287a0dbcf5b02bd069e32c8a4a813318d404c8804833b121c40e8f290bf23b6c7ce8ad910360a0c21d869708f105fe70e8be282c72b1c24c415f8cde034e0698285219a137a097c1c7015102ae3bf8ab101561d6c81f40d3961a0a02021c7150f3e12d414290cc807b00f402180d31522492c5e441079c3a35d206ec77d1c963872021c0431511034631785fd1add010e03a803d008628443c18943166208047724043942a0b1454b8bc901a100f603a803d0cc2006c54180431522284c5138a3b0f06252c4a1894f126a2cc440380dd14ee38d42fc878f0caa041c4e2905500422b4c40b88211f3a2b6c42783a3088605a44ff8f0908f6027a083ce350f1e41043728b5b24823bec08587690c5e3e7206ec01b008628ec5418a270f06250c598894516fa245c5098a910cc21e5c06e89c520aa008412a86b50bf21e3c5698ad90caa2ae206ec01b008628ec5138783128a245c5de805b20823d1437281a11be5010e5448a83008600f400d8a39144a38d4508878312862cc4613862f0e72252c49a8e99020e270a05cc763146e26e433b90550f0a306c4a2894b128606bc0d3881f126a2cc402b4043950602e402180dd1511037e3c2829d15a62dec4a589430c6224d459882a31b26195456640dd81ba1ce43c185f91296250c49a8b31184e4104318862f0dca2d6c3b4810b1f3a284206ec7390786006c5038b3713aa32144cd83350f0a0a744a589350ed20316372904080870f0c00d804314fe290c51780c50cee0c445b54043950600f400d873901be010c5028a23025e2cdc4e980dd066a05060e184651331010e00d8783128a250c48b8b311de63b9402183e30263244c1b740df8e72006c3b18a37140e2cdc4ea80dd066a0cdc4cd846512f5037633b83c30f0a306c4a181a116620b9c2c485b2817338d401ec0751512006c06e803d0172270c5088a4b0f0628e44a18b3112962a0c49a866d07c603fc3cf90cd0a222a043848107144902e63c189431662252c49a80df01724154098817f0b62282450f8a4d0bf2041a098cb310b62293a083cc271dca050439c813081ff2d6c3ce80fd070d037603a8a89007a49043c1894316620f0c33683e3070e164404ac0ff208100f61b6866100361e5c03a8783128a245c06e83c3232e28e453a810703420b9c7a29041155e00f41a18094820f1a3c610812e81bb01d43c18945122e234c82a80c512862cc45be815f020e02e406e877d1bd219dc2fc862b16ca284c44789011bb22b6206ec78312862cc44a58935128a207c48b80dd1aea04bc61082d11779))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc03080151c6a131c3308a8924822a0c50880df134902be0118061002a01a471a84c70036042c2328a890cc249045418a1114722a044e1898511ca252c4a18935166217f42fc8c270caa11841d08be50c5e236414d8eb880d32a245089241166e277a030c075002a008c03080af00d2034c82a8715062202e413c8049005615c424e90070a563cec27e8bb3061a096c96240d380ea415405c855514220cd45658d5c81731ac40e38ce9190902be0348023002a02e438a80b3208226946a290f5015d02e603a806900c2008c0f5809586220f0c08582e905ce09e403c838103820dec096800b012901a603a8069151102ce38a86b1193e19ca034c0b901da02e401180690e2a00543cf80b3071e38b406e8785128a250c5be889316621c2c06991b301d627ac4c58c6f0d6203c2075d0c70f09034e3d189c30b0a27e205cc02300d21c5400a84c70cc2010c82080ab0e6e02e43c2894316623e5c3d38a0907c603ac66d86b1014200ac33940b992a2293a034c06922761e1a034c061004600540348a13142a28243c3894316623dd43aa80b880d3005454180d3098e0db4034410b87863212075c0df1339034e00a802300c21d543c28943166202e633683e301fe41043cf83c5219a15c424e852b05ba0a2c1a281e480c3008c00a80610632016420780f880c3018403a40b38ae21274075406195122d1403084271c1e008c229801524c2344439b861710f61c5436f86dd0f3e0a1414882571c5a00bc1408345024e048c92a819b02ae090405984db09ba05e2030c061151102ae38a86df068a05cc73f40619422114c011804306da0054263806100d3292c3c3862b128a250c47488b316622d9432c87a90caa0662030c4d9168a050a011c075142201840118335066e01a4055898480d30ddc030ca11151201840118a830f0a250c598919900361e144a18b310e7e27e451c92971c6a1e3c03440ab88ca2692034c1bb0961018654480231c6a005400d8a83098e19840308a750f0a250c598865515a61e3c4108ab9098e02ac3d287a707c604c451c82f1118621743c2894516fa168425c806881571e144a18b310f1e252c49a84c70cc228e42fe80aa80d3270c0bf80d31c3a26942ce84650d1227fc4c240618b4229d400d878512862cc4625907d0f0a25145698943166219543c7882111862ae44a78807159e2df451c87a30972277c03489c305722cac0bf8dd917e2411c0308e1d01160762034cad30f0a250c59886550f1e0b3455c88530f0a252c49a8945122e17f405c4023951201d4011918f14ea28440118069002a292c3c189431662006c51c8783129624d44a28917098e198432c870b0c5618cc54187410962214c0b1832b03d60cd419b831f017226944c289df02163b6c11c8ac708ee05820b1c4b110a618cc3a0881d0f461e0c4a78807129624d44a289171e020a0c0db80b9903a236414181a70912145c05c869282832b1c0b1802d257902e6346867b0171008e011807481571d0439f881d0155034e19381ad128a252c595880303ba39aa011ca1114ea034c06e814115061e0c4a2894b128624d40118a4a82ff24ec04f84810bc611a2011c015098e198401141618ae203ae142852a80472cc47c08b650caa207441088d901d6008c76d856509021d9c342893b013e270a069c14100d2006c56580d30f4e0f8c1f8817f114d0506541814101ba29d43c1894316621d0439f8a4b138607ac3c18659036e251440e828316fa1a2a0a0ca751506037403480d3002a131c330904100362b1c565810b07861d0439f878f103a05041888337063e0ba403c897302c20f8c1b741418f0a252c49a80ab8bf202aa069c3c32082034c6e486d701fa0e2a069d0410e3a034a086c58518a901a60348a8881731ccc635829b036101a603491f900e901a6544836b00360054034836d098e2a0c03a80b9150229d4508866123e649043d3865507ea41546fd8fa916fe122456640c59656015a034c0c500d22a0c03a9197150229d41e1810d1dca259c48c8b790d1e1e140d0915e821b006c1f1813115e101a600a8661003604340a081c300d22a4454b86e714fd070e1b18a4e80d304343cb801b0cc200540a08075167241541b08369098e070c77e80750f0e250c598894b126a25145be8a770ae61bb43758f8116ca195456d8ab9103a04746ec806910a6236416f82bd0aca364c0d941c380ea1e1c4a2894316622df45458a790de61bc43458be5254e18ac20a4141898e01d45448a4b150629d40a08a10837f25144a58943122e207c595893516621d5c02b4141837e1e0c4a58943126a2cc43b487671f020a5428b9055028102e605c8a3a837f0dfc7109055036f1e0c4a2891716fa09544a18b31167a1d0439f8b2b0cb212c4410881d0cce01a40318598821b01d48208a89002a28442638a831496490421486e50cc204341f183f507e63f1412c802f0a221e0c4a589350ece1da421a814187da2b32086d2410cc21e0c4a58943126a2cc43b387691f023c1c28b8295159902ae46c81b680c32cc45678b6f0caa1e3c17c9046807b245c59e893b21722c5a00ac01500e900862af851d0edd00565448a11002a0fac4fc810d007a018438a801507c62a0c02181bf01560fc41f983f50cc2006c4ea89d30f06250c59887a50c5e205c55c881d109e41043c1894f100e) (q (ReplayFast.packedGroup 6 0x2df406d8a34833302e406e8a3902da055e18c8787128a2df42f880db8632299c4ed8981137e2be415c8c3f105e2ad2029c0dd017200543c189451286245c59880531cae036c1a983b5222a18743108e3519d628c206dc01501ba02e40ab8053086228e471a8783128a245c72b894d1216250c5d78b311afe0f8467587750c4230ac215405381ba1e0c4a18baf1662014c06d8173833605e206dce3500a603743c189431662036a029c01502e60d4c05c801d00a621f40418ac50896029c875821882f34a7477c417381ba07bc05c87831286251448b8b3d129624d400e815702da05e45d78d7f02e61b9405381988337080c93a87a31d0d06660e7801482e731e418c8acf166205cc0c89181253a3fa477b9069027e20844968f3883232ebc5988d0d1df105ce0b989d482ff299c53689db012e27d20bcc0dd0172055c71a417393ba26c44b9882713a505b600a83bd08ba37220abca3902da055c2f8898082db17c44df41578be22af44ff40b99d1202e4565857f01ba14542b587a324ed053688a861d0285036e6ca9276817300541de8157029a036c74480dd06321e1c4a18b31128a0db4263857f0a2a15ac05c82ad0322075415c89d682d7250c038cb3100e1053600a80bb0299058e70e868c82c3278c2f28daf13f9053606e857f02c20c643c3814d12862cc45d783e11d1214fc6a38f050b4a3cac09a81871d7e231c0488bb882c300541e6815786a6068a0a6c0dd06321e1c4a18b31128a245c53c89e3151629b428283e307ee27f400a83bd028a1b94687847702da3a041c3414391c627d20a0cfdf134904c600a83cd209104b613b81fc823f121c5de881b00c639f2086c01508621e5c031859d05b209341d940f99476117c77240e78dce06fa04bc78712862cc477b8acf027e0fdc5618d811e5212c404b810681c349043c189431662164206ec7d70029023e2908314810b2b5441782da80a70f0c5e781b90b4d006e5e981c7013a014a00ac0dd002a248c3de801580360054233807514222a24073808501f249fc06e80e7010a03e404790550f0e25144a18b7d11262cc44e189f907220434726408f81ce021407080f9002a27e40478335066e26944c2823923260a14387811f030a338c0a68c72811f1e1c4a18b31011d049e71a9164823f4af4015814081f31c3c0c180f902170a1425a40f9a19a115a070ca89010a1b14073875d002a03847078a1101f229a2070c08501ce038482a878712862cc4578870f0f4e1cdc81f828081c3284400a80e70eba02140708e0f14d21b1407cc9df13f21e0c18f82c11b5e250c313806196622b3c03040e18e1e4102042c075010a03742f880e081e33e345344085950238d404280152321021671a8a8901e2021400a8a691422292c178867d0cfe1df406e9165023e41544e18787100a25144a18b7d16622d9432c88c7012237fc63883a320390216544810b01e2037404280f920aa1e1c4a2894311262cc493086cb1422270c2048d0a81f3383c073871f002a2e9c07c8787128a250c4498b3124c22dbc3a286cb14d2284468589f920422312085ca89002a0214073871f01ba03c482090550f0e253c4038943159e2cc44a28b7d0efa29a462589df1422270c57890210c4a3b4408540f1951238d407882f101ba0054093905514221e1c4a28b3d12862ebc598916514d2231c3d290211496087c4e18743156a23a40258c7115720af403388d0824f047c00a91d0823f039c042871f208103c65448a11002a29a407890550f0e250c5988c4b0c4e189406e89df0f0e253c4038943166225145be83f10f4e270c3a282b902173d0c6ff40f18f060214073871f13be251449d82c1208227e2042c08500e903b627082ea81d7245c3ab8b3d0cee2cac49d82bf1c86165c1689176810b021454440958cee1bcc076408594221e0c53a801512862cc4075801b01ce1d748cb8a3901e21c2c5348a81129a242c30389431662251448b82f10f521e9481083e31e4a021409880951385021659887a50e8640844638607175e245c5258085043d03c65b3878281db06ac34740859276180c025808518e22f8c0b285670cd503ae00a8d951c6a03aa04acbfb012903ae00a916481cf005407340e1802a29a206cc81f122e03645fb40dfa2ca2dea06cccc1112d034e4e28ce5137d03164a18b31129624d44a2881f018a29aa042c6210de602145f240b99c420e745bd40b3857e390c85c8690802b1f4c00a40ab949611944c240958eae2f92034cb31159e1e3c030ced12191010e51d8677146d008e3158dae802b01d40308023002a1e5c0218069012a3cc49018ab10f3e0fa4803409580d2010c5448a11252e26947ff866c80d301a402180610046005405c811f0e2a08b2034c043012a480c04a804318f20054011806100d21c542db801b0d6231f43cf82410d3a0e3c64482e50926309409380ab015f28e486a89c2815700640704095802a008c030804300d2006c0b58e350d6203e43c28943129e2cc44038a8915064984569870b06ca1d045088a390c6227e41ca83930bf22b6a034c0431c1e025403480d9151102567078a8901f242d2034c0150046010c707840f00b22042021c061004600540348715208202ac6848043239e1dfc3ad40438166010c76690cd078e127455980090f6901a60118069015e034c04a8d4481a7) (ReplayFast.packedGroup 6 0x37c45c8b7d0f46270c52582bb17da0a0c0268e0310c1013648b816300ba38f4026408b96623bdc7778ccf103a18744c2808b149502e600a83470b06254a029c00f01ba005446e818100a603140a08f490171031600780530f0a251440f800f002a1014786821d24822c2c28740b9802a10141de834708b249041478cdd0289014e00a8405077a017a007ca8314ea003c0298015018a02d405c810d0f0625144a189171662035c07c8ad11b862a02086c0b9002a014c06283cd001e03741ed81a1021a2b2c88a861d1d1104365358de302862e5c60a40b980a602e406241079bb603aa062c0dd00a602dc007831918f21e144a2894316622b3c5be8107023203144e789b113aa3bdc6678eef1bfe0e640d78c6e818b046406e8053016e003c18c8c790f0a25144a18b31159e245c5be81071296200c3cb80c51d7a422c90d899513663e1c2ce86030c0e35d408f88a0818b037400783190f0a014c05b8c79128a250c5988acf020e046409981ef0f0a25144a18acf1662224c7778ff9027e207455c88211136211442e80c5136604344f7413392862cc45a885f108bd041e4ed89f5020e04fc1fb8ac30b42000208cc31901ba1e144a18b31001e31e42bf810701ba15fc18c878512862cc4282811907ee188c93b411981ba15fc18c878512862cc494e9276820f2f2c523862b02fd003e541800f14e902562b1842e801f003c02980b701ba00540838095016a0d54099409586da0c646a08945122e396404a8a390be204640ab4095863235044a2891712862cc41b6859302b23a2418c80d315a6314c04a89e0820f003c029801506be041c05a813395f61e4c43e81a11472016c8168bbd144d041e007836d06321e1408389e101ce26c2083c0dd06da1e144a28917103e252c49a89431662015c0838e89147204663c2894512862cc47778ff919a220743fe8ab91136235408680d91389041e3c28945122e207c4a5893512862cc4774805794d60ab46f189bf0eae2c2c60a818b00ad003e53a8053001e041c08c8318820f003c0298119020e277a08cc0151f922bec56390431e1632c43bd410781ba014c0078107023205b2086cb7d0572181c6ba810d1c3904663c2894316620db405b8ad30be204644cd80951371046630e84ae820f1e144a18b31128a2df41b680b7002a10c43cb89db134202e44df82b9035a025439f8b7f1bf61bec3ac40b9832a005204ac78512862cc47fc8acf1296200c49a8945122e0054218879705721ec40d68491103a3e1c08c889b07660924141802503f61dbc6e584cb1015003e00a83bd00a6003c7ae8318801f1e144a1816d00a602442f88a39175e2cc400a835f03de0ef405b816d0a0a15fc30e81330f3e39e456380a302ee13dc0078a1f08b6104a048c0dd14d1014e5418a7500a6277a026c08d0099022e5d785f71eb20a0c163808d01223e6c0b1405380a634bc06e878512862ebc5678b31128a025453480b902f2080c6c082c107ee2f0466780010962022c77640b99a5e1e144a18a69159e2cc44a285a10172189c31289f91dee360416083f71586000455c808b020d02e669781ca812b2a0c53a8095017200540298d2f0f0a25144a1881f16622a04772873907c609cc58541598f0a250c5988945103e26844d38c270e72225c7d486e71dde18741a58b12812b2a0c0298d41128a245c05c809513ba055e4f0846b1361025602980dd1a82251448b80b91cb2250c598894b126a2df41b68d2f02ae28e40cc86270c4a02542b98a7713461e9c75783fd1bfd02564a18b31128a207c48b816b1c422ce44e281591322361c7fc86cd18361b3c04a81a50a7105ae4a28b7d01ce269c143898682af014c06e8d41128a245c05c8e5912862cc45be8d2f0a0a15fc0ab8a772302309a0abce8907fe0ff430e80d315a6143461384a7057220745dc89a709223b7447640b981ba02e46ca816c81b71df465b8eac817305b402980dd01721e0c4a18b311cf21ea41f1810902ae036c51e4109802a2b1466d80830399036e6978ad30f06250c59888c70f5225145be815701b628dc4ea89b9133625ec67084a707fe0ae42c6881d1c3a23b205cc0b902d903c64ed8109130102e600a811500a605ac6a040539506037402980b90f06250c5988d95159e251444981ef01e205ee0bd89de81e329a4312862713f23bdc410881710ba21244ef80c5a0d2360416083f7108102e65a78053802a014c1a980dd01720ed443e8083158a0f8c078816c80a70c643c389431662014c062819ba4824922062c05306321e1c4a280c514f2278c54589c70cee20e2062c0dd063202e43c3805306da28e4062894516fa250c5988acf033618940ab81a71c4227044e289b1067a036445a84e6834f0c643c3805306da2a040738a7483370c640cc89e31516271c4c482b90f5a3c2478e8c3f0f4a09343a18dfe83330c6400a84310f2e309c4f08987138a0ae47848c3f0323093427940c5928a245c5338a6d14d6378c4df87570189014e05c80dd06321e1c4a18baf159e2cc44a28053098e07bc0cc8c79033605fc0d38d7f02f23bdc1018ccf1dde208442e88c303220e748c086230f460bfc59581da83230c643c38943175e2cc44a28b3d032227544d8897313ae2fac7cd8fb4834f037405c81991c6a066e18c878712862cc406d861d24ed036e18c8787128a))) (q (ReplayFast.packedGroup 6 0x242027c1f90d6202e2026ca8301ba0174027804d09aa0b546bd89c4809b0ab44df804d05aa2d12027c00300ba037438a804f11ea1b7c39b805280bb000c06e80a52482014e026896716f22cfc090404d8afe1452007ca83001e000c00a8053031e0704140800f002a01340298d8301062374001824501ba01740388b3f0be20dfa038ca6b13020ab451a89a113ea0ce46178b7b1296250c2fc893516623abc0688ee480bb45a400a405381ba003c00180531d7a01744fc8057802a034c46e405380ae0374026800f000601c40298a69138627e415d8a39130a0cc44728f09216a250c1cc83fb07f22cc47778dfe80e3015c0f780dd002a10c43c18a691296250c49a8b310cda022c77d405d80ae037402e40538d6200541a383bd080a23740298181091a42a411b80a1001a078407b895301623dea02ed24104dd015e007800300ba015c8f78057002a0d1c0388715003a03160628e7e813b027425140c5802a2d1c1e7845109f20a1470a8e69042101c63588241038a02e202ec0dd08ce013674480910c3a12ac00180150e2a02942ac804f11ea013427c8e8c809b000c38a80a50ab2013c47a86df0e6e0504286804c809f00544218e82809b000c2ac80a50282013a007ca83000603740078d2f00ba1e1c4a18b31009a0314038819b002a0f341da8449070e034e07e8b5b0289031600a804d01770f3473f8002809b037402e800f1a5e1e1c4a18b31129624d44a28b7d002a10c43cb8ebd018a024402680bb0c42188c27f8d29149a25f44ce8a310f46098c75784f2817738d405d80c5801e017406e8ebd000603146978787128a2df473f816d071e1092062c0030e2a017400780dd1d7a243406e814513e901760018559001e34bc3c38b330afe017406e800f1a5e1e1c4a18baf1d1214541568739177227847938a4c8177003c06e8d4300e33ba4534405d801e000c06e80150e2a15fc6a08943166202ec24f83450dbe1cdc28a8e88809f03744df88290f0a27d44a1807102d9003e001813101ba005421887970632003c062805d0f0e25144a18b7d1662034c02786210c4634a4526897d1462370c1318191062d034e18c8787128a2df459e89db13020ab44df8d19146a04d41318317023a0934575405d818a0374007831903de000c00a8431178a1e1c4a58943126a2cc41f0916d00ba29a404a8c26818b0374007831901221e1c4a18b31175e03140b68172818b18746d940b987a239fa052c715002a230405d400f801e024418c878712862cc47748e34809f0c643c38943166225145be804e811747c4217405d8a1e0052027cd17009b066451c400f81220c644e1800f03420c646be8787128a2df400182d7071e39fa007c0030afe1c5474182410d6247f436e87370a1a38d2001ca8314ea003c00a8003031e01340d0902d15010136001804f009a29d2027c00f002a0f340b4404d801e0054001833f031e360c06e804d012201743c1894316623a1c1f1808b009e40cc0a8404fa086098402783710619022e00a83cd00fe372202ec015067e15fc3c188bf1286013c59890331c6a15d43ca404d809a00540078003031e06e4048805d0f0625144a1891716623bdc6678eef1572022c140405d802a0a4c0c7404d801e0054001818f009a410c4fc8053802a1014786404d802a063c0dc89f9002a101408a8108800729d4001804d001e03740298ebd08ca2ea2029c003002a003c026834901ba49040298acb0f4a1e9c94e83e31b3d014e0019241012201340078015080a3d4c786821d0f0625144a1881f16622c2c6054003809a003c06e80150122000c0298ebd016e0bc42188783128625345988baf12163bdc6678eef08ca28e48b28a4b08560292001c00f009a024405b82f1002a15fc3c1894316623bbc0298ef7199e02ec2638e890f06250c5d78b310c3a292c7ac8413000631c2029c091009a003c4fc82f1002a10c41b68f5300ae2cfc30e87830e821cfc706894317562ebc09e891c809b003c17880dd002a10c4026805314ce260c4e08a3711ca252c4a185f1126a2cc402e89f700ae15cc53b8c271dca3bbc3138bab1dea198c3b6405d91ca250c5988ef7199e0aec77780b880af00541de840519520a02029c0dd009a003c00a8783128a2df440f805300ae031475e805d080a28e4786821d01a6388458589c481a725145be891702820054218879701ce25c44d38491186606b43be8c6d09e5031606e804d00a6015c3c189431662252c49a8945001e490477480d71dde19b406289f91cea22d406980d90662261a062c0dd009a1e0c4a18b3100a6003c02b894b126a490406b866d1dde25144fc8e75018a22d406940d7802a0d1c1de840511ba060422c828f1c8103163c189431662333c7778ef7157222d44a28b7d01ae376c06280eb130d034e4e280d301b1035e51d837f0a1a036202bc78312862cc44a58935128a207c5be891714d626044df8a3500ae0cc4083405d8282422c90d899512ea26cc06d8c3e80a70a3406e804d14d2014c02e40c5857602e678483991bfd01763c1894516fa270c51c89f9130a0aec03388e1063a35d2029c90d02d9013653a828d01ba01343c289431662351c254404d851a014c8f7809101ba1e144a18b310a0a0f8c0298593001e005405d84c7017227e44c2878512862cc477b8eef199e207473a8945175e) (q (ReplayFast.packedGroup 6 0x2fe0008a408177000454a40b180022a72055c001145902960008a52813f00041ee404d800229f2020c0011359001653a8001000a02fc02e8a89007a00144e1857f14d245945258787128a250c5aa8b310c1618245b488c700672ebc59888f923c5001600289c300022a1c02a8a8316ae1f2c5084005807a001402e8033138600042c986610f0a251448b82cf006227e45aa8b6912862cc44a5893503de2a0c5448a8116ae1be4508879b023a013447f809122b61444442876f0e6e04e449b887305120a4473e877b1a6a0102026ca830f0a25145448b570062250c5d78b310cc2164c56980b101723c12019c7df00ba2a245a4803d1d12270c508875d16aa2da455f87030c021fec42480c11256205456c8b7d074e3eac5fc803111661e144a1894f16f22cc440386d512be0fcc49d8adb057e027c317878516f6250c0198b3101e6223c27885e6804f1c143cd824d0d1d0016544805d13861e144a28b55122e2df405d86c50cc200f42c9800516d22a0c4d286f9035a3c7c05288ff17ca2b4c02680b0800b00f4002802714210016218875d0b26269474480ab000902ee02e89c30c96465c3c28ead128a0b3c4d3404d919a1e144a2891712862cc44a58803116606b47568d5b1ed21df473e804d103902e63158ebf0c563e5c7ad8b2b0a3e231c7b284b1065e2eaa059c62b128a250c5aa8b310c023b4c3cd8709088a223a058c785128a2d547698601129624d448b8ad316ae1be42ff881915b2205443b88db1176159464d88850ede06b414f40ad975e2cc43158f9716ca23e44638bdc812b2ebc59880950a3e3d6a022c78f015900163008785128a245c2ff8b5516d2205445d881910ee217c5f28ad9157e250c5678b311296200c4598b7d035a3ab40028d5b1cfa1ec45cf8ab9008a18bc29d8b7a815b3c942ec846081571c143c289450c021c0c40c8877102a22ec42f89431662252c4018b7d122e06b400287991f0d00160d68d5b054207dc0ee8005065a19ec695848b0d21029608d811d05bd009608e86f901221df433b867b027e01c4422886b113a233c3088025044a0ec41fb810f1b01028637c8785128a2d543cd811d12862cc456989410bea17fc0508f0f17ca19543c7881c81431e144a58803126a251448b824d05321a4c3b781fb0996373204acb31010a3c947cb4091823a1a3c47d824d11fd02165d78b311eb63e5c47c8f2b04f62f7201ec03d00e901c655c84b116fe221201eca39007a420402e40678bf603ea01ec03d1471013624884f5008a18c42f3403d94ea013401e89c300ba4a94541403d94ea00f44e1807100ce29d2038c9c306320b5419889850ba205f4232819f161e006441a808900b6055447084ad08ee13942b78571007e078c01781290919013e3c3894b126a250c5b28da11cee013a01ec03d1385013651c805d009a4202033c787128a2d545be805d16d201c4042806680e31e1c4a2877d00e1021633d86790c1a0212045cc3708ca007a026c04d00e901c648b8b3d16aa2cac49d8b690c1e02ca026c04d1471018e1d78e5c809b1f1c0268a7480a703f466f8182807b017451284870f06183c5de89450c1a018c5aa82a5007901364e1804d00e2017454480830f0a2de402985a1016e269405589df0f2248aa038c9c3010601c402e40838fbe4152038c0711511019e3c489451656019a038c785128a250c5bc8b5516d2292c3068b651b6a48aa026c9c300ba05743c1894516aa2da4026898480cf1e0c4a28b5516d2183c6ba82bf1c8644e47ed405d80022a1a02bce671c19014e0d68d6d128a245c5aa8b7d16562da43078f1f0b3a2f947218734809f1e1c4a18baf166223e41ec404d8f0e25145be8b3d00ce165c18e8ab50c1e0af415f8e428093024c7b2401585aa270a008c6250e862dea000c0150faa01d400087bf0029003e1aa817700f203a2001cfc10159000654480150006003c00083cd00220124394879e8023000c007800101ba005405a80110f06252c4a1893516622a0c00a83cd009a49045128bfd180d01360268a6b009e050a026c01506aa0f340a682f715f61dac1c0887d06f600ac2064011802a02ec000cacb0002013400180dd00ae47bc06e8003000201340089241024e1e92008c0150e2a05b473f8b47079e111c1428f4680032a0c18c8b4501ba017475e89f9002a0ef4048805301ba017475e800106320134007800308621e5c0a28b5b002205dc07e89e1138a269c51d812b05721e1402d89451cb62df416d81a909e501760008319009a024402e8b45222a188471a89d7149a370c4f8405d809a003c00a800300ba0064358835f00020c6406e83bd028a2d6c3c3817701fa25144a1865102562df4598805b002227844e28b9f0342086c10b844b19660e2202ec09103de000418c801508621e1c4a58943126a2cc402e9115144a0254336405d802a014c51c83bd06da0c6406e878712862cc40488001009a003c00184310f2e05143728b5b002205dc07e89e1138a364409582b90e66016c72d824909e5013e0a280119dca0f8c07f40018632013400780b701ba05b400889fd14da05844f183f70b421e1c6d789451286189c5988acf00024422008c003009a05b418c8053001e03748f7801506be013c0b6871515921e1c4a588cb144a29a42b180c50022083465084d280a73a24026c04d121a) (ReplayFast.packedGroup 6 0x17fc7c3889100c625142fa81a100b62d545348abf090a1b9455a869f02be00fa04ac075012a017204dc0810079025601e808100ba00f400a89c320aa00140838015000e106c07d85830a7e11d465487b50ea2039c091831501f100f603a8a89007a0054023805d138602244ef8b730f2100f6544805d002a07ac04a89c3007a1e144e180e5002a25144a18b7916aa3b4c5088a391496183408f403d812a0054072803d0f0a25144a58943129e2de45aa89351662201c7698a111472269470983a712be183406a829d102612c48c6403d8f0a07bc0728095007a1a0c00a894516aa2df47698a1114720e9c306860f08ca02bc40a8985057a21540d98196812b01744e185930232198400a90550afe025404483a701ca1e144a2894f16aa201c7698abf0a3a292c94d80b30a6902562bf801520aa0014341808303de1e144a28943129e2de45aa8b31100e02241d38abf12be147470983f315063b4c5258fa515722b6c429806312c63f52044c015142101ee7fc865513a1005600a807480af1c5c085403387f63daa018c78b129a20fc4a58803128a2d540198031022e046c121403192862cc438480130062015c56c89431662252c40184b115721e9c77a812c80af1e1c4a6883f0c6a015a039ca4f131201244f140338e020a643cd824d1a5500c62af851b0135005602e801511320054019831913860b54198898508ca292c17880e50862020c03982c9144a1e0c4a2894b12862d54018893516622ebc7d289f9080a01ec3158f5b118e134203dc095020a2a0477d866d25423a6466286351dea228a039c01500660c644e182d5066226142328a4b01ca10c401e8a750df201ec1b68e8900e628943c18471128a250c5988baf017101ce20285c708ca292c0be89c301062c3c00c88350146067c0448b55059e1e6c540838f195244a4005807280f7031c4e14033938600540198898807f08a47c34033807e03d4525862b16f600fc07a8a4b01ca1d043c2894512862d542ff8ed30c0200ca01fc0f5149603943f9803f13be0ae4031807b0f0a26944a183e703ae2cc43848c9302262b6a03dc01501ca001401f89df0572018c3f980f5149601ec041810116f618d4319810902262b6c380810c822718340894109968a3fe2080c2b90fe6292c9208095130a23944a18acf15de0f8c082403f8fe601ec07d80f514960db4072843101060bc420281050f0a252c4a1893516622dec38487a70c6a2eac13682670ed24a843728a81097a379401f828502023a6a082c737248234d414040f5825638d206aced30c1a468a04ac35f077238e41dd845c811318ac04488eb12ca16a406a84ad23ca07cc0058e9a810b18d41fd87a8802b017453482e3138629a45448015010a368c3c3894512862d54598860b020a0392042ca6905c6270c00a815d1512025453480830f0e250c59882b506520014525916513f246b430284a90e6e021451c4095822a29a200ac05d14d2025400a82e301e903e6138802e81eb2a2453489c302ea03944ef89a505721e140eb806312860f9c5988cd11dde03e200ac095002a270c098810913ea03d44d0413188220d240038f5320b60acc64181e715ba34d2084c095002a270c16a841101f60d240848787128a250c0188baf0da227c2084c4111b75005604a801514d22a240848e6301063d4c3c38943166217d40028a4b22ca46b42548737010904268d4809580ba29a4171805d138629a404a808315120c645418787128a2d543058943166204167698eef13be3fe466880f98c122b6a072c083150502561af809501f6270c208903701ca001c83d910719062ecc56e803f0a061b7429f803d147217ec79840bd8bea27d204ac9c314d201740638f53017a020c54487830bea025439b9241010a398a05ec109007902564a18b3122ca1e92042c405173208ac042871709420a142a8852a810b067474d4083812a07ac3e48075010a020c04a408580ea270c04a8331130a021404a82d520aa0c6406d80bd01cb0174063c1050f05021604a82d50662031c82a8319007a02140728984810b2a243c1894500ba021453a864b232e0b4a042c6c50f06250c3ae8a4b144a021474440e58d6e0392063c075012a020c03a8e3501f2085406340f9812a03e40ae410f83c20d5a07cc09520aa0c647a980f908ca425207cc0950632119416a409581f201745b1809481ef03dc07d40f98f8e025603a810f024e04c407c805d13862a243ae8a11074e292c512878712ae250c30080ad012a0cea098c10f00ba04ae2fd8d6481f3017408c80f9021e084c708411f96ca36d2087c0751512270c7448127021e38d402e8a81142228e452583a70c1a1e1c4ab894316f21bdc5b288130da9043e093810f00a60174508878716f21b541f1811e80cb15dc03241278fbe0462087c10f00e90486440843a82330464534411f8f6a0a0208cc1091472181402e41158bea38d2087c9c313f20ad402e410d875a255a084c14700b902f620283470d56113c05e41078f0a04164a2803113f103fe202838481f3001403a400180020d9a07bc0010d01001e000800681e7000424740eb800212fa073c0010a99037e000825281bb000408240db800245d206cc0012369035e000916e819f000406740cd80020332069c00113cd03460008a18818f00044e540c58002031a060c0011319)))) (q (q (ReplayFast.packedGroup 6 0x740834035990a036406b809d0d45007607b806b13f228e4232809a8003001400080690046007401a8311010e419403580a3021203bc3c18941050100d6011897506722652007cdcf13350006002801d00d6000405a801f0046042c597808700d20c4406180a9011200d4002817d03e231742dd800f01c638e467f4089803a0004011810b13f201a40638783022a0432000c00100b900a6158828b030900060438029022601a404480008053001410480292209021e00e8023010e0352051c989067226a2043c005010e01a400e806b004627e451c81171496022423e810b13be28941918096810f036c034c01d0046035400e8023062201a400f8087000a05f4804408780ba01ac3c180a31d1101a60658004803b008c00e805d02f600740348087151200d60358783128a250c5988b5513f22a0c5258a3913be00d477b8c930e122072043c0230226007403480a70622021c54480c380d649043c18a39128a252c4a18b55126a2cc493b866d176e183492f86e9198a27e47f4826a810f00142dd81c702fa030c38b86a30a4a125c33a80ed0c8208bc04340c3800a2c5482440a7800a01a400e81ef00d6008c0bd8a39002e289402e80978c1e00543c18945122e2a0c53a860d090e1be423c8ee680d30074011817b00570814002401d80ba00140538097003a321458a8113000314440358783128a252c4a1806916aa24d40158a89000227e2053c09700d638d43c1806900b9025e002801d190a2c541e5838f00d62f1425080970dca3b9c02e401d822601ac011831113f2046407b8a39003a026e04d8a4a803b001411d80c301ca029c00e8223156104660028089040a292c08bca3901371e0c4a2894316aa2a2402e8b310135044e03580ce821b031c597810b1286458c59883230a15042e020832301a504260208339018101ae093806b0046041e1bb8a10820b034418f80d280d7049c03580230203269419a8a10816f0cd44cd406b80ba049c01180f3020a04040938023062202dc01e80150f06251459e89431662224c5aa89f9151229d451c8a4b14224a5c1cb8c55169618345b2860f0cb22b6c163806b04ea3dba082c023024e1194079410393060cdc5074101800a008c093820501e503e60688335008103de0028023062214ca079cc65142103be4d78339131d039e7088e3481cb00141578bc681bf465c49f8a3881ab261419c89a4818f268419189da8187001491f8234812b001403e809480d317ec034407380e62a5a05ec1031a2902e6061800481670e6c0024069948601a44f740a3951217d44fa894114d902160028e5f050101a64a08a3c80c303cc2fd8da6808f0014271802e806706ac787402380ba011c01180610066037a011c005002a018401980b30f0a252c401894516aa028c341802301f6173c03485ff0afe27e476a80850c0220545088985144a13344d28855036a004c0c48c30810b00140e38bd3010a03641cf40b3814600cc3c289f9000a127c2a086e5128a2d5426440af800a171c03e895d0b3e035c23784a4814701840198785128a2d5454189f914ea265c5084085800a0d04298403380461f2c019408395ca1e12034c0611505018e05e85f514da28344cb8a6680c3008c3e38032808f0204011403f8b9e001201ed149000900ce07b802380ba2a24011803d007d008e544803f0066008c70789f91422277c1608397008e2a043c389570f6e2de42ff80ee808f1d743628069164d008e01f8033004627e470880051422161c4d28f791e0900fe5448e89006627e4508929714720e5c71a8a4b0f0e183479689451286253c03088931662201c042812080670174544803300c600f64fc803d0f0900ee00284a10e2e1502015c02b007500ce4fc803300c6020c330803f1d121e144a2894316aa2cc40238a39013702145b2852f150500fe0028023067e3a2401f83cb19e24194140403f800a008c4fc803300c6020c74482090a221e144a2894b12862d5449a8001007700fc142803b1c72379201dc03b056240140c2400196622a0c51c84a90cda3b543078d6f16ca00047f44097800a2d7409786a28107033c031c063010502567f7853e8117001419f8d310e46185410440838fbe3a24841403393f21e144a2894316aa2cc4567857f1c6a00cc041808b24ee18bc04a82c107ee2b0c768866d14722074362803517b902564a089e281170014011857f0106033c19f8dd101130014789808a810738d4031c7df065100fe0168e39050a429a01ec9411505008e02e8a8914ea008c01e89f914224a5c52583970f0a00fc4a2894300c219945aa8b3116963fb47ad870311fd01861f58efe8047017453a8a8900c600f4011808300c600f44fc89df149628e404c82c107ee1e1c3028ab5012e250c33b80608107018c01e8e89004727e44ef80231495011e02389d680c729d401e89f91512292c0318a390f0e18144a2894314d22d545988b65010a14bc3ef8a8280c73a240028a4b067e1e144a28943128249f4056404787ee0b045988acf1a1a3b445b7813f0c6d00f602e8a75151200f42bf89f914224a5c51c803f872e1e144a28943129e3bfc3068b551662201c5a58e4d18aa257c34d843a807b39544fc8a890f0a1f7c54189411c690056166800580ea017404d805d007a270c04a89df057202241d38015008e001407d8083155a) (q (ReplayFast.packedGroup 6 0x160d1800481a3401c00240cf974e0012066c5410009032e6428004818f13ec00240c387ae0012060c421000902fe81d8004817b187c00240bb8b7e001205bcf0b000902d67e38004816346e400240af8b160012055d1e1000901be00a806e815300548c340a791ce0012052c0151e1d028e3898004813f4134002409da41a001204dc14f000902668328004812f3eec00240919f720012044cfbd0009021e653800480ff2414002407d867e001203cc07f000901de03e800480d32b14002406785d20012032c3b70009018e0e48004809b0704002404b838e0012012c353000900761a08004802f005c3e3805d16c6005e02e8a890096005c00e800f004a2aa43c28943166201347084053800a07a4473853e804b001402580170002108439080251c21012e0008017003a003c71a8e890f0625144a18b5500822aa4508803313be292c04c802880830014744800f0f0625144a18baf16622d54000842100ae00f65088a4b11f200a65988a4b14722a045b286a8804b187c4ae401d800a0d6401e401780ba009400b801d1c22003c0214025800a003c00b8041003a2aa43c289431662251448b8029000201f42e3859f004a14fc23b8ec908de3e647df8d14804b001474485c700fa003c000859f1e0a14fc23b8ec908de3e643158fbf173a2c043258d0e803b01040148017003a384400fc005000201f42e38ec512ba410c1c78fbb0b3e3b2429486e1123500760028343002e0104014800f000238d400f8783128a245c00e8033017900763c18945167a250c5d78b3116aa245c33080010066192c3cd811d003a18340128005002a0e3c5d78b3100020db41df81a1049a0bbc787805b1bf2287c5138b6511f219c201ac0350f06251448b80010066192c53a91971fb101060208e11002e003c025804115122aa43c28943166201364948f04809701040008e11008f0014762895d04be0f040234041802e01040078e8900872aa43c38945122e250c5aa8001006629d43259197147223ec60e868d004e183c40a83ef13bd010674484c70052005c0078e35151200d63c18945122e0bc433080010066192c773811d003a183453a8101002a192c8cb8783128a245c4a18b5500020db460e868d004e1a542408815031a230c165804b14962d944b74029801e033200fc00500fa00041a1895d12220e3c00f891a802f017400b8019800a0814708401780ba005c00c4025941e29dc5118a490cb20ea47958670803b28dc0218090803300140008033040a007200bc001002e009432591970d6e00642e8857709da11dc56b4025800a1adc1ac801905564a3c0178e3500a600a4032401d8c961e0c4a2891701bd005e0f78017004a00ac5448021002a192c000836d0f063b9c4a28943122e2d54567801d07560ea48bf916301ba0c7c1f882c30cee3f5c47d918680670a0400fc00500a6007a012c0170056006c3258783128a245c8bf8a1d01ba19dc7ec401b80020a0420b8004802f2a240028015002e003c10281ef00361e0c4a28943122e2d5456780210c9618148bf860f0c1a458c06e8a0d205e0c7c1f882c3230e3f5a010c0050002014c140801f84662f3c7dd871109f1006e00282051471005e00286b70032088c140400f80ba001400087931c220014007800105ee0a02007c00500021e4c1aa801b002e00940078041009a02ec05f80b1004200cc0be8193021602d40698785003e02ac0758945128617e45de8edb122e2cc402d86971ff203a456c85bb08fe0292010c00500021e4c00d8017004a003c05f804d008200cc0c980b50f0603ac4a2894b122e24d446580ab017602fc34b866100423b6c95340218df6157c0fa80208067000400d8017019e00960028355076e03ec5a9840b1e16410c08882ef08b201e40b88382801f001400d801700021e4c01a8193004a09fc2fd80151336290c51b800f0141009653a80050036005c0008035032602d43c984310cc200943c18945144a183c00a89170c1a121c218800106da2a0c37c8ee71be600cc23c4025948628dc0078a3d13aa1e1437c89451296250c48b8b55112624d45988acf0f3600547fc8024806b006c067401780ba001400b801b00021e4c51c81ef012e2892011c9bd1505007600a827d22fe287408e92450cee009c6018f0e8037001400087930fbe036a000c00500460c4400e803504f2016400081c717a6321406c8129013e0974087801a80c30e7c002400180c6008c00e8035000203ec081808700ce09fc37c806080cf001400e8023006a152a031c035003a008c06883370181018600e800100c203ea01ac0010046007401a806301f601a407c40638046007401a8aa9007e018a01ac00500c6007401181c70b7e00d408280bf17a603641534035800a018c2df803500ce01da01ac005003a018c0e3840f0b7e00d203bc01d2382008a031c01d000203ec011807701f2018c034c5fb00d1018e0028077010e008c00e8aa901f20004188807d1d8a257448881bd2022027c88581ed024a018c2e380af0c8e3f8a031c01d000203ec3ff8062810f015400040618ffe018203bc05d000a007400080770f8e081407d878304fe25145aa80610bf6120a03bc05d000a0004102807680cf019c000406b800a3b9c80a8c1c803b01742d780018046000400e810080d302dc503401d8046000407980230002) (ReplayFast.packedGroup 6 0x2514459800f14222614525801f1d11004e0008087002d000e0088d65151200142c98003002600543c24003801e0004032808700fa024405a8099000500564a18b310cda4904508894b126a25145aa8a811506331421992a08027003c000857f00621c5c55880970132029c1808ca8802300540088013004a2a243c289450b26250c5d78b3116aa00f200ac6c500261e143ae894300320082009c049002328e46b280250022292c544878512862cc4625862b1d11004654482f1000200140198d65004600943c289431662003c0088213142226144d28a811496289400a8659002600d43a1863316f500d63c2894d107e252c4018037102e207442f88311b3200d477f806f067610e44ab4035886e032408d806e80231e144a7880712862cc4508801b150229a400880150c1240840b2860b10562b6a016c02d00c60222019c04b0d56033c236872300f20272011ca391aca1b143ae87850046250a018ce3515621dfc00680d1011e3efa012c0250fbe4202013c00100ca003c2a480b4804b1e1451c8d651d1200945448943175e003c6c68db2804b00140458a38803b00040438053002f000400b8065001e02c403e84052252220c7bb830c8037003c4c2401587e63712002c05d002a03ec002800f00020074012864b232e001c69780830f0a0e3c4a285fb122e28e400d81530135006e01284310035009600a80fb1c220074000801501f600142c98783128a252c48b8b5510060094013879b0bfe18041c7802b034229d40078a110752205445d8c9b098e1332015c09b0053106c02f402794ea00748d3402580020054032840b00bd007602a8014803700140078001002a001c0144015800a00041b680150c96465c00d8a75003a020c3c2811d128a252c4a1891716aa207c49a8b31004e1a3447d8ad9014a2f944668a89248212a4336802b0a260fd41f98b0900e22a2a00ec00f01a9006e00d80150c960014007801d04f200943c48957128617fc30083a916622f94544802b808a2a0200ec01b086200548cb864b00020db43c18ee7128a245c5aa85ff0c02007200dca891c6a006c0028e8901b600d40214025800a003c13c8025141d006e0008015000a003c218801b005334bc53a80258f12251448b8b55232e192c000836d1dce009c47d811d014900560128e11004a003c4c286c5000a005413c8a110f0a25144a188b30afe292c544801f975e2cc4000836d10f63d943158cc916ca0fcc046888f02ce352c45a85ff09e90056544801f004a00140078001003634bc2c98a83134a005453a4025801e007c0028e3514961e0c4a1894d129e2cc448588071d1228e40148279142200943308a89001e2614002860f150626947fb8031009d00a65448783000201944a18b31050232a45e783e306061e9c39b8b0c804b2844007898514d22a240b2902110562e0444f86551505007e023875d0d8a003c002801f04f21e144a1857f00470064744401f801e0014000801b1a5e1e144a18baf0afe000400d8e890bea1f7c00780f1148e18ac539401b80ca03fc82180b0800b001402080fa800b006c8cb864b000a07bc7738a39023a00ac30683a9003e008c53f401f8036001400f8783128a28e40158b5512862cc452586590051008e60e80231ae9006e012800503de003c00f8783128a250c4a78917159e2ebc4038033130a292c0798a390c1e17ec306801b13be024c29e8a11007e3b9c1d4881517ca21546e088f114e900fe007898524ca1e641f8815b150500ce00f86c500021d74019803f0f0501262fd8e34808f38440104041800a3842015d1970c9600041b687831dce251448b8b550c1e183400e4025801e001451c80250bf6021200fc00501cd0076052802714e9005e2038231016d001600b80050afe007c0f78055017229d40078b77128a245c07d80590c0217fc4a18baf159e2d5400e8a4b130a2a0c50889df1eda3fdc036401d81f618042ff868f004e02a40c68938802f001400f81ef002e465c0159197001e2ddc4a2891716aa1e6c08e8a7511f6009c34780a9030e14fa00bc0050afe007c0f7800f003a261452580f30f0a3b9c08e8943175e3a2450885ff075220545f2885510ba02e44ef80730092005c53f401d8d8a00142bf800f0eba3a2400e8b77007f00644a1401d9d120004051801f003a0ca4773838f00ce01e40638cdf005e125427e8542805700740358a74803f26f40a5800f003e0014079401f9d12192c3628785128615fc00cca4b015a2a22002c00100ca0094002400f801e017200bcaad128a2d543cd83a912862b3c4a58935122e0c7c4788ab51dd639f463382fc801f005c0078e10802f003c07a802a801f028400080770b8e003c04a859f0942025a007c0a10b8e01dc00c8017001e007c55487850b3e251423b8b550f360e3c0b780be805700fc02d40198032016c01580f5007f292c51c87f3001e1e0c30680171dce04744a18baf166228445b288f90caa0942011c18d0151005e01f8e11007e003c023801710da2aa402d87010fe603d44a18b31001e312c51c8a4b0c1e18d403d83d8802f00fc70880010046030407a801701f6015c02091f4807f011c0118001007e016c37480531501016e00b8a82808f008c37280bb0096027c351805b08ee46fa011c0170045007e0508001008e007a050c00f002e031200ac0150141))) (q (q (ReplayFast.packedGroup 4 0xc00a80070022003c5bb8943175e15fc00980fa802f00040028033002e006600080050006001c0078137005a03ec061809b00f2013400c83810a0e014200cc0fb070a0e1c11b80510072002a00bc0050002025c2508721019900560088003000a003c00080150052030c03c803b015e38e40178063045600b4132820f0055005601d80968027004c6a6800301f6003c2fa80f08027000c4ac80fa8023000c3e58b63000701740088003000a003c079800f0002021c0138d2e8023000c1888005001e000400a8003002600442c98005001e000404380ef1a5e359400b80e0802700140098311000a003c000801584f2016402580cb01120e3c2508cc71dcd004e0008311001e0194043807f1a5e101471a912901fe005c7bb9219027500460018005001e00040198d2f011609e2001c78512862cc4002800f000200440018013151219b425480f507c62bc452580650c5601a407e8e8901660a02009ca8900061e144a18b31000a000407a801312620004002800301ea004c00e8e1080270a04053823303d2077c0098087012e10b2009c71709f1000e008800300262a243c285931286009c5988a4b14222a0c3078b650c1a196432a8ff715b5004e54480110006004c5258a390f0a250c59882b680272a2451c80050006004c36287851286) (ReplayFast.packedGroup 2 0x48da005c07900c202ac0058df0802f005400880170002000c003857f000a003c5bb894516aa007400c801b01f601644a58a110c02012c061807912862ebc49a83850c72292c2b08f6d150617fc3148ff715b22ae4133801f029200bc25080d10dca1cf4540401f99b2018200ec38f0f361b9405e40138002)) (q (ReplayFast.packedGroup 1 0x540038011001e2ddc4a28b550afe03ec002801d0186006403c804b178a005c20f841d15fe191c005800d0012130c226838b005e12842b680d11606) (ReplayFast.packedGroup 0 0x3a805d0006020400980010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h44 h46 h51 h52 h58 h59 h61 h64 h105 h115 h122 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z4088,Z981,Z981⟩,Z1555,(R u46 Z2339 46)⟩,⟨⟨(R Z468 u66 66),Z3568,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1148 71),(R (R Z4153 u51 51) u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1701,(R Z2511 u51 51)⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,Z1353,Z1889,Z2768⟩,⟨⟨(R Z787 u72 72),Z4024,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1462,(R u121 (R u105 Z2096 105) 121),Z3052⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3385,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z4105,Z1019,Z1019⟩,Z1578,Z2388⟩,⟨⟨Z501,Z3603,Z501,Z501⟩,(R Z1187 u8 8),Z1736,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3803,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1383,(R u70 Z1938 70),Z2791⟩,⟨⟨Z845,Z4040,Z845,Z845⟩,Z1491,Z2170,Z3211⟩⟩,⟨⟨⟨Z368,Z3439,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4121,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1612 u64 64),Z2413⟩,⟨⟨Z538,Z3644,Z538,Z538⟩,(R u57 Z1229 57),Z1777,(R Z2697 u115 115)⟩,⟨⟨(R u7 Z706 7),Z3854,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1403,(R u7 Z1978 7),Z2815⟩,⟨⟨Z880,Z4056,Z880,Z880⟩,Z1513,Z2259,(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z428,Z3508,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4137,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),Z2435⟩,⟨⟨Z575,Z3708,Z575,Z575⟩,Z1307,Z1842,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z751,Z3880,Z751,Z751⟩,Z1419,Z2025,Z2863⟩,⟨⟨Z926,Z4072,Z926,Z926⟩,Z1533,Z2276,(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z4092,Z990,Z990⟩,Z1563,(R u46 Z2343 46)⟩,⟨⟨Z474,Z3574,Z474,Z474⟩,⟨(R u71 Z1155 71),(R (R Z4157 u51 51) u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1710,Z2551⟩,⟨⟨(R Z632 u69 69),Z3760,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R Z1900 u69 69),Z2777⟩,⟨⟨(R u1 Z795 1),Z4028,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R u121 (R u105 Z2104 105) 121),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3403,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4109,Z1037,Z1037⟩,Z1583,Z2393⟩,⟨⟨Z507,Z3614,Z507,Z507⟩,Z1200,(R Z1744 u66 66),Z2685⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,(R u70 Z1950 70),Z2796⟩,⟨⟨Z856,Z4044,Z856,Z856⟩,Z1496,(R (R Z2196 u41 41) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4125,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1620 128),Z2418⟩,⟨⟨(R Z553 u44 44),Z3654,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1235 57),Z1803,Z2707⟩,⟨⟨(R u71 Z721 71),Z3861,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1407,(R u71 Z1993 71),(R Z2832 u51 51)⟩,⟨⟨Z889,Z4060,Z889,Z889⟩,Z1518,Z2263,(R u128 Z3299 128)⟩⟩,⟨⟨⟨Z440,Z3517,Z440,Z440⟩,⟨(R u7 Z1113 7),(R (R Z4141 u51 51) u115 115),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1661 u41 41),(R u46 Z2450 46)⟩,⟨⟨Z579,Z3716,Z579,Z579⟩,(R (R Z1318 u89 89) u122 122),Z1849,Z2755⟩,⟨⟨(R Z761 u8 8),Z3884,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1426,(R Z2035 u8 8),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4076,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1537,(R u105 Z2313 105),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨Z998,(R (R Z4096 u51 51) u115 115),Z998,Z998⟩,Z1567,(R u46 Z2351 46)⟩,⟨⟨Z481,Z3589,Z481,Z481⟩,⟨Z1168,Z4161,Z1168,Z1168⟩,Z1721,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3769,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1375,Z1905,Z2782⟩,⟨⟨(R u1 Z804 1),Z4032,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1482,(R u105 Z2112 105),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3417,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1045,Z4113,Z1045,Z1045⟩,Z1587,Z2398⟩,⟨⟨(R Z522 u67 67),Z3619,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1212 u72 72),Z1748,Z2689⟩,⟨⟨(R u7 Z691 7),Z3827,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1391,(R u7 Z1965 7),Z2802⟩,⟨⟨(R Z866 u2 2),Z4048,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1502,Z2250,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4129,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u128 Z1628 128),Z2424⟩,⟨⟨Z559,Z3665,Z559,Z559⟩,Z1277,(R (R Z1824 u44 44) u52 52),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3866,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1411,(R u71 Z2000 71),Z2846⟩,⟨⟨(R Z897 u66 66),Z4064,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1523,Z2267,(R u128 Z3303 128)⟩⟩,⟨⟨⟨Z450,Z3524,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4145,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),(R u128 Z2480 128)⟩,⟨⟨Z599,Z3722,Z599,Z599⟩,Z1322,Z1863,Z2759⟩,⟨⟨Z771,Z4016,Z771,Z771⟩,Z1449,Z2048,(R u128 Z2887 128)⟩,⟨⟨Z952,Z4080,Z952,Z952⟩,Z1541,(R u46 Z2330 46),Z3319⟩⟩⟩,⟨⟨⟨⟨Z187,Z3378,Z187,Z187⟩,⟨Z1002,Z4100,Z1002,Z1002⟩,Z1572,Z2383⟩,⟨⟨Z493,Z3596,Z493,Z493⟩,⟨Z1176,Z4165,Z1176,Z1176⟩,Z1727,Z2583⟩,⟨⟨(R u6 Z650 6),Z3778,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1379,(R u6 Z1921 6),Z2786⟩,⟨⟨(R u65 Z821 65),Z4036,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R u105 Z2145 105),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3433,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),(R (R Z4117 u51 51) u115 115),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1601,Z2409⟩,⟨⟨Z528,Z3633,Z528,Z528⟩,(R u57 Z1220 57),(R (R Z1771 u3 3) u51 51),Z2693⟩,⟨⟨(R u7 Z700 7),Z3833,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,(R u7 Z1973 7),Z2808⟩,⟨⟨Z873,Z4052,Z873,Z873⟩,Z1509,Z2255,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3498,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1093 70),Z4133,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1634,Z2430⟩,⟨⟨Z566,Z3689,Z566,Z566⟩,(R Z1292 u58 58),Z1836,Z2736⟩,⟨⟨Z739,Z3875,Z739,Z739⟩,Z1415,Z2011,(R Z2855 u115 115)⟩,⟨⟨Z909,Z4068,Z909,Z909⟩,Z1529,Z2271,(R u128 Z3307 128)⟩⟩,⟨⟨⟨Z459,Z3559,Z459,Z459⟩,⟨(R u7 Z1129 7),Z4149,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1694,(R u57 Z2496 57)⟩,⟨⟨Z610,Z3739,Z610,Z610⟩,(R Z1344 u59 59),Z1880,Z2764⟩,⟨⟨Z778,Z4020,Z778,Z778⟩,(R Z1453 u61 61),(R Z2060 u72 72),(R u128 Z2902 128)⟩,⟨⟨(R Z976 u52 52),(R (R Z4084 u51 51) u115 115),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1549,(R u46 Z2334 46),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z984,Z4089,Z984,Z984⟩,Z1560,(R u46 Z2340 46)⟩,⟨⟨(R Z469 u66 66),Z3569,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1150 71),(R (R Z4154 u51 51) u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1704,Z2541⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,Z1356,Z1890,Z2770⟩,⟨⟨(R Z789 u72 72),Z4025,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1468,(R u121 (R u105 Z2098 105) 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3386,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4106,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1579,Z2389⟩,⟨⟨Z503,Z3606,Z503,Z503⟩,(R Z1189 u8 8),(R Z1741 u66 66),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3816,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1384,(R u70 Z1941 70),Z2792⟩,⟨⟨Z847,Z4041,Z847,Z847⟩,Z1492,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3231⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3441,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4122,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1613 u64 64),Z2414⟩,⟨⟨(R Z550 u44 44),Z3645,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1231 57),(R (R Z1796 u67 67) u115 115),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z714 71),Z3858,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1404,Z1979,Z2820⟩,⟨⟨Z882,(R (R Z4057 u51 51) u115 115),Z882,Z882⟩,Z1514,Z2260,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z431,Z3509,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4138,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),(R u46 Z2437 46)⟩,⟨⟨Z576,Z3710,Z576,Z576⟩,Z1309,Z1846,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z755,Z3881,Z755,Z755⟩,Z1421,Z2028,Z2869⟩,⟨⟨Z929,Z4073,Z929,Z929⟩,Z1534,(R u46 Z2278 46),(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,Z4093,Z992,Z992⟩,Z1564,(R u46 Z2345 46)⟩,⟨⟨Z477,Z3575,Z477,Z477⟩,⟨(R u71 Z1156 71),Z4158,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1715 u2 2),Z2560⟩,⟨⟨Z633,Z3762,Z633,Z633⟩,(R (R Z1372 u89 89) u123 123),(R Z1901 u69 69),Z2778⟩,⟨⟨(R u1 Z798 1),Z4029,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1479 u89 89) u125 125),(R u121 (R u105 Z2106 105) 121),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4110,Z1039,Z1039⟩,Z1584,Z2394⟩,⟨⟨Z510,Z3615,Z510,Z510⟩,Z1202,(R Z1745 u66 66),Z2686⟩,⟨⟨(R Z682 u110 110),Z3824,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1388,(R Z1952 u110 110),Z2797⟩,⟨⟨Z858,Z4045,Z858,Z858⟩,Z1497,(R u105 Z2200 105),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3469,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),(R (R Z4126 u51 51) u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1622 128),Z2419⟩,⟨⟨Z554,Z3656,Z554,Z554⟩,Z1237,Z1812,Z2713⟩,⟨⟨(R u71 Z723 71),Z3862,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1408,(R u71 Z1994 71),Z2835⟩,⟨⟨(R Z892 u66 66),Z4061,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1519,Z2264,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3519,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1116 7),Z4142,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z580,Z3718,Z580,Z580⟩,(R (R Z1319 u89 89) u122 122),Z1850,Z2756⟩,⟨⟨(R Z763 u8 8),Z3885,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1427,Z2038,(R Z2883 u64 64)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4077,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1538,(R u105 Z2315 105),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨Z999,Z4097,Z999,Z999⟩,Z1569,(R u46 Z2353 46)⟩,⟨⟨Z484,Z3591,Z484,Z484⟩,⟨Z1170,Z4162,Z1170,Z1170⟩,Z1722,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3773,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1376,(R u6 Z1912 6),Z2783⟩,⟨⟨(R u1 Z806 1),Z4033,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1483,Z2117,Z3098⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3424,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1048,Z4114,Z1048,Z1048⟩,Z1589,Z2399⟩,⟨⟨(R Z524 u67 67),Z3620,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1213 u72 72),Z1751,Z2690⟩,⟨⟨(R u7 Z694 7),Z3828,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1392,(R u7 Z1967 7),Z2803⟩,⟨⟨(R Z868 u2 2),Z4049,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1505,Z2251,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3489,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1086 70),Z4130,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u128 Z1629 128),Z2425⟩,⟨⟨Z563,Z3668,Z563,Z563⟩,Z1280,(R (R Z1825 u44 44) u52 52),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1412,(R u71 Z2002 71),Z2847⟩,⟨⟨Z898,Z4065,Z898,Z898⟩,Z1525,Z2268,(R u128 Z3304 128)⟩⟩,⟨⟨⟨Z451,Z3545,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4146,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u105 (R u65 Z1681 65) 105),(R u128 Z2481 128)⟩,⟨⟨(R Z601 u5 5),Z3724,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1334,(R Z1874 u5 5),Z2760⟩,⟨⟨Z772,Z4017,Z772,Z772⟩,(R Z1450 u61 61),Z2049,(R u128 Z2890 128)⟩,⟨⟨Z962,Z4081,Z962,Z962⟩,Z1543,(R u46 Z2331 46),Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3380,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z4101,Z1003,Z1003⟩,Z1573,Z2384⟩,⟨⟨(R Z495 u3 3),Z3598,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1178,Z4166,Z1178,Z1178⟩,Z1730,Z2586⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3780,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1380,(R u46 (R u6 Z1923 6) 46),Z2787⟩,⟨⟨(R u65 Z824 65),Z4037,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R u105 Z2147 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3434,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z4118,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1609 u64 64),Z2410⟩,⟨⟨Z529,Z3635,Z529,Z529⟩,(R u57 Z1223 57),(R (R Z1772 u3 3) u51 51),(R Z2694 u115 115)⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1399,(R u7 Z1974 7),Z2809⟩,⟨⟨Z875,Z4053,Z875,Z875⟩,Z1510,Z2256,(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z421,Z3500,Z421,Z421⟩,⟨(R u70 Z1095 70),(R (R Z4134 u51 51) u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1640,Z2431⟩,⟨⟨Z567,Z3690,Z567,Z567⟩,(R Z1293 u58 58),Z1837,Z2742⟩,⟨⟨Z745,Z3876,Z745,Z745⟩,Z1416,Z2017,(R Z2857 u115 115)⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4069,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1530,Z2272,(R u128 Z3308 128)⟩⟩,⟨⟨⟨Z460,Z3563,Z460,Z460⟩,⟨(R u7 Z1130 7),Z4150,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1695,(R u57 Z2497 57)⟩,⟨⟨Z612,Z3742,Z612,Z612⟩,(R Z1345 u59 59),Z1883,Z2765⟩,⟨⟨Z781,Z4021,Z781,Z781⟩,(R Z1454 u61 61),(R Z2061 u72 72),(R u128 Z2903 128)⟩,⟨⟨(R Z977 u52 52),Z4085,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1550,(R u46 Z2335 46),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,Z4090,Z986,Z986⟩,Z1561,(R u46 Z2341 46)⟩,⟨⟨(R Z471 u66 66),Z3570,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1152 71),(R (R Z4155 u51 51) u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1705,Z2547⟩,⟨⟨(R Z627 u69 69),Z3757,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,Z1892,Z2771⟩,⟨⟨(R Z790 u72 72),(R (R Z4026 u51 51) u115 115),(R Z790 u72 72),(R Z790 u72 72)⟩,(R (R Z1476 u89 89) u125 125),(R u121 (R u105 Z2100 105) 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3388,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),(R (R Z4107 u51 51) u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1581,Z2390⟩,⟨⟨Z504,Z3610,Z504,Z504⟩,Z1194,(R Z1742 u66 66),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3817,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,(R u70 Z1944 70),Z2793⟩,⟨⟨Z849,(R (R Z4042 u51 51) u115 115),Z849,Z849⟩,Z1493,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3443,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4123,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1614,Z2415⟩,⟨⟨(R Z551 u44 44),Z3651,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1232 57),(R (R Z1798 u67 67) u115 115),Z2700⟩,⟨⟨(R u71 Z717 71),Z3859,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1405,(R u71 Z1988 71),Z2821⟩,⟨⟨Z884,Z4058,Z884,Z884⟩,Z1516,Z2261,(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z433,Z3510,Z433,Z433⟩,⟨Z1105,Z4139,Z1105,Z1105⟩,(R u1 Z1656 1),(R u46 Z2439 46)⟩,⟨⟨Z577,Z3712,Z577,Z577⟩,Z1312,Z1847,Z2753⟩,⟨⟨Z758,Z3882,Z758,Z758⟩,Z1422,(R Z2033 u8 8),Z2875⟩,⟨⟨Z935,Z4074,Z935,Z935⟩,Z1535,(R u46 Z2280 46),(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z993,Z4094,Z993,Z993⟩,Z1565,(R u46 Z2346 46)⟩,⟨⟨Z478,Z3578,Z478,Z478⟩,⟨Z1158,Z4159,Z1158,Z1158⟩,(R Z1716 u2 2),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1373 u123 123),(R Z1903 u69 69),Z2780⟩,⟨⟨(R u1 Z800 1),Z4030,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1480 u89 89) u125 125),(R u121 (R u105 Z2107 105) 121),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3413,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4111,Z1041,Z1041⟩,Z1585,Z2395⟩,⟨⟨Z516,Z3616,Z516,Z516⟩,Z1204,Z1746,Z2687⟩,⟨⟨Z686,Z3825,Z686,Z686⟩,Z1389,Z1958,Z2800⟩,⟨⟨Z860,Z4046,Z860,Z860⟩,Z1499,(R u105 Z2209 105),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3470,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u6 Z1074 6),Z4127,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u128 Z1623 128),Z2420⟩,⟨⟨Z556,Z3661,Z556,Z556⟩,Z1269,(R (R Z1820 u44 44) u52 52),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3863,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,(R u71 Z1997 71),Z2836⟩,⟨⟨(R Z894 u66 66),Z4062,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1520,Z2265,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3521,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1118 7),Z4143,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1673 65),(R u128 Z2467 128)⟩,⟨⟨Z590,Z3719,Z590,Z590⟩,(R (R Z1320 u89 89) u122 122),Z1851,Z2757⟩,⟨⟨Z766,Z3886,Z766,Z766⟩,Z1428,Z2039,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4078,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1539,(R u105 Z2320 105),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3375,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1000,Z4098,Z1000,Z1000⟩,Z1570,(R u46 Z2355 46)⟩,⟨⟨Z487,Z3593,Z487,Z487⟩,⟨Z1172,Z4163,Z1172,Z1172⟩,Z1724,Z2579⟩,⟨⟨(R u6 Z647 6),Z3775,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1377,(R u6 Z1918 6),Z2784⟩,⟨⟨(R u1 Z808 1),Z4034,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1484,(R u46 Z2135 46),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3425,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4115,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1592,Z2401⟩,⟨⟨(R Z526 u67 67),Z3623,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1214 u72 72),Z1757,Z2691⟩,⟨⟨(R u7 Z695 7),Z3829,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1393,(R u7 Z1968 7),Z2805⟩,⟨⟨(R Z870 u2 2),Z4050,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1506,Z2252,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4131,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u128 Z1632 128),Z2427⟩,⟨⟨Z564,Z3670,Z564,Z564⟩,Z1286,Z1828,Z2729⟩,⟨⟨(R u71 Z732 71),Z3873,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1413,(R u71 Z2004 71),(R Z2853 u115 115)⟩,⟨⟨Z900,Z4066,Z900,Z900⟩,Z1526,Z2269,(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z453,Z3546,Z453,Z453⟩,⟨(R u7 Z1126 7),(R (R Z4147 u51 51) u115 115),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u105 (R u65 Z1684 65) 105),(R Z2483 u110 110)⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1336,(R Z1875 u5 5),Z2761⟩,⟨⟨Z775,Z4018,Z775,Z775⟩,(R Z1451 u61 61),Z2051,(R u128 Z2896 128)⟩,⟨⟨Z963,Z4082,Z963,Z963⟩,Z1544,(R u46 Z2332 46),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3382,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1004,Z4102,Z1004,Z1004⟩,Z1575,Z2385⟩,⟨⟨(R Z496 u3 3),Z3599,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1181,Z4167,Z1181,Z1181⟩,Z1731,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3782,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1381,(R u46 (R u6 Z1925 6) 46),Z2788⟩,⟨⟨(R u65 Z830 65),Z4038,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R u105 Z2152 105),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3436,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4119,Z1057,Z1057⟩,(R Z1610 u64 64),Z2411⟩,⟨⟨Z530,Z3639,Z530,Z530⟩,(R u57 Z1225 57),Z1773,(R Z2695 u115 115)⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1400,(R u7 Z1976 7),Z2810⟩,⟨⟨Z876,Z4054,Z876,Z876⟩,Z1511,Z2257,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z424,Z3501,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4135,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1644 1),Z2433⟩,⟨⟨Z569,Z3694,Z569,Z569⟩,(R Z1294 u58 58),Z1839,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z746,Z3877,Z746,Z746⟩,Z1417,Z2019,Z2859⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4070,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1531,Z2273,(R u128 Z3309 128)⟩⟩,⟨⟨⟨Z463,Z3564,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1696,(R u57 Z2505 57)⟩,⟨⟨Z616,Z3743,Z616,Z616⟩,(R Z1346 u59 59),Z1884,Z2766⟩,⟨⟨Z784,Z4022,Z784,Z784⟩,Z1456,(R Z2063 u72 72),(R u57 Z2927 57)⟩,⟨⟨Z978,Z4086,Z978,Z978⟩,Z1552,(R u46 Z2336 46),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3339,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z987,Z4091,Z987,Z987⟩,Z1562,(R u46 Z2342 46)⟩,⟨⟨(R Z472 u66 66),Z3572,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1153 71),(R (R Z4156 u51 51) u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1707,Z2548⟩,⟨⟨(R Z628 u69 69),Z3758,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1370 u89 89) u123 123),Z1895,Z2776⟩,⟨⟨Z792,Z4027,Z792,Z792⟩,(R (R Z1477 u89 89) u125 125),(R u121 (R u105 Z2102 105) 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3390,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1035,Z4108,Z1035,Z1035⟩,Z1582,Z2392⟩,⟨⟨Z506,Z3613,Z506,Z506⟩,Z1196,(R Z1743 u66 66),Z2684⟩,⟨⟨(R u70 Z673 70),Z3818,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1386,(R u70 Z1947 70),Z2794⟩,⟨⟨Z854,Z4043,Z854,Z854⟩,Z1494,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3445,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4124,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1617 128),Z2416⟩,⟨⟨(R Z552 u44 44),Z3652,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1234 57),Z1799,Z2704⟩,⟨⟨(R u71 Z720 71),Z3860,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1406,(R u71 Z1991 71),(R Z2829 u51 51)⟩,⟨⟨Z886,Z4059,Z886,Z886⟩,Z1517,Z2262,(R u128 Z3298 128)⟩⟩,⟨⟨⟨Z437,Z3512,Z437,Z437⟩,⟨Z1110,Z4140,Z1110,Z1110⟩,(R u1 Z1659 1),Z2444⟩,⟨⟨Z578,Z3713,Z578,Z578⟩,(R (R Z1317 u89 89) u122 122),Z1848,Z2754⟩,⟨⟨(R Z760 u8 8),Z3883,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1423,(R Z2034 u8 8),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4075,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1536,(R (R Z2302 u41 41) u61 61),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3353,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z995,Z4095,Z995,Z995⟩,Z1566,(R u46 Z2348 46)⟩,⟨⟨Z480,Z3583,Z480,Z480⟩,⟨Z1163,Z4160,Z1163,Z1163⟩,Z1720,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z641 6),Z3767,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1374 u89 89) u123 123),(R Z1904 u69 69),Z2781⟩,⟨⟨(R u1 Z802 1),Z4031,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,(R u121 (R u105 Z2109 105) 121),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3415,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1043,Z4112,Z1043,Z1043⟩,Z1586,Z2396⟩,⟨⟨Z519,Z3617,Z519,Z519⟩,Z1207,Z1747,Z2688⟩,⟨⟨(R u7 Z688 7),Z3826,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1390,(R u7 Z1962 7),Z2801⟩,⟨⟨Z863,Z4047,Z863,Z863⟩,Z1500,(R Z2221 u123 123),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3472,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4128,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u128 Z1626 128),Z2422⟩,⟨⟨Z557,Z3663,Z557,Z557⟩,Z1274,(R (R Z1823 u44 44) u52 52),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3864,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1410,(R u71 Z1999 71),Z2840⟩,⟨⟨(R Z896 u66 66),Z4063,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1522,Z2266,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3522,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1120 7),Z4144,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u105 (R u65 Z1675 65) 105),(R u128 Z2471 128)⟩,⟨⟨Z596,Z3721,Z596,Z596⟩,(R Z1321 u122 122),Z1852,Z2758⟩,⟨⟨Z769,Z4015,Z769,Z769⟩,Z1436,Z2042,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z951,Z4079,Z951,Z951⟩,Z1540,(R (R Z2326 u110 110) u125 125),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3376,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1001,Z4099,Z1001,Z1001⟩,Z1571,Z2382⟩,⟨⟨Z490,Z3595,Z490,Z490⟩,⟨Z1174,Z4164,Z1174,Z1174⟩,Z1725,Z2580⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3776,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1378,(R u46 (R u6 Z1920 6) 46),Z2785⟩,⟨⟨(R u1 Z811 1),Z4035,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3158⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3427,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1053 u69 69),Z4116,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1595,Z2404⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,(R Z1215 u72 72),(R (R Z1769 u3 3) u51 51),Z2692⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1394,(R u7 Z1971 7),Z2806⟩,⟨⟨Z872,Z4051,Z872,Z872⟩,Z1508,Z2254,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3495,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1091 70),Z4132,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u128 Z1633 128),Z2429⟩,⟨⟨Z565,Z3684,Z565,Z565⟩,(R Z1291 u58 58),Z1833,Z2730⟩,⟨⟨Z735,Z3874,Z735,Z735⟩,Z1414,Z2005,(R Z2854 u115 115)⟩,⟨⟨Z903,Z4067,Z903,Z903⟩,Z1528,Z2270,(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z457,Z3550,Z457,Z457⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1693,(R u57 Z2493 57)⟩,⟨⟨Z609,Z3735,Z609,Z609⟩,Z1339,(R Z1876 u5 5),Z2762⟩,⟨⟨Z777,Z4019,Z777,Z777⟩,(R Z1452 u61 61),Z2054,(R u128 Z2900 128)⟩,⟨⟨(R Z973 u52 52),Z4083,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1547,(R u46 Z2333 46),Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3384,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1015,Z4103,Z1015,Z1015⟩,Z1576,Z2387⟩,⟨⟨(R Z500 u3 3),Z3602,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1184 u8 8),Z1733,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3801,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R u70 Z1935 70),Z2790⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4039,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,(R (R Z2169 u110 110) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3437,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1060 6),Z4120,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1611 u64 64),Z2412⟩,⟨⟨Z532,Z3641,Z532,Z532⟩,(R u57 Z1226 57),Z1774,(R Z2696 u115 115)⟩,⟨⟨(R u7 Z704 7),Z3839,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1402,(R u7 Z1977 7),Z2814⟩,⟨⟨Z878,Z4055,Z878,Z878⟩,Z1512,Z2258,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z425,Z3505,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4136,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2434⟩,⟨⟨Z574,Z3696,Z574,Z574⟩,(R Z1295 u58 58),Z1841,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z749,Z3879,Z749,Z749⟩,Z1418,Z2023,Z2862⟩,⟨⟨Z925,(R (R Z4071 u51 51) u115 115),Z925,Z925⟩,Z1532,Z2274,(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z466,Z3566,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1699,(R u57 Z2506 57)⟩,⟨⟨Z619,Z3746,Z619,Z619⟩,(R Z1347 u59 59),Z1886,Z2767⟩,⟨⟨(R Z786 u72 72),Z4023,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1457,(R u121 (R u105 Z2093 105) 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z980,Z4087,Z980,Z980⟩,Z1553,(R u46 Z2337 46),Z3331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
