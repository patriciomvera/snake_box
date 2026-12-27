import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114718415) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808193998979228) (lf 16643981414) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9076770979996205891734)) (node (node (lf 647215) (lf 17114800321) (lf 647215) (lf 647215)) (node (lf 11879686315) (lf 11275395112) (lf 11879686315) (lf 11879686315)) (lf 55531042054213) (lf 53332555767885)) (node (node (lf 47832446984211) (lf 3178785) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638464533) (lf 17046839422) (lf 31339638464533) (lf 31339638464533)) (lf 120410416455883) (lf 53332689952801)) (node (node (lf 8117414157133615939732) (lf 3342675) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280873) (lf 123157785346106) (lf 136901614280873) (lf 136901614280873)) (lf 15101206729) (lf 8120999977))) (node (node (node (lf 1597587) (lf 2023651) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 57349) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 53332287332377)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 14630838362) (lf 7449600047) (lf 7449600047)) (lf 8412670172895966150788) (lf 123709890928845)) (node (node (lf 31338296188951) (lf 3260715) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163571348) (lf 17046683672) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497035) (lf 6778806307)) (node (node (lf 10671579287) (lf 3277149) (lf 10671579287) (lf 10671579287)) (node (lf 34638576050203) (lf 16913006716) (lf 34638576050203) (lf 34638576050203)) (lf 14295916691) (lf 13355929156955920744490))) (node (node (node (lf 581639) (lf 206716306915384) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 12483338298) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691389105) (lf 136903762026697)) (node (node (lf 10403094675) (lf 3178761) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 1187864) (lf 12953460911) (lf 12953460911)) (lf 963880284776317062) (lf 53332690001951)) (node (node (lf 102815008792731) (lf 3391803) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579116744491030) (lf 100067638165556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8707854109071898132676) (lf 59930162520133)) (node (node (lf 1008911880453062800) (lf 3408231) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 855787295844221082) (lf 14227914836) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330785989) (lf 68726792478765))) (node (node (node (lf 630813) (lf 69826438225983) (lf 630813) (lf 630813)) (node (lf 129205167038635) (lf 1089638) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 121510733439131)) (node (node (lf 46732801187861) (lf 3178773) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 14362484822) (lf 12282405043) (lf 12282405043)) (lf 114912455598217) (lf 122610245099727)) (node (node (lf 4093878299) (lf 3211591) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136297) (lf 109963377180726) (lf 66524279136297) (lf 66524279136297)) (lf 13893198023) (lf 129757741613220)) (node (node (lf 8338730055520019054755) (lf 3309935) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139101174472891) (lf 128657491050586) (lf 139101174472891) (lf 139101174472891)) (lf 47834326425623) (lf 16980484301)))) (node (node (node (node (lf 548871) (lf 1144045712696787118) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 3416479) (lf 1368103) (lf 1368103)) (node (lf 69823216705591) (lf 138554169589866) (lf 69823216705591) (lf 69823216705591)) (lf 53332287348821)) (node (node (lf 1695889) (lf 2072825) (lf 1695889) (lf 1695889)) (node (lf 11879686309) (lf 12214919222) (lf 11879686309) (lf 11879686309)) (lf 97926681115943859833552900) (lf 68725987057693)) (node (node (lf 84023517546408279781031942) (lf 3391779) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608782356) (lf 12482723864) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 12986944728738600452128)) (node (node (lf 4228128799) (lf 3490133) (lf 4228128799) (lf 4228128799)) (node (lf 1116994424628740264) (lf 136351925076026) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 6107603027) (lf 1621361843262521384))) (node (node (node (lf 73733) (lf 1859763) (lf 73733) (lf 73733)) (node (lf 819750800968704134) (lf 1187845) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551866551) (lf 66526963769417)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 15301927012) (lf 16040468655) (lf 16040468655)) (lf 47834058006599) (lf 139103053717661)) (node (node (lf 48932092846101) (lf 3391797) (lf 48932092846101) (lf 48932092846101)) (node (lf 1499191) (lf 12886278184) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 7181459523)) (node (node (lf 14966579351) (lf 3375457) (lf 14966579351) (lf 14966579351)) (node (lf 11584825526706189451290) (lf 119860189937736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14698569923) (lf 130307900137643))) (node (node (node (lf 1630343) (lf 136905708208312) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 13422862408) (lf 1400875) (lf 1400875)) (lf 12953559201) (lf 1117015867454554312)) (node (node (lf 12013723795) (lf 3178765) (lf 12013723795) (lf 12013723795)) (node (lf 12953460905) (lf 12080783412) (lf 12953460905) (lf 12953460905)) (lf 44535120453701) (lf 69825364451415)) (node (node (lf 120409073885339) (lf 3277117) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (lf 7449747535) (lf 7315693605)) (node (node (lf 2886000675) (lf 3228009) (lf 2886000675) (lf 2886000675)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (lf 119311307415701) (lf 15906726117))) (node (node (node (lf 1679505) (lf 1720444884026638398) (lf 1679505) (lf 1679505)) (node (lf 129205167022243) (lf 16644087928) (lf 129205167022243) (lf 129205167022243)) (lf 15235326147) (lf 999920078253867162)) (node (node (lf 117108525670547) (lf 3162391) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 15033573472) (lf 12550856883) (lf 12550856883)) (lf 7969930299079227113608) (lf 140202699612319)) (node (node (lf 6241361941) (lf 3457353) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119897) (lf 123157516910646) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 7449927719)) (node (node (lf 29140078370853) (lf 3391859) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 125359358771296) (lf 139100906021037) (lf 139100906021037)) (lf 12617969311018801217558) (lf 9298226494919463764140)))) (node (node (node (node (lf 9518817198302440767492) (lf 1941713) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 3539325) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216672799) (lf 139654889193596) (lf 69823216672799) (lf 69823216672799)) (lf 53332287348809)) (node (node (lf 1433759) (lf 2072769) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 1572999) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 123709890978005)) (node (node (lf 118209782210711) (lf 3227941) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973740197) (lf 14362001432) (lf 101716973740197) (lf 101716973740197)) (lf 129207314768067) (lf 15101321433)) (node (node (lf 6375596059) (lf 3473751) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399027) (lf 14228652116) (lf 34638710399027) (lf 34638710399027)) (lf 5839151171) (lf 61030211084331))) (node (node (node (lf 1122437) (lf 16712130775) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 1089560) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833759) (lf 123709622509781)) (node (node (lf 3422724115) (lf 3326211) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 15704580202) (lf 12819226791) (lf 12819226791)) (lf 98530627489893313900199942) (lf 9298167940976811278492)) (node (node (lf 84628054252200188107210760) (lf 3359031) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638307680295) (lf 119858042454056) (lf 34638307680295) (lf 34638307680295)) (lf 14832738507) (lf 15369789635)) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399648939) (lf 128656283091016) (lf 103916399648939) (lf 103916399648939)) (lf 51132995624981) (lf 1071986469458690250))) (node (node (node (lf 79791760605864921497911300) (lf 208915598770236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520702001000833058) (lf 14362386518) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 51133398278171)) (node (node (lf 7748434236364146507923) (lf 3293453) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 12483436602) (lf 3959857203) (lf 3959857203)) (lf 5436416069) (lf 69825364418591)) (node (node (lf 120409073868947) (lf 3277119) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 125356405981236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6375989319) (lf 130307497681093)) (node (node (lf 11476967587) (lf 3441003) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 14362132566) (lf 68723570860077) (lf 68723570860077)) (lf 990910679573217428) (lf 139104127639781))) (node (node (node (lf 1679533) (lf 17114718399) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 17046741118) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161633475) (lf 1810525)) (node (node (lf 954848892909928580) (lf 3375385) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 1187942) (lf 12550824083) (lf 12550824083)) (lf 972891882211803272) (lf 8265145767599913156766)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719541) (lf 136351656640566) (lf 106115288719541) (lf 106115288719541)) (lf 53331750412361) (lf 13208364209366475784230)) (node (node (lf 99517145063587) (lf 3252619) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472885) (lf 138553498501216) (lf 139101174472885) (lf 139101174472885)) (lf 122610110881943) (lf 69826438324303)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 3441023) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405487) (lf 48934106505241)) (node (node (lf 1187857) (lf 16711950529) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 14228185172) (lf 4228243499) (lf 4228243499)) (lf 125908377215173) (lf 139103053766869)) (node (node (lf 963870386419851398) (lf 3260711) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103916265447573) (lf 835608) (lf 103916265447573) (lf 103916265447573)) (lf 1679437) (lf 1859683)) (node (node (lf 10805829787) (lf 3391835) (lf 10805829787) (lf 10805829787)) (node (lf 33539064487963) (lf 15302393956) (lf 33539064487963) (lf 33539064487963)) (lf 102157552558725185994768402) (lf 61030076801067))) (node (node (node (lf 1105927) (lf 16577650871) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 12080685108) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751483038) (lf 136904298930391)) (node (node (lf 5570224147) (lf 3482023) (lf 5570224147) (lf 5570224147)) (node (lf 1369121227842879504) (lf 16912539772) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 118210990497987) (lf 53332690034775)) (node (node (lf 50031738707987) (lf 3522871) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835947558) (lf 128654135607336) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906513101) (lf 1053967672365564066)) (node (node (lf 106113677910173) (lf 3375461) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911276699) (lf 117661971955796) (lf 105015911276699) (lf 105015911276699)) (lf 12544200349672429731860) (lf 1071985919098699946))) (node (node (node (lf 368657) (lf 16980484285) (lf 368657) (lf 368657)) (node (lf 102816082665643) (lf 15033475168) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 12765561280206010400794)) (node (node (lf 46732801122323) (lf 3244303) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 13422960712) (lf 3691405347) (lf 3691405347)) (lf 119311039013063) (lf 123710025195679)) (node (node (lf 981886983818403986) (lf 3195205) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772813353) (lf 138550545711156) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 129757741859012)) (node (node (lf 12013854883) (lf 3309933) (lf 12013854883) (lf 12013854883)) (node (lf 11658617006051033448476) (lf 139652339056726) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1761367) (lf 139104127639725))) (node (node (node (lf 647185) (lf 17114833145) (lf 647185) (lf 647185)) (node (lf 7315234859) (lf 1187975) (lf 7315234859) (lf 7315234859)) (lf 46734143692867) (lf 68725718605909)) (node (node (lf 47830433718291) (lf 3162395) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661834789) (lf 16644186232) (lf 33538661834789) (lf 33538661834789)) (lf 58829979607107) (lf 9371950412022486253726)) (node (node (lf 14832378013) (lf 3342673) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184567) (lf 109963645616186) (lf 136902151184567) (lf 136902151184567)) (lf 14027448521) (lf 8121016393)) (node (node (lf 125906229436579) (lf 3449251) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971869) (lf 136354743648356) (lf 139100905971869) (lf 139100905971869)) (lf 135804653068439) (lf 13503516619794991923246))))) (node (node (node (node (node (lf 286725) (lf 17114718383) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 3219847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 16912449638) (lf 1564735) (lf 1564735)) (lf 9076798002144061472918)) (node (node (lf 9961593105864873607174) (lf 2089185) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 12080021511) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 68725987057749)) (node (node (lf 47832447049751) (lf 3211553) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661720085) (lf 11274616856) (lf 33538661720085) (lf 33538661720085)) (lf 129206509478091) (lf 53332555800657)) (node (node (lf 1302559) (lf 3375445) (lf 1302559) (lf 1302559)) (node (lf 136902151184553) (lf 125356808634426) (lf 136902151184553) (lf 136902151184553)) (lf 8265082710607389065360) (lf 6778593321))) (node (node (node (lf 1597603) (lf 2023635) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 1105925) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117047) (lf 66526426865737)) (node (node (lf 1187977) (lf 3195139) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 15033171975) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 139103322218709)) (node (node (lf 48930482233367) (lf 3309867) (lf 48930482233367) (lf 48930482233367)) (node (lf 828761849185206420) (lf 98967321215016) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448837) (lf 7181492323)) (node (node (lf 12819095707) (lf 3342685) (lf 12819095707) (lf 12819095707)) (node (lf 32439015923739) (lf 17047224446) (lf 32439015923739) (lf 32439015923739)) (lf 14698602707) (lf 13355938164155175485482))) (node (node (node (lf 1122439) (lf 16712130777) (lf 1122439) (lf 1122439)) (node (lf 828755251310133384) (lf 1572869) (lf 828755251310133384) (lf 828755251310133384)) (lf 12953575609) (lf 1008925627905638600)) (node (node (lf 12013707411) (lf 3211529) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766697) (lf 11274616849) (lf 106114751766697) (lf 106114751766697)) (lf 963883583378350214) (lf 69825498701903)) (node (node (lf 120407194837147) (lf 3440955) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 102266661453876) (lf 105015777091735) (lf 105015777091735)) (lf 1695823) (lf 59930162520101)) (node (node (lf 1335331) (lf 3424615) (lf 1335331) (lf 1335331)) (node (lf 855787295844155546) (lf 128657088397396) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330785941) (lf 68726792429645))) (node (node (node (lf 9887797121271134814212) (lf 210015244632158) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 15704342533) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 121510733373595)) (node (node (lf 83417800140907063963435012) (lf 3195157) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 14630469649) (lf 12550840499) (lf 12550840499)) (lf 119310502109321) (lf 140202699612375)) (node (node (lf 6241361947) (lf 3227975) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136281) (lf 116560447045686) (lf 66524279136281) (lf 66524279136281)) (lf 14966972619) (lf 7449927779)) (node (node (lf 1351717) (lf 3342703) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 136354072559706) (lf 103916399665325) (lf 103916399665325)) (lf 52232641372183) (lf 16980484269)))) (node (node (node (node (lf 286739) (lf 1958125) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 3441021) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216705583) (lf 139653681234026) (lf 69823216705583) (lf 69823216705583)) (lf 48934106603593)) (node (node (lf 1302663) (lf 16980582625) (lf 1302663) (lf 1302663)) (node (lf 12685025453) (lf 12482723847) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 68725718556749)) (node (node (lf 100615985488019) (lf 3424547) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363446580124630417428) (lf 1572888) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 12986944728738332016672)) (node (node (lf 6375612447) (lf 3359063) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120780456) (lf 138550948364346) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 5704933443) (lf 1925227))) (node (node (node (lf 172037) (lf 1728691) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 1089553) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551866543) (lf 53332287234073)) (node (node (lf 1204243) (lf 3260675) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 835591) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 9298167940976811344076)) (node (node (lf 84628054144109948558278664) (lf 3424565) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 31339772796951) (lf 109962437656616) (lf 31339772796951) (lf 31339772796951)) (lf 7315628109) (lf 7181459491)) (node (node (lf 14966841503) (lf 3408225) (lf 14966841503) (lf 14966841503)) (node (lf 11584834533905444192282) (lf 123158724870216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14698569875) (lf 131407411962027))) (node (node (node (lf 1122313) (lf 2072701) (lf 1122313) (lf 1122313)) (node (lf 58827026554915) (lf 14227767301) (lf 58827026554915) (lf 58827026554915)) (lf 12953526433) (lf 1794139)) (node (node (lf 14161207443) (lf 3195149) (lf 14161207443) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 12214255633) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 4899528773) (lf 69825364451407)) (node (node (lf 102815008776339) (lf 3309885) (lf 102815008776339) (lf 102815008776339)) (node (lf 7010591510958326464662) (lf 117659824472116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5302214727) (lf 6778560549)) (node (node (lf 6644129827) (lf 3309929) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504365) (lf 119861129461846) (lf 33539064504365) (lf 33539064504365)) (lf 121510330671253) (lf 16980484331))) (node (node (node (lf 1417349) (lf 17114783967) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 16912449541) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 999920078253801626)) (node (node (lf 117110136283283) (lf 3211543) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 15301640209) (lf 12282388643) (lf 12282388643)) (lf 936859236700815496) (lf 140202699579599)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 125356540198966) (lf 66524279021593) (lf 66524279021593)) (lf 16040845519) (lf 61029808365639)) (node (node (lf 55528894308389) (lf 3424627) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021021) (lf 15033221216) (lf 139100906021021) (lf 139100906021021)) (lf 12617996333166656798742) (lf 1957999)))) (node (node (node (node (lf 1204357) (lf 1941681) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 3359103) (lf 56628540137507) (lf 56628540137507)) (lf 11732412989545260630046) (lf 66526963769431)) (node (node (lf 1695903) (lf 16980385985) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 13422362631) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 123709890977997)) (node (node (lf 819742003734659206) (lf 3309861) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973740181) (lf 14630469656) (lf 101716973740181) (lf 101716973740181)) (lf 981897982156300482) (lf 15101305041)) (node (node (lf 4228112407) (lf 3490135) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399019) (lf 14362869846) (lf 34638710399019) (lf 34638710399019)) (lf 5839151123) (lf 59930565173323))) (node (node (node (lf 1220741) (lf 16712130743) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 11274616837) (lf 97318121824421) (lf 97318121824421)) (lf 7084410014100092207262) (lf 119311441764553)) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 16643981319) (lf 16040452263) (lf 16040452263)) (lf 98531217785703672605851654) (lf 9298154428528259072156)) (node (node (lf 84628054252200188107194376) (lf 3408183) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638307680279) (lf 123156577386536) (lf 34638307680279) (lf 34638307680279)) (lf 15906480331) (lf 15369789603)) (node (node (lf 53328528777241) (lf 3195235) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399648923) (lf 136352864600136) (lf 103916399648923) (lf 103916399648923)) (lf 51133264076821) (lf 1071986469458690218))) (node (node (node (lf 756683911430455428) (lf 208915598639164) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736874783114616866) (lf 14630469637) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033730115) (lf 12765570287955625001034)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1572881) (lf 3557187619) (lf 3557187619)) (lf 99135164195684672269221896) (lf 105784551419033653416149022)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361651826838) (lf 12080431156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449731143) (lf 130307497681061)) (node (node (lf 12013838499) (lf 3457387) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860061) (lf 128657222615126) (lf 68723570860061) (lf 68723570860061)) (lf 972894631594852500) (lf 130307900350669))) (node (node (node (lf 918828892453732484) (lf 17114587327) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 139271) (lf 1417261) (lf 1417261)) (lf 15235375299) (lf 53332555817045)) (node (node (lf 954862087519248516) (lf 3408153) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1482805) (lf 15704342545) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 9371954918371161194654)) (node (node (lf 14832345243) (lf 3490127) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974313) (lf 138550679928886) (lf 101717107974313) (lf 101717107974313)) (lf 53331750395977) (lf 8121016421)) (node (node (lf 125905424130211) (lf 3375481) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472877) (lf 139653010145376) (lf 139101174472877) (lf 139101174472877)) (lf 119311441649815) (lf 69826438324271)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 3473791) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 106115691405471) (lf 66526426882073)) (node (node (lf 139273) (lf 1843393) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 14362001415) (lf 7449468971) (lf 7449468971)) (lf 125908377247941) (lf 121510733455517)) (node (node (lf 18143619768341) (lf 3424553) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 15704342552) (lf 101716973625493) (lf 101716973625493)) (lf 5436448843) (lf 6913040483)) (node (node (lf 10805829783) (lf 3440987) (lf 10805829783) (lf 10805829783)) (node (lf 33539064422427) (lf 1572966) (lf 33539064422427) (lf 33539064422427)) (lf 14430150867) (lf 13355938164705535475786))) (node (node (node (lf 73735) (lf 1144050661371592886) (lf 73735) (lf 73735)) (node (lf 97318121808009) (lf 12214255621) (lf 97318121808009) (lf 97318121808009)) (lf 9371810785588483047582) (lf 136903762043081)) (node (node (lf 3422773267) (lf 3514795) (lf 3422773267) (lf 3422773267)) (node (lf 106114751783085) (lf 17046683655) (lf 106114751783085) (lf 106114751783085)) (lf 118211393167559) (lf 69825498701915)) (node (node (lf 10404224882845128286226) (lf 3211577) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947542) (lf 136350717116456) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738501) (lf 1876069)) (node (node (lf 864779649745649808) (lf 3391845) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 105015911211163) (lf 119860995244116) (lf 105015911211163) (lf 105015911211163)) (lf 12544182333624451366932) (lf 1941613))) (node (node (node (lf 630801) (lf 16980353213) (lf 630801) (lf 630801)) (node (lf 129204361732267) (lf 15301640197) (lf 129204361732267) (lf 129204361732267)) (lf 5570617411) (lf 12765570287405265141786)) (node (node (lf 29139004497941) (lf 3260687) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405331) (lf 14227767313) (lf 3691405331) (lf 3691405331)) (lf 114912455614601) (lf 123710025162959)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 139650057355316) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 129757741858980)) (node (node (lf 15235080355) (lf 3342701) (lf 15235080355) (lf 15235080355)) (node (lf 106115557187765) (lf 123159932829786) (lf 106115557187765) (lf 106115557187765)) (lf 48934106587207) (lf 16980484325))) (node (node (node (lf 647175) (lf 2089213) (lf 647175) (lf 647175)) (node (lf 4094009381) (lf 196615) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 51133398294557)) (node (node (lf 30238650343447) (lf 3195163) (lf 30238650343447) (lf 30238650343447)) (node (lf 33538661834773) (lf 16912449553) (lf 33538661834773) (lf 33538661834773)) (lf 12175256455500821782594) (lf 1843297)) (node (node (lf 12684861589) (lf 3162451) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297257) (lf 116560715481146) (lf 136901614297257) (lf 136901614297257)) (lf 15101206735) (lf 8121016361)) (node (node (lf 99517413531813) (lf 3473785) (lf 99517413531813) (lf 99517413531813)) (node (lf 7084401006900703232156) (lf 138553766936676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9076798002144061571270) (lf 17114718443))))) (node (node (node (node (node (lf 155655) (lf 140203773485263) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 3375485) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148527) (lf 17046683750) (lf 34638576148527) (lf 34638576148527)) (lf 9076798001593970114710)) (node (node (lf 1302673) (lf 2089153) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 12080701492) (lf 12684992683) (lf 12684992683)) (lf 97926090784102505085681668) (lf 53332555767837)) (node (node (lf 84022336846697872777953286) (lf 3277089) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 12080021528) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 120410282221763) (lf 12986944728738600517712)) (node (node (lf 2214846491) (lf 3391829) (lf 2214846491) (lf 2214846491)) (node (lf 864792845495992488) (lf 12483084346) (lf 864792845495992488) (lf 864792845495992488)) (lf 1728595) (lf 8120770601))) (node (node (node (lf 873787397950718084) (lf 2023603) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 783718705347707014) (lf 1089543) (lf 783718705347707014) (lf 783718705347707014)) (lf 105015911309487) (lf 48933972287513)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 15033491552) (lf 11879702695) (lf 11879702695)) (lf 43435608825923) (lf 123709890928797)) (node (node (lf 48932092846103) (lf 3309873) (lf 48932092846103) (lf 48932092846103)) (node (lf 846776247694688404) (lf 100066832859176) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315529805) (lf 6913024067)) (node (node (lf 14966579355) (lf 3318163) (lf 14966579355) (lf 14966579355)) (node (lf 11584834534455804051498) (lf 116561655005256) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14430134467) (lf 131407546245291))) (node (node (node (lf 1237127) (lf 16712130745) (lf 1237127) (lf 1237127)) (node (lf 828759099802173576) (lf 1572997) (lf 828759099802173576) (lf 828759099802173576)) (lf 12953559225) (lf 1117015867454570708)) (node (node (lf 14161191059) (lf 3227913) (lf 14161191059) (lf 14161191059)) (node (lf 11879686313) (lf 11275477032) (lf 11879686313) (lf 11879686313)) (lf 963883583311200390) (lf 69825498701855)) (node (node (lf 102814874558611) (lf 3178813) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505339063) (lf 12886376500) (lf 135802505339063) (lf 135802505339063)) (lf 5436465223) (lf 55531981545509)) (node (node (lf 2885984291) (lf 3457383) (lf 2885984291) (lf 2885984291)) (node (lf 846779546229620890) (lf 136353669906516) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510599237829) (lf 68726792429613))) (node (node (node (lf 1286289) (lf 210015244632126) (lf 1286289) (lf 1286289)) (node (lf 129204361715875) (lf 15704563818) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 122610245001371)) (node (node (lf 83418980732527781374738436) (lf 3227925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 14630920282) (lf 12148170915) (lf 12148170915)) (lf 119311039013001) (lf 122610245099679)) (node (node (lf 4093911069) (lf 3342663) (lf 4093911069) (lf 4093911069)) (node (lf 31339638497305) (lf 117659958689846) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 6913024039)) (node (node (lf 29139809902627) (lf 3482023) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665309) (lf 138553095848026) (lf 103916399665309) (lf 103916399665309)) (lf 12617996333166656897094) (lf 139104127590605)))) (node (node (node (node (lf 548883) (lf 1958097) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 3473789) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216705567) (lf 138555109113976) (lf 69823216705567) (lf 69823216705567)) (lf 66526426882133)) (node (node (lf 1433735) (lf 16980582593) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 12483354682) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 68725718556701)) (node (node (lf 118208171532435) (lf 3522851) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464594523139899412) (lf 13422362648) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 12986944727638820388896)) (node (node (lf 2080595991) (lf 3408215) (lf 2080595991) (lf 2080595991)) (node (lf 1116998273120764072) (lf 139650460008506) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 5704933395) (lf 61030211084387))) (node (node (node (lf 303109) (lf 135255098540210) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 1187973) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 66526963769369)) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 1106022) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 8265136760400524181660)) (node (node (lf 84628054252200188107210772) (lf 3506485) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638441930775) (lf 116559507521576) (lf 34638441930775) (lf 34638441930775)) (lf 14027432139) (lf 106993846205060452603936802)) (node (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 125357748158536) (lf 105016045559979) (lf 105016045559979)) (lf 8043744303020015894674) (lf 131407411765419))) (node (node (node (lf 40134926082057) (lf 68726792364093) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 14228168788) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 52233044189259)) (node (node (lf 12013756563) (lf 3244301) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 12215001142) (lf 1466419) (lf 1466419)) (lf 5436416071) (lf 69825364451359)) (node (node (lf 120407194820755) (lf 3162431) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651925158) (lf 119858847760436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6375989323) (lf 59930162274341)) (node (node (lf 87650737709102135901454371) (lf 3359083) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504349) (lf 123159664394326) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573217476) (lf 15906726093))) (node (node (node (lf 1417373) (lf 17114783935) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 16912523388) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161600707) (lf 990912328639266970)) (node (node (lf 117110136348821) (lf 3227927) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 15302008932) (lf 12282388627) (lf 12282388627)) (lf 972888033719779464) (lf 140202699579551)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (node (lf 11511308765289750265880) (lf 12214648886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 8781650092566125297862) (lf 61029808365607)) (node (node (lf 55528894341157) (lf 3506547) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138605) (lf 128657893703776) (lf 106115557138605) (lf 106115557138605)) (lf 12617996332616565440534) (lf 69826438324327)))) (node (node (node (node (lf 1335429) (lf 15906513073) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 3383707) (lf 56628540203047) (lf 56628540203047)) (lf 11732696719070832476190) (lf 53332287348761)) (node (node (lf 1695919) (lf 2040033) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 13422878792) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 123709890977949)) (node (node (lf 963857191810515078) (lf 3211559) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99517816152213) (lf 15033171992) (lf 99517816152213) (lf 99517816152213)) (lf 1053955576194228418) (lf 15101272225)) (node (node (lf 6375596055) (lf 3539287) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399003) (lf 14631305306) (lf 34638710399003) (lf 34638710399003)) (lf 6107586627) (lf 59930565173291))) (node (node (node (lf 1351813) (lf 17114783959) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 11275378728) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548590) (lf 136903762043093)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 16644104312) (lf 16040583343) (lf 16040583343)) (lf 98531217821732469624815622) (lf 9298167940976408625308)) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 125355600674856) (lf 30239992635415) (lf 30239992635415)) (lf 14027432133) (lf 15772442819)) (node (node (lf 10625473221738958618640) (lf 3260771) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399583387) (lf 138551887888456) (lf 103916399583387) (lf 103916399583387)) (lf 51132995510293) (lf 1071986469458493610))) (node (node (node (lf 900799099506311300) (lf 1711436585126035516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736881380318609451) (lf 14630821978) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5570601027) (lf 12765570287955625000986)) (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187603) (lf 1573009) (lf 3557187603) (lf 3557187603)) (lf 114912455614661) (lf 123710025195735)) (node (node (lf 981871590655615122) (lf 3547567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653868811560468630) (lf 128654940913716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449862223) (lf 125909316706469)) (node (node (lf 15235063971) (lf 3178861) (lf 15235063971) (lf 15235063971)) (node (lf 68723570810925) (lf 136353804124246) (lf 68723570810925) (lf 68723570810925)) (lf 990909030104334484) (lf 130307900350637))) (node (node (node (lf 253969) (lf 140204310388927) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 1187847) (lf 3020251173) (lf 3020251173)) (lf 8338874188302428700867) (lf 68725987057755)) (node (node (lf 1237015) (lf 3424537) (lf 1237015) (lf 1237015)) (node (lf 33538930286643) (lf 15704662122) (lf 33538930286643) (lf 33538930286643)) (lf 58829040083011) (lf 9371954918371161129118)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297269) (lf 139650191573046) (lf 136901614297269) (lf 136901614297269)) (lf 12396576851988690042896) (lf 6913040457)) (node (node (lf 99517413499043) (lf 3408249) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472861) (lf 15301656676) (lf 139101174472861) (lf 139101174472861)) (lf 122609976631447) (lf 69826438291535)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 3506559) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117051) (lf 53332287332425)) (node (node (lf 270353) (lf 1144052860462039232) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 14362402902) (lf 4228243495) (lf 4228243495)) (lf 7822338331541218279556) (lf 139103053766861)) (node (node (lf 31337759301653) (lf 3162411) (lf 31337759301653) (lf 31337759301653)) (node (lf 103915996881045) (lf 16643981336) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 7181475939)) (node (node (lf 12819112095) (lf 3490139) (lf 12819112095) (lf 12819112095)) (node (lf 34638576115755) (lf 15705047146) (lf 34638576115755) (lf 34638576115755)) (lf 14698586323) (lf 13355938164705535475754))) (node (node (node (lf 188423) (lf 2039929) (lf 188423) (lf 188423)) (node (lf 101716168319113) (lf 12214902838) (lf 101716168319113) (lf 101716168319113)) (lf 9371806279240076607646) (lf 123709622493385)) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 11879702701) (lf 17046757502) (lf 11879702701) (lf 11879702701)) (lf 118211393151171) (lf 53332690001999)) (node (node (lf 10404368998033204142098) (lf 3309881) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437233557518980268054) (lf 138549740404776) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480325) (lf 7315693667)) (node (node (lf 1008894837821505680) (lf 3424613) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 102816351084699) (lf 123159530176596) (lf 102816351084699) (lf 102816351084699)) (lf 12544200348022960848916) (lf 68726792478821))) (node (node (node (lf 237573) (lf 139104060407996) (lf 237573) (lf 237573)) (node (lf 102815948431523) (lf 15301910628) (lf 102815948431523) (lf 102815948431523)) (lf 6644359235) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 3293455) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 14228267092) (lf 3959840803) (lf 3959840803)) (lf 119310502125705) (lf 140202833862871)) (node (node (lf 2214830107) (lf 3342661) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136309) (lf 102266795671606) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 125909249589412)) (node (node (lf 12013887651) (lf 3211631) (lf 12013887651) (lf 12013887651)) (node (lf 106115557187757) (lf 125358956118106) (lf 106115557187757) (lf 106115557187757)) (lf 52232775720983) (lf 15906676941))) (node (node (node (lf 385055) (lf 17114833089) (lf 385055) (lf 385055)) (node (lf 7315234853) (lf 1105944) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 68725718605901)) (node (node (lf 47830836387863) (lf 3244315) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538930286629) (lf 16912621692) (lf 33538930286629) (lf 33538930286629)) (lf 12175328513094859710530) (lf 53332690051161)) (node (node (lf 14832345237) (lf 3227987) (lf 14832345237) (lf 14832345237)) (node (lf 106115288703145) (lf 117660227125306) (lf 106115288703145) (lf 106115288703145)) (lf 123709085556937) (lf 6912811049)) (node (node (lf 125905692598437) (lf 3506553) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401632412) (lf 139653278580836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8191327264458147414166) (lf 16040943823))))) (node (node (node (node (node (lf 286727) (lf 140203773485231) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 3391869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148511) (lf 136355146301546) (lf 34638576148511) (lf 34638576148511)) (lf 1777753)) (node (node (lf 1433745) (lf 17114603713) (lf 1433745) (lf 1433745)) (node (lf 15906218155) (lf 12214255623) (lf 15906218155) (lf 15906218155)) (lf 97926681079912863791333380) (lf 68725987057741)) (node (node (lf 84023517438318590189256710) (lf 3359011) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782372) (lf 12214255640) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 12986944728738600517664)) (node (node (lf 2214846487) (lf 3424597) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120780468) (lf 128655343566906) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 5839167571) (lf 1621361843396968520))) (node (node (node (lf 1089541) (lf 1859795) (lf 1089541) (lf 1089541)) (node (lf 819747502366670982) (lf 139269) (lf 819747502366670982) (lf 819747502366670982)) (lf 105015911309471) (lf 66526426865689)) (node (node (lf 1450129) (lf 3227907) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 15301640199) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 139103053717709)) (node (node (lf 31338296188949) (lf 3375413) (lf 31338296188949) (lf 31338296188949)) (node (lf 846777897163456660) (lf 102265856147496) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 6913024035)) (node (node (lf 12819095703) (lf 3342687) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455804051482) (lf 117661166649416) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14430134419) (lf 130307900334251))) (node (node (node (lf 1368199) (lf 16711884985) (lf 1368199) (lf 1368199)) (node (lf 828759099802157192) (lf 13422362629) (lf 828759099802157192) (lf 828759099802157192)) (lf 12953559217) (lf 1117015867454570696)) (node (node (lf 10403111059) (lf 3326217) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 12080021521) (lf 12953460909) (lf 12953460909)) (lf 1646665) (lf 52232909938767)) (node (node (lf 120407060603027) (lf 3195197) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642841239) (lf 109963242962996) (lf 105015642841239) (lf 105015642841239)) (lf 6376005711) (lf 7315693637)) (node (node (lf 6644080675) (lf 3211625) (lf 6644080675) (lf 6644080675)) (node (lf 855786745484361882) (lf 138552693194836) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510599237781) (lf 13429720636300764741676))) (node (node (node (lf 1417361) (lf 210015244501054) (lf 1417361) (lf 1417361)) (node (lf 129205167055019) (lf 16643981317) (lf 129205167055019) (lf 129205167055019)) (lf 14161584323) (lf 999920078253867210)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 15033171985) (lf 12148170899) (lf 12148170899)) (lf 972891882211819716) (lf 140202699612367)) (node (node (lf 4093878293) (lf 3424585) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 119858981978166) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 7449927751)) (node (node (lf 55528894275619) (lf 3359091) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021045) (lf 139652607492186) (lf 139100906021045) (lf 139100906021045)) (lf 12617996333166656897046) (lf 139104127590573)))) (node (node (node (node (lf 548899) (lf 1958065) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 3506557) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216672815) (lf 139654620758136) (lf 69823216672815) (lf 69823216672815)) (lf 48934106603545)) (node (node (lf 1695879) (lf 2072801) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 1572871) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 105180088500219139439820828)) (node (node (lf 118209782145171) (lf 3195173) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608667668) (lf 14227767320) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 15101321437)) (node (node (lf 4228112411) (lf 3424599) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 13423345736) (lf 1531963) (lf 1531963)) (lf 6107619411) (lf 61030211084363))) (node (node (node (lf 565253) (lf 17114800375) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 196613) (lf 3825541157) (lf 3825541157)) (lf 140200551833775) (lf 66526426767385)) (node (node (lf 1812111379) (lf 3293443) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 15704342535) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 9298167940976811344028)) (node (node (lf 84628054252196339615170568) (lf 3522869) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772698647) (lf 117659019165736) (lf 31339772698647) (lf 31339772698647)) (lf 13758980293) (lf 15772459235)) (node (node (lf 1318945) (lf 3490145) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 13422608456) (lf 105016045559963) (lf 105016045559963)) (lf 1744981) (lf 129207851638955))) (node (node (node (lf 79791760533807327459983364) (lf 208915598770268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 14362001413) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 52233044189211)) (node (node (lf 14161240211) (lf 3260685) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 12482723857) (lf 3691421747) (lf 3691421747)) (lf 5973286983) (lf 69825364418639)) (node (node (lf 120409073901723) (lf 3211583) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 123157382692916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449731147) (lf 13134568224772871192612)) (node (node (lf 11208532131) (lf 3391851) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 125358687682646) (lf 68723570860085) (lf 68723570860085)) (lf 8117540287063797563540) (lf 15906726061))) (node (node (node (lf 1679517) (lf 17114718431) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 17046683653) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235342531) (lf 999919527894007962)) (node (node (lf 810733704834072708) (lf 3277079) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824099) (lf 835601) (lf 12550824099) (lf 12550824099)) (lf 972891882211819656) (lf 9371954918371161194702)) (node (node (lf 10537361557) (lf 3244363) (lf 10537361557) (lf 10537361557)) (node (lf 11511308765289616048152) (lf 128655075131446) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1712209) (lf 61029808136231)) (node (node (lf 88255274378863047984037892) (lf 3539315) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138589) (lf 136354475212896) (lf 106115557138589) (lf 106115557138589)) (lf 122610110881991) (lf 61030076833839)))) (node (node (node (node (lf 1597573) (lf 130857723101360) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 3408255) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405495) (lf 66526426882121)) (node (node (lf 927837191354318982) (lf 2040001) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 14227767303) (lf 3154468903) (lf 3154468903)) (lf 125907840344261) (lf 121510733455565)) (node (node (lf 963870385950048390) (lf 3227943) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916265447589) (lf 15301640216) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173398221003) (lf 8302034753247350751392)) (node (node (lf 6375858207) (lf 3359067) (lf 6375858207) (lf 6375858207)) (node (lf 33539064487979) (lf 15033958496) (lf 33539064487979) (lf 33539064487979)) (lf 6107586579) (lf 61030076801099))) (node (node (node (lf 1613957) (lf 17114783927) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 12080021509) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751548574) (lf 123709622509769)) (node (node (lf 3422740499) (lf 3449251) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 16912449543) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 1826911)) (node (node (lf 50031738724379) (lf 3506487) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 11275124776) (lf 34638307581975) (lf 34638307581975)) (lf 14832771277) (lf 15772442787)) (node (node (lf 10625756950164884652048) (lf 3309923) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911276715) (lf 139651399532616) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429731908) (lf 1062978719843958954))) (node (node (node (lf 237585) (lf 16980484317) (lf 237585) (lf 237585)) (node (lf 96218878664867) (lf 15033171973) (lf 96218878664867) (lf 96218878664867)) (lf 6644342851) (lf 12765570287955624935450)) (node (node (lf 46730922074131) (lf 3211535) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959873587) (lf 13422362641) (lf 3959873587) (lf 3959873587)) (lf 119310502125765) (lf 123710025195727)) (node (node (lf 981886983952629915) (lf 3178821) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (lf 100949364644900102929465414) (lf 130307497435301)) (node (node (lf 11476983971) (lf 3195245) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810909) (lf 138552827412566) (lf 68723570810909) (lf 68723570810909)) (lf 990910679573102740) (lf 139104127639757))) (node (node (node (lf 385041) (lf 1148553160883421374) (lf 385041) (lf 385041)) (node (lf 4094009387) (lf 1105937) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 53332555816989)) (node (node (lf 30238247673875) (lf 3490073) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339638579221) (lf 16643981329) (lf 31339638579221) (lf 31339638579221)) (lf 58829979623499) (lf 9371954918370892693662)) (node (node (lf 12684894365) (lf 3211601) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719529) (lf 12886425658) (lf 106115288719529) (lf 106115288719529)) (lf 14027448525) (lf 6913040425)) (node (node (lf 125905692565667) (lf 3424633) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971885) (lf 128658162139236) (lf 139100905971885) (lf 139100905971885)) (lf 122609976533143) (lf 69826438291503)))) (node (node (node (node (lf 1335443) (lf 203416228479026) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 3539327) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372719) (lf 66526963769429)) (node (node (lf 401425) (lf 3162371) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 14630469639) (lf 7449468967) (lf 7449468967)) (lf 8412634141899923931268) (lf 139103053766813)) (node (node (lf 48929945346069) (lf 3195179) (lf 48929945346069) (lf 48929945346069)) (node (lf 846777897163571364) (lf 16912449560) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755211) (lf 6778806339)) (node (node (lf 14966595743) (lf 3178845) (lf 14966595743) (lf 14966595743)) (node (lf 34638576115739) (lf 16644571256) (lf 34638576115739) (lf 34638576115739)) (lf 14295916739) (lf 13355938164705535279146))) (node (node (node (lf 319495) (lf 8120901689) (lf 319495) (lf 319495)) (node (lf 828759099802173604) (lf 12482723845) (lf 828759099802173604) (lf 828759099802173604)) (lf 12953575613) (lf 136904298930389)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 11879702697) (lf 196625) (lf 11879702697) (lf 11879702697)) (lf 927851487757353094) (lf 69825498701911)) (node (node (lf 87421711769747) (lf 3359035) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835849238) (lf 139649252048936) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906611405) (lf 6778806309)) (node (node (lf 1008911880453079184) (lf 3359079) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 855787295844221098) (lf 125358553464916) (lf 855787295844221098) (lf 855787295844221098)) (lf 12544200349672429617172) (lf 68726792478797))) (node (node (node (lf 368645) (lf 2089087) (lf 368645) (lf 368645)) (node (lf 129204227498147) (lf 835589) (lf 129204227498147) (lf 129204227498147)) (lf 5570650179) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 3326223) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840787) (lf 14362001425) (lf 3959840787) (lf 3959840787)) (lf 119311039013061) (lf 123710025162911)) (node (node (lf 1946378261) (lf 3162439) (lf 1946378261) (lf 1946378261)) (node (lf 31339772715033) (lf 12886392886) (lf 31339772715033) (lf 31339772715033)) (lf 16040730831) (lf 1062975421309026468)) (node (node (lf 15235113123) (lf 3285391) (lf 15235113123) (lf 15235113123)) (node (lf 106115557187741) (lf 14630568026) (lf 106115557187741) (lf 106115557187741)) (lf 52232641470535) (lf 15906676909))) (node (node (node (lf 647199) (lf 2089209) (lf 647199) (lf 647199)) (node (lf 7315365933) (lf 11274616839) (lf 7315365933) (lf 7315365933)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286613) (lf 17046683665) (lf 33538930286613) (lf 33538930286613)) (lf 113813212455107) (lf 53332690051105)) (node (node (lf 14832607389) (lf 3277139) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184565) (lf 119859250413626) (lf 136902151184565) (lf 136902151184565)) (lf 14027432137) (lf 8121000009)) (node (node (lf 125906229469349) (lf 3539321) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298010295745849426076) (lf 15704342630) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9076798002144061571222) (lf 16040943791))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6341998ce514bd33ae34185be99cb290c201813500ba289c016802b000228844408a6f0812103c51f813b11f223ec45088a51202235c0db80830fea1b0c61b8a370616249c667c8bf1426218a657ca47195e296a627c217149e297c53384030246048407a802d0056290c3bd8a33189e28ec41c837719a20d3c51b82cd1999313e090812314ce03d40c68a43080604d4016802b0666313c41a8a6f081228fc61b8cce989f299c016802b199e290c5338403026a33946278a6f081233c2627c403035e04d46278a5319d60e54678cc37147d313e5148a230b461b8c334866f0c0a06b443b846b0a621584627851499df27d4676ca09140d33ae43e884114d633a64fa867519cf22d4503885299cb290c02e8a270002295c0db8901114223e409d8409110e29ba671ccb1124d085e10b8cd899c318d44244cdf86ea212245ec7f51179325e017802b192d32b661f8926860b107461b4217842e048c090818d00022884182810911da22a446c8cad14bd337635d886699b71adc2ff4cd185c20dc41a74cc58b3618c436e85fe996b1dec5194cad9486245c655c88514dd0c161828ca9995228ca647c6e50c09245e5138a21108227cc45f8a1310ce21942aa88bc860b0c1416682cf05ae28dc51f8a5f14860df41ed877314b61b1e0ff831e860b0ce410dccad1261085e0918121031a03d4182821b01fe1b1c51d8a330412017400180011442100c14e8217122a229447d813b073e0e54647835306f6245c5334c8f880620941a583771485245e0168cc1146e332c18346c781ea06340908123060a086c07f8a3b1466082448b8a6706f620cc6498351146e0b341748a3f19561b1c52f491781ea06340908123060a086c07f8a3b1466245c65a82cd041201745138001144233041aa8a3705a228fc09d8c8f085223ec2a18a6f114a235c420808313e60a7c45f8a1310c9245e0908123060a086c07f8a3b122e32d641b8a5f14de1da46624cad917e24664f98840922f28ec519820901ea00b40158cc1199d1b1e02e8a27005a00ac001800114420c3c49388bf127e262c1d28297042e245448b88a5115223ec46c813d0d8e020a45ec7f701050cd645e892e84370c145198209024604840c680f500ba000c0008a21149e0cd451d8109107223ac4778cc1114a22b451b88fb123204ec10b821b05a20a5c65a8a67195a0e8a19ac3050246048419a8cd119b333545334cd78592091266ac8971485334e664898499a328cc52f8cb5841200b4015877314b6290c1648cb5199f28dc666c30b199724a4664c8b5198f27d442043f387e601ca662c865198732cc4204cc185c20dcc1a84cbf9176262265ec30b197726244d8892c997328244c24cb78702212265ac37d03fe08fa659c9f3196328545094caf9446009c0ff831f10520b9c172875d091a0092653c6e30c09324633a8852860b048407a8305192203fc51d8ca914ce08244198ca7147e0ba41a883791485329e6538cad924e22fc49f8a43192628dc168883306f20d4c20183a5111a0f3c5354c9f9446009c17682eb0049324618282090242063407a805d144e00045108ca914ce324451d8109192623ac4768a37114a22a447d88d902760b441d18927117e24fc64f8083053a0e94655c3cf14d622345214c9f947608246548a670a86327c5214ca98ef6297a653cc93074628da652c2d10615328e1d28ca1917e24fa647c2e9191e0d5264fc8331452288c1bc83530842107c04b4c8f9452288c2138425012d0e8e16883a1805a00ac185439b893213c2182c2090242063407a802d00560a5c64783a107460e6c52f821114761da43bd8a67192628dc1828927117e284c432887f14dd32764c789f91431258e4f8896299371c8c40f46c78b1e1b1c25785e4993316142dd4c978b1216ea64ac59b0c661802636cc6d1251324e170883306ea0d42648c21114bd323e02f805d0006000409d8251191b23fc490c9df1241322e16883cf060d322650a89be990f162440f4c858b3618d42ff4c8388a6147427d8487190325ac500895698ff1d743ad853d0fbe01ca63ec75d0eb614f424e4c7b84d21ee263cc71d0f7a1e6a63bca05139b28544e64c75829205440a78c75004a097413180730a02025a63ac149029e1414285807304b2025a639c51104d20092638c82b076619a2637c733105931b650489f498d72c5406f8b4e938b27944e24c6981a616e2633c4770eb13196064882c98c705fc1e04c61878206ac3344c5f82a219a2618cc3117d5317607f833a98b7084419c4c5798ae262a62cc53f0f61315e45f8982988700440f68c4298ab1a740394c5385de0bc40124c518f661ee4148853300e5313e4038805012d313646b8c4b80c62294465489f913e0042624c7350a221eda623c7350e6e0092622c0111887018c44f8a01119131064f98c3f942a24c261ec8d5140225d261dc7d90fae01ca61cc50f0dce199a61bc2e307b60f0261ac40910c930ce3b98bea98631dcc5f44c2f84260854616c0110106228c50188d69857235c0414c29909e309e45b8a0a984b11a423287b0984716942d380249843126460fc1ff0eb9307660e8bcd0c522e9a60ec6130c2e2eaa60dcb5f18330d745a24c17979e184c5f44c15982a305c5dc86131779305e30f860d179930565e28bd50c122fba609c033018205bc0a9808500e5) (q (ReplayFast.packedGroup 6 0x666a8a6700be28ec52180f5146e293c41c8cd1084629bc2018d2700ba289c01580290002288442089f313ea27ec4fe88bf116a22e445d8a13130a25a447b8867026606543808109036e23a45008900927f24fc52f45498a8e152249fc2e1122e100c1a783731969017e521805f112229aa02fca4300be32aa452c02f005633aa10bc2e307b60c7a02fc0290056335453383631a4e21044fe88bb11ee04cc52180fb146e085c52f805f08121dec51f8a3307b60df4652405f908227d445a8a0713e622fc509893f1486017c02e800310ca219c48b87f70fda235446b88a1114a226c4a2891f14ae094c37f885307b20b5c1d549a786fa0b242264701805e00ac01486b70e021bfc35d85bf14a6292c2d185ff0c0a18cc2518cae91bf269c459c0831166237a6a8c40310d1353e1e783a69a9b163c35c86549a9720a43d94d499066337a6a3c8311091351640e85ba9a870b3c1854d418d6e219a69fc463097d34f61f3885c9a7705441e34d2799aa299c6938a429a731f740394d1d9a3a297a64fc7f510c5246e4fc891a910f0dec42443958c0e2122196cc2710a5085e10b80f5065a03fc51d839519aa299c4438403193e0dac1b48a33146e290c6688d359042297c1ab8d349a4b27d445a89851a4934de3dd88509a6b28a40138ca507de1dcc52d81ff18fd34b624c8758910f34b452147e18fc2221a696cc9f06ae0dac1b48a33146e33f667e8a6f106e108c6684cfd9a5a208452f8cfd1306349667b8a4b0ef234945234d2d99a2343e21f8ca514bd33f645f8a1310ce1afc6874c27984e24aa679c2e907813316613898691f7105c67e48a985d210a41e048698d7e219a1cac61b0c2a299c52b889914850cb610b818d01ea01740008a21149e0cb41948839021223ac47688a5115223ec46c813d19b221a41ca88391452288c5138a21193e0dac1b48a33146e290c660822119a2297c211842114de025c2a180830fee219450988bf1306325c5258779148e12ec64a4caf89a6291a1cac403072a0d5c1b4834f05c228da1cac00100ba06345108329021223ac45288fb02760e542018a4f1072085c07a8d2f146e0b84679834e994b1de43b98cae993f00ac0148d2c90d33364000805d031a28841968329021223ac45288fb027623b445488d9149e20e407a8a291446289c30381250c4e18b43178cc51496295c5238a6f0b3632542ff85670972297c36f8c9f012e0a5404187f510d2100c1a78a4306ee32d2434ca291446181c41c86271496166c2ff862f148e32542b3862d14ae1b7c04b86b7198a29bc016802b10d2284c45f89271486107c6688ca5146d34ce4318d31996226a2697c02d005600a4099830f11e724c44794d2b8562025a45bc8b7135926ee4c488531176283a197c6750e0d0cb652782171476290c197832d137534a6361870b0a93152443149bb805600a444b8a671a4e34b2498ca091251224e50489ba910f1f8c039432f842e0634015802911260cbc498813311e223dc45f88bb142627f46948a571a5629bc44088869a57017451380011442219c43286c30d760a7c6884d299132221a498c6071a5634a452f821114660e0c4244893842e03d40158029112624c4537888114ce0d8c696c841026627f4684c9b111ed24c649883631a1134564188635196d24c6017802b005204cc47888f311ee22fc45a88bb1262284c4c289fd1a2922f64188c849127063407a8125112629bc4408cc514cd224e4498a4b0b36181c69588bc9127189c31088929a5720c4694ca671a4f18b4687c89b14ad22f602e80010bfe180435b84a310ce297c50c88b7126a270c19c881b05ae22f4687813a9127224c52b48bd944e288445e87709a4b1dcc3bd8a5b184228ca691c4990eb934863f687709a3f12542e64d1d8ee6296a68dc8b713ed23e650088f8998b20d4313862d1496331452b4d19835610ea68bc8670aaa219268ac8670672210435b881d14ce16ec4188c851495344e17183c09a23020c09e8d0f91ae341e50188fa910f21045334217831a03d40908123042e03fc5218a3b035e221c52b8d070806108c5378d0b1a11343632088489a171afc6814d079486341c684c89714cd341e51d8a4314ae224442089f3117e284c09a805d0002341c51f813b11f622944a78d0914de1afc43388630542104a684c2e9106e0d3c22283c09a0f29ac52b884113ea22d449489f3117e284c514802d004e0e3c6458a3719a20b841b88821106e0d2c52f8a6f0ef61afc519886304420b2410f87eb0fda113453183ed07de09ac6284887948628ec02e8a2700021bec0db89011142235447c813b027a221c2118a6f0d92224c2118a6f0806340e4208cb310cd221e52188871127226453348878b1e289c510889314d6221c68186c90816020c42089f3117e262c5098d058bca154c4314d03948628ec0168a6f106e334451b8ccb1915221e5218887108229bc4f986c91a0322fc50988669127224c5214cff87ce0f0267ec2e9069d33de017802b19ed33ee0ff875a99f3126c0394cf78b0e16ea67ac83305c20dd41a74cf386e632a2678c6e10a1e19ba672c48f0b99313e3f38072842f085c2018a4f024604840c680f500ba00b401580011442313c4188a4319ca28ec084837919a223ac1a78a37114a0b3418588fb125a04f445d8989192e33845254ce58242) (ReplayFast.packedGroup 6 0x1d626fac82d0f621ecc28881dd1be9384e70986b49c2b00840638d889c272bc4708c7730ef22bb456c86331b91383e33787af078938363d783c69c17037c2df4e0985c220b26fec0c707811ab66fe86ac9c0f32cc4314dfd911201940348dfc8d5b2be43568d669bff37fc57c4dc98ef23722702c89915a9380e201834c9c030b8c4744dff87362282356c06500d21ab46fec6b11bf7226c56a4dc987362b62356c6ad1b910d1e1a3882c9bf307fc564439b8152028c1cd4df788ca1d626facc5304d532a665485b69be720d42fd46ad80ca01a43ed8df30e5e2bc44448af9111e1ab43bc875909322b626f9c087011221ec4044df18b3617ea2d6c01f004616b246cc8d9010537be6988706935f26c44d74ded804205446c44deb91022b5263bcc770f3937a624987589bcf1eec40b4de18b1e365a6efc5851059375e1e788528d671acc4428ad49ba71ec441483c099e71de456c4ce780ba26a245acce713e922b645a86f9940e213a359c8ad0d66022404286f70d221be2509c08514f202fc08948ad915a254657c88bf912e2b52456cdd30112021438786f50cbe197457488ad159a375c57e8b010d6e19c441e889d12a233cc22184451bbe021c03389f313ea22fc45a8a13140e218c433884f0fd610243dd8ad107820f0c41482ef0f6209b2679c8ad159a25446e98dd715fa2c0435b867119e6377e6ef884099e7029c05289f313ea22fc45a8a13140e219c4298403079211324a8c363158122b66e98b011bae2bf4359859b0d6e19c405480a7014a02240438a79145a20e4679835715aa1c3c6f08ae9115a214c42783c90f76113440b841715a20f3c56482e1064220b40758c47101122b656a8839065229d405480a7014a026453c806900ce01945168a05140e22fc45a8a131356218c43387050e0e1fac15084030a92062440b844d0106236c456895108260e3c1ff82e119a220b41a6810f03b6311c01287310fd1367e4b4885299e733cc6cf8af91bc221026f2c84f1bc725a44314de19b3e2be43878ae91bbf18b45604cf39ba6375c57e8d9f16021adc33880a7014a022404289f313ea22fc45a8a13140e219c429840307921c3c44e86f5089a197c1b88ac9079e33cc5684ddd95da366e05480a30efe366a6cfc8390d6618d46cf88489bb71c1c4298dd999da26aa6ebc6b30112021434c86a30de9375617483be9ba7019403486dd0dc621ec3584dd19b5e20b2359cdcd0d65373e3d583c69b9b224456a4dcb958a2b240ff82469b9302a40538857102d371e3ed8dc59012205a6e1c8310c7621226e0c88d15a936fe06f830a9b7b0ce46ddca191b7327e449a49c393f2270a6dbc77b158936d631380df19a7334c2dc4db386d22b026d3c8410c4e2b02359cda700d2019435a86d50d6536c64c989b1126d36be00f80210e7136b64c68a0913d136ae2c384ab0902179462b85b69b531dcc5764da78112021403480650e1e1bdc35a887d15a922de45b89f69b4b0f244294da386fe2b526d0c98b117e26a43834d9f86f22b526cec0df1581366e2788ad89b3301744f94d9781fe179a6cac4810b6d364e3f588169b23161c2db4d8f86f60d426c6c5870b71362e0d8870a9b1314543374ca7906a329a6c3c7391059361635f88629b07331442a4d818b22227a6bfc58b0b1a31126bec2e505ce00926bdc065145a0c7c19382e701e135e63de88509aef0b5c40f48a39406228a626cc4d010535d6167833a9ae71e8c3ce852109f535c606d8308919323240314d659aca2be26b7c85319de2102614cc2913ed35766ae8af89adb2b845608d6b8b0e35a606f85b89acf2bb46b2c77315e1358e1b488409143357456c489f9142227a6b0c4ab0bc9357e3de884e9abb1de45784d5b81be0c22678c5a319e1278604187f911ba26944f0496b940225aa6acc4650a5e12826abc59d0cd135564298a05117e284c61a43f58192044a1f9c3f507e5354e29c85350eb134d61bb834c9a4f14ec24e4d258a761282687cd0f175e1e0c59b4d0f8eea1ddc5954cfd8d762f8a675c5ff09b2181262ac69f18a93356246875c999b183467b4cc98e6631fa65ac7bb0eb132be20488689957298c3de8a5a995332e44fa4a27800228ba4dfc20906a1263e42789699962281249fc6bf10d2245e64e85e4917727e44c7405d942a262a000c0f51a4e3354533800101fe28ec02e836b06d228cc51b8a430bc70d5c69a8cd1080633f202eccd514ce25a451b8d27000203fc07e893f1476297c41b8a6f00ba289c016802b005221044f989f513fa22fc45a88bb137e284c49488f706160e8c099881b195206dc48088a111aa253448b8413053a0a843b885e310c532a65138a210d7e21a44318c9f0fee3296041841311b6277c4a849699a4e3354000893f14ce297c4108d25108124fe00080ff1476335453380fd1a4e03d4521893f1955251e5018946927f290c0158029108227d44fe88b5117624a447b8133127e25a451b493f908227cc45f8a13148601745138cd1080621a40db89011142235449f49858b020e6a474c72f1059000607a8d2719aa299c527800111d228ec5218369199220e44948969874628fc47d8377195123a666a8a6706d2349c02fc02d00560b3c666400199aa299c02f8a3b148603d451b8a4f107233441b8800106d6343c51948b983fe1c0639787c90eb5))) (q (ReplayFast.packedGroup 6 0x2d241ae844d177a38f454c8add149a394c5e187231d4639bc4148e569d472b7452687bb1a7205b458783c30c5a0924420879d13ea273e50489ce9cdf205c73784e10eb1394e3e4872f1a961ec440b826704c215642bf8097037201ca727cea7174938f63f586f916c62b7452682c9110a225c44d8bc9178a2ef472783c907b60f7c22483dd169238f403982cf1d462e943bf8629177e210469c89f5102e282429a89291ca53a8e3f58add149a15fc40b8e951d45393e44b8bc51c9e3a9e3bc8bc09d4b3a2c3f8808311ae280c4658e870f821efc0314e4f9c9e2e92751cbc30fda2f02727cbc1110a2f2444b8bc505921dcc7278bbe9d4321043168b0e9d3f123423a4e9d892e1d82730ce6113e93a6e0d283c09d33163c5dc4e9781aa04b274ac7cd0f9e01ca749c261077d235646a80829d23140c3d84e8f850e09b2746c687109a018c13e83069d171a24744c3d710a53a1e428884f07ae0f5434380629d0b0a8414f83389d071044740c6c510cd39fe06d83d70611394e72987609cfb05a418448d180c626944684e7b8d9239e62c785e49cef19d45dd4e759c962d22739c2cf01fe0d6c19e8db10bd539c6676898c9cdf395c226824505de381c11582ab0785228e45180109c9f1fac54c8add149a1fb45e1872f0f921ecc130881704ce15fc2bc8073012e050472783c09a97352c1df495b93e2256a736c267077d39ae069830892b3280c4ac4e6983a2081a0ecc1d903ae0efa733c8290e5e1ccc13683be9ccb19d44274e63841208fa730ca09140e214272fc2ab078d39761e182ef04d9396e3f68862987b30f40414e5984d20efa2fec8230bf9395e1e08e070899395625c86009ca7078c1834e518c5a04c2727cc531c9b12343ac4e4b83fe085a724c209048937f61788dfc9c8b12e42fd4e438dc621da37cc2e906ee1be44108833178a390c44d8add1c0e11241e04e07833205b40de46f98df223de44b8bc48df30ddc174834d043e088447d86f911ee308e5dc861b161d23de3038a9915ba29346118111021e2c3c04b80250c5a12f45de86db0bf51be65e08c4711ee2ee454c8add06ee0ba41a6822111f6044404b8a4d043e043c01284bd161e308c5e08773059215e45df8e4b0e6212345a4847509ce358c2b2850b0c6e27d440b889117762ef450487bb178e19d437c4c478ef22e9247bc8f7110a2f224c5c58f177523de1bb82e9069a2f0410f822111f62a6456e8a4d1c0e1fac3f68bc30592311c5a48779174a39345268add15320ba41bb88fb069a088410f8e070fd62f043f68bc30592311c5a485d9107a03d4587889b177a19141b489fd136223dc4f98a15131627dc4fc89ad13ea282450386bf0bd6128c72281af02621c2c025856f09dd391656e8a4d089a22441e483df07ba2f1c42880730f7615fc40b4c4787b630dc22683bf018e06840b68261188e025c72480730f9a1ec2703cbc10ee62efc7258b491c8a381c726cd63161d392e1bb82e907b61b1a724c5030a1a01cc01283df1c8f05141e04e458d7e226c5de4e4397822b7452687730ef61de45df8b2d174a0b2422683df07ba34e40398e41892e1d6271fc3c7077e05c46284e3d86ae0d745a483db089934e63ef8d389ba3033c6e8495f9402257a642c2d708120e9a21bcc3516bd10d60d381ab19090d4e21b809108690d2e1a98825069538ee50589ad0d12214c0b287069c7303fc30c85e89c6f0abc1364e358d521a9c039423d847a13c2719c1ab087138c63048d909c5f0c8c18f817b01e131f663e8e2d806e1d72715c8270eb21d6c01b81f3184538a64f4881e9a5707cc3ad4d0f9a1e2fd45d6877d1669321e0238d2a9313262464389b113d9389e3ba8b9a9c4b00cc01b85d29b2b18742c48d949c470a2c1fd4e219522025a479c8f30611387e16882cf16b9386e2cd86350ba1385655a80969c27069c30244718cd219ac23885149b5b1c6c38e8bfe9aef35dc6d68d9691ab280446a4e0f88ca1452702c81f1b5a17926fac033006e17526f5cda915f1370616883069b4710a41aa4d7d82363632509cd5f15e926f618d875c930f28b453c8d7c873719041cd4939998a16da49ac9f9130d23d6174882c8d5b27e44de443d93f223d21ffce1315f237041ff8e1315f22b8403280690c6a18e435a43ff9c362bf45708e1315f220c435685a30d66019c03286710bfe03d47028da3159224e450983ff087a37ac580443d95a2375c50589f9126a2b3416780a7014a021c042885f081210f419d8ad506ae1132509c6ad1c262be43598ae11062168c2ff85fb145a29e462984631426174a49cc6710d5a384c57c8afd1c361acc5708da3159a2b2416788310b4617fc07a80a70146021c0428067145a29e404480691582044c1ad80c71c2a2c0470f833b126624e45048955140e287c6eb884f10a6219456887bb07921fac6f68e0f1be9387e04480691c3d385641885a30bfe007c4168e150e5e081c115824111020e144244da39c262be46d18ae09c3f100c2048ad11bda0f1c4168e1d8f5e19ba6d1c8311b462122702ce1315f201940348e050d69386e7098af91c0a2b847098af910621ab42d186b300ca01a435a8635190a17ec087884915e201945168a7901120dd41bd80ef158a174c69f839b0eee2bb24b3c9f912cd384e570806500d237346fd8e129c33255449c4e178e5e) (q (ReplayFast.packedGroup 6 0x24437b4c13806a00cc1914abd8e6e1bce172882c8ddf1bcc04986ee9573023c04586f6956b167c39a882c956306a408a4aa995522ab655686290c5e2c52556cbab0c5a2c32554cbef163a18ac5d94a81951a2a02552c59d0e5e124c28885d50f6229b433687d318252a865f4862d162d2a4658980ff16cd2a365468bcd0c362c5252aca551522213a54eca990d62173254cc5d302fa173253ec2e70b4220b2359c6b30d2e29f254ac10f069d2a4642883cf169e19d45a64a8d8c2618b45884a899402184c0124a85936a19d45004a8197de2f5430a8b1c8bc3178419e4a6583a229920f5c1eb191529f632e869b14da01ca53cc32306420a341024a5594aa213a53bc51108e929b63d882870f712996141820294ab2e0433a8b7e945b182c6d5402594a20092511ca4d144528565228a14941328f45044a0394da280a500ca59140127e653489f893e329c44f849ef94ca27ba4f6ca4913d927ae51c89ea93cf28c44f349df94c2277a4ebca5d13ad272651a89c8936f29044db49b594aa26d24d9ca2d1365269651589a4808700c40214039944a00e24a9c02712a5025e01a8dfc80a700c4029405580620152027c09b009d014604d8050809f00ec02740518076014200ec01d012d006e00d80968033006404b4025953a0092511ca9900492856548802494132a240124a0395720092500caa5004927e655a802493e32af401249ef956200924f6ca95004927ae542802493cf29f401249df955a00924ebcaa9004927265408024936f2a3401249b5954200924d9ca790049269653b8024811b0234012408b81160092024c0490049011e02380248087010c0124039807200924a9ca230049023e0478024808b0114012406392a6018a008c9530021231e4a988c68107269404148af934a22ba4b9c9df12e5233e4ef88ce9163277c45848ab93be22aa483c9f1120d229e4f888a6936327c44e4491193e22442476c9f111d923964f888e4918b27c4462472d94061cb24ceca0313ad25b6501896c923f280c48f490f9406243a471ca0311c5242e500890a929b28044a6491d940224724bec9f912f923764fc88dc9333282471441cd941207324cbca0913312506504894092f728544bd48d3942a234a4aaca15132d236e4aa88da8aaf26c42ab4993936226724c0c9b11325207e4f7881e92ff27b440f497d93d6207a4bdc9e7103d1cb64d9872c92e726d4396490d936e1cb22ccc97f0b31242e4bd8598921326042cc490792fa16622abc9730aad073648481cc91bb242c0e648db921a0732469c9070399020e46e8082919f236c041406391a6018a466c8cd00c522c64678062802322c400848af915e0042455c8ab0021229e453801098f71cdc63d4c2f807e30ba066c0cd1ba134862d58dec99ff1c8c69042b985c633fa02fc35d00bd041e01e8106813f027c15c41b5813a06d20dbc09d036d039601580e483df00b40f74109807a0422082c03d0209086601f82188963010425844b5808212d2259c0410965121e0178486990700bc6414485805e1212244c02f0911013e014804e8aeb02842ba405180520142071c02b01c537f61418e68886b20c421a4d5986fe085a69fc37d1c95349e0248d3e9a4b00dc6934d03806e34921fac04507e9131602484c48983012426044c38092130a25fc049097d160e054858281df00cc07740f1806603c2165c0a7059506ee05281ba837f02940df40538086014a0e0c0a5038101560218054837b02940de4113808a044a08ac045022904660228118822f011408b4229808e08a224ec037093903ce01980f2844f011c113422b808e08aa112c0470449128601b84a0893f00dc24f4207806a081a102c0350409080e01a8202993702947034c758a5e383a639c0371ab1314e30d8d96988f05fc35a89f780e210024f4c6bb1a05274e50489e91935235e28787b08df31be420b8b63083a2f2454c8add0832106c04b84031782225c5e28c53177e235c623889b177a2f142bc89d3143227e44fb8ea098a7225c5e289e58ee62f024e9c86510d2219c3f587ed17721adc35d8bc309762eec287856c91ef0d6c62e46f98df22e945e0877911ed24be4f289d29257398442048cb9a36210237cc6f916c62f044658e3d15ba293444b8bc50ee62214448889b10162efc5e48bc7177a235c49583c907b60f7c1ee8b4900e60b3c24b876103c60c1c4978955142227fc50f885310821bf4431492b9782225c5e28773177e232c4058a9915ba293462988211255314e71e8897178a226c4428bc90df22d8c5e08773177e235c62988cb10162a6456e8a4d1c5624ac41487330e5e1cc41df8025055e37f4404856b0ad21812495c7590eb624ac24b81fd00e5314e5de8bc517723054503ccc31b09232e16488ca92571d643ad848d03e6314c72380249197225c5e288cb1c9d235e1ab835d1ce9232e44b8bc515ba293446583df07ba235c039492993f224aa46bcadd149a2f043b9857f177e34e440b48cb910a2f2437c8b63112e2f1471e8a9915b6292c54b8add149a2f043b9889111362efc5e38bbd1ca60d5c1be8b0f169218b4167884113ea27dc50489f9140e24a450c8e8b10ca218c741840f0d861aec0418bbb11ae280c4658e871d1a1eec42983d500c61efc5e1872f1a961ec46398c7505e20f02729c6f916c62f043b98bbf1c96) (ReplayFast.packedGroup 6 0x174225ac6130c521dec25a890d1d4a1e4c43185571439129655282d107423c041e7830901a6312c0f5840b081a21045e28ab317f2167461585d508ee12645d98571163a03540268f9d094a134a552c2d1079e2bdc56d87810b3a2bac55286070c523e7c56b4aa5908227d4498830901a6175424c878515ad240e1688903154a00ac0148a6700020e843168f05925a34240974aa5920628644a18dd70d0e0f3c4288e8b0816103432582d1154a00f4003803b156618b442089f513fa24c46848f011f2a04c446883a90dfe248c431879104a52a964818a19079e21443dd8dd70d0e3a2c205840d0c962ab419a89ff1ed2210455286bf1b0a1fac7528c071e0a1f145fc872f0f6629943ad4f698d0e19c442886070c5a1bf45408aa9178a168c7b44aa58c962ab419a89ff1432250c1e788510f76375c34386711d16102c204840d071e21045e28a6917aa2dc42ce88391f42218c3f58ea5180e3c1413987c517f21cbc552882d0f660bac176808d04d53c1650c840b081a312c6158c9f1e093e86205840d05a20f3c35b86c31856312c13c83a9026a355a556ca191286375c3438e8b0816103416883cf1b823c047ca81e5189623441d48c2b12461b0c1298ea510c5240e6eb86870ce23a2c58e8b0f14f628bc3c0859d162e240c3038f9f1559240e205840d12053da67cf8bf90f8a312c7b48c2a9f3f12642e64f9d9b823c047cdc1e518893e662c980b50bcd240e42089f512623c046258c2b0d86240a7cbc4930b993e561688f01061222c405788ff02793e4e005800f0b31240e50c89ad12063e4c6154f3799963cda7c9c549036a1c2a7c8c1890e0d328e78082791946249a7c7c79904a53e3636186c50d06375c5058d1b1f1a2cec7b58f5e9f1b192c7c6861f0c422c727c6c6831bae282c494893505a20f3c4528f8106ce2acc57b8c2b1a0e3e2c09e80e1061a16e40f28f789f17163406c85b89f031a0c6eb8a0b126a229450789af140a32c468d892905a20f3c7af8dc11e9e3c041848ab315ee079406c8f809a0b1b3c68249178d9e245c64f4f8986ce0b441e789f513e633b449889411bae214479b8dc11e9e0c2429581e501b216c446488cd114e25ec47c891d0e5204f412983a89f0f0d9458e4f8597661df46004f838d06375c5058d1b12520b441e7830901be3d7c58e4f819f023d863618f609f03235461588c908f6228a7bfc7210e3e228a7bec6bf1ea93dee3f68bec9ef3162c2c688a29eef02d40844f7583ae09aa7b9c933142e0cec4338cdb81ea336a7b8c7d11edf1cbc3ad4f6d8b0e2f627b5c36916053da664f8c009ecf0a6c626445788ae26627b2c8d51856232479c84830b7d3d8e2c680d919a511ee2c5847b0b6d3b4619d8e851da2041a7b0c5490e093d7e30f88409ebb12042df4f5b81be2c2a7acc63b09e13d5e2c5872912f93d562c385e69ea703fc5814f518b0e25f27a7c2d1079a03841844f4d803a00640234f4b8612057c1d34f498f3a14843d14f479a0e247c12983a9015e04f27a2cf3316593d0e4948d1b0612210406986070ba1344614d8d109e83158c63a4f3f92ea15d279ec7250e4e30b2779cef316653cee3918bea9e731a143408c4a9e6f0d9c780c2d11e013cd63c08bbe9e671dec5e04f3183ca07a46bf4cbd81be32f46b44f2f8b16163444f4d698c4235a2796c597114d3cae5778aab18993ca63bd8bf49e4f1e04792c78517593c8e5f18f218ef62f7a78fc7291e3b16544cc420f841e08346164f1b981e3c6659f8f178ef6301278acb331de62fba789cb3d181a3c463bd8c029e1f2c8c5ab8f0d8ef62d4a785c77d17653c262b987049e0f078c3ad4f0598023bfc59b4f038eba1d6414782029aa7354c2c14f01879607a41834ed98c12161c50c8a1d126a22ec76c897c9dff0d9c4204efd9dfa2ef43058baa9dfb18243088ba49df732744314ef988120cea77bc7230fda266450b88629deb167c24984749de71dec5f54ef197ee1c8c5fa4eef97ee1fb45fa4eed881a102c6264eeb90520d3a774c7ed18013a8e1b38ea29dcf218c3f68bea9dcb2cfc3bb8c049dc71fb45a94ee182723112082c8a311d6041276fc8e511993b76050809d0e153b6e06f8b0895cb2b9400e8019003626d276cc9af0bca3b4c3824ed78f022cda76ac48700222572769c45d0a8a16e42db80d90992148c7694ebd9d7a04ea769c48712ae257c44f872709653b4647688d89d9f18845884ecd8c1e182458a4ecb9ba23b264cc8a169d8f06d445889049d8b1a0424185b69d872cec5fc877718013b065a686b916953afe5de8bbb0d722ee275ecd0718553aee2c785e69d732ca41b38b449d6f3adc1b0836716813ade591835d16493ad675a8eb717b61b245e64eb78d761afc5e54eb597e62f6435c8be69d670b5c19c4eb184b61ed2757c5d308c61802756cbef0cea2f8a755c55d0ace13ba754ce3d08de1802753c2691c7d3a8e4208c170f022ccc3098b2e89bf137c40b4ea181da0fbc1904e8d81fe17aa743ce87164a0dac5834e8786c60d845814e75966618a45954e6f97fa1e0459f4e699a7201cc730c49b0ebd395e1348e950f65394e74a87b09c9702542b18e478f7229b41354e3d809201143004e2d83520462715c567098938a67038b769c1f10245af4e079ba22d7a6fecc0b0f7a2ff26f6c0351c59374620488669b57)))) (q (q (ReplayFast.packedGroup 6 0x1e642d784a50ae513d62d783cf0f020b4443384a5120619d46eb8a0b1252346c645830903c6034c27a4fc394ca1eda7e0c5ab05da20b27dbc6771f6d3efe581877b16313ef61758fbb8e6e20b27dcc21117d53ede09b86549ecf3c447b34f95932e196a788cf951e213eae0d280d09f2b3eac7ca4fb5834a19b27d9c77b17353ec60da88cf12093ebe07a812e88bb03e44518591133211742f24fad82de03040774fab8ef622445cd4fa59f4a21027d4c16f0ba93e9e31985fe9e233c4459e43cd85a20f32688c2d106120e9c1d280d9032234427d2c9fd135e3b7273ec7d110b90f361e68e7c9f4711ac2b084be9f4307941854d7185a20f346b84f9591222ca27c0c78517493d9e6068891173d3cde1b38f369e9722445474f4787a2214413c83a49e8710342058c2a9df30b5c77c4f0d90ce102c2068853109e1c147b083d10a4a3132751cb470ef22d4a73bcf0d1645394629685829a5f2b2400c801d003627aa67ec6831ced328e59988410c5a2c0a327c9f513e6250465883a70c9e219a244c8cd12b6122260ecf7701aa29543038aa9150229ce24c859b0ba5295635d8f610e0a30ac62588a30a36165432944f590821dec27a88270b363a8c6918c1c89eb181c27a8bf492072f8c52a8a0b1a36240c4204a558f022f745718a9f14a60e3c52a87bb14e60cd44ff8841155b18b45894a739bae19c416883cf1b822ab40f18f43104e1d6a4ecc6750d76375c4b4886693471a0c6eb8a0b140a346c6588f5f19fa219a4b9c4fd12e2018c539801089a73ccc205840d05a20f3c3418f811bae187c5058a0517c6299c5598af71252255465886bb0b12370418488630ca625f40f280d90a9e118461644a9831a02d409e448992e630ac25484d30bca1d1c22a84889343064c0c4813089a715c425484d292e7065c35e8c2a92431a3c45889a091e714ac16883cf0d1e267c4d189a111f2018c78082790f82249c1d4813d0016003405e877b12e625ea476c01b13911bfe16889f513e624c44a08cb11b820e94432827d1ecd1bf600d89f8830b1e6416883cf1bae2144338868719461bf44338a19142e287421e8929128226bc1d08309074e034c05785d10c0e3b7462588cd1f2a25dc472807f031a06147d180e48dfb375c37f86fd0d7e1adc33882d1079e34bc476809b15be386c45e8abf01a603d4479813091db375c37f86fd0d8a0f3c4288ca30d0e1e6416889d91162001401e803b11fe04f453d83a7026210f44a1479985a20f3c7a545738c960b441e7857311da282c50289291a36328465883a11b823c0418483a7074a21a4432886703ca02bc14d86c5027a23f447f88e512420394129879912fa241c0048f6915ee2a963168d6291db192c16883cf1bae2144338868719462a9447688671432285c50e843d125236e44a089af07420c241d38c4b119a02bc7ca897711ca01fc0c6818501ca0cec5b8862d1f4523b66eb8f470dfa299c02fc05f147515ce32582d1079e0ca42b98a0b140a10f44948ca119620e846e08f0106120e9c1d2886910ca219c0f280af05361b1409e88fd11fe2394476892101ca0424129879912fa241c0048f69013a026c7288af68ae7192c16883cf1bae2144338868719462a947d088671432285c50e843d125225044d783a1061207ac1d38c4b1162034c0578f9512ee239c03f818d030a03947d1862d0ae53e8e3858131009a15d27d0cdd7079e1bf437f8f471a5f34bc5174f479bae1bf47a389d910822aca7a5ce8b141628144948ca11e953dde7458c271cfd3da636186c505a20f3c4ec8a0b140a24a46508cb106120e9c1d2886501aa34424ecc6c30d8a0b441e78dd710a21a1c6518c4b11a230ac4ec8f6910ca286450b892912823e541d34f6985a20f3c3f9829b074a1f1c4a1892903d5328e1688ca29dbf3b7c0724f339e662f127a3c2d1079e27d44f98ced126225046588dd71d160e9c43386870d8a3e52784ca0f135e1c1a774c6871e111d8e53f8a331586102c20682d1079e2c0c316884113ea27cc4fe8ced126225046588d091bae3a2c4288dc106121a1c13e80d50ec622c446488d110c623fc48e89d91d4a04f43e383a903ce094a74bcee9180d272e3ca8252921b00ac0148001025d1cb6205840d119e30ac47f872c8ec7102c204840d05a21b0c35f86ff119e30ac69788ff11de312c13c83a9027a3ddc74b472d9bae1a1c1e788511d16102c20682d118963a9413c87c5075204f405e800b001a25ec3b1872c896b282c6eb86870ce20f3c4288e8b1432250c205840d05a20e846e08f0106122ab47ca81e51192034c54b83a9123a386c1298a9b0f223612252c4a515ee1dec57744a5879e0b4425a8a0b12520c2406981eb141e26bc5028cb1194228344978d1b12ce12942b989038ef61e1e3168b188e0712643b045738c0e2f145fc859d09eb174c24c8aa8894b0b4442084a51cfe2c72252c841079e37040f281eb05a20c2478083a10c9613d43388687094913d6559840b081a0b441e78f610106236461589cb18963d1c3df84f50e0a218c2b987ed0f0d13d65598861163a0354453872909ea1e6a25ac40b081a0b441e78dd71d1621443388687154a240c49489671a360e846e08f01061207ac0f28c4b11a222c4069896111ce129430386fd0e06155c31680e5001a02cc4be8005096a30aa2abcbc50b3a) (q (ReplayFast.packedGroup 6 0x40344fc88291bda404c52e474199da1d0442745b58b6a0c2a3a0ccb913321d042db501986161d342df50178aea06cc386500f806200d4807501594b2160427850138ee62982808c1ab034a0f0a38fc71f0e42227a807c2c9048d3c16782830aa01b225c522500b890611f4622500992f6281262bc6090b0e365c62b8d68a00f158c3364fc98c623f22802c7d50fa601ca801c06f00da1fa2236c46d0ab61312800c4ad095e30b27ffc3f707f201ca7fec5890ce635a2780c5870c1e3c027fdc1490cd93fe623184c48d7b185435e8e8c9fef1ddc59f4d6b8c1e35aa7fac3c1050a0f1a7f9c297039209427f8cd13078a0ab47474fed90360c1a7f1c429077d3e2628e84849f0b2ba400d80191401310e0f38c429f070f543e288509f031c8416989989e6f0dd41a64e478082312c7234f35987e25ec19d83390e4a03dc07d8c2e9e4f06840894e478aa2065c6154cf986760a7419e44a78b22129c2f4498581aa0b5418449438ba2174c0bf8cf891e720a47234783892a1292365c01b003a01122a9c6cb193d117622e8b1d1fda3eca22ec45d1fc60f3c1688c1d06ca31b444d8b9e88bb3f8c60e855308ba3cd431e878288bb11745878b1d0c7a1e14586445d8e76181c1e7840d05a21bec1b28943178a2b6c54b8a4b1dfe3cdc7c489f513e63e0467689311282017465886371bae21446b88c8b10c62ee447981e508b9250e30386fb0c7a3e141b283cf05a23bfc79b89f513e633b44988cb11bae21447c18d710a561e1456b8a93175e3bb44a18c9e8aa730747f68b9f0f022e645c88ad500a626142a947839e4e1e0c5d94f359e6a2f127f7c033006e175a7f6c89b18393fae30085671a4d3fa6317861917a93f9e3bd8bae9f033e045e247838f062fe27f1cfe318393f963918b9a9fc7223c44d8ba08aa71e145c7445d8c36163c2f385e508ba154c7a14c6d8c4e037c6b18c6d06113f863068f549fbf071413a82529fbb071c0f74fdb81be04ba7ecc0bf01dd250e49086cb1dd91e464a18a190f213f5e0158029144e0e847828a2e9fab1c944be4791874a1e444324f8993ea33b46eb83cf10a214ac4988367079a25043c0840d08163bb43658f8911e53f4e3388dd69fa328144aa86529f9f32fc4bf4fcd97261b245ca48df8b3a1a442e846d391be1b4a627c7e5189d3f2e0198037149a1a8c2eb4fc98b3617427e3c041007a17a27e2c06312f13ed62cd8f9e9e03037c2dd4c1d983a3c0444b8b449eef1a247b4c3d310a53c5e4d68e3b1dd223226bec8bb126a35f47aa4f1584fa2142787c2111d653c26232852f093d3c0660e8f0e9ab73eb42ea4c1d809a3072664c73303ee1d6a60ecb3f183a2e8a613cf091bad307678b8897181d29ce46288cc94ab16242db4a33826a0ea24e5c499094b166c31985cc809b1294026872d912e2e5a0e5c1cb1395013602684a5112e2ca2026ca33094a01343964967984e375a396c3cf05a2225c5c886831bae282c4948b0b06ca356a0c2cc270611013651984a51e2a013435b86bb0d7e1cb45088b0b0d7616bc1b28967030928462cd859d1d69259e16883651eee1aec1e78a0b12523e0c5698a8f1ed11cb67078a4515aa2e545c988330b3a18d46f888bd1616240c08783650ce21a6c6eb80ef1416174c494846303d6322c50a8b9903c63322026cb0b0b5e0d9402689d910ce285c6768b950b3a0612026c2d106ca3ddc1e7840d0816290c5698a8f009a2e5433a8dd714162814507892912aa32c44d7830919163c040f580d301aa07945cc8a550c0e18543158b9314e62e3a244c4990ba501367078833151e2b4c52183650b5e0f3c168864b0b3a284424488631432285c4948ced0612375c06986711a1a174470d8b8f0c0e01345c944899c1e20cc5478ad314860b441b28f770b5e0f3c42486070c6a19045c98b8f0912282c5078929117626bc1848f011dd203547768f9d0aa612d62c885e489132a3c5698a43009a249c6508cb10e5901366eb8687079e2144026840b081a0b441b28f77096a3c0460e896711761222508c59d15aa29141e782d1108e28441848c8b03d6034c0f18b990ba219c434d8dd718fe28143978f8d99623e1e5cd8ccf9cb62e72508c927199e192c5478ad31486249c19a8ca119622844396c72d193e2e6a7c1c02b005a0c327b3c6351a8d37666eb8dd90e093cae52f8f2a9e67161c2f24a3394662e8478ac8970949328e4aa89a8983b0d946b88f01189528ce44484a4934719047cf49039c363eb46ab47998ac2145227acfb50ccd129627a8b3b1ece3e1c25246ff893215ce3e48758894b2fbc59d83cf05a215cc2528bc513461a0c6eb8a05194232c41d383a510ca1bfc433457395ee2acc5338bef16760f3c168857317c63ab44ec8dd7081a102c5058a05141e24a44aa8cb1135e322c1848f0103d607945fc8b1d01a6307227acf1509ea1d8e1b38f6a8dff0a6c7c644f59ece0f3c26984f51432285c4948d1b19da322c420885103c61d243dd86ff165a39d43818b348dff3d9c2698f331ece13d450b8ced1bae19d448144f59ece13d437f8b310cea375c5058d1b19451bfe53f8a331586192c3b188671a2e1b1437f8aa516051bfe3cc83cf13ea33b46eb88510d0e1bfa27acf6709a613d479944d38d063d7c6778dd6894b134c7c184a489eb3d9c27a86bb12073c842b9c5af094a) (ReplayFast.packedGroup 6 0x13aa81ac993143940be2cd902ea0671ccc3af502f8c6a1732796c53f02fe01ca75ec5951e59058e32d8653031e058c75e502d9dd21c14383857102ca3132810cacd0036006400e8a08a037018c4ed87c6a00f16748038d56a02b032c55849e79582006c00e801913cd047e167811ea02720ac411834d06a2069c08a446d89e211b4276500f82f603ba806cab106a93c3e78783390676084407f8b189e1f2f447878b7c9fff0c8c0628e2e896b114425a401380263ffa365c0130d95313e0098c4ea00b004c80249438026250a7a6c0131e9939a60098e689caf004c72b4ea780263a9a046c01301192ae60098ab89ca7004c72946b380261aca045c013011501160098044811f004c04740478026011a71ec0131c79012600980489d53004c7544e35802638d269cc0131a7138fe0098e3e9d2b004c74a4e2f802638ba3f0c0130fc10fce00983f298ab004c62a4c7f802631fa039c01300e531460098c509877004c61d4fef82fe05cc1e14fcb8a7a127a7cdc6c910c53d7629785129c4b05c40a94df5850609aa6f6c17903793556190832507020812688c6bf0e09310e241847d1885314e0098047008a0b3416782d1141226dc41b8da29827079c169830a950b108c538c3770695005600a834e92cf259c6454a6983420452530c4ab0b1e1ae42f24a5d81ea0d5252cc11106a929461eb80db061d1b3e3678c9e93b3089415989d8948b163c5224a4d8fda21924dfc0f5137d29262b484c4948b1b242f34a418fd61eca51ec6c910cd062e2c786b90bcd0626333856b0f6100de40286e710ed009e0c4818b10cd005e3bd89c8802b0ac41124013802640345344013802e00540098037002e00540098a15004e0ddc80745478e1a151c2ba4a398c1e365a51ac67910a528c62c486790b7128ae3418dd6944b099c1e349d985561eca3c8c2670f71193e15a843a8bbb099c21583c683d307a47cd4027804e29122e7c47d114d16ce4338d170da50a5e35c8c52815b044c30240358c4a3d72013c027112e29a2019c18510a1009e0568ded006600d40138a3907b60c92013c017002a004c0138037806e2722035c7f111a900de3bd8a608063104419d819510cd009e51e8297004e02b401b8a49002e005400989e70c5e0b24018877f14b900c61ae884113e630fc1678ded00d600c400a803520661f2412087bb041224ac19c83c908060efc155826c81f7104407d833a87e321046cc85e8806f19c41ae82cf006e00cc0188017002a004c01a82c9048208244f383f113e630fc19e80ff004a16cc52c8a850d06168c51186330b9d16ce01b80310b0218dc2784027852e22145388a3d004e226c52c4027804e18b4518402786ba0b3c5158a25004e21044fa89f313fa33b46588c3f135e214c4278e8b1d063d841ea87bb206629743e1902087e300dc0188841154a181c80a4297802e005400988911405082e2ce85d4831b1aec4338655080604d41e040ad947a221452080ad031a082c518421b8c1a2102105c017002a004c4fc8a0314e2102416b83630436288c1058a591f961a8c3188df514a216142ce80ff136a0cec36489371302314a10dca710026005400b8a0313f20d8c20482d7006e00d4313821b06720a5c52e87db0ec10a5e018803504121e0451a420b94e21bec01b8033002e005400983f113d62a944f98cb11ba21aec5089012831b004c00a8017015a2234501411f8e363812056ca41110a28f414b80ad1472047c8168a68823f28f444280ad147229c4609840905ae28ac512811f108227d44f98d1b19da25046588c3f10ca374468b833b06723a140ca808312460b5c2048f471bda00cc00b8015002600d4191832506fa0f244e48851074a082c3c88252823f37b401b8033002e005400980350646047c1be882713921d7481a411f8c0e005c00a80131c4a40bc52640ad8df629c420482d71456289400b8015004e004c1e79039113227e432780ad0612249c4948cb1187e328450588651ba2345c19d8e85074e3d1c6eb8851032a23542958163119102b61e7840905ae28ac51285b31bae35545058a051b7232c4650833b1ba2345c1d380ad023e06342ee8ed08b67181c00b8015002619c42d98fef1445193e1e7840905ae28ac5128027125621044fa89f319da24c44a08cb11bae3d1c4328dd11a2e193c1e6852b1a22248214bc88514e2290451e840905ae28ac5128017002a004c52c829713d627641e789b52036375c6aa8a0b140a24a46dc8cb119423a0c68b83a7074a0a6c6158d0720720c2419d815f0951406e00b801500261a0c80d859d14450a5e4428a71148228f420482d71bda28ac5128033002e00540138013006a40b4191832513f20d5c1e489e70c5a21044fa89f319da25046588c3f10a63ddc7a383a51d06345c19c868711920a5c46a503b88a613ea809d013136940e61ad8a309f231b047c8503793e630fc19e4949916225241ec4a35946a0b2412050358f022972816cded006600d48165033806e00d43b0503192f627ca817c62713cd0fc66f68033006a0fc41924c139bda0d5c1ae8c13147140b61bf8322a0570f6c1df4e81881a3a02814c36918d9409e3068d8ca04b05ac0b38d8ca047088420f834aa043312c615901f881e3a14432501d84ce1eca80dc017002a004c33886831bea288a809c6990ba937b600b80150026))) (q (ReplayFast.packedGroup 6 0x20b26aec8971ab9372641a859b1059369e35d86750e0935b641b82e908520d32614c01f01dd2b866b28aed0f761f6c5704c1f85c238bc509801f00292b8657e8065917e019457c4ac99a8a3612032cc1f1592019456e8dfb15d21a0c6b28aed00ce187c6148a0b126a346c6d38d6d01a616fc23b875d063a2b826b6c3571aca2bb419181ff158a0dac5604c1f983e2b5444b8089010e02146978db315f1307e6b6806515ba37ec5748c1f0c422b026b6c935141630a60328add1bf641bc5744c1f8112021c0428d2f00ca2b746fd8ae90d0635b460f8af90112021c0428d2f1592019456e8dfb15d21a0c03388311582377c6b44c1f80ca2b746fd8ae91603187c3418c28959322fc57c8ac100ca2b746fd8ae90c3e1a0c5808ac905c22b341b18c289603019456e8dfb15d2187c3418369185100ce1e780328737037c1ad830880cb25446fd8ae9010e02140328089073634bc560862d1ac642144fa89f319da32c47328ae5183e03bc7d680c310a2420c1e48ad115aa3fe41e086b7080610744338b00983f2bc46fd8d6515da02240438085073634bc560908515d218b46b189f519da3994572859d0baa126441e85d11c22191a4c3c6c3193d0e6e6b28aed15e237246fd8ae9158218b460f89871aca2bb41cd81ff1bf21724191832506ae0f244954df99aca2bb41cd81ff00ce1d7260fcd6515da124c1cd8067183e359457684930b3e37e42ea802100ca03ba6fccd6515da124c1cd80670eba2b046fc90859bf62ba484290879416346c55250858ce2213a841c3cf10a10e6e5628af11aca2bb43bd877d15f20e6c56c508188d623ca83fc613031541f60e88204a0f709a43d94ca78b46329a83cc21f06991af625786bca0ef007c0e78e2ea0eb0b3c19e40a7884634d2052c0a7014a0ddc20b844c91ef0b3c47b5073804203ba838cd9f10c941be341884e915b1afc2c38683115a1792836c52b0a4a1c3279bc2e11e6d41ae2d188f49efb18247be5065943222ec7aa5061848e09140e782069b631afc30a8c5d1b623a3247ac83911e9417e2c786c91ac13fe60a88d569bff007c0a94deb90ce064c2f348ad915a26326eec68d10a5372e345847f0b6d359e329884f09e6359a3a0c741090d371e2d4882c9b8b103c4324da981fa1b442f34d0580ba32c46824c5f8b56317a6cdc1f9064935ee3fb88649acf1eec3d84d459432285c49a8ced0b6e32d64278477196933ce6628a3098db19e452a4c299852210257ac0f106492b86560835706d20dac5648ac503fe35ea1ffc5110ccd019e578806707fd284e19180bf1c5d26ce1b48c6d01be3512054c1b10e0d028e23784be80d311bc26240678e5e019c57e80a9014e021c044887b1b8d019e033806900ca212c0518dfb0d690ffe45f8dea814722fc57c8af119e6019c1ff85d901122bc44d98aed0e62131405480a3093213aa4d9c8bf0ee62be22f7c1510789019e03388bf15f217bc56e8d67117e37fa2f7ca1300ce17bc45f8af9104e208457087310e662bc44d980bf0bfe3fe2570c0670b5e22fc57c806915c1284e03388bf15f220a441380690ba22b04509835706d20dac5648ac5064607fc570caed20c2366a509cac10bde029405480670e2e2ba441385d115ba1a0c45f8af90c3e021c042808900d2284c5708587043627d465c85b715ea37143978da90a2a417a6e2c06708ee22fc6ee8af895eb11dc05480a30e6211bc57684e909022b62509c8bf15f217bc05280a900ce1c5c57488270ba22b7430f8cc7104217bc03388270bf611bc2ff8ac1014a02a438b8ae90ba22b7434188bf15f2187c0438085011232e46768a131366031c3348ae50b1236a442785b70e8e2bb2509c7330e6e284c5764067958241ac45f8af9014e028c6e28085010e022441385ef00d241ac39787310a2a199c5728dcb15c2163c45f8af915e21ccc4d9806704da2bd4303884b105201944208da913ea2b744e990650baa03040758d2f059e0b445668ad1078e0f1420b8400a0cb22fc57c8af1093233ca6e5c085010e022441385ef00d241ac39787310a2a199c57288bf15f21ccc4d9806704da181c41488211582372c4208da913ea2b7467686310c662ba425f86750c0a214c05f80c7079217541e2875515a20c946eb8d2e9b9722fc57c80a7014637161ab836906d6372a6d4c5890cf222fc57c8af11052210466989f501a6037c6768ac9146a0f2419281ff1b6d2286414882106ee0d3a2f7c8bf15f222848328da90152029c04380891aca2bb42f78dc4a0d72bb46b2c8bf1ac9419645f8af90e5e359a6d4c8bf15f24194578906b15b236a42f7c0a901461cc43a884eb09e217bc715506b917e1de457c4fc59f8a15d2834c9770ae9419e0938706a0cb02a4053886f102d418e33c884ea0c311a4250505f8cce2b9282ec1510cd9416e234849ea0b311a47e54ec98b1e3b2451e4c65819631927d0c2d31f413fe605480a301121de456c84ef1ff213c282bc7d309221ec42b48474a0ab105c829816f186d414e1b88320a0a30f9c827c2e3077d178640e85e0802b00541a8504d82fa3494825c02101e1412613487b6a0830c8c18f817b2081411e171831f208b0f8c1f28072a0870b943998323063e1d6c3ae817b0a7a4106148807294130bbc1788a08a07f20941e083c702fe0a14039503d8702014a81cc64300a6) (q (ReplayFast.packedGroup 6 0xbac045513391f204ea898c3c705560d5284cc633213144be1108354a25b10bc218801c8e23174c54c80ee8e1f1c4438785cca257447c376912a94b30bac10f8a58a257447c3758018a253189c3118b0c94b310c452c5127882e0f02892c4f308e9448e00c801d13e144862b581ab056a006a88fc10f0b4e181288ec42101120b841b8841f0d960d4288dc9111199446628890b2804b007400c801b004923064608050a22f0b841b98e20a22b33b47325113897617f2888c42910ed443e3ff910d857e205a699cd330e11180e3da87b103be09aa035c7f300d517f62fe8602a217189c6b146598cf219621f6c3ef07da01ca884ce1b205e05ec29e8072a20b441433451078b3a355c882c667029214240395103904e1ee45368ac4a2030dec02950ff906218d46f84e9387d23a4a87ec641110d41061b982e1208143ee585836316bd43e6809821f008d43de413859f0b42126401290f583e61d72879c1f1063d43c624d90ef83f21d7a876c1f90eb50996132801a9cc320ac0fa83f706490fe687683f707f23982876c82b064a43a42e18c4f10b943ae1e281a302a943a641580ed0649439e1ef83dd00e543961f583e900e539864138073189e3982806c429201a21da871c38b063d31de38e8d790f7a31da870c59b17a2166c2d0859f004a209c3bc877b0ee62e9c5978bcf1a4707cc69149e190ca345c4f050df82aa01cc0d183e904ba0efa794c7fd0ffe006276bced71e522cd276bc7731dad3cb65fd8781167901960328f2ca07b019481e503f80ca40fa820c0652081411e0329046a073019481c504380ca410a009c0650025313e0328c4ea00b0194802494380ca250a734c0651cd1395e0328e569d4f01947534e5380ca394a00dc065003500660328018803b019400e4e3580ca38d269cc0651a7138fe0328e3e9d2b019474a47e180ca1f821f9c06507e531560328c5498ff019463f405380ca014a02ac06500a901ce032807298a301946284c3b80ca30ea86ec27f129140c62c390310435436e2c5858d185d43663e587b4a1af019434d869700e5081e1468206a1ab0a3c19246fd80ca007437e4e1580ca1b9c3748e14a1a7209c29e853f0ba9434603281ff19f61d7429e9040a19f17dc7164fb99f722da2866c821104642a2865ca3d0c36330a822c065208943260bf83fca18f1a0c6af50c580ca30ec3d948ed80ca007447650c38aca43062d1866f194e199c85fc1731d5d42f685d85ff0b36169c07850bb817e044a74dc1ab1d3542e603882068d43019435086a500e542de3088d60a16b1a5c33650b38f6e1ec4157826aa1631dec59350af8f621ed439b90ad855a09aa855c17d064142a603284991f3e1d643ae8a990a7e0a3c0394fab9052209c0d48faaa14f15842358512a14b008c286826ca147008408a4eaf83423aba850c8110e2d427e0ba81baa13b05241e2509b8ee62d4284cc4bb0bf5425e1b18b40a12b2d443b98b52a127069c06850918d061afc51686090b0e286450b8a1d126a22ec67689af1b2236342f2884f10a634442418167095e1f147e2508f8ab23942846ca171869422e20482d70681416660e8b42a0af088469a504984921e72811c63b1f45400631c85fa9bc7378c6af4fe3851a0efa7d8cb5b1dc73b8c5aa4f898eea2d1a7baccb112aa219c43186530542153c4f04f4d96860b5c5a04f318a621452793c5871dff40244274ef58cde199c0b981529da701b435a4eaf818e054a365c06500321b2a67eccfd177a19e45ed4ea998e619bc33381731c9714ec35a4e2184420d326fdc17b080137d61bd83c703ae08926e6c7751769280e032801b003a00645014db78eee2cf2250c4ed09de14d42504db38566021a6cec1110bfd021e03280869afb2064769445d85e61172026c2f3009913fe39a84fe95c320845704a9585da2a52357c06502de01ca355c6ab00de1aba22ec22d08b926ce31389b2988700b46214d65808240026aec60f1af9321e0168f30809b217c026420f807e083a27fc4ff20ad2bf604e8fb095db167c7574ae98ad6392a570c8271d512a5641c8a9495bb1cdc8244ad986ee408a56ac4531f112b361748fe2839709e40e54ac98e623bd2562c2ab1ee92b063a8905894eb07446fa4a69818e3c9a4a8c4ed0ab613c245fc0650036006400e89de814b01947104099818e29a2044c065190d021e00d8f4c810b2f1c6088f7d17ad0196032895080cf1a0c564406580ca2b745708a7480cb2b540338ac500ca224457e40659bf62ba430f8089010e021445f8d2f00ca1a0c3dd809913ea32e4676893115b2029456682cf158202240438085117e34bc6b28aed01be2be66df85bf03c62b4623b8760814b02240438085117e34bc6eb8ad11b4a029256cc089010e021445f8db31a5d02666fd8ae90c3e02240438085117e34bc6d9884080cf373457e8dfb15d201943dd8a7515ba187c0448087010a22fc69783671aca2bb4033875908ee2b644fa8d9d01312b660448087010a22fc77f8d2e94eb357456c8d6515da019c6964a298932175204cc931197202240438085117e34bc6fd8ae914ea026451485bb0b7e207434086851e620c2a578c8670806334245fc8bf15f23594576806715e22b8467d8db6a1130b5c4e9508588123aca7fcc6831c61384600f81f91c5d35766ae8ad49bf3034c2df4ddf85de) (ReplayFast.packedGroup 6 0x38948f6525b974a18a45de42bb87ba096415d525984420ada92bc623175549562c38d6086c30d8459452538b5213d40c4920f00392ae671e8ab8a4a30ef43db524f8f6e0ef44164e0d905219947064e5985de3962926c66d24970ed43db524585de4912924cb370fda2ce2923c5871ded491613483c6a4872e64920c7bd173948fe24d919ca47b1a0c5e1516fa2de006a6d5c0951b5548ee9098014a2f316748f7914518ea024c8b14a7985c20dd48bf882d03aa29e277ecefd174e45e45dc5239a4222f0291bd21717ad48469088c02a46b214c919d1ab16ed48c617389f89fd303fc77c46178c2e3fa430d8ba6a45f021c365834aa45b159c25f40c7818e0112647c5a3191d48ae41184f4a4532e2c5c0868316f545468a88c0e9edb3db45e441898a1e062215dc2bb0525489e022804714e148961708373063d46c60c7813c98472f446cb8b188c1f308c5ea8bc50c1e2c72611d1b11845488e1d483a70532094a910c14300e5487e1d08a36a43b2d846b08b6ca4372f045dc8bbd216e2e9290ccedd15cd485e5e686831771485616b8b70820304046b25213817e0112435c38b14f1033643580cca4231a0c5f5520f8f620abc3db4b0786ba0da4583520d970630d45b5520b970a37445b65209803222fc00d877313ad481e0a6808aa26b0bb489a520597f6480e3b98c02a40307ec18f51ff8aca31d28fec3cf075147ee30080bf1c7947e639b82650f6547de39b825f0f6d47d65d191f3972636145cb51f190724794416810f0e6e01128f7c66723ce19b28f6d163064947ae5eb8c031ac22ed27a6ce1f1e9947a62048b62a3cf06948b146179622185c58651e5907218028f1cbef163a18845e251e1971610245b951df9e12127c29d8666a3bb00640a951db9732357c5ce51d986fe0c828e6c59d21fe20c48e68600a3af0ba48eac8331059474e15682a7052546b623484650b521edc8b48c25077619bc0d591aca3a309843db51cf97a61afc5f651cd8dc21b2a8e5c43b234306ac8d051c985e20bbc71e51c794d217f28d4c8290e6e46a28a0c6cb2282143c3da51c597ae2d645b988f7163d37ce3718df2a33b0b8c8ce51c3877619ba8e0cb891bae2d5a8cfc5a9233d46fe4168abd05ce022a8dec8371c11467e0108511233d46ee34a8072a373209417282e71c7946de5a08ee3186946d60be817f064946ce1b9917ea2bb0b848ae51b18c4e183458851af85c20c928d6c56b003946ae1e78b44a353034404551a79d722e7a8d2c3ed0641468e17582ed011d467e8cf866ea343024c0d18c750cdd467e0b981a302a546768228324a2fb168c8be519b8346022c2d58668a3332dac1b18b16a32f317c8c08666a32b00642b1905d8b5641728c9cbb70ef230128c8ca690c09463e2978465093946361f68324a3172e245ab82d1074d46261498072a30f0b845098350a30b243451743a3874628fa8c1cb9d149a2e6a219c0950865460663a8465011d45fe1708322a2fb1b8441c801d003238f28bdc6cb021e12f402451798c3a2f328bbc6e70cce45d62d485ab011d458e0609162a2e701bc03883fc9dcb3b945fe517185de0ac48b7c26303c145b6215842d003545ae5df8bc10eee2cb28b4c2b5055a1eca8b3c1ab034619aa8b2c431085e006a8b1c16f02a5458660e8b8a9a9f0b446a7515f97861c8c5e04fb99f722cca6f9c5a31be545761f6915b86e20c7a8accb7d0b0e2dea767cecf177d455e1c090f2a2ab0e0418f4db797f636dc601515398222f5c35f8bf0a297452c5e74ef197d61afc5e84dad9b5a3bc28a8cbd50d7e2fba8a7c2c30525305e60b8bf8a29b087c0f0514b8d7e2fa2767c68317d13b367678ecd161e18545de4ecf979a3b3c5dc4f3d909e3cd65c88a018d062e5a1f5c3eb00e527ae8708f9e928f05240bd83c488f73cd44bd840f1e790d16036806f003a00640b9817d02fe28044a389f519da0d1423d903f136d251e412884106ae0c846978d6313cd11ee23d86710032007404386cb068a375c1a58a1506e227aa23dc06d02fa28040bf867100320074412902108f645344db884113ea33b46eb894714290d160bf817d0ce2006400e882522960d141908d2f1bae26dc20b8a14a29701b40be8a0102fe19c423d914a9403007400c89e70c4e18b451186a11401452e00e8019104a26dc2198dd7128f27ac45f83210ef60df4476447b803a0064810817d02fe4534420817300de40fc23d9123083a029223dc06d104a05fc0b983c504da01bc81f840313e632c44fa8ced0ce2006400e8821109e219443387bb0fd61adc3d8851308f61a54500447ba04201b40ad806f003a006401c89a512a6208c1c781490cd219c462a869b207e05f40bf8a031446100c30f914b0d861b148a68f5f13e627f468d8cb1187e219465f8b011416214c13f89df0fee30ac4a38c4b07b211ec1678f8b185e0ce28a6c82506ae0d7419089eaa297219c50c8a17143a346c67689af0d06187c7af906f10a61c141ae852521b9452603985091ca5451e17187b30f9a3a5484ed0452139101e0d381a1078d0ffe2d483fe880b10142038c2aa247006c89151458b3a401c63a866ca28717542e680d30c0e332c18451418ffa1ffc365513f8b1e1ae430985e4a27b0b7c4bd513b905a0b941738048a27320a4191513783e631f2770c1fb064d04de09b8ee0a26b))))) (q (q (q (ReplayFast.packedGroup 6 0x1312646c64b16ee2e441ab8c1d06f62e6438d8c8c806b2e445d09235141624d45c78b0b01be00d27a7d235141625f42c38b92945b28b45da4c8d97462e847078f4d246a46ac5058a05125225f46588ca10b1a29347408865074a0e9c5a2931b0fee3f7c7a78c8ca71b0dd41bd938b983a2dda9c4cb9b270f2e8c5c88ba1270b2e645af8b9314862b4c8488caea7070fbc0be9318a6d34da45d55381804216ac9a7866ea6ff3f3c2db40c381860c7a9becbe90eee2cca9bdc40311ed030e06180f0a32320c42d186690cce3e8c8c85379856208aa379c7330de54dde045808f011a3622906d20d17f94dd62ce86910c7e1732708c2e51c214dce0228c92a6e30a241458324a64f0064993536f90664d9a9b6c1cf008d24fe255893ea6d712ac35f8e8ca6d31df459953618b464d842ff536786ea2af41708a79105a005439a9212a3eb2e743f691f4a6cb1df459c53638042044a8f4d1e916f54d862fd8fa3217d4d7e5ec87ed17a54d765d887ed176d4d6e7778bfca6b32f0c3f68bc8a6af10c4052435986b22d5a85fc667217e19ba9aac0ff06be0cf29a9c1fd05253c9e3418f269ea33d445ea53518fce07dc3af534f8aca14529a6c1ff23654d2e8188b928867024c21953498126008428581530cdd4d1e146817100e54d160698cd2991b323409e534383f648929a0c0a30c094a9e5c2877916f1235e40288d6a18715a4861511987fe3b4c28883ff254e446299fc50f14d946961be91a498b3142462c533d906a426299dc42d01164b362d592cca6731f7c69c814925354cde3979282a66b05c41fe53338a6219ba936cb7b24da3acc5b1533199de48d2997cd570416068c8b1532d85e249fa952c50f26524a9461c532b8b261b0461753299d2a4a0a721c8351c8507ae1b381eaa64f006c00e89d6a4ff197c93f5325a47a3022888c83722214c8e2c98c2ea3bb357c5cc5159970a2df45bc91591ac136268ee801d1b11431e8ed8ecf247a2e448638b96868b006c1a2532188563a9c046531fa356214298ec019003a2852929c7350a22494a98dcc8b1689387641381511c3a17ba946c06d25194c66412832094ef16a453b5317a3de082a463c8c712b94c567d69144a62718b43138bbca6231a042df530f969e18b4582530d96860da4584530b8556075c1155309903a16e2983c50921c943e62d190f8a60b2fac3098bd08f0f1e1c5f553038c4e2c5a87cc5a90b5643e26bac35d1ae94c0613481e0a5ff1a1c42751b982ea05dc1904e45904a39148dc52fd86ee105c1a552fb8166039289ecf2f227a227a96ac7cd25a94a26337817d25114be617783c4a5ef0ab41e052f585a225ea979c259077d3e1600e8f84a5e3007c07852ef9b5e0bc441652ed8b3a1732975c83906ee41e454a9226a5d3028404e870ca0f30bac83c52e7a3f238f2972c221010d4b0e96e92c2a5c71a1c3e1884ea5c30b3c7b952d38f9e4b4a96fc3e303f60b8c18f52dd8f8a0f4442852db811e145296ccf83119147e639b928323f2006a88cc0230e6a44628fcc7ff23f14b5e39a851114d94b562848adca37705f4039509385e246ec8498018a13b0b8c84e8072a5a70f8c162826103f60a4a968cff525354b3e2d1815105e246ec67883c70dca099c00c4ea78e6e0bbc75352cd85e246ea6c5c063189625e461585751b15441e86b9106a59718b455f52c985c6411495f48ed803223b21f5d2bf1d260faa963c01310b94b163b585e4a5873ddc77652c1a4322b6c30f8ae6a57f0f041df81492575405e4ba9016a57b03d40964a778e6a29da95dc26100e54ae662a9104a56f14242a04ddd87ae377283ec28320f93d267a48459096213ec2efc96d12c115462a885df08b612c20ddc19902da06ea95acff30f454a1e1748417250d4ace08784b9009144a68948b0f0c5e2e9288ed11d069d4106820917324494ac65c287ed170d4abe075820aa55b4ab41008c551cf94ab614687d10e5e07e4009850921654aae4978a1aa5533e1c5cb86bf17254a9e3378173200942c68588b84a54b05cc3374d5ba536435c6ad528d8b3a03b49464a4184922902951c3cf05a20e92950c36706d62c1294fd0e7224f0ba4893529da1ae401a94dd0d71aad4a5e94b8bb4867f084419f52998a2a417294bcba50d062eaa94ac4c308e9473e2138425003534066588d011de229348e7529385de0f1c15b814f003517be17885eea52334f41008c54a51f263c432528da1ae175293dc2e302a249ec62f528b8b5219a433381490a0a01ca8ddc15118be3fd41e0866f21ae46ec0bf92898a621ad2943c249077d1bf600c86fca50b20ac1e34a0985d2282280ec7ff203939b68b48e6ca3771a4c8dd4fe39fc6080a941c50f0ffa1ec2940c3d510a549f632385cca23f20e488f927ca4ff3fd486b48d383ca0b4c10688d2a4b7142c00e4ed380e23b4a92bd25b0c3e495a733c7310e660234733527d904249d4302527b8cde14c482292799a260f14156826ca4ef341479549df851a100200bc9df002e27e293ac7310e660112939c5a9003a053c337527190621812937ce0f174540064189000a4db2cb41088b62a4d7012402285fc858f0b1c8738292a4d3439c1e152678fda378a932c8391c11498e37086e500393cde4198f36a39b18d48e6526185c620b291ed23d17d9497e3f68b9ca4bb0b241bb844ca3db) (q (ReplayFast.packedGroup 6 0x749e049ed8032007400d89eca783006c51153bd8e5e1f248b44405880a4ef29dfcb610eea2daa9dec8891741328643d8ba08bd335dc5af440596ee2e445c985870d822e5a0dac591095a3812082c683079e1c9c392871b05a2161c4298cc5141628145078935117632844d78ff9277a3e2c23b889f114e228c3b0890112ae23f40f181b50a4635f424385e9020a15c425484051a9d4ef607086850b713a965f78bd50b0e1b04305c8911819041630581048fe71fcc75250df803e437a717c5a31c5d45f6372917ca7771bec02651a98e6a46a232cc5890cb144260329108a0ab0f9482a4f0d9dba3c326c5cedd1b1540b676e902ca4130074904509382a2424a806c837201935f60208d7c927f184449f50dfa1be056222ec85f08b9245e2578916a4f30b8c93c4ff185c63fc2952c6e725490b1e03882c6a2f3172c8bc519b8356466a8d4c827235145be177916ea1ef166c87b50c18dc64302019c2d1006539164158e44a4ab182c92a5321900e4c82469c72711a5447e413911ea3fb0b448fe5195a32a317a8cfd19f07fd455e1729156a25720d489551098522442284cc59b2131296641b8a58814f20dc0534a618c22298285ac59d21693e861b38fa0a0ab0b8482a4e578e6e395a9a8c73326a14bb634c92ec8c2f20f430b50fd906643f2852c095214940ee28e903aa09b172c82650158bea40527aec4651eb9019614880648d830b4434190091bad06d62c38d690e0a1c3436081b4a7731dcc5cc53b7980a1dcc5fe53b58d7e396a99bc7c9266d4ece0579222a73f402491a534ba6962e7a959c72f0fa21d649cf875aa4e31cbc3e892ad0eb5408e41885ff204649c288cc8591d3a004a611cc2316d9351e419863b0bfe4acc2fd4035911200d20e9d37d17d506569c28b9a806b225401a40c9821e49d44164035912e00d40ca88311a8e211c064887f0b4617fc07a81d306ea0d5c70740c98b4644640644e0f96ee2e8c7078b5f23064ec66dd8ef883a74ec401a8f4f10fe074a9d7cba1275e2e429d8c1950b4620c431d85fb097200d443f80c903a74ec45d040c98b4617fc39787c9105a1d6c06481d324d54ec632593b0a0b32e8c82c804d16f62e0485593aea7632e449d78b97215718845854d47912e2e6c01a81951b86351c2d190ab22b301549d19158a1570b848554d47912e065401a8d470c0e370c3258b9110fe3d3c5d093af97362e5c5d18683246a282c5068a05141e24d44978cb1135e22947b08f87173a1b1439187ed168a2ddc658886525ea102c5698a8f0b1630ac4b68f79275b093c6b953ab83fe48926c0c5931b014ea63978e08a08707e482153a78a761d6291cd239163233166eb8cc51ad54e863f689d3142e21920cac89703293d3e9d08f4ea74b12b467f53a383fe0e049cdd043268f091c12182bf0455065644a8194a3eb2e6c8accb8f1f871df45944f4f8e5e1f243ac875b231e3f0a77ec7df0eb106565d08b9b1e9e21fc9a38efd006a4e740ca8b8116fa2e3435f91f5193a45620cac035268e3d3c43f939b106606529cdd39d1dfa2e449cd8bcd16d2161c16b93a2a73b1cbc3e487590eb6463c10081f921654e6e9ce872f27353d3e43f93471e9e3bf45c0922916fa2e3491a86bf141622ec8ac53a397e647d45f689d3142d4e8639787c90eb21d6c8c781fd03e642ca0cac3750c862122082c4ab0b0e24a445d897d061a49542f487250e4e03640ca810498fb07e463e539fa31e4e669078a750f6d4d1e9a38b76a72f18249ce5347a7324e5c1ba82e11c5e42ae9a390ab0cd14e5e43f803517223b349cb8821172e4e763418b9316be2e8c2c38d45195d4e5e01a887f27322e445cb939b0e5e1f243ac875b091a07e49cb85ab14294e5e39786f3272d4e6e5858ecd1726161c5ce8b5f17461c8c35f8d76a7332ddc7a7cb9116162e5c34192351e9e282c40c89351ad22d129cacecd17222e5c34193951e9e1cbc3e488190eb211dc49c53958d064e547a74939927248d29cbd119105a0b9c50a53958e462e729c9ca0124694e466b58b0aa71f128c2b784e6806b225401a538986b62c2a9c3c9271b7d42ae3378ed30a62432485586b4a70b4e245cc403590fe00d2646c2d716bd00d644b8b9b172e225c5d08035112e4e145c8868319194e161c09335973246ae3bb8b28806b00d43964a798eea2eaa01ac8971736225c5d091ab106229e444b8b9110921a0c31d8034a357225c5cd8897174229e444b8b910d062e6438d8f4f16ed29e644b8b9b112e46ac53c93349b9b37345fd534781e20c841919173268d29e641888490c76168c53c9190a66b225c5d0889723564e149c38e2f14f30b84334882d01e244e41908a7903f64cd2717c2e10b5616a4809936d1c5d4e165c8883317464e145bb538d8d062e42078c0c102de03c28d5c89717362e5c8d58831271a212444b8671191a46ac418938d1092168c2fd8ed3112e432481e93611c8a12e468184f10a6e1ad40be91b51aaa07544164f89967e3be45924035973200d47c4538d912e2e6444b91ab0c764e22634c2cd103a31a419053898eea2e3a8d5c89723564e1c419938d10914e1e9c38b76a357211c5bb86430ce22e449c491ab17321c6c7a7cb4505a23d3c5d051ab9da643241708321063e05f407886b5003e008405f853b0a6e08146498cf5046e0ac427584390126) (ReplayFast.packedGroup 6 0x143c8a091552272019490987b5075a33d28a0c9f100320544413850f0cde157479483810e6a0b8c8a085ef06421e9c90988170466324a8a0c9f100320544287866f0aba465479482e3063a01940689141102e0eb41198f3693e3109c0858cf493af37d44f8808d0116275a8b3c10311120ae441e810505c6459c92692730b564c04416884505c64ca494180932126034c7669047063e14241e4905d0ce24e448b5524d907a0414081932905c6459c444838125a649cc2d59283012646b4766909322aa411c06983c90f9a142492693c78ce22e449c8cd8d126a282c9c8528382a210ec00c91950782019494151ad85c6024c849831d0bde3a6c8d6509382a216ac0688e2d212549ce41e810502064ca4171916726e6285441192730b0e2e42994c7ff04ce451a939c5110206222441e810505c64ca404984f524e619c435b8e9b0792411429d8a7709463b342f2898d19da4e464298ba0a653007421d932900de4b229b9c9d91bea023404580a4a60341f4102828d0bdd46ee2849044a35b05442d582e3220a4b3433783ad0a1246ec190516790663f044ec804726e50ae643f82b8a0731ba499d4ad18f762b42720c7dd1c8117a639782e303f24c0215cc83d020a040c15c82e30bd246b481c9167104e1cc439993c702a24e447fa87df04023b4c1f1919b23a646529e3c7330e6228529c8c2e324f605447169279063203428b3c2e3278a4e4401181f918fe01bc8da83e50292427468982630876024c28a9166a7234f149c893c2a78b01b41008c7ea7874114039814924f140e608185e9107a041482193c300e24e4441088270e6221243219397092e15fc0ff90391c5649ec02453c385c641148238321040203c493c53918fba4e429b4d36917d54f066d28a16a7231d642979390a35b20f408282e306ea20cc8218849235a209c3988643272e07fc100875500a6005404c927524f249ec8228e2b273715fc2755397a08e4a463ee8e9ca35b20cc1ba82e32522475c7e080150b5201122f4c83d020a040c15c82e30e5e17a499b85730f9240743ad81f904024e5c964904500e646b421d8e9b011616ac0739092a72f14249c8c4910a76417450a5291870243427f8c68317410ae617183e710f24c849c88ff110ae1a7c62a929115ea16ac0a885ef057209648e587609fe30f9c69e8c4f0fca1f9c0a4909d05723fc4131843b0356024c2385391a6420f9c171837520860c7c9488c4f02923fc2990c72f0fa24a443ad410382062e4a08fc6630785040e5cd8b97107a041408f932111122e445d08b4510fe2b4c52186090fd6161c5d186bf0fee1fb45ce872f0f924cdc2b9901d0f621ecc65a80a508ee26340c181031ff2179405589830ed63594169897a9b47021c00e86cb204228246d15321a64228645cb8d8510fe2e8a9b2cff504d94c865c88935168a2e5c4448ba10d064e42463c051118e121a962d365176149c6342923183661c1a6c7c83305d2363a6d7cdaf1f813b1621692308bbb3b1417881510bb948c60a7924501221ba47be933aa45f10ac21680a49efb14449394ec5900e099c99087351c5f14443dc411f91122d145d08b9310fe2e8c5c88b99107a04141c7811f172d37d628787fd13b231ec047411f97361824341811f14862b4c84888691f22064c91789ac9b8f20cc174834f1bea0d5208fc5870c12245c5218a8f15a642444348d850542047c6524d7d869e0d541bd82249a8b219c43184030fd63a9a08fc6bf0b0e18243b3811e93b31cd46e349d79406006445f93c1010e1b2c00e801b1f0a00941aa89d712a626948488d508c1735f45e841038a2209a40454101820604022f4c8331c5d041608285e9178a2f546008b5717de30542c3939b181e454430587190e361c8c5fc8c0724e230343418cb51a8a263496288628c1717a49cd8c0f17aa2e2460a810516ae4e5c8a88bef0c1622445e2858718023034765868316e20dc48218da5131a285c7be925510ce4ed407a8bb30806301c1a5872f0f9248c44ec460b978a30546008bf90c162f542c3891717de2acc57b8a672122218c4338ec5131a4ea63b385e49d8b32e46768ec525853b2e16b8ecaa73722149cb4cb58d0632e46768cb51ff148c60ff875d208643442469230a72f17a45cf536f83fe4e6a785cf0b167515ce39785729c6729d43ad45e9912e2e6c5bb85e9020a1c6c38c803510fe36ac7198b4511122e445cc8b9326de0dd41708f3720864344112536f8e362e6438c8b97272e2e822f4cb77020a17a45c8522f91763df26f3d3a926dd369665c8ced13323694634487390e648bc110834b069a0bb408a45e9806a21fc4448dab1c661adc5a285e919ea06a4365855d0ad62e8467a8f3705c220cc1ba8b930b0e03d442486070bce284c4c681cf19da08949ca82331bcd17a635b8ecd16162e4c2c385e8a72b28044274ea5844a07fc5094e2f86ea38bc9d44405a22e4dba082c10511364e52082c405171230045ea8bc50c963054752939511221c8c603871b17f22fbc5598af714ce30343e481049d4b10145c48bc51d4a4e562028b9ea473225c5bb4d7d974e1dd45e74405912a10146be9239111a2e6a91ccd7d17a22f045c29239180535f644b8b770e3622241798b99272a2e8249cc81905e61824341923512723764505802f126a22ec6be85e4880b225c20253c18032))) (q (ReplayFast.packedGroup 6 0x13240818831196e0e0431d805526de065257ac4c9020603cc01a86e50dc220c41ba8c930be22122264c0f3006a1adc264888917462e845cb8e29142e33b49c69234899303cc01a86b70206192c2648db711122bd48b090c71f762e8a6dbc10301e600d49c586e50dc220c41bd91671091132608180f3006a1b94325888909922bd482c916095eb20c41bd88490c0e4eba264c8310b461cbc7a785730f923f0431d848d25cd04363bb8b9881e71324081863b021a20c42d18889109203cc6ef82e3207a20b472e9139097612e42718af925de36dc39c86b70dca006c0ea8af507923fc47724af585c62bd40a4879089c7168c171882d1cce01240a884e30dca433c00c80d106321e4272ec2e30c7620c42d1872f0de61cc457c8ab90dc21b940a880190f22411418b92909bbf03cc26481030c7620c4424810d07092b863998dde8f234bdc1e245f78e6a144493187ff0f2103ce08184c90c7620c442488890b460ba4835837522023974079913925de12ec25c8049239e077c1df8ae1188e17dc3338ea90a2a14b47ac40f385d218ec41885a30e621ccc71e80f31a8d397617481030c7620c42d18e6713b2351c55c80f381e64272264d1f5021b2e8c08684c9020620c472e863b110e222457c8b970d6e2e845c8868317362e649338b9c9e531ef45aa4e5582221b2a086c1031062397431d8cb70b463ca47338889172e2e8408686b70dc21b9470e92cf05e2054400c8403055a0f1443383c9142e33b49c688529c3b38f40898e54821b3fdc9358c5f188e168c2ff8ff724d6043496782f11c3a4a0c15685ee9fe33eac7ddcf8d14093eae4298851264a1ef47674e6785de3eea72ecb9b09924e122b8c775162d13265d1810311123eac41885a30992131c31d8cb71b8615c457c86b71f0e0d5c39d8b971cba42ac5c84e5d943a26bc50b8ced143210f449a8b97243246145c88ba116162e745a28683109e214c9388d6901be0f543df858b0b7e018c4ae848695f3168c2fd85ff1fee12ec8a345718c7620c42b988e9091a4722264cb9b020622247d5805527462e5c5d28e670ae2397450c8a17143a24d44948ced135e2be435b84c8974b3fc45d2862116193fc630e862b161d13264e1893509922e5a57cc357111220c48c886711f9e181c5c88b5f17422c2c5a2884f059e037c3dd8af89f9f168c7e74e5d8206399c72e4fcf8bf617fc7d18fce9ccf20c42d1872f0ae61f248c7901d249e19bc33692631a4915c65cb888902063eac8be88311092181c02a93a31cba286450e8935138626bc2b891910d6e1326733925f0991399e7f88b908ae3497c33884c90d8a1b0c5c88a4315a62d7c5c78b0b173a2d146b4872301be399a264d2190e0e1c145c88a4316be2e3c5858b9d168a15c46b481b10e46037c86d85bf09921dc272ece5d199d399e86d85bf09961dc272ec6b71112040c41885a323223b4c623919508064b347338e5d105a181481182ef009219bc23181491a721d628caca4d173945f641880550b461cbc2b987c911d2463c80e82ef0f6208ac40782449f5720c42d182e906f641ac71087310e6638ac0a8810f152a03442138fab232a1b84944516b9df22dda649cc93011233d28b3c5f125ca0d441a5882905d60bb421c82ad056a38bc0464e5d94d249d4089882d0122069c72e515584da0f0a8a3ca691e6319bc798866895c32b848a0c1db06a944e627684690941427637086e5003645f2710c2e9084a3882849cbff0eee2ce2832c70b1a62396a079c1510b46043c21280d1078205ec0794ff78b4617ec2ff846b1f9f29a43374fab85e2043c2128427010e0d427aac29108013ca641882e920d60dec4ec87371c562a540a8810f084e33c404483509c5701140238350823f047c8e84dbd89221d626d5cdbd10c906160c288529a073f3c6b44a798aa233fa516ca7917d127c628791750cd9040e44b81028b9f419472d44058cde052435a410382062e4a15cc93512fa16dc16d82d90b9d040e15c810322d621fc08182b9111210145cd8db726fa2e643419241109e28146588ff7276a2e72081c87f02062e42456cad50e9d040e5cd8103111210141c082b9172e161c6d6860913e222b45d049f18c1227c2456c6831b4a285c5d188ad0ece36124f8c9f124822e824f8c5871b5a2fa45fe8bfb26b61a0c9e08d8493af02641e34405907a041408189d710fe10124ebc2e30e6e09a499491470ffa006c0a783c525aa4112202c103107a0414171916710424dcc2718dab107a041408182e3057222248b38821104e10149b3937313ae3ca42718151087600648ca8ff50782157403282cb102d275e27182e31d3606ac7d58ecd0792383406993c720b9138e0a888271c3a46ec3374405a2ce209c4108103107a041417192d326e605442028dab04ce19bc284909c880b20f4082810305c60ae44449167104210149b9815107022124303873509c63ca421d8019232a4b2496683c10ce2340c03285770d6e38ac1e488171722275c89c80d32721275e4138719063a08ec06884eb01ea161c7aa898d1b4a300c5168bfa89c720f4082810305c60ae44449167104210149b983811092181c9698093235a424c3219155268e411c069857f09c60f243e693c7256d101639a88271042222441e810505c6275c4f88425080927c64f88f2907021cd41718019232a) (q (ReplayFast.packedGroup 6 0xb9c95780eb0cbe034412b8e2c872f22141cb471d97de2d5c5c48dd918190e5e02583970ce21b8c43d887f1502095c98d4397910a1b9c02586e90032088c43f86e30b3a012c540887b041647bc279839304af20dc6d74223804221ec0a8905d05e210ac1e08515110a27da025c6e90dce4f4c43f8397093248249e98397092a122c24c804b0dd21b9c371887b10fe200c04682e50a4e45e438e867121ae0af40fa8257231a088c9f5471d8dce1ba49e9849509160234293917905ca1b8c43f91451562403c71291ed064207c4442838a872f012c37486e727a64a341cb92850036012494184eb0afe01cc9eb871c9c2b08043b0471d8dce1ba445f887f272238521cbc04b251a4f4ca0091471a7234b21c9cb99173e4ca487d89f513e633b44e78c3f173a2e845bb87bd0e3a35e43d08b5f17262c2c1cb8392a413482470a53eb95024c6e98d89f526bb4ca45cf4223885e088c15b404b910a012c9e984992805403e41b842f04460bac1aa4a899dae3b0a025c6e90dce1b8c35b93d310fe16740258e15250a3e1400d8d2f1512012494184eb0ade15fc4f385151ac627f44d787050ce219b49f5816f0415012e37393d30b3a50048a390a91a5a1d747208efd0c0e1eec69c90d704163eb4807866d0a2a008c10188850dce435c2ce820b1f5a19b428a802310fe21ec025826f280a2e7c9ae8ba0a80b200c2179258a6bb306c919892a80970afc7d680d310fe1b8c2ce842b11524d741e18387059a0aac0258b9ea80721fc9fd540190fe22149fd5259857e49629ffc24104860b0c1c35221a4424a6a86ac06521a94ff6049850f1de94fee5cc8b9f27f31dcc5cd512f885e44ba84bcb07212e2c129fbc1fd047d4fd62b0846b1e614fce03785050116054a819c1f920654fc621592f2a5574f4c319801f25554d1e216814f1fe93206676884f17410e4e1c98c5c80974ca44fe8d0913ea24c460d823f048a078c0258b5f06162d2c58280ff025d2b5656a8c812075149e82293468a47149c2918704a7df2e2c97a8b58a7db1c145f853eb81de082a9f4cec50df94f9e9269106a51720dc9454e518b3a19bc94d8e510f9e0b1440b53e58e5e3bf20dac725036946c68d883a8a7bb3c2424f87b50a6a4f729f1d38b0ef21dec39787c919f62caa6d1cda3106e40829f0d38b17354f7e1408816a7bb0a8c40b53db83f609029ecc77917354f5e10087df0ec14f4e442887f27a62e7a9e6d19d279a0c829e4c42927914f5616281fb048d364e2b78d92a7a722149e8cb9b279f1de45c753cd83f60e2a9c0c1511a424e043378559102e0a0414585eea7972ffc6af8bf4a3bb306c8ee8840a7930ca441b82e922223fd44018801029e368a8eec9f519da4f245cd91dd17621dd45fb53c9a716300a9e0c59d27814f1e3bc8b46a7171dcc9c553c18cd23eb410553bf84424ca29d7c885173d4e7641b9288a7231dcc993537da6fa4e365fa938b8ef22eb29bec7730efe2eba9b9cbb318024dbe3ba8bf8a6cb4ee45cd535d8dce05240bd866d0f224a1428a5359858a091c1478816a68f0bbc00d826322da0efa99dc77317f54cce45f877913d94cb60a68f30a65343ec420532593ea4c6e6769301a3b62e8297bc42b265a0232976cc0717f21ef460652e78efe1e0459552e592524c6c5bb52d5a17e1454798806f1d5d4ade171919d07c60a0c1e252ab8b3a008417881512676046462f85c701a14866216814f24314a662ce92ed0b9a1c4493f92cca51710bc43b4d5b8b3a356a944c2eb18dd21ce37386e910e54a1637386e900394a0e00c801d008549d639790a8a4e73c24336526b8c8232da933cf090f6a3c2456087b8a2ab0e0496f5039829e10b43748091012640e492785a905c619a42388ed322a9311e4fb8c472531498e95587a298ab3154623525f8122022c178924e9b3f367c431524fa6ca0f1a47bcbd916b62dd447b8b20a49b09843e787b29a4305446908c5e88e3311c23889f780de27da925c25d078934869998d20a4831e6c9558864a433045c0e081ac98e3007400d8af48faf2d441678b6a823f1a748728c550d3e30ec130811e87d731c441583eb0fae142442e924b0cd531c641692b918e21f6442e51c98cde05441dc90cf105902268d68088a3774d745d740898d9602228d6c37b1c4146562b084e6a323014c278517d8e461e728b3c5050a8145863c885ef05de023289cca19117644e28acc73923ad451e3988733011944e65c98b5f161628e62c38a38a19f1cc4399808e9a770bc469d50ab81e230da84ec96910a137366e68c029fe33fc49428668a0b3208c81f8668a0474efc5b64ff7912a040a7f8cc5f04c60964945808c9f831cbc13090050f6d0226174883306f6363c044834e9f7702643344f7d9dfa1d64299807287370b3c1cd4f4f9c1e053c96692450115383e04880931ef9040e43f81029bbf03c41924db781be0c32579d3591781298e5318aaf15e63132649ca5b154e2bac6264af58092011430244c996b22dcc1678b5916e62c7c188c35b1b7d040e44b803481e70afc1108244806b03cc01a86b70206168c2648af5192636dc1888b9b1062377c1ab91590c76383c07a860109462e8c7148a1913862e7467f8b5f1dcb08445944e5d9b7638a26efcdc322b136de99a8b9a862320c42d1872f0f924e74416875b0c760c444244c9395ea) (ReplayFast.packedGroup 6 0x21cc6c64c81802e2e4261ec77310821dec1ab8c80872722141c948739fc2311c3834393802e3fdc3718b930dc6005c1c98105182a1adc43d8873172230f410d835717361dcc3bd8c8197322ca415f81ff277e08fa61ec9f513e627f468d8af900ba26bc5cd8fe125822e742578cb919ee01042c382950e4626645cb8c3d0d061c1c71d8d8d188f061c08d8afc987b02dc14a8b8b05ba359407e8b1e90e7005c43d86e30726041460a8b910b0e21cc39cc9f513e633b45cd873917da2e1c5aa8a2b18111ce639193ef0e72306e341923495631c8c5bb92f516891ce65a792f517010e4e5cf86e307262e4a293c773179d0e4e00b887b07261b8c60a88030e722ac42938c1b1dae311c9944c1b982e27d46769205277248449e54c1797821dcc5df452795621ba437391471c824f1429393c28e73005c3718c1517221ce4439cdd904360d5c60d883710e51ce600b86b70dc630545c885870726131c14a89f513e627f465c805d135e3ccc7f08fc725822e5c65086831ff21c1438385230a8a15d40c38c3c8727005c37183930e712e9e5f5877917550e4e5cf86e3174e305c1c982e308560e3c00b887b05e61b8c60a86e70d6e4df4640821b06ae410c6c48d3b077e0f1c8a3808d208a197c6a987dd0922459a6c4cc15055635b49944c818b0e27d44f989fd1a3632e4676805d135e33dc38e91eb25821a0c7fc8e3b10a6213c29190dc982f005c60b43938dc6005c1c98739a7a204121c9cb9f0dc61b9c5d38739002e1b8c60b8c1510060e4c6ec821b188e306a1c9c6e70726362400b887b0d6e1b8c60b8c1513ea27cc02e8c810e39362639c9146974f2f443bc8ba699031b8c35b8587196a47aa1c9d373002e21ec35b86e3182e200c1c988371b5e3b5c623c2e9044240321c9cc1523ba306c94b923724220e4c6cc9254982f393c5e24af993e601747998b929563200c21581511a76344c15190450afe205c032853320b91ce6010801702a20bc443d8c470f211c765f58bbd175649545e640179106005a272cba126624ca21c9c71d1081033644280cc84af1dcc5c14017910a005a111c81305461eca00bc017019b21fc5cf4017a7a6005c24c9364802f21fc00b857327f5012e0988abe802f221400b804b27a61674066869b21ae1a5c11184990916172c12b8393106e0b848de90d526e213948ff88010e7242fc8b2914089cb20dc9e9859d251621dc40b91a10af236221c9c04b019a4f4c111887f10f612643388ab084af21fc171904527924f32111c0cd21ae1a6c00b82231a723852111c22327a6005c066869721ae1a6c025859d04ae20dc8de8393100620046c4880d09ca469c03444e589ce13ac2e3805303f646ca1c9c8370d2e1a6c9e9859d251621dc2188d891b5e1a6c2ce93490af21a5c86b8ef502a64ddc9fa84e503ea13ac2e391b300a5095e43f887b019a19c457c4223a7a6005c066869721ae012c43f887b05c641149e4934727e2095c052880105c641149f880a50af2088c8ce90d50512205a111ca810ce2171c2788053058a205c3dd935d190227d2066c87f27a6088c2ce801727a6012c334866710fe21ec957928d0b9a12943038099182e200c40080cd265e0e4c7be87330e624fcc96d439389e60e4c41b82e1237a0d5423981db0e71305e00b859d0b9a181c9e984a5251a012c33384f310fe21ec60b932f10ee208441b8f7d0725305e00b93d3094a4a34957859d009619a4333814f28063df486787330e62451c034928327364b6a00bc88510fe4f4c00b822389324fea066c14f0149005e44280170446012c9e9859d019a1a6c86b8697182e34e46648efd0ec21cc4144937721362004886c579102d426e9968d88982f033434b869b0ce2005c111804b10f64f4c43f859d182e20dc88688771002362484d91a78c6636728cad03f13ea33b48ed9204a21b005c0668671182e1a5c34d822310fe21ec02593d30b3a10c46c4933d21372a049928b9f207f2e6c023909a982f21ec43f8af980962ac612b93ea870f4fd433740478ee6358c58b40178096005c4428046802f21fc9e9859d26724f043b08d2d21ae1a5c0fe81f70e624e0400b40478446012c066869b21ae4f2412b8387008e200490c80a4808f21fc9e9804b019a435c9e483870d2e088c43d8ab1008d0e1e43d93d30b3a4aac57c4047870e435c34d859d014a2a243888579058a4d6440b84dd1eaa0a3c143856d047e198c92d92f9008d2be6690815109ca19ba558c14f085a40fc43b44e58af24652111c87f10f6012c4018885019a19c434d90d704464a2c12b8a81263634e43b081e303fa469c789923525ca282a12bd3d3106a18cc57c4223819a435c15e869b00962214401887f27a621ec215911110ee20844128efd27e201944ef8817070e4a6427282471dae2e7a066d3c10097221443f93d30096088c06682570ce21264371887b27d5095e9e9849904ad1c7660b877326090e5e26a8816819b012c9e98223228a1264066422380960e5c11182e7255e03ac86b90d51c29088e43f86e300960e5c54086e70dd200644018021003e1adc43d82230ce21a6c86b92f71a720af43b0881703fa15bc38e88851562376675c8840956327d44fe8ced135e48d49f64223a7a6200c010801f0b3a088c10580e923de34e428a876100e215fc8868202872f012c371859d072e)))) (q (q (ReplayFast.packedGroup 6 0x15a4721841d27c110ce2028393002e023c62f8ed304da49ec62a85ee829b430c2198e42823f041441a85a3080a0e4c1a2811f029a10c450a414d910a047c0a6872f0726101408285a3106a0d1443d8ec5142a467c0d381a3194e17fc334913b0c0e19c42724361a46a2e8212bd313161e187c58a414d910a047c3fd887b020a168c1c98405106a0d1408f8ec51736095c08288350726168c2028345023e21ec50a81a70bfe181c76290fb002e4ca44fe8d09230a068c334867113ea33b433785090d6a05f44d7815b19022e6c7698b9725d205340e18ced151e2e845cc9395191a1c6c4cc87c50f8635fa0a6c1a3034e46a48cf85a3215a1ecc8df87bb263e2e8208fc393080a04142d18835068a0d84721880b023e044465385ff09920fac25c84d71e6244d43b0814d26da0d52264c105072610142d18835068a047c0888ca70bfe005c32484b91e6205340248a591dad047e0828393080a168c41a834506c2390c406880b110a047c43d801715f22e445cd86f32182323c2fd91ff03424b5432493290cd211cc27589f50ce2014c676893127721d8467d81e3246a1322379c0170726041420285a3106a0d141b0887b1c86221408f8af91722202c9b2887509724b5479885ff029a135c024876126521bcc0f989f51e2633b49c94875a6ca0fae0518d270eb10d862d181a703460e1c6534345803231c208fc105106a168c2028393002e348443d888518e2053c81c80231e61041600b811f020a047c1b08017182a10141c9887b07d620142878875006e0d142119337158a209c2d5910311ae1eec599884113ea33b479e920496670d5c8094ac58a1e201400b93fd187219bc76981471d2a42ba558ca7513f32b1411f48758a1e2084411933f0f724ff400f826a87d722141f54873827a07141d443eb872610141b08345106e4d5c50a4345910a0d84439801710f630545c9801717221cbc5d08d89172d047e1b084050726005c1a2811f27d220142878c7b22ea45dc3378ed302920544039887513f1047e55883eb0dfa383c216811f18cd21d639a8c58868b0d841c983451942208441188751666143c8e187b899430d841c98b33100a143c63d9175254a19bc41481511be92cce1a2841d245d0d161b08b331042208c4128345100a235c61c806518b24afa1a2cb3310f60e4c1b08017080a1fec7a78a03104a208c4108e3f04c244141a28c590d692cce1c98361142b1fec43b43eb900a285208fc14f248a047c04587ab1a75047e08f83ea9563208c41292b910da3a4a50ac50f18f645d48bb92b910ae280613087b492731dec597473986c62c621b0c88506c117761ae8cf688e304f41d44361973e2e4c6508471072632041b0801710f610142c387391402024c49c8b9b0ee61dec5cc8b29002e17740ff8ed32192489249cc5871271280660a884106ae20dc9b2893905c2410c500834d1d4a0d3a500c837086244b400c8e2a92732e6c5009235140a2ac45ce47399902161c6508471072621ec1b08017182a27d439c8ced1736431c50a8093127219c434185dd0ef62cca49cc01719da431c1708cb9106e10141c990271b22214c4278b971002034c23b83c90f7632d443b934d12720c8441390cf06863b4c06882cb028e205c2bb86b4942b005c67690c7080a0e4c5cb8cb5104e1cc43998f31142a053498e49399272209c86786690cce051c2808d391c2a01ca49cd1bd0eba07e48ba45dd85c20dcc868934d104e1772238c3610652005c43d84050726444421482e91002368c81c814f1bb20f1c23883e503a2075c0ef8c7f1ada1ba61b98ed686c3005c43d86e9173a2e4c60a8b910b0e4d945cd8ba10e462e5c5af8b770d0624e416b87bb26964dfc9cf836108ee37ce0ff87608dd31ba45c94dd9829e10b41e046e98dd22d7a6c4ccb513ea4ca2374c017182a21ec640838f17362e5c5d08b9d0e461a0c87d8ad31486086c9a589f5059e32e46768853109e40943744d53850609b267bc2cf2061319e0a7842d10ee208c82c869d0cd1101600b8ff7080924e65d08b5f05ae3c9c5c94405910a10145cf480396f6187c5c044059006201c20288851726390c9de9364900724e420280950726319c57c8803110a4a2c99489390726200c00b840510f6319c72182a7110a2e445cd89f519da0ac49b28ba1272a1eec40b877b172e2ca4341923503fe1d8412084e11879319e4428b92987b20d400b864926c12be641a85a3002e181c92b8df30bfe12e496a4939880a10ac40188851c862e4a202d3af0bb2005c43d8c150726101443989390b0e200c442928b17362e845cb8af9265227d465c8c3d1ff2311e3e4872f18cd30f65ce908916bd2be64428b76927322145c845dda2c619a2202c01710f602541c985dd0856200c43b8821104621cc49c8af90eb231d429d840495f334e43ee814920b124e604a8ff10cce052463a8f7c90e722149b246e98f7e4372373cc7f03fa01ca1c9c6e90dce0e4c44280a48727005c7fb83928dc71a0c2c389f513e627f468d8cb900ba26bc71d8d8d1e663f847e387050e0e151462341018b0e27d44f9899900ba1c9c79981011fc10e4e44280170dc630541c985dd052a1adc082887b19022e5c5c98b7717422e6c2c388730ee630f45a289390d8121ce5d08b970d062a3c5c989f513e627f468d8af9197201744d78e3b095e) (q (ReplayFast.packedGroup 6 0x7400d80190c96337437a8403244e408402489e6852f3d8457e870680933a9437e84a1108227cc02e89f51972006c00e801900921b2c7fe8297144600942fe863326652a1644d8f851d4a1bf4250801b003a006402480430d96021c00b8a8515ca40841648245048222fc1ab837d03c61de43b98d2f13ce27b49938c53197a288c24c84ed1c8618cc4f9802500ba0a5a65ec6730b1232f2770c01d003600640218087048a09041ab837d06ee078c697902113ce0b3c6df4ec5948a1b2477d4ea9926a3ff2752c8970149394643a8d0c8943181c00d801d0032012402188bf09421bf43b987791ca11286303801b003a006402480430d963a944f68ea909423b144188c949d8b3a944f686070036007400c8049008613bc2c08f85004a18544f34ea99d4a27b4303801b003a0064024804309de16047c284ed0d96126443f8ff714461bd430485fd00493a964f388950c563e12728d32713da13b427784990b02288c30f8f849c87210405289c986ae007400d80190086021c45f877b19ae272271eccb3276938ae3f688be9c4b1644394899895eb007400d801910ce21a466e86b7004a26d441c85a315e938562b384bb1f9d37f62fd86010dca1b8453486cb07ea1e426fdc5d30a76386a6facd1b265137665e48683182136be17090d09b470f2451a4d89903a0da41844d7f8c5a1624339884120ce16e269dd0e10ba12b162cf84930baa01943af4a5986fa4b7a3a0c0170cb322145ca40e395c6005c57f40b199da32e42c48a35109e16dc13f81670a522324458806311ce25744ed86590162038c17d8a59158a2662058c00d01621d0232cccb90b1216dc2948997090211e43e38a5901c602c405789990f26196252cccb90b6e14a47c58a59113d348635f86b916ea005c5b34cf78b36386c2e9849b0d61237e31f88de99e3323400b8aec996b01b43584bcb979a2f5c33a8bca995b2f342c38bbc994f3db400b898a93df100c1df8c8e9317262c4f78bb8991f49bc5bb4c8d9bfa3042576cbdd17ca1ef45f04a9195222f2a4c5c9ef131524b65d08679172117de9378eb2806700cc5bb43839fea37ec1e04113909e214c290816121b903be07786b7117a03d408992350ce2386c0698c8d195a329a089cc8f141503be31a859b196a034c2e886710bdd02fe31a859b106202fc2e885d30a76127c010846315da044c0d485fa817f18d42cd83830d6e43fc45e80bf0e2203bc231806f093d0e0e31a883110920e0c4448ba10bee24a4505892d135e249c61f8cb1126218d4418884907062e8c7d68635106221241c183570b362d145af92e116be103c5cc8f83151e290c5858b5f171e2e5c16780310c56348481688528bef222431a883110920d5c1c180d319ee3eb45d18b4515a62a3c5218ba116162d7c5cc8b97059e304c18583091cfe09ec6908d3b135a26ac4d48ced1962213c433886324861f0c3a184030fd623344be85f71d7a2e522fbc59b1cce33c472892cf0bee38f269dc635106221241c18b8f0c5622245d08a43151e2b4c7748707119206c469d840f205934862cd8d209a7718d441888490706290c54783570b36219c50c8db9067603d407b88bd0c02227c2b3844f097d34863388675205e49cc5ca4cf7974632d67148a1912522e84653cf4d168a0c241e78b7698b3316485d4ca1886e2dda647cdb9191b45ac5af4c8185de492a638d20100e5319e31a859b10623fac45e4c59812606a469390fe98ab166c41885d30e2202fc01088bd245a1802622c0ff0c2a062a61ec20100e530e62e9859b08d919de33b9230982b11442584b3399fa2f945f88673178d2be636d9112958b1c7c39487c694b33e0416987c70e56266250ac1a90de11bde414882b08e9149e2938bd08de31bc400b86f693df16242c38bca92d30fb4770807291af02c40b38c4490eb19048664871a1ee49d2379c2e30642411c076828f00e517be7148969246914062d78ff6852f163c14b44e5971200cc5ab44c990de21c40d64433972618345c8440584021d6a1c9c24922f90d1e0fe8c7e82a71efc3e088cc829b007400c801b13dd047e594836b1615005e4418016820b20843ad4037849e0e9200bc0171fee00dc9d740ad829e3cc201bc105106a168c1c9811f10f600dc8618e43015a05340a98ca7223e0d1a11cc7df102d054e1c990c31c86108c2d18093106a101400b84bb0ac212f42ad8ef50cce19bc85f91a31da634940a38d39102e1d84165823904660d420a6c0370726041408f90c31c8602b4211887b0b462b1400b8093106a1014754814d194e17ec860912b0686181c2808559187a13ac02981530cd219c476990c90d6a1fa40be881704760c9c8ca415380a6458c71281532006205c11d8327207e27d467690c7174105368618e430b462b1404988350ac236bc77a40ad8726041408f8037110a053201bc11f072600dc4009110806f047c01b9337006e132408285a3106a047c049839310f602b4082803710f6047c21988011c8510ce41a85a307264724570850b0865132643d811f020a168c2028393002e12ec2b48561097a156c72186670cde10747698d25029210cc69c8761102e07cc1654037823e041441a84c9100a143c678803718f605240a883bb011e3a5462440ad883a4b3405644c9820a168c41a84c9194e047c04992ef0225132608f81050976) (ReplayFast.packedGroup 6 0x17342e89145092a1aba690cbeb1ef62fca5b2cff116bd1c465b48d2116c916ae2ce85ab0cde460438845ab8b560084049932c87f705ec146831d07f540861e2879104d9404e15882289e632e447988b96900f2014403801a9c3b169401180211062370c31d84b906f617ec30081a91c39403639991369fff034c9a6498993123ff27f8d38916893cde9d183811e6d3fae35d8e5a9fc347a45e4410b8126024440440d181a2022a022c10b00893dae1c083209aef09041c24035802e00d25b1cb7b17722d8c8af8d76888f111c40b4b239ed62c8a7c2c2e51f093b065a58ec10d7e005c5ad4fd1a06a195263ec0230e6631f27e7c1ab0de10b9e17282e70115039e073808a8fcf1f9c2024fc78ad61bc27d9c6bb20c93e1617182e72166119404541dda2c21e440ee82f185e2022a7becc0f1c2b225c5d14d598c8249d257ac72f0eb21d6c9cc8a651eba15943d94ab98ffa1ffc00d44a181261282271c2e307890dfe607828f8ee630120c6c82702df1ecc2b287b68147028c1bf883105c602541338791077e109415a8a6902de0c9419084e31cce20b40c68205051e1cd431a80711d623fdc28944e3904e16942d1842b8f661ee42998512831b02541718e67105a1804102828f0e6a138c03885131d6105be171879104ce0efc2128a690856024441880c102de03c40c6859b0c6a2ad445e86d51cce2ae2051c2e301460c7c190907d077e0f140d18d590035028e1bf883105c60dd470a907d04d20c942d3882d0e6a022c90980c107823df400d81ab01462bd27bec831012610ec37588470bfd385641883bf078a3c740d18a6900361bac40288470bfe17f441385610f71356641880c102de03c40aa859b0c6a1b849b390bc86ff20c41718d5907b60dfc83e8321077e31c41e284170832006c060816f01e229a40aa859b0c6a385430045a78b4e16940454f6d86ee23ea7a7c827208a0c642e8853b0ba528962128a248873024c04a84389e6f370c02a4f319ad22c2a78ec3c5077e068c21d4f17993a417a62bcb93168a2d7c62b8b0a8ddb1bb400d4efb859e340a77ac6bb1bc93ba634d8ff681d303a40454c5f87c20efa188c2cf06210ffe1ff8c5f011533ce67990629dc320cc1708375002a02440d382251e6d3b7e8dc81bc872b0e542dc4ec584d24be2730c7f708162192721c6751fa23992715c7251e39384e2d0859f0116209c6914de18916139a30bc61717aa2c7430c8bb29b071d6c3ac8201093601ca352c0ed0d4a174212bc25723c50a3e14782049a5f20ac7ff4625a2522c745e286251765336e4278c1099af28c433c8d82997b209418f4c7188360efa62ec41b0035314e6078bd51d8a2f8a2d4c5ab0b52022a046caa101192bd60d58e12811b4664420408b81160232480c901036d023e1be8ea107da31c2046c08f011a006a572c5d70baa166c3234143828619b2543cc0d1b3e303a542c61b1bc1288e6618dd0941318f47cf4a039722189c58549ed8ef62ca24f3ccdb1df127267d98b28937b162477f49b7947a327452249b583ce002c609830702ce3b7a4d2cba3002e2e524d1c7930ca5254e86b931691db00f401f9075150d22fe43182a110cd1c4e30987068dff394424c903d09e21c4c4d185d7104e26f237ec61b108110c6218801a8b8738d42e18e608a7b14f42e644a1812a10ea051c5ff0c76028a1a2c5cd0ba214f4357418d85c605543c8843b1a25053617183e721d64142052ccb112aa0632043c7c107aa2142024c68b00871efc427401b803622fa01cc5230b6d009620b8a0906a900766688c1c803700644768ea50ef61bf200cc0a50032007400d802506fa010c0438cd6804b3a9437e89c91a5e226c7c28ea50dfa2a1489184a1003a006c00c89a512a600e442089f513e633b44988cb1187e01244da8ae520420b3c4f380fb15ea26dc01283dd07c2439c1e48a030a320c1c1cd88511d16288c3dd827d11920d140a687f310ca218c20786c311a90d1686b859d0a12441c33686b7076a218c3f587b4804b007400c801b150a448c69780491d4a1bf4250884113e632c4572902113ce2bd44db89b50dfe27b40a68ea50dfa2a1489184a1108227cc65889f512622194542912310c6100c542912311363e1400e801b00321adc35f80250b460d1441283bf04c20b248838ee1144527b669789e70dfe007400c801b11363e14542912300923a9437e84a1108227cc6588ae520422bd44db89b50086021c3c5886510c6100c35b86bf004a168c1a28825077e09b414193fe8dff2a1489186ff1c56053237fc89b1f0a3a9437e8a852246128442089f3187e32c45729021059e3a1400e80190036012457a89b713ea33b44da80fb1262346c4d2804312a600e40438c53080621841648891117e280c3fa82411dc23a2c46a81e314460c1c1ea88c91e2e14643b989ed257e4c9c41486fe98a71fac75286fd094221044f98c3f18ba00942d1833b01ee0ce407d8cb1003a006c00c89a512a600e44338d170d6e0d1445f882108f6436c9f38a2295eb3a9437e84a1108227cc61f82cf01f632c44fa89411262007400d8019134a00e461a8ef9081235c47598e851a2e30ac683891f117e12a452682130756321413b825295cb226c7c28a852246007400d8019244e100c57a46cb98762172024c89b1f0a3a9437e8a852246128442089f31962))) (q (ReplayFast.packedGroup 6 0x2a84095829d053233fc7a487a282d735cc2ef84b08257281c8cb88d50d12405a023d1a30ee6226c0468ed7006e46048d1883906ee05ac42080471e5204ac210911d222e3952095cf2922ea468c3b98bf70f822bac76b82c90ef600dc8c0888510963234263889b231632ac50387bb012602542a18579102e15ac2b2909917863b3c0de8237036603741988935087a28c481c85b90b7e2bb47ab8585118e469c07a812a8663468c4258a0b14323eac52683c90806269a11bc89b23461dcc7678bc317ee1f045758aa7110a212c64684c7231632ac50381531192256c1988127036223543358a0b143208da335c935207216fc7ab84868663131c5038cab23461dcc5fb87c115d6312c4bb85751192226c767888526b62a9c4258c8d231634cc38686c5135626a446a8ced196208de7d58e6121b906f60d78c9b1bda06f4335815b15da312c8348fb282d7468c3b9889b1541030e1988998806f226c4258885191a46548c58613098e468c6558a071dae1dcc1648bf715d64d6c3e08e5b0bc6286450e83571a3626bc0468037079221340b58d110e26312c0d78977089a15d42a18420806f212c44d8ed723461dcc4428c8d231646545fb8e5b1432346c0468a1719da0b242ec87bb10a63eac338867515da167401b881702163f1c06188090aca19ac04c823681873eec56c40379956468c3b98bf70f82281c575889b231622144258c8d232a396c50b8ced10a61a2462588c90cea2bb476b8a191a36023450e89af128222ec55386130ade15e42bf870b035e2034061842124ba03d487385e70bd6330440e8d81095e3d0c01b41878d7219d44fa89f313fa33b402e89af10a609fc0c343998dd61bb20c3c9970c26163c2f3816b0e264ba44cc8655030e02dc46483992265358e33f8e8899e305440684cd1829e30da660cb870f7a2e0a503c7c30f7e2fda367c5670ac2199a2f1c613140d157e37e8cb31f3510fe04791a502fa1ad211bc37721f245d48c5884b002e323456c80c30fd620242a1856b0aca1b3c8c08615232a361450c8a1d1a3626bc76e82371066199c97686712332358c4208d9f1a223ca42f1827f02d614947e2423781861fac4258017191a462c1bb90f915b21b3c8c08d851432346c8ba86151012157c2b4889725da46646b191771e520b846688cc1087e0c7c11b84ef19e2023c3224cf189de13ac24a86448d9f20e48d340c395b20ddc164801710961eec44b92ed102e226c87c80c3107246a4675860500aa156c25f82470b06447401190b88187462c8ba862d0ade212c6468ad906ee46048cc919522ee15fc2bc84210036060c3678d631e520b841f6808f134e030c8dc80728d9f18b44258c8d13e627f468d8cb100ba26bc71d88bf0e0a33c429587bd232e1b3c5ff51a98dca1b8400d51a7802e20242b486e10c09468e5fa87bd17fd02c633c80b0a33f1e3c3294cf197ee1efc3e08aeb14b6212c71d8063119225e48cf85750a8a152489f8cf0a33f2bac5538bf710961c14385867503622bb400b8c8d00d636128ccc4c70efe4e328c5d18b17d1465e8cb8bf70f8a298a8cbc7c10f7a324a8cac5d90d7e452c8c5c7bd17d937ae3688deaa3032f4c3de8bce97872f0c3de8bbea2ef2ec43de8bac8843107c210801aa23b0b8488e4f299e522d428bacb1b0f7a2c5a8b5c6bb1445459e8b381a1003d459e06381a102a93bae4108eeaa2cb14ec24f516186ba0b3c018474584ca043a2dac7450b69457e70990a8a28f069c08a5141957a022a89bc10f18cd26fe72d8a191176270c2f589bf19fd44d66d7934d208644b6398808aa25719d46d0512998ce174a6d0c6b91b422982077c6351062222465b889716ca03ba891c2e706490fe61fc81f902b132a610d89f519da1a2c6548529109d444e3629105804e1c1a054c6c5015102c665c80b11461440e5c190f78ee62e120c8c191032e462a875c633215104fe022813f01a143560ac882c820318340804dfd8b4637f2611c5d91845235e01588d6a19f1ffc9ee50c981d647c24a9c59d12a5403641e845c8bef0ca42fb42a980464032012c3290049088e1548222a18f052c92f50c38c4249c2860c5a723f53e5e2d491969a8f169c6a34a258b364cf22d0c2e914490bb62cf8f9682b3167c17640eb85d60562045c0eb011505160a2808a827f04fc045414b8296022a087c10f011505460a8808a819f033c04540c5818a022a176c5a101150306060808a82b30bb404540cb8196022a055c0ab01150086010815882ab00840aa41178042045a00fc01f02a9045600f8114a17f2cdc3c28baea15f24b45ca50ad83e608fa84dc2f111d1358633a8ba09ab32c2c6228b9282ef384c6ac416d82ee05b476242b784ce0ada632cc65022d308e611921d0bce358407f8b0ca1132c2c594835f16bd29f653e8ab50115419e3418d68a0cb2fac5528b18a0c747848e24a9590722a5483c808a828f051c045505da086039c19050598b3a14442498952a0a320cc94450478b0e1834682503f802e1e4476291ca995318342c38ca904350bc617782f095f318dc57c414d82fa38d434c80eb0506053281cc81d0c3e16e2061c06d00e20df40fd80c312d1409e410882906a2076c00a46e38c2627cc3718cb1117d05ae0b2816b0e253bd633a8ef49b7736ec62d4ff180fa01fc3fc432d865a0c1a7bdc59d21ae) (q (ReplayFast.packedGroup 6 0x9ac6ffc897172909ae6769083006e0f3c42986710f76466449882d1071e167492991a7061a034c2ea8e1b0ba2190424f8f09219e477c0378071207e42d427a856b1bfe09ac93351a799da420c3dd83cf10a619c492991990b3a3e0c3c5852b1d163244783894105a200b40f3874311a222c449188ff244604d433486b7234e19ac4198fbd015604f403e840d04a64a8a8d3c4091d964a8c05e91a6a3670d6c9d88dd0a34f3f7c8d1c07d02793f163978fc4a3333fdc6769199172a22644258b331bad46668cc919b912e2e428cccced079e28d2735c8490ba20d5c7354f0795a63c1c7e9c89715ed3c1e02d805700ee01e402c80751e0e324c7cec07900ee01d402d805700b21dcc7954f079f3a2b6c03c807700ea016c02b8059126233b41e782d1071e3c1c571859d2106214c3dd86712332175424c8fd315ad4666069830d03c61d6c3b0872f22f1465e56b919580f201dc03a805b00ae01647e9c7791e553c1e67683cf19222b9c783858f15be3e7456d893119da0f3c8ca80d31fa63f228cacd89157d3c1e676908305a2266438c87bb1e0e3f761b48abe9e0f24c47838c8a9f3b33b46eb85af0cf22b8c7ce8ff715ed3e761e782d120522afa706c7431fb935c624c863d0ba6175c41386711c1a1d7a22bc365079e26146b88f9d0ef62aaa22ac45508ad462e86b927f1fea29a445e5181891645de83985d2a2eb01549ea515b956a022a8abc15107892cfe3bd8b3e868f435c34d8346a2ab0bc41e251338b9617141914f978b523e5c7a0866ca25b0da459042fb85f640e287cc82b1b36169a85cc8391929424e170915a89d3056431984a50ba62a64029808b00e612e4274505f99da37727ddc72f1f761d6a81fc4f50de2199a80bc0ed189d1c86390900185ba25ea0a1c5a902fe05ec0a1851101a13fb6348814f0db2355a7e6c0230e6e37827e3c28d02f601ca7e2c0eb23a93eee0f981fd00e6051c94d46cf90720ddc56c834f2352108436786049f6716a40a8866d260e2b127d5cfcd10c538c624b84f094eb29d404a8f5c8c1338c430484770e0a4e3c7994f4f8e5e3dc43e893990eb23d7424b848d012a29d46f04f2985d230e42788fad0af20e0c2d0842700353b76178882c89d314dc2744e638926426a576c59b0c6a20c487f860103522bb2706c7bb10a9358641991d705d22ad40ac82691bc206346b04dfd8346007a628c2e314fa09a46288ec49bc31ecc3db85650a2535864fb8ccb877e109c212801a81fb03f407c8c2c98c3022c190412b8b3618d470d812b0ba530662c489d28c7335845ca43ff90660ba44ec859d1066475c7de83ff02a2168433690070036466c70645a58c72169441890010c021b7c9b14ac5958a1e44334866d0ac6006a562c14f18c1087604a821d22dd26961ea8f151fd9250e41585cc8c33186482f45f79f5a0e0a019cb450e661cc441385cd0ba62a6406980c116ca17dc3b088290f76019429f8c4f00e62e8414383c5006517de41085f7173e1cc439988270ba62d9406085cd0ce22a645a2872f1052078c424838503fa38d45d0840112ce408491c45f79736209c5af883d0bee2d1460c82cf0ef61de45948b8f09323e7c2e98a9901a634e4585876103c607f418586a112622e5c4fa8aa48bef34cc6654323864608044a185d30642124c173432386462b1419345e18d721afc4d2433f81ca002c9d940a39fee19040518d4916bd028e7fb86411736005c5d1859d0652178450c8db913860cfc5c9883124d6422459482110bee48e4171882d10923d3c6fe84a319fe2e7493a80a28bc3005c5d18de11fed0cfe00b8ba31fee2e6c6dc88bb067e4dd45cb86bf1e523b7486b8b0b01fe18547468d970bc249ac1c081fb22aa32f45bb828b1cc6422a2f0c3291652422410885e0867f22ec1948b9b002e2e8c7fb833f0ce2172c3488699172e2e8435f8f290932122c5cc82e71bc2285c676885307923dac8d54f2997362e3c7a48b0a867f2e6c00b8ba31fee0cfc35f8d9d912a2e5a19fc8bb1e5236e4194859d002e2e8c58580ff1e922e3c24a8641091601cc2e882e701160cfc0fa8b771b3a3fa4845831f21120824145823e9e9312ac30c8e8c9e53167400b8ba301da1a6c2e888df0c0e19045cb8b0b26d62e3a19fc2e30652167400b8f29208a0cfc0a4903f07810cfe1718329208a01cc8ab825d16162ca484489ef01fe0cfa794c49509364e1276ec59d0b9a181c3208b0b1d1a3a262558b8e9bc316747c38e2910ce351420192c90a121f3434b866d24a605426cec3571fd22c2a665cb9f1736209c2e98499279d2b164148ac505cd0fde71a83f7199534ce399912c99971aa471a8c4f0402332c192882905ce3446249875e999738d410086a9189e172c3af935122593306665830e995719d49404c8d8eba1d8439987311a721f7c1ef814520412f0e8398c2921812bb685d9363093e174a503c17b078525de33f88cc918f033c6c3480d9626037c5dd46ed9416286474187f28cd7225c5af45dfa1262fda21ed2b519fd0cc625c8de0846f1b6c84c41bd90721b7c6ce412b8a76416a01bc037248502fe31a837518a9011e68a80be806f212c01b889725d900de8d1938b1136462c8d18dad1096131c4428c8d006e1dcc5fb8aa715d64d6c02389f513f627cc4fe89cf138a32c44d789871cb6293435d86c522ea) (ReplayFast.packedGroup 6 0xb445de8b0f067e3a2c1b48985154a054c45889f3122223fc1d0ccb103de3a0443941eb8c96006467683cf1136214c84180af197200dc3c581eb1d9e1d3419f83678d0626cc58a433f92620f3c5878369130a06420f5cced1136420c01b878b0c960064026822d079e214c29580af04fa00b4783894112620b442d781eb160e0c241e688b111a2380c473892313320cfc059819083d716742d78ced1136420c3dd83cf10a619c401b92530f160064026864b059214ac057827d005a078c78382d106ee03ac11f821f0156064453d8b15162e3a2c0f38743119a229c4cc85911622043c367419199da420c1e788530a5602bc13e802d1e0e250449882d106d239fc45888d11242406c47f8923154a079c91189f3027a32c4740401999da09ac425889b21060f3c429852b0ce202bc13e87bb005a078c8e18f0712820b4458e8ead17de192c5158e8b178a234449181eb1676380c164899903222dc41bb8247047e015410f870317f24bb40f38d7924a6488c0558018832302bc0168ced21060f3c429852b04fa3c1c45888ff04d62504179838f190a02f409e84a9032246ca0f5c2f3045a307209bc3cd05a23c1c057802d19da0f3c42990830a56380c4cc827d11a2248c37d894112620c242d8892106da19440038a97026e488a0b4c0af19da420c13e83cf10a614ac0168f07128224c416881eb201a0d9c6a78309079a406c1d385b102d10db60578ced210609f41e788530a5600b478383a112ed0726063860482d31944490412984b6006a057c93105a20f3c186802b1b823c1c4a08ced2106214c295816902521cec0e4836d1162406c47f88e708ba0da44cc8795074a0ea40c780af0e5604f222ec2d104d607247838ced079e214c841852b12620c3401581290e7605a41b691b920350e9e676908304d62504168899908ba1e54951436d92620b441e78ced10a60db46db8683074d0db649882d1079e0c344a08ced210609e41d480af1e8e063c42981691b820db41b480e511c223e409e8c91074f2c5444d8b0a86db24c416883cf061a2504676908304f20ea40578f4710a605a46e091c304d6303c5e28409074e0394471893b08ba0db21d3cced21061eec094826b0f82301c3978d2d05a225047a391c3181e2e7c2048b71081624c41e7830d04f20ea40578135031e07240698dc106ae3c1c1b280551676466433f81f30eb203cc600849313321c9c39280eb185a03442a181cb808a006a0e4c12912620b441e7830d19da214c0b48671210614ac3dd80d31b8209ac7838941071e16142d880b3039209cc3e082791e8e0ea40c781350ca204f447e88f911ca267c072868f06d20d6c1b286fb180e2f145f18b7116761cbc82c85571ede34b4075882d0cd207cc32385f901a1072605985b10b0a05a4338852b01a600ac1ab88b111ce03941b4835b06ca2f145b88b9f16760b242ea85d10926126c24c80eb00aa091c0fe81f3113601cc7568647028e043c068412992620b441e7830d19da214c0b48671210614ac3dd80d3005637048e1826b1e0e250401b878b039616c4059847101ca0da41ad8129023a0d945598c0f17f22f145b88b9f16763e0c4688c01124600641d391fd24463bb400781c90fea1c7c3258ead1f92314a38fc7f511922064490890b130e12bc50c89c30ee1006645888ff178a161433881350ca2248409e8be30df6060c9298669200e47e43788019021e2b62238cced079e214c841852b23863c1c4a082d111c2239c47c88b11f0609e47a38bfd07521034328813c839724c416883cf061a33b44298169210614ac0158dc104d63c1c4cc81cb06d203545598bf90e3e4b620e5c2d1133233b484180370f1624c41e7830d10a605a4295802b23863c1c4a08471154e2ff480d82791e8e0ea45fa80af0e4e1c9445588af11fe239c49181cb0e5728d4072447199da0f3c4298169210614ac0158f0712820b447c18f811162234447f88e712460cfc911867908e119fe4138823105605640f98a33229911c66768ddd079e214c841894105a216c406c8999027a063c33f41cb881610340e584708cff4a8c6a791a303950e8667683cf10a619fc841852b1e0e25041688fc50741115e7ef92a28743380c4cc413799da420c2d787c1079e35e4429852b0df63c1c49882d10742322c1e6892102a63c7c4888137000e29ec22b81ee826f14ac7838941079e0b4409b8fc5133104de39587c1026d30b65598a671859470e4418e0ca37f1cbc3fd87b2a37b0da458d51b993a630028ccc2c906ee091a88dc369162504de4a08f1f0f2a04da7e2c6511d7a07148fe4e0d802e33b41e7884b1c1a2f6c42988850c7104de09b83a89c1b33b41e78c91110a2e5a135c87f04d5380e13e911b1c1909ae1358e14946709240eb8e03074909ae44a872d23323c1c4a08ced079e212c1688e8b2106214c3dd852b0ce209ac39d8fc503c600b413e87610e022344489804d045a225c0f78639038a28cc8a24fc584d633b41e788530ce232448cc893105a2370418680d31f8a37fc1ab8f671ca20bcc2ce820b0ba2124c303889716ca2e4c5c7883301d61afc5cd91a7895626fa7e2c26b23320f3c49882d1061a00ac39d8ced10a6420c2958e8b19223c1c4a0901b1e8e10246ff8fc5112e2e727e2c573092616747e2866a84d709ac867c897173109ae67683cf1922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f32306c351228e0d322fcd215171117b69058c048aab303c5c48c0117f22dc438d8eca8a8f1ee42b1842a8a57459c30040b5809600144a082d7186a37442048ef9203e00c42aa8ed1010602e405a8923133232141d582771f1d0a5e00288bf1c760a5a254c04b0c1a333429543a5874a0eac0b084a88a57409486e44a796d61dcc5b643f18ef62db205ec6db01790bfe173905c800b0014555407ba06e210202bc75d0ec220a439987311a72039c192404183fe0df41648247007e015c02a403f86fa07fc164824707da1f743b0849700a9001654780051506129c55987790ef61dcc5498a7f154e07fc1be805725220fb201ec7311c11006631984888013126469985d2800b00242538ab3000a0da453d4005951e129c5598005153600fc0208773154e226c4488aa3156e01ec4fa89fb13e600644e28cb1187e2a2c67f88ed05d22abc41c803d11d101ee2538547156500f62d385a31a8a1aec54f4005800a002655d8885151d001e38181fd1c6900162958a9f0b1e00fc01e80410d9217b44c68991197233b44e28cff155e001455987790ef61dcc5498a7f154e1cbc3e48cfb1a5a2a0c54b80071e962ada003c60d0b1e00f4020867907e228c417f8852800b010401f852b153e163c01e86c90bda26444e28cff131a265c676807b0012001c0028a21112a2a8c4448ab70cea194c32a85f91cca214c3e287c302c225ca2fcc52b153e163c01e80410d9217b44c889c5112a2a8c4448ab7007e33fc4c6899719da28842d8c04b0cea399442986530caa09fc2908161203514ae2538ab30a562a8c30980171576010401e86bf0bd626044fe8773154e00fc4c889c519fe2abc3e4872f0ef629fc67d8a830a8f2a9453d452b91362a3a253c897151d115e2d4814701a110161348261029605042838072846f02440498ccb1e3904c691c80e31432285c6dc826b20c5038e61a871110c502866eb83cf141624a46db4029809600a453980508077012c014803b18990276308912a80972b4c0258fd2813718cc24c8e13153101e641385a700ef073c3ad404b8096465a03ac3f70baa126c24980132245012e0258ad280b7384c7cf40599a661752025c4a70a56016c55f852b013602744fe8d09135e012c07a80590261012e55f804b013a028444d8ae725961c2c38680e30d6e19d43418adf15c62b6c2d18fa680b7210402cd2cb08ad015e0ff831f10523354173404b80962bfc4428ad280972b4c03a807700b201e402b805b1e56465456b804b107a217c41d823715b614ac2a384051081151e4fe89af11362b9c30f92e90d06129a11bc07900ee01d402d805700b218cc11b44a791222bea22bc89b15cd10163138abe846f43342a34133828a01ca071c04b159614ac04d809d0809012e569804b15be04cc44d8ae701c614ac7d2413380962b7c30d8abe8097226c57392cb1072115c561837702662b1c295809b013a224457d823710822b3c4fe88fb1a1203d402542378a563c1c6634133846e115c561852b0136027455f84a715ce3e74575934d01a604cc68489fd0aae3d7c56d40e38d721afc071455786e644d211bc4571586181c55f862d0c4e18bc30d8ae715b62b5c56f90e1037a20e411b801b222e1084569452b95a614ac7ee8ac68a572bbc22b8ac306ae129c55f83631596224457d82e115ce4b2c03c807700ea016c02b80590a561a0c56d91350a8f1dcc649452b894e2b9c1ab845715864ba44d58ced0ee6214c57583c90d8d129e44d8ad288e34204075445d81d6122c4a1445780ea01dc02c807900ae016c79584570ef62bda22bc89715a5111624585cc880b03fc09843cd9ee20f343f387d10eb24e647a7852f231e38d496343cda6424ab21d4c72f08090e9e170905287430b9c047437f8a8e1c1a1b6cbf30c3e2f2213ec27d17f90c261be821684fb38541bf41eb80e61a8468f4191a62a17420b4c51105e102be25580ff06b630fc02e90751c72129c7a486bd265501f68e1813700fa09ac78d407d832205a411691c3026e02bc0168f07128233b41e782d117e63244841885304fa14ac4588e0311fe26640f5807d001607148d84191a38604dc1358c0f225a470c09b8931079e0b4418480af03c633b41358c0f0322464a19fc77f176d06460698b2101be2f246b893b682d3470c09b826b181e24c467683cf10a644b41e64137867e064467683cf0032214c49882f327763ae40268169026d0cfe0c88ced079e00644298931045a0cfc1e6836786d22c2a19fcced0032420c1e788530a5602bc13e802d1e0e250416888b11c0623fc4cc81eb081a2a3c1b6807d001621ca0f5cced079e214c05789412546353c0e2865100f906461358019173d02f636f801a80fb02bc676908304fa0f3c429852b1e0e00b44688923119a244445888ff12820b440f78d79244602f409e807d031e115a00ccced079e226c00c804d045a07ac0c88c9115460db20c8cced079e212c4298b330b5e013411690830a5602bc13e802d1e0e250449882d116262f6c1b48e7f130a2a9445888cd032227cc47f89111af20e820f5c89b003201341648ced079e214c33890830f7602bc0f18cb90c9607ac39d876108ee0d9c19f87010e06124c24d875b00aa1ccc120824723324514222822b028e0aac8c4433f809a08b46769083079e214c29580af04fa00b478389411262) (q (ReplayFast.packedGroup 6 0x451461485d494430d2c41d49e1981a35e45fc4991829e024c2ce899113c20bc44d98ff5078e208486b929b09ea06a40a18515218e14cc0e8875a8287053c1e08ff50a1249140a1807293c327843e48c4924a6098486b49e189261cc40118991029e024492782e31dfa4a6c4dac0230122167486b826d09ea1754808850521ca05ec873840093672b8484d90c6933f1674249909b228926460a781ab253616744cf8991029e06ac94d81a70b3a468424987c905e23324068499f829e06ac6ab929b0b3a172c4c8c0931dfa4f9439880ac931f1cc4399915692ef16a40a8866c92e70a3443349498f821efc1b0483197de2f548a886b9002e2f8a1acceb716760d645b8482f8b3a2b12347c9af0c11044e5ca8d9711762e6c5cb8a431292044a057c895105e225c4188889174202bc0988eb50d1e38544bb8b9512e62e5c4c0c675173625245a24977912e2c2a4b9c0af105e1a3c0988895112e2e5417988311d6a38544b98675172d25ce5cb89478b1e03fc30a818b1486251a4a9c62b06b60b3c50c8a17143a36e467689af01f632ac42988a3081e3a1410a8daa92930b3c2c78ef706b6185462289491fae263438d8ced132e16c214bc9ad052d25262c78ec9133225f4208898d1356285c6228296928f22ec089c99b1416286432a86531ba2044a4a1c71106c1248636783608c332d2c5a68b050c322d1a057c831112e2e4a025c04b015d24460258c2c91fb012c80d40b180963b1a002c005009602c207ec005009603f22d9c005009616ca376c00500961bb247dc00500963292476c04b136907a6025800503d1235e002804b11ad2396002804b2015044e02581128203012c08041538096054a470c0051b0123660028ed48573001415c48d5800a44f2468c04b000a4b0a467c04b129123360028d8a8da7012c00286d29193012c00289e080d70014025806a88f70014025847a9167012c84848b180964372457c04b21b522ae002804b1ee9058e002804b02c5229e0028ebc91470014816489f800a012c621487580963592439c04b1c8d21160028f7890870014797483d80963ce2419c0051efd1fce02580051ec91f9e002804b1e851f46002804b190d1ee602580051dd91e560028afc8e9b00147864743800a012c7684011800a0042395c00511451c7e00288a68e23001444f46df800a012c61546db800a012c46c46cf8096001446a46b3800a012c45946af800a012c4674083800a012c0414665809622c2305c04b11a1018e02580628bc3012c46644578096312a1b0c04b11910a360028ed8841f012c1074285809600143f94189809630ba098c895106204c444b81890147082c051418980961a3c4198831105e3fdc0988875112e2d1416781891c2a2d945cc8b9714862e6c5c98b0b04161c6c07f8615236606d491c86b30fd62ae46c28183143236e445d897d067a1af49914189912e04c40c488311fee21d40fb882f1c2a0a143388037131e4aa2142cff70c823dec03888230b9a17448a2848b22f20304822825d03ea1b3a0c4c89710623fdc098887503ee00dc320882f1c2a06245028cb12551082e5cb85e1172506264128823109e214433883c9031248ca0fbc88903c3225c5d041898e221742098c131050a1f7c09888210eb2082c142813110421d6c0fb8201031220c47fb8833104a208c24985c50b9607840688e2d0b5604620f0cff70262124c14288210eb607f40fb8201105e05440f0420b850a04c4410875b03ee06247fb88230416451424980c10db50a160c481311fee208c86b82850416451424d86af0db50a160c48ff721ae208c142914510860d12142cff721ae208c42185cc841720843ac4189826220c47fb8825104620843e48f6f0416435c9298189207e1424039828501da07e422b8147142a4a6a142c8311fee04c441187c91042082c86b8189207e14249298f6f0cca01cc417820303c2441c0a48fcf2489082e09887c91ede20bc41281fd04020a0c0fb828d1892455c0f0cc1d247104c64188ff7105e20cc41288231042182c36f87fd098604c43e781e1207e47443db91f724724e6498582850502082c60e8325209a29dc045420b908a08fa0f0c60b0dbe2ae43f58889105e385441288230f5a07840a783c7078a100c0d583c90cd219c48388dcc83c3182c36f87ad1e12144409887ff0fd622247fb868f105e38544119239186a285c67688430b9a174c33881e1112e0d820f0cff710662094410808b03ea0784114838122e904c630586df15721fac44488311fee1a3c4178e151066209486b922b0a123c243d6820b00e6488494689470d6e48e40988dd116962d1c5a9857114311b7e30588311fee208c41086b30e3e435c395903f0cce1ec44a986df15d11cae410860b0e3e45247fb88231e12210c54c471f90421f3c53687b3211e4f7a359cff7104a208c41093e7249a1acc8a481490cda2b140bd820a8c17182c38f8725945a2faa305c8310c151c7e4178e150d7e1a3c44b8f87143222ec5c786110e3e1c922b8c8bb1e9215c2392c57116311c7e35f8e8d1d122e6a388cfad1589082e411820b0ba2190478446df80463f2a36dc8430ba1199641288231f7607f40f98a150cca01cc07480d08d9f20bc419882510423c748b8904e8d8f37ac6738f908d1f20cc335467f87b631c2328d2e71e4a2cd2317cadd0a62) (ReplayFast.packedGroup 6 0xd43418131112e057c35d8aef22722d144338d4505c6100c4f783c104c203c46aa4035912e00d2089c0df000900d60af872d022638542d78ff71bfe1aec3418035168a188489c8e2910c6219c7c382e30fd6100c2b987c90e5e0ea471f84df04ce0b2a310c5af1c2a3fdc6ff86bb015e2124310868f172518860578e2910ce3e1c6a282e3080615cc38088e9091a0c5c06783c082bf225c5af863b112e370c08983850e5a00d470a85af1fee37fc35d80af02be48e47148c8f17360b5c50c8b0b165236e4547415f8d761a0c1c782e3128e285c676884f146a2c2c50c89350b1218840af85b7192e14a445849479f0e35142d388e88c77433c31d878d912e2e6a31dc113112e46aa089c72d0b5e3fdc6ff863b0226225c5cc8b9b0e3616243418b0b1df62d7a31dc5af1fee225c5a2872d1c2a37fc35d80af0d0632dc31d8b0b16be251c5c94113912e00d444b872d1c2a16bc3418b0b16be2d143108ff71e6e262c5638113172500d639d872d1c2a16bc34180351bfe162435d8b0b1e62290c5af862101be260c49a82cf19e632c44aa8a0b1a06218c3c685b095df0bcc3968683158e315a575cff71bfd2ba61e987b895cf1aec6f78dd08d1f28643478a1c8cf7052c1e0415f942e265c50c89350cf616e40af865495c73a5413081510f6a1684287801a95bf0ba431a80af19be225c44380530b362a7c79489d907fe3ef42e5810f19e115262a486cf1e7d2b06560882c95b7073c1124ad7815e2b82569c7311bed2b3e1728d9a95971f749d3482f905220ba563c89704152b1648f86de958705c48b34abf9fee16740578de6905f1cc40a892d08d971afc35c8e15002e37fa0b4c59d0d321b2c0a48ffb02d220ba55dc6a90fc12ade3538e350d32439486f8c8084bf1a9c71a869904be3f32559c8270ba12abe2bf84f0851308ac98587ff0f65090e121828904892a7e32080af05d22ad42cd90c91f7a12ec6a3810f0dea02442138a9e8d1f24d445d868e955722c44294a83950640ba553c59b0c6a40bc54c86b0954729947f147518e621ccc4138d390ea203a40a285d500ca0f0254fc1a51b8d2a6e37b82f0952f0b8c8154a93812a02443784a8f86be316a545c655132e263233bcfb7194619da1f9c3f3229d2a0e70d8c5918cd18362b390bc85d70bac30649d793ae33d253fc569098529ee075810f002929de0458ee1214501a624c84ed09e2156c034846d215129ce344870694db02bc171826921a916ae2d584fc946725ac1b04a2da0221bd205fca2d092602fa516c59b017e414489b40078d52001a4e5c9cb0136001e6278006866318cc1984a2982b217522e1c5c302b128963758a249443166c93249b580e232d24c8c08b0ba122de42e82931c691f8e8e992f28b5725b436f435989360d6227ac72f0f6108f624c853f0a6e08f438144d98aae4e8a218cc3d22b910be217843088e7209c877815887f70fec3af43f583520fd2225c1511f2d0e267098a2882170ba4085801a870f07fc1b9939686b31f743b0428783e20c220cfcb190c362f420a1cb170c362f3a056d3db0ca1025e3b9808c80f71674048814f1fda2644056802300f6050c0cf82e3249e06ac0d38d57253619bc1c386710d321a5c1f18473256e138c41685c7050602bc65e85fd06ae2e8404b8b9e833f050c0568023029e16740cf869909ea355c7cb8505136a43943f1885c833f050c03d80ad004626440a7859d050e0e2435b819f06b2285c676844b1f2e1732225c6712601067e05680230286053c04883890356493c41482870522024c2ce8641033e13d42e29294833f050c05680930b3a197463a819e871302440a78143050e0a4400b8e1500f63fb44c880ad0b3a355c33786710d3611cc8eb8117174204c450281c1035a100c6804359802e3e1c70a42918b3a46a41c390fe850f005c03d8fed1139050e056859d1c1e144439a84f521ae09848e882912021042e213924e812f04c45058d1b1502210203dc0ad004626447f6814f0122167400b841b19a2050c927882502160ba46ab929b070e19c434c869724d20a0404b807b035e066c2d586050c0e112c44b828706b24c2c11f4287850e04c45058a0f1a3626bc4208bef10621c1a143cc0d22a62f5c5f88841116e1c4a03dc41b19a226440a7810b1aae1a5c934809725360a040a1869907ba19c405680230122493c1748825059a20a40d6844d01ea0d5c2d58c650c0e18cc4238055071209041048287181a01ec5b942878262282c6dc8d1b067a21045b8410b8286106c66880ad0046053c2ce810b1f2e067e2ea89b500da41ca085c0170dca02b40118143033e106c0a78091249e20a46688fed0b3a435c34d86970cba0f7493482870502113451085c5108e11d432384d90216205a510c093002e042c2ce88172302160a0a1c41b015a053c2ce851109ea42d486b826124d104c601b884e815b053c0988d570d323fb4178929b1fea106c00b889d029e04c46ab86992536005c1788ff5083602b4130823707923fb420186711c2a10d45d08853140a32c41058866826302b4178859d035606a493f814309e902b6178814f0126167405681ab078e431c0ef8a21026220b2510c59d05e2024c05681ab24fe13d428a806f029e0f1c86381df03ae3a6c41680170b3a053c8a285d50dca06a40d58a2d06322882516c59d029e))) (q (ReplayFast.packedGroup 6 0x26ac6bf42158c6627aa103c9870fe22ffa0c8c5f70ba20ac42e9417783fa1c0a086ce1d05e202bc44381771cce0d1c9bc84a1086a006c55c82bf04ce0ffc05782072212090440b84db09c243042e940ef912a0bcc01a80af10962e5c5c88b9b0076190443f8e15021a2e4c2cd821508c23874077826b0ce218e40c884a50ba2240c73390c101d246a426a8e95221d11861798035172200ec320810d172622545cd821500664cd2135c2f3006a2e44320821500662d7c167859b109602bc43f8d0d06ae38545cb83851c3a03bc178826b1cce0d1c20184a1086a3dcc00d8ced04ce214c1e483ffa2ae1e4451680c70bfd0d1e2cd85f70ba2174c8c582b18a761ac40b98c6284d72d7c167803517220bcc5ce826b026100ce2cd8499006643aa135c59b1c2a02bc5028ced19623dcc72d8feb08061adc6ff918b1205085601a8b910b3621fc70a884b015e34343208b9705e6221c8808b29183a48e456f8b9d032208545028cb11cb63fac3bb86b71bfe2e646a3873320d508561748641015e0bcc4258131109e12643dd8c391532254457087031f5a042c4ef87908323166c338863903221292021c6870085043601a8b91007602bc6868b9b0c82176410a888722022ca4034810c842b225401a8b91007621fc5cd8e15172e02bc686835705e60e145af82cf0d96290c585861501fe06d410a8a191b7222ec07d90751b2e1af42c98188842b00d45c88b0b0c2a2d7c3658a43193e22fc4318ccf1d061b3c0bb8b99042a33b474592e31f060d8210ac0ff1266263483a876f1d1900ee5cd80351722225417980af171e00ec303863500aa2b1c5c984ab10fe385410a8dff056248e460e826b131a285c2f58e2910ce47cc7c380f506f6100c3f580f320f20d3c075851111e50ac643f8895042a37fc70a8b8f173600d45c8803b0c6a2e4c2558ac71616181c05782b11e922d7c02382e9173a26fc1bd8fc285632c2c5cd8a4305e6265445d8e191432327c72d8863173a011c5af8b65059e00c473981b50eda06242c98e04842b21fc70a8895006a2e4401d863517262b1c5858607171e2e6c5cb82f30b1e29848958981127e245c4c688bb036209ac50c804b917e23ea01dc03b23e9011e174807b0b3a02bc7338ab907fe2ad47748ae321ad00ee5c7803517222e6c5218895172e0bcc057887f1c2a221c5858b6516be18ac16780471bfe167415886710d0e1a2454185d1158e2e4c06984ab00963d2407f8e731b62249c47888bb042a1044735812f14320f5464f803a856300d45c8887f008e37fc2ce80af110e2e6c1799385056200cc1a385cc856300d45c8859d16be0b3c44a8b97171e2c2c3158b9b1c2a0bcc5b28a43015e124c1588ac7172617bc255804b1ce6426c6d88a05135208545ce841110a6021c45142b18926167402a8e15015e03bc5418c6705e2426c1a390d714d2462c3aa82c505220ac41204047806a2e4444a80af10fe221c5af8b9b1c2a2c2c5c78a43172e0bcc33a86bb130217bc4a98b931f0e011c2cd8e6318a90e561348e5913ee3f32114c63f015e1a449ba859d133e0bb45708150844f2e4401ac895006904e6113822920260acc753402b805e00ac2de403590fe225c01a40cf85d202bc433886308061fac7718ea70f9215cc39788e90f66309406782670196371a01ac5af15d6290c3968e150d06162435d84d1071e00d4658895510ce218c45f8e810ca619542a78139073e1b7c4bd879708c222ac393872a806b00d43968683015e260c5028853246a0f24170839489a31cb470a86bb0b1200d41948683015e48e415c82e91306281442983c909a22d141cac3750642034c1ca44d18e5a1a0c2d789830b123cc215cccb112aa219c15c886288f31aec658895510ce22fc4c38655031e23ea15cc8bf0ca619540c7854f11f500d62d7803515d5057e23b8df8806b1cb43418e150572285c676884f0d7616244cb86530a42214c13f865502c228744d7815f0e7600d4017845300c62574243861d09a2369a01ac2b9143224d43968589006a16bc3418ba50b6d0ae63968e150d7616240af80350d060ae423c85b708ee15cc44b8f8688f316bc5d242b99c2a1aec2c48683130624d44aa8a0b109e214c13f865502c21eec329852109e6219c43188bf031e1fac3c7854f09ea298a0afc0350a0237fc811872d1c2a1aec2c486830572286450b893519da265c427813110a6194c32a85210f16058413f815f1b2a291c5d7860b0e36252c4be8ecb059e0f6215cc72d1c2a1aec2c4868310ce218c6e884030fd648e415c8983126a255450586530caa213c23c81308573385439686bb1ba248e443187eb10ce100c2c486830c420ae44cd8a0b0ca61954427847990a613cc09a87bb0792374a15cc72d0d06385435d88630c421e2c74188bf0b120ae45d68bf50c3a372c4c385b70dbe11e44b6899d09fa194c72189930f8e283c13f885285733a0c35d88bf0b1216bc6ca8a47175e1c6c4c386db174a0ae2310d1bb1b2a3bba0afca5b11f900d63968e150b5e3fdc6ff86bb02be00d444b86211c0e2e4c5cd8a4311662e62310c897006a1cb470a85af1fee37fc35d8589098e1a0c91c8621141628145078cb112aa26bc4318867117e2e6432986551736153c0c7871b0dbe25f468380bb027601840ae85490e1118862d78ff71bfe1cb470a8a350792) (q (ReplayFast.packedGroup 6 0xc0c3c7433b853a23ea187c7b1211e205a181cbe70ebe12642b984a517c23ad472d41c79bfe1d7c5ed8be3080a18a454686130ee62ea410a8bdc833737fc3af8785169a2f6c5f18303110a2f9c3af8bdb0ce2071c36186c5025a2eec6ff8be30f0a2d3452989f513e633b46588e8b109e1eec3b98bdd03362d9c1ec86cf12922f843978d2d0f1d066e6ff8be30ebe221433881c713ea33b442983c91d6a105c41c877b166249747b6819b1bd9071e4428be7071e1d7c3c28b4d17b6071c18789f31962219c19d8455917e1882187cdff0ebe1e145a68bdb06062f8a0e3cbe70ebe00fc5ed82cf038e3a0c50c8db901f62c4a0e3cdff0ebe00fc5ed8be314a62ab442089f513e627f468d8ced196226bc71d884f10a6261c45f870507aa115436f41898312238446089a0825b37fc5f1875f17b61e145a6803f1ebe27d43418ced0c3e213c42983d5110a04b418781c716cd0c3e6ff8be3007e1d7c5ed8f5f0c3e1e141878b4c890303dc23d43d9881e35ea0b2c27f128a25d44ea83d900c2059c0b284810f8d21c61ed82e3064a0c841be820483931cdc39a87af0ac615840e484e2890316fc240837e8f2f1f041e8892a8edf19c42e68b32869b0dc4170834c8cb3169c134818c880b37fc5f1803f10810a86150840485cb19646ff8be30ebe166c546803f108227cc17290e117c22f9c3af8bdb19624ed45ef44238d522ada172c79710fa0cec6ff8be3007e0b94420433b8ebe2f6c6ff8aad17c50b965f28dff17c62f7c19d881317ca1e5c438876f16fe0b942118b948edf09a48b687c903190cee3cb88710ede2f749ce82e516fe10745ca42e596ce27cc61f89f5007e1e5c43884030e6e470c16b8b4d06760b946e48a908f2f21c42018bdf0e6e1d7c5ed8dff17c62f9c3cb8269007e252c4c889f3196221943f587b30f92204a4c8c03f0ebe2f6c6ff8be31082181c3148773175242a45ee494b8b3643845468d0a8f2f2f7c6ff8be316fe1e5c409487197be37fc5f188130e6e008c3cb8b7f1cb249140b890050ad6126c2b947978f2e252c5f24797871e2f7c3af8bdb1bfe2f8c01f899113ea21043bc87970c0e184c3e4887115e9264603e8b4d0f2f2f7c6ff8be30f2e1dcc9f18b310cfa2f72438c8711751263e72c9245034a26060b8801e929722445ca487d90fa2e523afc89b172918ee822849b0ebe07e418e8a28888b0564222863a928f1f7c381438d81160e3249fc2e91996249e56183c68f3f273c3d1456ba57637820d5c2b5035615ac00d47299df203ec07b81888a3f0b3c80f44058532147a099c26704c2101400d8503214a04ca2a6cfa11085147e3ce879f0e52147c2a68a3309f5240e20c8c5c8f0b37fc5f187851bfe2f8c5ef8041102524063e1845691e703c4893434b86e20b84210844d1dbe066c0488adb0695228e8bf880d0ba2073c41182ea901b05646728622807f20346ff8be3007e23cc5b3403f91461dbc5ee8b9503fe00fc91248f386c62c4a478c97906fd230e64d925c914737fc5f1911b169920363cb8b308d17059c46744e18e5e457a23fcac3077d1156292845686072a9458941c793ea33b46ee85af05f20c0c406868b09c2230c5898a531bfe2f8c4fa8ced1bba17844ad860b12262e5418182f913fa342465c847f0b7611540e3447f80fa2dfc2d7898b0fa211fc41c8b3100a23ebc7b6480d93ea33b46ee8931197216bc529884f0b7216fc80c858b0a521784589895b08fe121a187c9f5126232e42d7830f109a2034984830a90b31c9c38f430f93ea24c42d7880d061d04b65ef89f5126233b41678859025a0cde1ea8f15060d04b65ca88a30426294c6ff8be317ce27cc6588c3f22c20b3c4fa8ced1bba27f468485af0ed21d94432897b066e22bc421880d162604b44c389009147294c6ff8be317ce27cc6588c3f059e407c8b089f519da377465c90751146261c44d8bda914716bc36786df0d5e0d8427088ef1952213c7b185291c16041a42ccdff17c6189c58948138ee62f723cbcdff1e451e3e3bc8ba88f0b3c84598476f9bfe2f8c3b98bde8edb21044f98d05195224823a6c03503c11cb67d68fc707891b2e35b8d5b1d6919f63998d228c7705642e685d1092a03a4039462382b22642310c9fd135e0ac47b088fa8c3b01ec92982f102a20f1c8038267003505a634c816905e23eca14bcd1b05620a5a0c3c9f5132e33b433a8e651346061a276c2e714f9002602980af1a1a190424c889700d213b41c2859b0972002489d45ef85aa03e406a8f0482d31a640b4885924a516d60c280d30911153e5b68041012d14864d68a0b143238ec382884f10a61d3429288b08a0333b44cb8d6689eb0d5c87d8daf023d1386270867d0cf2292c22b44e194a62eec3458456838f189c06f8369126232e42dc868b0b760be44cc85b5038e121c3c281ee88ff273c4988bbb1bfe2f8c06f877f17ba0da440c881d0b1616346c48e7f06160f5423f8cb909c111fe0f18a5308ee11fc3b085e100c61eec3e4871f12e22f840e2879d0f42153c81d44e19bfe2f8c5dd80df0c46212c2df8b33113642ba26dc2030e0513461678cf888c31ccc4148a650406263c4da4435893218f42c083ff09e207f402943ff893218f42c086a100b646421a3cc0317d6421c73242b193fa26bc4f98cb1222509ae409844c8483266c4cb89351a36) (ReplayFast.packedGroup 6 0x5c02286f1150618d40234089802e3854057859d1cce05a40f080450ce21a4486b92d703ba0f2403288531d62281432e8cb110ce2b1c31a85fb1f46011e08683851a1901164ca8045008e02240e982428113074c15c804505d22654057859d105a08a405f80890e621ccc0a8924f152620ba044c045002e22240f0899504520ba4057859d105a02240e982b906ea02fc398873302a2385403d8403084a0d0c680801b01a2281480385cb01d219c469c88530ec20f2423041d3857244041bc8375008a22241748995015e167441686411ef601b48c081d30e6612240a885f700d2109414841d386f6011444481e1002e0ae44ca83750c823dec03683491852237c17480af0b3a20b455986710262283449781df03b6070c01b827301121c6470a807b071e0f1c93f8355077e02641e4828b2132074c9498ea50fd60a546cf86c50d861b7c48f82510f3a177a1bdc0451112078400b82b9132a0dd43208f7b00da0d2461488df05d202bc2ce882d156619c40988a051962440470a8403239e0d0c75585ff158e219a1a4c2b906ea265432080450b3a3dec036918122b10ae64ca80af1a1a265402282e9015e167441688950112090c3998731204e212490982b90b8a112a15cc04505d22654057859d105a1ccc3988151011222242ea86970d36435c94f92b71a721d844ef84608487343c044c0451112078400b8e15132a0ba405790fd06f60ae420184171092338402a86070c7e082c6808a05011219c486b8b93058a2e741238d5f03fa0e545d640898572100c4ca90fd015e0dec0228ce1109218fc00b8e1505d201ec0448055048634044dc859d105a363c0ed84171112078410586070a861c6432585af200e05240a883af0e62251401b922503c60d247138bcf072b2fd48d38bf6869346ec5d68bb124820b2e56a874e84870d2404c824325390ae605791ad06f6011417489950b3a20b403d9079069e493c0a8846f239a0262151cf550729011643f80448257075c49381d8819f163c5c9404583ee225c06788951c2a00fc4ca838f015e01140958635110e074c35d803f1c2a00dc88a8a1710c64d6c5ce803f0cea38546af8a051962396c5cd418d86ea3432095c03f041600dc70a8329133a2814658886305723482022c0cf112a212c4ca82e9015e2ad4095818d1ac21cdc15189f7008a12547848535226e1bbc26082cb077e0f0413380c7015e35f2165c427084a0b2a022c2a3132a04ac425818d1ac2209c05782e9156a225424f80450b9a064462a85370a62109c21286ef09820b2a022c84b112a04ac24f82a313ee26540c68d610e6e209c05782e9156a033c31a86ef0982015402285d51f5a17dc2d083c5084e006c3d787ab0aed01164ca863500e202bc1748ab50a6e14c42e3804501a2211c17480af002a0d3c83083bb101e1ed2022c099008a1684165cab90ada006a151c9950256212c0c68d610e6e209c05782e9156a225470a803f0546082c165849f153a181c27780550c321754358817302fe03441e080f5080626dc43389a1179918664ca80af05d22ad4074921300e6005413082c50e5a091a277c995108e2a7224fc995015e343432091011e510b2e4ca812b109606346b08827015e0ba455a80cf112a127c68690fd0c8244040c88427084a2ae400d857909de205c8538a0105950a8e4ca80af05d22ad444a884b153e44dc553418d819e265405782e9156a212c44a803f0f761f3474a899d140a32c40c68a9f1f962a9a0c6c995015e0ba455a8e150416351443390d5028a100c3d383c68257033c4ca80af06ea3434095818d0f9a4114379412b932a02bc1748ab5112a209c39b914126ce04ac7b586ef09824114151804501122ae428185778aee15b2151c2e919ea0ebc068418d932a0ba405790d5105a29b40c691cf127e33d2067c84b132a0ba405780cf0f921cbc6b090d503f21c02067c84b112a385401f89950546033c5f68bab17d61864303863504162f3478b8e5a8c3302bc4439368854712647288641220201a47ac857f154d033e70a803f0d762654151855706f63d9c06742a3815e2654151863519be00ee01d8b448547385401f86bb015e2654174861906ea3524821860702b2005407a8a7701320c841f290451a72126c2ea85371342218c43387eb0806205c4eb82a3249d268650c88bb03162e4a30cce15007e1aec067c03b16a6033c64e8618933f282c45d8a4517250ae633a8b930b1e0ae24cece65172d265644481e1006a466a4c8ce9100e5252e44481e1006a1be45c84945815e008c2cf90d508d2250e83985d4918348e45c444f99a6601d227bc4f909ee250a43ece6d0f6e1ecc78e856519950a4e16282928eaf0b841a89077002901d62ea807509361d5c963485788ae41a2409c73720f51e3e04993408e8741b497f40b59a2e0b5c05a800b0e851e166998755247d016641383f709360162172c2e502b11d7e00889088a47148c24246138e623442202c857080916d642e84059a96098471a430385aa1c7a01fcb95007e2f7a0e3c12d0d861b7a0cdc6c51fe2218a096c9f513e633b4658828510c500fe01f889117c900fe3c28b4d0ebe2f6c6ff8be3007e04b45bf82d100fa0f3c26989f5177610140e386070c522a343b986711752166c2da8bdc825b37fc5f18813110a37fc0968bbb0336071c4f98cb117c6)))) (q (q (ReplayFast.packedGroup 6 0x5b403941a38c8202bc03d8089156a00ec2e286b10a0e29fc54d4179815e011c01d8229017e06aa03dc07b189105a642d8e3504c20f0a05fc0af008e00ec11487351cce022402280bf02fa05d430e8c65112a068a05fc0af008e00ec11480bf08ca1eb47f785d4817f02bc023803b04522ad4171873501121edc1d880bf0c8205a443c8807100a078426186f70b8a06040dc819c82d302bc0448045008e00ec1148735017e319431f86071cce1edc03d803f156a0ec490787eb1c2a1bbc75a817910ba06040f081af157206e44318169143905e62e28179153606b42b48ea4817f02bc7338047007608a439a87b700f601b404485d10d4205e405f81a383461bbc0d68ab88347132440340bf8112011408b40898076011c02280af0b36399c04480bf028a08a205fc59b0c6a2a6403781da81130224057859b1cce00ec02380bf00e604340d181dd04530bc46e78edc83bb02bc2cd80bf00e604340d5cab505c641ca0d1c0c1156a1cd42839250817f0224057859b1cce18d40238261017e173470d81ab02db20a4178846523a102fe05780470b3618d404480bf07d20984038804502da3fd441482f123a2312423585a50d6105b605780470b3618d404480bf07d209840388e670766068c0b640bf84c20efc1e1882905e24744624846b0a5502262cd86350076011c3d2910907863a540368fef068900ee02380451d4e056405f8261011220a4178803b0c6a069c0e980731532076e245849308c62bb20e9c53f0a79069e3d88c250a0e2a64039403b817e02241d882e3008e225c01d85b5034d00ee05f8089077a0ec41788829015e011c753807b04ce0564022803b1d4a074c23181db111621e42028c3b0dde17540ba8c650359076e04482f103a6118c01d80471d4e05640ee81db0b99077604482f103a6118c05f803b105202bc0238ea700f609840ac86a10232076e32084c283a702fc133803b1d4a1ea43dd889701120ef41d882f1105202bc0238ea700f609840ac80450dee123c039888903c2076c350817918ca074c0d641db807e02bc63281db112a174443f81750dde06b20edc6070c7e17245638181035e26745078169935e0cbc5cb403b82d2225c04482f105c602fc13080471d4e05640ed84b708c6175471a803b03c1076e05f87a9015e011c753807b03b505a644480bf0f52225c04482f1015e011c753807b02b207843dd8829007e394c0be817503b605a45c941db912a21fc40886ef0ad905a605784a308c6159c2ad85cd10ee05a43038e151cf639c44ce41198b9a2a7429f85310f61022605780471d4e02fc03d826704c205640228ab521aa23a43d781db078204640ee86230b9a1744222905b0a6a484c54184c1048627dc4408449011208a2121c0af008e3a9c86a804502322ad405f826103ba111454184c102b2174490980e911d2173482d853503b61ebc03d8267111621e444686ef038208a62b681ad1d49077605780471d4e19040ac88e9112e065208cc04703b60f041e480af1d4e056455a80bf00f600fc130867102fe38d4350807303c214ec08c81dd01a204342e980f5142a181c43b8e15112e267c42941dd817e02bc0238ea704c238d40ed8159156a077208cc0af008e3a9c05f82611c6a076c1e0817f00e6056455a8045012604640eed141112e0e0a08cc159023203420edc0bf015e011c75390d50f5e056455a807b04ce09840a280c1029601cc00d810d03ba1a8429d85370ba619040ed41dd815e011c75390d502b22ad406080bf04c20514039810d04ce052c00d87af00f62acc2ea863f0c8214d40edc4c10ada074e43f86ee80f7099c130807b220e435c00d8563200e25dc1de89d8817f011c75380af017e068c4148e2f05e1068e55a8151078d02fe0238ea7015e02fc0d181ab956a03041e341a3817e011c17182f120e63eb450340bf834602fc29f85310f6902fe02381a31fde02fa0d1c0471d4e056405785d10baa19047319266817f01cc926804700e63a9c0ac88290e5e3a4c05f816d912a1ac205fcab30baa19049334047912e011402383bb015e0ee455a816d02b205440608145034602fc74a87b50356144c7ae85310ba905b6057804707722ad41dd8e670e6e16746fe806f1bc2202c0578e670b36074c20e859d1c2a011c6fe83b9120605cc0b682e50b0a1cdc55a83bb026a31ec2a384f30ab205a475a865b132e285c6a241d3808e0eec0578e670b3a0ee455a87370346011405f842b035721fc250406584d2019431740cf89e6033c32940479112225c02381a783c206760778b448233056408c810d8c6a37ea044c8990ddd011e05782e3156a011c1ed91d91d8a03148a04047808e00fc44481e1015e0b8c55a8403008a0224413858502b2166c5368ec5079241141f28c510fd6448405f8093033a10b470a8865142e33b44cb810d0c5e2b7431d84f30a5e14b40b48ac70ca619d426287250c82139a0b4c63f0e2d043669b81e0811302bc1718ab5008a399c9308e01228203440d38089017e043413083ad1aa9043627187b521a6411205fc8070c9d02263d784e3208a14c429785d4808f011405780170b3a01ec73380890876011c15684e3208a142485a40898b3a240c4f8850f0d2e435c33790e704c206ac1e28829267d011e03d801708060114250843b0c9e02246ab8895015e1674733816900f6) (q (ReplayFast.packedGroup 6 0xba4214883706aa01dc0ec8acd05563a3c136807100da0a041748429106e0d5411286e7104e1cc44d9801b100244442ae881680ef0ba4214883701760d5403b81d705560ed4927407785d210a41e38171106e02ec1aa80dd002e34e40a5807702ba08941cc8023039e04343b0809300f218142ff84d7097d057606e80bb029605c469c883711060ba4214834f06aa025480782b3054a169c0b488170ec214d40ae858309aa47920b4c3171545057629a84df0b0501de41b888305d210a41aa8077044a0acc549911080ef20dc174842906aa1ccc03b414b801205c469c8837110604d41e482e908520d3c1aa8017225e0dcc7b6821f046a1d84200847702962a040ae815902ee191c0c8415d802e00fc42f8cfd194e214c5058a05126a25542db8ebf0ca9052e41b83990b4e17fc888860509ae200469340bb88520ba400b80bb124e0efa05dc0bb08520ba400b8115055e44444418a93021e17d439888f4822b493c136806d22cd02ee21482e9002e040c13180ba8207101c08640bb8492220c08a91110176044408140bb81ba0454888814105d2005c214812b1ada0d5c0e180f5017621044fa89f319da273c02e815d1796052a0aec7eb01ea005c01f8ebb03162fb40a5864d1e761e8a0a5c853079222a440081a1003502ee0048017007e299c6038bd51d5a20c45f7858f1d76263445d8997222a195432987c10f26266471d80bb09ed05060048a80822b06a41cc8114821b0efc4c083c68207200400d40ef85aa13da06ec885174102be178867a81131ecc09987b080f71acc4f1406597f600249018c0c808f189c2db85b901ba2392022c821173600245cf8779171e00245cf87730ef62e646108b288013225c44481e1033a002402288891a2a011a004c0450012015444a80af196e03bc3214045a3ea00265cd8009007e01ec0324009808a22540049239015e005c0818e1524d634341ab83750cd6323c16b8b9d0fda3b946d54065815e02240c680648113192c0228895001202bc044838124d632dc6e18b0f0c0e262c75f8b628113192c43f8140808b019405780890c82337c04480af24d6043443f8895158e0112086c0890c8202bc93580092472166c086866b2112031c43f8e15191e05044ec8abd0c46450486b85d30f9e4dc40ae8a191b72052c5cd415d801248e471484370d6e1fac1cb90fe82970b5c62d8b28828300246478e15247219ac16b90891b3a00fc35d8b9b1c5236ec594410d811202bc0c640c785ce391425c83f51929022644480891ece21fc02a80c701df13640ca40c783c222545638e1505e636745cd8045157e00fc33a8a4317262c2c5c7861514c2028e45d8520808b38540048c8f21120112044c38123e9011672e804480d30c548ad4045801248e433582d71e1e3be47a98b92806b1cd4859401f94321bb46c240098112011400481f7006a007c5c8863f168a02bc65b4045803e00240fb8035172218fc5a28b9b16521df45c787770dfe2e6200fc8990013225c0048ac7003e01143358b9317362d140348017014638545c78ccf1616286445d8f4880d32e5c5a28b9b003e2e745218009172622240f08ac7071e00fc31c858f00d22e3c53086111b4226346768997222a19543df815d155501a644481e1006a2e445cb8b9b003e2e7400480af10fe190470a8d0d0fda3bd481e8069006d03060e88d52817f2b1412840098012225c5cc8897017e46ac3c640bf8112252c31a80af112e32dc5a240899112078444b80ee80f722243a64009912e0024032c889008d002600484930e62166c05786351532174c93090728013166c0578ae100ca0bc431a859b003e002490985d100f601b40bf902080f7166c0049213021a01cc03d86351112225467b407b8012166c909801900aa18d42e885d3021a0194178801f008a02bc424918b0522435495b937908860a9c3aa8d768013019417886350b36007c02280af117a18040688567011603a425f8e5109322224387807b1ef600243ef817680f73e7c4da86b1047a074c26d40658c6a166c03280c1018e006489440658b362b5a00fc897003d011e11381e0803f22240f08035003e2e4201dcb910ce62e5a00fc04700761fac044807b0b0a167417281591cb249140b881350282007c4468879187638545088add1f5613cc7ca8a16803f0504023807b02b249142ce8e59026a0f241728585011200ec0f08ac7003e02fc4408e150296019456e414b8f7642746a240659c2a2b1c3f584f302da196a00fc04700f6056472c924502e23a54023807b02b209a454b814101122b1c2ce82e5248a04d42c2804515ba13cc32d899b1176007c303864118462e4a00fc04700f60564922859d15ba39640b8801f01263d7403280af0bae0c644244141808e01ec0ac92450b3a39640b8801f033201944c7863f11161c5c44c80bf208a14e42968adc817f491472c8171054501ee01d80af1cce02fc03d814b157101ee05f8047015e2ad439a83bd02821edc232807b1fde3ea203dc0bf015e2ad41de873502821edc232850709e6399c03d82e3026a05a44a1803f011200ec3f586710d6221e470a8eb50cae05b681a886282d302fc0578ab5077a1cd40a087b708ca0b8c31f917682833a5401d80bf02822ae205fc03b101602bc023803b04522ad473380bf02f205b42e985d502d218fc0d1416d891e) (ReplayFast.packedGroup 6 0x1ccc15c88a1154513de20b84d909aa439c94f8073077e0a0c12e861302a1012e7be82d505a60b440cf87c1103a336435d85a309ee194c4cb89ab142e02a47b0804b10cd168e0cf881d1ac60f5c502823512aa467a2cfc81d0d763f44431449f82a2127c398882c8b3b11940394583863e0c8407884e389c61e4406045778e8e16f22b5c091018203f22b4c1ab0d76162477b456780d62192231c4630856006a2b0c24f0426236a2adc36502f115560d281568a9f1dd40ce45478a0a479c01f453fa49e2a4c277453d833a1dd40b641f78e7607dc29cc891017514d63bb81b88a5f035c01744358c6634ea1ffc435128e0ffa295c8851689140633c85890a01061e2c789f5030e1efc88a451f85e60da41bd807d163d146e2c490091469000e16980028a2f1afc37140c78c66031a044c813011101d61fc807480db01b47e045138c961ac2288c64b0de90086325802082ab192c0aa450f8c961aaa285c64b0a2d055e32581568a13192c377403f8cda00fa282c667007d13be334803e89cb481c01f415182a200fa0a3c147007d136e285803e89b31a5c01f44d58d3600fa264c69f007d1306331803e896f197c01f4149829200fa0a7c14f007d127e330803e88ff1a6401f44698a0a00fa232c69d007d118e372803e88971b6401f44498dae00fa222c6d5007d10ee34a803e886f1a4c01f44338d2200fa216c50f007d10ae370803e8853144401f44238a1200fa20fc5a9007d10762d1803e880f167401f414b8d0e052a001c00311d90d761ae851e806718cc01944058ae63232200d2e311a10816173820487eb0f44574423d847a016a1f9c8290ea1028616880a087d3167c8c0408d811a05a21e6cd1d19b107ae31e81ea80eb0fdc03a4237907229ea0f4c07107e504fe075813e81fb31c411b4001800203f2016c02d03d100be01788e4877b00bc46c43b9883e415a10ac5d904290ede39783cc876b170489943b385c619fa1d8c59b21d50ebe1748cca843b024410e43ad86e244721d4c8291f090e661b98dae872f0df44b443958e6643d200cc59b0031017e02f8cd8871b1a9c3c142ef85de108a1c5c7d507510e165d381aa870710cc05d4381900623021bdd30d11810de6987817e86eb2a840b443679cea06e21a4cb2303710d166668cd886870434032432f86ce2d1218cc66f007d0c562b48db310120ad41aa42e58c0a156c67584be85731cc4399810e8567205c16081a0812f025c99442af90821dcc832930e812f025c42087390a9d081603980e7231a469410241379ba204dc50b400980123a5a156c00907190aae0048830854f00244f042a580122b92151c00910d50a460048f0a84c700242fc425780122442121c0090aa908d60048a868453002430b422780121892112c00909c907de00492ec83c300247a841dd801249f20edc0091e250766004860e83af00248e041d38012438a0e8c009155106fe004838a8373002459d41ab80122fba0d4c0090c89069e0048c06834700245b841a1801222720cfc009181906760048bb2832b0024323419180122f520c6c0090c9106060048bc482ff00245ab417980122c720b8c009107505b60048c0082d300245fc401d95b2107c00e415d96b219d45a7414b8f86445472189ab0a361c120a1cebb0b1e02dc7cc897f13261952099c1590116188c8b285d2802f33b400b803f246632445c08e0d169d04ae58c8773162d04663b98b18822b002412b410d801201e49d741039526180a03cc88500f24d9206ec009033e3002062c00921f62e7a053d38b00124dbc5d940799106221443d80cd01ba2a3439787fb0f921ec42798017007e217c053883700f2329c599932913ea265c105865280f300240538825104601e43fd87c90206204c39787b1026621ec06e80171a5a191c4368119078206442979044814f00243fd87c90206204c397924d01ba029c69681590c8e069c84d40a78ff61cbc3e487b1020621ec03c88130266099c00b86ab014e21dc21683ad076e006c0df88e90a1a140c06281810ad5029e00b872f0ff61f243d88563014d040e39787fb0f921ec403c80170eb629d42b940dd8f921fec397883510f622143d88079002e037443b93bd020610a4216881307760eb41db801b037e169c6e4850d0ac2140c30286ab0ad642ec0c04103906a1fec06e8877277a1f243978e3300f103763e487fb0e5e1ec400b86eb014f3d742b940798f9246fa032c07708520ba441b801700ca024403c8355201e0aac1df83c7118e05c40aa407980ca025403b8429002e24fc15582af04c635b4888835700f2043c2d388f50be21b7423480cd0ede029c0988a0b1a360372053c07705d22e840538f2c80f3019400b8095085224fc157911111062a4a032c00905d210a4032801700f220dc08181df105a043403b8ec305d2005c214806500f220dc08181df105a043403b8ed6821b043408a88a8821b10a441b9079202a44443f5835705d2005c0958d350206077c12481d100ee0f2408681110b5a052c8708ba1006e24ac0a1861b18ee2c6a0a5c009181a301c63b8bf8822b10a480a911105d2005c095810303be07440d0810d900245ba03cd24f022a11fa032c079106e3db444182e908520d3c1ab8077002e00fc0328037133a282c68d80bb01bb210455087730f0d02ee0048b9e80f3002454480778176))) (q (ReplayFast.packedGroup 6 0x307410681a3081208441dacdab058f0d7c0bc420d9052209c1da85a2836705b40cf81ab1a5a1d640ce849b03661df40dc41b382da336402086e702fe056c03e8457142e29344c387e6801f14e40cf80bb03ee05a402581ab034e1eec0b68009058e101c007819105564ed450c8db9041a34fc0d98179037211b417185a3034511b61089354841b4ed450b8ced1432270c45d87bf0f8233640bf8e8b1c4a3bdc4a4815311c226c410681b90f1212ac3088cff0bd6082410980f525fa068a106c593276a28744d78a191386285c3918cd90efa00b410681cd19fe092c2ed84af119a05e2007c16d033e1eec2ec800f03721df40ce84991a5a1c0c319801900a6254441487331a6610f64818aa2801f05b4391838f0b5e33643dd804102fe1294178800f08c202ac0a8845b1432285c21e897c88b7101c4318a4d0d6e100c27783c109b2439a21ec7230f7e1f0467689cf1d162524332891d0b32117c22d843c88c31ccc695400f82fe1efc3e085af19b21eec4e08ced13a63a2c23089490016003c4854461938a286c43186c5130e29344e089cf0e460e3c23080bf08be1e8a230c4070e460e3c66c89c1138a33b44e78a1b10c629344c386b70d8a02fc3d18d7309e625c4282806303663a2c0bf40bf853202fa163c16d033e05a40d587bb0cea3fac50b8ced10a6274c1e485850b1e064423681b90196126469687030c660b1c23085cc88db19d40b68feb142e33b442983c902d23364020817f1d16054c4d884e908da05e2274c22d0f1112963988de888db28744d786750d7605b466c862b12a61c1c0d181af08a3105c92e44479a6634b2182c1ff19f61e143b042d991820b6413142db8992167216cc2d10aae05fa163c59b0c661264252903315320fdc27480710a25012e02580ba826b1cc472640cb8efa0672051c2cf118201940d1404b859a07dc0b487bb0096068c13182cf02fe0f6c05180cb0ce206cc22887bb03ee05a4025826303460b3c0bf80a301960fdc0d982cd236a144c3dd81f702d2012c13181a3059e05fc05180cb036619c41ed80710a7640cc09a92788367136426a807304020b1c12e919d02c3184c04540cb814607dc0b4804b04c6068c167817f07b60b6c16c8179059a06ac0d38cd90f7616a469e819f01961d042038f7d0366058434489490e22113c18283c1007e13bc2b18902860b05240a8873303f239a412e82c68367101c35b84ef0a0a05245698d830e6605420b0c1a70f7e0b3c16b81ab19b205b40048e5b1b3e287445889af036629ca065c885034e012c0d18263059e05fc3dd8d3d033e06ac33a87bf05ae33647be86bb088e00246cf81611161028e0c081ab0096068c167817f04c61eec2368d3d033e1a0c0fb81691a7e06e41ed82cd0146032c182832508a3138c09ac135088f06ac4428f7d0012167a065c18103560b3c0bf87bb1a7a067c34181a70f7e1f0408a81f705b60b6416b817902d233643a08f7d02da002410880cb088e1adc36286c3149a13bc2078450814706040d5819f0d0604540bc80a3030206ac0cf8683059e05fc1ed8179103a0b3418290f9064a064415584e3147204d45454305830206ac0cf8683022a05fc40e8cd901a603c42dc8305126a3df4287c6bb0a41028e3a0841d01463df2236c04b034607dc0b48263059e05fc69f81b907b611b4239c891033d11b63388115030207dc167817f05b60b6416b817902d206ac0d38cd910961f043df850f0e823df40b680090422032c36286c3088e2934201840f1a26114612b80f1089e2b3c0a84447903a286450b8935138633b42dc85b719fe214c22888d681971efc72d8d9f143a22c44d790c281470b3c0d58cd903220aac0518a388097207440d82cd03ee05a40d387bb1122067c025837108da19c41da850f0302045470880cb0e823df40b680411b4a00f450b82ab1cb50ed61b885571d420ed4218853708e640cc01e8acb064711cc2ab805306e21cc469983a70646111c0ca8a4909d511b61b8819f059a1eec2da882701963a840ac90f10861032e70885a7035238442d387bb104e33ec02981b9104605b43ab877d01960674246846c8b6b1eec16685b50b520dc440d8cd902da01040dc80530b460604708803d0b8210c41f6815b20aa0e9c63489491182039c4c182dd089e235201ec839007a08da2e0c1a90efa06742dec57f1c61168e1b885a28b6b0dc40d586750d06060420385a39d4210c424d85d50b9a34cc6968a210329012e448819f10360b340fb81690356069c0bf82d11182019420b8f7d0b4616a402586750d06060420385ad007e0f1c27784f304921adc0b6800924c6396a2d4c607022a07447da81408097168c448817f05a223040328f7d082e067c1948179103a07dc0b481ab034e012c2d48d690302101c2d6912709de0f2435b80091b3d16b62038fad0baa174424c8493032a054439988f48b530b44460881b059a06ac66c8983197224d465889cd1356282c0548853050a0f2443183bf0d6e0aac124841d0f4613cc28245a3912205fc16888c100ca3df420b819f02f2207416681f702d206ac0d38cd90f7619c42d18181022a419c4c18cb9126a32c44d58a0b1ec202a44298ddd0792252489383bf0d9e05cc14a86b50182169629d87608b4719c40bf82d11182105c1948179059a06ac3dd84f7009607440a08d2d0e06) (q (ReplayFast.packedGroup 6 0x20340394467854a17442338fca89f30c840f881be83a71f2c12f885b1c6a0b8c96981d3029a0a8a037c7db07ee0fe4963807509f221740378071063a39a22a8cab921b1151606280bb023e14f62ab93648a77208c2cd815905d7087c17544e18a7a05a21cac0930c1908ee319859b1f3e126400c89cb09c2433404d83950ce2003c1d8819f1a721cc43818177242601cc2ff857f155e1adc11d88170fd621bc6f28f7c841f336436d820f12c61dc43be84b08a7320741cf86548a6f1ddc0b4452d885a141227fc023012a13fc136451b8f421e743f884fa8a2b0b9c879808a89d320a439b873518c10c9e9cc8547064d133e21187b6899b19e44de44cb811230da260c149097e395c0a844bf88521cd43d844b780fa4232257c8290e6a05441e2449f84c2474448184c124d111ce216890288d7229c7ea871e85870b0c1ee826126a5104635b850482cb1acc4ed86cf0d0641bc13f81650f8e3ddc3ca906c87c31ec4926842300e50f4e20384a508c208c21ddc8631b261c12180c68320de282c35689350b6e16fc40c83010e9d0aee88a8a1683670aec84b81b302fd0bf6793889319da26647c1885125c63a2c2c8806305fa2574242874e85530aa420f435b841a107c1aac42d0892141214bc9f319621aec33a8296857f108c28242bd8ce2141215dd09703450ad60a4803e856710cc2038a08855b2dcc0328b8a852b240c1e04281895a1c4213cc83908c2169c30082b91c9a043a12ec83907fe18c47e481bd05da17ec84f84bf0af61c5a12cc3ff019508c60a884ee845f400446a420d886e10ec03941f780aa09120f4c281057a3c720f2c40f0d9d078644d80ba838b11ac3cc400f8176226c00741b386b605e20b5c0eb055a48ea0adcd0302f1003e00780cd1ef9042e3298ca30e0d0416190832503fe06fa04fc1ab19b206441558972801f003c05d404f883a1c8c230804f0d6e118c72d82bf142e273c04f81050992119442d807303fa0964149410590ba00fc87284f315a614b43d182f1102e092415a83c6813f12dc0a8885d0e6236f4872404f88c2012c0a481510e622b4c3ac86e70a761412025c4ef063213242328ad30a2a4d3c039855900230b1411c400f8f7607dc0b4804b001e004404f810b034e05b439180090302013c20e815b07c22174264846500e607f415d81e908c6092412e810508060eec5268319142e13cc3cf4105820a1d6c414849f0781056e0fb81690096003c008809f034e06040b6804f083a042c69f817f045a00240d5819f02b6068c174841706ee20e41a78e2120f20ae4088810f08c6493c00d84db029212f42828e4b08e9056e3918cd902b6285c52689871d06103c35986cf0dbe25c44a48ddd07ae03845058a0d12523d5c4be892f061a21140e28d7282b71a0c3df87c119b232e467689d31bba25240a98457108626c40ad8a4d130e3a0c20786de82b7084c66c8a19143a270c4d78cff0f12133c26684cb0b7e1c1438680df0d8a02c2085c0bb118207dc0b4804b001e004404f81a702da1c8c0048181035622440cf8683008205fc0eb86c1079e28342c6858b1b3e41c449786c50d86032620586b304ae25c49d6409f834e05b42b481808023004405d402d883a0ba441c88f515c2127c3c8810b08c6447c18c84bb1f4500460d988c10372069c0b687230012003c0c0804b03ee05a40d5802d0652105c174804f0bb205e408a809f0b12162c0088e5b1432285c4e189cf019233fc3be81e10102056c0b540c98b0a20e40b4820901920d520f0c1a702da396c50e89af142e273c50c89c30e46002466c8cff03c21514382868308e50786258896112ca25b43598d73015209e441e40118302162c2c68329118206ac66c86c50d86083c00888fb0db629344b18a19138633fc3be8550802306042c68cd903561b0c2c586c5041e013c0bc82e9082e0a540ad877d0021056e124829918be0efc0cf83c90d0641c2008c19d0d6e16242c5858d0b0a1c8c66c815b19fe27044e787a31ae613cc4b883190022053c0e1801b02a212ec3988e9e82b71adc2c5858d0b0a20e466c84a30aa2447c4b092610e5605fc469855b03ca4e1a04fc7231dee25f435b86bb0d8a1b0c4e88a19083a293447d82990efa1e8c2798c830a0a19c49bf404f83220aac923402d836605b40dc877d033a08340d1804b03c2103c20884030422003c0c081a7035633640ad817f1122067c341802d009e03841eb8184809f1efc3e0894902a6182c36788c5124a1b0c4c3804f013e3bdc50c87d1123608c2016c0df0e461efc34181851a060f5c2c6858b129200b43678dbf19c6261a0adc8c1034e05b4391885f001e060402581f702d233643dd82f307b60b8c8558acf064a080454b8d131122030471b819f05661efc2bf807302b60524458851a841b068c16381b883c306e40b681a3042200241da41b38372069c0b687230012003c0c0804b035633640d981a30812084405d8891033e1a0c9d09071186a36ac1e98a1f045e25242b088428367069c025800f030207dc0b480bb10be30741b8816d05c21c8c0d581e114323fac72d82ab107210740d941e185c207844be88390b0a06ce637803c801f012c0fb8169034e1eec05d8539033e1f043df800f118200240d9816d033e0834020817f00fa285c72d8a4d186a0aac20181a305722282106c85f0372) (ReplayFast.packedGroup 6 0x3bdc3bd893520723ffc594404f911e2e5a025c88f000e04545d1802d265227cc658888f026500b64478007022a2e747f28ba3009e03f4447809303860cbc42089f3196200b47c386b70096082e60e90b08097107407e87db009620a4075875909222b4c37384c90a09012e20e80fd0fb6012c0168839251220b439882b9223e0b940a384e5062a205c1628e2300e6119442e402d883a20e494482e911ea1cc415c8151005a00342318425226100b642d802c838703f441c841d111e001c1708e090572070c35b84631f0e286468d884106ae047c11083508387107441c8e0905724a243ed86050bfe06340e184d7007a1d8418b820105b62172049c88f04160cbc049420b81fa013c5cd8779171e070c4f6404f809e2e8a056c77b1649013e447828304162e6c3f6804f015a3282027c7ed01fa1f6c02789ec8417082c5af8b9317363e1c2c385cf1432285c4cc832b11950a0e0038b90849b12b443a871f049a1fbc4b78d7284e33b9c5f640c3915e030a12fc465057d08c602f8a3683eb0d1452741e99722187c5cb41df9962460a0e9c14f089613ba0e4c839083a111447a82b90bfd070e0ff91192755058e2be849702c507060ec8840835b107422285fa834b161c4328deb0bba0cea0b1c4230a81055e2d0801a829b112c00d407b828e13ba026c269015d004e03d87f8801b107c1184007817621ec009888f065e03f45a28ba3029a2ddc168804d27b22e3c00684991396001c8a18a8d04160f244208e7d07f105364478b971746004c5a280fd0fb62e6c9ec8b8f1a5a1c0c414872f161605345ce8aa51c7a2e4a0a6c019071a272c532872c82532a346618094822f0b4c181400d8b36101c50881591056208c19790e1151a00344208c1d13e632c402e88671c523aec201821f14b903f69b280ba801b101c0ac81c30b36161419790e1151a21044fa89f3132e32c402e8d05117e219c4318deb1cf63aec36f86db001a289c3958963016e12cc3b58998801b003422c816281f33ef4238882c815b37d450c4059884600fc022c4c1029e2ae2010c40709de0244387401390f6008400986a700b20f9c05d8545111e01141c68141015a290c5cc8ba316162e5c5bb8b9304162104865840d0816163c4fa89f30e4234144cb805d0dbe44fc83f80f9000220cc22c897b073e196a056c88f0042004c022838d0282125435383e70176151420385d50a8e108c5d18b9d01272e5c5c98b9b1c7a2102037c14116be2e5c4208d991ab1011605d802100261a9c02c937c804302ec02283f7025221ec010804507ee11fc35180bb0a8a074c64793f917d20dd44f48bfc808b119c010c87b00420114447806f012611fc71a85c3015a18cc2e9848b05ce0c9415181f51072043c85c85ff01a212ec0d28510815b024c71a847f008a223c03780bb0a8a050405693431cde2104067c9f3196204ca056c14108fe02ec2a281e91082323c4f98cb101f9024e02280210176024c2ec8434812b3e6c43186bb1799024e010804500de02ec056809305c21ba419040938126175424582e7064a0c840df81f102e2361a049c82b02b213e48744091807e3d0427740458176008403780ed01260e3403981170042223c0378093019e11fc55d838d0176053407680730b363b5c0fd82c505264c2c11f83130122077c022882c812318cc04582710972025404890bb0a2217f20a6cabb0b9611fc076838d00e618cc2cd82e305de05343f1808b09720cc42bc850b003611d474d88211be104ce1fd8b96812702ec03780cf012604a671a8117a6863b5a049c88f028202ec994888f13e632c4067847f0126323c07ec55b1745024e44780cf08fe171c2e585c30ce2008417182ef011605c4416846f09ce15bc04940cf81da02b63f0885c812705044fe89af172e01d62b08704804321ec05680751c6a1f6412f85c30d5211fc0498021019e0b8441c832514fa2ad4141810f01a203f42aa878f02ad03f641c82e101fa0ebc0e48550804338d43ec825f07ee170c35386a3032a174c099905b1e1200848e89399235d024e05680751c6a1f6412f85c301161cd40499265019f01d405686a303a20fdc23f80bb0a8a074c647884113e632c45cb8cdd1745024e71a86a90d461f6412f808b0252024c39a904d03a20fdc2e1847f0ce202ec2a284110ac2210426189f508ea265c06740218d4611fc2848e350d5204a40e083f703a6045c1a98021035904a639a8ab91ca643142868128815b21ec03a8e3507ee02ec05693430ca102b603a86a307ee11fc05d8545015a07a419f42a3864a07d415141e987ee1a9c71a82ef0ad102b62a280bb00ea1a8c23f83f7067e01d405d83f71576015471a82e303d2053445b930b01590a8e15183248ad30b8c8ce82a383f60a8a2b0c6b90d762f6203ac07508cf1f2c42e407590f601d21fdc6bb1f0d0fe67c689f280eb0fec170885d00ea20e42cd8ac107f101d642e8075111e119a1fdc88f07f501d680b80748ab7337451e8bcc87f70fec037885d08cf1f84076819508cd0fee44783fa88232fa43bf8baa867f074442089f31962104419f8bfc8823323c66e8d2119410fee05d806f03a2166c2a2885d07f21f847848c31276e0fec647884113e632c47c38cdd08210fee15a86bb19863e1a1fcc59b0baa03b43f0405980260f9c1fc87e5093601641fd85d48ab3))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c18985d919da3e0c52f8beb25c63a2c332832b1262178476b82c900063e4c03e878106c225ac48e845713ba24544e7821904a2071c0cd8107055d071e40c87bd0f42117c28d410793fa26bc4f98c3f170a297c22b894f11d6199440e81c711923cac5ff840308260c5419e80b9020e1664316844f1a520bc408d83c107923622001c6bb114e000c552862d015d0cae01785af06222d4c1898beb06560cfe4fa82ae86574df43198ed70bb2297c676893100fa4b8c7458f83170a178419589990e7a1cfc427830b0ce2034c69d432b94be0b3c08b8b6d089e0ddc20b8a948627297c5f58ef1151a2f4442089f513e627f468d889319da24c465889af1c764b8c7c188bf0bc20d844ad8313103220742c888e103ce000c183877f119a12147b0884d0e9d0c4e02e8cb11bd649da17cc46306310ab62018d7484f712b408b415b800e27d44f9899925ea0b3c156412f987e32c420489e710cd04660f380be8163079c39f82f911c22662057c9fd135e27cc65889f519da399433a87bb0775028e057801a80f3099c0a7404f8b12013a017c12f000e028c0d9802f033e060418981ab0d0605fc03c8741021a0d0c2c4800f11820f3c42a8a0b126a046203cc02f02d205b42a7802f02da0c4c7be80a303660ca40d5818102fe05a408a815b000e1764263816902da1c6c7be81b306520d5c0cf868302fe05e41b281b9059202c44c48d03083a09ec03c80070b1616340bc871b033e1a0c66c807d014226ac4e08a1703c6079c0548f61047e211412b820912c21fdc180c4b10ee109ee003816902da1c6c7be819f0d06003c0d3813100120c045068de3251e24bc36286c30f3a1d2c14c80a111f5056e003871b033e06ac3418cd9055606442c388b3122e1b0443388bf0d8e23ea051c0a3025f00bc05d40a3805e1384017818106260454003819f03561a0c0bf816902da1c6c0978741021a1624051815a825f05b4263817f02d21ddc19581a302f2001c0cf82cf01c23df40b4871b03561a0c66c80df025e06142c6858b07aa09ec49989ab142e03ec7b088af0672103c12b87f31976304a195c16902fe06ac0b68f7d0eee06e40588179000e067c0d5868301be06141e483cf11820bde20b88c3224d02c6003819f0d0605fc40e82d1118202c408cd06702f102c61948983126a11e4505813110a60cac4274079918223d420b8735152900be9be802f00f22d441b48b1680f300bc84a83690231011634182f705ea26ec81c402f982e001c1899095005e296c5fd8ecf17d2134c7af861f170627d44f989fd197233b482f8cb1135e2e644298131109e0f241ea878b00f21eec47e852517fa14a48368da705623d842df804501be449c5fa879507b22daa017c313212a131c017861f186500be0588741021a36b41818037099a00bc18140b1800e21044fa89f313fa32e46768931196226bc1818f831bba00bc90f877317d648446028b0125c60ac47b0901910ae037c058870c805f001c42089f519da37747c18cb9103a0b4c16a802f0ee648442db431386260782051c00705a2028a19dc417118103861eb868d01c2061219ac6710cf206ea195c7bb0792011489343178c4e2c6218ac1491d2a0112189c31111362e620ddc41d088a18dc2c0871709de226c0dd43118ee6226c5cd4303800e480a118c841046200144fa42ef888a10742ff42e5800e2e8216dcea9133509ee16780df197224c41cd830b182609ec3a5884326220d8215fd1bd16a9001e4488006825f037c167897f103e340c65f8d09066a1a0434285bb062207b444f802901ee04ba15acbe916d645ac5c142a3824e4212030cf610e0a1c1c2a480610f290a4e1b48fda80db1cbc24f842d00d90a0e22193f684fb2c3c1b48b4884bf20e435b86bb083a17ea0a7c41d08c6053a052c5890ce602920a7c52d09de053c00d41cd883a14142778fa3238d070e04780c7904a031a0dfd2a1069104ce5a48587169503f62c48e988127084c12a81cc809f38ac42c899880770b8c0df8582805b495425a83bc800f21ec05d888f000e045401d888f065e024c01687cb000e21044fa8cb9009e2f245f985890ce616dc23b8e1704f9013e003803b065e2104049802d0f16013c5c880cf8ce6033a01dc0bb1746024c016878b111e001c5c88b97007607a4067884127f22e6439784f4819f1aec2c489f513e627f41588cb9132e32c445589af007216dc32988bf0aa6114c2d54093805a223c00380fd012604cc1db80cf183a0a0a067c1c304be04cc39787cb08c24acc7b88759083e39049cc81fd091a1b9c21684c9028e21740678fc7027e1bc2141c02d012604cc5bb425f883a20e447441c382661cbc3e580eb08524e647b840938176001c01680fd01260edc39787cb111e0cbc5bb8c1d08c24acc7b88759083e39040fe848d0dce051c06786b717462d7c0f48a22812700b43e581c3005a1f2c02290e51d8a107c12f80931a32099c2579168812743941e182610126217212fc7cb008a4394067831904c210a48aa41338f96011409981c388ca108c02c8add083d04ce2d082e921ca3b141e083c5083e109c130801b00e610b426482b4819f097c2778093899201ca025c3c90f2100b601680ba80731a0401c402d911e001c08a8ba3009600b407e888f000e2e442c4804f0d7619cc0678841065e2e741fd8b9b1432) (q (ReplayFast.packedGroup 6 0x126c3738145253d04ee174841706ee20e42cd8a951c4241e447484a51d1e34e41ef925d19360f0a091c9f319620ba41948867117e09c431080af0ce216b429f40038006033616883cf00fa27d44208607151a166c0e8805b8912016c06986710309000e1bb8b8517022e343bc8b79093215cc5848b8725622a942f189f316fa32c41d88a4d0572100c77540018002000c0f040b3a49a2642058c4070866074c18a835502ad027641c86310b3610cc22281ad0a0a06ec7d1408d882e375203fc6cd10cd000600180cd0002000c05d40299f064b8c74584568003000c046817f005e06441558f7d035605a40cf8cd90b5e05b438d87750002003c0d38009276a378c50c8a170d0e1a243568ced139e0a9c7c18c7906c2018c058895d1159000600088c10eee1dd438d819105563df40d5819f19b216bc08c87c50f861d2404e8a19142e28744948db919da265c4d78e8b0cca00a4473807f03460b3c4cc830b0b0a163c97d937b016501fe66c836111f223040c882ab0356067c0838179028219d403f85ef0276353204ec8671a8a100c0ac809d01663a2c1eb86890b1e2814091832c800306441558f7d0356067c66c82d100fa263450b898710ce22fc43184010ece05e40a08a0b0bd606d4494800103ce322a08cc38f0232281465888671a8a100c0ac80b30cea163c77f8123859e11e208cc84f1cca19c40724107880e0c4204ec7c30f8a0d843de838f130e22fc6a286cf02b2009c059809d031d02360018169005e02340b6406b80d6371436740f79d060a1443188650d860792046cf7d035605fc0cf85af0e361dd43bb819d037218cc046800f034e00240918ef5071e03dc5058a0d140a1ab44978cb122fa31e44c38e5b149a2b54362874f03da046207bc38f033a17640cf8cd91f064b8c745860b00c6115c491896501ee286450b89c3139e45f463c8ff319fe152c22c84b081ef261c72d8a4d0d8a041c36f840f034502360bc877703721dd40ce871b02fe067c66c878b011a048c1c7819b0d76399477a911514161fd43fb87691266285c4948867080608940d182cf00620cf436d86df01ee11ac48f81e711ba0c1c13b8254844b06c497585790661048e0bc877703720b243ba819d0e3605fc0cf8cd911820894168807d2106035450b8a0b130e3a04494897d1916078c0f3813703460ddc11f822102461aec2ca88bf04ad048e2ec85af0ebe118c2278122826f01f449984b70ed24212091c83925d642642104093833e01f450b8867026e100c97581a2811b1e2c3bb81b90eea067c66c8749011a23040cd8093141628144948cb114a2063a049c6bb033e19d466c808d11821f0c3e2871b1d16214c07d83c908ce36e40c78a17143a26bc0918543010206c40d182cf012625f20d8c2e910723db41dc8e54824733640cf86750d7601fc42b86df1b4e1c240d7812309a211440d1407f80fe06c442b8708831f03ec35d86750f861f144c388bf10ae063c36f89a908c9119e4d68a19130e22fc42b86df08cb009c384408d8f861f1403e808d142e03ec4c38e810f7235ec36f4007800e144a225c0070a3d10fe003933a82bb001c0ae4065800e019203bc00700ed0a9e00382a6886b001c21f4427800e336a11ac00704691096003892c8827001c6ec4411800e41021fec0071da50fee003915287f3001c91441db800e076a1fbc00723c10f9e0039210876f001c8b94085800e02121d7c00720050e7e0038a6a8737001c60441a1800e06821c6c00716e5067e003819e86a7001c5ac4351800e2c7a1a4c007178d0d1e0038c02868b001c5f84343800e304219fc00717690cde0038bd68657001c35a4313800e0ff2181c0070fd10ab60038b3c8543001c5c5418f8d7632c443389550f861f1433a806301f625c436f8e83031e0c0c23c419b8b3602cc18a89030856066a07dc7c5120102361e782d10d12036c0c2400380062e6444280031732226c04640e5880e0c540598473007d02360018b99000e000c5f48bfb17fa2fd45a88a5b005e0234546914b179e21042f189f513e63bbc3f68ced132e01f46588b8310ce351420181590166163c2d840b3855e0c5487392690782098417880730852135401f408d800e000c5f48bfb17fa3b5c164837510820234057c6bb015d0236003800317fa2fec5fa8be9005e0dd442089f31962261c5a889f500fa2e0c61f8b170ef6166c2ec8a5b01660234188881910361d945b580fb09020cf2059c00717fa2fec5fa89f31962261c4fa8ced1d16273c52d935b17ee04c401b886310ca010c04386c50542324a046c00700062fa45fd8bf516a200bc2d78ced126201f45c182af062a0c448738b6b0fae26640468337000e2fec74589f313fa32c461f89af130e0f6401886df0d5e324c471890f1f261a1c0f7884f1a8602cc07285990c5a113c83682f102360ab41e04311855e0c5494f4003800e0c4400187410a561dcc601810d006e0d1c58c4093859e1c6c2f0860b114e248c0f3809280074fe43b980028607165433a84fd0cad0abe26c87cd00b1094633a847884331adc18c41c7862a0f043c8890308c6066e216831880070c0c1888c05067e0c440018a191a360aba001c02f0b5e0c445a9831317d60cac9be86331dae01f45c2881d000622fc0838b6d203e3104157410786ee105c12f84b91529000e01785af0622) (ReplayFast.packedGroup 6 0x5b400081ed019501ae05d822d02da06ac7be8cd9033e1cec044838f00d6064405f81a7001e00249da87231432285c4e18ced139e3a2c021808700b61e7422b891d138e3fcc67f84ab0f1102fe0ab80b982e2063a035c089071e05b40d58cd9033e16bc2ec823b0276068c0c482cf034e003c00487231dea01ac50c8a171b7225f467689cf1d16010c043805b0f3a1e6c031891d08be3fcc48480b9067901ae77a8723059e261c7418a4d00d6103c357805b14162834494897d125e3e4c3ce80bf04ea0f54183405b9d16010c02d40ad93ea27cc6768cb11d1603da044c2c902da06ac0cf88c100fa285c044819101374ed46c281a70fd60302044c8c1033e01f450b8e8102da261c1e782d90b5e176403681a7001e00243918feb149a420c25b84030816282c0d181790d6624a44be92eb130a113c484406d8b361cbc3e4857308c2129424d80930dce1adc35d84d500f5000e00181a0804b1adc7c340038006009478c405f833605c40e78821033500960128a8d108227cc6588003183a0004858805f068a01b4091405f80063074012805f1de600045468841216227cc658806d151a21044f990bf19621dec59c93b5165d01b63e48089080e0394157806d09aa01ca02fc0031de639dc00084990ae6000c60e8025151a210485889f3187e32c44fa8ced013605c402f819b02520a5c9248245015a0b3c236935e833712642038ae11e0620a4398840502a2299410183dd0789026e24c832905d2105c04d8405039e07545514025800639dc0018f19000630740128f10825f1dec1564025800242c40f68385000242c40cd81ed004a08944fa89f3042a04bc6768cb100be1eec74582451256213c4c380ad07aa1a1c74183d9124104be00090b103da00940cd873b13ea27cc4fe8ced196226bc10a805f048a261c0568e8307b21b3c4ea812f03ca39946558da71fd614943e341e593e632c44fa8ced048a00040f681fd0e621ccc0a881e5258909167458bff16da03de043804301ee0d820fec0010b361d643ad84a5093607f453290e700e60f146648150804b166c0008329082e0744420809b004a0fcc47a409b93e632c404d4025882e0ba441c859b11ea4a2427b8731057200342d680251cbe118a0cdc00103da066c1c280010112286468d8225908208563148fe706cd022635d87c90e5e33744318d4508061fac92680890406184c73482f107be0f020f6c59b093218cc00c83b1219a2a645708bc3105212ec21e84048007000c0d0418f8f920854097c4a505e1048e1a383fb1cb60e6a04dccdd0d7619d422a400380020b240018b5b169e026c5a585e30fd63b8c060c72f0f9234b4187409b80062d4c04d80c1278d03365a08b5306a62d0c7a691b70812421477c878b1e8e0e94109825281832d042cd8b5b00020304319837916864334097891881370004025d3c7003f20e42cd84990c66026c00c818f178612ec21040038002000c1a18347003e0fec546884113e632c472d839b0e5e1f24696804a803f000c1a383430002007c06683f70182012a066c345019a15cc1cd8351149a32cc552401f868e0d1400f80cd8932012e3bc833e803f166c1a3857307360d4455289f3196229342018779031e18cc19f400385920004001801f019a012c0b88a8d108207b424d849305e208548c98225024634e420381fc842b1f24474846102b107b60258a8d108227cc00180cd0002007c16485732326048c6808407080606540f683f30b9a1cc426c8224809703340008003003e166c0c4804b2326074442084930936007c16482251a7208540fec14903f9089617890e70592118410a8151078a1e441e0930b050609b20fec4d50121012e0669193019a00040e888410006007c0c482c903da20a43988733080a078c0fe87530096085605783848097054402584d509b201ca025c1d1054a0f4c0698463009633020f6c1d1108227cc65889f5126233b400087590eba1eec0f1884f0ce20a940698fad1a860c2c5b68b6916de0b3405781e58fda116a0c4c2c90e5e1f242b98461094a126c14482f121ce1b9c0a283c100aa110c12240cd8002000c00f822d098e12642b980c1151a017c42089f513e627f461f805d1a1203346028bf31642302c5ec8b7511ee1c8c07f86bd059e0cf44cc8e250426164c0c440cd8002000c00f80c1151a21044f98cb113ea24c40b884990ae619f41648123019a20a4398840502a207f43a986cb10ce218c20187eb0782205c2bf90e682472a3442080af1a4204a2066ce13093234b43ae882d1a72078c16684d50616034c1c440c18cfa384c31983b1042a026c00c90cd0e6234e47ec90c102ee17fc1ca8073120613644d98510803f0b2400f92a700fa27d442083850c522edc5d7813716c1016e0438360803f387c24c857300b62a3402f884113ea346c03e8b81171a2d745c3801f16f9016e7098633042a026c02d8d39079e05dc5c08b8d161201cc3168aa5015e1362001c2c900020ddc0668003082e0ba409d815701822a3424c8e130cfa210420289fd03fa3424365918502462fcc6058bd9030e074e0e788210e6238840a8924e839f34b47208d3902924a7a060c1570276105c1bb82c900aa065412280f32332073c0608159031e1d5424d849321ce1b9c0a283c2831f174c54c8d391fb222843ac41578e5e1f242b98461094a))) (q (ReplayFast.packedGroup 6 0x23ec36f841d06321414167896d02920ff47ab80730a3213ea02cc2c90356067c341816d19b21cec39787c9005a068c16780ad00b20644155809f051a218c051c4030fd6028a056c0ad1432285c49a8ffd000902b635d868310c60eec3f58501135501663e4872f083a00e41e490e7065a01640f185a48073107418a80511d8a10ac231828912061ffc15b402d8f921cbc16481ab033e1a0c66c873b0112064415585870102286450e828d126a22ec4d782d305aa3fe401c802c81030ca41c780ad077609444d4404f8356067c341816d02fe000446081d705a20f3c03e8967141628340c28a1703c624bc06c8e81130e1c040d380090e463fac5268f570191002e00180010e76002c6028bc906862fcc537841316b60db42698f5f1ec62e344fa89f313fa2e8c65c8ced139e417c61f89af084e214c13f83c905f6021460587231292054c4e9894d12d6210c027858b05ee2dd4109833920ea064c20a80810fde092c6b940858f1623f429285290e0a16dc35b85850b120142005c00b172e000c0058085022a2e44172805b9082000439d8b01168a27d4676868310a609fc4f98cb113fa26bc7b082b1197222944e7838f20be0bec5cd80af173a460c39187ed1fd6016a057c9f519721e2c47e85291eb616fa042cb97022a21044fa8ced168a01e460d82e480f30d2403e8b7a8017000c000800b071e1be403c8ecd108227d44fd89f3197233b44e28cb100ba07d40428beb169e0d145e68cad1bba32a482380af01862da40678d2117da1c8c04389d3034a17849d28116819f1cbc3e480ac818721044f9805d196237ac4fa8ced1bba24c41ec85dd134a1db2057ccb90cf235ac00240ad882e02b2042c00300f23b3442089f31962002c37c838f0592000439d80c3010a048c28b80af01062d2a042cecd108227d465c81f513fa26bc4f9805d196233b43c587c9019e03dc1a3833707f602141c68869117e0ccc08040f7862a1a0c42983bb07921adc762841f00a1030e001800b0df201e4766884113ea32e40fa89fd135e27cc6588ced0002105c06181230d062c0428b885304fe2d2c5e88bd307920f5c021925d00c61de40d788f08187105c4f98cb10f161cbc3e480cf015b028c18a87eb253e49144318423083e086203cc00300f2286468d806a80f3002c00186f900f202b45f68d2114ae0d145a78beb04e221940cb8115108227d44fd89fd19da27146848ddd0092021c3328361120a06dc0618b69059e0f644e9887301cb210c1098cfe818720e47b68b1518d64af2056c6f900f2295c1a28b4f17d6000439787c9022a21044f98cb1187e02245b482cf07b2458405686790b1208c42a98f6308f502b62ec841d062a16cc20180a30ffe118c0a780ad00a1028e18a92450f661ec41f084bf04ce10b41ef80a281131f24161872f082e06c417b92eb0cb205bc27f90e680f3176416480010e76187c42089f513f627cc4e28cb1187e02241cf8353068e261c03c839b0e46396c7f58a4d0d8a100c066838d059e407c06189990d6633fc2c589650ef212c2066c41d10723db40d882f725d60ae487384db097a124423a407993fa26bc4f98cb10c3e1e2c39787c9019e107418a80790d6e014427780ad863214c4873407990c60eec3f5867100f21eca044c9fd135e27cc65889fb138a27d46768cb90c3e17641c782c9015e41bc34188a5083a1eec15888531ec20eec1e4827f0d6e014417b808316aa2d045a98723149a010c1ec80c3119e1acc67f816712ca1de460a85be810727d4676906f0d06214c13f861f13e632c44fe89af1ec20ac465c88a5139e417c17d824500be1c8c3f68a4d00b7274c056805b11f6162c4b582991ae5017e30f88a50d0623f45b7852920da0f642df80df0f29014618a8319085210b417882948017000c028800b1d9a210402f808316920d4c28b8b4a81073b3442089f300ba32c41688089068e0cdc1fd83491e66218c3b5903080bf2dec150851716f901465a7834501122e02005c00300021cec028800b146e2d241a98b5316862d547af86830c3e2c044fa89f31a3614843cb87bf19da32c43618f770f722932005c05f01120d1c1cd83490c3e21044fa89f313fa24c46588d09130e3a047308a4d01061abc36d83f70ef2244c47788c500160cfa02fcb7b07f20a841c08a3f170a2e1c7af82b10e4627d44fd89f3025a32e467689c519621b0c02d8853149a257c36782fb0ef20a7453c899880a30b2400080030e761e2c39787c900a228dc5a4835316a62d0c1bc8f5f0d062c0405789f513e627f41588cb919da25046588c3f135e3ddc42989871cc20f241e880830d5e23f449188ff0a5241b406685b7035e20742c6925d027a100c21083ab049205ba028c0010f921cbc3c582c90e76017c1688089068e0d2430f884113ea27cc4fe80cf126225046588c3f1a1210744c38e811cc2020c35786db122623fc47788c501ca20e4005830f0ffa1ffc55c846302220fac302400b845a131c028800a81cb0e341fb8ef9186a29041d2400b85a21764116832906a240a41498dbf0796042400581ee811301f44fa806b822a210202fc00116f60fe41c08f5f0ae627d423b8cb91db616fa001c0030176000c000817f00d6307446081b902da06ac7be819f0112039400780091dea017c06540e58372030639787c91a5a032a044c8c10372) (q (ReplayFast.packedGroup 6 0xcbc00b873b037e000c0108a3716b60d4c5a78b53160a0de40ae86bb0a421de449a8b47003e09f412085891462194c2db812701ae147422983bd0e0e121c39389a912ae08bc12840218006000400b836916422c541a88b19145e1aec33a805b022a09f402887791356285c38388bf0041000e00083570366005c0df832f0592028c41c841d01062d4c025800300aa063407984630bf617fc088917a800700040d9832f037e027420e83570592028c03080030572044404f810f091a01e426d8421003608849fb875904de202c92c40a3843e42b204fc11105721f2455c8077097e1ecc2bc8744800710740d988390006118c302404b80020cbc0df804b0365020e00081b3065e005c0df809d06d22c8458a8b1900b60454041827c813b105c066408380020da41a88683008a28bc20e81bf059206cc41c837b089628ac50b8a0b141a1de44c38e611d0224d44978b0d0db61b7c0138f8b12da1adc030860504be04440418b1b0f922ae426f8761097e07cc08740838fda1c8c7ab8d73049e1c7a03bc7c91572205a030c4b909761084975405b80020da40df832f0366007c009402780fa285c4d58c270043009c030401d8222144200bd095000f00041b4812a80070cbc0d98ad9003a1d8c5a1400180b602ec001888300b6000c295810d0e8200040038a8d1082005c010807700dd005e3a0833707360d1c2c7872302b5001e02d82e500b6000c295810d0e8200040038115108227d400b8077010500ce33a8bbc800f016c0008003021a001c9e880330001001e2cd88350e82019400b89f51082181c0e885a9003242a4512817d10521cc439982b9085e001c1a7823d02d5020e5c881e90b12020a042cd391d3a01ca041c6791b6a08c203cc4b91d3d009601290be80b72214001402193ea24c403e83a317022e1c5be86b9030d000e00180208073067c5188983139a16240b68cd9034e003c004872319ae25ec3cd83d507ae0b4c077400380722e6c0018039279d004e3bc8b0c8007000c01c8b448007000c000803900260b9402d86790b1236d4585405b87fe2e42028ccb9022628c2027ca031081004e0098021807202ea009c003009e000c009889b1689004e010838f002600e4028805b17360b945c88a4317260e0c5ce85871952086c39187ed122e27d44fd89f3206233b44e28cb100ba0b4c16a8ddd010e06941b0828119fd016e01c8b9b00720b9401c93cf002600e45c8805b22162c2a02dc0030c6e00040098021007201445c881c913e632c47c389f519da377461f89fb138a290c5af8b9d23060b3c1ae8049010e274c43980e506c101460018001004200e4028801300b62e4202fc21b1271016e0ec884113ea32e45c98b0b188e3c02028c7c9062a1cbc222841d09de0c6433884370876083421483e104c20bc43f5887d078e0f2420190710dce076a010c0030042013e44d8ba28043000c0f080210026000c44d82e5168a2ddc03e89f50381008601c82e5009e3a8c009803905ca013c953807d13ea0082027c039168a016c01c80030bb2004c37d804f00a201f450b8f8700f201f450b893305a2323c02f8b6d1a2e407c8b086d280f318dc20e8445107206ec0d685ff086e10ec0e28eaf0631016e01c8013009e016c5cd877b165a442c581405b8072004c027800100061074028805b1736017e09b8b5e80b716043e4910f0e5e18dc41c8279037a2ae407c405196f6442c584404f800627d46768079066a48d2010c2271081004e01c80bb000600041ff91930072000c000801307fe00845cd80258ef61de459540218866101c1ff804f045221044f98cb100a2008469c8149004a13ba010c43308c212940a8802080a30ffc02780b10171013e219809d009d004e01c800300a200041ff822910822d1400982e480a300e4001843300020ffc203844504ba014202ccd3902ea4282028c433009f18c422281cc8073226c001401393ea01f4953400b8cea27f44d78d0913e632c468d86bb052e218c45f82b11ec22434009812d0a41000e000800300163074027817f1efa02ec0c081ab033e1a0c0dc816d022a00e40d3800f00121c8c837928f141628345028935138624bc6588f8b22fa261c9da8e5b05321b1447d820f059e3d5a01cc1ab033e1a0c4608cd90e7600e450c8a17143a24d4676905f135e41bc42983c907aa021201cc8c10f921cbc0d5819f0d0605b439d898700b2068c1678e8301c2014401c8191013e028c6c240518b121aec43188bf0fd61ec4279810b0ca60b6c3ca4039883a0c5401c83df21ce0f8421187ff05f100e620e8051007101664c38329019e162435d847910ce22fc4d4910511f5014602882c108c5013e0278ba300163bcc001800b009e3d1460e8f110c3e016c5bb404f80163c640058ef300163c44001800b183a3d1430f884100022c041058e7713ea33b43418853079209fc30f8cb9114a27f44d789310e763a2c042804f17fe2cdc4a48b1901be1534833404f93ea32e4676868310a60bec745827f0c3e27cc65889fd135e3d84158873b009e020c60c805e809f27d4676868310a60f2430f8cb9011a299456885bf01be1dec581400b8006002c7be80bb030206ac0cf868302da05fc0008115009e0e3c02c81a7001e0024391906f251e3bd45058a0d140a24bc658879d0f36261c6c28e5b053213cc0c886b70d8a) (ReplayFast.packedGroup 6 0x31047f4400b9de217b2001c00500162ff45e78003177e086c28b889b17d1000e002800b17fa000c44d801f179e1b2452d8be9151a19d44208d1b0a41000e000837105c23a8400584071136007c52d8005179e2e0c5fe8bf517d22a348a585e310821fac3fa87f71dde27cc68d8e95196238ec29080030ce21a1c649827300e6108c08185048017001487b8773180a2f440058bc10436145c44d8bea801700045e8837105c23a840188ed726fa023c29d8071163203740f586fd00162faa018c00106e20b847508bd1080e3b5c9be82c9011e15fc0388519163203740f586fd17d63bc44fa89f31a36178c71d8ced19621fac96e8003117e205c79587cd040d009e3468f68800b00e402d80270bb201b437d800517ea2ff45c18a5b16d62efc02389f513e632c461f80450061011e98188408063102416b8cb1187e00c46e84005851e01b437d805b004e17643b98a5f170a2f04040884113ea27cc65c8ced00fe4b74023800481030c5c5e0407f970a2db420482d7196230fc2f68031a03e345c018407d803e28d43458a3080db007c02d8027022a21044fa89f313fa32e46768cb1187e26bc0368bf517fa2fa45c18a5b16d648345df8ecf1cc23a0c4c382d7210a3be43f6885302ca22bc240406d851e009c3b98a5f00d900c601886d280b7016c5cc93f900b7226c02d40478c4e162433c8a310e42035c023405b80723b5c9b2800110720b8401383b926fa0b2408a8061276e21044fe8d09230a27d46768d1b26fa20e4013806d17d22efc767802f160204c420e84630f761814088805a80db21044fe89af13e632c44fa8ced197227fc3b98b8517d62f0496e8b010d063ddc7408f6125c6115c1b087470e921cf436f84010b6e219440e884305360a7c46d405b9572443400d4051885a15b2013c0271dad00a6318859b0bb210cc0148d3a809700040fd81f10d421562013c0010b36009c31886a526fa07ac2c0807106620e849b24045802e1dcc2a98b6b241a0b5c2049085016a38ac3944029888a06f48b184ee804f00e476b802726ca01140148bfd06ea0ad2014c0010ee630145f58b19005218b404b40458002009c9be81c3008713643c14039887e0d1a013c0271dad00be00f8bfd17d20dd4016c6750a1d00a63b98beb163218b40054027a6fa4d94000863310720b8404780610042125485c8df1022214442ae84e680430004319883905c20ee403084631be1007e1798000803b10dc3e98162802f103403f40139cca213c33c8bbc800f229452540038da2103443340018002000c19780ba8007221400181e1002e000e00180010366001c0cf817f1efa05b40d58191055605e40a08365037202ec009801d0302037c3418d8d198a260c4608cb1005a4ed40d3401d859205b47be819f003a33b44e7807d118202fc0d3800f001221448be83c9250d00760c881ab1efa285c04d401382fe00040b681b3005e05a43ba81690e3616bc05d8cd9033e00744608013034e003c9da8a1719da0bf417a82a6803b1c6c168807d079e06d44d58a1710ce327c3f3840112b2282c29186ad125225f42c9872b03ce1d3c18680db01f5004e38d8329020e046433a858f04a21f0c3e28a051d1600a4429846705ea25f2003c00716a64f1c00083570366000c0038b5316b61dcc5a881bf065e0b240518b0516962d3c7608353146e2a3400984990ae60afc7d893b51432287445d89af003a0ba420b801f0316074a00fc001065e06cc20b8b4f01ea0484450871302ba073a00ec001037e12642b982bf276a285c4e78a1913860dec00e858f003e135426c8d3902ee01ca00fc7231c2600041ab81b30592028c7cf83891f5a008400f84a309ba39243b840218e62151c27792130ac61084450401f893234b43dd8d390f364494074401da76a28744d78a17139e286445d8723122e3bdc2f385e51b5202dc16e8121049a19d4389401396962d3c7608353146e2a3409981a904fa1a0c290868f11764ea46c2400780062a34000832f06d2001c5888b1516422c6400986bf00020d5c0d987630592028c1b48a2f06a2007415f93b51432285c49488bb19da112c7458087008619942f088e7003e163c010858704f9008640e82e90b5e126420281e325f6073c186873107920544893401f9dee09ec2f2401d898e1afc0008369145e0d443b1873b059206cc39787c91a5a09f42c380450d060a3445f8081004e0dea001c003003a078200bc017000100760008003002f226c1974003800206cc001817f1efa05b400b817906ca06e405d801d003e04ec37c8089022a037c01c401f80063df40d5816d002e007435d819f0cea05fc000817901760d940dc837b03ae0f3c5058235126a00247fe806d030100760008357036605fc0bc8365037202ec16480a30b4e06ac0cf8839013a0dec00e81810d0602840f1823f048e088402a846300c2181488f8111021e006c26d8078803b067c03e8a171d02261c1e782d102f217642d7806d0476069c00780550e46293442891990806102c50581e325d61b6c494897d061a113c06a8906802f000c0d5816d1efa05fc00081b3005e05a40bc8365037202ec00b86bb003e153c41c80610c660cc485c8df10af2007200fd2eb01260cea00bc17f000205e405d8365037206cc2a7883900c218cc6f88463077203ac22e84d507d1000e00081b30652)))) (q (q (ReplayFast.packedGroup 6 0xb8404784d90a760b2424a85d5007a0c7411f821f0066022a01ec0010a760b8404784d9092a175428a803388d2151a003c003000e3a1c00080070043000c020812b06c6129a003c00100060d5c0038ed700da38442d3803c800f000403f8045000601049be800105c220e41dc808700820b241ab8061000e00840198c3100d636b401b8131140a32c44aa93b719ba3bd435d8539099a2bca035c06f0f760aec0354087800220e472a83ac80df15e43fe881680d700043dd8e951cca0fbc50789af276e337435d84030e0e06bc1354021800218cc037400780020184263804105c220e41dc8357083a008423186050222006c2a1857900a2021c3f58565000e281415e8130800f30c46588dad00d6282c49a93b7000e00044e68c89196220e42ec8e8110ca100c20587e7152a0d3436d896d089e08244b184b10ee22ffc5e08d73073a093c422897a810f000402882c9102e15b41d7853309b60e5c978921280d700dc7bb813110a2104c341923d0d0e0f447408a4b00d501463fe80508107031c000407f907e000a037c08f0afe12542734045808a440a035c3610f72159a019c6790065017e000837d07da0c7c03c81f103f60812018c001083e07c4697400b9082006454640038006002c172401d80d60122001c0031106002c9e880030016017c037801d00622722037c00300de1d02018c019022a21044fa8cb919da3cf43dd803080bf0004005801d00be00940ff855707324eac2088731076e12746f9405f8016007400189c9009f000417081ff0aae0e649a693ab06e6284c1db817b1dd601cc21782c5100215e411c403180021d046f9847718da2e42014d0d1000100769b2800b910a000e001800b05c9000e0058ba300162e6c0058029191e0074001803100022ddc5af8b9105ae16243bd93a1165222e45ce4031801600a40018b7716be2c2c0188b9300324f3a014c00b173600740058003005200045c884250ef62ca49d583c91616189c6b740298002000c2ab800b13d900760058ba300162e6c005801d191e00a4027805f03be27cc0e0405f8002007402781710052002c00188b900ee1fac6508a191b72346c02f807e80ef00043e4872f097e0b9c41690ed083d013e005801d191e00a403b81df13e6002c02740778002020c005801d191e00a4001872f0f9222e403b8a191b72346c03f884100f71dec3138b0280ef111420e85d90df632847148d170fd61fdc25f87b30f621b4c211842d0306006c132825b041a01ec039401d80162e6c0058779171e1dec04380830052002c0018b29000200740ff837327564d3469784110ec207641e480f11ade19c4048401d8002160439787c9003a15cc1c5875b091a01cc0fc80e7083e0d6c09f801b044601da043c0830016000c3bc877b171e000441c863705de0ae41cc8b288053000c04182b323260004005808300060acc0148229108227cc65880250aae22e46478b9b194229349af92b116de00c458d40838342002e001800b0105001620e872f0009020e0008347008204ba005c001001630140018041167d016e44d805b002d01e60008429064d011e6f98000802b360c000400b8006011c00a800b113600040208a8d108227d44f98d1b197232c402e855b012a10244308079010601ac01240838002010402480fd0e3a486c452802c80f32da451d802c80d7000417083711d4210c424d8d391a5a15fc191400b802a011c44d8001000601040128a8d108227cc6588c3f00d60124071800b0ef61da48428b2480d700040208025002e1264071800b0ae61dec92440538002026c21840498352014c2de800100a60dc41f6843122ba0bfc398848d09e225440418758802f00041b882e1080e3a8469c8431093613642ea844703b900560008015008e000c02080250032226c00b806a802b000420e804700061cec02080251136005400c8115108227d44f989fd197233b46588c3f1a1226bc03f9185004e01e407a80871de63a04580868310a63d8404980490a521d0c58d811b0b7d024e1e8836111fa0fd42b3408780021cbc3e4838b0ae639043ad848d0752021c0fc80e7028e034203ccef907e23e2200cc001076234cc00c40158002226c020801500f101fe5e08fe124d9005e000804113fa34244f98c3f13ea33b465c8d1b0bb2027408a8017121a01fa00bc9f31962005c14b809316d1027600080411e8a28d41e483a701a6045451840238002008c0fc8acf05ce46d407884ee8113401404e8089031a0cac0e6409d8002401404e84972066026a04ec001071601ca04dc0710e5e401421190b2812727cc61f8cb113ea102405a8c3481130004038841d0e5e108c90790b308c6008c8198d250a09021e0008d3907da01cc195820107164f143b088291bbe024203cc00106e220e4020841d2086014c60f8757046e0ae424684b900f239043ac84eb09b60fb4041c815069501fe0168b691f724212016c01f005901b600080410b360b841b88ea1086234e424d9033007900a63188445005210cc0e6401580020b8441c83711d42410c2188237002a136417684690be62b2202dc0010b360b841b88ea11a7210c426c85a2808f000c022c001170a1dec0208b26800b4994000400380062e649fc800380720014001804517fa2e0c5e78b6b00622c5a022c28f000600143b98b8516da2f4458c80318dfa) (q (ReplayFast.packedGroup 6 0x32e45c88c99012100be001806b00be0212015c00301b60354413873101e200ea014c019022a004c022801b000601b499489f5197233b45c8802910a60f2403f815f00ad00a600d80191e69006e44d8013003203dc00d8003015a3d140128119071e3bcc08a88410d0627d44fe8fbf197233b4684890d10a6213c13f87bb026a00a452a852900f900a6001805300da00a407a807f02a2012406340298006014c03680f10052046c0504029800601b4069804f0b7e11dc202401b8026000c056802500a61cbc04c80e102721f2472080cf1c9a01cc075804d028a006c071844100dd006600c80130006040c4e4401d880e032200ac09b01be34e400a40198026000c056802507fe00647798a8d003a0394743800b13fa3efc684890d00b9004e9b28885006a004c07b889b007200d460b8ed7005204540988cef012d004e01c8035182e3b5c001838f113600a408a80130a4e03dc04b89f5197233b46c88853109e14a40764013807200d40018ed71136045460b802900a6001c17b8589012e27d468d8cb919da00ac52a80130e8e00ba01ad3651dae01a4001937d00da00fc05880d701fa05640f58885011e15fc080808b06622a34025809713e632c40748053018e15ac64d8155013e045c9db84031a81008601080348077044402f8d39020e00ea08cc003015a03dc743411789b211a4282403b81de011c6928090801b101c01d8ae10e620032081c04502320d6469c809b018503de001805311e603da073c315000e00d4893817080bb27cc02e8d1b005a15845ec8a8516e90396203805b02e200ec08180df0193047c2ea4069821a000c0648123009603f4074810102e201a2059d24d0166040404d8e94802f01b43c8801709dd02ce92681171026240c080809b0165013602980e508360132046c053011a41f407340998832099c07c404b800601b401f80b101d2014c20b9127013229c4119844d19361c540254123800601b404787cd0245049e64d809e8247166c00180c900da014c01f82c901fa023c0808113021e23d480e848f0a0e11d411584b903ed047e26c84d501860124039403b80da101c41640018076000208dc4e3000104661828000822f132c000411389d20002088d3ab0001043e28a8000820b04140004097812e0002085c4ed000101a6034800082133b7c000410791720002081c785000104064388000803f007c29040fd850e000207cca97000103de1d3800081eb2b3c00040ef870e0002076c01f095103ae17f80008083010400040e98612000202bc0570001039e849800081cb0ecc00040e3986e0002070c38b0001037e699800081bb039c000408b8116000206dc3990001036663e8000811f023c00040d794b2000206ad34d000103466d28000819f17a400040cd803e233a064d2d30001031e93c80008187467400040bf87da000205cce11000102de8228000816b415400040b19d420002057cabd000102b669f80008147344c00040a1842e000204fc9a7000102761b88000813703b4000409585c20002049c01f06dd01fe192800080f30c84000406d85c60002035c3e30001017e1f2800080a70f6c000404f86360002024c201000101160ff8000807f0df4000403786e6000201ac001006a107c700403580020c541348ec50e6e41143e684ce80533b3c3b983e6804305c4003c001083a0f6c17181c6800700040018357000e008408f80c5005207fc9a693ab082205ec189828b014600d4000934d275605ec82583b703fe10446f9804f093900d60b080008063220c08a402980422e649fc8021910a001e0018007018a001c01a800100620b84003800306ae00845cd87730ef22e3c2c08b9900524eac45c81ff269a20841db8a13230e05ec0398eeb04420b1411c8439101100d608f80028063001c0d04021800214f4003c0010006001c1a3835106d60ab4020843e802f11240a640079136001c00b8e870005005e0008021000f001c00b8ed7003a009200bc00100824edc000801f000e005c0208a8d000630c42b0867500620f342908527025624d445d8a45023a28c460b403180020b84047800306ae3a8400380170082158433a852726fa163c2bf80311b5a00dc0988eff1dea445450292b1142e255429c855a8063000433a82c91d2a01bc21088170fd602546cf8a1d079226bc4d381af0e25005e0188007006a005c0248024807b000420f82e10f921cbc0298e0907de4e0c190807901cd00d676b803180020104618800100824edc000804126fa0004003804100060d5c01e81a90062149c01f8423006900fe35f806d141628145078935117632c44d78d8515e61a0c304403580e20b243e6806f006a2084267939913f100d6175803500fd00c600080070082000c1ab803d03520b2454683ed00be01b45028a0f196226bc01881c518e6139c2b78579084201142264031800200f401882c905c2024c035803e812719c41fe832b02e60c0c18c86b7077501b601b813120de2794767403f8062000401f850501321adc578405f8002010401e803103520b840368429085a31cc26284e7102201fc410843500bd01fe00082e107720bac0e583ac80db00041f6803100da151c1d3406d80020b8421a406b80020fb498c84350a8d01160d7870b0e1a1afc90b403d80020b8429d808f09b200cc0ca81dd11463c242a340338002) (ReplayFast.packedGroup 6 0x69c00780090e46006600b8001000601b40c0868320de4a3c5068403125e41241df4005800200347be816d118200140d3800f0012004e0098017913606aa009c0010016000c39181810d0641bc9478a0d140a24bc658879d130e093c1ce87e7108a3bfa002c0011182004402081b91efa05b400281a304c6084420483b5000200443e4872f001a01040dc8f7d02da1fac3fa87f70f661ec425f82490846226c000800b000602fc4608005034610241318181083a05b40d5868302f204545478933126e36e46768941135e007c7bb83ab01521adc357808911fe008c055813c801b000444d81ab02f20004001801100b601040dc8f7d02da004c01081a7001e0024391800d251e213c2018a0d01f224bc824400d8006002c391838f0ce21a24343800d142e33b44e788510f3a09dc066400d800201b472d845b0d6e0524006877d1a722084696819c8027000400880410372068c1af816d04223df44608263081236ac06080088023000405d889b0006002c000801102d23df40b681ab0cea1aec00d8013071e01b40298017030216240528983140a41bc9718a350f8a03340b38576802f00040b4853500a600fc07e811301662ae420d80e30332027a009c001000605a400881ab0cea3df435d801b0f1605b446080130302162412180170002002c0018f7d0356060404a85890d7619d40b4871b022a00b40a58179126a25f400c86771462295416f82dd107211f4297871f07721f144b780871c86150c27e4025926a00b2009c00102da004c00bc0170371004e001800b000223040b48011035619d47be86bb003605b411680130346098c12184091ba2165c2ca8a19142e36e4676911525c63ddc96e80fb06c224ec38882131d660d040498121024a2b9a009c00111820254009808f0a32006200dc00100063df40d380091bc50066000800300163df40d586bb0cea05a438d81910282163c0168917117625f473c8143216e0b7425687110e5625d43f3857510d234c403a4013812a023c3e68071007e0b2441c83b9010e1ff42818ab10f69004644d800b0002000c0b48f7d02da06ac008801303021a0c00c8a17116633b40c8800702610066000805300320c5400380e31aa2064200cc001000601b40b681a7001e00240988a4d141a100c4978393077d004e000816902da14d400080110026068c20385af00a601b40b681690e363df401f80e9011e01e40f182af021e069c00780090ad6042408b809f0d6e100c48188672482150c2158a1903221ab42b882ca8027014c20b9127024e0232008c00102da3df446080110346098c00980a70002000c00581ab03021a0c0b4871b098e05e408a801b1432285c50e89351b7225f467689af004e41bc97192dd0032018c3a3884312f216fc10982a306fd006e00080030d0610240b48e81130e21943fb87690d661b3c4bc80191416283c49a8db9135e4214845811d024216fc241837e80330004001816925c60004001800b02d2009c96e8360802700040b4816d002614d200bc0010a6d004e001800b0002004413181a3118206ac0b48f7d02da08b4009819102820aac65781b50486286450b85931b7233b497192dd1eee0d843058711127a084c842908b01fe024a009c00102da05a42a780830086023a008c00102da05a429a8001002223040b4816d0a9e0004005800303560604341816d02d21c6c7be811502f2004c0c882ab0b0e22cc00f897d10ce35741c88dda8027000400184c7013a02540d5816d02d21c6c7be85d900c220e41dc8463010e150c2bc8051034e003c00481311bc64a3c50586c50806102c4e18a951a6a1acc227820912ca0c02008c00102d205b429a800102d2153c04e80328017000466c4003833e0006001801300221d0400083470ef61de4156833f02060d24014867311060d12000c00300221d0400c810d00ca006c0058f45002e000433c9329079222d2005c0190036000c008810d00ca3a1c0128741002601b400a83ff020a3bcc00583c919d1006e4428010803300443a0801b0cf216240098003015a043403280c5020600c4036801919a6282c069802a805300443a085890026000c056810d00ca03140818031008a01b4017934500fd006e0018013020602b45c840118026000c00883470ef60ab405682e4803324d468d8a312652034c06a4011803600444e440179e8a01ec040401180360064009800300da004400b82271c9e162433c8029018a4ca466989f501a633b4015cda3020900a60088019002e393c33c8589002603641138055020e006c001806d01b6035401b80f30e3203c4068924f142e100c8c18ba2802f0044009804500360064001806d01de00bc062807f01a6005c01485891406334a014c01b00322e4200bc013000601b4022802f00fe03bc014801b018a004408380190ce219e45878bc915e6157c5dc8637002e1ccc230821d017a016200bc013008a00bc02b848d0b02000c036807f020e03749098d39010a2be416287e3101208e2008c013008a0064001802b0052004415480d9002e10dc05b80c3209a015a00bc045000601b401a807f01e2005a01ac003020e011405b805f0fba31fc023873102a20242008c013003200ac0148003020e011400d806d0b0200bc03f805701a603c43c880a3006a12841068809002100d623b801b003206ec0ec932913ea))) (q (ReplayFast.packedGroup 3 0x6200dc00500a6039c0084015800200140088f7d0fd6002439780210f9202d41f0401380020014008816d020606e40658499002a0072002c001000a02ea003c001000d00360008f7d002205b400480078e5e1f240838d2d05210016000800702da00140d38f7d0012003c00988c0800f00047be80050012004402081b9118205b402d81a304c610241088dab00020b1a002c001001a1fac00380110e5e00147be889b000600040c881810b0e06ac7668066801b001c008800500ee05c404e80b90079001e00887c90e5e001402d840702e202bc085849308524f948594005800202ec000800d1efa05b40028053000e) (q (ReplayFast.packedGroup 2 0xc00080051efa001c00780091dea005a003c89b00023df40088005000e0004001800b0356060433c857308ee04540128a54800f000405d80030002003400280111efa05b402080070372003c77a82590355001e0008011000e05b2002c0010176000400980051efa05b400a801b034e003c000872300a6) (ReplayFast.packedGroup 0 0x202ec44280010176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h52 h58 h59 h61 h64 h76 h115 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2840 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z889,Z3866,Z889,Z889⟩,⟨Z1533,(R Z4155 u115 115),Z1533,Z1533⟩,Z2220⟩,⟨⟨(R u7 Z297 7),(R u128 Z3297 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1086 70),Z3946,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1707,Z2340⟩,⟨⟨Z490,Z3469,Z490,Z490⟩,⟨Z1283,Z4014,Z1283,Z1283⟩,Z1880,Z2444⟩,⟨⟨Z682,Z3706,Z682,Z682⟩,⟨Z1416,Z4082,Z1416,Z1416⟩,(R u120 Z2054 120),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2936 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3895,Z929,Z929⟩,Z1566,Z2236⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3318,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z3962,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1744,Z2366⟩,⟨⟨Z533,Z3522,Z533,Z533⟩,⟨(R Z1318 u122 122),(R Z4031 u76 76),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1915 6),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z723 71),Z3746,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1442,(R Z4100 u32 32),Z1442,Z1442⟩,(R u121 Z2100 121),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1000 u116 116),Z3912,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1618,Z2263⟩,⟨⟨(R u65 Z399 65),Z3351,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u120 Z1198 120),(R Z3980 u76 76),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1796 u115 115),Z2389⟩,⟨⟨Z609,Z3591,Z609,Z609⟩,⟨(R Z1348 u59 59),Z4048,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1952,Z2547⟩,⟨⟨(R Z791 u76 76),Z3786,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨(R Z1477 u125 125),(R Z4117 u115 115),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2148,Z2762⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3231,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1039,(R Z3928 u115 115),Z1039,Z1039⟩,(R u1 Z1659 1),Z2309⟩,⟨⟨Z440,Z3412,Z440,Z440⟩,⟨(R u121 Z1246 121),Z3996,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1838,Z2419⟩,⟨⟨(R u6 Z641 6),Z3644,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1384,Z4065,Z1384,Z1384⟩,(R u71 Z1997 71),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z840,Z3824,Z840,Z840⟩,⟨Z1511,Z4135,Z1511,Z1511⟩,Z2185,(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2858 u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z898,Z3875,Z898,Z898⟩,⟨Z1547,Z4160,Z1547,Z1547⟩,Z2224⟩,⟨⟨(R u71 Z303 71),(R u128 (R u120 Z3301 120) 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1095 70),Z3950,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1718,Z2345⟩,⟨⟨Z500,Z3479,Z500,Z500⟩,⟨(R Z1292 u58 58),(R Z4018 u76 76),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z694 7),Z3713,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1425 u76 76),Z4087,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u57 Z2070 57),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z949 u115 115),Z3900,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1573,Z2240⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3322,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1146 71),Z3966,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1751,Z2374⟩,⟨⟨Z543,Z3564,Z543,Z543⟩,⟨Z1322,(R Z4035 u32 32),Z1322,Z1322⟩,(R u6 Z1924 6),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z730 71),Z3758,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1453 u61 61),Z4104,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2107 121),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3102 u116 116) u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z3916,Z1004,Z1004⟩,(R u128 Z1629 128),(R Z2275 u76 76)⟩,⟨⟨(R u65 Z408 65),Z3372,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u120 Z1207 120),Z3984,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1800,Z2394⟩,⟨⟨Z616,Z3602,Z616,Z616⟩,⟨Z1365,Z4052,Z1365,Z1365⟩,(R u7 Z1968 7),(R u52 Z2554 52)⟩,⟨⟨(R u1 Z804 1),Z3795,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1481,Z4122,Z1481,Z1481⟩,Z2158,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3237 u59 59) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1048,Z3934,Z1048,Z1048⟩,(R u65 Z1676 65),(R Z2325 u125 125)⟩,⟨⟨Z454,Z3422,Z454,Z454⟩,⟨(R u121 Z1255 121),Z4000,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1847,Z2424⟩,⟨⟨(R u6 Z651 6),Z3656,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1391,Z4069,Z1391,Z1391⟩,(R u71 Z2003 71),(R u52 Z2601 52)⟩,⟨⟨Z856,Z3835,Z856,Z856⟩,⟨Z1516,Z4140,Z1516,Z1516⟩,(R Z2194 u59 59),Z2804⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 (R u120 Z2899 120) 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z3879,Z907,Z907⟩,⟨Z1553,Z4167,Z1553,Z1553⟩,Z2228⟩,⟨⟨(R u71 Z311 71),(R u128 (R u120 Z3305 120) 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),(R Z3954 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,Z2356⟩,⟨⟨Z519,Z3491,Z519,Z519⟩,⟨Z1297,(R Z4022 u76 76),Z1297,Z1297⟩,Z1895,(R u128 Z2467 128)⟩,⟨⟨(R u7 Z701 7),Z3721,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1429,(R Z4091 u32 32),Z1429,Z1429⟩,(R u57 Z2078 57),Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3028 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,(R Z3904 u76 76),Z972,Z972⟩,Z1579,Z2250⟩,⟨⟨(R u1 Z376 1),Z3327,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1153 71),Z3970,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1768,Z2379⟩,⟨⟨Z552,Z3572,Z552,Z552⟩,⟨Z1333,Z4039,Z1333,Z1333⟩,(R u70 Z1940 70),(R u121 Z2522 121)⟩,⟨⟨Z746,Z3763,Z746,Z746⟩,⟨Z1459,Z4108,Z1459,Z1459⟩,Z2124,(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z164,(R (R (R Z3180 u58 58) u61 61) u64 64),Z164,Z164⟩,⟨(R Z1025 u5 5),Z3920,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),Z2283⟩,⟨⟨Z417,Z3378,Z417,Z417⟩,⟨(R u57 Z1223 57),Z3988,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u52 Z1811 52),Z2401⟩,⟨⟨Z625,Z3610,Z625,Z625⟩,⟨Z1372,Z4056,Z1372,Z1372⟩,(R u7 Z1976 7),Z2573⟩,⟨⟨(R u65 Z824 65),Z3805,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,(R Z4126 u115 115),Z1490,Z1490⟩,(R Z2166 u122 122),Z2784⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3246 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z3938,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1684 65),Z2329⟩,⟨⟨(R Z469 u76 76),Z3432,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u121 Z1261 121),(R Z4004 u115 115),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1851 u116 116),Z2430⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1402,Z4074,Z1402,Z1402⟩,Z2016,(R Z2620 u59 59)⟩,⟨⟨Z873,Z3854,Z873,Z873⟩,⟨Z1520,Z4145,Z1520,Z1520⟩,Z2203,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3883,Z921,Z921⟩,Z1562,Z2232⟩,⟨⟨Z315,(R u128 Z3309 128),Z315,Z315⟩,⟨(R u7 Z1124 7),Z3958,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1733,Z2361⟩,⟨⟨(R Z525 u76 76),Z3503,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1307,(R (R Z4026 u76 76) u115 115),Z1307,Z1307⟩,Z1905,Z2488⟩,⟨⟨(R u71 Z714 71),Z3735,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1434,(R Z4095 u32 32),Z1434,Z1434⟩,Z2086,Z2713⟩⟩,⟨⟨⟨Z88,(R u121 Z3041 121),Z88,Z88⟩,⟨Z988,Z3908,Z988,Z988⟩,Z1584,Z2255⟩,⟨⟨(R u1 Z383 1),Z3335,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3976,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1774,Z2383⟩,⟨⟨Z599,Z3579,Z599,Z599⟩,⟨(R Z1344 u59 59),Z4043,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1947 70),(R Z2537 u115 115)⟩,⟨⟨Z768,Z3775,Z768,Z768⟩,⟨Z1466,Z4113,Z1466,Z1466⟩,(R Z2140 u58 58),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 Z3199 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1032,Z3924,Z1032,Z1032⟩,(R u1 Z1653 1),(R Z2301 u61 61)⟩,⟨⟨Z431,Z3385,Z431,Z431⟩,⟨(R u57 Z1231 57),Z3992,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1830,Z2412⟩,⟨⟨(R Z631 u69 69),Z3633,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1377,Z4061,Z1377,Z1377⟩,(R u71 Z1988 71),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z832 65),Z3816,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1502 u32 32),Z4131,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2170,Z2788⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3291 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1067 6),Z3942,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1695,Z2335⟩,⟨⟨Z478,Z3441,Z478,Z478⟩,⟨Z1274,Z4010,Z1274,Z1274⟩,Z1869,Z2434⟩,⟨⟨(R u70 Z674 70),Z3696,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1408,Z4078,Z1408,Z1408⟩,(R u120 Z2043 120),(R u52 Z2655 52)⟩,⟨⟨Z880,Z3861,Z880,Z880⟩,⟨Z1526,Z4150,Z1526,Z1526⟩,Z2215,(R Z2829 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2841 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z892,Z3868,Z892,Z892⟩,⟨Z1534,(R Z4156 u115 115),Z1534,Z1534⟩,Z2221⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R u120 Z3298 120) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),Z3947,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,Z2341⟩,⟨⟨Z493,Z3470,Z493,Z493⟩,⟨Z1286,(R Z4015 u76 76),Z1286,Z1286⟩,Z1881,Z2446⟩,⟨⟨Z686,Z3707,Z686,Z686⟩,⟨Z1419,Z4083,Z1419,Z1419⟩,Z2059,(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2937 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z3896,Z935,Z935⟩,Z1567,Z2237⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3319,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),Z3963,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2367⟩,⟨⟨Z534,Z3524,Z534,Z534⟩,⟨(R Z1319 u122 122),Z4032,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1918 6),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z726 71),Z3749,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1445,(R Z4101 u32 32),Z1445,Z1445⟩,(R u121 Z2102 121),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3084 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1001 u116 116),(R Z3913 u32 32),(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u128 Z1620 128),(R Z2271 u76 76)⟩,⟨⟨(R u65 Z402 65),Z3352,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1200,Z3981,Z1200,Z1200⟩,(R Z1797 u115 115),Z2390⟩,⟨⟨Z610,Z3593,Z610,Z610⟩,⟨Z1354,Z4049,Z1354,Z1354⟩,Z1958,Z2548⟩,⟨⟨Z792,Z3787,Z792,Z792⟩,⟨(R Z1478 u125 125),Z4118,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2150,Z2770⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z3929,Z1041,Z1041⟩,(R u65 Z1670 65),Z2311⟩,⟨⟨Z442,Z3413,Z442,Z442⟩,⟨(R u121 Z1249 121),Z3997,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1840,Z2420⟩,⟨⟨(R u6 Z642 6),Z3645,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1385,Z4066,Z1385,Z1385⟩,(R u71 Z1999 71),(R u52 Z2595 52)⟩,⟨⟨Z845,Z3825,Z845,Z845⟩,⟨Z1512,Z4137,Z1512,Z1512⟩,Z2188,(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u120 Z2887 120) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z3876,Z900,Z900⟩,⟨Z1549,Z4161,Z1549,Z1549⟩,Z2225⟩,⟨⟨(R u71 Z308 71),(R u128 Z3302 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1097 70),Z3951,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2346⟩,⟨⟨Z512,Z3481,Z512,Z512⟩,⟨(R Z1293 u58 58),(R (R Z4019 u32 32) u76 76),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3716,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1426 u76 76),Z4088,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u57 Z2072 57),Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z950 u115 115),Z3901,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1575,Z2241⟩,⟨⟨Z368,Z3323,Z368,Z368⟩,⟨(R u71 Z1148 71),(R Z3967 u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,Z2376⟩,⟨⟨Z549,Z3566,Z549,Z549⟩,⟨Z1325,Z4036,Z1325,Z1325⟩,(R u6 Z1925 6),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z732 71),Z3759,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1454 u61 61),Z4105,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2109 121),Z2739⟩⟩,⟨⟨⟨Z141,Z3158,Z141,Z141⟩,⟨Z1017,Z3917,Z1017,Z1017⟩,(R u128 Z1632 128),Z2276⟩,⟨⟨(R u65 Z409 65),Z3373,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1210,Z3985,Z1210,Z1210⟩,(R u52 Z1802 52),Z2396⟩,⟨⟨Z618,Z3603,Z618,Z618⟩,⟨Z1369,Z4053,Z1369,Z1369⟩,(R u7 Z1971 7),(R u52 Z2557 52)⟩,⟨⟨(R u1 Z811 1),Z3799,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1486,Z4123,Z1486,Z1486⟩,Z2161,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z3243 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z3935,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),(R Z2326 u125 125)⟩,⟨⟨Z457,Z3424,Z457,Z457⟩,⟨(R u121 Z1257 121),Z4001,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1848 u116 116),Z2425⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4070,Z1395,Z1395⟩,(R u71 Z2004 71),Z2606⟩,⟨⟨Z860,Z3837,Z860,Z860⟩,⟨Z1517,(R Z4141 u115 115),Z1517,Z1517⟩,(R Z2195 u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u120 Z2900 120) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3880,Z913,Z913⟩,(R Z1555 u32 32),Z2229⟩,⟨⟨(R u71 Z312 71),(R u128 Z3306 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z3955,Z1105,Z1105⟩,Z1727,Z2357⟩,⟨⟨(R Z521 u76 76),Z3495,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1298,(R Z4023 u76 76),Z1298,Z1298⟩,(R Z1900 u69 69),(R u128 Z2475 128)⟩,⟨⟨(R u7 Z703 7),Z3722,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1430,(R Z4092 u32 32),Z1430,Z1430⟩,(R u57 Z2080 57),Z2706⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3029 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3905,Z978,Z978⟩,Z1581,Z2251⟩,⟨⟨(R u1 Z377 1),Z3328,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1155 71),Z3973,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1769,Z2380⟩,⟨⟨Z553,Z3574,Z553,Z553⟩,⟨Z1334,Z4040,Z1334,Z1334⟩,(R u70 Z1941 70),(R u121 Z2523 121)⟩,⟨⟨Z752,Z3767,Z752,Z752⟩,⟨Z1460,Z4110,Z1460,Z1460⟩,Z2130,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1027 u5 5),Z3921,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1647 1),(R Z2297 u61 61)⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨(R u57 Z1225 57),(R Z3989 u32 32),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1821,Z2404⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1373,(R Z4057 u115 115),Z1373,Z1373⟩,(R u7 Z1977 7),Z2574⟩,⟨⟨(R u65 Z826 65),Z3806,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1491,Z4127,Z1491,Z1491⟩,(R Z2167 u122 122),Z2785⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3247 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z3939,Z1057,Z1057⟩,(R u65 Z1685 65),Z2330⟩,⟨⟨(R Z473 u76 76),Z3433,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1269,Z4005,Z1269,Z1269⟩,Z1852,Z2431⟩,⟨⟨(R u70 Z668 70),Z3686,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1403,Z4075,Z1403,Z1403⟩,Z2022,(R u52 Z2649 52)⟩,⟨⟨Z875,Z3858,Z875,Z875⟩,⟨Z1522,Z4146,Z1522,Z1522⟩,Z2205,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z3884,Z922,Z922⟩,Z1563,Z2233⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 (R u120 Z3310 120) 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1126 7),Z3959,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1736,Z2362⟩,⟨⟨Z528,Z3510,Z528,Z528⟩,⟨Z1309,(R Z4027 u76 76),Z1309,Z1309⟩,(R u6 Z1909 6),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z717 71),Z3737,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1436,(R (R Z4096 u32 32) u115 115),Z1436,Z1436⟩,(R u121 Z2093 121),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3050 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,Z3909,Z989,Z989⟩,Z1585,Z2257⟩,⟨⟨(R u1 Z385 1),Z3337,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1191,Z3977,Z1191,Z1191⟩,Z1777,Z2385⟩,⟨⟨(R Z601 u5 5),Z3582,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1345 u59 59),Z4045,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1949 70),Z2541⟩,⟨⟨(R Z786 u76 76),Z3776,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1468,Z4114,Z1468,Z1468⟩,(R Z2141 u58 58),Z2753⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3200 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1034,Z3925,Z1034,Z1034⟩,(R u1 Z1655 1),(R Z2302 u61 61)⟩,⟨⟨Z433,Z3386,Z433,Z433⟩,⟨(R u57 Z1232 57),Z3993,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1832,Z2413⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,⟨Z1378,Z4062,Z1378,Z1378⟩,(R u71 Z1991 71),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z834 65),Z3817,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1508,Z4132,Z1508,Z1508⟩,Z2172,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u128 (R u120 Z3292 120) 128),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1074 6),(R Z3943 u76 76),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,Z2336⟩,⟨⟨Z480,Z3443,Z480,Z480⟩,⟨Z1275,Z4011,Z1275,Z1275⟩,(R Z1874 u5 5),Z2435⟩,⟨⟨(R u70 Z676 70),Z3697,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1410,Z4079,Z1410,Z1410⟩,(R u120 Z2045 120),(R u52 Z2656 52)⟩,⟨⟨Z882,Z3862,Z882,Z882⟩,⟨Z1528,Z4151,Z1528,Z1528⟩,Z2217,(R u120 Z2834 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2846,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z3873,Z894,Z894⟩,⟨Z1545,(R Z4157 u115 115),Z1545,Z1545⟩,Z2222⟩,⟨⟨(R u71 Z301 71),(R u128 (R u120 Z3299 120) 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),Z3948,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1715,Z2342⟩,⟨⟨Z495,Z3472,Z495,Z495⟩,⟨Z1290,(R Z4016 u76 76),Z1290,Z1290⟩,Z1883,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z688 7),Z3708,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1422 u76 76),(R Z4084 u115 115),(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2064,(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2938 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z947 u115 115),Z3897,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1571,Z2238⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3320,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z3964,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1747,Z2368⟩,⟨⟨Z537,Z3550,Z537,Z537⟩,⟨(R Z1320 u122 122),Z4033,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1921 6),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z727 71),Z3756,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1450 u61 61),Z4102,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2104 121),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3085 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1002 u116 116),(R Z3914 u32 32),(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u128 Z1626 128),(R Z2272 u76 76)⟩,⟨⟨(R u65 Z403 65),Z3353,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u120 Z1202 120),Z3982,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1798 u115 115),Z2392⟩,⟨⟨Z612,Z3598,Z612,Z612⟩,⟨Z1355,(R Z4050 u32 32),Z1355,Z1355⟩,(R u7 Z1965 7),Z2551⟩,⟨⟨(R u1 Z798 1),Z3789,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1479 u125 125),Z4120,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2154,Z2771⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1043,Z3930,Z1043,Z1043⟩,(R u65 Z1673 65),Z2317⟩,⟨⟨Z443,Z3415,Z443,Z443⟩,⟨(R u121 Z1251 121),Z3998,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1843,Z2421⟩,⟨⟨(R u6 Z647 6),Z3651,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1389,Z4067,Z1389,Z1389⟩,(R u71 Z2000 71),(R u52 Z2598 52)⟩,⟨⟨Z847,Z3830,Z847,Z847⟩,⟨Z1513,Z4138,Z1513,Z1513⟩,(R Z2191 u59 59),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u120 Z2893 120) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z3877,Z902,Z902⟩,⟨Z1550,Z4165,Z1550,Z1550⟩,Z2226⟩,⟨⟨(R u71 Z309 71),(R u128 Z3303 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z3952,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,Z2348⟩,⟨⟨Z513,Z3486,Z513,Z513⟩,⟨(R Z1294 u58 58),(R Z4020 u76 76),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3718,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1427 u76 76),Z4089,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u57 Z2074 57),Z2701⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3902,Z951,Z951⟩,Z1576,Z2242⟩,⟨⟨(R u1 Z370 1),Z3324,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1150 71),(R Z3968 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,Z2377⟩,⟨⟨Z550,Z3569,Z550,Z550⟩,⟨Z1328,Z4037,Z1328,Z1328⟩,(R u70 Z1935 70),Z2511⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,⟨Z1456,Z4106,Z1456,Z1456⟩,Z2112,Z2742⟩⟩,⟨⟨⟨Z161,Z3178,Z161,Z161⟩,⟨Z1019,Z3918,Z1019,Z1019⟩,Z1634,Z2278⟩,⟨⟨(R u65 Z411 65),Z3375,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1216,Z3986,Z1216,Z1216⟩,(R u52 Z1805 52),Z2398⟩,⟨⟨Z619,Z3606,Z619,Z619⟩,⟨Z1370,Z4054,Z1370,Z1370⟩,(R u7 Z1973 7),Z2560⟩,⟨⟨Z814,Z3801,Z814,Z814⟩,⟨Z1487,Z4124,Z1487,Z1487⟩,(R Z2164 u122 122),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3244 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z3936,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1681 65),(R Z2327 u125 125)⟩,⟨⟨Z466,Z3425,Z466,Z466⟩,⟨(R u121 Z1258 121),Z4002,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1849 u116 116),Z2427⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1400 u32 32),(R Z4071 u115 115),(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2005,Z2607⟩,⟨⟨Z863,Z3840,Z863,Z863⟩,⟨Z1518,Z4142,Z1518,Z1518⟩,(R Z2196 u59 59),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2901 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3881,Z916,Z916⟩,(R Z1558 u32 32),Z2230⟩,⟨⟨(R u71 Z313 71),(R u128 (R u120 Z3307 120) 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z3956,Z1110,Z1110⟩,Z1730,Z2359⟩,⟨⟨(R Z522 u76 76),Z3500,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1303,(R Z4024 u76 76),Z1303,Z1303⟩,(R Z1901 u69 69),(R u128 Z2480 128)⟩,⟨⟨(R u7 Z704 7),Z3724,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1431,(R Z4093 u32 32),Z1431,Z1431⟩,(R u57 Z2081 57),Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3037 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3906,Z979,Z979⟩,Z1582,Z2252⟩,⟨⟨(R u1 Z379 1),Z3331,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),Z3974,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1770,Z2381⟩,⟨⟨Z580,Z3575,Z580,Z580⟩,⟨Z1336,Z4041,Z1336,Z1336⟩,(R u70 Z1944 70),(R u121 Z2531 121)⟩,⟨⟨(R Z760 u32 32),Z3771,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1462,Z4111,Z1462,Z1462⟩,Z2135,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3183 u58 58) u61 61),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1028 u5 5),Z3922,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1649 1),(R Z2299 u61 61)⟩,⟨⟨Z424,Z3382,Z424,Z424⟩,⟨(R u57 Z1226 57),(R Z3990 u32 32),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1826,Z2409⟩,⟨⟨(R Z628 u69 69),Z3620,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1374,Z4058,Z1374,Z1374⟩,(R u7 Z1978 7),Z2577⟩,⟨⟨(R u65 Z828 65),Z3810,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1499,Z4129,Z1499,Z1499⟩,(R Z2168 u122 122),Z2786⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3255,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1063 6),Z3940,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1687,Z2332⟩,⟨⟨Z474,Z3434,Z474,Z474⟩,⟨Z1270,Z4006,Z1270,Z1270⟩,Z1858,Z2432⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1405,Z4076,Z1405,Z1405⟩,(R Z2034 u56 56),(R u52 Z2650 52)⟩,⟨⟨Z876,Z3859,Z876,Z876⟩,⟨Z1523,(R Z4147 u115 115),Z1523,Z1523⟩,Z2209,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3885,Z925,Z925⟩,Z1564,Z2234⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3313 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z3960,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1741,Z2363⟩,⟨⟨Z530,Z3517,Z530,Z530⟩,⟨Z1312,(R Z4029 u76 76),Z1312,Z1312⟩,(R u6 Z1912 6),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z720 71),Z3739,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1439,(R Z4097 u32 32),Z1439,Z1439⟩,(R u121 Z2096 121),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z991,Z3910,Z991,Z991⟩,Z1586,Z2260⟩,⟨⟨(R u1 Z386 1),Z3339,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u120 Z1193 120),Z3978,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1783,Z2387⟩,⟨⟨(R Z602 u5 5),Z3586,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1346 u59 59),Z4046,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1950 70),(R u52 Z2542 52)⟩,⟨⟨(R Z787 u76 76),Z3778,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1471,Z4115,Z1471,Z1471⟩,(R Z2142 u58 58),Z2758⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3209 u122 122) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1035,Z3926,Z1035,Z1035⟩,(R u1 Z1656 1),Z2304⟩,⟨⟨Z434,Z3388,Z434,Z434⟩,⟨(R u57 Z1234 57),Z3994,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1834,Z2414⟩,⟨⟨(R u6 Z635 6),Z3641,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1379,Z4063,Z1379,Z1379⟩,(R u71 Z1993 71),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z835 65),Z3820,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1509,Z4133,Z1509,Z1509⟩,Z2177,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z3294 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1076 6),(R Z3944 u76 76),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,Z2337⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,⟨Z1280,Z4012,Z1280,Z1280⟩,(R Z1875 u5 5),Z2436⟩,⟨⟨(R u70 Z677 70),Z3701,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1412,Z4080,Z1412,Z1412⟩,Z2048,(R u52 Z2657 52)⟩,⟨⟨Z884,Z3863,Z884,Z884⟩,⟨Z1531,Z4152,Z1531,Z1531⟩,Z2218,(R u120 Z2835 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2847,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z896,Z3874,Z896,Z896⟩,⟨Z1546,Z4159,Z1546,Z1546⟩,Z2223⟩,⟨⟨(R u71 Z302 71),(R u128 Z3300 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1093 70),Z3949,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1716,Z2343⟩,⟨⟨Z496,Z3477,Z496,Z496⟩,⟨(R Z1291 u58 58),(R Z4017 u76 76),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z691 7),Z3710,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1424 u76 76),Z4085,(R Z1424 u76 76),(R Z1424 u76 76)⟩,(R u57 Z2067 57),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨⟨Z35,(R u121 Z2942 121),Z35,Z35⟩,⟨(R Z948 u115 115),Z3899,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1572,Z2239⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3321,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z3965,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,Z2372⟩,⟨⟨Z539,Z3563,Z539,Z539⟩,⟨(R Z1321 u122 122),Z4034,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z729 71),Z3757,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1451 u61 61),Z4103,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2106 121),Z2733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z3097 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1003 u116 116),Z3915,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u128 Z1628 128),(R Z2274 u76 76)⟩,⟨⟨(R u65 Z405 65),Z3359,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u120 Z1204 120),Z3983,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1799,Z2393⟩,⟨⟨Z613,Z3599,Z613,Z613⟩,⟨Z1360,Z4051,Z1360,Z1360⟩,(R u7 Z1967 7),(R u52 Z2553 52)⟩,⟨⟨(R u1 Z802 1),Z3794,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1480 u125 125),Z4121,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2156,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1045,Z3933,Z1045,Z1045⟩,(R u65 Z1675 65),(R Z2323 u125 125)⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,⟨(R u121 Z1252 121),Z3999,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1846 u116 116),Z2422⟩,⟨⟨(R u6 Z650 6),Z3654,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4068,Z1390,Z1390⟩,(R u71 Z2002 71),(R u52 Z2600 52)⟩,⟨⟨Z854,Z3833,Z854,Z854⟩,⟨Z1514,Z4139,Z1514,Z1514⟩,(R Z2193 u59 59),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u120 Z2894 120) 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z3878,Z905,Z905⟩,⟨Z1552,Z4166,Z1552,Z1552⟩,Z2227⟩,⟨⟨(R u71 Z310 71),(R u128 (R u120 Z3304 120) 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),(R Z3953 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,Z2351⟩,⟨⟨Z516,Z3489,Z516,Z516⟩,⟨(R Z1295 u58 58),(R Z4021 u76 76),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,(R u128 Z2464 128)⟩,⟨⟨(R u7 Z700 7),Z3719,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1428,(R Z4090 u32 32),Z1428,Z1428⟩,(R u57 Z2076 57),Z2703⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3026 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z966 52),(R Z3903 u76 76),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1578,Z2243⟩,⟨⟨(R u1 Z373 1),Z3325,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1152 71),Z3969,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,Z2378⟩,⟨⟨Z551,Z3570,Z551,Z551⟩,⟨Z1330,Z4038,Z1330,Z1330⟩,(R u70 Z1938 70),(R u121 Z2519 121)⟩,⟨⟨Z739,Z3762,Z739,Z739⟩,⟨Z1457,(R Z4107 u115 115),Z1457,Z1457⟩,Z2117,Z2745⟩⟩,⟨⟨⟨Z163,(R (R (R Z3179 u58 58) u61 61) u64 64),Z163,Z163⟩,⟨Z1022,Z3919,Z1022,Z1022⟩,Z1640,Z2280⟩,⟨⟨(R u65 Z412 65),Z3376,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1220 57),Z3987,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u52 Z1807 52),Z2399⟩,⟨⟨Z622,Z3608,Z622,Z622⟩,⟨Z1371,Z4055,Z1371,Z1371⟩,(R u7 Z1974 7),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z821 65),Z3803,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,Z4125,Z1488,Z1488⟩,Z2165,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3245 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),Z3937,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1682 65),(R Z2328 u125 125)⟩,⟨⟨(R Z468 u76 76),Z3427,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u121 Z1260 121),(R Z4003 u115 115),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1850 u116 116),Z2429⟩,⟨⟨(R u70 Z664 70),Z3665,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1401 u32 32),Z4072,(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2011,Z2613⟩,⟨⟨Z868,Z3841,Z868,Z868⟩,⟨Z1519,Z4144,Z1519,Z1519⟩,Z2201,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 (R Z2908 u116 116) 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3882,Z919,Z919⟩,Z1561,Z2231⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 (R u120 Z3308 120) 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z3957,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1731,Z2360⟩,⟨⟨(R Z524 u76 76),Z3501,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1306,(R Z4025 u76 76),Z1306,Z1306⟩,(R Z1902 u69 69),Z2483⟩,⟨⟨(R u7 Z706 7),Z3733,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1433,(R Z4094 u32 32),Z1433,Z1433⟩,(R u57 Z2083 57),Z2712⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3038 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z3907,Z980,Z980⟩,Z1583,Z2254⟩,⟨⟨(R u1 Z382 1),Z3333,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1158,Z3975,Z1158,Z1158⟩,Z1773,Z2382⟩,⟨⟨Z590,Z3578,Z590,Z590⟩,⟨Z1339,(R Z4042 u115 115),Z1339,Z1339⟩,(R u70 Z1946 70),(R u121 Z2532 121)⟩,⟨⟨(R Z763 u32 32),Z3773,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1465,Z4112,Z1465,Z1465⟩,(R Z2138 u58 58),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z3198 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1031,Z3923,Z1031,Z1031⟩,(R u1 Z1650 1),(R Z2300 u61 61)⟩,⟨⟨Z425,Z3384,Z425,Z425⟩,⟨(R u57 Z1229 57),Z3991,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1827,Z2410⟩,⟨⟨(R Z630 u69 69),Z3632,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1375,Z4060,Z1375,Z1375⟩,Z1979,Z2586⟩,⟨⟨(R u65 Z830 65),Z3811,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1500,Z4130,Z1500,Z1500⟩,(R Z2169 u122 122),Z2787⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3263 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1065 6),Z3941,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2333⟩,⟨⟨Z477,Z3437,Z477,Z477⟩,⟨Z1272,Z4009,Z1272,Z1272⟩,Z1860,Z2433⟩,⟨⟨(R u70 Z673 70),Z3690,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1406,(R Z4077 u32 32),Z1406,Z1406⟩,(R u120 Z2040 120),(R u52 Z2651 52)⟩,⟨⟨Z878,Z3860,Z878,Z878⟩,⟨Z1525,Z4148,Z1525,Z1525⟩,Z2214,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3886,Z926,Z926⟩,Z1565,Z2235⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3317,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),Z3961,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1742,Z2365⟩,⟨⟨Z531,Z3519,Z531,Z531⟩,⟨(R Z1317 u122 122),(R Z4030 u76 76),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1914 6),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z721 71),Z3742,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1440,(R Z4099 u32 32),Z1440,Z1440⟩,(R u121 Z2098 121),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u52 Z3072 52),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z999 u116 116),Z3911,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u128 Z1617 128),Z2261⟩,⟨⟨(R u65 Z396 65),Z3341,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u120 Z1196 120),(R Z3979 u76 76),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1795 u115 115),Z2388⟩,⟨⟨Z607,Z3589,Z607,Z607⟩,⟨(R Z1347 u59 59),Z4047,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1951 70),(R u52 Z2545 52)⟩,⟨⟨(R Z790 u76 76),Z3784,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨(R Z1476 u125 125),Z4116,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2143 u58 58),Z2761⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3211,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1037,(R Z3927 u115 115),Z1037,Z1037⟩,(R u1 Z1658 1),Z2306⟩,⟨⟨Z437,Z3390,Z437,Z437⟩,⟨(R u57 Z1235 57),Z3995,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1836,Z2415⟩,⟨⟨(R u6 Z638 6),Z3642,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1383,(R Z4064 u32 32),Z1383,Z1383⟩,(R u71 Z1994 71),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3823,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1510,(R Z4134 u115 115),Z1510,Z1510⟩,Z2181,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 (R u120 Z3295 120) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1077 6),Z3945,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1704,Z2339⟩,⟨⟨Z484,Z3446,Z484,Z484⟩,⟨Z1281,Z4013,Z1281,Z1281⟩,Z1879,Z2439⟩,⟨⟨(R u70 Z679 70),Z3703,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1414,Z4081,Z1414,Z1414⟩,(R u120 Z2049 120),(R u52 Z2661 52)⟩,⟨⟨Z886,Z3864,Z886,Z886⟩,⟨Z1532,(R Z4153 u115 115),Z1532,Z1532⟩,Z2219,(R u120 Z2836 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
