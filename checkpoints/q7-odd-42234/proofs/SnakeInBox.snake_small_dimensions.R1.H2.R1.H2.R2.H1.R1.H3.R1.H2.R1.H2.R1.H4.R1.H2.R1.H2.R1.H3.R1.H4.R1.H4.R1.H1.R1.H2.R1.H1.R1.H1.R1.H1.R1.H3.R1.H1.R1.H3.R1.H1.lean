import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139104127525053) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 119860189937736) (lf 128104984289445) (lf 128104984289445)) (lf 112713432342723) (lf 1135028616763703452)) (node (node (lf 117108525670547) (lf 3490073) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 981886983952621714) (lf 3424597) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465551376534) (lf 14027448525) (lf 1925227)) (node (node (lf 15235080355) (lf 3391869) (lf 15235080355) (lf 15235080355)) (lf 103916399665309) (lf 999917878962176198) (lf 16040911055))) (node (node (node (lf 147339658756124) (lf 140203773386943) (lf 147339658756124) (lf 147339658756124)) (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 87421443301523) (lf 3326247) (lf 87421443301523) (lf 87421443301523)) (lf 97318457409704) (lf 129207314800843) (lf 13208364209916567142438)) (node (node (lf 14832378013) (lf 3342685) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 14698586323) (lf 129207851638955)) (node (node (lf 99517413499043) (lf 109961363914776) (lf 99517413499043) (lf 99517413499043)) (lf 8523341855) (lf 977398781112287384) (lf 16040927409))) (node (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 1867876) (lf 3020251173) (lf 3020251173)) (lf 127008023044291) (lf 7181459523)) (node (node (lf 10330428900450345582600) (lf 3359035) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12550824083) (lf 14832738507) (lf 66527500755045)) (node (node (lf 10805829783) (lf 3178857) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 1531270608053633044) (lf 15906726117)) (node (node (lf 1324114368627269666) (lf 119858042454056) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1441185969646010400) (lf 122610379350171) (lf 679987))) (node (node (node (lf 7748434236364146507923) (lf 3162383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218149) (lf 138554169589866) (lf 15906218149) (lf 15906218149)) (lf 119311039013063) (lf 59930162520101)) (node (node (lf 10404224882845128286226) (lf 3342661) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828761849185206420) (lf 6375989319) (lf 15638257865)) (node (node (lf 10805805208) (lf 3391859) (lf 10805805208) (lf 10805805208)) (lf 4094124077) (lf 990909030104334484) (lf 9298226494919463764140)) (node (node (lf 26940786647049) (lf 128654940913716) (lf 26940786647049) (lf 26940786647049)) (lf 14161600707) (lf 68725718605901) (lf 140754200363224)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 128656283091016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 3277083) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 58829979639883) (lf 1062977070778040484)) (node (node (lf 6241361947) (lf 3359063) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 1728595) (lf 59930565173291)) (node (node (lf 1351717) (lf 3506557) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 999917328870719638) (lf 140203773485287))) (node (node (node (lf 13691617436) (lf 1153061708313116862) (lf 13691617436) (lf 13691617436)) (node (lf 129205167038635) (lf 126458199326806) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 1004422578034032798)) (node (node (lf 14429659287) (lf 3195179) (lf 14429659287) (lf 14429659287)) (lf 3557187603) (lf 1053962173398221003) (lf 131407277777095)) (node (node (lf 8117414157133615939732) (lf 3260771) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 14430134467) (lf 1062978719843958954)) (node (node (lf 125905692598437) (lf 1245208) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 1794139) (lf 17248919761))) (node (node (node (lf 3422773267) (lf 3416479) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 2064508) (lf 7315267629) (lf 7315267629)) (lf 1035945575462789314) (lf 15772459235)) (node (node (lf 119307280490633) (lf 3309887) (lf 119307280490633) (lf 119307280490633)) (lf 29140480991253) (lf 15906513101) (lf 66527500754985)) (node (node (lf 12819095707) (lf 3178861) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 119311307530389) (lf 139104127639781)) (node (node (lf 11745435815) (lf 128654135607336) (lf 11745435815) (lf 11745435815)) (lf 4765294659) (lf 122610245066907) (lf 1728691))) (node (node (node (lf 46732801122323) (lf 3293455) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 139654889193596) (lf 3288719403) (lf 3288719403)) (lf 119310502125705) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3408201) (lf 120407194837147) (lf 120407194837147)) (lf 12416606359) (lf 14027448519) (lf 128108608430249)) (node (node (lf 3422855203) (lf 3539315) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 1540282755446358086) (lf 61030076833839)) (node (node (lf 89464347826477860678582280) (lf 109963645616186) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8338874188302428700867) (lf 12839352759550854397980) (lf 1153058409375531192)))) (node (node (node (node (lf 40134926082057) (lf 210015244632158) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 117661971955796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 954862087250813074) (lf 3457315) (lf 954862087250813074) (lf 954862087250813074)) (lf 8781505959783715651750) (lf 12175328519692063703115) (lf 1892455)) (node (node (lf 6241361941) (lf 3490135) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 5704933395) (lf 13355938164155175485482)) (node (node (lf 29140078370853) (lf 3408255) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429913244) (lf 136903762043081) (lf 140203773485231))) (node (node (node (lf 1433759) (lf 17249067257) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 139652339056726) (lf 129205167022243) (lf 129205167022243)) (lf 12027736546106405347394) (lf 1859683)) (node (node (lf 14429708439) (lf 3195187) (lf 14429708439) (lf 14429708439)) (lf 1482931) (lf 7315497035) (lf 127008828350631)) (node (node (lf 6375612447) (lf 3424613) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 8043744303020015894674) (lf 59930565189709)) (node (node (lf 1026915284316102818) (lf 136349643374616) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200551866527) (lf 52232909905947) (lf 1153052362330144976))) (node (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 136354743648356) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023300) (lf 15504007363)) (node (node (lf 7969822190145161576596) (lf 3522881) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464594523139899412) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 14966841503) (lf 3162479) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 121510599237829) (lf 139104127639725)) (node (node (lf 127005338427555) (lf 102266661453876) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 999920078253867162) (lf 206716307046456))) (node (node (node (lf 46732801187861) (lf 3227925) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 114912455598217) (lf 13134568224772871192612)) (node (node (lf 102815008776339) (lf 3162443) (lf 102815008776339) (lf 102815008776339)) (lf 12819259559) (lf 14966972619) (lf 136904835899593)) (node (node (lf 6644129827) (lf 3424633) (lf 6644129827) (lf 6644129827)) (lf 4094074925) (lf 119311441748167) (lf 69826438291503)) (node (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (lf 55531042021443) (lf 139103053766869) (lf 208915598770236)))) (node (node (node (node (lf 13423149193) (lf 1720444884026638398) (lf 13423149193) (lf 13423149193)) (node (lf 58827831861283) (lf 126458065109076) (lf 58827831861283) (lf 58827831861283)) (lf 1026937276696404162) (lf 122610245099727)) (node (node (lf 47830433718291) (lf 3162407) (lf 47830433718291) (lf 47830433718291)) (lf 1369121227842879528) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3490139) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 6107586627) (lf 130307900137643)) (node (node (lf 10773132750418941878306) (lf 3539327) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4228341807) (lf 119311307448473) (lf 17248936173))) (node (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 128657491050586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486189767) (lf 6778806307)) (node (node (lf 18143619751945) (lf 3424565) (lf 18143619751945) (lf 18143619751945)) (lf 1532083) (lf 7315497029) (lf 1044962122311188646)) (node (node (lf 4228112407) (lf 3408231) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051482) (lf 46734814781461) (lf 68726792429645)) (node (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (lf 4228358177) (lf 12765561280206010400794) (lf 1153052362061512880))) (node (node (node (lf 12013723795) (lf 3244301) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 136354877866086) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 8634112179769926238370)) (node (node (lf 1269787) (lf 3490115) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 7449747535) (lf 136904835916005)) (node (node (lf 1297054836638056472) (lf 3309935) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 846779546229620890) (lf 990910679573217476) (lf 16980484301)) (node (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 1810525) (lf 141303956185305))) (node (node (node (lf 86321931657363) (lf 3277079) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 8560262142083443769540) (lf 128108474425509)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954128038) (lf 16040845519) (lf 16712016041)) (node (node (lf 12013838499) (lf 3539321) (lf 12013838499) (lf 12013838499)) (lf 8389107741) (lf 119311441649815) (lf 17114718443)) (node (node (lf 128104984289447) (lf 138550948364346) (lf 128104984289447) (lf 128104984289447)) (lf 55531042086981) (lf 139103053717709) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548883) (lf 140754468831452) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 1638472) (lf 128105521160357) (lf 128105521160357)) (lf 117111478853827) (lf 1135028616763637916)) (node (node (lf 117110136283283) (lf 3162395) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 1286173) (lf 3473749) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 14027448521) (lf 61030211084363)) (node (node (lf 12013887651) (lf 3416479) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 999917878962176150) (lf 16040911023))) (node (node (node (lf 1417373) (lf 140754603065566) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 119861129461846) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 140202699579599)) (node (node (lf 10268893331) (lf 3408169) (lf 10268893331) (lf 10268893331)) (lf 1466419) (lf 129207314768067) (lf 13208364209366475784230)) (node (node (lf 12684861589) (lf 3318163) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 14295916739) (lf 1071986469458690250)) (node (node (lf 125905692565667) (lf 116558433779736) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 1117012018962530456) (lf 17248936145))) (node (node (node (lf 1812127763) (lf 3260675) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 1884262) (lf 7315234859) (lf 7315234859)) (lf 127008023109831) (lf 7181459491)) (node (node (lf 101715094462613) (lf 3391803) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 15906480331) (lf 57731273498697)) (node (node (lf 12819112095) (lf 3359083) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 12544200348022960848916) (lf 16980484331)) (node (node (lf 96218610196643) (lf 1376296) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969377509408) (lf 121510733439179) (lf 203416228479026))) (node (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 139653681234026) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 55531981545509)) (node (node (lf 10404368998033204142098) (lf 3162439) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 7449731143) (lf 15638257833)) (node (node (lf 1335331) (lf 3424627) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 990910679573102740) (lf 1957999)) (node (node (lf 57727649128485) (lf 136351522422836) (lf 57727649128485) (lf 57727649128485)) (lf 15235342531) (lf 68725718605853) (lf 140754200363192)))) (node (node (node (node (lf 1597587) (lf 1153060608667254972) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 136352864600136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 69825364451415)) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 58829979607107) (lf 1044961022799544484)) (node (node (lf 2214830101) (lf 3408215) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 5839167571) (lf 13355938164705535475786)) (node (node (lf 29139809902627) (lf 3539325) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 119311441764553) (lf 131407411994831))) (node (node (node (lf 385055) (lf 140203706269886) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 128657222615126) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 1144036915530088606)) (node (node (lf 10671546515) (lf 3309867) (lf 10671546515) (lf 10671546515)) (lf 3959840803) (lf 1053962173398212802) (lf 128108608413863)) (node (node (lf 1302559) (lf 3309923) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 14430134419) (lf 1071985919098699946)) (node (node (lf 125906229469349) (lf 125354526933016) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 52233044189259) (lf 17248919729))) (node (node (node (lf 5570256915) (lf 3449251) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 2080894) (lf 4094009381) (lf 4094009381)) (lf 1035945575865450695) (lf 15369789635)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608782372) (lf 14832738501) (lf 57731273269289)) (node (node (lf 14966579355) (lf 3195245) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 121510330785989) (lf 130307900350669)) (node (node (lf 127005338443943) (lf 136350717116456) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 122610245001371) (lf 15168323762))) (node (node (node (lf 29139004497941) (lf 3326223) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 128106595147913) (lf 13134568226422340206660)) (node (node (lf 102814874558611) (lf 3424585) (lf 102814874558611) (lf 102814874558611)) (lf 12819308711) (lf 14966989007) (lf 16712016101)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 1540282755446358038) (lf 69826438324303)) (node (node (lf 89464347826477860678565896) (lf 116560715481146) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1613893) (lf 12839492372788972978204) (lf 2072701)))) (node (node (node (node (lf 110512261243017) (lf 210015244632126) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 954862087519248530) (lf 3178789) (lf 954862087519248530) (lf 954862087519248530)) (lf 1450033) (lf 120410416455883) (lf 57731273482311)) (node (node (lf 6241624093) (lf 3359067) (lf 6241624093) (lf 6241624093)) (lf 8120639529) (lf 6107619411) (lf 131407546245323)) (node (node (lf 55528357437477) (lf 3441023) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429847708) (lf 119311441666201) (lf 140203773452495))) (node (node (node (lf 1695903) (lf 17249050873) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 1785946) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 6913040483)) (node (node (lf 963857191877664914) (lf 3227955) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550840499) (lf 5436448837) (lf 131407143297191)) (node (node (lf 2080595991) (lf 3457381) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 1744981) (lf 59930565189677)) (node (node (lf 1026919682362613922) (lf 138548666662936) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 17114325167) (lf 12765570287955625001034) (lf 1153052362330144944))) (node (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 138553766936676) (lf 11611234469) (lf 11611234469)) (lf 12101532526851584983048) (lf 15504007331)) (node (node (lf 7969822186296669536392) (lf 3547567) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608667668) (lf 1695823) (lf 66527500509225)) (node (node (lf 8191210140627843104918) (lf 3211631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 121510599237781) (lf 16980484325)) (node (node (lf 15503515811) (lf 109963242962996) (lf 15503515811) (lf 15503515811)) (lf 6644359235) (lf 999920078253801626) (lf 25233924152))) (node (node (node (lf 10182836931263069331474) (lf 3277077) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4228243499) (lf 128107668906181) (lf 13134568226422339960868)) (node (node (lf 120407194820755) (lf 3195211) (lf 120407194820755) (lf 120407194820755)) (lf 12819259543) (lf 16040714443) (lf 136904835899561)) (node (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094074909) (lf 119311441748119) (lf 13503516619794991923246)) (node (node (lf 128104447402149) (lf 126456320278586) (lf 128104447402149) (lf 128104447402149)) (lf 46734412161093) (lf 121510733455517) (lf 208915598639164)))) (node (node (node (node (lf 368669) (lf 141304358887647) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 128657088397396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026937276964839618) (lf 140202699612375)) (node (node (lf 47830836387863) (lf 3211559) (lf 47830836387863) (lf 47830836387863)) (lf 11879702701) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 14832345243) (lf 3178845) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 6107586579) (lf 131407411962059)) (node (node (lf 95119098552483) (lf 92369177608216) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 136903762026649) (lf 16040960209))) (node (node (node (lf 1543675923) (lf 3195139) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 136354072559706) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023060679) (lf 7181492323)) (node (node (lf 10330428900450345598996) (lf 3473717) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1466531) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 3424615) (lf 6375596055) (lf 6375596055)) (lf 11584834534455803985946) (lf 51132995510293) (lf 68726792429613)) (node (node (lf 56627600613411) (lf 109962437656616) (lf 56627600613411) (lf 56627600613411)) (lf 4228259873) (lf 12765570287405265141786) (lf 1153051262549885104))) (node (node (node (lf 14161207443) (lf 3260685) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 1876069)) (node (node (lf 50031738724379) (lf 3178821) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 5302214727) (lf 128108608659657)) (node (node (lf 88521357631641) (lf 3342703) (lf 88521357631641) (lf 88521357631641)) (lf 855786745484361882) (lf 8117540287063797563540) (lf 16980484269)) (node (node (lf 26940786663461) (lf 1474612) (lf 26940786663461) (lf 26940786663461)) (lf 14161584323) (lf 51133398294605) (lf 141303956185273))) (node (node (node (lf 99516071190675) (lf 3375385) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 7969930299079227113608) (lf 130307497681093)) (node (node (lf 981871590655615122) (lf 3227987) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954128022) (lf 8781650092566125297862) (lf 15638012073)) (node (node (lf 15235063971) (lf 3187075) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 122609976631447) (lf 16040943823)) (node (node (lf 128105521160359) (lf 139650460008506) (lf 128105521160359) (lf 128105521160359)) (lf 11953868503918762827842) (lf 139103053717661) (lf 141304224653533))))) (node (node (node (node (node (lf 548899) (lf 140754468831420) (lf 548899) (lf 548899)) (node (lf 128105521225897) (lf 125357748158536) (lf 128105521225897) (lf 128105521225897)) (lf 125907571876035) (lf 1135028616360984732)) (node (node (lf 99516339658901) (lf 3195163) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 1663051) (lf 130307497435301)) (node (node (lf 2214830107) (lf 3490133) (lf 2214830107) (lf 2214830107)) (lf 3825639465) (lf 14027432137) (lf 61030211084331)) (node (node (lf 15235113123) (lf 3441021) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 972895731106496662) (lf 17114718415))) (node (node (node (lf 1679517) (lf 140754603065534) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 1753174) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 118207768879251) (lf 3457321) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 981897982156300482) (lf 128108608643271)) (node (node (lf 14832345237) (lf 3342687) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 14295916691) (lf 1071986469458690218)) (node (node (lf 125906229436579) (lf 117657945423896) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 1117012018962432152) (lf 17248936113))) (node (node (node (lf 3422740499) (lf 3293443) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 1917034) (lf 3288703013) (lf 3288703013)) (lf 963883583378350274) (lf 106993846205060452603936802)) (node (node (lf 119307280507029) (lf 3440955) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834789) (lf 14027432133) (lf 57731273498665)) (node (node (lf 14966595743) (lf 3391851) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 121510599237843) (lf 15906726093)) (node (node (lf 11342766243) (lf 125355600674856) (lf 11342766243) (lf 11342766243)) (lf 1441184869865881632) (lf 121510733439131) (lf 1859795))) (node (node (node (lf 29138736029715) (lf 3244303) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 138555109113976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614601) (lf 59930430971973)) (node (node (lf 87421711769747) (lf 3227975) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163456660) (lf 7449862223) (lf 136904835915977)) (node (node (lf 2617548835) (lf 3473779) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 1761367) (lf 69826438324327)) (node (node (lf 89464347826477860678582308) (lf 138550545711156) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161633475) (lf 68725718556749) (lf 140754200232120)))) (node (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 8560118005452542083208) (lf 138551887888456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 810733705035423890) (lf 3211553) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040452263) (lf 12175256455500821782594) (lf 1062975421309026468)) (node (node (lf 6241394717) (lf 3424599) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 6107603027) (lf 13355938164705535475754)) (node (node (lf 55528088969251) (lf 3359103) (lf 55528088969251) (lf 55528088969251)) (lf 851282596235411612) (lf 136903762043093) (lf 131407411994799))) (node (node (node (lf 647199) (lf 141304359002361) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 136353804124246) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 1144036915530023070)) (node (node (lf 118208171532435) (lf 3244337) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 1679437) (lf 131407143526599)) (node (node (lf 2214846491) (lf 3375461) (lf 2214846491) (lf 2214846491)) (lf 1116994424494424216) (lf 14698569923) (lf 1941613)) (node (node (lf 125906229502117) (lf 126454038577176) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 52233044189211) (lf 17248886993))) (node (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 1035945575865442498) (lf 15369789603)) (node (node (lf 6789122479188201341064) (lf 3408193) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 15906480325) (lf 66527500738633)) (node (node (lf 12819095703) (lf 3309933) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 121510330785941) (lf 130307900350637)) (node (node (lf 15503532199) (lf 138549740404776) (lf 15503532199) (lf 15503532199)) (lf 6644342851) (lf 120410684874907) (lf 2039929))) (node (node (node (lf 46731190542357) (lf 3490067) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 119311039013061) (lf 13134568226422340206628)) (node (node (lf 120407060603027) (lf 3457353) (lf 120407060603027) (lf 120407060603027)) (lf 12819308695) (lf 16040730831) (lf 15638241481)) (node (node (lf 3422871587) (lf 3375481) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 1540278906820018198) (lf 69826438324271)) (node (node (lf 97318121824421) (lf 117660227125306) (lf 97318121824421) (lf 97318121824421)) (lf 46734143692867) (lf 12839492372788570325020) (lf 68726792364093)))) (node (node (node (node (lf 11275534473) (lf 210015244501054) (lf 11275534473) (lf 11275534473)) (node (lf 58827831877675) (lf 1736788) (lf 58827831877675) (lf 58827831877675)) (lf 954875284611965122) (lf 69825364418591)) (node (node (lf 954862087519273109) (lf 3227941) (lf 954862087519273109) (lf 954862087519273109)) (lf 3288719401) (lf 129206509478091) (lf 61029942616135)) (node (node (lf 10805813403) (lf 3391835) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 5839151171) (lf 130307900334283)) (node (node (lf 55528894308389) (lf 3473791) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022027194524) (lf 136903762043033) (lf 140203773452463))) (node (node (node (lf 1695919) (lf 141304291885304) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 125358956118106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 7181475939)) (node (node (lf 1253401) (lf 3375413) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 6241787981) (lf 1071984270166999238)) (node (node (lf 4228112411) (lf 3506533) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 51132995625029) (lf 68726792478797)) (node (node (lf 1026919682631049378) (lf 139648178307096) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 17114325151) (lf 12765570287955625000986) (lf 1071986469257216176))) (node (node (node (lf 14161191059) (lf 3178765) (lf 14161191059) (lf 14161191059)) (node (lf 12684992683) (lf 139653278580836) (lf 12684992683) (lf 12684992683)) (lf 12101532530700077023240) (lf 15772442819)) (node (node (lf 7969822190145161576584) (lf 3391811) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447589) (lf 5436465223) (lf 13282196222757233557544)) (node (node (lf 2214846489) (lf 3244399) (lf 2214846489) (lf 2214846489)) (lf 855787295844221082) (lf 119311307415701) (lf 15906676941)) (node (node (lf 15503581351) (lf 116560312827956) (lf 15503581351) (lf 15503581351)) (lf 97322144410151951708749891) (lf 990912328639266970) (lf 206716307046456))) (node (node (node (lf 10182981046451145187346) (lf 3211543) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449468971) (lf 128106595131529) (lf 130307766132963)) (node (node (lf 120409073901723) (lf 3342667) (lf 120409073901723) (lf 120409073901723)) (lf 12013854871) (lf 14966972615) (lf 128108474212521)) (node (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (lf 8389107765) (lf 122610110881991) (lf 13503584176538449985582)) (node (node (lf 101716705222823) (lf 128655343566906) (lf 101716705222823) (lf 101716705222823)) (lf 55530505183301) (lf 139103053766861) (lf 1711436585126035516)))) (node (node (node (node (lf 630813) (lf 141304358887615) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 136353669906516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026937276964864197) (lf 122610245099679)) (node (node (lf 1252017190694215698) (lf 3227943) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11879702697) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 10805813397) (lf 3195229) (lf 10805813397) (lf 10805813397)) (lf 16711622837) (lf 102157552558725185994768402) (lf 131407411962027)) (node (node (lf 99517145063587) (lf 98966247473176) (lf 99517145063587) (lf 99517145063587)) (lf 8523341883) (lf 136903761928345) (lf 16040960177))) (node (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 118211393151171) (lf 6913024067)) (node (node (lf 10330428896601853558792) (lf 3506485) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1466515) (lf 14027432139) (lf 1071983720075411622)) (node (node (lf 6375858207) (lf 3457383) (lf 6375858207) (lf 6375858207)) (lf 11584825526706189451290) (lf 1531274456545771588) (lf 13429720636300764741676)) (node (node (lf 56628003282983) (lf 116559507521576) (lf 56628003282983) (lf 56628003282983)) (lf 4094042145) (lf 122610379350227) (lf 811091))) (node (node (node (lf 12013756563) (lf 3293453) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 139653412798566) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 57731139264549)) (node (node (lf 50031738740763) (lf 3195205) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571364) (lf 6375989323) (lf 128108608659625)) (node (node (lf 10805821596) (lf 3482023) (lf 10805821596) (lf 10805821596)) (lf 1548349) (lf 990910679573217428) (lf 139104127590605)) (node (node (lf 22542605918217) (lf 125356405981236) (lf 22542605918217) (lf 22542605918217)) (lf 15235326147) (lf 68725718605909) (lf 141303956054201))) (node (node (node (lf 117108257235091) (lf 3408153) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 8560226109437932765320) (lf 125909316706469)) (node (node (lf 981886983952629915) (lf 3375445) (lf 981886983952629915) (lf 981886983952629915)) (lf 101167016493206) (lf 184723389923404) (lf 136904835670185)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 118211661586583) (lf 16040943791)) (node (node (lf 101716705222821) (lf 116561655005256) (lf 101716705222821) (lf 101716705222821)) (lf 11953940561512800755778) (lf 1135028616763703500) (lf 141304224653501))))) (node (node (node (node (node (lf 141841429446674) (lf 140754468700348) (lf 141841429446674) (lf 141841429446674)) (node (lf 6789194545579406164104) (lf 126457259802696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 1826911)) (node (node (lf 117108525703317) (lf 3244315) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 58829979623499) (lf 1062977070778040516)) (node (node (lf 1946378261) (lf 3539285) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 114912791199944) (lf 59930565173323)) (node (node (lf 8338730055520019054755) (lf 3473789) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 999917878962077846) (lf 17114718383))) (node (node (node (lf 1679533) (lf 140754602934462) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 125358687682646) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 1144036915530088654)) (node (node (lf 10671562903) (lf 3162411) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 1053955576194228418) (lf 128108608643239)) (node (node (lf 14832607389) (lf 3514795) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 14698602707) (lf 1071986469458493610)) (node (node (lf 99517413531813) (lf 119856968712216) (lf 99517413531813) (lf 99517413531813)) (lf 11732696719070832476190) (lf 1117012018828214424) (lf 17248919785))) (node (node (node (lf 5570224147) (lf 3350935) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 2031736) (lf 4094042157) (lf 4094042157)) (lf 1035941177416278210) (lf 15504023779)) (node (node (lf 119309428007063) (lf 3522875) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834773) (lf 14832771277) (lf 66527500755017)) (node (node (lf 10671579287) (lf 3457387) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 119311307530437) (lf 15906726061)) (node (node (lf 127004935774371) (lf 126455112319016) (lf 127004935774371) (lf 127004935774371)) (lf 1597507) (lf 121510733373595) (lf 1859763))) (node (node (node (lf 46730922074131) (lf 3260687) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (lf 128107668906183) (lf 59930430971941)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (lf 12416606375) (lf 14027448523) (lf 136904835915945)) (node (node (lf 2885984291) (lf 3506547) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 52232641470535) (lf 61030076833871)) (node (node (lf 89464347826474012186542088) (lf 139650057355316) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235375299) (lf 68725718556701) (lf 136904768684216)))) (node (node (node (node (lf 13020446866) (lf 69826438225983) (lf 13020446866) (lf 13020446866)) (node (lf 8560118009301034123400) (lf 139651399532616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 69825364451407)) (node (node (lf 954848893111279762) (lf 3277089) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040583343) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3473751) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 5704933443) (lf 13355929156955920744490)) (node (node (lf 55528894275619) (lf 3383707) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913260) (lf 119311441764505) (lf 140203773485263))) (node (node (node (lf 148439304618014) (lf 17249067261) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167055019) (lf 138552827412566) (lf 129205167055019) (lf 129205167055019)) (lf 12027664488512367419458) (lf 1144036915261587614)) (node (node (lf 14429642899) (lf 3309873) (lf 14429642899) (lf 14429642899)) (lf 11289668610479358230546) (lf 5167996997) (lf 131407143526567)) (node (node (lf 4228128799) (lf 3391845) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 14698569875) (lf 68726792478821)) (node (node (lf 810742502202319010) (lf 128653061865496) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551866543) (lf 51133398278171) (lf 17248886961))) (node (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 128658162139236) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 15772475619)) (node (node (lf 7969714099905612644488) (lf 3440961) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363446580124630417428) (lf 15906611405) (lf 66527500738601)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 117112149942421) (lf 139104127639757)) (node (node (lf 11745419427) (lf 139649252048936) (lf 11745419427) (lf 11745419427)) (lf 5033746499) (lf 999920078253867210) (lf 25233924200))) (node (node (node (lf 46732801155093) (lf 3178773) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 128107132035269) (lf 13134550210374361710628)) (node (node (lf 120409073885339) (lf 3490121) (lf 120409073885339) (lf 120409073885339)) (lf 12416508055) (lf 13893198023) (lf 15638241449)) (node (node (lf 3422904355) (lf 3408249) (lf 3422904355) (lf 3422904355)) (lf 68723570860061) (lf 1540282755446259734) (lf 69826438291535)) (node (node (lf 101716168335525) (lf 1523770) (lf 101716168335525) (lf 101716168335525)) (lf 55530236715075) (lf 121510733455565) (lf 208915598770268)))) (node (node (node (node (lf 13423018121) (lf 1720444884026638398) (lf 13423018121) (lf 13423018121)) (node (lf 58827831894059) (lf 125358553464916) (lf 58827831894059) (lf 58827831894059)) (lf 1026932878649893058) (lf 12913148743045081579550)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (lf 3288703017) (lf 120410282221763) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3440987) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 5839151123) (lf 130307900334251)) (node (node (lf 55528894341157) (lf 3506559) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 136903762026697) (lf 9372022478413690945710))) (node (node (node (lf 13825851550) (lf 3162371) (lf 13825851550) (lf 13825851550)) (node (lf 1053944579064430763) (lf 126458467762266) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393167559) (lf 6778806339)) (node (node (lf 18143619768329) (lf 3391797) (lf 18143619768329) (lf 18143619768329)) (lf 12148170899) (lf 6241755205) (lf 1071984270166999206)) (node (node (lf 6375596059) (lf 3359079) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051498) (lf 51132995624981) (lf 68726792478765)) (node (node (lf 1026919682631073957) (lf 98967321215016) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019321196232862) (lf 12765570287955624935450) (lf 1153052362329948336))) (node (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 128658296356966) (lf 15906218155) (lf 15906218155)) (lf 12101532530700077006856) (lf 15772442787)) (node (node (lf 7969822190145161560200) (lf 3457347) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447573) (lf 6376005711) (lf 15638257893)) (node (node (lf 2214830105) (lf 3285391) (lf 2214830105) (lf 2214830105)) (lf 855787295844155546) (lf 121510330671253) (lf 15906676909)) (node (node (lf 1035923583082487970) (lf 117659824472116) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 13356277955) (lf 999919527894007962) (lf 206716307046456))) (node (node (node (lf 10182981059645553156114) (lf 3227927) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4228243495) (lf 128107668971721) (lf 128108474425541)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (lf 12819161239) (lf 16040714439) (lf 16712016073)) (node (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 122610110881943) (lf 16040943847)) (node (node (lf 97318121824393) (lf 136351925076026) (lf 97318121824393) (lf 97318121824393)) (lf 55531042054213) (lf 139103053766813) (lf 1711436585126035516)))) (node (node (node (node (lf 630829) (lf 141304358756543) (lf 630829) (lf 630829)) (node (lf 96218878664867) (lf 138552693194836) (lf 96218878664867) (lf 96218878664867)) (lf 1630279) (lf 140202699612367)) (node (node (lf 1252047977422446610) (lf 3309863) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11879686313) (lf 129206509461699) (lf 13208337187768711561254)) (node (node (lf 12684894365) (lf 3277149) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 14430150867) (lf 131407411765419)) (node (node (lf 125905424130211) (lf 102264782405656) (lf 125905424130211) (lf 125905424130211)) (lf 8523341871) (lf 1117012018962530504) (lf 17248936169))) (node (node (node (lf 3422724115) (lf 3227907) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 139652607492186) (lf 3288703019) (lf 3288703019)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 10330428900450345598984) (lf 3522869) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824099) (lf 13758980293) (lf 1908841)) (node (node (lf 10805829787) (lf 3506535) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 1531274456545771540) (lf 13429788191944845393964)) (node (node (lf 1324083581899038754) (lf 117659019165736) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1441185969646010416) (lf 122610379350219) (lf 811059))) (node (node (node (lf 14161240211) (lf 3326221) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 136355146301546) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 59930162520133)) (node (node (lf 50031738707987) (lf 3227973) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571348) (lf 7449731147) (lf 16712016103)) (node (node (lf 10805821592) (lf 3359091) (lf 10805821592) (lf 10805821592)) (lf 4094124085) (lf 972894631594852500) (lf 139104127590573)) (node (node (lf 57727112241189) (lf 126455917625396) (lf 57727112241189) (lf 57727112241189)) (lf 13624729795) (lf 51133398294557) (lf 136904835801273))) (node (node (node (lf 99516339626131) (lf 3424537) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 981886983818403986) (lf 3391829) (lf 981886983818403986) (lf 981886983818403986)) (lf 104465954029718) (lf 114912858317001) (lf 9150634525732254580904)) (node (node (lf 12013854883) (lf 3375485) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 122609976533143) (lf 17114718439)) (node (node (lf 97318121808009) (lf 117661166649416) (lf 97318121808009) (lf 97318121808009)) (lf 11953940565911115702338) (lf 995415378645057692) (lf 141304224522429))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212c4c9881298e71d8c35a4c7182ae01ac05d489d800e226c41dc97d1075215e42b802e908300bc4328841113a06fa637c7110e1a12c42464c6d8e5e2a0a429c85312da1f3a635c06b05992dd60378b7498d3025c2c44c6786120a941af82ca98cb1ba435a485590aa0082631c30f0fa531861ba830918a21fca53cca7912e1317e2858c5d80de14fa62dc6cd07ee19aa62cc2a9106d315e5a3866a90730fac23e4837907220da62ac4290ad1314e4bb8b490a7d31464c28c4f909625c43e94c4d86ea1fca625c06f059931261fb866b188f29e44984c4587ee19ac499853c96df149c5b74773805e1dcc434892312b1310e10a82190b6a16cc06d80df1883122c2438a8e987f2cfc33648f192f623c21c8c3d9097e106a1c7c39100460e3a61ec17505de0b8261dc5210ba130e640388050bf62a2a61bc6330c6a29643bb8a5e986b07341074c33899213143434c318f06074435b4c2f95b21292600c443180130b62658414985714a422086b50b121e0c3c08c29816200da613c59114493096265841a98471e0c3dc4c218c8e1a2a60fc0110181307660e8a070da2271a60ec6c30d8a26ea60dc58308c21622551c5f7154530663c285030f71305e21c86b4982b1f142af4b598b1e2d62609c6e10d6d304618487d2981f2b1c3e74c0d872e0bea605c96f0f9d30260e282fc980f264c602cb8d0f9d23b64ae88ec98070ac41704c018f021ad25ffc6e30d6d2ff60e982fc97f723fc4b7484f920a1f44427897697f3097c0144bf786521f925fac64f0d692fce0dc82fc97e3214c484856897df2ce44bf4bed8b2a1f9a5f5c77915bd2fa637b87e697cf2c5c2b44be592e624325f1caa50ad12f864c7890897bf2c044964bdd83561bbc3444bdb8eb62f661c4880497af10a434d4bd58a421f2a5e9c6490f952f460d586ef173b19243a0868889af135c5ce486b924a211e017884710d52f3e1b58338979b1f1c3924bcb81ee175a5e4c3d7088d2f1e3b78810978b0c743f34bc381ee0d6a5e0c75500512efe59c892c977b0c8437c87e697772ed43f94bb9968e2bf25dbc4110d0d2a2e3ac8a8a976b29dc45c4bb385720d525d8ca7712012ebe319869a975b18cc34f4bab839a1ada5d4c2b9075a0d525d3c623174b1e4c4114ba388761ad25d0c28b006d2e7e18e87e4973b136440848b7930622da5cdc6c70fa92e6637c87e2972f260c4974b9592ee2206493888097271bdc3f04b918eca1a8a5c7c40d0ab12e364258970910725ec4414b8b92e225cc4674b89902a13944094b8785660d52431c02f01c6218c442c97d11092e1659d8814970715a427188109703214c4c6881496ff0e0c1aa4b7d85720bea5bdc975127a1a725bcc6eb0fc12dde209802896eb142c2a04b7385620c7417d48a586ca1fca426c84d11492dc63e188b5131e257a5b7c6190942175a5b6c75f00512dae3bf882496d311042c44b678fe62d964b78b63930626025b0cb3911692d7e2c687e696bb16343f24b5b8dbe1f825acc51f0b092c3658681e696a32d4445b4b578946175a45fc851117d2d563bf882296a71e1c01b4b5190922d3e4b787d2969b25bc4c188b7059d2d2e158831905f92d264278904968f1504499c93312ba240a5a2c9051687249c45e48ff930623fa5a0c3270fcd2cfe55a88ba967b204c59dc96d1673263c4c64b378d362cd6580896c96672b1c3ea4b318c361622597c4270d352cb6319866e96572634429896d0fa52ca64b5889c964f1bac3f14b25866e230642988c096471d4c4024b218dc21dfc35d4b1f88762c3a586cb0d114923be4bb8453109e23ba58ec74910092c6e216856909ca1a6a58cc56910322c5e486897313252c5621d86b891cb25ac4724b138c761f0a588c5130c1210b42b44b0f8a3e162c2c24b0d909a25d43ea4b0b8ea6202a584c85312da1f52583c7d5158b2b1445b4b0585620c7417e4b03854a0dac1654b01931e24da57fc4cb00512bf61fb866e95f718cc3364af98a1a1f0a56cc4c115b12bde28f858d0b052bd6478897b11b52bce3458689099a1d5c0144af18d161a24266841495df13dc5704aed8f2a13dc01b4aeb84621caa574c7770e552b9e31a872f0e152b9631a872f15061c2c571c97f1287263c4a14ae1851e00da56fc83110452b7631a871095b708ac1ad4ad98986200a56bc7c9068e174256ac22106ad2b4e1d88ad1875e00da567c82f104d2b3632687ca959720bc564c78510452b1e4978ac5930625ba561c9a900de276a49ec95d127929f653e80069583018c29f4abf83121a3255ec82f10492aee093835495730d540a885d0956f03dc2e84ab5909a24ca559c3f70a792ac64d4859d14052a965528908955f1d0c3914aad8c422aae30f80369553193c3e54aa7909223fc29f4aa590a623f2546c007032e2a32551c5f500512a861c38a88953f1c943958263153b130c0144a9b905e201254cc74310112a5e3bc8724952b20bc401485790c620f6010883d10ad20de41b8006952719542518728952301c4547c007151b008441b897b10a92a2e3ad802895131d443a78028950f128430f85ce950b1f1c5374a8386ea1fc2540c43b0b0129fe1fb8a0294fb00bc41d897d10c529ee431802e94f31fbc53bc84b130929d64af898f12d929ce1ee83d90e4529c6054858494df073435c4a6d8d620c02535c0890abd) (q (ReplayFast.packedGroup 6 0x1f0a322c9290c8921b649586448a3b23ec28e43d591ae0f52434c8d507a9219e46c83d4855f22c4157485f91660aba0b9c89102e50136436804c805f21a4017485b90ce00ba010c85f0041216642c8020908b216c0104007908a001a421c843000d20fe41f800695d7195c5754af98c6a2be2669c6d119a533f63288cfc9a9b18cc6a64c458d863112354c6510d5137f63e98a4699c701746714c9d8a5e32726c2c6331b09377e3248dde98e30c1c6384c3d857630f25c8c63b1721366636d8d989b3f0aec6cf4dbd865636f25bfc2b316fd33863628ce09863194c6184ae98c9e2ba26fdc6f119b5370e1298dc29a9f12fc6a74df98de61f9a6fbc19d034e08d26fac2b91b4137ce09386051be3009c1ca4b138942173a4b0c98312c22c4a6f7c4a10e4537b627c84eb0f7113b63d984ed0f7525c64c9897312e232426f5c4a109f5251e4ae89469bd326043e94de798a232026f2c01301ad378e38c85d4917325cc45c4945930625126f0c40f0d1d377e3a58723097e1a1a4c0c98112dd37760a583549bb7144c5084dd98e8a1d1c0144dd784520d4a430c861005d375612b82349ba7132c3464ced885233b26e8c37d0fe5373e08882cc90bb0084491885c9b9b182c6e5c5130ad137265b1890a9b8f18cc50b483b9076001a5e6cbcd06a5237e4b588de91bb25f446e4dc580a2045c0494dc382ee06d26e0c013019905fe0bf817d06a536fe3e386490c9a08d41a94dbd8026167406a4981930626043f84dbb84a60d4a6dcc765102136de11883529b6b1bf43f34db386ba06241654db18c3620aa6d7c5270f9536b62898a129b57264c4084da9881e1a1a6d3c35b06a6046454f4bc18eae2f02671c05f19c5369640487a7100d238e4bd88e29b4719b4339863707f536860e682f8927725cc49d869c9b3f074c1804d9d8a4217c44038c3b1b37173c131811915b200a26ccc64708721ae26cbc6c708521f3c65e856e9b2b185440a4ca18ca632826c9c7bf1a6a204a425c84b1275364605e89c30022280a6c7c44509d213dc3da4d8d87562bba6c5c5fb0bf200a26c4c025004e0e326c3c151076d36163608d838fa22cd434f4d8185c20b74091808e9aff0d944fa44c98992141a622c633188932b637c8cac9afb25843e14d7b833e1a226bcc7871aef0ed401b4d7597421aea6aecd5d1ae71e1c1d788249aa71be46a94d71906235666b78d6d159635626b7c787076620926b6c6251ad7188c01b4d698a1a2aca5c9c5911725359e375868e9acb04640144d6384b60e326b0c3b3006d357e28f858d0ab92be61fb8af90cd62ad44b24d5d806e2b4c31288269aa306546a88ce09ab705342c44d59806e18941da882687cb17442e983e5094d355e319863514ad355608c85d490c325ec4304d5386421f8a6a8cb3f0595353e1ec84a69a9b1a6c5ef866a9993048c54549518f8633242b4492f92f62542484c983125d214e42989089a970a941654d498a7a24cc3374d4790621f826a2c72f0fdd350e0dc869e9a83170c3e54d3f8eee1ad2480c973120134f63c488229a770ae43e5493192e624c24cbc911124e265c408487f92e621fa69acd35132934e639085d69a6f1bac3f34cdf8c661b1466f48eb92e623aa681c58b1a0534d649e869a98d3107c6344d3390560bc435b4d318e420d6a697c2bd01f134b615887ca96ab20bc5aa4d2b885234a62b4869b1a4f24f44874b098d3624de58489369a4b2cec4084d23931a2052690ccd7102124364b9890d0ad1347e5b287d09a3b0d745b34d1b85662f4a68cc7cf1a2f2fec29e4d15856e1f2a689c6ed176d2d0e28f8580920b24145a182cc9a230e744094b2387062c8a298c009001a14c2687c6350cd92196432802e9a1b10a42b64b37966e1f3a685cb650f9d342636b86869a0f00bc433895710f321e404e498d96122632682c7531535340e28f8a80993b002c07b8c9c9a031de44154cff95c61c321a8c7c909462a4c1a885d699fb102c354c6870d520fa267dc5090f9533e63968688909325bc4248981189933de1d6882499eb1afc3e74cf397de1fca678cbef102133be19180d4925f24bc57d4ced8c761a6a675c2b906a532de20f8cb699cb018c6724ce981060b8a5acc0a916b1339e20f8a7099cb0fac2af4ce399961f2a670c19515f5337e0ca866e97ef16545fb4cdd8e5a19aa66dc5910fcd336603782ce99af264c66ac9731275334e0ca82cb167e2bf2668c64f0e45333e05480d4999b1d4c3444ccb8012002c32c4cc99216260c4b04aa58a1610a41fb8569154a14f2663c3ad06b533161588cc38c8e1f2a660c35d0fe52f8e5f18caa997f06541694cbd97c225b265dc6d30fa9033e06782ed01ad32e6285853c996f1d8c34d4cb5872e2052659c32105f932c63668c0f15f932be18487d4995b0c9c3f14cab8a1614fa654c96f0fa9329e607866c994b2b1c3364a758f8629d43ea4ca383a61af2650c1d30d71327e18a87d2993b129c2eb4c9b96a20b4a64cc6590f95325e4cc88d18782214642888d0992b10a4649c7650d3529de53b893098fb0c7463e4c918d821f3a647c4290d3d32363b2869c99170fd43354c898a2a20da643c72d0bb22022642c2b105c5320e396880899031cbc3f84c7f80c6300a63ec2b105b931ee31a873107f219aa63cc6df10661f8a63bc31d05c131d641988029097) (ReplayFast.packedGroup 6 0x1c92672c6bf0606163415289c3032a147c31a8ce51322292c1ce88130eca398228dc51b107d348e1ce83131a453a7e74f87d09d5b19bc755ca7b097220f2751c73f0042253a742c58d0fc1394e3698a0499cb2e5c45b866f19ca0b3a0edc3d31d0a076c3038a4b1492270c5198a4713b6394c186860f0c2229147558d031d46290a755ca47061a280c36987d112de25d445b81731d2e290a754c51f1d4f163c752c0a90b053a8e36487d112de05cc4ba4ea18c8214644884173927a0a9431d89110a36146474e869d0ed2219441f8219031605ca74ec1bd037629f20edc1db14953a5e36b8d249d2b163c2ac4d258c8e1d4c344818918cd31ce69287d083b73a141e981db13ca2734532830d18e6296c3648e439c861f42639c6470dae38744c98b8d0fa21b4c74e8a0c83b731cc74a8e1d1326266445c8cd5171a214472689cb073a0d7c0ed8305077e078c6a541db86be0e744e58e53060a297c1df8d4b03b6323274ace97073a20544c9899911722e344288e950c8e30441af89cb060a1d4c6a581890d113a561af8a59138e3a541848c671d3f078c1df4e9d9a062c7c5d184f9029e18b274dc68b0d0e09840d74e999866141a74bc6bf073a20544c98b8d0dae3a5652c89c7061a1f42748c0a905f50d9e1b38e8f83220b2a742c3d30b1a2de2729c7491ca6362c4014e538ebe1924402825f04aa1a343928729081613cc6174a3991e221521e9ce5307a629245258e911c8228e451689bf1cf6275a51cce911c8228e4639c9b713c638744c98b8d06261f4a51cce411d223a5474782a51472144c4e18a47148a0c347428dfd18e6290a51cc2a51426270451d8a390a160c3474287d3146e31ce4b6864717c22ce42b48811083e31ca5f8cbf112d93a564ed86bf054a3a542898a470f9e25bc4b6891117c22ce42b488110d2e1b5c5214e958d7e284c51d850b0f9e25bc4b6891117c22ce42b488110d2e1b5c51b4e93900a2b647454e919496289437589db054a3a3c7208e910a26285452287e3060638744c9890111722f94459856b0c82190c19189a900de026465582cd106e177c2ed836710a93a461528a131472142c7428a370fc60c0c19189a700de38744c989011172150416783eb03123082747c6490e92200c402868709963a2e09385fe87a7394c1e98e8b14913a3642889989d17292c4ed8e41054a270c5198a250a260e741af8305102a264c45c88b31a9618c40c48e898ea63a1e37586889d0b18ec3b289111322204251fc4f7088921b632386d90d690f4e7298e4107a6279453289cd1cf629a21e9c9db0cb639041528e8514ce273c5188a3f061a144c3e9896f12da22dc4888be10c6215a42b583d306be319c1668189031600ec0038ccd1d0e298c436874908521a342088a0e9d0f18ec36b8a5c9d0b390474289cb1c3a264c5c68c109d0b390470e8993171a39c45234e838ea61a1a740c52308160fa273fc6d70d6939f632386869cf7390c7384e798cda29ec398883c9cef0e9473ac3a310ad39ce3e382fa9ce30c343e94e6f92ba2b146084e6d96c2270a735ca450c6a2442734c59b1cbd21d606f8a8e813b20ec43a809c9ccf1b7c3f14e658b2e1b943f04e638e86200a730c6df1485397e19187e49cbb0a944884e5b902a292a621c8d31286310c3864e4b9c96038272cc3230fc5394e4ed8a411ca6270a72bc9911c39395648889909ca739045b08a4a9ca30fe429e4e4f92de393672387d296c30e744ae8b611029392e4428a7a9c93144c2b54e4786260c244db4e458fa6390e4b68b391c3925761af895c9c83292c519860b144938fe11187269c7b13ac27a84809c77003c1f185849c730d941df4e378462369a71ac46d08e61ed2719cbc1005238c6209868c9c5f0a2414681869c5b074435e4e2b846237643924e299bb21c8a713c03509e2389639589270465388e37086b49c4313d427883e89c3f13d42264c8d8c76323270ec39d1029385e70b8e1b94c61cbc52a4e19829603e270bca631c22295270acd571c271cbc3354e118c6a19aa707c0310c5d383632b862b856a1f2a313c62b0066189a705c79f0f4e1c8a704c5231c0f19543e54e05829e02ca701c40308f5380632886b49bff0b7c17282b50361260e4c189ee9afb354430185589aa3157c092855898570adc29287ca92d317bc4b4498f815e0bea4c1c7f106d6276a4bec2510e49259e00482b712cd25ee01280f892e71a34491c177124525ae0ca8b0292d316fc2f989270051259e041896585c20b7c12f81b092c7165c4afc6e50fcd25761528305032a0b2a4abc2bb057a003a4a5c4a307d124ae2cb89298de21f9a493c72304ae1caa491c253035d24760c98afa92331b146a848cb8ca230aa010c8cb0041228646588a0805f248c01740079246001a322c9570c89216e4ab885a908b255c422484392ae210a28ec96b0a39217e4b5885e907f25ac41f489592d6225243bc96b10ed21c64b58870855f25f4157491592fa252a489c97d123923ce4be88f2915325f445448a792f6229a44cc97b113122ce4b988b29223260c6be4869930621a247dc9831229230e4c188c29163263c45848d3931e244a463c8d3118d219e4938866809b249c02648d9924e246246bc92712210f564ae83d482e725740b947c392d21f0a46ac9670f8522ce4b187c29163257c3e1489192ca))) (q (ReplayFast.packedGroup 6 0x3c4609080d69e1f3134786cbef1029218e4318a4a96f318cc362866e90c72de42d481db13860e74182804b854a0dac0258a47164a26144bf88b911822ce41668339102620545c48107007a33e409b8862964b0a941b58c4d0fe212ec5928f0b0212044419c8c4f859a22e4462404b854a0dac0258c4f12fe230459c8339026e2052627c2a506d631343f884bb164a313c78588c502120ce2785c5e91e13211448f404b98a20dac58382a5189a1fc462788c500960444322cb510599012e25d82a506d617a448d8921123e220c010836704861cdc45a88bf067a25e407187d10002000c02586c90c8a22c2592c2a516493c1e01d85170ad53c163b28a589e0716342cd89a49e031c2410e4eff88221a3a77ec4110ab13bee6a5836703162a3a77cc517008615aa779c2a506ce0b34422803d1112038a778cb511d5d2de652581db073a270c7798ef1060a0a941b58ef9102a264c4c888b917ca2d8c46182cd12d6313419c806f0a6e290409989a90ad62de45124ef9854a0dac09b86150672289446288b9059a25ac0378a411def2de44d44ef19de6270c2d48ef7060a0a941b58cf91de2204a67cc2a506d61db43b88275148a290c19b864f0dbe231446388b91316352c4b587f1031233e45204ef7938616a418282a506d63bd45c48ef19326264445c8b6311863b041b38c4d06721794778888310a93bd6152836b10b621844448ef5189a1fc42f285e710aa2c961b38243164a22d277ac2a5130a25fc45c88c11de20ce2779c9c3054a0dac523830d160e29046fe896f12da2d8c4618b390fe20cdc409872d0e0a084c3b18ed10e4a2912778c2a51d820b3403480e28a231444034853e9707184c5c14eef89c615a25f3c61317ce2f1a0edc1db13b53bb631a89e09d1301b40604e7b900e20143af8aa291a31b845d142178c7218dc41d41db83b60cbc5258a491386234450a85210be2085c6aa8a470c0e39ea468ca4b13860a942d4839d06be0c14468810512ba0b346a58a4100de06244d48b79144a142c7768813132622cc3188e889ddb1bac6668ed18c8e192474fca43124b1d945224105860a0d7c1ce82a5116a22f445b88c116722d244668339066e204c40a83c1077e04dc13a84e5020a0a5c4308a7b108e222c42a8885124a0564071861700de145c65584b70a8123464e18a4b060a0d7c1ce8a471dda319c468899313322e344288e9e91a3270c5258a47073a0c141af8b071482204c40a875309ca0d7c3e98ed112f204c44684eed917e25e46fe450f8a1e144441d4eeb87d61a2a774c6490d113b9e0be82329dcb149c2ca8ea49dc7142c5184edd81523b72770c5271db6162476fc619006d3b762c9843b0b093b6e22180369db303642e84ed787ee1b4429e87bd15f93b56137827903c93b462d48ed09da709d419f4ed18fa625bc45b8ec111860a94402880306ba176419c83371b363b3e288806918a53b365c688c49d970fdc3394ec98c6a28aa763c59109052c9e1918b269d8b195c11387249d87142c2b54ec1854a0da475fc07105993af600881e89d771c3425887109d5b191c3a08eac9d7319243a6868c9d6f004422b4eb58c8e3ab636b86889d0718d4398870c9cf306543198ce10ee23ab273ac6350eda39e2583c1950d9e2c1c6a54d9d832a19ca6cdc27510c5355640388031b36174262eca891009085e2f888071006098c2908d9d042e1d243ae80290232048c2ea856115b313c46a743cd9d660ce210bc5f1100e200c13185211b3a085c091802915b217540288e18842f098c29085f10aba15842cb84cd082e00a41ec8d5483b7276c0ed8a491386085c523830d16a228544e18a33061a14345258c5d1cea0f34629cc530fa50f3651986110c1e28544e18b0b14820c342868069079936ce308860f1d423a0a1e6c2a50fa625bc4b688ff12222ce429e863107d60f347418a450e922c746d9868c9d07190c41d8e8314f539d650a8a3313863174757830d14960a9475a82cd06d239d275aca151466270c62e8eaf061a292c0388e758a1a1f4c4b7896d11fe23ec59c853d0b6a16cc40a881101ba12bc26f8e7498bb270c7578a4b0bb2176c2ef883d1ce225b462e8b390c1e18447318a7b148a3a0e1d18e6d8eda204a62eca4b12da2ce440a88111cc60e941d18a450ed629ea585c30d0a1a0a940ca86cf0fa225bc47f88b712223abc16786370c7201c4034883710aa0f4e2ed8e50842f076c50a8a330a1a270c5248a4b054a0f4c7368b0b18ba29045bc89a900de085c45a88bd11622d2431885410a7e0fac2ec8e63148a18ec52186d91d05085e28682a5059e0b340c4835d163a291410b853f11fa22c4318863b14861b646664217854a0b341b486110c1e176c2d682a5059e0b340c8835d107a2c7453d8a450746085c3b6833f10263ace463899898bb270c152895d116a22f44588b490c6618d45218a451cc6176462e89a90b2a2d6a736c30306161f942ca89a8961729241528e6d148233944d4806f1c3a264c48088b90a7e1764166835d16153ac61eb85889d5f0c341b3c2a506cd398616785398f7a14e43374b798b2a2de272fc50f0a2220da672c5951cbd076e1e981db1492270c5198a4113b633947378a4699cb0a944e18a4b0b1a1f947428ce5148a0e744ae835f16c222d44608b3906720cdc40985b104261d8c3a188b10c62) (q (ReplayFast.packedGroup 6 0x3a727d0c1490bad3e7e1fc83f1151d3e7627885d49a1f05140ae47f98e760ddc3fc474d832e343a3a5c74d0e9600a27cdc08905bd3e6601280230ec13e5e2b68d279a4e1a7a7cac6f709053e4e1f084e908993e46215842d14f93e3e1c4838b00512bfe402880307120e2c57f4bf9900a200c344812717f13e361c283871b1600a426688029f1726143f84f8987ae11327c3c35504aa0d6a138c27102d6086a7c2cb8706b20a1c6ea4f8383561a227c0c375060a06547bfc93111723df63368f7b8f7e0b2a7bcc3ab01653dde1d683529eeb12bc1fd4891912219aa546c18f151934fe3278d3e9ee70dec39d87f09ee318e415389109edf0c7417c4f6d907a3da27b5c6230f2620aa7b4c4e1027a29ea7b3c515084215b27b2c1cd064208327b1c06505520b327b0c01308fd38963e38e249ebf1b3c3e84f5d881a04b27adc60f178d3d663bb86b69eaf161427a8bc89eab2cfc5bc4f53882634227a8c60f10213d3e28685b49e9b013c0464f4b80de318c562cac5059909060b3824104393d264628993066e1c14409498b92fe234c2d948c7918e262a7a3cb4911a9312e1838c4a90d711741eb84168c2f21ac30b4f2199aa2f9478a4b45968a150278bc42913f9224655a889096db1d745b64db38c8e36ca0f0c1e113b53c562148f018d361ef42b44ef58dbe1f9a779c2bb1e4107a6137827903d1374e12687f099f31cdc3f84c4f8c7e06ec34e4c158ab22c961ec8999897e105a4c1cf1d0ac123ae36d8f16911f165c3788411182a1a2a1b3c42908a107860258a4a83b719246e986490d1a1a243cf86ed14e610520c5c50d0a7905ce2108f38825b147c2c58558820b14842f8855c80970a940ed8173138620cc524836b073a0c140258a15025a20545c4881319f23bd4082898512fe262c45c88c110a23b0419c83c1026e223c0ac4105873a04b4409830506d631343f885dd0e5a04144ae8b03148206243758f14825b0c141b582a5132626444cc88b916c6230c4288ec1189a0ce41e085dd0bca04b4779404b860a0e741b582a50a66062c3038f3d009616a4720858d1686313c20f8c4d130a262c45c88eb10a225741668b03077e290403181e303c2157c1f5841108a6280a0c5c533060a0e741b582a5102a2d844c98991148222e45b182cd16060d9c59280630312062c2d489829deb0dac152830b1e8222d445f88c113160ce462681370bba3bd20b8c1711e01313e15285d90b5a357c19c8063189d3d1645c82cc925316744944f43976a31327a0c30b18953cfe5da82cc9e7b147c2908e409a6b1dbc2138d35178d3cee208855e9e7314542b44f318a262442769c50b0ad1257e2ce895e99df02a42ca8cee950316445404e799e62173a0b9c1db02e61fac41a4d258e821a1a0b9c173132622e45c68a491386291c18687d10d7e1b3c3648a411a4a290a738c9230e5133362978b0b857a1f2a583c6d70c8e3332198ca5f0c6a29420b9c3311492270c5238e1d0c0e05cc4d48b071d523902583c9c30a42181c52485f10ba203641528e7112de230c76941738c0e2c1c7208607160e28cc308860f148e0c345858a430d921f444b7897502e639e45224ef185763a5e32b87ca9cf30c3436487d112de22dc6358eaf11862e5c152839d10261d8c73c8a410ea63b44392835f04260cda585c51f148e0c346318ef112de2e5c45b8c6b1e7229141ce881316163a5c5204f398c9e1f2c15e82bb001e11042c480b105ea1af43c5878d006d2c1e05a8a470a4217c42e785d11e3a15742b083eb07b2318c4b78975172e23b45838a410822280c2d286d30022114c20f8589015e3cde0078c8385762b32583c30d160e1b3c6ce835d19053cd600884529e67052c0304b0b8ed62c2a798c14b0ba9223e42d888e9e5f075435e4f2d812e02f2795c4850e453c860e782f897eb28ac5fa8a289e3b045c028808c9da70e747924dcf854a373a585c1950d9e39d2198ca49148e387450a89c3054a3cac519860f0c222c2c5208f211de239c4198896f0bb616b4461883d1e3a29ec76988129b671b6c5d143318a1a270c18682a51ce23b3c4b788ff116e23ec488853d0c6236cc1f58a450e921a340c489231a961ca439284850ec616e419888129e57270c1868a150b523c84738896f116e230c1ce881317120d7c6cdc2a5059a0ce419b8069026e366a794c7491011373e1b48dce9e4f12ec41e4f2586be0ce2791c18b059d31ae152836918d53c8618687d3158a3b02778c30d1de1076e0ed89da9e3f0db43f88243066d3c761d283a314f53c6639d891c9def02040944e85897a141a431c96f16c622920edca4b13860c144e18863054a076c1b58a33073a3a1445a88bf11822ce44c58339102a16b46264e85873a3c6477b8a15054a0dac6a58367059a25ac0c4818b00c629044c1897f167220543758e851c81260e51982a506d60cbc4c18c4d0e5a12ec2ec85e310b2357c7208a25102a144c4c989911166230c31883390d12037c36c883f0c7a290a77bca33054a0dac2ee8c4d130a25fc45c8b39059a25ac40a806f14823bdc7204f1994660dac5238b0714823c744c2897f171a2ce43e88813102a1afc36486d30ec63b4478c8e409e3b0dac1528c4d0fa63c6e4b7896d11862ce419c85ad10293c665018ba314852436214890c9e2f191c5db4f159da21a22789c51f0abd) (ReplayFast.packedGroup 6 0x240465135856236048628009211944ce3758d469e7f0dac79f5131811244be19282e0a25b0c6416e512b86ba37a2894c36b0fe1449e1b28de8a24b166c891c32b0fcd448636b86b6a23f1b643f3511d8b361bac8704b9986562e6288dc177036144661c18808a22f16642ae511580c60b927c5c2310e492cc62938b30930326043e74f7d86ea3e047c543c5838a0be214ccb97116e3df2136c3c1078a09b414c511380c63f1a44ec89d037d304e3bf8c12a2231dc440982772205347668e87cea21f1ce442b4d4399aa350a44dc00b0119070644d81c0a21b166c77a510b916e0b4a884c3f91a31441e124824f0789091e1238298a20b18d465351038c661a72880c2b11edd43fe15c8daea1fb1cbc31a8c810cda43ee1ae818905b943e60ba81b0a1ef08441078175036943d61ef8446a1e704341e050f18a26182c62a50ef81ee30ea876c81521d704e42b550e98a163462873c37921cb179c3f950e38bca0fcc29e50e186461f9a5bec3ad16f9437e1fb8d18a1bb197c1fe50db82fa0d6a86cc52d0f95435e03782d2a1ab026c30a856a9ddf13947774b8397c22ce45c14ab78a5e2ada869c1a505c543461cf87711025433e5d88ff0a19b0d943f850cb86ee0efa864c4a30b9d29be36e8a6ea18f0f6c3e550c585c2013c6c050c387c6111a860c3e3089942fe12483be83f70c040fd82faa17b1f3c563866ea17705541e0486390c61f3a85cc0f706b142de397866ca16b17843f750b38b661c0c40850b180fa169268fcd1f0fdd42be2ee87ee9a57142c69550ad86ba0b4a855c59d0b2e0252854c3dd0835429e07b85d4a14b2f8462a50a387ba105a850cb971215427e1ee905aa13b144c72a9012a1371cb48004f23854e3c8a84cc2b30f95425e39687b4a12b02242ae50938cde1efc1674f8989023e24241509187be1c8a61fc6d1032a30fc4ae508f87060acc1a9499994e62662846c2fd1ffe0bea845c00b011d422611887289f470b8416e81231f45421e15982dd210b0dfc1c08028a1070ad432682e105ba1a243458123099a3e8e1318028973b1afc5ce451596022f8478085690ade1dbc3de85150a2e3e8a780cb0117c23c0283fc51f20fd4206326868ca0ff16342ac451b899e049c01445198a32146a83ec8fb0b663d3c40a84df026a00f4083827b10b6219453d8889107e085c07082ab122141ee1c288049c9716ec2d981350212392a83cc80710060e1c545507795120e2c4035075926222e47bd866e99171ce4645507390262e24097826f14f541be35b906f0d6941c637087771a7e1adc837c43520db074c007506b8042253c39e50698cc23dea7cec5211f3a30ea833c05b1c0941963e482f905fa05340594f9389063e4c23f409180aa0242831c123011941862398c2ca0bf0b8402a8d809e730f2479c505d824e046c1ab505b899a105a82cc60b1021415e2cc808ca0ab12fc2524fb784aa3eda829c11901f1414631d88b2a09f094c119504d8c9e1af2825c2df05c60c9c0d848178c2a0e8440b4a8d87f20fc45465045963610ac248886683cb18cc82390451daa0792822cafb123a41120f2ce9d14f60794124883c9dab06f476a869ca093026c2b581310175411e0c99045831a2a3a821c18f054e0b3a5fdcbfb0a812d160378b44a08302c417d4f439e862c0a81fc64f0f1a3ec281ec78910493ade0088eb709aa114a81dc73b20730ddc3f85037828e02ca5a3c6e317552d1636883f7168e2d121b8c371032e0b4a81ac56d037240ce04b8300a063026c3068ec2a05f0a5c0c981e4a05b1b1421483f71e6924661af82a5123140ae2f187f2a053184440a5027873a4082812c0b1060101ae1be806b05a5408e3098bc69fcf075c1468fe6a037144c80d4b45832a2d143df8afca0431d94409501f85260efa80ec787075220aa5f9c09717e5406e305856a89af135c27e50198ec61c9280bc7391e1540561d08856a027182c40a50118bb23132807c8310fc5403630388269ecb1b9c7b2500b8d9e1f3a804c5cf200f13e439150058f1e187c415412f825e04c440a500390561e7c413500198a22a0a7ffc28b03ad3ff615489109ff7053c0eb83009ff30be418080a9065909ae13b826a9fef05b40b282ca84d709ac1df44d589aa13f27d3c3f71f4e316a7fac38305c53fce2ee87f29fe314342ee853e9d1f0dc47474fef848a0efa7f6c77f10553c4e2c78f129fd708bc1ad4fe989c21a6a7f3c2850e493f9611783af06b53c3e2ee860b1e1d3f8e1ba83be9fc308d41ac4ebf86e63afa5c5c7d317160f02212c613084a15a27efc6e70fcd3f7640a8b890c2d2416037890518bd3f6e7a182cc968b06543688b449e7f3cfc3f84fd98a1e29ea7ebc783050a1ada7eac76b10c13f4e39c8d9d1fa312dc3f74fcf807a03827e6c28504693f2e65e856c9f931bbc3474fc78a4215827e2cd9b1e153f0e26f8fc1879612327dfc5890b16111a7dec8b112d93eee7dc83c1021a042c6554fb98226043c6554fb7868a08ca7dac36b1bd13ece0cb837105953ec611787248cbf2d8c32f87ee9f5f1ddc468465f91fe244432f853c9f5b1e0435b4ca58d9e065465287d09f5705440a583569127397c44981989f5318dc31c8836968b0fdc57e82cf0f7a2d127d3c7bd0a81050606b80d3028205727d2c7c705ce1f7c35c42f185e21af27d1c69f0136)))) (q (q (ReplayFast.packedGroup 6 0x3a260ab8e88a57b02bc2958588a5771e0495cc783006d09763dc87b104ba0a8244ac89510b14ade31280b1076a00c46cf86b325321624295800ea56b128c8eb518da31a0d4a959c2b106323682958c2b106324a12957c1d5255b3b6c2c444d58f0e4a1a22bc45309aa115a955c2b10632459a954ca05141a32045044b959b02023c01181b0817b0c5c00887d7172a02f2586c31700222c32953c6b7254b075460b52a38dd21aea950c2a11b1d4a7e0d282e0a53b07541d982f8a5371e4c3ca8036a53335b42948588a52f0eb441552958efa4a4e14e87b4a5230adc15a800ea51f142c4a8528d8e4e1c8c0c282329fab1db47ea4fcb8a163f2c3e7528b9ae62094943c785006d20064009286a513021416f528785be02145455285839a0bf2941c5dd0b714a063d787a704c949f693e85d0a4ff148461d927d8b9e03bc93dc49b00513c9e1ba88cf130a264c7f183c1150631341249073021a3c9a93cc7c50e56249c77352778a5a49d6297800ea4e70c8c1908014a4e316345a14dd7870a375a937c6fd0b2e49b619087e69f470c641588fa2a4d70c544d75269a0ca499e0e2800ea4cb30e492c925ea4c7165c37b8d46a4c30d741af8ba913e5497e40288030bf23e3a92ec19f0d1534863b28d211919496e403880324b31d647c74b7192ba18cc5b852578d6e28fc35c5255a17e20f48394f1b92de2d8c1b582a51e363132929c14f02a2367a116c22d006d49463e481a107120b8a924c795104938c69248389071638c2924c7c905c649242a68b6d1011493e1ac814901f549361d48036a497181c27a88110d7a1d9451452498f92022c17152478db6305a922c80924870e1c920c385005148fe4038803070e2db291ec48710ad38c63e2802916da38c291dc82f246e30e491cc3851b1548de4179078a46b0eb489d882b06020c7c70252338a3e289267fc63519021cbc67f52318f8a1e4c41584f50d7948be2148950a45b204c5c48772a17f093c85f4fef84963fba915c0fb005205241c2822506a548a61a791d0a44f1dec912c77d006d488691086552447195c00752218e461ca4144877b006d487e03e9116a43b486c4e286c91499486e36086cf138d486652986cf13993ef62858fbd0fa5485e360819715f6093c16552158dc21e04909c4390d75484651e901314d1483e3bf8c130d6a10e45d0520d8c661b043354ccf863e333a905c7430e4d48262f985ef0051481e3e485230a4a0b84902c19d001d480e044811f02423e6c3e4855ca3db0c6c04491eca16f18d485b520186b6046407d51ff860e3d8a8fec6530ca2003a8fdc64b0c9a003a8fcc26105c547de31080369d1f20ec41e82a71d1d31263978c48a3eb1f1426684cf0ac147ce0d58f830d1647c62668fa2a3df2cac80951ed9f360b848f5c25f23d3049c1c951e784c6098417251e58dca11f423c859d0029478e5448724a2b70bf435c915b0d6d478627991df8a4e175c59885cf23bb046c8b651db875e0d4c144882a9bbb05446ee51d98bde17528ebc7290e460a2411951d38e46474c39351d58ef238a4393882523a7195c8e8c2870465473e2fa85f7239b3e3c62e5077a0ee200a8e5c12505bd47262088efd0d0e1a2c6a884cf238f09840144f338f8e1f140a78f32a38b13bc1ef84a4a387003424f8234a3831b9c35b4b158dd22c528dfc0af060146f60cf8e2ea37700c401a91b9888a46de00580b2a36b1e54415516d828e45b28d9c18904c946c63198c5aa35705448d551af8d9a0fdc22851ad8db61ada8d5c1490ba146a60778358a34f10dc2c051a5853e083a8d1c76513c1456637d9158a3430ed46b04fcf8b7216cc09b8fcea33f0204030519d966a440a8cdc21304c9466614d87b6a32f06e488140ad815a003a8cac14d00c137961958de4a327139c74240a18142003a8c8c1e113a1463e12882a080930124070518d84261c328c5cd1117de43328c4c1c70419461e0ea86b6a30b24444c8881899e333c46a2518384be0d4a0b7c16f0439460621487651a9945fe5f78e1ca2fb2ce44698815102216cc13d84df0ee545ee31a8e12a2f3128c222517787ee10a43618d4ca2eb1304253517393e206544dc51718bae173c08d80f8a2df008c302516d80ae03e28b5ca150bba28ca8b4c3910bae173c08d84cb0c09459e0e482f8a2cb05740af811d0026034a8b1c12307294586190835b02fa075a8afc3b30f2220928aec47f0902131420d515b829a2bba8acc013041d455e1468036a2ab02c42c14c498d8631227a5c30f1e95012e161804a9c2b1c0470a474d8e661d324c7c2bd131d180608b80288bfb17f40128600989318cc62441db8e82076a025c80d009532961868ca492330c1448c4e8f860a3a3a7a9c7551ea52476362891c9c4f13e47134c938c76324a71dc7c51c7533f62918cfc9e331b1478c50718c9e41c2716c6531c59422632b9088a1eb1e248264f7587963dd27bbc2b91eed05c612181709d03192c7404ee7850a3b9a84fc4ef21e919ee33d909e9f6f060c7db504f82ee413a8a9c47f09d2120a60bcc17006d454621c8e22a06f015c81b514f9396073452c514d80fa01828a5cb670fad24a61918928a29300240d28d80a28f0c7416f5145922a29ea8a1c2bf0f95450628f87caa27f23fc65c513d80220c440f5513b85720eb417c5139856202a418d82fca26f) (q (ReplayFast.packedGroup 6 0x4d029bbc2bf05164dd61158186a6df0ec401b4f05a6d22b3400683eb0722106422e8f0502a2493298bc8090686175298aca6914aa4c549b74f05a1120afc1cb93170ba6173c07a834f0f8a00dc5d0828f075e061c71681890dee3c129b7d00b139d4da656693690dda4dba9b9c28f050e1c929b7cacd26d211bc006841b07224dac012800901f2174c9b785d50a4e18ba782c6bf26422efc85e8f04977f2efc5334f059e0a29529b8c92d156a2ce44ba88150fa2299a9b7c00901f2174c01b936d85020a3c40f87b6a6d3003420c84150c9a1a0c01284bf26d24dae0a881490ba54da60048037174203e414385d50f92061a9b3c03326cb00d41db4b85822e03e2566c033159a00d45c283b6a6a72ce48104c8f946229746478a0e970b2e142908acd0066002430f85cf1f3a124c07c811726a64d8e239855c979f0a945e753538a4200346418416970b00345c2935309264d025fdcbfb0f9d4d8606980d5023a024a9afc63b0d394d7650d863b14314d6e2938580a6b3286c6908a18a6af27b428589eaa6a700cc566803526a60eda9aac7cf14bd4d4e5c28acd006600340048c9501f200949a0c6ed08292e16566800d1709325630f85d2970b0e4401a803326760eda566c2bf170a14845668b850a420afc00683eb26821bdc20b8027097e131499d8c9526a305ec3e54c958a42173c30c84f90c0e42247ce834310120afc8a18181192942864988cd5269e4d3264ac6df26421be437b8035072e1afc15087b70fb60bf416e8097214220544c9893119aa4d349a78a0d145e298464a8a5aa69f4c849a4534d949e289c5268a05269710a464953498cde38544f08195139142865078a69146229742148e17214215ba9a0cb851f3a0d0c404934109e2422435f83eb075a4c7c3038397102a264c4988b8d10121afc1f590890f9e4d1e52f8a5122f629929a0cb851f3a0d0c1d680ef0a42003435f85cf0926128427984e7082e1b8437d9340a68b4c4c409534180520fac4048397106a1edc12c931f177e4d049a1cbbf1c8e4c8c4b7896d171a2e5c59c934314c2408452d534390264c4c70a8f2713c14d068438303267a1f5a5dfca5f14a229645329021177e385299ec96d266f2ce4522932fa042290a98fca6714d21f3c98acac71c2d3c169909343262642f47828a5ea627293c3b28a4c970b00345c286f70dd610625c2c2bf001a0e5c35f93130c9a1bb434186ef0dae105401384bf098a422499793150c0e13e498f911910120d040c381b914962e1499a93231a42297a991ce470fad4c7e01a932ca62b4c4c997800d0dda105425f90890dae1a0c32682bf072e1afc98f85d3262a0d3c3b19323030d4cd63e78a58a663299c53489e71c8e0dd45c553238372292c99e893d2646290a997c6ed0c3e1e1498f9314a62700d400683eb0d7e106c1c88419004e131484486e10df64cc43e2933b262613e499781b722324cb2997c4f9006a4cbc3039321057e0e5c1a0818703724cb488c9319170a1f3c52f8d2114b14c6699a89e6a62700341c8933b0d7e0fac20d8025004e131420c86e10df64cc43e2908926420e5c98c85d326260d3c1a187632682062499b93439026264c4988b8d0cde1f3c5285341a6420afc00483972652061c0dc8e1b267a4cfe49e869d14854cf64ca88129c37386c534533b8c3e1e1498953318baa173c1a1861f09f24cc299cd0bd14a54cde53390bd14a94cce52c89c72666293299aca67139e2954999c19521794cc601a932f90124cb6150932b906a1eda70dca67139e295470d8ca513cd4ca616e82e30636023a993c32705b94c9632987caa64732343508a09085228aa990cd57149e18ec526531f8c9a43fa98ecc0710294c6e31a90bca6334c5c2499244a62f174c1a18808a62b1a0c32682bf001a105425f84c50ba613ec1a784490d56061a989c5cf0a42106c20c84c508ba13ea988c38700514c3e236930d898a105277ed2331df94c2e014849b1c514c2615987250e8a37648d4d08523514c1e0a6814706b54c1652d85dd146d486e0ca830503cd24de3608937220546760dc81d3038a29744e7921b233a402a864c52d21912e6e1878b9aa6071f1432385850b064c0627a90c2a5ff06f497ec7690d39496692c88069feb0acc7fa52fb8a423e746a785d48c8b15840318644a5f31edc3d8827d04a21bbc1505189833a462297bc6ef23e54bd63c4882aa5e71f1c17052f1a466163c84a48c98b1e3c4c044855d0996362c7c781a705c90e9e46483a69e27022478948758c8e1b7435b40db81b621d2951c43b25454bbe08c80fca5db20bc93252478c8e491a975c0a306594ba632386db23914b360a582b906b6377412a8234a597189431192e703aa4b343e382bb25954b360ea8301259a15fc71652e7857a00dc0ea91bea5cb03d401b52e386b60a141804abd8f0e2af28d3c58b234d4b86457826ca5bf0724180408d8abe354404652dd8ac203142ac52db8dd210d45424d6ba57a18946b552d9857607148125299806e10f494c52d7876a02ac18052138f26484a96ac3b525a7029c17f4bff8efe2ffa968c441001d4b3e058929a9ad735ac95e52cda04a46fc94d91fd25974b040075025876a4092964c443258f0ea4962c3ab006d29be3238a6ea587194c95d86bca583110435e4f2d9e5a0c0295fc2810f6d2b8627c815115c1) (ReplayFast.packedGroup 6 0x7844fa89f113f21cbc9a2537fa7ba4fbc23793df069a1afc1f585f12412155c37086fb263e0e5c41a937f056230da9f7c34d09964f74709c521164a4e7c20b4c37986e1edc12c825b053e0b8c8824c378ec6204c4c98931171a1f3c5288a5f14ca30dc709510583c227d44f889f913ee45cc3979104a7d7161c8b685d6a7bf4f7c410c61f273220829f2c6f7082d4f7e9ee8521069a4f7c00583d926f14f7e9ee8521069a48242f884cb07d6105c9ef93e50dee4faa9f6cce301f14fae2ec93e10d7e1b843c28659104606140bd87af04ca0d749f48a5113ee297c532872f130e2ad470a53e98f9e25bc5b193e78fe629229f2c03727c700cc0a48d4f0bad4f864ab87caa7bf0d349ee85f30a4200d40188d4f0bae03e43708ce2a7bb0d3426583911e0a4da461290a9083a002c29684731332175c41081510a5a0edc0a880350c5e36bc1798584a7b7142c6a453d5942e43a452853cf926a2ad45a48975279b1f3c50e8cb914594d1699087ef130a25fc4988b391c2e19ac9a253b1984a14b41c8939f80164de64cc85d6959b287c51790e914c920860a8881f1042187c9cf49998236052407c434d959a0d344cc93cf0cee1a0c9b993b108164de49e693c5001d4f3693f8c3b04520d0c39287a18f4209929d8d3cf0dda4ec40a88999069a4f3c33b937327764f529d8c999069a4f3c9d893cca7b3421417153cfa79e4de44cc93d927b64f141a68acd27ba100c00753dd964a2b849e853db875226629ecc999069a2b349ebd0c9156e003a9e7c999069a2b341c8936b214e4f349e793d5a7a213e401b53d18e461c9c3e2834f0ba94f3e1478a73001d4f362e785d30f8a0d3c394499993324f345669379069a19dc9b993cf27a14f4e0998856a7a34dcc61d8b1301f2008c8e887250ef20eda9e6c34d133219dc9b98acd279a05449e7ce27006d4f361a689990cee2b3486486ed27292c4e2978b13006d4f0e0a4800f0a5e17429cad3bb272a10524ccc999159a0d349e19379076e2b341a693c326f2266429093cb950e00da9b6c5210b9e1744592938526c52666566834d27864de42908035051e4dc45398999001e11cc22e846f0aba4e140278c3b161e4db431753c387224dac9b8803724ee173c71384f92152009c8e95395804e475a9b8c28f1c7e474a1a6c34d26e219dc9e18521272a4bea9e4ccd720414f0e566834d27864dc29e3cab7275a173a9e1c6ed27854f1601b84f1214d4f0e33b82b921b24eec9cb53c185724362853c52f214d4e4e55b93ad27252e6e15b8ce891df299c50789cf13ce297451889b508522e6c00888ee9e6b28244e48a5714563cd44d753bfa04227cc152836b1e9244a29ddc4bf07b210529d4c58327524d6a9d8c4bf07b24d029b8d3b1069a19dc5669371076e00d493b8d4f277620242ea8119277b2c2c07c53bb869a1bac9b893b1076e0a04147803527713cd62148f34a7734e6499553b78562431417e53b594ce297c5058a2d14b240842148cd719254dc69b893b10c3e35829d9c6771a594ec60198d4f26d53c961528f249cab18ec72a9020a75f28844fd8a63146229744f38a67054a0c2431d8fbca6e30d3433b8acd24ee1f2c2e885cf00ba4eb24bdc607275d0d364bd9371159a4bec07b834d0a421f2c1ee800ea75f0fac9c453ad87b2003a9b8c97b26f214841cb86bf26e2202497d8803270a046408280f922da11cc3ec805d164a173c303881f076e0a2c17e8303149620544c98b8d0fae291a8b9d17313a1468e8d189dea757294452f8a65141646065168a590e5e46026a6c4291a9920663b288191e433c844c953a9815e10f4007537192f64de49b883b7051e0a049d48035273218bc3db88351abe4e1497d53a992f6148401a8d4f0b9d4e9e1eb8444a74b015c05953a394c21d9452d53a1a7321edc3ec8834a6e325ec97d814926e2187c410881f27324e7e95f8036a73b0c9416f539988de1314283537192f64bec0a493850a42173c25f83d926c6105a98bc7af0df606cc1c7826492f725ec1c89371159a4e642969316a73706cc132531994aa298c31a9318a7330e449cbd2750baa4e2e07b800ea6e32b344bd937127160e4437b84190a5a0f742ea9395869a1f2a9c7c2a10f6d4e2e9c7839707d61afc9c58391156e4e4e2e793918a5a003a9c7c39126d64e3a9b8c3a912f54d1e9b88e17102a264c5c687d1268d25ee566897b07224dac1db8391271f00dc9c6c61f24ee173a947c429251d4e2e3039389a63e20544c98b8d270f1f3c5235383a0a620224bdc03107222b3493b85d52706173c9c3897b08e600d4782862f0b0a45b408c8808a70f207c401538387222b3493b85d52706173a9c2c05117094e0e018897b05020a3c9b487b70dee207c41a53818b0a18ba70bce1714d14dfe5df93211c8e386c3e8896f12da2e5c45b8b3910264c4c9a7937d93f227944ae89cc92f7106420e800b12f54da623784c508394936012802707253c1622e83d708312b369b48acd1e0a4de49265369959a3c149bc803726d21a0c5d08037050e193415d8186a6f715d4222537982a2052461d5369a6d24de24c3c98721994de60188f050a4200249bc84730aba2e1497d537980623c140068009082e009407c92faa6ef0a04147932aa6d3195c9b94f05959a00349b48f050c9a1a0c9bb803701ea05442e98d4f0936))) (q (q (ReplayFast.packedGroup 6 0x467452a544b87d61afca25944d83c227dc4f889b922e627cc72387d1158e2de2a25c08b0106512699c8028a44716143e580af2445511e2e794450ba9510e59286ff0eee3342a1dc41b0722009401385cf0baa052c697916d244e1c9c7738300987b30dc61e84cb10d6105c2378deb069a309490494398ef2400c31085bf1c7e00da9acc5d10c02014499ccec5001d4c5e9c282e2987b255c1a68c37200618843bc8825267211cc37d8a870f96195c9ac8c3d081a157401493850baa50bc3909316a85f020c0074c3d872200dc39385d5050a30f29acc02508361574043808b01020cb462b5339869a30dc3bc8b25082e1c8c39385d5004a009c3e38ee7187b45b41804c37869a0fac35f9339186e14243e485210a4e14bc612841b08324da41c880250dc21bec61e88091b1250bc2e98a4b26b206e4a19c7c906020be418d9066a85f45b418081b914964d6652387cf12ea24f45228c8d148530f60138025287230f498a4c5785f2003c0e78036987b181c990800f220a50bc17d82f9037230f49ac80632866294452f8a650e5e315aa1cc5d301f250a601980310f2e4cb261bcc37283650a4a1c86e126721bec35f941b2876510c523544582964e12a21c6070f9e25b459c9441902a2044a1fd40b287b1d94521543b93f607844048f8f071612fc2ea8ce31c3150e661b941b28520d3459284170baa00944048e1922da3624028805d286f50dc37f831927ee07cc17f54378f961a9c1805315a62a299aa16c1d5060130de61b9339069a1afca16847308ba11bc37086fb0c0e0faca1b9439285e50ec4ab910523da4252a17d42f177d50eea1d8957220a259c0078e0505fe05d417085570116386497d543b8c3218744c780371de6003aa17c303268f4d1c3e8896f12da2e5c59c942ea8730fac98f5437984a106c1c885d5004a009c8b6814b0b0a50d6317803509f24cb2a16c60707d61afc592841708324c7c01291d91c3245b40a5805100ba50d4371942d0c324b7c01b54358012009c35f81b1220a493417154338f9e2fec4b7850b172e289c5178e15145550c65df87cf12de25b45cb8b39102a50be408940b28461d9470a8a5aa85b4eac3e7896f12da2e5c59c881126264e8ca15ce151489385e52a8a6314d2385c53b8d44a853173c9b68390a84f27dc5288a5f1416272c53289e30c6a1cbc61f542593e227d48b986350cdd508e1ce89f0a8430e744f94c37a83e1b848b4846f267220d41f586bf263e255c5df936d0bb230daa0fcb25082e132c2e74c378aae48243e78c3712de2d8c4109415873a27e25dfc9f7073a2efaa05c39d13e94ce61a683eb0d7e502c29085272006309420c8a950dc21bec556927726421f2477981cf060250548338a5314ca273418d9338a83b06544f2541b8be230929b6c5cf26da00cc6a7541992622e3470a9354a8170d34a0590030c42187c9f094178cb2061401b81810f0e20943d78290a67327940ca9338a82b2914520940f8e5e38544c3cab512ea261c3e789f6a8171b843bf8b25082e1064412882b004a009c8ec87af0c42187c07c8d2f001200dc11c82910d4e1f2a410d3890fe635146bf434d90424f041a648ef8dee10721a6c8ef069a132c9f254079dbe49c2a02c2b328294f9637593e4a7f70a1c14082649fc30ea415c8fe095570ebc55553e384521ca2477c82111de4f061ee93c0a68713ec01b48ef869a132c477932f8dde1bec20b52bf82a24f8a830c7cb1e6b0b0415f800e9d933b2451348ef869a50142f884cb1042155c95f868327b21b5c2088677280e48242f9906107d61afc41a934321fe00641cb83ab02ba033c4778f350452503a79ad3b50f9e25d44b688ed16724cbc79a5343806a4fea95fc34d0996105c370846f280e501490485f10aae20841f586bf106a4afca059342a82b0afc0d954138f8e195c9ef5343872e0eac9a18229282300dc91384a10e4d503e394940d894200da9a1d343263d502e90482b3210a4f6412981a128134e2c1ac5407875a20826f5c61f0f1e37aa9ecc2b327b150161a69403a7ba3092a00c14d006d4ee655183851cf541862a89060918f0d944638c4ca73f31344f14e138a5a384a9bcc7cb1c1a0adc0074e138016128c9bc48219c261bac410536583c227ea410c821273e05449b28e13273e05441a686830c3200dc9cc828705024ee455182650ffe4afa9dcd39f02a2186401b8281051e20849dc53fba7324afa410c821273d4fc650d93fb14414e7e9f8852d07b24e7c1a653ff943a27dc52f8a2d14b2278c2858cb90c760a947a34f4b854a3d2a9fec98512fe2e3459c87cf1026299a9fdd02114314fe6092812705c54fde18c8c02a7eb0b8c1ae93e8a7e3384c33b93f127e714849f0436794060d9c52153f19c260d349eec6ed18594ec60f0935793d64d5c68c537f909e32e29bbc31b1805384e9bf834d1c2616fc9b88151076e187c8d04e13a6fe0d34709846f2762155c20193dd0be2148437b93771de24fbe0a68149001e0af403048c7918e0cda9efc061001d4f761a6937f1c2611bc265886b0ef237ac8d05389914a27c2709c4cb1c2610729bfd3df26fe05449c49365a6ca18ba9c4c34d099621ac9ee85210aa24e242c286f721460bcc5ea5389a6fe181c9ef834d27ba17c41cb83eb0d7e4e229bbd377076d4afe14792bea6ff4dfc37b93eea68b) (ReplayFast.packedGroup 6 0x52c615981b121f205dc1a982d505f1529e37594a6a7e72dcc18e93f318ad529e3418eb5294d4dd69ba8036a94f1a0c33b8105069a5244853911905661afc37686ef082a009c25684c5295252c4a5985270b9e1864a5387971c5e003aa53c83525f24cb43db94a7001d52ce15982c3065e16a452593350c0e291c52185cf0f9e142493b896f12ea25b40b18945127a2ce45228c8d192640843b2863b0372138409e839f1162061c53d821311e60abc3888003091952c685394afa112003aa56c0370456073c0c354ab862631caa54d4630cee04141a68adb0f95529e13f818695b749dc801861f0b922b6c01b54a58ef24c2aa48c2b3097e0e44842868306a62e1c9ec80f70c0208949d64105820a1b7ca485497a7e602caa48c105292214849de94970dee4f945928025004e132ca51858d0b9e175473c8e190c5e002467180350ef65292707c0351c1d52961198726a9471484a23855ca943075417c549f987a4232a4ec521288e4bec6a7949b80664e12a4bc34d292e0412a4cca4d138e25744ef4f55832a3d544ae54979062400ca4ac8250c42187c5a9549385620c7460187cb02f62592a48c105277a4f7637b8418a77b1bac0824d2f85c60b74194808e88bb1f242ea8e791a5d041622e8105277a17c49ee53bd820a117434186bf0dda30b42ab93bd148d45fe8bf88a4a77b17649de54898b02107c649546d92de2d8c9ca53bd8f9e25bc5b18a49272a330464253a1914a2fbc6884b09940628945218a4513862c244ed53958fe60d9462689d09e2b0d941ba89d0879b029c01b410588ba1b5c9de810508ba4e5440486ed06ba4e844fb8a5f14b2299c3b28f1508264bec7c780d913c60a941e64f1594ce19dc35f93bb1e2a51d29d0d3bd020a4e821e6c39d079a34429d0c6bf29113c5629385d51cf251b46d7410588ba1b5c22e93bd272a1bbc40188090dda0d743418677069a1afc3cf8e0b0e4a12fc25093bb042609547c785211c663b9c08c81230ba204143038f1513ee299c4f1839d054a4e8470e4f15a64625d44b6893d17c207844f489b913e63c542c78577065a0bfa78ac9fb0c0e18bc4f6812b18aa3c540b984290f7a145c3b793b39d3a1a7a9cad3bd08ba1bbca27845d272a149c9d9548fa04e27baa46c2b11d2244d29cad3bd08ba1b5c37693950d7e5224a45d47514cd522652587cf12da2ce4a43ca45287b50f4a064b098c760c342148b0881870be40618300966b1d9459a8bd6a90b0e744f45335a9024cd43e78a5f2907282c50e8a2d0eca18ec695548192da51fe59c8e9f9d3e2042a3ec4f5088d51ee18182e4a8f327d464689f2a8ef015c007547593ee0e749da547394ce298c52e87cf0c7625d449e8c8ea7e7053c0a385d29dc73b8c510539588ba19dc9f99394a81b34444f7539588ba1bbc37693bd0d0619dc9dd8415272a1ca40048183281a513aa1dd43b28e60c02804c4a1201151ce0a785d2a00f12848035471873a27baa37c30913cd44b6158912ca8db046469753bd952a4ef2a35c5d10baa187c6a75469826a038aa33ca4317ae280aa32ca15144a276c5ba89a8a77b518c9de421d867a0ce4139821ca8c71884a30c34d2005517601b80ed282600a29dec45d277a148433b93e0a77b11741a693bd0a4e14bc3e4850920061a0c35f86ed0dde1054012861f0c0e003c92680372652073c180809728b9517e52d8a2f1b2e2832a2eca47264625b45f0856b1449516e076800ea77b117433b86ed277610542ea80252779225644a8198a8b32fec0888d18958b2b143e854578f9607ec32b8c3ca8ab1c8c1448728a86f1e4471f541b8336061aa09c79104461c929d2c0f3001d4e0601b81c905f20c0418f93a4a6db20ac61b85cea68f069c16e4bbfa68e2efa9acc2df04060b8a8ced36d25f651142ae4c3789e6353a38dc25505c511761a68c370e36506c7fd845d265e1bec01284bf283e1754a238e791012386402b8d2f286e36227fdc7c50a42398c1c88e0a88bb30dca2186e108ba11cc1a6871b28362a5473188090f3e4e0420681051f1e511c9ac8123071a1284762825523c61f1c8ce862f00623fea9c0d41b08360e4401280270b9e175473c928d1c32015c01a93808e3730dc1f586bf0e361f143e485210a5e106c20c8391004e1b8437d87230e52475c3bc8177289a5036012924d26514e867598336a6f30dac19e519d8b0a30f6027800e984b195c11687248e3730f461b83eb0d7e46742658c250aae482420b932f08de1b849d0940d0ec6504c38d93792899514600780ab00c1504ea09800f01e6175c303814f28aa0adc03054138cae089c394540da74220d4a248ec50f6e003c12887250156504a9d0c835244e1edc128829b281a1c9a8cecc3d186e467499786fb004a009c25f8419283e1754a238e791c32002491387270466157401a829d2741512e73c849b0062512461d814f00c24ce4996544981d203cca24543b828e03cc180817d001d4bae18082f925d6003a8cecc3d186e510c3708473069a1afca1d840d0aba255ca23944b0ec61c7c38d94510c0e5154041919d001d51560f089f713f6514e7238c72a33b022c8ce8028a8a3255c20686bf0ba21804028800f233a513e0f089eea33b06840c381b9233a27dc5288a5914ce440c66b8d10a33b06e43e7897512da24f459c919d13e2440c4f9519d9a22)) (q (ReplayFast.packedGroup 6 0x1b5c377933b9496291ca208993171a3214991533393aa06544de52419012101c9204e2f9c5e28228a2d14525014c6613f8264a44342141a95145a80a0d4a804c1c90521214e50488531c5f286c52b8a2b1b77142c62a4dab806e0a842e447a1a782011a2e4c4eb09f21eda237c52d1cf24024a2a8036808f011c2e487a1008e31d42374b81906235ca237c46f020a07e42e4804717022b642ea80ef1be24f925c0c46f008e1724082834d17020afc1a981851a752e0636f86eb0cb234ea237c0470b9211bc3d0c5cf097e4f92237c34d020a38bc02386eb020a1bdc5929396808f0d3408280470f4238bc8a28dbb069a041402387a11c5e36ac99d85c90dfe11bc5c04e2fa112172c56d4b8197024e5c698c7c70b9634c25c0cb81097e0e449218e2f1702172c15c835b045208bc38f80290246003ca2593c49b77011c082834d1b6e36ea8a2d32f097e4e5a7c6c7c7060136de15f8db69b771e8402385c9020a0d346dd4e2f95ae003a6ddcdbb0b960d5470dc2c1001d36ee8538e79244136ae02385c9020a0ae45e94c8f824601825c0c5d506921ca256dc2bf15b52b5e31082c101ee3f949e247a18b92173c25f932f1702011c08285c924fa08a42e880f50b9e12841a68ad706a62f34a0287a095af2adc56b825f001e195c71b8e2f006d2e0608280470b9249f411486770e4a1a0c3d08047020a17242e784a10ba203d493e82290cee1c948ab8683156e2b5c6dd800e808f4ceca4b93c702c650ec99085c9020a07e41a683eb0d7e505c3038ad90baa39e470d87eb1b56076437d932f083212b44048f8d06ba0d243cf87af191e00dc2698619008e2e0452f8a59276a0e7c1d088411a412e0699087cf12de25d44b68b97127a2ce45c0934d217a19ac126881104f6290c3b2873f07424512023ca6728de011a647c1c30521011e3e8897910a225b45f08975127a283c52e86071462323c6cb817318aa09ac023889c9b57386ca0b933b292e50ec0fc86bf1012181c1f5835d263246044f18a5f139629446d58a58a3034c84a299429234642f499981950eca272270dc5c9020a505c56c8e792676525c9e382bf28760d341f586bf1c361beca598353045600dc30c931f166a50ac52f8a0b23022942a15c7cf12de25d45cb893d28564d32a59ce1b265e009c0fc81050b92505c56c941d0ba952c69a694af8e5e2912a55ca5514c6518c5344e1ba92e50ec0fc94170c0e4cec99086bf1c3652a6a409386a82f525c08293c7057e50ec2e4834d283e173ca0b846f186e08941a9838504b64caaa53d3f30cdd525e08285c9278e07e41a69497152a51ac07782bf155a1e1c1158353072a0a6c14881810f95525e2e4834d26d9524652f8a6528c62942a1dc5c9020a19dc8a193c6a66b4cd4525541d81de0e52a0bc5cf0ba212fc0778028a78f172408293c715b24e5aa01c0f506b54f7637086e328854cee2e486d7020a1b8459290a7001e481632991429ff713d427c86bc9e0b0afc329937503a200da6ddc225030d172629085c927ba1bac2e4c52f0a421f2408281f9069a1afc902841b08324da41c88f05004e4cec4018a951ff61bec3cf81b7001e172407a835b02fa50ea2e4c5c9148d36ae0ca83050eca41d46d545c98a4e1f3c4b687c90a121f14a0184fb0b920d6c0be90331b75500e3e487c5295907ce0f98290a677148490283910a5e0414a579205267614840fc84190df614241f586bf26422904a5993f3269e24b44588a4513b60b14a3153f3a83a273299dc521240a1b8420c52058dae14bc00785270a4207e437693bb020a1afc84486ef240a292c5218a47249729143b28b08a40b1f24a544dbb8c0e2ce45f0856b1456492c5184adb84620d6a0fcc105069a0acc56d81f90996155c90490851b764f620fccadb0a42041415981f9240a4cec23985550fbe105c17087cb004e05ec37c81b0a6772b6c290855d010604140fc920505660d3437b8b25283e4cec30c93f2a67707e40828adb0a42481484a834d0aba1bdc5928083292e2dca902c2b31c6719dc3e541f9820a2b6c0fc84730aaa38cc59290a7240a003c29082b3264944be0ce912ea40b1bfc90293f70dfd38ce341820588264f620fcc10515b614842ae808303f247f484c41f995b614842ae8083001e041456d8521069a446484a855d0116020c7199417097e173c20680170dfe39e426282b3033a500c99d861909f2525c0fc82dd040a4caa0fcc6ff05ae4cac0fc82fea82f0acc8429417005138ce15986770d06104c7199085282f0d4c112800ea8070acc0ce80370456070c14e835305ae081a56dd40315b54c564ba893d19252cd65328a6914b628bc5308a0d0f9e18ec59a4adba94e106437b94a708321b84a53810522324da420c834d2922429c15983eb0d7e1bec007908915b6505c29385cf1cf2181c30c803704560d4c1ae931528522914a1a94639c2a29dc640543594ca273452d8765295550a652889c5262652aaa0bd0a70836003c01380252962422488c9429282e1f14a1a85cea82f44648449429106a0fac52090a70566518ca0b9328a8c700dc9ba8e2f283309fc3db541786ba422401a932d0ec613e42e98349030e06e4a0b8a65139a296c1898936a82f50645224adba94e0d340829491214e003c84482b32676518c56d9417213152ce52090bd148d5066a0c89851901) (ReplayFast.packedGroup 6 0x4ef41ec852d05ea175c0238105080a0f5c2ec83eb0d7e4884539876323322b344318a67274227da910c5d70bb20fac8cc8acd2916218e4319356a333046c8b685889c2f1a0c08282f5008e132c37693bb082a14b41eb85d7023603d40148e17070a39ec3d6879f03f24a02803cc4d13c1385e08286ed2776011c2658415020a011c26582f50a5a175c08d8604820b0bd41a69003020a0bd402384cb0dd61bdc37c90a3164a17c42f985210bb20d341f586bf0bae401c69d916d27822dcc9a2943f1c2d46069ec82b304a64882803c1050dd61bdc592804709961be485193e50be248242a885d914e64f8c7058763173e385a790c63317ad385e8509365272a2fbca064d2f8ef229ca082c34d020a0bd48014bbf8852045631d869e820b011c2a882f509960454082886b26b507e61109342820b045433b840b21fe041208ac0470be2045490485570bb20fac35f81f908061bfc5df8e17166a4eac3e7896f12ea2d8c49e94b10fdd2efe1ee83d914e62a4c9f1876304a64fdc52387cf12de25b45b18b39272a503453441f9808e17c408a92090a420bd4265834d07d61afc08281f9265e2efc9908d2f01ee003c15f822506a60d74a489323148225bc5cb934f294d34be2eb8d2f1f0e0b049d64bbfa41208a45df87c70cae4e2c7c341158a42102c08a8104977f482439485c7268123be37588ee9033095439442f585ea011c2df85bd0c0e132c2ec834d07d61afc37586f70df21b7c43590a3083a155c2f88bbf10321874a0394551a76524ca0b8e16977f20c4a4a4819808e0bd437584cb0dee10742f885570df2428c36f85bd0c0e0fac35f8bbf1a76524c40c4bbf808e0bd437584cb0dee107490485570df24f9436f85bd0c0e1afc5398a930ec608a4a498bbe9c3329246d5d17f13dd2efe9b281e1281a27a44f68f2113e525ee142931885eb401c8cc834d008e17045df8aa31c320bd463a8ad512f60f7430384cb07d61afc99a841d0dc21bec6d58a67282e0ac46d74dab8c0e292c99083eb230250a4a20899312622e3433787d1031236aa99aca470dae2efc3778683200e0d3402385c115460bd463a8ad512f6181c35f93972332292a56ac38515a90bd68cc8047177e17dc551897b200e38642e084cb0bb20d3417a5199808e2efc551861f0c4220bc9cc80370f0e466217ac00b0c0e0fac35f82f5083a1b849909341266a287451693ff14a24f6c7c7818905624ca299ac7cf12da2ce4a208a3121d2288217ac6070d7e101436b934105e92efe02384cb12f6181409381250046401c70c800d0b82181c2ec834d07d61afc99a861b2676107470b86e10df606c45d9944d28f62efa99dd3350c324e64803861b18ea011c265897b0c0a049c09285c10c0e0d3435f86830dde1b5c99d861b06ae09f4144932aa66b011c265897b0c0a049c8038e190b8216f42ec834d07d61afc99a841d0dc21bec5668a41279e4f1c5c3934ea66b181c99a83dd07d61afc36b8acd175234b49ff8d0b27294cd61f586bf14962b3499a841d14824f3c3708e1529024d5299ac6bf080a1b5c99a497ba00e011c2f894191c32102c1ee83d70b7a17641f586bf12f62ab43c387cb056250aaa18c96f16c62084524542b9e5e50ac4f18a6513ee0daca48542b8f9e50964b78b63272a29224bdc40b12f550661a68047279b1704904934185723e1a5b3cb670f9d401e70c83dd008e16fc1f586bf14e6401ca2a876318ea00dc9a093cca81f382c40253cd8c42181c2ec8a4b1022264c4808b8d27994d0670c80470b7e0f74a2a9007006e18842f88a932412094c11484030816155c53987630c0e176435f944327ee4d0453289e514d20c246395341a72a26144bf8b8d16721f3c4088a669c33011c1a68105099638649a0841a9c3317049048d2f1c363e1a697c2bf044a0d6a08ac2b91c65011e023811507b214b42e74c758c32187401b47a1a8ce289222ec45d1c22278222ece111b3a272208ac11518ea011c1ec83dd08de1e8408a86f70df21b7c37586070a5a003400583eb0d7e503c20e8025004e493422e8e19036251ac5258d2f282f51040f0899312625092a07c34d008e002c1ec811507ba11bc3d086df0df21bdc375860707d61afca07859b0b1a1f64702949516e62062a07c115008e14b41ec83dd08de1e84375919ca14307844fc4819a78220648508993288120665308a0d14b628bca0a8818822b011c1ec852d022a173a8bdca470f9e29244b78b97148a45ec5205405a0a64c5a9c1d42322f6505298fc32d05f5045602383d90a5a002c3d081150baa39e49c1498794be520c52c497b8d7e0fac98f897b28465054a0586350e5e261c3355397a882264c5c693230fa236ae181948c85eb0bd44b687cf29150bd659c8be12882283c5188a5d1dc6315208acdab0c3e011c29683d91cf200dc30d800d07ba11bc3d0800b0baa38640118239022a0f5c1a683eb0d7e0bd49cb86e1148229249e3d40f14894e5e3c3939720130a7480453979e5e1bfa17ac78707ba0fac35f840508161bbc2cf80191c6620943d7829105ea34b417380d5148e1f3c4b788ff28c936ae02387a10a5a0f6473c83dd08de17540058e19272e008c1eb93c70dc620d46d580350f064e64a0c86bca78f181c1f586bf28624f064fd8a6906ca52aa9cbc68300160f6429685d51cf2414ca2386070d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ebe1d690030c3e192c3e391fb01ee3e1c1aa8395004a049c99ec4a7214d4c0e9e28ab68b7b011c346933d0b7945be6b980368b7b011c34685bd0dde106c491916f035e4c0c0d78923075a0afc1ad80ef0ced4c0e15f804726060d643d680ef0f9600a42e684d09c2f385c9c653ab8c3e2b229ccc3550b82400a2dec41b008e1a342de933d834a0acc93b87ca8b7b1bbc49185bd035e482415f8df3267a0d622dec6ef124616f299ec5c50f954c0e15f835906a603bc1d78ad300520a843c285010f6d45be3778923083616f612f8f768837011c20d85bd0c921a349ab8edf0c921bbc3cf89230e493b7e9dc88029c430e1455145bd949616f433c864d0c961f1c3e2841b0dda1bbc35f8e2123f603dc76f91191fea2dfc2f88c3d00f60e5c2d3930327693b7e52f8a5922de181c69081b925d60e5c1d583a91dbe4ed28b7c0f7156e45bc55193b51f9b0e5c7c34e218b7a19e43e3841b0d7e38841c182dd06061f5c4b6864d0c96003c07b8b7f072e4cda710c5bd0cf2193432587c708361bbc02386bf267a38849cc880310121eb41c38385005213442e592c706b63f349755399954617041c28f871bba4da69fd80369c4300cc01a800f278a03dc710533d8c9a192c3e3800f01ee2adc710caa31c423e1a2deca4b148e1bbc023841b0d1a4d5c49186bf0b7a068c0ba8aa3100620243d6879f0f5e0e1c01484d1092633ac710c397267a4c8a675c2bf06b60a4497245bd8dde106c023868d26ae248c0d7825f101242e4675800f1f5616f42e08e21006e0ea417a50b9858242e29abd119035a2a8a675c04708361a3437786bf035e097c4048e7b0f5a1e7c007932312ea24f40d7825f12464d5c67593690b8e4e5e15c8358a6d30ea40ed4ceb835e097c4918ceaa6af127427d841f1486324c5225355a41215824bdc2b301ee25ec55b534f8a5a17442e780ef092e00a29a2c5d9090a173a9a0c0f7156e3e1c1aa85d72412049c99dc4c10c0946361ae918c85eb248c17a81ae8837106c32486ef008e4cec32493191f6200dc34680f512462a4c9a081af07562b6a9a0c25f0346386c1ac533b8d1a0694159927717a53ec63be8fb0a66337cc1ab5183a30606ba997d09f0b114c66250877b0e45106e20d8a4aa4971cdc81c4e2f8f9e25d44b6893d16722f844088815178e1d945048a2b139205cc2148d97265e31524c3c9870f9e25bc4b688ff16c62ce45f0924b102220547178a5b140e28644ef8a2904f61dac2858ec321c604e498c85e710ae33e61bd8cf8a63332ac3f9807106f6215a925cb3917c220443b28e2e88371afc20d8607295148863e7896d16722494408517b8e6e2a3a808d4810f9d106e37680470d7e106c290922114ce29a43e7896f16c645eca3981b920224c644f350118572148480885590ac2169406592dd05f9488620d85210dda1bbc023922124964c6698c9331266b15642b080890b494cc690481ad23f61a32925ca470d7e492c521532f82721ef428b93b2a6330acc290800901ee2adc041897b0bde06b49ec52218dda106c8bdc52122df43fc1c8c64b0c9a0e448a2d2bd23f53fe67c392089d631d946944e17893a003a5e5c49d006d2126013916e8837291c35f86ef0dda2124429804708362adc8fd8d2d0d1a14b4584c1a5001d106e35f86ef0dda21243e7896f16c6214c1598b35008e17643f9835d08362c2433c81ad034a34b42e288ee96134fe4994441b8bb20acc004852f01ee175c47784c10835214e525886b148e290c584880f0eca214a424c6ed0a4e21242e7909f0b12160405485a69093149c37786bf10920acc3e5864b0c9a19e49fc8605004e4e2c4bd48498bb22f2c5338a6913ce21243e74bcb8bb220d45e583970d0629645328a5f13c61d949fe8c4c8d07391c991896d171a2ce43414bcb857237cc1aa83530236181401384c725f20a2411a817f1ff125ee2eb84c1210a23be5c38359050e08d2435d3b51a16391c991896f12ea25b44bc8b8d11fe24f459c8be110a21a0c9f88a5d14c6273ca398a0f14d228c44f38ee32662439c31d8b1b037a2a0c8718c550262218485f88548d07204c8d1868320423c9c52d46839e4e298233bc25f0729106e84282b3035a421c171868d0606018c325864d187a19dc20d8397276a1f444b7896d11fe2ce49f88cab146228a48108a2a88370acc1804391a13e0d365e5800e85eb097c1ab41f994b2324c52f4047820a1b7c02341db8a5a00dc07a85d6808f011c17a85f1020a132c0ed81f885eb04140ed93dd07d61afc8bd41f98dc210720edc6d7020b1a0c17a834d200604140ed8391008e132c20d852d05ea25ec2eb800b0bee07e407c803110d6107423993eb154642a42ec88ef15260954a0748ef883a1bec20d800d07d61afc990823b279e385c57f8f8f2502062433788ee9c2f4ec49ff41f9820a076c1c880470996106c29682f512f6175c07a8aa3070a10749b4886b069a1bec402879f03f245124bdc10503b6011c265841b0a5a0bd48b448efa7aa289a431c37513c5076e0ed8683808e132c08288ee8cef25ec0eb41db85ea0d348018105008e218c70b93bd080a3ac43418aa30a5a19dc0ed8a932333095440246778dde19dc2ec83eb0d7e34b49d89475275d3ac60238e17277a0f6443185f70a5a0bd42eb916d1d612cf63e787651679218e17a94611c2e) (q (ReplayFast.packedGroup 6 0x31ec42a889f00e2410c0df50198e9a09dc270839d194a065480c4fd3a64625b459c9021072e25d449e8c93083e32340dc876528a6181c9908fd328464d6c15c82f90b260cb246ec7d112da2ce44ba893d18e61a6c4098f69079223741fd510589c204f430b4fd38eca27144ee8a17144e0c343e78fbd0a1631cc4ba896d05522e0c30a893d191a324c2158e9c8d0704e499086bf0b521a0c991896f12ea2e5c4a2893d1fa6296c5298a61282a2734a1a93a313ca323464993f3065e0e7c3a68ca509c240667b4866f0e6222a447983c904e2123456e4fd38d7e04e4991896d167225d449e896f116e2d8c5cb86831c8e4c8437f90190a4244145278a5713c22724803934922220e847b98fd306ea06542ec83eb05a6018c088855b107a162c53d90231455441680c86bf02724c8c4b78b6318da1d94a2986070a422904813c94516c635149a28ae6a0331afc09c932312da2ce44b788b716c62e5c723901918da1d9468881390d7e4c8c4b78b631c8e2e5c45b901918da1a0c8138b63172e0a8c15c896110424e0c29a89eaa04f1afc09c8e47264625bc5cb8b63116e40646368765128a1a0c1cb9321220a2904640872f231940669908a4f13c2272450d900726920dd40ca853b05a531b64ef8c6d14993f160578433001d3e8e7d1924d2259265618983151335251e0418fc6827304e452544fd89fa06b45518f2889fb097c3a48649034a3e3c24d91d68837251c4ca4139827219fc3a9841b09fa3f14324868d035a069455191d71e52126c7c74fc5948e04e43a9841b09fa1bb435f8fc50f9e290c5228765204d3f168d187ce89fb04e43a9841b09f929ae2cc8a6a9ecf028c0074eaf8c7a1a6a535c52114d538be2c484670b05343608d85d6957f22dc5b1912916061cb455f498d92de2d8c5c6836b2252260e39688c48ceb4ca49048982827319fc4c681390e82192434681ad0cea06948eb84a324ee34540074c1f8a42022c9aa43ff908e23e41ff48c5918a264c19b8813042640624c6c67509fb1bbca2744b382fa3f9a22ac36b054a0cda228c37515890ffe2298455096613f209cceaf0cea1bb437786bf08a2297453389fb14d2298c4e78a0f07fe51cc51881bd0f9e25bc4ba896d12ee2d8c461893d17c22204676876702720d943f987f109761cdc382833706761f0408493d31a1904e65b18a31037a06e44fd839706ca1fcc3f884bb0e6e263404b813905fe29ec181831b107a26d4088810d183d2636214856d1ece365c28b813d1d390ffe1588a5d0c761bb450786ef139e27ec32d86bf0a4e135c69683030636192c32687d1136a003c4b7897512f20d940088039015e2d8c476893d10a237a43f992ff09761cdc4c6876707fe0f040aa8b3582ae215a1ffc397073646fc53d88470372237441e88f90d3e439c22b842307fd263631d935f0d3606e4213842306023a741cb90ba88a33abc33a86ed0dde1afc2288a5b14ca29844c684d7166926361819415131911467578675148e1afc3e786ed0dde1afc4ba896d127a2ce422889c7139226ec3b28c93102233b420f86071f8a26fa228c6bf0dda1bbc2288a4289af0ac42938d2d0c96193433c949f25e511468d1896d167225d449e88ed12de230c5b1865b0b524ed45049255145610a48118e2f0c2a0d943f987f10976409c3b8880f108e23e4490894f09ae1cf4228801b1e3e17a43df82ad07da4eca92ac97910a225b459c896f16c60ac42938d2d0c96193400780af211a0c0c18d8d7f281626bc6f487f3077e0f040ab84bb24a94ed62d487650c76324c646902125fe204427083a5276a159c2158961055a3a729dac3a50c2d468e4b68b3912ea24f44f489f313ea1d946498ced1022107c4f686071f8b149c8a28d2c8cff19fc0824eaf8cea1bbc37686bf0b523f1452e8a6713f629a453189cf13ce0a941b5830d158a1f444b78b63116e258462691291d5e14dc6e784bb1e153f169dc8fc503c227da7e2cfc513a2468c3e7902792da2ce46884fc58f9e16a44b7896d171a2d8c45b88c316724ef4626912909764ed47e2902713913f161b5839d1d5e0c3440988151712373c7e253bd92da2ce44ba893d12de2d8c5c689e913e626e44fa9479061a1d949df8c9318e633b420f84e10846181c09e89ed1d3a149c154858912c2025c0548041017a267a9dad3b514ad4ee652d8a6513f229844e689e5073a0c344c6c98d20414ed61ce93be8e330d6438c90a70baa1f242968359202308c40074987a4fa174c3e4886b8e320d62429c25706a51a064a2870a8ceb106c340867f0cea1d0437786ed0eae1d545e080ef0d7e214c303886b210a2e1c1cb90ff276a4044525486b8c0e03bc15c90ff130e0d546ee8fe1072e52b443593b1a4123e724c3c72d06ba146c0918fc7130e299c534946f1bd1214e07786bf10a60acc84293f9170e17441cb8527276a1f3c9d7c96d266e292a429c0ef26521afc429839721fe21aa994d2091875214e07786bf057243fc1aa851b1876214a6e4d0030dda186c30393af0cf2193432587c70f8a1afc6e4933526524e2c1ad8235050a0c0404b8a470f9e25b45f08a251406365c7618a18a653008c7c3837f01ee4ca26e4d0030c36181c35f85d9273217042df835d210a0dfc1ad91d9046a0a1418080972762299450e8a2d0fe6372476153b18f9e25bc5b187f328bd) (ReplayFast.packedGroup 6 0x7c52043d1a41249fa00fc1390dfe007c2318c0f0a420f442f88743008e20248d18559025a3f1c2cc8f1d065a418c2e88f9d0012013c3178e0f2356075c17f43d182721bfc00f8463181e1afc1e890ef0e5a1d1c6ec91131a46271c52d8f7d13bd444e9048521183e022c9b150ef87a204e437f801f08c6303c35f804724aa271c52d933903c2277c4f98195061a1f44639896f12da1d8c5b188b7167220541cb90ef06ea444c1695339808e1afc53589ad062e1f444b68b39102a0e5c6db9420a4ab007c23183d102721bfc6078d238d7e270c69193231c8e514c4b7896d0ede1dc459c8815074229ec52488b716c62e5c7e88f19107a0de44ed87f3032a04441694d238f9e25b459c8815072e36dc69189eea1df176490487f304520d745e64db7856642148c643d182721bfc00f8463181e0f445214c0f8e8a126c282840d0bde13421e8c01f08c6181c35f83d10e8e48249948601181e18cc66e8fc687a3270c35f8c070d7e1f3c023801f08c60f446db880f281936de1898b8d10261d8c6db81e121423c9c4e84db78c0e2e142ec8db6970b30ec86489471f8e51245c24db792de292446ecb630a1f22944f743d186261afc4ba893d21e618cc4b78b9716c625b409c86ff003e118c299844f0a1e0e5c407813d0d36138443288e507a222c4151918d210a29247e888dd16f206544ed450f803e118c30388130ec636dc2ec920904521c943e3850f06ba4f9a6dbd0c921de4ce493f450fa41208a49a2872688c7290c2318139003e1bfc35f8db70e86011c51c850f0f9e25b459c925510294cb60f089f0a4ab0e5c92a94228a1f270c3a180470d7e28e4287932ca68b171c1ac532da016348c4b689eb167220541cb92548a1f402c4b68b390a1d28e63a1849b0a0a17d4268450f902a18cc3a187eb0e02143c51c53118936141426852558572375e8c68dd72621468e7c788089b6f04e45208db713851cfe4f293f319c2485c5bc83f10e7d439602882e29b6f118c09c801f0dfe1afc50a883520160c4c6398db70ec6009c3a2849b0a0a4cb43db827d0e4d36de319896f172e25b459c8701102a439478c8db6a31b0d541a980ef215943964ba893d21e618cc4b7896d16721c045e3881508ee36de6db850f13c911de5b18fd118b1118e09c801f0dfe227c2318a4313861afc18987d108ee28526d7c397073a27ac15c8dd71ff911de35f874308ee25bc5cb891d0c6625e442887eb0e02143c85f8a399b5e276a23bc7430d7e25d449e90f30c6625bc5cb896d16721fac380850f13b636bc4098b8914721d8c1fc866b08ee12ec8748a24947336bc4b68b39171228e26d7c397073a27bc15991191bae2a8a51cc6bf12ea24f4879896f12f221444b68b3911fe204c3b1847721ca289223bc2b10c0e16a42b285271b5e185c70686550256003c23b84672579118e52189c30d7e1f3c44f8139003e1bfc1898462929719544a544778a4e4d6c2c18437086602bc612800e88c720d4524896f172e3c647e886bf12ea24f4879896d16722d8c47f86070b52285480a918d1712118c23b8a3926b628928c6c96f172e3c647e88975127a43cc4bc885112da2ce45b188ff0c0e16a4873883d202a204c5c4876314f628e40988a2507860f04293829306ca1edc4f7872d0e8e1fbc2ec927ca1e706f43b891029b6f0e5ca0a82b3210a0d4c6db8355045206c430082e2a1cb18547dd8856959b287c1fc8acd219712ec33550ad845200a280cc97910a225bc5b1837921e61fca7e8cb63172e1ce47e8920ca02b18cc4b78b970d0625b459c8975127a44445b188ff101e04f434d84e11472185a7fecaa324f93f4e1cf88129f73126c2684f23852e432a741c4b90fdd35561be90e499bb1afc1f58cdd020933c6129911a98b3439c80a401f803e291251cc61514f620f42f38fb90fe51a0e1fc87390cd5007e521868302721bfc35f889f003e270a4a4c811132225145b18993126233c485b8e1519022b9c25b824b0226136c51c8fc08acf06ec3e49026855f25bc4ba896d172e2d8c49e8b39216e38546a28c8119264444810824b096e044c7b6401fa642113c189801e83772e5c5b190fc803f1d9416185a90fa224dc639896f12ea25b449e8b391926408409e84e1128a06ec0de87651ed2219445488e51a220f4448882af003e086c74143d189c2159c1e8842e855f23cc45482ae913f04e4520468382724c8435f86830fd6227c5278a5713c227246528195061a1cb43e8804712de22dc6aa850f14351cfe186873f1292253442e80711e463164167450f832a0c343e8896f172e19bc1f88ca5097225d449e884d1daa25e4428896d167222dc287876f1ffa0e847e94ffd861a21844a4873f0036485c15481e49fa742fc39f8949129a218442e812f06e60f02287c195061a1f444b78b970cde0fc44ba893d109a3b5418687d112ea24f4627869b0d3a25b459c896f18e6204c270813d1ed23a742878ffc913f227c5214d558be23f1c40480632159227e3b2868302721bfc35f94530c0e227c29085f11aaa17443d380470ab23f1c2cc8f1c913f4c8c4ba893d191a25b459c902104ee1d94a298c9309c225bc4a288b7172e391c99085a91fa6227c4db89d51ed2313c1ce8c7b115223cc2878911055f0abc001848d0e161c443998270913f09dc09e84e10e9a40644de8861005e))) (q (ReplayFast.packedGroup 6 0x2024488879f1c161c9424d8255234600a41c38b8593de0a944ed44778f9e25d449e847714063c8451241f98e861bec35f8aa303f21f142e18e0b23321ca20fcc5d903f2280c50a83f721d10666551874319ae066238fc6070e86149c38f85f11876173c2ac8fc70936163c8d18f1c8e3f290c29386330f9e25d449e896d167215942d481f908ee204c34d871f220511de30385cf09361d0c8d185d101b21f3c0cc896f1186203c4f78f2513b507e63e78a030c0e18cc0cc8975127a25b459c85d903f2204c34d9103027a09dc2708daf07ee32c468c81651fb107e6551829f0bb218cc3a185a9101e13943b887cf12de230c4f78a150c2e0fdc65881371a3206243e08339067e0d748cd419b81b23c920ccc74326c63ff41c2829f0452066c85c800e820b04e435f85a90332041423b8a5103f22992086c10d04d911de082819914861afc9104105820a291a1e2c2bb0789041609c8a410d7e301c082819908ee007c35f87cf12de2e5c40a83970a6607642d49421282a18cc66e9015170a14841588fc71c12515a80ac5d91c312e164b78fd1178e25e44288b631022205413d90151c3a2742082c6bf180e041423b81990d7e49ec52d86330f9e25bc4ba8b97127a33745c28521102220543b183971c6e003c07b82c1235649fc7c383551c1e4824981814f233e0e525c2c52109462e1407785f30ba949ee08284770332007c0ec86bf0f9e25bc4bc88511486204440a8b6304f614cc2d48bc71fa240544ed410588ee007c15982af020a48243a2849b2112429c8d8ce09001d04161578104980b1afc60247198612274a082d2091b6e46a4014834f183e1c64082447788ee291a8d7c1c9006d136627184d9235d441664587bd21c540567b98375061231341d08f0b005e043497049498592150223bca490272290452181991292285435f86331a6a1f3c4b7897512da2e5c49e8b3918b6444440a873b08ed252600f86fb140506660cc8a46855f1d1c4a441998272007c37d81d90d7e16a40cc9321055e29349898a05202a293a157c19902724c8400f86fb03b21afc2d482af14b6298450693a3202b1f3c594c96f12ea25b44a2893d16723234649902104ee13847b48423027a21944798b2918de05ae0b581be855f066435f82af0f9d227e1bf81a705660b721b6c73b06da1fc2157c6bf055d225e0d3912c855f290c1578a448e3f09dc8824199827229040cc8dd90e8e1cb43038139003e1bec35f871f0a42482499485cf022e2c947e3471f8f9e25bc5cb8a03148646c450a41998332227a1a6c893001d066638f80470c0e0d340cc8a48869b148490493290b9e126c3008fc683331afc3e7834d0e3e4ad4303801f0df6076435f896f16c6225c9da85d913de49ec0078657033126367b98854833325bc5b185a9148628540cc82a51ee640544c648978e3e0d34303801f26b2225c93dc52f0ba2173c076927a912f1afc37d82c312de4ad40ec81989127195c98c932b006d06665cb8a431406285400786331fa20fdc0b18c5b15fa1cec0cc8893112e516442e5359803e0d3438f896f16c64ad430385d926b61fcc15b835d26b2126c0148203824a080c9fc5359856e14bc2eb805126b1080e10182dea22b062488a52b5801a195495a535b869a25bc5b185d90fe61afc00f86fb0fde27bc1b78739049e280c50a800f07ee21540b18e5f1a314cae3be8c248e3f04e4520871f149132de04193f6970b195425183e9196e38a238fc607069a4cac023801f0df61afc9d98c3b0e3e2e140288fc6970b432414f800f071e066a38fc5210b9e0a7c0138b85034e4cd43b1871f1f8e3c4c3e7826505ae005c4ba896d040e24f459c935aa767007c35f85d927661f3c9dcc96f16c64ed662689daa7671afc3e7896f16c6069c2ec8cc122594cae1a686070d7e1f3c4b68b391092432400f829f004e1bec9d9852f0ba2173c07984a1244e4caa9d9c9ef001e3b143b18d108337066c1138264a6b706e4409910328414d562ec9394a68319542518926a4eb22944f950e5914a27aa4c3c2b721c90d363038139003e1bec35f834d0e5a1d1c6ec83d101de1f3c4b78b9716c6261c93a8a52930f1cb43f787f10bb20d744c3527594b628348d88a1e869b04e41a68a40a32f126c844434d803e1bec1a6860707a208a49aa860707a20a7c013852126c6003c07b82c12682175c25088350a0e1edc1d59226869b1afc00f86070f9e25d449e919712da2ce49b1834d156e49f480887c90f8a1c9439487630b9a204c1cb835a869b181c9b1935b046208bc93a93b30c0a126c1a653b3824a03bc2eb84a1001e46561609341232a00da9adc60727664d6c30253b381de049c9cb5383a352126c39453638caa128c98c8fb103b54cae283932aa6b7126c39387290ef61df497287c50bad46a615991a90051465e42490c9156e290c114800f0cae0afc762941b0ec6465a9aac65703360afc0e2818699af1f142e193e292930dfc14f8229034e099238cc2b3210a1c620fcca5914be1d944a4881119ae07e29a4cce114ee2a0a9a2c03701ea4ce67c39328a4ff149c07b82c126822dbc1ad861d24ab08bc01b4e378cae0afc71b51ab85824d0262cc39f18b143be3b7842d0d35007e00f8a469a4706e417c44639e3229dc81d416f972e230c78c885d107a22ac53d8137067605bc19c401f8272) (q (ReplayFast.packedGroup 6 0x37cc67b801f0ef24634012849b232e529439387c50f8e48a49cc518d803e4b5c40f85bf231a1f1c70552d7803e44be1d69002a227007c3bc8de3222620bc9d58823104a188489785bf152944be9b88036a227007c6f187791d8a06cc1c791132756208c412862126d1444e00f88491bc60e3c3bc8ec503664a041118aad16274324801800f27862c4a6f1c01f1b6f1de411487250e4e0eb465bcd312005080e00f87790406148465b87a71bb21d1c3a285f3183e444c6f1867b164a105c395800d225d32de10180471b6e32dc60fc023183d32de0238521003e32dc013849b0bde4ecc9c14cb78052069c3bc8ec5112e09545498cb7001d36de10186ff181e36dc88980289b6f007c10186ff008e303c3bc8ec51b6e4f0496b882327564f1a9e0c5210ac2251c9e052d78f5a007c3bc8ec5008e4b5c8029438a78f18849e2c5bf286e00da96bc6ff0a42007c40f8fff1c26003c041855f056e4b5c1d984671bd600da6dbc3ad1b6d4f06a2393bd8946003a101c01f04063c5e3d38f16a71f20948ead3ab2341473e86689eea25f4744412511b8c36208a78bc77922be20944c3d3ab1aed252e9c7802888f714b44a542038406007c35f93bd130e008c95a847b0df61f3c4b68be122363c5c00482b5033a0c646c04f17801e01fc78b511b80464ad40428f17056a44ba78bd45b001e49dc15b85d100c2181c30d8097144a3b0c2b78f17143111ee00f877923aa1c9498c93bd130e008c95a8047223611ec4498621278111ee00a86ff0046474423d511b930e008c00f877923aa1c9488d91cea3ab4ef44c38023256a080c023801f0ef21f1432b8a8723aa1bec00780ed0ba217543108721006e0a74742881f2555475600f86ff23aa00549e251d5804606c48e7c08526ed261e9de8203008e007c4c3802909363ee43d691d4930f007c4c382030ef23b149e387c50caa4f3c54391cf200618849558036a78f1de476293c6a79f1bfc00a801f0ef23b1410180470f8a195454393c588f6473e8e78d6088f7007c80188251b62387c3d6847aa39f18849e14987a77a080c00f91cf278a261ca52802907261f143e3849b288e4e724c3c7791d8a069c9e793190e4a1c8ca098255130d4f3e1928655277e4bca9e2c01f0ef2011c10186ff262200a476293c5278f4c6439287232826095412989878946003c2978987006e18842e853c58f8e1954007807b0636259229ac50b1482290c29a89eea77b007c9de838101de2ea29dec203003e4ecc114837f1eed4ece02387790052126c7dc93d10f5a2092101c01f0406473e41791ce9bff35cc4128233a7564dba101c849003e37fc37f93b3256a08cc09393bd056a080a9dec127001e0adc101423390921de4a5286050cae126c8e98727255608ca9d9c2b32766049c10153b390921de4a5286050f8a195c24d8727045e4ecc1d8922923334eac01b40a5814a003a6ffc849003e1de437d8dff23324ef49e293190e4616fc9e0d1a120054ef6424801f0c0a4ef49c7c49b23a9466637d8849003e46649c793bd0236049c5d453bd8f5a1bec00a8849008e007c3bc94a50c0a1f1432b865509361c9c91490031b62387c23dc5a308f537fe37d801f277a21249e08125024e0c6c6ff53c58f8e195c0d893f8a783212495a94a507261f1c32b81b105c64efe03d800ea77b007c37d884923324ef49c7c2b327f221243bc86050a0a35cc9c753bd8df621248cc82b3003e1de49fc94a50c0a1f1432b849b0e4e08bc91493b3a00a47dc8015229903e48a42eb53a3810e445a546c06915194e0ea238fc6992f325c810535b951217dc550caa1100d4d662cc8558a22f148488b52698612277a462c39d06be0a9446251a98a4e49a26f1c0ef1bc646a2995c52705623a9489c8e910c3218745d051cfa39e41da970c92707a149a6296852f24d149fe1188186a4f7195c0c35221823a047c16f4241854a0dac58182cd031e0904020821d28d21152742c7b71d0a1c9a822c599212914d6319891105560ab45cb86830bce21544788535106e3854822519f883e2eb28cdc745232d46660d8817b02ee4e0a29ac3f10a6a244415682ab106d442e11281a12501440e0dc8936803f007c52550159bb2224a7fec5d7024a4cea7ecc2bf06b1398613e87b69c7f0a1c1aa4dd7854a22c2499c93319c133762f88c391cc6200c5458cc902322ca697d8fc6868b3c747e34271a21625ba0cccdd90efa38fa09ccb97116e3984488410599960b043e5401f948e290c35f8105244204e400f810526421bec0ec86bf0b52280c0cc87ce83f309c46374199948a1d945944105948e07e408283450331335e55185bf0b82335a1a2c3450d7e33721a2c6bf1fb21f3c4b68b390e86011c40888150ec60e5c1a28dd7093613443d68802868b1f1c39283451011202e921880a9fb31d0c55185bf0b821f3c4b68b390e3e335e1c2822927c61f1c1ac419983f2041400f86bf0332335a6d7c2c917f5335e3e7896d167220443b18815072e335c66ec7cf12da2ce438f4cd7a1922adc603ce37001d06663e7896d1672066438fce1d13dd07e65238139020a007c0fc8a4088ef0d7c18483be83f3181c0fc8743008e14842f88c3b0b9e202486488031f8e126c3cf860128920e149c241f98d7e1bec3a180470e3e290c31986bf0f9e25bc3a186fb03f211dc3e285091006) (ReplayFast.packedGroup 6 0x135e26085d688cf292400f83b309ae0e5c68586bf003e06fc33f86ef0f4e1e7c376912f157e1f3c4b78b6312ea24f44618467148a27bc1cb867f0d7e0ac433c835d0fe233d431887c50ba2036419d87050f4119e61da82b119ea1f1433c93170ba1135e1cb801f157e0ecc0df86ed003e342c3cf87ad0f4e1bbc233867f076a0ac426b8cf58f961a34584c52d0a5e2c2226bc64b0cf2112401b93f9267613ea233c01f0a4e119c01b8d2d09ae193418d85a727512afe0df86bf0f9e25bc377867f1c8e33d42ec89ef13b6230c55f8bcf0f8a3b62685cd0b149145be15891ec9a1706fc33f918d241217643d386bf1a1633d40d68d1d27f533d6a368cf49a1706fc33f918d0f4e1e7c89786bf1a1645ba8c6cc3b1f8e05249c2516f8f4e176490493950fe606b41ae868d2502193411d512f8c924dcc3929113a09e1a32885caa30eb641ea65bccb70f4e35ca65bc22f0f0e0ebc7d88cb70e4d3fe61608db69bc72e5c5b189451bc534362508e851a1a2a1a7e1c4a125c13ee61bf910a9e2f0a1c90585bf1cc5202e417880a9d0b376498c41bf837e291a6ffc787104934e62d2855e980f069c4b2496b861a25aa450c3ad251506fe00f8c070c42187c0df916f1141301e00f912f114106fe45081bf2642007c35f85a9105e34e440f8c0705661f3c4b78b9716c625145228dff14912476399891c9bff29046f1cd451c2a320439790b7096e0d74089824b06a6215410988f10e1a3f0c3874ad795ae28126dbc5c11ff1301e00f882f037e1afc5228a490f9e25bc5b18c0714813506215883e9a73007c3cf92971141335e7e3896505c206849044c078e5e252e54189da9143007c450894b0c3e188401b8b1387662af256bca4d142e36ec5134ad18a16375a4a5c01f12964eac4118d79200528e62938a38959b25bc5b1855a9473186c88d93ab20061e1c01b84678c3605340a484670bad256ea578a4092a7013c059494b803e20bc450c1bf19ea25bc5b18a490ab727bc52094af219914764fc89e509c70d7c18482a50c89119e717932e869b2b444124241875e301a0dfc1bf1e2e007a119c96f16c643344b78b6315062742101d15f006d07ce29085d1270a15820dfc233037e33741a6801f040608cc0df81f3159a188430f82410ef2011c23386fb006e224c0d9838f08de148400784e30ab6252a271c38f0ef24fec41244678dfe141c3db829d006d07ce00f880b037f08cc0238203003e1de441787ad12a60e3c23386ff037e187c310881f11262b342378fb9006e003c0f9802901023f1a0f9c7af15ae088c0f941bf92a61eb41198521008e007c3bc81bf219217447dc8a38837f1afc233801f0dfe07643d682330ef248247628b1309c61f3c4ba893d12da14cc380880d0b5200dc2698deb2632107c1f1800f0c62112401c856514861a6c34f82790eea256c4aa88a1037e00140b6851d11612c4e00f8b0b87663402233c01f105e080c4a9838f0466011c37d84670c3e188444981b3159a11bc01b8c0f0a42003c56b80290ab703b4040855b025216640af4ad784464a02566c6210c3e4f1490444678466303c4a98521008e007c3bc84672192174451cd449270a3f1a233c01f200608cc904801f105e080c4a9838f0df61de476281b32502088c3d68e13001e35dc29080471bd6128423385d700a2157a4a9c01f04661de429a8621103e224c4a98ad708de003a4a9d2090b8208a48cb4535875a34021a6c2330a42007c6f1920924fa2b5c2378621069909060128027129508ce00f87790a6a08cc12086fb1016187c3108037053a1edc7428507044600944a5480b8ef2208a29ac23304821bec101801f0d7e16a441787cf12de25d44b6897716c624f45f08a031016400c303861b144a254c9ca89ef14820d943f8873b0a6a28524a9ca5b1b76287a237c655094611ba405c01f10160ed4449480b803e207c119882f10160ecc589482994a62bf450f480b8ef221246a08e13001e474c8e8852f0936171c39280290f8e04948c64233803e1de4405882f046620a466b8a94846720bc119480b8406007c3bc880b1bfd08ce1d7823290171de46db880b14724ecc0778953232d28e63bc8df3179a254e1178aad2005202e1d783b1103e224c9b1880b2606003a405cdf3001e14bc16087cb0e7f1f1407b8d3921710906101801f222609045518a948483007c3bc938f0d7e007c10186ff101628e48898047262200a495a87790f5e090400788930c42138e1da90028483040c40680390a5e03b454385d50ba2188430d881f006e09043908b0a8483391c991896f144a099c4ba893d116e2e5c38085a90e4a0a4431881b913de526434e869f09c61dd42158953110a22a441d82ab0482294c50f89cd159a1cfa120c9ef118622dc5b18a4106ca1fc44888fbd0e7609044ea4a398406202c889801f0ef2350451c92550236049491488249a83195c39287230306350292ac01f0406202c88992b50ef228e408d81252452401480186210b7e00dc7058727050a1f1c9755229a56a003c297877923a21c943e3918d80c205341d994109473080c889880b256a007c3bc94a500521f1c24d91d30e4e3b9c975480b8406444c37f8047003e46344178a391546202a8c6c2032226007c3bc918d276603bc67b801f25ae188430f8779103e49548cbc7250f8e0d6a8c6c01f0ef2)))) (q (q (ReplayFast.packedGroup 6 0x2dd477582d2912319243a086870d124eec73847e986561fa243cc7570d0d05be1ce8890813b292452189ef096605bc7a2809d118a4ecc18e87e70b4202d450a8a251496280c522850b245210a43b293c51326462c9d082ad17ca1cd439b85e71b7615b4422861510f1231632487410d0e1a249dd81ad034a475a04ecf45276627bc0b784b306ca472c05a8a15144a2e144ed8a4b1406142c9e287410c921a24462818901394f165259229148a25844c853c18c921d043438689277606a40cf91d6a7673d1425993b2813b10a428588b917ca22cc1688dbb0ada18f431f8069027602729d9cd47106239642d053a9906238629ccc1a515e14dc69dd932fa8aa413c3944f4589663d149978f45063a0ac49b4893f9aca24fc2e8532f8b3a0ca43f34f4593de3d1425981e1239616748915051930a25fc59c92291dc6414453151cb942a35364d48b8506ca276c6a68a4a9dd70624775510f8252050c0af41798f9605e43444f459062209c56f87851af1386618e87e291230d9415288909b2728a44ef89c7135a281c2858b4586162d126a6c39d1121301e0c48afc927f175c42484c123d2472c302416fa3da05ba33cc5270b2200dc0a4814d265e175a0b7c16f149228544f78a4b073a0d9418e89db170a0784448832b135105be70c8a49142a27bc5258365073a05bc33c89db170a224477289a891230c1c0378f451e4d19fe361946282df290c5258a410c6629244f78a15144a142c0b789db170a39744598991130a50348118e1d1506439c81d87710c2a443a0b7ce1909664dc43f38a49148228545218a4b144a142c3198e190b3a280c3618d4d127e43240b785d102320e4c706800f056e01ec60382e082df290c3198a49142a2894285859d14061b0c49f83f7085227bc1ce83650f8a1f242978891001e364c0b78763033a19fc09182e0a71f387472e89909acb4d8c16f82e1249a359233cc4b30fce16542938678a6e34da433cc2b10ba21f2c9b192f305be524c0d38678a6d30ac4297852d20ca24246c0536380a2045c0474e19909247a42ec85a9148629245208a1513de292c70c850f0c660d941ce93a109ca26144bf87711202230499d8b85063a2b0299dc339116604dc2858616a633165489153178d8a42da560c2a30f822b0416f4f478c660fdc7a35311899e131c3dd52e18d9627128a4ca25120a26a2259c4b3003e452441688271596468296bc0af2119452600f86f922913d1e7a3853ca2934524a2752b5937624644e95149803e12cc88ac83317b62a8c92d4f97a192149c2e787cb213e195c95e800e8c5719343154f6f856a4522645cc3d12c931fe12c825b05c52ee65b980971f2d260e0c48c7e9123224445989828967290c00f8f6f17d6292c5248f6f003e2fac25985210df21bac4f7928103c124fe1fb893f054622c449688fd15fa44542a0493f87ee0b7c16e806303122ee2484c175001d12ce00f8f6f17d61bdc48487db0fb21e9c3cf927d0dd61be44f781e125021f14297852d26321c940078c2509662c1405390649213007c7b78beb0df227bc0f0801f0dee4ad496b89ef0dd63dbc37c86bf14062e7c94085a10a1214bc296816f85620c7438089c3144a2854007842902de2eb40dc8b05012e0314053856d05c2224c48581890e5a24220b7c42917ce0e741b28633127224fc5cb8b631222235c64590e71b2631543b8816ea5af007c3758f6f17d61be4a278527250149f6293927d0b054a0618e9280a56b007c3758a40a503383415894930f96423432a8c3ca453523c5224f6f948629249148a4b148a007c3758a410e5e1d948c589ee8acf1d94158856712722644646902103720e5c7b74d4d94820fdc5258a450e5e1d946a68a2499a70a941af8cd29f2f3e5c2b681b912160be41518910a4fb160484f91dca4ab28243b28a0e95cf286c3b28a2095c727cc5268a5714b61cbc5738ae3219948a600f91ed9062261e4118787130e209a427c84f195547863ae85f5100547762e791dd0bad2a360388a8ca3ab1d7c0d1868c95a3271c4e4863b137a26fc56889b6a3a313cc25351ab83564fda8cbc0330016127407c85d6a1970c544ce4d6584be35927d0c4b7219537be27b84f307d2003a6e4c78f1bdd33a627b91e0996f3094a2e800e924f1284493467f953e09541c945bd8286053406a4467905e33720dfc3b32005007e52381bf003e119c7d0861f0c4219fc2de88a08cff32dc01b45bd803e33a433f87a7103e37242de4ce98ea633a27d0d2d708cd3b7e1d8800f19eb14bc8d54ce9905e3b7a5dfc6492631119e0df86ed003e119c30f8621177e1d4c4178a9515362a8c2fa825b0a0e2d4e5a987b6977f007c23381bf0dda186c30386ef0cfe1afc7d08a490c361f3c4b78b6319ea148430f844b177e4cd460f8abf0bb216fc5e0868d0fe63a043e3864d06ba33a40074bbfa3422efa67ac5210c3619243bc87410e4a25a467a4fa18f9e3b664b68be11a17280c5128a431b7628525dfc7cf12ea24f44b78b630a42391c9ca82330bb21fb47e385590b4a4b7406582ff05f606e4151864513c2277c4e98bbf13ad33d699a897288cf06fc376867f003e119c3a9882f10162a5454d8acb154617d412d825f0a0e1a343db87c50c961e1c8018037094e3e82233c01f08ce400a55fc1ad24124cd2233c01f08ce475233cc1190725) (q (ReplayFast.packedGroup 6 0x32ca710cccb199937964018e211009090612082c101ee3f9237ec59d0dfa448a6e2c4a303b509063c8822f04821954575c4a30e552ace3e6820315662b96419910b20f12ace4ed8a49144a4aac5259225142a290401a80330f9a080c521837505722acc2ec930315d6496452287650e5e32045729177130a1214501893119c2270c30383210bb246542e98dc501de05746f291a895d712843bd90d915d6003a912d2ab0f9a080c912862f1c1e052c0a7815122c14f9e1608ddd1f0e458c030516185720bec8b08300a7030bec180832103ad48964ed8a49144a28549558a4b14821f341018a4306ea0ae49c08a4521b22acc2ec8ab7001e08c4963835b1c6e03d4912538f902a20441cb87631c6d2ace2858c4d130a240462f89a906464ad45598a02a7030ae43b2872f190233fc4c2897f042624c459c8ce11026270c1cb835b01ea4e0286cc65521b14da619192b58b3a2fa2955c7cd0406425e5c08831275647dc84b525986ea29146dc8bef190146562ec8a450b9e1d942428ae4a29300c407a85d10bae13046f988490c0a0d6409291952022129c0068234a023128c808509790622e04779d36f104d080e1018a469c0f4aac15882fb1de6322c93b8e069a4b20bc5ed8aa324b22a525ccc6491a49080e5218b99040618cc318809d2292383c6c389db14821bac18e82b122023bac8f981d69733290c4f7820317322852660cf4525012ee647f8b63122233045604b99813a45245dc911517312ee67078d870c0e276c5b9814f006e13ac27c8a4916e64404158831d144a142c84b8a0308522ee435f86c30fce29042d08eeb018a075c0d59376a12f142c04b86f70fce16742b590c5121605d45b181d7219a07b484b5149a2920272947c1d7035643128e5c1b922013c5e95592808407080c5234bf99e2e2af23f4c6f90fd12dd662589aa84074da41018a4313de452431d863305862dd449f88331aa64cb25bac2c303c21be48e58bf914822dd452251cb8586472c52444c98f7213243d94203a6d2080c5148a190a1627cc3039149271e29728a4c6210c3e37fc01b4f4198be26d26ffc3b31b7b20c46ff4bf98b3a004c37e8e3d0c5e053c0a28dbc8407080c4f74ad18c921d049b94203a6d2080c56882c314922e660f08b539066354a568d36904062b4456bc93f14912b469b48203142a0a943038ad720a22fe45cc860704060a9450a861f0c422fe4520883115a217d42fb8aa30a0e2a2c54d825b16a52b4660e82c31006398c568872d125a4ad41fb845c97f328bc9478a0c95af181c5248831054a0d7c5128bf90b42351c3f286f90606452456b89ab121622dc6254bf9854a20c437b87e306060d7c28593db229227144d58bf91e8145261af82a527ba22d456885d922912b4616188031cc61cb448c8ad0a7bb0d7c1528c4b12ba266a9edc8311aa54f5612d87b6927f20cc375893f0fc14f4e6a981e0973320cc5cc50518dee16746a3420393de181c1528203142a289428588b313262ac670e8a4a84072ac430f86211062080a558c2a50c0e0b0c9e99051144a156c0f091cb065628545588df8a7a7181c9e986eb1a8e28545128ab186ca0a9428588b112a222d42148c4b15614f4e152855b130a22cc9e8ca150a1628929e7c0710a7d4da604e8a46a0fb143483e519d8a42467207fc00901fd4b5e2939368a59b002496b52cb87664b2a586c6d316194a0e0a892cc9e431b0c79048c9864a23228dfc50d2505446e15e91be974f1e2488d864f207a2e9c4118625006e0a1c395937309862e848e286bc83cb1b140f24d9b89ca366a73ac76b1ce946768ce8558957f148455f519581ee4652915c6cf1ef9231e15288c681ff48ac07f4b9d83562e725f3c42d17cd4b5e15e92d691df0acc47752cb8f2a4b2a05ec6d301794b3601892cca78f1b048884f8585663e12686c61f1a1943ce36290f2a303009c8c053c58aae52729e1c15127854dd615f9374a5ff18ec97f48c98a3e23228efc61b23bd483e370920e9e7f0a9479f4ee183aa3b829d1c5f327454cae18d932a8333008c0cc42418f2209029bcc2a526f1384e70990c895570544555521f8a4a487a651c65319454f0628f91a6a35b191c8d652f18aca4bc28dec64d23794536292914ca3b314848ec53b383aa3b6a715c6571c55475632691d4a6f713d49bd529f856a4a7a8e1c03523853f062578fc09ea7191c7a950678af6419a82ac3d920a9146e131851a9dd31d2477453a19596468456753718ea6200a5dfc741177d4c3e01e821ca45320ac17d87870f0a0f328f0c6490e921a1c9b886889d670e746888eb31e493f16297852d1f8a067c0074fc58f8a14b45784e7b8ffa37847c7482d8b22160c7e28580813b20b404e8833222a354ca27493f906639ec3a9893f1006192c551825f04b6359c98787baa317096c4c3c7bb09da141a416c09d105a261a5fccdd7116924fe8f0875317f119e633c87e0813b24fc18e918b096602743f085950cf246465248d4d9a9a285233cc823104e4eac3c38678a31720c4524893f013a3b94190900f949646440258d4d13d524fe259809d0fce16548078527056224fa807c09d09661f9c2ca8a15201e29246a6cd4d13dd403e259900ea10706ac8964c898a2e32227a2c6491a593bae0d290829ce3132c3434de58b3a37925bad3c11121231603789011172) (ReplayFast.packedGroup 6 0xc8457587e690ff077c04786eb127e1cfc850887f1252403a43fc08f2142077c00c8d4d0b2a452239fd31923210e46a3f897e820b19348a140959c7e0d62047c1df011e164437b87e715ca149c15c90ff063a49cc1c880951ef2041421b8433001e4b1c0c283531c7637cc2bf85cf22d2129c25e8ec6812b0ae4293864b0c9a02521c8c2b903be149c2b390d9012b0254416408f811e077c39f83908f9b1eec3d8828305411cfe29382b30f96379418e92cd226a05ec007864b292633c49b18d408723292c53b873f15ca077c87f8a15011e276c15c81df148626a44e18a03148a0c4403786cb00220e4430386190c3a36e46908037132606e41d4887f1e590e4652185270722312239fc7cd03be0ae486c85270ace1cfc04ac6190c3a00dc04a800e8e7f077c15c90d921fe149c2b38f971be61cfc0074a779bca077a3e6c83316dd023e0ef808f0b22425a047c08f149515e64ad87f08acf0afc74b408f9ffa2d4c0ef8ced002e0c8479c82b90df2149c2b28d5321fe1f343f38631199615e48ba8589016200dc2699177218a06240d3819d11de003c01284930a024d3c04784fb0bb20b7c3b187a506ba083c0dc8567143229345038a5b14ae0fdc3978d4514ee19c22b3c5a90ace2f7c3f98b6313222044409813d073e185a2b3ca17143627f450f86c30acd2f7e5298a0d14c21b0c57e8bdf191945de52181df0f9a3ff4293917516a6312650a8a411492280c4ed8a45232a31228bac3211e7231d2676c321057233b27fec1df127e149c15c832121fe3ce4325864d001e03dc057898f00c20eac96393030c323ff28b3c32917d9312e4f78a151352276c1af8c4aa247448c5825149a65602a419192cd26c12d2e5a5912397422dca84bc3211b692bae2bb91af05fa0bfc3e382bb057a0edc143828f15d6003a83ac23506ad40462eb91750ba115e62bc83e324ce32ca71dce3b1f8b06041804f7988fe0f748ae4f3985720ea48b34f17a792324a04ac0f70a4e379405783a900c20d5409180949bef098c1ca4c098152302220ec4cd083933b66768ee49bcb0ae4772832319db3a4430c92c696df4d6c6f247cd857243fc19090d90cae003c4c780f7015e0eac5b786d597420bf2200cdf719e1077e51287cd0406425c0ef911519da100436a87cd04060acc521831d1482292c5228a4913861b142b381bb0c0e26446dc44018802285276fc8311959100652181df0daa33b488a83271aa620c437c8a410f9a080c1598ed7149629143b2917714064ad483a8ccb1b0206740d3800f11de10041f1850508fa07c48808f7916093b5e5208a450e5e29226a0c2db06b133b63e6820303be33b4159865704623504984877b006e03d41ac919b210933b60ef86d519da1f149408ced03be1b5432a87c50f9a080c0078ed707523c5a76bceaf244e0c9c32a82b3006e4c0c2508ed7264e4bcc28d8c3d0e4e0d045b94ed79d5e00dc07b87c50942175c27592270df20c9c32a82b31dae42e416f8717187a1ed40f68b049daf3abc01b80f70942175c2759303244e1be428d94110f6a0d040f691009d5f0eac0558b7299db077c3e68203056633b25f1c50b17c535063be822f261133b666690d9001d323e37593a898bf188476f4ad78eaa36a236ac1df15ae1b524bdc023035a2bca477d085005203bc47746d58dd61f3410182b3063a3bac3f38c5f0f8a192c36a85a1191e06ac0d6867d002a423481b91fb11de25ec8428e1f0a0a11f2647d0870eaa103c6b346d58dd60c747758c5f0c960acc64781ab0daa4232647c6eb063a3bac9df937698bf34ec666939095af1f3410181df0566205a379c6f3064e47ca559c2b3210a421c16f81ad010a00a240bc649063a333486c86eb1dd6003a2e6c6490e924d5c34680470d11077e5128a4315661f3410181df0ec624fc2e68a4b170220c456f93ab23ed17363b186eb0eca3b445228741177e1a247d887230e4a00dc12980f520224c2c29782c1229237740a78c8e83bf077c4c98985142a2acc4ed87cd0406173484b8a4a8b9b1f3410188171022204c8118607072e0e7c53d82b9127e292467a8c4d1506439c2ec84bb0e5a20f411e8737269e29140078bd32112173456d49419f0e08d2462c2b905f122462158eae8dab028c8fd41df93b64aac4488a1515661b5456b86bf19aa22e448083751496270c18286cb140624a44d4806f18be3d8c4628c4b05a617942f38649054e06440ef8a4510b235045c846d59122285455987cd04062b5c35f8cd517ca142c1908df90daa16745018fc5085234ec2b6863119d91b561908df906ea07645f288b91202196c3e689a928ca168483a830718be3d8c625844f0c9619342ec82a70daa003c4a08ab7106e181c79c4ced9dae1a8a448c9db2556448c66a8a151566292c4e186eb127e0c145248375235224a44488a0319da29128d4ccd517ca22e4480850b13522f9c0378c5f21aa231416985e50bce18c40c8883d0d3a06f453d512393b62acc3798cd50f9a080c89189291f8a519c3188d3aa24728549ed8ab30de633545f288b91202142c3e68203127e292452589a906ea43541838c5f1ec6312c46285d90f7e0a9c325864d0d361a747c8800f0372099c98180ab1965442e31083b1104d41d669d832123513b5e0dc80971965321e1fb81951262240483a8ed71d960d746434cb38572))) (q (q (ReplayFast.packedGroup 6 0x30c29085cf164a46347f641bf8dae1aac06191430a421dfc23390030dc6208c3d787a7008e463490481bf076a00dc5e58abf00120e3c11d4abfa2de020c69c46ab8d561b5c55f46ab8c42187c3bf86ab006e3fe42228f969ff319448c346ab88ce450c06186bf0d561764a1893869f8722dc5b188211b8b4df452946ab955a1aac6e2905b008d371630f86211c5a1aac0079143018637148ce46ab8c3e188471680c3244a19443bf86210a421ebc40f86ab1e5d386e86689f1137248ac4e846ab80160f7c35585d5052203e401182388f2b1e540e586b724aa1aea55fc61f0c4238b43238abf0816442a6e2d0b11f8d35ce5b188c31506088679289f88187030c327878904822ab47e1936f25e9030e1a680c30a42187c3108e2d1ae648242df8221155a2aae1d78ff9001d08863bf865115562ab45b5822105361e9c14880470d560fa26b9c6210c3e38b40618dc5155a48dc8a185211ae6003c3d382c101ee429c0238095094e4cd46f84dc58a42194469d41dba1621562061c5210186371459281db0c3e188474b93a70efe321c70090a3001e03dc8ec4dc58c8e102c0828e1b0f95076e6e2941f164a2b940ed40c381860d32572c65115c90d366e29297075a0ae43c993448187450c290861f0c421dfc1a68037103e0d5c7e385590b4a0ae40ea80c2a5cf141c3da4ffd94be29443978a6495db1b3436789ba86af48242f785c104420a6c2838ffd06ad2afe310861f2286191c43c868b190e2afc0d78aad15da072c43a52e1832a278a955c95d137d442e30f86212215499e0e586ba86ff0acc9ec837f04a60d6292cc82b029240442eb83df1c01495632884449ccf20c473352538efe2b7a924c3b3285948961d99248a3ef0aec992423b84764e6a5e5cbcb22e146be31a8c3e97972f2c6a0800ea28720c48a151a9876620aa8cdc305133519d62908674a333187c310881f006e072417f82f9057a38128cac3d7283d46462ec8d44a2ef01f42af5149964a4524393517588f6251c0075149964a19ec3955143a756450a44fc327113d450e6ff8d7723ee209a891d49913e5445633d8046a217111464350ff839a0c848ad8da0a17331241ef8c86972b2e544b2478d8f1a1caa850c5d70b9e046c8cb507589ae4284418910a98bf03d41d88621006200cc62f89410a5a0acc2e883e5109241d2850c4d710622e048cc4e2d801a00dc22287951c59425e194895ea0db1e5400784351c01403e910815c9b8b0ebc8da4ae58f2610fc35a44d783be135c6e286510ca6193c57280f502a23cb2572cae503be1b7c6e2864f0ca619443e384d7201e18648fe803707524b9a807c62f1c1e003c27a84eb09f203dc98186bb128221240e682a11fc23ff628d87b49f2f075435d4f419be237cc99e4f2d8062003c16089409d2f30c401b4cf399e6204271dccf106b1371626b81df0dbe38fc6e28c3124a600da6f2c90b0ad137160ef84d70dbe38fc5729277213238ec3bb8ab7261603bc6e28de5001e128c73c8df3057237726e2ccf51b8a00da71dc1df09ae4a0c36f8e3f19ea38ec00780371fae2d0271dc6df1c7e002c71d4e3f89ea13e435a4e3b8c5e4b446434de5829e05449f3494192820d6a6e2c78d045e1cac5a093bc99d728847a08a30956f08a43a3872489af077c5728ceb0f8a194c32791fd01ee2adc26b85d7109200d42498dc489af03dc26b8ab699d7077c36f8de519d6074c7d643e59be60f946f8c0251be137960ef86df24ee33ac3c08c490d6a175c21f938a99d733ac0ef86df075633d26e2c605046a049c85c4d4189e613bc6514c9d844a0d6226bc4d7193911a6234820a99eb321c5d08aef0d6d106e385841b102533ae5728cf503be1b7c8fe8ceb0f023eb435a843f20d933b6329800e99d72b940ef86df19da0afc6188ceb006e1ddc07a8f8706aa0d6c0be8d41004a049c1f24d41a2020e52676cae519ea077c36f8ced001e14b46e28d4107be076c2eb878301de1adc302827f099e131c3da4dc58b9e174407a8c871a9b0f7c0074ced99ea33b46ec800f01de49dc5ab4d4195ca21240ef86df0d721ad4007878322ae14b411a80f521324cc2690c035006614b45e585ce99db20a481f803699d71adc0e8817d280600da665c3211be9321e35c91570d69312627984ef0d6930765ef803697df49545034bdf86423ce25e1c4ef08f12e4e15f8ceb06a60d6c12d941c96df37dc1a94b4b892e13425a0c2c117852bae60e8a0525c22932573c81517de1fc254ec2a104a2096c1a94a779a5628e66c98a4c927f21e454e868690ff04bc1e048298cf203d467a8adb001d19e601880331b89077e0ef808f0c3620c451c8678902f2b9c50c46d58b2236d21c8c0a906461b54748409d853a0724107408f872244540ef808f013a187430c8607063a21fc40b893f264229dc89a8189224615dc3f386bf0dee20a4a208a4a9053264c4c8893116c6156c4148a0294ef1654995493f85620c743758eeb0fce15dc846481783be023c04e86190c3a21fc1588527102e4a0243fc6f9168215dc5a5473f8df24c621c8c08f013a181c0ef887f127e29dc39f90a10ab60e44525473f8df21cfa53bc93f10fe023c04e860703be20cc5a98b9319ca4d945208c1d288207844c989eb13a2267c4f489b90622321a49fc1df011e027449f808f289d24fe30e86190df2) (ReplayFast.packedGroup 6 0x507c0ed4c5782ca08cc4058a488a6b05941198534973b06b475c43458a420d142e84b7d944a3c8452044b58f820ce2119d1430466291a1b3cb25082e1c9c2628c568467030c0b291430c3e007c1198621173a112c3e78367006d112e1ab86c70d9219243a08f8313750d9e8a1861b0c0e25bc5b18b970a42059430f86210186119c22583eb04662e7469c83670ef2007c5be8d33096a43349068f4513e134e65068a2f006e1b1c2148d970f9e025c4ba8f4505620ecc49e8a53060206e45d64b9d846605940618a071a721f3c36986cd138e2e745264d3988ce030c52d81652286186c30f8779003e2df469989f30c4200dc1b382330a4225bc5b190cd096b1cb4449800f056e020c2ae85a50766028c410436782ca08cc1588e088467112c1f581650186119c30d85331a66290c5248a030b521b1c3e782330f9e25d4476896f116e2d8c51289ef13b64ed41b38c67061212d46e7824d1e1534ce310861f1415112e0b2861f0ef2030c8a1801f16fa119c30d86210a424cd4505844a96fb17cc90485ef0b7e37642838ae38e4e09443da444b803e2df457183570f9e112c23d85210a3a08cc39681db9126076c0074c5784fa1ed20edc52103b63f1a571c52113be138c4f94a0b848200da410c31b05f505968a18165148d1c660e1920888a31e1494b41c3875a11420b2c7190186059450584b3038617c490485f315c620844c28b8d0f9e1f4c181916f0562005c608921d178206b434793c505c1304614f81a70421208690485d910421fcc4bd81ad0c9a192c1ae8b7b9736003a571c1c30be2292238cc1c30be2282c06185d914924e544c28b8d0f9e1f4c93486c70e31282e0e19209075a0594228c2b9252e3e1c3c3878525c9070e0b280c30a42173c2e8909f038611442c48057028e00dc26a8e17252e07cc6418b248e0b006406644518e0a450c29081650b9e11449e28b250aba16945058d2d0cfa4dda505d1430e0a114429081650b9e2c946a784e7097e0f6461b84670186007c2e880d926da0e5c4ab8c830f96385c33d80ed0f6a00a4149829f1c8e1f4c4b7897916c6230c4288221272a214c71c89d090a735cc3f683be844308844f244518e0a05948c68450903708847668c1088a3450c2338521266a030c00f870516fa05942e784850ba207cc7e3855900c63c74065851d08a24c8496a882b03721d8c5718c910d822dea0d1c64d03461a22382c52102ca174407a84d5252d0d5e36086c71409070e29081650b9e00d46a78031203a07ca0bcc29b25cd059630f81650bde141c90485f30bb2119c8a180c30c36188400f81c3006e282c5168a5f14ca29643c3829b02f210a431d84c90f6a27dc1b2881f0e5a2f0412b87f514a20a444c286c31a85070e0619143003e187c0b285ef0a0e48242f985d908ce2ab43c3829b02f213243da881f1782095c14894310f9e072490e41798c3e1e1c1d7835682cb206c23386210c3e186c30380c32286148400f81c3006e29944fb826706ca059442992fb0816104c2838179178203b479b416594b228b45058a5102ca1b0c99a83eb2921070e0619143003e206c233861b0a421c145be93c525f6102c20986210c3e00dc30f850702f21cb45e0868501da003c0e18119056a0b8a0e1ca4904661f4c1818e4703860a7410441798f0e1ed414d802901da47ec0bc800e96fb14847e38559288e1694043807d113b47ec49f47059036119c8a1861b0c0e030c2908b7d07d64f1497d80d9113a15742d28d3318ae29345138a05149e27c421486c706ca1f3c4b7896d16c6230c5f08f01219a315438287c10679315e9908d3918ae295a69cc72f1a722b1e6488ac7241934e650389f306ca1b34a314d33a642296c5298c578d8242f40c49376913b2924522889d149a289c50289dd13e210a4363830918223ed44b7896d11863c04382937896fb4cd45248a45113a2902228ca4d140a27744f886c7054a0c24228489d8e5e08cc64887cf0d9a281a429c5211f8e15642d2808700fa2f048fd868682cb296452886c31ffa10a452f863b14ca278c4318a83292226141f7893117ca33547c090b718aa1a7c0b285171139206e2908b7d15b24bec853881b08160414007481b8186186c310861f0a42206c15987cb155a0f7432c8181075e315c180831b1c09206e07780c32286007c23386210c3e0ae44508037103634cc2838853005134ce2038df1157e003a636cc6d14ad214e14d84c90f6a207c6fb885296fb186c8a185211f8e15642d292dd01962df2652c29f042209843da4abf857e00dc1158ad306a50d3619291f28187030c3bf8db1076a030c1a6877f1b6214846b087af8c3600d422192bd17950d36061861b06991aae52989e5194a27320dfc0f32021030e0df864f0186148435592f51c26343422290f50f1b0ed45d046ab837e1e24327861f0c422ab411d8ff9221508ee3c4864f0476128c22290f517420a1481e87a70e4908ee327878d1c160a1c81e41bf8a421aac0df823b0c8e1f2c3bf8d32847706fc355852104764654a0f877f1c0108ee3bf823b0be217648a181bf0d56030c290882b1a721ebc7278abf07662f2c01b4e4fa84e3f0c72747af8a421aac0df8d3913321eba69cc03324b1266641583b3039a00dc27786ba8f5f1aac41580c3228614848ee85d7133205249c2805d250a0c7c69c423b8d56)) (q (ReplayFast.packedGroup 6 0x2aae2088c570aba391c726896f12f250c45b188511c361cb43f6901f1c69206e40d8a6492d3030c0b28719278a445a38cc16500a6148443c8c370e32173a43cc053252d059655580532286030c0e7852102ca17cc90489691782068c43c868f0c96096400781bf0f0a140c3da41bf837e00da4b4c96902ca17645c9805308ce450c6e7882b0efe385a70fc58b22a9385e5238dfda8622e6e5cd87d29b9f2e4c0b285d912d22aac8a184670186073c1da8c63806e50c452387d31c9a315c5cdd269173632444ee4c57839a484a4b4c165241217cc8a180c3039e14844b48bc1034621e46e7864b001d25a6061859902ca17645c98aab00a6450c0e784671d52315c01b83b51056209c3bf87a312d2017262bc503090611e4009843900b92f0e0a48bbf9a66175a5cdcc9118c626aa5c9c0530e320592562c50317852aae02989b18f0e46a20bcc5991ec101764d8805c82cb014c1a280c280bb3ff40bc4053a286030c0e781650c3e188401b80530f0e2b6402e8aab081a4bec85394a301da00a414d8b9b1c6901768a180c3039e059430f8621006e014c02e8aaba4120a6c06184110f0e0ecc71081d50d760a4422c82570f69073e370801e82f3278c4fb8a5114b224644e5405d8c3e18840b280370186014c97d805700ba450c90f81d080a7059406180530dda05e415b8947010648246ef821e82f3450c061816500a61bb430f8621006e002c004846702f217642f9920915562f0434781a9148e5094726417981861bb43c3800b001214840bc8fc70102511c5e084a70d1e009c2829293035d014e30f862102ca00dc3c380c30a42014c15b8947010648242af8ddf0536388437081d5039e2c82234c1d51825014e30f862102ca00dc02992090536002400587870186450c2908dcf1c420af41d981d10dc24a740ea8b21187a0cb4148855f1b8611a20e8c3b303a1073e23087b480a7059430f8621006e3f1c0278053249238820bcc00b08ce03dc85382c1075e0d546f884a682cb2ab40618179080605943c3800f039e030c201800f0c3614848228ac482f305e4556421f835a1a3a0bcc165183e030c0bc91fb1782344a0bcc165018629ac30d8e052286119c0bc85d9043e0ac41d982fb060650c46fe421f875e2efa0bcc1651f8e030c535861b1c0a14840bc94471a5a138c1f3800e82f30ebc15982fb06020b5c142835282cb2ab4061816508061e1c0078179039f482414d821f0766073c148417982ca030c201800f0c3605e4562ce0509c70ecc0e782bb060105e60b280c30806003c56c859929461e1c30f8467075e08ac0e78b9282cb188430f80370c3e030c29081650dda47ec8e4868b15ae21e42cc92091f8e3c7483185d5094e00340d7861f241214847e38f1d0baa129c006817904721e1c1d9900882f33c745d441658a42030c0b285bf02f2450c00f861b2412119c2718a4702f20a6c2ec878713620ecc28e81c9201238146e1821f04ae3584105800f0f6a1f1c23283e8936348749918fc312dd147618f8013013905e68fe817889c7315c0b241d19ac24c7a0bcc71b1826074400741658f0e187c23380c3228614842ac816502f23f1c2cc802300c6418c08b85d5094e00341f383df175208e479784e313c627dc5328ffd13620c1c79f44e38f0e147427183b30f960a8c804921d1c8e4c8c4b78b631f86386c3f6872f158a27725cdc26304c22e6a4b4c0131f1111ce30f8621006e1e4406185210c9e2aa44b480530aba116c23986b49bbf146c8fc4dcf8b3245da6cbc033094245c26b9c6f524b935861d992de9037206c4f24d398db6191c43c4d3389de0f7c80843458a424d641a24cb7834a420262bc3ad2799138e4f084e313e92bd67ba8af51f812afe8428abe977f0acc6db4b7b87be387a549c9f91bae2792463ca610c6a294a38dc43507d114d631887ca8467005423e4179804a10340b2c5210ab2415c7e340c382ca1de406182330a6a12cc0bc86490e822efc74c872503b71a243da827d209d05e68a181db02ca08cc4058a650ef214d44fb80c30966148452881790066350c54985d90be648242f789e3273e376428389850f6a22e414f81f392ba272a0bcd14303b60594119880b14ca1de429a89f7018612cc0f985d90be648242f78dd902f2128438d872713c6084c8028397118d05e60bc803683e70594119853503e5076e11981650186450c3bc801f03b62a4c62b86490e822efc5cc897b1bbe34bc65b9328952714840198d430be648242f78dd91d8a141c3da825104b609645498b7a98af076c29a81650ef208cc0f985f32412376469c871b9d8a148401a84a12142003c3938e250106413c38d41db8a6a030c8a1801f02ca1de41198c5703b636c47098d61088e34cc0a68b309ac31de42908a87094217cc90491df1bb213a45714d3382ca08cc3bc8db11a6600da0edc1650ef208cc0ed882a9a8743242e785d1093603a46ec944883b705943bc80c32286007c29a8c57076a076a62bc6490e822efc74c86890e4a1ed4827829d1245076e62b81650a6a14840ed83570f9e25bc5b18d3926aa2a1a69cc5350186450c00f803702ca1de41198d33105507ce29090c9283e07ca699c5211c260a04a0f918d0be617bc6ec92e683b7315c8a18165046614d40618521140e277c4f98a4d0d9a1f3c4b78b63189a44a42ec872d2192) (ReplayFast.packedGroup 6 0x6640e7861b019e007c3c385a908ce03dc23984710f9e06cc90e4471875e0acc990896f1492290c5228471148111ce07b86210c3e47ec56b897b157e23ba238c6c11bc5119e0e7861b019e007c31084671c9a1f4c18188a10a3a4662233c0530c0e033c0cc8a1512de25b45f08ed316c6142c5218a4513b629242158a8312c2355439b873505520a6e1538a8e839f186c51280530c0e186c06781cf04062854285829b0f9e0b0652186c714050a6e4b68be10523280c62a8a42839f291c0e782b3075e014c30d80cf003e187c30382911db21f4c1818eeb05362d041a9835b23f6003c84285c11d321d542048b4a85370a1489d42919db21f3c12bc3570417281c3668a4c839f186c06780530c0e073c50a8a2514062914521850b085218ec5c28950839f291c30f829b0c361e1c0e781b31c99073e02986070c36033c76c41b38572072491a4199875e066491b40cf8f0e033c36b8647230d033e029861b0c0e06cc69280cf039e30c483682b701ee082c52381d5253a2c84181841f0fa608e64b68be11da62892105c9eb143e0d941328303253903de3c383af01ee2d045c3827d210a14143da851b0986429a067c1b31a4a014c30f861b0c0e095c067820b14a227145028a530da62b343e7420b8416291c57687cf12da2f845128ec3012e08e2105ca1d143627ac50b89bd143e0c4c1b28de6819f2904029861b075e2af40ea913b060606cc11c831b206e2e1c1ae82650f0e46ec79780cf0c3e095c3108e2d148e082c5124265943a286c50b8de7143d082e576850b056649dc30387cf12de25b45b18be11d863b4c04b841f041603dc0308b8700c60d745fd83f72551082e93b91fd001e1af41f482850b960d6a0d9c61f04ca073c618906d00160a6c0d981d507660af497541b398621e1c14e81cb03a20a441058465076640240d987b485231e1c6e181b50522098440f87b28537002c02983af01ee0b0455e8f4101290996029861b0c42187c716927704ae099414d83b3157a509c7268a2512de25b42858b630ab6231c549441993d245cc31a8cb0853728744f58a1713aa39bc4de4265875e0ae40ea8d3b0ca24baa12bc6e30f2908e61589248844718d46eb41d18dd2499a0d9c2570471066655185c115a9033e1ee8418818728546558a2480a7014c3bc80cf01860ed441540c380a6450c06181cf033206cc3bc92090be6376401b850309422b8a0e1c64f182d06ce2908053019e1de46a193cb0333033c5858052819f188430f803700a60664029915f0c42148406780c3208a057c8a180530482073c607877908ce14cc2d4881f1c1a06cc1f584110806003c0418c2b08e61574318846d0386040c23880ed06ba175438a92951c0e0c0c523921d0fa625bc5cb8b6313de290c0e88a490fe6290485e824d202d074690690cd14a5070e6ec8029053638d20d9c5211c1a090430d80c30ac2251c8ba944720da2dea067c053155a033c0ccd2090b7e0662067c053019e457a0b2c7ab04fa1c92067c6210186014c0b284030386057c23380cf071e06cc29081d108e206fa0e8d1430186014c31081650806070c60787790a42376401488931c6a504c007855d0f8e013c0e841c3a43e4e8c80a800e8367303c3d5829b112600a400793a302be11c20b2c05302ca48242df819915590596556816522be014a0b2caad103e119c067838f0c42030c0298c0f0ef205940e18dd90052224c111941304ca192480481b288e303b477b41c380a6033c2908561288e020425181bf9de2003a0b2c5210f560a6c449846f0052003c0408560819f188430f8a0b00a5017600581be80a7017402991430186073c29080cf2412059420884030aae070c1588d2d1bbe31fc238877f186e1e1432c91dd23423f12238c0c30a4246a441587b5257e140c01b445fa43a1f420b2c0cf241217cc02e91430186073c0b28bc1043d05960b280c300ba29ac067920900a6450c0e785211a5a117c3bf87870f0a00dc1da88270f4611c470f90c088e311e423e8553002a069c9fb445f8562030c8d4882b076a00dc22f8e210106484c62b82eb19ad117e2f98521232e140c535920922e203e40078d33158a068423e855327ee00520b2c0cf2412014c0e140cf80ba014c8a180c3039e14842e785d1019e10446a7803302ca4f1422f8ce3275a414c1588d2d02f60b8a22fd3c50a42174406190450b9e353c8d3903709de30dc2088ca32562484c9b682b105d625920b2c52100a6173c0678c37252d033e290805d0186411402985d10b9e450c0e78947183e04b481b80cf0efe1e1c3c292e5231a22741588d2d06020f9c0c08658819f014c43c918d1055017606181650806104402984672286148438c80cf0efe30dc3c387850b9e47742ec803700ba06fc95f800f12ae071418040cf8e32030c0b284112286119c02981cf0a42206c2ec80cf235220ac95f8c62819f059440d85510be6176438c93c50186100c20880532286073c233852110564afc0ae83b3019e00dc22f84710026255c27d805d0b8e484c5e582f72299206e0b28719278a119c061840308220fac8a18053039e14842e785d11a9e036401980350a06469c4b4903712ae4db41cb881b148e2aac5cd896f12f250c45cb8b6310a231b45c980231f3203b43da800f05260a840e282fd0606214c4f089dd0d8238525c9c41127d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb141be891110b2146478546938c8e1b6c34346218a46149400740d781160ca42cd920301ad186e30f8687006a0a0c30d87b08c3f1a1c27687bb0c3711b474c45cb85660b7c843808b238d170661c8799101116fe18383750bba2412249c6490e961a340d681a523ae1304014447384361c3a238c74712fa1eca228c1ad0d110f9636e8f8284771cd439b885884430eb441342038d921f52029c4610d75007e00f91ed00a507b64ab92db086a47920d9c3df0889014e0298a4681f34adc81240f381ea4042029c1b30a4e007c07983e508a233a46d880f900a62cc48a282f30f9503b63ab87b480a7007c674852708e212cc019823b00a610dc277843d09d245c42e785d723ba255c4248c2d01da2f043da868f054207f40f682fc81f3114400f81b301e633a46d883e50a4e170423884b3072e014c019823b22d211cc59891df1ad602a4176849309ce080c23e801501f217442ec884923d218143b081250f6a07fc1728dfc81f3005406c938520a603e47cc87b503fe0b945cd896f16c6230c2ad822088e733a46d885270b8211c401984ef1c4245c2238c0330a4e1eba228c0f3003e1142226c6471cfd0f96079801f159503ce11d801f006e03cc1da8d008407014c2d3927c81e7007c11d81b30a4e00dc10183e51b62209c22684b30f3202c4598858308e611c4219845b2022255c34780f312120c02239c1b3003e08ec293803701622cc420f83e51b6211343b1932108e610cc80880f3001e4b6490e8b37148511ce9908a4306ae2cda238d0c317921a1a226c1b3003e08ec01b8fed07cb149c0a68149177e2cc2101c1b30a4e08ec00f805326de080c01b80f518be00348084203803e2b3a0d9c01f00a606cc22683e504061e2441185bf08e50f9622681b30476007c1f284730f1e128480288231c26255c2df85c10f8a14bc93c8dc908e21cb43d587a91bd611242e587d312de2d8c8e78a488b970c0c723915920c91706250878f00a6365c54385d7109203b46ec91d288e312843c780330e563434742904f0a5e4fe423845bf8942193c57489271c163b9c35b4473803e08ec0d98d771a0111c6a028c94889b06cc11d801f07ca0eb48028829006d0f9600f880b03650d8611487268483038c19e41b38366291a10fc77f252d06ce512844d07ca007c1b084b308e2014c239823b0a1606cc3e987cf0606087c2df8a431922327c36482b10066007c2598a411dd649dc69691fb04824234051899a8483014c12081ab109247a4896407b80f646aa10fc7d30606087c2df82b11dd635dc01b844b05f24a3c17d45bf8fa6119e18489da843f1f4c18193210ab6261445982a3043e00dc5cd83b52451087e10f8c91193e00dc4d583b50895087e01b8c9f076a112c4d641b388e2142c22683e5003e0d84259847312de25d44b681b316c624f45f082b11486156c2df803311ba176452289ef0482258431d90cd055a270c233821f0d9210ac1f588910e0621a22dfcb630a1608ec00f8a4513de258431d8037055a0ed4233882b08561d8c81a86a2843f16fc3e291fb0ba2173c07684931782087c01445bf9a5a2c24345424185620c648f991ab0f8a09021b0ca2508e20f9411d801f089a16fc3bf882b072e0ed401b8ae50b82176452289ef06c2270c1b283130fa637a44bc872d0e5e214452083bf0c8e491c1498d8f0d6917063bf85c108d2099c0e99277198a4e545b28e4c8b8308ec3bf801f10560ed401b8ae512ae156c4c28901171a32ac3e987cf00c60c0c2e08e4d0b8e483c57683131389171e32989648b832b944ab882b076a2eac94287c5133247722dfc6bf0f9e25bc5b186d70ab511362398a4886c320ac1da836113324e321f2c05308e608ec00f9297075a0ae43b188270f3e1dfc3c2803718be03d42df800d06b60f941c0844d02ee05f40c2844b15e644ec2d1932106060c643e9921d002a25d48ae893d0f4116fe07a83b106a909161228733194d11ee5658d7688e7007c9d0446f84a608d2225c2b1089511a60e688748897029c410442d9222302a1b0c653038e3eb2143ca1514fe2902133c647224109069c285d08477007c4d8423995e606a401441cf86c220f2067c63512a1007e310861f006e033c00f8dbd00a6077c32787910c42187c30d828b050e33d487a872b0dca45e200fc61b144a014c30d823b019e0904101801f1486073c3e787d30d8e1b2418485bf0896274a0e7c0530c0e186c06782410476080c0e78471148627bc285896f12ea25b411c8b63127a2f8420f842d08563b0c04b82670d921a4c4e1891105463582133c09709c611a427183b304821c04133880d1492143c86685d90e5a11bc00782bd05f63584180830303723f9c318869d1f7a1dd4155883f12a911c60298a14839f073c06744698a161f3c4b68be100723c1c0078bfb07d611ea11dc61b019e1e44310861f0c9e11a40ea823b0d6d073e3c8882f17f103de86689ea819f187c0298787019e077c6de88310dbe0a2c1408b5b0d7613242308c22819f186c51280cf0c36014c07b8203039e007c3038b13142a11c43e987cf08e61b242dfcc9f138614744d44473993e0c4c4d6851d138d11c64b7896d04722f845218ec3148a10ac5b1850b0c762444022846793de292428790cd0556439c2f2917a836725b45218a450c7606664ed8dd713dd03de523861b144a) (q (ReplayFast.packedGroup 6 0x1a3426583d9103200a2288cb6311fe14347f987ef0a7a093c08784b910aa2114010887311c2253c321870500e60b1c288864112211c16001803f21b9190e47f850d0a7a12e447d83f707da1cf42888073007e00f44888707237d144647f853d0972144432188368ba7000c01e91bf1e9e15c626e848e88030c7402b42758a0e009c150420f8046180a02bc05700b61b7c77a8e6718f2083c200857104e9073e1b181ce84eb181c5258a49142a143c4f7898512fe0d944808b3911821fd42d48275144a030c65c80631a220a1c3b190970562300c96b8d6505be097c8f487050ba625942e3800910e909d6480839d142a164434987bd0f8234445c4833704ea4cea3faca151c8228cc2c8850d0d2515c6200820f18f2399c77a90751c8216445248571142910061078a15080231e477a8e6700ae29245258a25184e36ac2b8c05b1482083c77a805720ea15c45198a450a1a35145d886928ae31b7c69f864f0ae24262200cc791492016c02b8e67041e100484b87f48ff344fc48547f58aca29045258a1527a20a1c8bf8cb913de23f448090751672234c5c18985146620542d987ef0ff212c462c44018aca016c63c820f0dbe3bd473380570b4229245258a15056245fc4f784010fea26144808be501863b0c0318097256225923fac05b14821b7c02b87ef1a8a1cb4522903f0c9e1ddc8388eaf182d100632981d322b62312107c7f5221a258c00b8ef50b1a1b7c3f18c791cce016c15892b321fe0734942809d1eca0e5c3e2864f0ca2083c04b9037029a10043d283b706b21aec1ae841f26f62efc72088528feb3bd42c686df18f2399c02b805b0fea39045258a49144a28cc289917f13de21b44858be516c623ec4c987f30b6a404c1ae80d9072e2e1a436c5130562259c80d8569012e107c5b98ca10756003c4b286510a4642e42aa83e88feb016c3fa865105622f523fac52112ce1a8c007405780b60c7415887f500ae259c8fe8bd510d921d635b86b503a63532436c31d00b61fd402b896723fa1b7c5e2858d12c6443473382b11c822894525886d22b6074c00785230f9521b6158831d22022dcc0e9800f012e2594031886910f62ce45f088110ade1d8c20f8e0090d3270c4d483111b21015e18e87f5221a258c00b86df178a163463c8e670562176402d92b321fe0734942809d182246241cb814d0c9e47f404b8057076e08d495d930306b21aec720835d083e214e4298a451cb626445b18c811481214e5179211162e15ba3fac31d18f2399c15886df178a176402d87950fea165484b886910a643fc942870500ae47f2434c7c50a5a49dc0e9925690a71e5483a82b1063a2f14a4980c505fa2dcc42981d502920eda429c79520ea0ac418e85d905fa2dcc0ea8d870ba11fd618e8c790f2a41d473382b10dbe2f142ec805b1aca4b5c38288530fea15dc30e8ee105f9214e2ec831d056231e43ca90751aca4b5c2e847f585620c747078d8722022dcc0e98c8b00163812382d2850ba217542bb84f10e291a8e15a932488af23e422b4693942a0a1c29e4547856620cc83c8383100a2a2c9fc811b1c7514be771801f056f151c3518a1082b728341fb8a5280b7016c36f831d1dd5016e32386df00b6002c2978bc5063a0ac487f82b710da099c837844107ae10fc0ea85a100321a1c01b815b17810ade15b805b0f32214a2a3c6a31b5914be15b805b0c8e1b7c4bd8f530816148c01486871aa2022c3ee85610a360ac416f42b78dbe386202dc6df1c3221a432386df001e0adc379897b10661f2c615805500b614bc5e080290d0e103c15b8bc5063a168416f87051d5e0e4a297c8690a8e20cc36f8647001e30ac15b87cb0a5e21a402f805b00aa1bcc34988750d661c143fa8c768e0b0ca484b900f0e091fd62fe864702be04a416a911f254a1682349c41f10661b7c323800f18560adc3e5852f0f2a21a44188e4100b601542848033088a2f1418e8b7308b60b7c1cb869306ba1cb45258815132626445f28b630ad21fd45174879806a0a8243ac6b71f5a4ae2434c647001e14ac68a48538eee191c36f8687186e1e0c3c08f8312f610142048037003200a45e2831d056248844298869119602c40a88b7290a7029c43a4547889a1e0432386df0d72455c429877f0ec634fc4bd8a4b178a0c7470c81d318f21e643438c370a8e10142048869003200a40adc0a702b621d604280cc8a8f0fac5248a25001e02ac7578b73281a264c4808547142a32e42ec936b22d5151e2a3855527dd21a667e84050b41214e65687991f0504fe7c3916306a9047e08f813f02b921262ec907e90530afc64e4821a68e00a240fc58d0a3e3d5c57b408d8a3e157c046804f00162bdca3e8584903702a49b0480b835a00a23d7c55f09061f1428f85250f4641bc7c9442783120b4a211c423084e29f23d0c7c90a52242416e4795a2d62922235c46b003119067d486410e79190e7b882a70e7a190c48847918a36497a3c7c6e721fd1d5e4c185408e5f31242534719877e0f0414a8b348e2b053c3144703908e239c2858ec30ad2341c0018430819f033c53144ff80522db46d444cd8a0a13fc3c084cc8c5f18cc65346298c52007c31746a38a1a142c51144ff887213fc23e44cd899a1ed2106c19d038a083234ec30f0552019416742c5972e42dc0c7874d16c618d46a28c811f42) (ReplayFast.packedGroup 6 0x27bc0ca880706ba352c59f82e6846f18c4990863514c635bc3bf823716a90b9e48c81950ce230fc1f58a0f140e15846b7877f16aa1f1411bce3f04e907b64068e41102a0c0c4c989911186276c52081ed14061b444e141ed917224c47bf9173031e065c22e82a50672280c51e83f507de036a067c9c913764d2c4df405380ba1d6c41980530f3a033c41282811aa60a82067c8331aa6033c02e875b00a62a2c20082a1050209f482e944e830f3bb44ee405390661f8c1908052824320940a8882280a70b9c41987e303fa017402981211ae2061c0f69051046e0c9e01b86290f0e2b7a11bc75b1b162034297874326420c0c545811b1546146c2ec872d17520ed456788250c0e1d8c3cd8237064e187e4ee861b13e10c9e4f780150a5e0c9c30d89e1136e27643628c431a5224b420f88391c21186e1528a6a864f275c48c89be846f4c8451b8a5713e6448c62188b483db20cc0908d710fc21f8c02e875b1b160c8c2d041879bda2b2a090c053019f01743a181fd26420b9c41987e10eb6362c55185d90e5a3964067859113b6048452082b71486270c7208ce1125a2c045f088d3116243cc15382a9144a15a42b58f9121aa04cc2da89a68243279c4e78a5514ba24cc67540cf95d6033c3e08a41148a28cc5018af91429033e0678a4113b6270c5018c5f1351033e99681e113e627a462289ea80a70b9c41987e300ba2a2c08d875b0e86146c30d8b8500ba1d0c3ad851b1516046c41987e30c36396417387e1024a04846c58aa303fa1d6430f85a100a601866b7877f16aa306401b81511049014e2d082b7036e3904313932d00a6018421a846108b61ee461192bb0d5a1acc11b815303da061c055c0ab001d01867d280cf1c461aec70087c519da0bbc03040cf8f364aec8f2815321520bbc35c4053872e0bac02987630f36033c20f91e521521ae2067c327019e28c2029c0530f71187e0fe87430e5a11b230dc2b906aa0eac1ac8fe105d64aec0c286b688db164452289db1386280c52091af13dd0c9e8c28b191d910b9e4198e18811f0c9c16f405d80ba20cc4018805024e1f8c3f0846d0052096c3dd89870b2e1184671801f011e1ae417387cb194249da02ec8331006201409387c50fc211b40148f8f04b61eec3d984ed130e165c855846119c6007c0478d3f25761e0c8fe8f3300b911b64198127004e17e426387cd0d1632b41c641fd90661bac3a9846d0fc6200c402812704b600a426584c71ace07f43e6446d8ea61bac41987bb0fc2200c4029311024e261c014846d04be359a2c0c61f0c361a2227cc5910dca10ec54084f90b0134260078037248e10146f74ad78dda2b5a680c40b0d1933f65438d0699eb18fc488816d0d3d33be3058e1c99d302147884999801a19349cc40a3814647ec4cc800e99c7200c74588048c37186c12c82a099af191c6844ccf85421ed2591c08506360b7a383c7071011124e591874920ee2c7457f8127092501fe03f800e88a31d7c2284c3398661f32658c4592619239e04b88e6993b13e43144c9590160b72643c6490e823a1a63fc6e7263131e6195910c818313d40a78036817f0c7c9694077801a194c92b403b817e030401d807698ef315c661498b93161fba636c2b306b1318e3e2872509e61ca2261c7c50a52149c392872b0986129262fd075142a28cc2868b4498af14ac294800e98630dd486b4c2787523faa601d243106617e483c4a85950a4a125abcb1721e11a2e83a8b530bf903162f981de81030204007404f9dd60ac46018b57211a03140278c3d218a47ec205868a96af191c61091f10d1114b62968b56981f08c47ec4bf98ee20e8c40945258a4a148c00787c5082235ca5eac4351797100c23c45818b0a21ec2c04b778d121a1c0d68b7684c309840d84b758dba2dd25d8c7c920bd1c4e32784c3238a1c4a5cdd2d10d7a2dec5d04b938b12160c21d85a696f705446ad4b758c8e47ca389c7130d692dc62b185610a3e16925a5c7770c9e1d143da84bd0e4503a607485d4968317745104b358bba3182598c1cd0dc62c4e3278f58961326944df89ff14222d145134af78c9e38a2572c6230c4a10ec0e8803695c70c6c7484ad592da2ce44b788fb21652b168098b1720352afe57f867b1a592af61d983b518ae00da556c0131d4a02a4667814522c91fd623487f5039a29bc577814d05fa11044ab4aab8d9a1f3a549d20927052a1e408827b102929fe3058eb094d714bc45888b514170b0c1af82cb14164f749994a3d9382257451a4a0b96ea285a4d8cd8b0a9a49424cdc10102be04a24ccd0c70d0d265e1598383249e423a4c1d25707c21ae24b4c5e50e6a1fba4b3c01107fd258e01381ae92ab063c28c8910929f18c44884947923612ec42a85e9049a435a493c5130c16392c2b483cf091d24161848f2691f30e0c84148bd90263a347f1404d854a144c06f809900ca3d8c02688bc91df0a945b848e7a036182c4cb48e1898a009c3e648cb8ea62a5244ec0230452478a449c32700ad132615891f282b7056c0c58a3c84eb132413a825c90f715fc0a78c8690eb01b429f486da0fa2042429c3972395050e19482b119de3a440a1900e9033005424147f594de11040e686dd0c8e3eb4234911b001e0aec6cf91bd18511c1e26582e327f2155c2ff4705a4661572321c3211bf1190628d81270caa))) (q (ReplayFast.packedGroup 6 0xaf43e48bfd18ad0af619185951d4a29c4221854702a20af43e383908a8f263c2a342bd8b2a29c42218ea502a20e4457782bb057a2e6a2a3d2d10afe367a27cc521241215642ae92fb081a180226bc0890281130e2cb8be888f7290c236c9251495114e512946713b60b1449c432b9b72324c303841f24e1029e44980a718f209662298597002e16343738258836b4aec35d40bf8a061202053c1df036a0cac4af81b50656077c373801f09ae02fc23680a717560edc3e38da088db1b9c01a81cb23821aec3288c7f088902fe0da81df003e135c3c192bb014f0cac373801f039a0adc05380bf150a361c5e1445d89f22e8a0dac1df08ba11b429386e706421b548fb80171eca06d461a4259864207347b28c3500ee06d612c81b488db013422e801f09ae2904524855b130a291431a8a15144a142c5c288b288bb224c0ef445386423f7a1fbc4411c010fbe091825f05b60e32185d23f1b161d7c83d42e785ce1cfc17380190b2a147c295832310350ba68b590cf18990b9e28f8527009a1e544ed89a9142a28cc5248c4d00de433a15bc7c90f8a1e3a11bce890bbe2a9c43e422d845a466c4ce422d860e0c444db41fd8c462b220f6c06f0a7e241c45f8c4a8383315c11684c2824346842218ca280c3071c58a405d891248f2029c64f207a1e2469e81510c52389c27a8ca2809b0174419804d00a62e7c2c68a1480a70484419804d19ca017403080530dee1b7c37c81fd07de163428f87e505d20232099c1e11371048602e8120809b0174026812183da2852026c9ef00ba2854030823700a61b7c37c81fd056e013451a89c1146e23bc4ec404d82660adc4198e6900c2014c36f86f90d7e07f42368121149a271c4d6949913be00440ca830b117622fc1af82a5109a1f0c026921b227a18e410b8295038104860fe80530df21b7c0308133056e11b441986bf05ce04841938acb0c0e315446b8a410c66276c15288d4824310a409083b50ec61de456793210c0e34a2173c0530df2078415bc83324c907762148d2718a904ce02e806100a61bdc36f86f903fa20cc4fe926508b901760998053106635bc23d813310660fdc0ee82e71ae214cc03080530dee1b7c37c86bf03fa181c2d08b9f056e01721fbc1dd05ce04cc6b8853300c2014c37b86df0df21afc0fe88330a8e15cc02e8221075a181c412876314ed0776099883307ee0b9c0998d710a66018402986df0df207f441984530ae607742364573846e014c36f81fd106618c49908e630e861de4749872283bb35bc35f85730852186c3b188230c0e25440ee89dd054a27c230dc6bf1a56181c23dc47b200515ce4ef8a4d138e27cc1828cd288a704cc299883317b6496c1948d71046e014c37c82b11ade20041508ce3098e1edc3c283271af2112a1fbc22106460ae41d682fb029e4a2a173c0530dee280a099c0530dee280c11b8a330a6604cc02986df0df207f4419845305ce0c745cf82b1226a4b345ca817b02ea2c142b987ca85cf114c09982e700c208dc02986df0df21afc419861b1c820fda30dc5331462273c52e89b5205a18cc18e88e9226a2e5c603445380a61b7c419813317ee0b9c03082370d7e390452583f7948628943198429154a29fc2ec907714890b9e0fe8a40826707f4520883302663394030823700a61b7c37c83f705ce27044ec8b45134d0fde4ef89c7168a26b2173c0530df2270c0308833026633944ed83f7168a06544778b79133e24d483c8b490bb235a2099c061046e014c36f86f903fa0b9c0998a4a85cf28d451189c1146e27641fb819516f224b472090a48267014c36f8061046e1bdc37c81fd10660b9c83c8e410bb229041fb853d11fa240c5f08ab50d16114c5528133016a364a229ca2919be275a099c3f70a7a23f44698f4f17c22ce4212901b1df204cc67e42e780a61b7c03086f90d7e07f4236860b265a07744ef861f138d0ade51c853318aa242c45b81dd13ba27c44d582a5060e282a0eecc55121e24f4476890b172e10a41fb86330c362eb42298afd03ba0b9a030c0530dbe08dc35681fd0df20adc284883319ca1acc030831d056244d4966935117291ace11b86ad10660adc67286b300a61bdc3dd81fd0f721be43ce87c10f7a1afc185819510722bf459f8cd890731ab450a47bb940214344fe47b9946a143450b479d938214344de46b3934614344d346ad8d5a1634284883303fa014c36f86f71cd22e7c04681ed0fca0ba640f82e918721f2c6c490a28d5b08dc512851314651a2e4dd89bf18aa271a30fcb6113e5186e319922e88db289c4f689d7137e23bc514445d940a274c4f489bb11de281a1f7ca1713d626f450c88ef13a908de02986df106633740ef41ed9066300c61c406193b214344ea405d9612275a029c83300a641e492d8b5300ba2034a27405d96a620cc029925b0fc601743f082370b3a16440f6830320f21d6c3a1872d03fa0fbc6b782a100c24c8430f89ef13b6270c48c8a4287df279c52a8a6313f618d430d4187830e18d402589f4846f07b441987e116a60174029925b20f21d0c39681fd1cb208da173c9b9054a26da11bc46d0b4107b641987e10fc62d4c02e8053100e0d7492d90790e861cb40fe8cdd0b1a165c11b947103d908de5a9883300a61f8c02e88070fc2165c1818cc90e861cb40fe8a41046e270c92d89db20f2) (q (ReplayFast.packedGroup 6 0x9c26787cc95cb2af419080eb1b412b2656491ac95c72af495947f98ff23b4a564c59725d21044310817518412ae619187a0956b50bc16f49d58a3e16346af89d50abd2ab65728d02954f1944329942e8eaf107c6e64329972e23fc3ab866e81af0ca406b4aa3857243642908d3b1de24f5c9c5815d0baa3e7401b93c31a612a4e36c8e7c950b1ddc3924a8191862d8c1b288a50b5e0cf253fca7f012a17442ea84f1006d29fe07a8ab886f70dec6e98f7a94ef1b244b08ca8917b0c1414a839f0eda22f2535c8d510c23f547a84a399e3a04fa000c07500024c3a51bc6f7178928d67eb918f0f69288e15891469417362c1c48a0a8f2319343c84a0b8bf6362c5b681ad14160b8c3e38d012521282e6c581ad0bf62db42ab8a228e0f0c2c1598a0b1b1617c43fd81ad0e0e0b8c511c68d23aa1e42505c753223128060f0907513dd27ee2c88be893cf017c64c49d9851e5002373c6e71755214e32782b91a7640fc3109089046235049638037260e367a424c651015d200615881bb12722644646885320411b463c28ef28267004409942e7972e2d8c33587ef07d62122099c9391001034e3688f7c819f166c1918e69221a1f9c95a88310df2006406b89db0b360c8c3f386bf12b62a0c4c28cd5019e293c5268a55269a324c1738ce6819f2a0c4c28cd50b360c8c3f386bf1efa271c09989cf01a6033a4ebc5130c1a026c2b544d7864a135a219c4331795275626590a28d3f1a7c13c869a90ff0e8443f49d386363e6a4e0c58d06460c7404649b78a1a2ee24cec7371b7240847b68c929337178c6e84997a59635b235ecca3015e0bdc32886bc931f1b8c0e686ba85e31f1c178496983aa3e34797495f8fa62cec82c4951a57635d2232d0750a4240420e8c1cd242a03ac3708da1250a053401b92bb050202740e884650f6913b63d984ed0f2d24d62c6926c926720c40f049258bba14423f2c8310fc9246630a90ec81af02242cd80d70281243e37085030f612426484814700112426a3b814700151dbe5e3876f1fd1241e8ad82f891d31f3c5b28d5491ab18441d08814917f0dd47f948bb80de0ba2029cba700a506fe32781be91270c7415882f9160a05348db4839829a0242419ce0d285d20b62cd889a903f05d40d7481b8dca149c22e4801a5fe0ffa0a1c59502851f0e057881e8f7736e44c98be519aa15bc5f98b908f7313248d58eeb0f23192ca17456d81aa1e4483b43ff8852144c474890b0ada2c4404d83fe8f43166c3f34139831e04e47b8479d9f424422272c4e504de21822e9d29105c500b628685b50b66174c070802d091d1e3e71881a50c411e3603193de8f131f4c4b78b630bca3a0c2b94783a1ce25a442a8c591faa204a3afcfd1278e215a3a5c3a11b29144647f85111fe11cfe18686cf1b3a19bc98d8ea3049e41a22c9c31f0b262ab238cc2a900d20b3a09cc7bd0f8204e236ac6510ca630f233fc58b2391039605580e527bd18ae31087ca8bb70c4438c42bd9d82366a0a1c2bd028508de03682368b0f255c97543678efa0d9a295c95724451356348867e887b2e14625438fa522322a141c3071861070e3c481c282cb0a0c0b2435185763022170c0f11e5908261588b22840f1ddc57b41ed98ae20b20ccc3511e69057615c8c2682030ac457140fb8f123342075d2db12ad003e075800e81cb039400740f181e2003a057c0af001d01e603c800e80fb01f4007405f80be003a02cc059001d015602a800e80a3014400740398072003a005c00b01f5002600480fa816700240804091801202ca03dc09100f618943118ba102b901ee048807b0f1a05764c791fb1a5903464e68b0d141901ee03d8f6f05620244019803501a210dc8a292bd1a1236040d581d681a300d4019807b1ede0ac406880af218a003c0d5843d03ae4a6c22640d180f600cc7b782b10122160c957908d1dbe169a03dc2b101222b8c0549139076a0ecc94c8d6d255e18ac0eb807b001d02463e287c90a3e14ac62b852903da0bf417d84e312120eb48d08d6d01222ec43d08093071e2b2c9264093886e164c2c3409198ae1f240f682fd02fa0bec8d0809105c20ed4295801f075a04040e281d30a3e1424104809302ba066406680d10b2600620ccca45148e08b410387d30c7606644b642e18e96318a048c7c903da0bec1da852b003e0eb417e8c5709c635b48d085291212147c3e2802505c20b741c784370b0e164c048899b159617f21c7caf1082a1a343d381fc85c31f240f682fd18ae138c6b682fb23420eb429585291212048c1708acb071d08266fd82e683db315c29587c9003e02c40f683ad227605f4900817e83db315c28f80a91ede27bc05880a920ce07b426a882a83db147c8d089a9142a276c28482a5003e07b45658794840f277c52c8a19135a49847a589f2833f067c10382090dea005a1f9c50d0bb60fcc68c46b3806a00c43148b0a8d5b3cd45e9468b985646c230fd305143106fe66681be8c37391c78a8de88c031484251840b152516f62858bf10fa515fe2858b828ae7142c68b87d2884f2024347835d084d020e0928d8b0be2020c12989968a8f1f1c17e81812119050e054832300324b340a1936088d702249bb40d38a3e02a419182b914e2034c2358bec81ab201c2fd8c5c81a70bec06a80d30b7a021c0ae439197760b2a15ec3230152) (ReplayFast.packedGroup 6 0x6a46c545d38c9a192c58c42818dc2308c1408b6a8b9b0ac40e692b306324ac48ad86d505bd16be52d861f24e915be118822901e2039c24c80288a6f00cc5774327904e208c1d88785064d13f62f28e5088e31be45af44558b1610442928d5088a31f1462b81750d11103e3e289828747282c2b0841308163e3c2e9436b8f22158219ec001169d0cde0078028861f0c6437a87b8860f073495992b10dc62af489c8bff00ee19447b343058dde1ee2168d131033a1882027c31d009e2f1213ec4030ab1090636d8e6515921e64475421d8e821e8210ccee9043211443a48687265e103c25f93bb1b16468a10cc5cd09f905c639287b308e209f4150413580020c3465440e38c9e3eba03ac0750bc6178442e40758fe61fbc1bc873910b901069f083df0f320f5c35440018b02292c5b1912906d61fcc25d8001049a230c152839d08aa2f3c0b3810910ba211442a894d123e01044888e5f0df9010612686610e121cf2003d4770b11000645b82a506d60b446a588c316c644a43f984bb0222000432d800700822114835888910e601d418789110e120cdc19e8135007a087407140758b02026c5338b6306d61fcc89484bb116e0a9416880010cb60444020906b10aa001c3968d4b0606230c1ce830508aa2f3c72a89cb043200f452c914f0dde20dc0e887f50c8e0f1c92b4041916e319c15288c316c63c7c2c0809b073a299a003c001116e0a941b582d116c61fcc08891291a96026c461832f0a1214dc0208007047a1cdc1218f1f067a04d42d780e3110e21c403a830f14be287451d86490c024f82003c0410a6e044425d884510e605c2000c8b7054a0dac1688b630fe604446a580010a6e01040038171860e01d2003cb6306d61fcc89484bb0b02230c152886f10e6220c4228f7304863c7c52a833d074a16bc0714001916e0a941b582d116c61fcc08891290976352c04d891100020c3c0328a511f522632000c2a512222d8c894895b0e0222dc1b582d10fe6044425d8d4b0b02026c46182c30002294452a906b04863c7c7238b31067a293401e863f0c7a210c003888910e622ac0b8821d9fe601d2000cb6306d61fcc08891290976230c1528f731ee2211442e888910e622ac000821d0bba2d8c6aa836b0fe644a446182a50a6e01a448880e3026a15ba0b8c3a3074a05c4120456f88aa2f3c2b781709253192454b4921882214942b0458196c60dac3f98581148244a425d872d116e0a943fb85e312422c0c0c4824d10b241ac75a8a4312c22a0410c85189243026c1848a468fef007c5194581803e28cc04d8b6306d644a43f98f730976291c2f18859116e0dac152830918ce41a44aa409b81361eec2c088c316c60dac89487f30e5a256c2ec883124c62fac3bc8825072e054422a82130e4e4524278907f064d1eee3dd8b630fd61e54626409b8136292a2c0c5810f77026c5a945818136292c3dd88b716c60dac15282c3065e1bac41893db0fc639641818b030312321c21e8a33138629144d4858d23fe31ac51285130b021cb43fb85e11d423bea2c0c94f0b011eee375809b1a8e292a321c4290f7515be01580e28137230c5b182a515060e74626872d08aa2f3c10986430cb6256c49087a1013628640ef8633173e284a04dc2a516c63134541872d11860e7422a82130c86196c4ad8921179e042425d8f1f013616a4785409b96c63134541872d11860e7422a82130c86196c4ad87a1179e026c32d88b7054a0b0c1978a3d1746448a04dc09b0df224d204dc6f9054a2d8c6268a830e5a230c1ce84550426190c32d895b0f422f3c08484bb1e3e20347208a251c3a264c5f28cd5157249bc5218a0308521b0c87886330d3e15bc69a89a70136215a490cb6306d614cc7f98a3303be1e863278a848c872d8c62688c3073a2f3c0848a8309761cb41528f1f116e0dac3f5864316060b3442e8189129a1cf4380895b1d6a1e84299853703be395430f47a196c62a0c15288c3073a3c7c62684bb179e042442e894d0e7a1154384802112421bf65b18c4d11860e745e78109150612ec15289110b5e17a2321cb6315061cb462682c306060c144948643137a08b44e2859b1a6d190e5b18c4d15061cb449483070606230c1ce8bcf021212ec22a82a51e3e0dac3f586f90c862fb437e87a1142e1e5451f81de8c8721744d189ab0c86253442a8f030e7a08647a48709191222ca494c30706061fac2998bbb13521e5452081df12521fd451fca6f08d22a4c1eb8a3e97770c144e14ba78b362ef25d1c633173f16bc4884b9b8bc6452a5cacc571db92de6201889b0abd2d86190805b0f72077a5a9c01f14952d261b2914a968b0c544da4b3fa4ee4e4c56c85d496771f248698c5695434a443e544db81162db2217c42f09b613842d948038c720aac45840d5900648e406a48039542200a591c84510b2222441f83cb1f9d03a693b8127024603a425193de879b52841e682fa963301f42af4b15801a195c57b499d8e6a2672425c25f024600a23b8d0f30ee20e7c4254b0b8e72311c34147afa09e00d482a440f8c923ba43a4932f0d0e41542078405006a413c57b413f85721ebc2418f1d0a0604fc0ae92c49613148c2ae8559010e2a249204afd8c9e418257cc06314452bc669d82b91c1218841188af718c62bc257bc7250e5213cc2524af19be22bbe9638352899f)))) (q (q (ReplayFast.packedGroup 6 0x40844c88001204e02fe4ed8b611481011e00f8a4b0266181c83a80e90a42078c52282b91a76011c3cf92bb157202fc0698cb3064230740c082fb09e60e5c2eb85cf266e4e2c2ec897f0c96351452040d38c0e04cc83a81e3008e1e7c55c80bf01d24aec2908d3b138600542a387dd063a276c1ff80d2817f41d429080e9206e46dc2eb84f308c9011e83a85211a7604cc0f180e9052a02fc3ec87db0f4e011c36f86eb0abe151c0678952817f04cc83a81e3052a270c2908607157200541e887dd063a276c06984f900462de41ff9205017e4e2c80843ff948611fc520895b2691034e4ed89c301a629121e8d0751572007c52581e3052a148469d87e707a2060441c43d18572148430383d1177e30ec2eb93290bb213042a983e71f0e4f7c1bf839705ee276c35d8c4d266e25fa1e8c2b9206e4e2c328908c852b41d42908d3b05722914074801f1496181c37c8321224a49bc60e8017052a40dc659928505f606041cb8343069e4e2c99b898d1a4225fc8c88a40852b14842eb932909ce32920f1c52101d2181c1e892270ace1d1c114934103331c9c9c584a102ba00da099c6070266078c5228beb1c820a544f790750fc2165c0cc429583c62914099860717d638649e941e39aa6270c38081331c3210f43f0859713b6078c069ca03052a034a1ccc64b27164ce214ac01f1496280c29089c30c0e28940f089ef05721f2c08286470c96290c365938b08524ca47e68f1681a729044ad80d283c704cc70c86071c82088478a89ef146610f46a98e69045a026c1528a250c1a18240f18d4b072222d445c85ad0bc623044c28339219a0e64430873483c71f842cb8a03138639a44d48011144a23345198e411c3208b43f18195148240341cb91a105d60efc3c2829503c6099c1ff8a42887b04cc70c8d530c0e114c720916b04424e544c288b91cb210f2229c01f140104ce35f860702661b7c37b86eb064e290c52086330c0e390452590750a660664522847b08a60c74400419981d214841e88567244e1d1c114934103321c9ca04919327a904ce30381331c821b7c259413393de1b7c521801f14660d9451286bf0c0e2fac37b86f90dd6291450189c31482320426a8b63050e04cc06789a89053280c5be8a428a9b2e7c03187c50a9a1a34404818906ba09c613887d081ff17e46c585f1248603fc41445d38822344c3e285d2962b17e46c585f1044e2c52186c30d032a2d347af4c398f8a1572241c6fb0905071e0e38b128907141424141798df605e2618c31f1ece0bf2615c39d2139135e009832519d2135a21cc85d115d02fe21c80be984f0ddc8838de8984717642b942818dc21dfc140825c8da320c4197814f0da1301e08c815c83db165c15c8e090a3e038c2958ef1086e07b4057862d00620eac6034c198a3e163483f8d510c053026205840f27c12e06491918291433a3c53d46d193de2e043688822829f0eb46ff88a1029e301e0a5916098071d04377872309ce1ec25fec035006218a2468c067208d0496092838b05bd21ee4688d03163e1b843c0887a90730aec41c4bf392ae02bc8464a378b2e28da23fc41108fe120c27490c11f26472213ac83115be09d4275825c97e30acc118862a95ff2bfc2474bed97da102c4e04bed8a3e270464187c297d317e46c587ff2315180637a85fb16da18025f3c08b17c72a2c4044bd78c4215824d8c9b10c412f3e28f8d2c979700d43c28cce841f009c1074bc783563f224e9c2b113a52f0ea17855c8e57193c3954bbb8112331418d929f0c411cae3c5872a9747110c0da4b9f8ac6157c6c591d50c412d4e0448325240e411238dc6510e352cfe3e482d095ff23cc53d440f8c42147c0e9840e95db110474048798f9a261c43c850680ef01dc3104a3f882628fa234c76308d11b2e50186cb148501de0e3807685df255c17793de9593107c22647b986321ee2182c31906092a5e1f7868c9527300495d9187006d2a163768efe950316642b14a7f8cae1ca2537d38b167d299e325864d277d28ee15c8a3b006d1aa60d583190d52421a51fc7550d1d19e627587b484c7148463a8bbf24e103a651f80e90a4219e425186551cf2482411493e304c63eaa51fc0e9001a03d451ec031057228ee1d58940942731440a84937a43a347a0a8c95b0fdd03a607a80e926523cd41d58f8681e7299c52a893714b903a60798f350a4205440a78db701d239e2079c5211e6a00cc07981511b6e39e4253802501ea0d6c170817d1bba148407a92fb0ac2053c0a88a1305ae0bfa509c52101ea4bec2ac8561029e054489b80cb05fd27165328c8114a103a607a83551f0e126c56d80e90051269e08286ad05c12636325864d2811262e118927a815b02b49ef47358e6e1cd442a49838a4229fa4aad03b21ce21524a7c51112151fe66e38a188d2b2f9c30585dd20b220546dc8a8711aa211c47a869517c63b4c3fc890b10db0fc443646958c66182c2ee869508562c2c247898b0b661cec46c898918b125363658bd6926b2bb472989c491d7272c5288a59262e297a059c149016520e617e883905f102465829101076a0242413d1a105f111e637d84788feb194432980ac8f434a24014474981162a2a384ca831662256a37ec82510464dcc6b64351863e0d42354c7551bc119863258d2c8c7b162c79d461f83562bfc34746019dfe) (q (ReplayFast.packedGroup 6 0x34e436d8c210de6207c6cc89230f92191c5db872d0fb61d4c1208c130f36158c28d81e115de27dc30d89f88f37166419645498a4a104469c86db18421bcc40f91ad0c8e2edc2a4841117821e6c04388188fb71b6c3238907082234e436d8c21039a074c40f87d98c4233123ddc2f722b51bce2088621034a3082373c6210ab21574206808100511af63108bc2874f00bc1d3421592220ab410a4059a28220ac392834b0a3e1c94391912f0306427c20580590b11115e3198bad0d3e21021c8cc4d176a0dd41c88f4305a61f0415385b50b6633cc08384df08ad1a561588aa88ba716642e946938b922b2a1d7c3b1075e00dc3c28743159613c43938341100918fe94190db060118be0fe8d5c8b8f2d543bf8b6b131e13d48d045bf8c8e08743bb8a348b430c5c75e459594ce4bca2c9c9ad0a86281a0d7c64d0f8e248c0d7898d041d109e2b08063084d16460428a6715e5150e2c9835118ad145636090bf1fde18ba22ec58b1df9077e0ef911d019d115e626897f11a620541d08a8706ea167443288850a3216d40348456864f28e42ae83270abd115e7ed82a901c10cae0d48efe864f132c301811b15750ba61618bbd03c1066649c89910655031615c80e90a42159c9138aa31c1203140cc9208847f08fc42a4275962e37320aac1550742325a0f3c375130a264c62687f10366178c39a41b391aa3d6c430416f8c1618cc5808be111a6145487990ef21aa16cc2158afe82c331240d9414f8ca619449df85c682871c948c787b68243234c7a740c38242110c62b86bd0b1101a601e810701c1016e62b8bd2809f013c29986f700b6164466d927300d211740ef881b08763de2034c04f00b6164437b8bbd1386336c18e89db06462b0c4d492730fc214cc519916b0a1a22fc4c289011172150c14183eb031206547ca8a410f521a3a02dc069149620c4299805b03be28cc512804f0dee41443f189a9063a053c4ed8b850b7d01a602786f7064e203402d8a4300d211b4512853303be45ac51993d1014e26a48bf88bb13de276c159831d01861a54809938f14820e5c32487410de63f9c88040c3932626445f28bb90d2e3b4a034c05b0a66077c0279369135214cc8b58a33014e289445d8cf320b2276c1ae899312022be4061405b809e1bdc02d8a4b10622d6c034846115ca0a02034c8310efe399c59082eb1049016e02d8a330a664f440538a250802276c45d806880b714cc053801f20ea292c20089ef02de276a027c533009e276c0a189a91586058452581e720ea016a0f3c53305d228ca0b0c533003e05820a1c1e710622c9c29981e70286007c8b58831140629043738a430dbe396211bc6df04e9050e41885950fd2050a0f3c0b50a66292c0f38595177a050a0f3c04f13b614cc51280a727a201a483a89ef02df1eec72b406986ea14cc519916b05d23c3c4928cf300d20e841cf890b1dde341c80d4161917628ca02dc16f13dd013e11b805b046e323c11b853303be28cc375850d22d6290c5018a4b02c226a418e804f11fe2d8c47d8bb921c63fc429e87ef21ce1fcc452863f00ce093c591404f863a0ac429981df1466115c4d48a431332280c43e88a313223d6c46a81e71386423404b88690022019c188804e83cf0c7415886f303563b448628c0d1025013e18e8a4303b21b2c0278bf303120f1c74e81e688af16845e241618a66077c8b58a33016a459c4a78160846f0b0c299840103be290c519916b046e292c5208a030d8618cc585850d0a660a1c3498c451a923d1c47e89010e7605a459c89851eb623548738955112a1dc4430423794062904373850d0d8614cc14388311dbe270c5fb89a90d2600441888c45120608dc39c873b11da008422b46e7944a029c5524161814e342a08ec11d02c1121e0268a48842b250c458870b0e1a0aac2458487042a2a3a33ac90b17ca23fc4c98cb910da14fa304c0f106a9167646a8a8714f515d60e2898a8a5b287c3ca8d688333376411481988a53224c1c744d58b2e36d2259c67b0f951176378852703be191c22e4475a3564232193c59d21c1053e0a7832688cb05d40eb4453875a38da13ac77f24a62ff413a443d90621b7c3bf8b5b07fe2b7c0fe86250aea25421ffc83116d50f6601883b112810f46325852921310e6632583d90d0d0ad615a90d2856f1d5473842958f8e0e620f1c8a914f5034e23a8562814f010409988311c81026e08c8908808f01a45484041803e292c02389ef0082029c522809b003e078405fc1df0a423302053c0411386007c525804713de0e741b280a703be290c31d87652042264c4c88cd516c6000464089db14820c744958a03129a2892053c041003e292c02389ef0137100402589da8083007c525804713de0e7409986f90136077c15b8b31039a029c06991c100821ae204dc32102661fac00f86f91496011c4f7839d06ca181c290912524de005c04e80bf1de2078c3e386490caa507c04d89db1822307ca1783932095026e37c9125002e27bc00f8a4b0586026c33a89910e8e0a7c40982110ec6413c65291930e4d078e77889ef003e292c30387cb27c20ac429684a313b6036471287631d6502fe37c912524de005c290801f1496291406981e3148640844c88b630002320405f41e386421be461a87a50dcd034e52280d31486191c05340d38df2007c52586070eca) (ReplayFast.packedGroup 6 0x2d7c00b804103da4a1499b897f041e17649048a25113e0a7c80382111a8a06a415d8a04841f077c1cb8aa524de0c8403586f916be007c52582b901d2307455c801703da4a1499b892d0a421f2c6598181009a292402084d30c6216a42998f9d01de4e2c1a1864b105a256c8968189041e08b451382bb949a190c527422d8cda1b0c521420f97de2814504841b15ea19c20f6c2f7206e46949d841df97be0c84035804d14920ae455285210f9603a466583c505f625049c583e3280e077c81b4199824e0e52035c3ff00d505560be809b02fd01ae0358486827f29145218a250c76519a047c6570575023628f82b91c12159c057406b82aa292c0358aa5011a023c2c68bbd01574c844ad8a41148a290c4e186c50331023e4ad808f1326264466a8b6308f620a451b894a811f029c525847b102102360aa806b0fd62a9415c8e09011e08b4578865703da37c4046840d164a13143e18627089202ac1a98355045e51dc9c040ab87560ea4107408d83da2a9404787eb045a2bc432b87c505723824035813f01562c642ac8327011a131c26083ab0752189c224820e81571fac047813f03da37c4552822d15e2195c3e282b91c120554035858d0b36189c22480170156158478e8a3902ba0d641d580370e421c7428040ab954a166c2c680270572382426384c10aa602ac9ef836106421f7c3ee87cc86c30ae484682fb1aa61be487b834f0f4a1c9a055d03701560574107d227268507b6552808f0fd608b457886570f8a0ae47048a4b00d628cc0f68361027e35f4107859b002e0e442b086030236049c9ef83550903025c1cb8ac514490e4655282b91c12020461e8029211a08a414f86f90a360842107caa51afa0ae470483210fbe1f744c3887904b6083c114835900a2158209fcaa50986165c37b832324e604fc3f04361954a023c3f5822d15e21f1415c8e0902aa105c9f284c324de165c55c9273064e0eac1d49227006e140c24087b5238a0d8415041ed954a0ae4704806b0fd607b43e18c18845b05540478aa5057238243f5872d0e8a37644a5897f167208b40f6905b183108b655282b91c12292c053938f102a18ac00783970e2e0d6a047c155154a0c74261808f045a1d1484285ca811f2a9415c8e0900d61f1432b8833250227540478627089242141c880ab183a489c24a85018a0213ea1c8c2b916e60bae1a193de845b2a9415c87cb17e2318c96387db16e505563f58aa5057205543a0864915e218ac0d28c8682ab1fac525806b14662a943758ab905d611ec5228a03148605542c680a7144a2d5c6dc4155948618ec52589a914062f145de822d13b6270c1ba88bd0d9605540f388b919aa47fc627888485d71bac208892b0b2e49cc23f8ec70a0a3062035c06b154a090436c840f04b3191c69d406b954a0ae436f806b1626193c0e9862a80d728cc52586d108021fac4a5897f11a62ce44c288b912622a9436f8ab904b208b419782eb014e20444ed8a41138626a45128a4506ea06547b1851320261dac31a876d072219c4035859d1c9617841e58e8e85d72a9436f8ab90572147c2c683270dbe2a945af83ab07520bac5d1803690a7276c5208f7d13850b9e15c8aa883330b9c0cc46d1954a1cb4429895a87ff0eb41ff86d084eb09d48094adf8caa2fca552c04d15492aee7ad859c954b2924551c04f142920b600685230c560f742ac882d0ac11f9e3c883a28e0b1f9c3824a918f3e2c72279c7290e4a13cc5774a6786123eca342ccf11eed0e8e2b083a308261a148d14a359c6e0acc6d387410dce1c8c19b8b869403195c7c545179f220aa428b43c98d8218cc18492170a2a065c154880f217a20ec1e48bae931b0764364832d1a46323204fc37318e247fc04f498b857234ec55486530ca20b8405792af0601255605482ef18ae367c9648ca285df02a415c8ea50b1211049648e910602367c06582ef01e24eca410c2b11f1e0824410495386360ac47c78209192919f60e9896518ae2da49df42058f2219f4102436b8f8a282c209836a88eb19343238a671ece0c6c23a494f82024684054862301250f461e894768cc71ef43318bfa929b0acc18d83ad04122ea448482fa928750bc32a8d2c927302249ce464590120d7432249038c963402466c0d50ff6233247ec809119b2f341148d8a875f1de441783af10492306154883e84fb166413e40078cae195439084f109de001c63648bf8bb215643ca48bb98ae08c463148b59eee4a5c1178d6c81ff17ec07f48a3a0061a22004c11900110f660a583d8912720bc5b5488588461a6a43ec865055a20fa436d24b0f05207e65583710a8212dc1f88855107e0aa475f481b81621622373d08508261a340d282db17ad1b763238d3b0dba103a13ec62104fa1b9a195c6f50655206603e942f065920067fb88408fd30c6c5bf93631fe91f9e584807c8fb70ae4577809b81360d6a3cdc1591715145e28b89108adf42b457b4337845e08a42b78037092a470c19b46f38e7220f236dc6330ede1d7a26bc59909ae2d4a2cac6f5035616542644591835616448d5463f81360d4a30dc3ad05721e1464e8715029618fa2a4c7d312da2e0c3c4885685770afc93f42418c8e0aec12080eb0f95146e78e884b06b10d163038e4124120d1215dc6db0c8e104428d82b105763a6a28dc6470f9609062a485250822))) (q (q (ReplayFast.packedGroup 6 0x160c94b858908b61e145e4409b875a0ae400f81e301360d4a0f1c1e3075a0ae400f822d05124a5c5fe80af0af6192c69d422d928208d4011890883c70eb415c801f041e08ac0f1420fa60e00220f1c21303c507b65d493630569078e0f1929703da02c494341ed9492078c94b82b9003e0eb40aa913b0606034c3e9896f12da2d8c4a28be1144a1d8c04b801f1466392452281ed0b561c4431d877f148507b63f9835d17521e140a3803683c7010415c801f075a055489d8303012e181c6b68a47003e28cc3e9896d17c23924512400986a600241ad41df9e6a18220eec0410ec6299417d83010606440a0dfc725066e1c8a03cc07927bd06be11783a92011053e3bf898e826714f429f806d1f3d042678984cb127244c4464908523d503ae0e680eb0c8e241a06bd42501a61f4c18490ca81a7010452340bf8d8e0bec18083030372360a055c51f1a760ae405393df271603c401b83a9060207543168fbf0b05029e15c8181258e0c02048c3830e0d015e4f0895d1391013e67a8456809b1f1c0a7404180ae035c02089ef009a29240278a15012206bc931843d0155024602b831d009a29240278a15014e02444c980bf24c6035c11b8132817f010455889ee81230134524804f142a01044f7836500ae034c06b89c3062222e418e8b8513b625741668b031482018c0c486eb111e02443238c0918410246524804f142a034c06b89c3062222e402089ef00ae0c744ed8b03031225745208b8506ca0b34031888f0002264405381331561015e06b804113de015c0488a4b017e28940268a4903c2013c0538401142a290c70e84c31326243450140bf81ae02fc4fd80aa817f013436f8a4916be2a8a048caa5012220c45ae40919cce2a94048892b191e04ca048ca2514862a9402089ef00ae034c06b89c3016a2904362863311de276c0268a49014e02440dc87e50b2e07745014091960a02442944057809a29240278a1500ae007c51988310a262d745124057809a29240278a1500ae290c06b89c3008227bc52581e109860e7450186cb01562894289842914663c5c05f8a4480af035c02089ef00ae399c0f040d7809a0c8406b8a49009e11c450a40d7808227bc02686f91492013c0538a1506421f8c06b8831060a292c4ed8e1d0002264206bca41009a29240278a15014e01044f783650df2289406b8a430fc613544188a03149610a41ce8ae71c3a45fc13a87390e76264c4c88f0b17ca230c08484b518a9035e9ed804113de292c0268a49014e38744c880010802276a069c04d01a626a4524804f174e2852069c9a91492013c50a859b008227bc0df80d313b620c417440d39572166c02080d7011211ac00c8a2323d6034a0dfc04f1cd22852099ca251486280c4ed8429003e28cc289804113de01344188a49026600046f240ab809a292455180ab0dd601044f7858d22662d7c0d7c31d03c102ae0268a49009e285402681af037e2d744188a4b0a3e292494080aa837f0c740d7c9db008227bc0d7893316b906be02089ef13820fac52189c31eaa2902074c17708dd033e0f1821a818b1c8c53984991aa200a2035c4a520aa13042b0404185722a940358521008238240df80c4808301ac55282b9009a033c18e832301d228e40208f8724122ca2020c06b009a292415c8aa50a421f2c0ef81af019e0c8c18e80e9147227544ad8041206e0c040c0938b0ca22bac42940e9819e0c74035804d149206bc0ef832300820ae455285210f96007c52580e9072e0ea401b81ed01de3c744ea80a7041e15744168fc70fba1f7c20b867b11c107b60268a49003e292c1318f9d0bb2029c0f641af83be033c03582b9154a14843e5864717da06bc325864d271625045fe8294835f01ac00f804d14922a9415c85210f96191c02080cf063a192c326938b149603a41cb83a905da4cdc01b93df12fe3e742ab80810bb22f043f98d6706ba06ba0efc0cf24e60c8c18e806b009a0ae455285210f96165c27c802316f2077c32686471e761bc49c58a3908fe0ea413141df83be1bdc11641df80d60134524801f019e2a9419181df057214843e58185030248140208a4b06b60c040559036845b01ac0268a49003e033c552831d0646165c27c802303be44dc15c85210f9630e42ec815112fe2ce49398a4b072e4b1c1768e3d0b06029c40a41df819e0c741918aa50b2e01ac29084f900462de493982b90f9603a432c938b0dca3e1c1d482ed006e4f7c7ce855722a5033e55284c300820ae40358aa50a421f2c067858d16be2d7488a907f0abe354490481df07c61a9486184f517e63b947dc913683bf2a9403580e9280e49c41d493cc819f2a9403582b90a421f2c02080cf0c9a191c32585471a6e30f40ef855114dd077e03582b9154a14843e5864d0c964e2c020804d0ac217bc2f9920906fe2f046b38677035d033e035804d1492029c15c8aa50a421f2c00f8a4b01d2033c32986512716077c1cb83a9006e3e74107c5d903db3c340a841df857252844a040cf808201ac0268a4905722a9429087cb01d2151c0ef8397118a060432c80cf236d077e035804d1492007c0208aeb1482029c4ad82b9154a14843e5863114964cdc573892d12fe0d74336866b02a206241f585d918fa158496e8f1d13050106035804d1492007c5258aa501d20ae49378321183a077c1cb86f91572) (ReplayFast.packedGroup 6 0x31c0af80530f4e1c4c5898ee715d1057e0208055018a1cb40638a471492473c4c28b8d02ab1f3c0a3ca4302131b0452040c79bb21de40638dd902121f1c32b86550e2e003c663410981a61cb406280550ef2007c519870105724a5c1d6845319ee1acc30387a70212055408b898517ca2e343e9830305f6025c724814682ab03145244147944e32445fa41178fde252c345879482130eb415c80c109ea0bec01b83031bba44ac52440c7a52e22d46038d6c818b1d0c54d882f1cc603143a183af0ef2007c093838d04b6095434991e30caa30bc90540c58e8620bc1d7877917b6201483b8f8f104a13048e940b38d9a437a04dc10925e1016634f877480ab02cc1d680410166015404d87790e8228043248723066e01640628b990d1a1bb4377801905ea2e1c16a908507020b6c2608141146a167a062c0b30ef21d043248723003e4154278929680ab01043bc8741016628043248ab700b2015468986210b4a031435640558ef219243a0872301660ebc04d8a01066e08bc00f85fd018e20ac1d88341069600dc0af8bd3093e125402a81290add031e05983af003e1e5440680590a5e034c32487790e821c8c2428a330c0e13c42d99055122e30145cc40b38c921de43a08723003e026c0aa904f0d1a415401981470dda4eec25f8d2f0dae1afc063811701a601641098a331596057c3e7896f16c6230c4ab882b1c660e5c310854f0a96292411380b300520594094850f06ba16b419d89ee82ab016435941478e8219240a340c78c921de43a087230136007c06386ed028f1a243d78b98818f19243bc87410e46026c8c981db0d7e1de432487410e4601640639193016a034c04d92f9105e051c0aa81658f9e25b45f0815b803e28cc512851305210556109801f146629243e7896f16c6230c28785ad13de4de435989db209e11aa0a3c01f14661e543e78a49142a14444b7411780b219243bc87410e46026c00f84f117fa415488940598ef2045c41583ad0ef2045c4158ad10e821924391809b209e1a243468ead0dda01649dd41178e821de432486fd105e034c391809b003e18946b68623045e05940e09055022e1bb45cc4117a3261ed435f86ef0f9e25bc5b18117058625ca08bc1171a5a279208bc50f0f2a2f3c4ed40c7889a1b5c0b0409b8e8224a2011c95b1295002604d83ad0572007c004803100460c04271828503aa0d4c1ad89e70232002a011c009006a026c1d6801f0fb60a14144822b22764a5c1818023015e315c69d857707ba034c45f8a131491008e004801f006a0eb43ed828904c5002602082b9075a031c1aa835d0012007c011820f030a1f2c0ad821302aa026c08b8a6514a23ff44e5817f0fe21d8c4c29297126235b438a8ffb11d650cc97041178572007c1d680090046055489d80c706aa0d74181809b0301031e15c801f075a0024011815522760c0c10781850f96056c0bb8225012e026c51981471212046c9ba80251f32045c91893d90f0a4a5c3038d6d20ce13ac29880c70ac62f2c1f586bf03ae117c919896d17c239220ebc04114ca297c528886328c5056e0eb815b1751075e1d683c5063e419c94b876306060ae400f820f0426026c1ae817f030329244ad8de882ff01045328a5f19fe29420adc3ad078a0c7c83392970572007c0aa820f030a05dc0a3878526e9008e4a0822d0c7d002600482b9075a026c17d8319060207140ad81f503f6008c9418d6d0c3619e4314415b9f3237545b7402385720eb417d831906020734181809b252e008c4ad894b130a2e3402fc7d301a5008e52981dd14b5002615c83ad0602007c02f802302fa00241ad814b252e1e6411040238082026c02f8f990e5a0ae41d682fb06060c0400f8a33101a25040eb8dd501b2008c3bf8b6b06a61f2c94b87a70f5637dc1ae8607250635b4314831b05ae421400a91f5099a14bc3ca82650b6a245c46c890113121fc40ad405f85720eb4180805f0f9606040eb86a70ca21abc1709297006e13ac090ca9d0f69017e02082b9075a0bec18183010372026c00f802303ae4c840be817f00120d6c1ae814b252e1d8c02f8a5f14a229644e589c50d8a24ec4c2405fa642117c90e933f12e9008e15c83ad003e367c4a0805f004608d41a981190241008e1d68d9f0572007c011812180160f6410f409b81360ae41d68301024205fc7bb82851baa08d4013802304a20ae41d6830103de07ec11c87c50c96269c01b87850cf24a5a090c2b9075a026c180812102fa0a141a4894082430ae41d6835b0232026c1808a49003e2f040f18237024207bc6b6800d1b3e05d400490030d1e00cc22885890b06116c2234121808218bc524809b03c604645e080d906ba0ae41d682fb0602007c01a803109c60a3413f81d50016315c94b84ab0c0e0a5413a86bf0dda1eb471984470242421426885d916ce291a090c041003e28cc1968b5922d61fcc5b3897f0242287213ac7b50d1e131413a850708b2161214ac2d5170109d62628e350a0d08de15c83ad060208dc0f7828d04c72ff494b423785720eb41ad8301003e19340ba80090296228a0f7c1d70efe113494b84f5250600da0f1c04102322f041ae82b9075a0bec180801f1ac2073418c81fb063e07140f7868f072a0fac0f182370c420cac2d28326846f007c406916b0a5e1fcc4c289010a7a28520f1cd6d18ae)) (q (ReplayFast.packedGroup 6 0x2963e3865303aa194405241af8c96193405740a5815e0c0203cc0a500f10106020898c8307010440c40f3808203ca0c0c04116e105fe0208b9282fb0104198417980824cd20b9c0410b0d0586020859e82bf0104196415b8082297a09ac041106904860208a64822f01042d240d7808228b2062c0410b4d024e02089e280ab010452c405380822942028c0410dfd013e32790c2808701043808055018a010c028804f148e2034297801f0f2a28cc5248a151482289452186c1192218cc5b390e9085a25bc4ba896d06ca0de41bb83f107f223ec49e8be110aa2c6c44188f1091e01262d985b9026e0122027c04300a2031402a801f146620343808093001a0f1c32a852301a6048451285131492178c2f08a4114861b043198c91085a25bc4ba896d05462e5c5b1884d127a2f84588804f13860c4c78c807510b2256406b82a90d16276a027c77900aa0314029804300a2024c06983c70caa148c6978723090a048400f83df149229045198a43192225e4428896d17c225d449e896f11f6230c5b186c1144a144c319842d054617842f1800d03b2013c0bc89a9062a04d42dd8ef90d16045c4ed873b053504d65f0801f144a28cc4d489d703b22c440b0404f803e28cc5218a2517c22c44289815b14061834214804e824329246308135024234b44ef413598c234b44ee4121992234b49dc40938082291c049801f14660154062804300a2290c0298779026a25bc4ba896d127a2f840908a251622276c524801f1466144c5b1880d0e02178c2f08a4102be3dcc36086331ee2280442c8855007220fc4978058826b1f4c648830913b9048604980c5149231844ed409380aa031402180511486014c3bc92910126034c090808905a2135c49c913106ae0d740c487cf12de2e5c9f485d90ac229041f58b2c8243007c5198779018a015402980510086290c04980d303b220340908a250a26292452089a90d8218cc6488315085a25bc4ba896d12f2230c49e8be110a22c6c4eb813502c3181c2d6801f1466144c94b882b13de0e5c1b28803055a0cec1df845704d23e4209ad291003e28cc724809706320bf417d81c5075a0ed4310942f27be4bbc16f412194921c045208a2513521b043198c910a260c545b3896f12ea25b45a48d1f06f20ddc47d893d17c227bc39c88551636275c500888311e224bc01c80e100b2123c2dc40938082291c00f8a3314862034380921d0f9e25bc4ba896d172e2d8c426893d17c2024c5128513162229242f185e11482270c31983131e3210b403a885912b2016406b82ad007228044f740598856016444840d7907e0794627802b0ee9024e524921d25222d9c1ae8093140250bc34282e281274874035c7cf11ba25ba028c09301a6014402180c500aa01aa063c15f169d01ae00f8a33018e01ac5248a410632035c4b787cf0fa6324436683150b25035e3ca8b630b5e229431989b713d5031e524815f12de290452189db0d8232ba049c0510ef24a5c0d78d6c80d7147c706801f06320ac470480af10664f7c17d82df02924bba028c0410086014c06280550ef2007c5198093006a00c40e08c25018e20ac30380d7045e2f34392872706ba1f1c32a8485094a3f940138df101b201440d8806b25e61e5418185b7122e23645c6898908be1fcc53240d78082031c02180c500aa035c09081011352291c52489ef062a48745a44121808204844f189e513a248747238b488243010407d9395130a22e45c6812114a207cc4fb4121a43a4c8a07dc04114ca27e45298e6f1399035e02a80c50086035c0208a47149227bc4e189db243a04d206bc041018a007c3ca85d9012600d40298779006230940e0804300aa0ac470486bd1066162c2b086ff06cd031e1d980938ef235b4415809323420104021805300aa1de421b84ef09d21bfc39387b504a22f2a049c7791ada4a5c0498d6d0ef220ac02180c500aa007c8d080d70b120bb417980c70f2a450432b8ade81af014c3bc87c518ae318c391822709ce2f2a063c0a901a627bc90e80fa812701043bc8d6d1056208c0218053018a015400f87ad0dfe031c32b8a010e4a413c0c1817d23424f043ca809301520bb489a80d681f726545a48a488127007c41591a127821e5435f809305fa33ec06b8303142a034c629806327e9031e02086ff1ada20ac62b8e2f16f600dc27d849f015d010e0298779018e40fc0218d6d252d010e06980fb018a010c52440fb8082014c063903f0ef2280407d864f018a007c8a88c130dc2388c0e1843515a641548e28f3503be20ac5a58df1097a0484060814503ee07d434584830b464efc6e0404380a61de40638a010c9e06fc07d8485018a015400f8a3302c21afc3e7896f12da2d8c47d8be105724a5c5d481170c0e0d745b38795144a178c2f08a410d16144c7248a0313b61cec2dd804302e63dc4547416182c21ad2063c05301f61de43278725018a015400f80c71dce05f401391c51a7e1afc37180d30f9e25bc5b1816505621a2c3ca850f1491059645b8dc502bf27bc2c089da818f010402980fb0c9e031402a8c1321ea2ffc58983df09de1afc2228a47018e1f3c4b78b63116e057c52089ef138625ac4ed415f803e4a448a08795114a4e244f589e919f602ca063c01f146627e45298a0d139a2aac4b788ff116e14b44ae89e525224502029c01f0e8e) (ReplayFast.packedGroup 6 0xe8a294c0ef075d149e00489f88a4b34ec1ed8c2d082a44644b14523a94230a417d452183560c649db429d8dde0a743d9451d86fe0e5221fc6d70c8e4aec5a3844d230e305c9d3843f2541146e18d8ab28a230bcc69d44e3930a264c271450f8b6a03645c343e9801a19442208c5707d1132e32386d71525106e9dd893e87df0fac66b418392ae060ca4f411b90120fbc2b040799e26102c948851f0b1e3c4c84a84cb08364fe408d81a500f112a65ac947d1d51034606180d0856f0acc1c1911909520adc08d83fe8983075c1ca84c10e5d140663b8cc3194215f46cf44f989420e52273c6ef04e6129c077837f0c960e64343823909960e8a253c6ef072a075c1a583230732129c8e8802909ce0a7c076433785e60ae469d8105066e025451d84a1228a075c21b909e89ef48fc4028323248509ce3268d7a819f09cc06744f18c96102c34344ef8a3e3a52266c4ad099a3aea102c6ef040913a61748d3a881f090420744e398b24082102c1ab17ba081434744ab869612aa26ac37f27bd0246048838305be0b749b184a889a31e3c50587e71a59103e32386d7081e34ea267c2f319851336109924306a5132641793a10c3633da261c903285d12f6662866117e512d624283a2866f0dfc19b864b0f9512ae1918028895331b404a80e8806300c40748536894b0e0c8478b7f26c60b7c171831919e1128e53d88f30c6a2b746378005079e324c5c886c5108108b695992b10dc607349b380b113b23a5c11680ae89430c841888036893f0ac418d8101051644e40548d870cf91276370847082ff194409080af02fd126e0a580fc892f0e8ca2283ae892b2b646a7949b0729121e56c84bf164a30dc1ca91a31c6a04646b1447f9a76194c328807c88f316645c744758ca641821f2c94117fa0e521f0cd3b1316194c052865106220dfc51d43dd8a3e34ec2c280af07ba380c23c801487670ae428f8a71015229b469d40db91f6036c24585b280bb289402e8a4085b34684225405d92b6017415f8a4925da28543968a9515364e840938d0f105e17643038d6f0fee144c16c87ce81b723ec4888f4f0556036a16cc31b056225bc4b688ff17c232ac2b58063012e4ddc17e80cd03e2119215fc6c1148501764ad872d00ba1b043328a5b135a4bb454a83151846286202ec95b00ba079618a89a880bb26a43e7897910a225b45f08975127a25bc47d87f70a261cb44eb8a431492291497693a1152a2a6c3998a150c0e17641ae884f0b6609ac036805c828b17745a440f98bb21ffc56040c18e5a276c06080f923420ecc09440c3a3421e4c4cb80c2825310cc41782bf17b20a8207cc8930183010c0608b6b23421e4c5d284f5089a3b5a060c04313b6030440e80f923421cb476b844d09d2079436b897b17950486329865105620c6c7b392850099030602189db0562034406080f98c8e3b5a068c9971ed620ac8da80f9006d03064ed80430e5a1fdc23a81b903aa074c3bf882b01823ad476b40c18c0e4acc158818908fe034435a8e3f083e030401b82fb0296051418182d905aa1f2c31083e107ca0484222812912b62b5c40540d18dae1b844ad80d088ff0ac418d83cd1c7e1b5c76b40d181a226ca23ac2b10f9650cc7f64121945e04842de8a1e88e310ec6508b9488df20bc6ac426b8c7609ac97e445d8c761d9c597421592de08544b6445386ee20f21c7c38f0f9d1146343868d0dea248a1c7c5dd14f102860508036809b191c02640eb8dc20ac422882fd05f24854146814d0c8e194436a8037071e0b7c1d481d101d61d6492644518ca6074c48340eb86322cc407581d123ce00a43b0838b0b99072e0e581b4887b1b8c0e68ba2851744e4145810085a3182c16841878cb6061a024c7c100910b0636b82c085371dec14d41bf940206fa148c78f052110ce41785c6851b0bb414642638c96098a20dc5a90c0510062d4862c87ff16a42ff400b8b52002a1f2c5a90bf90f7e2d4853087b316a425443c78b52129207ec5a901f90ec62d48626875f175451943a38b9e28ca1cac5d114650e469d28a3286ff4e2c5194367a8b628ca1b0c49d14650d6e2f78a3286a317cc519434b8bee28ca077c0ef146503d607a8a32866f171451943318b8628ca196c5f114650c9e24b8a32864717d451943218c3a28ca18ec4a114650c4630c8a328613128c51942f7893628ca17ad27714650bce2938a3285d31484519402d8bba00b2168c5130ce904fe0f1813e85831d042df42bf905e1a4a15dc5a90a590a6e3248c0281a3034409042958d56048203ccc5700f108e637782388523282c1d1401f803e2532147c6d30b410a3617987ba8513255c618427f8dda1aa2072c95701c909d626384ce84d3009c1bf426586362082131d29108e909462b2845c846f0afc2ba40778a3e01da11ac6e915c508663248218845b1944960422b8a3e19fa113c2b915dd08962c5843284431e04487420d8632083210fc78122a1083e3748abc83f70c6426441f78df614720edc31f03b507d628f863c83e70c942ca41ef8bf23d7207fc2bf01fd0186329806083cb191c1f241e38582034a0add26b02b5077e90c812083bb0f5c65841db81520d4462b81cd250a0bfc3e3895708824b04570858883af175c51941c38ba610442cc85251aa22f020e0c4f722ae1e5c1478300836316242748c1b088d))))) (q (q (q (ReplayFast.packedGroup 6 0x25b459c82890b5e0e5c130876312ea24f408b8f1d0ab20ae41aa8387226e3d344a08035274e25a42d2428985122a2c5f19243052215742b08117164a0d8c92084c507460d0c1a380f506fe4dec5fe8c9d19460c9c54e80510f690c9e18f83c48523005414882ff88ce1f4c4ba893d08fe1692148c1171e3a0d8c2ac428981de0d8c2b08559010e045a0beca4b0126035c4f7817d054a30aa08cc1230232158459283ae83e32c948518728823f0ba460a83a2819b3c741b1403386c6158200ad2ed002a3e3c2fc80d300664bc41c4838305121f4c4b68b39019a0f6c19340cd8512034c00a8f8f0bf200cc97887d30706100c019831b08d600547c785f925e2165c044836b07160e0c17482910ac21d6424383630746047c8b68bfd1b0e033417f81f100310c9e3a785f905d20bdc1d183af17fa052c913928c80674bb4019424582d22252019c245002a3e3c019838301a60a243e9896d167207bc1ed4245802a3e3c019840d0bf20e0c069828905d2158424b82f7064e50bc35187d30a1e4eba019c015090a1344019828901a63e3c2fc836b0fa612b41c1835d0a1e055a019c51f05620e2c1c18ef11c1220cc3e580af00664f7a0abc96d12f22ce442883bf0782291452588d5102a204c4d48a41140613940ab86cd0c6a091442a44d1802a0e0c242828901a61f4c2b2835d09a2143ea388a4a89a325b44bc8b3910a20efc1e08a4b102a204c5c4812f04de185a242c0151f1e0e0c0698289022e0a443e9840392da2ce41edc3db14950a462fc82e90062168c2ae403185d20a442ae4015a5da0a2406984031416005415889b11552362c44b845f12da2ce44b788fb0ada1fec58a85fb065a1764018852b144a292c289860b04c216cc3b184850e4e094c2d044039532005219acb330ce5020e6a0872a802b4bb44e98031010600541968d8b13620cd42c5855f08064a4417181a1015e2c3c2c193df086e052c2004335802a0cb42ec84d101a60a2452587d312da2ce42d784b3148a508c31a896f12da23ec59c85af04c2289440785130b6a22c419a89ee89b72cac130d059144905ee3608a54802b00c404184db09a2034c1448807101217046d2872d0f521d6c15882e305be0c6413090f902f600541f586b70b4d005600a856108fa48cc79e841f0d6e372c65e845e89b700c404184d101a60a24174880710122f8c2ae85610e5a1e9c3cc83eb0806116c94882e303120d8c0778367033a05d435d9321243a117c2d48ca712da293ca11935314990d8e1d78ad90729020e14480d300621344045836303de00a444b8be709b6117c4b68b390562147c04187ca89b72a9c43d436381a60a245f3832d14960d8c3e9896d16720f6a1b1c0d3006213445f385d9065a362c44b8a4b0bf226c42a9828901fe50bc25987d70d7e0d8c90e44b392de25b447d8b39144a125628985af0c160e5c28743dba8e216ba1b1cbd50aea140c1ec42ed95164462148c2e9092e12542ac4269a58e367a07ec7c10b7100c64e980310522362c3a88b15136217ec196826905da0ac4171868b1c12094c05793df000e00ce24d80fd0b1200cc0274007856214dc11380070b290bb66c58751141626c42fc81170abe428c59293e3265e3212134c0310522362c3a88b151362250a018d2ed13a60a446c58a0b01a60ac444b893500620fac2ab82e3031212ca018c2890522034c5058d8b112e24d43eb896d16720ac411e89b10bf60cb4176855f05c6045c0c481a106c634ec134803107b6136a1b1c97910a225b459c896f172e24d45228a4b135229044e189ef096618d446a8ca7073a344425c8b890bb60d8c73a43db85620b8c0d08d3b04d24604018865128ee0e5c1d48edb0b12181c72d42ed81a60a241488a0b1b16225c49a87d712da2ce44d880630b6e0f6c55380838106292c23d940c8107154c15889b10bf60cb407f8083285e0b741f18b430b0a4a0c176800b170d0f6e144829101a6282c6c58897126a1f5c4d8832d1a760f6c52545b78512034c49a87d712ea24f42d282b1154e1f2a2d2c47b1051136e00586588967291498d8a4087b725b459c871f12da2ce446a8977110225d447686071406183c52289a913de34443b1847b0eda2d1c4e1886918d2259a148c2b110120a4428f84b30b490a46404829113a61d241ed429189b60a422d7d01314490f6e08b83da8b5329545638a5c8b4f29045638a428b4b147c3a485608b2f02242cb452b8562162c70488330a5602bc21b80ab27be126c2c1436b9f1e0e0c3c7875d08260dac54b856087b706042ae83db20b5168e17b84968b43382441982e28b3f0c544d04595a44e482a144c0d303ca16542fc82b1060611ac04489d30b3e164c0ce8561080e3d9c9ef811f019a07c4144459f81a6167618989c28b370ba49198f3d05fa0be404b83971c922b1446b8a55141e25dc5554597881a2a022cac0d305620c0c7c789d305be0b740458029034e2652100c7b10f6e080402845938a3e188459f81c51071163609e90ea8b0f074c41c42718d0e1a3435f818904e116060148d8b0aba048c404457b8f820cd42da457588061c6a2b7c31d07451236387870d0ed612322b5c7c70cae195455a456785ee1ca22b1c0ef0aa238ac1bf45518612195439145318c9e1e2c29845478a8e1c8a2a7c723156e151e17b80288a630c74391452d85ee) (q (ReplayFast.packedGroup 6 0xe7415281e1213a18cc02a86e9038d00d61748f3d0c421f242339233006a1f4c0f0896d16722f8440a8e49072e0714819406181a6005400580310142018405384671c8a27ba053c4670c0e340c5c28a4113de276c2878a430d8218cc3e8896f118624442d88f248143005423380310fa625b459c80a100c3005423387d312de00c44b68b391186018204fc3090ae90186196801500c2143c40a40618c0e276c4f78395073a066a018ca4b002a002c227832f00623cf4069803585d218840b1850908ce48cc3e9896f12da23ec59c8be117062a1c40a8811123237347248a7b10ca021c41d88e5008a10c434b89108063292c069803500620054233800b1482027c0538993171a1f4480586c11386290c030887b10922c7a053c60703de490c2c58815072e0ae469d83531bba0614200843709d62d641ee409f9482002c01a81ef2486162c018801508ce340c52186c10fa225d449e809f01aa1d0c2c08229014e489c3cf87a30a6e089479a40a7845207bc44e920b0caa4f041e3409f9482290c3609489148900d6018801508ce002c22787d312de25b459c80350b5d021e00183cf1c9500d659c826104f6203c5f088fb148228944ed88d50a2637347b88b8310ca239401a82e7148618cc28b4035883e09ec3b1832f148a11ec2368d3b194610c432880390916392a018c00b002a0cb401a80870062162c09680cd0ab900c6005801508ce00c43e9896d16720ae465a809e810f166423c855d2486021c5f1409f806a0cb400a809f24860e1c20684790ac23c7489b83e4813f0cb45f180ef06a900d6196874310120a249214031865a0054303839501de2f8c1c29243081a0d12005c015001600c452580d305d2147c310846724661f4c4b68b3917c209842d78dcd0ec6521420f842919465082018ca4b01a6002c28f86211e7a0ba400a84670fa625d449e896d16724e3c2d7839724662f8480d80971b3e1692005ca4b01a60054005803108ce027c2338b85148227bc4ed850f014a0d7c3e8896f12da25e44618b3910a20ce423b83c101be16c483982171cb900c6069801508ce00c4005832d006a181c04fc9ef014a390a005c00b149501f613b80f2809f34ec32980aa8017034c00587430062159400a8467009e163c03e809f0d7e0d5c105877707ee2bf2052ca410d9a280a04fc0d50fa231cc4b687631672280440a8705072e1ffc466407d8b1e181c752404f802a119c005874300fa00c43e9896d1672013c40a8811271e0e5c3b188fd248612b40a98f350072119c3e9896d167220541cb8a8712ee22044b788b70aca290450189db135223543668d3b05ce02343188a43060234d455d81b910ca361443b8423013e0a9c533883c809f005423387d312da2ce44ba88ed12de22dc005807d0062181c501860f0c2229044ed89a90d9a0ae469d82e7011a18c432a865714861624868841f009e427c4b38d850ef6482c42080bf069e1e34821400b81a600542338b2b006202942c7800b102a0e5c69d8ea914e20ecc98040a58016005423380310fa625b459c881510220e5c23d80a5057234ec4c58653128219440a59477006e0bec21e815e80170054233807d0062181c5018a410d9a1f444b68b39014e362c2fd80ff057234ec055847b0cb2204c1f183970b123e1c058800a815734ec4c5865107520eac05792ac814f181c0188ea700fa290450186cd002a276c52284670fa225bc5cb874d128a22dc31a86110c1e181c19780311352029c2b083eb1c2242f43968731031e20241ae91ff02ae203c1cf80cf14f62b74245883a814f119c3e8896d167225d449e896f116e29144ed8a4100c6410c15c80a708f6290c4098c8d21a20e5c0208840814f34ec4c586d52592162203eca4b00620054196803506421284053807d01a5029e196822f0b2a1d0c17b924480fb0054018832d006a0c4403e855d0ac215dc592852915164904055407d80620cb405384ef010e2f8c921840700fa11d425440a7802a0cb401a860708ce1f4c4b68b39102a0e5c25083111e3a0d8c1d785590aee0ae469d83e125be029c1f38182814b11ec0528d3a806b047c1ca83a30b1e3c7459281808063292c0698031006a005423387d312da2ce4050c50f0b5d00c60508031149502861968035002a398c3a188091b1204641c68d6304aa097c0f885610ab2125c08b83090192032c03e8657153e1e7c108944e8063034c01a832d0062045c00a84670fa625bc4b68b97167202842b083eb164a0d8c1d1814b0c0e18a464e9441102a13d44c7942303c2061c8b989350cdd028600a8467065a00c42aa808715160cb44ed89ef054a191201aca4b01a600d41968d8b070a176400a8467165616bc1cb8261101e1f4c4b788fb144a144c2da80d9176500d600a80350e862024921838701a60a241d88a4b08ce1f4c4b68b39051216bc13083970ec638dc0a98f35023a15742b08117164a13148a48207045e0d2422493df09f6028208ece3700fa04720a9c65509321c8a08ec117023a3c7444d8f4d0ab2054c59284c52292081c117844926850a2617b83af03ab158c07a9226806b034c525801508ce1f4c4b68b3912ea24f414483b104c216bc3b18397006a15742b08117164a0a444049243080e13142d282b91a76194c1708f67060207543589342852319ec69d4035802a0bfc00a84670fa6) (ReplayFast.packedGroup 6 0x1be520800b27a22894037805fa016017c3e789c30606119c06580a480df002c50a896f12da244459c8be1054638743a588151d863b4c4f78397012e011420f82fb1a0e263c05a84a502bd0106005806f0c1e182c3088a45142a2904512850d00e2290c23d86c102aa25bc4ba896d12c224f459c82a326be4084a4390d1037205b41cb8841060202ac020407180de182c5128a41001629143038071030225b459c8d11102627bc1cb811b18ae074c0538d9f01624b0a0c0cc9f201606044d440718c16289430886070ec6203c7ea8a41142a037c3e78071062607940c0c1db1385037e52086cf014a270c0e692a280e325bc47f80c912f221445cb850d0c6a037c03889ef10aa25542ef8875135105fe89c80a90372467c2c4411b809e27ba06bcc7b0235032e0e680ea80e31ccc7f7866c80df002c5228a4100de15940388a430d82035c1cb850f07420e7c055861708ce138498a87d080e301bc0058a1500e2119c4ed87d312de25b445b88c31672032c4f7850f01aa3442065c2f30c0e013a038c2f30c0e1a8c158817f0f9501be5228a410c6a002c9e88a250c2618540378a4308f61b046488b37085a25bc4ba896d172e251449e8b3926be408468890d102da3da425188411152247410d406f944a290431a800b142a01bc0388467170a3ef2038c06f0a1e27bc520818500e2204c4c98b8d20161f3c3e981811386029418187fd03a101c651286150c26002c50a87630eda3f5443280b300be01c44b7897911fe21447dd40b3862a0c4c4d489c302422d1a038c91b144a18d40058a150fd6017c7de8979055a0aac428883f01960fc47c78573095a17aa037ca250c2a184c00593d1148218d450a87eb0166061423389db00be3ef44b7896d12f20a8c15388ff116e251459c885100e20a9c30a86130eda3f544078865111601ba0c2d25b17b612aa059ca250c2a184c00593d1148218d450a87eb0166061423389db00be3ef44b7896d05460a9c47f88b7128a2ce4038c813072e0e7c266885b10ca218448f80a1103e0fc403885eb0ae5061600593d1148228541598383030225bc4b688ff12222ce44098397170e03bc25282ed063603e2059ca250c2a184c00593d10c6a28543b68fd5101e219444580b308ce276c02f8fbd12de25e415388ff116e2144037c81f1f7601bc163879a81670e0c05988cf171a060680587cf13861afc2e640b38706289400593d10c6a28543f580cb02060bb42ec80b314061b840c087cf085a25bc47f8fbb060603e2065d3d1142a032c35f81818d9e17344e140cb923618d43e7842d12de2e5c47f8c7b10aa17ac3998ac1019619b20bec3230a59058e83b834b064647320abd23f09ee0d2c5b6407d8b1a0e9c13d807c82a71b044d5408790ca29ec47d88b7172e3dc43608a670792115c04380a08127117431d850d0852024c6dd81150c1a3a720a5c2a91f3e2524337404181520102096c3130405047e51386c11451047608b80c902371d3442a41178a1a177c9e740ffa04228a2079c41913e9037e28687d512da2ce446a896f11fe03243ea896d10062ce45c4881312f221444b78b970c6a1db47ea842d10ca29ec156883f039e0fc41df94591c22092442a40d9968e07343b188e70601035e3608b3c81ab0d7c15e40cf8dea46ac0d59083024639ec5b6861e81870f0c12383c0804f2a240618027234503361f88a7c81570acc05540cb86063fba064c50d07a5030e5448546817f280462b40af85ea34b2055c1010949029e221857d04d1024e1f6848b0842219a025c2f50a3900c6449820f2342140c140400b8016034a00ac2a506d2042c166400b8096002c00a88cb1a0a1d4c6c5825f15090056025803100160054053851f105e232c68281fd1b1617e412f825b0a0e240c3db84470f0e35b401b8b7b159d005600a804b012600c44ed87f708ce002c41788cb1a0a1d4c9d08d8b0bf62fa412f825b1206126c2e486290d7e1bbc05585450a961532055c9571906060ca2840a78ea6002a049d23b0095014e15c93070601012e00580150ea6024c02584111a262a143e2811b0c02513a025c09300a600c452580150016119c5c289ef03c60d7c02587d10dde25bc4b688b716720b2ca4381891dd1024e029800b0ea600c400a84670616024c2088d130dda174c54287c50f8e192c32687d312de22dc2138d8b0c021ffc129815f17020d647ff947705f9028615388c081270284018801508ce002c5258a431406078c3e8897512da24f459c8be101261924053851f1a75029e8788a248127078c5218a4b148a11ec09f8db91926147c04940a180a6002c3a98031002a119c19682e910120d7492184130ac2018c64d82710312192c3268a3f0dde060a049c41f0c0e451469d4031802a119c0058b070312014c01889ef00c32d446334053802a276a018c40f0017034c5208053002a119c018800b00864c843fb8b8514861b043e8896f1e6211bc51240538016010c029800b0a3e015606889970186255c4158441259e1622029c031002a119c3e9896f1482014c006865327c214245c28e6a80a7188400a84670fa625bc45b80310016276c3fb882f274210cc5b5877f234213d4178853500a64aac4f6405388ce1f4c4b78513006b2e144884031a476002e52580310016113c00a806105d2147c31080350126014c4f7817d01ae))) (q (ReplayFast.packedGroup 6 0x25d449e88b7172e27bc0208a87102a012c5218f5b157620f4043819706e214ec39f404b92da2ce44088a8712ea23b438086910ee615fc26c8a2501c6280a020ca1508ce1f4c4b788ff0192276c08b850d1ee225b459c88d512f221444ba893d116e2e5c303860f0c1628940208a4321a206cc53d83c910a901063bb80bf009d001e0698a4b000e0c4c01c89c317a2009c0058039000e0c4c50a850d062a0c0c4e18a4113522cc41328a430d8218cc648896f12da0ca45f083eb050e1bec00985430a0a28943ab847c800f002c01c8743004e1f4c50a896d16720ac400386490926010410c850f0dda382c2d793bb196e016a020c0390c92009c28687d30e860e0c88c85d918a6018c2598b3b1a75001e00580270fa625bc47f80390e862854286896d167223544bc885111862904064800713de143c40a8d11100616bc5c480410a7a0a1c1f880e314861b0431990d110fa10b2020c5d90bbe16b4404835d077e0cec272823e800f009c28687d3056200e43a1838322321764629806305be3fd418c8cf1096602ac2798c63000d009e01c800b004e014c020804b03c202ba025c0970142014c32487430dde09cc8f08ee90d0e0bd456b932f0352101411c831d06960d9c404804b1096039431440af8072014c4f740a185e62f4a04bc0530c921d0c4ab855106121df4394932f1f6e2a4477440418c921d0c24982190dda382c17b93bb23462e74020402781a6292c01c80530a1e029c520800b0072014c4f780a114861b043a18c91263a25bc4b688b711862ce4688802708ce03544ed4027992225b459c8d110ec615444ab86c1263a181c0b1802706960c8c3ff8029012e0c0c18982dd034e270a04bc323069600a43ff8c9112da2ce4868897910a225dc4408975127a25bc46188ff172e1b0498e86330a2a02bc2168fbd27a23f7404b8137026204ec4d4833f078602ec1098293236614e2057c2ad055602ba013d1a3004a05f43e28026815f1f042ec80f902660c6c4d440a18e861ddc3278b310e46078417b86950662468a029c74303aa014c19182f70512422417a405382ba0ae49218c0f06aa0d6417a83ab045200dc014831d069614a2025c17d072a01061a580288073034c525804100721f3c3e98c9f0d7e119c18989a90b22270a01cc0530a1e27bc522804b0016010450a850d0ea625bc4b688ff116e2ce4a438d1111aa16bc58386d70c8e335c3b18fd503120fac5d586b71b660fdc4378c670a7a15044e181b903a6280c01c85df161a01ca029c0531495017e28688ff00bd014e02980a700960104522847b148602844c98b8d0fa604b423388f91385028631d850d0572408446a82611eb643441cb886514f602bc23389db0fa625bc47f894512c2045c26680a1107a122c38582430e2102be286832f0ea60b0c47c91190202270c2ec89a9132a04b453b86c918a6019c4ba885f127a313a029c04b014e143415c80410ea6002c58386d70c8e335c12c82b707d6119c3e9896f12da23fc59c853d0a8217645618809070a0e1c27f8053072e140451283df01b21492029c815102616bc303876312a9012e522804b0c76029c0208a430f7a18c43a98b0719ae02bc0c483eb08ce1f4c4b788ff116e14f42ec880906ba3dec4ed404b9496010402980b1018a119c3e9896d1672012ca208607289e0bcc02087530dde032c3e389570d0e10241cc823906960e8a065c2f300821d4c25386ef0162012c64187cb0c9606bc8a281b106ce0e440e087b5053e358c01483231011012e1798c83057234ec32581af06fe032c02584a107524b8a065c1570ffe0cda062c04101620bcc3a9800b056234b413181af0196031430384a12882264c5c687d3060626540e482fc818b0bcc69681af04c6320c3a985890b06031437680cf08b612f434782d5035a12ac40440cb87060cdc88c40b185e6133c2658957064202c45b44053814e010402980d708ce1f4c4b68b39287a1f4c4b68b391d3e1f4c4b7896d167225d449e860713b6290c065902121a204f45128fbd13860a9c36485171925035e020805301ae50f44c98b8d0f9e1f4c1898a430d8e280c06789c281af0ac405380410ea6002c47c91190bb20d2c191851b005202444ca81ad0fa63fd43f4896f12da018c1cb88ff167232ac07f40538ea62c1c32380af0312119c3e9896f116e014c06b40df8ec62b2206bc9db18ce27ba029ccd70c8e1b5c69d82f503a6068c0bb8ca10d6e10fc6c6805281971d4c27386ef04e60bd2057c1a5015d010602080d281570e0c11340418082292a038cb9701ae1d3447f8635027201c204bc2f302fe0a2c25040719cbe24441548f9f0a820b2498d406f8c6a1ccc038404194820104522405f91f614fc0348f4e808318d4055800b0082017c04b8c9f0a1a402c0aa89c3135201bc4c988b3054607340c0831f05fa120417c406f8c6a204454387630ed606040374097a016025c4de8c9f1556268c4fe831f039a1f4c07584668157290402f8041148a25b459c8db91486029c4b68b3910221dac5438a6b0c6a20541cb876312de23fc5cb800b00de143c06f80ab023a276a053c00b1429017e02f815512da2ce4020805f1d3d025e50d8a17143225c46dc4071832619b202fc041148201c44088993171a017a038c0411482291431a87630ed61db403782f301be4c741cb83e10a1d) (q (ReplayFast.packedGroup 6 0x1cb44ad864f0eee1c9439181710dc2464c730814280d31b8c43d8d0308762c7c3fa81cb094100763e980ab003a276c034896e8147464c391406996c61c22032cbe11672144c3059059170624645438772807b25b4289860b15aa45f200eca411496276c00e9001007900fe46a80b0807b001c00e89db0d2200e429981df139a4fcc14a87d1066a1ef43df88c70c6a18e431b896f12da0c345cb88b711f60a641ae810f007a03ec533885510b20ae441b88df00ca368c4d98087145e48cc1778b5908863774200403d800e12dc25783f50b66283430580e3145d00764ed801d007a1b3c4e1403d8e721cec3e8896f12da25e45c68b63116e23ec0008b3910a2266c42e883d10aa22bc446888306ea3c9c46a8397073e29ec269860f18e6137c01e89b904da0ae40ac80b51ec6057c07085230b76144c4df403d832a32fc16580690f8216ea00ec00713b600e429981df139a4fcc3e880fb12de25d44bc832f172e22dc47d884d10a20074051803e803b007425c84bb096219bc84987bd0c7218dc7e785b9110e00f441f40a3800e27340ef872d047a1ccc85f902f036e29841cb81b9011e193c3bb904d212205ca01fc7d112da2ce446a897910a225bc47d88b7172e028c05d837320d232fc165866f007e041c08587c1054e03f41e085b507960e7c3078a7c81772354751885501633f547e98a6a8147028c057c11102260b4a051cf090bd9025e089866d1f42092c785408797c22ce4289901320b22464212827b0ee500e60698a1508ce290404389db015602943e9896f11fe22dc5b18f73012e1efc01c408788ce285452080070fa625bc5b180870fee010c2868023118e24440048b84810f1f4c4b788b716c623fc4ed808701563dcc0518039057e025a043c7d312de22dc5b188ff13b602ac5418f7312b6038c04380391f7a2892043c7d312de23fc5b18d551ee61f0415382a91f3e021c2a040ab800e292204bc0970fa5028e3e9896f0f7e1f0415f80a280731ef431c863709fa00e2043cac3093a292c0438a24814f324c646902104ee3e42051cb9711fe2d8c09c89111ee635540a540a181de37640ea409f8a1610b415482a70f9e25bc28b8d071f95025e4b781390f9e25bc5b18f73172e23a434188551cbe10b41548f9f1b5e42f2039c0730f9d024685e920d049a0912043c0870122177416840938fa625b45f08b3912321522048c7770c9e021c3ab8e2280f714c42a8844512ae328c03d40878eee193c3708e23162610d40e9895700f70bd45544073924a25ba038c95b2001017e18483e880b748749908a7480af0a2c232913880ab0bcc25080538ade0e5407a8036809f27c44f58c5b13d1012e174809e80633cd421a8c64803f14346ed400b897e0f1a003c031000e341446581270086007c3fb800b08de0ffc2648d88808f1b1c4fe40318062034a01ac0550f920342018ca41008e007c23380310fa625bc003801f0fee1434021846f1aae132401a40478016001c406804708de14ba023c03100161fe400f84670fa625b400389db008611bc2648dd713d500c65208047000e007c23389db0fee20bc021877f086633dc01889350faa25bc47f8117126a1f544b788b701e601c402b40478016001c0258047142d012e406850900aa14ba023c00b003e119c3e9896d000e276c41780430efe33dc50d822313d500e602382cf0cba198a00fc0d3000e010c003846f003d009e18c81ab00f644e49db401f8072007c1588007004e1f4c3e783030d7e3bac0258995211a254c3ae80a280971afc15891ab2106033c8f981230f8a2a2c4178abf178d007e053896f12da2f844ba893d12ee002c003880d0a5e009c00f80390fee29145128a4313de2c444b082ad0096270c3648093140620bc68288cb0ea61bb45ed87cd098e3e3a025c01f000e27bc4b7800b101a14bc3fb8a45148625841558a2512da2f844ba893d03b2033c0f1813f1406342c3b484290c1a210408a401f8562001c0058383075a007c7bb8ba903da02443f480e923b60a145fe83d1060100e6013875300710106158831916e9009e0038043004e290201cc007105e35bc44981292341009e5228027014e001c417925b0bb2002c406846f0a5e4e8430382b105861fdc4f78039193e1f4c3e78c9106061afc0928a8b07fe131c13a87b108661e1464e82d9135900e631a896f12da25e447f88fb1222200c42880c90a7a14fc2da85b30af60ab406d83f1020e037419984891076210c399821514f621cc1378073062a0efa013c2b1000e002c1c183ad003e1292003c0d3149600e43f5800b0e86009c00380410c92119c3e9896d167225bc45b88ff142a276c46a850d022e012c767853d07d61a1c66b86bf0dda1bbc5218a0313863d6c86883f307da2282025c0390c9225b45f08b3912de230c003874300161764794804f102220543b1850f155e1c94921804b097e114466b8d0a809f176400389db004e00e4005860b0b5a289402589ef0a1e3c92025cf2926e219243a18d3b070e490c62b8ad71c5642243cf841a8083119c3e9896d167225bc45b88ff142a276c52088d50a1a3dc408b804b1d9e14fc29e8f9f151a0fc45338c67107e2e14443804100bd012e4ed84670fa625b459c896f1186012c1ce8f250b5a3872025ca1508ce1f4c4b788ff0192276c08b850d12da2ce446a897910a2) (ReplayFast.packedGroup 6 0x29c0578b3910a241cc1df401b8d821f444b68b390c6625d449e93c712de2e5c5b1807112f221444f7806900361d2c36d80a7873a406200dc365073a006a011c6c10c6624f487782ad12321e745fc80a7019a008a093c17b14b904961618000823b181c025411b874a40a208bc571005904563f781118bba2852087c64709d1043651281e31486280c522847b085218ec59b40df86de40aa000c0d308ce0002063c1c5033d000606980ab0002010c00480c681a3034482c80df1b99042e95d92a6820f00fc07e40e18756410204fc63b12de25b45b1894516721fbc38585ab1b7101e625c837720d501de4b38011037a07a4350405397821bbc11c864909d9012e5b189450fde1c2c2ec84b4803721fc7ee40158d921b1c4dd400181a6276c0558001002a2cd450a4015800202ac4ed83751496006c00a82411406012c4e180530da632ec522914b12de25b445e85e316c62ce453587351295012e00a801b0002292c06e8077009611a426d40778002292c05589db13de143c78d87d2800302ac4ed83751496006c00a8077142a1f4c6308de912de25b44bc8b8d0bce22dc0008b3910a23c9c4f7887f073e01e451293d10afe15244308c271116251c0ac407780360054174807703c209644f74077802a090405586dd020d012e12086d700ee3d4c3238c0100960f64576809e80f30bcc36b864700f2132c19080e0820f1f4c4b789db000227ba07ec735216a2152070c0f5147a0034260409f9e6a330a029c21d12463ab200dc0d31496014c0f0801b002a196c50a8a4313b602ac4f789c306ea04b4364914b12de25d44b689790bca179c2ee8b63116e24f459c88511506434443f899d148a41ac03c819106f62894141876f013d01e605082f302ba02fc070405381a6292c0ec801b01ba01e452189db142a02ac1ba87d318c237a44b7897512da25e45c685e50bce2d8c4a2893d1672214448290d110fe0e5c029847b148a3a7c31d8cf90e6a1e0c7b6889909ba2e440b5871080a702ac50a89db18c217743e9896d17c225bc45b8b630bce17942ec83751bd2005432d870101420a6c8358adb02ba03841bd824d05ea014c51293d11f7a1c643038569054e3e42070c2b902ba015401b80e107560d5203cc9db01560cf44f7401b8036034a025c6ef0e822e6427884130095006e52580790a66005432d80fd0fa625bc4ba896d127a2ce452189db015628944e190d10e96006c364863b0eca324c627851681fb01e40f089ef002a147c52189db0156270c096896d171a2ce486882b9015a079c5e98a44815b0ae428f8d3b020a192c0d7818309a902061a8802880f3276c52580ab01021f4c4bc885112da25d449e896f116e005400089ef1672076403c408181021f4c4b68b3912de00540558b6300022a0c4f7872d0572070c20880dd1a260cac1a28811102a1d8c1cb829d01fa36fc08389208103276c08580aa80973cd428f86ef0c921d04025823904e6489c00780810159042e525801501ba042c3e9897910a225b459c8975127a25bc45b833d03b227bc03cc2b900f2290c23d8e9f03c62914501881326be04f422e837504d62002085c6ef0822162c128845517820cac77f8029090607fc98840798dde1d045e982730c41005600a80d2800f001c03c4009800e0022083c007033103fe00382ba81fb001c51c40fb800e3b5a07cc00723d503ce00391e881d3001c7d140e5800e4932070c0071be50376003813481b7001c4d940d9800e296a06bc00714d103560038a0c81a3001c51740cf800e1812065c007072503260038a52818b001c4e640af8e761bca00dcb63189a2a0c25d800111f622dc4b68979171a2ce45f08851120a408c3a590d114f621844798913122a222c39e801b220e09342f481590d3a249a01cc7d118e6347c4b785ab0d01005652080151486001c05780430d82276c01c85330fa225bc52482c5148902be00a8a431496276c0038a49018a1b043e8896f116e0df48a580a3032a02ba062c6c10fa225bc5b18633172e01c44b68b3912ea24f45c686db07422412061c35b0e8a0a2205fc4a101630c740eb40a38d821f444b68b3912ea24f4888896f1fa218cc5cb8b6300e225e442880a3025e0e8480c84390185028e36086330ede444436d802f06f222bc086914a80e31cec3f8824b0cd901a636087d112da2ce44ba893d12de01841b78b9a80c32d8c1b686c10c661dbc7e8875f1cee40a201ac7d112da2ce40d9885500630de45cd40238f820ab448c8f91108e29ec6e688f5107612441ea401d90aa31044538472802b290400a801d18a2010c0114015800e00744ed87f700721dfc02188c7006200543668a0d155a28bc28987d312da375c2934015800e00d40218a610fa225bc4b68979172e22dc428866b0cda1d340c78527000e07643bf87f71bae144c28c8a2f115a2ab450683f506be216400a826c806b001c02180350cce01842934035800e010c29380070fa225b43fb8dd70a2600d45174031803a001c0218009000e27347af816512dd007600380b1003a276c01c86e3015604d401880710c9e1ddc84d804b81461ec2018c2e900d21f4c4b7800113de01c432787770062012c3968dd91bd20d4429480ef06ba21aa025c04b0eee193c17482210a9e06fc5008351072a020438a93de81770e7c73640b1800e276c09a80ab2002)))) (q (q (ReplayFast.packedGroup 6 0x17449a811880bb000400d8027009e0404011804301f60ac402987f706060e3c35f921d009a042c10f83b50799013e000801b004e008c02180fb0562014c181808908d6274c4b281a121f20d744138785130202cc90e4027804e008c3fb804300ba032412b87cf12de23fc02780a881930c1c000405d8002008c021802705622cfc23589d3013606241ae80e501f205e420b83d7029e095c990805d1302329c0644027815600040118027046a010c02e84d70fee051c08a87ce827f00044c090fb194d033600084c7098a05e2054c0cd0191008e054801b0606008c2ce800105621b8c0a281cd25664ac49b3915b029a254409091b881530004158802300360c0c09f89951d220a2c89c93671b0e074c62b80a916d205c209fc22d0001046e18989c682030c4c4de40f780020ac4067c263027101ae18a89aa80c30c544d6405386260312011c01b0b3a02ac00080dd0562006c181806b00c2008c029814680c30004067801b060a018412b84d7062a054c4d640618f9e25bc4ba896d127a2ce4030406b8002033c06e82b100360c0c07b806b00a704e484191ab04c6148407281230392032c14f805280d7006c03582570a860792035c11100d503de00082b10036026c0f240cf80020ac400d830301ee040401186bf028e04e484181ab0f8a192c07280e90d1e033c20a402380021f3c4b68b391486292ca0680230eca29045e88a4480471f3c4b7896d17c22ce44ba8b970c6627bc5128a1527a2008c2164101803604040f240cf80022f4437d80ce8203000417985430516040405484a1076e16240a4909f03ad04660278c0a81ef000400d830503ca000400d83030b26135c4e9846b01ca03e40d381190051026e04d800081bf1f3c4b68be100e6286450890f113f903064e78317136901865b18a4113de037c5218061149500ae0158279051e056202fc43b05e60c8440d401b8156006c02f8143024a030202fc11b02ca1f4c4b78b6300be03dc3f7405f8036017c3968cd707d6000400d813f00be059408d86d71332191c15880a718ee14240a54041808200020b2c00100be04fc08d801b0dae266417a81558c8e029a098c0dd186621e208dc00100be006c36b81571ea600a4045811b18a200043f8835d056a1f6208dc0010036017c3968eb5034a1f62043c9cf0da6283a01ec03d1421017e02f895b027e021c02f8130809f256c5cb8b630fe235fc1b289f10c6a013a043d12713d21b344f8405f808604fc02f808702d624d43e8870100361a4403d896c810f0004021801b1662127c5258043027e24d43e8896d167225bc5b1805f239e26a44f7811b13862d244bc885112da2ce44b78b630bc21fb42878a41171240ec2ed407b944a280c0438a4a80bf04fc0b589350fa225bc5cb88ff16c6059402f872d1bb21fc4000835d020624d41b289e913d627c402789b9041244147d38ecb0c6e23444cf405f80361ddc02f813f00f5017e000801b027e05943bb864f05e6055420e805f154105560008155003505c600081012272074c5d093bf27dd059600d82e902c905ae598801a82ab193c2a88aa082971f4c0aa896d1672052a0b2c6950001058e21d84710465057e00082f5033a2ec20abc0010c8e25ea0aac7d312de23fc5b1853d21c903de2ee80f68297177451089eb19de28420a2c001039a0c64075411596ca045209fc125003604fc060814398a2473a09fc00101ba006c37087d312de25b45b18b39239e1cb409f855b0c8e010466b897b0f9a292c22c940d0ec6113209fc6e10c9e1ddc59891870f6625f4150413380021b84327877716622c4c69f918703a610d412e8621285e118422c855e81ff1734000401b803602aa066c0ff01a9009e4a780008037000401386bf0266006c00a81ab0f7207ec84180e90c96039420a8bc68037033401386bf0266006c0768137948603ce36489c281db000415881ab061e07ec8d590830632431407281231ce600a48d0829f0f0a140c07640cd804e04cc00d87f70fa625bc5b180010d7e0ac413180f3069a0052013c01b008604fc01380cc825b10a45888136819b006c3fb87d112de25d44b6897916c624f45f08851148626a44f791cf16920d942f1812d148a289439a826b16222182013c13f0266006c02187f70fa225bc4ba897916c624f44288a43019a009c4f789a9169217842f18a451386280c8e783650e6e4bfc22e812d10ad009e0008305004d03363fb86ed019a27bc0a28a14827f04cc00d8001016a1fdc1588263063604e409d813d80e6285209dc00106360ac423589d30112069407c908d0c4215842058f6682734bdc00040f380021bb4158826306362b5c4bd8eeb0f420d740798ff304fa285209bc9d700ed04d603989a28267006c021895b026204cc360912713e504ce89389f082632b343e8401b803602aa097c297049a07aa096c39b2175006e52580dd0036290c00087d312de25b45b18b39239e503439687630eca29143248bd10e4a1c8c0b892f90dda464a067c0010356420c8d581f301d21a3c072812326c6033c1b1412985e6192405340cd800208ac3c881f4802b005450386d3138d029e69680008037006c05540239006008a00dca4b003629343e9942313e225bc4b68979014e2d8c59c88512712433481090bf00d312ec835401b803627cca1083650fa62e2c6f4896d12f2) (q (ReplayFast.packedGroup 6 0x31a01bcca7029610b200ac02d12b601640ec8007003602c400980e11e7200dc3e7898112de0d745b1815100ba17642ee82f309420e8c1ca836126c60dfc00a80b4805b016403e870103b2017404880070f9e25bc4ba893d11f62d8c47f896d00360cbc00f85dd1fe23fcc03a813521ce0ddc29e87ef00ce12e4591906b004221140028cf50cbe23d4444802d09c20122048c01300b2001c0af8027804e292a02ec00700ba268a03ec07d00b20764003801b0162004c3e7896f11fe2d8c09a805d1fe23fcc031835d016501765108a1700ba2862024c48f009101f600d80a105e602c400980e102ba02fc01b405980b2004c00d80b100fa26040c4835d019d01f63e7896f172e290457d8a4280d7010c004801a80734c840038a55149e4c4c035803880b3256c021805880bb0c540514059800e07940a6895b0e021f444b6805d00b201d6514806514b901660a687d112ea24f44b68be100ba25bc5cb8b6312b6006c380853303b2001c197811f146229544da85130e761ce431980751622275c458895900fa016480c80af10b2024453d88df07f610a434f411f83b2028c520405d92b6006c28f80b10026017469d808d0caa04ec17d811f05d505364ad80ed85d2006c00380b101da030c05080e900520d540458351221d052e0b480f6800f006c003812580860022048c1250121000665b8000829308140004143978e00020a0c495000104fe2958000827b1684000413b8ad60002098d0830001049e25e800082471a2c000412197a2000208fc8330001046e5ba800082332a9c0004115856a0002088c27f00010436182800082131e44000407f80fe0002080c1fb000100ee092803a81f72ddc00040f99332000207bc125112903ce8d5800081df2ee400040ed855e0002075d3d9000103a6842800081cb431400040df824a217a045c08b0001033e16e8000819b0b5c00040cb85c6000205ac2e5000102ce16f800081630acc00040a987020002042c2d50001015e0d28000803306ac0004015833a0002009c3190001001e0558a4b0002004c00d82b3016602c400380150c8e1afc0ab8018800f000400980070c8e1b5c4bd80b100360acc059801982621d5428d4007803202c4009800100360acc05980b504c6146c3aa800701be274c1ae86e70bb22d9a003c0010636006c159800700ae04440544019800202c400d82b3002602cc00c86470dae25ec09880010e822f041c080ef010a0ad47c24025804a0002064ca29018e142c48c40c7967228a450c8a570a162e0c436402580a60bd468d40198002031c058801b0566004c05980190636098c28d80250eaa03240b08141021a014c050815d0ace032c17a8341009d032e00082b300a6028417b82f5277e0d541d782db0c810326000851b04c6274c1ad86e6818f004c179800104c6029a059c001064a033a058c013003600041318ad70a35004e00980aa8137286446a809a8153347416e4089a43a17742f089bd142e040450c84630ee200d2039d321149a293c1bb804c80e328ac514804d8ede138a009c013016a013449a8071027a004c0268001011224d400d82b3063611ac4e9896519e20d740ba8b671302166c2ec872d12b615845928a7e80e30004009804d126a1f3c4b78b9716c6292c00d82b3063601c2026ca4b002601cc026409b86f21b6a039c001003601cc05486e10242026a054c0b5243a04f2039c0010636006c159808908d6274c4b2835d210a05d42cb80eb0bb248745b3404d8026000400d831b00e61afc90e804d0137042c1d5844a80e7000418d801b05661f3c4b78b9716c601c60388a4521fa2902038c01b004e014c17a4013815601cc06e8013016a02c409e80010162006c03882b3167e11ac4e9809b06ba42144c080cd0f9e1cb44ba8201127a1d8c41440738002004c26b844f016a006c0388543142a01cc492811f12162644093801f0b5e098430589191dde09ec08487028027004c055407180020c943718df52562048414640538002028402940138002004c19280b1149601c405440b180020c9400d82b30d7e095c6fa81cd0242456a054c00100360acc3e7896f148206ec522407180362cc412b802705ea0176000819d046d009e00d80a102ba009c02740538462303c32b90850e8a159a009c00109ae1bec0098543028a07dc10682f5142a051c52587cf12de2e5c4ba893d16c62e34013804f02a24c845228a410bca290c512807121de138a027c001003602845c3839707564c7401b86070161009e00087cf12de2d8c00d835d210a2d9c2bc874500471764144401b8002006c1818023004e265402781ab2356420c07481230196096c0638053000246ac8418123211603940d580e90dde2f1c076841480a7130c000404f809e009c00d831501b5013e00080230086256c00d802700d6056c31a82b10606013c2cf86cd027d013e000801b004e008c021815b0c6a0ac44ca8303046a0184360813e804f000400d804f0046009c02980150efe02ca029c0230036013c02e87f700a6040405a8072804f000400d802704c6008c18180a901920004158821f23420f32064c01b009e03cc08d40a98002013c00d8303004e1bb41318ad7056225ec3d0835d00ba008c3fb8053020217745b3405d8002013c0138bbb0275013e013801b060603da013c01b004e014c0118043009e) (ReplayFast.packedGroup 6 0x1d47ad88d50316093c8688eaa803b000c3a0801b0c923ec402982f5009e0d74074802316cd00164308a7b0e6a347c6f485e508a5000600587d112de2d8c0018001003e001c4da90e714c6297431d85330aca25d449e88fb11fe006c197801d0bba14347f88d1f01de258403387350476004c06f88e3139e00140b48cf502da2c34217401f8a66000c00d801d0fa225b459c896f16c623fc001865b0bba3fcc857824f21ce062c25c802120d5007605882f30a22041432581af06fe4f7c03f8bc1001a049c0668337012a13e2006c111028630b41b1400b942a003400587d112da2ce4525801d08f6098200ec2e9001a002c52187d112da2ce400d8975127a25bc4a2832f21a2289474f8a4508f61d2c81186070c763234448804b005e211c39b88ab11ea07e2008c0190dde052451f8bc1011603aa006c00b0fa225d449e80030036004450c8a21102e4d7450d8c730d36181c20f91450a2200c400640118006006c08680ad14961f440188a4508f6290c006c96d167225d449e90d1133a027a005ca150016000c324874102421c043e88977110225b45f08b3912ea24f4476884d12de23ec5b1865b0036344c012803100ea01447ad88d521a2216c439800d003a26fc4ff801100ee00ec00f8813077226043f9805500d1007e3e8801f12da2ce4868897910a225d4426896f16c61a64407828f1e460ef401a85e10fe5007e4b68b3912ea213440888150d320eec147401d80360cbc4af91ef2036144c305876301323cac725400d800e269487889a08017000c000c741003619240948d3b18ae22ec006800100164222001c0ab00d6000a007c01b0162003c3278007024608c40e985870106023c0428226800700744ad801f0f9e26044b7896d16c62ce40a88113000617842ee83771442286c010c03f10a9000e013801d12b6000c00f89810f9e25bc5b1815102262e5c4b68b39128a29145258a41004242dc31a8e1100de06347d0885511e200ac512874b19123f545c18fc10e1500ae1f5801b050e0bcc370805f0876058c95d86bb07c2140c5d04027803a256c4c087cf12de2d8c0a88b97128a0764010c11312b629145258a41216e18d41258fa110aa03dc478800502ce123200fc01d12b6001c00f89951a3e00843e8896f16c61fc40898b9712da2ce452089c3148a292c0378106804300744ad8007003e265468f85d90006006c17480a723ee0464328837f0065007e00186e3003a256c4c0835d01fd00760018691000e1c0400e87cf12de25d44b6897716c621344768b391102007c4ca8027004204d45108a17137a019481d88d51422038c4fe8011006200b43f787f10bc220f442c888d10e200ec1dc83bd102600ac916402d8e720044057885911ee21c475b803b0cd244f41dd9072803b000c003801f132a1f444b6801d003602c400787010d220374099807a803f2cc4001401d803603b4016401581ea1b8490a81b51e0a10d41bf400f8c9e147c8fb8122800701ac007895b002a001c00f8003132a016449b4003803e003c990895b002a001c00d80b1065e14cc4ca80390faa24dc6f48ca712de25d44b685e10bc60d741bb8189172e251449e8b3910aa2164065866b11be018c01b89cf14ba26d4531818d25fe146400e805b0006011405e83fa806f012401f8a56803f003c990895b002a001c01b89950faa24dc4c0837712ea25b44bb8113127a2f84440801f009a28844e78a5d136a16a4531852f1462179497f853b163620f48248a7a809b00dc00a8007132a1f544b78b97001e2914520804d18f6285200fc015001e256c01b8007132a1f544b68b3912de2e5c49b932105e6007c7d08a4b009b005400389950faa25b459c8975127a2e344ad898106ee4c845228a15009a290a01bc00f2642256c00a80070a660ba44ca87d5126e26044b7896d172e2ce404b801fa642256c5268a55149e4c4c08e8db8801f1c0400a8007001e00dc013801f00ba1f3c010896f12da268c50b8a19137a28447e8805902dd017600380151442273c52a8a5d136a030451885dd26fe213c7af863307f20fc4036806712de25d44b69047172e213449e8be10cda3b548188b11015e29ea013c01b00a60bd40134037801e1c0400a8007132a117c4b7897512da24f459c803700b224dc8a5824f0042288404d8a1680b302245a0403785e6009a007c01b001e00540168701000e265422f896d006e01d202ac249049a44f2028c007139e26d4518812d141d012646a86da806f0054003899508be25bc4b68b3912ea24f447d801b006e452c512835d0282292a01bcb970bc6289452089c314961d2c78c86da805b02c417480c3014203a49cb8cf10279003e00a80dd003600b428f80b11de20234704818327be003c0788dd9027e489c02887b1036213ac200402d8a3e02c406180a101d202549cb80550452020200ac015003600240218014804314342ee801b065e1f3c5b38d1912de0de41bb88ff16c623ec7f887ef0972008442288f511123f3c1e58116802b00b4990895b00b2076400380150f9e26044b7897512da2e345cb8b63128a24f459c815100ba044c2ee85e506ee008447a803700e6012433583f1194e056c246816701ed00de297803714a90126016895b00b200544c081d90f9e25bc02e837716c605442f2896d167225d449e8b8d264201cc03880a30e96))) (q (q (ReplayFast.packedGroup 4 0x1c00d80b100020c0c005811b1329002e0058001000e2d1403080030606006c0588007132a00640728139024239cc0ad83971679003609880a917820484006400b8002000c003801b00222652000c021003a002c3e88003000225b459c896f16c623fc32d8031000a28842ee8d1f03161cb41f74005803e001450d4021803a002c3e88003000225bc5b1896d0482191c003801b01621b5c0088f5302ae03a4014808b0196062401089b5139e283c58681b904ce1ae495d8d8d0047039c1aa40218dae055c7a9802902062ce4522801f807e03f439a9038803b0004001801d0006006c00ac6d70c8e02c40aa82f500ae074c07c8ca115e6005435b80a91b1a0d5200ec10f0035002e00180010016003e02086470dae1ddc1608b9903ba1ad2005c00f000100162ee8ff3215e01e40c54001803a002c0008a4b0fa225bc299896d17c22ce45b1801f01921f444b68b39017625bc5b190e712ea24f431d90210ede0e84002401f8fa225bc5b190e7000e14cc4bc885112da2f8459c8975109a000c32d89af14ae28ac86890230a161e2448c809310c20ddc61388db130242fc1cb801f1392015409780b9016e2fec7e5842b07f9007e003801b0162006400980e505f500765258701001600043e8896f11fe25b459c8b6321ce00742ee8ff3215e) (ReplayFast.packedGroup 3 0x7408a86211985005e009800113861b3c5204013802601040064013802602940004013828a003600d81250032000400d800d01b21b2436380c502220352006c00d026e0002006c00d003e008401285dd0a1a000435f801901f2001c00b8121003602c408080f300260274318806326c603bc4a08c5313220e5c5a280612042056a012c001008e2862010c0190222006a006c019003e000435f80070036040407987c50c964d8c006401f8032000400d8011026d00760458109178203ea00cc1470003006400d8009000100660218000801725b459c8be101ae006c00a80d100071b5c05884cb07561402000c0ab0006)) (q (ReplayFast.packedGroup 2 0x6400380130d22006c0078015132a00243e9896f11fe2d8c00e8087000600143f7872d19ae10fc1f5812b031600f2002c0070026265400b87d312da2ce44b78b6311fe006432d85e30009007600b800d0036000435f81570c8e02c456b810b01d200a41d580228033006c058800d002e00047a980e90d7e) (ReplayFast.packedGroup 1 0x34c00d8125000e000c06d8315001a005c000800b0fa50006001800d0002006c120801101aa1b4c062400380021afc00b800d02ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  intro h32 h44 h48 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3204,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z990,Z4104,Z990,Z990⟩,Z1720,(R Z2378 u112 112)⟩,⟨⟨Z454,Z3437,Z454,Z454⟩,(R u71 Z1144 71),Z1850,Z2580⟩,⟨⟨(R Z632 u69 69),Z3710,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R u91 Z1374 91) u123 123),(R u120 Z2040 120),Z2700⟩,⟨⟨(R u65 Z834 65),Z3874,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1513,(R Z2217 u123 123),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3257,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1032,Z4122,Z1032,Z1032⟩,Z1748,Z2424⟩,⟨⟨Z501,Z3506,Z501,Z501⟩,(R (R Z1210 u72 72) u96 96),Z1892,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3749,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1410 91),(R u121 Z2096 121),Z2745⟩,⟨⟨Z876,Z4020,Z876,Z876⟩,(R u32 Z1544 32),(R Z2271 u112 112),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3322,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),(R (R Z4140 u48 48) u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1786,(R u57 Z2505 57)⟩,⟨⟨(R Z553 u44 44),Z3589,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1261 121),(R u70 Z1940 70),Z2649⟩,⟨⟨(R u71 Z717 71),Z3793,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R (R Z2141 u44 44) u58 58),(R u120 Z2780 120)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4039,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R (R u32 Z1610 32) u64 64),Z2306,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z417,Z3382,Z417,Z417⟩,⟨(R u70 Z1102 70),Z4160,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1830,Z2548⟩,⟨⟨(R Z601 u5 5),Z3641,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1319 u122 122),(R u7 Z1976 7),(R u120 Z2679 120)⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3835,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R u32 Z1483 32),(R Z2168 u122 122),Z2804⟩,⟨⟨Z963,Z4058,Z963,Z963⟩,(R u65 Z1681 65),Z2337,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z4108,Z999,Z999⟩,Z1725,Z2393⟩,⟨⟨Z463,Z3446,Z463,Z463⟩,(R u71 Z1152 71),Z1866,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3716,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1388 32),Z2064,Z2707⟩,⟨⟨Z845,Z3878,Z845,Z845⟩,Z1525,(R Z2222 u123 123),Z2843⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3261 u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1039,Z4126,Z1039,Z1039⟩,Z1754,(R Z2430 u112 112)⟩,⟨⟨(R u91 Z510 91),Z3519,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1226 57),(R Z1902 u69 69),Z2626⟩,⟨⟨Z682,Z3771,Z682,Z682⟩,Z1417,(R u121 Z2104 121),(R Z2751 u125 125)⟩,⟨⟨Z884,(R (R Z4024 u48 48) u112 112),Z884,Z884⟩,(R u91 Z1571 91),Z2276,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3331,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),(R (R Z4145 u48 48) u112 112),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1796 u67 67),(R u121 Z2519 121)⟩,⟨⟨Z568,Z3611,Z568,Z568⟩,Z1277,(R u70 Z1947 70),Z2656⟩,⟨⟨(R u71 Z726 71),Z3810,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,Z2147,Z2784⟩,⟨⟨(R u91 Z929 91),Z4043,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1644 1),Z2315,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z431,Z3388,Z431,Z431⟩,⟨(R u7 Z1113 7),Z4167,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1834,Z2560⟩,⟨⟨Z610,Z3653,Z610,Z610⟩,(R u91 Z1351 91),(R u71 Z1991 71),Z2683⟩,⟨⟨(R u1 Z800 1),Z3841,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,(R (R Z2191 u44 44) u59 59),Z2819⟩,⟨⟨Z976,Z4078,Z976,Z976⟩,Z1687,(R Z2351 u48 48),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3232 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨Z1003,Z4113,Z1003,Z1003⟩,Z1733,Z2398⟩,⟨⟨(R Z471 u66 66),Z3483,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1158,(R Z1876 u5 5),Z2594⟩,⟨⟨(R u6 Z651 6),Z3722,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1392 32),(R u57 Z2074 57),(R Z2726 u61 61)⟩,⟨⟨Z856,Z3882,Z856,Z856⟩,(R Z1530 u96 96),Z2257,Z2847⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u120 Z3295 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z4131,Z1048,Z1048⟩,(R Z1769 u3 3),Z2488⟩,⟨⟨(R u91 Z519 91),Z3555,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1915 6),Z2636⟩,⟨⟨(R u7 Z695 7),Z3778,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,Z2112,Z2759⟩,⟨⟨(R Z894 u66 66),Z4029,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1576,Z2289,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3339,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4150,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u44 44),(R u121 Z2528 121)⟩,⟨⟨Z576,Z3619,Z576,Z576⟩,(R Z1294 u58 58),Z1952,Z2663⟩,⟨⟨(R u71 Z732 71),Z3818,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2154,Z2788⟩,⟨⟨Z937,Z4049,Z937,Z937⟩,(R u1 Z1655 1),(R Z2325 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z440,Z3415,Z440,Z440⟩,(R u7 Z1122 7),Z1838,(R Z2566 u58 58)⟩,⟨⟨Z618,Z3661,Z618,Z618⟩,(R u91 Z1359 91),(R u71 Z1999 71),Z2687⟩,⟨⟨(R u1 Z811 1),Z3860,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1492 32),Z2198,Z2824⟩,⟨⟨Z980,Z4083,Z980,Z980⟩,Z1701,Z2361,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z3237 u59 59) u61 61),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1022,Z4117,Z1022,Z1022⟩,(R Z1743 u66 66),Z2419⟩,⟨⟨Z478,Z3498,Z478,Z478⟩,(R (R Z1186 u8 8) u56 56),Z1884,Z2613⟩,⟨⟨(R u70 Z667 70),Z3739,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1403 91),(R u57 Z2081 57),Z2736⟩,⟨⟨(R Z866 u2 2),Z3886,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u32 Z1536 32),Z2264,(R u120 Z2887 120)⟩⟩,⟨⟨⟨Z368,Z3318,Z368,Z368⟩,⟨(R Z1055 u69 69),Z4135,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1778,(R u57 Z2497 57)⟩,⟨⟨Z538,Z3566,Z538,Z538⟩,(R u121 (R u91 Z1255 91) 121),(R u6 Z1924 6),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3786,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u61 61),Z2126,Z2770⟩,⟨⟨Z898,Z4034,Z898,Z898⟩,(R u32 Z1590 32),(R Z2301 u61 61),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3375,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4155,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2537⟩,⟨⟨Z580,Z3629,Z580,Z580⟩,Z1309,(R u7 Z1968 7),Z2675⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3824,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R Z1479 u125 125),(R Z2164 u122 122),(R u120 Z2793 120)⟩,⟨⟨Z951,Z4054,Z951,Z951⟩,(R u65 Z1673 65),Z2329,Z3095⟩⟩,⟨⟨⟨Z448,Z3427,Z448,Z448⟩,(R u7 Z1129 7),Z1846,Z2571⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1370 91) u123 123),(R u71 Z2004 71),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z826 65),Z3864,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1497 32),Z2205,(R u120 Z2834 120)⟩,⟨⟨Z984,Z4088,Z984,Z984⟩,Z1710,Z2372,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3205 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z992,(R (R Z4105 u48 48) u112 112),Z992,Z992⟩,Z1721,(R Z2379 u112 112)⟩,⟨⟨Z457,Z3441,Z457,Z457⟩,(R u71 Z1146 71),Z1851,Z2583⟩,⟨⟨Z633,Z3712,Z633,Z633⟩,Z1375,(R u120 Z2043 120),Z2703⟩,⟨⟨(R u65 Z835 65),Z3875,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,(R Z2219 u123 123),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3258 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4123,Z1034,Z1034⟩,Z1749,Z2425⟩,⟨⟨(R u91 Z503 91),Z3509,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1216,Z1895,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3756,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1411 91),(R u121 Z2098 121),(R Z2747 u125 125)⟩,⟨⟨Z878,Z4021,Z878,Z878⟩,Z1549,(R Z2272 u112 112),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3323,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),(R (R Z4141 u48 48) u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1789,(R u57 Z2506 57)⟩,⟨⟨Z556,Z3591,Z556,Z556⟩,Z1269,(R u70 Z1941 70),Z2650⟩,⟨⟨(R u71 Z720 71),Z3801,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R Z2142 u58 58),(R u120 Z2781 120)⟩,⟨⟨Z925,(R (R Z4040 u48 48) u112 112),Z925,Z925⟩,(R (R u32 Z1612 32) u64 64),Z2307,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4161,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,Z2551⟩,⟨⟨(R Z602 u5 5),Z3642,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),(R u7 Z1977 7),(R u120 Z2680 120)⟩,⟨⟨Z792,Z3837,Z792,Z792⟩,(R u32 Z1484 32),(R Z2169 u122 122),Z2806⟩,⟨⟨Z964,Z4060,Z964,Z964⟩,(R u65 Z1682 65),Z2339,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3210 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z4110,Z1000,Z1000⟩,Z1727,Z2394⟩,⟨⟨Z466,Z3469,Z466,Z466⟩,(R u71 Z1153 71),Z1869,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3718,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R u57 Z2067 57),(R Z2721 u61 61)⟩,⟨⟨Z847,Z3879,Z847,Z847⟩,Z1526,Z2251,Z2844⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3263 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4127,Z1041,Z1041⟩,Z1760,(R Z2431 u112 112)⟩,⟨⟨(R u91 Z512 91),Z3524,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1234 57),(R Z1904 u69 69),Z2630⟩,⟨⟨Z686,Z3773,Z686,Z686⟩,Z1421,(R u121 Z2106 121),(R Z2752 u125 125)⟩,⟨⟨Z886,Z4025,Z886,Z886⟩,(R u91 Z1572 91),Z2278,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3333,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),(R (R Z4146 u48 48) u112 112),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1797 u67 67),(R u121 Z2522 121)⟩,⟨⟨Z569,Z3613,Z569,Z569⟩,(R Z1291 u58 58),(R u70 Z1949 70),Z2657⟩,⟨⟨(R u71 Z727 71),Z3811,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,Z2148,Z2785⟩,⟨⟨Z931,Z4045,Z931,Z931⟩,(R u1 Z1647 1),Z2317,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z433,Z3390,Z433,Z433⟩,(R u7 Z1116 7),Z1835,(R Z2562 u58 58)⟩,⟨⟨Z612,Z3654,Z612,Z612⟩,(R u91 Z1353 91),(R u71 Z1993 71),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R (R Z2193 u44 44) u59 59),Z2820⟩,⟨⟨Z977,Z4079,Z977,Z977⟩,Z1693,(R Z2353 u48 48),Z3158⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z3233 u59 59) u61 61) u64 64),Z187,Z187⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,Z1736,Z2399⟩,⟨⟨(R Z472 u66 66),Z3488,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1163,Z1880,Z2597⟩,⟨⟨(R u6 Z653 6),Z3733,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1393 32),(R u57 Z2076 57),Z2729⟩,⟨⟨Z858,Z3883,Z858,Z858⟩,(R Z1531 u96 96),Z2258,Z2849⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u120 Z3301 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),(R (R Z4132 u48 48) u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,(R u57 Z2490 57)⟩,⟨⟨(R Z522 u67 67),Z3557,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 Z1249 121),(R u6 Z1918 6),Z2639⟩,⟨⟨(R u7 Z697 7),Z3780,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,Z2117,Z2760⟩,⟨⟨(R Z895 u66 66),Z4030,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u91 Z1578 91),(R Z2297 u61 61),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3341,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),Z4151,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1823 u44 44),(R u121 Z2529 121)⟩,⟨⟨Z577,Z3620,Z577,Z577⟩,(R Z1295 u58 58),Z1958,Z2667⟩,⟨⟨Z735,Z3820,Z735,Z735⟩,(R Z1476 u125 125),Z2156,(R u120 Z2790 120)⟩,⟨⟨(R u91 Z939 91),Z4051,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1656 1),(R Z2326 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3417,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1124 7),Z1839,(R Z2567 u58 58)⟩,⟨⟨Z619,Z3663,Z619,Z619⟩,(R u91 Z1360 91),(R u71 Z2000 71),Z2688⟩,⟨⟨Z814,Z3861,Z814,Z814⟩,(R u32 Z1493 32),Z2200,(R Z2829 u56 56)⟩,⟨⟨Z981,Z4084,Z981,Z981⟩,Z1704,Z2362,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3245,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z4118,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1744 u66 66),Z2420⟩,⟨⟨Z481,Z3500,Z481,Z481⟩,(R u120 Z1193 120),Z1886,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3742,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1404 91),(R u57 Z2083 57),Z2738⟩,⟨⟨Z872,Z4015,Z872,Z872⟩,(R u32 Z1537 32),Z2265,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3319,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z4137,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1780,(R u57 Z2499 57)⟩,⟨⟨(R Z550 u44 44),Z3568,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 (R u91 Z1257 91) 121),(R u6 Z1925 6),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3787,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1452 u61 61),Z2135,Z2771⟩,⟨⟨Z902,Z4036,Z902,Z902⟩,(R u32 Z1595 32),(R Z2302 u61 61),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3376,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1097 70),Z4156,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2541⟩,⟨⟨Z590,Z3632,Z590,Z590⟩,Z1312,(R u7 Z1971 7),Z2676⟩,⟨⟨Z766,Z3825,Z766,Z766⟩,(R Z1480 u125 125),Z2165,(R u120 Z2794 120)⟩,⟨⟨Z952,(R (R Z4055 u48 48) u112 112),Z952,Z952⟩,(R u65 Z1675 65),Z2334,Z3096⟩⟩,⟨⟨⟨Z450,Z3432,Z450,Z450⟩,(R u7 Z1130 7),Z1847,Z2573⟩,⟨⟨(R Z628 u69 69),Z3701,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1371 91) u123 123),Z2005,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z828 65),Z3866,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2209,(R u120 Z2835 120)⟩,⟨⟨Z986,Z4089,Z986,Z986⟩,(R Z1715 u2 2),Z2374,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3206 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z995,Z4106,Z995,Z995⟩,Z1722,(R Z2381 u112 112)⟩,⟨⟨Z459,Z3443,Z459,Z459⟩,(R u71 Z1148 71),Z1852,Z2586⟩,⟨⟨(R u6 Z635 6),Z3713,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1386 32),(R u120 Z2049 120),Z2704⟩,⟨⟨(R u65 Z837 65),Z3876,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,(R Z2220 u123 123),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3259 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,(R (R Z4124 u48 48) u112 112),Z1035,Z1035⟩,Z1751,Z2427⟩,⟨⟨Z504,Z3512,Z504,Z504⟩,(R u57 Z1223 57),(R Z1900 u69 69),Z2623⟩,⟨⟨(R u70 Z677 70),Z3757,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u121 Z2100 121),(R Z2748 u125 125)⟩,⟨⟨Z880,Z4022,Z880,Z880⟩,Z1550,(R Z2274 u112 112),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3325,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),(R (R Z4142 u48 48) u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1794 u67 67),Z2511⟩,⟨⟨Z557,Z3593,Z557,Z557⟩,Z1274,(R u70 Z1944 70),Z2651⟩,⟨⟨(R u71 Z721 71),Z3803,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,Z2144,(R u120 Z2782 120)⟩,⟨⟨(R u91 Z926 91),Z4041,(R u91 Z926 91),(R u91 Z926 91)⟩,(R (R u32 Z1613 32) u64 64),Z2309,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z424,Z3385,Z424,Z424⟩,⟨Z1105,Z4165,Z1105,Z1105⟩,Z1832,Z2553⟩,⟨⟨Z607,Z3645,Z607,Z607⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2681⟩,⟨⟨(R u1 Z795 1),Z3839,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),Z2170,Z2817⟩,⟨⟨Z973,Z4061,Z973,Z973⟩,(R u65 Z1684 65),Z2346,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,Z4111,Z1001,Z1001⟩,Z1730,Z2395⟩,⟨⟨(R Z468 u66 66),Z3470,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1155 71),(R Z1874 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3719,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u57 Z2070 57),(R Z2722 u61 61)⟩,⟨⟨Z849,Z3880,Z849,Z849⟩,(R Z1528 u96 96),Z2252,Z2845⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3291,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4129,Z1043,Z1043⟩,Z1763,(R Z2432 u112 112)⟩,⟨⟨Z513,Z3547,Z513,Z513⟩,(R u57 Z1235 57),Z1905,Z2632⟩,⟨⟨(R u7 Z688 7),Z3775,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1427 u96 96),(R u121 Z2107 121),Z2753⟩,⟨⟨Z889,Z4026,Z889,Z889⟩,(R u91 Z1573 91),Z2280,(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z391,Z3335,Z391,Z391⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1798 u67 67),(R u121 Z2523 121)⟩,⟨⟨Z574,Z3615,Z574,Z574⟩,(R Z1292 u58 58),(R u70 Z1950 70),Z2661⟩,⟨⟨(R u71 Z729 71),Z3816,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,Z2150,Z2786⟩,⟨⟨(R u91 Z933 91),Z4046,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1650 1),Z2320,Z3052⟩⟩,⟨⟨⟨Z434,Z3408,Z434,Z434⟩,(R u7 Z1118 7),Z1836,(R Z2563 u58 58)⟩,⟨⟨Z613,Z3656,Z613,Z613⟩,(R u91 Z1354 91),(R u71 Z1994 71),(R u120 Z2685 120)⟩,⟨⟨(R u1 Z806 1),Z3858,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R Z2194 u44 44) u59 59),Z2821⟩,⟨⟨Z978,Z4080,Z978,Z978⟩,Z1695,(R Z2355 u48 48),Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1013,(R (R Z4115 u48 48) u112 112),Z1013,Z1013⟩,(R Z1741 u66 66),Z2401⟩,⟨⟨(R Z473 u66 66),Z3491,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u32 Z1168 32),Z1881,Z2600⟩,⟨⟨(R u70 Z661 70),Z3735,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1394 32),(R u57 Z2078 57),Z2732⟩,⟨⟨Z860,Z3884,Z860,Z860⟩,(R Z1533 u96 96),Z2259,Z2850⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3313 u96 96) u112 112),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4133,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,(R u57 Z2493 57)⟩,⟨⟨Z527,Z3563,Z527,Z527⟩,(R u121 Z1251 121),(R u6 Z1920 6),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3782,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2122,Z2761⟩,⟨⟨(R Z896 u66 66),Z4031,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u91 Z1579 91),(R Z2299 u61 61),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3372,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1091 70),Z4152,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1824 u44 44),(R u121 Z2531 121)⟩,⟨⟨Z578,Z3623,Z578,Z578⟩,Z1306,(R u7 Z1965 7),(R Z2673 u56 56)⟩,⟨⟨(R u32 Z745 32),Z3821,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1477 u125 125),Z2158,(R u120 Z2791 120)⟩,⟨⟨(R u91 Z942 91),Z4052,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1661,(R Z2327 u125 125),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3424,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1126 7),Z1841,Z2568⟩,⟨⟨Z622,Z3670,Z622,Z622⟩,(R u91 Z1362 91),(R u71 Z2002 71),Z2689⟩,⟨⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1494 32),Z2201,(R Z2830 u56 56)⟩,⟨⟨Z982,Z4085,Z982,Z982⟩,Z1705,Z2363,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3246,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z4120,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1745 u66 66),Z2421⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3501,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u120 Z1196 120),Z1889,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3743,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1405 91),Z2086,Z2739⟩,⟨⟨Z873,Z4016,Z873,Z873⟩,(R u32 Z1538 32),Z2269,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3320,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,Z1783,(R u57 Z2502 57)⟩,⟨⟨(R Z551 u44 44),Z3569,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1935 70),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3789,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u61 61),(R (R Z2138 u44 44) u58 58),(R Z2776 u56 56)⟩,⟨⟨Z905,Z4037,Z905,Z905⟩,(R u32 Z1601 32),Z2303,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3378,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4157,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,Z2545⟩,⟨⟨Z596,Z3633,Z596,Z596⟩,(R Z1317 u122 122),(R u7 Z1973 7),Z2677⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3830,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1481,(R Z2166 u122 122),Z2796⟩,⟨⟨Z954,Z4056,Z954,Z954⟩,(R u65 Z1676 65),Z2335,Z3097⟩⟩,⟨⟨⟨Z451,Z3433,Z451,Z451⟩,(R u71 Z1139 71),Z1848,Z2577⟩,⟨⟨(R Z630 u69 69),Z3707,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 Z1372 91) u123 123),(R (R (R Z2035 u8 8) u48 48) u56 56),Z2693⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2211,(R u120 Z2836 120)⟩,⟨⟨Z988,Z4102,Z988,Z988⟩,(R Z1716 u2 2),(R Z2376 u112 112),Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3207 u122 122) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z998,Z4107,Z998,Z998⟩,Z1724,Z2382⟩,⟨⟨Z460,Z3445,Z460,Z460⟩,(R u71 Z1150 71),Z1860,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3715,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1387 32),(R (R Z2059 u72 72) u112 112),Z2706⟩,⟨⟨Z840,Z3877,Z840,Z840⟩,Z1517,(R Z2221 u123 123),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3260 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4125,Z1037,Z1037⟩,Z1752,(R Z2429 u112 112)⟩,⟨⟨(R u91 Z506 91),Z3517,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1225 57),(R Z1901 u69 69),Z2624⟩,⟨⟨(R u70 Z679 70),Z3763,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u121 Z2102 121),(R Z2750 u125 125)⟩,⟨⟨Z882,Z4023,Z882,Z882⟩,(R Z1560 u27 27),(R Z2275 u112 112),(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3328,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),(R (R Z4144 u48 48) u112 112),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1795 u67 67),(R u121 Z2516 121)⟩,⟨⟨Z563,Z3596,Z563,Z563⟩,Z1275,(R u70 Z1946 70),Z2655⟩,⟨⟨(R u71 Z723 71),Z3806,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,Z2145,(R u120 Z2783 120)⟩,⟨⟨Z928,Z4042,Z928,Z928⟩,Z1640,Z2311,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z425,Z3386,Z425,Z425⟩,⟨Z1110,Z4166,Z1110,Z1110⟩,Z1833,Z2554⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,(R u91 Z1350 91),(R u71 Z1988 71),Z2682⟩,⟨⟨(R u1 Z798 1),Z3840,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2181,Z2818⟩,⟨⟨Z975,Z4062,Z975,Z975⟩,(R u65 Z1685 65),Z2348,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3231,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1002,Z4112,Z1002,Z1002⟩,Z1731,Z2396⟩,⟨⟨(R Z469 u66 66),Z3472,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1156 71),(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3721,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u57 Z2072 57),(R Z2725 u61 61)⟩,⟨⟨Z854,Z3881,Z854,Z854⟩,(R Z1529 u96 96),Z2253,Z2846⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u120 Z3292 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1045,Z4130,Z1045,Z1045⟩,(R Z1768 u3 3),(R Z2433 u112 112)⟩,⟨⟨(R u91 Z516 91),Z3550,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1237 u27 27),(R u6 Z1912 6),Z2633⟩,⟨⟨(R u7 Z694 7),Z3776,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R u121 Z2109 121),Z2758⟩,⟨⟨(R Z892 u66 66),Z4027,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1575,Z2283,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3337,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4148,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨Z575,Z3616,Z575,Z575⟩,(R Z1293 u58 58),(R u70 Z1951 70),Z2662⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2152,Z2787⟩,⟨⟨(R u91 Z935 91),Z4047,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1653 1),(R Z2323 u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z437,Z3412,Z437,Z437⟩,(R u7 Z1120 7),Z1837,(R Z2565 u58 58)⟩,⟨⟨Z616,Z3658,Z616,Z616⟩,(R u91 Z1356 91),(R u71 Z1997 71),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z809 1),Z3859,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1491,(R (R Z2195 u44 44) u59 59),Z2823⟩,⟨⟨Z979,(R (R Z4082 u48 48) u112 112),Z979,Z979⟩,Z1696,Z2360,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3236 u59 59) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1019,Z4116,Z1019,Z1019⟩,(R Z1742 u66 66),(R Z2404 u48 48)⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,(R u32 Z1174 32),Z1883,Z2606⟩,⟨⟨(R u70 Z664 70),Z3737,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R u57 Z2080 57),Z2733⟩,⟨⟨Z863,Z3885,Z863,Z863⟩,Z1534,Z2263,Z2858⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3317,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1054 u69 69),Z4134,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1777,(R u57 Z2496 57)⟩,⟨⟨Z532,Z3564,Z532,Z532⟩,(R u121 Z1252 121),(R u6 Z1923 6),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3784,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u61 61),Z2124,Z2762⟩,⟨⟨(R Z897 u66 66),Z4032,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1584 u96 96),(R Z2300 u61 61),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4153,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1825 u44 44),(R u121 Z2532 121)⟩,⟨⟨Z579,Z3627,Z579,Z579⟩,Z1307,(R u7 Z1967 7),(R u120 Z2674 120)⟩,⟨⟨(R u32 Z751 32),Z3823,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1478 u125 125),Z2161,(R u120 Z2792 120)⟩,⟨⟨(R Z947 u67 67),Z4053,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u65 Z1670 65),(R Z2328 u125 125),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3425,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1127 7),Z1842,Z2570⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,(R u91 Z1365 91),(R u71 Z2003 71),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1496 32),Z2203,(R u120 Z2833 120)⟩,⟨⟨Z983,Z4087,Z983,Z983⟩,Z1707,Z2365,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3247,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1031,Z4121,Z1031,Z1031⟩,Z1746,Z2422⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3505,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u120 Z1202 120),Z1890,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3746,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1409 91),(R u121 Z2093 121),Z2742⟩,⟨⟨Z875,Z4018,Z875,Z875⟩,(R u32 Z1543 32),(R Z2270 u112 112),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3321,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z4139,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨(R Z552 u44 44),Z3570,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1260 121),(R u70 Z1938 70),Z2647⟩,⟨⟨(R u71 Z714 71),Z3791,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),(R (R Z2140 u44 44) u58 58),(R Z2777 u56 56)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4038,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R (R u32 Z1609 32) u64 64),Z2304,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3380,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z4159,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,Z2547⟩,⟨⟨Z599,Z3635,Z599,Z599⟩,(R Z1318 u122 122),(R u7 Z1974 7),(R u120 Z2678 120)⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3833,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R u32 Z1482 32),(R Z2167 u122 122),Z2797⟩,⟨⟨Z955,Z4057,Z955,Z955⟩,(R u65 Z1679 65),Z2336,Z3098⟩⟩,⟨⟨⟨Z453,Z3434,Z453,Z453⟩,(R u71 Z1142 71),Z1849,Z2579⟩,⟨⟨(R Z631 u69 69),Z3708,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u91 Z1373 91) u123 123),Z2038,Z2697⟩,⟨⟨(R u65 Z832 65),Z3873,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,Z2214,(R u120 Z2837 120)⟩,⟨⟨Z989,Z4103,Z989,Z989⟩,(R Z1718 u2 2),(R Z2377 u112 112),Z3200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
