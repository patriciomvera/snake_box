import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326223) (lf 286725) (lf 286725)) (node (lf 819750800968704134) (lf 128653061865496) (lf 819750800968704134) (lf 819750800968704134)) (lf 56629748359235) (lf 12986944728738600452128)) (node (node (lf 1187977) (lf 3178821) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 123159530176596) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 57731273498665)) (node (node (lf 7896026202252887867526) (lf 3309935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772813337) (lf 990910679573217428) (lf 69826438324327)) (node (node (lf 6375858207) (lf 10201653272) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 68725987057755) (lf 1153058409375531192))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 11275305000) (lf 128104447402149) (lf 128104447402149)) (lf 1035945575462789254) (lf 9445746397716005191840)) (node (node (lf 14161240211) (lf 3440975) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 125358956118106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6376005711) (lf 136904835915977)) (node (node (lf 119309428007063) (lf 3441021) (lf 119309428007063) (lf 119309428007063)) (lf 8120639513) (lf 999917878962176150) (lf 140203773485287)) (node (node (lf 2214830105) (lf 15436144742) (lf 2214830105) (lf 2214830105)) (lf 96114251522628260181950494) (lf 121510733455517) (lf 8523735135))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841543503907) (lf 116560447045686) (lf 25841543503907) (lf 25841543503907)) (lf 119311039013063) (lf 130307497681093)) (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112755220) (lf 139653278580836) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 8781650092566125297862) (lf 61030211084363)) (node (node (lf 102814874558611) (lf 11275378728) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424494424216) (lf 123709622493337) (lf 17248919785)) (node (node (lf 29140078338083) (lf 12482723857) (lf 29140078338083) (lf 29140078338083)) (lf 4094042145) (lf 52232909938719) (lf 17249018081))) (node (node (node (lf 9961593105864873607174) (lf 3473719) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 126456320278586) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769480) (lf 13208364209916567142438)) (node (node (lf 47832446984211) (lf 3457381) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973103861782) (lf 14698602707) (lf 68726792478821)) (node (node (lf 10537361557) (lf 15033475168) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 122610379350219) (lf 1728691)) (node (node (lf 1368103) (lf 15704662122) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 122610245099679) (lf 3211529)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (lf 47834057990211) (lf 141302345490653)) (node (node (lf 1204243) (lf 3342661) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 66527500738633)) (node (node (lf 18143619768341) (lf 3375481) (lf 18143619768341) (lf 18143619768341)) (lf 8120639543) (lf 1761367) (lf 69826438291503)) (node (node (lf 14966595743) (lf 12214919222) (lf 14966595743) (lf 14966595743)) (lf 103916332482716) (lf 53332555767885) (lf 1024059))) (node (node (node (lf 319495) (lf 3391779) (lf 319495) (lf 319495)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (lf 40136939708425) (lf 15504023779)) (node (node (lf 46730922074131) (lf 3375445) (lf 46730922074131) (lf 46730922074131)) (node (lf 797232803100295312) (lf 14630748250) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449862223) (lf 15638241481)) (node (node (lf 119309428072601) (lf 3441023) (lf 119309428072601) (lf 119309428072601)) (lf 136901614297269) (lf 123709622509781) (lf 140203773485231)) (node (node (lf 123705863954589) (lf 16644104312) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866543) (lf 995415378645057692) (lf 141304358887647))) (node (node (node (lf 630829) (lf 3178801) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 125356540198966) (lf 129205167038635) (lf 129205167038635)) (lf 119310502125705) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3277151) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447589) (lf 139653412798566) (lf 103916265447589) (lf 103916265447589)) (lf 12396576851988690042896) (lf 130307900334251)) (node (node (lf 120407194820755) (lf 12214902838) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559979) (lf 136904298930377) (lf 17248886993)) (node (node (lf 55528894308389) (lf 14228267092) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969645944864) (lf 105785658223678075989245982) (lf 3195139))) (node (node (node (lf 1302663) (lf 3277117) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 139650460008506) (lf 11879686309) (lf 11879686309)) (lf 12175328519692063703115) (lf 131407277777095)) (node (node (lf 87421443301523) (lf 3408231) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091751) (lf 1744981) (lf 68726792429613)) (node (node (lf 12684894365) (lf 15436128358) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 121510733373595) (lf 206716307046456)) (node (node (lf 56628003282983) (lf 17046683665) (lf 56628003282983) (lf 56628003282983)) (lf 97926681079912863791333380) (lf 140202699579551) (lf 3326217)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 116559507521576) (lf 57727649128487) (lf 57727649128487)) (lf 98531217785703672605851654) (lf 141302345490641)) (node (node (lf 10134659219) (lf 3375433) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 123159664394326) (lf 16040452267) (lf 16040452267)) (lf 14832771277) (lf 13282196222757233557544)) (node (node (lf 10330428896601853558792) (lf 3473785) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825639465) (lf 188022327394326) (lf 17114718443)) (node (node (lf 12819095703) (lf 14228185172) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 68725987057693) (lf 876635))) (node (node (node (lf 1368199) (lf 3162407) (lf 1368199) (lf 1368199)) (node (lf 128104447385737) (lf 125356405981236) (lf 128104447385737) (lf 128104447385737)) (lf 12101424440460528091144) (lf 1876069)) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856883) (lf 128657893703776) (lf 12550856883) (lf 12550856883)) (lf 14966989007) (lf 128108474212521)) (node (node (lf 7969822186296669536392) (lf 1106053) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 123709622509769) (lf 16040960233)) (node (node (lf 1008894837821505680) (lf 17046757502) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 860289795624386718) (lf 69825498701915) (lf 140754603065566))) (node (node (node (lf 1679505) (lf 3391797) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 12214829110) (lf 1417261) (lf 1417261)) (lf 119310502109321) (lf 1062975421309026468)) (node (node (lf 7822122132367603810436) (lf 3408225) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 846777897163571364) (lf 16644014200) (lf 846777897163571364) (lf 846777897163571364)) (lf 15101206735) (lf 131407411765419)) (node (node (lf 981871590655615122) (lf 13422862408) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 9150593986187843240136) (lf 1153052362330144976)) (node (node (lf 99517413531813) (lf 14630920282) (lf 99517413531813) (lf 99517413531813)) (lf 1450199766641705027) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 1695903) (lf 3408193) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 129207314800843) (lf 1071984270166999206)) (node (node (lf 118208171548823) (lf 3539303) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552530086) (lf 186922681532436) (lf 15906726093)) (node (node (lf 14832607389) (lf 16644087928) (lf 14832607389) (lf 14832607389)) (lf 4094074925) (lf 999920078253867210) (lf 141303956185305)) (node (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (lf 125908377247941) (lf 9371954918370892693662) (lf 3260685)))) (node (node (node (node (lf 565253) (lf 3473689) (lf 565253) (lf 565253)) (node (lf 89464347826474012186542088) (lf 125355600674856) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023060679) (lf 141302345474209)) (node (node (lf 10403111059) (lf 3539273) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906611405) (lf 128108608659625)) (node (node (lf 101715631349911) (lf 3219847) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119913) (lf 122609976631447) (lf 16040911055)) (node (node (lf 1318945) (lf 14630838362) (lf 1318945) (lf 1318945)) (lf 8523341879) (lf 123709890978005) (lf 8389500989))) (node (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 12080611380) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114912455614661) (lf 1603338648727093284)) (node (node (lf 83418980732527781374738436) (lf 3424599) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 136904835670185)) (node (node (lf 10404368998033204142098) (lf 1187973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 833265998702641304) (lf 119311441666201) (lf 16040927441)) (node (node (lf 1306066984232058915) (lf 12080021521) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1144019320927797406) (lf 69825498701903) (lf 140203706269886))) (node (node (node (lf 1417373) (lf 3522869) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 117660227125306) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443769540) (lf 61029808136231)) (node (node (lf 30238247673875) (lf 3539297) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163456660) (lf 8265082710607389065360) (lf 1071986469458493610)) (node (node (lf 4093878293) (lf 14362386518) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 9150593986187708924056) (lf 1153052362061512880)) (node (node (lf 810742502202318980) (lf 15302008932) (lf 810742502202318980) (lf 810742502202318980)) (lf 46734412128323) (lf 140202833862863) (lf 3514795))) (node (node (node (lf 139273) (lf 3547567) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 13422788680) (lf 3288719399) (lf 3288719399)) (lf 7315497035) (lf 1071983720075411622)) (node (node (lf 118209782145171) (lf 3309933) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 119311307415701) (lf 15906676941)) (node (node (lf 4228128799) (lf 17046741118) (lf 4228128799) (lf 4228128799)) (lf 8389107741) (lf 999919527894007962) (lf 140754200363224)) (node (node (lf 100617059377319) (lf 119856968712216) (lf 100617059377319) (lf 100617059377319)) (lf 1026937276964839556) (lf 53332689952801) (lf 3211535))))) (node (node (node (node (node (lf 286739) (lf 3522835) (lf 286739) (lf 286739)) (node (lf 1035923583082487942) (lf 136349643374616) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 47834058006599) (lf 1585320401457250336)) (node (node (lf 1319057) (lf 3195205) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 66527500755017)) (node (node (lf 7896026205551489900678) (lf 3342703) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136309) (lf 972894631594852500) (lf 61030076833871)) (node (node (lf 10805829787) (lf 11275395112) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 53332555816989) (lf 1040509))) (node (node (node (lf 1105927) (lf 3211553) (lf 1105927) (lf 1105927)) (node (lf 101716705222823) (lf 139649252048936) (lf 101716705222823) (lf 101716705222823)) (lf 1035945575865442438) (lf 9445746397716005126304)) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 126458467762266) (lf 11879702701) (lf 11879702701)) (lf 7449747535) (lf 136904835915945)) (node (node (lf 88520954912905) (lf 3506557) (lf 88520954912905) (lf 88520954912905)) (lf 66524279021593) (lf 972895731106496662) (lf 131407411994831)) (node (node (lf 6509830173) (lf 15704342535) (lf 6509830173) (lf 6509830173)) (lf 105015911309487) (lf 123709890928845) (lf 8523735103))) (node (node (node (lf 7379382255801213173892) (lf 3506473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380318609451) (lf 117659958689846) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 128107132035271) (lf 125909316706469)) (node (node (lf 117108525670547) (lf 3195229) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363464596172608667668) (lf 128658296356966) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1712209) (lf 131407546245347)) (node (node (lf 120407060603027) (lf 12080021509) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 136903762026697) (lf 15906709713)) (node (node (lf 55528894275619) (lf 12483436602) (lf 55528894275619) (lf 55528894275619)) (lf 11806195463340117327904) (lf 69825364418639) (lf 141304291852512))) (node (node (node (lf 1302673) (lf 3506487) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 128655343566906) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443753096) (lf 1612349146650951718)) (node (node (lf 47832447049751) (lf 3506533) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501730326) (lf 14430134419) (lf 59930565189709)) (node (node (lf 12684861595) (lf 15301640197) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 122610379350171) (lf 15168323762)) (node (node (lf 30239321546787) (lf 16644186232) (lf 30239321546787) (lf 30239321546787)) (lf 55531042054213) (lf 140202699612367) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 100066832859176) (lf 26940786663461) (lf 26940786663461)) (lf 56630687883331) (lf 123710025179345)) (node (node (lf 1543675923) (lf 3162439) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 14228095060) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 66527500738601)) (node (node (lf 13745439023113) (lf 3408249) (lf 13745439023113) (lf 13745439023113)) (lf 31339772715033) (lf 52232641372183) (lf 13503584176538450182190)) (node (node (lf 10671579287) (lf 12482723847) (lf 10671579287) (lf 10671579287)) (lf 103915929829532) (lf 68725987057749) (lf 1040491))) (node (node (node (lf 581639) (lf 3522851) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 117659824472116) (lf 97318121808009) (lf 97318121808009)) (lf 57729796874309) (lf 15772459235)) (node (node (lf 46731190509587) (lf 3391829) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 139652607492186) (lf 12282405043) (lf 12282405043)) (lf 100949364644900102929465414) (lf 15638241449)) (node (node (lf 6789122479188201341064) (lf 57349) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 119311441764553) (lf 140203773452495)) (node (node (lf 123705863954585) (lf 1015815) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 1008927826794610844) (lf 141304358887615))) (node (node (node (lf 9887797121271134814212) (lf 3211569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 126456051843126) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013061) (lf 1062977070778040516)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 136355146301546) (lf 103916265447573) (lf 103916265447573)) (lf 12396644407632502292496) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 12482723845) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 123709622395033) (lf 17248886961)) (node (node (lf 55528894341157) (lf 14362001425) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969377509408) (lf 123710025195735) (lf 3219847))) (node (node (node (lf 1433735) (lf 3277119) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 116561655005256) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 131407143526599)) (node (node (lf 100615582834835) (lf 3424615) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091735) (lf 51132995510293) (lf 13429720636300764741676)) (node (node (lf 14832378013) (lf 15704342533) (lf 14832378013) (lf 14832378013)) (lf 8389107771) (lf 122610245066955) (lf 25233924152)) (node (node (lf 56628540153895) (lf 17046839422) (lf 56628540153895) (lf 56628540153895)) (lf 117111747322053) (lf 9371954918371161194702) (lf 3178765)))) (node (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 117659019165736) (lf 26940786647049) (lf 26940786647049)) (lf 98531217821735768159698950) (lf 123709890961617)) (node (node (lf 10403094675) (lf 3408201) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 125358687682646) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 15638257893)) (node (node (lf 10330428900450345598984) (lf 3506553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825639449) (lf 1540282755446259734) (lf 16040943823)) (node (node (lf 14966579351) (lf 14362001415) (lf 14966579351) (lf 14966579351)) (lf 8523341883) (lf 68725718556749) (lf 876603))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 126455917625396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101532526851584983048) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 136354475212896) (lf 12282388627) (lf 12282388627)) (lf 16040730831) (lf 16712016073)) (node (node (lf 7969822190145161576584) (lf 139269) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280873) (lf 136904298930391) (lf 17248936173)) (node (node (lf 1008894837821472912) (lf 10200743953) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1144019321196298414) (lf 53332690001999) (lf 140754603065534))) (node (node (node (lf 1286277) (lf 3424565) (lf 1286277) (lf 1286277)) (node (lf 3288703019) (lf 139650191573046) (lf 3288703019) (lf 3288703019)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 7822230220957683957892) (lf 3440993) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846777897163571348) (lf 139654620758136) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432137) (lf 129207851638955)) (node (node (lf 1286173) (lf 14227767301) (lf 1286173) (lf 1286173)) (lf 105015911276715) (lf 8265118743802991411352) (lf 1153052362330144944)) (node (node (lf 125905692598437) (lf 15033171985) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 123710025162959) (lf 3416479))) (node (node (node (lf 1695919) (lf 3440961) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 119860593524939) (lf 8781695141208057757862)) (node (node (lf 118209782161559) (lf 3309929) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552530070) (lf 1531274456545656852) (lf 15906726061)) (node (node (lf 8117414157133615939732) (lf 1015813) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074909) (lf 999920078253867162) (lf 141303956185273)) (node (node (lf 88858040197222780681601030) (lf 102264782405656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 954875284611965060) (lf 1843297) (lf 3293453)))) (node (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 126455112319016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023109831) (lf 141302345441441)) (node (node (lf 12013723795) (lf 3162443) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 14362312790) (lf 1450033) (lf 1450033)) (lf 8707854109071898132676) (lf 16712016103)) (node (node (lf 119307817394327) (lf 3375485) (lf 119307817394327) (lf 119307817394327)) (lf 66524279119897) (lf 118211661586583) (lf 16040911023)) (node (node (lf 2214846489) (lf 15033491552) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 123709890977997) (lf 68726792364093))) (node (node (node (lf 79791760533807327459983364) (lf 3375401) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 139650057355316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119310502125765) (lf 13134568226422339960868)) (node (node (lf 86321931657363) (lf 3473751) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538661720085) (lf 128658162139236) (lf 33538661720085) (lf 33538661720085)) (lf 14966972615) (lf 9150634525732254580904)) (node (node (lf 10404369013426501156891) (lf 10200743941) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1116994424628740264) (lf 136903762043033) (lf 16040927409)) (node (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 4228358193) (lf 69825498701855) (lf 17249067257))) (node (node (node (lf 1679517) (lf 3359031) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 119859250413626) (lf 4094009381) (lf 4094009381)) (lf 7969930299079227113608) (lf 1612349146718330950)) (node (node (lf 47830433718291) (lf 3375461) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 14430150867) (lf 1062978719843958954)) (node (node (lf 6241361941) (lf 14630469637) (lf 6241361941) (lf 6241361941)) (lf 855787295844221098) (lf 1794139) (lf 1153051262549885104)) (node (node (lf 1026915284316102788) (lf 15435874321) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 55530505150531) (lf 140202833862815) (lf 3547567))) (node (node (node (lf 270353) (lf 3391811) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 139651399532616) (lf 4228259887) (lf 4228259887)) (lf 5436448837) (lf 1908841)) (node (node (lf 118209782210711) (lf 3342701) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 121510330671253) (lf 15906676909)) (node (node (lf 2080595991) (lf 1187847) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 1810525) (lf 140754200363192)) (node (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172896167501956) (lf 53332555735073) (lf 3244303))))) (node (node (node (node (node (lf 548883) (lf 3178773) (lf 548883) (lf 548883)) (node (lf 1035927981128999046) (lf 10201563160) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 56630151028807) (lf 1585320401323032608)) (node (node (lf 1450129) (lf 3227973) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 126458065109076) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 66527500754985)) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825655849) (lf 990909030104334484) (lf 61030076833839)) (node (node (lf 10805829783) (lf 12080701492) (lf 10805829783) (lf 10805829783)) (lf 103916332548268) (lf 68725718605909) (lf 1024107))) (node (node (node (lf 73735) (lf 3244321) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 100067638165556) (lf 97318121824393) (lf 97318121824393)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (node (lf 11879702697) (lf 128657491050586) (lf 11879702697) (lf 11879702697)) (lf 6375989319) (lf 128108608430249)) (node (node (lf 119307280490633) (lf 3359103) (lf 119307280490633) (lf 119307280490633)) (lf 101717107974313) (lf 999917878962077846) (lf 131407411994799)) (node (node (lf 6509830169) (lf 15704580202) (lf 6509830169) (lf 6509830169)) (lf 105015911309471) (lf 123709890928797) (lf 69826438225983))) (node (node (node (lf 7379454313395251101828) (lf 3522857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (lf 114912455614601) (lf 130307766132933)) (node (node (lf 117110136283283) (lf 3342685) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447603) (lf 136354877866086) (lf 103916265447603) (lf 103916265447603)) (lf 53331750412361) (lf 131407546245323)) (node (node (lf 120409073885339) (lf 12080685108) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455803985946) (lf 119311307448473) (lf 17248919729)) (node (node (lf 29140078370853) (lf 13422362641) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969646010416) (lf 69825364418591) (lf 3162371))) (node (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 136351925076026) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 128108608643271)) (node (node (lf 84022336846697872777953286) (lf 3539301) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437260579666835849238) (lf 14698569875) (lf 59930565189677)) (node (node (lf 14832345243) (lf 15301910628) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 121510733439179) (lf 2039929)) (node (node (lf 56627600613411) (lf 1015825) (lf 56627600613411) (lf 56627600613411)) (lf 55531042086981) (lf 140202699612319) (lf 3260681)))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (lf 56630687948871) (lf 141302345490649)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 139652204838996) (lf 11745452199) (lf 11745452199)) (lf 15906480331) (lf 57731139051561)) (node (node (lf 18143619768329) (lf 3424633) (lf 18143619768329) (lf 18143619768329)) (lf 66524279136297) (lf 188022797295686) (lf 13503584176538449985582)) (node (node (lf 12819095707) (lf 12483354682) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 53332555767837) (lf 1040475))) (node (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 128104984289445) (lf 119858847760436) (lf 128104984289445) (lf 128104984289445)) (lf 57729796874249) (lf 15772475619)) (node (node (lf 46732801122323) (lf 3424597) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 125359358771296) (lf 12550840499) (lf 12550840499)) (lf 14027448523) (lf 136904835899593)) (node (node (lf 7969714099905612644488) (lf 1105925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 136903762043093) (lf 140203773452463)) (node (node (lf 123705863938201) (lf 1106044) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833775) (lf 1826911) (lf 141304358756543))) (node (node (node (lf 1286289) (lf 3260721) (lf 1286289) (lf 1286289)) (node (lf 102266259734699) (lf 128655075131446) (lf 102266259734699) (lf 102266259734699)) (lf 128107132035269) (lf 1062977070778040484)) (node (node (lf 117110136348821) (lf 3342687) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 15704490090) (lf 103915996881045) (lf 103915996881045)) (lf 14027448525) (lf 131407411962059)) (node (node (lf 120409073868947) (lf 12483338298) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 136904298930329) (lf 15638077617)) (node (node (lf 88253503491431971867082756) (lf 14362484822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441184869865881632) (lf 123710025195727) (lf 3227907))) (node (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 119860189937736) (lf 15906250925) (lf 15906250925)) (lf 129206509478091) (lf 131407143526567)) (node (node (lf 118207768879251) (lf 3457383) (lf 118207768879251) (lf 118207768879251)) (lf 105015642841239) (lf 186923151433796) (lf 13429788191944845393964)) (node (node (lf 12684861589) (lf 15704563818) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 122610245001371) (lf 206716307046456)) (node (node (lf 56628003266595) (lf 92369177608216) (lf 56628003266595) (lf 56628003266595)) (lf 125907840344261) (lf 8265145767599913156766) (lf 3195149)))) (node (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 57727112224777) (lf 119858042454056) (lf 57727112224777) (lf 57727112224777)) (lf 118211393167559) (lf 141302345474265)) (node (node (lf 12013707411) (lf 3457353) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 126458199326806) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 136904835916005)) (node (node (lf 10330428900450345582600) (lf 3539321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8120639541) (lf 122610110881991) (lf 16040943791)) (node (node (lf 14966841503) (lf 14362402902) (lf 14966841503) (lf 14966841503)) (lf 4228309039) (lf 68725718556701) (lf 745531))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 128654940913716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101532530700077023240) (lf 1603340847951945796)) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 15033401440) (lf 12550824083) (lf 12550824083)) (lf 13893198023) (lf 16712016041)) (node (node (lf 7969822190145161560200) (lf 1187845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 123709622509721) (lf 16040960177)) (node (node (lf 1008894837687255184) (lf 10201735192) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1144019321196298398) (lf 69825498701911) (lf 140754602934462))) (node (node (node (lf 1417349) (lf 3473717) (lf 1417349) (lf 1417349)) (node (lf 7315234859) (lf 109963645616186) (lf 7315234859) (lf 7315234859)) (lf 128107668971721) (lf 1892455)) (node (node (lf 7822230220957885309060) (lf 3490145) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 828761849185206420) (lf 17046683772) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101206733) (lf 1071986469458690250)) (node (node (lf 2214830101) (lf 14228168788) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 9150593986187843240088) (lf 1071986469257216176)) (node (node (lf 125906229469349) (lf 15033573472) (lf 125906229469349) (lf 125906229469349)) (lf 46734143692867) (lf 140202833862871) (lf 3449251))) (node (node (node (lf 927837191354318982) (lf 3506497) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486564) (lf 128656283091016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128656686547147) (lf 1044962122311188646)) (node (node (lf 100615985488019) (lf 3178861) (lf 100615985488019) (lf 100615985488019)) (lf 828762948696850582) (lf 121510599237829) (lf 130307900350669)) (node (node (lf 1302559) (lf 1089660) (lf 1302559) (lf 1302559)) (lf 8389107765) (lf 999920078253801626) (lf 141303956054201)) (node (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1026932878649892996) (lf 53332690051153) (lf 3326221)))) (node (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678565896) (lf 128654135607336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 963883583378350214) (lf 9445746397716005191888)) (node (node (lf 14161207443) (lf 3195211) (lf 14161207443) (lf 14161207443)) (node (lf 3288719401) (lf 139652339056726) (lf 3288719401) (lf 3288719401)) (lf 1695823) (lf 15638257865)) (node (node (lf 101715094462601) (lf 3391869) (lf 101715094462601) (lf 101715094462601)) (lf 3825541145) (lf 122609976533143) (lf 17114718415)) (node (node (lf 53328528793625) (lf 15301640199) (lf 53328528793625) (lf 53328528793625)) (lf 8523341855) (lf 123709890977949) (lf 1711436585126035516))) (node (node (node (lf 79791760605864921497911300) (lf 3408169) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 102266795671606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128106595147973) (lf 128108474425541)) (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387141674337476644) (lf 136354743648356) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 16040714439) (lf 1925227)) (node (node (lf 102815008792731) (lf 10201636888) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424628740248) (lf 123709622493385) (lf 17248936145)) (node (node (lf 29139809902627) (lf 12214255633) (lf 29139809902627) (lf 29139809902627)) (lf 4228358177) (lf 52232909938767) (lf 141304358969569))) (node (node (node (lf 1679533) (lf 3408183) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (lf 8560226109437932765320) (lf 1612349146718330918)) (node (node (lf 47830836387863) (lf 3391845) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 14698586323) (lf 1071985919098699946)) (node (node (lf 6241624093) (lf 14630821978) (lf 6241624093) (lf 6241624093)) (lf 855787295844221082) (lf 12765570287955624935450) (lf 1859795)) (node (node (lf 1026919682362613892) (lf 15436226662) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 55531042021443) (lf 122610245099727) (lf 3383707))) (node (node (node (lf 401425) (lf 3457347) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (lf 6241787981) (lf 66527500755045)) (node (node (lf 6715326495144419672198) (lf 3162479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825655861) (lf 990910679573217476) (lf 1067481769849749676)) (node (node (lf 4228112407) (lf 1105937) (lf 4228112407) (lf 4228112407)) (lf 68723570810909) (lf 53332555817045) (lf 140754200232120)) (node (node (lf 127005875314855) (lf 125354526933016) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 1585320401457348688) (lf 3260687))))) (node (node (node (node (node (lf 548899) (lf 3195157) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 139648178307096) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 56630687899719) (lf 123710025212121)) (node (node (lf 1712273) (lf 3293509) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 128657088397396) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 57731273269289)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 3825655833) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 12819112095) (lf 12214255623) (lf 12819112095) (lf 12819112095)) (lf 103916332548252) (lf 68725718605853) (lf 1024091))) (node (node (node (lf 188423) (lf 3359011) (lf 188423) (lf 188423)) (node (lf 128105521160359) (lf 102266661453876) (lf 128105521160359) (lf 128105521160359)) (lf 44535120453701) (lf 9445746396616225063072)) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686313) (lf 136354072559706) (lf 11879686313) (lf 11879686313)) (lf 7449731143) (lf 16712016101)) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974297) (lf 999917328870719638) (lf 140203773485263)) (node (node (lf 87046200935750735069642768) (lf 16643981319) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866551) (lf 1008927827197264028) (lf 1720444884026638398))) (node (node (node (lf 368669) (lf 3162411) (lf 368669) (lf 368669)) (node (lf 129204361732267) (lf 123157516910646) (lf 129204361732267) (lf 129204361732267)) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3211615) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995749) (lf 15436054630) (lf 103915996995749) (lf 103915996995749)) (lf 53331750395977) (lf 130307900334283)) (node (node (lf 102815008776339) (lf 12214255621) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559987) (lf 136903762026649) (lf 15906513073)) (node (node (lf 55528357437477) (lf 13422960712) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969646010400) (lf 105785658228184424664121374) (lf 3187075))) (node (node (node (lf 1695889) (lf 3391803) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 12483264570) (lf 15906218155) (lf 15906218155)) (lf 58829040083011) (lf 128108608643239)) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091763) (lf 981902380739747986) (lf 68726792429645)) (node (node (lf 10805813397) (lf 15435874309) (lf 10805813397) (lf 10805813397)) (lf 4094124085) (lf 121510733439131) (lf 25233924200)) (node (node (lf 30239724216359) (lf 1187964) (lf 30239724216359) (lf 30239724216359)) (lf 97926090784102505085681668) (lf 140202699579599) (lf 3293449)))) (node (node (node (node (lf 9798992004) (lf 3211543) (lf 9798992004) (lf 9798992004)) (node (lf 26940786663433) (lf 109962437656616) (lf 26940786663433) (lf 26940786663433)) (lf 98530627489893313900199942) (lf 123710025179297)) (node (node (lf 1234000593027235859) (lf 3260743) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12819226795) (lf 119861129461846) (lf 12819226795) (lf 12819226795)) (lf 14027432133) (lf 66527500509225)) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279136281) (lf 188022797295638) (lf 16040943847)) (node (node (lf 14966579355) (lf 13422878792) (lf 14966579355) (lf 14966579355)) (lf 4228341815) (lf 68725987057741) (lf 1040443))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 128105521160357) (lf 123157382692916) (lf 128105521160357) (lf 128105521160357)) (lf 12101532530700077023300) (lf 128658297356515)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 126458870415456) (lf 12148170899) (lf 12148170899)) (lf 14027448519) (lf 136904835899561)) (node (node (lf 7969822190145161576596) (lf 1089543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 119311441764505) (lf 9372022478413690945710)) (node (node (lf 725166411895472272) (lf 17046683655) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551833759) (lf 53332690034775) (lf 140203773386943))) (node (node (node (lf 1417361) (lf 3375413) (lf 1417361) (lf 1417361)) (node (lf 128654538801323) (lf 136351656640566) (lf 128654538801323) (lf 128654538801323)) (lf 128107668906181) (lf 1044961022799544484)) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 139653681234026) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14027448521) (lf 131407411962027)) (node (node (lf 837756402579759250) (lf 13422362629) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648923) (lf 136903761928345) (lf 17248690353)) (node (node (lf 88255274378863047984037892) (lf 14630469649) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4765294659) (lf 140202833862875) (lf 3326211))) (node (node (node (lf 1433759) (lf 3375425) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 123158724870216) (lf 12684992677) (lf 12684992677)) (lf 129207314784459) (lf 1071984270166999238)) (node (node (lf 100615985504407) (lf 3506535) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 186923151433748) (lf 15906726117)) (node (node (lf 14832345237) (lf 16643981317) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 120410684874907) (lf 206716307046456)) (node (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 125908377215173) (lf 9371954918371161194654) (lf 3244301)))) (node (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582308) (lf 123156577386536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007486189767) (lf 141302345474257)) (node (node (lf 14161191059) (lf 3490121) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 128657222615126) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 128108608659657)) (node (node (lf 119307280507029) (lf 3187075) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 122610110881943) (lf 17114718439)) (node (node (lf 8191210140627843104918) (lf 14630469639) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309023) (lf 105181121531399715726917660) (lf 8389501021))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 136351522422836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532530700077006856) (lf 1603340847951945764)) (node (node (lf 83417800140907063963435012) (lf 3408215) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837769598330101906) (lf 139653010145376) (lf 837769598330101906) (lf 837769598330101906)) (lf 14966972619) (lf 15638012073)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 136903762043081) (lf 17248936169)) (node (node (lf 2617548835) (lf 11275477032) (lf 2617548835) (lf 2617548835)) (lf 1144019321196232862) (lf 53332690001951) (lf 1153061708313116862))) (node (node (node (lf 1679493) (lf 3506485) (lf 1679493) (lf 1679493)) (node (lf 3288703013) (lf 116560715481146) (lf 3288703013) (lf 3288703013)) (lf 119311039013001) (lf 57731273252903)) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 15101206729) (lf 1071986469458690218)) (node (node (lf 6241394717) (lf 14362001413) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 9150593986187843141784) (lf 1153052362329948336)) (node (node (lf 125906229502117) (lf 15301640209) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715075) (lf 123710025162911) (lf 3482023))) (node (node (node (lf 1187857) (lf 3522881) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 3195245) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 121510599237781) (lf 130307900350637)) (node (node (lf 2214846487) (lf 17046683653) (lf 2214846487) (lf 2214846487)) (lf 8389107757) (lf 990912328639266970) (lf 136904835801273)) (node (node (lf 88859811120685952352403462) (lf 116558433779736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1026937276696404100) (lf 53332690051105) (lf 3162383)))) (node (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 136350717116456) (lf 97318121824421) (lf 97318121824421)) (lf 1035941177416278150) (lf 8302034753247350751392)) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (node (lf 3288703017) (lf 123159932829786) (lf 3288703017) (lf 3288703017)) (lf 5436465223) (lf 15638257833)) (node (node (lf 119307280507017) (lf 3416479) (lf 119307280507017) (lf 119307280507017)) (lf 8120639529) (lf 999917878962176198) (lf 17114718383)) (node (node (lf 6509830175) (lf 15301927012) (lf 6509830175) (lf 6509830175)) (lf 69823216705591) (lf 121510733455565) (lf 2089087))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (lf 110514274869385) (lf 128108474425509)) (node (node (lf 117108257235091) (lf 3539287) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387141674337476628) (lf 15301836900) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 16040845519) (lf 7449976939)) (node (node (lf 120407194837147) (lf 11274616837) (lf 120407194837147) (lf 120407194837147)) (lf 1116994424628641944) (lf 136904298930389) (lf 17248936113)) (node (node (lf 55528088969251) (lf 12215001142) (lf 55528088969251) (lf 55528088969251)) (lf 4228259873) (lf 69825364451415) (lf 17249067233))) (node (node (node (lf 918828892453732484) (lf 3424567) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315365933) (lf 125356808634426) (lf 7315365933) (lf 7315365933)) (lf 8560262138234951729288) (lf 1612345848116068390)) (node (node (lf 47832447000599) (lf 3424613) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973103861798) (lf 14295916691) (lf 1941613)) (node (node (lf 10805813403) (lf 15033171973) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 122610379350227) (lf 1859763)) (node (node (lf 1026919682631049348) (lf 15704342545) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 46734412161093) (lf 140202699612375) (lf 3178761))) (node (node (node (lf 663569) (lf 3490115) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 7315529805) (lf 57731273498697)) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813353) (lf 8117540287063797563540) (lf 1957999)) (node (node (lf 6375596055) (lf 1187975) (lf 6375596055) (lf 6375596055)) (lf 95509714816837451367415836) (lf 53332555817037) (lf 136904768684216)) (node (node (lf 127005875364007) (lf 126454038577176) (lf 127005875364007) (lf 127005875364007)) (lf 47833655337027) (lf 1585320401457348640) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20646094841908222545e443c1802e00540098b7312860c4c16088510fa6205408a81a516e900064a3800117e2250c00b801500261df43bc832d0cf624fc1e0821d107a1f4c42882c306ea25ca1e0c67b002e00541e082c310aa1a9c3eb896311c23012000c013002a045440c87d7112a21044a38019002e1df43bc8bdd065a19ec4a7893f16a610cc10c821d053a101c0004ae38ebe1b5a221c0d712ae110c5fb8443060e251c49680110626250c3dd8bc312ee1e3c3c6878b15c6252c4ad896b16e2003c2ee8471181f05342bc44439822303c4af8533088625dc3c6895b17d313845f44c13834a0452608cc0f16eb2dd44af4c0f925a006400b8015002600440d28115102a205c3e987d510a222ac46982c109e2250c4a984db0a5a2d1c2d685ff0af61404062800e97ef0bec5fb4bf597ea13ca334c8ab123e2342221c935125a175429287790f6a1ec459f8669030e110a606c3290efd302e0a6836298131be402f48458fb6211241fc90f107d301e35a877e96e72f0c499cb7312ee0e9c4994c058032005c31c4c0387de192a5b4c6f90eb52b96572885292cf0bec00c801306260c744a1893f16ae07f43bd89670cf61ae44a78c03080e2da44774c038cf607840fe86b912ce253c600c4070cbd2f360fe86709793006400b801316ae0ca40f0877b0cf62f3410c8bc9129d2ffe15883a706b92ff62f38bfb8e561ec220cc4190cdd2fe6149807497ef0c745f3893e97eb22b43028bf38faa234a5f8c3290ef92fbe5f68870979b005c009867b0d722f325f6c91f10a12fae341876c97d3172c2904be78d6a1dea5f2c89311bb247c46e4be392262f8646b881a97bf2d344674bdd8d661de25edc85b17b3249c4374bd78faa24325eac90d121e21ca5e9c6b917152f460ca83b8903f246440f4bcf85620bca5e6c219127d2f2e00c8017002a004c5ab83290efa1dec29f85490cf6254c4a784f111561f4c41e889304322f26219893f080e07f44b34bc78d4e1de25e2c3f100bd2f0e155832905e52f063eb8840977f17745dec4710af12eee2c584f297731c5c3d94bb792162ed648f891c976714b43bf44438a661ef42ea86250a4a12bc3bc8443083d2ec600c801509e12ebe3e0877c975b1a6c3bc4bab8d6a2e2a5aec01700262d7410c4b798cfa2de2495c92b10b52e8e26e8ba297532e8415e4ba792862e961608ba1974221425d1c5990ae521663ed885897431f4c485876a973f242c5cec91f10a20b025cdc2ab064a0bd25ccc7d911612e5e2788b9591c224144574b9385822e464588b8f91ae215a5c6c91f11552e2e199877e97132c9442a4b878a662d525c0cb81170b06944af4b838932169a5c0c4db0a5214842ea85cb12ee1e344ad4b7f83aa08d2492c92712492df632d8b7b969a24225bcc019002e18e4599876c96ef177c2934b758f7a25dc5b9c78312e524ce4a5878912e524ae3ee81f792121daa000c933000224ac03081f70ff620d6483883496e324d449683a5074601d25b7c41916bd2d765ae884096db0fbc2314b6b92262da621988978fb2225a5b3c40d0a1a12a432d4b658ff62236483888c96c7101c21945bd8b7a10342864b6187fa196a5afc4db0a56148a5aec7d712221db25adc7dd12121db25acc76d16632cc44284b538032004c5a94b5785560ca417a4b558f821de25a9c433093e10da5a8c36f05792d3e17f81eb0582197c4278b4d924e239a5a5c3e30c712d263de854d0ef92d1e26d852d0a412d16327864d092e1bec02f4b438c9e193424b83f2967f12f459f4b418e1e1b7259fc29700e92cf63dd87b096771234133805e9337266c59ccab10f0a2ad21a7c761069e15ca59bc24506bd2cd638e87b096672374598c91f12152cbe07180e116312cb616f865d16572184594c90511d92c660f781f115d32ba40044b0f814a13ba580c1bb0ca12bee1d585e90f71266e55a8b0115f6092c12489d5133625843c18787156e2a7c238846f161e003c03a805f1632053415a83ab02e20d72593c35d032a15ca58ccafb049627544cd89610f061e1c55b8a9f1632003c582c14d0ae52c064cd8961160a2c3c5804b258fae2382591c0df05c12c861f184ec963707ac16f4b11962222d2582cb0516352c7e24c86d496372c6c2bc8b00963b1b243b14b1b95f6092c58089d513362c3458cc5e50bc601d258bc7d310a20afa58ac62d0ec52c4e38887b296231f744544af78012072c57b4b0f89ca003a57dcafb161b2c2455b4afb961a2c1457d875f06c61d744ea899b07560ea403a8ab50f0e2a7c2f18578961b2c1457d875f06c627544cd8b09156e0eac1d4807508e22c0257dc99b13aa2c2455b8b0f15f61b745828961156a1e1c54f847100ea0ea45864b0f96122adc582899b12c20eac586c36316170ad40074b098f062ad2583c6d70dba09cc246805e960b2c0c0a68b00960725844cd800e96032a7c57fc78715692bf638886d695f71ca439380748ff31fe43f6c04b0f971f2c3f647c58f8a002257cc00915ef012c3e289170fd52bd616f890915e7249c42d4af18fee245c4514aef8fba101c473865a95db11c42f1857095d7106428f4ae980c21f2448c87f895cf1fe40304ae58faa2482571c4e3001d2b86079852295bf07f433a4add8196140a56ccad715b20c240ea8adb863e282a56cc2fb05a22b5e18483151449) (q (ReplayFast.packedGroup 6 0x24763e9891d13cd330638887b897bf035c170491d99ce1ee248dc1a5194e1f5667985fe8fa7279c6588cd7139a33042d6857b00ce018c4bf89390faa18243d687a90f7627542f689e309ba15842b18bf3136a246c4df83090ed6242448587dd0fa622d448e8bdf01961e244e182ad001e322e28780d701452f7e4f3804f009a26ec1c583750f3a1e143c486df13c2270c36a875f06b9246e2d68cb10faa1eec4f1857b0c12275466b8bf3136a018c03385ed0ac61eb448d89e7009e01341938c8a9237279c4e68bf3136a013c026891b12121f7445a8bdf19170e2c5ff8c258f12270a5efc2ab05e62c7606b850e923725fc49c8bf713760aac17980eb001d1f564f38cb119ae273466085ad0af6021c042804f009a2c744df8cf513c62f7c33d86a70d6a27644db8cf719d6246c49087dd0faa239c46f8c250e221ecc3ab83a70dbe0e244768637137606ec6454cf79982279c1b2837513760ca45f882ab09ee0b4a5efc087010a1de43bd87590a8e150c29f832d0dfe1c5c4da89c713aa26dc4ee81a5080e1a1c2ff8bdf0cb533d64f38ce7010e02143ac8cef12161f4c48e8ceb06d6270c678c3a70f652c762bd8cc119ae273465889e7010e021467889e319ea1d643ab8cef12161f4c48e8ceb06ca0dd41b587850f0e26ec4e189e113a20ab426e8563163a0d8267acce713cd33c64f38ce719e133ce45588ce99e3021c04287590cf61a6c35a86b313ba26dc4e381eb060a101c3d9865f071a1f5a677c67b0ecd33b635b89b699d7021c042879d0f0a1b7c674c9e10e221d5a673c71119293396156835c99c7032c09a4ce18f0627aa656c087010219ec3448cac99af335c6584cdf871a1eca66ec3fd1941334e0528cd299b7031416b4cd9867e0b5266bc04d00a217542ef85a699ab0cec065833e99a70f4c28148ed839218da3ebc8ed0fae218416f4cd18a762d4a667cb0f0145333636f863496cb2d940304ccb834a17fa664c0b30581331e0f5865c90bf243c42f48eb921e23aa662c1c9057a2e245a54c3f987e1db2661c62d0da933066588051009a16ac2e785a8997f22f446b8862997b049c09080a299771acc6514cb9880e0f8c2868b1109d9328e043808100ce25fc02889390846328a65bc97f1272003a65ac6290ec532ce61f876a97e70c840d2876b0bfe24365f9890c996327ac657c78313cd238647084ee995b118c4e34cab91562422654c68f0ed9329e06f850e994b1f7406b88b50a1d327e64f82be99470fe422e4c258d6630944e34ca18dfe196a64fc8ab109d327619682f499371a245e58b4a99330ccc3bd4c97833a180a612c051009e18c437e8087010a30943ab869b0dfe24fc4ee4c958f0a2782649cbcb0c6d3246599863698c7318c4f04c3b810e020433d868d1875323e190876a991b11d42bc48778c5e1d8a3edc7db10ed322e19482ab05a132260428081065a08f2643c67d0ecd32161f0863499070f5c1ff84329903037c1c782e098ff16342774c7d87a6141263dc1eb0cbd31e62c589d498ef1b8c1f2863498eb216c493881298e71444214811098e3002441987c992321f22637c1a5079931b60d187f98ff20182635c0df0a2131a6043808500a2013c38b8c678dfa1d52632c25b04ae0f32630cc6113c1318e3c589ea98c31e144f34c5f8dc2279a62ec7dd12121d9a62dc0b309e131660d2860298af0d9c1e34c55846e1bfc0f0865c98a70c54628c3670579313e35b845c8fd71fac0254c4d8b5a188a625c5df1399312618d876a988f02cc2774c458d120f8c31a47c7972e18d23e2c7c70f89310e203850c987f30fc4894c41810a309261fcb9909dd30f605982be987711744e34c3987c618d461bcb9509d92efe2708bbe986b2e2431b489b922e226a1c3c48907f10e161c38059070930ce26e857296d313545b44c31813603f2617c1fd047530b6249848f0c952e0620d8b80985712541f94c29892a0fe2613c71b0eb130960278051010e1bf43ad4c2394f61a345604c218cf6007c01089510d0e1a3460fc96912ca3076314864e98370c5c01b811498332a742968a8c982f305c539868d1435305e33f8681141d305629084410a4d304634e867097ef0c543b54bcb96661d9a5e4c28b0ea12eee184876a974f242c3b34ba592522e165eb8766912b241444a4b818e3219ba5bac69f0ce12dce3ec8bb096e316bc2ff4b5d971a242a3ecc8b10ed21f644894b53866a1df24b3c3350ef5257e0f082f492af1f7445a850c929f1c4459e49338d661dfa45cc90f11712386588850c9157249c45a481b84de0b52400cb4d11b50006000896f0642200406f8947000225bc06b8017002a2e9c3b58107002a004c48589130fa61f64455881b176204544a981a512be24cc470486b8ffa23fc435494383aa1aac326493f880e196a470c2ab126a24b400882f305f20c940f0893f00822d74347868b0cf6253c4b1853d09ae2db2428c62b0ec52006000896f0642255c000896f01ae2002420c0c5029a028a400c76b00320054009890b12261f4c3ec88ab103613c408a8b8112a51f4600b80151749110e00c801517750f0603087d11001000606b844301be03744a3884112860c4c4a3884112860f0400b801500260b04000885110ae1f4c3ec8815116204545d889530a7e2e12420c3c112ce2d5c0f0801500262f2c4af88410fae) (ReplayFast.packedGroup 6 0x1f9e46587e68fe323fc3f847cf91fe1f3a43ec8ff111d213647f884c8fcb23fc3f247cd920e1f32404c90710111f8e48387e290f7246447b48799232230a433c919113920b648c882c900f24644034847922e211a418c9171061203648b880c9007247c40141b9923e06e2415c91f10cd1fd649387f49053249c46047fd90f21ff2047c879011d207643c881c8fff235c3ff482791ae22f21e8c90507a112ae45084aa87a321f41e8480390f60f423ffc87f07a106e641481b88ffb20ac0dc47f5904e06e2047c803011d01863ff80608fe31ff4030404b8fea012a3f7c7ef00951f3e3f8804a80131f3c00447cd8f9a00226b9c30f1ba533163468cc4987319fc61c4b2f804e2cba58cc029163102860198d72813f027c0504cd789ca335a6ddc62b1b75366619b8d989b270cdc6c948ed8d0223b23e8c3030fa1039e01380e6968318b45a042a180fa0a820d3c07b034d02e600a80b8839b005c0e641cf802e073a072c02701c907d601481f483e700a40f9440f8056103a209c02b08251046015841087d300641f443e780320f9a01dc013007500e60098038899701fc26544c980fe132201ec013007902de00a80b683bf098c0ef4d69810e35a2615c021185530a60108c28986300bc61844238066108a20ec033083910860198420883f00cc20f43f780420fda022c02d0089136604384d8819f007406740d1803a0342069c01d01a50aa604282a8835f020c0d741b3810606ca020c02d008106d604181b4808700b40214b3f80662cfa07ec02f01f903fe01780fe820700bc0814101805e0402100c03104010416017810487e700841f940d5803a03520d8c083036108160188204840f00c410342038062080a1fcc02107f10fd601083f487f700841fd4dd9803e077a0edc01f03b5077600f81dc83b3007c0ec4d97803a365a6ebc48908e90e1e01083869bab1abc3bf4dd381be23526e8c1a506260f1a6e7c1710b56373602e838a9b9711c42b84dc988e21b526e3c75309661d6a391c4710c5a1c8c36a4dc588e213026e1c4e10a3d37061808b229b7f00fc09a4dbd8d9615da487c2bd10a7243c4294dbb8dea1b54244864a9b73063c1ae4db78de21bcc02f47f78fee01826dac46d0da936ce133824e9b6317543da4daf8986180a6d6c1990c0936ae141828105bd36a6057837d057d1fce02588cb0fe5369e3b0835c9b4b160453f4da38ea6124c3ac4da181be0c041718cbf0a2521ae43580608f931f2400448879196221a3e5c04b0f96212a571cae306b5367e02583e70fde221648388849b3b09ec13c82de9b372294441c9191105366635c854f0f01365e049816101a5365601f812a9b2700fc2a781329b23037c4fb4d8f8a9e1dfa6c6c26306b5362e37f87b89b1307bc32e4af189922bc40304d878d721dfa6c2c1bb0579344e15a8d129b07177c3dc4d8189c21d8a6bfc813022535f60a581969af71abc3bd4d7986c60d6c0b18b0698131bec60440a1814221da6bbc0610fee2122445c917111533ee0fe82f097b333ec63543b5832206545a343b3876a01bc1d948b5860e069465383c717b222d26bac683080e1d9c65585129ae7107425784bd0ea935c6148824e9adf16cc301849f0a192dee33e876916f6197a6b6c2d505a205b40684b43968635ae010864e9ad3124c26c4d67860a35961c782de9ac71ad464c4d618f2a2a926afc4270bf92cb60f58b2c97cb2f942194d5d8d0e1f5e0f587d70cb52fe60188bf89ab71c7c6acc3a90f65355e152871f0eb1355600e80210a05354e29b8bdc9aa307241f18b949a9f1a9c3294d4d916213b26a5c4db0a5a14026a4c1c91a8223b26a3c9a900e935160c885269a8711d42ba47f7922e1fda6a0cb89057934fe20388018cfe200269ecaa70a8629b2400c65b100218d268fc01d00421412657ccaf13d6279c3e987171a3d23f648b88fc9a771a742314d39838a0dc415e4d3780c203943fe88ff1021317662e88b4972b13b45ca86389a6b0e9c17c4d3386aa053a698c7bb0ef1339e3e989e70f0627ac6738b3c9a5f037c49388b50a2134b6387866e915b243c4564c6385621d8a46fc90f11bd2c2e6348c62902f243c40b497f984a24e44bf8b0a9a570f1c5ed82e09a531b4c2bc47dd8a561f72690cd211961349e3808cc69a4b217c170486590f22192691cb7d190d34864f38ce70fa6279c68fc7b11a3b1e243d589c29a371b4c1b04d198da60d8a68bc09f029d345615587629a2702641ae4d1183920b02687c4071a1b143432d8d0b965222ea5adc087010225fc033842308c1239e5ad88e696db19ec3418b6c9a130ab44284b6d938e021c0408b6c9a0f1d9c682cb5d09d9340e15787629a031aa46014b8f89b6147a458c8b1171e0afa67fc68907c61f663ec84ec99fb037c1838ca7073233ee65f82e099f30b8459782de99ef0c243b647fb8ff6018267ac0df19e7101c2884ceb976e1d9a5efc0d702552bae4e8878713cd24ae2d78ca6923b1bfc3ab490d834a17fc486876e91ab24ac170485b91ae23523d5c051009a1eac3df85a68fbb136c57547ab8f7e25fc028804d127216ac26e87ab16161d8a3d5c91d074e26fc3d5838d0fa62cf44f183090ed6279c184804d00a216ac64a89090fba216c3af84dd0fa625fc027804d1272003c0a685790da60d841c580c517be028a66bc14d1919))) (q (ReplayFast.packedGroup 6 0x10ba791cf230106021c3e986269e47020c04386249e4300ac01385109e3f012c4534f1d8d361dfa78dc31d034a0f2a78cc1e50cb93c5e24483f49e2b3b942824ecb8d2e3b2a789c407085d3c463f187ee9e1f1aa41f94f0d87fe1432785c1a302b617fa784c4db0a5613f2783c52f0a0125f62a7897c9e0b0c5c61e4ae595ca0afa781c4db09ba16fa780c6e90fd93a761898e9c9dff14ec3bf4efd8a863afa77dcd4b1dca30ca774cee90ae13be6377864a9def202405c4ef592621b6a779c4e505661d8a778c3931ddf0d9c6e84eed806e10ca775c18f01453ba60c785769dcf180c23e85fe9dcb058404980ce9dc71a14770c1eb15eb2bd43b44edf868637bc7544edd898a100c21a4edb8dd2249a76cc0c302e53b5e23f87f89dab121c26c4ed386d63b460d283c69d9f0f7c21b4ecd937600344654da58b163692765c629180505ee26d8502827305ac09a408d82f6023409c4ec9830216cc5734ec78d0218e25d0cba1057d39762c78e5c9d8b022c2874ec3898a180a000c015002600040884ec181e604c275fc3ef09f90db615e836d1d7b06f457c4ebb89c214ec7314eb9815a13ba757c7f71d5e2b9a75bc3e50ff13ad63fb8ae71cd632cc27683e507ba1fac05587c888331a7420c4eb387c6341a758c7f715ce39ac65980b101523abe3f583d90f913ab62da850e9d5718a43158aaf0e022ac2754c78f15a93a9e7358c469d4b215c5f08b9910aa2254059803707c62c8460d85fb086d3a8e3fb8ae70ff61f343f58e6b07b13a8605a80ad0fd61fbc3e287e303ca3a7e01d82189d3b0d9c7424e878a9e3a1a74dc8b109dd3a66106865e9d2f0acc47f4e95883639ea749c07900fa0872748c27d0502085a747c76b12162e343fb87fb15ce1fac73583d90f9a3a360568cb287b30f642764ca5994a04aa745c3e30c753a261f184f29d0f1ab43bc4e8581663744741cbef057d3a061b38e7f833e0f1a426c139104221341504e5f8b1a397a73ec0b5057d39ee00680309ce718a43778e729cf31bbc3284e778c561bdc3284e75806e10da739c6930c9939c60e4868b16b32d6415e4e6f896e375a736c49707e939ae2c685890fd92e4e0598b93188d39a62c48e5c9ccf1bb402588fa9ccb14b43bc4cd3839223745f6863919a60b02731c0f30a4139860f481e515d1397e0d185fe9cbb131c2fe4e5b8c9e192c13881d8985b30b426c4e5981e60bca1b6c36d038a0af24abc9571211395e059857d09dd395626287f89ca71a9c3264e51900a02e2727c4bd0839393631486950cdd392e349866e9c931d7c1794e478a8e3916197877c9c871a6c3bd4e41890a1faa71fc38f14a538f603f807b0c0527464e8800d111d00261f48009111138ee197877a9c7316241f284ec9c6f242c71ac76b1c670c7c18a8a089c6338c41868319144938c650483031415260e1b389828b7f38c47198a9f0b7e2a42719c5b10b6a2a3a718cab7153a16bc5554e2f848e1b62716c4b109761182715c38f06d60f12714c44b089e1d52713c78511ed389606f8512861f0c3c505832313e10c3e187830d13d9388e52686e1149138860c781509c3f0c8c01b821c9c3b2adc2c08aaa9c372b043458a229c33302402f83f10ca1385e6db86d49c2b01cc25b8e138dba25d41264e118d3a19ba707c7890f0a298a706c68b1219382e019802f0a4538260c981029c0f12ec2114e058f0e380e3c28aa49bfb37f4700cacf0dc22b026ffc18f029d37f631a8ac09bf71b8431a4df98c6a22f26b5c01f1ad537de5118ac918f6294a6fac06f0be117be00f801d05a917ae2f780710bd537ce03680690be137c639b87410da937be3c48ded8f0629a26f5c19301fd37a62878de7997e0b8a6f2c3eb08b5378e0c981049bc3076c16c4045810201126efcddf14160c1c4f64ddf863a0c144f842b780160ada6eeca49132a28926edc9f901be29126e9c50302de13f26a4c2af09be1d8a4c8c7d30b3e26424d8c0f905e526b63c3878914b526a644785811605263e157898e934b016c0a749a1803e007416c499f806600c433c4999926219424cac1c916a126462b085a112ea017a4c7c0c5131b0b54169826f03b5262626e846f0ac20fd427e49858a861a843bf4983862226060e482bc92fb1ab43bf49758daa099c36e495d834a0c741e6493184c60762496cbdb0789249e0e38636923f1a046a4400f92b2003a48cc9551231245e4a48916920f25d4483490592e2241247fc97911fd23de4b688f691af254446b48cb928a232a461c93d118523064b488c0917b259445e48a19282228244ec94d1139223e4ae888e80eb24e403a487f926e21fa016c01b0059008e497802290db004443641df803e077a022c01b0089010600d80408087006c021403b80f200ea01cc079007100f603c803c8077009401d4039804a00e201ec025007901d64988074801b003403a400f932a003a48cc991001d245e4c4800e920f26b400749059352003a47fc9b1001d23de4d2800e91af263c00748cb930a003a461c981001d23064d0800e917b267c00748a19306003a44ec98d001d223e4cc800e90ff25f4007406b80d6003a034c069001d00ce019800e806300c4007402d805a003a011c023001d21b6496800e80db01b4007402f805e003a025c86d009500264368008907321b441c47e990da1fa2030c8cb00c1) (q (ReplayFast.packedGroup 6 0x25847c083091f1624f409585171f353e2e00584f3120a2ebe0d283c710e62f5c64747d7923a0e7c1558949001613cc48287610ebe006c00f87b50f621bfc38b871f0e3a2304103807503221484293830907fa107c2238d6b04722594450867d0fad2476156894d175e24743d84baf92b20e7c155894900a6007400d800b1bc62ebc49e81310256183e3078f809f0f1c7c7c54baf801613cc6b98904873f0aac4a482ad129a0e341cf89790f662476388879312d913ce2798945055a24744d0805500a60e2248ecbaf1f3e14dc4a88f8712aa1d7c3bb8d6b12ca0f8c00584f3128a0ccc4508335118600dc2998c210eea0aac4a482ad129a0e3c17d805500ae24744b48b8109b23efc3ac8671050e0aa27dfc7171f613ede3378fb58cea1c6c1004f9f89e625141558949055a25341c7800b0666228419a88c305f62ebc7c389551f3e19ec3b98d530d4e1a6c4a88965118200dc1f1891d83d60b7c42e886111ba2f0444a8b290c6a086c21b865d0dbe0a6c261891c9f3f1de42798945055a002c3dd8def120d13ce00584f3120d3e6e029801d00363e4e09a813101e206c2752c1c91d4a0b02782c53b1d830cdc3be4b9983d6085a279c375175e3e1c4aa8ec112ca2e647cf84f29d831a9c2794d3380e2107a5cccb9905f62ebc189893d18d60bf44a44c6b803a006c7604b9989e62ebc005853b11860c5c35a894089e72ebc00584f305f61dfc29d8313118513ce5d784f30a6e34ca279c75f1ad625945d78f8712aa25441f18c6b10aa215c5928b991e0a3e4c4a08f9b0efe14cc279858b12c13e6e5d78f8712aa1d840058337065a13cc2bd85850b16223c4b085cb0ae614cc7a785209f271d7c6b58965175e3e1c4aa895107c6072461086389e0b2ebc7c38955016624f429d8d339f261de2635c75f1ad625945d78f8712aa002c7b280b3127a14ec3bf83371142306e1ba8980975f002c4ac8d33120e2ebc7da89551f36232c7db88c318d625943e08c1b0ef215244a883e306ea3dba60dc0b300161a6c35986b51182254445081c918360b02635c00b1f36232c6998fb512aa3edc46180b312b2241c5d7875f0042007c32786ad0d2a1abc4a888c1114200dc2038c1b1e0a0dbc44e82b11292037c6358f2d0221306e20380370cf602cc42a884f10ae22544558b9917c210d462184ef1836130c2d6857b03323ef631187710c3d3ede0058f9b119634cc7da8955175e241c2a683751f6e3eee3bc8fb98d4e3e7c4b24fb78f8234ca7dac7610a7e35527d9c789120d3e6e0058907055a3e725d7c05500a60bec5d78945055a3e6a5d7c2fb1a660c4c49e854d175d3ec63c78978993f02cc64f8ca69f5f15245ee4fad8f2225b27d5c135026206140d84fa98f1a223a334c1a5188e19a42ff4fa38d66235a699c00b1a66241a7c5c71d00e934ce7c5896112b2014c02b85a71a6616b42da89790f763e8a7d2c7851f2b253c47b4d3392b23e2c02980570b4e1d842d58d550a86002c2a388c31f4a25447ca89650036007c69988c1080e19fc7d486ff0f061e246218979113a22ec45f82ad05622ca443288cb1292197c18080df03c207ac1708941071a08e43ba87b29f5319fc6874d339f4e1d843af805300161c5c337841d00e2178c25a87b91a6615e27d2c7770ee23e947d3c78312f13e9602a80531f46178c2f280750e3e356c3d983ad0712268415b4fa38ec2015c59e894f0f6a1c7c38e847500ea06342bc4f8b8016241c7c58fa185623e763c4894c9f2b1d7c010801f1f453e2e3b08d1f12aa002c48389610b1625643af8021003e25247ca8f8b127a3e7446582fd06ea3e844b28fa38d4e193a7d0c00b1f3e1dec3bc83370a9e22844a881c907c60af45c884ec9f3f002c35a86b3114233144a84f9d80aa014c15683351f370e244d04f9987ca3e5e1ee8af89f17162c00580df034a3e2c4598c470f123e227cac00b120e3e4e3c187bb12f13e461588f8f8f1e25327c6c4b70aed3e2e183800b103a219408782e101660e3c7c4c945055a22727c3c7610a5a35527c2c1b5035e183c7c1c1870f693e060c481b086ef1ba41bb879c8def072c31b46f58dee1bd402f4f7f81960b4a7bec05b00b21bf21e1c29d05063a441e181bb1ef70d9416b4f798a22342c32f43bf83d6037c2038687006e31ac45d88bf17822074432821b02260efc1724f778d66118a7bac4af08452ba6205840d15d13dce0a285769ee31e145674f6f816622c42784f6d8f0e2aaa7b5c2a107993da61b3891e9ecf037c5034b17962e21727b2c375057d3d8e1ae826506c53d860ea864c9ebf1d8c04a80329ebb0de40d083cc9eb70b847a583970fed26264c485769eb306240d74f57874e0d6a7aac789133629727a9c9d5001a2c0a57bc1c315ed34b63168d2c9ea30ca41784f4f831603f27a6c4a503022b9a7a5c2e104fe0b8a7a4c3ff0a213d1e0fe832d0471029e05382be921f0dd4189890e9e8b0f5c57c4bc58a02140c0b88bc49c271d7c7094f438d161da27a0c3191ce13cfe38786709e7b007401085069e77148c25d841e9e7301fc03c843713893cde36f86369e6b02cc6248b3196620afa799ccab0ed53cc605687cc9e5f044c796c81d117d30f61898c3c9e5710f41fa4f2989ba166428045d78bae174c73d4f2783920862690c083010e34843114e939d2607244eb4f2587be) (ReplayFast.packedGroup 6 0x139c801897907324002801c2b912920adc02a80530016173c801838d071e1ee444e838b06ba0d6c0a58ffca0072524458893d05fa007400d800b20031dac484891515e61f6c17080d7025a06647c783c68357002c0d589049fff32ac6214c5785fa0e3c62b4ffd852201d4393824e8357252417e876b122a1f6c4848af3116224f415c805500a6007400d800b120e0e2c1ba8f6f035604b27fdc7f710920a827b7c9490a120bf415b800b01ae04140c582e103220e3c7a6c35d113906ae458893d12920bf415b805500a6002c0cc81ab078e0e341c78399113a25e41ae835b02a2173c3dc87b5052218641278dcb00e93d2e458893d001615044838f3d0b323e2264fc18502093126351877e9163252464f89611ede15ec00582fd116224144838ff512323fe44ac80df06ea24dc49780111892242c4848bed15e622ac05382bd05c23d2c17181b71e7a1444653853d1e9a25447a487c89ff3008400e852909b613fa7fbc23912813dbe005894905fa22c44828f6f12aa02cc6594ff586ea3cd27b7cc9f12c2002c010801d1b52223c26e85990a093b5e1c5835c9b53002c3c38906993f002c483800b116224144a48c49122a1f6c489885b12162fb45da81a50be60bf41ba8da9057a37446328395072e26a40d28937125e00445f9879d0c0a128476b48b192920bf400588b112c2241c64f8fbb073224647b789789f770dd4059858b1d353dbe4a48c9f072e0e54005890706ea22c44b081a505fa015c7ee854312b225447b788d3135217fc3c285ad1f2926a64b0800b13513b0e2d98ec29edf037c49b892f0022214c42f88b9014e0af41718f49036e1f247648ae70806389264fc00b120e0dd44588961034a252417e8e85078e24644398fdd10be2c8c4ac4c738e22093a458c9491f76256406f82fd0016241c1ba88b10a7e15244aa895101663dbc15f884f10ae22ac5f08c729163002c483837512920bf400e8c9f0af622c448c8f291f1122c605988b1188d327e1ba89491f76256406f82fd0042007428389550166327c15f85ad109e215c5798be105c2043c1cc819912f21ef43104ff380163e3a7ddc5331aaa255400589071f761ef47d34fbb86ea252417e8fba9d4b02cc752405780a6008400e80570a063cf426e85a69fe307243468b4a9fdf1c6c14686709fdb080433c4feb838a1fb27e8c69318393f16010801f0cf61a147e849a99f8a26a27f4c76b1fcf32ac2884fe58042006c26b853108c53f8e010801f0d56194a7f0c4dd0a093f7e3e788689f23008400d867b1f2230827eec52d1aab136c6aa4fdb801615342a488c312a20f8c7b74fc58016162c7e284dd12313f6612580749faf19dc4b44fd5988623027e9c0e30a1d3f4660e89689f9f15c44d44e818a5e03f21c8c3911d011f5e06b80f30fad3f3623d847d09d93f2e7e383c702ae05542774fc782ba05642774fa18a7214821a6c34d04993e0e2e787b489e71cb403a42b78016241c7d382b70ec2002c48384f312162ed47e387890f5a22743c3878507560d541d4888f11ee15e4238807489e7002c27989051f4225241848f829f8f0adc3df89610016241c7e3875f0f1222743c38785055a223c47b88cb0e220dd43dc879d0bca178c36f80751f93092c36b4fc78ec23f16005857b0b16347c48c4fa180163e8448342b7873e25e40058907056e1ecc3d881951f86178c03a8d5b1f393f0e0058fc1920e3e263c3888e9ad70e6416f42b780160adc39ac2ed12f10ade37f82b705f6002c27989050ec21d7c49b892f0042004400f87170e3e1c7438888c100ea25b40ba87350ca2259433e8769122224245948af30cba196c1fe8d6b0f6a0e3417381911292149c6c481f105c225640708ae89ad7002c2f28791111d1cd6388896d00161c5c46084f3120a1bfc3af801b003e1b7c39887351ad6259433e876d1216244446e8b290c6e19740f08237114207243c98f889f7f13ac1604f9f8e1e10627c1c00b09e632963b58904856f0adc307c979073f002c176c783120d0ade1cf8f830c1e0adc1cf8021003a1d8400582ed123214142bd8d5509e62414465805300361c743d885ad0c0e179c4b08f8112b22fdc5f98909194a24f27c1c021003a1d8400582ed123214142bd84f3120a006c3d987b51f061c7c38e85ad12c201d40c4819302562fcc4614f9b8e3219c27c8c4d708c50bb6005839f11960bb47c7c375120d3e2e3458c91839232443b442b780ea356c1d682b69f071ecc3da871f0e3a24762ed80748c1f0eac1d782b685db002c1cf88cb09e6241418a82ed1e6a230a176c00b073e232c7c5897909e6241418a8053003a006c48e82ed001e14d4307812b1f023e0c0d8460f8a2e03c47c387b085db247400584f3120a014c00e801b0ed6242448a8af311561f6c307812b01ae143c2d687b5071a0bb417089488c1f06641e3838d0c1e1ed248ec00b09e62414029801d003604d4098818501ae06c448e8959020a1dac17689090f6a22ac635c5ad0a1d24766d88c6b071a24744a44f8b801613cc48283151e6a24f47c58f91122d3e2e00584f3120a007400d83990ed6242448a8af30fb60b841e38d2b81ae26860cc812a923b007400d891c873f0ab41cf8f8f12f1247609a81310332035c69547d78a1e25621cfc39f001613cc48282ab129226841b28053003a006c48e87d70baa)))) (q (q (ReplayFast.packedGroup 6 0x258400589050ed6242c5f6804712aa307c4848af31d7a24543ed808f05c20b7c07087e503ea06dc76741f58ed624244558937125e004474785b30a1a2ba42048c7103e91f961b882bd0383095c1e2408f81ce06ac0238551084a252417e895912c2002c482876b12aa24245798ebd1226216c4558535113a24dc4978011011e038416e813b0a1a0ff43f288c115d21034573887b12c2002c482876b12162fb45da8b8d120e0dd42c58785057a1e7427681c30382120c37547e592c2008400d800b0d4a117426185fd0b16241a1dec1fb0ced04ee1c6876b12222ca415b8055001616b42d7850b111e04ec4b487b909e61cb4390814b049e0d8a09dcd8b0cc5023e4a482fd01ce25640d589610ed6242c5f68c1f12122bcc75e89150fb622ac5c68937125e0044171850f0a2216bc76485b3103e1fec09d888d011e0ef427683cf163210421dec937002217dc735837118ca0af2047c0ad011d011e4a480e712b206ac4b0800b120a0bf43b5890915e63af445588b1127a24dc497854512a21f941ca8db1008e000c07082e30a1e14442d98407106a1fea023c76b122a1f6c489885b121222ac4858bed126e24bc0238ec920022b9a023c4e9126e24bc40383bd1d8635dc02343bd83460ef405c82be808f201c274800b008e02e47c782be808f011c1b98f6a9b630ae4104833b001614d444e87e5071a06ac458893d056e0154029801d003636c406b812b1e9b06c4788c1831dad36c600587e5071a25240738959120a0bf43b5890911562bcc17181eb12d2143c2d687170f711f964a481ab12c2002c48282fd0ed624543ed890915e622c449e82b900a6007400d82e101ae24e43f28209067604ac639c1990362061c0c18db092730dcc0d18bd48fcb13a40058f8f01ce25644a482fd035625843b5890915e60b8407082df1d7a24543ed8911112a242c5f688b1126e24bc15f83c50422367405c880510161fdc3f280391db914d60058fb2839f07ac4b48c1d198a2592073c00b1e22252400588b1127a06ac4b085350826255403782b900aa014c0e7818d031e060c0a5888f0afa039c1cc89790f720e2c15b805518e60d6a073c00b116224f449c853b120a06ac29a80f1082625544a482fd12c23a3415c801d003604ac19d82090ed6242c5f68c1f122a1f6c489885b12122bcc4888895171a14e44a881750a120b8407382de839f252417e88b1127a06ac29a80f10826255400589390a7624144b0876b12162fb460f89150fb6244c42d890915e6244444a8b8d0a7225440ba85090572007400d8f4d071a06541d5818705c20b7c4bc812b06761e34104888f09c215cc2bd8e8d01cf073c1b880e69e9b0ae415b805500a63b5a49cc535116224f4078801b003a04b40c3805303563e0449c89790f72002c0c1806f1cd23c467d9894c9cd30adc02a8c7306c536c64a482fd056e002c1e38c5706ca3d3249cc8b1127a06ac29a80f10016014c00d801d025a3e047d4852082f714bc0bd4535801614d4483487d86e20afa29acfa7001614d42ef888f0bce01d40298e21056e1e5444e847d1f5920b6125836288633c4401c44138a5e3552073c937125e0044073880f102239ac3f687e510fa131c73483df07b200e43e4843103de129420941cf835625844a482fd078e067c1e28509116224f415c801d0036002c06b812d025614ec29c852f067624144a8895504121dac746890b1212039c5f68af3101e0af416f882d04ae06dc1088eb3039d14d60d58053036214244b088b1127a252417e82b9126e0154008800b120e0e2c1ba8535127214ec29c852f120a25444aa8bbb0b16242c48489151d1a2e345da8bed15e61f6c3ce82bd183e0b841e3825d033e13b407383df0fda203a49cc8b1127a252417e801d0036002c09680d712722354482493980163e92279c72b09e514d64a482b700aa002c1c6838f113a0d6c7fe87b88357002c0d5800f073e25e42ea8907116224f429a89390f0e223c2708be90a3e03c43df87b1167e36c27d4c4e11f5120d641a81f49e970a5c1dc41ab929222c449e81ab0a9a0e7c4bc87bd0ef23d2c4aa82fd1fe63ee273ec29100e9209615b8053001617642ed85cf1c4201d444787910f2a23dc44e847d84960ea41b141bd849e0d820d5cf4b12aa25242f988b1127a0bf400589050356152c4a8847d0eda242c484891517da2bcc3ed8c1f1d7a39f41ca8d9d0796069c41188250fc606f275ec2fd072e038c1704e7d92920bf47a5895500162414458893d0356152c23e876d12162fb460f89091156244444a8951126e24bc73e87e115ce100c286851109420384217843507be0f5401c8ebd1d9f3e3c15e4ebd926e24bc00881c5838a3af273ec94905fa3d2c4aa800b120a22c449e81ab0a9611f43b6890b17da307c48488ab122222544a88937125e00440de87df0fc61fdc201850d0a221284070842f07be0f543f787c906e2070415e4c1f86e639f20dec76d12162e340058f8f037911f64a88021003e19ec3448683183d0ffe3df87b0837b1db4485891117da225415f82bd015a24dc497801107fe1f240de81c100723b3a1ffc93700220f541ff84ed085e10cc23e8feb0071084614d81e10036007c33d8211046e25025eac76b17aa0f1a800c4030a193b3e3f68fcd1d9d06ae7a5800b120a252428488b1127a0bf400e801b0356) (q (ReplayFast.packedGroup 6 0x244444a890b11ba24dc008882302ae1fb442581a7054225541058e8a821b002c0d58905021213cc4a4876b12122bcc16f8937021a1214008810909e6002c0d589050ed624543ed891d078a09641e381570fda229442586891222225413c81a70542255410783e3086e10cc2fd8bc7893e132a086c10909e6252400581ab120a1dac48a87db123a0f1412c8689078e24245798911112a011c4a282b7003a007c209882307c211fc21b820f12820b5419888c3021a0b82411c00b0356241448e84130d120424279876b122a1f6c1e383c5122222545e381a71231104e4a4800b03562414084876b12122bcc27982de834f24dc00884130fda212c15b801d003e011c4a282d50356039c13c82a104120cfc2a081a7033e2582209c0e7034606844b085411279069e15b801d003e011c4a282d5035624dc49780110fd61fb43fb882310960a84104820f067e041c20981a71dba25625e3c00b035624140848cfe92472e34590491d808e22c64a282b7003a007c7bd488d8c0a1284264487b8042007c73c44f38016241c27985358f0a25b2279c949073225e41c687110f661efc0058949071e22741cc8979008e25140d58905120e2eec4858bb5071a0adc00e801f05ae26a427941ab8c1e039c15b801d003e011c4a282d50eea252402a800b03560e341c7889d0f66356c3da8f870e22093c0c783628357002c0238945056e007400f82d5066a230c16b836501ce042429a800f0a66258448381a503560f1a29ac00b0a6a23040238945056e007400f82d5066a230c19988a101ce04244a4887b12c215241df895090f7002c29a88c11292011c4a282b7003a007c16a8333114207ac08483351186037c172885f10f514d60058047128a0adc00e801f05aa0cd446183331142039c3bb8775021225240108c1d12ca14d44ac80df106a22344b0853f0a9225544a88c2107c60b8401b885d10c2218c5c6889517c2209c2768e750226143c2bd84c303323132446c9490212039c15b801d003e011c4a282d50a6a256400583351186037c3ba88351a4a21ee43982d706ca3b4241ac38d177114d60058047128a0adc00e801f05aa0cd446182d706ca039c3ba81090a66258448381a503562ee41c683c68813230c06f82e481cf011c4a28949056e0074005801f01ce0e341c78399113a25e420482d7120e26a42798409008e2514005894901ce0adc00e801f120e26a44b082d5073225e41c681091242248c5eb885b0ed625c419a88c3034a17fc2d687bb0f6913ce1b282b700161e743c287870dbe23dc44787110f7217942f1807508fa092c2b686d888132524073839912f21efc00580e712920e644bc838d120e20943db87850e2223da073c10901cd073e2ec891c8213011c4a282b705f617ba073c047128a0adc00e800b003e042442e886110be219446e8b8d165221cc48a876b12e20b5416b8333066a0d9445088c3078e0f1414e829f033606940d0896101ce1f047c88bad11822f1c4b2865f03ea073c48c41f5926e24bc008865f0cba129c57387ed07ca18d424284ec839f002c5d688c11fba25642038fa30ef10426005810910e62f5c652810912920b8406b8047128a0adc00e800b003e0b5419a88c301be003c0e78be91f81073e0058961034a241c0d5c96110ea216c00589a90bfe1e0c3c285ad1f2a25e2084c94905be011c4a282b7003a002c00f810912e2039c16a82d712c20cd41b28ed1118504264a482e105be035c0238945056e007400d800b003e0b5c1b283c7078a0664108812d0ede230c48580df021206945c6800f1aaa255448389610016003c09d8be9111d04ee2c284ee81cf011c4a28949056e0074005801f05aa0ccc45081eb12d2023e3e08bac808f183c0738959035622c449e82b9003a006c0058535113a011c047813b10c6209c0e783a9075601d4082812d0256153c19b87750eee25441008f870f6216b425d8c431fad073e0e782b90356002c29a889d008e023c458893d003a006c204812d03ea04aa204c1cf00de002c29a889d01ce378c0c58e690f7107d615b805500a61dd43da818f1dad073e09d8863104e0ae40d5800b0a6a2274023808f01ce2564458893d003a006c082812d0256153c3ba89510f661ed427985ad1fa904ee15c81ab001614d444e8047011e22c449e894905fa0adc00e801b027604b409585470a9e1dd43bb833712aa254445081f5120e0dd40e787b30f6a0d741ad84bf031e39f20e7c021003e073a0fac2b900aa014c1c541cf871a073c16f413b81ce04ec4ac408f856e015402981b1030e3c42023c00b0a6a22744a481ab116224f417e82b9056e0154029801d003624143b58909122a2bcc3ed8047011e0e340fa8f4d025907d600589051292039c4ac82fd0ed62424579813b85720154029838b1edd023e4a481ab116224f417e8053003a006c17080d718e604b2023c94901ce25640d589610016241417e876b1226216c48488ab15e622c449e82b9008e25540478209067607d409d839503ce0b7a09dc94905fa039c4ac81ab12c21dac4858bed1a72307c4848af31d7a244c42d8b8d001614d444e8937125e00445738e8f1cd61fb40f18fcd05be0b8c09d85fc83eb007400d85b31ade34ac287408f9292002c48282fd0ed624543ed890915e6023c1ca8d9d1f1e0f12047c94112920bf407389590356) (ReplayFast.packedGroup 6 0x8400d84cf08ba0ff420a841712b223043b58cab1aed01d61ec82b70042007400d800b003e129416788cb0236003c1e488d71fca25841088075099e105422e421180160bbc482810d12aa13cc02382b7189a0bcc4898be1042101d602383a5074601d21e4c3d900160bbc482810d12aa13cc0738965008e006c00f868907c61dbc485891511ba1f6c1cf8941047207f411e88c105362d2c67880b3057624f41e4891c82371294005801f056e007416788cb07b20bbc48280e712ca04344aa84f3008e006c3b5890b12122374455811b12a21a241cf8941047207f446084071aed046e086800b05de2414279876b121222ac1ec8047056e046c1fe85111aee035c4b482f305ea07fc20b83a500e9046e28480470042007400d845d08be135c26785550236258409580d701de1f5c75680750b5a25e438f83a30f7135de27980e712ca011c15b851116f6257e06b895e9aab078411c4d2b81ce259426184d712a20f8c7894211808e002c06b80f30422230a692c1a5021d25b6370896c894b0adc00e801f00aa014c16a838a87b30adc00e801f07b2129267fc0ef00e933663cb8d0687b313cc00582ef120a19ec3b78911112a2f044858bed171a23740738965021a2554497801119b2250435b869f12a223041f18635169609740e18cf1015a02cc05a8cff08fe12141ec84370f8a1f7c01c4cff926e24bc00887ed0fd61f843e28039080310042194cf1971a13c266cc67b01ce259400581c9073e235c34e88c11d8e0f94652c3dd01ce25940e48937125e00441608d3901663a821cfc0e712ca07245a542ef8016241c279810d12aa0bbc4b08fa7001617bc465837501ce25943de8fdb1f721e02177c00b008e007400d85f3073e25e4652893d05de046c09580ef120e1e2444e87bb1f0e33c2652c00b0bde232c086895509e63eec4834c71808e0e341d38e9d12990bbe029801d00363eaa086c00b0e6a002c0868907039f011c00587890f0a227447b87bb0e2233c2086c00b05de04344a48ff8821b0bbc0058905021a241c3c288f718e23e9c02383af075a01d40e7872707fd31c60058047056e1e0c4bc82f31bd61efc3da42ef8016241408688c30bde232c4b081a505de241c2798047056e0dd45ea838d05e50bbe4b0800b021a230c2f788cb09e6039c4b280470036007c638838d05de241c1ba8dd110e62f5c3b7867b0d163fda639c3a7113931c6023800b0bde04344d0800f01f6241c610c00b00aa014c1c58c211f11313627980e712ca011c15b876f190e1a2c4b48cfb1281308615b800b0f0a23dc3c4889d06b6092c03a84091f4d268600582b700aa014c28480ff0322062c483838b06ba3e72086c0e712ca002c2f788cb09e6011c15b801d003604344b489a10a82046c095890706ea313467d8c20989b2fdc48a87db01ce259427980470036002c00f838d05de0f1414d8233184339c44504bdf8b5e143a08dc047056e014c08d81b1030e0bca4d0c00b00a6007400d89a0821b002c029801d003604344d0c13502623cf40c281b1129316647e0410d81ce25946438909115613cc00e801b0a821514297895112b2101c5bd81e1021a011c029811b0362061c17b491d81ce259433f8047056e0bcc17880d701e607844ac84071ef113ce2798971073e25e400582fb0bde232c18889410d6a208a43dc58b09d9208e3dd877a8bdf0adc2f745fb8d463d1a29ac68b0ecd13ce17d82b7003a007c279451b88123f62279c315094b0b544a243c9808e007400d838d05de26841e444138ae212fc36a44098e4e178c3dc427f8f721cdc3da42798526080a108c1a50166043a0d5c047056e19e417c83fd0a36035c288895881cf002c0d5887b01cd06ae31581ab12d9078e10182f88357002c0d3c785120d04365ef851081b309fc06c4109836e0af206cc2790789011e005804712ca03644a08fe30dde039e29a890681b3002c06c88c1008e25942798949035624140848fc51dc1036602389650042007c7e84047801606ac48284f31292042402389450036007c3b58909122a2bcc3ed891d078a0f1c14d810d11ae208c4ac80d90d6e069c11e81e10662102206cc10909e6002c0d5890501ce1dac48a87db123a0f1c08688d7104625644848af301b20f1410882591226216c455890b171a24dc4978011114217ec14e89550826129449e854b12c2067c0f187fb0fde16cc23f84850bf9078e00581ab120a2524084876b12162e344848af3115613cc48a87db123a0f1c10883c504b2043446b80d910462564450829d0bf6255420984a50d1624445e08047125e00443f18809007602dc278863307ba08640f187cc894b13cc4a48109126e24bc00880df0336329c1728511094a078c3fb8e411d5d208e073800b0a7214c446181a512c1036627989490016039c08482e101b2038449e8539001d104e00581ab120a04243b589150fb6242c5c684f31f950846005810d11ae042427981ab120a1dac48a87db123a0f1414d890b11ba104c0f08211034e228410586368bf706ac0738047128a0adc00e801f0a8a33620d3c01b003e1adc11b410d8212002c0d589050ed6242c46e8689021a17ec64281a68bf7002c0d58905123a0434344810909e61dac48a87db078a242c46e82570c6d069e08484f3001606ac482876b122a1f6c48e83c5021a104c13c8689078e))) (q (ReplayFast.packedGroup 6 0x1d4054832d120a321c48488ab12222ca44858bed0cfa0c94465832b1186082427982db126e24bc00880b11ff23cf44ac853d12a2101c5bd865b0502241c1ba80a7021207cc41988370f923d245b38c4302fe0182058c00b129102a6005811b0302002c023807501520cbc46183291196046c108895901ce2594450868109e613a405984e7059e042c40a8893116e234447489610fae069446b810f039e142c2d685b50cb625e437f8c710f7102a608d821112b2039c4b2800b120a321c48488ab016225840cd88c30152143462183fd0415066e07389650016241464389111782242c46e811b03ea060648c84dd1f8102a605889610016241408d821112b201d415b801d003e041c1a082d706ca02a40cd81a103020ff4203820b91ae0f2429e89550216139a0c0c0e712ca002c4508681042225646438911165224244558b67122a1f6c48588dd09e6011c15b8937125e00445bd851103c207a406b80db15ce0be4730838d078a0a7c10587ed07b63b1a054c2b7003a007c03a810706820b5c1b280e712ca002c4828c87122a1f6c48488ab042225642798047078e0e340548b7b0a22078406b82f88153039c4b2800b120a321c48a87db09e60adc00e801f00ea041c1a082d706ca0f1c0c083cd016225844508681042225644888b29121222ac5b3891317c22f0448588dd07fa101c28588d702260f24107853d0cba02a44aa40b18236039c4b2800b11421a041088959120a321c4888b29121222ac5b389150fb6244c5f08bc11216237403a84f3056e007400f839f0b5e16dc44784dd12aa07d44618341034a11e416b850b06ca043c089895d0162084a1cfc11b01ce259400588a10d0208444ac8905190e2444594890911562d9c48a87db1226216c5e0807509e6008400e801b0a1a310c28783fd0816235c06b839f1232137444783c3127a151479e845b025a15ec2618dac8787039c4b2800b120a228434082b7126e24bc00e8011020e06945f980dd01b60d042c1857f1cc2197436083c30ff10e7e00580e712ca24146438909115608444ac8c4311ae14341fe85f31226216c4888bc112162374010801b09d207d44618555034a36bc22d41cf80ea008400d850d0c060ff4261845b0eee117208dc00b0236241c0e78fa68237002c08d896104222564450807509e6039c4b28047120a321c489891510b61f6c483839f064e232c0e483a186ea2ea21cfc00b120a228403a84f3008e0b6c15b8937125e007400f88c306820694200860505ae2fcc3c484a106ca16d42db895d078e0a7443583a08237002c08d8da9111d083606e85c10a1d07d6073896500162284340807509e6011c1978327120a232c6438f8b0392242c7638b4b17da129208dc0e712ca002c450868100ea13cc02385ef12aa042c1978327120a232c6438f8b0392242c48888dd17da2f041cf410b8422256407389650ab617cc00588a10d0201d427980471186183c1948905190e242c488890911ba2e345e08b2911562d9c23c820d0cba07d406e83d9023606fc10c82170216084c2778595120d0f6637f870912f2173c1ff41f581ce2594279800b11421a0403a80470c1e0ca44828c8712222f042f9855b11860834360821112b22ca432e86ff08f224244558b67122a1f6c4898be112162e3446e850f0b5a0f6405481a103ea1c241ff89788d830a7c0e38216815308444ac80e712ca002c450868109e624dc4978011021e044c05880a904260f2c10b8283037e2ba2109c0e712ca24dc4978011053e0a741098eb70c710f662d680470016066c2e2818112f20f1c3dc83d918e5083623c821112b2039c4b2800b11421a046438911165224244558b67122a1f6c4898be11782242c5c688dd09e607a40f2811b0a1e08340cd81810226083c1e5420d83d2079408d80e712ca1a0449b892f00222b9c5748879015213bc27888b1021e0f9410681a10b2e3c0431b411b926e24bc008811a88f308444ac80e712ca002c4508681190e2444594890911562d9c48588dd122613cc49b892f002214445bd865b01ba036c0f48e6115ce0f743ff88670c6a11e436084688793008400d83c89163039c4b284f107ba1a0449b892f0022044408a80dd01b6068473082190436071c14e81f48c1f002c461821112b2228403a84f301ce2594465834101660b3c44987d711ae152430747d78d02101c1f18eec8c1f13cc00588a11196230c05982cf112601d41a0821112b2039c4b286810042006c6958f768bdf166468f42118422183a1cfcec7073e12962418ca4880317cc4d442cf81ce25940e48b9c84233f0c16780470caa0e9c2ef8210859f002c4508fc308020b3c4a2421184223e1c3dc4401929a13cc07389650d02260c5f6890b0ede25c400583d91fba255466288d70a6e01d442a8b291f62138402385df0a3e14841fe82eb1b16196a1ecc36711610f2626b845a85df00dc20042cf856e0154029801d003e0e2416b4211808e0adc03780fb03c5046e06e80db15d102be1be80af058504361eb863880eb01d44a6800b0bde232c1b382ef120a039c4b2810d12aa13cc02382b70792235c08d8211189a0bcc178890b17da260c15f8941016607e467f893c8423253400585ef11960d9c1ec82ef120a039c4b284f30036007c1c6876b1e8224544a087db047a0a6c1e2411b87b2002c177890509e6) (q (ReplayFast.packedGroup 6 0x35b404280810c5a319c336866b187626dc69087750475319e0438085009e014463345d793ba013c15c86311bb235b403286df11da26dc2eb82070d6a3222200c75d0a8610026b6cd6d0f7632c26bcc14d0aed35de10382369adb32c479189d50ef2339c3ae8051175a1a9c35989dd13b2271c1fa84fd1392279c6748d2b8b1630e2674c087010a1b7c3708ce89a43013c6b18dd90bad33c64e685d51a4102762848cf105f6020c040806500c6019c2c58cb3014a04b406b81050a1e2f7c04e80990b5a347e2b989d099ff1efc7914cf1810602040318c84994b0f4c3254c85826a04cc048810492af255c3b54c738caa021c04080670cf61a0c61a89c698e316d45f94c4d8196140261ac42308c1308634681c9186a260a0dfc90915e60b8c07080df05be05f44888b29178219742038dab15d21fdc0df87df1d3d1bae3c28bb5171a162c2768eb9016a1bac3ce4c0985ea09e41794baf85aa0b440b68bae97cf0ab41688bc587020e0c02f4baf84e6017a5cec3c112052e5e15a891696bb0ea439487b8968b2d3432d4b3b86660cd40204af789b62bda583c4e50bc205242b94af78a5a13f24d4c4e5122d268624c817100bd267e1568f7e9323135c29e861c92f31a7c4b8c1fb0ce125b63738c8492d326fc006891692cb299c6b28a508c770abc31686728033006400b863a92c300cc33748fb97da2ed45c6831506ea083c75c87851752336460f86eb84ba082c241804b11f61baa4acc4dd1f1a30ca4aac09d1bd525464da800d1185253617e82de92931d8417882f5032203fa4a2c4631eea117a4a0cb1b152922062278c2a8baf021404082370eee08ca0e7c1cb039d10461e9876b1226216c5f08909115624445948bc11216237428481a5020e13a42f9876512f6021c040807700ca018c49a80670a0a13f40528557021e045421280dd01b6175c4e885af0a1a35bc5f9893707fa12042c183e708ba2204444867b11161fa420880e70079175e1e984fd0a0a06943b5891317c2029408780db0a121d9408385f30aae109448488ab12162fb4274897b126a175c2d68bf3090224dc1f388810f8a01d449ec9bb018a32da49bc3cf0a19175e6198505012632da005c00b0bad1bd600586f4925f002c5e2491d80163d7a458c00b1d29223e0058e7a90f3002c70c406b801601aa435c00b1be520ce0058e16904b002c4c84069801601a2017c00b005d01b6005806c8063002c01847358016382a019c00b006519ce005899e8c1f002c60445ef801635e22e0c00b1b6d146e0058d6c89e7002c59d44e780162d1202fc00b00bd12960058b06894302cc0d28057022a3a9c3f0803c88f305c40b2835e88030fd428243d98a8a04b21e4c48908e50d36132834c87870c845d7439f82c6053a1bdc26304990b3e1818b58856f18b433c429f85a60b5c19981da842717141ce87a6842316d42fe420f86ea1e72105c3e507ba2bda0fac00b006200cc33d867d118218b4387867283572d9c20584690ffd039e07380a9033606aa054c637124e02a20d5ce6115ce085c12c87ec833707a4748865c81cf071c054c1bf15f101d60e182c080ab037c087405396ba13c2023c32d17cd007605980a8802318b43928fc88017002c39a800b01ce25940238075003a24f419388cb065622840e4832f120a13cc345876f12162fb4629889d11ba00444b482b700aa014c1d387170f72241c1c58f5717fe38840c7819b12da18da0cdc047074e146a00fc7210f6500760cd8945056e007400f8f7b0016241c03a8047033625142798329120a039c4b2832511421a2c3b7890b176a1e1447b801112d21c3c0d5804700161e743c18789080225e444e8961074e20943dc41ab8016241c0738965035618cc10581f51231082e0738965001601d4023819b128a0ca4482832511421a2c66c41f5802225a4005878511ee18b415b876309ba3e220d5c01112d2002c4838075008e066c4a284f3065224140738965064a2284345876f12161e1447b862d121222ac4888bc111ba0adc02a8053003a007c31b86df0e1e07d414d820b12a200dc10c81e105ae0e243b186d7069206aa105c4f3001601d4023819b128a0ca448280e712ca0c94450868b0ede244c42d801112d21a743aa84c309ae25840d284010c0907d607389650d16002c70f821711ae078460841cf86f62ea20cdc00b0336241a0d0c18b01fd066e005878511ee015402982b90716011c15b800b0f061e1c3c48979111e22741d38bff1eae10240a58fd883031a7c5e640a987c62e5c7f840118016011c03a80a9064a232c19689050656230c008895509e63fd4005890680af0dc40e582c28043101c00dc5af0a1900460058fc10022258407389650016011c03a80a9065a241464389150fb60c94465832b1186241c1ba8dd1071a015c0c089591342002c03a804701520cac46181a501ce25941968905190e244c42d8911165219f427982b70042006c17c81e1044e2dec32e83fd0dfe117426186030b5a16d43dc89788303002c4658961122a1f6c48383751ba20e3426e8047184214ac08dc0fb0217178429040578016011c03a80a9064a232c00889610656230c0738965065a241464389150fb6241c1ba8dd1071a137432a8057184201c407d85e10163107c2934057808e01d4054801106560cb42ab80568023039c4b2800b008e) (ReplayFast.packedGroup 6 0x271c34184070cb61bfc3eb404f8cda10044f1806500c6013c03389d90822318431689dd196e321c044890b176a090c17d87fd1d9a376404288471392161c03a407786de0afa03ac40113c6321c48581cf17da2e3403a80b300ed161e2c986e70d8501de20089e3190e242c5c68bed039e01d405a8911178225ec03b8935132a0f8c1ee820b0b0e3a844db499591ba10044f18cd90c6901d64bd8077126a01d427784f10b2a164c7cb493d824e0352423c06700ca018c3fe8ecd009e37640428cb702aa1d7428280931866317a042c9d90802278c630862d13ba321c4888b29121623742088087010a020402883d307ea18d431c844f0dbe07244db8c550ea91ff64ec840113c6318431689dd190e242c5c688dd196e10443ae8087010a01443fe804d0a0a0f4c1fa8635089e1b7c3aa871119c1013665b89d90802278c31689dd190e242c5c687fd02aa1d7c0328063009e0134033805113920fe449e81db108d24f620089e3190e242c5c687fd02aa1d7c0328063009e013403385870376211e16b838918be1d7458245878802278c64389111652242c46e8087010a02046498b4b0dbe211a121c9d90802278c31689dd190e2444594890b171a237465b875f0eba021c04280810486161c3fe82d50376324c31c86df07a614144e48b4b108f271c35b845d19ba1d523fec1550eba01940318067014a024c0628573139204ec4e8458782aa1d7c3ae806500c6019c4c7898d13920294049813b1a3d090e4ec840113c618b44ee8c8712222ca45e0890b17da237448a8cb701121af40aa875f0eba0194031804f00ce3b346ec85870dce1ba449e89b704060c644ca81c90c72066c1e9837d04860f3c1ee865f139207ac28289bf01220bd2121c93500ee1fbc4bd824303ca1f321bec37d1751090e4bd8077126a1fbc3f587cd108e090c3fe493d93ba32dc3ae808501020194033823d04661adc0f08207138e107c32f8407139a03e429345878802278c31689dd190e2444594890b176a237465b808902aa1d744bd8085010201dc0328063126a019c3618c930c6a23b40e581c307a612044db823303c2197c1e787c50fd616542c389c913a2141404985728823276420089e3010e021404080510cf61a2433e89c713ba18b42088c4b18821d54335845d07f214f43e1415582aa33823ebc087010a01441fa863d0c821d522ebc40113c6021c04280810cf619f43aa84610cd627720aac40113c6013c02881550dbe312c4ee85d7138e31a44ec86fd0cfa1b1c65b87d719fe2c2c49e8ceb0d852c2e3ae80870102018c0338051084617b422d857707f2024c28047d782aa01440278c4b13ba175c4e38c690dfa32dc20089e313b219f436f85ad0ece242c48488dd176a22ac31a86c307a624f458589cd139224dc29e87d713a931a604380810d52190422e84630a2a381a625c04f00a218b431486fc8baf312c2d6840113c61a0c33685d719e2319e7ff8766989705543a087bf082227742eb866d8c5632522ebc40113c61a0c4ea876712162ed421281550dbe1d74027805113b21bf41fa8d2b0d86272465b893d09fa141405f8556882318b43148c6882ab175c0aa841113ba18b464a44118802278c33d85ad00ca018c0338767121222ac3c38c43189627420aac66d0bae19ec20089e30eba01940318067138e1aa434e86b713b227744db8155127a2c2c4e689c909fa14142a2853d136a27543b38323121632dc46e80c51d9a07242088ec682ab10044f1866d0bae271c34e89dd0d6e26dc35489d90cf616b43ae8c6713aa05544e484fd0a8a2fcc4da4c6780ca018c03385cf18bf1e1c4e841558802278c2d6807700ca018c49a80670ece242c4888909122623745c68b291156216c76d85fd0bfe1e1c4e885df139a13bc7e68b6702aa30ee78f84c8987322942644b0b80ca018c033858b0b0a27542e789d0927b019403180670bbe17544e8858113a91f5e24084250802278c3ae807700ca018c49a80670b1616444e483e70a0a15140628889136a3b34025831b039d1b0e65b875f0eba019403180670f3a1e1c3c4836513a2270c0a68d1b0aed19b61e9840113c61d74028866d13b20fe41fa85d70cf61a7435b844f13ba26dc2808c871216237431c81c9127919b631e85d7810e02143aa87a90eb5100620089d90c563182200cd6d19ce1d7c032806300ce0144318866d16162774361852d0a8610044e689c7014a31842038cb7018a024476685d70fae1ddc35a89b7181207245a789be8baf019c03280630d8601446738d6d0c6210046308cb7018a3b340498b0b13ba150c4e3852d139a101c29f89d50eba1b1c2eb857711b62744455801a8faf021c0428c670ea91b0e58586311ada272436189c70a6e32ea361cc610d861ad44db8d6d0ee20f8c58589dd0cda021c0428c670eae1b7c31a89e711c634ac44b89d50a6615344e687d713691b0e58589dd0cda021c0428c3b139a31842038c390dfe1c443618d0d13d61d6c2da87c113a930e604380850eaa1d6436f87c1187231e44f34c3b961627746b68087010a14cc4ea8c5f18ce1d5436f8c3a98cf1c446584c5f9ada14cc4ea8b0b13ba278462f8c3b9a56279a585c6310c5a1a6c585466d8c6235b40288c3b0a86271c1fa867f0cda277261dc67b0c6235b402883f90cda277433f89c70a6e328a336c67b0c62))))) (q (q (q (ReplayFast.packedGroup 6 0x1340204043809a010a59fc04d167d017e026805e894b01342524159857a0b0431c815909061fba7d1c67d039618dc12f82bc9f3b1a7438c8f97882e19da7cacaa90f1a2b527c8c04d111e003401986769f1f19f431a4f8d809a16842cf805e9f17137c0174f89819605a40b58f7f0ec214027a8c0cb1ea13e1e1378dd89ef70c4c0534f7584e20b5a6a3c04d0bc617946a34f6f99461fb27b5c7b319ce0be2327c04d03aa3d843278497175d3da628e8e089ebf2d347504f57948e07ac5574d538f82354a5e2c04d17893d467bf82d51e9f09bc7a6c17107113d26139827105b130ee2fe8f0b18753d1e28f85270a7203f2674c04d05ea19d467486709e7b12e46dcc4e10af227642b881651b592396422852109b6138c0684845812203f22d2c1951b71085e17f81eb0d02072431c88db11ca2bcc422885905be085c1dd82bc8b4701342d185a500bd3cd62cf85769e670e643d34f239e02139478fc9071e271e0c47f4f118b6a33f2780ceeb1eda2b52775c7830f1a2aa2770c6db0daa0a441264edb809a003444e4ed79d4e1b62768c38f1d9f0c2467c4ebf8e221b6475bc7b31d4f0a3c1264ea582de0b4a24cc04d07de3afc325864f1ba61264138805e9d4307ac343865e9d3f1d7c3ae81931dd53a5625a84729d230134237805f0b3a04fc2b94e8f81f20be2745c2b5119539f639687b89b5b062c6d64e7b82ce06ba73cc68907c610ba73ac14506c139a620a851e9cc302fc076812e86f30ebc1d68ecc839b07ac0f781cc82af24543ed890b176a0de40ab879c9c8306440514e21866e36fa70fc4ad1da938663a98e1784c20aa270ac5330a3d20061f188009c1b07fc3384d3f87c634fa705c48b08e937ce52f81c9141937766ee8a0a9b6f06441d84db18af215c40b2814e9b5f01642d54dad8132053a6d4c04d0f6a33a43d84da5944a27bc5138d6d860e0e3c7694d3b809a003401745859b4a2a042c28a9e9a730e1c2bc857102ca12542d54d2583f20bc2690c0b30626349268fc16d07153476196820299e30eb46784d1b8bce33fe39387b099e31ca43d94b17962e2c8a676c04d001a241a675c45f08c2123c1fc4ce983222cfa673c295111d03ee07d8520911f01344474ce1809a17a4006896919bb00c401782f88dd70aec375420b862e082a66cc31f1c191bde37286f693630acc4d84cbb809a058402f46eb802a1baa105c68d1d49005e00b820a877f0c141df4ae980562ba265bc0291cc132c63418d0e995f0c647c5490d86422432656c3111ed1328e1888d38924f1a044934c95897e3852644c6811db525e638d8978856f1c8415b4c7985623d5a639c28d049931b625a841e8c8319047364c6981323d3a630c62d11ed3156026800d1181312e20b8e10834302640d04c41809a00343394c25817e028a5fcc04d17f130462c587d8979f2074459495f865e25f241fc817107e044c4af8218974f0dd45bbc2fd0579279e1cc81eb129925fe0cf8c6c8baf136c3b143a1862a0e82033c2b1074e0bc2032cb290cbd018e15580f3064e0bd2026c9e712fe0134032806300ce1e1c2eb4b6d92162ed41074b5b81660c0415f4b4b8d5e2c12596c0cb16170cc416a4b058a8e0cdc3bf4aeb8732253256fc6930ce127ae45c8ca693c71a543bf49e19fbe0dfa4eec5450a0127662708b7693ab0cc42a280cb1b7d2736156876285430f1c1e6827b0541212e1e383cd0fda09ec42582a09393319431b49c7836e18da4e1c717182126fe0dd8c928baf175c4e849bb8a8e3c724dbc3e51a0d26d6242847f0c0926560e4805092f70c4c7dd493585563d4247ec2b11b01233618283990d022cb22ebc5d70ec5211e297852082af055c1e347cb8f960a823fec8fd0fd50f7e2c983df09d91f5e197877e8fa70e9c5e747ab8d2a1dea367c0d71785104618380b306ea2c5c20845c7878223342e346c381ba1714287466d89ca2c122ebc4e5196d161e2c284ec8a370ab416b441187322c8a200c69915bd090e5798b2282ab0b54048851a810f0c6c79a408384b20f12040c2f9044e0bca028c767166618e2027c38d1ba101364f3804d195e013457587d300ce01444ee804f13b218ac65b8cd71849013e20089e3009a2bac3e9857b0ebe1e0c64389eb12162ed4027879d0f121e141b289c313c21eac3d88cb70d9e01d60a68360809f013468e8ce8809b013c0aa840113c61d740288081139213f403a89d907ea013433e89dd1896175a026c40113c62f2c028875d009e02044e484fd02aa01d41fa89d907a60134032806300ce18e431a86e113c218b465b8091018a14847668b5b039233b203ac75d09fa10044f180670c523afc4ee841f16da2e3c3b389cd12222ca403a4081809a029402781550802278c3ae806500c6019c02880830c5218ac4ee8cb708ea02442b8852113a231cc040813a810705540418087009e187c4ea858b09d20134052840113c601444ec83f9195a02762778081971a2e9a026c40113c602744da8321013a26d40aa8083010e013c30f89d50eba14044e4858b0802278c3b58cb3121602cc5c689bb09da19b402789c907a610044f180870102276465683e3009a271c69d862e813b020c027875d0a0227240408135025a0bec65b81550106021c027861f13aa10044f180ed01d62734799809c810b202405b40758802278c31489dd07de) (q (ReplayFast.packedGroup 6 0x23f48848d79120a1a4c6584d7989ca35e2658c8ff001e23dc46b8cb1118143563368f1ea0ef43e41e983a921aa178c2e78d47001a33b47a99077123143561d490f90cda43d486a8cdb9c4e33b25b5c2af19b50c6e5698a7b144628ec5648a9d140e101c18d803716d53bb653a8a1d15862a5c7768a00a21312241f94a1389123c3a4a0ca431282284a883c0c501860e1413a805e9ddb101c77641558556055417a493b800224ea882c3bf13e5440e1d691019db61e2467650ff94b2329c4f950fd89ca43ee4838919160641dc48250f980e2375c85242eb825a0bac09a50f780e60ec261bcc370f2641640a690f506aa42f41e990b709ba15c433d83a921aa33b447b88bd0dc218d459289110ec618bc3b3869b1a8d43d60368dd6a1e70aac16a50f19be6289a877c5dd001a1cd2306c60b0c1a1d5a876cdd70ae143ae3708caea1d32b343808ac6a1cf0cc416950e5889a123c26c50e38e961adc0ee838504e9438653a909fa13e2b0a86fc73510d537e60178c08986f30dc6fc50dd85521d5a6fccdf9216d436e3b38b331bf537e61c390a507a619ec86a800d19da0fdc47b88bd0dc237e459289110ece43663598904986f30dc1d490b6a1af307c73350cf862a0bf45274c37a19e0e1c852867b076e0e1c86a83d3134a30da86ac5e30ae2434e272806c986f42742ba800d19da173c48c8f5311ee22f42c58c371bf5269600689a507f1433e1c390cd219e15c2868c09321451e4e7078a670f262b32867c289052e431c3ab87ad21554336272806aa1972b045468a7b15aa2b247008d2b156d43265338a3913062882863c44d091e0fea862c05b00ba0e22861c3751461430628a841ca17f13643ab50bd832a063461950bb85120a5c84150b99fa21da285bd07b215142d629a8a22a16737bc3c78a66a16327b477189f0a15f0a5c14786d6a15b288c5698a3b0632288c5648ad31dc6294a855cdef2153425c56a508ba1162b4a853c289052e1eb43ab50a5832a06342ba50a382c2053a600ca9d1592300453d50a1889e1402029c0530ecd3d5e5578a6114663bbc4ff4a179eae285a84fcc43152d41d683a8a82a13b178c2ba509b8c7237ec51a81c9143942667188768a12f1e0c846508fa11e2b4c56a8767166637f284ac7bf0c39424e719876ea1232b4c56a8a8d20ee2ada847d07b211b1e2c566508b8f162b2a842d085147542263c18ac6a10f014455f508595a6288c4ca8ac0a1071f0c3ab508186660b4210bcabf158e28845288217147141fe56a8a9b0b6a2ad283ec7011a1941ee3c18f70a0f32adc43d8a8ca0ef162c68350758b162ab2839c2d105ae0cc406850718896123c1f9506f85f60c0c17a8968a0db1e0c811506b96320b7a834d02320cf1e0c676483380be11bc4195065855a1b5c37885c11ceb2f1473a50638322062c1b1506185260ee282fc18b0132041282ec5a11a95416e0e483110431239e33e88e70cb93416682876a97d70ad41b1431b86362faa0cec19d0bfe05fc0894b6583d21c1432e41bf83d62444594865d094e242457981bf05c60b7c6d5840f02fa2d9282cc4dd12b2375c2bb4ba18a0a02945d050578e261c5469d50558eae1d4414282610d560aa2829c7210f7141463b182af0065413e3af82d4a09b18a433786790d320802825c4e301ee149a824cfb30a5e3132218c1a3034a10c2414c8291211411e065817aa08b18a434c8670a08717a42f3888ea08303ac1a0503f8c521a5c24c502d8bd2179c81e81ff205a1d7c0198678a05b07fc816503d856600340ff8e8ea0771d8481cc03105f140de38f87b89cd314ac734503583f20be2819c5031ba6033a818c1f905ed045e282811709f940be1d780f505f13e5e3958f9696eb1c5c5ba502d85f23a3c017502b86ea0f1a200c629080140a607c802ea04f0a243ab5025832a12fc14b9023801a23fa810c0f909c6149a80fc4e311fd407638c871b1a75406e3ac875104da0aa280cc2ab064a33ea80bc41b001a00ca80ac169035d404e006800ea0230aac1928fea978f3e4462086650eba149a458c1ff1162149a21bc433178e10da807c7270f71403615583251a49402e53c878514e94026257841ca00f05c42825005808a15440985003882a149230dc045026204ac30d8550a0030e9c3dc4e918ba23a427ffc7151ffb0a943aa4ff9855e23fa7fbc0df1a413fd633e83030ed93fce12686d89e4b3f347924cb18e0232c27f3cfe70ecd3fc66ad87b30e3a34ea7f5c1fd05e93f963a5874104e93f8e2be8cb29fbb3f742b94fdf89ba30cc7eec571028a11bc02f4fdb89ca23027ecc32f065a01027ebc52d171d3f5635c8543065a1dfa7e8c321061227c27e2c32114013d663138f590c393f0e3c9879114b5252601889489f83150c3598d309c9f19c472786749f771cb43d94fb98e9218826c5cd8b0cb93ece26d8a9b09b613743c38a8e9f630e9c03387b905f20cac6f54cd585a2335416b408384be020a0e0c25b03813eb61ab8ea69f531c4c38a800c9f4f02fc4ee4fa59f4a28643428ab89f4b19f43458a1a93432afc3458a20809b01344d04b3b809a2cea5d7c04d175d2f9e0268be68017013400546f5809a1bd2497c04d125d22c602688b090f3013443c4833809a20ca006c04d0019183e026860e8bdf01342f745c1809a1702279c04d09e5139e02684e68083) (ReplayFast.packedGroup 6 0x22042bd83d30cf61f0c89288fd05d60ee4038814b032a0d1c61b42eb808a0e940d882eb063634cc12486db0dae11c47d490131ea6254463889049a67422c3b38911112a1e2c77648fd91fa43bc69983b8a24b01cc892508f8ad612541fa869d089a114c57e912f1f1a13ec2d0859909ba220417383d30cf61f0c8139133211e0ee40c8814b032a325439d81dd068d1cee3af8ddc868f09243b186d70e760d1a847c3a5056206c41758341211e092413c82f520af34ec82b84710db144ee36d847120d943be87783b90322065429250ef874a43bc6e151339f1a0ab45e291110376098c1b0814d117a01444824afda2661aac57e51378bbe44c459f87b095fb15ac89782e7226618f47c68afd05ce0e9c2b58881225e0eac899863d07de01142cc85a1036213ec24a864722220cec09a9137227644fe565913d8f0a2b4289dc69305ce0e9c1c683d30cf642644888909112a2bcc776878522732a6c51c8a511b82281289bc4dd0bbe175c6188520a26715ac897859905ce16841d581b1074e0ea47c684fb110212541c683d31e560fd42299131226e09bc13186b722660ab41698361067e417c1ec5137874e0eac1d4838d222244ca6e2c5e30e4e3712899c67b0d3a1adc10b833b026a377c89982490e221b64238800d18aa22844b48ee312092bf61248afca267377c89991358f0a2b2a899c7671216237484d8a4915723b8c50c51318bbe370a888c2ad222144be2b59103a17630a2858c1911a750d1e1a9834704e9220627a888085cf0b9c6f6cedf076737b453342e787661a9c1d9856b05ce166485d42e78ad61e4c1d9863d220613741f785a109f613d489782e70d561e4c1d9863d215e0e3402290b1067636dc09842e7a15e0e341d781b10ec63c6c15982e706f2241476d8f53005a04d41b383c312a144be88184dd076618f43c98d15215e44ac1d8512d861a3b8a895c763055e01a2894cedf14d1449e2ce805ea24b43948135123855e1cd26a6ca65146e0dbc6a6512185ae0b4419380d09a9b2a2450f8a03146e02cc18b8d4ca23f05bc0b882d6a23b0c948795103876615ac85dc6a918550fee6838a56876f0c9c87943b38f2615ac1d9856121aa06541db81950bc6440c1d843b38ad62d7c2268c2909f60fec2cc84dd0d660ecc85d8191031a01a415980a2a16342c45338ab515a228e45028367078542c63c48a5d13e62994513837507853776051806887f715ac3c98b5f089a114c22783fb092a3cac1e9871107f2166427d8f8d1b8a1c4459e869d0d6e0e3433d9103223a0ec46db8187025a0cfc034898f1bbe446c88988731eae445488c876900a242c4485890921e22fb45798ddd1646250288ec6b70d3a1c441c6828f05121d5c03590e3131e0bec88d8789147a29845328ee31419446e5288ac715a23b8c51051198f12299288ac78914bd444e42f8bd70ed2287c5628b1b149d440e1d79102a1b31e2476d4b5f892a0fd21fdc7930ad6125479583fb032a15842ee90d51a760fe45af83f487f713842b584951e560fec227851e87f7138424a83fb1e2e168427a90d8a17742ec1db5027852e409a86cc5251b5a15e285ec6b307e9429e6768d47204b003447b90db11793c6e159806c992b01c40c68c379bae15e2509ca8b1a0e2b422b5cc37192a3c6c31e8647215e15ac85e8a1321b23f7c619824906961b5c39d82749427137450987af0dae0d4c3b14a1389ba30cc1aa88508ad73c6c3548a13032a325461b8f1b0c7a42bc2b59109204915ae78d863d192a30dc50987af221a1b5c2b5835310a1284e64a8c371e36284c8535111978a0b5a78dcf1b222242f464a9113222a43668858f1ea04b443425f906720493c6e88890bd192a444c88a910b09ba30dc1e987ad0f5e178c2e7910d21ca3c5c22790d9117a0e3478d5115992a30dc1e9829707520a3c1d190af002201ac886875f029a11bc78b8361178a1acc33d86b7222a085a88bc78315a544563c19084a227444485e8c950cda22f488988ff00d601b48335113986e3254336806b00da42f4619834b1fbe092426e857107a619ec1d3896915fa1b343d89113164a244467b894f1209444e33d863903763f92888cc95186e0e1c6bc90a7221a1ebc1769024a21b1b5436c875d06ae15da853c5710aea1d741ab86da992b429c88690bd186e18f48579111192a4402888d0af1866372c0a780591d4e1b5c38883b6a21f1384877510d986e429c87cc63d0d5243e26e5c4e51b960032883c18d00d213942b950f9a2123b841f950a7a14e30dc88690bd076e30dc88690bd214e1374576800d117a0e341e991070f5e1eb42e790e521f2113c86c8f1b9ea6003433d80510ece24543ed87570d6e0a6c45081c91d9a313478d88c2a1f33c5c87c83f4a20f13742b885731e2e434485050a7986e443485e84dd051e0a2485790d51e2e1d7c237806b089e11347d3850121a2031461990a7221e1ae40ee9106a21f137428083b301220314144828f05260bd4883822f068144361c390a521aa26948698571097e0fe487cc05d1dad26961c389a50aee0fe43ae8ee180ba3b8286ac2971c5e3b5a61bc793186e41640a68cb19c4e241a61bcc370d4e30dc3c990d5196141de33690f50ae132c633d907721f232c41dc50d580e6375c6bc806a996319ec83b90d50d5232c2885c00d096e35e2658c5ad0c7a))) (q (ReplayFast.packedGroup 6 0x1c4c7f94df580e637d28cac4dd134a1402892c36b231614fc7949175224a13743598f171349464e26e89a520b2375c03890d0a31f0b9c1b5918b22ea463a8c8cab91436260c519518f89ba1acc69987bb04fe3c5c02d8f350f6617942f1871f2265463615583291319462e1b5917523131acc1fb51758d4e0daa8b6d17515353e0e8b68ac69d330b5c168833501a110f63de8f8286d710f43498ded06d645626b3c1eb1acd0dae173836b110210f485d83ef22fa3e3427d84dd0c8e18f41e9867b0d563a62872c93f14f13a6674c90ef0ec60acc4834e998ece2444594889521ca46243c48a55141a29845138a59080e0e8474c8432a313345416b82d922bb0abc8ae517da262360c25e841ea1cb099487286ff0dae383a872c78914aa298449f8a58a11f03bc69d503b861a101c8c3876c9fef05f45734f6f8a8231327a0c88f1a760bda71fc4e520750dae1b5879295df38fc534441394ce29742c58a568317064c0c5857486d72bbc21e863d1ede1374209836b0c8e3d02577c43d0c7a3dbc26e841306d6423c8728693211e1aa433d87c322e61bfc0a48c330bc22bba7a0cf4121ca3fdc3e191729e8313742098ff72166137420986d7204623fc7a08285048e14043068879028630ca8b9d0550dad2bbe87c8ad30ece2bbc48450f98f1e1e0c533508f8ba205246194f6fa1f210f2209c47108253ce618a8a3a9bd70aac19282d095df42cc5648a9d15de29ea5bec4710b9a15c2119c043067a08ca229ca95194e27fa1b5c36b0bca37aa1b5c2e722fa13741b585cf08a615c24c3c00d0286251e8af805e88a7173c3df91730e221eda1b6c40716f90dae3c9843d0c7a1c448be84dd15da0fbc35580450d26191c17383d30cf61d8c13f8d830b5a46242298089012a0abc04d800d0a020cec13b915f0aae43bc09588790332054c1b58a65143e2b145278a37060a07ac1c78c57211e21ca1b5d0991c66242c488890912262fb444a8af31156216c79c8a4306d61e244a5898b14aa283452e8a271cba3b0c75e8f6f15cd0dae51f8a0b147a291c4a38987144a3c3472e836b06d946263b182b31139461e488918596523a828c1c33b0255457617d915c913b241c3c4889ca303101c7504a4394b2290c1c78940a2ff28fc6218a4aa2fb10f487c8792a2f72b1c54d8d7514f145e602c814300d609328bbce3d13a545d6548858b14f945ce6eb912f0bc61eda0adc05302b6341a598cb310ed143fe87f8a3ca2e30244017516f867e26328b6c58b155d3d068b5846f0dae091c7a0516b8daa0a4436d51698e5238ba8b3ca4914620c0c15f5165951628e462d8a049d533aa4533516383620f628afc729048e1b5a8adc2b300d145463dc912f0ae145360e882d0a293172c5c7512f8972375a871c26505ad3b861cc8a3c887b1e4c21e875d09ba0fe41c38ee0887b10f46f64ddd829230cc0c98ddc82930524034504185f20bc4820802ea0732ccc7634ff78e2a42cc8114d4d9a9a33b27a0c05f049a030c03549a58ae245342bb444d9e2e1aec3878cc2887b1e4c21e84951e560fd42268dc505ce45443888c291f1a2bf427d89a521de37ac2f288250ac21d7c36c8e2f04c6099416b8d4c9bd70b9c13f4d4d801a228476d89051d9a2a2645e836b1e8126963888deb04fe17942b08e2f229110f68ad844f134a1adc173879322a21c443d9843d0ebe37c41c38501012a114e46088a1113a241448b8309207110f6173879304fe179438887b322b61adc8a889a5089e113489790ef087a44c4229876322be3e048b1833b190a2a241f5850100be434487186d30aed2a261e98ff715662a242c58d4c9fef377c3b58913122a2f843ed8da50f123d5452c8a3d13e63fdc52b5163a2c6140462680c511862c0c44e8905122e0694190836b071e2f528b1c3f9070e0174862857703b6458686882d6a2bf016c1fc85010192030c6ef915d9182228444e8905122e40e61c78ee2934b456c35b89a51bd70aac15988cb120e228445e889d06d63d0448249a585ce1e4c13f85e50e221ecc8ad844f087a44c435b8aed0ec645744d283eb0a02017c86885771bd61b4c8714deb989a03146f59038934b0e1c4d286d90aee0a346d682f8a2bb016c1fc8501019203340618341229d456e173879322a219ec8a285ad0bbe455c8acca650f122b428abc767121222ac8aa878914aa29646218a60a2ab2a6c8a9cac7188629e28a8c69d0c5a007c78b8df0a29f00bc179514d831e4342333c6670d760c9488e822105ed199e3b1866705f1452e0ff82f8a2930034017888f05f1451e18490cf1449327e09a898f193e04c2711cacf0f0a2b52610ca491c4618d253bca65157a2b2c53b8a1f15a228dc3708c2097d314a45f451459e2e0fd424a8570a2870e4c5335141839228e2853c5e30bca429a899c00d029d44be2e787bf0c3a44962cc8c28a1df299c5688a2114a20c341c7911aa17b2afc53c8ac715a22a6c2038fd116f5423e42f8bd721320b7c5274da59b4a28ba845c5ad0af115ae2e684c085cf0b9c2b58eed892a34ce35390bc992b0a3c1448274837b0e8c15881bc98e329241818a30986f092436d42e78ad612541738afd8d561adc1fa48fd832a32521a3c76306370ad439a42eb958628747718a4c85cf15ac897849505ce13ec847864722221a4c1f7863d0b322bf47c685a109ba) (q (ReplayFast.packedGroup 6 0x22042af8f8d0b323d8c15a8afd07a619ec333806b214e437a333c67b07de199c34982b1172e230448287351142235c81dd03b001d1f6606982e706d6062c2b0857b07a619ec8be875f056a0ac47458b970db6241418182491f1a1f6448c517d8ac6157c1b1866704923e34614420b841628e28b0c0d11319082e53c8a8b14422afc55a820b140943ee523858b14813ee687d8ab0873f0e7c8b0461f9f72187a1a0c34105e51d3613a8fe50e9a188a8bac76721fb24244559154a13f2f141ad4e2583f20a6262eca7518ba427a6eec785146936361848ada962712c425f875686b31eec6ad40d381a638921a6c6db06b21d8a069c2e7069a034c4cac7bb1625034e1a686a706d61acc78b8d7900da01ac0698ee920d10d361b58e2501a636341a68afd091235e42bb83510db21c4478f434d9b1a0b9c1b58e2521fa0d344ca80d3031619ec1b28ddd0ebe34646bc8905119600c401788a1117a0be40e4913b859e245a68cc75f0ada34626eec3d3227612241c3917d227615b48a083630492092c02f816d207237748854d8d869a43f42d68e25132a034c1b5818b05ce0f4c33d917515fa1adc02d805d091235e47748905119600c4017886d10fe01ac46088d7120e22f40368d8d0ed224444848895115646143af82f9122e1e0c47f85df0b9e404c58184071aea3c345bd842f098a2cba8c2cff320d945d64ca834d21fa38941b5818b05ce19ec1e9917522fb440c81c517587a644942b6835d056a40e21a6c6ab0c7a43f4712899506d60b9c33d834d0d5245d4892856d22820d728bac7110bbe440c36a800f120a230445088d70ada101c3b38bff1222461448b434da1fa3894069836b069a4504428516b82da028a8a0c2b51e3d44ee2bb83510db50d36069863d06d61c4488186d700d60d3442851038bca0ad40a6847d221543f6069857109122bf487e818b06d626541e9867b0cda40e648288cb117a23044509093039240e287ece2506d6034c2b9814b1fba0924336890700d618f436b8711227541be6218a9c9eb315c42b98489028a017a712c0d306d641dc6ffce6f1af232c26c6c02f00620bec18182f7122d113634e869f089926561b5818b0cf61a4c34e869f1e2e35e44ca4d8180a218d4370895299432b2c55d8a35143a29340e482ce932b0f4c4ca40d389ba034c8c486a701a52f565648a2314f62a7452983bf140d034e27284dd03160f4c33d80d307ee1adc4cac905119622f44ca88a096e7088414c4953a2822882069c69301a521e65b9895281a70dac26e80d3089e44242708551231613943b0875d031619ec48288cb0062235c017806b120e01b47ed800f20de101c3b6891116521e1447b8ca10da9034e34984e509c213743b0875d03160dac17383d30cf61aa41f9910900b6034c43c918b120a00b448c88cb0062235c017806b120e01b47ed800f080e0be483789a90eda242c4888909171a1e1459488ab18b623dc67988c30daa04b437f81990cc20dd416e8bd490f313740c584e50d520fcc02d80d307a619ec482802d1232232c017806900a602cc0d8812d1185062e1b582e7055a36040c5849509f63e345e28d8d2221062e6c084dd06d60ab40c588791bfe113c27c877707ea0b5402e86b503b537fe0c5869b1b02137428080c5189a37fc1b5818b10f20ab417386b31e2e0fd48a28f351c4a21ac2ee841f22ea31a42914e258b5a137428080c5189a0ab48be917511ae2304461800f122e101c71288bb16523a8435a88a09bff36040c5853f1e52033426e8f6f06d621e435983f5091e1f047ac4879855a199e31e876283170dac6c084dd055a0f4c43c844f09f237fc78b91451af2062c3338b151961199e2d6867b0d760ab448288bd120e2c0c460876700a2242c0dd88dd16163e3c46187971219062e6c084dd10f2113c1b584f91bfe45140c5869f089a173c85b418b85ce360426e836b10f2113c27c8dff055a14a47b78f171af2062c33391450b5a241446b88c31182245c00780df1ae937fe32383f1222121e61b58d8109ba0b9c1e9867b0a02033406288790d2643f478b8ee90d3e1134482806b1bfd43f615683d307d62f1402f835b19ca0924122814b120a37fe483806d204921e66c084dd0a0203140668c4d06d60ab417383d30cf621e46ff848907d63ba42b886bb0b5a241403588bd120e01b446188c1190e242c46e8dfb11ee41b486dc8c100da01ac46b803122fa1c448098d7501be3ec448b4dff855a2f1402f835b0492241486d88bc90f30ab431e864707e221e45e28dfea18f092485b4dff86b609246584d81a2060dac15690c7089e0fdc31e8d811bfe1a9c2a84dff85ce0dac6ff90c7089e0fdc1f9805b00ba18f487e90b70b9e09fa87ed18b1af23fcc036916aa18f43f41fb86b3218d43ee2c58a86a18f0dac1738dff1af20f4c33d90fb21fa0dac86382e71bfe35e484a8f1ea29f453c17c83270315436e47b90db120d462e0a585d10ae943f635390fca2eb0ca48a7516ba2d641a287ec36b05ce37fc15690fd224b35e478f50fd8d520fcc24790950c7a0f4c3b1867b21f942562e790949fe71c444194dff855a12241c38bc50c8e0d6c6729111029a32ec12490f486d70dac34d8dfe8317062c07f4dffa24a0dac8c584dd22ea463c3598d331e2e016c02e8495232a14b42b885771dd237fc2f8809f00e6) (ReplayFast.packedGroup 6 0x1fca0acc1c906321da448588dd0c7232bc241891116522f040cd89150fb62fb40ac870711ea0e7404190d691eb0c643fb88f51f461bb20acc1c906321da448588dd0c720f744888b2917da32bc78c8ca302b23cc416051c7816a0dcc16151c58306470e0af81aea37f16644c851bb8a56370a091c4dd1746135c29e85991322187c3a0818302be062c0d7845b024613fa8dcc52909f946de0628fe0a36b2ba432d519980e217446a151878a8a2b728bdc0eb005d2b7626e8adca29f149c2238520a07705942bc4f158c7e3e3478a466794520c0c51f436f8cce40ec315914f06de3fe447f8b5989ca1d8a1b7cad50d562b4c37791210cf6288c51d8a6906de18ac328831903762d62893c4dd224d26a64d48d03122d449e0669126a29f199c85944cb8782229c265513b86ea2cc2265c433086a11ec26551218c8a034a81dc6670f253d061b086cb1e4615da6b8cfdd0aea1d8436583608ccf199c589c6ef216d18fe7c68c328acf09fc2e786a90bbe16b4175863f0ebe1d74355867b0ace35c48d18f41162605342b68031229d3d0602c8f63070205348904d7184fe177c2d6867b235e158c1c08b1386c6093c14682f901ae44fc62e878522f5159e2ef85ad0acd0db61b68a788acf44fc62e91bb0ecd0bae3558567071a0e9c1754a6f87560e9c1d4800d16250bae8cb91351c660baa2b3c6a90d5619ec13f85e30bca1d7c2b3814d1ec60d741c5805b02e229ae23a8d788acf1d7c03591990f510db6535858b14dd08162b386a90d56199c33d820507520e9c1d5836d0adf442c336436d80da1ea2102c18b0ca208140eb82ad0ace199c1b68bc5059235c43a4849b0ade46d41b1456f978a11ac0a6814b0ade345481d4d718cce3d041b1824f1ae2433424385769e8305340a5806d2076356c7a0503b8d521aac33d806b0f5325a462a8905114234ec46b803313b240ea1b6c2ad236a0d6a102c18b0ca21aac10281d885cf05148c742058d5624c40dd86a90cce19ec134826f00ea31e4102806d16260b9c13f836d031e1ea414c833b1d9a33b46a3837522752c4e1c683a9075625a48c38c5486db24c463c80750cf60b9c13f818f1626177c6ad87b312d2315448288a120261bfc186876d06da235a175c78505d546c62f18b34a35f46bc1ae45678d521aac333818b0ca2159c39b91b1055a075c7c691b7059a0b248dc91bf07520e9c1d5876309c213947ed90d31352235c01788a1001e186c8e0c3bf12a146fe15683630ac61ee28ddc78523762b1c8deca79080e2a6a8ddc91116521e145638a2114f23a8452851b9855a46d612790cd0ec546c635581d90d5624c48d84567a27e062c32886ab0cce19ec8da81d7236e2f142488d710ece2444594856707520e9c1d582a90eae1bfc38e896918aa003466388a08acf0ab4355867b06c605342b1814b0ace1edc68a86ff0e3e1c744b488a1198e31528dbc2ad2336159c3b151b58d56076435589310cce46c6137807518f246c48d9c38d231146c617391af8ac609fa8d6c9310dad44ee036806900d6232c7a0913aa33b01d447f4d2783d6349c5958d6a80eb0ad403a51418f1623da893cf8d0a0942b6156814d233a19b2833d1710a052bf60a6866d1ec60d742bc8f8d1c6205c4310c48b0b55115631184550c41199e0c586ab216e199c31591a71f92408c893862b234e3f24811814b15fa0e341d290ac95fb1944173c93105ce0762333c667216e18ac355818b20ce0ab432881d715fa16941c18bc5106611bc39c849b0abe1d8a833c62b1f92469c4cc86db0ada419c0ca914106c5199e85b862b1f92469c355818b0cce46ac8d69127855a449a8d6c62b234e3f248d58651029624c40ec826f06c20ad448251ab801a2412333d0b70cce0ab457e912790a213940344afd8c563f248d390668ccf42dc35486ab031619ec333862b0ece194449886d70dfe2444594878315f92e5e1588b969f931c547e44e318b36449a333ce3114662b1c270862b0d52062c33d86670ca2292c0dd8375059d38c633d876712122bcc35486ab0316138431591a70cce194471881bb12621e0c36b8a211472294438a81eb059e33b416f836502960e341af51a998da149a058cd3b0161469e23887130da946962cc84fca34713f428280cb0aad468615684dd029a19b4062919d0b3e075c88846678cce40848cf50559ec63e326d7c05d1b5d35c66b89054a33f00bc293519d8af2122c5e2919b99ca0d84147824ea33300c48205197958e2884568912d14a1463e137838aa313245c4609187920a44b4450466798da11362bc814d00650b9e137835e8317034c34d866705ce09fc069818b089a42da85dc78315a1062e34980d3831642ec61480d2a30b1c7c3db518387262bba8bec04523050fee509878907f5431e5e282ad1d3142ee0c590bb01a5427e47d890aa0732b2c6838a868ad713442b54eeda2220ab4131909e83173bb40c54afd953629e449f8ac683170b9c0c5866704fd18f6203918686d700cc01785248317034c31e849505ce0f4c33d836b03162bf485b8f8d049245f43af8f63029a40e231ec0d305ce18f41b590c7216e45f67c686db0ad245047b150c7a18e3e32333c6671ddb3bb406950a7956a3c3e3c48a5c8fb304b419f466781a60b9c1b587d90ccd220648c8d071209199e24a86671e1e0fe2333c4950ac6)))) (q (q (ReplayFast.packedGroup 6 0x27944d58973011205343368b071af22efc885846f09b20e8c8138a510dbe17044a68f8f138e054c1f08f4493972ad42bd8f8d0bfa1bcc153908285db121401d8eb51b863e342378d7905d9034e2428c3706de00ec35b84dd0b32034c4e5867b0f0645d24e5c59909ba46e203cc07f00f2272c203843481a7034c78b8f730b81370e75a8dc2970b19ec5c250a180761adc3c18a789b873e345b08e7500be0d5c8938dc301a5121624290ba9cff445455f459589aa39fa242c6bd06de00ec35b867b0f0625cc4f28abf14f22a2c2ca83e319361d9c12e890b171a2c840ad84851ccd30de61b90baa107130c8414eb58de63ad2839c1230af130de61b90b697970e040e882ad05a116565e590a0886f19b402c82ad0702074483940398dc21b9c3cd89df12d629d454383e30b2a021c3f687e1114a00e421b51cd80da11d2117c16f223e08bc1694c37986e42ca8e5c78914c147263c48a56a3771e2452a4159855e056261bc5ad06de00ec35b867b186e1b7c37980830ece242c46e878321472afc850ca79188a2a2a7efc1451c6235c40b48622986f0dbc61b87e29d6711bc0b7805e986f00ec35b8c371d6616b40418eb5054e092402e84dd05da053415a8afd00ea15e413784710f8613643ab90271f5239041d280bf040e08ca759c5ad0b323aca7a0c9190b162c0a720c2b515fa39040064f3180be2f140b782d89d4b3a9402f4f29828a15e273ac2ad1cea017a61bc03b0d6e19ec2d68c371d6719b41764c378af61e0c75945658eba159461b4eb394f23acc5454ee389aa3cc275ac381054e09240e882749b870ab45e28f40992f397c2fe87ed093e22940ae4a1b89d630ea3d1c14b1ec618fa3d0c4e1029a0ad457e8bbf06c61784125800c8c030ad457e453d80961fb44538ae70992325a01dc03b2175057657384c9033e1802091c14d120900ee1b7803b0fc5020e7c68fde80770dbc35d90b7007616e433d812302ba1b7c37987410e8617047c6853d0b8a020c50d8a3306323242041c36f0d76171433d808321262ccc2dd4627944e32bc50645c59f1a137489380cd214114f629e862702ce3ca20aed089216e00ec3d0818b02460dbc35d85b90cf6020e35e8783161225cc4f28a210a6a24445948dc3010628e44a987a28107288429a89150fb6244c42d831f13ca26ac4b982b90b8a461c5028bf3034a3b9c1e3815d01052d861568bc513711e860c5836f0f4a1aea091c123211116e6378846f09a60fac2cf849a82470dbc35d803b0b5a048c33d87830f42288429a89110b722ca45b0499180f601f41e5461f986646dc7f08149214516e62d691bb20fd060e7c682490b721b62091c4dd0a7a16645d189910c3e1d040af81830316048c0d784ff017e00ca01dc03b21112bc600688a08f4732bc18f8535121623745f682bd19463b1c1b984831ccd1bb624f865a8b7315a41b0439d88de134c24d403b86de1f8c01d85b8872706fc63d421b92e628e44a988ed1f461bb20acc09305ad00ee10d803b06de42dc35d867b0a6a242c48988dd10b616ec8bb89e10a6a24445948dc31d26242c46e8c051226216c5c6831f0d7a10943c18b0902b228e472f8e3901060e743d185c50cb61bc423784d3093615ec2fe849f15e1020e48489250f1e24543ed87a701061c1c12c421b863e42dc1b786bb09ae39fc33d821b0ba217341c9878313c90e4e4f0876912222ca4749890b11ba301435e90b30f0605646768a3904962f1415685c506b63b8c1d18a5084370dbc33d8769122a1f6c4888bc1216e1aec01d821b072526e61ae835b028a435a10dc67b043626e21c9c39313c31e0c54543938cf61da44888b291d26242c46e8c0509ae39fc35e839319123ad404143938cf61da448489250f1e24445948dc31d26242c46e8c05122a1f6c4558b8d09ae39fc35e878302b228e42e287a71dc61c1c52883931536471c2878fcb13c21fb41e3817715cd3ad62e28159147126d6489885b121623740d289b50c0a11ec7c7403b8076422273fc6f103163cc201dc03b0b731e0c51043938a6216e201dc67b0ece0e4c73f836f0d760c7c01d45c3899218122dcc4e1081f148407c836a807719ec4888b291b863a4c48588dd180a24543ed8bc1171a10943c189e515162ad42dc803b0f42020c78c840e872719ec3b3836f0d76135c73f90b70cf6242c488891511ba2f0459487db0b763ad479883930f06370c2e2831f0b85370e0f487090cb917161c69143055a2f141ad835d0492076c65d82d68b8724445948e931216237460289150fb62e340418dc31536170c2e24dc38b5a14c46e183fd0f42196a2e2ca8b1536471c2e28fcb0ff1020e48a87db1216237404151c795160f9450991a5890a18d21c9c31f043701f403c867b043607ac4de82ab00fa01ec1c983caa1af092402f4f318de211bc2cd849a872701f403d838d07260f344e0836506ba053443f4eb58cf624445948e93121623746028bc10d7a26e43c18a3902b22a2a749c02b0052197a4dcc9b906323a4a73fc36f0fc523e6237849a8fc71e0c55f47a589ba14f48d245bb8cf60f4c66680d284b31fb44f08e7f15cd087613181da8107020c493403b863e16ec2dc87a507363c6420787fb124e071c12c825f0fc608744ae803a881f16ec75a41e5800e0794207865e91eb0f9437386348ddb0c6437688f9238e) (q (ReplayFast.packedGroup 6 0x8b47df803b0cf60ab4117805b070605145b0847d17fe0e341d5856f120e2464460802310da21fc45e802f0066245c7a0876713b20c244888909001e22045948af311560f745b38cf8845f08b401d84431d6a08ba221c18b0e22017c23788f9221a1d243d9422f845a062c35d839d00be00ec156805d04920e046de89b918f223044508917071a44b2116cfbf007608b454584430d761e2452b82ad199e08bc2ac8b0e999f0ab402d816502e23eb44dc847d234e2bf2117c711045e356c3d991b115fb24641d5800c888708b45458fbf1b5e00ec35b878914ae0ab40ed90850886447c11743cf801a2462117c2ad1b5e1c447f985ab0eba11bc48c86d9204e02f40a68afd0146092c20485e51a7508b67df8daf00761c4433d83cf0d761d9c4858b8d045a15647c08ccf1f5a08bc36b50a1a37629e2837ca9115363b4c52c422f82e2093403582af045d3eb60b8875f045d333e6d7867b0ece242c5c6857b0e223fcc2d5875d0ebe11bc76b86d904fe360c1268563201a01ac7048cce9f030ab45878171045d2c3e6d7857b0e2219ec7f985ab0eba11bc36c824b161e0eac7d690270af246c42d68951121b24347a94b0f881209fc2d685e512a2003486d422d866208b4587816f02e205ac16c8231026a04ac2a88c6b81da00ba587cdaf06621c447f985ab07121d7c23782d121ce1b64635837a845b0ab4116816f02e2439a116c2ad066236bc2bd87111fe616ac3ae846f09221b641168b0f161508b6116822104621d5c033902704fe360c2f28f810aa232121e7cfbf1b5e00ec38886b7079e421483790830dae1b542b08ea704fd41be6d7803b0b5641bc848c46f1d7d421635b8daf0076076c221906f00b605940b88f3117fe0cfa837c7490d6e01046d7818b00761c447f985ab0eba11bc36c902704fe360c7038de18aaa116a1e7c6b71f7e00ec1e78daf20de05bc0b88de1064e076c8ae82d6a1071d7c0ed911ea0df36bc3888ff30b560e243af846f03b61b6416b824d18d702f403543cf8cf600ec7df86b70ece2424455890b1b5e0ab40ed8443079e447c1568daf1fe616ac3ae846f117a14e405e814d01462a4c2bc80d718d5110e156911f1b5e1c442d584d31ab643721e7cb8d0d6e3efc6d781db055a109401d87110cf6447c7f985ab0eba11bc36c824b04061d9c48489131156216c4cd8539204e102413f85ad0bca38f4676800d1a76404c45082f912d2143462a844310f6008c18f83cf037d2de671e8b7919122d9c61d50278f5a3eb42bc45398bbe14e41b580ed229d3efe01d8f738f7e1c442e787b09e8b47245454e2382920d5c1d849dd819227720d5c1ab0f89005e05680169b8726947f047e98fd222226dec24900e9303e0a6806c9743151427e49dd89ba2772310c4e10c412e160a28dbd1ce925267f4840b16320b8a462c9750105222e7a48f8c8b2f012c46285968c4313944a4436f86060b820aec9f30f12281201dc03b15aa37bc33d803b06de2b0431085ad02ba1adc53d888b15a61d9c4858ad5159223745c287c30b7624244558c0f14763ce483783750f0a2b3c26e85dd0bc2408c15287150496367c2e085a11741367e3ab8ed50db1303e33d8ac10d6e29ec5c284dd181e468c7c68eb51c45303e56085ad14f62b4c55b8b85208e281c5f9857b236e23fa5c2ca8d07c64242445c15d0076188435b8a7b1592172c54e8ad30b5a19ec633415d80760574894437d86fa367a376c5dd0bc2370a0aec36f0d76109401d8a2315aa18842d68ac115922b4c4bb89e90cf62e1485a831f11a6242c48888dd17da2ca42dd8c8902ba2adc376856d140e461c60d8a3a8adb2fcc0d2858f0b2215b430146ed8b5a25dc4f48a8d11ea162c72f85fd0adb1fb445284c909461bb20aecad3158242d44858ad50f4a17342e890230cf62a3483d859502ba2f142b6415d95822fb45118ad3063e26bc4bb89e9147642140ae88fa8adb0ab42ca824b06c239d42b681450fc5170e2a28c4c83cb1fac3f687f7114a067c2e1415d83923efa073c7eb0fda039c44587c5114a05742db81e48c4300ec1b78ac115aa18846f78ad506ca1e145678ad3181e020c135838114763ce461b8ad30cf61da44858bed15aa1e1456780830de6017426e85990f862cc415e80a50392288c35b8f450af211c426c87570e2a408c72080689e8b053447f4c0f95a62a3461b83650af63d145e2848b1e46303c47f4f458cf628ec79c876912162e345f68b21057a29ec0e486b71445188601d8ad51bde00ec3108c378cda23fa310cad515a619ec71187890c4229a25c2c03b170a2b4a310cc370c42370c47f847121a6303a310c14b0c422e9431f4621829615ec56a89af12ee27a45468767121623ec51d82ad19ca064447f84e5014615e40b786209b87408c47f824b00e930de7188ba5849246725c4c63917122dda583c28f06b9272e122835a938f3b947f047e38b821c54717460d8c5e0ad43b14485862a2e82176cc4311ad01fe03f807b0c0900ee85b90bb06de1f8c01d90b281a7166426e84fd1fc203342e0805f0c3e0a9c306403b8cf62e9461b803b0d6e19ec3c18767121222ac8aa80d30f42241a069d0a101a61e0c61b867b0ece2424455803b0d6e12141768ac7121623748aa891310b62bcc5f68a39071a1e9c37f89cb120e19b4583910b0746451c3e18fa3071a) (ReplayFast.packedGroup 6 0x45dc5f688dd0c3e26ac5638abf15162ad451091c714722dec6518c968c3f1e2487883fb8742289a1c9c0d30b8a19ec252803b0e220e4c30f816502de0fec3d9461f8cf600ec06985c52126129448488ab0e222274272839302ca05bc1fd827f1b0616b42b082211be21d7c64543fba12622742728e330e220e3475386d70ebe028c06b819120ae0eb43d290ee872715ec069867b2126242c5f684a50b8a00ec35d84251c661c447f9805f0ebe11bc76b86d907f631cc82090ef0726445431987990f120af451345c581a619ec849890b17da129401d87110c3e110c0a285c50bc6243401d85c5220617942f18e330e2228443d683651486092c76688a1130222f2521c6d70ebe0d8a508c03b0e2217142f185e522061eb4571824b19da3b3445088bd03920e8230fc03b0e2238c46e7861f2362243653787b28c3f00ec388861f00b611bc7f986d90eba1d7c81391ae8c3f00ec02f81450b8a1eb42b089b90ebe37c22e2c03b04fe29bc23890d30af1129601d81830e2207741c284a523621ec43d985e5192a4402252c03b1ee636bc0c1838503ba3f9412382650bc617946a6426584fe22748838dca830700ec38882490dae1b642388a6f01d7346413f40d380761c4407584dd01a61d042e086f30de2168411685c5170a190478b890c81a703ac33d818b03061d9c069822d80b2449a069c6b70316137401d80d300ba11bc2cf84431b85034e26e871100be3ad4069822d2346177c30f422d83a23ad4388890915e613741168265094a1b6444e875f0ac215a406280a319822c2c88e80d7071a3f443d282e114a11e964848af30f120b8451e422d83a208b416b82af113908b6062889c830703ac35d85b90306171402f4183807603ac35d818b19de244c42d8911165216e4388867b04a2060c3d2822d0f6246c450847a5a30e1e9421291b70c3e16b48bb88c3120e21b4581856d118108b63a4803b031608b4204827f1423179413cc56122d24402116c6bb230e137401d8279113a263c062833f0a060abc81783ad088e37140064183a30e0ab45b08bc51b7a060c1c683a7122e228478490b9061e230400788c301be07ac4848af305c903ae33d803b1f7e1c44075874111021d9c48488ab12162ed446e86f10b821b7c11686b70aa2290c54290a314220d94587888104421ec42d685e50a1e035c54081b302e6050c44e4a8186622a040984b0f81822272542c6f30b821d043888fad0f661ec42b08ea70db92a0611882d894871adc38882ad028a2d8423e8539875622043d891b10b5a0ede00682eda0260bb462a422d8cf600ec7df871101d61d0437886f30b821d0c36f86bb084a08b429c83b694230fe43ce445b8bfe3c3a1fcc78908250ede4408767076e01042aa83f9113a116c2728aed0845243675b86dc8a73076c29c48818bbe1ec21dbc0c7121222ac44e84e5055e050c051857301ae03b42d683b68a731c442bd816f02e20b6417d8393064e33c43d987b1236205741d785ad12190e4e3b489111652242c46e90ef239644546028f8f0f123a4c4e08a57141a28f4117c3dd072508b637886f30b820ab41c1814517fe076c5d782d7018e0cfa0b1d09100bd03ae116803b0e2219ec11780eb02c61b5c3b38909115609321e1d075157d093644e80c100b209348bc889d219a0abc2b980a30b5a177c06b83b78a1e088654d819b8f1229620b1c22f01d608b40c58fbf00761c443ae875f15da058c35b889d0182050c2b98577014617942ef86d3001a0a946cf87ad053240341108b0f0205058e01d86bb02c601046f08159113a003406083ad22dd058e02c81db0d7600ec33d80c70a72263416b83b7113a0bec0b187670ae6028c48485ad01ae2bcc455850f148503ae117822d031600ec075805f08de23e43a48ebe81d719ec01d8fbf01d61d9c48488ab045e08b43888a110eba066c576889d0d6e0744153841f0ab244c41e1827f0b5a17940068247053240340f090ff0f1242f21e1c89d04a20e340ac800d04ee0eb464a836511022a041e189f691031d9c4898be11fa224ec48488ab12222ca444a890b171a2a147c1836d22da01e4749840719e624fc62188810cbe05fc2548a51140a2ad40f78eb0950b42845908e7e94231c44667419b8d761094020803b0e22094433d8fbf0ece242c117822d03161d743af8aed1bc205641c6889d011200341d6830f21720cfc88989111212244c4c6887317822ca457988ab012615cc2d685df21fe290c0cd8a41150a359c5084de1807609fc3d98d831c0e1d246f041598bca441a075c22f045a00ec07581591fe6017c1c4875d0ebe11bc4d290e682b31c440e88b0f234e1b5c8af826502b12c3e198904f017a2272075c22f161e2a0c5428a57142214d44848af31ace29041558327181203ac48c4b0f80761c440c5822d0d760e7402f8251045e2c3c667d1a70dae457c132826302b322742728159001a17942b94b0f8cf600ec7df86bb0ece24543ed891310b624244558af312222ca45e0890b171a2374212875d0ebe14e444e8089017a263417d832714862ec40cd90ef071a220413f84ef2396445478785ad16ce23d48bb8c3a83373c845c68bb110b6237488d888107f644540cd88f507ba18cc4c887891f9602a450648818b163d520cdcf211762472c88a8f0f16ce23d44c887891f9607940cd8a0c845f))) (q (ReplayFast.packedGroup 6 0x268c4b58ab114ea2934815896d129a07c44bf484d89c222048a791b104fe1c7c85848399572310c54947d18dfe1c7c62a800d202624fc46b47a5a26632323a5cabb150e2c8453a456d89c2177c44091b104fe1c7c2b680b088ab135c2e78455212a152c8d88f8500b6057c6a146278e3e0ebc676461f89ba177c44091b104fe1c7c2b691370a5602c22b6c5df032206340ac8578894b034c3c94447958625ac5588a1d140232242b64431958e2a2c5b38abf18ee27944d5897314f2428c8aa8407127e0f8c37285b70cbe0a040ad87f887f72ac45008a4d05db069402a423f86ce12120acd14f2351034e0ac86f30b821d0c3a0803b047e034c2e78fde81a700ec0ac8741047e356c38886df01a619ec176876712162ed43d885e30bca0fec8818ced1d9a3d0410743fb8bca178c2bd87b307521292176c1590b8208fc01d87110e82220437986df01a619ec26e85a101062bb42d685e5220601ac76682ed062a22f435b8c9111410bb63b3890911560bb211fc15900761c443a088810dbe034c33d91b10f6216b42f291570d6e09e43c4823f21dd09e63138a5e847f33c4676421b801a3b6c7668a891141060e26e81638ae64344282415982b2034c01d87110cf608fc440816303061adc10d87b10b5a173c881876711ae21fc4658b031182008c45e886d001e241c485890912260c541ba88dd17da22ac42d82bd16623e8c4b68f0d03863c2c7628af884371c442cc8f8d0b3e1714153875682c700ec0698159047e09e410d85e50b9e178c1c9871103160fec35b8d4d03ba0e1426e806b086224340b14431870a1c4464a87b287f71aec26c8757054a440210dc5cf0bc60e4c3888f8d0fa21adc10d42798076110c11fc1590316034c01d87110e921e941c284470d7608fc2f185e50f5a09e447c910100d60fec02f80c31fc10fee3a58879048e2dca13cc5e50bc609e47c6423f8f4a056426e818b0c3e19ec3d2844701a600ec3df876712162fb435d8209070a1d240ac818b0ab63e34128891910720fec5338a39156a0d9c18a8c53037622747f28089047e09fc0ba89150fb62424579890b10560e341d783c5078e0d145288d9d034621321fdc67b0076034c0c581590f7e1d243d284470d7608242bd8f8d123220e403882510ece242c5da90a1122a1f6c488889511ba3c3c8e591150f1230144b683fb144e083c18a889d083e18cc13f89c1071a40ac825843116c6296241cc767122a1f6c4888b2909ba1c4435e879f220212746e2847107fa00cc36c85791c2610848688099081205ec1c68e231eae0b6c749865b0cbe0a0438681e11202240c17a883905f607cc0db83fb13ca299c51c8ab5072201821fdc78907f524660ac8f8d0cf61e94069803b0ece242c5f6838510f206ec66083ad228e24645338c511471246646e91150c6e1e243cc8a27059e28f2223c03b01a61e941c287bf02b2062c35b84470bc617940ee87d11a9a16e426e806b10f2017c486c143018613fc0b98545036521e61238fe48fa317942f18f8d0ac245a46a6444782b21e9426e818b088e187e2b9814921a23f82223c03b04fe05647c6803b01a61e941c286b703ba3f941238749113a111c30f800c888f13740c58dc508e2111c2bc80930a051e9601d815901a61c4433d818304121adc3d285ad0bbe1eb43b3890911561f4488188d71182310c00747d19f1a158c1248a428f4b1efc26e871101062d7412882490db23304238838d074e0eac6768f53228e1d9c4b48ecd18aa02c4809800d1272242c4888909122a1f441ba88d710fe22f446e8b2915e61f6c49f896d129a0f1414087ca8307056426e80d3007619ec8498e330306242c7c68fdd17da440c46588bd1142306c48345c58886178c26c439380b601740b1421b854e42fa0acc03b0e220564440839304361adc33d8767121222ac11090a1088616b411844438e221ec20acc39304361adc01d867b0ece242445590a102b209fc2d685df044208c6118826598862b1a118cc432395056601d87ad0cf6034c10d86b707261efc3a585c50e92062c47c838d0ece2424579838502b2099444e8073219a0a3c1d6841f0ae6451c6cb81431b5a017c0d889d904ea08842a88231025a057459184428b8b0e343b3890915e61c446d7889d1dae3a9c272846f0ad21b5c02f875f02de028c06b819120ae0eb48a3853985c2110e528839d8f1228f21c9c21b0d6e034c01d87110cf60e4c3b3890911561ecc38883a90a710e4e388867b0f7e1d9c485891116520e4c2e287a508860514521824b04fe178c2f29103073a33b23d2c7110cf615ec6e78ae3049609fc2f185e5094b003425245c58f7e0ea41d587ad0b8a15bc483839d9e820e722e2c57b1b9e129427282b507f21d8a252c39d120d0fe63ae814d1a5201d21cec87f11962464011886d11f50e4e388867b04921b5c36c847101d60ea41d58ecd18aa00346768e9310fe24644368f4111f5086e06985c500761c4410d91b10f621ecc2f2889d001a0eb41fc421b8cf600ec06986bb0b8a0e4c252818b073a017c21287110f7e1d2c10d889c8c3f0ebc1fc421b89ca050c57685770ae616b42f287ad001a086c369876305660fe630f90ee843738cc849890b04ee244c42d917717da237435e829903c21e94209919107f22afc5458a21238e086a3d2ce332126242c43c891310b6) (q (ReplayFast.packedGroup 6 0x43c0f4850b0cbd05660d2890b11ba322448a87db1226216c4da86050992228c45287f70fda0a747ae40e7952e137435d91a31f1a167c0e88381179644446f582fb066202941fd4039807603f41f380d30cf60df401c85ad0b9e056421286b701ce1d9c489885b22ee1b8c48541598cf600ec07e837d0072173c2d683e701a6099201cc37d007603f425280d30cf600e435b90931216056422a857b13ae113421bc3a704fd056607e80390d6e10941be803b07ce034c33d815901cf1e1455f90931226216c48488ab12222ca45e0890b17da237471987851b0225cc4d589e5158e2a2c55a8a39153628848e383dd0dee2d946888b67015a13ac05a80e682b319ec849890b13be1b8a01cc37d007603f41f380d30cf6156c35d820902b217cc01c8467086e1e1453c44378ece242c4ce88dd0f0a25cc4f28a8b0397428c8e383e30dca056c2cb403995762b0c51a89df12d62a1c53a8a970ece326c1f18407121624440e5903902b623745c68895188a3c9401c859688632aec5618ab1150e29d454b90e1080e0f8c73c85f52071056633d837d0ece242445589111652242c46e803b01fa0f9c25280d302b210c449143e78bbe21342b6437d807610dc2f285e301fa12941be8d5b19d90df633d80d3007603f41f386b70c3e13a4849890b121222ac21284370b5a1e141be44378cf60f9c35b803b094a034c21b871d14de09fa1f3c03b01fa187c26e84a501a619ec3a585cf0b3215c478b848519de24443c28b2907cd12165668a3506ea12123a5c03b01fa187c069867b0ece20e42d6874b18b920e633d803b01fa187c3b389111652129406981590f0a0f9e5638abf14f228e454d893f062a1bfc800890c82b31d9c48a87db12122bcc4888b291216237455d8ac3159a28d45588a75152e24fc18a86ff039e1edc800838d02b216cc43c40fd894a0d0c069803b0cf61efc07e85ad0bbe0f9c15c88770ece242c48889091226245446e8b291156216c3ed91771072109435b8a850f0a25cc4d58ac7157e2a2c55a8a9b238e288472f850f063e2d945b389270fda3fdc12c49278dca249a542c7671226216c48488ab12222ca44858b8d11ba2aec5618acd15622a1c50e8a9707a223d418f8b7909dd20e633d8767121222ac4888b291216237462e8a81107229c243bc2ad09ba21da50dc56320a90f9e01d80fd0bbe16b43df80d30cf60f9c3b3890b1222242448988dd17da2ca4455885b22ee099421286b71c661b8c3c28973158e2afc5458ab514722a6c8e38a211b02344437b8b6714351b8e5668a35134625ac54383d111f509963b389091156242c62e892306da45b43c2826487cf00ec07e85df0b5a1efc069867b09d233bc4858909122623745f688ab10b6284421286b706fa109427484671c66177c2d6878512e6279455a8a39153628844a986f7195e421c371893707ce222402583731e160b0a1bece3311ba2aec5618acd146a277c4b58a1d152e426c6448c91039224dc373837c942305643a5c78521f9056648488ab21c103f601d87370f7e1294069867b2002056421286b70e9603f46778a111506119c01d891116521adc2128737200219ec3c28973135627945638a9b14a2288418481eb0cbe102c0df4a8392222ca455d8ac313be268c4b58a87143a29341e89039045f0c241174a11a002138457d8d83229e0ea469d84151e8e26063368daf215903f615686b70e6e40043a0818b0f7e1374677918712260cfc1878be1131e03f44c0898c81fb400457d80fd229d1d2e01d80d3094a1cdc0ac86b70cf610de8008437089b424c4888b2908ce1e145638a3914a2288466386bf195d10de5668a3507870dd465041598076129439b874103161efc069867b0d7611340ac83c319de10dc4858911121223745c68b29115628443a5846715032674218d16d0f0a10c455a474b87a21d2a508c4e115f6360c2b9857107520d5c058846b1ce90f0e01d84dd1422468a0acc44d0076129439b90010f7e034c33d91470ed2242c0ac892307a2284448683c2942319b42708afb1b060ea403680b087a33ee45664159807619ec25287372002451c226866d01a613746198571029631b40ac83d108ce2436486876887a319ec55d8acd146a0c543b381cf07a105660ac851f20023a02226c0d30cf615ec2268cef12162e343a58467133b1e145458a7907c6284a491c99d1246275e5668a3513be268c4b588fb150d26764b189d7133a2afc54188fb1461248e3c28a8b124629e2226c6bb0e82062c39b803b0f7e12940698f8d0b3e09442268cef12262f841e881d1178a2f2c8888deb05f60cc44c0c0a5123324643c2896d956a294454d82ed140924661fd8a9687a324543ed890911562bcc488890b11ba0f42486c78512e627945638a7914a22a6c1ebc9111652101c32f893f0e062424455890b11ba1afc679863507ae2cba1e8cb290f7e1cdc33d900104fe451c1c683a9075624341e884678f0a2afa1e8c78512e626ac4f28ac7156a29e46768a5114722a6c2038939093a3af44a681f119f21fdc1eb83d108ce1faa486cac3152e2d9c43c444d8b3e3e342d086bb00762bec6c19001071a0ea4226904703a2444427b88e4889b1374058849d04a219ec8a387691216242448a88dd15e61f6c43c878509ba294417080d702b21134293487995762b0c5668a3513be) (ReplayFast.packedGroup 6 0xca43bd4b0f860e3202585c8eb121e197c0dd8d5496070e3c18380df080e2f6257ccded129e1e4a544c4e10a6e02c40c68191235215e2542c783156d2a0e137805e9503024c0b080d094272b544edca0712f628ea4ebc7891471271683f86691409267665c8a78933333f450249878d0e28624c0cf55156925d683f91548c4f1394313857892c703e4604492d947629ec6a88a228d9f0e343674927925a2532491c293040d24368a18e9c807700ec50248c580d201b403587a4914b13742cc853f09f922768b8898c90f309a413582d690ef003445e47fd80721e4c4a787fd225121365ed8d669073032c19a8547193d20062a68e448f6f0ca43db47fd80721e4c4a790b28f6f0aac8c687a9a2e230223a6ca610f122b1a3a5cac30f0a2b1a126ca6714f228841268a508e87101c37088008e6f037c18582e28dc72d3443746bb871e3a7231ec0b5002d189e25c84748c3f2a5c5918a008c03075488e45f5817a01a22e3c30914990bb652e8a3d14b20bb44f945c580e243da2b3c481234912163938dc888cf12f479e4437930e01aa175c5a11f1a1bd473b82630dad0a762388974840b189c3da41cb830e064409940eb88de2c7a01dca8b188e28e201cc03b040a0a7456880391a8e03ac89a4039807600e414e820503960bac2fa41cb8072081401d829d236200ec0e585c705d72d742cb91aa83971d040e582ea876f197c477882718850936203824c853b08148ac424d9ace2cac750420580721aa401d867b049a10dc2d685e30bca177c3b3890911561214233829d040a1cc46ac83b6890b1aa407583b6853b00ec35486ab0cf61d7c6ad829d0b89119e01d91210e821eb42b38204886f00e4126803b086e1aa4355867b090a119c2fac5c7007610dc35486ab0cf6356c2cb85c48b8f00ec21b86a90d56448433d8741040a159c2cb83a90b8b00343d444678cf600ec01c86ab0d52093421b848523620bae233803b0e821efc102875d05d6260403644858e221bbc5ae844d090a165c809800d18aa25a43b388d70c7a22822cbc3ab0adb01a4275c4e50c0112162708afb0161119e01d84a508ce10dc35486ab224219ec10282eb0ace12148d083a907561ea2252c6fb0c1e051431f44858076119c17591a100d9119e31587110dde1b5c1248082889b18ac8d3424d807611342e780390d5209343c983938c561c4437783930b8a45ca126c0390cf600ec89086ab089a1d0439b87930bca178c31586d70daa15843b3889d1212003445582471fe609344cc445583ae3e348d1444d807609fc01c9121007603f43c9444782fe171a218c48b0af103f638886ef01f907a66198fe1031a434207ec62b215e1b5c1bd8650807300e401d80fd03d2351c89f80eb81d61d046ad40eb84961c7c1d48fc901d61b621fdcd4707522414881837d856a286a0f4c03b04fe00e401d80fd07520eac8d581e923610c3e238815920762bb2117c471118907a601d803901fa0ea41d591ab15a21d0489a81cba34e1d74238907282b317048d340fd80724562073c57b0aed034e158829c8073056423381590076129401c85cf086e03f407380d30cf6072c35d842508aa15ec3b3891116521e144b989ab13ca2b1c5458a2114a208bc50941cb82b200ec01c85f301fa039c1f3867b0ab61adc3b3890b133a244444a88dd02b61e144b98a8b039629e20adc9db00f227120acc03b094a00e42e7843701fa039c1f380d30f3e19ec55d8ac313be268c4b58a87152e1d9c5668a4d12162444484830911ba2ca445588f516ce056453a86b708aa28742bd81eb2072197c1ee81be82b3101c49f83e3188a197c140870d02b61ba43fe40398076129407e803901ce0ab41f3867b0ece242c48889091226237459488ab10b6056435b81e9061e178c2f2829d08ce16b43c2917704ca25cc4d58ac715162ad451091c714a2143c72f8b65124e2d9c07187f8861f07a40ac86b701ce03f401c82b9094a119c01d84370cf60f9c1a187850ece24543ed890911562444594890b171a23741328973135627945638a8b156a28848e38a51063e2d944938cc716ce1bfc3db838d1f960962132c785153507a60ac86b7084a039c33d803b01fa0f9c06981e90b5a2a120f4c1590d6e1094073867b00761d9c25280d3086e2a0a0acc0e70cf600ec07e8767121222ac488889507ce034c21884670cf6034c01d80fd07ce039c3b38911112a242445584311652242c46e8a8081cf00e407e84a50076137407385cf0b322e8c8df8f6f0ae2052c0a286bb035e188c3a18739090e1edc5e2805f06ae07443a640e7807603f42528039055a0f9c07382650b5a178c2f281e90d6e056414ec3a71fe23daa0f4c67b0d761d9c48589111212244c46e8b2911562f8442d81e922ee258c55c8a71152624fc2038d751e1a1c0c32f80d7165e07845cd8a4884cb039c01d80fd094a00e415683e704ca1adc21b815988ce19ec3b3890b122623745f085bb230e0cfc187898d0f0a0562132c67b0d761d9c485891311ba2f8423381e989ba16ec8d18f8d0b3e1e140e88381179644446f582fb06620566052896c81cf00ec07e803907ce1294069867b15762b0c4ef89a312d62ac454b8acd0ece242c488891311ba2ca45f0885b0b76039c21286b7230e28742238fc5140232242db85b3034a05642bd858f0b223f843f680a515ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x694773853c9df30e6417e8c3a8c5f18bc77944a1915a205c42984a0805300ac01380291ef1363e4e28877172b01ac15a814d08f92bf61d483ab10ed27162f285968fff0ea457e449f9df2325c5ca807300e23be43b281bf093e2b1c5458abf0ffe15ec2b7806c8fff41fc4f289ab12e62ad456a8a9b0ffe27145284b958eca06fc77c8b950be2063c0c981951e4621ac68ec2b50b4a3d8c68f80a2999b0ac41798d1d05f12e5677c8b95192f28e43c18a3a972b3be43b281bf093e2a6c56a8ab5158e2a2c55f907f192e29445ca87fe992f27944d58973138a2e562bd866d120d271617e83991972271446989290bfa11a41cd87a70e0e1fdc45184c91f9a22a45798f57000a30ea4e2c8ad10be22e475c8ebd129a14340f88ccc8fff41fc55a8a9b138a32e4197863d14f1127e77c878315922a3454e8ab71582162c4bd8a07093e294c197863d14f6101c1f1867f16422e5449688a9115e06ec35a8b4d112a300421981e1006a08e231ec6b31b1d127e5468ab712f6281c1ba858b13d226bc4bb8a9d05fa3a6c3ff863d11a62484234879d06ee127c37387eb0b661fdc0f88395129a21745f686eb0579127e0528cb914f617f42ff847f0332005464b84a3093e288c3408d0c8c7b2a3455b858b1d3627a44d788ad10a641e431e82bc9df31d940df83590f7646c477c85ad0bca3b34676800d18aa0f3c80988bd1e8232e479a8eb11dd93be63dd83590f6a0eac77c8cec9e5311c479481589f0b01bc0a585730af2122c2d5816f1f0739040344f8195163d1e3c18a8c9df31eec1ac87b5129e0eac0068e2687673be457c85cf07653be67a38af8837f06fc77c8ad09ee706941838b0f18ea01527b7d00d055622741794ef9837e4462743c62b1df1275e24f8014837f1d3457c81bf13ae299c6f78a578bc6179477a8eda93af28f452c8a5714ba2be42d68a670826246c4f98def0b5a178c2f287bb1db638b438f82891d623a1c52a8cb914bd06fe0df89d6997f329c65f8b0e93af3b7c3dd8af90bca178c2d689d71ac63dbc77a8d3b111e2d5a7b7cf6f0f1209361268a9a9edf1eec75886b30ef60bec3c48a9b1442294450281eb01be37a27b5d00d0f6d3d5e57988ab1d7a25342868ccd83de2ba20dfd159037e33342e78f5707653d761ea88029eaf06fc6668f478b9e3b7a753c2a51d4d3cf61bd86d69d0f1a9c7438d698eb235a43a94f359ea625444bd8cec999b33343a64f25940e329c5294ef5875a38b63dd871f0f65364e2a7803f0d7238b42f881930312364a776c00d11ad3afe4a88cf114013a7619b8d7a999b06fc74e8ccd14cd3ade31586ef215d333676f81bf1d6e3a742f185e50f7633343538d310ef62a6c75f854f066e0cbc1264ccd837e3a743dd85e50bc63adc2d68eed1d622a6c6768abf14f21c7c1f1867f18861ecc45b8289051e1e4c46e8ccd1b3d3bb63dd85e50bc63afe55a8a0519da0d9c730871f19bd3ade74e8a8a9d631acc2a78d309d3b1e2452c8a57082637bc52e85ad0cd227cc1ba85e30bca1eec76d871f0f660a241d68a3d0f260bf47588e9d14bd3ac665c8a550d6636643a98a0d0dbe247a753c6b50ea53a7674383929d1f30f44fd41bf95f229943c48af915a102a634081be802b005405440198d020062745c683127d3a1601f91629c471bbc7114e818bc2443a705c3ad1c1537ae3158dea9cff19fc49f4e77856640ba5fec2b31d1d220639088810c5a007c5fe87b10bd239da73cc7210f7a1ec42e7862d0bb21ecc0ca8e7797f219e4620828f0dba42bc2468e9498770b8407180e120d5128618984a084b3264412c453d9c7a14f2054ce3d1875006600c80a893931ba44e446ed8bbe1bb222ac4dd08a939060a68e409cc30c4c742492785fa249a722c0591fbd388e315917292c70acc4b14d278622349a710c2ad2335382e396902c978f34ec5e34ce18bce3382177c68705dd37ae02c908285d718ac175430f8bc60c3a6f0c05d1dd9372627d91929b870654883473b8eba1cea6dcc5df1b7124e618a89388ec31d8489149dd8b4227723f1c0590fc536b629491489b53137c7d34d978a124122612c4df1849364626e8f349b0314bc7304d678686460a595c5cb1655355625d90c098ff13ec6154955855a3a2a28cc51912a90136139804c816b02d463f407d80f601f41e647ff816a163474d44698b6e067c2ff41ab904e1ffc28685b308d1005e0568e391f46070c00b804b0fd6227c0d5439b87361c243d347058e0a07c432e4d51875e1e926a6c6eb07411136377844c9a531ee4179871f0e3a423a043c97b06ce021c5684d158ec21394688c031005e0bd2229c4531495103e29b840e99fb1d6c6e384d899f33bbc5ed8dc094fb364453e4a8995121de2679c687144133be55b8a0715de294c511884d1da52a263d887b523621c7c5444ccf89c21484315876301360daa650cce70475327e246864a993718ac68a4b1781660c0458b4c978a9e388264ac3bf144131762a68c5c992307541998207847a08e41528206991b153419a87808faf15343eb4c8b8c46470c2ba4c818c561bbc325864d22123bd262ec3370f01314637d864a983734c43dd8e3b0aa52f663dd8b1e9737050c0514b858b8a1ee24bec33712f92de62b98e0b0af12dce7698b6397b62c3a5aec681169d2cae27085330a4238543de8da8963f) (q (ReplayFast.packedGroup 6 0x2e3444b8827176202d41ef887b1d7213bc03c851107aa0394375880f10221fb43e487f104aa07b40dc40ad884a0db452840098eca06fc24f8003000208544908f470012195c33d80ad040a162c10787850dbe07cc31589ed1d622d9232bc2fd124221cc32b83750b16083c3c2807d1d361b7c0148691198e084e4748bed04251a465078a1d0d5a00f232bc2db14f21ab43dd8eb10c430ce43bd4009893e000c7a38765037e00244bd89ed1d6228fc1b6c6a71835002652883a70f7646c43da85e501a5000e10a8929093e000c51d878b199228d4512862b1de6232a001c49f00023d1c10a89210eca06fc004800315aa012c2c5820f0f0a1b7c567862b0d4e07ca001c78319e6000a025cad514a60ac43c28acf1e462142004cf47042a24a4490849f0eca06fc0048cbd1992162c1078a7b0f0a1b7c3568acf007b18ac0f940099252002441b85b50f061e9c84b8a51140a0e3431586ef1f923b9c06b8ccc800300043b281bf1f72325c000c49f042a24a449088d31e8e1d940df8001007a10941b6804a83e70dd432681f30c950db63578a8480971abc1b6804b065a294c215c78314a10db665e83750b16083c36f907b0c56285c32681f387a606ec43d8b9116ed012e0f98c431622012a0f9c5b520fe294c1588d1510a241ea025c04b0b1621ec21585fc80972b54528909705623454428403d80023d1c10a892111a621cc24f8765037e00f41b6804b015a27b2025c9ed009622cc40e897b110d012e4f682090c62012c2d6897b188e29442bd832d00ce19b4018404b809627b201ec001042a24a446988731e8e127c3b281bf0cae188405681a5062602cc10486310eca07cc459881d022a00f43f388f30d2102b60d283130166037c02a8ee710262bcc45580ad0a2107ce623857b041218c402585ad0b6a30da025cc470b12316c05a8bb1034a0c4c0598e3d009604543f481f31a1624da025c81510262fb4455893707d2222443e804a83e700f43f487df0fc2001c20588310fda198c1b880d903e5195e24f82151252348400440ad8cae142c1714009937a1e0c0564001893e1abc7a382151252000421280090aa634c400188379f8a2b52004cf57000627a44d7800914a60bf449f88e917da32f41ba858b1d36084e3758b7680130cdc3b281bf0562345442890b6800716d468740019e8e127c1048215125224844698765037e0004083836d001222a45a688ab106e3c842da8ead0426143471e839b0f4e10341cc800280131d940df849f1e8e08544698921125200041b683371a4226f42da87a7071a002445d8b290cba0784442897d147d221615882f0815b29444af8a7880131d940df836d137a16d41cd8213020e18c4790800911de225c4ba8ead0a1a103420587f10ff6204444280e5015a3ae4278858907d1348641b8cc98b6a3cca41bc97d14f500267908107041200244de85b51d5a084c2868e3d07361034001c0610fe2197441b881103e6000c072400993663c843188d89001232f656a907f1e6500265d8858b041e21ec75c848300110db64be8a7906da083c3c286df14ea18ac5ca8485138a3bb2000c209197a18840598313034a3a3c45488b3169a22ac40e885913663c840008d21022a036c01e87df0f8a19740db8cc88c43281c2da878b0f4e28041cc862b0c4227c2747cfc5140a316c1e98a17215132f61ac87bb13da46c44bd8fad19d92a1669887bb1d3a154a4deca7b12be294a4d9c40b0cb525d60ad895f13791fa601e87e907d1221e55a8a0501660c4c690896d01ae0ac41d3832d05e5085665e8c97197a26cc7a3849f150a2ad424f8f47110e22b45d889750622214c40b8a050166069408a82151991221e55a88ad176225d43188765117222b483f803b22ca310c49b85890d220fa444388f2950b2c345424cbd93663d1c24f8765037e3ee47478205197a0d643dd91b11f5a3d4a102c67b14420d643dd868723621dec53c8ced1d62179419c8205167932f64568fb912f621ec1e989ed142e3ac461ec78516cb29d43438a1c93db0d643dd91b11f5a25424d9c9b3192e1d940df899b1e8e26cc456849f176227b458689759172217c4ba4b0d915a21ec1e9907b142f1a9c74349ed9e8e26cc24f8fc5115a45943538fcc93671d940df8fb90eca06fc24f8b0d11d63d1c4d98b6513da1a9c3dd8e3b142e19725b2ceb121c927b647588ad10f60f4c3538d310f763ac43bd8e5b0eba1d7c49f88d7029a32f24d9c765037e127c5868853115a3d1c5d88c3d102e26cc502835901660c4c690896d01ae0e9c66649b391d622b42c5897b10f63ae44d989ed07a61a9c1ac87bb1e323a1c8d88a0112a22d940ba91b4961b3efc5868c969df31e0c51c4b0d9f7e127c7a38fdf161a22b45d888b910be3fc44bac9e515aa41fc4ba850d12be10342058ef914a13fc635788ad1f9a21ea7efcf471f7e127c4298fdf187b2ad44fd837518793f7e7e286af115a45947e6c3d31d0e42da7e2c97b0f06281a7dfcf47093e1d940df8e8f1f730d643dd91b11d9a3eb62f28fa787561ed2747ce8f1eaf1eec74e4e8f90a6205c7d383751eae3a3a7d3ca050f7602cc189804712d93d5e35788ad12f621ec1e98e870f0a28027a3c7651e8e06fa310cc63065a18827a3ca8b1e8e3cd61ac87bb23621ffc1e785e50f693b9e6908f2d0a1d32761588c9c8a7b) (ReplayFast.packedGroup 6 0x23fc3768207029a0b3405147c78d6a163456a8ab7151a00043f489da8b1b1ad4000858d06661fa485b804309c20ab43b187830f8d20de15684e10ec6047c036806b00d202c23e3c9070f42053408f8bbf0bc22fe467682a50475163641b8811216e42244f080010d6a1fa458486bd0f0625cc5028a39157e294453c89e510fa02cc1cc867f07c616242c68e6106e2399c3e348859bb2081a43ec973140a28e455f8a5114f2279405983e3034a0e6433f8e8917ea398445784c706e20dcc5928e670c6920de000849f216d20c645384c8902300042708811063642da3b9c4e10a3e148420a8772863714dc18d885090230004407c34d216d1b26270851f0a4231b4364434d89c218ac50b86ef22120d3461585768fd30cdc77f47e7866a3bfa3f0c6af19211f7e1968d7a8ee731a45bc477185620e8c692470985fa0c14504470185fa0b8207cc14d09c2133407c83a301460d740b680d48d9331a42bc46c389c2147c63685708d2309cc1c544cd856203cc1978c08893f0ac41968d111362053407c83a5177e11465fc82f487db14ec2708ebb01e6177420f852287bf08741ad411188e2434c2bb40018eca06fc000807d022109564e29012845707548404111805200060008765037e04441ac87bb236208467d6827c8223000485b40c18f76358a000c0c10eca06fc0008b951e6a1eec4a7871123621ecc2d685e515fa02b40068ced1ea631547a08cb91236235c75889ec800300043b281bf0d223c7c08f8df50eca06fc00082ad01821a4408887b71e3e08447d4811f0b5a05341dc800d0ade3d8c1ae84b10af637ac02682a90eae1d547c081b10d661dc43b9804504aa2274099878317a9084608f85ad029a1d74156817507da16940ca8e9f178a346405284771af215ec7c0821111c213bc20388a91156114a08fc14d0eba0fe41b6857882231a443ae80010eca06fc75a8f1f029a04446fa824b0af211bc73a41118eca06fc00082ad01821a443648f1f029a0ccc35a877f0eba04447d483b9001a15bc5b084eb06ba15ec614804d08ee13342d68e070eaa3e041158207209e047c02180a5084a13bc10888a911563c9428786c301c627c2115c22b08ba09543c18ac9158232e453d4255958e267455f41118eca06fc00082ad01821a443648f1f029a0ccc35a877f1d6a1d74038817507da095424f8553040e2f9c052842509a6114401a84770de211bc47c85790af616b41088a8d148229f44fb8399060e090c409811084230f7c47084ef0056129c4548b8d11562344792917708a61c243fb88a3099208444cd46c98eca06fc78f86c907463daa364c7011f520ccc156800d0ade11c43649081209e01348b886d906922f0a364c701001a05343ae84710af212c47d486b506660ab43ef807505a61b248b88755043e2d5a3efc701001a05342388579096215bc7d486b5055a0b3402680a320ae1d541a4821f12691c061d280f517851a460008765037e0ab45ac8f1e8cc32b1c55f8ad51442233452843df89de22a449288ab07be1e0c7924657829a0ee4006856f06ba01348d34255829a1394156807107da127c16680750b4a095224fc14d09ca028c7048e4087db02f407480a287bf32f452843d5843a076c137807486db11bc5e24255829a13941568fdd09d615e41a4846f1d49047e05e811f014503063b281bf01820d643dd91b104aa271413ec00d196109563dd86a71a62285c38890711c4508562c5891a842701640eb84e6840b2f1402f81451c41030606090b683e7134c22e41298df20fb46a740c18eca06fc00082ad0c5604a4353844d142e1bbc7e4864d03ae07cc5b08bc500be0ee42d2806909ca030472041f388de125489241b98d5e0ccc32741298c560ca477986a70dde3d846fc403d8ca2062c32640018eca06fc000803d00fb0d643dd91b11f5a404a01ec00100532a743c18a9a8003127c3b281bf000200a4563803d00f31e14561403d8c562e5401e83ab18aa178c393829d08e21ec436e8fdb204d00f65ca8409138a3152014d0891591000624f8765037e000437f8029007a2adc1ac87bb167a46c42f28f52807b1bfc35387011d562ac4377844d0c9a3f2436b8f5304c6052c034883309ca0ad47c285a5032645aa014c765037e127c00086ff1e8e00a401e8fb906ea04a403e80790b5a2cf203ec27d05060a0449340798b160bf437f807910be22e4286865905be0e343dd87b280f31e7c37f88d308d217f43c284c300fa01e2094cb3d0bc617941ac80ad911e34ec4b48b971a6901f64d187bb1c4501e671e85fd0946012e5ce870c807b1bfc1ac87bb167a46c42f28cec80533d1c3b281bf093e00a43c18a3b0d4e012c01e8b0d124100f62c5820f0dbe00f483d40298eca06fc24f80010dfe2b5483f86a721d236ec3158a170dde11347e4864d0dae33b41f9893100d213946318f8514a2364c4cc40098dba434c813400180021d944cd81be80073d8c12740018eca06fc0018fb90eca06fc24f80030002085449088d310e63d1c004842500f200a433d8205190230f2014c2fd015a0dd42c5807d1d3600a4109893e815b101c51083bf03d6281433088ef11e21a9c69883590f76209c43291b10ef6310c16f8ced024204a42d6838d1af901e621280790cf61a1c60d8a0a80f3101c056858b041e11a40148d0f127e25ec2d988e911de))) (q (ReplayFast.packedGroup 6 0x43e0834f163e03441dc80710296104439783f71b8601a47718e31178a36f2208c2ad203613545e283611c32099c7188d710df9034600087c1069e323458f82ad052203e42758295082215b443e84d11b8e1c4c28b8f7d1c6203446f04411855a368c3a98bc516c21bf47be82711d310d3e14880010f821044310800101f20a44208801d0f82116c21584d120361bfc3898783069e2a3200eca8b157e29e451c8a21003a2812215c95115e221dc77683cf003a3b32208c51900010a56154826104d60d6a148c0010f821ad462e8043052217342e89069054a104419987810476182c14a8758882300043e086b518ba0a442e685d120d2010c07c82a50ba2173435a87c10ef2182c3ac875b19ce08dc1388dd8852300043e086b518ba010c023841100de0a94148833304764184275806a85231044152806f00021f0435a8c5d0086011c07c8291071a3d2c8308ea71b4608dc0dd82711c62017c37e81451ae20d942158ac9151a29ec5608a5314760f8c33f8b888523104400087c10d6a317402187790522051430985c1216d0b9e1738a868c2700043e08ea708a31c5485b434f9c02195a173c78515150a4614888871c62013459b4291854a1ad43e08ea70eb60a441738613069e0d7a173c06f00e60a44673836306b60b9c11b441180021f046b180010f821ad462e8043008e11441dc841109a2145c71882a71b8e09c46bb44518d6a00043e08071029615b40c384510e5e203c40886230ea21d641368e30902313543099198901f1ad45aa47a784ce1a441b04451800215b41c6814b0f821ad462e80470f4e1bcc71884511ae11e9e2b680010f821ad43bc87a7054e38c46e147a780021f043ad86131b8511461b2842b151a2a7452987a7147510ae215878315362a2c51c8b17140903e600087c10d4e03e422885cd0ba220dc407887d102222747a58289051e2da43a986fb1ce9227644e81451502183c6f0805f09aa2f245b4489d855a33941b18bc5050a2da2444c2890eb1203e4078000906f000407c84510ba217343e086a718ba010c3f08411216e127e377862b1f91114607c86a700021f04228849f00e613441dc84eb106e203c28b859b0b3a38c43768620906f134435387c118ba145c2ce8e310c1e0a9c6e345178c4647140d7857302d2369a24fc00108a2127c07c8517101e20dc43e88870b3616747188cd70dd9221e336806a90fb404c7768c5512d225441df8af0906f203c408c6a70f821882407c6a70a331f042a687788a2f000424f86a70f82317402187e108220a945b485170b3a05146a14517854a1a9c307805f1d4e074c6738236882333b480983cf204625a44a884111d99127e3e08a17221230ac1f984d50c3a153464544518d4e00043e0807100de1de4228849f0e5e1674309860f0ea1114650b856d221230ac85240f98d4e00043e088010fbe2c7c3bc877b190220442d685cd0ba2181c40783a30a32145c07c8d1308a1146628c8e3e81f30ac428b814d01f235e2407c80f2045204600087c10fbe2004353845b102201cc268901b0972322c2cd859d1c62183c3ad826907e6353a408c00108b61a9c3e087df163e320440883a3001a23dc3c59022902313ac28b480f801a404c7768c5515e223dc203868720f91bd631582490dea1b6a3e3c2b1065a32745fc82f28f4f2c5c50340f988ea3d8c07c470798a2192c246805e8ddb075c86346619c623f7232bcac9153a29ec69f8ac08b1b0dd451d451785623372266ca9b158e29e45028a21077e2942250c1d705ad127e0a5918b0ae64664884875d193d116e1d2856c81f3016c1c54001800203e42ef87bb07ce2a22228c2b5029a0034051831b02da24f2207c96b1346277c3fc43f98066467a1cdc5371b0d0dc6079832f08a239621b6c2a503f208ea105ccef14d1081e2c5815d034a116a07cc0f91bd904a635a87e881f3082c35980010a6e13843bf80f9040e0ab459d83350ec604a46758415216e047e27082ad0ec600cc0a6811f0bc23da400680a305960c6a094c335055a14dc270862b0ee6437c2ee85e1029a003418d8bc5059204a2103c207216d0c6e5838360842f2b1c51c8a2113ce2942103c001041614dc359877f01f2081c19c82fb09c20c6c39a82b5029a03b429180a307fa029410b8ac9144628ec5298ac103922d7210bc6bd0f062a2c5638973147228844f28a51042e2afc0f583e51ad6217446e8bed11da307c6518e6681f3000410585370d661dfc1038329056214dc2708735081e03e4740420b841642da1a6c75b0ea20a2c154420b8002081c1058371069a20dc2ee85e107361e0c5648a8d156e29ec47f8ac1204634ac7d4824b0dbe01d41b686d8873719844838ced0dfe092c03a8bc50de211bc36c4371855a0ca44b18d108417081c000820b144628ec56a837514f60c445468cc5101e2b02105d0b7040e00041a683710f06082a1b8c001069a081c266878306d72a2c55f8a7907c6085a103c001040e0dac5468ab70d6a14dc5c587e914250dae85b881100021ad410385371716109410487e9093e2c243c18a8b158e25cc5028a39157e29444f289ab0732128473088d312520d941b8837306d616b41cd87a70e0e14f21b5c4e10a420dac07b87a1056a0fe432b828f00e9081e40886b5000213842c690cb0f8e0ab45c583330fd2127c41b85170086) (q (ReplayFast.packedGroup 6 0xe4c14783ad0f6e391c52b8ebf19da3d4c578887706f20c4c76981c9121e21ca147c211129e173c7e083930e221ecc1f391b109ba182414782891b3e1bcc7c6860d09fa14140528547049a16543c48a59147a28348828a548c3b1e241078a268c1b3c5c32086dc842346c410846078a8e3b022b5c3331795084630384dd07ce08442a38ec116a634c43be86a705f61e4c7d68fb90c1a31546768af110ee0dd447b86e1123d0f9e1f38e648423181c10882db0f263eb405642118c0e08442b5460b85c22f6c815456b8c0e15ac26e86090c161ad43bd82fb0c3a1ed42f289511ea633b480989691db60e3c5b9461d87621ebc309c18d16f1182e7e08e0f0499182659e87b30bca0ec2303cd5b0f25166e55689fd1492297c7b98a928b2b27fc5578a9514c23dcc525424d849a2b1a2b7c641031515ae26e8599114a173c876451d8a861ae43bc45158bc62fea1f9c5e31779065e34d819687db1c944b84387883a1042145cb431cb6076402e83f284db07f41968ce919f506f600181bd0f763eb20dec003003a1a6c3dd83592362065e38b8f9081a30ea473e4003803a065c145862d0006052c0ca834e80070344136801d0d360a2c316875f032e000c2ee8f1f001a0e8c81e40038be237d443584bb096212fc0a6856f0cee000c6d781fd055206f40f1c04d0ea90346136801d0d360a2c31481970b9617343e087d707da2c7c0f180d1083a1c6c0ff867684db09b400e869b051618b43af875d032e3c7c0a6856b00e61c6c6fa831b0aea145433b8bf9070d145628e851501460b2c3bf4575836a373c535426d803a065c34d826d0f8217341b58f1f001a03e41428c268ad70ee40014387851a03e20f1c01d032e0a2c13681e30b9a18a4316875f0a921dfc1c3866b00663e440a68d79063639bc23a8463167606d21c3c46108b200b41c38d78869f01bc03482b500050a2e00e81970d36145c22889cd216e1c3c696845b10660514145834f085515961cc8a50851710f41458f908a332bac51c4517897612fc337434f8326065468e400380060d8a145c24b01f200ca143c28b050e19c2136c60b0c221de20f1c6070c121de20cbc01d032e069e31690b6832f065c00e81a70d361f0438c84d103c61d643a8826d1c62188c30e834f0ae913ce5188a93149237044fe44b3953a28ec5298dc1140d069e00e8197216e1f0434d870f1a5a116c33084e1034d116e12486f30dad069e3bc85490839065e00e81a70eba18b40cb814d0cda10c42bc8daf00e611ac22d4431829a10c433641b580b637320d3c1a7216e007434d81b521a63ca20dac01d036a10f222dc5ab049e05c403a44318862335a228c4e5085506d60a5806909ca06d221ec41117f22cfc33841b5803a27342b985791b9e122c2d5842b02de0ad418d8e40834f13ac00e843d032f069c6304101820206d40cb443d89d6007434d842b806200cc33a44118cea339c33741e3897212d4337401d803a00043de8faf000200742e78af90f7a1ec437f843d07560ea459581e31e6a46c44a7807d1dda21dc0068c5519da1d0c47b41e3800200742e78af9087a1ef4595841123621a9c0f1854d1a61104600e80010b9e2be421e83ab074e0ea43de87b11656104402187e110fa12e42598c8b07ee166c2ce8e3109ca1bb2208c33516910fde607857883c70eac1d4838d1d9a1ffc0568ced2026078c4a843ed87da34ec3e343ed865a1dc208cc4b508b10076000801d0b96138429985211c2a1f046a9877d07da1b2408c862509a2107a1f6c5cb09c238546a98c6d0af21f0429983ed083e47142688624803b000400e83df8a921f045ee43b3830e18921b5cf4b11120ee2148c26700e9078e1ba8b1681f30ad4605401d800200741d940d5982e03e453840d18b9a1744215401d803a114400087c101a2007406a8289051e078c14890b6869f15348e242918b2a2f140d741e39b461d4c5e28e7500ea01640f140f9930e2ae2068c01d08a2007414880f901a2007406ad0b704960354521814d00d506be03a806a81ab17040a28beb00d503461d1836a803b0a4407c80010f820d3c068801d055a1edc06a8739035e0ee427584110b3616745e283df218d06be39c80710ada1cbc0c385951f7a2f140348dbd1c61035600080f9052200743db834f01a2035426a84d1035e0ee4006902316c245020d7cbc5055a052c28b83610b3a38c410e824919ae3a6206ac2ad0f8203540d783b909d60a5420887570b36167471881e384e2431a0d7c2ad0f8201c40d781871f7a18942cd859d0a9a1ddc66b9160835f052c156829519ca3d8c1b18757070638c4279918a81ab16541fb8bc516c21d5c1dc82a91b7a01a200ec001069e03443e081e3035e1ce4398801d077201c40c3872f1f7a18942ce8e310a9a03542b28f82803b000407c8291069e03440d787390cf61f04400845b003a10ac25c8c8b0af61e0c546892d158106be00080f905220d3c06881af06d5145e3368068835f00043e082b11002116c21584d10a2e1d5c154826b00b209840d7451789a2116c3e0880105620fdc7be8db30d2206be0d783611f7a15a4210856a83c7000407c8291069e078c1b5c36b0f062a3453d8ac114a628ec51183750e123312208c5170a9a18721fbce450b81078e00084eb0f820ac4400845b01fe078a1a7c5cd0ba241a2068c29101f2) (ReplayFast.packedGroup 6 0x2fc307864b0ca61d7c8c7890711ae23044658d1115b21a0c89d40d58b9e177c03284dd2346026401c85e50bc616b47f084fd0aae045c0648127024a05ec3e980d4845f1e1452640d581aa136402f84c11f4a0a9c650822e8983035426c8ad70ed6244459487d1078608be153823d04e21d5206ac05d110a03541e141e795862a5c53a9181143905ee563897313ca2a6c53c8acd157e33b451c867d190e101c6ba83a9062a24245a28b7b11561c0c0f08f0d05ee2cbc52840fd8662193a04cc1e70bbe0264829817b098208bc07e84f5199d13060f38099110218b426e830f0f7e177c829817b071a1c840329145098216847c6859f0b82136436b90af04c20fe45e387551a920ebc0c3867b0d3e0cec6c08ddf22b2175e3b389150fb6057429782791b4a1e243cc8df3175114be55a8a671dde28e2260c1e920a508be829862d09ba2bb42b981e9031a062c21e417b8e4218b42ef80d1045e2bec5e3409983ce177c26e80990c521c5c3498d831702184c21e409983ce177c26e87170c26079c2ef852f0e2e360c3958b5f0b3e3e3404c806509ba19945e38bf909b2175c1d6828907f21d545bc809304e209cc0bd8b6b04661302332c5df08361c9481086fc8baf167c2eb866508ea36e22ebc5a10bbe13745bc8d170bad1cae29781e70e2e360c2ef84dd0ae23c5c0f4452f83ce1c5c6c1838d00ca177c26e80d10e562bec5e3841b0a4e147c06b852f18d221142b9863f0b3e0a44397867b0d3e44fc84c890915e60f0c51c870114a1145655f8a39195e288204cc5df17d22e8c6d680990065079e0f387210c5a137428a9053061e107415b866f17f20a4c34f83af040114560f387210c5a178c2f2827f0a2a1d26390862d083a0adc5fc828d003e1d0436b47439fa21daa260ca77098238da309c0710c25199e3b586670d1231c2322ca9b161e29420c5c6450315079e0f387928ce7383c56844c79226216c8508e0f22ee25cc4d58ab5153617fc2fe84690346131c72a44c197da383c8648abe84f31e2413c43558e5a07ec20e867683cf079c3168721172a09fc11790530756310213fc5e30bca31020f3c06509ba1d0c33d87170d261a7c3bb80d10e5609fc3d8838d07561efc3398f8d0b3e09441aa84c10ad211d48e6849d0e92079c89f4749818a1cba0f3c76712122bcc48588dd03ce0f0e1e18ddc83cf25cc4f289ab156a294454d8a79157e28e4510894d12a618e449c8ebd03ce0f843fc44c18cca1d24349867b0af213040a6834b06ae21dc67691ab18c23f9437089be86ab1c5c3bb874304fe0eac068872b0d3e31041aa84b51fd90d563bb874304fe13742bc83550ec519ce3a0818b0d261a7c26e866d234619cc4828c61114222f448390eb11951dde2f185e50eee09f41bec3a906fa01aa3bbc5e50bc6173c3a1869f0d261c5c03284dd0eee351c0068c4110ee2bc467688f70ade1b8465791a311951dde03284dd1ab601ac3a082b5029a35e40c5831b08ea468c0da474389ba1d0c3bb8f17228a178c2f287171f220fd4035814d1b211dde31487770ec51d0e3a180d10e561c5c3dc83ab1f221e043d1c66d00d91e067c884dd05223e321e1c78507850a46036814d0af212b425a867704020a9c3aa827305211cae06882db20020e9c158872b0f4602b23bbc2b508551d0e03285e30bca173c38b87431f221eb40f187768efb13643aa477789ba3f8427e8557017e01aa3adcacb157a1b8456846ed957e430c8b3435f8d121a2c50741e39f1a167c2b18245054613640f1835e80cb3f0403245158bc617941c340658a2a01943ad87bb0d361c5c69887b10f6617941d882930dd91d6e03287bb23621a6c38b8fad0e851d5e0d183c68e8735647c8472f855a44441c0826306c1184e30987b88e4b1cac5c247098f76390a376cd550ced195e38b8b3c8b2f137415a814d0b2e040c33684f7014504061d5814b020119061ba86408a2b019428a862d0e423bcc339451580ca145431486951de610aa28ac6ed00ca137428a8f170cae45142f185e507ea016c2cf8d91232a44cc3ba87088caf3c5c26e82db07ea45142cf85e30bca35e403580ac8a2b0ca419780650e4a1cbc3ba85150e12195c2f281968caf0194384851509ba195c3da805d00b23542397c4dd00ca13f428190330b3e3b9415980910e5e178c2f2800d0e630eb48a5472f8c4e2cf2392c329065e0b6c03283a705621c943ba85151f5a1c24056472589ba13f48198a1b09d51c261d68fba8ddb1bb441146fda39a36c2376c69b00cb1eec03246b9834a27ca33ac1a105f119ae1588a1a8cc30eb43dc465789ba3c52320cae5041d188626e86208c4b02942bd85008c43178c23883f68c130034016416b8362059c0b5850087e72e544e288cb1d9a05341f944998c5612621f3c0bf0a050e4e2a384dd189a032c19a888b0a8e0cd456e818b0efd0de62a18bd2851f2d8c6b6421194ce2ad45288a05147233e454d407da36e01aa032c21123623f041f38711129e1ecc2f285cf071a019406086b5008e34c43bd8d690a8e0bec152895119da404c7a98ecd12d2069406f860a80cb084438887b3071a253c2f283e71f8246c426e8045051e0d64069807d015a3bb462a8af1080e07ac34383791d9a2534032886086f32bc4156885110724702147c2110e221ecc1c6894f0b9e17947e091b10d7a)))) (q (q (ReplayFast.packedGroup 6 0x19404c8ad12232026406a8065172a1884090c9c52355026609080d501321c441ff40b188b6020a04cc12101aa0264032871100720f840588421030618ac377844d042636ec32686d70c7e10dc1bd442189ba01c422a85a11f1a167c2e084d90eaa09ac1348b6b00d1060e05883e101aa1c4409081830b423e342e0865900e611c403686d91c2603141bd90e281630f8404c806500720354388842f0842360c263841f016206444ec44c78e22137457684710b423e346dc85c1095e08ca058c0d502421c446c1809909ba189c058442181aa1c4409084210f7111560a4857288430354388809900ca00e41f0842f09ea09f4210807102420e340c3818d075e06442638ad7008a462419d85d7017e04aa217c62b0dde1134616864d0dae1d541bd82a51261108622a80d507c2026426e84f504fa1d9c4858911176a225432c8aed0af610846e284c3214244543c48a2714b2101c1d0861d0c6610ba32cc3e10132019401c910101aa1c4409086270f71060e26e91450305189e26e8289228a07a42d0859f0b821df227ac45507c202648e5445581322b1c53c8a9b0d06101c3b38911165213d422a45418dde3cf432644f581322b1c53c868300ca00e432f84f503c201c406a812101322b1c38884c7144201a40f58e7714a113d606a81210e2206343dc44c789ba15e431f8ed50de60a9c3aa445580ca035404c8ac714f21a0c3b3891310b624245798911165222544858bed07c2299c55a80390e22137422a8abf0c561bbc2268c2d0c9a1b5c6768fff1261115653c84070d0626ac4f286bd0f3e39fc32f81e105021154676849d15da1c342bd890108d2018222aca790d0626ac4f289731472314c0dd8953054a08dc11a803500860cac6418edd1da229421f0c09900ca00e406a81210e22020c310805d0de613643aa82a714de1ee21ddc4dd138e15ca090c06501aa04841fd9158833709f434186850c561bbc7b08a0e8243066c06a85ad0bbe02641f083bb024246ea0cdc5df0b5a035404c83e1077604840cd43e181322b1c06a91cb024317942f185df0b5a2e547768c550242404a0cdc12103350eee53c8121153508ce36c82610ea9078e519823f14c1056e19382f282431a0c63340d581aa048426e85990ae2056c26a84d108e905fe1d4918482b71efc5d18599212a188c2a091c482430484032913e82431e4c0ad8121055a078c2cf8bc51f1a035404c806500720f5c11983f5208e1b2427b911105a6074419f41218f2601940f1815b0b3e3e342bd80d5013200e41eb817f024208ce26e84a50c260fe2090cad70ed624245798911165222544858bb50132019401c80d509ba01e413e878514ea2aec51a8a4d0786083c1d082a70dbe18cc11981bb024108ce37f8d830eaa0e34261894d0cb210ba090c65b0cba0ff40f0812082ff03540f18f8d0132056c1eb80650af62b1c55a8a79159a28e434183150eda242c488890917da2f045948af314a208cc0bf81bb157e2ddc0e9919714420eec5cc43d7874e131a0bfca39062a29e404c8ac70d061db4489885b12122bcc4888b2912162fb446e89ab13ca25cc28482510f3e156c528823303762ddc31c8c9306e60f843f687eb118e1afc32d84051abe3d6c0bf85c88467294404c8ac714f21a0c51c8065007213741eb838d232e25341b782a703c2035c423823287af294404c8ac700ca13746c187b50dfe1cfc32d865d198e0ff40f08a210243149c28f8233024208d20f3c2a703a208f20adc79303c6167c7c685a100ca079c27a84fb02b60ab45e28de10e5e444416983ab074e417c0e881b1008a1f620adc1e300ca167c7c680d5013213743cf803907ae0e341d38ad702b61dac252890915e611547138613829a10c43138579095a1d54130826b00e9115654d8a511472241c6e08701056a053450280d718490f5e06a84eb1961079e03281e30b3e3e342d080d5013200e41eb838d074e184c5e281e7094a115432941e7855a079c3b5874305f6267a0f3c91116521bf403c8785152e29d455d85c7149a101c0f3866716f51bf65638a9b14f2294455f840706123a845bd8a210ccf0784153914d03a208dc19880428c270264032803901aa1e7c0ad84a50ca6463c0e9826300ea46220adcad70ed6244444a815a87af0264032803901aa13ac26383d7055a2f146f0835b019609141318261008635dc66a44c785b60ac48008f630e3e1c740a580ac87af2b5c309876a82b7131c1eb807904fa056c56b876b12222ca4749890911562bcc3c28a97146a293475e8b671b56012a332c9030e190f5e563897313ca2a6c53c8acd14a22afc13e83d68c271ed43dc87330dfe131c32981bb120e0e8446544c792222ca426380790f0a2a5c53a8e7f1575131e5638a9b14f209f449f41e383c61e4a260c4dd20ed078e26e80d503c615cc0a5866d00da336a13ec67d0d0629c20f1c4dd01aa15c40398dd700de060c0bdc71f07521ee206ac065227e026403280390b9e178c06a859f09b23e3412885a10af6177c2d681e304ee1c7c151817b1ad21d543d6804d0c1e099c1388299098e1d9c3b58fa505f607e4333874301960b620f1c5e50bc609f20bdc5cf0bc61c7c1d481e281ab03543c9412796663e3a06ac065227e37fc06a41178f0a2aea06ac09900ca00e42e785df09ba468c06a8fe109fa02942ab80c9024e) (q (ReplayFast.packedGroup 6 0x2641be807907f62e5437e80ad1ea6182401983090ed6117422f89130986151442d8c5912a101e604a8079013e16847c6859f01aa13ec3c980fb813201941568bc507ae4444397842f05a607440a681b1067e00b401783d881ab027c7c685a100f2019404c837d01aa183c3e840d581aa026403c9187013e167c7c685a1012a01941be84dd023204bc38b871f0e3a1e941d787b50e7a053c07d8422829f116422e84f70082074488e412f8556167c2d0809909ba19843dc83af0f4a053c31780c51f2e04bc0f9414f8b4213742cf88c48233019406a809900f2461c04a856307fe19ca06ac09900f2461c04f859f1f1a0254032837d055a2f141eb842f08f604642b18cdb0e3a0ab45e2847b19b6133c06a91110e0609a43aa40d5814a13dc0c18462813f01e404a806501320df426e85710ae603541f7814f0342027c87a41a19b9213742b980990b8615c46eb8e69034201cc1f784ff20223e5c8a882ab03e70ba44c6414f89ba025483b80d589ba01e404c85c3012a15cc2b891b71fc23c2405280d50e3e1c740f4814f239907a6032814b015a25448d58f53202601545f18bba81ab025406a81e90f71035603c80991e1246dc26e80950ae615c4032837d055a052c06a806d196a01ac211860903e6473206ac095200201e41568fe1014a137404c8f09045a170c2b8806506fa0354267846b096a117402f8bc5030701048a682fb0ef9035680084dd0ae6052c7f080a501323c242e180650f720ea47c8895110ee46ac7a9901312d231546438be300a901e63c980d5012a137403c912f0e3e1c742bc84310296336a03cc09901aa0fac1f783d300ca02541be900104c616847c684fb0306099c1a085630f720e341d4829100f244fa148d00109ba0a447c84267a002026426e8267075234ec734905f020a0ad43d3861284cf40042758d830209098e04a84c101a901e656b87431216242446e8af309e644e403c867d184237ec30f40fb8a5603ea097c1fd1f2d0406263857881ab1e4c04a80d500ca02641be84dd094a0eec765865318063e342cf826303a609bc3af83d70c2646cc1ad40d584ce0254032809906fa04bc06a85a11f1a0f5c2b1811906761c740808cda8677019404c837d012a03547c683d7023204bc13381830675046604c84dd086e046219dc33d1f1a0df466d84cf06760104019845c8677133c153875504e200c411a412f812a019404c837d09ba151408c812f02960eac0c185790f6a131c39e8458823310c40a681190af104be04a809900ca0df4133854508ea3e341eb85a10af61374097418387561ee2097c5450362336c267846308b200fc1fe8417030639a419d80a5020a04ba0c1c18315ae1dac4858bed0dda3e941e18a39158e254c5108b4f14a111d626e85710ae619b40a5811908ea00cc30484d31bc90466267811884cf099c3c94563813214ac3b94341836215141a043ff8e862424579815d1c1e1912133c09502f5060e51b8ad10eb6433c32040d5812a0eec04c409580ca02643e385e30bca003404a871f1cde035413383ff0af616b40c1879884cf0fac82c8d79232a050c02f82a30eda38a20c1c7c701aa031415780650132178c2f2800d0e3e16b41be84dd0b8615ec7c683ff05461c0c7a8875505f6060a0ecc2670ea9035606a87c70bc617940ec800c889f00fc11b437d8d3a00e213cca3714ca2af45628cad143d03562f185e50f8e003404c809507d641640a1805f05461f4c03283ef1cde1c7c8ca844b089e38a43ac86df04ce1eb414c809f03f6456413c8514812b1f1c04c80950d52035415791b7018a3e3438187d081ab1f1c04a85e30bca003406a81d986fa1e4a06ac0990d521c7c26e87d31fc2030c4d2860f08ea194c02e84d31ffa076204ac5e30bca1f1c006871f0bbe026426e8095055e46dc06291871f1a158c28180a30e060a8c704862f0d3a07fc06a87ae812b178c2f287c7001a02541be857b0b5a026403284dd0d7e1e6204ac5e30f8e179400687d301290bb61d682ec81ab11043aa409580ca177c26e80990f8e03542f185e5001a3f840528091012a1ddc398862e8fa705346bc82b507520d740da84748f8f01ac3e388f68fa3075c32947c78bc617943c28cec8f5f1c5c34e86768307130c0c1876b0ce5060e489885b1c1e060a3ccc67302ba383c5f98ab487ff0ea41ff47778c661d0c7e887768f0304bc1ec803f0675115e195803f06d90d06742833b025d0bb6176834083bf1c7c152823b03be115c3d68d5683bf08d40ef82988c4f0a9471241e383c6189c33e859a8efb44fc3a1877792262f8448c476d84e609c45b5472b8bc617940068729013213743168b15104a025439585008e7f297463789f28e5710ec227866e8e4b0cf411c4127824e1d9a322c64514cd1c0e0268f748dfb18844e2800c8d7f15141f3466780e211c46d84659867a08d22ebd0cf15ae28da176c3ad206901de56b85d705da01dc4b646278c4e18ce5598a65149e2a647b98a028c4f1d9c4898be115ae0bb411f85d7945e27bc51280551455165e01f820089ff454447e83b089eb1a5c3148c50898f12d45bc414f80b601a40a743bb89ba2e841dd447b8752272a21bc0990a5615142cb442f8756052c7b14055834a0c1c02a44219ee6293a1ffc2ad14350f86240847b0bf9060e2fe8ab481ab02fc2a284fe8133) (ReplayFast.packedGroup 6 0x1e4a03dc909115608c48504079a27e01ec1d4801f0bbe01dc01c85e50b5a01f4508876b05f601e407c806a80f30ea4146828500ce1d0c5bf807880fb28443b3827d14e61a2455c407b8f2644fc2f1807d0bbe1c7c0418e350ed601ec56b40838b5a177c03b89091156020c870409580fa01aa041c5df0b5a1e148a9826480f70ac40fc8fb080ef17942f1807b012a01dc04140958bc6177c2f2807b0d2618a41c3407b812a01ec1be806b01321e4a07dc9091156143411040e98612294204cc71f0752053407c8ce5050a2f142698755009a12346bc407b8f26025400f85ad00f607fc033832705ce026455e8aad157e27f42c58bf2813f099454b407b8bbe178c03d801f0b5a0b9c04c8abd15262ab450c8a4914e22afc3478cf70b16341c48489131156216c6af850c8133007c2ef85e300f60b9c04c8acb14ea0f441af83e3207102662ef8265003e177c04a85e300f60b9c89e835f055a43342d68767121222ac28780d700d6053405180a500a60f8c80540958bc6020e035879300fb007c0a682b50aea0c6a03cc0450aa232140d8815f02ce05a4802807906b901ee34f835480f3026c6f140778c521a5c20890cd20a1005e00b8b3080cb1a941de401f8132007c2e787bf237d007e03c8711003e137403e806500d2052415780c5014606443dc4065812a026403c871100ca0df403d8f8d0b42170404180772201025603e809900f21c44032837d00f63e342d085c1010601dc00f85b9138a1bf407d8609006613ec27b845e80fb01ec03c871100ee007c032809906fa137403e809f00d2456404a852b01ee148204ac7b9071a061c1d78db715ae03a41088743122a02543ed815d20de037c1ce40e98a8a02fc3c040b181d2309204fc07900ca02641be801f00ee01ec03e87111f1a16842e091010107133c238823280fb3e3438885a10b82019431080b1138a09247c8875f111e182436c87b90ad229bc1b082a7231e08da03dc4dd00f2007c22a807715da440426e809900f6170c03c801f08aa01dc6e58aed1a7600cc4ec85730b72020c0a281e9014a03ea03dc4dd00f22bb403b801f08aa33b486c84dd00f22bb40328077003e1c4422a91ab19da3b3418a83751b9634ec5fb890b17da0afc05282bd037600b4447809906fa3e442b9808307ae05141a087b90e4a29ba03bc01f00ca02641be80790b721c4426e806f172a198406a807d0af616847c685c10362027c3f1824705461d7c31585690eaa01ac3dc84c3071a049c03b80c50146035c08189d51ea243bc17d911901121dac7d2890b1212244c46e8af310b6472c88a8f0f128230142fe86050b6e16cc03d8789129228f203bc38504ea01dc0ee41278a56147c290843920cd01de03b8545017e30946df80d705f602543b59158812b2424579853880ef456408187430146242c48980a517da2f8403b407d813201f426e801f0ae601e43888b9500de43442dc84dd0a0202540a1806a81ab01bc03990530c5a10f203ec079172a01bc26e8163003f17942f185df0b5a019404c837d00f21c4426e801f00fa351c7c88d3b1ea633b43048e0701aa2544065854502d604b206ac6091f2231541908bf3034a1dac4858913122a237442d87db0c06130c22e8c3507a60fbc43b8f8f0dbe1e6c714829b079901f603c812700f2007c032809906fa16e438884dd00fa0354066822d0a02112c3ac82890f6501f62f284dd003e02642e181b300ca177c03c8b9504ee16b41be85b90e2210943d6807d07de01ac15780c51a921cac280844b012a054c0a7814306ca15dc05186c701ae38247ff8e291ede0a6c17d812f12de269c5598abd15a22a645018ac5143e2574439887511be22e442d8c890a26103429e412f8ed624543ed873f0f122ad4502895d144102562e0805f054638a200fc079012a007c093cf8d023315843f14095812a17942f1910081ab170402f82a30ea5027e2e08946803f02541c28099003e17942ef807900ca027c06a81b302322acc5328a99024e053c4824127813203540328a030b721c4426e85c100be38a48af806b0a021d7c052809105da108208cc5e5013201e406a81b3012a0e1404f8119029e01aa08cc0650bbe026403c801f01aa02541c283ef07a616e438884dd0b82017c714824722be01ac28082750ebe18b4052809103760bb42cd85950cfa014206acda900d5027e2dc82a300be01ac4ee81b3029d025604c801f07de0f4c2f285e30bbe16b4032837d00f21c4435e84dd0ab60fec5ca86fd1b1e0fcc0568f911ea633b48098c5510da008c43f8ff503ea0c241ba89091226049c59882cf1156216c37386e91e163b140e187eb11361f1420581aa803f17942f1806501320df403c8711012a007c2d08f8d05d615842e087e30db2351c4478ced0c120dec13082370435007e04a80650bca178c26e80d5013e02542ef806501320df403c871109ba0464678801f05260a243ac87530dbe1bbc19e850509fa02940ef8441056e04ba00fc01f1d0e060c282409f812a01942f285e309ba027c06acd471d9a08fc76d409f8f5a02541c285df013201e42dc871100ca137406a8119013e170402f824722be09d4316862b03ba14143138183814a078c319414f82863b6204fc4dd013d04be0f182788233026426e8ba081ab1374151805f013f01ac0618504812b17942f185ad00ca))) (q (ReplayFast.packedGroup 6 0x27c00c87170f720e340168103009619ec02980990292078456b876b12122bcc0ab878505be2932029c02d0e2e00643dc83ab0cf63e441c680530f0a2ac45268abb177635cc34586891216280450e8a75171a00fc20b84cf08ba0f4c43d40538cf6006438b87b9071a007c5288abf134235cc3448a0514f2434c01f8417099e34e422e404b803e040c00c87170f720e343b3804b1216242448a8b8d15e61f6c5d8805313be2ac41e88acd149a171c27788fb1f9628d40b18abb0d2605220b1cbb5171a38e41bb87cf10160b8459180e1016d014e3b3890915e6040c00c87170f720e3401680530d2602643c28156829318a40a4415783c218a45288d73129a281451c895501fa0802029c0190e2e1ee41d58343005a266c3c2876712162e345d889150fb624244558af311ba0e344f28a51157e33b418480fb18ee12747e581571a0e014431a805304ba39ac3e78ae710d236741e282bb06fd055e6768a51071a0f4c1f18a7906fa3e7420b84cf1ae611742cb8a04829311444e6406783c2019a077c00d11ed035620680d480570aac01540ed83fa4112015c0ef02b5009e01580270a22264a06ac5b30a19012e01580271fce264a016c019003e00b400e872d167900b60168ad1003240dc1d49118805b0524394802d0096006433082211b063adc3d880d50e9a05a400c804b02921ca401682211b061ec406a874d01da1e244848af3121623743948d830f6203543fe828905260e34270866100e6294455f90ef0cfa0c2417080d713b2148420f8449088208dc7ff81bb1e6d03b6489885b12122bcc4858bb511ba006439486611b060e3404a87b101aa007c3a687fd1296262c4e08a67082628f452f83090cfa23d41bb88fb01da1b7c0ab8c930fe620bc0e682de81db297414484e100e643543aa806b1daa130c60a860501da1ae206ac62d01aa1d04857414980961e4a04cc62915bd023652e838f148d012e0168b9507521c7c6c1809e805b007c2848099005a06fc5ca913e805b026400f80190ab605243fe804b1e8a1c7c330874d005a3d543c4808c82bf21ec377862b1949023638f8661147a2eec4858b8d10f60f4c3c28e8714c500b6284827713ca25cc4d58ab514ce2944184838f0ed6242c4848915171a20ac57988ab0fb62c3c6b282e101f63f2c0f780e115d2059c2d987f70fe200b441087eb00930234024404b813200640a487fd0a12007c13b879f0ab6058c38f86610f261af40af874d0096021e043867d2229021e7aa91150ece242c5c6887b07ca0f8c2c584ef121222ac79085b70b662ec4489885b15e624445948bb50f120ddc4e08a3d03ca0f0418480ab113e01e60438948809727944b989ab156a299c55f8a510b6616dc33e804b00f105ee480870c82d3321c3b583091491058e04a8149803205ea097cc770dee02d43f641278ece242c5c68bb11f8e1fac12f825b1925040e00f82e681f716dc7e940998a12006406887931cfa0a4c03780730c5a03544e18748810f16dc28580e10cbe2c641ee81aa80fb1d9c48488ab1e42242c5c68bb115e624445948aaf13a62974081850d1fce2d9c223407986121dbc488890916522bcc4d98ed080930da41e28253068900b63f8880b0ed6242c5f68b8d009216246598eaf016e06dc6294019803e178c2f28019005a065c00e40778d2a18a4208402d8bca178c00c800d1ea6177c809801f0b5a351c03b8ced1e8200b405690d8805b007c1e78c55001a00cc0168bbb121624244898b8d1156216c43d8c430bfa0f4c77684c30072117203bc0191a8e007c2f185e5079e0034019888f056e33b43d787171dda09fc7c8867b0c5221dc1f19024803301dc00c80791c5901ee31686a307d901e600f801d0c5a17942f185df052610f415b86a1083900662ef8077172a088400f85df013201dc5ca81bf00721d3400c87670ed61a0c342831500fa066c5144019803e16b42ef827700ee2e5404c81bf0072057c16d8163075a1d34093890b12222424489891501f601ec46e8b8d178222ac42d87db00561034205850f01ae38fc00c867d0d0a26043c482db157e01e464d8087147100668bb8bb1075a04bc0b48e5f0f12035c35e8149201a0aac64d8a2105f22afc18f81e11c721b0473380188293035c16d82771472052404383911a6d05a65ca90a6824f049c3b38c8717ee1a1452f8a27141a18ac3778f60824f29742098bf31382262c4858909122603ec5c688ab10b61034277850f08d2049a0b1c01f00ee2e547a2415f9e8a088413b81630e9a059c015840d0816057c3b3876b0d0a2b5c03e819a82bf242c4848913171a2bcc42d8bb122ee057a0b3c0fb0ece1dac64786830d0a0c24850878900f1058e52e898b138229845338413147a2eec485891301f62e3442d840d080e21ec23485fd07820f84418415f9da2053e3c48a5082930bec8188e32825f022403541279d8a34da081c02b155e291c206840b1da1026603b8b9522b201dc04c83fd0c5a25e43948b950bbe16b407d87670ed619ec184867103fe2b6a04cc62d0e5217942f185df1a5a38443a44095803e3d12041c30905bd01de2f1801f0e3e01dc00e8e2d0f761a6c1498289175a19dc6b48441184d01f63b58c8f061201e43c48a0d13e6115c51e40799442281422b8a5080ef1e4c03c8077007201f404c806a80fb178c04a407980f2) (q (ReplayFast.packedGroup 6 0xfc4511804500be3fe447f8687019a137c03e8a07034a0c7401b843311222264455881d0042044c55580d7173501f606683350a8e3e2409a40798be6142455585bf0b02246a029c0a50006043c7968bde80072aac00180c511fd009e51d84b3140e217c4398dd0803f05e40bb82e0800b00142e78027003e110a013c0270f2501262ce8e31005b074c2734027805a007c0138fad236203ba016c7850f26007c0138fad236233b2013c793003e00142e7817e803f1efc002401986063fd4485890911ba2e345f688ab1f4602d471c80d501f61fe2002c019000a007c32b801c800f1a8c64c4005800e45640038005005a009c0908123177d009e003913e8013052c5bc400780120064002800708ce360c27080790f25008e3148e4a8013001c0028009002f303c5df4009800a1384003802d0032007c036866d1b5e093c8568dcf00e9001e00284e1005a00640048007002e0ebc6604017800e005c3158023003200b400284e100122714660838d032206344ec8573083e41442bd8027012a1d0c4858915171a1f6c0ae852f188e369200bc01f000a138400c802d0012001c660818d0ae615e423785ab02a62714011819113b2107c0138fd1012a1d0c3a684250af60ff40298a5f009219f400b4053800a0064270802d0012001c6608191138a008c4ec841f004e007c3a1818d0ae605742bc846f0b5605bc48a87db031a064439d838d09c244ac3c4852e8093244c5f0893b12162ed40ae885b14ba262c4e08a5f14ce081c4da8b7b06ee12a414081e48047001c00c802d000a138400489c5003e414c390862d00460e340c88187031a106429085790ae6156423785ab02de44ac03e917d03c22dd2013c0f11f41005e52f8d2314c1001e0038792801300341fc4007800a138400c843107f1001600491590012001435e801f005a00642ad80070e4e10243d880271e36113402480790eba121402986df0e9a088400b87890826297c04c861c802f2a2c4f2897313562ad45638a67157e005c51c407988e21c9c00f866715da15e46d781430b823b5a029c4710e4e01c436e830f02b20dec272911f00a5005e643890911562444594890b17da2e3446e89130cfa0c541b38c53016a005a024c4710c5a2d0414e8df118e619c2013c007000a00242e28408800f0064016800500920014003862b003e002400c855b04423d1403c87fd0e9a020c7aa807f0ab6009c56b83091351020e55a8a6714a20c24013407f94ba28f45dd890b171a057a03cc0050012001c315802d0e421a4c2a04007803200b400280070093002466083af2201001e00f8009000a1af4016879f0ab601e4110874d1e8a001c7a2807f004e0c240a740278ed6242c4848915171a20ac57988ab0fb62ec40a7802701aa03ec1c78d6513223f2c17081f103de2b9c070881f00923a8a003ca47155a19f4003407f94ba252c4c589c114ce104c51e8edb14be0c245dd81750cfa32cc48589091226341c5da88ab10b60f941bb80d51a9a01fc1ca8ae70fda021c72f4079803e0024002802d0032414c390862d18820e346db81871e8a088403c8d2d0ce210740f0807d057201fc041876b0e860bec6c685f51b29020e4848af30106053a03fca5d129627045338413147a297c5dd83091216242448a8cb3171a2bcc3ed80aa80fb2b5c3b5890915e6259416f839c80f31a7434f841d04020ada029c39f2139008e82987210c5a0ebc62040078ece24245798aaf011a01f418480068013001401680190012048423890d320e50026002802d0032008c004825508e2434c2bc814d001d008e16d83a7081215b40564009800a0064004847121a60fda004c0530756007c00c802d000a00246768969001a3d4c7a083ab19da007c3ff8bbb12162e3443d83d306120e3448a87db1f9624245798cb3001a21fc011886d007235340b18e871b1d014e00c8cc10009002682987210c5a0eac3d88c4108e20a740044005a27e00143c9404b817a1802002c00505b600b400c90010e3a271405640058f26027c08b804b0072040c03c879f06121dac485890912262e34455885b004e00144cd858b10f603ec65983d3014a01fc3c28ac301aa014c3428a1d1a9a28d40ea86530df24442029c309196602943b5890b171a2ec44848af312222ca447d8a3500a602de1ca800680a70c243188ae70ff60f0444189030e1a26cc6c487cd01c23a2c17183e903d611dc50e81d522210016184876b121222ac013801913ca2ad45638053024e0e3409783090ed624245798cb3000a001e0f882de800b0c243b5890b171a24543ed8fcb121222ac07d80d517622bcc5f68ae7100e3b3c5918005000e02dc3f28ea2825f15ec3d141278e3a1ee203cc079022f08bc5284099976e321a03cc74b0ab60c243b589091156009c04c80790cfa045a03cc3090ed6242c5c68bb1122a1f6c489885b121222ac579891116522ed45b3899b0b1621ec659878513be2aec47d8e3906ee0f8c00a807901573f2c0b1407986121dac4858b8d176a162c1bb8e3913be32cc48488ab01f62bcc4888b2912260e54764840f10ce02ac03c409986121dac48488ab004e242c5c68bb1122a1f6c4888b2911ba1d2c1a1801913ca2ad45668abf01aa03ec33e8c770e0a2b9c3fb812f024e014c38e87b9071a3f2c1e2825904ae1b946494053805a2714676404b8f26) (ReplayFast.packedGroup 6 0x29a46ef8b7281ff263c034806b00da3e42050c13501420ca40cd815d131e01a407f418b9c3a2b5207fc0a1065204d40cd815d131e1a6c606852d13760aac07f803105e90576050832901df1a6c38482ab034e09b2050c1790d3602840608b8b01de14b40ae40ef81421a6c5c580c102f203bc2a3815d81aa06f40c540ef814215ec0bc8135130203bc52890fb0b020de4522839d122e46dc78b8d7881df05e405080c1130203bc0ae81ab037a03520d5c56b036606ac2bd8a050b0227e433688c2836715ec54d8581151e003e336800e835715ec0d085810f06000e04c800315563d647f041a19e222b520aec1790142260406090f915aa2a74503814f851e29a2077ce0902f202840608981029e2b5454e8a070b160c1c54680ef02ee2dcc534414f818205e42f590f9037a03be2f584dd055a210443540a182f204d434d819b0142001438487bb1a621c5c7e082fb066a3994077814f148e27ec548815d117e21945878a5d06b22ee40cbcb3d20360eac258808282bb329c2d68656829f00143b285910b1e160469e899712b6291455089cf13f22854547868d006e069406f8113102a2064409881711ba225457988731dba27247ad87ea81df28145108ab514a22aa453c8a9b034a24ac01b80df1e5d02862bd819b01423c7419a80ef02ba2814528814f15aa3c4454d415d8af6066c05080ef0b0205e40ab84dd0a0213f4062819721be41dc6e441578f062aaa0a7cd4b09b6031439a40ef82f22602050c1790336151c2968543029e02840ab8f550a86151c274878314a6288c60c8a0714f603bc6ef81a5006e044c4098af3161e29a4029851a82af28145108ab514a22b5454d8a7907320694183803701be090c6bf40a1833614b42a1869b02f204d42bd80a10eba18b40ed805d07ea1414062890710d647347e740a183b609a413880a11f6d053e09a814f0eea055c16682c71319055e0cd8135029e1dd44c7852d0a8e1a6c0bc815d014a3c4c5028a5115aa0c1c0ab415da09e10aa0a7c3650336150c0bc81350d361dec16582c5029e39b40d5805d10f233f20a7c69b0ef60bec0cd85430a5a05e42bd85051fc23c0c0a78d2d167214b42a3876503661604555815d034106ce5028a5115aa2a6c1cc88b483570d3424783f4834334f45228a8f13f228546ed8037048606946bf419b82f2060c00280d4832f1a6c696862d20a1062e76f8412830737b40bfc1bd1e0105e634d87c119322e1c3bc854902f2053e20e900900e6053a0bcc69b0f82326458f8d2d02f242dc34d871706b2080433b41798d361f0458f81790e2e2cf43d986770bb60a4c1d841798d3634b4855417795de359c770416995422aa43708aa482cf376c5474163827613c40afca7907c62afa0aec3991489055e5028a5107322a6c4b682431025053e38c901a82931e2453441439ace0b7a09ac6290d3610ac15781b9026a050c58f87790292053c2a1854902ad053e804841d029e08047cd41578d3618a421582af0372050c58f81490ef2259c09a85530876110450b814f0402270c85b414f850e309a0a4c6291f6a008a0a1c69b0c5210ac15787630f763c8a03bc0230e3201da09ac69b0c5210ac2718d02825f2f3c08a4127821e107c038884482430d9c09040cf9ec6347c1ae40918a5a136c048850116be140a048c52d09b6049c2d68b47012240cc067805b07e9049e772852d0efe0bec097813510ae216c0a18ad5156a28145288a39034a0e6409383c6828704d442b885b17c22154592852d0efe0bec09780a50f0625dc4d789e9156e2b0453d8a071476294c1ba81a51ba2397430185ff022a0e5c1ca84c50b2210b43fb89c90fd504d6296877f05f6029409781231df23b9402182bf06ea2ad45028a51034a0e6416083cb03760a6c11b81e11ad6218c42d8126825f0294439885302463be4052887310a621d442d8ee5057e049e29684db06ea2ad450281a50bfe3c0485b857b13123bea091ca3b1eca2b52090ce8318ad043e29684db021d045e26d850320660244087cf3b168d040e2a384df07cd03ee28184630eba136c26f873d12c22512077c4e90a8e3d9c60c40d58b0a2aa455a857d151502ae2e99002813f370463a8054812b064c041408795162a6c554857d16e1020e2f680050be101fe03f854307de02646e9407f819a016453d8083140e3fe403f808714a60c1c04a82d70456288c01b809f0af6168c7c68165156e069404c8dd30c86191c32488ff0146035c0898813102e234c2ff86050b5a16fc261851f01ee0ff47af8ac9203a405c1438754813f140404cc4df11fd025602d8bc52251021e0668329181a43cc169864702e2141a03fcff90106281c53d80cd00b614fc2968ab7034a021c52986010652288c169807f063a00dc5e28aab0b7e2b5453485810bfe234c46c88170fb6044c3678ed2810f02540418a0709d2306406f83070a7e2adc0d28ff914f6016402d84dd00fe0ccc51180370226204c5798b0f14d22144102407f9ff208b40c5853f156e13a460c80cd05aa1924043807e812b14fc55b84e91832020c503808d80f22b5203fc0951592016403f809901060ca40468a0681331d7c3ae80cd209e0b4c3219006812b300c2a183ef0eba374a046ca53020e2b2453d80430fc20efc51140878c52352447f40839696011403e407f94f6101c3258f6107a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1784435413b8ed62b4a058c05b0d3e1c3c316875115aa0524018870f0d3e016c3a982a700be2b5410b8a5315a60c24152829b0ea2002c55b862d13d226bc36a84ad1c3e003409e8bbb121624545f687db01ee04ec1ae836507060f3451d8123034a35345038a8d016201a209dc2b500d103de1c68191030e0f141e58375034a28ec5038331018e365202dc00b0f8500c624386d480171a7c3878ad30352002c01886f109aa1d52018cad30352002c34f862d12f2016c3798f23045e1a7c005862d12f2016c37985c10e1e19bc07b8031001903de10d8f01027e15da02dc70f0c5a1d5430b861109a20034780845108a900c65be8f0080171d3c3a282a5054e1c3c316805b00be002c6da800c80171c3c316869f0ce20a9c387862d00b620cc555805f054a0a6c10b8a5306122b5434f81e1044a050c36a8a69091200c40a382b50cde00c4038876b12162e3410f901f001603dc29080a30a52029409d421f87fa2a7420e84630a963d9c7f4413b82762a3202dc2a70d3e1c3c316805b043e08ac36a421f854a00343918f008353085c529869f0e1e2b4c116829b054e0a94184821f00be06a400683b909a22b543c48a69045e1dac48a87db0462188c2e68f00846306640d69015238a0f34672858c83531c3c34f862d035219c2117ce311e01087e37884d50ea106a610b822d054a0a9c34f8223043e0894569829b14a60c240f0870f15aa050c5348bbb121624245da8bed15e608bc36f86f10b821d1c0d48233147608c41078a9d0af6002c311423383520e0c31d8f310b4a188a118ca5302460b8c05280d701be04ac503422f8e1e18b436a8751090e08aa0a1ce2b17b6050a116c69f0e1e2b4c3a98da30eb21344116800d045e1bcc387862d0dba08ae1158d2c845f1a7c387875909a21d4c36f84d70dde2b04116800d14f61bcc10b8a530c5a1b2c338868918e633dc48588dd188a2a342d1918b1e0108b63168978845718b474a845104373a4474a421783fa1a7c10342118e361c6400642078c5a3cfa102d11715a107fe227865883f30c9c72c41a19f1a170a076c0ed034207f42008b3f0322456c17a41f58d121d9a0f9c5e90bce00320f4c00d0bb233fa0f2c0730771078e2908537083d077e156815106360ee467241d183d6244459486850cb906fe2be8b92801b0034483906d001a06fc48341cd8b5e246a0dfc00518bd03fe34d8d2c813f0ccc0014075830601d407f869b037d01d65d581d1156a05dc5288ad5073228e475486a70efe027c03a885f0e02035c85b86a709b61264087407594722814528839910e637443c6878b06ca2aa456681cd00e907460e88ac718920cdc04f41d183a2077619b8c0683a32ad456a8a0502ee069475481d103c23c0485b84db157e19545288a3905fa0e640e6807506ca06d47c383c710e6237c429885f057e1c0405280d70a064174291810f0b7610fc02f826b046d07361da85e10ad901d626d81cd03ba33b412580750e69077625d84150d9107465288a39156a05dc7548a0515aa0e6428c885f10e637443c6878b06ca2aa4566890700ea1e8412583b50771073628f85230bc217746348d3b18620c6a07fcac7156a05dc2968a0514a22b5451081eb01fe28e419c82170efe218433d86b30d4e2f0453c8abf006e416a07fcac714a228840f58ab502ee14b426d8a05034a0c1c07f41c38a0612546a540ff95aa0e6485b90f905be0ab442f885110e6241c1e3836501fd06fe55a81770a5a1dfc04fc69b037e136c296809f1a6214040dc8ea8837f294417d8a05153606fc29f8775156a05dc0028aa9125622fc4328bb9071a2c8a0dfc69b0385027e34d809f0a5a34c4754852d09b60d1a04fc1bf066628e4052862922e2027c2968b8716de34c4048409f813e070e6988bad02ee1f0455a409f95362814528853f0eea2ad40bb8835013d06fe48380c5067106e678090b71f1a18b4387845a82ef05dc54d41b782e216a20d9ca8d0b162b520d5c2ab0c9d065e6b481972035069e296833500fa032c7c941a183fa1a643148bfd0855066e7d9850082ff273c00289e882f31e1c52980051489028626d8d4b0a060fc42d3405382f23d543c18003066a0ccc19482fb02f204d405085ad0cae060c5038a5302fe3c0c0d280df0a1216fc0ae8053139a18b447f83d5215a0174888419789b20174154417f82fe02842d6878300060ccc17d81350306288c54e84db034a14b43ee8b8f168e29ec61183fd01ae00dc0898819112a1e142198acf07a618b448e850281431e0c050819703062a7426d87890f0a29a40a78ace832f028400287bb0f0e2a3c4408e02814302840bfc003066a1e0c50380050f0e27e2050c5090f06000c1998329014205e434d81a50bfe1e240bf8a53147a1eec38b8359032e1eca0bfc9eb11a503fe15680c509be03fc2818501053e125402cc0590b4d053e31689cc81ff0f545b540ef95aa16c4554400380061c240778ad50f1e05fc53340ef80061c24014c783001f05fc0a4400382f2260407789bb130a010c34d80ff03ce3c74296870902f200a42d685bf20fe156c7c680030f12003c52c40038b5a16d45298a070006053a014c0ef1e3a14b44dd8709014200a40bb878314a6246c503417782ee2812077c0ef01ff1a6c384813501fe1c3c85b4177834229420aec177156e294c56a8a9d140e) (q (ReplayFast.packedGroup 6 0x16bc3ea802081bb101c44988b70a2216f406e84ca856b151c3bf42b38f763992157ca671bda00144d642a98ace26da152c3e91b361322151c0a501450a8621384ec850b03dc3b1412f825e13ba080c10103790966284828483f300145d241b98d1a096203cc78300f1048617e8120836f06e46f641a181e60d3a064c4dd0191061e26e81a0829b0ac40c34147855607e2062c721198501a606280688283050403440f3828e01a205dc0bb00d102fe05f8068817b02f4034409b829a01a204bc09b00d1024e04b80688113024c0344063856601a2025c08900d100be155804b0bd2179c5fc802e80970aac0258063005f0bcc4d8802e80c70ebc5fc404b809610548108068809740a402580710556087c17985210a4e22c41d384af1812180473d80c10556075416880050ab243140db87bf0c45012e155821f03f203cc03183af075a410c4588203009601a214fca8b0f0e29fa14ecaa9156a16bc54d4225844a44a214dc56515a90a661258298852707cc148cfa700190a1e55a81a514090a16229917f0a1e310c06f89f483d333c41d781e883671ef43da87b30e5208c20c2cd4900d105160d98ab6820b13ec2508f8c815714c40554103a2f63022064c0c90b42140203ec0cb066a151c022807d19c605140c281030162041441c82af07e23dfc54182d48163136c0588cd08207051419a854719c6061408190470209072e079810e83630bfc3408cd2834f07ac17f86811e4d04ce17981330262072c06481b081630cd429d8c4d034e18646714033843e0cbc29d8e6315c2106c019819501621d7c1b84033936200ca058c53b15c2106c731819506e22cfc15980b084ff13747c684fd0a0241641f58cba84f3032c7d542758a8624ca138c3971ff509a62968baa82ef1a8c1968268821705dc55a40f189c214ec078810a84d317ec61782691bb109b633882230eb109961328005216d099670282651599099e2f38b3484cb1e445544263940a294451c8ab515161aec5334261814a18020a1c6af0fd21f84199814284bf101c1db425b929e094212cc86116522f0442e88dd03d63a840e4905b08523b1a12bc79514d909563ca8aa284a7260c5f78ef08147028c03440f581ea00ba128cfc31ac2298a09cc33305a5031e0638138849f06540414243855e01a2118c5d9046108fe2a48b5484771ef43bc42398c561bbc7294233837620fa118c5db001908be0f2831a845b085c85b422b8a7e2d5204cc6b50626041c10484e913d226bc0238fd5065a2b543e08a7b00861dfc55b8c1906ea069404c8ac1045a2b24203867f045608bc43988d3124237441e68ec308d20ddc13d87f710920a82117c67f161508b610b8f7081332b5404c878914d20ac44288f708457011c3e08ab715aa16442c78e1d0af606941ba84e90d6a0cb43bf8c190a5a3f5453d8313045608b4117885517da2ca443883cd053608ec61781e1180108be0dd84dd16a20b0c53480a518c6190c282422d865a1ad42fd823d04720a6c0f083cd10e623ac600422b834a0dd419689e912ee08ac2fd823d04722b2414d81e1080e0f34371865e845706941ba8209057206ec48788731bb2094442542259582026410ec85103cb0ad403441e38e261c5400641df80e207920a8c7c907b61fb208fc2ad06c101ae156811f00d618b410f8762823f0ab4039824b06360d6c1d1829718d2054416b82d303be047c0ed80e70a5a017471781bd08e5077e3ae84e1031b1b5c36e848d08e5047e039852303b6039c08f805d08e638ba0a8c2ad0636092c1ad83a318d20ea4037809302c22a040ef84db0a5a2d1c2e590de80d70ab403582d105a608741ad8361031a0544006406b855a0ca4112821d05ae087c034917101260d74115800d032a078c035422b80e20ee42f38d1b0eea1482112c35b06c204fc0c68c69001a179c3938d1b0eea1484292875d096a1b720a8c09302c22a040a8852d0bba1edc472421f89c601a210dc7b10f66356c0ca800c83f7143428885af1bb506be3ae81a9978a0b2c28084950a05061e1d1882c828b151c19a80cb0261050e1cd8042827f0d841ad818d077104f62d0801c8187030c034410187260e041568c690ec615e41b086d3020104ee336806881f30aac87987a90c5230743268497175d03de26f806881cf09c40ed40b1806619e40358bf880db1394034406b832a3512034c06900da01ac006405b8a0e141426d855680172b540a480b115aa170437886df0016085c529869f0e1e18b45698209061204ec4858bb50f0e2aac0a2805b01ee1b7412580e706ea28ec5b0813d077103de56a86df156e1bbc316870f15822b4c184813b12162ed43c38aab12122bcc2e0815313d225dc36590651476083c0e78d9d0b1e1f2a02dc0b10b822b5436f800b0c5a1c3c10b8a5315a60c2409d890b176a1e1c55589150fb62fb4378805b0d3e04fc3ac80f70d96387c07c906503f606bc51d81ff06ca361207bcad5156e1e1c55581450dba092c073837514762d841dc80f700e235a209fc0b10b822b5436f800b0c5a085c5298ad3061204ec4858bb50f0e2aac0a286f100b61a7c152874701f2039c1ba8a3b16c20dac09ec19508a215e2073c79d1e46039a07cc62d0e1e04ec48a87db12162ed456a85c10dbe2adc3658f6d08e20514832800d14760dd410783c50af606cc1c68c3301f2) (ReplayFast.packedGroup 6 0x6ec49883f116a20abc36b83af0e1e13745648c630d0e0a42050ca2300fe281c18b8a7b006e27a44bb89af1582308c0e48ad50142238c4218857021a086405781e1014e23b4564869b040d029e37386e90fde0dd405381090f99028653d8033153a288c06e807f140e308c04b8ad5062e00dc55b8be1112e209c21a84c301421b7c0588f030b7e17e43c4811502260abc05280d703ca0d32058c0b10c5a1a6c387836d0dad02c653d8033153a310c56440a1904e29ec0198a9d01ba025c05085bf0a19028653d8a23184601fc503803700662a7406e8ab71582225c6418edd10b62f8404b831713d225dc26e80a1159223b4148912911b60e145a6857b0cbe06740258cb68143288c0e4807f140e0c5c53d8037006618b434d8763040e078410c883b15e63a5c0b5409787fa101c07f8ac880ff00cc53d8a2300fe294c007854700fa28ec56a80970d1a07241ba8ba710aa2ca47808b8909ba0f4c27e81b7159207ac600409784ca0894007407f801e0cbc02280dd0a8e44a4158917b026501de0658242806701dc03f8a8d012e00cc0e5409795aa44a404b807700fe2a3426d853b0f0a2b3c3168346812f011403b807f151a02c451d8a2314a6136c29d8a7b15921a1c04b8ac103920ec204bc07f151a44a426d821d04c901fe274800e80ef01dc0c1400f801e2b5203bca2314f6281c01b80dd156e27a44bb89af0a5a136c03b807f0a463f5c06b85ad034a0c7405088151032205c46e8bed112a234c56a80971cba17fc564857b031616443438af71a960f4c05282ef02021a9c6068a3b06ea0b0c7bd81c482030f4c56a8f171bfa0e148ca40978d3634b4132407f944629ec503803701ba2adc1fe807f07a6025c564810f0d0e035c2198899103a02860d2831d0225025e03b807f00c60f4c1fe84db144629ec503803705da28ec65a8ac118460724219889311ba18e203fc07f036e2bda03fc52d00ee045c3db86a704d101de26d852d012e01dc2818069022d01de04b807700fe049c6a54097838614b44f18135067101fe0e183f100ee288c5038a530616136c29680dd18fe34cc56a877f067204d403f8ac9083e043c050805f041612ec08040778386136c29685231fae064c422850307e2352c04b8a23140e294c18580dd1a6601dc56a877f15920ce4105807f178a041405041c389b614b411582551fae148c0c98845038509561158a231846281c529830b14f600dc06e825515ee167c780425587fa2adc53d8a0707a612542198d4b1132029440e8c12845708ac26d852d1fae148c0c98254845708ac19c852d1e3a2ecc795811684572b545118a0714a60c2c06e80531592082c5e2806b1ee1037651183df14f61f040c1808f0a7e2b2434380dd17e201f4503823b052103761ef8a7b1446060c0478ac90d0e2b543e08a3b04561a9c56081c907662a7420380dd140e20045298df711d22fb45d340dd811e2b2454e840704561a9c56081c915aa1a1c2f989e9135e00dc18b8375076e0f4c4528aab057a101c42a8bed16520a0406e43b78d0e2f9476343b38306023c1ef823a87630dd40d88b89107a23a40d384291bed0a4654e8a5301be101c0f58f78835f0ab40d78290875f1b5c36d84b908e50eb61ad83a5074600321cfc01d1e010ba62a482e8873b0ccc6ea40d180e601bc04180d08737150c07b903e872302f4051438f865e0ad20b5ca9d0e6e294a096c54702d602fc096438589ba318c09d809b029a15dc4ac800d1b8634621bfc70f0dad002e31887651c3619f40058ac885ab0b5418d85730aee0df625b800c85ab052c593424385aa075c497824305a50b5612182d486f713745b0846f0b3e0de604d857686db3fbc70b875485af079465a429180d20b5a12dc7b10f660ea40f9425984620a4212bc7bb1e01095642283f50a0508ee29981b31e02172c3618599003907a63888264836707a40d987bd047609543da82970e3a1ce41d9800c84ab07a438f823084a30a5c858424d997e28120f4c1b304761ad412a87bd03d209441a08005049a175412d424d935a093212ac1b30d6608ea0d9c1b304a339e413242218e2e107472641b38a6606cc1bc8220836706cc0f4c7bd03d209920d9c25103660994377862b215e08c44a7425186f20abc2a4854d04a229c455c8a49160627f2128c53306f20abc29f85490a9a001412a8259171a095c1288a41148a29441f1858684a315342a48379000a0dec1be825084b3001442e88b704b216b44a7836d06fe27d45878a3e86ff101c288879102cd0956157800504a90df64a785ad04b10dee45f886506f20abc2a680050f2a2c3c4fc437983661ef41d483ab04622cd400643718402393a1b6ca75140233d452641b3836609921b5c6a317990da638e829084f30cc413c435f807e152c05e917b02610a0632f82810cb50d563dd835904ce0a4a134c52d0efe3034197811681231ad4134812901210d3e01c8750869b026c05143458f7e0d066ad82310f610cfe25d84b50ae10cee34f81fd0ced01960fe8f9d00c61a7467d8feb03220034108828906da01942228754861f17842ee800c85ff1bec68042f58bfa17fc23f897e81db0cb4076424f896e093a176c3290005023e29f808e84c3098427742eb8a7e0ba20f4c1e903650ba63538b5485cf40a408742d180d21802160c58105810b163dd80468583))) (q (ReplayFast.packedGroup 6 0x17a03fc00f013204845294055866602c4048404f804e003c02781dd140d013e0168385004e13742808a53001e009c1838107014a00b456a8ab7175628ec772813b06ea15dc0918bed00fe21c40278d18804f2adc007818309d2151c2a18c19140e29ec01386a300aa28ec04c8ad514a60a3c03c8a69005a099409d8207012e16b40f08da080ab003c04f80278306151c503800f00aa28ec04c802680ab060c55b84e91832150c53d8547140e06945648ad505822aac016800f00aa0aac0508f71070a01a409c8fe1218a0fd202ac00f0d6a060c2a1854700860ccc0f38ab709d2306453d8a07034a2b241608aab09ba00b42968a5304ca0a3c5348fdd06f637d45e840279592281c52984e90a5a150c60c8a7b01ba233c437884f1026009c5d38ad4804f294c5038301156e0ae40078209135e27a40d2805518ca3b0c15d8027079a0e5413840dd880e34ba024c3ef007b03dc282402d800a060c0028599156e2b540168a53001e00f405882fb066e0ccc5038a3b034a012454e8ded000a3e340f280dd071a0ed41dc860b01ae099408c8b4681bb3e3450d8f6318d22d1a024c03d000a003c0168f8d0b3202c419b833315aa28ec1ba8ab7140e294c284828f0092009a058c005001e150c60340918d6a0e4c02181e6807b00140168599001e000c0488a9d156e3e3456a8a53007a0bec19b8333140e28ec14780df034a182c024ca69071a0794058403d800a003c1538ad50d6a0ad45038043051e08f4534826f03f242da016c005001e0cb435a822d003a3e341c78fd5140e010c04c81e71475000e016803d000600140249128814304d4168801c8093001400781bd071e0b4450380991475000e0028ad315aa00b4001857b009237bc83d82b1093e113481183a5029615b42af866b061e025454682a3196501260028ded000a00b485b82b10b3a38c437a82490ad211c40508362807b1a4c024402d800a00f4024802d15a902c604d8f628093001401c80b1001d00b6002802d0c5641ea016c005007a2b24001802d15a6012451d82131c623e3455b8a8d01f6250c3258a2307a61a14608402d800a003c016801c8093001415c803d0006156c0bf837501fe2a3400e8ad301ba2adc2ce8005007a2b24529804909ce288c0dd8685059d03fe002803d1592294c7c685a105fe00b42738a7b001e288c0dd8ad30d0e0b3a01ec0050006156c0bf810315a600f455b80ff01ba06dc54640dd94762b544d7876b12162fb46a68122807b00140818ad3000615ec4bb89af0ab605fc718859901ba2b545468a3b007a288c0828a7b09ea0f4c682410599521a3c84f403d9c62074c0028629162600f2081c005001e18a4357802d030503fe0028ad301ba18a40018ad50d26084c7c6876b12162e3407d864b07a641e207dc005162503763148e310b3a075c086402d9f1a168401640b18d5e00e2001c005000628ec05882fb01ba03ec569860f027a18a43d5873306d60bf452940dd800a000c51d80b101fe00f40e98f8d15aa040c06e8ad2820700140de814881ff00140018a3b01620bec31480fb15a6375400e85470626281a07dc00500063ce2058c00f14460c64569400385f60014001810503aa003c5118ad3061a0c8c05880fb01fe294c503804d058e125432586290205041682782d9009a00f2001c2fb000a0414569800f0d5e1dec1ce861509ee000c000410d8c1e00f2082c005020302f41908a0681ff0bec00280fb178a01347a7904f007903ee17d82d305b20aac0ea8a53061a288a06ec00505723ce2058c693007102be34f8038811b01b40b680a280d716640a585d11865018e05f8502808309bc0b6805e806b018c3b140338e2a1b5c1238832801f2b54007803300521ab41f78e8704c9003e0198a23158201ac51d808d1592003c2a186b315aa00d41c7804104ca44a4359838f14762b541ba85430ef20c440e480af07a6350476340af856203ec2318ee5099e033c050c14d074a003201ac37515822b2451186810392294c5d38b8910aa0f4c5e08b29034e37dc01a83fd08bd023656a802904ca023426e8f00811b18b4894807f83ca1d8a035c06b00a62b52035c03301ba01ac15582ad011a01fc0ae408d8a6e1d8203fc3350c7901ae564803301ba288c03f8a53060a0234050806b04162b52035c39f0066023405085371266099426d81a900d5028629b833512650236019808d01423c02053c0cb1efe140c1f58bc481430cd400e81870196206c7bf408d953a288c03f8a53060a2b240f5803301ba2adc0208a07034a037c046801d0a8613740ae80a10986134c2678bc5014e0e34172886317c2216c02a86250c09029e4dc835b06ba09fc122814b00190286359801d09ba150c7bb8c3508c20fac03981df067e12f45e28295027e07647c6408d940e2a74529808d156d01fe019832915aa09d40144033814228ec03f8a0701ba2adc53d8033153a288c0d28ad5014e04d4564868705820a44555801d09ba326c13240a795aa028451d80530066028451d8a23184601fc5038a7b15921edc14840a1944629ec03f8a07006e037455b831701422a3405981a5028a04ba050c26515aa028431582b9144629ec03f8a07006e00cc54e80a7112e025c3778239142e24c41e984330d0e0dfc56440a790ae02843158a2300fe281c18b82b9006629ec3778239142e) (q (ReplayFast.packedGroup 6 0x257c0118ad5156a0a1c0298543003a2a2c043802511a622b4276878b07a60672029c02320fe2ad401d895f140a1ab44998c0d1fb228e40e5801d15160094334403b80462b5401d854f07be1e3455480010192183c029403b80460ba408540258af6070c06a4023804a008c0d98ab5000a02cc50280c10a6e150c14e8a9b01aa2a2c01d8a510cd22f6451c40c1804a34c2059ceb10045025e002862d0e4219c43378417031a0a34100403b83662ad400281cd000d00963598023836629e401d8a9b000a0a743dd80970166008c0608abf004a2b1c8aa91bd0cfe1dec16288bf1a1a0cdc43286ff19be44e2012c0b3004a0992059ca21012e06cc53c803b1536001414e80b3158e455434388bb1652031c2668ef5032e1bfc49f40c780761eec53c8a210d0e46f471d8c7b14a102ce0d987170cae074c0cb4097836629e401d8a9b000a0a743dd867b0d6a1a6c5108ac7237a097c68681eb0dfe294459e80d3014100ee0f487bb000a096c050402f800a0ea412584790db2122c2d34023805e008c09a8a3880471abc01187e9140a00bc0768a51060e18a40028007012e2a2c0d98ab5037e06ec5a1402f8d5e008c3f48a05012e2a2c0d98005156a001c0178a391cae22cc42c82c506aa2944157836716b5008e00280970366035414e802322aa22dc5c680c10f763a7401d4097800a001c04b8a9b03660a743578b050f761f7c528824d14ce07ec3c88acc812f1abc15940238d5e008a03cc10d000a1e1c003405387de34043ae8062808f0c640e48b9f1e8500b601f8331018e09e2014c3411e01001e1328007142a00a4516831101f22a840e48aa91e021eec388894f0f661e241578d5b04360e9c2588a4520362e9c34d884f15462bcc0e24029814200b43598a6d00522a8c78087bb000e28541a18d5b03f216b40f980d303ce2912016c02915462aa478087bb03662a7c0038a150eca259c58f877913f2291401682af03f20d542d68a8f03ce08540ef402d909a35b2014c0531551001e003807901aa06cc0148aa8800f001c4fc80138d6a2c12003c2571ac6095c0238a2d000e2a8c522830101f22a8412b851d14da19fc016810700f21ad45548e650b1e16445478167034a037404b88db119e21bc4098395072e272476180130225001e12b802d020e03e400386a3008628b47328a45151e059c0d28f11001e2aa441a8096805b2a7c3e0853f005901e60598a7f0416181c4fc86b5008e2aa47328779148a2a3c29f8079153e0a3c0fc85ad123502ce10580b31ac628b2059c0b313f2082c7828aa902f2003c07c8aa1016627e41058d9914da0f8c54784ed115222b44558921041e1e240b481f9004a16b40c340b3816628b40608f0081672aa405984ef116621643c18375001e2d6c1628a4481f303e4105c1790f76003a0fdc62b03ca0a1207ccaa9021a03e413241f9855e0d641b487b083cf2a3c0f5868704bd077e69e8a7e81a70e9c3d984bf1dea034c0c98ccc81f31bbc31581df0e2203e20efc94f0dde06cc315871103bb1ecc12786d483b30c2433e8cf7122224245948af305c20b7c0a480e303e226cc0ebc1270cc9074e039806f0105072e1f78944832f1eec59e81970962406a0e2c1eb163635ac1c68995001d01de2a3833500ed070e07b8efc80bb136c783405980ba01620dbc3a70cea2ffa03bc0f700ed05de039806f070d010e0bb8fd5008504c606583310a8a00fc2e18f8b026106863bc87c11a6201d2011c6290e121eec38b8221004612bc136407b8936017a038cb8104223834006406b82963d8c1ae808d071500260a58071186601ac0f2863f000a06843e18009049201ec135804d09ba15e43b1862d0d9a00e43a941a1829601c4619863f000a07947b1806b074a064426e800f014613dc05f878300e901c600481e509ba06540c98a1b03623ba2004c4dd00e200240ca81a08363052c1ae8f6308de023402f41a980da0de20d3cd890286196a03cc079153d067650b8acc831706c442e41879546310c536417f86e61d5a0bcc783155105ae0978114819b43a4082404f819a013c17a4151809e03340a8415d819a013c7cc4019819a013c00c4155809e30ea0a4c0cd009e3b3a054c0cd009e02a20a2c0cd009e1baa0a1c04f15d104fe066804f1d5d04e606687c4826703340278ae6825f013c06687f6824f033402783c08247033402787f080c3033402780608243013c3f94119809e1fba08bc04f0fd9045602787ea821f013c597410d8f06003a082ca2114a22b1c53c91bd1ab9040e35b845881ff30fc54540fb8f0605e207cc7b30f6242bc0f9402f8d5e1fa40a1833303aa0b440178154819b03344cb87871355033600289af0f0626aa058c50d151d028615789ad0f2a2aa204cc7870cb62a8a03dc06f00e20eb409f4025804a0cdc384402583661a8c390862d06d619bc1fe867103c201ec0128005013227e43c38a04813302843c38099060e2912050ca9b053a294406f83071bd102663c38f55151e059c5228de703f500960f986568027013c00980250ff1013e4f28783009d025e17e860a81231efc1a28d5b0e3a096203fc14100bd015619480f8809f1e1c0bf4027911a17fa007c183004e14fc407800e805b1ad43bc4027830642dc780800f004e2adc01684dd0a0202940278a69232a11bc05f8a07034a01fc51d80cd00aa) (ReplayFast.packedGroup 6 0x9424e8109027e04bc728409f8572001c553802d0ed6242c5da820f0dbe02747808e05013e2a3c0f98cc0813f38140038aa700522a7c016876b12162ed4107842506ea2ea412e8bed057e244c42d890911563c0466085ad0bfa143423f89d6813b3c0470289ad00e6092c1d48ae30db206d4239408f8caa10942d681f3030e2a3a03ac007154e00a454f83150ed6242c5f686df17ae2a941ba807514b62aac4ad8aa3004603140088a4508ca2e9c01a801f04ba0e341ca8121022e330409989010b5a07cc2628a8f08061c2c2554087823e1b640a085c080ff365c4fc4077800e2a9c0168768805f096c3d681f3049600bc23c8b8280c731e4800824b03e501560168062804701dc2d68023151e001c5538aa9005a1dac48488ab163a0b6c03b85ad00462a3c0038aa700fe28b402a8aa906ea01d452d83a7056200b417c80f703fa285465a8e7115410156003802915522a9c016876b1226216c48488ab12162ed45c68a9f12b629fc06a80b512f601542878e8d041e0e8423480e504ba203408a407f80ea296c1d382b1000e2a9c014807700462aa4016876b121222ac54785ad153e01fc06a850f17e6035c0ad89f880ff01fc552862d030901fe3c28aa880ef01dc38b900080af13bc02b84f10902307c08a403d978a0fc432882cd007900a60148aa880e3092c31585ee80cf435c1d74053852e01460ca84bf001900de125824901e60034236807e8063124c018402d8142021c17d8007154e019c0168aa103aa0c241908a4513f200dc35581aa805b001c553808f000e2a9c0288087005a019c17d8007154e0d7c53686890ece2444594805302ad019e0038067154d00b60038aa7005a019e18f8a14805b001c5538051010e019c55081d5000e2a9c0168a7f01aa0bec1558601014a0c844fc803701fa19ec04e4067810e0bec0038aa70c62019c344867d14da2a8c04f8a45055601c40329019202207f47be81911f3a45c400682d31e921dc41c4409f800e0c245534067800e2a9c04382fb0ece2424455830906421e2452289f914b60aac78083a71a52051c17985ad163a2a3a016c007154e00b4028c309148900b604382ab000e2a9c0168a6d05f60b4455081f50d1224443c28b29154a085c551832113f2032c7bf8b2d01ee09bc0dd805107a6411c2828a8f1e9a101c32f80671e0100b60438007154e00b4047c32113f100b62a2802d0261021e0038aa7062a28b203ec0e1028501de52d80758f122aa2038c007154e1a2c33e8a15042e2a8a014c0291359018e003876b154d01562c983151a0a1dac2418b6c80a70ab43cf83a7064a1dc41788cfb046207846c58ac9000a2a8a022c2671ab60a4a021ca15000a288a01dc1170f0e256a00fc9150fb624245798397003e0f1a014cf011c0a1efc3888028806f02f482740358612242c5f682bf122a1f6c4848af30fca0dbc6e8811901163bda00ec01d0db1009604582e08047382c0f940139516035459040018046060c01180130002009401b8a79006a14b411d8074806f009400985430d66068201ac02514a200045638013140a2a6c64a80250026008c35a81a10a7e042a012c00100462b5413290f91dd60e14004813d1f1a078c2e0824901361b640a6801d88e20032000c001004a2882000c0130002027c021801c804b008c56a802514a20bb451c8001157e004c502808f156a094c53382b104ca3bac26e8b148067049c453402585b60076047869b0026008c0d0852d0215004e009801d006a00cc26e8c63071e151c359856f00c50076012801d006e1acc03e40379442294456381eb00462b540008abf14722bac35981b914f1009634d801d94a20ad419a8a390002151c17d80230536288455f8ad50f1a2aa426e801d158e062c58d401d8a8e008c56a8edf14ce1e3455480c904ca081c2e0801104010006011818305d600040118ad5003a042c012803309ba00d41588851211900d60118dec8067008c78040258046000400e810b140a1a9c83f8ab5004a2a2c2a98c0d147219a401a80d4803b1a9c00e8a51071e014a00ec0230d4e00cc00e8a21160a060a019c02300ee060a00ec20905b61a9c0008025003a2b1c314817706e10076182820900462b541cc82db0002009432a8105019a1bfc31586ef235a08e2000c001026a007410f8a05147218a43538b87156a00cc01a852d0342046c038403580462b5401d8a8a8067008c3538b87003a2814000813514722ad407780331516035433440338002007410f86a70c5214b401a81a0803b0004012801d00463c043538629026a01145c384e101e231ac096828a8003007451086a7170e009453c802315aa2b1c34380370a761f9c77f8a39065e2944693878d159a2aa431586ef089a000406480f10066003201bca050d4e2e1c0128287016600dc1738000806f009453c801d14422b1c343802315aa00dc26d878f14ce087484640378d4e2e1c55a802301de0074510831d004a29e401b8a8b01aa332c33488d314720aac02a8329046500763538b87156a008c0948a05010e02cc1968bb31516007406a80ef199619a44698a39115a0982059c023034214b400e8f94810f008c3538b87025204d407681a10a5a098c0de8f94804b008c0c180250a6e1ab426d849904c9009601280538046060a012c39b004900ee0de890d055d0096356823f0076)))) (q (q (ReplayFast.packedGroup 6 0xbec45d82f71c922ca40f086d50dfe198a015c00100da02bc1fe91bd0206117405181250aa900a612583a30c4d009e0008ad1140a0c8454d8973000a001c0138ab5050e0a743b58bf31212244c48a85830afe22ac42d87db041a143c6b7801b0c06036c1fe8029158e310c205803509923194451812f027207b412087f480531c5c19d4027800a0244050400180f20002012c1510265008e23983c90916141200fc1710715003e0078ad2800f2aa47808e050e22009c0118aa3135a007c51682ad1e0238140168007154e00a454f802502ea2bec1d58a8f19821dac2d685a51212244c5f98bc515e622ac42d89f908ee310c28685fd0056103452284c9016e00ca013c023154626b400f8a2d1c0a00a40038aa70af603543cb805501ee242c68488dd00d22a8463e8f8e804b26b400f8a2d1e0238140148a9f000e2a9c0128a7f004e27441d487b90b5a020c5f9802f00fd009e4d6801f145a381403480f7139a34247808073004e16b40f98a8f00522a7c0038aa717e627e40118aa3154219f403b891310b6242445580f7003e28b44d682ad0bfe06640c385450b862754053805903b606ba01ac1171871009e24e8007154e008c551801f145a38144d68d09154219f403b890915e60ab478087850f0600b44ad9001201e29141c682e103b2035c5478527014612d41a58357010d009601380250019009e0148a9f005a001c553876b1226216c4858bb5171a32cc4d6801f145a0ab47808e0512b60ea403887b9154216b41bb8e3900963c2c5f98085023100960038aa700522a7c016876b12162e34276891310b624244558bb51966008c5518f01135a12740128a8f004e291480085ad0bfa310c1f08937002a0ddc152402780522a7c0168007154e1dac489885b08d2242457989111652008c551801f145a1e147028783016e0184480870d03a2285401a875d004e2a843778942804f04bc451813300522a7c0168007154e1dac489885b12162ed45c68b2106ee38e401381a3007500d60118aa3003e28b470289ad000e2a9c4ad8d09154219f402581a6804b00b40038aa70ed62424579890b171a007c5168f011c0a26b42f39001201e29141c682e1043e035c6848527154210545908a6c804700d410f8049000e2a9c7808023148a00a40128a7f1776242c5c680d51c0a1c844d680d1001a13b41e9862d189629b45908aa10d263a1a024c007154e3c040118a4500522a7c0128a7f1776244c42d89091156242c5c680d51c0a1c8431689ad15f60eac66085ad0bfa02c41fe82a11c2229b201ace05135a007c0a78a2c804b3814316801f145a26b407b89cc803f3c0470289ad005a001c5538029153e256c1ba876b1752242c48481bb17da22ac15f80a5004a15ec06a858b0b22163c07b801f093a027c0248023148a00d41c68cc10b5a023c08c8809009e2bec5478ec5194e02e2027c62d001a020c12580111f3e1414739860c8093007c014802501aa15ec1ba802d000e2a9c54f876b12162fb415f80a51226216c48488ab12222ca4551804916ce013c54784a30952180c0d2805d13f101260038aa70d0619f453680491541013e551801f0052009406a857b06ea00b40038aa70ed6242c5f682bf014a2424455891116522d9c04c8a8f080a29b4295819a803f3c0470287111c0a001c553802d0ed624543ed890911560dd415c8f01135a013c03a808b079a40ac1c6827b025e007c0be8a450a1e0ac48008a8f19c2018c04e814d04e605041c5408b92b600a454f80250b1e1644027808f0232202403a858b06ea00b40038aa70ed6242c5f682bf122a1f6c48488ab15e63c044d6819f034a04bc05c827701b23b140458a8f05c607cc060408f8052009406a80f70af60dd40168007154e2a7c3b5890b17da0afc05289150fb624244558ba9135a073c6328aa1034a01244fc805d151e0b5c0c3407580522a7c012858f0b22162c06a857b06ea00b40038aa70ed6242c5f682bf014a24543ed890911562ea44ad8805022a31940d289f9017201747628a8e809f00a454f80250b1e16440038aa7005a1dac48a87db12122bcc1ba8ba91e0226b44ad85ad0bee40041e6902b18ca29146ce839702d500960038aa7005a1dac4848af312222ca44858bb506ea0ae478087851c0a26b43c1820f0dbe027c04e802514da02cc05a89d1009e16b48008a45003e01d45519053018a0e3425a894d03c20ada03ac683016e048c03088c912021724386893e809f027c15c8007154e00a454f802d0ed6242c5da820f0dbe02740128a6d01660dd45d4825d17da0afc489885b121222ac5798f010f0a26b43c1895b1cba3c2c027814500ea023c05b80c1a002291205ac09f0572001c5538029153e00b43b5890b176a083c36f809d004a29b4059837517da0afc489885b121222ac5c68f010f0a26b43c18afb151e02d42d68e5d1e1617f42868c43054201d205acf01135a2bec54783ab02ea2424579891116521e147028783005a001c553900120a6291455180b70d0601840bd893e8167001c553802d00522a7c3b5891310b63c044d6849d098a00342fe8afb0b662a3a04fcf010e223812012c375005a001c5538029153e2ea43b5890b176a083c12e86df17da0afc48a87db12122bcc5c682b91e0226b44ad809d013e0e341d383ab205605fc1e28dd1148a27440cf8d9d129a) (q (ReplayFast.packedGroup 6 0x6b48b2400f8002000c004862b0daa028436b824b1e02003c1d5800d096a12741a9838d000e1e1c54d800b200229442328ad112e6192c33d8851209a03dc563829f0ece44b4485890914422bcc358814914f246f47ae400f80063c043dc800b80060284004862b0dae1b5425b83c900160ab4328864b0d5624c2005c00100063c0405080090c561b5c12581f304621b5425b808307560f2404a899b0b5a001c3c3803715a20d741b2800b14720e0c5e287070ca2122c0ea82cd059200f406a8bf303ba2814354861a80170004003878715a20c545808ba880131bbc00086f10b82000c0038787157e1b7c56880a11e02002416d82b1074e40041a287b313361d040078ac7002200a46708027190e0cac48482f31156035c005401180020ac45688515178a2ffc63c806302c2092c1698203064e06da007c00100063c04050900105620b6c003878715a218b470681810a2e14540568bc50b4900260008003000e1e1c56880a11e02294400480910c5a266c184800f14422dd434f89791a5a0ff40fb81e10006001c3c38f0115e622ac16f801b071a2a6c8219052801f000400180070f0e028478086f1157e1b7c56882090d1614d428a80e712160ab45e28cd511ba0a7c31a815f0d3a025a004c003000e1e1c5288abf158e00240008003000e1e1c568867d1dd61af41848cf7072a0e5c48488ab001e2dec47384a703ad003e00180a11e020e34048899b000e1e1c0f082dd001e002e5ef8a9a8013000400180070f0e2b44563867d14a217040a986df12e602847808009061233dc002890b1222242448a81f103de23745948af311561f6c31b863505c2070406b800b07520eac006849d00222a6c07180e1004900460a98973043e07940258141014605740618a8a8017000c0508f010122002c007c0450f721d1414c81f28017001c3c38a9b053a24dc4b98a9b16ce043a004c0010006001c3c38a5115a20784002c30915e9000e0028ded013600146f681e5001200741ae8361049201b416a800b00060042005c06d032a06442bc8eb30145000e0028ded03ca00741b0824900da0b54718899b1f1a15ec1ae822f0f06003c0018a8d1582002c3b38d071216244c1f183e5171a2ed442d84ef06ee02940518191001a1274238908b002900760008009000a37b400e8381178a11bc0d4804d1c62124407587c30c5a0d3a00ec0051bda002400e81b50066079400f813b022200ac0a6800d032a064c035402b822204ec03680050f06003c0f280fb0056017c0b680a301ae064c006824b06c60e3446a402b800203ec088806d000a1e0c51d800f03ca156c1248f6304d609bc13986d7071a370c5fc862d0c5600e45648ac1225a002c021913b046a08dc052833d023a028a00fc06d000a00743c18a3b1bda0024019800f06ca079400f804d000600ac1248f631582029436c838d0016028c238876901ae418c484800d15e605341b780fa8067001400e8783001e3ce4002801d0f06003c0048ded0ab60e045e2846f063e0c8418481a90086281c5298e31092245ec01d401d800200146f681e515a2007419083150612281451c8a51006a01b41c8401d8002001456880091bda079400e8bc508de36440d48a8b00da15ec2bc80111966064c151401d801200146f681e5006605340368035014605b4067869106920e9400e4035800a37b4004814d01ea00340088110806700240028ded03ca0a6c528801700022b440028ded03ca01b4051802d81ae235200bc001036a28e45688365014a05b402080cf1662017c34883490cf609ac36b862d0c56248c8cb8ac703fe09f2004c001000a37b40f2801708de11c436686d10d8a0d8c1b090af04a2014c1b28bc5001a00241d285d700da15cc2bd80a3014a00ac3c18a391d362a2a015c005001e000c51d8ac100162cc200bc01700da15e200bc001000a37b40f28017097e01b40d4857b1c623e34029836306ba092c1878205012a028c052802b0f062a346e781011965005e1248f6306c20a5c13986db0eba01442bc4011800200146f681e5005a170404d8017001a092c0088a4300720a243a987550c2e1f0a016cded02e2059418d8017001900ae0008a8b15a20294659802b017a0c84502402b80022b4451c83031c6600b4528401780023c040368ded15aa425c5688973093a1c4c2268471002e04440158abf0af22a6c2bd89a1144216b42e68ab50ece242c484891311ba2e34455885b0a1e17f406b803302b2469c41281530dbe2a2c6498c450552071c01a403380022b443af80a3014a13bc0238a8b00d228e2015c00115a22b5484b8ded1e02005c03684710af2173425885ad1536113455f8111005a2944024875f0c5a2b1c0198c87121222ac2878ca701ae281405180bf185200aa024cad5212e3c046f6811101d607947808ad5212e04440ac8171005a01cc03684710af237b45e889b8805b3c046f6802d03c600a4006847100da026c02485cd0af101260008ded1e0200b40f18029001a026c088801715362b4410b8ac7089a2afc83f8033190e46f448484cf1156143c06b803b80023c040368ded056202bc05187c302de17043a8403380022b4454d907f0a1a00be6558c86805b000410b8ac705622b4403783a50012052c2b6835d1ec616b42e88193061e01b40d8808d15363ba42e0805f092a124401589570a1a) (ReplayFast.packedGroup 5 0x2b1c00791550042102c5288ca7140a005c510803f189d005e18680a880270004568800700360ff40f2847d0cde0adc0098a5105e602040da832714421a741658a0500b6035466c401385b6329c1008a05044e1a941148a79025602fc00940118002000c003878715a2002c55f80090ece321c00881f513422b1c17d8a7900ca03a200ac47d06c61b641d5837c801b000400285ad0006001c3c3800b157e002456880a11e0204dc00a875d0c5a0224563867d001a179c0f985d504961b64232802301aa1d9c414855c801b000400180070f0e2b440058abf0142002400a862d158e001454d800d0b5a00bc28740158dae00dc36a400d800a063c00180a11e0200340488082801b00040448003014205040f280d7000e1e1c54d8005031e16b40058abf00122b447808073093a12dc25885d9018a1b64563835706a2321c48488ab22aa003c528800d05f60c0c1698a38801f0bcc17c82030102088c3aa400d800202844cd80070f0e2b4448488ab0036102c0108af301ae25cc65381550152043c5028a2111ce439c74282831472006414f40058002000c003878700162afc0048ad101423c048008a51002a18b43dc87b1158e0e341d483ab0cfa00341848cf712122bcc455800506ae1b6425a800f003a2a6a002c0010006001c3c38f010142400452880150f720e34568830900162afc3168ac70cfa33dc4848af305c2035c4858bed171a00140f883a90756003424e875f0eba00244b980a3014a007c51c801706c209243698025153644e407180bf025e015c14f4025814a1e1c2938521082a12bc0b18a8b018613dc27c807a803f00040528003000e1e1c78080a12002294400a87b9071a2b44184800b157e18b4563867d19ee242457982e101ae242c5c683a90756003405e8069140a0a7c06f8fe302c62a6c0558afe802b000c78080150f710076003878712e63c0416f82e103de07c4071807d00361efc57f40158002000c00486d501421b5c1258f01075600342368067000e1e1c8008a5115a20c2425a849d06a60e3401b846500162afc4b9800f15360044485890915e60b7c1708b2303c2035c0718a05056e02ec56380a3016e05240f7807d01ee200c1ee829e8023000400387870ed62b42007c21f0021002e00080090006001c3c38ad101423c0431586d70daa092c005900114a20c24007821f15f61ee4006838d096a00460168526801f000c780800b0f72000400180090c561b5405086d70496002c0038787001e0d241c6848900ce07941e484b507a62b44780900114a20c2401b8851209a03dc0498ac7053e4424896876b1a0a2884485857b01aa1ac45c681731ec2))) (q (ReplayFast.packedGroup 2 0xbcc16580ce80230004003878715362b4405081e50a1e329c06b8a050146029405f80bd01aa28e418180fe801f00040018f0101420024002800d03ca0054003878708fa07cc54d8ad10462266c2d6800b157e25cc36984b7079211cc0418095091600c41d581890b4a00444858909171a22ac00d83fd0026) (q (ReplayFast.packedGroup 1 0x142d68003000e1e1c0058abf00122b440508f0103ca11f411881f31536003c06286d5158e1d7433e8c87121222ac287801101ae294405183a717fe) (ReplayFast.packedGroup 0 0x26500063c043888001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h81 h97 h120 h122 h123 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z945 u81 81),Z4027,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1749,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3632,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),Z4115,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),Z2651⟩,⟨⟨Z524,Z3824,Z524,Z524⟩,Z1378,(R Z2166 u122 122),Z2817⟩,⟨⟨(R u7 Z706 7),Z3944,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1512,Z2332,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,(R Z4046 u126 126),Z981,Z981⟩,(R Z1796 u97 97),Z2484⟩,⟨⟨(R u65 Z412 65),Z3683,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1186 u56 56),Z4133,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u7 Z1967 7),Z2681⟩,⟨⟨Z563,Z3876,Z563,Z563⟩,(R u32 Z1394 32),(R Z2219 u123 123),Z2843⟩,⟨⟨(R u32 Z751 32),Z3968,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1560,Z2362,(R u61 Z3225 61)⟩⟩,⟨⟨⟨Z188,Z3512,Z188,Z188⟩,⟨Z1005,Z4066,Z1005,Z1005⟩,Z1830,Z2573⟩,⟨⟨Z453,Z3733,Z453,Z453⟩,⟨(R (R Z1293 u25 25) u58 58),Z4152,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2005,Z2703⟩,⟨⟨Z612,Z3906,Z612,Z612⟩,(R Z1427 u96 96),Z2262,(R u120 Z2896 120)⟩,⟨⟨Z850,Z3987,Z850,Z850⟩,(R u32 Z1601 32),Z2395,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3577,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4084,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1850,(R Z2619 u59 59)⟩,⟨⟨Z490,Z3780,Z490,Z490⟩,(R (R Z1345 u25 25) u59 59),(R u121 Z2102 121),Z2758⟩,⟨⟨(R u70 Z664 70),Z3924,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),Z2304,(R u121 Z2944 121)⟩,⟨⟨Z898,Z4006,Z898,Z898⟩,Z1705,Z2421,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z4032,Z951,Z951⟩,Z1757,Z2464⟩,⟨⟨Z368,Z3641,Z368,Z368⟩,⟨(R u71 Z1144 71),Z4120,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),Z2661⟩,⟨⟨Z528,Z3858,Z528,Z528⟩,(R u32 Z1382 32),Z2170,Z2824⟩,⟨⟨(R u71 Z721 71),Z3950,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1531 u96 96) u126 126),Z2340,(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3479,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z987,Z4051,Z987,Z987⟩,Z1803,(R u121 Z2516 121)⟩,⟨⟨Z425,Z3707,Z425,Z425⟩,⟨(R Z1210 u96 96),(R Z4138 u126 126),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1978 7),(R u120 Z2685 120)⟩,⟨⟨Z572,Z3883,Z572,Z572⟩,Z1405,Z2250,Z2847⟩,⟨⟨Z769,Z3974,Z769,Z769⟩,Z1575,(R Z2380 u126 126),Z3245⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3545,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,Z4070,Z1039,Z1039⟩,Z1834,Z2586⟩,⟨⟨Z460,Z3754,Z460,Z460⟩,⟨Z1306,Z4157,Z1306,Z1306⟩,(R Z2034 u56 56),Z2733⟩,⟨⟨Z619,Z3910,Z619,Z619⟩,Z1456,Z2266,(R u120 Z2902 120)⟩,⟨⟨Z860,Z3994,Z860,Z860⟩,(R (R u32 Z1611 32) u64 64),Z2408,Z3319⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3602,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4089,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1876 u5 5),Z2626⟩,⟨⟨Z501,Z3786,Z501,Z501⟩,Z1353,Z2117,Z2771⟩,⟨⟨(R u70 Z673 70),Z3928,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1483 32),Z2311,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z905,Z4013,Z905,Z905⟩,Z1716,Z2427,Z3359⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z958,Z4037,Z958,Z958⟩,Z1769,Z2469⟩,⟨⟨(R u65 Z396 65),Z3652,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4124,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1946 70),(R Z2673 u56 56)⟩,⟨⟨(R Z551 u44 44),Z3862,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1386 32),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z729 71),Z3958,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1537 32),Z2345,(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3498,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z993,Z4056,Z993,Z993⟩,(R Z1821 u44 44),Z2541⟩,⟨⟨Z434,Z3713,Z434,Z434⟩,⟨(R u121 Z1255 121),Z4142,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1993 71),Z2689⟩,⟨⟨Z577,Z3898,Z577,Z577⟩,Z1415,Z2254,(R u120 Z2886 120)⟩,⟨⟨(R Z789 u96 96),Z3978,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1581 u96 96),Z2385,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3564,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,(R Z4075 u126 126),Z1057,Z1057⟩,Z1840,(R Z2592 u122 122)⟩,⟨⟨Z469,Z3759,Z469,Z469⟩,⟨(R Z1317 u122 122),(R Z4165 u126 126),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u120 Z2045 120),Z2742⟩,⟨⟨(R Z628 u69 69),Z3916,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2270,(R u120 Z2906 120)⟩,⟨⟨Z882,Z3998,Z882,Z882⟩,(R (R Z1661 u41 41) u49 49),Z2412,Z3328⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3615,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4106,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1892,(R Z2642 u123 123)⟩,⟨⟨Z507,Z3792,Z507,Z507⟩,(R Z1370 u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z679 70),Z3934,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1492 32),(R Z2323 u125 125),Z3095⟩,⟨⟨Z916,Z4017,Z916,Z916⟩,Z1736,Z2433,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3436,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z975,Z4041,Z975,Z975⟩,Z1780,Z2477⟩,⟨⟨(R u65 Z405 65),Z3660,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z4129,Z1158,Z1158⟩,(R u70 Z1951 70),Z2677⟩,⟨⟨Z559,Z3868,Z559,Z559⟩,Z1390,Z2209,(R u120 Z2838 120)⟩,⟨⟨Z739,Z3962,Z739,Z739⟩,(R u32 Z1541 32),Z2356,(R u61 Z3167 61)⟩⟩,⟨⟨⟨Z162,Z3506,Z162,Z162⟩,⟨Z1001,(R Z4061 u126 126),Z1001,Z1001⟩,Z1826,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z443,Z3719,Z443,Z443⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,(R u71 Z2000 71),Z2693⟩,⟨⟨(R Z602 u5 5),Z3902,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1422 u96 96),Z2258,(R u120 Z2891 120)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3983,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1585 u96 96),Z2390,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3570,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),Z4080,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1846,Z2613⟩,⟨⟨Z477,Z3764,Z477,Z477⟩,(R Z1321 u122 122),Z2059,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3920,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,Z2275,(R u120 Z2910 120)⟩,⟨⟨(R Z892 u81 81),Z4002,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1698,Z2416,Z3337⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3620,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1116 7),(R Z4111 u126 126),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1915 6),(R Z2646 u123 123)⟩,⟨⟨Z516,Z3816,Z516,Z516⟩,(R Z1374 u123 123),Z2158,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z694 7),Z3938,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1497 32),(R Z2328 u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z929,Z4023,Z929,Z929⟩,(R Z1744 u97 97),Z2444,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3410,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z947 u81 81),Z4029,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1751,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3633,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z4116,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),Z2655⟩,⟨⟨Z525,Z3825,Z525,Z525⟩,Z1379,(R Z2167 u122 122),Z2818⟩,⟨⟨(R u71 Z714 71),Z3946,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1513,Z2333,(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨Z88,Z3470,Z88,Z88⟩,⟨Z982,Z4047,Z982,Z982⟩,(R Z1798 u97 97),Z2485⟩,⟨⟨Z417,Z3689,Z417,Z417⟩,⟨(R u120 Z1193 120),Z4134,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1968 7),Z2682⟩,⟨⟨Z564,Z3878,Z564,Z564⟩,Z1395,(R Z2220 u123 123),Z2844⟩,⟨⟨(R u32 Z755 32),Z3969,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1571,Z2366,(R u61 Z3226 61)⟩⟩,⟨⟨⟨Z189,Z3514,Z189,Z189⟩,⟨(R Z1028 u5 5),Z4067,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1831,Z2577⟩,⟨⟨Z454,Z3743,Z454,Z454⟩,⟨(R Z1295 u58 58),Z4153,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2011,Z2727⟩,⟨⟨Z613,Z3907,Z613,Z613⟩,Z1428,Z2263,(R u120 Z2897 120)⟩,⟨⟨Z854,Z3988,Z854,Z854⟩,(R u32 Z1608 32),Z2399,(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3578,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4085,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1851,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z493,Z3782,Z493,Z493⟩,(R (R Z1346 u25 25) u59 59),(R u121 Z2106 121),Z2759⟩,⟨⟨(R u70 Z667 70),Z3925,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),Z2306,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z900,Z4010,Z900,Z900⟩,Z1707,Z2422,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,Z4033,Z952,Z952⟩,Z1760,Z2466⟩,⟨⟨(R u1 Z370 1),Z3642,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),(R Z4121 u126 126),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),Z2662⟩,⟨⟨Z529,Z3859,Z529,Z529⟩,Z1383,Z2188,(R Z2828 u56 56)⟩,⟨⟨(R u71 Z723 71),Z3951,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1533 u96 96) u126 126),Z2341,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3486,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,Z4053,Z989,Z989⟩,Z1811,(R u121 Z2519 121)⟩,⟨⟨Z428,Z3708,Z428,Z428⟩,⟨(R u121 Z1246 121),Z4139,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1979,(R u120 Z2686 120)⟩,⟨⟨Z574,Z3895,Z574,Z574⟩,Z1409,Z2251,Z2849⟩,⟨⟨Z772,(R Z3975 u126 126),Z772,Z772⟩,Z1576,(R Z2381 u126 126),Z3246⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3546,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4071,Z1045,Z1045⟩,Z1836,(R Z2588 u122 122)⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,⟨Z1307,Z4159,Z1307,Z1307⟩,(R Z2035 u56 56),Z2736⟩,⟨⟨Z622,Z3911,Z622,Z622⟩,Z1457,Z2267,(R u120 Z2903 120)⟩,⟨⟨Z863,Z3995,Z863,Z863⟩,(R (R u32 Z1612 32) u64 64),Z2409,Z3320⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3610,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4102,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,Z2632⟩,⟨⟨Z503,Z3787,Z503,Z503⟩,Z1354,Z2135,(R Z2776 u56 56)⟩,⟨⟨(R u70 Z674 70),Z3929,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1485 32),Z2313,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z907,Z4014,Z907,Z907⟩,Z1730,Z2429,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z963,Z4038,Z963,Z963⟩,Z1772,Z2472⟩,⟨⟨(R u65 Z399 65),Z3653,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z4125,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1947 70),(R u120 Z2674 120)⟩,⟨⟨(R Z552 u44 44),Z3863,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1387 32),(R (R Z2195 u44 44) u59 59),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z730 71),Z3959,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1538 32),Z2346,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z4057,Z998,Z998⟩,(R Z1823 u44 44),Z2560⟩,⟨⟨Z437,Z3715,Z437,Z437⟩,⟨(R u121 Z1258 121),Z4144,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1994 71),(R u120 Z2690 120)⟩,⟨⟨Z578,Z3899,Z578,Z578⟩,Z1416,Z2255,(R u120 Z2887 120)⟩,⟨⟨(R Z790 u96 96),Z3979,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1582 u96 96),Z2387,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3566,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1060 6),Z4076,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1841,(R Z2593 u122 122)⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,⟨(R Z1318 u122 122),Z4166,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u120 Z2049 120),Z2745⟩,⟨⟨Z633,Z3917,Z633,Z633⟩,Z1465,Z2271,(R u120 Z2907 120)⟩,⟨⟨Z884,Z3999,Z884,Z884⟩,Z1693,Z2413,Z3331⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3616,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4107,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1900 u69 69) u97 97),Z2643⟩,⟨⟨Z510,Z3799,Z510,Z510⟩,(R Z1371 u123 123),(R (R Z2143 u44 44) u58 58),(R u120 Z2783 120)⟩,⟨⟨Z682,(R Z3935 u126 126),Z682,Z682⟩,(R u32 Z1493 32),(R Z2325 u125 125),Z3096⟩,⟨⟨Z919,Z4018,Z919,Z919⟩,(R Z1741 u97 97),Z2435,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z976,Z4042,Z976,Z976⟩,Z1789,Z2480⟩,⟨⟨(R u65 Z408 65),Z3661,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1163,(R Z4130 u126 126),Z1163,Z1163⟩,Z1952,(R u120 Z2678 120)⟩,⟨⟨Z560,Z3873,Z560,Z560⟩,Z1391,Z2211,(R u120 Z2839 120)⟩,⟨⟨(R u32 Z745 32),Z3964,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1543 32),Z2357,Z3178⟩⟩,⟨⟨⟨Z163,Z3508,Z163,Z163⟩,⟨Z1002,Z4062,Z1002,Z1002⟩,Z1827,(R Z2567 u58 58)⟩,⟨⟨Z448,Z3721,Z448,Z448⟩,⟨Z1286,Z4148,Z1286,Z1286⟩,(R u71 Z2002 71),Z2697⟩,⟨⟨(R Z604 u5 5),Z3903,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1423 u96 96),Z2259,(R u120 Z2892 120)⟩,⟨⟨Z845,Z3984,Z845,Z845⟩,(R u32 Z1589 32),Z2392,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3572,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),Z4081,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1847,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z478,Z3775,Z478,Z478⟩,Z1322,(R u121 Z2093 121),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3921,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1476 u125 125),Z2276,(R u120 Z2911 120)⟩,⟨⟨(R Z894 u81 81),Z4003,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1699,Z2418,Z3339⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3623,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1118 7),Z4112,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1918 6),Z2647⟩,⟨⟨Z519,Z3817,Z519,Z519⟩,Z1375,Z2161,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z697 7),Z3940,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,Z2329,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z931,Z4024,Z931,Z931⟩,Z1745,Z2450,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z948 u81 81),(R Z4030 u126 126),(R Z948 u81 81),(R Z948 u81 81)⟩,Z1752,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3635,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4117,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1925 6),Z2656⟩,⟨⟨Z526,Z3830,Z526,Z526⟩,(R u32 Z1380 32),(R Z2168 u122 122),Z2819⟩,⟨⟨(R u71 Z717 71),Z3948,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1529 u96 96) u126 126),Z2335,(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3471,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,Z4048,Z983,Z983⟩,Z1799,Z2486⟩,⟨⟨Z421,Z3690,Z421,Z421⟩,⟨(R u120 Z1196 120),Z4135,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1976 7),Z2683⟩,⟨⟨Z568,Z3880,Z568,Z568⟩,Z1403,(R Z2221 u123 123),Z2845⟩,⟨⟨(R u32 Z758 32),Z3970,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1572,Z2368,Z3231⟩⟩,⟨⟨⟨Z190,Z3515,Z190,Z190⟩,⟨Z1032,Z4068,Z1032,Z1032⟩,Z1832,Z2579⟩,⟨⟨Z457,Z3749,Z457,Z457⟩,⟨Z1296,Z4155,Z1296,Z1296⟩,Z2016,Z2729⟩,⟨⟨Z616,Z3908,Z616,Z616⟩,(R Z1449 u25 25),Z2264,(R u120 Z2900 120)⟩,⟨⟨Z856,Z3991,Z856,Z856⟩,(R (R u32 Z1609 32) u64 64),Z2401,Z3317⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3579,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),Z4087,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,Z2623⟩,⟨⟨Z495,Z3783,Z495,Z495⟩,(R Z1347 u59 59),(R u121 Z2109 121),Z2760⟩,⟨⟨(R u70 Z668 70),Z3926,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,Z2307,Z3052⟩,⟨⟨Z902,(R Z4011 u126 126),Z902,Z902⟩,Z1710,Z2424,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,Z4034,Z954,Z954⟩,Z1763,Z2467⟩,⟨⟨(R u1 Z379 1),Z3645,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),Z4122,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1941 70),Z2663⟩,⟨⟨Z532,Z3860,Z532,Z532⟩,Z1384,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z726 71),Z3952,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2342,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z990,Z4054,Z990,Z990⟩,Z1818,(R u121 Z2525 121)⟩,⟨⟨Z431,Z3710,Z431,Z431⟩,⟨(R u121 Z1249 121),Z4140,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1988 71),Z2687⟩,⟨⟨Z575,Z3896,Z575,Z575⟩,Z1410,Z2252,Z2850⟩,⟨⟨Z778,(R Z3976 u126 126),Z778,Z778⟩,Z1578,Z2382,Z3247⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3548,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4072,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1837,(R Z2589 u122 122)⟩,⟨⟨Z466,Z3757,Z466,Z466⟩,⟨Z1312,(R Z4160 u126 126),Z1312,Z1312⟩,(R u120 Z2040 120),Z2738⟩,⟨⟨Z625,Z3912,Z625,Z625⟩,Z1459,Z2268,(R u120 Z2904 120)⟩,⟨⟨Z866,Z3996,Z866,Z866⟩,(R (R u32 Z1613 32) u64 64),Z2410,Z3321⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3613,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4104,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1881,Z2633⟩,⟨⟨Z504,Z3789,Z504,Z504⟩,Z1360,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z676 70),Z3930,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,Z2317,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z911,Z4015,Z911,Z911⟩,Z1731,Z2430,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z967,Z4039,Z967,Z967⟩,Z1777,Z2473⟩,⟨⟨(R u65 Z402 65),Z3656,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1155 71),Z4126,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1949 70),Z2675⟩,⟨⟨(R Z553 u44 44),Z3864,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1388 32),Z2201,(R u120 Z2836 120)⟩,⟨⟨(R u71 Z732 71),Z3960,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1539 32),Z2348,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨Z999,Z4058,Z999,Z999⟩,(R Z1824 u44 44),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z440,Z3716,Z440,Z440⟩,⟨(R u121 Z1261 121),(R Z4145 u126 126),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1997 71),(R u120 Z2691 120)⟩,⟨⟨Z579,Z3900,Z579,Z579⟩,Z1417,Z2256,(R u120 Z2889 120)⟩,⟨⟨(R Z791 u96 96),Z3980,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1583 u96 96),Z2388,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3568,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1067 6),Z4078,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1842,Z2594⟩,⟨⟨Z473,Z3762,Z473,Z473⟩,⟨(R Z1319 u122 122),(R Z4167 u126 126),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u120 Z2051 120),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3918,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,Z2272,(R u120 Z2908 120)⟩,⟨⟨Z886,Z4000,Z886,Z886⟩,Z1695,Z2414,Z3333⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3618,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1105,Z4108,Z1105,Z1105⟩,(R (R Z1901 u69 69) u97 97),(R Z2644 u123 123)⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,(R Z1372 u123 123),Z2154,Z2785⟩,⟨⟨Z686,(R Z3936 u126 126),Z686,Z686⟩,(R u32 Z1494 32),(R Z2326 u125 125),Z3097⟩,⟨⟨Z921,Z4020,Z921,Z921⟩,(R Z1742 u97 97),Z2437,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z977,Z4043,Z977,Z977⟩,(R Z1794 u97 97),Z2482⟩,⟨⟨(R u65 Z409 65),Z3663,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u32 Z1168 32),Z4131,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1958,(R u120 Z2679 120)⟩,⟨⟨Z561,Z3874,Z561,Z561⟩,(R u32 Z1392 32),Z2214,(R u120 Z2840 120)⟩,⟨⟨Z746,Z3965,Z746,Z746⟩,(R u32 Z1544 32),Z2359,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z164,Z3509,Z164,Z164⟩,⟨Z1003,Z4063,Z1003,Z1003⟩,Z1828,Z2570⟩,⟨⟨Z450,Z3722,Z450,Z450⟩,⟨(R (R Z1291 u25 25) u58 58),Z4150,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z2003 71),Z2700⟩,⟨⟨Z609,Z3904,Z609,Z609⟩,(R Z1424 u96 96),Z2260,(R u120 Z2893 120)⟩,⟨⟨Z847,Z3985,Z847,Z847⟩,(R u32 Z1590 32),Z2393,Z3296⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3574,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),Z4082,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1848,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z481,Z3776,Z481,Z481⟩,Z1339,(R u121 Z2096 121),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3922,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1477 u125 125),(R Z2298 u41 41),(R u121 Z2942 121)⟩,⟨⟨(R Z895 u81 81),Z4004,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1701,Z2419,Z3341⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3627,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1120 7),Z4113,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1920 6),Z2649⟩,⟨⟨Z521,Z3818,Z521,Z521⟩,(R u32 Z1376 32),(R Z2164 u122 122),(R Z2804 u126 126)⟩,⟨⟨(R u7 Z703 7),Z3941,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1500,Z2330,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z933,Z4025,Z933,Z933⟩,Z1746,(R (R Z2456 u44 44) u64 64),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z950 u81 81),Z4031,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1754,Z2462⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3639,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4118,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),Z2657⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,(R u32 Z1381 32),(R Z2169 u122 122),Z2823⟩,⟨⟨(R u71 Z720 71),Z3949,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1530 u96 96) u126 126),Z2339,(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3477,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z4049,Z986,Z986⟩,Z1800,Z2487⟩,⟨⟨Z424,Z3696,Z424,Z424⟩,⟨(R u120 Z1202 120),Z4137,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1977 7),(R u120 Z2684 120)⟩,⟨⟨Z569,Z3881,Z569,Z569⟩,Z1404,(R Z2222 u123 123),Z2846⟩,⟨⟨Z761,Z3973,Z761,Z761⟩,Z1573,(R Z2379 u126 126),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3517,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1034,Z4069,Z1034,Z1034⟩,Z1833,Z2583⟩,⟨⟨Z459,Z3752,Z459,Z459⟩,⟨Z1300,(R Z4156 u126 126),Z1300,Z1300⟩,Z2022,Z2732⟩,⟨⟨Z618,Z3909,Z618,Z618⟩,Z1455,Z2265,(R u120 Z2901 120)⟩,⟨⟨Z858,Z3992,Z858,Z858⟩,(R (R u32 Z1610 32) u64 64),Z2406,Z3318⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3591,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),(R Z4088 u126 126),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1858,Z2624⟩,⟨⟨Z496,Z3784,Z496,Z496⟩,Z1349,(R Z2112 u97 97),Z2770⟩,⟨⟨(R u70 Z670 70),Z3927,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1482 32),Z2309,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z903,(R Z4012 u126 126),Z903,Z903⟩,Z1715,Z2425,Z3357⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3424,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z957,Z4036,Z957,Z957⟩,Z1768,Z2468⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3647,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1150 71),Z4123,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1944 70),Z2667⟩,⟨⟨(R Z550 u44 44),Z3861,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1385,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z727 71),Z3956,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1535 32),Z2343,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3495,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z992,Z4055,Z992,Z992⟩,(R Z1820 u44 44),(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z433,Z3712,Z433,Z433⟩,⟨(R u121 Z1252 121),Z4141,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1991 71),Z2688⟩,⟨⟨Z576,Z3897,Z576,Z576⟩,Z1411,Z2253,Z2858⟩,⟨⟨(R Z786 u96 96),Z3977,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1579,Z2383,Z3257⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3563,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4074,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1839,(R Z2591 u122 122)⟩,⟨⟨Z468,Z3758,Z468,Z468⟩,⟨Z1316,Z4161,Z1316,Z1316⟩,(R u120 Z2043 120),Z2739⟩,⟨⟨(R Z627 u69 69),Z3915,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1460,Z2269,(R u120 Z2905 120)⟩,⟨⟨Z868,Z3997,Z868,Z868⟩,(R u1 Z1644 1),Z2411,Z3327⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3614,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4105,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1886,(R Z2641 u123 123)⟩,⟨⟨Z506,Z3791,Z506,Z506⟩,Z1365,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z677 70),Z3933,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2320,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z913,Z4016,Z913,Z913⟩,Z1733,Z2431,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z973,Z4040,Z973,Z973⟩,Z1778,Z2475⟩,⟨⟨(R u65 Z403 65),Z3658,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1156 71),Z4127,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),Z2676⟩,⟨⟨Z557,Z3866,Z557,Z557⟩,Z1389,Z2203,(R u120 Z2837 120)⟩,⟨⟨Z735,Z3961,Z735,Z735⟩,(R u32 Z1540 32),Z2353,(R u61 Z3166 61)⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,⟨Z1000,Z4060,Z1000,Z1000⟩,(R Z1825 u44 44),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z442,Z3718,Z442,Z442⟩,⟨(R Z1263 u81 81),Z4146,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u71 Z1999 71),(R u120 Z2692 120)⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,Z1421,Z2257,(R u120 Z2890 120)⟩,⟨⟨(R u1 Z795 1),Z3982,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1584 u96 96),Z2389,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3569,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1069 6),Z4079,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1843,Z2604⟩,⟨⟨Z474,Z3763,Z474,Z474⟩,(R Z1320 u122 122),(R u120 Z2054 120),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3919,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,Z2274,(R u120 Z2909 120)⟩,⟨⟨Z889,Z4001,Z889,Z889⟩,Z1696,Z2415,Z3335⟩⟩,⟨⟨⟨Z315,Z3619,Z315,Z315⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1905,(R Z2645 u123 123)⟩,⟨⟨Z513,Z3811,Z513,Z513⟩,(R Z1373 u123 123),Z2156,Z2786⟩,⟨⟨(R u7 Z691 7),Z3937,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1496 32),(R Z2327 u125 125),Z3098⟩,⟨⟨Z924,Z4021,Z924,Z924⟩,(R Z1743 u97 97),Z2439,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z4045,Z978,Z978⟩,(R Z1795 u97 97),Z2483⟩,⟨⟨(R u65 Z411 65),Z3670,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u32 Z1174 32),Z4132,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1965 7),(R u120 Z2680 120)⟩,⟨⟨Z562,Z3875,Z562,Z562⟩,(R u32 Z1393 32),(R Z2217 u123 123),(R u120 Z2841 120)⟩,⟨⟨(R u32 Z749 32),Z3966,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1547,Z2360,Z3211⟩⟩,⟨⟨⟨Z187,Z3510,Z187,Z187⟩,⟨Z1004,Z4065,Z1004,Z1004⟩,Z1829,Z2571⟩,⟨⟨Z451,Z3724,Z451,Z451⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4151 u126 126),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u71 Z2004 71),(R u61 Z2702 61)⟩,⟨⟨Z610,Z3905,Z610,Z610⟩,(R Z1426 u96 96),Z2261,(R u120 Z2894 120)⟩,⟨⟨Z849,Z3986,Z849,Z849⟩,(R u32 Z1595 32),Z2394,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3575,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1077 6),Z4083,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1849,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,(R (R Z1344 u25 25) u59 59),(R u121 Z2100 121),Z2753⟩,⟨⟨(R u70 Z661 70),Z3923,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),Z2303,(R u121 Z2943 121)⟩,⟨⟨(R Z896 u81 81),Z4005,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1704,Z2420,Z3351⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3629,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1921 6),Z2650⟩,⟨⟨Z522,Z3823,Z522,Z522⟩,Z1377,Z2165,Z2806⟩,⟨⟨(R u7 Z704 7),Z3942,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1506,Z2331,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z942,Z4026,Z942,Z942⟩,Z1748,(R (R Z2458 u44 44) u64 64),Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
