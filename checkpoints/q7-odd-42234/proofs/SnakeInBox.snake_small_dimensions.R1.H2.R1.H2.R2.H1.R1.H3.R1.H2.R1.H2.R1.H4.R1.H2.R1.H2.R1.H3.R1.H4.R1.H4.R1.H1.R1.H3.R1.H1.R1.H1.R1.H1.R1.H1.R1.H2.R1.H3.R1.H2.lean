import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 1161947396767268868) (lf 3277077) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443753096) (lf 13208364209916567142438)) (node (node (lf 1677910035) (lf 3490133) (lf 1677910035) (lf 1677910035)) (lf 4362543157) (lf 8855378520966094717072) (lf 1941613)) (node (node (lf 2080595991) (lf 12885426181) (lf 2080595991) (lf 2080595991)) (lf 95507501207548606221221916) (lf 122610379350227) (lf 132507057660081)) (node (node (lf 6912532515) (lf 126454038577176) (lf 6912532515) (lf 6912532515)) (lf 1859783) (lf 9371954918371161194702) (lf 1720444884026638398))) (node (node (node (lf 109961364504713) (lf 3408169) (lf 109961364504713) (lf 109961364504713)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 66527500755045)) (node (node (lf 10330428900450345598984) (lf 3490145) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953443865) (lf 121510599237829) (lf 1080994218402152620)) (node (node (lf 53328528793625) (lf 14362001415) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 53332555767885) (lf 1728691)) (node (node (lf 92919941079177) (lf 16107503656) (lf 92919941079177) (lf 92919941079177)) (lf 15369674949) (lf 123710025212113) (lf 141304358969585))) (node (node (node (lf 1695919) (lf 3473719) (lf 1695919) (lf 1695919)) (node (lf 7084346957107568115856) (lf 125359358771296) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7449747535) (lf 132506789404841)) (node (node (lf 7969714099905612644488) (lf 3342701) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116998273120764056) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 8264866511433774596240) (lf 13422362641) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1144019871287689390) (lf 995415378645057692) (lf 141303956299993)) (node (node (lf 8560118005452542083208) (lf 12080611380) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 8302034753247350751392) (lf 3195139))) (node (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 15436054630) (lf 99517816152213) (lf 99517816152213)) (lf 1712209) (lf 9150634525732254580904)) (node (node (lf 6241361941) (lf 3375485) (lf 6241361941) (lf 6241361941)) (lf 855787295844221082) (lf 136903762043033) (lf 9372026984762097385646)) (node (node (lf 88253503491431971867082756) (lf 1966097) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557105825) (lf 123710025195735) (lf 1024091)) (node (node (lf 7315267629) (lf 116561118134336) (lf 7315267629) (lf 7315267629)) (lf 12101532530700077006856) (lf 1603338648727093284) (lf 3326217)))) (node (node (node (node (lf 565253) (lf 3473689) (lf 565253) (lf 565253)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (lf 14698520779) (lf 131407277777123)) (node (node (lf 5838659603) (lf 3424599) (lf 5838659603) (lf 5838659603)) (lf 4362543145) (lf 14698586323) (lf 68726792429645)) (node (node (lf 10805829787) (lf 14630469637) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 121510733373595) (lf 141303419117745)) (node (node (lf 126455515512999) (lf 10201563160) (lf 126455515512999) (lf 126455515512999)) (lf 1613893) (lf 9371954918370892693662) (lf 141304358887615))) (node (node (node (lf 1417361) (lf 3211569) (lf 1417361) (lf 1417361)) (node (lf 11215841098488869093392) (lf 16107880534) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832738507) (lf 66527500754985)) (node (node (lf 101715631349911) (lf 3424613) (lf 101715631349911) (lf 101715631349911)) (lf 106115288703145) (lf 8117540287063797563540) (lf 1957999)) (node (node (lf 53330676293661) (lf 1966087) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 68725987057693) (lf 16712130775)) (node (node (lf 128104984289447) (lf 102266661453876) (lf 128104984289447) (lf 128104984289447)) (lf 125908377247941) (lf 141302345490641) (lf 141304358904001))) (node (node (node (lf 270353) (lf 3178813) (lf 270353) (lf 270353)) (node (lf 12550840499) (lf 136354475212896) (lf 12550840499) (lf 12550840499)) (lf 100949364644900102929465414) (lf 136905372803301)) (node (node (lf 7969822190145161560200) (lf 3342703) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455803985946) (lf 9076770979996205891734) (lf 140203907735727)) (node (node (lf 2617548835) (lf 14362001425) (lf 2617548835) (lf 2617548835)) (lf 1581121) (lf 53332690034767) (lf 136905775325369)) (node (node (lf 58826892337187) (lf 116560715481146) (lf 58826892337187) (lf 58826892337187)) (lf 15503843527) (lf 9445746396616225063072) (lf 3293443))) (node (node (node (lf 46732801187861) (lf 3375433) (lf 46732801187861) (lf 46732801187861)) (node (lf 846777897163571364) (lf 15704490090) (lf 846777897163571364) (lf 846777897163571364)) (lf 12396576851988690042896) (lf 13355938164705535279146)) (node (node (lf 12684861595) (lf 3473789) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 136903762026697) (lf 132507192107217)) (node (node (lf 125906229469349) (lf 1187964) (lf 125906229469349) (lf 125906229469349)) (lf 7121298999747529801888) (lf 123710025162959) (lf 1040443)) (node (node (lf 11879686315) (lf 125357211287616) (lf 11879686315) (lf 11879686315)) (lf 128107668906183) (lf 130307766132901) (lf 3260685)))) (node (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (lf 15772278987) (lf 135805189808295)) (node (node (lf 14362542231) (lf 3342685) (lf 14362542231) (lf 14362542231)) (lf 8120639529) (lf 1794259) (lf 132507057873125)) (node (node (lf 10671579287) (lf 15704342533) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 999920078253867162) (lf 9445818464107209818288)) (node (node (lf 26940786663461) (lf 105564391079976) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 53332690051105) (lf 140204310257855))) (node (node (node (lf 1679533) (lf 3391797) (lf 1679533) (lf 1679533)) (node (lf 132503030849709) (lf 123159932829786) (lf 132503030849709) (lf 132503030849709)) (lf 15906513101) (lf 57731139051561)) (node (node (lf 119307817394325) (lf 3359079) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280873) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 106113677910169) (lf 10201735192) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 123709890978005) (lf 1144050661371723990)) (node (node (lf 128104984289445) (lf 117659824472116) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 123709890961569) (lf 141303956119745))) (node (node (node (lf 1319057) (lf 3375425) (lf 1319057) (lf 1319057)) (node (lf 1387141674337476644) (lf 128658162139236) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 120409073885339) (lf 3408249) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648923) (lf 119311441764553) (lf 140203773485263)) (node (node (lf 55528088969251) (lf 15033171985) (lf 55528088969251) (lf 55528088969251)) (lf 11806208975238779568160) (lf 53332690001951) (lf 136904835801273)) (node (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 1646665) (lf 15772475619) (lf 3449251))) (node (node (node (lf 117108525703317) (lf 3440975) (lf 117108525703317) (lf 117108525703317)) (node (lf 846777897163456660) (lf 17047617662) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709085573321) (lf 130307900137643)) (node (node (lf 14832378013) (lf 3383707) (lf 14832378013) (lf 14832378013)) (lf 68723570860085) (lf 123709622395033) (lf 141303419363537)) (node (node (lf 125356406538405) (lf 98966247473176) (lf 125356406538405) (lf 125356406538405)) (lf 9445602264933327044768) (lf 140202833862815) (lf 8389501021)) (node (node (lf 11879686309) (lf 136352327729216) (lf 11879686309) (lf 11879686309)) (lf 128107668906181) (lf 1044961022799544484) (lf 3211535)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3457315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 9076843046387410583718)) (node (node (lf 18143619768341) (lf 3342687) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023605) (lf 186923151433748) (lf 130307900350637)) (node (node (lf 14966579351) (lf 17046683653) (lf 14966579351) (lf 14966579351)) (lf 851282596235411612) (lf 1810525) (lf 2023635)) (node (node (lf 89464347826477860678582280) (lf 123156577386536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14295834821) (lf 1585320401457348640) (lf 1153061708849987774))) (node (node (node (lf 1433745) (lf 3522869) (lf 1433745) (lf 1433745)) (node (lf 106114751766697) (lf 16107913306) (lf 106114751766697) (lf 106114751766697)) (lf 8707854109071898132676) (lf 128108608659657)) (node (node (lf 101715631349897) (lf 3506535) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184537) (lf 188022797295638) (lf 132507192090855)) (node (node (lf 123705863938201) (lf 12482723857) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117023) (lf 121510733455517) (lf 25233924152)) (node (node (lf 128104984289417) (lf 126455917625396) (lf 128104984289417) (lf 128104984289417)) (lf 12027736550504854511622) (lf 141302345441489) (lf 1157564758318907584))) (node (node (node (lf 1812127763) (lf 3522881) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 139653278580836) (lf 101716973740197) (lf 101716973740197)) (lf 14966972615) (lf 132506789159081)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 136904298930391) (lf 9372026984762366017742)) (node (node (lf 29140078370853) (lf 15435874321) (lf 29140078370853) (lf 29140078370853)) (lf 106115691389105) (lf 69825364418639) (lf 1121531562716496056)) (node (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (lf 57729796874249) (lf 59930430971941) (lf 3383707))) (node (node (node (lf 116558702772373) (lf 3375445) (lf 116558702772373) (lf 116558702772373)) (lf 170428463513622) (lf 132505178579145) (lf 1071986469458690218)) (node (node (lf 8117414157133615939732) (lf 1187845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311917) (lf 8265118743802991411352) (lf 132507057856721)) (node (node (lf 56627600613411) (lf 116558433779736) (lf 56627600613411) (lf 56627600613411)) (lf 1728709) (lf 140202699612367) (lf 1711436585126035516)) (node (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 7969930299079227113608) (lf 57731273252903) (lf 3326223))))) (node (node (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 4228259887) (lf 16107765832) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 1612345848116068390)) (node (node (lf 47830433718291) (lf 3539285) (lf 47830433718291) (lf 47830433718291)) (lf 3825639465) (lf 8855446076609906966672) (lf 68726792478821)) (node (node (lf 4228112407) (lf 13422362629) (lf 4228112407) (lf 4228112407)) (lf 95509714830349899919622172) (lf 122610379350219) (lf 141303419314385)) (node (node (lf 6912598055) (lf 128653061865496) (lf 6912598055) (lf 6912598055)) (lf 1728715) (lf 8265145767599913156766) (lf 141304358953183))) (node (node (node (lf 109962438246537) (lf 3457321) (lf 109962438246537) (lf 109962438246537)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 10330428900450345582600) (lf 3514795) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524816023593) (lf 121510599237781) (lf 1080994218401956012)) (node (node (lf 53330676293663) (lf 14630469639) (lf 53330676293663) (lf 53330676293663)) (lf 4362592303) (lf 68725987057749) (lf 135255098540210)) (node (node (lf 128104447402149) (lf 136350717116456) (lf 128104447402149) (lf 128104447402149)) (lf 117111747322053) (lf 141302345490653) (lf 141304358969569))) (node (node (node (lf 113261375897744) (lf 3506487) (lf 113261375897744) (lf 113261375897744)) (node (lf 8855234388183685070992) (lf 126458870415456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6375989319) (lf 136904835915977)) (node (node (lf 7969822190145161576596) (lf 3162479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116994424494424216) (lf 9076798002144061571270) (lf 132507192058063)) (node (node (lf 8265006124671624773776) (lf 13422960712) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1144019871287689374) (lf 1008927826794610844) (lf 141303956299961)) (node (node (lf 8560118009301034123400) (lf 139650057355316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 9445746397716005191840) (lf 3219847))) (node (node (node (lf 29139004497941) (lf 3342661) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 139653412798566) (lf 103916265447589) (lf 103916265447589)) (lf 53331750412365) (lf 9150666052578913616040)) (node (node (lf 6241624093) (lf 3391869) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 123709622493385) (lf 9372022478413690945710)) (node (node (lf 88255274378863047984037892) (lf 1966225) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197728433) (lf 123710025195727) (lf 1024059)) (node (node (lf 4094009381) (lf 117660629778496) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 1603340847750348836) (lf 3178765)))) (node (node (node (node (lf 73735) (lf 3490073) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (lf 15772262603) (lf 131407277777095)) (node (node (lf 5838725143) (lf 3473751) (lf 5838725143) (lf 5838725143)) (lf 4362543129) (lf 1745107) (lf 68726792429613)) (node (node (lf 10805829783) (lf 15033171973) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 122610245066907) (lf 9445818464107210014928)) (node (node (lf 15436415143) (lf 139648178307096) (lf 15436415143) (lf 15436415143)) (lf 46734412161093) (lf 9371950412022486253726) (lf 141304358756543))) (node (node (node (lf 1679505) (lf 3244337) (lf 1679505) (lf 1679505)) (node (lf 11215908654132681342992) (lf 136353804124246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15906480331) (lf 57731273269289)) (node (node (lf 119307817394327) (lf 3457381) (lf 119307817394327) (lf 119307817394327)) (lf 106115288703129) (lf 990910679573217428) (lf 69826438324327)) (node (node (lf 53330676293657) (lf 1015815) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956063) (lf 68725718556749) (lf 17114783975)) (node (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (lf 1026937276964864197) (lf 123710025113761) (lf 141304358772929))) (node (node (node (lf 401425) (lf 3277117) (lf 401425) (lf 401425)) (node (lf 12483723443) (lf 15033401440) (lf 12483723443) (lf 12483723443)) (lf 14027448523) (lf 132506789388489)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559987) (lf 9076798002144061472918) (lf 140203773485287)) (node (node (lf 1306066984232058915) (lf 14362484822) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356260913) (lf 69825498701915) (lf 141303956185305)) (node (node (lf 102816082665643) (lf 117660227125306) (lf 102816082665643) (lf 102816082665643)) (lf 15503909063) (lf 15504023779) (lf 3326211))) (node (node (node (lf 83417800140907063963435012) (lf 3408201) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846777897163571348) (lf 139653681234026) (lf 846777897163571348) (lf 846777897163571348)) (lf 12396644407632502292496) (lf 131407546245323)) (node (node (lf 14832345243) (lf 3506557) (lf 14832345243) (lf 14832345243)) (lf 35738222026805) (lf 119311307448473) (lf 141303419363561)) (node (node (lf 125906229502117) (lf 17046683665) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545776) (lf 140202833862871) (lf 876635)) (node (node (lf 11611234469) (lf 126456722931776) (lf 11611234469) (lf 11611234469)) (lf 119310502125705) (lf 128108474179749) (lf 3293453)))) (node (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 9076870068535266394310)) (node (node (lf 117658348617879) (lf 3211615) (lf 117658348617879) (lf 117658348617879)) (lf 8120639513) (lf 1744981) (lf 132507057873101)) (node (node (lf 12819095707) (lf 1966085) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 89462576903014139050622984) (lf 109962437656616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11953868503918762827780) (lf 53332689952801) (lf 140203773386943))) (node (node (node (lf 112161730035856) (lf 3424565) (lf 112161730035856) (lf 112161730035856)) (node (lf 106114751783081) (lf 125358956118106) (lf 106114751783081) (lf 106114751783081)) (lf 14832738501) (lf 66527500509225)) (node (node (lf 101715094446217) (lf 3408231) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 1761367) (lf 69826438291503)) (node (node (lf 123705863954585) (lf 11275477032) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 123709890977997) (lf 2039929)) (node (node (lf 128105521160357) (lf 119858847760436) (lf 128105521160357) (lf 128105521160357)) (lf 56630687899719) (lf 141302345474257) (lf 141303419248833))) (node (node (node (lf 1450129) (lf 3408193) (lf 1450129) (lf 1450129)) (node (lf 1387141674337476628) (lf 16107995236) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13893198023) (lf 128108474212521)) (node (node (lf 120409073901723) (lf 3424633) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 136903762043093) (lf 140203773485231)) (node (node (lf 29140078338083) (lf 15033573472) (lf 29140078338083) (lf 29140078338083)) (lf 11806208975238511067168) (lf 69825498701903) (lf 1153058410315186392)) (node (node (lf 102266259734699) (lf 126456320278586) (lf 102266259734699) (lf 102266259734699)) (lf 44535120453701) (lf 1892579) (lf 3482023))) (node (node (node (lf 117110136316053) (lf 3178833) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228177943) (lf 16644014200) (lf 4228177943) (lf 4228177943)) (lf 132505178595529) (lf 131407411765419)) (node (node (lf 12684861589) (lf 3441023) (lf 12684861589) (lf 12684861589)) (lf 35738221977645) (lf 136904298930329) (lf 141303419363505)) (node (node (lf 125356406571173) (lf 102264782405656) (lf 125356406571173) (lf 125356406571173)) (lf 9445602263833815416992) (lf 122610245099727) (lf 8389500989)) (node (node (lf 12685025453) (lf 12885917760) (lf 12685025453) (lf 12685025453)) (lf 128107668971721) (lf 1062975421309026468) (lf 3244303)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 14228095060) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 9076870068535266164902)) (node (node (lf 84626873552489231146975240) (lf 3375457) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339638497305) (lf 186922681532436) (lf 132507057823949)) (node (node (lf 14966841503) (lf 1187847) (lf 14966841503) (lf 14966841503)) (lf 864795044384964764) (lf 53332555817045) (lf 2023603)) (node (node (lf 89464347826477860678565896) (lf 125355600674856) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15369576645) (lf 12986944728738600452128) (lf 1153061708313116862))) (node (node (node (lf 1695889) (lf 3359031) (lf 1695889) (lf 1695889)) (node (lf 132503030833321) (lf 136354072559706) (lf 132503030833321) (lf 132503030833321)) (lf 1695823) (lf 128108608659625)) (node (node (lf 119307817394313) (lf 3539303) (lf 119307817394313) (lf 119307817394313)) (lf 136901614182553) (lf 188022327394326) (lf 140203907735787)) (node (node (lf 123708011454621) (lf 12483436602) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866543) (lf 123709890928845) (lf 206716307046456)) (node (node (lf 6789194545579406164104) (lf 128654940913716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13893181639) (lf 123709622460577) (lf 1157561459784024256))) (node (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 128658296356966) (lf 101716973740181) (lf 101716973740181)) (lf 16040714439) (lf 136904835670185)) (node (node (lf 2214830101) (lf 3539321) (lf 2214830101) (lf 2214830101)) (lf 102816351084699) (lf 123709622509721) (lf 9372026984762366017710)) (node (node (lf 55528357437477) (lf 15436226662) (lf 55528357437477) (lf 55528357437477)) (lf 106115691389089) (lf 69825364418591) (lf 1153058409375531192)) (node (node (lf 3288703019) (lf 12483264570) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077023300) (lf 59930162274341) (lf 3178761))) (node (node (node (lf 116560313385109) (lf 3391829) (lf 116560313385109) (lf 116560313385109)) (lf 170428060712982) (lf 132506252353741) (lf 1071986469458493610)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 9150562459341049888920) (lf 132507057856689)) (node (node (lf 3154452519) (lf 119856968712216) (lf 3154452519) (lf 3154452519)) (lf 1859781) (lf 140202699612319) (lf 2089087)) (node (node (lf 15906349229) (lf 123158724870216) (lf 15906349229) (lf 15906349229)) (lf 8560226109437932765320) (lf 61029808136231) (lf 3178773))))) (node (node (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 7449485359) (lf 136352864600136) (lf 7449485359) (lf 7449485359)) (lf 13893214411) (lf 13208364209916567142438)) (node (node (lf 2080579607) (lf 3359063) (lf 2080579607) (lf 2080579607)) (lf 3825639449) (lf 8855446076609772716176) (lf 59930565189709)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 95509714816837451367415836) (lf 122610379350171) (lf 141303419314353)) (node (node (lf 127005338443943) (lf 16107372568) (lf 127005338443943) (lf 127005338443943)) (lf 1859787) (lf 9371954918371161194654) (lf 141304358953151))) (node (node (node (lf 9887797121271134814212) (lf 3522857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 35737416622121) (lf 126458199326806) (lf 35737416622121) (lf 35737416622121)) (lf 14027432139) (lf 57731273498665)) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023577) (lf 121510330671253) (lf 1067481769849749676)) (node (node (lf 35736342732825) (lf 15301640199) (lf 35736342732825) (lf 35736342732825)) (lf 4362592287) (lf 53332555767837) (lf 17114800375)) (node (node (lf 101716705222823) (lf 11275305000) (lf 101716705222823) (lf 101716705222823)) (lf 125907840344261) (lf 123710025179345) (lf 141304358969537))) (node (node (node (lf 1187857) (lf 3522871) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 128657893703776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7449731143) (lf 136904835915945)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116998273120665752) (lf 8191327264458147414166) (lf 132507192058031)) (node (node (lf 8265006124671624741008) (lf 14227767313) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1144019871287591070) (lf 1826911) (lf 136905775456473)) (node (node (lf 8560118009301034107016) (lf 105565599039546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 9445746397716005126304) (lf 3227907))) (node (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 16108044394) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412361) (lf 1925227)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 136904298930389) (lf 132507192107241)) (node (node (lf 99517413531813) (lf 16644186232) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728417) (lf 140202833862875) (lf 1040491)) (node (node (lf 7315234853) (lf 119859653066816) (lf 7315234853) (lf 7315234853)) (lf 119311039013063) (lf 128108474425541) (lf 3195149)))) (node (node (node (node (lf 188423) (lf 3522841) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 129207314784459) (lf 128108608413863)) (node (node (lf 118208171548823) (lf 3490135) (lf 118208171548823) (lf 118208171548823)) (lf 8120705081) (lf 14698602707) (lf 13429720636300764741676)) (node (node (lf 12819112095) (lf 15301640197) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 122610245001371) (lf 9445818464107210014896)) (node (node (lf 15436464295) (lf 98967321215016) (lf 15436464295) (lf 15436464295)) (lf 55530505183301) (lf 1843297) (lf 140204310388959))) (node (node (node (lf 1417373) (lf 3309873) (lf 1417373) (lf 1417373)) (node (lf 97318524526761) (lf 14362312790) (lf 97318524526761) (lf 97318524526761)) (lf 14027432133) (lf 66527500738633)) (node (node (lf 119309428007063) (lf 3506533) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184565) (lf 972894631594852500) (lf 61030076833871)) (node (node (lf 87045020344130017658339344) (lf 17046683655) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8523341883) (lf 68725718556701) (lf 17114783959)) (node (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (lf 1630279) (lf 123709890961617) (lf 141303956250849))) (node (node (node (lf 663569) (lf 3277119) (lf 663569) (lf 663569)) (node (lf 1482805) (lf 139653010145376) (lf 1482805) (lf 1482805)) (lf 14027448519) (lf 132506789388457)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 9076798001593970114710) (lf 131407411994831)) (node (node (lf 1351717) (lf 14630469649) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 53332690001999) (lf 141303956185273)) (node (node (lf 129204361732267) (lf 119859250413626) (lf 129204361732267) (lf 129204361732267)) (lf 127008023109831) (lf 15772459235) (lf 3350935))) (node (node (node (lf 83418980732527781374738436) (lf 3457353) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 828761849185206420) (lf 16644964472) (lf 828761849185206420) (lf 828761849185206420)) (lf 114912858317001) (lf 131407546245291)) (node (node (lf 10805813397) (lf 3539325) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 136903762026649) (lf 132507192074449)) (node (node (lf 98967590600869) (lf 17046839422) (lf 98967590600869) (lf 98967590600869)) (lf 9445602264933595545760) (lf 123710025162911) (lf 876603)) (node (node (lf 12684992683) (lf 128655746220096) (lf 12684992683) (lf 12684992683)) (lf 119311039013061) (lf 1062977070778040516) (lf 3326221)))) (node (node (node (node (lf 40134926082057) (lf 3359011) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 15772377291) (lf 9076870068535266394278)) (node (node (lf 14362591383) (lf 3277151) (lf 14362591383) (lf 14362591383)) (lf 35737953542185) (lf 51132995510293) (lf 132507057873069)) (node (node (lf 14966579355) (lf 16643981317) (lf 14966579355) (lf 14966579355)) (lf 864795044787683500) (lf 990912328639266970) (lf 9445818463007429755056)) (node (node (lf 89464347826477860678582308) (lf 116559507521576) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11953940561512800755716) (lf 53332555735073) (lf 1153061708850118878))) (node (node (node (lf 9961593105864873607174) (lf 3473717) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 132503030849705) (lf 126458467762266) (lf 132503030849705) (lf 132503030849705)) (lf 15906480325) (lf 132506789404901)) (node (node (lf 119307280490633) (lf 3424615) (lf 119307280490633) (lf 119307280490633)) (lf 106115288604825) (lf 52232641372183) (lf 13503584176538450182190)) (node (node (lf 123708011454623) (lf 12080021521) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117051) (lf 123709890977949) (lf 25233924200)) (node (node (lf 128104447385737) (lf 123157382692916) (lf 128104447385737) (lf 128104447385737)) (lf 56630687948871) (lf 123709890896033) (lf 1157564758855909600))) (node (node (node (lf 1712273) (lf 3440961) (lf 1712273) (lf 1712273)) (node (lf 1387139475112755220) (lf 136354743648356) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14966972619) (lf 136905372803273)) (node (node (lf 102265185861787) (lf 3449251) (lf 102265185861787) (lf 102265185861787)) (lf 105015911276715) (lf 119311441764505) (lf 140203773452495)) (node (node (lf 55528357404707) (lf 15301640209) (lf 55528357404707) (lf 55528357404707)) (lf 11806208974138999439392) (lf 69825498701855) (lf 1153058410315186360)) (node (node (lf 128654538801323) (lf 128655343566906) (lf 128654538801323) (lf 128654538801323)) (lf 40136939708425) (lf 1925347) (lf 3514795))) (node (node (node (lf 117110136348821) (lf 3211601) (lf 117110136348821) (lf 117110136348821)) (node (lf 1396149973103722518) (lf 139654620758136) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 132506252353743) (lf 129207851638955)) (node (node (lf 14832345237) (lf 57349) (lf 14832345237) (lf 14832345237)) (lf 35738221977629) (lf 136903761928345) (lf 132507191877809)) (node (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (lf 1630405) (lf 140202699612375) (lf 8389369917)) (node (node (lf 15906250925) (lf 139650862661696) (lf 15906250925) (lf 15906250925)) (lf 119311039013001) (lf 1062977070777794724) (lf 3260687)))) (node (node (node (node (lf 110512261243017) (lf 3326245) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 9076870067985174806694)) (node (node (lf 10330428900450345598996) (lf 3408225) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279119913) (lf 1531274456545656852) (lf 132507057823917)) (node (node (lf 8191210140627843104918) (lf 12482723847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 68725987057755) (lf 1859795)) (node (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (lf 14295867589) (lf 1585320401457250336) (lf 9445881518900173848766))) (node (node (node (lf 1433759) (lf 3408183) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 14630748250) (lf 132504104607917) (lf 132504104607917)) (lf 5436465223) (lf 136905372803303)) (node (node (lf 119309428072601) (lf 3391851) (lf 119309428072601) (lf 119309428072601)) (lf 864792845361676440) (lf 1540282755446259734) (lf 132507192090831)) (node (node (lf 123708011454617) (lf 12885426193) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866527) (lf 123709890928797) (lf 206716307046456)) (node (node (lf 8560118009301034123428) (lf 16107601972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14430052551) (lf 141302345441441) (lf 3162371))) (node (node (node (lf 29138736029715) (lf 3178821) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915996995749) (lf 16108011622) (lf 103915996995749) (lf 103915996995749)) (lf 16040845519) (lf 9150666052579048063176)) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (lf 7010609527555859234970) (lf 136903762043081) (lf 8855513644349823500462)) (node (node (lf 55528894308389) (lf 15704342545) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744825) (lf 105785658228184424664121374) (lf 1040509)) (node (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (lf 12101532526851584983048) (lf 1603340847951945796) (lf 3211529))) (node (node (node (lf 116560313417877) (lf 3424597) (lf 116560313417877) (lf 116560313417877)) (lf 1396149973103722518) (lf 132506252353737) (lf 1062978719843958954)) (node (node (lf 2214846487) (lf 12080021509) (lf 2214846487) (lf 2214846487)) (lf 68723570810925) (lf 9150593986187843141784) (lf 141303419347153)) (node (node (lf 56628003282983) (lf 123155503644696) (lf 56628003282983) (lf 56628003282983)) (lf 1663175) (lf 140202699579599) (lf 8523735135)) (node (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262138234951729288) (lf 1612349146718330950) (lf 3195157))))) (node (node (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 4228243495) (lf 13422788680) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 1612349146650951718)) (node (node (lf 5838675991) (lf 3408215) (lf 5838675991) (lf 5838675991)) (lf 8120639541) (lf 14430150867) (lf 59930565189677)) (node (node (lf 6375858207) (lf 14362001413) (lf 6375858207) (lf 6375858207)) (lf 106115557187765) (lf 121510733439131) (lf 132506789224625)) (node (node (lf 11678318759) (lf 136349643374616) (lf 11678318759) (lf 11678318759)) (lf 1017928978064261316) (lf 9371954918371161129118) (lf 141304358887647))) (node (node (node (lf 1286289) (lf 3178801) (lf 1286289) (lf 1286289)) (node (lf 35737416605737) (lf 128657222615126) (lf 35737416605737) (lf 35737416605737)) (lf 13758980293) (lf 66527500755017)) (node (node (lf 119307280507029) (lf 3391845) (lf 119307280507029) (lf 119307280507029)) (lf 66524279021593) (lf 990910679573217476) (lf 1080994217999302828)) (node (node (lf 53328528777241) (lf 15704342535) (lf 53328528777241) (lf 53328528777241)) (lf 8523358271) (lf 68725987057741) (lf 16712130791)) (node (node (lf 97318121824393) (lf 139649252048936) (lf 97318121824393) (lf 97318121824393)) (lf 125908377215173) (lf 123710025179297) (lf 141304358904033))) (node (node (node (lf 139273) (lf 3391803) (lf 139273) (lf 139273)) (node (lf 8855301943827497287824) (lf 16107962464) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449862223) (lf 128108608430249)) (node (node (lf 7969822190145161576584) (lf 3309935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 9076798002144061571222) (lf 140203907735759)) (node (node (lf 8265006124671490523280) (lf 14228267092) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1144019321196232862) (lf 53332690034775) (lf 136905775456441)) (node (node (lf 1400875) (lf 109963645616186) (lf 1400875) (lf 1400875)) (lf 14430101703) (lf 9445746397715736690848) (lf 3252619))) (node (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 136355146301546) (lf 103915996881045) (lf 103915996881045)) (lf 53331750395977) (lf 7449976939)) (node (node (lf 10537361557) (lf 3441021) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 123709622493337) (lf 141303419363565)) (node (node (lf 125905692598437) (lf 1015825) (lf 125905692598437) (lf 125905692598437)) (lf 141300197630113) (lf 123710025195679) (lf 1040475)) (node (node (lf 7315365933) (lf 123158187999296) (lf 7315365933) (lf 7315365933)) (lf 114912455614601) (lf 130307766132933) (lf 3244301)))) (node (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 123159530176596) (lf 11879702695) (lf 11879702695)) (lf 14698537163) (lf 131407143297191)) (node (node (lf 10604445847) (lf 3539287) (lf 10604445847) (lf 10604445847)) (lf 3825541145) (lf 1761491) (lf 13429788191944845393964)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 999920078253867210) (lf 8892402629997261095088)) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 53332690051153) (lf 140204310388927))) (node (node (node (lf 1679517) (lf 3375413) (lf 1679517) (lf 1679517)) (node (lf 106114751783085) (lf 139652339056726) (lf 106114751783085) (lf 106114751783085)) (lf 14832771277) (lf 66527500738601)) (node (node (lf 101715631349909) (lf 3539301) (lf 101715631349909) (lf 101715631349909)) (lf 101716973658265) (lf 990909030104334484) (lf 61030076833839)) (node (node (lf 123705863954589) (lf 10200743953) (lf 123705863954589) (lf 123705863954589)) (lf 96114251527134608856825886) (lf 105181121531399715726917660) (lf 16577781975)) (node (node (lf 101716705222821) (lf 116560312827956) (lf 101716705222821) (lf 101716705222821)) (lf 47834058006599) (lf 141302345474265) (lf 141303956250817))) (node (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 33538661720085) (lf 126459138850916) (lf 33538661720085) (lf 33538661720085)) (lf 14966989007) (lf 136904835899593)) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 123709622509781) (lf 131407411994799)) (node (node (lf 29139809902627) (lf 14630920282) (lf 29139809902627) (lf 29139809902627)) (lf 11806208975238779568176) (lf 69825498701911) (lf 141303956054201)) (node (node (lf 129205167038635) (lf 123157785346106) (lf 129205167038635) (lf 129205167038635)) (lf 1035945575865450695) (lf 1876195) (lf 3416479))) (node (node (node (lf 99516339658901) (lf 3490121) (lf 99516339658901) (lf 99516339658901)) (node (lf 846776247694688404) (lf 1966204) (lf 846776247694688404) (lf 846776247694688404)) (lf 132505178595533) (lf 130307900334251)) (node (node (lf 12684894365) (lf 3359103) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 136904298930377) (lf 132507192074417)) (node (node (lf 125355869667493) (lf 92369177608216) (lf 125355869667493) (lf 125355869667493)) (lf 9445602264933595480224) (lf 140202833862863) (lf 745531)) (node (node (lf 15906218155) (lf 16107700288) (lf 15906218155) (lf 15906218155)) (lf 128107132035269) (lf 1062977070778040484) (lf 3162383)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3391779) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226795) (lf 16107864148) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 186923151433796) (lf 130307900350669)) (node (node (lf 12819095703) (lf 1015813) (lf 12819095703) (lf 12819095703)) (lf 864795044787683484) (lf 999919527894007962) (lf 2023651)) (node (node (lf 89464347826474012186542088) (lf 119858042454056) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13758963909) (lf 1585320401457348688) (lf 1153061708850118846))) (node (node (node (lf 1302673) (lf 3506485) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 128657491050586) (lf 132504104607919) (lf 132504104607919)) (lf 15906611405) (lf 136904835916005)) (node (node (lf 119309428007061) (lf 3457383) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184553) (lf 188022797295686) (lf 13503584176538449985582)) (node (node (lf 106113677893785) (lf 12080783412) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117039) (lf 121510733455565) (lf 206716307046456)) (node (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (lf 12027664488512367419398) (lf 141302345474209) (lf 1157564758855778496))) (node (node (node (lf 1543675923) (lf 3506497) (lf 1543675923) (lf 1543675923)) (node (lf 11363464596172608667668) (lf 15301836900) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 136905372803241)) (node (node (lf 119857371906203) (lf 3473785) (lf 119857371906203) (lf 119857371906203)) (lf 105015911276699) (lf 123709622509769) (lf 140203773452463)) (node (node (lf 55528894275619) (lf 15302008932) (lf 55528894275619) (lf 55528894275619)) (lf 106115691421857) (lf 69825364451415) (lf 1153058410315055288)) (node (node (lf 128655344124075) (lf 16107651130) (lf 128655344124075) (lf 128655344124075)) (lf 44535120453641) (lf 1876069) (lf 3547567))) (node (node (node (lf 98966516727957) (lf 3342673) (lf 98966516727957) (lf 98966516727957)) (node (lf 170428463513638) (lf 17046683772) (lf 170428463513638) (lf 170428463513638)) (lf 123709085556937) (lf 1071986469458690250)) (node (node (lf 14832607389) (lf 139269) (lf 14832607389) (lf 14832607389)) (lf 68723839311925) (lf 9150593986187843240136) (lf 141303419347177)) (node (node (lf 2751782947) (lf 109961363914776) (lf 2751782947) (lf 2751782947)) (lf 1663173) (lf 122610245099679) (lf 68726792364093)) (node (node (lf 12684992677) (lf 116561655005256) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769540) (lf 1892455) (lf 3293455)))) (node (node (node (node (lf 92369178460297) (lf 3375401) (lf 92369178460297) (lf 92369178460297)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 1908841)) (node (node (lf 10330428896601853558792) (lf 3440993) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279119897) (lf 119311307530389) (lf 1080994218402152652)) (node (node (lf 1318945) (lf 14227767303) (lf 1318945) (lf 1318945)) (lf 4362592315) (lf 68725718605909) (lf 1859763)) (node (node (lf 101716168335525) (lf 128654135607336) (lf 101716168335525) (lf 101716168335525)) (lf 15369609413) (lf 1585320401323032608) (lf 1148553160883421374))) (node (node (node (lf 1695903) (lf 3424567) (lf 1695903) (lf 1695903)) (node (lf 132504104607913) (lf 139652607492186) (lf 132504104607913) (lf 132504104607913)) (lf 6376005711) (lf 132506789404873)) (node (node (lf 6789122479188201341064) (lf 3178861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120764072) (lf 1540282755446259734) (lf 132507192090799)) (node (node (lf 7084274890716363292816) (lf 12886089792) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864796144299262110) (lf 1008927827197264028) (lf 141303956300009)) (node (node (lf 8560081976655523119240) (lf 136351522422836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15503794375) (lf 9445746397716005191888) (lf 3187075))) (node (node (node (lf 46731190509587) (lf 3195205) (lf 46731190509587) (lf 46731190509587)) (node (lf 103915996995733) (lf 136354877866086) (lf 103915996995733) (lf 103915996995733)) (lf 8781650092566125297862) (lf 8855486620552901755048)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 119311441666201) (lf 9372026984762365821102)) (node (node (lf 55528894341157) (lf 15704662122) (lf 55528894341157) (lf 55528894341157)) (lf 106115691323553) (lf 105785658223678075989245982) (lf 1024107)) (node (node (lf 4094042157) (lf 109964048269376) (lf 4094042157) (lf 4094042157)) (lf 12101532530700077023240) (lf 1603340847951945764) (lf 3227913))) (node (node (node (lf 1237015) (lf 3473749) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 8265082710607389065360) (lf 1071985919098699946)) (node (node (lf 4228128799) (lf 12482723845) (lf 4228128799) (lf 4228128799)) (lf 68723570810909) (lf 1794139) (lf 141303419347121)) (node (node (lf 6912548903) (lf 125354526933016) (lf 6912548903) (lf 6912548903)) (lf 1728711) (lf 140202699579551) (lf 8523604031)) (node (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (lf 8560262142083443769480) (lf 1612349146718330918) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243e3968b1a92171ce400480050006234446c87cf0faa21ec405849b014624140958b291215240e252826e8f3b0aa45b943b9920e121c08f88f9121e244c58289030772008447d82a9047e19041b881c3066e1e721dcc86d0c662bf45a6817b07712d261548b48966b1ea44894b1d801200145b34afb84920c1c1344af182fe2d3a3fcc8990f9b00d43e687f89047021c41148678e3e19e2411c07f120e2edc3948823121613645ac89190ece24242468b9090472bc400480050006208c2698905093621ec3e78805014604ac57d890090472bc4394800500062c74051812b1202219c41a88370fa61f54411888117512c760048005100a20243e787d310f6208c5b64af1966a24045788b1d12152bc63948009000a000c09580a3100a201c3e787d110f6227c24d8905090e134c57884c90a8a166428c8375094d2cee5ce849c960f21ec472889c95f72d5c43d88810f9e1f5441b8729160e208400380030c3e2df459d48238e521d4c30f848709920eb40048003104621b41ee890315f62dc25ddc69b006520963eb882497731a443874bb78e520024003800504fe0a3c142828b11f623f44808b35172a1d5426984dd0c3e19444828903121a2ed659b8af29767002400385e097630e9c2f64baf8d361c525d6ca8510652eae1d9860297532d5c4824ba7971e20825d2c57d17471b543ca4ba1878a184a5cfc21b00852e7643e859f17371f4444f4b998c7a1d4a5cbcb9310a52126424830296e3001c001861f0cb62dc25cac2ad0ead2e4e4728830960f001c0028b06972315842634867800e0014433875695f71ca426e8afa971f23944534b8d952e207a5c5c8d91713228c4054b878caa1d4a5c2c3a3094d2dfe41d88f110a12bee3a9817515f62dfa5c1c7d111a52e0646988d510a92df6489863d0cae2df44874b7f921e196c5bec17f11f52dee32d8b2c96f3046c1a24b778ad61e625bac24905c12cee0cb8b3b11f52dce11f837096e3065c47d4b6f8d8e11d43884b6d893624125b5c7d310452da62b984130a2d2d9e291849c96cb19145b1c2b70ea92d86360879696bf23445aec8e511c52d6e3d8875296b31ca426c856b091e131a5abc009000a126a5aac2ad0ea92d4e54b882e96a30cd45484b4f8c522d36003800311ef23dc0cb4b238c422c8a5a5c27716332c6441d4b49847e0dca3cec8f90f3a2d1e2be857f00851e7647c84cd079a183c02183390f392d0e2448b42968b105428b4b438a62144241cc7d710712d0615b823f03852cfe26c8afe967b20c43e788d10e712cee32b891296731f544404b37893622ae45588cb10fd2cd63d28b1a96672204598c8a3106d21ae4358b2f91ca21ea596c2b10eb12cae56188349653121c26784c70ad6158448c876712112c9e0b481bc91df23c44774b2595ea233a591c009000e1784590cadb0e752c7e2ba84cc963b1e8c58dc9190eba245a58cc7d9162f233c39c4b0790ce1d52582c3c5160d23de582882291eb0e9c2004867855a095447e47c78c6e1d4a1dcc8f70012000c47a80350fe61f1c433873d077223641ee8b158faa21ba589c4e90ea52c461da84b7088e17f2587c88911aa23ca586c2ad0f5e1d52585c7f3161323344334b07890e13442644b058fa6235c39d4b038fb2233c39d4b018e762b6656c883095fb00240018afc95ff1eb43a94afd87ba10f41f04afb8e5e0f1432184dd0c321c742644af985e2094257bc28302fe0954301882f15eb23c44584af3871e1782578c48709a6131a577c5f10bde10d434e803295cf116c5734aed8dae116c0214aeb8d7219fa574c7270e452b9e10f804295cb1c943d0879495c710ac0f7803295432a84522875f14952b8639082d10a212b7e0e582e295bb0cf419d804295b7229c56cc8e511a12b5e0458ad581122b3a569c84115a3232c45b4acf8302060c544ca8900012b3602d8498959705342f94ac98e5a0cf42bf879e95432a845254ac780b60952550caa10ec210545184ac585c2046c2884aa786660b82550caa109222a9a561c7d311552b06043827895730e3c24b4aaf82fe09da551caaf11092a865558ab9154607440e7895314961d8451880d301a22adc55085d50066143c55fc4370ced2ae655c8517154d19be337872295732a8c0e88ab9154d2af61708abb8e361e5a55cc95315562ade2bd857900852ad63e7883104a52ace39585d10e452ac63cb87170ced2abe3ec8878955b17cc2f6865102d92a6e000815f15352a8e5558aaf15462ab438f82e70e3a254c19e833b0086292c3b08a310af2145a557caa3155a1c7c1738953154a293419e833b0086104c5534aad92a62a945268aaf15422ab433f4aaf954a2934551833d05ce1c845568a4b0ec228c42bd8516955b10545534aab954a2932554c6790cfe07ec215803295471754553895301a6105433f8a4b0eba2a8a553ca310ec2292a552c75d14952a8e5268aa18da61b4402147f18fe21f9601287c38f861f923dec7bd00012a7e2ea84150cf92a760008a9b804a1ef446e87e2953309dc4678a9791e220ea54ac7ef11ba21ca549c4130af2143a548c249060e0b82547c3c509852a361dd8a8b881e0e1a544c0350f82237c3f84a878fe200d2542c7d111cd2a0e1bd83770ced2a0603984ac94ff0a3439c4a7d850e0a344d54a7b94da294c3108a5c94f3039c06a80370065) (ReplayFast.packedGroup 6 0x32a654b8878994f09e456b8276985730ac4b147f38fe600d2652c76112d1327e30f8c9e98571aa43608c2a9947021c650c3b30975327e3898627178d32762a38c3299372c6413c48a19146228264bc02b004e325c5ef853e9933121c5474c9797be25a43e787850a8200ac01385430912238c39182d70a2e10546134c958e722592471c969114f175461347cf8f9e1f663d089628f9f238c2a08053009e00e4015802712ca258c3d487a712d224fc29f85430912309c35d879f0e2e1c6c39582e112b61424146818d0cee1ce434086f70d22233c46889570fb21f3c31088b1114e177c2ee814d071206fc1c38933075a30225afcb5f0ef12fae3908415153e0b6c28b48e38052009c471824917d5238e014802711c62fae5f5831a91c72f7c2a0802b004e150c29f848911c61e84392879f0e4600ec01c85d30baa1b72471c027005614fc183893f12d20ba44b287bb051a150428c8c8b0f3e1c5c39c88d10f9e238c3bc875f0d02257c648c4150ced15062a08962991f014402782b309da321263cc12b18661f4664985988cdf1a042f745a38f1a19da2a0c969189231e42a08519007600e401b80290cde168c3c1878b0f0e1e843d4858312ca24fc24485030a0a0a3439c88d10f9e238c3e887631276092417387230baa07523e8c969127e00a4013893706360bdc3bc875f0ec61a044af893b0cee1c7c170466f8a32150463c894b18921f4449f896900aa014c6488965192a1c4c3888c1711a21f3c4718c8f05d20bdc177875f0ec224dc49d895f129e0924244850505c20b943c8866e992b322c4b44c9192d2322c6484c939202226a648c72500aa014c389861f0c7a195c32a895b1266250c0bf828907661e5c301831d0fa51f464b487d1066a23863b1893a8fa325a4029805106e20dbc13f82e9191e23843e887d912ca20ec39282b705721e5c49989310d82021c4ad817f04f5323e02a80530ef21d7c3408c8d92be1aec38847d184fe1f42645c6bb184d3226370867698f331e46244c878eba25b2642c0730191320e5ae889c97372e6c39a4c81863a1e5a61cc3ad187131f602d8c7c98ff0afc03982c498fb0e242564c7b82ba177a3e9c8b70fa6210413b490f921e20ea63cc575004e00ac2b5853e98ef233c3ec88b1183931d62708b1a98e7233c39a4c71864e1e02637c63d0e2531b634085dc96172c2c01a4c6b89ba1d62634c12b0b31319e0338254907f235441f4c65988a255a631c8f3116b235445a4c6182ba09445958af298bf18d44b14bd980ce2f6439d4c5d8ba219da2a0cc490056009c2a185650a81316e0c085fe98b300a40b64c57911a3156451884295470ecc1c784b71546125a629c38106f60fea628cc331261313e58f8c35986a233a626cbd90e71312e152812b0e7216645cdcb9b11a531264b68c478eba25a25ebc25517ae20da483c907093131163248962987f019c61f4c439202233a620c6330e7530fe24c8c3d986a21e261bcc3704a530ee2b285c498731aa42fe4c37920220ba61ac7d9110a30ce04384b8986318b45b38af2985f0ac43aa4c2d82421672615c87b12b530a6468873a984f1d7c4af4c2596ce177a611cadb0bbd2c7e149873890b31cb458f47d78fae2162610c7af12c5307e3548c1d82fe17fa542ca851151306e310873498330a3439d4c178c3e1cd260ac6ab0bfd304e148873a832306441a74c11871a1772607c087013d3036043831f04f1302e2928498981305fc30146858d0a0e442ee4c07907623c440147c191be1f02602c1290fe31fc401a4c03810e12ea600c05500a600ac01486c10d4a1c3a5ffc1e303ba0d525fec08704f52fee4af875f12d12fe615881c497ef019c24d46018c0222dc04387d3108209ea5fac29905d609423f1c7e300492fce13f873a97e31b044b14bef8a8a17125f6c29f0e712fae3d4896297d30cd41b74be792622f96033849897c718b41c785dc97c325b45efc7a712c51efe59b85dc8f7b1efc3de4bdd876612da5edc2930e752f6646c8bd7967212623e8c8e70fa2234c39c4bd580ce094a5b4c38f0bba22ac24b4317891a2da218ac317005a0c525e9c4890a212ebe23d8bae97a310c421685ec969b0f345a64bcf8e5e0f2c5e6c61317971864362818697931b143894bc78d82256a5e2c029005601543528714978728243188a58976f2edc5294bc18b9617c25dfc29b002a028a5deca2f09a628725dbca030c6226825d4cba913fe18c44ce4ba98c4618944c94b9d88ae112c3894b918d8e11cc3894b7d856a04f40634b7389e2171a5b8c63f0c292db60bf88f696cf2b6c39a4b5984261c2a5a7c8d10e6921b6465886c969b1b0c3094b358a8e1662594cb2f11a11f5644087370faa236258dc2b30ead2c3e159875495e31f6444284b6922b1aec572490f91e22292485cb0f096d222646a8888920f2a8c25b490191e2221247ec1f704d90ee604383b8909b1fd4462884c91f705a432685ee90f70ecc2fe48238b9a1c8a1dcc823122a0a4c41189150e72241c03f8823122a243c002800311b21f5440580a301fa1ce4483890b1202025c0048007000a000c46888d711b21f3c3e987d5106221ec40582550936028c47e8905090e2c6c48c88fb166a0ee247dcaf1164623ec48682a902d22bec47f8763122d2c6e3b4876511fe244457ec24912271754391490b9216)) (q (ReplayFast.packedGroup 6 0x9fc6908d3b128e00841a482c7128a247c2c68a17047e2b74505808704f209ec1038175065e35b41748251029a06fc3208d6a9adb352c1b7871b023e1e64050854507ae12f256ec72d0f3233fc2be8adc96ef1cb45bb4ab19562286a6b5c87b14252ac66908947142e08fc1b5830b061200cc3af8761142a283435d8693081a2ac26b4c6a90a8a1e6a6b3c20b041209da6b2c06305fe094a197cd650aa215341974d658b3a12f409083af065d1fae01288970fd5358e39082e09ac31474506434394360d0c6a9c75d1439349638684310e250d0e6928343056e354639287549a93043c1b84d39810e0a1413d8c5709792e2e5ae8886920b063c5c5827f056e286415a82a9135e34841e8834912f235041638945120a247c3bd8d3b1a72021c39d88d7119e236446588f1114622dc41d8885101609ec13c82071a921cac5098c5b0bfa0ed46a880ff065d3546050809d003601743ee87c18f8200026a5cd4b06dd35263cc8545186534e64a38a0b0e5a34e269dc6a90f2e1e6c396872b0a8a282c50980870e76233c478883b110a09ec2fd84bc8f8700943e1882890cf219c16f4861804a0e4c3f388cd10c134d6101820104ed2e2e6938d351a8626bc6a48979050a34ec04386531a42251c1b5837105d20c2c184811f00660e946a98b8b143234a43ad87170e3613bc2f68d3102821a5c173803d03a92e2e39d8b8b1aa1356e02d82529a6b348469d8d4912f2021c6ad8a1905261cec46888cf11b2239447888a3106220ec4058d271a69217e46f885e9a6b0dac1b882e9060e047c69a89ae9ab735246ad8d21128e1c9c32d875b09de349c1b58371060e0c2c1848141007a05cc0c681bc9a93349c6908d5f143200741b582e9060e35244d74d5f8cb613d43ad4d5b9a4e34ec6ad8979010e34841b5837105d20c1c08f89af050a357450c873b11a2233c46c88e511e2228c418883b101634d6128827b1aa2053469a4d5d8cb61d526adcd27003a34841b582e9060e26bc6ad8a191a930a1c39a88d111ca20c4128814d1a91356e32d8d4c9a9335240e24d5981ce01f26abc01d017d355600e84f5018d354e0e281c3029a05d41288b5304f53546009801d12f2021c14980a09a9f0efc3094d4d89ea1d62426cd2706d50cbe01a884d065d352e69882e09a4334846a04a95952a00d26a4c659142d131638c84c49a8f196c3ac4c6b8e5231aa6a2c7290eb1350e0b48afa9a7734ec6a0ca1d1a7f1d7450d4d3d877a130a69dca0b0e5a251c6908d398f2e1e642be8add0d92285a69bc5750f3d34d60ba81ba9a67200c0504d1d88fa04ec68e4d31821203940a04d2f826a34b6069811c9a57195c3aa4d298ca21d52693c23f142d349632b8a169a47232c35488b70c0934863d48a169a3f1ecc23e87129a3b1a8438a4d1b874a17b25ddc2e705be03a455448dd896a09ea350c69d17751a7e34f80310d41219646e886486871ebc50b4341868600f41a04d198c4e0ecc39a8c430979345e10c81d49a2b1ce456c82509a2710f425b4d118c421cdc687cb250c053436136826901e601e2685c43108fd34261448d07863e09da682c657185d340e3b78a369a030f4c2cb47d38c5605fc3e985fc99ff1b2467ec33b0f2d33ee11a86c90e2533e610d818699ef1ca426e8b8699eb05741c78ce299e712342884cf1890e134c2554add80862b742bf879899d705746758c7a99df1c943968a2a99db14441c18512974f2e9c0cb47ef91ba1fba675cb2b04a133a651d84e913f1339e3cf8795066a1eea461c8dd1185339631f896282b30564179825098e722144788c7299c7125c45585e099c301fc05f893099bf1c943d0875299bb258c2a089690eba25b46458ae499b71c944b64cd78d22309a62ac6bb12c52ee602a80530d722ee247ac4e911e921f646a887c91530b6c39148a78d961e52437c8d51151201e46a88068f9f315443744db8f9e136c4b2894b004e00ac26984d90a851f3e4b488a70f9e2382668c7a50ead1f3e65284db12ca15044a58729091a130c1be851705ae1f3c64348a7994a136c4b2896912961ca424688a70e452e563d78b9489b7136c4a54c9989a2326265fc05500a61a0438887150d7218d465f895e89b7136c6244cbf8d06255a5edc6ab1839211642d884489b732fc3968ca512c612342a0805500a200dc3d385c7195a135c26d86a90d82250c498895b0c4e2f6c46b88cb116e17f41d68cd0997f1cb46528963091a150401b80270056150c65f873511ae232c45b8cd70d521b044ad85fd075a32c42668cd989aa023a66bc54112d232b43b18c97127532fe4b18cbf19ae256a65fc6210c4e255c4a184d1197d335e3968541007200dc360879f195a1ea464b833e8ceb19d417347cf8a821f3c3cc4cd5806e009c06a4cd38e5e0f2c668c08f0999333e15a836899331cbc64c4ccd8766332e25b85fd19932b444454b0380aa013c1cc840091632c0c4584cc784961c8a5ccc7271731331602a80530d021a0c38786b912bd3296652894e997f187c3138cbe9987092441148f58c9e23d2660c64b12c532fe47a8942997b05a449b48f580aa013c47a4cbb8e6a32e65948496996f1cb42614cb58c962ec2659c6490e2932c624384c29663172c0b4863b0be122064408b3104a532be1c48496995b1cb43ca47d58faa125a655c087051630cc1938c5704f1) (q (ReplayFast.packedGroup 6 0x1d4a5a9c2b90e522d4a5cbc0671ad62e5c1294e2582460d42711c06904a538863488a6e9c3f173434c85f29c3b172c31a85ee96032c041284e1b8d72184a70cc5250a421f925a9c4e10ead23965a988e49c2f2ccc24e4e158d1e00944604e1389a61ca43a94e1182ba31f65c78b930bc231f412a4e0f82fa05e45444e0d88ce165a705c5f10bda07e40b64bd197a211fa704c73514d9381e57888ce9c0b019c28d84989c070ecc5014e018c9229ba6ffc4650fe137f63248a709bf719242f74df985721d6a6fbc5cb0c6e1c9c3094df589160e841c34df3853a1ce26f8c63d0ea937be619898a9bdb187c2ef4de389da378a6f5c63d14dd37a602680490b39379e27a87569bcb245451c494f929e010a000c0090002218a6f1c2b90ead378639287989bbf1b045374ddd8ed21dbc51f4ddb825a1f2c4094dd98a420e4424b4bd780ce2f5a6ebcdd705460a644c64dd793220a744d54dd585220a1c4c648e585d623926e9c7690ece27326e8cdd11ba628c42ab8a209ba7152c2a78a1e9ba329345178547147d373e0e6867a9b9b12b46e5c37509913726227845907fd371e1c084c89b8b0c7c177834e9b8712e46e0c087130512f604384bc9b7f0a4c148896e9b7b296431789a69b77043c0a04db9901619da6dbc04108aa36d633f889703a536ce31f86129b631d8c3af89d49b5f116422a83869b5b1d846d5c75f146d36966d28da994d61a0c52c4da7822a03526d2c5dd14b1368e34185dc9b4329943418a5294f317346758a789b3f269c6048a629b3b11743708585807a16222c0c585007e16026cdc6eb0dee19da6ccc7630eba27726cbc48b1225365625c8d9398ae09ea6c8c39907f1363e08c80949b1b174c3094d8b82de09c2011c04f00453626144828b12dd29e624485cd074210542578677112e145434b8a789b0f021c4bd4d85895a03d42534d83807600dc2c14ceb8a8214dc6754d818ec235fe3b189cc9afb07a433c4d7b86ee0e746bcc677112e1a9a6bbc8710be533ae2818539112e00ca669c26d04d607dc0b74bcf89d223c6321875891cb0a5446fc15d04a123362e684890742232e20a8386918b13a4451c64f0eb1225e33b81ef0cfd223609582a106a921c60f5816c90b72dfc1a7484f82b6177a423c62519d520762e98bce9033123c6694019808e006200bc047002d006e023801a8033002c00c40178016005a00dc00b0035009642780248003213c0004817909e20723f0c84f0fc100d644b80348f93225c3e447e9918a1fa23e5c8c50f951f1646687c48fff23343ff47df919a1f7a3fec8df0ff91fd647287f4902b239442347ed91e21fb2406c85b10191fde451888c8297232c0a5444990e211220a5c81902951fd640b814a8fdb20540a540358fee00d23f4c7f5006900963f680248fcf1f9c01247cb8fd20092000c7cb00011f263e480008f8b1f140004c9b8526326a630c63118c12da63118b6895af003456b4acf801e2b3a5ecc29f17b12f160298bc49abf0aec6af4b618e562d825b1c65116c5355615d8d5495d7189463d422b809608aa1dbc5d115d508a60258228825b0124096406d800a01b20b0c00702c1058e0038162872b00441db400980120e521c9c009072500660018018802f000c00b446b809a11aa234c04d08d1006e001801a80d700140354d758c9e31aa6b9c1eb02e535c61568afa9a870aa46a14d0b80aa342a5dcc63517712c163978b04890b0154242447f80aa11fa241c0550905120602a84808487014c121424180a60902123c053048d04fe028813e828b01440a2414780a2051a0a0c051028109160298244828701440a14d3180a234c26b7c6510eb1326e0438c9a9adb05940ea4d6b82560a5c1a84d4b81ee150c69dc0310635349e00e80c69a4311b41fc4d1d8b8a16fc09e84fa9743104c33b4b6588ba113c389491f8e1a114438a4885882617443668676865f0cbc19a8d408cdb0a14560432f8cda27dc197888514250cbe197861f128e189c3118a171432284411f82b70f5e34a41b5871706160c2401986a117a21c52336c66d110b221450b86c10d7228743b28a1491a706841fd484d803a0322336c32f128e3484336830b0612286c019861f142e08fc23c87150d26234a336cd2114262214197861f128e213450c8a170c4208fc508836f1a3a0dac15a8d4b0e3e0dac15a836f1a620b8c10c88d50cda0d0a426c2b710992216690888513ee247c5098ab11a812d363978b4c95bb1c9c5b2491f865e187c4a386270c46285c50c8a11047e1c3415b86a106160daa442cd27110a0c244a3830b00663484197861f15b922de3978ba0910b349c690832f0c3e251c1b582b7056a286448f88b71109247e30f8a13142e188448f4d1f8ce2145246ac39b0bd920ce46a8832917b239445e4b7781ca0db256ecd25142d2ac63958796928b1c943cb491f94221c3434889059436234e3af8a14910b22146a548b78e3e1c6c6a748859a3e285a41dc1cb044120c608a82e0865f286c3ae832e90171a4c34a80328fdf1fbc01a434383de0752197ca1d1a420d0c50c890513ee2ac415a82a912f226bc5f688cf11e222141978a0f16ee282c6018c3307661514509872b0f310cbe1a18a19120a27dc50e8ab1056a25e415489af17da2364451880b119e23c4442883b11a6235444f88d7119622dc46888e51062) (ReplayFast.packedGroup 6 0x17434085ef0bc6262c043809b056e04944d38a0902fe0e9c13d8a1d107a019c597849a8137262c0a6838904fe27d417b809b04a2287441783a7120220aa2f1c717003229643a3805d0d0217bc0a68a77049a1c9c531871b04fe0aec15c89a710e227d40bf82f704a220bc54b8277063a0c7c4ee82e705be07dc768405d80ba29c20c9c0d10a29017653b8ec507121c9c5318729145e1d0c3a4871904fe017450483b3024a27d42f182bb134e05fc3158603116622e45978193162a1fdc50e849707b612dc28c852308c215142df8a4c8bc70bdc1d9898b010e026c50e8193110e12ea0c9c2f716ba2e4c2f18d5a824b1ca4517872714c60ecc762838904fe0ae415b898b134e021c0bf862b002a09ec3e783dc80bb006452c8ec507121c9c5318729145e09fc1d38a1d00ba27d415c82b71316269c043806702fe09ec654849a80bb1ca45178ec5003229641d38a1d074a29dc1c4824d0e4e298c3a387430e921c6c38b827f12da0bdc04d898b0576269c0bf805d00b601a43ef814d10e2094441a882f024a2dac54b81d9044e09ec13b8033032601fc18e831f0026277406080e505cd1f7e2f786910b931d7c535412592d624b448c882f106e2a5c4808b3904f609dc0458323092e146429585230fca2934543847d076a16fc2a284b680bb09fc02e409b80ce0176440849a803329dc76283890e4e298c3948a2f0e8e1d2438c827f12d624b400c82b7057627d44c582f7010e026c02e8253106a20bc5618a97120209ec53887df0bba188c2fc8a09024a172400987db1d823b241ba8a4d10a711f41ff47df94ee09fc3938729145e3b141c48019056e27d415d898b010e0bdc38c874914c6026c02e8253105e2a5c7578b9310a624040af818f12d6246434487df0b9220ae6518a088b9309fc3938729145e3b141c48019031e0f4400d812584fe1c9c3948a2f1d8a0e2400c82b713ea0aec4c5808705ee3934129406388fa172202ec15f02ae0bdc4b5892d1232016c033806300ba2874255882b11d604942f1482b810e25ac4968919024a178c473886f107e177413d85f910553b4e3b08a3e9d93153425e482b8fee300a2f1c5190ef104963448a9c813728bc0438a7713ea0bdc0c78a63071209fc4b5892d1232094441a882f106e2e4c5618a971712214c2f185e104f63abc34586890c4606043ef801b01361f8c092805d0f79049613f809e8137018c092809a8fbf0bdc3ee87df0fca20ac092822906a90066531896b125a269c0bf815d0c4a395c45288af15ea2a5c4128d9f0bfe09ec0cb83b3076a359c045808700313b16126872714c61d1c3a1871704fe29dc76282bb0572269c4fa817f1d920bdc128883516d62b447058a59108e189434081950bfe29c411186a90e193b46074831a9d97021c4c54ec9829a05747644ab5956a20f2764c5f114b13b1638c874913163b143948a2f010e1c9c531874704fe29dc7648eca9d9f27d418f89dc9d9b1c6c17082e703da0c6a765c7470e2e09fc12a8253029a0bdc2f889f514b20adc0ae89a69d9320bc41b8901171212ec04f83ad0766004c1fe8a089d8f0b840f682e69d8b016c03384ad14390d0e5ba82e5042e0d0a761c1690bdd0bee17d812506a93b0613c8eaf064a1fba75fc4890f8e14c475ece611d77105428a4eb98ec62a844e74a9b82ae2a6a70dc5d11c353ade1558afa9d6b148c6264eb38222023a758c107150d3abe13c820704f53ab602e82529d5717a42f584389b6b1c7c6da4ea98c5e1cda753c6b90c293a0e1c48e829d4b08f41b74ea3847a1c42750c06717da2b6656c82529d3f12e462187388cdf05343374e9d80c21f1274dc0a11d3320344474bd5852e2f523e3c4890a6212aa2b6c7270f8d15a62b6856900853a5e0ae81969d2b014402a84db0b89066e0cd815d12a90e2e1c583da9d273a4c02880550a821722749c05100aa171a748c011001a12ea00cc7ef0fb60062747c02510ed2a3e26b8a8e9d1b1c9c31e87589d1705e42ff4e899cc212ba641cc830b3d3a1e15f80c89d0b04a407085989d07016c2574e81890e13442534ac7829a2b1a73fc4d50955228e27a88a29cfb0a6c5ea4bad975a094a73dc4870912374273cc3a7095938c614b8e309a8b13846a248f189ea23c25e7c727179d369e6d385149cef13a47254e758f5e29ba732ce650a1d39ce34885ec9ce31ffc0364e6f83da19e2736c8710cf939ae1758d6a9cd300541ee4e679cc21452732c1150a29204e09687e91025398e2ce841b0b31398607380769cbf11941d783de9cbb1a2c4274e5b8c5205fc54c87369cb3109423f42ef85de04ac1a84d61926e010a080c5231ac1032e24384ac80b3040402c80ca9caf18942f04b3d967a094a706c5271c19395602b84b89ca711942ce43b9800a000c1dc809e9ca3103423f4e4f874e17d2726c8371712027a725c3a7094d39261d084a69ab7356c2554e479c6e0b1c6cc4e4580c21262721c7570c9e13e2720c7270c3938fe3f78a871c32313424b83910fc6017c3e04e3d8c7e22da71dc54f097138e62e585cd14861aac5224e378ed229da71ace1917c92efe32a8a6e8b2b20dc5c48b39106a21b40338015071e2ae45df859507c138ce00c81969c630bac5cb4e2789ea389a717c8810931066e023804b033538b61028209032938ae0308c4c9c530e3c24e4e278c9e)))) (q (q (ReplayFast.packedGroup 6 0x2c7c4ad86350c82255c499838f092e2cbc4688c12963f31bc0838e9309e2250c4b48b1f187531be4b4805500a214647e385c49877014c02a87110d022da466b8956963f041c74984f112863a541d988990c3e13cc4b2805500a2013c3548ccb0bfa151445988b915a2171459787f711ae146425d873b093201fc13f805b017d22664b4805500a6322c38947f980aa014c3608c6e820f24c408387f9163e25923fccc4712da2f844b48039006e00ec66e8c3b1f99041e5f0805500a21fe42a285c519ba32947f18931119e240427f8a970b1a259414981068ff3233c4808c511fc51dfe24887228abb1f3444c855c820f246c022808718663abc5608443020e1fe43bf4fe397c23f8a7f3c51f092d2f864b4875d17c1335647185110e46092466a4fe39fc625a27f2c9330e6a05a430f81c49fc73a546434fe180f209ba7efc24904dd3f760a685de9fb710542874c35852630d439d4fd9952e2b02750c29f1d413f5e0f0834e9fab1cd456d85e09fa71a0c2ef4fd1871e250a17fc2ff1a29310e62187349f9f0bdc1294fcd8ec2253a7e5c0db1d1f3a3c2344fc990ea11a27e3c039006e00ec291851f12a615944a74faf8a8a151c7d74fc58d063eea7e1c74f03853f064b18fbf8f4231227dec18d037d3eee2918b68991b015402986810d0632327dcc6bb12bd2fa6029805117d13a564a5856b1d293ede1b8833506313ed6028804f006e3ec27d9c3890bd9186e38b861a9c0f381c39c4fb1812a031a7d7c50f129d3eb603984aa9f570ffc7d4c37508013e9e34b839f1f4b19dc22d83869ea708fc3864f418c763d02719c72b1ea505464678a9704f6022404382770206235c5688b6b0bfe0ecc6b3805d0fde05443ed8e328eff1dfc2ae468d8ebe2d745978523092e3914034868d0ef13e7e136826901e63e7a7d1c24904d23e86186830f00653e7e0fd80329f3b1f344644f9b83a20b7c10f86789f331c6c17082e701ee07b40194f9795ea17f27cac2b10566007a7c9c30b01a203e27c8c43701ee00ca7c7c2490fbd3e3607280d69f1711f427185be9f1319047c3c1850c2930463448c109f0b15fc7c1c3390f313e0619b879699331e9456e4b0599322c147bfc119011d3df62e8871b049236d4215837706fa184c30e818716623d0632086a691832e4c5ae8b2f05320bdc7b08e450ebe34547a08e230d1b079454d8421004a23043464b0780d23ddc58384989ef724c40214f79850209da7bbc1290a4a16627bac0f300ed2cde0af8b369ee70e24257812b0e7223645c4805b1eb138d601c80370076122425b8547129d095e033812b04ae028c71a87dd003530ee02a80511875150639085150a82145a7b8c0f701d60b8a7b7c4eb00ed3db607480d49ed707ac0e94f6981da0dba7b3c0f102812aee55d826e9d630a1c580443f887e3ac27b2c5d10e5618727b1c72f0c393d8617b877895370e4454d4f5f827e17127aec5d10d72185a707cf5f1eba38b470744438976110c25c4f5d8bbe213c7ae4e0f9c1e2a1c0ca81e10fc938b60be8e2d0bfd2fbe25c8bef01393d7e0ad8f5d82a22a727adc15d04a93d66043809c965319547a8449b9652126a579c06715e53d5e32b875a9eab17443678ee49ea71b2c3cb4b3785fa3452579c38f166e2bca7a8c4ef0ea5095e179815f04ad3d3e1d98f4d8a8e12da7a5c577098d3d2635d87969e8f11841fd4f4588ea1c2a7a1c12b01393d063b88cba9e7f13943d187569e7b151c25c4f3b871e3ce629184969e6f143c79ac45d0ced3cce36885790f3d081e3cf86eb0f31080610382009e630524128420184020d3a235c43d08d53cbe5978ab89e5b04ac6258f2b8b3e10fc2344bef823e2fba794c31d16c13c9e3d08b989e4b1eb45cc4f2386760b7a790c2f304a207741a74f1f8f321e7c36087ba9e3b1aec3dd40cb89aa032a13ac6410c29064614088e711da20cc41f87d704a2064413a4f1b83a219fa78cc21f06893c5e0e8833b05cd3c561408325011609e2711c2f51c452e0639c8b8106a1310e6218bdc9e271fbc41382289e230bdc03385231c5d394e2a68e528b2b019c2ca4f0f813e301c13d4f0d82fe0ecc69c4f0b8f5e19543ad4af382ba18c45794f09830e1852783c1870c393c1639c8f03988612ea780c489095d0c0e1818ca98f96212a2abc55719513bfe38c87569dfb211413d4efb8e321e5277cc08b09713bde39d8ef5919e2a5c13d4ef38f96212c1804ef18426090a777c5450f3d106e20c841b092d0376776835101ba036c24c4eed81c6037c24c4eeb8d521e02774c71b066a1eac773c5650f313b960e886789dc70c9c13b4ee1892a095276fc62f053a308e0ae8c230e6d3b7608d811505c516560ae859504a93b6e0e081c5041e091276cc2bb0ead3b5e0bf819491bf0bdc46f45c18b8a1d2c2e04c3780ce30dc6194ed582ea34e2768c12b17ca3b1658385989c9b0cd43d2879896672ccc24b4d5b87222a72664c7210286042443785109953210c3fb8c329947051c09f85a7021a1e62440c0bf10df043c0a142f98d160be43bc482b82be177a34cc6990d2e00ca3efc07304d51f3e017802d0d49178e25d834d9992180a092c17f010e0ecc31580151806222c4478b6b101a21140cc80a1069a09f204dc655080101761da8a8880333b141c4872714c61ca451787470e2e09fc53b801914b2) (ReplayFast.packedGroup 6 0xa1c4b4808512622fec15a8933105230a25fdc05300a200a40138fb706e520a65c78b8118f50c0615784eb00e62132042c301010a1dd630f87f912c50216042882882f71c944718cc50e450216174830112d2311c4b6810712a602144ad817b1586235c60d89650e4a337445688a1007200dc01d87610ec61dd44a7893b17d224fc09582f70b3224dc2a28bc589223352414c30112d22e04623896d010a256c0bd8ac311ae306c4b2872511d2238c01c803700761de414f876312761c8c1248d61050a20a25c0cc4712da32344b14829807600e401b8d611052311c4b6810712a602144ad817b1586235c4b48c1b12ca1c9466e8301115e1f5c41c88a51236011447c8be9127e04ac17b8f111ad60d54756825104a6251c18e8203064a055c02d8cf10f2e252c354805d1f2d20a6623896d010a256c0bd8ac311ae25a460d89650e4a0c04014802706360c643af833512be31543cb430182f62b0c46b808512b6311c4b68c1b0fb2259214fc10712a600e401b803b0a46147466b894682f702144ad8c4712da041c4a9896312d205ec14f87a10f52259449f86210e6a0a9446d87d7060224ec413c31f05dd0c061808c4712da25a40bd808512b6258c14f87a90f422594310810712a63094341895f11c6209c49b893f19ca3f541528249192e1c8c7b98c12904f24fc4b482f71d610a7e4b48c4712da32346f687f882f725a44b18c4712da246c0228039006e23e401d817b127e1ea43fc861f104e35840ae815f02ae24cc32b865912ca250c39a829f182223445c98d650ec61f8c49d87bd17d20ba4756482792d2311c4b6817b127e258c2ecc7a9045323841838be882f70534042895b012e311c4b6810712a6246c0228349025605ec38d872d0e4a252c4b2828b010e188439a88cf11b2236c4808b890fae02745ff805b0bb224dc136826f058a0ba40c78b8106aa08a41018325104e1fbc1da8ec88bb305ec083895312d2311c4b6872d0e4a02144ad89650c421cd44688b5d0516252c4b1830117f633942ec8f610bba14647b9417b988e25b44b1830112d22fec672810712a604ac4718045007200dc47c803b178a1c8c6628d6102ba057c0ab829705ee360c29385290fca20a41148855106605ea6c1c2f7020e254c35d8f6111d623b445087d706a20c74777859899cb041c4a98039006e00ec24384891296360c4a78547122a14746258964998b09244704bc592c6311c4b68bfb0d760c04471803900521a0433c85d9126e365c12481d28bb3258c623896d12d232343d08965020e254c2ec873511b61f5c4688b93054a1a24345812b008a23e40ae82f71aca2f12114c35106aa080c1144bc586a20d543f28203105208a25b8c6bb0f522a7619a87968603251c4b18c4712da25a418087a1191a1fe430f86551fa217723fccc4712da175c02a80530e261aec5e24301928e041c4a9852312c602144ad8c4712da011447c89651836234446c8b2f11420c043458689191a1ea449f87f90fca21d455c8f2c8ff30a940328c4c8603041c4a9808512b6306c46c88a111a22d7459786210a46011447c8fbb0bbe17743bc839103c61d8c24c8be500ca1f943e5887510963cb4180417b9236011447c829705ee3ab46b28a9c82ef0eb40838953007200dc01d894b096e0dfc1be8fae810b02144a18ce5010a250c623896d0e562fc44718d4e810b258c0bb810712a6311c4b6872b012e175c471805500a6013c01c80290d8204844b2817b0f5224fc4b482a50e7a23444678b8f165e240404289330c821c3c6008613198a0eb42ef814d038a0b047be87f915673cec4a347f99c6a2aca2c9cbff0bbd02160bb817b188e25b409089650f5224fc152873d11ae2dac4688b2f12d2021400a819702ba24dc2c989470ec61d7c49d895f0492122c5594593820e3cec4a9417b988e25b409089650d821cac471805500a600e4389864112663c1c1d68015054e05dc08389530e76235c46788d910da24045c483df0b260f2c4a54177988e25b43168965024f258c090c7a10ff10216623896d0e56238c0ba80850c3e2fc430a4085988e25b47f1810712a62dc44a181750e56238c02a80531fd2187430a83ad12c6190431e893312ca05dc0bd80150e76235c46c886d17120f7c2328467010a02840958121127e1a043d48710810b246c02288f9010a02045444121820e254c39d88d1171e246c02288f90242049c543884f0fc9164e04384bd0b26028271ac10712a6121c71a894a9fd3311c5f8896c96e3238c623896d02ea2dc44b14fe385160a3c149893f126632644b24b718e561b045b84fc7891612aa5c6c27b171a065a7dac5990a361dfc4a74eaf89da3a32754c09b06ea0ffa74ac3911975152e0838953007200dc01d854b082a253a749c423083a167a6bdc2971e21335e244894e993f0a8c7544c6f851218940bf85ff187722ec4228ee2986b13542634be180b6094c03989368f871f0c114410797c2041a461c8c30fc5304e396894a8b170e846bd4107982625a402a80510b8a041c2b28c86820f258c08389471d26133c4a58037007601540288c130b8a162c272896509c6250c27389310a8a2f7c61a4c13820e251c2988ca497bf01540298c9e820f25a40838c86963f1ca47da489980a2013c013807d0191041e5ef896318de041c74984f312ca13c44a188990c3e)) (q (ReplayFast.packedGroup 6 0x1ce44b6895f129e23445ae8f610ef224fc1748be90922105441187830a1d02060908947020e254c291802b004e150c4718039006e00ec390808112ca33146b082870e7223444678b2f12021d843ae875f129e25b424b895f082a143c1c483870aea05da040ccc50a82041c4a98121128e148c042895711c600e401b803b1ac231640c8893100ce118c2f883891c2e238c2a08c59010a255c4998191126204844a3803b007200dc6b084630be2041c4a9829b1e22019c38d8523123623e473e889905fa053c0c38be510f221fc4418a9716d620341cd83751286186400a895b013e18ac0bf808104ee06643e48203105a08aa231c08518c9064601d8039006e35840908947020e254c2918463127e3d84473887d10660642231c2b90e810646090802700fa150462c803b007200dc6b08933128e041c4a985230056150c042895711c6014402782830e820ae449f82f71ec20564711825104a6053c030819101821d4465785f0832323ac450810712a6246c022803711f201fc056809503220c9c191832512da1f043de8a870fc6118c2cb8721020e254c01c8037007615142a48cb7129e2c0e1be850e8e83009c03e8051009e00dc3a045418242251c083802b004e150c2a04899850a319a434c8cd0f4a0adc5fd47419132304c05f4541807600e401b88cd1ac21c6c390810712a6148c042895711c61d743af87610ec625b44af894f127610542a0850f05b615142ba867f12961e1c61f8d29057624c2090c08512ae00e401b8027007604843a0896519ba23344348761129e122403b8af1874212ba559c18d038521a604289570ca221a2466c08512ae1944029804f15651d06090808512ae238c01383a109161d0425984db094e12bc26a807702d22c0c2f84741891602144ab83a10e66048408388e3119a129c257874102d201cc2f8865309f91d0604289570742122c46684af094e252c3a0895b0242009c03b84eb016e250c31383b30e6a235c5688af1160719344b14af18e82256c0908053009e070c0ba8602919b02144ab83a10242238c46686530be22c0c2758931197a2c7c57888e6963f14643ae8f610ec61de44b6893f12760ba464b8be8919b32943a0808512ae00ec1e788cd184d2bc65c18bec956705a45fc486989da0aec3ec429f8e561c8a090c93302420a7c4ad8741810a255c4b18bb9184d18061938f78853f02144ab86290c56259447a8942824304844b2829f12b624cc148873711ae2b440428957007200dc01d875f0ec230244af894f075a233214fc75d12da2fc401c875d12da1cac471808512ae061c62f8614824324cc600829f12b6258c0908c86853f258c042895711ea250c269894b076617dc559893100aa014c3248741053e24fc3d787550e2609fc354817f0c010a8677e88ba853f02144ab864911ea250c1d98ab31262005466e810712a60154029812b05420a7c4b687a10e261aa42fe88b917122c7a14fc10712a60a8409583b3002a153c578889b100621a42cc80a307ba0a7c7414741810a255c324805500a600e401d87250e822e02614c6370e4e1d62600c0850ff2255a5c0c7150e261a443714b1f99ba028c050805b010e33c44a54ab3810a255c27687f992c6192466f8c868fb32c7c3ac41898f5e37e2093c7250f4a378a042cc4712da06243ec8b81031202144988c4712da041c4a98039006e00ec4b481271ac2258c09087f90cae19544ad893312862bac4568b39180213b45594c01988e25b40c489630242256c3fc8655128625a45c0810712a630047dd894698032e0401d8039006e049c6b089630ff2062432b8933188e25b4090895b15d622bc41c815d0e4a33747e3875700b609fc12a412792d22e04623896d03121c940428931020e254c6478b1b128e13d4291894316d2049a5c0cc01170225a2609c4e10129049e093895a98033f040c44be199520c12414c4eb095512761c7814d093a016c1384443820e254c28c8523053e251c03984ae8313258c4b481890886238c01c803700761d7c3b0895f129e1dd620a8d9a8887110c623896d00aa014c34086831f721c3a221c9650886311c4b681890f5224fc39a88d117262d745c780851262041c4a9828d0eea1de428c8523053e17744a3838917c212ba3bacc4712da06243d4893f12ca0a34221873511a2238c01c82f7126e1dd44998c2912b61cac3608f088eeb2e3c22180851262014c02782af1fba0712221c965188e25b42eb861f0c4218b44ad894312c61cac6008229877e386a0c4c77512ca311c4b68969088608a449f882912660a8c39e8c4712da233c4808a97105224cc1518039006e00ec614895b0ebe1d844af894f0312304a614c17f1a220eb40bf88d715a217fc22288cf152e311c4b6891b008a00e401b88f900761d840a8827b129e252c03f848d10b1304e471872b0d9618743ca83ad0a8a15d425b894a831305d40c48277063a38ca414c28d0e7a23444678b8f152e021449882af020e254c5c0805300a2013c2ef814d037605d413d807f017e016c0398eb5128d110e083895312d22e0404289311236011401c803711f200ec6b08287105224fc17b873511a2233c5c78b5d17262a5c48085df1ec2057c28c85230a4e14a414f87e30f961774129894710020e2402d806d0952015c26a894b08863b02414cc4712da00ec01c80371ac2) (q (ReplayFast.packedGroup 6 0x9c340808512ae00ac4a1865300aa014c4b187150f52321a115c5d912d2041c4a980270d0205dc4a38523010a255c47185ed071232e401d8039006e01946f98d6082ef00ac4a1808512ae238c5d8406582ee25941158065045609fc0158943010a255c029804f02d2194c0e24177845609fc04289570056250c083895319ba193c6ba894b12d2150443c890102ee02144ab802b128608ac13f8d751296193c02a804f096e0eb43a4422b810a255c01589430a9608ac49f82ad1aea252c4b4864f0a8221e4480874111c6009c34085ed00aa013c1ba874987fe13d46284741810a255c01589430a9608ac49f82ad1aea252c66e810712a605de2a78cdb02ed08ae115854b92ca02144ab802b128625a439c88d1165e33042a0c0270d0200ac4a1808512ae238c2f6854b074e251a115c08512ae00ac4a18cdd11ea193c4a387411296150411588a3126225a40bb8c3d0a9508ae11589688a83252c04289570056250c3278055009e15043a48faa8a83041c4a982b3126204ac04289570056250c47a89470c9e33744718969004e152c3408b2f0bde227412c85408e8302144ab802b1286193c02a804f09ba0e6c20045d9810a255c0158cc11285152e0428957020e254c47180270a461a047d984968a83041c4a988e3007200dc01d81771f69048617b804585020942015c04512ca258c0158fbf0a8101164b1802b0242041c02a80530e66011430f854b0f6e1c52022c9690bb2252c090893f0e6a31244678a97008a0de44b1802b010a255c02a8053007200dc01d87410e1e193431a893312b60dd4151817f04f601fc42c8fcc8e8331244b48c8b12c517664b48c8712c600ac042895700aa014c2a5873511ae2b44615870f0c6a256c1d986030a961cd446b8ad1010a255c4b1805300560154615870f0c9a24cc31a817f12b5152e4b1802b00aa014c30f8627178e1c3a2a4c32702fe3de226dc1231809048601581211842136c0904541810a255c02a80531965136e042895700aa014c6598962824304844b144438e5a10fe2438722824310fc49b812112d110fe4b48965010a255c02a8053004e1a0464389630f522f7c14387110e2a32fc39e864d12b6235c4998ad1183d0f5e1bb850e844f0a6417b8d1483232c3c27c417b90e20b7a022c045010a255c471802b0bd901160428957008a31144b24177820e254c01c8037007615142a38bc5129d01463a880c0808b02144ab8c5f12c601144a5895b0766187c04289570c9a24cc148873d02fe343a022c08512ae258c324864d12ca24cc1488963005602144ab864912ca18d44ad864d1266187c4718045126e17cc0a6817702fe23dc028872d12da1cf446b88d915a2228460a895f11c6041c4a985ff0c061aa41eb86770a96165c221896880a3014403f8ef680a302144ab88e3005617cc2478051009e1c8c1308259017d05de042895711c600ac2f9814d12ca24c400a8b6c808b02144ab89630c92259430f873b11a22e4c01584b309b6238c0228947090e17cc56384ae808b02144ab89630c92259431a895b0c3e1cec4678a970c9a24cc0bf8277063a235c5688045127e312439687a902ee1e5a015c68100550116042895712c619244b2861f0c6a256c39d88cf152e1934499817f04ee0c7446b8ad111a23b8c4b6804502ef1aa42ff40458e5a041c4a984931236011447c879f0aea25a408088c0805725a4013c963004e00ac090c75d0bb225b2040c649161901961488932804f05dc0c888e717063254040822b11c6009c4a5848f0e45009e0158121020e254c4a38523010205dc0c888e710fa222447588a111da1f5c1158027007200dc01d849900b61d744b6806504d60acc49880871e7a253c248817a80cb041c4a988e300a2013c01c80370076098c3918491129e151c79e8c3319c1009e4668933127e251c08389531236011447c802705d2150413682b3126204ac4468499092e167c2cc8351044a089c03284190fca10fa2a0cacd128d009e013846384d209bc1598078832305dc0838953127e00ac0408121128e148c4718039006e00ec3ae87610ef225b44a7819112ca1c943bf419185d2041c4a98523010a255c4718739189a235c467805b16d62a5c137814d02d224cc248829f12b605fc3148195069609da0bbc10712a624fc01580810242251c291808512ae09fc0c8877905d209a40b48176832309fc49f808512ae014c02788e7170606444b282a31fc9064649f88cd02ef0a24499402b807200dc01d8d61005605dc140893e82ef05dc01d8039006e3584141893310d2321a0bbc03b007200dc6b0828712c900ae01589650ec624ec0bb803b007200dc6b08121128e041c4a98523110621f441c88e71ec21d7449f896d10d21e944998be917f60ba415c8e7d126105de0158965007600e401b8d610242251c08389530a4605dc4738f61127e1d744b687a517f60ae45f341778056259401d8039006e35840908947020e254c291883302ee2f9424c84971262016c1c4819084571c946434191807600e401b8d610e8202144ab88e300a2013c01b82b9127e025417b80c104a21d440a685f082ef00ec01c80371ac204844a3810712a6148c5f2802b12ca02144ab893109c21fe2015c8e1007600e401b8d61020e254c0408121128e148c01580270a8602144ab8039006e00ec3ae875f0ec2) (ReplayFast.packedGroup 6 0xb927cfcacf04ed3e66019840d19193e5612486790d26202c4b6c12d12d93e4610d83449f13044404a4f7382ba0a540cb495f8f66257a458c621116217fa7b2c4911fb53d5e0be86af0bfd2c2e11f8641038505460bf88d715a217fc22288cf152e054413d82771ace0e540818b0a9e87122479fc3770a292cf6257805b16793cb6388870b041a07a432682409e23202c5414f09872e0fec2128386899700cc67284ca96e711f45b94f0389c639f277bc6cb0f3d3bbe38f826c9d93172c309861d0c76061a75ac16504e1032e03980ca9d5b187430b85cb0cc53a3e2e5863b0c293a0e1bb83fa9cfb172c31c8bc492cb13444b24e5d82820dc2725c4ad1b0a01da6c1c039078e360a13ac6c104e938d617b83509c2f08443884df5823611746f9c21f007137b6389870b03ea09026e6c6c10f521e6a235c41517f50f86077813e87bb0f7423583e0848b070c0e081f10489371e368879e9b73281c3af8a0091ef0a9c00a88f6848707c41214db7804613dc0624d83968e123c2664d75878213122dec023018a02fc2de84f696db159c5b64d65987e021c63387490a461494290886902be0c0a1c5c41b071533de7818734899701bc13544c5898a132a678c7050dee07f2672c313062200ca66eccdd0a2133862448bd319bb143c068840d00652c6e5878b1b09ea197a66dc7af19ed335e39484d319613356149828d12e90a964c182a513d933463b6876b13993316274865519bd330600f83f8997f1b5c3cb4cbd86160c240194cb3890e28b424384890ec2287a63fc26918fe09ba657c1e71fad32ae16c8be6933b26744cd8629149d2676310862f133932a652b862f1349329e524851b1475009e0138f90994b009c7ca4c97804e3e6264ac0271f3d323e0138fa28ad3009c2b44699804e1a62646c0271b712d1e0138b468d43009c3504bbb804e2eea405c02710152bb60138aec95c7009c5714aef804e2bba00fc027003d0086013802095cf009c5734033804e00ca554c0271551322e12882550bc2037c21087e6990f18840af85df03ce094263dc63f0d860f0c30b4c65947a1d9c53b4c5f8c42177262cc0270a7214dc0194c5580e603bc07887df0e4212aa628c1f904dd2ade0138ab69893009c0b48ec30be210d47cf481182fe290a3fec7170e322f12240c5c30b8e10bc240412d804e3e8206dc1fb03f209c204cc4990b32395406d8099025a01ac3fe8810988f165c7428e8e974f130c26684df011d2b360758acc9093023c263848700f120c608d8830904b0c9c19689f31ae2276a0efcba71cad0656141817f0c4a05742f088a5115e2bd454b8825107217fc301827704f638b40ca825104aa111408181df0696037c3f78848988b1c6c38f86191b1a30de10e81868a77009c29d853d006530ae2488c20984f153c6554c21982a3b4c53b4c158eba1d9c51e4c1394de30163ae8a70980329c43b38a3897f719f433b821903a52fe65f3867a97e31c5c3c7867697df0c7c5f6c28d194d2fa635d867b0f2e2f9e10b81d297bf275c3b78a38978f2e7c4de4bc5804e0e9c72585ed0be2361421b81f900652ee63928cd0974b05fc3158602973f0adc3d78f56970310440ea4b6d804e10340198535019e1442599c7270c8a185258fc6d70f3d2b3608880d4958f05340fe4ab58c6a185254dc62d071e0f6a4b6c0d105c925a631089b892cb0f0426147d58cb21f524b1c17f030205824afc13d0b8d256e363879492af3aa401381b7003d254e15d884c9297112c72c4947890216fa4a1ce47135124fe38681e9048124ee01385ab0276202c388493789b2130a499c0270caa11f42778f0b05720adc00f8ea89263151c2cb491b93a205744c748f98a2e143c07580d491eb00b42a148278516209a3e0ca1313721f04521451f8202283c28f8a3091e3291c50b8fbb1405238e3d08a6e91c310bc2a148cd88961094241489986ee145c28780eb111b10cc2a1486980ce0a5c7a1485981e60c6a427c6d10f2920b636987969057087c36e4813810e019c1428ac1107a210c5978b890fee126428c8bee8ff32ad456047d9803a07123eac01d03851f2610e80388f8326046bd89ea8d1b093c346459585361652202c5d508091b6e343882a84571c5c115461b804e039c01946178c36185a36cc6d900821b6a346c0050d1916563188594800f001c54d41258512049202ec01100b910162028fa68e930a1461b47418092204a2c5c37b0b1517662458dcc82b30a540ac454b8c4a213a2a0c45d1b6d08ae38e8dc682ef189472e41078e5a2e92042c6c51f11019639388f080ab1c9479f40538d963d9200cc7250031010e2e78df4807708540e94039804e010a01bc027173d00ae29187d4805329dc71d8a2c804f00ac4a1808512ae33044b48029007600e401b80651ac202144ab810712a6238c01382f70d0205dc2f785ed128e013e0a683890a462ccc0224029807600e401b80651ac200a402782851261013e014827f010a255c015894300aa259432784f50fb100a6027805512ca25a4032808512ae00ac4a1864f11c600a4013868102da17ba027c08512ae00ac4a1805512ca23d44a3893f056e014c327804f038a053401d8039006e01946b0810712a6150439388a312d224c42918bd680ab08ac499893f00aa25a22a0c08512ae00ac4a1865300a6013c01c8ab280ab))))) (q (q (q (ReplayFast.packedGroup 6 0x159453690730e6a23445c78a6f0bba3efa85fc16504d132c62b08cb0a17b08cc1b550bb84d606cc13750b9864e2712858c50f2162145285bc3770cc21ae462e50b58e6a233c48090b30ec6271c4e58bdd13a542ce5168a6117ba281a858c115201942be535875f14ed0c864ed832113e542b60ae89c0a15708dc38850a98af600e2853c9db14e626944f98291063e41a2852ca5514223efc65d50a1942a00ac522509f9b462b0c46b87630e6a2762838ca57140e29845398a2d07663354688504f855a09aa0dcd07120b2124482f837b06ee06e48279012a13b158c22f504f89223694392904e8f13428466b42cb86760cd4392824705961c8a2a0c24902e112166d2878908bd06e624283a10bd641c4248905920be0dec1ba83770a8210cc84f909d0a6a00cc0dc901297b3085c10881fc837314d424885190c3e0cec19a8da50072145c16c82cd05ae07f4391824703721e3c3968fb908be02544de807d0b5a16d40608a6d14de1d7c50a8bd913054276248854301a2427428b509f890a1504219907106ee0dd4248905920be0e8480984910676428c01c844f08ea2fe628b80eb0a851216838849120be0dd41bb854108662fe485285310732121432e909f182541661bd8377092219f480a8a8305b2145c08d9058a14b15045fc82d4a13f0cec01c85790daa117a84ed0131b4b0cec2bc803897f30dec1bb90710a82369462c904517f1413e28b82d70e453fbe14389b697f315046d2838920e20ddc1ba85310a7212942508c590732124482f901309220c7430f833b066a401c8518039028602543838703089e2e8c28b866105b20b340fe814d036a05940608bf91fde3f544f48227136d41160e7867c9b4b150421983ab0c7e41c41bb83752046428c32c83f106f612441c4861f214a226428b853505b200cc54f8da49fdb117c01c4da585ae0b3416c87231b4a257c84f87309b4b1c8c7f987311b4a42747f6821103fa05342f088a515862bd446b9045209e327c3af899ea14b41c41bb83752046428c1bd811b2026405454186bd0071428e19d833d007215e4363845ea14315cc01c505f8236417a81bc1cf206d427e75984c4a13b0d1408b811b0989426e2ba900715ce32b284cca2d138219b44c4509794ce42563af8a72a00f15d4803502f849240ba849d015039e19e433e84130dc141d616c851685ab187c83a42cb85aa0b2c0fe50918a0619dc22e86e0a11f419c539508d9b32276a845c76314dd422628187930ced41de3b19076a0ab124482a50878522396a82ac41520a9421629a8032a10729b4840d0770e6a2344597876320ff125c50d507d943632ec539507b81ea03dc137507981aa145a83bccbb13910d6e1ad835d0b8d41d628c838920e729b465d8a16a0e33ecc81f906fa04a1aec541506d9bae36244f8506b9cb6263a834ca6114e6396c4d250678ec62762832c76313a1418e672826a9c2f087c70b4fff9ffe09aa830c7af1d45415682a8516a0bf044c1bb8516a0bb284465d8a54a0b722b45618b3911ae1cd424b8a18a0ab03ac08980d4a05f04b413745418a8240bc1bb90551bea415a82cc45d0071415e33b867b0e3a0b6428a50558a1e144c38e82d90cf9414e5498038a01f12241eb45418a8240ba7d9d017208d2fe652a89bf0bc22e3c7d9454186ee403c5fc80390922143c1bd854097f3087c6e78bf89cd328044cf8a5b144e39a44c150518ec6274a827ca6914c22f6c4d2504d899a130c2708eb29c6f38dc4ed504b99ca09ba734c3b31cd141263b489d6a08f391c4ee50458eca27b248dc91b1351410e14389c2a08329a43558a60a07f29bc81ec76313ad40ee157826a87df0fbc216847ea073158c01c503782e207f2818ca01200b401452d502fa05e40c480950358c8a1c9c783503395b6368a818c377201e40ac01c502fa04a0cec8094e239c463852816ca7d050227c2815c579205312442875027a04e1da43b289d4a04f27743b68a6aa04b36c44ed876d14d13eee52c8a1d141229dc5318da91f762932811c3ef085a0eaa810c9e905ee26da786c9bd14ba268450189851e1a28a280fc11b02262f4a80ec7b90ead36866d08a6e9b4b29dc52c8da52031406e538876514c9404e7f19012a033269c64f89f4a02f36643b489daa02b087c10b8678a0273fec53b50118f661c427f9cff314e9403e08d81130a25403607380d4a017391c4eb4bab945e298c5d58a08a0130fc4255449b89361cd24ccc0c5018e03b403e481190222662803c48d196d40165ee8a269f7f3efc50850038bc2368c4dd815d133d40066ea87369ff71d747fd4fff86ba0d643884ffd85561f7a7fdc76514d13fe653a8a770e6a369656d8da49fef1e9c2df4ff59bae1cf27ebca7514ee28747eb8a4c9fe71d945334feb9fd6270a7f8c75d14c13fbe7ea8a569fdb1d945284feb94ea269c52c815d1fa9065652b892b12ce29844d2819513813fa653b8a2d0a9e292a7e0cfc114453f965388a290a9e291a701ce0314b93f8e3ae85c89fb73f6c5374fdd949a3ce450e4fdb942e29b45238fd78a4632ea7e8ca2b0a9e29227e6c9a114a629b476f89bc9f8f148c5234fc18a9e29027dfc52314813ee6134826f055e01e27dbc75f14cd3ed614c8e5a9f6720f44688735130e19b45154ba38e562e8a7d7ca6f1f4f1d7c5324fa38e5e13227d0c0d101e6) (ReplayFast.packedGroup 6 0x29bc5298a850ef136765fe83ef045a10cc7df8fd70b0a36741bd83ab0c8642448094d9d9fae16141ba8bfd07de0dec6ce916b22c240d27edc36f0e9a0da26cecfd717fa36745418fae9faf08b4281837b2236457a7dfcbfd07de08b428185e50c6e3efc6ce867720253efe1f786370bca2ff411685030ac63d8e889901297fb0fbc0dc8bfd0f42453a5fed013045a0fbc32484330caa45a41d5486b843208547b145eb8af215ec65f803887df2ff41c4861f1ff23f6c7eb9121045a10cc5fe8ff90a8603dc07a8fd70a0a14640dc83890c3e404c2bc857b07de00e485585eb0756196483e90a520b63efc5ba90028bd70e2430f85eb0736193431a886b204941ce06082c490d741f401184f7205e363c15f80c50ebe21aa7fccfd7223d2ff67eb9025045a0e841cc8fd706f60dd4282843303720e2430f8c9717fa19743318dc320e62ada6e1ce691ff12ff611684a11fae0dd45fe900720252ff60dc822d0a0a31647638249074214c4252853909420e647eb85450712187c6c7916d0af22adc1f786c9215608c40e5886f04420b8c0ba82e917fa19040d581ad212e032439a9071119e24046e14bfd80464494060906d17fa42528b6d0131faf0dec11685030712187c79a90c922be00e48b5857b0a323f5c3ae907ca2d708b4281837b21923cd401c857b22d32a7c62c81cf1f6508b62488377045a143a778c7250f4a0dbc7788796a2cf01e466951658ae615dc01c51638aee1e228b0c45d0dbd457e2b18567007108b61bb822d06f63cdc7d7515d84921c8a8adc0c1226d447688e8a44a2b328a43a48984a2af092418382ad22a545560e5865f0e4e1c8c168854103fa084c1078e40a2a70b7c106836aa2a328044cf89bb142a2bcc4c150f5997a43d4019514f8e4a453a116c37706f63cdc1169024a29f15e42bd8797229b1b2401c4da7805e369a116c22d06ee0dec79b84911cca404c8a5c579228b44cc01c512385a215040fe511ba192404a850c71b05bd08b61bb8491045a143a47bca01133e23dc4c1509f83fa33c438385c4997f1cac65f4fbfa13e4282116c22d06ee0dec79b9024845b0ddc1bd8f37092214540688e6506ea187c8a585790aca00e41f79123045a3efc1cc865d0cc6445e3959072845b12441bb851501a20dec79b914b0aea1594732857900720fbc891837503720e2430f90ab0d9221bc116863f0c821cac30e8175042a3e2488b829f09ee4294011824900fa0304836911b14e6281450c89a3137e27c417b8c60a2371cd45fe911aa22f19045b0837709221454068837b073a00cc7e282d1053d2ff639a88d1119e2e3c54b912914462ff44bf4fc5a28a33c2116d1230a8a0dec1c4861f045a445c0a6914d072e3f1453987352067233c48090b29f8b42948198a6714be281450c8fc5149140ce39a9033200945363648033039608c4388914d03f908b689186c906f60e641ce8661006608b438881a3229b1e0c16887229b871d7c6e1512387120e841cf80332246072c2f586c904621c440fe878305a244d28a5c37706f63cdc8095149825a0b7a8a3d0f5228b150416f5143861243d60e590f4a28300e40c58220a00b28046399004a27f1d7c4dd41a38396068c0fe513d851a0a444c8513b889e11743884f378922399479b90c9007144e615c9137937a28a450b910b187e261289ac5e50e4544ce39287a119fd22a6454867c9e931e847a446758e3e143433a513184821c42897cad71a3142ae36487a92155109e2878511084e44b60688032a257034c17350b78c7e190485b51299faa177434190aca24b299c52889bb224a267a893c45908ba1872734c75d14dd21ae734886b2205068e0d18220a15b42b44d2512582ba3ac268ec7b31a39448e30f8fda9ffb09241838ffca24315d4809511f8aca404a474cda114a6177456188e914de1d7c3bc8aa1223b148c50a511b91a22cbc88151198eba295a850ca6713da267c15190a0a22f42942f08fd520b628645398523149142968528a569fc3034c2b385129d6f09241838eb71fc13fde2b28ff6a22b1aec7cc51138cee43243705111a1be29b22c2c0410b09443e24490b1095532268648f3719112a1654285dca21b432c50950d5a1aa28b2885ca171f8f3f1c53750cba1962982773c7250f463b9a684c17f1a1142061c4861f211e146484050dba1b61cea884c103150d441e3838370a20b139c7d6510394d2291479c8a14a143428453451018e32399287fc9db139e148c4e450fb823243ea7e8cfd114e943f608884cca1f7044428950f99e5a19e287bc7690eba276a79bc4131e6d43d611781fc9e6b104c79a50f383e60c62878c9c90ec6286a877cd9d0a1d43b620985630a1d43ae4f089f31e72279a3b6c9d70eda2992874c021058206ea873ca25186626026e1cdc3144d439651489851c06300a871c87b140d43863b189caa1bf126c50b50dd8d761e6a5bbc0e916ed436e46b8ad1174943661d98ba49ed303cc7b450d79bd2254286aca210a46282a2d1c5a30a1d434e1b5836f056a34c2868c31f13dd038624d80e119752b6656c8736a19f0c7c4f050cd93c630cc4ba50cb8a46290a864c677043219f2863c6d31b9d43164db828704a5430e36981cd0cf143068608ef78e563bda860c5d1110a38cc2bd878700a619e410a8038a0e71b5c0c2861c9f7f36841c483770a1e)) (q (ReplayFast.packedGroup 6 0x261a2f2c7350bca45063af912114c244c650383b3145917962f28a5aa243235c568875f14c226945d28a0691ef092416984910e461e0c47b45078492182428385090e461cb43c282df03aa01041e78386a14719340b6864d0f4e07dc47a912109121e143c5833b067a1c8c01c82d7081e145a5b7c1b90be619342808b6f02d644c40968307085e10a459c914106760cf4120871115ce428a8a0c24905ce141489ac0d30f361b243638038a263092430480d10a0a141c0198723085e44d419d83350f1e44c289ac2df0f361b240ea4b6f8c9a14045b7816d0c9a14040f881f711ea448419d833d00721b1c2078711089a010a890c87103ae141488f4b6f8c9a21c42b2906f03e207dc88f833b067a2dbc01c511f85be1c6c1034c3b90e219e25edc17f18762f6a88dc16d03e221c40eb80d322813e962488fa4a18304b417045018922140480985cd03723e9686084131f49430620a9112a16f2e0c60b50a598b212ba848c3bd070d420e24885110a1e03442048032a10341bc3e0c5c507e6170a398c7c114c1075e43881d702d9140684190130b9a19340dc9091049217cc0b590810aee20c4187812d1f32103437684390e62140439144cb8556132a841d0130b9a3b9481a864d037200e406990910492420c2468b44a12317342f9908590e22a7a841c4910e62208a840c5cd1dca41fe81a8038a0ef1c8417350719ee2150a772c6bf1dc941be2999084a0bb0df4266503588261af433b50238a62129a7fcc2a713113fce25384af00e613f27f6cec718b13ed60fb8c588fdb053c0bc87ec9b87103c01c48f5806223d259ccd171e5923de28b8429025a18265ba82e5042e07522f2c99f02fe23da1f7ca61134a29cc4f98fb513810b560fb831a845b072c1e38bf883af07dc17141b9834606e40eb863d207d075e0d181b90e4e08b42198b39091218dc321837b06ee0fbc28b8c5906ea191431e88a922aa40d45fc86d5202506e60dc81a307de179477b872b0f3e0ddc30486d50f32081c58f822d0866146416a8bf9092200e40eb8517019e00cc6e1853107321c8c3dd86630472092c0b28ce503f9370e30f838921052fe6248803901a6145a2f2c1a305aa179481390b7201517961bb85e5045a0b5462c838917f20dec30f90451b852fe60d182d5216e404a41dc75d14e51796116843307de14641c4861f06ee0dec248889920fa14d401990451fc50b561d081a30c6a0b5411641a3834612441f781b90bca20ec7738898907720ec0d1822d08661794474849106f60ddc1f788990a2e14d406a803f1fe520ee0d1822d08661794474849106f60ddc1f788990a6a00cc8228fae8bcb068c2f2822d086612441d583f120460ddc1f785190712187c44c85170a6a20ec5fc80d50212171c3d390829b471b243cd483b845a10cc0d185e509220fbc44c853506ee145c1d583f120460dec28c838917f2035401f81090b8e20ec6cd91129077187c41d4bf9845a10cc0d185e506f60ddc24883ef113214d401990450a320e2430f907d20b641746d18dc08e8b1ca426645e59fda0ddc24881a307de08b421981b90bca3b9c5fc45e5845a10cc0d185e51fda23a4805473f8e8a1cfc2404ff3a226409a196c32d1d9d3a9675280329fdb179411681a3210120ee83e90771fe517960d183ef045a10cc0dc85e510763b9c1bb849117f120ee116883b03460b527dfc12d0492118a49bc729126d20ee1f7822d086606e432685e506ee081c1ba8c971ff2062c07580d3007200cc364823110751796116843306ee0fbc248851701d617947f680329ec723044684dc194ce32ec50a41a387de06e40d18f630e4a081c81f81a307de3d8c0dc8725040e12241bb837b0a2e22a47d7465d839e2a7a0d6d02f049207ac8a441a3874219747b1906f03720fbc7b1822d08660e841ba83771ff231641cc86610476128480382070912145c7c485310e361c5c252861f208a034c7df80390d92072c0d18221061a05d40d581ad212e031439a8a7d20e2233c54b875f04f637045134ff98d8e1e6c381845e8cbb0e6432e4feda08a404a7dfc23b197a434c16f87030dd6072c7f64f63845a3164809837b06ee36768228fb297fb073c0b8823d197a07f259cc6370c860eaa474c6490caa0eaa456c1ed0cf90fbe1f7822d0a0a140c21981b907122ff445685610aea15cc2bb8b391b3a193c32d864306f600e488990270c3e150c07880f71ee223a41068fda9b3b2ce445685730aea0fbc5fe822d0a0610cc1d585e50c6e3d8a59cc22d07de22b42ba850306ea0dec88d9162950b32f417148ad9b3a15ec2bc81b907de3b9c5fe822d0a0a140c21985190712187c5428543005a03c407b8fbf06f60eac32d864300723bc48648a531b4217744568b3911d240f483f48e9858e0b8412488e9032a26f417b8fd78ebe27b27dfc22d086606e41f78d9d1dce2a142a1857b0af21c945fe85030a021794328864f226a00e48649025004603c407a85451ee2092410c8d8f128a1d2c8ad4a859b3a15e41ba857b03720fbc5fe822d0a0a14641c4861f07422a14860837b00721b5c72082151f7e4092542cbfd1b3a0e841168c59094a0fbc2bd857903721c9428285030a0214641c4861f1fae0dec1cc80390e46197c863824b0562059454282709faf3b1c38f90450712187c01c81cb1f7f0b8c542c2e91b42) (q (ReplayFast.packedGroup 6 0x20ea477c5d519211df601287e510ee2a1c2348c2c8b370cc42acc33300710cae54384690246166a06fc2f101be4462190cc5919c106662ea84152121037e809819901be1a5440582f10cc2038c7238c590d0205640cd430395b6068a0cdc9a91dbe263a0acc0d12235038e62c8489214a01d480440df9fe2404c0cc877d0372066c17886610d1e187c0718349202e1da43ae891712ce26940ac89c1215a0a7476f873711a22e3c5c98e57190e0954128842101be0c0a0acd1211ff223ba071c6650eba2a9448b8967134a27cc64f88d715a2156407189c1215a0562071c9a513e6327c46d87d711b2228415189671256245c126832122422624625812b1cc60d44071832a8efb06e417884e30cc1066e178866120260664347819b1fe11a3e349840d08f20e8c29b84388337404c0cc85450c3e066c34a8c5913f6186c5b381a31e01066e17890130332151480b875d0efa269463789f303361af435f80390666034c3478bfd13f5066e65e8545033638b4670823d206d38b65fe8c58995f012402583528337151409682491eca31640e7819b0cf52e6e2988f64833306647f84b099c8e27420accedf0546327c4688b8f172609440ac8e5705ea108470a41e1887a17f20cdc50905c90666178911903c2066c30f819916122e6c86b4b0985e2198430f875d0e6a0a4446b8ad11256245c1e8893b82a23022477c68f063a396a195c8cf11de1da446d87d70f0232bc3588be083330a4480982f10cc211f426b861f0332159c2b18555065624ea347cce504921a3c548493ba02e1d744f980390f6632f42adc6bf046e0cc449d836e8aab1d744b3432b9a7e0d2439b88d715a224d44688b8f17660caa0ccc2f10c3e1cdc46b8b6b202619840cc85550c3e1cdc46b8ad108fa135c3ae855b13e5232e0968249117f0b84347c2df01a222fa2aacd3f0c3e1cdc1a488d715a224d44688b8f176611f426b832b8cca1d7419589c10642396a2a9c8d9114223445c7812b1d26167c20c8c5e8337066c7f844d78d2606e4347419b833607863ae89a48337187c39a819b1d3a0bc4330829103c10a9e234859e83c3187c46b88d1171e2dac1e8875d12ce286c52582a70a96056c0f08ed6872b175446542a791ae2b442ac893511a22e3c5d98b2f0a9e154c2aa839516121fca0cdc61f0e6a0bc4330847d1d3a1514809861f11a2235c5c78b6b15a2068c0cd868f054e1d742ac855b13e60c8415184d68ab7187c60f8e2c8ab305f435985fe86430c741908249025a0b7c17081cf02de186c13744d791ae2b4449a88d1171e2ecc46d87d7165e151465784d7145a156450d8a2d12be156c06e87f0995f236c3eb88d1171e32ba4afca1b072241f449ec4230bb90a9e23e819905460a9c49e895f125d066602580470c3e05fc0cc4e2d88fa1ecc71286951d453896019813b210122fe0e780328d1f1a4c20685330871066e30f88d715a224d44688b8f17662dac5c985450cca066c3ae89c1143642b414e88bf06563b7c71685e10d521ac44f984211c4a1a3c2ad8a2c926b00440078602833724d414e819a9d3b0bc488c495f89e2257a711c40d0871135e26b8e2296132c240bc4e258f6611f426b91550b7e1a5483744e38912138c81141a38c3e0e2463681a297c31f945f08e25150d38fe0f5816e995f32bc2a54e23919e2a5c46b8ad102fe180c13e83ad00fe13121cac5551c7d05e60bc83950c05322e1c886890bb922fe0ae829d0e6e23445c788d715a22e4c76f8e8b190e322a195c15d053a1cdc4688b8f0bc23b7c21088d715a22dac71688db0fae2e4c74e86b10d1e0cac6578e228d1f0a743f788bf190e1a3a74ec15d053a1cdc4688b8f11ae2b445c98edf1d160564645cc8b1d3a09528b0c10922b7039409f4f8b8a623e2a8aac7b308fa135c2b08ea320de16fa7e9c15d1fa5453e02e85fca293159c67642f185e24524538512189d62a062448a80960303ac28b49ad93f631647444501850e26b2178c501227644842e6869122920bc42f9816b08d50bc653b89dd0c9a1a442e6913b13860bc42f98a75134e270c14e861f029a2c02852c48900ea42928a4c501202d45062448531220944ee2f381a2a2434094280c5011825446e20a911aa23f0c9c4f9511b98561452851ccdd0a261c84755c67105c933be14389c096df0c2459cc1ef05bd1406280869120250b0e1b5836f026e0b0a52fc06f058927ee62c8bd293ef1c5c103864b0c9a187c2ba854513ed098e1318a0693ef425c398d00522821cd2169c735200a1cc4890875f2261098e4fb852313f504561318501022a0cec19e818b91ee00e208ac1b90be604540b5824904c6192c2808a5f025a0c1c59c87030872062c24887230f0614420c5c12d080e034c169818a967314045b782e716721244212851496df034c16988f7031719340c580390d92088420487071d55297e124860901a223dc01984910e4610241c3872d079d04560dc85f304c619340b6864d10e214040f881f711ee268c88f81150f0e446a4d1c33b12b70cf401c48f7881e40aa08ac87103ae0b7c88f81150e3644ec2f2ccff007116f62bc895a8a0f0b84282820684c7192c32685010372187c2f9814d16de1ea437590a3049205ac62c850704ce098c47b85bd0f0a1dfa2dec24905ce14143cf872d1f1216f42f28a5f134628144f88cef024a) (ReplayFast.packedGroup 6 0x13dc64a81b31ff2362c174911b2232415c85d87970f2a2f9c2a2857b097201fc0da814501f214342ea867e836b0abc0da80c4a237124477050bb8e321c6c85d8ee1882a42c2707c71b00de40ea0d9c69510161bdc35d8ee103661e5c3ca850317ce19fa0d9c0f70e3606ca0dac1b504e1325635d8249061e232c55d87190f2206cc66e4abb867a36943ca4a5f8c3e026435d90190dee1a54405866107a2297c64a8aba9b171de43b190fe957705bc55d8491082a42c428a80e91c1d2aee03784910baa105433f851517ce03a455d4c9581ea03dc64a8d8aa23315d46564c9584fe2ece39b88d715a223445c790a720a241945d98763126a24e449d898e94bf1a4c34a880b04920c3c0b78c9514be09ba5f4d11517d200ca85bc3390af61e6a1cac4910729420619b8038a0af4384516501981321aec4774e2383721aec88a80330e2e103471190570e061e5a808c65d00653fae19a879b0a0a2a4279dd009140d3b8607b871f0365383e162827097d31c5c2068be8964737a459181771622311a655c78b1956145a6e7c0990d7615943d38efb1b9e13ee37c880b0d2a14d427d908101ca14426e7c7a70d76159469ec7950f3610545f84d1f8ec62722414c0711051001e030800697e742c47804b218bbe001c2ee47e18fc2218a46fc4eb094d20a624488289123034468f896c90c30594019452f959e09ea285c8970641036e06d8c58804b0094448852e87bf0a1c13c40998132304a195c71b1a790bc64b987631311037e29984770b7d026617880df14b229d430f8a7701321964195873511a22e3c0d18d9914ea29645318a771412293439a88d1165e3cec50e8a7714ea1cd446b8ad107bd12763888e590cf50cae04c80df093a19645048a630ac228bc53a85450c3e310a181c2f71679026606f8a771b320bc406f89a714ee29d41958303149a142c04c42ff85fe2182285ce0f14b10f7e1ef8fe2813312742a282f101be29645318a750c3e2874291873511a223645c788a103461d7c2cc8a6b0132270c14e8ee081331cd446c88a1119e240454b88d715a2234459780990a16034461c409984920c1c418824d069215145ba831d06620a440bf803904fa15cc07e8099145d0c0e19580df05e2198453b849d14ea158c2b387b308fa00e411b88df134e2964531861f06062c844e148df846e1a046d486bf20210c0e2b1856700720cc452c861f04920c1c8a9830317e60eb446b8ad11b3d0cae178866107a2037c4d38a77093a151452c8a6314ea24644b5861f13ea42dc80c82a3113e234446b8b8f17262b440d18177065629346e781e11316448446f89c283c3312c09585270a5207842ce4dcf8a8a24644b58a1d1916148c7bb859703c31f9443a846908820782195ca7514b2406446889f514ee138c2b185670072187c50e8fe308460cac0968dce865729645c989a714ea0a8c496891912d6270c7f5832b1181373e124842303a20b944b6850d01a2373a24ec0df14ee12746cc50af89d63eb2590caeb053a2c8224ec0df14ee455406f8a77093a287462c91631fc5127628c80df093a29dc1788a7520863b8652c861f14ea1cd446889c31e5e282432c89a71dbe05743b98d14893b037c53b82f114b229d424e8e0f94c6187c60d88d111ae2e3c56881a30ebe0f7c535449d81be29dc8aa80df143a42bc1838a7705e2296453a861f0a32383c526873511a22cbc770827f0522269c32c8a09093a30c2770c0df05e2296430f8a751dc21964504838f00553b8617880df14ea187c33083d114c6296439a89a711ae2b44496891912d605446cf4e0f94ee446c7f148658fc61f943f7887502460a9a195c15d1dc105e63f187e51c1e21943de8875065615440bc50af81be29dc85791191b31458e34a8e5aa233458c53b875f14d603dc88c50af85e2037c857916394ee45567b28fe2a15f29dc4fa8a5914ea187c857876322aa277285bc0df216e29d28aac51914ee24b448c896b1cb61a0434a880b064203d450e873511a2230461289c3029a3f7a88dc5352233202c72d4b2b8bc22cac02250918b360b8281bc21705c122ae4558aea9f73072c16f4ea19cc23c02660c5a7027a3302181c61f06de0dac2d3813d04fe007c39d830307f13a7623e87c10b7e0424278813e9b9f202c35f8dce99e732f4198836e990f0aa40b281ba90770a6459e404d809a01242cf40dfa026037c41d4b67891223bc4a4c6951016105462c819281bf0bc406f91188a5b2b5c30140dfa02e037c30f875d14c21cd446888d7171e2b440d183df8912105461c80d10a721452023c04d008e25241d983de89af32f445f40df81be20ea211c47b09ad037e33282f101be196430f875d122e259c52b8a07143614b41c78c310e6a07944688b2f157203842118e148fbb1a546434777861a059412482688a5b2d9c74e43dd805a092418681651f71005e34186890eee25744888a01142a0e3c2968ea10fca1f7443a801707b913ee83785bf0b8a04e40728cf309f506ce07a907b036609aa235c5d508d530e62ea8415070e30e464650238baa105444b50098ec6271a7fcca571d3b281c5f18a1a9d27034483790a301de171272dc5d5082a40d47728bf89c5b00cc09680f504e13386068851692db09244b68032990f0c3411d81cf02ca07f2616c5970fca10f443a832a97fb125462340df81be)))) (q (q (ReplayFast.packedGroup 6 0x1bdc0dc86eb01321e9c4d480e318b214dc0ec8bf1182e23645c48bf302ca1ddc817827f055e016c651cca30ebe33c64f98a4b145a06cc4c44ca38586289a5f9c8db0fae233c4808a9711ae2b444688b8f0f4e187c53e8bf319431d7c48b896714c2281c5168c3991ae2b441d9860310f61ab4467890115ae32825f9ca5b144e28045f983b30c0609cc6504c118ebe295a5f9ca5b144e2c445f44bf18a6e316429c866101322b243968d37063a0cec5f880cb02ca40bc424c4a310912fc630f8a7d0e6e233c54b80990e5a09e403f8d8297d3294452d8a6913762574493891113da29145008e3518223de40c184da97b3293c5ee8a2297670e146634b2194a2285455c8a00935f12344d747c188fa15943e08ff709e22c8438c851101ca3a72590cca301ca33b255dc489135f15d439691190b7a081c36480390aea045c08981450a2d26a6071902483c3296c48889ed148a267c4c1817703c113ee5308a1b1622295c34289671256245c5038ff921660ecc43d838f0d0e1544301820901c21fc2161c9ed148a260c0d9c12b1eb1066e175883a828b1cb482e40e381321aec07181450dee1bec37c880b0d26066c16181b3066a2dc465e871b117d0b0e2b28535027617120d9c099216e036488c86810c3e06cc2a2857909f600e419b879707e21c6439a88d1119e23645c78b5d1202228486b82c305d2362c4958a571436270451684b901122c82161c36b06de0b0c07281ab0a2a19c411043f18912026488c8f691e0212ac1f884fd0cc204dc48dc2b506e113ee07880f71dc106ce85b8efb0f360cdc82980eb0a2e104c01c419b828a1a5440586f90dee02640cd81b30aca3a4a0d9c099028a1bdc0cd880b01a2141c35d869501c606cc55b84fa8a0f3c5c38d8cfe89f73bec3ca8cdd0a2e1c6c6a58eaa83670514405819b01a2122429c8eba8337051437b80990d76066c0d985651df613ea0d9c19b028a1a04071861f0e6a23445c781b321fe1d8c85386591ff1066e28381451016026435d86f722321a04071861f1236151485a865903361d8c853419b8336274248dc4890a22033c448d00f10cd141e0a2880b0d02038c28c85390367187c28383d10cb206ca283c73511a22d745978b8f1ff23cec28390650ef2224455c824f135d0fce85583f3094d219e2448511201a12ba0a2c1450132219c2d1857b0af2316428190c70071219e7b2861f0e6a235c5688145091206e429c886718722982433c61f0372051443387350a72235c568848918724142448cb8f20ca177c3b187731d6226a2433c1450fbb197433acc590b4506ee0dd857908fd138e017803117d106ee35d87950f361c5c5f890351ca1051604c86bb09c644640dd81450cb2187c39a88cf1202415c79d87dd0a8a19d23eec6bb1a79141e59784991a3d138e0dd81450cb2026430f8735119e240479d850709c615142ba90570ceb19d4347cbdd14c119d65ee90508b47175420a8f3689c71aec27182068a0f02643c581bb08d741547b241bb828a196404c86bb03761ea411f833516e21c443cd87170af2159472886768377038c04c86bb037611ac3cb879b0e2e15e42bd8ee5007111ae35d833b067a2aec38b907e83771aec3d3865d037611ac71180d10d1e074455b82070e323372235c6bb1a96219c0e88ab71cb506ee3c58e5a828b02643308145037611ac35d87a9216e3a8c239850721021e5a283c717218600e20ddc0990d760cd45b8865d0e2e1c6c33b9115081a0c2c45f414581c605148538763123626a411389c48367375c5d9414581c6051404c86bb0366388c06881bb0b4615e433a80990b4615ec2bc86bb0f16141c347c6790e3e0b9a283c1d1007106ce04c86bb20de352c0d985070b7a19d64d187968a0f02640d986bb0cea00bc20691150cf61c7438f8cab0a0d19d604c81b3006603442d1878b0a0622fc38f8d9a8b47026410389a308260c56248851683671aec38b871b206a19dc4d18429117d051604c8661028a197435d8171062a23d40d981bb0b7a1e543cb857b17b200e20ddc7170e3210542d141b3813219840a288f50cba0c540b88cf1039a2adc7b241458d7615943d3847d0f2a1c4438b8d7c81d31c5c33a820681c7026435d8145091206cc37b880b0d2a1a4c88c853900ea07b4071889109560dec1bb86610cfe14542878be701d215943cb8e0f09f906ce0a281b9036606ec0f6c02d214906ee32c81b9091202640dd8031081a14dc7118bf2837700cc11d87dd0d7606ec0f68a9e837705940fe81cd031a138c0dd826f082a36d20ddc073004206ec12d8d9689c71c5c64841b38372051404c86bb0cc21a3c271912114be00b40d987a9216e339411e8ea3028211cc770d08106dd297e0718032836702640a281b90d7619740d98e6f14be1e5c3ca85d5211139be2448dcf9dc212ba0d9c7171cde06ca52fc0990d76297c1038c958baa33aa52fc0990f1641520d9c7170e3619e40f58c7e828b026435d90190dee1bec40586950d26051485b831303660aa45a4836b01da0cdc0da87918b7a00e20dac71b04d506ce0d986bb036a05bc85b87910f2e16f484047918e321c6c82580e71ed21e4428841b5862603c41b9836f04fe0c74834876320d6274a0d9c3351195051630f80991b9e1aec80c86f722321cd4467890111a22d745c786930d2a202c3408a5f0cb2) (q (ReplayFast.packedGroup 6 0x2564023894081c302640a28061135e038c3bd861f14a2296c4ae8927122227b450a8a270e6a29a446888d7119e0a345c78ad11202322c58880e11402196449d899e81c30ecc43d838f17c6180c10486b701c21a2c46140178132051403089af0c3e1cd446888d7119e23645c78ad1120222840af865902f2005c60885450ebe435c0be8917125629844f98a1b149626944af84b91eee3d5c2a58b1101161fc200bc17902be19640308145002e09344d48c110132187c4d782c70ebe1cd446d87d7119e240446b8ad111a22cbc5c7817d122e24ac4b38a6113e6286c52589a512be0a8c7ab854b183a2c44354879b063a03745f0417d8ebe28b20bcc15f0cb20f4430f873501c634f20afc0610c3e02640a28735119e240446b886d135e038c2c78c110c3e038c04c8145135e018439a88d710da233c480858f15a223445c78d1e80c3005c0a289a90132122403085650a622d0c7c591050a1e034c0688661027e171437c86ed084a1e6c096803305b2059484f406180c202640a289a9002e09244d781790cb2304430f873511a223645c78b89034644841628dbf19a61d7c0af41798c3e198439a88d111b22e3c5c48c110912068c7f98c590a6e1d7c0b28777205e09fc157815f80b633c2030c099028a005c4d789a901c6187c5288a5b12ba249c48889ed148a289c534873511a2235c46c8b8f15a22e2445081a300c20f4432c9121133e0784152898302ee15442a6812b02be146429385291e021f9402d8a87013a05f425a860282bf04ac4688b8f02ee236c3eb88d91142154c2cf846910e621d43f787e5044a0bea030ca27091219847f98c590a6e05943bb902f04fe0abc02d82c2802f02640a289af01c6187c1ee80170a8a15940af83d10cb2018439a88d91142435c72888d082bf187c04c814507ba005c2b28545135e038c347401787ba02640a280e30c3e005c32c8ff511a2057c3e08519136e24920afc145002e19641e883dd013226bc071861f02be01863af8a571fea236445088cf1202235c5688b6b11a22e4c5c78dd70ebe44a448b892b12ce29844f98a1b1496270451689a512be1b6c7ab8f5b1622018424a806902f1057e30f8ff511a22574728401787ba02640a289af01c6187c27f8661031e13ec2c680171822057c3af8a0682bf1cd44688955171e1d7c48b8967143600967fc895f071e1a1c0708024802f294452d89bb12ba244450a8a01144e1cd4618838f0766234446b815f1b8203845c78b2f10da2f8c1c580170049163e5288a5b148a28545008a2720620ecc1c78a9b0b1e370227dc61f07ba1cd4467890111ae2b444688b8f013205144d780e30e0613ec48643dd8c3e20ec32c80e307b920ee04c814515761224071861f17b21594298850f06ee2c8c53489bb13da0bdc41d4bd98132051455d80e30c3e1cd45ec85451c1e40125ecc61f0132051455d80e30e062c8e3af89f313820a645f947038e6a236c3eb88cf152e235c56888d1171e294452d8a69137627b45228a01144e21ec14c86a9166e1e6c18e8d8b0a9a2fa20a2c9a9058e038c04c861f0f4e05142a2857517fa0934381873511a2235c46788d911b62e3c568890111421f5c86b8bd907a21964591875f122e24ac5308a5713e6286c5258a2d12be26947bb84b905463d5c588854b0fca44245f0454b8d0e152a591c73511b22284467890111ae2b444688b2f171e294452d8a6913da291450a899f144e2fc464582a3164612625ecc61f0e6a233c48088d715a223445c790051a3e2f644fe4703849202643c1878b0aea15ec2bc86f703721c0c3d384890e460e1401c8c231fe610e432c8a5f025a072c7e24c238a0a3fb25fec099028a15d42a287a701c6187c611873511a2235c46788d9171e2e4c56889011142435c34783d10cb2375c728875f122e298452b89f31436292c4e08a2d12be26948948f5b0db62c445fe4e5194d226ec493891113da28545f888c08d1f1cd4467890111a24014486826321aa1d7c3474c23813205142ba854501c6187c2498c1711a2388c1e88659136e375c5c78a5114b629a44dd895d1222267c80181771846057417fc68905fd388e6c58e0f8ebe40ca296c6ad0a59362e467890120610516071861f028a0f4432c8c171a7a304446b8ad10cb20f4430f8cd98ebe245c495896714c227cc66c89a49a7b235c5688a5114b62574493891113da267c66cc28d12752c863af83ee87bb0f744dbcff511ae2b44608875f14c227044d28c1d0cce3b7a1eeca691376062e4f682f72249051604c89a90dd61bdc0dc87a701c6187c33089b7028a062c60b83dd11a2235c4678b8f165e2b444808cd91642304468fc95509f743543af84fb14952c865f88b2099b31234564872d1a6e1444287833b05b200e4203896c83170264244818b1fe505164db809913521bac3d380e30c3e29f439b88d1028a24345f88bf303172b243968d370676062a5f8d11d14d1051604c861f135229f44db80e309122f4c28780d306fa05145f98bf099431d7c4e04bf399421cda5f8c61f14a229a44dd89ed05321cd459b8bf2828b1cb40a28cd9098526de071861f0a322fc460b88d1165e2c8460889558ebe286c503838f20f924364868d1f124b29a44dd895d124e24444f688c1142924364868955124a295c50889e9118226da68fc75f14363cbc5034bf18cc2) (ReplayFast.packedGroup 6 0xdca5b3c80b0a862d3e2178714964729843ae8a62964318ac4cd4b099d72292a55fcfe92165239655f8a5c918726844eb8a5d14a626f44f788e511852c063ab80bf09f1250e5848e47128627244c789c7139e16544b94ad39386282467a89a690b7216c7bc4acd8e521234288850f06fa413255fca1714a62da450148f19b4229bc4788a529577086c0c6474586fa1d12074c0e913111a9e21b86a695371c946f0879502a220aa52fc2ad17712856244853109ca129a4fbc38f1411138e2718a6f09c640f24acc8bb051e021c77e44e389c6409448a8959208d26de5bf8d08935331f445949658f5a195432b8023057204f427980c70b8e3ec408b910692bf0e3c135826900b605345da4925891a2494263495989c6409448a901692ab274c3b18a60924b130c1be89249283296c3af8a6082ef276c50389a502ee27ca49ec1f103ee0dba381c7030f3524ee3ba90b6924b143c5668516921b021c147827a91df0c7c718400780d2001a461c9ef1a12268244bc82b0f3121d614689ec8367273c4e289cb036625ca41dc03f081e41e23e0c41f12791dd601f803d0db91c0e29882a28df71eac7c146ef8da22e82375d06f16da143a372c3bd174d1a3e29c8c590d32387c0f586788cc3104c44b45e9882635e22c7c10d022e031a2a9c2a920c5142e2068abe89c7005c2718a6e8a0f0cdc27dc3390071138e00b903c87e708e41b442d38e5a2592112c79f02a3010401f833e81d3286c5f289c0802f026407482d314e6005c0a88ab6802f026400b82d307e6089427d8506844b005c074809905a60fcc53986c704490fce37b8e5b09c50bee36483370f350b4e074908e82ef0ecc08acd0915a62e92074c0170c9a192c01180990c3e05dc1f985450af215ec2ba856505f613dc074850b0aa6045434d86a10dca034401c833b157a04b465e80ef01e63a1c16940e981d200e217dc0990aca15d42bd85790c96193489d848905f6142c2a981150d3a1a8462c855d9b0a3c0403884fc8aa7026438b85e48a17026437b878b13ee04521f9c01702ee026427d83f309c6141e2e781150dca268c3cd43f38c3e026400b864d02ee0fcc27d86c709c616f43cd8efb0e2e1c6c18e8335022a1cd42f486a111a20344288851920f62c8449244e38dee138a27dc6911cb50fce04c849507e6138e2e78114892b1a7435080d113f50fce2e686bb0d2219e40e7832087e3173481a4177813205dc00b864b0aea151430f90b48377173435d869109c606ec33c90f91d4642ac0e942fb891215942ba85cd0d761a4433c8ceb1fe635da0bbc09902ee0bec3cd86bb20490f7628885c50717042407280d485f70bec81242ff82d631647f942fb813205dc10387170ee905de00b913b013205dc81242c3820a1572152c407006505de35d869102ed0a8e5e98f01022640320bbc5cd202a19e47b585f282a303a47db4017802e02640bb8151156e425c074c0e90dee202c068850681d30744364833b1dca03a433d4179956e1b245b34151802e0264539817902a21bdc37588ef1f6d05e600b809902ee29cc19d833d00721b1c0bc82258b7a3bec38b8fb703c3104c0a28b011525068e209850a82f3005c0bb8a730dee396c7db4177802e423a0a8c79b0d763eda0a2c80b2069038e2a2859681c3146428a40618e5a34da00bc0e3002e00966088a50802f009404c80170f5226bc071861f00c215944d4833502a2038432c873511ae2b440a241518f521e6c354861f14b6289c39a88d715a205e443d899f0cb22802070c5650f52187c4aa85191a3a1bb477d90b70f36143c19b8dc280c3005c04c89a9066a009430f87a90e6a236445088cf1202235c56889af01c601840be80e10cc20f440a2854521ae1d7c48b892b14c2269425b829102a105163d4861f0ebe29840bc89a481c305f419a87a90c3e196419789552196098c5ee8d6910f5018630f873511b22284467890111ae2b4443688d1165e2e3c3d48a5b12ba244450a8a2714d229145f891030b1e322c24c838f0cb22c444cf817702f215142cc8fcb0b2d00960128c11004a026400b87a9091203842b2853116863e2c287837700c20cd489a406181321ea44d7861f182e235c3af8ad114c2281c516806110f5038630f8b4f002e02644d4833501c2198401287a90912187c5c781a30ebe29844d2873511ae2b440bc85790af600e467f871b18460fcc0a28681060e3b7c4e04179983e1e6a0a2c0990f521b2419b823707e20dac1b78dbb015e3c02070c0250132005c3d489af0c3e196439a88d710da2b440af89a9066a1d7c48b8a61140e28b443d83b30d521ab4301879b0a8a44ba030c6a9216e219a012c099002e1ea424489af01c6187c52d8a27004a15942988f8b0a1e28041bb873511ae2b4443d86a9216e1e6c19a8866804b038c04c80170f5229a452884930c3e1cd44688b8f0346009433083d1204a0cd403083071ffa2a44698836f0df61bbc383823d0f363fac52f850d0871018652d873511a22e3c4cf8177122225744dd9003053a057417f8ede804b026400b87a901c6187c4d78a270e6a235c5688a5b0cb2280443d86a9204a0cd43cd85451b15005e0708c1101c2187c00b866107a21cd446b8ad119b1005e0708099002e16340a28061135e187c27f86590e6a23444aa88d710da2e3c0af875f122e286c0128a0682bf))) (q (ReplayFast.packedGroup 6 0x415482e8a2d14ee292c5308a1b13e6295c7f48ffb12ce24ac48b90170a323d9280bc281064e2a8c80b889f11e6165c35983290f021ac43f7887308d2106c43c8a971ac9405e43e883f1112391478a8f79096e060c80b505da0aa001e3ae80069d5717543bf400794c627d40038a589a9b19546a64007943a29346bd898b05ee148c4b5892d123228bc1408e2f1d56001c44f88e70d661de417c905d0d121f8c2a687ef03060c8c7bc883d17261a34128505d80b62a8c50485970b32107408f800512a6110421e89a70c4a332a003ca1d149a148c717896b125a21f44198fdd000e094282ac7330376414e392904d8f4216f4826857b229533862098ce1028941363d091332097256c6f0503389de193c3ad4feb9fd62ff42b2908ca033194476150038f5a13bc23e875b194a3eaa7f5d00317f935563d48df90b7a2adc2838d549bf31ea46fc87989f8b05a40e041bb83763f1453941c1838a0704107818c980f04ac1458c0d180e3d627e2c1bb20cd39ce2e68e7283773f140dd4def934e262c6f7817f051e021c6c94fc59f8a42347e287631c6d3f1681f8fc517f92e8621e8004837725540dd89d7139627244e789c517fa15144ed90ff18f225cc6cc85450e4a15e42bd87a100723db436482111da23fac4e38aa313a106ee0dd8ba09abb0ac46ae4ba1a116391c3d08bfd0e4a15145d08d05203140b6340870ca03340643b1817782ee28b280cc7a10e4a3b4432a875504fe1d8c51689a5131205fc0438d94a02f060402e41bb8376423a6bbc13d057235da802c2b70cb61d6a6bbc4f31f6106be27787ad0caa1d6c23e87150bde07c40d7816c8d17195c6bb41bb8d1606ec2b2900521193fb67f68752a01b0af43ad406389de018a802c68b0376400e2b28e4692ef021c4bb4ff9803e3eaa7f6c0190eb53d6e11a8f5a9a931ebc15b823f16ca162408d8d489ed73dac33c4feb8c92389c685c7131a161c320ddc9550d1606ec7f589d71fd6422a416c33710593fae7f589db1f8a36627f5cfc51c8d3f2e15c84f51e153f162bc857b1f6f3e3401c4f9f97ca262a7c6c725066e3db63d08d558d921e5a636c4f5003a196c6e485890232043c6aa41bb8d1631b40dd8a6e9a530aec6944c6d8d1606ec4ed8e470d163db40dd87250af215ec3d08c6d0c92337c3aa8a2d1f1a13d415d817698db1a2c0dd87a10af615e43928f6d0a8a3e7c7688a2d0072295c50386c9071e188c5ee8797110e084410b9025171e31b424e4f9f8f4215ec2bc87251f1b292c4f9898900720bac5cb86c919013db60dd8a1a9da3195427a8cde837706ec81e48478862120a0ddc763139627244e290ff1b32273c2a28ed112e60bdc39285790af61e8401c86c90f2e08448128281108e06ec4e848479546271c32a8d5f0e1a263c34088469eb7195c38641bb9c4e06ea345cbfd13b21d8c5fe8a72800b00143454f478c4e21ea242c40f09093cbe3488f2e8aff188c43d41078d96174471981070e5a1e542bf8039042e19fc01b837d0c393cde36587250f461e542e8856f0f2e046c01b8e410072085c1be867e9acb09e404580891f3d095e14b825697c332bc5f0477d9bd21df2623c2851ac91a2e6f48c468b271a2c2c942ff89120bfa242c33d09092e5e14b8b9690b70a0442d4e93805a3a4a797c5cd21f1077e31281de998316ac660496592ca33625edc29517b53c5e19891528c1309243044b078a4a2c1a1a1c24906851a3e2e6868e83c315e40f04efd8662455a546c491151906b601881ac99631ca482649318a3624c2195c721065520a629c88288df715c437d4c878472321a0ccc4910331133e2678cb09b4b046c6d24d838e5a360a13ac72b04e92a3e3978a8e9dc310dc3514b1f8e562c7a196c2c70659305e1a48c1685f71ea417d4c0b849a40b25c0c04117011f661688f6c821304247c6402783f6009a034c2b50fb1012e0348c0a8093012402583549d5701a42928e2e8d671544091859886530ca435987808d5f1abc0c185fe9d531a3411343f18d220fc2751ca7d0e7125e64bc8a1a9d3b0eb47a3459594a626f44c28a030b2a2682743c715123e11fa735ce6b16fe19b2736c62b13490bbe4fa8a4d13163b3c4d389b705dd1d163948cad1bc216f436487449ca3280c31589a09c6305a40e281c10466063270fc7c90385383e5ea897c8ff3019c14287f89bf316f4283495389ea254a1f6c7af173e08fc1f687149baf04944d24dbf89e635da6c5c4f305661d6a289c5c522b6144a6c2c5cd0d2217b42f783771cd935de15d875a9ad31c6438b85110a2e41bc1bb869d0bd9305e60b828b12e135462e686910bda17bc1bb816b17f506463928cdf0f42064269ed0c91ed619f269bc7750f3e044c82f85110a2e23d421486a31a3f173c2f64a0f8576228a4bcd0cf13c225e41458a0f141627844bc8d1d85de2dce5bf8c0c92af1eb4277875b16e6255a67ac4e30ea533663d884f31bf130361458c0c96e71eb423e8b7301723aa24abc7ad08fa171c2df80f120de04fc01f803d12ae31f638a87130d2a1b8a618c08702fe178a60bc281050a25d2608c7a51aa12ff65fe8a6f207a2ff67d9891520491d1624680390226045c3a2851697e71d745264be981ce01e25ecc2bb0eb12ed653b8ba793ea262c6bd89c297431d8c4e04b4f969e2e842a14b4f886e2d3a5d0c0f701e2) (q (ReplayFast.packedGroup 6 0x1dec14b8d6105ee08142f185450a9a1544572896112521f34464875f0d6d0816102820b0412216a2f1c2f70a460a04717877b0d521814419883f1112011478a8e91096e17ec13b831d0ebe25142f187a1113a258434646058ef61aa444f86b30b2e1d7c23085e3124e24a43d08f2e8bc737a42cb844107733e7435b42978e4a1aa45378125a2661e8457285bd2151020e6a9800701061d744e18a710c920494473887d1e720e240a7c92f202504962918f610d02178c7f14083800e003c3548a6f14ee410449786911505003e39981bb001e013e4f9875d13ea414c4f74049807215ec3cc40478cfe1244655400f801e1ccc55081ba80373b1c0ea400f8e6606ec0418d610e6606ec00380830036053c42a8d53008e0f44007861f0c0e39446c28f56801f0a0402782f70a460124717800f077221ea027c3b30e4a2694092817f1312181453788b91176192466f91330f421fdc42285bd0eaa2f7413b8039015a02f42a2831d1a59011e39981bb000e020c00d814f11ce354c14b861f008e181c2918f610ebe1a0402785cd1c06383c7688a64852f0a044738855052e0bdc2918f610ebe01247178681001e19bc60e83b991662e4c1dc466f9326267c32785e2852f1c94503864f14de1e8476882bd0ea9020e0a788f3052e001c00d8d53029e239c337808314ee148c7b0875f0d0229ac2e68dfd009d020e3ae8e6d010519be6a9814f11e6239c00381631556148c7b08a090ebe1a043278a6b0bc71734027401b80361ccc0dd8d610036053c47982979556270a00dc0070ca2053c47988e71aa61ccc0dd801b052e1c940238e031a521e847e38a6f0ebe29942e6804f0d023d82027c2f70bde013c2f642978ca2058c17b85230eba3d8453886811fc61734497804f0bdd011e095829700ce021c7ac8e6310062a5c48084bb0bf2237200dc0071aa6053c47987330376006c02385e310f622e45c488108bc7020c8448a76808f0ecc2f187251a521e840238f9710f1011e43d88b311722e4c58a87f7008e3a447e38a6f09320bdc1dc45e3810625ac496828110f622cc5c9816305ee148c71783b98d1a0112041c54f1999006e6a980070ca2053c47988e70e6606ec00d80830772220c41c8aab1412283c38b816305ee148c7b0866f00890ee639981bb000e354c0a788e711e6006c0418aab141229dc79c83892115058e53b8fe918e1020e3928a0f140e098c7b0875f0d0228042e690550dde41aa00dc18f0fc22fcc03382970256058c43c888315ea240440688391d220ee443480a30106006c3ed87bd0bfe05246334163831e175c5f98067052e04ac5f28bf70a42058c45c8b890bc6028a0b1c12b052e019c0c785d70bc600240518863100a205c5c9829718b62f5463382f302c52fce4c58aab8a9e31c2408ccf11af6380a3f0d0531c0635ec537414f800e21f40a789ef13e643ac1c4892f1fad178e00d87e10011053e0a79063029e354c003881110fa2d5c2f148119d162fca0a7c8111aa6001c39981bb0e4a35845558607029e413452348b5a10200e2303c7250c3e29bc4d287a10c561d545038ed10579053e43e8b571ac222d441f883305ee35ec2918f391c8a0e247018f7b12c2268478a804502fe053c7bc832300ba181a7bdc92f1da23d5e3af8e0f940218ac4cf4e038e4a261489987a10b7a42047bd4d618e4a3582555c7251c1e283c69487a1148e25847e38e03111212dc2a684bb020a21f47228b57116a2b3c30348119022418c4088aab1aa6204443e800716ae3a2c2f1c889107e178a745c87d1e720e247f18c13125f192473948118e6606ec3928d61000e41f445a8d53125e3d5c74588110bfd3a2e43e8b1d1d153d5e5378ed121c53a2e43e85231e7239141c48f5712c2268445a8e8b107e05fc78a86051ef20c8c02e4f578c92173c705492f8e6606ec003907d106621f46a98b57125e25f4525896f85ee2f52497c80719e21c9445a887d0a4635ec79c8e45130a24bc4b783890c9244cc3d08e8b1ce616f44c18f7b1eae03ec8a7507da0fa4234831509f8eba2702846d07d000e354c555887d16ae222441f908d0bc7259c53b8fe90bc54236328887d1e720e248098e731825422e3288a0f09ea357c00e87170f72100437e85eca11335ec3ae898aa0fb354c003873303761c9483e8d61937a44cc3d085bd1ac242062bd907f867a1e6283ec725116a383c5078d290f42380c2fe4e0f9066201c67882f720fa383a678c98900ce0a5c678507d8ca221f46bd8f39130a0e24739875f1305354e3998d530375320e6418f60a0d32d747b04d53942e286c8298d529cc721a474c84b88efb04ac731877c8bc712dc1da83270502359212bc87d100e20cc12b400f8022003400785e2800f001c609800720d229ba835d05f007141a6003873320d206ea5ecc65b17b141a6392875f14ca1a9c833d05f20aa00e282fc03d0af6417620a8bf8a0ab1b4c0e885d52057105433f46a78af23ccc20986d1092240ac28b88f50d4e0b6433d501791ea1a9a003d05520c6001c82a87330376417453b8a611436295c7fd84131856405c28c851501a217540a250179fd2259c495891713e6292c53b90171459001e82a906320aa417c2c48545000e28b453b8a4b14c2286c4f989171256259c52b8ffb202e146461584151cc9417e82a905f20c727043ae89c2a0bf) (ReplayFast.packedGroup 6 0x2d4c4a18b0d172a130401c8eab0e3e10541ca90c9086a23a23bec2f30332001c394892711521df43248d84924f0bcc80549119222249c4ae87f085e70bcc8094781891a1ca4391824902da17bc89d8aac85e7001c60982f30f021a4c72d4781800e12343c08acc91530adc3d78d2a913f00fc01e80d317f207542148a848f7f1ca426e8d468f03150c0688b4485df0bbc4ee477d8c9235420ccc1991f651ac632b89608cdf0924231854981a20ca20ccc19920250ca681b82e484af29844e089f30a9226920ccc00704ae304c0cc82f38baa10548b286bf1e35066624688990331095e809800704ae1ca433742579826095c00382f313ea269c4e18a7705ee282414a8a1d18c224bc52c42f3a026304c00388a904ae0b1c3ae81959436295c503838f0329095e60980070f7e095c50e8a4d0e52195c26e8b2d12c22ed212bca83000e1ca460986570f7e137459683d1031e2584552875d1436298448b89891382295c4f9896712560c9c12b8b97113e23cc17982f5101a151419487810d621df23dfca83000e1ca43df8fbb0cde304c32b87bf14ee293450e800712c22e9a3dfc0070e521efc337901290ff123465885168f7f2a0c60990131fe234fc003865712c22a94332875d122e26244e08a5713e6281c4b3887f00ce0c9c311838f0a4214945cb82f31c2a1efa569c173038121fe48b89891382295c4f98a0712ce019c1c7812b064e188c7148b3b172e21fc23382f305ea2b0c70a85dc957f21dc2344a839826001c497d01311531ca424685cd125e1a441bb8ee51152459428b4a0f87fe0ff4216848293c30acc6a2498d85d62f524b0c2bb1a89257e32882b11f8925160ea82e291e323c452e493b86f60ff2494c2810512263246ec28104f1227600a80671e1d216e2298516901b123426184c706fa16567598516880b123458184c287db196c3a9426383f60c6a104c4350755020e2ca8a46800f1ccc0dd80070106003c003c0070e6606ec104826307da09246b88307080a0cd435585e39c7e0b7a202cb231a820fb400382ad0e6606ec124830704d6098c3d78efd1ae2082420288bb05ca2fa47e5889d0bc6216c40648bb9ada38fa202cd71080a05bc451c6950cb9227652b8a0710b7188c4af43ed84c61ccc0dd905320262c8c6a0873303762a841318209000e1ccc0dd82c707da148c20285e310b6153c4e189a702ba18941418ad317ae3f2c4c5485b8a462a8c202880d1f961d746f7480d8eba28222f1c75d14b110163d7823f0cae0adc6a48b4f1ec90fb63d789c114ae245c7f483ed1f96281c55f838f0c46221c0ca8ccd171e08fc32b86a9205a1772131c0070e6606ec1318d71060e0ab460987a5066a304477e836b0362090a131c209000e1ccc0dd885b080a1c943d283350f3224ec3cb85790dba084c3d28725066a1e642a28a5d2272098a1f6c96707da2622131cda10f4a1c9419a87970d5230445dc836b06e2187c1858141199a13d413188e4880b216c80d43ed9866221c4478b93101a311a104c0070e6606ec1f68d7102d6101432480810e2e0824302869b073e17b2202c00707da0ab439981bb04920c1c1358d7102d6350c20287250f4a297c19a8ef10162178a202c0070e6606ec1f68d7102d60ab4124830704d6404c1838249080a22fc019861b06660cc407a803910c7104c248851487db1ccc0dd886320a6001c43183ed202521a615c84f887db19242e683f1125e1a446c287af0c9208fc1f68bd10e29218e7d7885b800e1ccc0dd8c130e4a1e9419a9055210220467998038880b124420247db8572228a3a1c517024b03442a140078e6606ec0038083001e001e09287330376414c00390128d571c943d08d04824b3ebc003c73303761aac82980070e6606ec12481250e2e3aaa0b1c75d02c5049640887330376001c3558817049204947558719082a1f6c732803f0a3223d45fc816f04821514418907b025a3e6421986a9072a0eb41e7865516ce1d0c669805b120e284c4f08a11143a31bc4ca48118e6606ec00386ab102e092475587191021205e35f81d11f29204620a80070d561ccc0dd82490fb600fc7328bf90a321514418812d0a1610cc3548395075a0f3c63684b71112227c47981631d7216643ae89f50256262a0b1c16313e51f6e01c8345028a00bc46546ab98261c9400387330cde06ea0c8c50b0065049639981bb000e092409286ab0c9206443ed87e18b9e181c302869b1a351f6e3928eaa8d571ccc0dd8007024a1aac7d747bd805e00b435146ab8e4a19be1248eaa8c13148c63c4607805a05ac5774605825a00cc0688608824b049480945e39c861d52092c7330376001c0928209925e1a441cf9059119504960038733037609247558719080a08245508a17024a27bc538854f18f22612104c2b3041110162e68697081a101488942978ca20ac46244209849204b4647826b02d601bc01941258a4629ba023c5f3037217ba003c7330376001c02380838e4a41345144047800e003e517875d1459001e00387330376003c591872514c2011c027c75f14b5011e2e69055009e0cf401c85790da2198420980470f29013e82a8f3320d5003e00387330376003c354804f010629343928125148d020e35486ab1c72291c52286911921013e39981bb0106013a102c75d13e9020e39981bb000e003c3548d530106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404c2ea881688c72c84527417b8e361c5c0e88bba81f3404c21188e9072901e60bd80f91826001c3d6915f00f2065412484630dda2c8c1a2866f0a6614d409685e31f7d118e0038c1301f205ec0ca915f00f2170423d8475007204b412480d30e8a0b9429a8e3f08c5170612487ad0b820d145ac866f0e2214cc29a906f03f23efa2e0c2490f5a1a9408685c10b8e14d4279875122cd1a96069824916b22dd476382e70e220c3c8378ae31fc1065607c817b058e06543ae8a1d141227d452c89c3134e0bdc4948c608cdf2d3c27985be83e73a4c405407982f603e460980070f5a07cc03c8345007e034c3a482491bda11ec09682e5127e07bc83790a30d4901e60038c130f5a07cc6c5824902f603e45ac866f164600e423a891f0d7a2d3c3e7906f00f206b2337c2491a4a1c3409688cb0d4a1f3c0fc846283e705ec60980070f5a2d9c80682bd0eaa1c6438d866f068a00fc06985110a2e41bc2d68ded18fa1b8c33981f305c919be38d8b590cde2c8c01c8475123e2ce45a74af39436295c50389c1134a2bcc4c44b6782f6304c00380f9058e1eb4279875b0ea606543ae801896b309040f481f305bd2ce6837802716712c8e01f87498eea1b8a337cded1a4a11d459d85a181a600e20bdcc13000e1eb432b8dbf004205ec2b18567007208d42d082b10eb6070c2d2821d0e25168660980070f5a195c6df817b0a8a158c2b38039046a008407c866f063a3c647c882171eb61c4c69281bf0b4a07e43a980330e36034417282e90b421d22337c2350ace158c32b87ad0cde1d4c2d287130e2a1f240df8adf83f205ca337c2350cae1c6c5918f5b1a4a2d6438d8ecd05ce07443e7417b800e304c3d686571b7e00840bd823515be0ac433781c495bf304c0bd8235007a001c3d686571b7e008407c8adf063a3c647c88f5b1a4a06fc0a681f920de00cc35280d121460ba42d08a63143a28244fa8a5913860e3c3118b2a95bf304c0bd80070f5a195c6df802116ce1d4c56f80d1174e202c8094ba7800e1eb47ad8ae18d7e404a56fcae1172e41bc0138ade972f2ed483b851095c308d432b87ad1eb61c5410c8b230b5a2b841714b67846a195c38d8b231eb6349459d8b5981a200cc1318fb896771c6464b8510964700f402082190f920b9c16f81bf01a20b520bdc00718261eb432b8dbf02f609241588d0d0cdf05942d8d06f210505ee0038c130f5a195c6df802102f60d1401c8475169e41bc11d891f03f23ef20bdcc130cae001c3d6803f01a605ec08687750dc616c433785c50e161c4c0fa906e8cdf16b48a445b181a6195c3d687450ea614d4837871b04761c340f7826305c9006600c89c28b431d745168a1b13821fe44c4417b81a61eb432b8dbf012204740978ecd0ea616c48a440f9800e304c3d686490cde158c2b380f90b4200e40bd8b231e32084410b8baf0e1a1a744b64b23964603445f486a1035a00cc23d8b59175d2c8e1248b7505ce04b41068bae82f7159c32487ad057a40343aa85a502f63c642d3c2110e25168607c80070cde159c2b18c130c921eb42798d8b0ea61c5c38c803902f63c6410887130e1a168435080d10b4d05ee38d87171646034457782d502f52c8e38c87171d9a14d42d3c51506ee382a07cc0070cde159c2b18c130c921eb46df802112be00e411a8baf167614d40688b2305d20ca438d875300f6169c07c4b239826001c33785450f5a19246df802112be159c2b18039125e3fec3a4ca1d145e270c3a4898a925f1a442e68ee48cdf304c32480070f5a2c8c337804108ea0d145cb8b67169e14cc29a906f0d4224bc48f82bd03d207cc8508754972f11d432487ad1b7e2d3c29a906f0d4208ec48f4b4f8b8a458409f851101de358a337c00718262c8c5a78b67172e00e433785330a6a24bc837466f8f5a2e9c337816b21052ed60e59082974f04b4187847b1ebd2e5e5b386490f5a0af401c900d0eaa1c5c38c871b1ad203443508aef0bda0b54438837705be143c2d68e1696cf008c32487ad09e6362c3a987170e321c6c6b480d11f1235643508aef018217b416a887106ee0b7c2878f19068a08442da8712969f001c32487ad1b7e008401c8235175e2cec29a80d119d92cee11a86490d4200cc7ad81670f9206fa591c649000e1eb401f803d01a635a43a987750e8a1b8c29a85ad0d421c2a58ac22f19e52c0e15b90bc959b13cc76c865f0ea52ab601081c488571e042f6842b00652a0e15c813d09e6030a4a1c3b3186124be0b58fbe924f41bc66e48e58a322392478c2f713851e062f881f90bd91df65168a61140e375c4c44775807a00fc82e474581a64522122c2bb1add001e00382f3048a13741de9006848b001c39482f30aea2ff472682450f421d12122c245000e0bcc2ba8bfd0e521dd435388f08eeb001c179857517fa130401c8573a0aa3eba260c03f1592417c3ba4245800e0bcc2ba8bfd0e522b3447a82450ae613043be906a8983001c179857517fa2b3447a84c08efb12344118f3305ae0c5a2b9d05509833b842e78780848b001c179857517fa1234394865112c2203401084c10ae601040c682450e9e446422b845b10fd15ce2ba8039067601846f087c904263f0a260c03f20be34da179c4c105e6409a260c00705e606642608cdb201513060cc800705e62ff42bb85730e521df449387af1152) (ReplayFast.packedGroup 6 0x27a41218a4080a3304c028901300f218f42a4849119c1152603c87270eea15060ca803715ce18520eac21f0dbd014602880790c7a1c9c2e981d50d8612fe1e4861283ab07543d780790c7a1c9c25f84910a2623d444f819500720efc11b86c51a15051e04881470239075603c863d0e4e12fc248851303aa0df45fc85170d8a034430a8543041e10dc217870e8a27143c28880d3098f0df40ca44bf897e202c068842989222d120eac8f500f218f439386190c261b143e4849103aa034c07c82d79a960b8a028c07905ae144c02884290a8111c61e48a8a8853010447a863708523b842f6843303aa41c2214c6cd079237da028c051202503e61248ae880a3144c03c80510eea03e480b847081f312fc34b869909ae03447b887210ce2145a028c07901f2014424684c7202e22642e98549110a10a22a4c07900a212342e980f91132131c80b84bf085323d41e583870852150c7b8886b03a9131e2468511079632c2028c05101f201e42638541a026405c44244c7898e0142289cf652025131e020803f0922370c287405180f2174c07c8051202e404c03c84bf8eea11c67aa803880a301e43938f6500a2190c1df80838c32184c10e86de80a301441be902880a303e43dc80790e4e124484187230a2200b41248cc901a63e246ac803908e2008c622808300a22c02238c7270c8a061430c42d78ba601e2168c3bf1889020e0418a168487288c52c822d8a9e242c55541b7944629647e084b6832b18643e4861281f301e439385cb0c6e03e4246872307961864309887f188a061422b84150dbd03e603c86370b961c9c3dc81b7008203e40ca80790e4e15b427c8d29030d06de03c86370e4e1ee43aa85cb0172389c0db82bd0492124457441b78f7201e405c86370b9606dc47a822d1dc22352116c3bf07360e520dbc0790c6e172c3938ced01a600e424881850a1e0df430c40b980f218dc39387550ada172c27c82b31a52124470580b90e4504ee22b84530c2503e630a845b0c3102e61ba8c4480f301e4003856517fa3b9c19e87250f461e545738e4d01f213bc3a987570c9e19544d184710da216fc2e3869f0a6a06e409f80b907f103e600380790aca2ff4829800700f215945fe80f90e4a1e8c3ca8ee7067a393456689a30da2115c2288da111ca144a07cc00700f215945fe8ee70e4a1e8c3ca89a308ae124406fc51705ae173c39140a9867600e203dc7ad0cae36fa03cc00700c615845fe8c130e52158424684d9098e24dc3d687530eae10141be86490cae41bc28b822d101a02a42e386f90e0e0e04891872280c7001c7f5800700f2018c499800700c61ec403c84ef200a01ec1248d71060e0ab477e824320660dcc1358e3f027a2fa4172407b800e018c3d8807909de401403d83330662037c01c856308e216fc2e3835b0a3241bc09e87570e2e03e434090931b4103e635289bc81bf0cc419987b109de40cc81c833106660d6c238803880f7001c03187b100f206dc07c869f01be158c2b3803900f61c6c09d82d103721d1c78b8cbd0a6610e2168c7b109de401466c8ff8827711dc2d58cbd162a1524019407b836e001c06f856700c61ec403c84ef200a158c01c80f90d3e36844de87530eae06e415c86a5003e1464168854100f6170487a813b1f250b4616883810efd0b4666083f908ee32f4679820d05bd037e03180070f6201e427781b701f21a7c36c80df197a0b4438d8b3b05be034c0688d730066450c2dd803885a3018c003807909de1ec406f8cbd200a06dc07c869f1b4226f43a987571c4a0ae435280910a3234bc2df847100722ed48a340f980c6001c4de8a1701f21b8c2a285630072074416880950e360b7c17382e91ab22a0c8ac42d180c6001c3d8807909de40140db80f90dc6158c01c81d1153e1a042a2866f137a285c3ab827f05721a9428c8eab0e3e1c8420a85150cfe0b441098fdb023e12fc1d68cc1071226145148c3d17ed12fe4de89851452021c03384bf1d323d62371c00700f2018c27787b1200a06dc4de80df09ae1c6c3ab8f6517d60ae428c86810d4b30145308a57134a22ac074466f8f6213bc8028cd90ea6007c38d84d708ee3eaa0dbc00700c601e427787b10c9e1d4c38b90050736382a031c00700f213bc60987ad0caa11f40db900300c506de2d38567035f04342e340638cde001c03c84ef182619543d687530e361c5c3ad847d00c6255c2b185671f561a9432a81b700721c4c38a82190f9e098c16f40638f5a06bc34e86a120de034403180ef05c119be0038079182619543d6847d0cde255c2b385a79e32169c1a2466f800e01e42778c130caa1eb43a9875b08fa03e44ab85631f5619bc352d00d0172018c2998505192d19be32a81b700721afc38945e38ace33722e0c4770873102421c45bb88e20eec6e1909c83e7173c0cac39b151903e62b3877480f3001c7f580791826001c3d680f906660cc401c915f08ea404c35e81f30b8103e6609819515c203e2231cba908c627f207ccc1300f206540038041079e03e411b87ad1a4a1c4c65e8cf30b7616ac2da8753176a42820cacc13000e06548af8b2300721af48094423a2a229420cacc13000e01e40ca84232025170623a90610b61108e21184d70e3e1c848af8ce120b9065600387ad19b2457c0488d2f007211d4389823d0b6101e6609819500f2)) (q (ReplayFast.packedGroup 6 0xf3c02487a11f4e21ae82a868f8d1e21a63c98038902f016c28c84aa8f2717542bc86d103451dde0a180ed01e212aa347c03f20bd162e5d2815d13510f3e02487a1207d036e27684891f5a01cc15980db09da0acc54081b90eb10b3653789ef130a291c51489d7048f2dcc4134049848e1c94024908120aa2044392858b0091091e392824711560b340218869079e1a3c6f084e3063a1d4c272903d0f251a3e39280490af215ec3478725048e22ac18e80430aca0f3c43487770f27276c4f98a4b131227047358a2c8eef0b3481e43cf90d2091c02487251aba30bc27185790af60f3c3bb868f8f9e1e5a123c0490e4a091c84090551022012412387250b1736943ca86d11345091e392824709ca159467a424780921c9440b87250086162c34784e3059a21a40248793048e1d24461468f8ea61d5427682bc848f122412384ed0ea6197c89d868f094d091e5378489057a1d5432f913b0d1e12bc02d82470f131d8c4e2458b90d2012439288170b161e246528de7003d21a6392857509a6249240bc7990f2e3ccc2bd87cf8da600e22c5c48900921c94166804302a21e24274875309c615ec3c9833f042e1f3c2c584a68f9f316429b850319d6120c33d871f07020fe401381f912051e260218151079e01242358777808615ec3c9833f042e037c1ca42cd80921c942de8cc50d7624542bd8565059a195c685849d846a00e2166d053009224542b28cc50e4a1aec3cb88890b7a010c244886b042e084424e869518b2037c25384af00b613b43e78177048f205c3b189cb131e271c388897281bf0ddc1bd867e8093010c3928489009200fc02085790b7a37843ca831d15ce114422b87890a1e145c28c8c5910d2037c16682d91b421a7c123874d0eee22ae2768ed88eef27bc53789bd05ee305c7b088e711da20cc3eb834f008a088c563474d85621dda123c69f048e07f40b88b1b003e1d342748d908e9b2974537874d0ebe289a434c0490af2010c39285bd15350126392886900921b74854879480930124444c9af1c2501264348725116a012243fc27916fe38d2024c86900861c94244886b10fe1aac024833f0f26044c5d9851690ff010c6628db102ed21ae3928ae50f2e15ec19f48698e4a3ebc67f9024907729044bf89d1180e288a40bc9811486289460389d28f9f27ac4ba89e313be1c444c8417782ee29823c8cf7505c50fb627483ec8d9f122479f8f0080871e9402186cf0eff15e45d146cf8f4a010c3a886cf00711d4619b8cbe8e9b26844c2871114051d263278b128e8f3da403b47458d3e06e2021c6cf0e4a12240218579081e393447c40438d9e049c02182b700aa00e415b87a50e4a0cdc58182330f320dc40778dba80871c9424487450d9e049c3d28039066e3b9c3cc87970a8a15d41098747079e010c5aa8f0c8087122432f80432276140c25784a71ed21d4472e4747824e0e642748a5f1c951d1636787a50e4a16f47db471187662e940bf89588d9f1e942bd83391bc1131e3678f86827704ec26346f98922105447c46d98d9e19fa2e0c5170a1e03ac41d40a980f21c9c02880a90af60cf48408ef70f423eba16bc0d3067a15ec01e801b0922092428885c111ea2512054c05100f21c9c05487a122661e42054c0a900a201e439387a5066a17ac72640a980a21be42ba809500f20b5c3218645004615e42a280a900720cec2488cbf0ba61d2c3a680f9133244da032c2b300c91b3619d8cbe85af02a402886f90aea1c4404a85790a8a01e439380390dae0cec2488d8d0f2e174c1be86150dbe03e40c2802305ae1b3489b42d785ae1452366c0d11ab21b3443786d88e23014437c857900f21c9c01c87078dae0efc6c646f980f2174c054807900a21b8c01c80790922226423846e386762c7a36cc74f017d1b360688d59028603022d5c42f090512fe1d58541163e00e21d5c6d5097d02a602880790f4615947738ba30151020e013870e80a301e436680790106304c1d5803d00a2159c2bb863d1a921ebc31e8727030e18641df8b990a9321a43aa43ab810601e4609863d0f5e1c9c0288243032a0eac1e585888757457c3628237179234942d58cf2810701e43938051010618f41218545092203e480986b91c3618541d681750756159c2bb84151cca19dc28c86810a9228bc4fa89c314ee12dc5c58f608a931d7488f854887571b8c01c424388b211743094219896e28a2041c49100f21b6404186370df2404c3718039082a399480b86770372182c1ca40b9842a086472040838db2014403c87270df21ee412183ab0aee02e41df839b072a020a121c6f90db2014403c872704860eae2c483cb0329090e80986f900f203e402880d30236105473290171a9619dc17086a900f2105473285190aee15146a083ab075a0efc51484b70486221c4448b2f11e6125c0b189f6875701e462285770a8a10541ca8e6508660eac63691368037006c17346f980f201448af90130dc71b3c0e8902a841f084c10786148b4b16942d487528dbf085410c86148db3014403c87270082449c22c845d0c2619140c3405180f20144366c5d120251a9651789c30cda262a2d8cf9f1439014603c8c1300a2404c35c85b10d2f073c34a86788cdf10546bc405180f2174c028460f8c1e1c3a2e0cd4b19d916ee0178d3a8a9328b47f489c113e612dc62b8f788487) (q (ReplayFast.packedGroup 6 0x15ec55b8ceb0cde081c042813b0f0f10542e886d91b36085c719466f809217443658ceb0036122420a8da70cdd1d1666a87388e0b1cac47545018e7214043168fee83fb08e41b4819f03f9035602184a90e5612243cf860d030e00e406a885b1d59198e5168c0d13e5179e2f381b88c1b1cac08985170ba60df478344a98e561b5c58f8795066e1eea238c72b05461e7a09dc0230912174c09d8d8d216214541ba84a901aa3e247f982bf09fa039405f44679b6229ca184c8d911423cec6d890d7122e24ac5258a2d13e616642cb86b30252119c6ff42078f521d4205cc72b0dae06142e986148093409400dc01b0ba21b2c82a8ab70346256c77b401b8e561224024801b0d8202e437182070f2a0cf437b81b903dd062e0c5913e85b744943af8a57049727048568eb083df174c23880388173012400d84890172316428186c10ba6369455b8b61039608c437b8221037218341c340b98036159402486410c6a1b0439580431b4a2adc5b087a90e0a1bdc0dc84891fe6174c30f87231e02016c05c850d06fa187410a878705c61ef41748dd5224a2cf465040b98ba60e1c28a860d05b6088200dc0490e56010c05c86e30036172c31d824b18b214dc2988ce70daa075e24487230492010c1d0803921020cf406987bb03ae2a140f785f284971224117c6e30a2223dc2d0401b80921d1405c86e3091221ac02480430cc602e4371872b008612242e9847117f200e42049081067a034c00d89fb04921eec65e8239049502e655b872b1206172c24487230492010c024863b0aca0cec65f80b907423c0425384fd016e01c405887bb045e05b42f9892914d908be184822f06d124a62a289290a1a10245718a849253092430f9001119e24042448387075a0862481cab70086012433185450c3e174c88b83ad14da1cd44678901043102e662c85370a0a072c54287ba8093012405c83ab8dc60ddc1d58bf881730124395890280931cac02486e301721b043cf833d124b0eac01c418b8ebe062a1d5c72b0ba60eaa05cc04901721b8c244886b8a6221ac5a1490b8b9617b43c08ee1210521ae287878b81a6370a05cc04300921b8c3958ce70daa02e419a878b0b422a423c5c049008602e4244872b19ce1b54371878b0b4214423c5c33509120124021872b19ce1b543718c590a6e0c2401c80d3150a145c76381e906fa3114125c17109fa392a0b8c131199d02e6021872b19ce1b5437187bb1169012639580430af215ec2b280b900921b040b880390f521e2c041824a8fb311fc387424b89123fcc780805b0ba602143c387bd14fa1ce44688b930e96092c4f6868313e51ef65338a550d0629ca3c3c78713e227a44d58edf13211e1e84b8a7d0e7223445c9824b0e97295c81090c48497092c186c62d0c5e264a125d00111a22e4c12589c1215a0952125d13f05ee2b62041cc590a6e14140e5823108fe020c17140b98aca15ec2bc872b0086172c3c085f1032a0bfc0b68ab715da06147474049809202e419a80430aca12242bd872b1e02129c27e80b701622adc2e9813b0e46083c28a87d906d102e619a8c590a6e141454281cb156d0126021872b0af215ec2b287bb0e95010e02180490aea0f2c66b40438092010c2e886cb10d60b342bc857b049600e41ba80b901bd0b362358ef68497010c435804909121b2c2e88ceb1b9d010e02487250912010c16685cb0c6e1c8c18683a10be20964125430d8e4a122402485cb0c6e03e41d087810be217b47058c59033e091425782750f7a01da166c0490e4a0c343c382cd0086012439284890e8a0dd42e98723188a0ac412549038af215ec476c37506f606523c3c0490f0e3c9c166837700921c943a288ed0dc6174c1d58bf891db0b343a280490af215ec1ba87250ba606523c3c48900920b3402187250e9e12843bf908107ae1d2e0b886d7156d0b360248725059a0c363d0863d0d820c32166c2cd00921c94244874b01b6092c2e987228e970b3450a87868bd7061430b430d8efe1e543cb857b0ba61502166c0490e4a3ebc3d085bd0d8242040b8ccfd00710156124902f061a07ac172404382e20e840b8804911d20154021874b09da17ac47482cc8bd712240b8804911d21d2c25083d706ea17aa3a5c7250e8a1d622f5c0490e4a2adc36b833b0bd61d2c6c648eb8f3e044c28b88d586fa36320b8c171009223a402188d500aa0b32112c6d5044923a639287a11be11e1e02182cc859727143b189f282e30124392848902e2172c31b8c2901f21e043aa84ed1c1631641e787871d1e23dc2bd8185007105c616585790af6451446a82cb11da01242bc857b11d2122402a88e3091201240b8857b0a8a010c3928ab7067632fc3a585d302761b7c10788eb1cce12ba475c69f1b42146462c81fd05d229bc3bc88eb114227bc5238c69130923b639284890eae129c3c58c230492392a474c7250c8a1d543c38039030a174c59942cb80920b2c25fc6c115c90b2e46a84bf0912012402a82cb11c7174c07c42cb8912012402183cf0d3e00b4392817111c6174c16548e38dc61e7c36a88e3007112fe024805500861c942448645097e174c1d585390a2512fe2e984bf11cb0cf4471c0d3028d222617b888891ab01242768e8d1f5d1dde3bb8fb09187122472543cf891226b2024c049079e238a122c4ed048922265d68f60879f) (ReplayFast.packedGroup 6 0x14dc096872d18b2020c021837b01962034251902f04d60594162404580aa1cb40418045015a08946fc903c844b37e453740ad808a010c06a853718b2020c00d8224808b409402180d500aa316428c808300360c2400b8045015a173c082c3a10f0102b653e8739119e2a5c46b8ad110da23445ae801b0086005c39680830912013c131875f140229444dd89ed03163d84113823b0d02176c082814d0159041635480610e1e0c742308f790bf60f6a056c5fd0bfe0eb40ba80ac808b020c06a8c590036015418480430a3229845258a0714d227cc4e0862705321cec46888d7119e2e4c5b58ad1152e0ee4082814d14ae01140b383ef134a0d2c76b410593e6270414c8a0700362984313873b11b222844678a9711ae2b444688b93171e24ac4b38917096607643bd84ff0772053402285e1184a0bd41c687e50fc6224c33385fd0762340476081050abd0ee600d8a61140e189c4e089f30086005c396848907720c741f78f7907be08ec0ba807f186a43a21dcc01b14c21cb4021848900c21e6435486f30bfa17fc60e83ad02ea2694056c4cd098643a405681bc86131cb402184890f76339c260879910562b9c84d8457099a13542ca42ff847605940e24055a04a010c00d808301aa316429b8055044b3ebc0afc335002e1ea411e879b0f321b1c38d847f16de1c5202ac0d50a6e316429c8043044a1284252815f049204b40d68055205e09ac19e8f8902ca050c011907282bf089400d877b0742057a112c04301aa14dc62c808300363ebc00b8309025a089424a82ff0be9089612482250e721d1413f8f8e844b235c56883cd009e1d7c5138a0114a221d41d98225077234421e6ca61145a281c4f98a5707660a345d28d11134a0ee60ba823b217e05940df82af00410c2600d8043002e1dec184815f94fa1ce446b886d02760c6c027826302be3f5c53e873911ae2b4449a88cf12022a5c3af8a2713763c545888d6707710eae46486b68637298448b8967145a281c534826318710c262e787808277235c568813b009e1d7c5138a010afe294209dca61145a281c131887a816f1ea424485110716219c78084a7019e398405b813a81ab0354812422f8e2e10aa06ac0d5045d098e310862713f908be244808303af143c3c5851081ab020c06a82fb1f5d035624480830a1e0df428880d50e5a101426684d51d65035606a801b0086005c24480830a1e0ddc01e85111fe6219c3648041067603445da879f0e360b7c131831b0b7608c43ec40d58082020c00d80430f76035439688971959035602184890106143c1bb8ff301a9020e02190971f5e006c02180170aca15e4041822f156d020e7d7801b0086005c2b2857903ae14dc23f8c5903b214e428c85750a8a2adc0ff86c90462020c38780270d4207e418487350e7209fc280874500e609c2041c5650af21b2419d808283af075c812439d98362b6c62f41d78086075c84b422f8d921ea411b8d0a83af3ebc00d8043002e075c117878d0f061c6c38b8faf0aca15e45e8870b0d4203441d586ce845f3ebc2bc85650036010c00b81d70f061e3468585750af6151424e839c83af3ebc2bd857903ae1ea42f241d783ae3d0c1d08489045e09241bd8722873b118c398422f81a20e247d7801b0086005c2ba85650af615e42a28a7d0e72234446b88d9171e2b44450914d21ae08bc1ce847f00662adc118870f0d02013c62f804883af3ebc00d8043002e15942ba848903ae3c0425384fd00e21a8468f43ab81a203cc1948ab6845f298448b8a2d140e29a41d986271a3214b443d41d78aca15d402184891fe63ebc00d80170af615e42a28f01094e13f403880b7016a075c117847f00660eac4ce823b1c3e0c0a1d5c22f08fe45340c58303847607140fc870e845f00c456984630315089652d8a27140243644cf41d794c2245c4b38a2d140e29a452b89f31382188460d83b31a320a644678f971a221ab456b41a3855e312209dc36d21e60dc206aca7d14de26f418189ee80931d7c528401b803615d40248ef708d61b2c2e885750dc6068c56480388093006c2ba872b091201242e580d50d8218d40308b4d0e0a150206ac01b0092035436a86d7204a1cac2e584890e4604ec2ba8249079613341d08bf9081200e4046890b079e18ec0eb40d58e5601242e5801b027615d411283cd0a72035431d83cb0c25089609d822e8093006c2ba848900921b040308225007a1c14320860c844b006c1d580490d8244643d484710aea1cac11244718ba6018401b872b079618721e6c0610aea1224287837705450eae024801b0d8215d439584890dc62b2401c83cd0986135440c41ef94ae270476f89a48093409400d813b009215d4395804309121b8c1d5822f0daa174c2388c590a6e29b40f79081067a034c3dd8cbd150a0f2c0f484cd0c3201fc085817506d209fc289cef50e7111c63958512845f15d4395804319cd04ee39583cb099d012681280430092006c2ba84a91b4214dc30f872b0912339c35486d514da00e4840833d01a61cd43dd851711a22a1420188bd038e19a45324049803615d439584890a1e14441bb80490276182c87e8890827715d42384049891215d4117401b8092006c29885651ec9006e09d804900360b3402486cb003629e209dc049003604ec166466f8c82061a09dc0490d96174400d872b0086)))) (q (q (ReplayFast.packedGroup 6 0x2dc1248f0100b6122400d8e8103da42bc2878043015a02bc0c58473080e114c1fd8033025a06b600f90bf04fe11c20c5c4890a22034c287803901cf09241e68409025902de00d8399016d030e0308094817b1ce439a8fef050e25a205bd025016e015400d80ad018602f43d483350f361e64363871b035a31641dc80388187010c056801b015e12542e78bb0817b02dc02a80ad018602f429c819b01ce1b1c472803881cf010c00d80ad00aa02f40618537016e039c1608c59015e122401c84730366062c72541b3803e0eec1fd418b88e60c0c1f58dc308bd030e05b80550086006c05680af091213ac0d985370186034c19e80e70a2e325c3cc837d0de20fda061c055015a006c02180af016e06cc29c85190912030a073c0d3067a325c3cf40c389d6050c01c847308020fdc00e83ad0786039c16982bf00b6025406140e781ce29f439c88d117261d2c4ce818b138229848568af7134906ce24481d6816f02dc812419b80361cb4268880c82bf1d144678a9705e236c423141418e56363205bc0ad017a316411885390a32015417d86c90086006c05784890dc60cec0e5879f04421c5c38d81750f020f3c174802705aa1c3c23080b70582230c1fa81c5028229244df8a730f7a27c44c3812b190505064ce82da816f13ac256805b016e039e4df8a730f7a27c46058888816f29f439c80b711a200745c983fd0e960eb407340bd80aa06ca057c63f002d015600d8399156e01540f6857b003644840a080430a8a02b4057851918b208c405e815f0f520cdc188836e82bf119c1788db10716292a05ec33b063502be02a81ed0af6006c8908141015a3c0405787a9046e0cdc1b8826506dd02be02a8f01003644842ba804300b6425c0af874480ab006c1cc8ab7015a006c24480550c96173c5e285f10f0213ac62c8f011eea05b411a80af0f520cdc3a340af98b23c0481280ad046a398402d80430aea006c19d82e3058208541a5909680ab02b4364801b0086122402a853918b2140c11882f5002e066c3d483370e1a009c1b5836f1b7602f405784ac8337015429c886f204a02b402a8c590462140c28286c90aea006c02184890676072c6118d8f05c6088438f82f5070e009c0ba8017075a1c3c1f283e71c96031c13f8025212e039e6888940816f26747fa88d1172644943a5875f0495015605685750a8a006c0218489094e015478084eb005a016c7ba80e70a2a0e141be8173037a07a405b87a9046e0cdc7b440b7a11e02dc0cd862107dd06f62448f0100b6006c25384eb015a1b24021833b06520c2455e871b041a08543d48db30582005c0de906d08e3425c3a288d91712328a056c01b073202b2231c66313b5110e0138c50883f00f437c40ada07e3ebc056868f1f5e00f482a86f8836706b400d40ad815a3ebc55b86d3192902b605684891e0242c420a8fae815b02b47d7419b833629244ec89f11456301c4c3419b8e6a23645c488cf120229f40d9841f0336433220fc9b512e226c41c689aa883300740c343ef907627a21eec6390b961e021edc2b51a4d06b624488df03590f3e19d8fb8879b2ed479143b9867a034c763438d82560a2c7ac438b989627ca14fc5cb053d0d2e3a288d9171223445c98a7d0ca606f40e1814d002609544d88c0f12e10c6e1248c22861312242538f0109d639843c842f58ba60892117c41f0832165a112c3bf070d07a63958cc682bf23645c48cd51945015624484a71ede3c02022c3370da61e6a00dc055008a2e6c00d413b8d2e0c8200dc04502be1aec00d8043002e0154112803f03d21e7c38b8f650a72316429b880b08fe04ec33c41e9808a057c0f4805508d50896022805502be07a42448225044f104c2e0422582be07a402280551eca14e462c880b0072011435d805508d61e7c38b90c284271a447b585ee83d3011402a86bb06421e4c34b871713461e7a0d6c4891d4214420afd03f02be0154022877510d1057e0228083a0aa40fa02ac043008a020c02a8179211d015602a80450a8a15d40d6815f015a402202ac5750a8a01140d6815f015a01520d6c01b14c20114056905080ab0154870415f940e0154516413b83d21c3a05bc9eb1372066c4e940838086020c53640ada0aa2ada041c01b0a8a15d45018a5d145201563138c42808b020c24480450a62143c1be80550e5a133a02ac04500aa1eac24480830a62143c5a180ad01aa04ec1bb838b07ba219c23d86f5019e0ce4019836f062202da09dc7ab091214c428783770e05035617d878a815b01140418055003640fc3d584890a62143c19a8ee90f360ddc22b86dd094e12bc5da821309ce0b7c183874680ab010c84b848901060114298850f0036015427180d52282057c3d380ad08f60ddc0f68703070a00cc354860702761d120afca0313ae29743138735119e2a5c4f78a29181a261206ac0550912020c02285310a1e2d0c06a87a706ee0e2c2e184e71d11035681f80558106011402a8b4301a61224298850f0f4e370c19d8da2815b1e9c5a185311fee1714273916080ab29943af8043010601145a180d1091214c4287801b14c2281c5168a6f0c4e1e9c00b8735201e235c568887b0d521e54117831a808b01140219096808b409402280550e5a035429b8c590a72020c00d8043015a0cd40af8ffd035a130442440ad80aa0114124844301aa) (ReplayFast.packedGroup 6 0xe3c02d8db908d2167c08f812902561f8c4c4854b134a0abc6ab41bd8d0a1b6c02587e483731cd44688b2f16ae3bb43f181e703c630920d9d055035b006c482419b8aa23be206ac04309521b8c812878701a906562a884b501122b3c30140ed8e6a233c4808e9111a22cbc5ab8a9711ae2b445218951139e03b425b8cf716220b0a0c5c28d0e7a233c54b8bee82fb23347414149876a2b5c25c40b985da0d3c0ed82c8815b1fa4400873911a22e4c2908c4d151201ac0a48bf48107174c30e849106fa23e2021c043156d015631b85cb0329010e056804320aa015439280831eda40f2056c04300aa1c940418f6d14dd020e00d80790ba21b4c10b902a80ab010c82a857520ae05f402190550aea006c04181bb015a0cdc1a486d303fe1514584903f0f5208dc00b8d250e1a1c4c05c846104fe1ce446788d91202228425b84b91d22165c291805482fb006c021905521e1020e02180ad040e020a056c01b0aea02b42a2804320aa06ec0a1d0f120ae0b2c0ff814312aa05e400883b514fe234446788d9165e2a5c4508b5721ae2fba0bcc17914fd050e4e7891d1272274c4ed90ff14fe234446c8179165e22841da83b31e721acc2cb87cd045e2afa077c389072903b60088a43076a2fba056c04320aa02b4847804301da0eb439585d1010a41542ba854502f244f439c40ed8e561e1c70d40b7803643c2056ca6d0086174439580ad0e721cd430f84c7227902b6021857520aa15144678a97120227bc4eb8219075a014c0ba90d1051a09da021c01b015a010c03c87a50ea1010e05683370af215d400d8043016e06ec53686c90f5208dc00b8d551a4a1c3438d8cbd16de44b484840b78aea0554021801b015a0cdc0ff85451f5e1b243d48237002e3494386871308c2241405c827f0e72236405b88a1148a2fc42cb40b986d60dc465e8ce503f603bc18c40b78692233c46c8901114212e474884b70ebe01565308a4b076a165c2ce8c33011614943a040438aea02b41038a29008602b4103876c808702b41038a6d015a1244103872b00861ce439a861f0e0e187c05c8bb71baa092414f4043816e02b436b82070e5615d419b854500861c1c2a288cf120212dc1d680550c721a7c6d081b91f9a09240cd404391b22284467890111a22cbc5238a6f0a46010c79c40b7803602b41038a16815b15e400d8faf0d9202b403c87251eda1e8431e821b04222e6430b8d0b07ca2f22056d025212e15d40aa801b1f5e0cec0a183d10aea03b400b857b0a8a02b412487e1016e1ce439a827f133a08d43a28095003a1f5417f81c5042a181416f802f04ce220205bc90503fe234446788d9171e2cbc5ae890111422d5c25b84b91d22435c05b804f0ebe29144f68a5117e23ddc3108c8b05f230b205bc1ff14d227cc5308a4b14ae3ddc31086850c420ed4044808b150e01743f28687016d02b6751801b0a8a24140a183d103fe234446788d9165e240445084b709723a4486b8aa1015a148c79c85970b3208bc21e846901fa2a52056c0ed0036151448288d1165e2d5c4678901096e3a4446c88a121ae2a8425c8a9703fe29a44e089f314c22c1c1da808901162b5c0564143a04a050c84b415582fa289a0a1c15504920cec00d8faf0aea03b400b857b0af215140c58e230e7209fc0a182df05ce173c096850517a21a6c1cf8438828708541068745164e050a0c5ce230e6a098c4ff862d149d055684b8ea30a8a15d407688cf120240c42ba85450ebe42ca076cfaf0e56055431a87070aea3ebc0aa86350e56172c00d85790af606541d68491010a15141ba818b0e462f04124825901da06b40bc8745149228ac4f88a730c12261a0d6c9791391062e2bc857b1f5e055431a872b0b9606541ba80851c1505563958faf031605520bcc8cf120212dc82b4155a04a3ebc2ba815500361514482817914aa288c4f48a41133627f452b86331832148c65d88cf11b224044508d01096d05e600d8faf02aa24140bc8a6714022fc4186838f1b8105e62ba817d02f215e47d7815506761cac2bd86c9036623b484a830d035906ce00d81791f5e0cec395890519fe1b2430f86f7037206b45248a0514e61ef41c7852320b617720d6c2490a8a1cd44678901096e0eb40cdc4910ba618741c382150a1a0b9a0bcc72b1f5e05e40c5c0af0e0d05e600d85751f5e15ec0aa817881db008c2ba801b09ee15ec0764179857e050c211875f15e5050e01184f701db3ec40a180ed1b1e36da0aac641017102de0aa8c24815b02dc02e8a87039202b205bc3b5165e2c1c78a808900ba2a1c3fa8153015b38643f2841b0b2d015632385ea8087280c68082188037006c05680430aca1e9c7c54043815a010c35d80b700aa3d9402140d5807a01043958ef70ba2150202ac01b073202b402186bb00aa02de8118c5880ab010c73780ad02f2010e00d8399015a010c3d480b70036448402a8c59047a40941888249066a0ee47b3836e80ab015405680430f52006c05b912103da122428785111a620354151840919ca3a9206ac0d50159010e00d83990085057e4ce87368087010c0c5801b016e448402a819b02be119a0c5c01b016e44840c5853718b2015402180ad015e092409683b9079e066c01c86c7049204b41e7803908e606b4817844303e21c3a0d6c05b094606b4200418b891201541eb902500aa)) (q (ReplayFast.packedGroup 6 0x1ac1918a870fca06547bb4083809a002402182cc80d7273c47f893913b643fc4e88a7f051a234446788db189a2cbc54b87d700d5016639a88cf152e290c4f3805901da0a3406a404f8baa142a026c0090086013404187170e321e3c027841320ea19fa041c0090086013c3688ce70922078438f8eaa809b002402687170e321c6c02786d10dde2a4c013850b117d013e02180090eea009401c404d808600243ba80251021002600d804300120134041804f0375020e0268009004a010c19a80e714d9013e0418a6c809b4094004802500860cd402680e71451013600d8043001202dc06e8335004a050c0aa8fa7002e1ea43cc87170e32013c02681db0bd9013619a87a90f361aa43cc871b003601341838a9105be034445d8eb6809f006c1bb85170a1e0344446404d8a4602f446888d7119e23645978ad11202228458e804f002201343af8a511376066c31085ff050e38ac5674155866a009402180e7148d050e19a8025008629bc073c7a90f321e6c38c86c70072034c59d84090a2d037619a8a13065e285c4ca87a9052218a43cd87390d5231da05bc0b70012010c0418fa6816f010c0048a6f01071cac36087a90f290026004909680bf1cac78f40499486306c5204009a04a05540418faf002e06b402f80491f5e1dec146873911a2233c46c8b2f1202228400680b71542148c79c819b189a0e2402d804d0ebe296c00880090c52267c75489bb02d217d434d902e80130a34626805b0e7223445978b57119e2a5c46b8ad1118226ec00480c386460352004c28d0bae2a1c3f987cd10be232435b8c5b0f8a02247a3827b001205fc20b899f02d240ba05bca6914c202dc061862703e6281a06ac18304ed030e1468739119e2404525819b0022259c00688d1165e2d5c46b8ad100861abc54380c3063a0a3439c88d1165e233c480801116ae2a5c5f640c38d8e1e7c2e7871903b617b41c48cbb0a3238640ec84268093012402fcfd713e501264a0828d0e72233c480800d0186017c310804880bf0a3439c88d1165e2d5c46d87d711b222844678901152e235c5688b5d16222a842918f39189a1d7c4ae8a511182376417c838f000a017c035c0dd00d5017e146873911a22cbc5ae852305f237644ae8c4d119e24040cd8a9711ae2b44191805f1221030e1468739119e240400688d1165e2d5c46d87d711ae2b445c78941058e3ebc0218967149629a452b80110336188434286af150e1fbc0de81b9138202dc36380c3063a03741a78be103ba1a1c61240c3807e21cc52b862114d2259c3cf80c30e32072428c8e190a22143c0ec80b981a20a9205bc025003602be16b8038810740940aa872b008602dc360879f063a06b404180af015a02e40ba8a7d169502be01286c10e56010c3cf833d0c3e00e418e80af0ebe29144f68a5114fe326c317862d11a2260c4cf8a01165e00741e1847307f60e2479c40af8c3e1cac02186c10f3e0c7400d8a571952326c3168989140e124400e83c308e622641fd4083803602dc0d6872b00861b043cf831d0e6a020c46888cf11b62cbc54b87d716ae02bc4ae8a4517e229a44f688750932230406e89bb00d602e4528406b96ba2cbc6ec82f90f96200413c8ac1011201aa057c1d7035a1cac02186c10f3e0cf401280af0c6a249205cc5cb0e5602e2057c72b00861b043cf833d058e0094550875f0e6a23445978b5711b61f5c4678901152e2e3c18e896714ae00e4146819b0d0a10ec06e80af19763f542ee849b03ca38643e58a87109634d41a7824f060902be01c831d07120e3c50380af18f60f0c2398c9b07f610644c440b98922457205bc7bb00861cac5d18025116900461da80b6801b004400684bb124102de2a684b6810700440068cf712410096021803d0036009403c86d701521c9458f821b0105009601280b70086107a05bc025204902b62e58ab480b3273c18f89e6804b009482a833b0ae61b240308154804b006c25980d5004a06ec82a9096804b035400d804309fe009427180b721e2039c17d895500b23ae43b182fb138a29fc4688b2f1e720e243af8e7313a9016625981ff12ce245c4958a4b13b627cc146831f0e72234446788db165e205454b89010fae30346838279033603740c0808900ba05e42a687ef0fd202b440787e300b202e205bc0d500860094259801b03fe02dc07382fb028625540c58195832a188483241959d7241943c4873511a22cbc79c8391071e148c24c88cf12023a442a8854d16ae23644508a9711ae2b445ae876305f224e4432828d00bf017c0ca852e8317259c48b892b1496276c52b89f30a9a18840c541b3918e1ada073c025207d02de05b802581aa006c021833b036615cc36480170f3e1c5c38c802501ce076c2f6837708661d0a0edc6a10d36034459d40e7972e143c06883770855009682a80e71282188401240e7a0aa010c17d81ff00361cd446888d7119e23645978b5d15a224044508941126a2c44073895d148a440c5f88a6914a227b41c783910d660be43e6891110ee04a415340e780860bec07381d78ebe27ca073d05512821d7c39a88cf1202235c5688b11126a23445978b57171e0cec02186c90f3e1c6401e80c320aa07fc4b38a4b14ae066c3e68a870fde21dc0de89c103921464073850e83931cd44688b8f14ae1a144b38b2f16ae23644508cbb0932) (q (ReplayFast.packedGroup 6 0x2dec0a180390782372422d818d038608fc1b3835f0f3606b20a1c02902aa02ac15a801d0466070c1de8142831702ac01482b5003a01bc052815107fa0ef404a4151872e33940198239031502ae01482b5003a191c0de80ab00720f0c1ff8451127622dc04a40ab8c8e0ad400e8029022e04c442683bf00de0ffc1fe842d014f33941f9803280530074014864702a200fc053830719ca0e5c05541bd830a08cc0e140ab877e0fec23c903e814f029c014864700760ad400e80ab04e205e401c81170ba60da41df819d0c3106e623683fa823b28e45238f3d145100a626f8029023a06e419a8f8916e906e601480ab023a06e2076ca6114ae29cc50d8a2d149628f460d851b0a8e03b20dcc00917be1ea45a4411d8052002400e82b5037602ac26f84f109ea01fc18381b9023a08fc3d48b910faa1e7419c8036823b29ec08e41b98012187c32c811d9c12233c480903d145a292c79e8a3c8053007415a80a70376137c27884f500fe04740dc8271060e00a20ddc6531c6100a653d8a4714da1cd446789011b3200a20dcc07f09ea13c426f811d02d206b208ec0ab056a007411f865900d2062c672811d08f2314a08ec16909be029c27884f500fe00740d6865908f204740d141ad94f628a45368735119e24047f284b883470e5c1fd41958a3e146c51e418b956605e6020803d0466070c01b836882ab0ad400e884d07fe0ff409b842d028f339475a8032823b0ef415a801d023a070c0a1c18d007a025208ec3ad00fe08fc119814306ce254c08e824906fa0eec3708db50ed9050e03f803b056a0074617811d0382025412e811702620db208ec23f0346050a01dc01d056a06d401d81c306c202fc38d87171892154c11f83631abe213408e814682a3137c04a414789be01fc38c87171e120eb40a1ca7b024b29b467b8a28823b0ad400e803b038608fc3958e69023900ee38d85530e2e1c6400e803b0c223c2201dc2b5036a0c44183803b06261c5c0c6821d1552409208ec01d0c8e047438b87190e360efc7848552823b191c2e983bf0c26186410e811d056a007439082491e1233941388165033a00cc09b80bf06d2045c1a3411d803a191c1df8553072e0fec23c8a7081ff04c46ab40fd8b9618e42f640ed91a2233c46c8b2f1202228424b8f4d0b2e0e2474e40e588a211742e340dd8c9e13a43fe40d5848e2772064c075056613b462a80c8817316342598a3f1ba2147463c409d80b6014404e8e991e79014651f805100b31224471404593861a944c5883f10aa35aa00dc0ff01fa09e200bca1d13ee2962004c01b0012005c03c80a91e6e409200bc0170012159405c804500821b4406e80d50f29011600b80b900121594072804500b21aec85b803880b300242b28059008a00e482f903c81cb005c05c80ed00121594072906709c640f435d87951df61e6c38b811d0dd6107c19f411d8d2a35f438640ed8012159400b80b920ce29bc35d846b0f35039639588a68173005c00487ab017200fc02086d101ba035419f8f3281bb1b4400485650922408c49340b9802e00243d39067207d02de31d8ec2802f005c81240918a6a41bc021c16715dd005e0218091016e03b401c877f14ca00242b2801708ea16f4363870b0e261c640fa906f0b8a143c28880e50549010e3af804281230244021d025016e010c06e80090aca29bc00b80ed007211d42de86c70e261c2c38c81f520de143c05c851081db00242b2833d01a6420459d87190a66144206ec0090aca1cac6ef8794816f03746d880b70012159419d879b0d923e9c06ec0dd2049039e39586d70f29037605b80090aca0cec3cd86c914dd02f62fe8b25183102de021809180121e9c7d3404380121e9c53740258262246a004c01b0012010c03c84bf004901863228c2e809b02440a3811d01e233b2012c0a9207d00260218025001201342468227204a013601280090e5a010c030804d0da20fc467340af8b9618d43094061804a0024396801b009a0c5c79986a701a20b6402fc80b153d0136012804d0d8e3eba026c00900861234396804d004a01846738cad003623dc20784850a2e11bc092404d804a0f1c0044025809a010c012803920be017c19c80b680bf002402180250e5a00e4026808320be11aa026d02500121cb401280430036256c0308799009a1b743d480ae809b00240218025091a256c00d805f0072034c28888f5113d00260268009211d003620985d1076e19846cd803b0c290026004804d001a010c05e80250da203543ca87a9207d035620987170cc2074c33f40bd8da20544799879b0e2e1c640f087ba801b009400684fb0012013400680bd00861d8c03589d6817b010c02cc50700d629ba006c00900b2006c026804320ae43c405e84e312aa035452589f3001a276a06ac763139e271453f88d1165e3ce41c48e7313ad02f6004804d00b2173401280430e561b2c3ca87bb0c6a084a041c79f1e3a1e6202cc01b009a00943bd84ff0106016428380830036010c00484ff0ef600940268059016f40fc035c7a921b9016682b895521e2016416590f100d60036146873911a2233c46d8b2f152e24043eb8b57001a00440cd831f1a0e32bc56a827880b32904310805880d7273c47f891d1272276c87f803913a20a3453f80fb0c42313446888cf11b232ec5ae890111420e4417c80111d52) (ReplayFast.packedGroup 6 0x2ac0198037056a007432381bd005200ec07f8099016204dc0558033003a00dc32383fb086213c40be82b5037a13d42e9803b044a1c6430c80ed04ce06741b4837306721ed2076c0ab056a2bec5fd8fae815700dc323819480931c7c3908386806f00a415a804900b6355c08f809909d613d426f84f1006e187c32c8143148e29b439a88d9114202ac50d8a2d147a146c59a40ab8a3e166451c8547145100de01482b50092016c6ab8131026e051c00e8037038608cc01dc397015600e201bc029056a012402d8d57026204dc0a3801d072e00ec01b80ab877606e201dc09909ea13c401482b50092016c6ab8131007602ac0ce80ed020204dc0a3836b02aa1ed410e84790e1e1a4c80941018132137c27881550082087410d80a70f3d03b6024805b0156067401482b51aae04c409b81470132137c278830706ae0d940aa8041043a029c692879b201502ae01482b51aae09c41b0806880930ad400e81bb013213ac27a84f100920eb40b281370cb20422024c0ab023e026427584f509be13c400e804900120544088823f14f6291c076811d0202286451d81251455054630f8659148e047450c8a3b1456329c092c547120d047639a88d1119e2cbc480815114163d345064111824a0552024c4df09d613c427a82b5009205d4088823f0fa9044653d8a1714da28a4523873511a2233c59789010932164425b40ab8132137c27584f109ea0ad400e8111075a0fa41f281bb015608fc3ea817500921ea467d8154809301245158a25023a288a024c049143229cc5248fd10a46241a024c0491422284c08ec6211a1e306a024c11d02f201240bc818b110e2cbc24c910d0a46188452b418b836e12dc60d854f14c505e646888cf165e240424c81b70c42443208ec73511a2235c5978ad10932180c88640ab815629ec0048a1714da28a4523873511a2233c5978901093212dc2918fe8822304dc0bc81110082026426f84eb09e213d415a801d0376047209bc029056a01bc09b8d5682f30ad400e81bb007a026426f84eb09e213d408ec11d02aa08fc0b2ca7b142e29b439a88d1165e442c24c4155856a0074559411d8cb2050c0554111813213d4088811d028600e4092c029003a0ad405f823302f2099c034411d8132137c27584f109ea047432986590155047600e82b50132137c27584f109ea0474084c2b5003a0bfc08480328223007415a809909be13ac27884f5016206ec0a3811101561964084411189e2137c05384f5003a050c084817d09220e5c287842f07f5042600e84790345026601482b5003a03145be815507b6016c039811f013204440c58109035a049400482f3028605920d6c11100520f6c098801d056a191c0de8038824b04940b2cfab07fa283c21682ff0065049632986590cb602aa084c029003a0ad4062809907b6062c08f807300b605545be83bf06fe0df40d681090cb60492084c02907b6007415a80c516fa05540398099022204c41df837f06fa06b4084803904663eac0e081c302ca099c13080370f92085401982dd086219ec81241ad80120bcc0a1850f11c23eaa0c5c3bd0989044604c80291aea06b400e82b500520314039805b02aa2df40c5800905e6050c08881c9047200cc236840107120e945368a7b21bd07260d68029003a2df415a80c500e60024179814302aa01a40b28491077624ec7848032835b055400e864707860ffc2368033032b059411c80688317010401483db056a00740c5865b1abe0d9c559418b80520f6c08f801d056a0314039805b16fa0494088811d9c6202aa088c01d08e60eec1ff40ab948e29ec08880ab0239049630f8659023a291c08880ab8e6a234446780ab165e24040a88a0b141a12d47a64111943228ec5158ca702a2151c76240998052007415a80c500e6016c04c8dc908b2113c30f86590cb60fe41c491108157234446c8b2f114205442cc851f1435026601483db026200745be80a7077a007415a802907b604c45be8155014e123c1158fa309921cb43948587013207047848860814f160c0048588814b09843914029814a0654092808d0156044432d81430052055406b801d0316123c0d6821b190e00cc1cb840b077a029c1c341ad80720d1c1e0830704920b940e78033072e34820c5c33700720f04247818a832b0294088865b0156050c61083352049062e2be8cb682ab0ad403781371099029e092848f077a023405581110cb6050c014801d0e2e1c7c1bd86e507f2113c01c8037066e321c2c3847709950296088865b0156049404681430cb2029401780d7152240fa052c029056a02944268137028d029615a806f014a029a092c125060204c404a41258156044432d81430cb2187c014807f056a00740928fb1023e04f408eca47023a282c50c8a0d18e63cf208eca47023a28ec5158ca70a8e1f4479e411d8e6a0474467414380120262092c1110cb6196430f802900fe0ad400e8131109a01bc0a183ad02490476480811c8287045c053805b0cb6196430f807f072e0fe42308477085e109487d8a4702861cd446888cf165e24040a88a0b1e7a28320a8c1950931050e50c8a3b14563cf46498930822300a415a81430262213403780ab003a3eac088811702a207041fe826102ca099c1c0837d006610c41708d3d2049050e055802900fe0ad400e818b109a00ec0aa81bb027a))))) (q (q (q (ReplayFast.packedGroup 6 0x22b4019418b8f5e13b415c8b531f963abc3ad8b9f145e2824531861f0c92269c1d9858b14b1041e4a6800912d5032e2f38a14818f046406340c9890e1ca427680c901b6032c7d684330a7d035627287c6813b049475c875d001e0acc15881250c7a1c9c586809d0a8a12fc0ca80d51cf612cc471817881f311fc018824081ab1d7400782b10c7a2074517409d8eba027407c8195145e121c3b1875f13ba035453540f9813a00243d08761143e041c6d5409d813a003c159875d131600243b0897a813b1d7431e8727161a02744fa80090ec2279204ec09d18f103562e880f880a3386c35c837d0ced003e00788e900a229dc3b4818b13b5014600788e9009b1d740c5817c801f04945848eaf179e008431e804d05fe3a34269872711d20494586800f0a8a37447f484ff18b201443b19083139501462a789f51316014406a400f9d1a134c757863d0e4e23a404e8b0d001e01643ae89f518f2262a02cc1a31311013674684d31d5e18f439388e9024a2c34399804d00b2047652689f514ee28bc05c898a80b32a943b3811c809b3a3431e88e9024a013402c81ad8d72404a0d1c1bb13e505e60bc8a4d13ea29dc517898b13ba362468e40598912134c39385d31b1a18541ba83c903da016405380ab049241e202cc03d030d013631e872711aa0ddc74684d31d5e18f439388e9024a2c3436186c500b20d040d1805b1e021424281804d0071068e26990f7149a27d40db8a2e81571224574409d824a0274393863d165a02ac269803b015243fc3558e4681571c9c04e863d165a1aac09280ab09da00ec05481a2815718f43938b0d024a02743558b09015606b40de80a9007506f63a681d703b206f44f9851d00b227920ecc51913121474841897a83af1464516851d2106287a0dec1bb0a3a1d7402841bb984e29da0d6c125013a2c24393863d0d562c340d690f714ee28bc06a898a835b27d43b489c4815718f43938b0d013a1aac055820513e502ae31e8727161a049404e86ab161206b453b8a2f1316148c1458a1d015605e468e89dc835b1aac092858121ee02a4055c0590b01027609281110c7a1c9c58681ad013a002447487a119be1b04662827f0566384c05280ab13ce25f451081bb111e211460689cf22662d845728ded067a113c05341bb9866151425f40ab80121ccc29485270a3a33a44918909146625344bd89e5132e287c31880150256021c05088051012200c4038b8f10da2a5c42a8e5f0b263b043f140a59312269452589f3147a281c516812b193a00540438e9a813b18f43938b0d013a3a3415980a5015626244f9881d14ee309c51640ab8a3206b404e80a50a3a18f439380ab0912072425340ab8eba28fa052c1251611027631e8727161a04940d684ed09a613a40dd80a5037a3ae427484ed09261d744fa89a7177a262c50480ab1b1204ac00a80a110062a5c60689dd013a3f7a0dec989134a292c4f98a77145a281c412812b051600540438fd91a6502960d6863d0e4e14642e9848b179a0dd405284ae837704440dd874f037a099c12e8cd2837b174c31e87270a3206b40dd874f037a097c24f8722836f262c60389dc823b28fc4bd89e5023a0a2c0db41bd84da3bbc39081bd095d06ee31e87270eaa09940dd81c986f606f61ba8bcc837706b428c81b9891612ba0dbcce9143e25ec4f289971b0e00547ec812b1a6506b60928195001200ea0d1ce4721fd06567d9818b815230820bec76313b90496393863d0f5a30bc2e98bcd06fa049435c8615030e1b7c33f41258e4e18f43d68c2f0ba604945e6837f01f2409a092c7ad0c7a1c9c3608615030e086c09285a50f35044e17282df02263c620bccecf065a42e20b2cda914ed05465198a3d0d0628da0a7cd87143d051e503838f14ad047619389e4822304441ba81470f42053a088c5cb0c7a1c9c05781110239051e2e5863d0e4e30bc3aa811d06ea0dfc5e0825915d104de1968276824b083c5e4411d8b962f2c05740558e4e02bc3618054822334143738ec28213195c5964101807e023a07fcec710b20b82051c4d3090e1ca405184ad06ea176404781190985028e26984870146151466b83751c95028e73084d30e521d6415b827f0212040441b88a1014629dc5258989138227cc095832701fe0d42051c101106e22845c488351586134c394875904fe0adc084805b0eba2464496896b13ea293452c8a091316270c17b812b1ad638342ce859901460c9419184650a520f643f785930fc5040626987290eb209fc15b805b01fa040426987290eb209fc15b805b021203f484f8e610042094c17b8a4b131204ac193825506a6053411181bf02ea3b8c42188a101fd042602d8855106603f484f805b10aa20cc07e88571142398412980ff02031d744f940ff890e0bdc52589890256166461090130a323aea07ec9f513863f3c53b40ed89a6121c3948dca8163121c72540ab892613b47658bbc81331ebc5c3403b8a3e28f4525851b143500de1df839b07f5009600e82b5037a00a411f8b0b00d200e40988025005a07e40f581f703fa163c08b84eb00fa02fa012c01d005208fc15a8b0b00d200dc098803302e60efc1cd83fb007600941b9811701e602fa01dc6fd01f900de017803108f205cc1d286a10c1e0fea014c137006e191c01483bf021100a609b80ab006600dc1cb83bf026e) (ReplayFast.packedGroup 6 0x1a4c34080bf0d72174453a818f13ea0a3403788d116ba1d8451f80d100d2033c33f81d101c20bdc4e188cb023e0d12067ca770d02293434885d10d72296453a828d00de23445ae8761147e233c54b880b01b225ac48c86711f2a270c7b08b371a6a149c3e1406980a2202c34080bf0ba21ae453a89f5051a01bc4688b5d11b61f5c349800d0c8204dc0678a77149a1d8451f80d113ea19fc0e880e105ee270c465834500d200fc685413780a2202c53b868114ea27d4146806f11a22d743b08a3f01a21a4c00686410e02033c07082f71386232c2d3811f82360c52070c77918560382067ca77082a3b4a037c73914e9014600686410d7217443858a7702fa047c35c8641001a1c3411d803314ee29d47a989f5051a08d4111870b017e29342e8896b125a19dc225894b0072033453f88d111b62e4c3eb806900a20b84174830f01e603dc1aa89c301fa04ac754898b143a13ac1bb84b080a31c6c0284069863a045c086834f06a60bdc09589c313160abc0378d56801b02fc5268a7514ee1edc09b86810d22202c34a800d0e321c6c39780cf00d2234439c812f8526410c014898a80d3190411f812f14ee2cbc5ae8761147e04e450e81e109321de402d8d9905d2154c06882e5138635cc03485b08273190411f812f1052262c1498739119e2a5c1cc81ed0d4a1d8c18e8138819f296453a8a09048218b44688b8f165e1d8451f819d18b217741c4855c801b29dc05f87b7026e1a4434a880b0c821ae42e88a75010a184c0c28761147e1244067824319c20032067ca59141209044688761147e2cbc01c837d019e31640cec0171fb9061632086b90ba2184c1d68a7504b6061209bc641047e04bc05f86b90ba229d438781370c260eb4226847f030b009471e898b145e0a4c0438f04826f02fc09b8175047e1ae4320870f0ba229d43978677145e112c72c802513160a4c04385128273135c4ee4137847e1ae4320870f025e1744107844d08fe19e41f383e3161606fc73982a91ae504be35c85d10d261c3c08fc4250ced02fe32080bf00a21a5461581370c821744042805110161ae4309811f025e00e208fc37d1842033e067851480a3174402840bf94ea02fc3d989f5051a29dc32086b90ba21c6408f85b30b5216e437e847d0cee1ce44688b2f1eca28fc1bb8e73094e287400b8fe6823f1c6405f811f14ee190435c870f0d2a04dc3b189dd0272178c6104139817e29dc08f86b90c821c3c3b189dd0ba204e401c8185041e07441be86d882731a5438c8137025f43b4610411f8dfe08ec32086b90ba2099411a8039110a308205fc6410d7229d40e98223047e08ec11a89f5051a04bc01980bf00720d1423a8a770ec6277409b873911b61f5c08f85c50ac6308208fc9f5023e04e41f0916106aa2dd447840bf83a608ec05f820f06fa29dc3b189dd053e04de8378c20825f1a4c23d870a817f074c11f8235047619040d2819d034e29d411189f5051a05d435c8a77026e277453f88d1119e2d745c98a9704ce1a04349880b0e0204bc15189c3017e3d8451785190ad21712151c12f061e3df471688310b8902fe07e827b00b601fc04380bf1315099e35c85d104cb099433b41379b8a2dfc09b41d38c821ae453a870d0e2611d453b82670072074c34a86b90ba219fc132c37d1c361c645b68c2083a71ae4320870d0ce2202c38984750d0211f43488a5914ee099c01c812f141218b434a8d2504ca074c4fa8c1911a22e3c5f18a1d0a760a7e7f08c2084cf0614107837d076e07446cc4265807a074c131ccbd06660dba130c65709da0084559425f89e63c9212ec6c50d8600e212dc3c31b6509662e88ea684af1da43b78a2f0012287a121c041224e19bc12142558ba232320dec1bd0b7d092e62c90ae848318b439a42338e420e8472542318ca23042115c7250df61e8c41680390ade213a0b7c1f902dd089e6e48a0e843700c40b6421982fe235c56886290bfd085639582138c76172c30c42118a362f5a107c6411eb908362a38c78840f00240ca42058cae2d020ffc7270c7a386a0fec4e9013103b627780ec83e7037446240ed8caa214a052c2b1001d027e0ca80ed014a29bc31e809e81db292c02c872901da0ac4084901c81db292c02c8a771c6e1d9c3b28a3d14d203b42bb877481db121c725808f01d902965308a4b00b2134c394898913e629dc4d2817f014a270415e825714de1d64420861f0caa19245b58a0714ae00547b940a5949601643948a77202643dc1248d96813f292c02c872909a61d6424384d3013e337c25581e91c6d027e31e809f05621c9c2698b3f19be134c2438b051c960e84051409f84fe262439385d3013e00246628cdf0d8228f426984e50c26185451680a514960eb40ba82ad0a8e34e44e0409f80b61c9c04f8125161a096c525843f00b1027e4d2827f13121c9c15e87af1c261d4c51684e909ca021c5038fe9002a027c787880302ea240430c83ad097907c6276801d17b2357c15d87190eee00f47d58709031a1f520f4cc21202631642e886b90d2d016602c8a2c83cf1cbc1e2893b06f2363430c8a8f043a15a20f0ca1d0a4629da07ccd0b01f237b20eec72918e9076e39385cb1bee30dc30c41d98e52336409e89651aee00fc39f41d78e3643020dec0f1027d06ee5af8734836f32cc25541a3804e03dc2ea843306ee)) (q (ReplayFast.packedGroup 6 0x122c73e42a985720d1a14fc90d145d095e1568c1083b718dc0ed42458bae1ccc6de8621001a298a115c22b0652144428a8455007108ae0698ac484370e8425641af874e193c274840107fa113410d40ab815602a20bbc8cb0d2614dc2d1413f8e5a32b43cb833b168d043611a830881cf136439480e518421584202853100f1039607280e70e4a0d8416e40e5860605dc07387a301ca1b0436b86d5071608d401c803f021903960bb80e70f4609141158de1043e039436386ed035e00e2072c7a30e4a039c3ab8245060605dc1a5865f056e04fc01f80e4845705dc11a86d3058105de18187a30e4a039c3ab8245045605dc15b865f04ae0bd20bbc7a30e4a039c12282a502ee195c14f417786061e8c39280e7048a08ac15280090cbe05dc2b582a882ef36040bb430381ce091432a82dc854b1e5c3ca833b0469095e19b8339007208d4073847506b62ee2073c0e704573cdc160419f8b9618dc36082751bee067c1ba8bc081cf039c1a284d904ae13cc27780e7072e002411582a5122a1514181439781ce0a7e0048bde8457223c42280e7068a13cc00482a50ede08ac4bd8c0d13c9039e17a833d067600e43d18725046a1e5436380e709b213bc279829f11721fdc872429f85ea0cf419d80390f461c9411a87950d8e1aa422880e7063a13bc27984e509b228a452e8a17130a280c38888130afe26844de829f14a50bd617a82c087171e8c65f82351bc1039e3d180e70d9a08d2187c6c720950b5e3d0913305860c3a051c65705ae1ac405143818e52134c5ca437f8e4a3e341618f8500710dce3d38cff046a1e52131c6c1159104d609a87b30dea11ec131425d80123f8a0b2c37302c908de3d9825d1e8a08da0b2c75d02c908de12e8039046e1c321bdc3891b5d069e3d781a686f308d43cd4373801207d21b7c7a90d820cd4558436d8d3a32d21b3c5970b32107426d42a388aa0a8a0dfc7270f5e06fa1b2c4e51e490d8e2728b5a80df033c03743618c922bfa10dc3a7108e120c10d85f486bf03743a4435789da06221a9c51d0a8e1f447a7434d82fe0aba1a5c7250f462b321a3c4ed0eb10d164ed83419f6600246c041e78f823a52080c4dd0e522dec00f8643078a0ff40f38100867f13445e2432f87a6125a0f8cfcb03e1058e3bd8162860712cc181432d80123e9218fc00919110a9e31882a681731d7405c41bb8a4606ea067c48b019d07a60f48fb280e3122403842558d720952125c48904950666004819880c70024031431b89222a2a18cc6cb18b90c5e51e8a4b0a8e28b20c9c193208d0c5651e90991312155c5164313a23e29da188ca1b0ec22832110c1d104410c3e392830d968e0c2683f8038860b1e94392882d0f2a1e6436884fa8607439c25c8bdd12ed033e29e80ce86031a4416e42f58f461c946f087970da608d20f0c1e1149907662918be482171a440048c051c41031e65c873880e301c429c84aa818b1ca415c813d1aee031c0ec4095856613b40118c85018a042c04a80c9890e03240ee42f38506189470842f182fe0a0c3128e9685bb0b74537422d8d520eb411642dd85ba3012176c33506d90a5e3938d290c6e2c3c14b42dd85ba29ba064c2b309c23eb406485b71909076e1e581da85bb00243b08a3885b7122462c84a709563d0c1d1861a85b30c94789426d8cae0adc5cf87af047e13a413080411a15036e158848901b613b40398fad0e3640ec7da826c85af1ca4269810885ab002460942d3801229c20b9cadf02e600c4743405980b2292a046c48d09c202347a542cd80f20b2e39388a885930f2c6c642c183ea002480940e79bc22e8c073895a83eb36b41608a68837b293450e8a3f0422262a072c0e508a206f209fc13f021b0434240413f890207d409f42c38afa1b1c65642c18ed628f215fc9f3131227045258a1b11de276a15ec6d10f9d04be328896112be0ac409742af87660d345ee42a9922a0a92153c84115a22dac41e8b8f02fe2e940ae8f7307aa395a0e9cdd303a50a966688d0313a9089e39287a5153907d6240802f01e2251a05bc5cb056205a405b81c503ea05a476d4101844e283c08084c48547046c053429f8ca230ba11ac56f04690a5e2e58e0b06ea076a133c45d014d099638b871b052d091639287a30ea5090e3d88b54848317343488dfa846b15c401c423389ca1eb47f6419394b2064c12682348327093400c8a590b9a124c12282b7131627d42458823074208cc2f684e5177a1a645268a77017214e420a8192846b17341d08e0a84471d643ab86550f71085e30c83751c15083e35e86bf0071074e6ee89dc837f18dc2a4856c834f1c9c6f841a585062bac4878aae833b1ca4124848f122506163ca879719fe046c01c4139896e12ec2a38d86818b13b41598073018904de50e84ed031229c2097c7bf0041047e0548c0081c716ac7d540e18a7201e2067c4e51c9102fe53189f5134e34244ee406f8bde17b40b583a9006501a603a853d095501465f382170ab100964c58c4f145d003653b8d9900a21a4452c800d017e29d40348025048201bc0978a08804b190435c823f0e2611843498cbd14ee202c52685d1119e236454b88a10ec228fc06880cf173a19c44a580251f2a0b8c71e831d0d49033e53b8761147e033c28c81e109121452067ca770ec228fc61580e30a2d01a60288a771016) (q (ReplayFast.packedGroup 6 0x376c567815302950246004906f0a661ecc11e869d0e1a1c5448f85b502fa04d4679803880470024126800d000e13fc08389f505ee008c50e807914ea0414526853500120034531809115de269c0a686291d61008e004800d14c6316429c836d00862bbc5048013134e053453a862b1d610036004800709fe041c006813714ea008c5268a71018204140f48a1c820b270c53b89f5125a1ce44688b931d5203f2011c009001a04dc53a89f5000e146448c892d09fe041c8378531004629dc50e89c3020a269c09e8a0907ba0e24063413d988218cc7b14105a0de059c00485cb020a011a09bc0090026172c32882d3032a010e62c853900850036004800d0182045e08b8a708183002453a80230b96001c53b8a710c6a181c62c873911a22cbc03e85ed07123f7203ec0090209008e2e5800920de14d40b5819c801b0b4c31a802300120b4c08b89c3001a262c003851900fa287403380c0822f0b2c00940c1989a29d203ec2d30c6a172c62c853915de059c09b4023801241bc3d9823d0d3a06b4386400d801229c4004800d0026172c0bc813720de14c429a87b3027a08f434e8aef127a1c5411b811708fa16b4011807d018104de004801302f2172c00788f502da3874082c10b2025003e0828c58801b172c004863b001a316429c816715de29c2006c00f00120b4c0069012801f00240e540078012001c4e1800f20860a141408a75131627d432881370926072e1668a70831719440a1400f8026269c14e8a74800f09fc0048007001e05a400989a7052229d2007ceef04e2009c023400784fe00240c58a7500261944132875503e616bc251800f000d062e07a80090e66062c0b58033086e10cc53881791a3d062e07a827f0012062c134871f033b011c3508a708317009c2e7804682f318d40a1411f81a62a9a08ec641028504662ea8415044a0cb2080cb2f009503b673280a70a1d031625581a3095902fe29880d30ace2f4a059c1f701e600ca055c6bf0cf207347cc408f8eba0162032c11f1f65004e5388a7700260314026864f074e39cc1604013818a01944e1808f046613a405589f514e2195453b82f714b2298c4d3862502ba0484595883507122dac56882f11b3e004c1d683fc8157031403289c3046613a453886550f5e3fb2047c2c1018a190c393822914e10196062808f0e4e190c03280ab161a29c2032c0650202027453b40ab811e0b0405980c500ca047432182d10ba202ac0bc408f94b2031405989a714c61894076818b0e36092405f817f10822b44301808f02f213d40e5408f875a1c6c39084dd0656132408c808f05663534538418b81da27d453180c50166269c144818b03fe06741778a76833b062c0ce82c083ff137439481cb8566088a0c5c0c5031630840cbc2b300f2092c03988fd0fbd062e51780ed13ea269c1448a6302fe03140598a4d003e262c0958087023a01e4274848902f229c40c5846108f211cc0968197063a09f44218b8911420e3440b859e832f0b7c17082db039616820c5c65500f213a47d540ed818a03b466d8a7081db03140768fcb14e103b61568a63134e0314059898b051e05fc07684e91e1629c2076ca2f010e01e46e88d94801f003c53840c5832e270c0c5898b141203144d380ed0652044453840ed94ee065c4e180ed013a29c2076c0c5134e2f0c0c5898b01da28220cbc2c114e2065c2e689a70316262c12680c514121a4412088710cf21ae419441979412269c5e1818b1316031452c8a7101da269c0ae818b13160a6c5048015018a1c9c31e825902ea065c40f8a97053d064e1d683b303fe298a076c0ed14c5062e0628a09134e08cc276809513860a0c5388a77032618c40ae818b13ea0bdc090883515a2308459584890712129c0f48a6302fe2eaa0c5c4ed0572062c3d78efe83270b041198a7114b219241ab89f5012a270c4d380c514ee13b45178a0903261734348824114c60534438862b02fe0ecc09086791a4620d2064c0730435031653b80c514e218f440e40c58046031419b8a1d0192270c4d38283090e13845048a630c560ce452c82dd02ba0bcc0c58821116627d41788d9f05ee0f5459543398046031419b8a1d01920b0461083010b9a42140234337892608ce0268a76818b03140ca40b189a60e0405840c5818a077e24384d30e52335c7bf84c8818b29c406284d306ea02c2062ca77134e262c14780b30702027453182ef033a1722059c9a701662824538819506ca298c31580c5012a262c07380ec818b02cc50489a714e206541b28a630c5629dc3d68023138608cc3248a5902ba077c51783b3066e262c0628d9f13ea22cc5c98120866f29c41b2832883bf269c4e18a71032a08cc3248a5902ba0d9453184e50f5a02cc50487290eae09fc19b898b016200541c4817f03bd0cde0ca84870e5229c41b28a630466192452c89a702ba02cc504862b09ca29dc3d68de313ea0bdc1798b2b104222cc17883d51b3d0ca6531862b01d9064e4e18a590c6e064c61440c589ca28240628de30e22262a076c943145d02ce16e809b89de026c0728f2500f2308204dc0ed09de19543d6875b08fa2ca438c8399095a02cc04d40ed88fa1954277801f1f5203b2184c7b116c506be06e835f035e1f6c3dc41f3856235ba0d7c35f03e61ee415682b7003e06ba181c041007a029c37142f589d2) (ReplayFast.packedGroup 6 0x3c2c06e871b0e320c1c6b88031209e316425281f90231004e16080130e521c9c031810b0cea004c085802303d62a7a009c7250e2e043416081070d2a367408682c10226083c3548725000e1ca4393871b0ce6045c009875d14c228b452b8a0702c6318c2bf41178e4a43dc0034107821a0b04089820f0e521c9c0318725000e1c6c62c9101081a19cc08380331f4243da089c2c1021a1c947d980ed8e521c9c031871b0e321c5c09d869719d63e640688515045603cc08340318e521c9c38c8717022600c42068cdd063e03b422c84350635044e39287290e4e1c6c38c871709ae0cc419980390bd2104c877410d8e4a304a084c26d173e0adc11f86bf09d20982083c3771e01038e39380e3041d026e03d809a820b26945308a0722621f4a071c4f30f5a1ca4072813301c6170c61080fd8a62018a071c5671841036e1d9913d21b5035e3d482c301b502963d4800905562d4419a80e316ee04c406b40a381460292071c30705d9036e17d8038819b033449540cf8f2e32b480a8b46819b03343ae892c819b00243b08922818b173c5e240c1896e287a052c9db0ec22732051cd810ede28f2048c7610bfa28d203ec1cf019a102c019400b80160aec47482dc80a30dd42f8400b81ca19143658c990ba21c9c30983ad0c2a05d4005800900a225ec3b0898880a301f43b080510516279203eca2d13e60c5c043828b1b2901463b08eb9143e053c6c9813880171c9c36582c88007010c001800b0fe1013e140887e80971cac023c7a706e633fc363810c808b08fc15a87d480871554083876112cd00be1cc84a6805b3cac2cc4019848a29c2009c333225500466cc8fe31842004400b8d991fc600440098c210a6a056200bc5d5082a168c822906e8023006450e8e4718423f8c6cc8349000e29d45268a7103c2004400b802d14b2091439a8cbb11ae0e24568800714e229d4610802d14b2091401782550b46298c2a1804f0d5217f41d68394805f1034808401786923f8c6108e4700322874526800714e207840088a75002e091452c802d8002168a00bc3491fc630847238019143a29340038a7103c2004453a8cbb0712005c2e681790bd9005e00c81e1143a001c53a8a4d0e6a2344597849900b632ec7f18d99184200bc185802d0692391c5388011125a25ac52c80170086270c124896d1196047c028820f08e63ffa021c73511a22e3c34685df0ee63ac2008c00714ea2464496896b0d02042c4058a5901b209146128cbb03760e440f18ef302ae004200ccc211fc6366424487dd129229c2009c80b14e1001e119800714e100362f685ef0752059c0678032800f001c27280130f5a195c3a9800d0eb5001e53881952026308400c80070086105488740438032001c021898b00e2202c2d14043800e006424484ab00b6004c5cf89f514ee293414580430e2e1ca4517838d100a2e4c7e789c300ea1d340bb83211bea3e62021c0130032025c00381091d79006652680130466124c27684e9177a262c50480190e4e191402189f5008a270c5388a770172001c1608f6504b2064c2a28ed4808b004c00c80a514e1010e08b8019846613a427680210026006415b8a71047e0814136821d04c1006611984ed008600644e1404394e229dc0098657046613a4276802105620bfc5268493177a28244c589f50256298c1a98a3f0912001c26982c1048e277466e81770b0a2de2012c2b70f5e08fc32b8d0502e6071200cca631316124c26984e9177a2824015889b10a220bc4018019004a27d40908a768033262c1428a4d049a004c0c7892d12d6053400c89f502560e345ff8e53049e01141aa832305b10066009801914e10096021849309d22ef40128a088087262c1428079037900962598a6313160a1400982b707a213e4015882f04a20ba453887af047e09b4012836a80570ecc4808c02804b087c13040238b9a011a00ec3a7037100665cf8657056e08fc27684e91559004639a88d1165e391465d804b1ab5001e004800714e1003e32d801d02aa01040714007840e316400382c10d72408a003c0090a6214e462c84890026001c274800f05760ac41cc80770959003e004801309d22e7c4fa8a4d091229dc32b875918d628bc0f8898b010e0a2c123812b13ba1d344e1887f063a3b3473083990959001e004800114b2298c0098c59047614c42448a770cae28240518623145e001c38b871b001a003c4e1801109da0d5c4fa82810ebe05f45358697039e1aa4089887b018a22cc02d8b9301f90046517898b00420a1404381c302ea0a845d5400f8cae036c01082fe801b004c1588018800f002429880130002028c5178a4d18b229dc45489f5000e0aec4c5824713ba228c80940078012004c45489f5047629dc32b83471316008412381c513ba07e432e9012800300240068007000229da003c0090286062c0094001801200042e68fe2800300245388009001a298c003800f14ea00044e1860720de31645268a1d00fa23ec2f689a7071218a4015400180120034007800114e9003e0048013008601e2000c0090002003c50e40018012008c0488a4d0692003453180070bae146448c892d09fe041c24987630e7238ac4ee88d111ae233c46c8b2f02022404450807d04ba24bc1f8803901f61dd42a2850322ca165c2cc80250cfa28bc7ee841b012e071c0088bdd0002)))) (q (q (ReplayFast.packedGroup 6 0x3814441883914de0b5c4c6834480c3002403d80e50076003418b80612166221c5978a6f0d561e8469480e880f70024001817d0ed629a2030c13514dd013e0ba8259058101362e78cb4805730840fa82a502b200960bd8378800728e41608003132e00ac4d9802513ca0a540678a3302ba28f461087a1001a1aec48a8763068a33fc0c2844f1bda048431e882f146a2a5c0a14025947a30840068025146e2dc41a04025805626cc0018997009a25ec14d80cf1466057451e8c21004a3f4c45288af15ea20e457c834506de089c60f8a34809b033c5198fcb13f230840938a0d071e039401d8003132e00ac4d9815d004a338a015ca3d18421e8407280cf146600ac51a804d04ae19544fc804f12f6049c0ee8a0d0076287c5b48aa302ca1514182404f9842013412b865513f200ac51a8003132e058c610804d0f420dfa026c9e500c20d14027865513f200ac51a8a3d18421e840728a310006265c026811512f60ecc0ee8a1e80c3013c32a89f9005628d461087a10006265c00682c719fe05dc2a28b4702e5013e0158a35147a30843d080e51462000c4cb800d0e662c3c3a9897b009a0d140bb82d70a8a287c0b9860902d901364db88268057027451e40258006265c0678a330c4a28e451a8a3d004a02744d94025819e000c51c8c21132e28cc31889f90c4a28d4768897b11d209fc66280e5007628340ae8bd68007000c012803b01ca013451e4003800625ec0c980b6800700340c5807b136628e40308a35050a033c519800d03160fb44fc86230172025c0128657115228f470989e50a4e14a450f814f025600ac02788a5113621444018323064a164c729800301410186006818b0172025c030864515ba26cc70989e5143e053c0958c27000e28e451e8f29009d02e6518817909ca00340c98752804b28e40068025141a062c455897b0cae22a451e8e130ea6279450f84e5017228c412381770a8a31e205bc00d05760d1a012c00d031600944d9807b9a0a28e2012c0cf016e25ec0c58d5f00f60aec006810d000e05444f28a390d16009411f80bb06e20cd40514151816e25ec0c5815109c21a2c51c4151947a043400380cf146602dc4bd818b1abe27e41c78a1f092e21e443e890111ce3d843b18a3902a205dc0058545022501ee05b897b00f628e205bc0b7136628e43558c208327195c51c40b7947a019c24c800d110620e451c88a912de279205ac00d0ca20ac40b481f3016e008405a8eef04e240642f881fb073e0c0435140cf819e062e08680070f4228e20bec5cd0ca20c041d085ec816f05a432882b1016e07020bcc7ad1471033e61080cf058105de006834522660c3c3ca4173943e05fc31582ae82db33a450640cf86021734006816d02d6033a0b6cde5060203942e6800d02ce05ae35d8a3882cf1e5c151867682c71c4450f4159984207d46c0833d067600e4368843b0ec20cd44f2831d12121c5c006872b0e5a1e1451d8a35143e421c4cb815914660b74348864d0cee112c38541598c42038660c88cf152e03820aac06f075500f6020803d014d054e15b8230829704e4537414986ea077a07cc7a115ca03e42278dec828705fc0068aaf1dc60c747a48006819313b4064413d891639da09dc4871cfd032624580c8827300342728360826f00343a987ad19be027a09ac19f11d104ce2e58e0a8263192c727411f8012404c2448775082a17547328c59039e41140fd8edc8233073c542400d8e4a003461040b9946202e44f2411785e620f2032c1af00c9044e51a8bdd13f104363ae8a3c8213023c0114107a082041207ec0fd134903fe2fc89630bc103f65168a070e222622021c0431bb50336066804306cd03b6021814881c7010c6b240e1819a010c5f640dd819a010c34640d580860334460405d8086017205fc0cd00862a22059c0cd00862a1a047c043019a1fba037c0cd00861f32034c0cd00861fa201ac0cd008600d2031c0430fd5017e02187e68063010c3f2402380861f8a007c04315ad0036160800d001e00c4393872901fa1c648768063142a035439280070e361c5c3b48345017e00e40e88fa1004610d401981fb117e105410f8d7880471c9c39480fd0b45003600780310e4e1ca407e871921da018c50a80d50e4a001c38d87170216032c1d4800d004601bc43880b30cf21b847cd90f680631ca4393806309ca2854018807101c63c42018c7290e4e018c50a80fd0e32139438b8ebf06ee01a48808013841e3232007c7290e4e004c0188725001e001c38d8197011d00c616a87290e4e018c0188c5905821c947238345039e038402f40318e4a001c73487190e521c9c031801309d212ac00782c10e4a1c6c723834501da083c069901f01fd003e394872700c6004c274810d05820374392871b0e32041c7238345197a003c25580310456398432a8356801f0b04394872700c6004c274810d020e0374392800f1c8e0d1465e871b023e22fc198803908260c74003871701c231640a29045137a1a043ae8a6114ae06944d2400f820e1ca43938063002613a408682c10e4a001c38d871702122f1c5148a470a9e044c62c8239001e26143b48345197a047c45f831d066219b401c883f0cc223cc77541138e4a001c393872900c6004c06e82c1021200c4824410d8e3214dc5c241078e4a004c1608fb30e521c9c03184e9055a) (q (ReplayFast.packedGroup 6 0x38c00f87ed183a082c02e40439472000c0108067147601f44d983491462242439c852311a2233c46c8b2f1726040448088a1010230840fa81d9093201ec19a806b01ba287c2a282510336166417e80428103000c51d8067004228c439c88d9114223445978523147230840fa8497066a01ac2a2822e80fb28e40518a3d000628ec0338739119e240403e8a37184201ec19a8a1f00d602942a28c3312f501f633281f480f71cb43d4807b168e1b247c0407b8f521cb47c180d680e7016c039838d12f501e61b78a3880ef0ea4096402f891600ba03ac7b30f36156c1bc4021804228e2038c1d1039e01f45c080388043008451e401f800628ec31986290c5e27e451a801f1465019e0018a3b00ce0a444cb4067800628ec14689e500ce09fc51c823f1b02308418383350f520daa033c9b300060a1c51d40658112017202cc2350f75013e3b18a3c804300846c040378a560a640638739084241a4468401f8c72172c5d8801f0d22122c1d382250cd6019200fd0250c72172c2458bc509d60e9c00f8b3117620f7402c8ee1003a39845e083bf044a01dc01b8065009e068468b845705c608540ea4065803e18e41d38bc1077e00dc0d0861680b30164395901280b30efc00f8639074e2f042e58bb1015e084c37488d2809f03cc013801c803f18e42e58bb1003e1a44350848b178a13ac2748f03067e0e9c70582d100ea07b4257802701d609ac162804f0686074a00fc6390b96122c5e284eb003e00de2458f03074e18e42e58bb1006e0894225884680ab17448ae404f8e561b040568cf9030e00f46e6404d8e5a0b0c67f830c805700c43b089088037236c3eb88cf152e0c9400d8350804330846d687a70d7600aa00ac28d11a22e4c12988db0fae233c54b8f2107be35ac02f80571ce1003602b82788017002c0ca800b009a29bc00a800d140e008426980e7009e027a006ca6f009a003427481fd0caa04da027c1490161008600a8a61009a262451680210e222692010ca6f009a002c00688a90cae04dc2728058802b29bc026802114ae003431e804f134a00543188a0709d207f409b404f94de0034454804e80a301bc43b401594de18f4006804f161a00544e0404f94de0d9431e804d001604dc2698058802b008452b815d009a26241478a6f0c7a00343d781fd1c26281c5168015010e013c5c6404d809a02dc32b8a6e809b00340268e751bc50136028804d00aa2efc04a405593e62694530817f001629dc0108a57138229bc3008655054e281a028cdeb009b00341a382b313820084276827f00160aa418989a514ae29dc3b38a3d091201345308117155d013600684ed001629dc5378e4713b61d9c51e8071058209644058f55030d0086033814b14de019400583130042019c12f8989024a270450d806513e60154516805100ce008412f812500aa002c18a8a768043019c03289f3001629dc02a804d001a0c4c5378361027213cc03c80210efa257c18a406780ca015400580590016380403d8067134a02dc0ca407b801603240ca406780ca063c700800b001a019c53082970f720724099406780ca27cc144818f001629dc1938055009a17dc5378105020e1aa42e68e2118760902032c00b184229bc03d8a610b96019400680671c020aa44c48055145a002c7f488a9161a069c10b827f010e05d46ca407b80ca003470082a900aa013453788a901f9019e00680cb06c5019602a8a2d009a281c0068a1b00f218dc2e5806506121ec41218cd9134a1d544e08217131209fc0ba808711390196026805500f206fc537405580ca01540ed406580aa26940068a6f0c922cfc0268a07001629dc530862b00ca13844f08189138227cc5ed876714d228f42e6869107e20664038808d015600e2032c00b14de192403287af1c260652032ca6f0c92019202ac00d14de192435888a900aa0196005813709a601e46324055801600345378649167e22a43588111026e134c15f80a918c90136026864f09ba015424380c480ab002c0ca404d801601340ca40518ff202a41758344809b0bd40058a77001a014427a87db14de026c3b38a3d033201c4350804c80a328b4327800b001a262402a80671fd2019427480791436014461f89c1010229ba032c64f00ce003404c806480cf00343d88f5080ab002c006805909de0d8453740518a3204f401d400b8016039400480671312014426e84e9062e28b401d8055143501460288cdf14dd019e0058ed114dd01862e886cb1a9d015602880e514960024001820d187e27cc12b89c080a32efc005c0e5140e01545168009062e29bc3d0800d00c2019c02886ab14ae002c53090b32262188c3aa888f19960aec42286a919024262005c06700160b02033c06114de1e84033807b097e2d84474850706b22d9203dc05514de1e840068a610eaa0ae407e406780c2039402a8009062e29bc0338a612166222c5688055140e269431591311811019e07286c1097e00f407c406181ca281c02a8a2d00120c5c537861f0cae18f44d2834d14c1015653780550d760b0202aca6f0f42002409f80a280a3054c04b80511382044405a40518ca201844b0898902a627cc04b828b0b960024001807b14360394525803b00ce0844717814d05d629bc02889db04c6015204bc65100c225844c4807b14360394004815313e6292c001812f1382) (ReplayFast.packedGroup 6 0x1c5c00289b30ebe36b43ae8b11011e00d440d885d118e1adc10c8c5b017a17fc43d8997005628cc17c802302c203fc2ef8045072500566108dad02d600c40068a351b0200144d98249184236b4033800314760084518802f13ca005407d8ac9067a287c04187390a8a20c446788d9025a2a5c48088a1082e2f7425b8597076a11a406180508063360400289b3049236b40108d970075005651c8015141a360400289b30492365c6d6401d80623f2200ac01d002a00e200ecd81000a26cc1248c211b5a074419d85d51775005621d8015143e00bc4f280211462019c0018a3b0e72236445086b3119e2a5c0068a35000a26cc3af8dad0eba030c01a88c70d6e08644cb801d0e3a008c016ca3300571a4447d4023811e21cc059802f13ca00845188067000628ec39c88d9114223445ae8b2f15720be46ec802d025200aa00ec005136636b457e8d80802b019c0018a3b0e72233c54b88d1165e00144d98c211b5a36042be8dc7063a09e4247807f1986133451983c1157227e2006c015091e00740018a3b184200bc4f28021001a283453f88d1165e00ec6d686cb0e56360418180391472125c1c485d104b627e455c8a330c6a39ca00ec0031476308401789e5004228c40068a0d14fe236445088cf12022344597803b1b5a1b2c2e8872b1b022b2419e80831c6615143dd859701820eb41978db313f100566108dad0e5636040028055136500366d685d118421cac00289b31b02122c8ae4005984236b46c08067000628ec0108a31005e279448482f70e7223444678b931202094c02d80050a3200ec29185290a4e122c011843b001a00743958015063a020c2a2803d00be1ffc01b8ac9143e3954619806c806f00e40e880df095d00760118021000a00ec28c802f13ca0bdc0338003147628c439c88d11726094c02d88d91142233c48088d715a228d400e8b11006e287c22084470b3a04ac09d897a803b000c51d86270c4227e400e8a32806f28d40118021000a00ec28c802f13ca0bdc033800314761ce44688b9304a6016c467890111ae2b445888091143e0ec44fc84d1036d008e0018a3b00ce00bc4f2873911b61f5c17b80370046010c1aa8e350406006c04740439212008451880050a4e14a401b803d00be1ffc0118523005e279417b8067000628ec39c88d11726094c46d87d7119e2a5c091812b011e01b4100805704f500f601080050076122c28c802f13ca0bdc033800314761ce44688b9304a6016c59b8af11465008e0108a31000a149c29485230076146401789e505ee019c0018a3b0e7223445c9825300b6236c3eb88cf1202345448487fb00462ffc095897b00da04ec72a8a1e806f008451880050a4e14a40018a3b00ce00bc4f2873911b61f5c4678a9705ee3454484859106aa38d45ff8d35064a0422002c0031476019c01789e50e72233c54b88d715a223445ae82f718421d7c6d6875d1ec21a040068043000a27e401b804f129e00f42a2801b00c628d477b8319063a114c7bc817500a5018e31380c300d200d444a88c70abe1adc43d403d801a00bc4f280031476008451880670e7223445ae8f610d02010c00289f9006e0bdc68a81e51726094c46c88a1119e2a5c3af875d1212383474280cd01ba030c01e404f801a00bc4f280031476008451880670e7223445ae8f610d02010c00289f9006e0bdc5c9825311b222844678901165e30843af8d810eba2b2450f804f0a8a38347428597096e2f74197803c809f30846c08ac9143e0cf407d88cf152e235c568875f1b5a1d74033802f13ca000c51d8ef7146a030c3138035036621ea01bc0031476019c0108a310e7223644508c211b0210ec23280390b2e2b242a68a1e801b30840b58dac800b00bc4f282f700ce000c51d802114621ce44688b5d1ec21a045c9825311b61f5c4678a97184236044848043000a0c7419e8e35069e253c0918d351ef2003421d8f31017d001601789e5000628ec01080670e7223445ae8f610d02010c6108dad000a287c3968b47010500166d68d81005e27940018a3b004228c4033873911a22d747b0868107a2093402180050cf219dc03882f71a2a07945c9825311b222844678901152e053461089090d66013c3958ecd146a036406180630a8a15343cd808f0f76008c01b8689141a04c451940638b2e12dc21e80cc809f020c2a28597096e10745d04005805e279417b8067000628ec0108a311a2a1ce44688b5d1ec207945c9825311b222844678901184236b438b85cd010628cc2a28b470d12165c50f8d130009010e6d680431b01007e245802f000628ec0da826f02d2265c162801f01b627e42758e78808b1a2451e404383a219ec1c28678807b000c51d8021146200bc4f282990e7223445c98681170628dc17b804f139a28fc4848a350e560c647aa84030242005400d81e5063a0c8c0318031010602cc4638545168e119450f83af0d6a1122017ca3d005e28d460a8a3f0ec601e44e6402f947a35fc61080031476019c51c807b0e72233c4808a1f066a010c50685f7007a14643af8a3700d6151408984b9029e13ac017403d8006008451d8067147201ec39c88d91142233c4808a9711ae2b4450f8335008628342fb807d136628c448481f500d62dc435d8545007a1c5c38d8c330336044c2cb84b709722eec0c6897b008a10f404481c7132e))) (q (ReplayFast.packedGroup 6 0x1e9c16e4013800a19e400080a30cee0744610833d082200e2006c00700061d8439c8a728017001c002800100061d8453980a31842173433c867703a200344f9800b051a0054396848f15921e7c6618039063a270422980130999005600285cd0cee0ddc0038001000a173433b80a30cf207446108015067a00e4225845308760c740018761145a00344f98a73122e17b430f80171d920384530401798421e1479682dc802b001c00080030ec229cc61080a3001600142e686790cee01c43cf871b0be617b4170814d0c3e0ba475880148017003400080a3000a173433c81d10cee308411a8455168e029c1bb833d00161c6c12485f30bda002432688708017000461080a3000a173433c81d1168e08d433b8455014e0cf41bb80030ec2003403882e105d2002c00ac9c1081604b2005c00700061d8453989f30532002a006c001014600142e6867903a2308400a8b47001900560008c2101460cd4008c06b05b90036003800100061d845168a730146308400285cd0cf219dc0388b51138207441438335046a115455080a706ee1ce44678901193a262400682cf0be617b443881b102e100362e6883105d2002e5658d14800b000400187611c42001416e4009800e1e5c02c879e800b001c34a86930002000c3b08a7301463084002872b00960dbc2e88aa113e60a3400489a504ea3d040428e1b075a2c5c0ba800100061d846108a97120209dc7a6831d145a2d1c77b4009800e00040018761014630841b789f30e561a4c52b868114e6063c3178c9f03de05bc4688249025a31fc5c783110bba051c31f8060800b001c00080030ec2295c5398c150cca29840028009031e0a440bf815f1a2222c4467844504161adc54b88c704f6040c01a4009800e0004001876114e6188440580a31842305433289a5001627cc1468c1906460c94467890100123444458844502a9002600080a318420c740088aa100061d840ba8273002a3cf45164005800e0004001876114e62984310880b122e028c6109087134a002400589f3051a306400288d7119e060c0c08ad1152e240413c807f001a0cec19e80390876360c516808b011202fa006c0010146308400680158e5a01343cf86ff04422d1a006c0030ec20032008c7a7004a011a006c917145a2c44007400b8f520cd4185823f00ea434c55e4009800e0004001876114e6028c6108175157606340bd8b7113e600161468a99183100060048fb30002034c068841509220014287800b041e0b72005c5d520460642002c0091f66000406885050b46202c16e400180123ecc0008429082a0032000c00900161d740028491082a14540008a5900323ecc00a824920861cec46889c31232146462c8a1d002203544fa4015802a0024005875d000a124420a85150002296400c84290a8a17547d982e705c207440d1802722ca0e1c33b8a71145e0eb435486b91996298a00ac00900161d740028491082a14540008a590032146421485d51f6637d408d867f19d6074450e803906f632ea009c07f16322372005c4150922002c28a400da04611742ea81cf208a07ec1718edd1be5002e0048fb30baa10540098015145a124420a85d50a3200247d98a77001a10a44f9800b023e046c2b38a1b149600841708027034619dc1168386801710a42ea80091f66005c8118ceb20de002c053401784ce41bc8af8017039e07ec10f82e2802b10542ea80091f66007400684290aee45940e890c90cfe009c00a82e2803b10542ea80091f66004e06880d3002629ba006c0091f66007400f8c59001a14dc08c401f803a146450d80091f66175420a84290016166c00f802322ca0084516402383a2432421b8a84803f00247d9801d0016166c214801f05ce07448b24021800e29cc12489c108520a1c2a28e07018e0eb4077401f800e00742488a2d00123ecc53985d5082a10a42a2800b0b360b8454881a3070e0eb400f8e06801710a42ea80090016158c79a810b202d007e0038cef14e500762488eba8017001c610849114ee3fec539891708761af41f8841310c6002c52b85170a3232a44d285450ac6292c39a88d111b22e3c45085970baa051481a8ceb01b21a0450d8c2517c6079c0ad801c801729dc7fd85d5000e29dc7fd8c21023a29cc7d980410016124420985170ac6292c22c803f0a8a28b41f88a5710c6051481a850b19d603dc3408a1b004222fc00f8b7900fe024c71d8e9f110e0a1c5c789c117c600a45034021800e29cc38d80491c360e241ce8a60803f001c50d8c2114ee3fec431814501e203d407b9035023a010424884130a2e14647d983f114e622fc5bc8daf047e0e241048b65018e0d741498d571311002e24891650baa3382003c00700061d840054015857a3c62006c4890b36218c209853718b2145c65e81cf1bea0b9438f8660800f0024003875d001500160038a74800728f40018a3b0042019c6c08c21000a26cc124800d146a005438c872d143e1ce44688b8f0046146401d8771005612bc1c48c5f146601dc00f402b8042008c01d80031476019c518802f13ca308400a872d0e7223645c48a1f000a01cc4d94023802a1c5c0068a35000a26cc6d68003147628e401186290c4200b44cb40239472308400a872d143e008451880031476019c01789e50e72233c480819b001a28d454b80c311ae2b444688b5d171e) (q (ReplayFast.packedGroup 4 0x29cc61080050016295c2ea867706fa002430f862102822982004c0070002000c3b08a730e6a001c0008c210146003400285d50cf207445a382350cee1154053833d01f6000c3b08a2d14e62a840e7840b006600442a2800b14ae245c46888cf17262a5c4808f4d0972002438d872b03ae20c453089c105d20c2c53e825113e6055c06180648013001c4688b93001a000461080a3000a175433c81d1168e08d433b8455014e043c19e81cf081600cc1be80030ec2002c52b8a7302ce003c530861300a6002441882e9061604b44f987bb13820a6432090ad04a100261678187035619040d483690011003e003800d000a000461080a30baa19e40e88b47046a1514001876114e628b4467890109722a847a68a9711ae2b44468867708aa029c07d8383038e002c52b89171622022400785ff0e4609244e082871ace01740ab87f48023000400280a30baa19e40388676801b1754003800100061d8461080a3000a29cc33c867700e20034146828713e62d444e0400d8002004c61080030ec2003400889f2801b001c00080030ec2002c52b8c2100261e7c396800d119e240454b88d715a2028c00286790cee01c438d82e105d229cc77b8a610c4228b448b8c150cca006c061801515420c5c7a68b1101da01bc1d588b0802b000461080130f36) (ReplayFast.packedGroup 0 0x16080011842000c35d82dc8007001c00080030ec2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h81 h91 h97 h122 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3417,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1851,(R Z2617 u49 49)⟩,⟨⟨(R u27 Z477 27),Z3713,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1376 27),Z2060,Z2753⟩,⟨⟨(R u7 Z697 7),Z3913,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1502,Z2303,Z2901⟩,⟨⟨(R u27 Z913 27),Z4026,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u97 (R u65 Z1682 65) 97),Z2429,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3509,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1158,Z4124,Z1158,Z1158⟩,(R u6 Z1924 6),Z2649⟩,⟨⟨(R Z552 u44 44),Z3762,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1392,Z2154,(R Z2801 u126 126)⟩,⟨⟨Z746,Z3959,Z746,Z746⟩,Z1538,Z2340,(R u121 Z2944 121)⟩,⟨⟨Z980,(R Z4044 u56 56),Z980,Z980⟩,(R u97 Z1727 97),Z2463,Z3295⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3577,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1210,Z4140,Z1210,Z1210⟩,(R u7 Z1968 7),Z2680⟩,⟨⟨Z575,Z3817,Z575,Z575⟩,(R Z1424 u91 91),Z2201,Z2837⟩,⟨⟨Z787,Z3991,Z787,Z787⟩,(R Z1582 u91 91),(R Z2380 u126 126),Z3084⟩,⟨⟨Z1001,(R Z4061 u126 126),Z1001,Z1001⟩,Z1777,Z2483,Z3319⟩⟩,⟨⟨⟨Z431,Z3635,Z431,Z431⟩,⟨Z1303,(R Z4156 u126 126),Z1303,Z1303⟩,Z2011,Z2697⟩,⟨⟨(R u6 Z651 6),Z3873,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1477 u125 125),Z2259,Z2857⟩,⟨⟨Z866,(R Z4007 u56 56),Z866,Z866⟩,Z1627,Z2409,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u6 Z1073 6),Z4091,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1825 u44 44),(R (R Z2565 u49 49) u58 58),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3436,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1129 7),Z4112,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u97 Z1883 97),Z2621⟩,⟨⟨(R u27 Z490 27),Z3719,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1380 27),(R u121 Z2096 121),Z2770⟩,⟨⟨(R u71 Z714 71),Z3921,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,Z2311,Z2905⟩,⟨⟨(R (R Z947 u67 67) u81 81),(R Z4030 u126 126),(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1693,Z2433,Z3246⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3546,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1186 u56 56),(R Z4128 u56 56),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1940 70),Z2656⟩,⟨⟨Z559,Z3778,Z559,Z559⟩,Z1412,Z2165,Z2806⟩,⟨⟨Z755,(R Z3971 u56 56),Z755,Z755⟩,Z1543,Z2345,(R u121 Z3028 121)⟩,⟨⟨Z984,Z4049,Z984,Z984⟩,Z1736,Z2469,Z3299⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3598,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u121 Z1249 121),Z4144,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1979,Z2684⟩,⟨⟨Z579,Z3825,Z579,Z579⟩,(R Z1449 u25 25),Z2220,Z2841⟩,⟨⟨(R u1 Z795 1),Z3995,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1587,Z2384,Z3088⟩,⟨⟨Z1011,Z4079,Z1011,Z1011⟩,(R u97 Z1784 97),Z2487,Z3325⟩⟩,⟨⟨⟨Z440,Z3652,Z440,Z440⟩,⟨(R Z1317 u122 122),(R Z4160 u126 126),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2034 u56 56),(R Z2723 u49 49)⟩,⟨⟨(R u70 Z667 70),Z3877,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2263,Z2888⟩,⟨⟨Z886,(R Z4012 u126 126),Z886,Z886⟩,Z1634,Z2413,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u70 Z1086 70),Z4095,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1833,Z2580,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1144 71),Z4116,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u97 Z1890 97),Z2640⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z3749,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,(R u27 Z1384 27),(R u121 (R u97 Z2107 97) 121),Z2780⟩,⟨⟨(R u71 Z723 71),Z3929,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,(R Z2325 u125 125),Z2909⟩,⟨⟨Z952,Z4035,Z952,Z952⟩,Z1710,Z2439,Z3256⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3564,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1193,Z4132,Z1193,Z1193⟩,(R u70 Z1947 70),Z2663⟩,⟨⟨Z566,Z3784,Z566,Z566⟩,Z1416,(R Z2169 u122 122),Z2823⟩,⟨⟨Z771,Z3980,Z771,Z771⟩,Z1562,Z2356,(R Z3050 u91 91)⟩,⟨⟨Z990,Z4053,Z990,Z990⟩,Z1752,Z2474,Z3309⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3614,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4148,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨Z616,Z3859,Z616,Z616⟩,Z1460,Z2251,Z2846⟩,⟨⟨Z849,Z3999,Z849,Z849⟩,(R Z1610 u64 64),Z2389,Z3098⟩,⟨⟨Z1045,Z4083,Z1045,Z1045⟩,Z1799,(R u121 Z2525 121),Z3333⟩⟩,⟨⟨⟨Z460,Z3683,Z460,Z460⟩,⟨(R Z1321 u122 122),(R Z4164 u56 56),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2042,Z2736⟩,⟨⟨(R u70 Z674 70),Z3881,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1488,Z2267,Z2893⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4016,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1638,Z2418,(R u61 Z3166 61)⟩,⟨⟨(R u70 Z1095 70),Z4099,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1839,(R Z2591 u122 122),Z3384⟩⟩⟩,⟨⟨⟨⟨Z163,Z3483,Z163,Z163⟩,⟨(R u71 Z1152 71),Z4120,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2644⟩,⟨⟨Z528,Z3757,Z528,Z528⟩,Z1388,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2786⟩,⟨⟨(R u71 Z730 71),Z3937,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1532 u126 126),Z2329,(R u121 Z2937 121)⟩,⟨⟨Z976,Z4040,Z976,Z976⟩,(R u97 Z1721 97),(R (R Z2458 u44 44) u64 64),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3570,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1200,(R Z4136 u56 56),Z1200,Z1200⟩,Z1952,Z2676⟩,⟨⟨Z570,Z3791,Z570,Z570⟩,Z1420,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2833⟩,⟨⟨Z778,Z3987,Z778,Z778⟩,Z1570,Z2362,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z996,Z4057,Z996,Z996⟩,(R Z1772 u33 33),Z2478,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3619,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1297,Z4152,Z1297,Z1297⟩,(R u71 Z2002 71),Z2692⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,Z1468,Z2255,Z2853⟩,⟨⟨Z856,Z4003,Z856,Z856⟩,Z1618,Z2399,(R Z3102 u122 122)⟩,⟨⟨Z1057,Z4087,Z1057,Z1057⟩,Z1818,Z2554,Z3341⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z3707,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2049,(R Z2748 u125 125)⟩,⟨⟨Z682,Z3900,Z682,Z682⟩,Z1496,Z2271,Z2897⟩,⟨⟨Z902,Z4021,Z902,Z902⟩,(R u97 (R u65 Z1675 65) 97),Z2422,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1847,Z2604,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1118 7),(R Z4109 u56 56),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z478,Z3715,Z478,Z478⟩,(R u27 Z1377 27),Z2061,Z2758⟩,⟨⟨(R u7 Z703 7),Z3915,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1505,Z2304,Z2902⟩,⟨⟨(R u27 Z916 27),Z4027,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u97 (R u65 Z1684 65) 97),Z2430,Z3243⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3512,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1163,Z4125,Z1163,Z1163⟩,(R u6 Z1925 6),Z2650⟩,⟨⟨(R Z553 u44 44),Z3763,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1393,Z2156,(R Z2803 u126 126)⟩,⟨⟨Z749,Z3961,Z749,Z749⟩,(R u27 Z1539 27),Z2341,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z981,Z4045,Z981,Z981⟩,Z1730,Z2464,Z3296⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3578,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨Z1212,Z4141,Z1212,Z1212⟩,(R u7 Z1976 7),Z2681⟩,⟨⟨Z576,Z3818,Z576,Z576⟩,(R Z1425 u91 91),Z2217,Z2838⟩,⟨⟨Z789,Z3992,Z789,Z789⟩,(R Z1583 u91 91),(R Z2381 u126 126),Z3085⟩,⟨⟨Z1002,Z4062,Z1002,Z1002⟩,Z1778,Z2484,Z3320⟩⟩,⟨⟨⟨Z433,Z3641,Z433,Z433⟩,⟨Z1306,Z4157,Z1306,Z1306⟩,Z2013,Z2699⟩,⟨⟨(R u6 Z653 6),Z3874,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),Z2260,Z2858⟩,⟨⟨Z868,(R Z4008 u56 56),Z868,Z868⟩,Z1628,Z2410,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u6 Z1074 6),Z4092,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,(R (R Z2566 u49 49) u58 58),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3437,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1130 7),Z4113,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u97 Z1884 97),Z2626⟩,⟨⟨(R u27 Z493 27),Z3721,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1381 27),(R u121 (R u97 Z2098 97) 121),Z2771⟩,⟨⟨(R u71 Z717 71),Z3923,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1510,Z2315,Z2906⟩,⟨⟨(R (R (R Z948 u67 67) u81 81) u91 91),Z4031,(R (R (R Z948 u67 67) u81 81) u91 91),(R (R (R Z948 u67 67) u81 81) u91 91)⟩,Z1704,Z2434,Z3247⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3547,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1187 u56 56),Z4129,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u70 Z1941 70),Z2657⟩,⟨⟨Z560,Z3780,Z560,Z560⟩,Z1413,(R Z2166 u122 122),Z2817⟩,⟨⟨Z758,(R Z3975 u126 126),Z758,Z758⟩,Z1544,Z2346,(R u121 Z3036 121)⟩,⟨⟨Z986,Z4050,Z986,Z986⟩,(R Z1745 u66 66),Z2470,Z3300⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3602,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R (R Z1263 u73 73) u81 81) u91 91),(R Z4145 u126 126),(R (R (R Z1263 u73 73) u81 81) u91 91),(R (R (R Z1263 u73 73) u81 81) u91 91)⟩,(R u71 Z1988 71),Z2685⟩,⟨⟨(R Z602 u5 5),Z3830,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1455,Z2221,Z2843⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3996,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1589,Z2385,Z3095⟩,⟨⟨Z1032,Z4080,Z1032,Z1032⟩,(R u97 Z1786 97),(R u121 Z2516 121),Z3327⟩⟩,⟨⟨⟨Z442,Z3653,Z442,Z442⟩,⟨(R Z1318 u122 122),Z4161,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z2035 u56 56),Z2729⟩,⟨⟨(R u70 Z668 70),Z3878,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1482,Z2264,Z2890⟩,⟨⟨Z889,Z4013,Z889,Z889⟩,Z1635,Z2414,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u70 Z1089 70),Z4096,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1834,Z2583,Z3378⟩⟩⟩,⟨⟨⟨⟨Z141,Z3472,Z141,Z141⟩,⟨(R u71 Z1146 71),Z4117,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,Z2641⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3752,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u27 Z1385 27),Z2117,Z2782⟩,⟨⟨(R u71 Z726 71),(R Z3931 u56 56),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,(R Z2326 u125 125),Z2910⟩,⟨⟨Z972,Z4036,Z972,Z972⟩,(R Z1715 u33 33),Z2444,Z3257⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3566,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨Z1194,Z4133,Z1194,Z1194⟩,(R u70 Z1949 70),Z2667⟩,⟨⟨Z567,Z3786,Z567,Z567⟩,Z1417,Z2170,Z2824⟩,⟨⟨Z772,Z3982,Z772,Z772⟩,Z1563,Z2357,Z3052⟩,⟨⟨Z992,Z4054,Z992,Z992⟩,Z1754,Z2475,Z3310⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3615,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4149 u56 56),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u71 Z1997 71),Z2689⟩,⟨⟨Z622,Z3860,Z622,Z622⟩,Z1462,Z2252,Z2847⟩,⟨⟨Z850,Z4000,Z850,Z850⟩,(R Z1612 u64 64),Z2390,(R Z3099 u122 122)⟩,⟨⟨(R (R Z1051 u69 69) u81 81),Z4084,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1800,(R u121 (R u97 Z2528 97) 121),Z3335⟩⟩,⟨⟨⟨Z463,Z3689,Z463,Z463⟩,⟨(R u27 Z1339 27),(R Z4165 u126 126),(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2043,Z2742⟩,⟨⟨(R u70 Z676 70),Z3883,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1492,Z2268,Z2894⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4018,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1639,Z2419,(R u61 Z3167 61)⟩,⟨⟨(R u70 Z1097 70),(R Z4100 u126 126),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1842,(R Z2592 u122 122),Z3385⟩⟩⟩,⟨⟨⟨⟨Z164,Z3488,Z164,Z164⟩,⟨(R u71 Z1153 71),(R Z4121 u126 126),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),Z2645⟩,⟨⟨Z548,Z3758,Z548,Z548⟩,Z1389,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2791⟩,⟨⟨(R u71 Z732 71),Z3940,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1533 u126 126),Z2330,(R u121 Z2938 121)⟩,⟨⟨Z977,Z4041,Z977,Z977⟩,(R u97 Z1722 97),(R Z2459 u64 64),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3572,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1202,Z4137,Z1202,Z1202⟩,Z1958,Z2677⟩,⟨⟨Z571,Z3792,Z571,Z571⟩,Z1421,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2834⟩,⟨⟨Z781,Z3988,Z781,Z781⟩,Z1575,Z2366,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z998,Z4058,Z998,Z998⟩,(R u97 Z1773 97),Z2479,(R Z3316 u126 126)⟩⟩,⟨⟨⟨Z421,Z3620,Z421,Z421⟩,⟨Z1298,Z4153,Z1298,Z1298⟩,(R u71 Z2003 71),Z2693⟩,⟨⟨(R u6 Z644 6),Z3864,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1471,Z2256,Z2854⟩,⟨⟨Z858,Z4004,Z858,Z858⟩,Z1619,Z2401,(R Z3104 u122 122)⟩,⟨⟨(R u6 Z1060 6),(R Z4088 u126 126),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1820 u44 44),Z2560,Z3351⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u73 73),Z3708,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2051,(R Z2750 u125 125)⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,Z1497,Z2273,Z2898⟩,⟨⟨(R u27 Z903 27),Z4023,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u97 (R u65 Z1676 65) 97),Z2424,Z3211⟩,⟨⟨(R u70 Z1103 70),Z4105,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1848,Z2613,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1120 7),Z4110,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u97 Z1879 97),(R Z2619 u59 59)⟩,⟨⟨(R u27 Z480 27),Z3716,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1378 27),Z2063,Z2759⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1506,Z2306,Z2903⟩,⟨⟨Z931,(R Z4028 u56 56),Z931,Z931⟩,(R u97 (R u65 Z1685 65) 97),Z2431,Z3244⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3515,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1168,Z4126,Z1168,Z1168⟩,(R u70 Z1935 70),Z2651⟩,⟨⟨Z554,Z3775,Z554,Z554⟩,Z1394,Z2161,(R Z2804 u126 126)⟩,⟨⟨Z751,Z3965,Z751,Z751⟩,(R u27 Z1540 27),Z2342,(R u121 Z3026 121)⟩,⟨⟨Z982,(R Z4046 u126 126),Z982,Z982⟩,Z1731,Z2466,Z3297⟩⟩,⟨⟨⟨Z315,Z3579,Z315,Z315⟩,⟨Z1213,Z4142,Z1213,Z1213⟩,(R u7 Z1977 7),Z2682⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,(R Z1426 u91 91),Z2218,Z2839⟩,⟨⟨Z790,Z3993,Z790,Z790⟩,(R Z1585 u91 91),Z2382,Z3086⟩,⟨⟨Z1003,Z4077,Z1003,Z1003⟩,Z1780,Z2485,Z3321⟩⟩,⟨⟨⟨Z434,Z3642,Z434,Z434⟩,⟨Z1307,(R Z4158 u56 56),Z1307,Z1307⟩,Z2016,Z2700⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),Z2261,Z2886⟩,⟨⟨Z882,Z4010,Z882,Z882⟩,Z1629,Z2411,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u6 Z1076 6),Z4093,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1830,Z2570,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3439,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1886,Z2630⟩,⟨⟨Z507,Z3722,Z507,Z507⟩,(R u27 Z1382 27),(R u121 Z2102 121),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z720 71),Z3925,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2317,Z2907⟩,⟨⟨(R (R (R Z950 u67 67) u81 81) u91 91),Z4032,(R (R (R Z950 u67 67) u81 81) u91 91),(R (R (R Z950 u67 67) u81 81) u91 91)⟩,Z1705,Z2435,Z3254⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3550,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1190,(R Z4130 u126 126),Z1190,Z1190⟩,(R u70 Z1944 70),Z2661⟩,⟨⟨Z563,Z3782,Z563,Z563⟩,Z1414,(R Z2167 u122 122),Z2818⟩,⟨⟨Z760,Z3977,Z760,Z760⟩,(R u27 Z1547 27),Z2348,(R u121 Z3037 121)⟩,⟨⟨Z987,Z4051,Z987,Z987⟩,Z1746,Z2472,Z3307⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3610,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1269,Z4146,Z1269,Z1269⟩,(R u71 Z1991 71),Z2686⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,Z1457,Z2222,Z2844⟩,⟨⟨Z845,Z3997,Z845,Z845⟩,Z1595,Z2387,Z3096⟩,⟨⟨Z1034,Z4081,Z1034,Z1034⟩,Z1789,(R u121 Z2519 121),Z3328⟩⟩,⟨⟨⟨Z443,Z3656,Z443,Z443⟩,⟨(R Z1319 u122 122),(R Z4162 u56 56),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2038,Z2730⟩,⟨⟨(R u70 Z670 70),Z3879,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,Z2265,Z2891⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4014,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1636,Z2415,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u70 Z1091 70),Z4097,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1836,(R Z2588 u122 122),Z3380⟩⟩⟩,⟨⟨⟨⟨Z161,Z3477,Z161,Z161⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u97 Z1895 97),Z2642⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z3754,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,Z1386,Z2135,Z2783⟩,⟨⟨(R u71 Z727 71),Z3933,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1529 u126 126),(R Z2327 u125 125),Z2911⟩,⟨⟨Z973,Z4037,Z973,Z973⟩,(R Z1716 u33 33),Z2450,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3568,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1196,Z4134,Z1196,Z1196⟩,(R u70 Z1950 70),Z2674⟩,⟨⟨Z568,Z3787,Z568,Z568⟩,Z1418,Z2188,(R Z2828 u56 56)⟩,⟨⟨Z775,Z3983,Z775,Z775⟩,Z1564,Z2359,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z993,Z4055,Z993,Z993⟩,Z1763,Z2476,(R Z3311 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3616,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4150,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u71 Z1999 71),Z2690⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3861,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1465,Z2253,Z2849⟩,⟨⟨Z852,Z4001,Z852,Z852⟩,(R Z1613 u64 64),Z2392,(R Z3100 u122 122)⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z4085,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1803,(R u121 (R u97 Z2531 97) 121),Z3337⟩⟩,⟨⟨⟨Z466,Z3690,Z466,Z466⟩,⟨(R u27 (R Z1343 u25 25) 27),Z4166,(R u27 (R Z1343 u25 25) 27),(R u27 (R Z1343 u25 25) 27)⟩,Z2045,Z2745⟩,⟨⟨(R u70 Z677 70),Z3895,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1493,Z2269,Z2895⟩,⟨⟨Z898,Z4019,Z898,Z898⟩,(R u97 (R u65 Z1670 65) 97),Z2420,(R u61 Z3168 61)⟩,⟨⟨(R u70 Z1099 70),Z4101,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1843,(R Z2593 u122 122),Z3386⟩⟩⟩,⟨⟨⟨⟨Z187,Z3496,Z187,Z187⟩,⟨(R u71 Z1155 71),Z4122,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),Z2646⟩,⟨⟨(R Z550 u44 44),Z3759,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1390,(R (R Z2143 u44 44) u58 58),Z2792⟩,⟨⟨Z735,Z3951,Z735,Z735⟩,Z1534,Z2332,(R u121 Z2942 121)⟩,⟨⟨Z978,Z4042,Z978,Z978⟩,(R u97 Z1724 97),(R (R Z2460 u44 44) u64 64),Z3262⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3574,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1204,(R Z4138 u126 126),Z1204,Z1204⟩,(R u7 Z1965 7),Z2678⟩,⟨⟨Z572,Z3803,Z572,Z572⟩,(R Z1422 u91 91),(R (R Z2195 u44 44) u59 59),Z2835⟩,⟨⟨Z784,Z3989,Z784,Z784⟩,Z1576,Z2368,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z999,(R Z4059 u56 56),Z999,Z999⟩,(R u97 Z1774 97),Z2480,Z3317⟩⟩,⟨⟨⟨Z424,Z3632,Z424,Z424⟩,⟨Z1300,(R Z4154 u56 56),Z1300,Z1300⟩,(R u71 Z2004 71),Z2694⟩,⟨⟨(R u6 Z648 6),Z3866,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1475,Z2257,Z2855⟩,⟨⟨Z860,Z4005,Z860,Z860⟩,Z1620,Z2406,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u6 Z1069 6),Z4089,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1823 u44 44),(R (R Z2562 u49 49) u58 58),Z3352⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u73 73),Z3710,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R (R u27 Z1347 27) u59 59),Z2054,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3907,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1499,Z2274,Z2899⟩,⟨⟨Z905,Z4024,Z905,Z905⟩,(R u97 (R u65 Z1679 65) 97),Z2425,(R u61 Z3225 61)⟩,⟨⟨Z1105,Z4106,Z1105,Z1105⟩,Z1849,(R (R Z2615 u49 49) u59 59),Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1127 7),(R Z4111 u126 126),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u27 Z484 27),Z3718,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1379 27),(R u121 Z2093 121),Z2760⟩,⟨⟨(R u7 Z706 7),Z3919,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1508,Z2309,Z2904⟩,⟨⟨(R (R (R Z945 u67 67) u81 81) u91 91),Z4029,(R (R (R Z945 u67 67) u81 81) u91 91),(R (R (R Z945 u67 67) u81 81) u91 91)⟩,(R u97 Z1687 97),Z2432,Z3245⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3545,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1174,Z4127,Z1174,Z1174⟩,(R u70 Z1938 70),Z2655⟩,⟨⟨Z557,Z3776,Z557,Z557⟩,Z1395,(R Z2164 u122 122),(R Z2805 u126 126)⟩,⟨⟨Z752,Z3969,Z752,Z752⟩,(R u27 Z1541 27),Z2343,(R u121 Z3027 121)⟩,⟨⟨Z983,Z4047,Z983,Z983⟩,Z1733,Z2468,Z3298⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3591,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1214,(R Z4143 u56 56),Z1214,Z1214⟩,(R u7 Z1978 7),Z2683⟩,⟨⟨Z578,Z3824,Z578,Z578⟩,Z1428,Z2219,Z2840⟩,⟨⟨Z791,Z3994,Z791,Z791⟩,(R Z1586 u91 91),Z2383,Z3087⟩,⟨⟨Z1004,Z4078,Z1004,Z1004⟩,(R u97 Z1783 97),Z2486,Z3322⟩⟩,⟨⟨⟨Z437,Z3645,Z437,Z437⟩,⟨Z1312,Z4159,Z1312,Z1312⟩,Z2022,(R u61 Z2702 61)⟩,⟨⟨(R u70 Z664 70),Z3876,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),Z2262,Z2887⟩,⟨⟨Z884,(R Z4011 u126 126),Z884,Z884⟩,Z1633,Z2412,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u6 Z1077 6),Z4094,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1832,Z2579,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1142 71),Z4115,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u97 Z1889 97),Z2639⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z3724,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,(R u27 Z1383 27),(R u121 (R u97 Z2104 97) 121),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,(R Z2323 u125 125),Z2908⟩,⟨⟨Z951,Z4034,Z951,Z951⟩,Z1707,Z2437,Z3255⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3563,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1191,Z4131,Z1191,Z1191⟩,(R u70 Z1946 70),Z2662⟩,⟨⟨Z565,Z3783,Z565,Z565⟩,Z1415,(R Z2168 u122 122),Z2819⟩,⟨⟨Z769,Z3979,Z769,Z769⟩,Z1558,Z2353,(R u121 Z3039 121)⟩,⟨⟨Z988,Z4052,Z988,Z988⟩,Z1751,Z2473,Z3308⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1286,Z4147,Z1286,Z1286⟩,(R u71 Z1993 71),Z2687⟩,⟨⟨Z610,Z3858,Z610,Z610⟩,Z1459,Z2250,Z2845⟩,⟨⟨Z847,Z3998,Z847,Z847⟩,(R Z1609 u64 64),Z2388,Z3097⟩,⟨⟨Z1039,Z4082,Z1039,Z1039⟩,(R Z1797 u67 67),(R u121 (R u97 Z2522 97) 121),Z3331⟩⟩,⟨⟨⟨Z459,Z3658,Z459,Z459⟩,⟨(R Z1320 u122 122),(R (R Z4163 u56 56) u126 126),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2040,Z2733⟩,⟨⟨(R u70 Z673 70),Z3880,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1485,Z2266,Z2892⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4015,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1637,Z2416,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u70 Z1093 70),(R Z4098 u56 56),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1837,(R Z2589 u122 122),Z3382⟩⟩⟩,⟨⟨⟨⟨Z162,Z3479,Z162,Z162⟩,⟨(R u71 Z1150 71),(R Z4119 u56 56),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2643⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,Z1387,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2785⟩,⟨⟨(R u71 Z729 71),(R Z3935 u126 126),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1530 u126 126),(R Z2328 u125 125),(R u121 Z2936 121)⟩,⟨⟨Z975,Z4039,Z975,Z975⟩,(R u97 Z1720 97),(R (R Z2456 u44 44) u64 64),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3569,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1198,Z4135,Z1198,Z1198⟩,(R u70 Z1951 70),Z2675⟩,⟨⟨Z569,Z3789,Z569,Z569⟩,Z1419,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z2830 u56 56)⟩,⟨⟨Z777,Z3984,Z777,Z777⟩,Z1569,Z2360,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z994,Z4056,Z994,Z994⟩,(R Z1768 u33 33),Z2477,(R Z3313 u126 126)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3618,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1295 u58 58),(R Z4151 u126 126),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2000 71),Z2691⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3862,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1466,Z2254,Z2850⟩,⟨⟨Z854,Z4002,Z854,Z854⟩,Z1616,Z2394,(R Z3101 u122 122)⟩,⟨⟨(R (R Z1056 u69 69) u81 81),(R Z4086 u56 56),(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1806,Z2541,Z3339⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u73 73),Z3696,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),(R Z4167 u126 126),(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,Z2048,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3899,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1494,Z2270,Z2896⟩,⟨⟨(R u27 Z900 27),Z4020,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u97 (R u65 Z1673 65) 97),Z2421,Z3178⟩,⟨⟨(R u70 Z1100 70),Z4102,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1846,Z2594,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3508,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),Z2647⟩,⟨⟨(R Z551 u44 44),Z3760,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1391,Z2147,(R Z2800 u126 126)⟩,⟨⟨Z739,Z3957,Z739,Z739⟩,(R u27 Z1535 27),Z2335,(R u121 Z2943 121)⟩,⟨⟨Z979,Z4043,Z979,Z979⟩,(R u97 Z1725 97),(R (R Z2461 u44 44) u64 64),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3575,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1207,Z4139,Z1207,Z1207⟩,(R u7 Z1967 7),Z2679⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,(R Z1423 u91 91),(R (R Z2196 u41 41) u59 59),Z2836⟩,⟨⟨Z786,Z3990,Z786,Z786⟩,(R Z1581 u91 91),(R Z2379 u126 126),Z3083⟩,⟨⟨Z1000,Z4060,Z1000,Z1000⟩,(R u97 Z1775 97),Z2482,Z3318⟩⟩,⟨⟨⟨Z428,Z3633,Z428,Z428⟩,⟨Z1301,Z4155,Z1301,Z1301⟩,Z2005,Z2696⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),Z2258,Z2856⟩,⟨⟨Z863,Z4006,Z863,Z863⟩,Z1621,Z2408,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u6 Z1071 6),Z4090,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1824 u44 44),(R (R Z2563 u49 49) u58 58),Z3353⟩⟩,⟨⟨⟨Z474,Z3712,Z474,Z474⟩,Z1375,Z2059,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3911,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1500,Z2276,Z2900⟩,⟨⟨(R u27 Z907 27),Z4025,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u97 (R u65 Z1681 65) 97),Z2427,(R u61 Z3227 61)⟩,⟨⟨Z1110,Z4107,Z1110,Z1110⟩,Z1850,(R (R Z2616 u49 49) u59 59),Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
