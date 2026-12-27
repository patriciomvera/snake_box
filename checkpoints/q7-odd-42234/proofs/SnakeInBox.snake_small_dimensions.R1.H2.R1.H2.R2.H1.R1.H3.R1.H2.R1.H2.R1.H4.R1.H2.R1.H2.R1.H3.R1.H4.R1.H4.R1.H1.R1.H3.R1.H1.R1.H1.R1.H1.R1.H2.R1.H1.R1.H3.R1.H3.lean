import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 129207314800843) (lf 6778806339)) (node (node (lf 117110136348821) (lf 3490139) (lf 117110136348821) (lf 117110136348821)) (lf 31339638579221) (lf 6107619411) (lf 59930564976683)) (node (node (lf 6241361947) (lf 136349643374616) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 119311307448473) (lf 140203773452495)) (node (node (lf 15235113123) (lf 119860995244116) (lf 15235113123) (lf 15235113123)) (lf 117111747289283) (lf 8265136760400524181660) (lf 1720444884832075838))) (node (node (node (lf 1679517) (lf 3277107) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 14832738507) (lf 15772442787)) (node (node (lf 14429659287) (lf 3309929) (lf 14429659287) (lf 14429659287)) (lf 846776247694688404) (lf 51132995624981) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 139649252048936) (lf 14832607389) (lf 14832607389)) (lf 851282596235411612) (lf 104576584816600607743361050) (lf 140753461969072)) (node (node (lf 125906229469349) (lf 123159932829786) (lf 125906229469349) (lf 125906229469349)) (lf 12027736546106405347394) (lf 69825364418591) (lf 17249067257))) (node (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 7449731147) (lf 125909249589412)) (node (node (lf 101715094446217) (lf 3408249) (lf 101715094446217) (lf 101715094446217)) (lf 31339638497305) (lf 990909030104334484) (lf 130307900350637)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 1144019321196232862) (lf 68725987057755) (lf 17181909208)) (node (node (lf 15503581351) (lf 138553766936676) (lf 15503581351) (lf 15503581351)) (lf 1035945575865442498) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 46732801122323) (lf 3178833) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 53331750412361) (lf 1071983720075411622)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 999917878962077846) (lf 69826438291503)) (node (node (lf 123156108132508) (lf 1884262) (lf 123156108132508) (lf 123156108132508)) (lf 14161633475) (lf 123709890977997) (lf 1711436586065690716)) (node (lf 828759099802157192) (lf 972891882211819656) (lf 123710025212113) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (lf 1053944578930204834) (lf 5436448843) (lf 6913024035)) (node (node (lf 954862087519248530) (lf 3408225) (lf 954862087519248530) (lf 954862087519248530)) (lf 11363464596172608782372) (lf 6107586579) (lf 109412288176133265261609034)) (node (node (lf 6241361941) (lf 102265856147496) (lf 6241361941) (lf 6241361941)) (lf 68723570860077) (lf 136904298930329) (lf 16040960209)) (node (node (lf 55528894275619) (lf 128657088397396) (lf 55528894275619) (lf 55528894275619)) (lf 125907840344261) (lf 9298167940976408625308) (lf 14093884496544365527102))) (node (node (node (lf 647199) (lf 3473717) (lf 647199) (lf 647199)) (lf 15906218149) (lf 15906513101) (lf 6778806309)) (node (node (lf 14429708439) (lf 3309933) (lf 14429708439) (lf 14429708439)) (lf 12819308711) (lf 1531270608053633044) (lf 68726792478821)) (node (node (lf 2214846487) (lf 116560312827956) (lf 2214846487) (lf 2214846487)) (lf 1135011022027194524) (lf 121510733439179) (lf 1007667)) (node (node (lf 1026919682362613922) (lf 136354072559706) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 127007083520195) (lf 123710025195679) (lf 141304224751841))) (node (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 14027448523) (lf 7449927779)) (node (node (lf 7969714099905612644488) (lf 3506553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1405189058262794264) (lf 1540282755446358038) (lf 15906676941)) (node (node (lf 14966579351) (lf 125356808634426) (lf 14966579351) (lf 14966579351)) (lf 6644342851) (lf 51133398294557) (lf 140754200232120)) (node (node (lf 89462576903014139050622984) (lf 138553901154406) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12101424440460528091144) (lf 9371954918371161129118) (lf 3514795))) (node (node (node (lf 46732801187861) (lf 3391829) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 14027448525) (lf 8121016393)) (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 136903762043093) (lf 16040943823)) (node (node (lf 2885984291) (lf 2080894) (lf 2885984291) (lf 2885984291)) (lf 46734143692867) (lf 139103053766869) (lf 14020088513050138345532)) (node (lf 58827831861283) (lf 58829979623499) (lf 141302345490641) (lf 3326223)))) (node (node (node (node (lf 145140366901257) (lf 3309861) (lf 145140366901257) (lf 145140366901257)) (lf 7315267629) (lf 5436448837) (lf 15504023779)) (node (node (lf 47830836387863) (lf 3195235) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608667668) (lf 14295916691) (lf 109412288176132714901618730)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (lf 11658617006051033448476) (lf 9150593986187843141784) (lf 17248919761)) (node (node (lf 10773348923201055662114) (lf 119861129461846) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1026932878649893058) (lf 53332690001999) (lf 140754603065566))) (node (node (node (lf 1695919) (lf 3359035) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 8707854109071898132676) (lf 7315693637)) (node (node (lf 18143619768329) (lf 3482023) (lf 18143619768329) (lf 18143619768329)) (lf 12819259543) (lf 121510330785941) (lf 68726792429613)) (node (node (lf 4228112411) (lf 125356405981236) (lf 4228112411) (lf 4228112411)) (lf 1432179320012783646) (lf 999920078253867210) (lf 1666398938913718322)) (node (node (lf 11342766243) (lf 126458870415456) (lf 11342766243) (lf 11342766243)) (lf 118211393151171) (lf 140202833862863) (lf 3162371))) (node (node (node (lf 12013723795) (lf 3424585) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 13893198023) (lf 13208364209366475784230)) (node (node (lf 7969822190145161560200) (lf 3375485) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416524441) (lf 122610110881991) (lf 139104127590605)) (node (node (lf 53328528793625) (lf 138550948364346) (lf 53328528793625) (lf 53328528793625)) (lf 6644392003) (lf 68725987057749) (lf 8389615675)) (node (node (lf 101716705222821) (lf 139653681234026) (lf 101716705222821) (lf 101716705222821)) (lf 119311039013063) (lf 53332690051105) (lf 3227913))) (node (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (lf 12148170915) (lf 14027432137) (lf 8120999977)) (node (node (lf 120409073868947) (lf 1245208) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559963) (lf 123709622509721) (lf 16040911023)) (node (node (lf 6644129827) (lf 123158724870216) (lf 6644129827) (lf 6644129827)) (lf 55531042054213) (lf 123709890928845) (lf 140754468831452)) (node (lf 102816082665643) (lf 12175328513094859710530) (lf 8302034753247350751392) (lf 3162391)))) (node (node (node (node (lf 13423149193) (lf 3309867) (lf 13423149193) (lf 13423149193)) (lf 11879686315) (lf 7315497029) (lf 15772475619)) (node (node (lf 10268893331) (lf 3391845) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 14698569923) (lf 131407411962027)) (node (node (lf 12684894365) (lf 126455112319016) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 51133398278171) (lf 140753462198480)) (node (node (lf 125905692565667) (lf 128657222615126) (lf 125905692565667) (lf 125905692565667)) (lf 47834058006599) (lf 69825498701855) (lf 140203706269886))) (node (node (node (lf 1812111379) (lf 3522875) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 6376005711) (lf 125909316706469)) (node (node (lf 10330428900450345582600) (lf 3506547) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101167016493206) (lf 121510330671253) (lf 15906726093)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 140200551866543) (lf 999919527894007962) (lf 15168323762)) (node (node (lf 15503532199) (lf 139653010145376) (lf 15503532199) (lf 15503532199)) (lf 963883583378350274) (lf 122610245099679) (lf 3227907))) (node (node (node (lf 7748434236364146507923) (lf 3244363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702697) (lf 16040714439) (lf 130857387704518)) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 122609976533143) (lf 69826438324327)) (node (node (lf 123705863954589) (lf 1753174) (lf 123705863954589) (lf 123705863954589)) (lf 15235326147) (lf 68725718556749) (lf 8255266907)) (node (lf 828759099802173604) (lf 114912455598217) (lf 12986944728738600452128) (lf 3260685))) (node (node (node (lf 117110136283283) (lf 3490135) (lf 117110136283283) (lf 117110136283283)) (lf 1466515) (lf 5839167571) (lf 1925227)) (node (node (lf 981886983952621714) (lf 119856968712216) (lf 981886983952621714) (lf 981886983952621714)) (lf 855787295844221082) (lf 123709622493385) (lf 131407411994831)) (node (node (lf 15235063971) (lf 136352864600136) (lf 15235063971) (lf 15235063971)) (lf 11953940565911115702338) (lf 139103322218653) (lf 1153060608667254972)) (node (lf 129205167038635) (lf 129206375243971) (lf 9445746396616225063072) (lf 3408153))))) (node (node (node (node (node (lf 548883) (lf 3244315) (lf 548883) (lf 548883)) (lf 837765199746654370) (lf 129207314768067) (lf 6778806307)) (node (node (lf 810733705035423890) (lf 3277149) (lf 810733705035423890) (lf 810733705035423890)) (lf 33538661834789) (lf 5839151171) (lf 61030076801099)) (node (node (lf 2214830101) (lf 138548666662936) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 136903762026649) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 123159530176596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125907840311491) (lf 9298167940976811344028) (lf 1720444884831944766))) (node (node (node (lf 1679533) (lf 3375413) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 15906480331) (lf 8634112179769926238370)) (node (node (lf 10671546515) (lf 3359083) (lf 10671546515) (lf 10671546515)) (lf 846777897163456660) (lf 51132995510293) (lf 1062978719843958954)) (node (node (lf 8117414157133615939732) (lf 102266661453876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022429913260) (lf 104576584825607806998102042) (lf 140753327751344)) (node (node (lf 125906229502117) (lf 125358956118106) (lf 125906229502117) (lf 125906229502117)) (lf 12027736550504854511682) (lf 123710025195735) (lf 141304358969569))) (node (node (node (lf 3422773267) (lf 3178821) (lf 3422773267) (lf 3422773267)) (lf 16040468655) (lf 7449731143) (lf 1062975421309026468)) (node (node (lf 119309428007061) (lf 3424633) (lf 119309428007061) (lf 119309428007061)) (lf 66524279119913) (lf 990910679573102740) (lf 139104127639757)) (node (node (lf 12819095707) (lf 117660227125306) (lf 12819095707) (lf 12819095707)) (lf 4765294659) (lf 53332555816989) (lf 17181909176)) (node (node (lf 1035923583082487970) (lf 139653278580836) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1646665) (lf 9371954918371161194702) (lf 3416479))) (node (node (node (lf 29139004497941) (lf 3211601) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 53331750395977) (lf 8121016421)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399003) (lf 999917328870719638) (lf 13503516619794991923246)) (node (node (lf 123156108132504) (lf 1917034) (lf 123156108132504) (lf 123156108132504)) (lf 15235375299) (lf 139103322218715) (lf 1711436586065690684)) (node (lf 1400875) (lf 972891882211803272) (lf 141302345490653) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3211553) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 5167996997) (lf 7181459523)) (node (node (lf 954862087519273109) (lf 3440993) (lf 954862087519273109) (lf 954862087519273109)) (lf 11363464596172608782356) (lf 14430150867) (lf 109412288176133265261609002)) (node (node (lf 6241624093) (lf 1376296) (lf 6241624093) (lf 6241624093)) (lf 68723570860061) (lf 136903761928345) (lf 16040960177)) (node (node (lf 29140078370853) (lf 136353669906516) (lf 29140078370853) (lf 29140078370853)) (lf 125908377215173) (lf 1826911) (lf 141304358887647))) (node (node (node (lf 148439304618014) (lf 3506485) (lf 148439304618014) (lf 148439304618014)) (lf 15906349229) (lf 14832738501) (lf 59930162520133)) (node (node (lf 963857191877664914) (lf 3342701) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819308695) (lf 1531274456545656852) (lf 68726792478797)) (node (node (lf 4228128799) (lf 117659824472116) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 121510733439131) (lf 811091)) (node (node (lf 1026919682631049378) (lf 138553095848026) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 118211393167559) (lf 123710025162959) (lf 17249050849))) (node (node (node (lf 12013707411) (lf 3162439) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 14027448519) (lf 6913024071)) (node (node (lf 7969822190145161576596) (lf 3539321) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622761) (lf 1540282755446259734) (lf 15906676909)) (node (node (lf 14966841503) (lf 126456320278586) (lf 14966841503) (lf 14966841503)) (lf 5033746499) (lf 68725718605901) (lf 8523849851)) (node (node (lf 97318121824421) (lf 139653412798566) (lf 97318121824421) (lf 97318121824421)) (lf 114912455614661) (lf 9371954918370892693662) (lf 3547567))) (node (node (node (lf 10182836931263069331474) (lf 3424597) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11289668610479358230546) (lf 14027448521) (lf 8121016361)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 94905178115550791936065562) (lf 119311441764505) (lf 16040943791)) (node (node (lf 6644080675) (lf 116561655005256) (lf 6644080675) (lf 6644080675)) (lf 46734412128323) (lf 121510733455517) (lf 141304224653533)) (node (lf 10994520702001000833058) (lf 58829979639883) (lf 123709890961617) (lf 3178773)))) (node (node (node (node (lf 110512261243017) (lf 3457321) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 6241787981) (lf 15772459235)) (node (node (lf 1252017190694215698) (lf 3228003) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 103916265447589) (lf 14698602707) (lf 130307900334283)) (node (node (lf 12684861595) (lf 119858042454056) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 9150593986187708924056) (lf 17248919729)) (node (node (lf 99517145063587) (lf 123159664394326) (lf 99517145063587) (lf 99517145063587)) (lf 1026937276964839618) (lf 69825498701911) (lf 140754603065534))) (node (node (node (lf 13825851550) (lf 3391803) (lf 13825851550) (lf 13825851550)) (lf 4228243499) (lf 1695823) (lf 6778560549)) (node (node (lf 10330428900450345598996) (lf 3359091) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819161239) (lf 121510599237829) (lf 13429720636300764741676)) (node (node (lf 6375596059) (lf 126455917625396) (lf 6375596059) (lf 6375596059)) (lf 12819325103) (lf 999920078253867162) (lf 1859795)) (node (node (lf 127004935774371) (lf 128657893703776) (lf 127004935774371) (lf 127004935774371)) (lf 127007486173379) (lf 140202833862815) (lf 3187075))) (node (node (node (lf 14161207443) (lf 3457353) (lf 14161207443) (lf 14161207443)) (lf 26941189365801) (lf 14966972619) (lf 131407143526599)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 122610110881943) (lf 139104127590573)) (node (node (lf 53328528777241) (lf 139650460008506) (lf 53328528777241) (lf 53328528777241)) (lf 13356277955) (lf 53332555767837) (lf 8523833451)) (node (node (lf 97318121808009) (lf 138555109113976) (lf 97318121808009) (lf 97318121808009)) (lf 114912455614601) (lf 53332555735073) (lf 3178765))) (node (node (node (lf 117108257235091) (lf 3359063) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 15101206729) (lf 6778593321)) (node (node (lf 837756402579759250) (lf 109961363914776) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399583387) (lf 136903762043081) (lf 17114718415)) (node (node (lf 11208532131) (lf 125357748158536) (lf 11208532131) (lf 11208532131)) (lf 55531042086981) (lf 139103322218709) (lf 140754468831420)) (node (lf 129204361732267) (lf 120410416455883) (lf 9445746397716005191840) (lf 3211543)))) (node (node (node (node (lf 368669) (lf 3522861) (lf 368669) (lf 368669)) (lf 11611234469) (lf 7315628109) (lf 15504007363)) (node (node (lf 118207768879251) (lf 3424613) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163571364) (lf 14698569875) (lf 129207851638955)) (node (node (lf 14832378013) (lf 128654135607336) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 104576584825608357357961290) (lf 140753462198448)) (node (node (lf 125906229436579) (lf 136353804124246) (lf 125906229436579) (lf 125906229436579)) (lf 56630687899719) (lf 69825364451415) (lf 141304359002361))) (node (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 7449747535) (lf 130307497435301)) (node (node (lf 84122774184073) (lf 3539315) (lf 84122774184073) (lf 84122774184073)) (lf 104465954029718) (lf 990910679573217476) (lf 15906726061)) (node (node (lf 10805829783) (lf 139650057355316) (lf 10805829783) (lf 10805829783)) (lf 140200551866527) (lf 1810525) (lf 2039929)) (node (node (lf 11745419427) (lf 126459138850916) (lf 11745419427) (lf 11745419427)) (lf 1035941177416278210) (lf 140202699612367) (lf 3260675))) (node (node (node (lf 1220629) (lf 3260747) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 16040845519) (lf 130857387704486)) (node (node (lf 10404224882845128286226) (lf 3506557) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 999917878962176198) (lf 69826438324303)) (node (node (lf 123705863954585) (lf 1785946) (lf 123705863954585) (lf 123705863954585)) (lf 13624729795) (lf 68725718556701) (lf 8255266875)) (node (lf 792726454291169416) (lf 972891882211819716) (lf 1585320401457250336) (lf 3293453))) (node (node (node (lf 99516339658901) (lf 3359067) (lf 99516339658901) (lf 99516339658901)) (lf 12550824099) (lf 6107603027) (lf 61030211084363)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 136904298930389) (lf 131407411994799)) (node (node (lf 11476983971) (lf 138551887888456) (lf 11476983971) (lf 11476983971)) (lf 112713432342723) (lf 139103053717709) (lf 2089087)) (node (lf 102816082649251) (lf 129207314784459) (lf 1859683) (lf 3424537))))) (node (node (node (node (node (lf 141841429446674) (lf 3277083) (lf 141841429446674) (lf 141841429446674)) (lf 1053937981860438178) (lf 981897982156300482) (lf 7181492323)) (node (node (lf 954848893111279762) (lf 3318163) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834773) (lf 5839151123) (lf 61030076801067)) (node (node (lf 4093911069) (lf 139648178307096) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 136904298930377) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (lf 125908377182403) (lf 9298167940976811278492) (lf 14093884496544365527102))) (node (node (node (lf 13691617436) (lf 3391797) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 14027432133) (lf 1876069)) (node (node (lf 118208171532435) (lf 3391851) (lf 118208171532435) (lf 118208171532435)) (lf 12416606375) (lf 1531274456545771588) (lf 1071985919098699946)) (node (node (lf 1302559) (lf 1474612) (lf 1302559) (lf 1302559)) (lf 1135011022429913244) (lf 122610379350219) (lf 1007715)) (node (node (lf 810742502202319010) (lf 126458467762266) (lf 810742502202319010) (lf 810742502202319010)) (lf 113812943986883) (lf 123710025195727) (lf 17249067233))) (node (node (node (lf 5570256915) (lf 3195205) (lf 5570256915) (lf 5570256915)) (lf 11745452199) (lf 7449862223) (lf 129757741613220)) (node (node (lf 101715631349897) (lf 3449251) (lf 101715631349897) (lf 101715631349897)) (lf 66524279119897) (lf 1761367) (lf 139104127639725)) (node (node (lf 14966579355) (lf 119859250413626) (lf 14966579355) (lf 14966579355)) (lf 5033730115) (lf 51133398294605) (lf 140754200232120)) (node (node (lf 1384489) (lf 128658296356966) (lf 1384489) (lf 1384489)) (lf 44535120453701) (lf 8265145767599913156766) (lf 3449251))) (node (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 1513254010252525640) (lf 6913040457)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 34638576115739) (lf 123709622509781) (lf 16040943847)) (node (node (lf 123156108116120) (lf 2031736) (lf 123156108116120) (lf 123156108116120)) (lf 8338874188302428700867) (lf 123709890977949) (lf 1711436586065559612)) (node (lf 58827831877675) (lf 1663051) (lf 123710025179345) (lf 3260687)))) (node (node (node (node (lf 13020446866) (lf 3277089) (lf 13020446866) (lf 13020446866)) (lf 3020251173) (lf 6241755211) (lf 7181459491)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 14698586323) (lf 109411845445267746617638954)) (node (node (lf 85837127663781805736280084) (lf 109962437656616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 9150593986187843240136) (lf 17248936145)) (node (node (lf 55528894308389) (lf 138552693194836) (lf 55528894308389) (lf 55528894308389)) (lf 125908377247941) (lf 53332690034775) (lf 141304358887615))) (node (node (node (lf 1433759) (lf 3522869) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 15906480325) (lf 59930162520101)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 12416508055) (lf 119311307530389) (lf 68726792478765)) (node (node (lf 6375612447) (lf 119858847760436) (lf 6375612447) (lf 6375612447)) (lf 69823216705583) (lf 121510733373595) (lf 811059)) (node (node (lf 1026919682631073957) (lf 139652607492186) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 127007486189767) (lf 140202833862871) (lf 17249018081))) (node (node (node (lf 14161191059) (lf 3227975) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 14966989007) (lf 7449927751)) (node (node (lf 7969822186296669536392) (lf 3187075) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622745) (lf 119311441748167) (lf 16980484301)) (node (node (lf 8191210140627843104918) (lf 128655343566906) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5570617411) (lf 68725718605853) (lf 8389615723)) (node (node (lf 101716168335525) (lf 136355146301546) (lf 101716168335525) (lf 101716168335525)) (lf 119310502125765) (lf 9371950412022486253726) (lf 3383707))) (node (node (node (lf 10182981046451145187346) (lf 3473749) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1482931) (lf 15101206735) (lf 6912811049)) (node (node (lf 120407194820755) (lf 92369177608216) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124557991190806554) (lf 123709622509769) (lf 17114718439)) (node (node (lf 2886000675) (lf 117661166649416) (lf 2886000675) (lf 2886000675)) (lf 55531042021443) (lf 139103053766861) (lf 141304224653501)) (node (lf 10994736874783114616866) (lf 58829979607107) (lf 141302345474257) (lf 3227925)))) (node (node (node (node (lf 11275534473) (lf 3162411) (lf 11275534473) (lf 11275534473)) (lf 7315365933) (lf 7315529805) (lf 15369789635)) (node (node (lf 1252047977422446610) (lf 3309923) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 103916265447573) (lf 14430134467) (lf 130307900334251)) (node (node (lf 14832345243) (lf 123156577386536) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 1794139) (lf 15906513073)) (node (node (lf 125905424130211) (lf 125358687682646) (lf 125905424130211) (lf 125905424130211)) (lf 1630279) (lf 53332690001951) (lf 140754602934462))) (node (node (node (lf 1204243) (lf 3440955) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 5436465227) (lf 13134568224772871192612)) (node (node (lf 10330428896601853558792) (lf 3391859) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104465954128038) (lf 121510599237781) (lf 15906726117)) (node (node (lf 4228112407) (lf 128654940913716) (lf 4228112407) (lf 4228112407)) (lf 12819325087) (lf 999920078253801626) (lf 1859763)) (node (node (lf 11745435815) (lf 136354475212896) (lf 11745435815) (lf 11745435815)) (lf 127008023044291) (lf 122610245099727) (lf 3195139))) (node (node (node (lf 12013756563) (lf 3162443) (lf 12013756563) (lf 12013756563)) (lf 167129056133164) (lf 16040714443) (lf 131407143526567)) (node (node (lf 50031738724379) (lf 3416479) (lf 50031738724379) (lf 50031738724379)) (lf 16711622809) (lf 122609976631447) (lf 9298226494919463764140)) (node (node (lf 1297054836638056472) (lf 1638472) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 13624713411) (lf 68725987057741) (lf 8523833435)) (node (node (lf 101716705222793) (lf 139654620758136) (lf 101716705222793) (lf 101716705222793)) (lf 119310502125705) (lf 1585320401457348688) (lf 3195149))) (node (node (node (lf 99516339626131) (lf 3408215) (lf 99516339626131) (lf 99516339626131)) (lf 1532083) (lf 1008921229322191048) (lf 8120770601)) (node (node (lf 981871590655615122) (lf 116558433779736) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 119311441666201) (lf 17114718383)) (node (node (lf 11476967587) (lf 126457259802696) (lf 11476967587) (lf 11476967587)) (lf 11953868503918762827842) (lf 123709890928797) (lf 140754468700348)) (node (lf 102815948431523) (lf 129206509478091) (lf 9445746397716005126304) (lf 3227927)))) (node (node (node (node (lf 147339658756124) (lf 3178801) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 14027432139) (lf 15504007331)) (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (lf 846777897163571348) (lf 8043744303020015894674) (lf 1071986469458690250)) (node (node (lf 12684861589) (lf 136350717116456) (lf 12684861589) (lf 12684861589)) (lf 139100905971885) (lf 104576584825608357357961242) (lf 130857723101360)) (node (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (lf 56630687883331) (lf 69825364451407) (lf 17249067261))) (node (node (node (lf 5570207763) (lf 3277119) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 5302214727) (lf 129757741859012)) (node (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (lf 104465551376534) (lf 990910679573217428) (lf 139104127639781)) (node (node (lf 12819112095) (lf 1523770) (lf 12819112095) (lf 12819112095)) (lf 17114325167) (lf 53332555817045) (lf 25233924152)) (node (node (lf 127005338427555) (lf 128658162139236) (lf 127005338427555) (lf 127005338427555)) (lf 1035945575462789314) (lf 140202699612319) (lf 3293443))) (node (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (lf 97318457409704) (lf 8781650092566125297862) (lf 127008761233574)) (node (node (lf 10404368998033204142098) (lf 3539325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 999917878962176150) (lf 69826438324271)) (node (node (lf 123705863938201) (lf 1835104) (lf 123705863938201) (lf 123705863938201)) (lf 14161600707) (lf 105180088500219139439820828) (lf 8255135803)) (node (lf 828755251310133384) (lf 936859236700815496) (lf 1585320401323032608) (lf 3326221))) (node (node (node (lf 117108525703317) (lf 3391835) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 5704933443) (lf 59930565173323)) (node (node (lf 2214830107) (lf 125354526933016) (lf 2214830107) (lf 2214830107)) (lf 846779546229620890) (lf 123709622493337) (lf 140203773485263)) (node (node (lf 12013854883) (lf 139651399532616) (lf 12013854883) (lf 12013854883)) (lf 117111478853827) (lf 139103053717661) (lf 69826438225983)) (node (lf 129204361715875) (lf 120410416439491) (lf 6913040483) (lf 3490073))))) (node (node (node (node (node (lf 1335443) (lf 3440925) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 1053955576194228418) (lf 6913024067)) (node (node (lf 954862087250813074) (lf 3375457) (lf 954862087250813074) (lf 954862087250813074)) (lf 33538661720085) (lf 6107586627) (lf 58830516477995)) (node (node (lf 4093878293) (lf 98967321215016) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 123709622395033) (lf 17248936173)) (node (node (lf 29139809902627) (lf 126458065109076) (lf 29139809902627) (lf 29139809902627)) (lf 117111747322053) (lf 9298154428528259072156) (lf 1720444884026638398))) (node (node (node (lf 385055) (lf 3424565) (lf 385055) (lf 385055)) (lf 12684992677) (lf 14832771277) (lf 7315693667)) (node (node (lf 14429642899) (lf 3457387) (lf 14429642899) (lf 14429642899)) (lf 12416606359) (lf 1531274456545771540) (lf 1941613)) (node (node (lf 2214846491) (lf 109963242962996) (lf 2214846491) (lf 2214846491)) (lf 1135011022429847708) (lf 122610379350171) (lf 1007699)) (node (node (lf 1026915284316102818) (lf 128657491050586) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 118210990497987) (lf 140202833862875) (lf 17249050873))) (node (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 100949364644900102929465414) (lf 1892455)) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 1540282755446358086) (lf 16980484325)) (node (node (lf 12819095703) (lf 123157785346106) (lf 12819095703) (lf 12819095703)) (lf 5570601027) (lf 68725718605909) (lf 16711876792)) (node (node (lf 2751766537) (lf 136354877866086) (lf 2751766537) (lf 2751766537)) (lf 5436416069) (lf 9371954918371161194654) (lf 3482023))) (node (node (node (lf 46732801155093) (lf 3375445) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 114912858317001) (lf 6913040425)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665770) (lf 119311441764553) (lf 17114718443)) (node (node (lf 1335331) (lf 2064508) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 121510733455565) (lf 14020088513050138345532)) (node (lf 58827831894059) (lf 58829040083011) (lf 141302345490649) (lf 3293455)))) (node (node (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 7315497035) (lf 106993846205060452603936802)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 14295916739) (lf 109412288176133265261412394)) (node (node (lf 10805813403) (lf 116559507521576) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 8265118743802991411352) (lf 17248936113)) (node (node (lf 55528894341157) (lf 139652204838996) (lf 55528894341157) (lf 55528894341157)) (lf 954875284611965122) (lf 69825498701915) (lf 141304358756543))) (node (node (node (lf 1695903) (lf 3227961) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 15906611405) (lf 55531981545509)) (node (node (lf 18143619768341) (lf 3309935) (lf 18143619768341) (lf 18143619768341)) (lf 12819259559) (lf 121510330785989) (lf 68726792429645)) (node (node (lf 2080595991) (lf 123157382692916) (lf 2080595991) (lf 2080595991)) (lf 69823216705567) (lf 122610245001371) (lf 679987)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 127008023060679) (lf 123710025162911) (lf 1157564759124410592))) (node (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 16040730831) (lf 61029808365639)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622837) (lf 119311441748119) (lf 16980484269)) (node (node (lf 1318945) (lf 136351925076026) (lf 1318945) (lf 1318945)) (lf 6644359235) (lf 53332555767885) (lf 8389615707)) (node (node (lf 92919941079177) (lf 138554169589866) (lf 92919941079177) (lf 92919941079177)) (lf 110514274869385) (lf 1843297) (lf 3178761))) (node (node (node (lf 86321931657363) (lf 3490133) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 123709085556937) (lf 8121000009)) (node (node (lf 120409073901723) (lf 102264782405656) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559979) (lf 136904298930391) (lf 16040911055)) (node (node (lf 3422904355) (lf 119860189937736) (lf 3422904355) (lf 3422904355)) (lf 46734412161093) (lf 139103053766813) (lf 141304224522429)) (node (lf 96218878664867) (lf 12175256455500821782594) (lf 9445746397716005191888) (lf 3277077)))) (node (node (node (node (lf 13423018121) (lf 3195179) (lf 13423018121) (lf 13423018121)) (lf 90673421238059478307651620) (lf 6241755205) (lf 15369789603)) (node (node (lf 87421443301523) (lf 3375461) (lf 87421443301523) (lf 87421443301523)) (lf 101716973625493) (lf 14430134419) (lf 130307900137643)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (lf 139100906021045) (lf 52233044189259) (lf 17248690353)) (node (node (lf 99517413499043) (lf 126458199326806) (lf 99517413499043) (lf 99517413499043)) (lf 43435608825923) (lf 69825498701903) (lf 1153061708313116862))) (node (node (node (lf 1543675923) (lf 3506491) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 5436465223) (lf 130307497681093)) (node (node (lf 10330428900450345598984) (lf 3424627) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 104465954128022) (lf 119311307415701) (lf 16980484331)) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (lf 17114325179) (lf 990912328639266970) (lf 1728691)) (node (node (lf 127005338443943) (lf 138553498501216) (lf 127005338443943) (lf 127005338443943)) (lf 127008023109831) (lf 140202699612375) (lf 3219847))) (node (node (node (lf 14161240211) (lf 3195211) (lf 14161240211) (lf 14161240211)) (lf 11879702701) (lf 14966972615) (lf 131407143297191)) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 118211661586583) (lf 1957999)) (node (node (lf 88521357631641) (lf 1736788) (lf 88521357631641) (lf 88521357631641)) (lf 14161584323) (lf 68725987057693) (lf 8523833403)) (node (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119311039013061) (lf 1585320401457348640) (lf 3244301))) (node (node (node (lf 117108525670547) (lf 3424599) (lf 117108525670547) (lf 117108525670547)) (lf 1466531) (lf 1728595) (lf 1621361843396968520)) (node (node (lf 981886983952629915) (lf 117657945423896) (lf 981886983952629915) (lf 981886983952629915)) (lf 855787295844221098) (lf 136903762043033) (lf 140203773485287)) (node (node (lf 12013838499) (lf 128656283091016) (lf 12013838499) (lf 12013838499)) (lf 11953940561512800755778) (lf 139103322218701) (lf 139104060407996)) (node (lf 129204227498147) (lf 120410282221763) (lf 9445746397715736690848) (lf 3277079)))) (node (node (node (node (lf 1417373) (lf 3309873) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 13758980293) (lf 15772442819)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (lf 828761849185206420) (lf 1744981) (lf 1071986469458690218)) (node (node (lf 14832345237) (lf 138549740404776) (lf 14832345237) (lf 14832345237)) (lf 139100905971869) (lf 104576584825608357357895706) (lf 1153052362329948336)) (node (node (lf 125905692598437) (lf 139652339056726) (lf 125905692598437) (lf 125905692598437)) (lf 56630687948871) (lf 69825364418639) (lf 141304359002337))) (node (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 6375989323) (lf 129757741858980)) (node (node (lf 119307280507029) (lf 3375481) (lf 119307280507029) (lf 119307280507029)) (lf 1515577) (lf 972894631594852500) (lf 130307900350669)) (node (node (lf 14966595743) (lf 109963645616186) (lf 14966595743) (lf 14966595743)) (lf 17114325151) (lf 53332555817037) (lf 141303956054201)) (node (node (lf 15503515811) (lf 136354743648356) (lf 15503515811) (lf 15503515811)) (lf 1035945575865450695) (lf 140202699579599) (lf 3326211))) (node (node (node (lf 46730922074131) (lf 3457359) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 1712209) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3359103) (lf 87421711769747) (lf 87421711769747)) (lf 1116994424494424216) (lf 972895731106496662) (lf 69826438291535)) (node (node (lf 88521290514584) (lf 1867876) (lf 88521290514584) (lf 88521290514584)) (lf 15235342531) (lf 123709890978005) (lf 2072701)) (node (lf 828759099802173576) (lf 972888033719779464) (lf 123710025212121) (lf 3162383))) (node (node (node (lf 117110136316053) (lf 3440987) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 5704933395) (lf 59930565173291)) (node (node (lf 1946378261) (lf 128653061865496) (lf 1946378261) (lf 1946378261)) (lf 855786745484361882) (lf 136903762026697) (lf 140203773485231)) (node (node (lf 15235080355) (lf 117661971955796) (lf 15235080355) (lf 15235080355)) (lf 125907571876035) (lf 9298167940976811344076) (lf 1720444884832075870)) (node (lf 129205167055019) (lf 129206509461699) (lf 7181475939) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eee02782f897731e7453c4bb78366196a5dac32b05692ece308865895fb2bf42524bb184e61ce2535c48b09b521be4378a6b05151276003800b09391f8e3f1802a975f00ac3f288ad0fee024a5d6c6c713f92eae01587e5115a20340aa4ba984da1ce2446c88f11192e9e24589ec974b00240788b6097471b9c3cc48a391461a2a5d0c3850c792e7e1ca808d09952e5e5cb85d6973b0c043b24b9b8ea20c1c3b24b99866e1e4a5cbc83d110d2e5657a876497272bd43bf4b918bae1d945c7ca8911112e3603c82a097172e0439c4b898d320bfa523ca4700552e1e2798746970b019c146489d918a22725c1c0a1019d2e0600380090c452dfe43a88d51169281e23c839b06e2131c50384a496fb09b45bdc6110e712de606482ab01a12dde195808d10252dd636b871c96e711e42524b718dae1dfa5b7c2d305712db616c874296d711e42534b6982a2176a5b3c1bf0cc12d960df865c96c7158c3ba4b61880e14e25afc7c305212d76311873896b7164c3bf4b5989061ec25abc7ab0ee12d563a68b538d521d8a5a8c47d08fe27ca5a7c7a70e852d36167829e96971b5c32c47b5919e1ed24fac9f50055103e348868b081e0fba5a4c06305152a660338a988fa71f4c00e4b47858a1cf25a2c4790f67019c25347b18f661ec25a1c39b098d2d0646487c9094d230e46b87c58f8a230c39e48af80ce0a2a371c02b0dc61f9c44288ae967f07940f4851d0a36035406c8b3d87da0fa44f94855919a2152192c355083e0e4a191c325003e0c8a59dc173055a0a7a59cc48d0a652cde3ba87730afa2ac259ac1b903bd2cce21484250c792cc637881bd0cb52cbe5138404960b0edc5824b2d885e00942bc86d4965710ac1c74b29892a0ed432c84e30de21bbc593c0a900652c96215839296471bc43904b218c22190205cc2c1001e02e258fc99f09d2263a58ecb1d12ea19cc48c4b1d8cca199c4864b1b89ba0f442714a058ade281258cc45508921c8258bc6f308d61c8258ac5070bed2c4e1d68658950713ac5414b1188e60f82587c2590e412c3639182430e312c2e0d882b890a722c44294b0984da0a7a583c5ab07561382582c6ef0cb12c0e353863c96030e2c2614aff8dda196a57eca6911812bee113802495f30b543a24873835e0ae23e6c7cd10e6131a57bc76115eb237c4684af389ee1d1a578c2d50e852bbe3738a2895db164c5608aeb9496131a43bc8c510ed20f64708872866300ac19887e5115a20f2574c1a10c7d2b9e3678ae5863a1dca571c48d0e712b86309873895bf068456ec6130fd31ad431f443b8fe223344044439887210ea3e0c02b0f821fa256dc30705d12b6639a869e95af13bc3a04ab389262aca434c86911aa222256ac35307751b7e36f877e95a70b3c3a34ad1862e1dda567c0f105fd2b36364802495970e2c31e4ab18d9a2ac24f2c9e5104d2b264f2886a958f0afc3a14ac58372196a561c275066e0be2560c5930f052afe22c8720957b1c043c84abb875e196253bc79314ee1e5255cc24b00652ade2cb8ab58bb610ee21d877e904b23544124ab38b46137244cc8d511312ac636780248ffb223c3fe4aaf87161902328c6d90ca12ab61c384ba95571f1446147ff919a1ffa554c783088a1e02553c26f05f12a9601580dd0fc2200646788009547131c221877e95430c5c17c4a9f8532190a54ec2cf0e852a6e2d88a1c953311e4254481384da0b3c15b47c78f8e204a54bc731104623844594a9584ea0be2549c38109752a463698024951f1bb43c94a8d876a138a545c8c1151323544694a8789d21d1a542c7a30e812a0e24584de950313cc3a04a7f8b1e1e0a53ec48b09ca16b426e4a7b8f860a22416c4030a711f2e3e5882c94f31bb43c84a778b8229d637a80328f8720943e18a7391821cf23e4c7c910dd29c62548a6f851a29b64378a6b911e20aa534c8d510d1299e16c874694cb1eac531c6c70ee5298645f88df91c2237a52fc5b709c529762a0876494b7237c3e688bf0e79296617388318f9a20c252bc6ed0cbd29561d78a4294a70e2c1f14a518d7a1dca527c4ff0e8129362638789149721dc46288e494930ebc32e4a478fc6213645e884c948b18143984a438916139c26f4a1994322092520c26d059e0ae251fc4ef147b1eb43a04a3b84c20c1c1444a3988560092513c421144d28de24584e909b928d642a88cd108528ce320863f085a1b2c0124a318c8218fc216838e945711645154a2f8e0611640194a2d8dca1a92451c8d111c2228a515c24f006528a63d08790944f108c3b84a2583e20bea511c33b067200ca510c79d0f29287e30b8738943b1e7450dc6f30f21286646a88c0942f23ec033892e913f22c444f49e993d2001250ac05b094d284e3ce87929423048417c4a0f81e214ca506c3710949281e5038872941716f42dd80329413186439c4a078f9a219a502c56d0049280e18d86c294031a7c352822b13ff108c01249fd8f3a1dca4fdc6b70eed27e6373869e93ef1e743b849f58fc21ede00e87b70fa91ec63d8800493e7001400e87b1119a1f4a362c7df119a2182361c6c50d8600924f8c4010b7614c24f7c73513b927b61d784da93d70dc44b849e980561ed446787e093cf1f8401549e58f8a235a4f1c35906aa1a724f0c1b30cb9277e05084de93bb06e432e49db80fe12fa4ecc1110049) (ReplayFast.packedGroup 6 0x32e4403443b8252035406c81550876024a651c437031a11ec65f86010c0632e4433887110821f2c28e851b17aa035406c8409194532e630186010bfa12945b5837100c232e265fc18d08f60984403881b0e6221fc3e487cb0a3a146c5b58bd501aa10240338303197b05543df880c90b714f423d826114d221e443d84a516d6147428d85fd0c02180c2ff837106e601a4033806101ae32ec263883d110e17542eb843502aa0fc442d880c997710f465cc3a1000a213a65bcac7196b0984534882510f60a345ea86010c0601a403083030f621f4c659c54f19630dcc252485987e21ee442c4caf925e24b42c6892a995b260c4c0858d12fd32ae2fe85ff194e1634654c9b10dee26ca653c9990dee265a652c8fb193e23e2640cc8113a9328e18189f2994320240aa4c9f88f614f42ea85d708721f64406815501fa040c28e84a710d621fa64ec80113cd326e16186711261326624084c8956f175c55b854f13e9325e48582c3124932563ab87551289324e6498c951342166c4c94c958b1e164c4c84c939372267c2c689ac992307cc3504c8f936a15044d44c8d8b7e322e2e080329913113422b83e0990f00341af84de940308045004c8587ae1c72641c9b90a8226b2640c9c30ce2248263fc38d0c8531f6124824d030531ee0de866098f30804623869e98ef311c34e4c758d4a22041014c738ea21d344a64c7188ae0f02637c74f0e9a269a636c9b30a82269a635c9d10d52270a634c14501e5319e01685ca980318842e3c2710e71170e2e3802f0b852ca60a484de91c31d443a5895291ab123c30f8738919f052405548cd8c361962462c48d0c260e1420184c10d3a220429b86bf13b122f645d8585097522ee25f811f097522e613984910e7122562b38894916f029c15b48b38e9e1d444a248b184321a7a449c00704e6224a43ec17510f922b60c68a3a912b14942b588810049224e03c8891853e0a7411381a6911f100c1b2488589fe1d1a440c69d043e1a9243ec21b034920fe30d8b28803b20fc00e4005907e0012015c88500551ef644287bc8fb322b43ec47bf915a1efa3ddc8ad0f75216e456885a8fcb22f43f247b9917a1ee2417c8bd105d203e45e880e8feb22f43fa47ed917a1fb23e8c8bd0fa1183e467860e90af233c42b4817919e205a40ac8cd10291fc646687f0900f2314403487b91aa300243cc8d510f920ce46a88328fcf23843f3484191c221ea10bc841042d20e6420883890bf223c4404821911e21e2223c8b1088d1cc645d8730903722e43984807916e1cc23f3c8b30e61183e448860e8fcb224c30747dd912a183a223c85f088d09ae410826a842f206c10b410d900e0432015c7e700551f663f2802a803b1f7400e47d78fae00723dfc7d9003900163df80048f7b1ef400247bb8f7600123dcc7b900092cfe3ad8b3e98cb186c5d04c638c3618f2630c73d13692e2e02a8b8a96c3126c5b04ba589362e92626c61318992cee13b8b3a8ca318143284c1584ee3052550c26f15412cc630e8b30945b18645164c2b843630aa5ecc41f17b1317e0c9819d0409317613a8c1698b704842c48c5980460ca2522c3b70cc122d646a88b51489315e200869c889f1c6c227872298ab004c1f04c5388021172453c8b1114d234e469873c96a7230c5a94c5191be1dfa61eca5b1799209e4628826914b120457547e191aa22923eac74b18821b6c01587e1119e1f5461e86ad0d560072627c3890c89313635f869d083e18f2469c8d31181312e0a282f8989312044bf40b380ba02ca623c6b90d760092622c1f905ed1f7e3ef802a9887087c1024c418aae30fe1878764987b1d8c3b0830f061a155400e4c3b8b321e0a031c063061e0a2a61cc10905151f6e00e88850fb530de2cd8481098d30d62a0898098672a2443a4c318e961d8a3dac7b500092b6656c82f6908f22f44234c2f90c621164678844985b0e542654c2b82ea06aa614c013018d05f60be817b05ed309e3a785410ec1234e46a88d30ec5309636c877e8d8b1b140154bbb84fa2eea611c5b70f3130862498738983f19a44b54c1d8902260260dc3a506fe0f7a60cc3890c79280617f82f702262802566c6cb15992e2e02b8b8a909723344254c1783720ad260ac1bf0579304e24685690eea2ce4608c5310456303e0898a270049303630883ad0cb9041646b888b0aae04143b24b658c3a2d92605c3b90896116438e4a7b866a28aa394c72914f530262be857b0049301e2bb85790049301601080230641300e0a5834097ff0a7c14d811d01092fc6214847494ef2fc43d08a77067a2ffa600c8b50e612ffe5f88bf897fb065431f4bfb8dea2fe619f803297ef2ae432f4bf58dea2fce19c879297e316fc50e4bef8dea2fb619e879297d7250449f894508f628325f4c11300492f9e111832097cb0cf40194be3891613a425e4be18a6614d41b0840697bf17f42ff89c497bb044c29b47df919a1f7a5edc2d30e852f661aa840697af04745584b7f8e622dfc2634bd584c20a225e9c79b0f212f463d08740979f1d343548760979b1d2c5ad4bcb8e961d825e4c26d05392f1e56484a490d723144354bc584ea1ce244dc8c511352f0e43c888f11d21dfa3fdc8c50ff521464628850974f139c5d34105820a175a5b0c009009e2d825e0c6ed0f320abc32d4bbf8ea61e025dec69b05fd)) (q (ReplayFast.packedGroup 6 0x32ac4b24907889611d2049c09312bd03f63dc868317d5024e2e182e101fa024c483899b0ce22442483c9071926331c4ae8ca9194e244c33889a899730cbc19689f4994f098424087e7117e329c4ea8cab1241329e130848110f6238c40d88210fce22fc3c1877f06561b5c653891d0cc61cf45bf84c912320afc1ca808d0cb232be39a82b6994f127c0c68261090221ec47187831036217c41087e71046221c6538b7e99570b0c39e4ca992ba324c663896912b6242c395849f031a2594161873d118222fc464882510f220f446f888d098e13242a18782994f150c2644ca3936617fc43d40939926024c4ac4c9d815e175a049c09312b532063a282d511e1024e049895c9087140c57c4093812624923f9c08d056d0f1606c89f28127242c66383c50126098424088430fe6180c30085fd09022394471887710f2131c28e851b01b23312049c2610902024c421c87b11c61fce3c18968812714ec4b385ff1086180c300818d04c2120456088e511c6209c43b883309921dd4180828f17aa0ba401b82c101ae1ed43f98092878b06341308481093e331c1e287e7103621ec5bf88871046208442f88e3099225a42a1c135065a1dfc22187d90fbe1fbc40685430a3a175c06a8c808a8709842a1853f0fa60c0c1478bd5006e0b0403643c592ce180c300818d04c2120424f8cc7078a209443c8c9d0a3a035406c82e3051e2f54160806d0f621faa64ec53b031a1dd41808bd5057e0b043a2850311e13206171815505822f525f5c03f0a450f162ff85fd0902331c43a888911c6131c2648135078a175421b8969065a1b8c3bf43c5890221d42638cc70789216e196877f0886291c1d043c58a760e5447185ff078a210e4e8843d8d6e1dc21e2c5fd0bf61dfc36b865912c103f664e832b01fa24f41e28cad194632044218caf087a26844c8847917d510f623d843d0b1a266c42d8910990332043ae875b15de269a651c9af132a16344d14c81995e0984651899d1322264c5e9847b0a7a32ac3f388671901328e4ae858d12b50f161e288438eba256a1e2c3c5108626144df8917135e24c44ca89a319370b0c13084790a7a1cf446088bf119229a443d883d192b2234263885990961752421c843121e26044bf89291316120413082c30e7a230443d8ca30f21210e421899b1222264449589930586063423d8858908711e421e8843120f241c3388936908711e44218beb922626a442dc18d0586216639e8cb51181210e13084790a7a216c48e88430fce206c44388bf1042217c2eb8b47099210ec28e484390b6326c3c8443d922a26d449782c304c21cf4460887b17d61e421e2cc95130a27044d78931132a268c29e826108f20f14534887910f6129c252851b06a20184205843d098e20f444385d5086a21623f8c377000a212221ec53d094a102c253806106a210f442c43c588f2098429e88751112131c26485d50bae04a465387e710ce129c252806700c20d0c1e2841106ee210c3f88092994f14f42ea8437069e212c43388410a3a146c06c840910b3329c304860510b1329e5dc89ba90970d3c21b84a7094a01841e284111095325664a8956994717f42ff89870dee262264acc95133a2644495899317a611ec130853d1902219c3f385fd0bfe329a640c4a7094a019c1b888f7190225b264ac95b12ba249429e847904c2216c48f8bd31936206c3e48c94993717f42ff89190dee246a64ac479094e1294033837111da2434640c50b15f12fae2fe85ff195103f664980fd198e328c640878311ca238c435887715562fac64d8cbf1986120426384c91972243c64a898a997321e429e84a70a36129401b834b06e232e2661c99b192a244265fc9bf192a245a65ccccb1992241c65bc26110f5326e48989a9192b326c39e4beb922a26d464d8c6081fb324c4a3894112a625244918945128614f464a878301fa11ec4728a6910f221dc5f58b7316d6147428d83c306da01a40308ccc9947255c6638c93194626544cf8911132224ac4c98783031a11ec65b88e29947331c4ad8479194626bc49889c30a7a09843c188e511c623a44358877100e21e444684a516d6131c1a7851b0baa102c1e280611985328e23c8ca31276241c49787830a7a2394471886b10ee21e42528b6b098e132428d837106da00dc6654ca399461e0c4dc885b1241328e130847911ca238c4358877100e21e42638ca30a7a146c21e8cb8994726dc48a818d194532763ca8c93197e251c4a089531292248c4a289430a7a325423d80fd14d221e45f584a516d6147428d83c306da01a40308ccd104220f447488870f061dfc2eb812b088208ec06dcc9d01b5333626384c9199204bc43d80db04c61ee440140fd9282251c4a2847b192a14f443a888911c6131c26485d50bae1e0c3bf8437025208ec3e087d910ca201407e851d10fe21ac5f584a507860dcc23240fd825200fc07e80da997f331c65f89249997332443d82670cce32ea664c5fd0c0632ea663c7570eba26b265fccbf12ad33163398cba997f32fc4af4cc3887a212e1bb884310961ec430483a099830cb464f4cbf92b6242c649895910b62572651c26114d2209443d86010c062b1c130828d17aa01a4030830106061ee43ba87d70a7632c242dc47b04c214f442d88751112131c26485d50bae10dc0948ca3058210ec28e887f10d6) (ReplayFast.packedGroup 6 0x19b41a783a28173019c16082610ba2154c2a787d30606062c148882310561f9c3e487fd095202e41a4837694df16642c7847d08fe1ed40c38261098a0b04033828d0e8220ac27987fd12de003c04a80b48ff30cb43c086d70dba33344d34745830e062c5a845d98b1e09840c685d90e8a094c59f47458bb2163c2e88b3f031a0b040338cb50ff21d122ecc58f04c229bc59f818d0582019c146882b0f9212ac1b885d894df17442508a6f167f2d2c47c4a6f831a0b04146882b0ffa1d1605c85d9950225ba10bc95b12ca331c3bf86d70f060cb4197826112ae11ec29e8217086a320427b88fd194a3334445888911fe201c43c86830a3510d629e847b04c20b0403387b310ce21c442087cb0a3a0b8c1454217831a085c27b84f304a63294479888b06e221ac25242538582035a10bc745057e320406bc06714de1eca002c8e9111a238c43c88e510d609841708c9b131626a423d853d0b1e201c3d9851d0a3617ec06a80d901ae0f9400289bf042e273466686bd0ee61dc43518121043a09242c08203085605d4321421786a2238c43c88eb167e18341f483eb0cfa1ed43d887d313ce0c0c0c58253042d00161a885ff0c061ed4002880b10ba05542ec8409086a0fc264dc8e51936163c4c088270ff621ac13087410e8613dc27982bf11f225bc033828d051602e40c3818b060a17443d984ab19da0dbc3e94c9b9936260466789a319d6334c4d34ceb91d22234472882710d609843a084f709e623e44b782c100ce0a341458185030e062c1828ceb0fa633b466484a9134a0d9c5904ced88fa11fc3d84ceb8a9e336a667c74109e619cc4b74a0d88f614f45064c9b91c6098464d88e510d61cac3a084f7199d326e43d847b12ad2d2e27b8af8891312243dc47e58fca024c64d8917165e24743378663121a24642738b4a99371f940498c9b165e259264dc91309ce19c433589bb16972e9c52a8c9b0292186c30e85c9001a322404d8014922719c4476c67512e51f960498b4b0fca162c4898915136a33ac5d388ec99d726d433a897099d3122c275892181421372489c7e50b162d2c04989210b1e244c4d48ce9174e19ac4d24ce98cea25ba490c7e50b162d2c04989d51242339c5d3866b1395339e490867512f93396305848710f5338e0aa85dc8fcb1f944b44ce188be1c7a476c66b13611f965a580930fca247c4e988ed0cd62722476c6110cea326c4bd47e5924a331c47687e511ca2aac4b28cdf992e1cf23f2c77f0db21f9266dc4630ba91f963f2896291db336c4728aab19ba18444768c9b974e295455d845b02921722476c61112ca0064245873d168e0afc16188ed09d6028426e80cf160a326a66ec9c71956246266dccc70efe1b5c4b08cd98c222aec32c83b71976330266bc6410c7a335611481a499831b1c38c4cbb966611d264dc13f0b91325605082b698c30c0c0c582889697024c597c4e90e811f9635e87e5122330243b848598912121c06b89e88fcb1b4c3098773044e0874321869f0d460e1422a8b2e8127024c3f2885912cd21a623c88e511d221ac43b8c95100d21663128c93198e32ec42c89d5137224844cf898f135a326c49d48599976324c663885912fe266c48889911256264c23d853d05861cf446088bf119229a443c88df111a129c28e878300ce035c6604859924a331c6498cbb19a609845a5848110b224544da89b305863324630886913612d2e1308981122626a44d384790586332439e89a510d322fc308883d11be131c3bf8395169521661308625198e120442c88691992246c33589cc90b3120447288e910d621dc5558807111a131c66a873d058621644874cd590b2262a434c48104c2331c3bf86d719aa18444ab853d0d8e1c6431e845f06ce175443484a48f9b1f3445f4cd5938e335448c82c30a7a1b1c38c873d08be232444685d490b314f442c4ccd8c261af434e87710ee6289c6684cbb9926331c66689b9133e263c4d6893b0a7a11e41308cd313a232ec3028b7f10f61f9c1ca839b10ea2224433897d099217542eb84a7094a117c057836707b6142c4824cbb84c2267c4c78479137214f43a0874305aa2414287806707862dac433883d10821f9c26384c90a36182c306808f197533364ac8ccd124933564c08987131212046644ccd92b625741308cd31926331c2408ccd1992258a669c6130d7a1dc43b9863d085633460908580999b12046498cc7199a1d042858cd110ea29a46674cd192c21204263839517661b5c3bf88e510d6333e4788ca912ad33363a08ccb8e860b542874ca980ce14f425347e581261f944b38969124a25746498959198e256c654890a9993181436c887b197f238c3bf4ca9995217ec65f4cc582e62d9432d8cc388b20ee265fc6c70c7a1d04259877099531204130849f16fe21ec3f3881b10ea2224471882310be13243c1877f0a86061465f86c71952191431f839b0716184c4bb4cbf8db232a6363863f0c2225823f2c093124a1f944b44ca78d8e18fa3f2c9591216324c65487e511ca2fae5558bea8fcb331c6538879104a18944b2895b093e257407ec2c30f060cb4197877f0e561cf445f88c9107a223426384c9069e193c22185430fc6061c07e87e4995309846638ca9122612045bf887b072a238c3bf864d0dae2ecc48c4ca984c2331c653887b0902256a653c8c117d7))) (q (q (ReplayFast.packedGroup 6 0x20741b5c5511736236c44688d111be235c413886b065a0cbc130830717aa2d04181828b030e01841b58cb58b2e32d21b5c7df06d6279a002c005124933c62ff893499df1dd43b986d31409017e3ef89e70bb2017c66687e480bf019402f836b8fa60dac3da4ceb8c0618043da4ce38b2631a2002c00512b9338630886131362334e36c89b2800b00144b34ccd88fa11fc3da4cc7807e0252652c6130c7d2a960bd82028ff3124c27b8920816b1cf4460882506062d04464888d117e237c3ab8187050e331c197832d0efa08c2002c7f9000a2a9405a8968956f11e44cf486984ee09e400640b5816a21a455b8c9712391f3e05087ce956f21a405a881d858625923eec4930472138c3e8c5b500651f3e27a83af09bd08e61db80328463334c0aa8ab68023098439e88c1104a0a34033806106062d04464888d117e237c46387c710661e043c185990b2e08c465287df13ce1f3c404881d0fa620042ec815501ba1774176846302da004412a81c8846308c411a823903920bb406e867510061f44008434990f612a41a487dc994b1cf44608a6919490a1e39e88bf11be1e0c2cb85990f0223044128b41106629a40c38261199a20cc534818b030e0634130854f0bb21d143ed89e710f61b7437082350fba0d241738287095133366668ce108fa12941a4887a99c31eec3dc88050fc6037411a82ec998f1cf44608825168222fc46f8a690efe1e042cc8597065a32963ef87e313ce1f4c2ec836b199a1ee2434c0b50a2a242c65288690b1616642cb859312ca25642498cd90efa19c4663873d118220945a0883304c21dcc3b883010a760ba41738ccd14dd336639e88c1104a0c0c5a088c9111a29a41308781065a1f7c3f189e710121f4c2ec836b199a1ee40c3828d00ce23c40aa80a10bba13742318cd589ea2552666c47f00c21f921b5c47d06d61292434cca504c21e0c197832d12ca1cf446088c9104a22345a08303156e334c0aa806710d233341454cd39012202c3ef85d9196b10e42ea486980ce0a340c38868994b2394630caab0e7a259205acac7121602d4652826119a6162c2c9877d196a335441a8c610eea0c0417480d30a66124c4ac4cd39216329436b8cd3156200842b7877502263364363895e99b31dd41808bd5104620f448582610cce258466c895908f2131c3f383950bf6196266cc49310e214dc2da86b70e82101c26888cc99ab209c5ea8ccd86023332669c6d705c21dcc3b883010a7615bc5ea83211056088c4468ce10ba932960c58187031a32942c58593196a331e3638cc7132932d636b82e10ee61dc42b7832104461c6a652c26112be1d0c16a88f10d8e21a63b98771060214ec033828b10561f2444687b30956175c2ea8ced02a610443e940b5921621a42c585990b2e164c6528cb50169333e2ff8998993f019c129c371095502d63c0832d04c225643ec8493193e1fdc43880670a760a34129882b08fe1ff404a80b5001e2a044aa4cb591ca209c65a4ccd98c21dd2652c8690b26165c2cc858b121606340c3818b194a1e04196826112be25643f189e7092617644388a050da61dcc1808c9f00ce0a2c41587c90f6611f423f87b8994b21a42c9858b194a2564663cc61092621c2652c8e5104e09843b98301194a0a2a434c90b0efe2394413826110d232d65ea83010eea31843b94869831a257c36388e5104e1dcc3b883010a760a2c4348ca580ce256464fc8f109ee320264dc4f307c507de31081f70d3d31a623c84c898c315bc5584b4184c20c14034828a8ff31fe4552c75712d11fe600287f9154a275c4e9891f131a2d042c58593167f2cfc4ce4c13851603fc1744b41931a247c4e982c30e7a22fc46f877f0dae2d044e0866b0cea27244bd86110716196c608c6410c7a05cc66a4bdd9002205c0f682eb007203723f4c6110fd12d46308863e968319c44e94b3f8cd619d44e48ba712f52a964ab82e10ad21dd43b8822b091a0c844388113023a14dc26084530d6e2f623fcc00512ce1fe44ab4a6f846a2a92438c7750ee23044299486d8d861dca3fcc2e10ad21dd43b8822b091a304c3fc86bd0da20094089811d0a6e1304422c45317b11fe62b487750ee208ac2468c130ff204740128a270a6e012463447f9845612342b484bd098213fc2168391004a0d545ee4005800a24923fac86108c91f965a0873c8523151465842178dca1962002c00512b9024e363863c800b25a43f28093198e242c00282c3042e163c2cc8597130226ac33889a30e7a230446388bf119229a441287e10f8e237c44687f913ce1f8c3ef8809103a0a441d185d90f66129425380690f6e104467145d98aa6153c3db43a385860c0e1308c6085231f444c082c304c21cac23e847f0f72061c1468bd500d2019c250830302aa1edc2ee845f08c6102400882550392334c660816d134e1b5c348421792160b0c4ab873d117e232446f888d0efe085c33889a313561b5c66689a70db233644d242178f060cb41978435193d02e63388984800b331c002898d1356274c2c782170f0610d405c42178a7a11ec472886b0f6602e65a58902800b09842628cc7000a085c2c785990b2e26044d485d913461fe44f387e30fbe21143fa884d169623e4160806714de02e412987b30316219c43688710fce214c3e5828b060a1f4c3a084f312de003c1b784630792) (ReplayFast.packedGroup 6 0xf2205bc1370b22279a01bc03712b902c62ae87bf110500fe3e1828a806f1a1400280371216098418382e111c2255c05b82c3058202c43c188e511c6209c43b883305d20b9c544851504c20c1c17088e1173631043b18555041e2594640803f035d02c62c981c90162240205bc12f016d00a6014812f84c20c1c22340b78a2a098418380b711ae2344413883111be0a2c17487830072166406e88030fda0f9c03640b78a2a00a6130830717361d8c2aa8255072e1e0c47288e311d21fec4138833111a0a2c17487b70f7e00e468388630fde00a4097812700da176c05b800f08c900fe3e987bf0fae1ffc3f7803f00da0374147812f030e132c264834d0f71111e62088d711a2209c4188c1280c731044f2806287cf165c2cc8261060e0e5c46b88d1104e20c446f828b05d20b9c3c0805d14dd0e5e2cb859904c20c1c5cd87630aaa09543db87db13ce22a41cb878111ca238c41388331a0e0ba21cbc261060e1b7411a82e70d6620d441388ac84ab098452c421184c20c1c46088bf1512209441988df1736310417487830aaa16646834037806e242a0e3c55519b5062e275818a806f1a14170800511c200dc563800505c22384342881d006d062e05082b7150609dc13c84bb06a600320b6c09d006502c62c5859319d2266a01bc0370a2a02c40b68095860e0984413828b00ba018c5ea8187115a0c0c39d832d065e025446c88d111b6229c41888df111a062c3bf81c71a0e1f4c17588150c4e1f7a0e3c77f065a0cbc13083070aaa32d42ea802b13ce118c450839717b9062e196832f04c20c1c2cb877d0fc6279c3dc87b717ba0f9c355860b0d1102561838261104e0a2c02e8063115a0c0c5ea832d065e2e6c3b185551a0e1f4c3ed8d0d0fbe22a42cb809505d620e4475877f0faa1aca04ac82700c615543e987df0b2e20543df87f7030e1fec05981ed100e1f543408483069a1dfc04a88e7088e174c0e380b682db209c183826105161cec28a816d11b622340c585570206175c2c5859311ea072664081af89d2140c47b418b82da236c44688d111be20c44138303065a0cbc0c58597196a10e42aa8cbd0bb5062e183882717aa061c456826105160c0c3ec802b13ce1fbc40688a10f6e2f7403681550aaa00f42ee880708c6181433b416d860e209c5ea818704c20a2c181832d065e2e6c62087630aaa341c3e987b70f7e205440587ef02aa01b401e87df100e165c05982eb106e20e444688eb156902ce33f81ec8163145441a888b11ae23946308829104620ac3e387fd0c922e6c2aa83070ec6310428a80b30efe20f4183876317361554620832d065e14543ea85d108721b7c22185db12ae1dfc36b832d065e0cac183816d0316084459789590996023405881c9035e0af44b087350cb505b613087d30fb61f5c3ff881f11520954359818d165e256426584c7011e02c424180dd03921ee40b682ea8ba30cb419787d913ce201430740b3865a0cbc13085970b2617443ec89e7100a1fdc3db820f05d6037466380b28c931454630882311ae2e6c2aa853b060e1d8c62088e5106a0cb41978d031a2633fc3bf860f97361554183876318820cb419782610f6e1f5410786b105d60374022800100061f9c324860e9a270cb41978261060e162c2cb859313ce344c47ac8f50ff225fa630c8d71a2100de01b88cb98c2235a462c38b0c89189e36d81ec872f1b6433b40379736310429d85550c4e209c42888771556098418187bf0fde0c1c145805b0f6e22b4196832f0e7a262c4df848d13ce165c25e84c106ce0e2c4bc8461006e01740078d0d072e0f2201bc98b00da240401e803709d613244cd46278a2a34443e588cb1046239441a83070ec62e6c2aa853b18820cb4197873d1316123468a877f0dae1f544e686270d6226fc30988c519bb21a439c462791ca1dfc36b88350d4e0cb4197851504c21edc3df89e7100a1b7c66e86190d3e078c17580dd0c4e01143f34d15865a0cbc13083070b16165c4f38d138f6e083c17580d316713446472883517361554620832d065e09841838bd50606341c0c387b70fb60bac4f388190b2e07b43ea877e9a170cb41978d0a9a1f0e2c25d4d0d97aa0c0c0c389f2807f121401f84c89a171cf4460882506061edc4f3859719fd34261c284ba8c4f1f6c45486270d65341e130830305161efc01c880501b933fe472888b101633fc4f34d058f860e8a681c8e5111620143ff87d91012165c67fc43902aa176a342c68512d12a8e09585d68d0b001417088e1154633fc4ae401b84c2235c4688827100e20c417482e702e21a140f6801b03160374030828e99f7098418387d90fbe201467d8b9b0ec615642ad87d314b30c0c1078a59104533ee13088d711a2209c4188cfb05d134063fc895899ff15445cd88d111be1e0c2cb85990f020c1c130883105ce08d417488d7104e21ac28a8cf30fb2279c40280dd00d20a3c2538169199933f6034828e99f709845a0828b00c2037267bc28f094e061c6664cf388fe01842534aa385c200144708cf319ee25722cfc59f154533e622184c695d7167c57586de99ef242c1b582c115e223c2679c90b065a0cbc28a8cf3136a0b0c67ac73d0586098418388c1117e2a24412883317361d8c1d18bd516820a2c20d818700c212843e987d70f721f9c3ff88150c1603740f682ea99e7)) (q (ReplayFast.packedGroup 6 0xe2c25f400f8582127c183875704c21454340800f0efe2394471882715120a2c5cd805b0a7622145f18955016e2562007c75704c20b04031849f060e1d1c27484ff12b2255400788d711b6209c43b888d05160c0c0e3805d1972343422181af8906131a007c00f065a0cbc18387570ec61f543538963016e20a441188531062237c2e886df035e258433983670c3218f44af40b7973615543ab83070ec6003c196832f04c20b040318c6106061a144288877016d1a0624683070eae098439f8681051628ec456805b030a257c25e853b0ad62e6c51988d10c22184c46f87c592c230944b146818eae208c62886d70a2a0cb4197875710461f2c41888df11ba1f542e889630dbe1a044b047c397362e3c2ea43c991ae234446d88271082237c446828b14760c0c02e818707911ee606680cf022e05823a2c479098d1b0e2858746869f0d3c1d0468585820a1c18187b68d03186432d82a5037e19de39c88d50c93124400645d9800a1764008462797c6183c59c45dd88a2101a2ecc7a712cd017e02f85308a871ad431e4011800a00443af87ae8a7f154412a451f90fa1a8a209c49b04f21ce2204c611194d00460088965121623945558caa802300444ae430584ee0b8e310873882ab09dc50f401192ca001400887ae81fb0ed446640fb828a0162008c0111215017e0a285368023004407d805f01fa05544ad82c30eae1e0c196832f195623044648aab104a22341828d0b0a7e175c65a8baa82ab12343ab878305860cb41978cab118223245558825111a0c1468582e30fb220340aa85db0826175a171c5430efd03f616187570f060cb45a3855d118223244128879111a0a1c07e895b0bb20e5c3db853f0baa102428d851f05c621640c38bd48bb3170c21986df0b92052433a895514aa25822a1c6d70dbe1b6c4b089630c321adc39c869d04f209dc231c40300190d260e0866081fb174c2b4848d05862d1c460882504c204341c584c100b60d24145405f85861d5c07d87830022127c13084630bb2017c4ad873d0902230445f88c910f6209443c883d111a03f426384c9031a150a2ecc95b0ba61d5c3c180ad0656127c1e185d912b2122c2738a6b09ba0eac1d380a9014e003413b82df006606ec15a45d9968e22fc41e88c110f220943ab8783065e1dfc130848110f6131c07e86010c9e216a231c2c304c20b842468569167217745a388c1104a118c056860f09821764288838b0219183e088804901051776161826105c223c439e88c1104a118c28085d2860b1d5c3c1832d065e0984182823102060a2a07dc9650b26162c00880fb167e247a07dc90b01f61774008434986020d243bb45dd858a1cf446088250b1e256c162858b04c20b84231859312b2176627385d38cea2552231c48d0ad212ec25e8b390a62016c088804901e60d5420f828b005e0c0420384358d861dda07dc0fb002108c6130823086931b1c086c67112bd03ee2c9858b00bf23c467489588023257400880b5121604344ab87570f0610d423189a90aa6153c02f40b58b1e256a008c0b50022242c07d834912ad118635e87768693154c2a7896500bf019c16087570f060cb4197877f04c22d1c2ae88c114d22094146818d030e017c3ed86df0db61d141a440fb81f6255a118c305187103ee2a989650eae1e0c196832f0aba03ea008c90b0462255c4b285970a2a15742ec8397002102d605a84611216255c231c7570f060cb419789650eae2d1c02f88c9111a32d2230c90b046308c44ab428784c20c145a442318a2a08c44b2806705821d5c1308b4711822094143828c84630cb42cb859912ca017e03382c104c22d1c2ae88c114d22094146818700bd02d648580b5021b255c4b287570f060cb4197855d021a03ee65588c9111a08c205ac95701f614544b2801185861d5c05a801081f72fac2308593021a240407d899a821b0b0c39e8a19168103ee2498069060a0cac2c580a109ba13d400c84630926028427180fb056e09dc13c8089018e053c08680d30a7216461ad800c88c3222c23089650abb0b0c68244618b2611844ac4463857e1df42cb85990b161d5c66c896488c30cb42cb85990b160e5c3ef87b7101205542ee846311e2124c0508cd509b90f9e1848763041e0b9a1cbc32f065a279a002c00512490d3603b812284231e0c196832f0eca1d842ea8cb5061210544fa412f883a11d2002c9691216001415f8743103a001204ac55118690016485800512b900de3088aca800b00dc170800511c202541bc82110e7a26a41bc812f069a127c1cb88f907ce00a63c188e3151200a21cbc379072e234446f8ac1169626421cbc379093e00a204ac0950f9623745cd854112b502de3eb8847016d02561a68397065a0cbc130830717aa0c0c1458187012a15042c78b9b11a2236c42088df111a11845cd88db111a234446f8103996a175c3ef8103194102566308843012a23e21cbc3970a82232c5cd446180c601741e44447891612fa1e4c58f196a17544f387b70f6a1024243851a8733046c06843979352230c3e187c51a210d361308307069a0de44c085511736234441888df05ce1e043c18aa9046a166467d43798a82163c5cd836b95ea1e0a1a6c36b12ad0d1e00e885c84ab230c5cd4037806e25a20e4c1770e7102de05b89e7073206bc2638631068e0de20d7c4610732) (q (ReplayFast.packedGroup 6 0xa7c0238bfe9aa70d7c1dd4d5186be0f026a7c0f105f93536061808a8cf7146c33d877e8ba317442324d4b8a1613fc0454d4986b20e4a6a3c0f10a6d35161ac83909a870d64685426b8f7609aa684c48f1a1135061b3863c96070d9c58187609a7f18445624d3d84de1ce269dc6a70e3934e603f84bc90a30f8442883e297bb0ae45ee82b69a6f00240424d3584021a8a696c29f053604746964d3384de0a6c698c313062a0092697c2710c2e0a7c14d863f0c8204742168d2d84560092221c5930efe131c22183a09a570b6416d80149a53122c27484ba891310bc0908024890f121c2444d279a4615e46038ab11a4b0c643b940db8a46146c098810101b5348e3ba877106362ac2690c47309f217ba68fc1b70cb5347632d86590752346e0df800c9a33007445586b291d712344758b389a2f014c4674d158e6e0ad415c8147015522861f188a107bd021e02680869a2704740414729853e01345ff418f831e1ca20d7c343035d3446090811505f5342e21683909a0f1d542cd877e9a0b14040414d03883e1012680c11301e533fe302880699fb1b5c3304b578ae62d5a67dc21b040533de30c866099eb164c2ea4cdb8f3e1dc266cc18904c60a3266ac0a9056d331e30c86fb14a51ca640f830d0e5132e60a080aa99571c242fa4ca98736329e240858d098d328604682bc990302a415e4c618902318263ac6d9177d21ce046887298c3166c2644c518f4a1e5261dc7550b361e0a61cc4810b1a132261ac55116e5304e3d0874297d714c422d869c825b1bf42dd8798825704ac0968782956702842788ab297bb092c0e14b4b8ea21d8a5a4c74d0ec92d0618b82a0967f1e843ca48b58e9a22d257dc5470e9e1d92563c47b0a8e129a55ac30105f12aa62a88b9a888f13ac2234aa383fe0bfa437c1ff06720bfa3e5c20505f91f26033886f1689003e00787628e631b6c3ef463390361cc43e487cb095218cc1464a918c520a32541c48d098129c61b8885294df0d141f7483b88f629ba2cac59515450c463df883b062129be03387fc94db1f9c45f4a658eae0cbc61d4a638b4e1e5252cc30711a5294e0ff869e8c572a2431587608947128c1464a398dca2aea315ca6910f618ac2524a1f8296051417d4a198c02180c3d849ed8a0a1d024f2c0d1019a04ec0b049138e6a0a9432e42af855e198247cc37306da27ca47ac7e711a123ae22985368bb313942ec48dd8d821afc01248cb80fe0a72454c021003e1b52450c35d08960f02441c39d073e27a2431c31d063e009242ec7730ee20c7418f8a3890b71dcc3b8863f02422bea42cc47b1951214e23c806710de12a2428c3530781210e23985f890730be410e82fe85131cb41444837827e057a41ac335015520ae19b82f69053102c1ba42178c32085a40fc30d0d621d8a40ec60304c621ea406c2cf05691ff61838547051629b425347f78b7e1c043cc46818c36174e30e800c8b3b06e416981dc84ab0174132828a81831cd463a40bb870e006a05cc59d0dbd024e05c89650586024c196832f0176151c12a40bb85861d5c67a40b9812602cc05d80c1017213e434040c18b9e25944ab84fd09f20304478455d8dca196a060c2c1060e1d5c655855d118222fc544882511be2e6c3b1828714761a9c20d818516a219d43ab897519721fdc36f40bb81260cac059881d12ca255c338895f101a23c42e987fd071602ec29d857517362b3446b8645104e061451d40bb8716343c2618737018202ec15b480d8ce2257c4ab80ad002a1ff42e94681922620a44bc40b98172262a0e3c4df08ae2b52049c0b3101a259c3ab82610d020c0440f8a3d0a1213bc28288f112b2255403381c708f2208c41587e70f9217ec254836706e2024c4af481f906a28f2340c261103e28f428484ef0a0a23c44ac89550582019c23c883712be063434048378f5a298a41ac4fb12ad20c61c6863c905319cc4df481f8f562cdc4ab480d8166259440689670ce2257c17086c7103e0484190822716a219ac4b0481f8d8e2d5a406c80d12cd20561a9838e901b19c4532895e901711ec28e4809808e020a3fec47314a51fee3d58774841b05a410681ec82d705ac0c847f78162167465c47d98f92206a3e3c48d0abe12f2342c35b08a20ee2340c37114e1189e3688a908bb3122c25e45d1803a219223fc5230a36036406a854513e50f263088aba86f313b44f6430b8aae0c2c3b2423590ee21ac63480af16d502ce0598924830f12ec0b8c355083e0e42099c47b0949040e06982ea816700144b4402b8716006e24584e709750016002895c802305c405940059216176418380110eae0984002810306f2255c2a88b9b11a220c446f82e90f062aa43c0813304c2234441882e7046a0ba446b882700561f644f38819100a006c23f8ccd01ba061c67e4103860e1d5c130832f065a255c2a88b9b11ae234446d886b104e237c44681c711e232d41cb8cf70206162c2c785931a02256a0e3c2c1115d003e4f2828a800b17640088005001e162c2c78593038d0c0e245848d1925071e4ad8959091a13a46748a6b146e23c431380a7058214ec2b58b9b0106235c25f882706a622b451d800d12be061430b8a32801f003c47880638a0600a616a8746801f127c3ab82c1001e0de4014400f8eae09841608063060e0cbc196800f12b615041e48b9a816f) (ReplayFast.packedGroup 6 0xcfc762c09d05751ff6033893d0ffa259a761c3b500193a160548e849d833abc2df80329d7f32046f98e850d023af6759800c99030cfc6404ebb85a200640644eb9876e3ade1998eb5866a00ca4eec61113b93ace1da86609d63295405386809d5f029c24b84e29d5b1bbc755c6f100653aa63908719044a0972753c80f0fad3a962e080a9067e00b460a86571d06138c24b800c9d4709b41658c16948b06fc30e80330e022912750c26d059639da74fc1c11d3b08e42714e9b8dea36da74cc01507c13a5e13682cb1b813a565ff8085003e069a749ca89184d3a4632d8e8f838236b2746c44b0771302e12e8c0a9d1713f42b884bc9d13066c14f4e8783820cf415a4e858e021c0c0194e83991a12542714e81866e1e6273fc6eb1cfb096438e47318dba1cc273dcbf51b6e1e4a73cc07b053939de0dc82b88a43151c2904e758a6614c407483fb004939ce39986a511022a92738c2d505a60052535c4e914d5311618c8c449cdf13fc736c2d30e8d39ae165826d1a5920de2fc88370bdd25163ad8759128939a668a81b10019399659b8e611cc9399e27f8bd09ccb1dcc3b8857b10c5398e3ba87711cc31b344314cc38cb6330c32e4e5f8292052c60a41fd83fa00ca72ec737032e0c741504e598e061e4a63fce59063a0c7c63f4e598e6e0a8472c84b10c4e1dda72dc3330065396639b80810541395e0cc863e9cab0c6c18c80249ca71dd43b8831b0c4d39461f489f498ff1ccc012862718fd393e3ce8e4d166e0c646044e4d8f3a348a725c3371b421e6415e82d1119d349e3d58d26914717fc5aa86a911452abe0ca8aae9c931ccc380879908ae1982723c48b12b1391637486eb0065297628a88b314b9390e0398d829233246448b866b137524663318671123139064e08671123d38fe10a831094db11e4536873c9c7b1bbc71dc3ad0cbd38e64d58c3b13ad38de3768aff0cb20eb455c4b8385a22e0a71ac6b70d4138ce2b58567004938c639b848f09220a7c0c9800c9c3b0b3403f8e1c9c5f0bfc08980f49c5b0b4464a4e2b84520a82714c5bd0065389e399842d085e1302712c1a115d21904711c42d1a5938863d68a809c3f296c61d4e1d91960a7c70dc2271c3304841934e17845608a41514e158aa22f3a709c3dd07b6142c00a4cab8e0e32aa6d9c2b90cba36cc32d4e1188aa383e249853914be14c46e1c1151b85383619c82f704921e62625c14b189515c62b885750049382e2b385369c13380c703c49b1c0b12640064e039c06275c3a789ac9c071d2c3aa89aa9c031a8c34e8249040537fe34e86a10c42091c1014dfd823e0a726fdc6c71832216a6fcc38b1a1e18f432088bb085e37de114802481f71cd4399814901f537d6228835b08090ffe00583ff040937ce05382bc98fb065463e4df1877237be00480aa9bdb1c0c3cc4dc38282370a6f5c5f30e2217c26f4c5471795379e07482fc9bcb0eac26d4de38db224d26f0c33f17c933d62d88a1a814b029400645d1828e01621b9c5510b26281c23c874b11ca238c474886b10ee2a244468b7316d6131c5e5876519ea0dcc083839f0d6217426bbc7210e36117c3538d770ba9377e42881d583aa0052097c449025d025e04b800c9bbb02cc4914ddb843209726ecc4f31a85375e0d981dc9bab13bc26d4dd38382196a6e8c87b11c61e225c9c74d17262f3a6e7c22705ed373646f88410f061dfc28d823b08821b8a6e5c421080d372623c88f50ec1371e29c8531022a03ca6e2c01f0b11370e02780f2812b02544c1854713410c9619285390a62045421585889b8306d415a4dbf82c2058c08b8013019936f608e83289b770b4c17f817b038536e619e86ff0f2536de37980329b6b0f7c1f08425072536ce0a38a2a9b63004c0ef4d8f849a00ca45bc0a909b911fe3ae847e90971cac425409384fe024a3fec47b0ff9001613f80048b0709e445b457f8afe00842c1447f88f611fa049c1c501251ff613087fc87cf1d441f340058ef60012664c753199120ee130883a86171d4418548318d9220c20c5c48b031533963ac8ce4990f1ccc6434d6d8ea2363a68fc6f11a3d02e63aa80b898f7187463d4d358c4234d267bc6f719ed20a61a28828905709d44154011841e0042552c2451549350e2288d6c8c6f18dc6a14cfb82ea33ea6d7c3df08960f8a6d6cb13006532e60278cb89b5701cc02c4da985aa1b0a6d3c00703362ffa6d2c27b0e71368e5348b729b4309d419b82b49b3f132c5258ac09b3b09b405082cd0571366e00380829b3309b45ff8d55000e2f726cbc55111862f2a52cc75114b1003e3a88307001d36561958ab49b2701fc16b829e9b230b2c14d4d8f860e1d8a6c6c5031b170b743a34d8984fa1ce26c3c2dd0e8536160ba81a69b07140425e4d8180fe13026bfc2010d3d297e2498a5e9afb06c415a4d7b800e02220bbc2b902ee06aa6bcc009010535de5c78bca9aeb140c3a34d738b2611e42a884c718662f2a406c26d101935c60b981a6984309d46104d6f83c2077c0b981aa9adb0d6c1dd4d6b8902166c5a14d69800e03ca6b3c7831acb04d42644d638ab61d921b7c55906de1292315c62b06ed35860bd82fe9abf126439c4cf9866e0ada222c44519f1167e41e88df0b3d283e24d8a0e9abb066c1504d5b91ca238c4358a89160612926acc4030a61355e1ab87389aab))))) (q (q (q (ReplayFast.packedGroup 6 0x159c218500781662522772d007188a3b92804c8630eed401e17c82f701d2401a447c61f111d401e0fc80249ac70c3c6b14d8584363612802c139021f043c0af50038abe3482800c0a7074e0032735ce6b1e2a36427ffc07915053ff67fe81a3140a11827fec2270d7a184c0cd886307f638027fdc02f0b522f82473c8a711cd276e28089da9ff3026400649db891a276a7fbc1150a713f9e24680811fcd3fd6183826105cd1a5e34b82fc9fe738cc4754ff19c662ce27a5c4071a8d3c9e07483289e133c9c5074efb8b76286a63ac8df1e123bec63a8f4a9fdf09ec17f82511fdb03bc0194d4f84fa353a7f5cad1034628127f4caf70f013f9e71984c09fab09bc0788fd5141d2ace55988f09fcb1264299853101d20fdc0124fe381e2283c41c82f90a7238cc7a081211fc310842c44a538dd6294a7a0c5611e81373e6e781a49fbf350c2714fdd88021ba434e4fdb9d5e3f327ecc8391c653f5e1fe80329b8b008c6e24fd58a7210846988fd3954e0bf412382049fa33c844b44fcf844e0ca27e6c6150c2e00327e5c499006603bc29c4fc9843a1a8a512c31914493eae7d589b29ec334047b04fc785be0ada7bac2591ee93f164bb8989138a26647e1c47916851c7e226845b0e3d2fae24c805f17d63ddc0194fc1837609425dec7a117e914be39a852f17793efe08e80589f6709ec7d94fbd81de0bfa7ddc61917893ee622b845b0cc13ede13d861d1e263ed60de80329f67080417f4fb192be3ebe35489629f5b0e347964fab8aa226227d4c0ef0b5214d2789cf1300653e1e7c380aa98cf00c46334fa7891a3d8c25e4fa583820ad27d1cf7b17b93e862468f631dba2f647cfc02f1e1d2c2613682cf16121ce40bc88909f3b3de44c34f9b9efa26727bccf791391298e3d18a629f3323843b24f9791c23e4a7cacf930ea224f27c9c7651f233cdc49e40bd856a02f415e4f8f88ae0eea7c6c49b1efd3e2e027800c9f1325444a3855112813e1e0a48f869deb3bd44ea4f87828214d255bcab7131d3a2e03e8e8a97d710045f54f85928e164c4a14d9184da36427c1c95712ce257461a89589eff00cc7bf800c9f030bac174823303d93d9e3a88f669eff1cdc0dd82bc9efb264c2a8897e9ef7011c0064f798aa226c27bbc69d04921a8a7bac1b504a13dce0ce8f3c9ee31bfc0f9869e9edf03b40064f6d8f323da42984f6b84e23bca7b4c45517b13d9e18382ea83fb18840fe869e83ef038c07681f700493af615e82b51d7a00325adc96912b225747888b5a9ecb137c39c80a70c4200327b1c5311eb614da0fbc1f700193d8678782a09ebf26744e48b4312f53d7639b82bd056a0b3468b4f5b828a3c3a5b8c8df16e13d660e082bc9eaf05c41c8842b0a613d564608f5395123d444b34b258abe2c927a8c95f179e258a7a7c7d114d51f2e19982750f953d360fc86a29e9726642c989b29e67052c7994f498e723d1e13e827b0019333e66789949e8b00cc72284010d41314e2dd86fd18a53cb61378f2c9e87051c0194f35893200242018f349e8315940124f3f823e04841504f3d85962c2279dc2cd16113ce60a38143001a09e402c4f37860e249279acf2f0a713cce017814317b214e2798c2b10e713cbe08a814301e53cb669882a09e57050c006849b0a653ca65078f1f0a613c9e01984531a8f126c6a34b8d84e62e32792c41f06aa0e3a791c26d1aaa0ae2790c96318ea258278fc3550019378e6f189329e3b0d4c1dc4f1b939e1b644e44f0991be20f43c187270ea625dc78489c49e33238c3c14f179e2e1d5c3a9894c9e2f254c3ad89d09e1f01247874c7398e625443ad89ce9e2b0084011832689a313441dc4f1383f6060a782c33b00653be677c8f049e2323843ab89509e0b3c144eb4f0f822203ca56dc26115b53c3606680cf022e0222785c94308f22502784cb4313313bb677689849e0f16ec29a4f058e961d4c4e74f03937a1b644dd4f01917e237c3c1875312c53bfe16c829a9dfb275c4ce8593136d3bbe77789949df726c42c9899697bf2f7c4de860513753bde77b899e9df31d2c3a689d09def26e461a898e9deb266c2c989b49de7187439c4ef18362060a777c593135d3bb62a889ae9dd718746d24ee98ec2255c773c55112b93b9618d80249dc70f5c770c425071d31de01283fb18ed379e137869f0d72311c6988de69dbf051c0a082fe9ab312646ac4b4184de2d0276ec48d11d62f6429b403f8982016c01f4dd78326375a58ac47316293b6e37b87989db31cd414f4ed78c220654518444789d6111c03f84bd08563024431819d0545111e03f8446878b184432d40d581aa0f1276ac3af0cbd3afe76186589ccb1e747324ebd81320b7a645c6111bf129e60a2827505fe312c10e82048f1716fc53c878f0f16322c2e085bf1d06070475f873504ee3af275fc1c1057a3afc26c8c7a9d0709e401981c11be529e652285bf0b821bb45f28792948b3a0c5228a789d073abc741833d067e08e2741ceaf04f21e6432b8df2948b29143cc8ded1d0a30547618e830019291619e833f0f1a291411c800d0c363b2415986609da70bfc12282bc94271bd45094de589ce3792766c1b50579020e25f88bb0105179e2f38ecc9da30ea44f74ecf85a23b1a766c5e309753b0675785c11d813b2e13b81b119013b2601983b11d0538ee3808e3a9d8f) (ReplayFast.packedGroup 6 0x2f6c58ac96112aa29c6336890a8a3f184c35a863d0c7e3c9428f49098f5a27b21dfc96712c2031458a83bf1bfa332c167826d0e8e143c4ab895d12b215444708f370e66185430b8a7112121d946ef800c9213154447088d7121221ac8478c3516d63c54089836700b642740124f3788f215444708d5b211225a26fec6130d6a18f431f8f250346066c7004ddf860201c414e4cff8c261ad431e863f1e4a067c0ca8e0099972c545e887a119952fee0cd8a30978f3c94592cf7719f61a8a58ac3bf12fa0efc167826d210e2b5e5f48a719bfa14ca4bec50b05b61d1a1dfc93d077e1d24062490991ae234446f9089156e33fc4e8474992ae25744708551121225f430986b50e5618f41b38748921315444be860512c51d265e38f92877f1e843ca8a290de62fea062c3bf147e24241df8a7113822724062866512f503163d685050e9203146ef4a71877e1e8c3c8893f9df641aa484c3bf0f5a2b5c1df8f370f5a0b4c5388949121219cc4f6893e94e3257c1df87ad0e823cdc1df8505059e0b544ab82bf14e22492062c7ad08e62c542f780c507c60f841a98b249bbf1eb423985f70bde046c7a0815f005e00b46ef87230e421aec3824f37877e1eb43a14a7184c23cdc4ac88f114e225526fec5391b8a108470c8dfd0b110efe1df8d8b8f421e5477d8bfb1451327e24984f30066050c0a38fdf0a710efe856895d12ce362c1df89570e8e154427984f7193d362e4b08967077e255c2a8895f0bfa25f449e43bf92c20efc8308d8aa14f19944aa4be9810a0a7414f8f1517d141863a384f7092641826c5c967077e1d1c6c5908720c309b42998739010a3b6414e8b09033a4182843c26d0936126468a909317fd362e285909112d10216024811101090efe4b083bf12b90f0627b8d8a877f0f041df84f709e614ec8438c9f92be327c4925087877e13dc27990af0e7e371470c9086a11f097c3978a15942a0a72843c26d053a047c04280091d5e029c2c183bb1482092c0178340877f42bc1df83c1a15a1d1a1dfc73f077e24f4287853b12ae0f044af85fd12fb25a4788892504c242c44b343c19b8a3864136829d0536047c0428589000e0024023842b084e069c5208813039e092c1ee8341005e0f021dfc50b211e142c29d895712fa097c3978261077e24ac498893b210e249a1dfc50b1b8a386429d829d0536016c05f811f00e2129c520858910ce21ac0b9842b107a235c00690a7209212641df4c9f92ae259c4708f9311ae21ac4aa8c9f11e142c67c988d7100e281e23c895892fb255c4be8a0721222702503c9572122267477e8a0712f542be3a190ad859e0b4c846497d93ae270c55b897d11c217f41b887d8a1232554848895ea11f254c8478948a15710bc2138722a15319b448b50a79dfa3d7a852cb8b0012126c83b8538a147044c08c8be10a6a11242fa50a1814e2f723ecc7d90949427e3d38ae7140a398a730ce610ee9419e83389028b8f185c2e3509d83463b6470b8642877f223c83783bea13712342af84fb0975369e1388da6a1333dec448509786e225f284ac22104460a82429c2c110a52be62848af8a12705cc0064aed87362bb2848c95712b21544843508f9286250449f89471f12421a846c0b312794216249908509b9422e1678c0104da2c2439c8bdd0c3e3dea844c9630db22d6a843c593140d421626d8d431b85420e4cf86d9133142064bb86d912f941fe78189c2a0fb262436c898ea0f71b442b687709b8714c46e185389b9315446e450798da606643214b8592ae24945c288f0a0ef11542034a9f953e1dda83ac1a11e7941ce19e8798a0e30cfc3cc506f805e00241fe80f30a712fa61138be898af1bf462b506d82ba17c2708c4591c212d860278b610a721084299488188022202835cbfb0f2941a609e8147019d419e4c6899d168a24e2832c79d2049418e19d800d16d3126c5b44fdd8c263f72830c113064d417e21085389feb1d447fa4e1d84da387259ccb391506050c787505d940a1b3c692505b84fa3f627fbc40120b23fdc4f84e35848e38d4292843ca0831e748205059988e3f7282bc6f50f25415628884bea0a71d6c813505186561e5a456c2c3115939ee19b8e7a9fb3149c7ec504f9506224414f81971c65413619e8a12a0972304544896720933d447768fab12ae38544ae5047867228040065045927a2d2e79b8b4aa0870cf45d150418dce1e425f5c61f08062faa7f3c01f1fcd223e24c888ea07f026c006503d80fa360a81dcf63150540e62b68e550ee532fe3ab8cb7197d40de078800c996f1d5c65b50358a0212ea819c72f094d360e2468d829cd3124c24c849b1cd140c61008182822f045c08c829c97af2f5c3b84d398a0234e27f1c6b91fc540be19a82fea05b311c0fe4fe18a72047c7f0502b84f60bf2814c24705f1409e13087e6a04b15a459b843d0ee22ac45eb811320473b7454150218c1e2a0a648cc470dd632426c4cb811b1130963a98c24a03f1d5c49e501d928e09844974d7d84ee35f280dc1b5006540662aa86af1795405e189819d04de0a6a358c6b1061230c280ac19d1b21404e40f87d283fb18847ee80330dd607f2808c1190be93f8e1fd8d348ba309f47f185d10065403e077900d90723fc2500c62104f628025b4c27d1fc5219600e87b710ca279c2328b68a0171ae41fd8471070e)) (q (ReplayFast.packedGroup 6 0x13244358877124a25743f8890b0cda255415389670aa22d1482e47f192ba1fc41e18fc30b2625a45e887a11b0e143a3f8c92512aa36a44ae84790c4a23c45a28a990aa2259c67789690b26338c0d787f104c609d41698e6919922b844b1505d9b5223c23f8cb451532023c3f8504781323f323f8c54f0fe140e63d08af09fbf16f419d87949f132f141698e6899df1e6c677907b1ca9154e2de879482a7154c0a985d696df09d45b74f0b9702104a71ad0390ee121be71a827d01e221ba771c4031f9538d637f81ff1dc6187c665c4030d490dce39d84c906e616563d3905d1a450dce4b389591c6a25a44ab895f0e761324170895d12c215443a58f0b06e62b042ca81351996222a79bc27d189620e46de80589b7709d415b8dbb05793c2e23c874b15d60dcc5608bcd04760cc2782c2b7057a0b4c0e14e618f061dfc19586d71401357e30f8d5e9c6b1cec2648b4b977a1e8477d8e291695174601680ef0a6614e42108c5b1b8a162417e811f0ba234ec203800b040934ee201820100192d2e3d08bbd16073c143ca4ae799fe24924a1c7510eae275a491c55114d22a245818c34899313244b248218f3a2b9c5028e6113ed150e30985428993258426488210bfa17ec0628b4b18ce300c492895f059e09b44068d2f1c4a070a264c961018a20842648923059e250c4a089471e16427c4a88f89208e319c4a988e11806204c0468ce310ea29a45448f3710f5132641084c912ad332e43b8ce2973b29a4544887b173a423a264c0c51696132484f90868993319c601858b124a204c0a48033089a116c4b38813101a09b416789590992255433287472112143c69780bf0386068479d44c988f202343a3850b0992355443a81731512070c58681cb1a752d2e82380c4961b1d447738760940f070c0d08d5490873a5c84548218e92259240dce3514251d267ef87491036258413f85fd0c0a20844af8ccb12c520862d285a90c0a208442186b512c5210e5038032904317f44af481b92c224f47ef87490b4e162c58687a90ac61dd413f877104560c8408c82610d6e3c5c4ab884312b211e440d88211f862552421c50510852c367ef87490b5216942c5895712b211e4130827f12ce1d4440d87e7104223447e18b4b00661a9c4aa8a078f5a11cc58647499fbe281c4b0893d208e17f413f8749054e1e9c5ed9006a11327044e19091135d1d2613f895f0e92259a425c72b0e4a09fc2a88f930f86235c43588771096131a5f8c72117e21c6a835c33d20af1e8482b4a07927a281c835827f12ce421e05990798f4e2f6a835cfdf140e16f42dd8967209a00ca830c7a117b50a9e3d382a70e81281e503893ca08f16ec2de87a117de00ca503c957140e23d44ae503d89060e745bf4c558a0e11cc62a500180d2154c2534ff780d2129a7efc0c512c91f5636e87d49fbb124c8434f99800e3e623e8c5b90fa13f4e2e7800494f3052c53c444785ae111a290c47b0a4137ce13c8df29f431eac5738c071cc537363aa8dcc8ba303c42e84b5b8ef62d6a049c77b01252bae1cf8aea9f3309e48504f8d84de3f4a53cc02d14f13dde2dd8ff69ecf12e47d04f2b82963caa79ac4991f193c4e13d8f129daf002c76b48a38e9a228a53fc75514fd3aee75d80ca888f122c22345218e9e1482707c5b71c1d003e130800e8fbb07043ee4f118ad640f2648c01f19213b8e37f90469d1309847b34e439e6a356256dc75115b5382e2488e4296cf18745b34ddd8916379263ec61718f936ae2488daa9bb312347054239838208e263cc62118f1345e30b907889a3115c2684a6f84e23a221ffc03107fd102e2058a6e906318444184d038ef63c42652c4d51a2d2e6e1aa8d02891308ac24448f584c215443a888f517352f4e35e8ca4978f164c6124b198d6a3f7256bc0391f012a063cc82b70dea1bcc0b6487180ce1f923e4c6130d7a18f45e3863e8edb13746ec84e2877f1db4627886283ab13cc26e900109b503161df80c50f4e427c0ea843d0ac62f6c84641d5818a427c3d381d50ac62d8c3b88c0521462ac20eac0c50f4e1d0415381d509262a0456b8870854f1e9c67786c7054e1dc430a8a05044e088c3228ee30e4507561df80c50f4e1d0c15f8af117b6427c0ea853b0ada15bc5028ab10ee60c04111871b089e1c14852802d049e093405582bd04be02cc4a0894312461f244774ad78ada15bc5028ab10ee624fe11183938e46113c23a41d58f4e1dc4438877515621b3424c81130e861d041c9853517c2143c58c8451089207541ee43bf818a2f4c3cd893e854f41ec363885a818b0efc51f8ad7059e0a9c0628ccb1eee1e846ee4f77818a0a9c66583bf0a2a1d045b08c9f92ce3e644ab4b618f221e5477d86f5193d0a9e56b83bf0926031427984dd09b60eac1d38dc316c2184c153873896c32d845ec84071f9a3dda6eec96715ae145416989691bba00147cc894095af0efc3a384f71fbe124c1368ad69fbf0efc0628b870a2a255c6098ccb12ce3e664b0895d12d231cc2a88f9711b2234446d88a711be223465a87c512c6166430286d9124a24f446f8bbf20a60cb423e89e703d3215c66681e9081d3dde211863c9e6f423c1808f989bfb06846c84b59890a2d62697c19b1a5d377e215863c99ff1eb454e4ccb99fe147a014c5090051043e2fa810f0a690efe1df87ad1212) (ReplayFast.packedGroup 6 0x37547108d430a721eb42778c2106da354c802846d0bed2eee13d8fef05ee0bfc1118f26821f05bc484810e959f0fdc218474984fa2b3a087c16f0e76043c3a44b1d963a2eec4b94c878b4a16a40194bbba15226ea57ac74b0f062bd46184b9399720bfa087c10f15f32e4c4b04ae784ba086411182f6944f1eb45ed451f845206aa214cf411fc910760058cd6821f05bc69387ad15f22f6c54e87410e86147c08785a50b52177c0198333144e321c2148bbb0839289e6528f34885309d45e28c870c2a03c42148d46821f05bc3d68bdb15f2349c5138ae7006211b47548455021e15842b28f41159a1c8c110864514660d641c74ae782de349c51387ad15f2396c5b48c8701563cd23a4c74915cd34ee30981f911ba1a8a214c407107210a24ffcb6313fe18f2665c74b1fd1327e7a08e74990f0dcc5e28c5f8c2a00325b1c641045218f25b0cb4b01de2da47d9800c969700b40178ee2944f03bc0168275066a36ec17f883916d20be404e8f411fca3e1c0068d3b02f63fec406842980420ca20afc7a90ac62d8c71a831b1caa10a451385f50bde3ea4284815e82df05bc12385b70f422d843a04a41866e1e524ccc61517511fe6033828e8edb41f44c3441d84fa03c4019805905c604746a642a784b206d40ef4247848e05bc15380c50b7216d41678a4109a61d1a123c2a70a2a091c64f82a720f24232123c16f054e031484685b90b6a0b4c123874686e7185c6d242e3a0520bf2153c16f054e13cc3a38595092609d461082cf1ce20b8c1b989991b120eac1d3800d1d6e060417b8b4b18b613642988325080e107464d437384ea124c30a861706e50b8e13a816f09260b8c6af837383aa00343fc87d0854f0a9c0b783730ed91ba63918719048609721b9c49304de1ce41b982cf1f3236640bc800d0c2a2c246c280850dd11db60b78c2102de124c4b089550cca257c30a8617001a317c07880a70eda14e262fc5b90b6a09d401987f900190a9e0b782a709e639b25ffc9631c2a257a171c27b05c50a9e4b082a71727429c4af42a782de0a9c5c94bcd959a18f25c9c49304ea0b4c610896d0c2a185c00680f1014e160c02c83351d6e3c242da8fe095e70b6c5794a4194822ae4409424789a6406c15c82bb0e6a09dc13c8341048e093c665800c9703081417d4b778a72372c2994b4b990e2c2e0bf82bc93330f7c1ac8db492db09d41998dc0906b1ddc2188e548ff303c42498373014e0ccc02c82f9023a022a370c22b06510dee0508b0a86e709d43fc82d5192a16d475b436d89ee124c3fc80a1184216d46a984de85df317c6c2416f8e7613245a5816f1326265c4bf873b09920dcc137899f05de266484186050ea60db47cd899d0dc2265470a86a91726236446886650b16229c46f896d0d161e040f1832b16d20bfc07782cf10261b0c055436da13e0dca0b7c6e106f605bc4c389850cce243a0b7c73b09922d2c1b9909f05de3be423c837b0dc22f7c39d84c904de0b841678835059e379c0b7826b8cce24520b7cde71df22f7c13f8e0502de15446e4876111ae21ac61a8b6b06da016c01d889102ce09aa1bdc95708f20dcc16c909f0dc20bbc5ef8bdb0f423be41bd88359362272c4e48f9d173a21d44718ce316ee2b021bdc3730dc20bbc84f82d917b61e846f3873b099209bc5e6866512e21b0c7c48b8117fe064c0ce800d1c520dec1af847107ba073c406883514812f3639d84c905c20dcc37082ef213e0b645ed87a11c0a3be423c8bdf04fe05bc2a88b9d11c625a46b9864d179905be77c847913ae3bf44e78f1b19922f1c47288e310ee1f8467184c70d1601041ce816f04d538166f38faf12cd379e77c847917be26bc4e189c120fe15447028bcc90870cdc6be46e985320bf2177c73b09920dcc177826f0c4208047ea8de70dd200cc07782fd1fc634c2177c3730dc23efc399908b1f7e0dcc370861f0e661cec264800d05de0ccc42142ef9fd6391416c861f04de00cc78484011e8a3bfc76c84891ef61a8417788129e8b3fac01980f10e66100429c844d1c8a0b6430f826f1e8a353c14e86951ef61c740e58a409e8b3fac01980f1080214e42268f091c8a12247a2871d05de072c4064feb866a028c4094fd58dd607fc6f34fbf8e7613241b9826f0826357c0064f8d8b7a418a6d4c6c918311b861b986e11b5139a600f81a3146538a6698802501d23e32702cb9d11c536a639d84c904de0b3c697874719c21ccc30a8da90a1e313c0d081a30c7200545ee8cb91f9a3e347ea8d3118e211c41ee4c4f9a661b246274da9859e34bc670861504de36a40d0904717b936a61678d2f1e76361e038800c99c32f142098e048dc31cec264837304de1b82529c2d91c491fc61378d311a660a740d1807b00491b8630982cf0826357c697800c8ba3184c35e8feb0c7d0dce4ac896106e61cec26487f10dae0a9c37085d113722ef43d08a291df638a22e8c6d70db233844d986b5163218fc529869d0d3e00cc10d80ef1a7631dc24d827d0ba2312c0a48fbe8dc31cec26483730fe20a9c4ab8967124a2d2c36b847912d2164c370874b0db2258c30986b51632150c529869d0d3e248c019836710ea049469d8c35098e00d4433864f1106098c3f347f186e61cec26487f111ca25741538967179a2d2c4b445538aa600ca677c83904091fc64ab83730e76))) (q (q (ReplayFast.packedGroup 6 0xd6c6384f37882e10442ea4f35939e254482989389e5f273c2ff89c09e4f17544db4f1b87520d9277fc5fb0e713bf601083871a0b123425d8d05150507de6ac85310a660fec0718c4703ed3bce24690210a653bbe303903c9d5f05c41c886a1084a3aba771c86f00653b6e35082190e393abe11e871c9d2b0b3415b40bd990e02f44b24e859cae38ca741c6f31d01395e19b8e569ceb096c0ce81e096eb117c5ba40bd817a397e4b08e5b8cd2255272bc2751d0220e437a86f31fd9388600c80c69c3b24946e5c83315b624f26e4c6171cad346e31380250eee089c31f4cf79f9a27fa63dc95f18a3198c4b0497592be198c337897497cb096c0f082290e39288e13d803303f6288c17b468d85ae389205ec0bd0dda308c19f80bd0d1a1bb4611848d17ca2fce2db8031076e3abc6a74bc181da2dda5cace8509c51a3605e85b717e51416392868c817b141430c80bd091a2e5476d8e431eee0ee467b833f15712e5628286f70c32282c5ca8c7a8a0b12342828c510c222f0439c4c518a0a02f42468d1b0abe14c40b88b3918a1346e282848d1b92346c7ab86ed119937263768e1d0ad214ec6438505017a12343cc8dcb1c4239646e4833d1a9e00ca72cc9651ea6325c5394e21891a14146e58e351c41372e0178dca9c6b1e6419e81b90066114432f4e218a0a1e6405e8c87091a370c29c8f2f02863c3c02a8e7705a2415270ec505017a123429881711672385637687989b93387403c90548e072ce43cc45058b7a16ec3768033172a0ee428244638e0606dc32d8dc90cbd07c619c905b001902f624680bd03e205c423185bb0b7a17a478e86ed1a9a23346a2800d01e237620f8c611070a0dcc0f8873888c7118c7ab8171044a3f2a05ec0bd17e5089630d822497e7118c740833704ea1c04807803283e309f400640bd990e12342dd85bd0b4e1bb45f980330f1e07c454184bb0a2209d40e080bc945719bc338890c83e338cc2b3852703e2095c23a8a2b05f538161d483da98f716ec2de8c7a9bcf06dc32f4bf397e600ca6eac26f1e5a0c4c10d82fc9b971e640a18b770a720d6c4664dc98c360ee26dac6ed1451369619e8f589b330cf472c4d8984ee3bca6a7cdc71fae37040064c878f42321a695c5bb0b7a1e3c01981b505760ad413c88ce9a370d4c7ab4cef8a722e2c6e34ce180e612fa64fc171193e1a82447c88f1ffe003264fc1710c6e1a92643cefb20d6154e5fc855298f70ee46a64c7783720b4c6d98c1694c73a54448479b818a057c63b802f0b7a0cec0778fdf1db6298c3cd8b8104f60be417f8db517c12e06077833b0b7a00b40178f8d0bc61264137853317c237145c04c7782be1e845de8efb00652e560e0861b0cb52da6005803307721c0c63d4a958e0600341d488cc8b2b045c0b04463867237b2112c701076619620afc0c502be118c30d861d0c320894077814b11cd08961128595018a118c30c861d0c361cd40af8a950b6a1a0401983331d052a562e58c67001a115c226845b01e23c2432f85e31b8a06e412e87cb1457122438e4225818a118c30d815f0b4616941128c8707721bc4282c1c10cbd10be62c8c5b1e950896062815f08c610bc11285a50c32187430d87350a0a1d043a387a9001a00cc0788d4705c6211420383e31a563162473c02d001a09f42f145e9966200ca2f2c74b172a1dfa231c15f018a1bec2318b311cbe00ca231c0c502be1bec2ca8e071a7a17a43728ba518ee03a423185a90bc9118e4168463006517a6062815f14f21bec41685e9001a00cc21487488bd31bec00480330bd21bc42ef87ad085e1c8237dc45708b619622f4c5cb1d8635322f2c14b0bca0034201805f18b62a522f2c14902963cda2f1ccef05fd118e37d81ff0d4a1d2423145df848608fc32d442f8bca17a43a04429848a092432d42258bbe178c3a0415f818a10bc11287ad0e86186430e861b0e66057c473868082bf1eb40af8031001a1bbc2368b691d520aa41558b6e844b10bc06284290f5a1bbc2368c210e421c641128f410bea17bc29a8509200910a621780c50f5a10a4670800b166200cc0778b7709261d0428283b916c910a63d686e5042e2e9464f8429092628aa5d2c1f90d761a7a515c7410a0a0ee2217c0c50b2a10bc399861d0c321a040788a0f11ce14e46e2803107e628aa473c0f111ce283a217c0c5174a36942174be198b62f8462cc02118b12e960628e07085e1bbc61086590a720ecc81b442f885e031419a882c9457162410281211a9d07d60fa82fc91cf417c5d243d587aa076a416cd4d157228ac32d45918ea61a244738bbe885f16545b480c50d0210bc377896d0cb20ecc68d442f8b2a0314217827b1662362401986e501de20e417c82ff02f61644010812117c116464068328885f16545b480c5105a003424c85911b920d6c7e585390de203a432d8589047e10bc213871c8b2314c429980ef0b223532416cb691b32311c00680e91c0e20b26e4c5951b8a031432e8659001a1bc46c78499040a03bc69e8c5b05f5370622a845116cd36d60bd880c9b4b06fc4b64d9996c2331c0194d898cb606f40bd8fbd006536161698c5c9ae726144ca89c31dde1d126a6c65d1b1e1962610c45508a219624b6c65b08b21972277c16f00650db6840897482df0b4c4b6410f88a20f6a062c16f021e168c06285a30926) (ReplayFast.packedGroup 6 0xc8c0f8848d03fa0d347ac41fd990e02f402a85bd03520df40f9900b0dce1234623802503fa32147b8800d097a1cd4023834883e7382c788902d001907c6805871304ae07f4012800d1e22058c1a641a980aa06a471985251922282a0d4c5bd0b7600cc0d48db900a906a62de85bb00661e3c8328111064616f405e805520161b9c0f883d9188e00940fe81f31ee208b43098f7503510d36073834c87b30154088848d09823d8c03b84031eb107c6246871304ae07f45f58025001a01dc26041118b7a16ec7718054821f00245e040558222015405e848d03e238cc087838b06fa12e472b826d175238ac84a83d90dda3da437986231b86378458543d9817a123483987990e3a3ccc2358032821f07c4719856b0222043c5668364821f0f6405e811113b607c47198055091a2ea408786ed0dea1bcc019833f0f2a1c3429688b71aa114b61ed83dd096a3dcc00a410f84da02f48398799067e00cc0878f0b00f238ec5dd82a9209d043e2b5848d20de11ac4ed8e331b8e03cc0068a35021e065c1ee84b51e7a00521ecc1f11c66015472b41f18222015405e848d0a6214cc0f8838b17b200bc1ec8f670a5a2e2c78f8d0104da2ea40bc82a08a5b3d9c2468533017a34e42988bd91bca32e42288f6907162d9c7508e3b1eda09b4154889087b3123402a85310d1e07c62468111017a34e402a85330a623ffc7f3801b197207c437686f50de63fb459c8cf704da2ea415e836302fe188a0f8c05503e21c0a088c0bd02220df41c58055190e12345b183d90dda3da437a86f31b8600cc0de8bc11e66003443481b105790f6605e81110716321c8328055091a2e3c29d83d920e61e647998ce087b304445c784b30ad62d8c7b380bd06fa0e2c02a8c87091a1e647998161067a2de401983cf07b2004c434845d037a14b471d8d4f056636aa5c7c11116c6419405e838b190e015424685310a662f640698b8f1eda0cac4b3896519d20f5446089611b96317a674cbbb19be38744604b8f817a04445b18f671b052d8e0888055091a07c47b48e850a6107c602a8e80822307c402a80bd091a04442b58e33171e2b346e48b630c8a1854110800d17821bcc235871c97832f040194b8f971e044429d805520ca321c67487990dda369245bc4e7116d36964b28d139eaa0f52674c1110a762e3c0f88c8720ca02f419f8ce180663d544b28cdf17760f564b083d518bf198c4984bbb837238ea5c7c1111c6615ac05e848d171e2b346e48b6319c2317a5c7c0bd0a0207c402a8c8719d22e3c019833f0f321e54376870d1f0e06f25c7c46b07c60f6c00983ad03792e360a187c3946a14e21eac663168e23f2087c46b021d07c602a81ef8dea41ca0dec91912c904467a58055817a04442dd85bd006606f437a884500aa07bc1c38edd1a8e3e9c073802504ae2e346424055822216ec2de8033037a01540f7ce3304ae02f41c586f5067a3c2c0e0865f04a20f2c10f871c80ab16ec2de8111006602f40de8edd009e01546438e0b069106f608881ef037a09cc7ff80791c6638ac1b241bd990e04440f785bb0b7a00cc37a8009000e162c83281bd0a7615ac71981f1159a095c63986450e3a067c22f83d519be23044648a89111a3e4c79341bd817a1bd40048007091a06f454180771ec62b342038645004611c473e81a483df16ec2de811100661bd405e848d03de09cc7ff80791c6612fc71582571e1607045c78a5687ab26d449b894f0f86274a0f7c5bb0b7a044401981ef1c66095c00380090dea02f4643848d19c23c2c13c833d06923a1c0e08a571ef60b7c12884bf18560f521a4c33d06912e3e1e8871c83df04442dd85bd00662a0c023804b1b4a3c2a0dec00920ca03c46a3827d06720be462c84068223282c05e81bd06fa044437a800d03de02f41be800d0b6e123469c8bba837b06f45054365834619120dec1111fce02f40de8fcd159a2b2a0dec111017a276c2db88cf190e16ec2c59065091a0d9429d8525037a09b45d4833d056e3d146a882bf002a0f7422f8d130e7a26d44e985d5171e3d42689c8c111922a244468f511e4d0d960888a83017a276c2db88cf091a0d947b18ba903760d8c0064365867209bc15b82bd052a091417b4111941602f4088837d0dea00341b281ef9c66095c0f7833d1f810d9608880bd06fa00342db83651777233c0ddc33d037609dc15e4365822202f41be800d108a14047d386f50b76419419c81fb03762eea088ca0b0b7602f424681111f9a37e43208da916c614047198a830c1e344c29b8407001606942dd8e33091a2a0c3078537080e002c1b282090dea0cf47ba43658c1e2b0a088c48d017a04442928c870b6e38cc4b281bd04ae1bd448c833d1a0a06d47ba88cf185607bc10f8f4503b6003438e873507a60d92682c2d100260a9a0dec68103790d267a28fc6837b3c6c57f81bd0019044637a85bb017a321c24684bb1a0a3bf45418501003e344c0888537080e002c1b1835b158608241a489650dea0cf47ba8918971b08ac1148b8c9f0f004c42848958b7616f401986ff017a123430c8a09112a012c25e83cd0cb13d66182800c9c5712247154ce18a0233827a9c02f0802371a7a5c82901793d1619e8ecc9de718445b14a3588a20d6c5bb4829891a40d4779468f9ed23a02282c5050d1d102e4148a350815288e6988a229e83)) (q (ReplayFast.packedGroup 6 0x34522dbc4010dfa01547a989f10a7237140738c471bfd10be20086fd005e1a947bb905919f6126c79f842e8a5b100430c8a2d11022a9432d452781ba05a41754437817a07bc0888bf9174510be7b08f0687b3044405e9040873f04440f780bd073e0cdc0968b6100650e7e08881ef017a0cdc13a812d188a3b940198a0507f603bc29a436583f21a8213ec0dd05d50446088896484131bb4740411192b210bc1ec80bd086e09f402a839f03de11e40888365005e149c4b086630cd6257c4858055041206846e28e191b2101c603890748a4f11e44b0895d12c624f4492860511e90d9639e82bf18e631ec1b2826d1a5e2fe40198339056a281c15b436592c23b9c7c988d112c618140fb411184fa11e421783d9086e0e7c46081110a4e3b9c02a8a89209209b45348c7303de02f45b58b730eca1d844ae86f300b60d9c18086a712461e6483a8365053a1ccc7e682ab1b8a016412e80e70e3a11a42c4452780aa2a248248c7303de02f44ae89230e66185430b8b77001a03b401943658a4e1ccc7e685330a62039c1f98acd06ca0092293cba90c82066c703420984da0b2c71290750e66082221bc95904fa0e7c1ec842f1dce1bb463984371a7e0f140df8e0716fa3e4c5458cde886f07bc37680bd0f320cfc019822510d2015482488d710d62aac5b5873d00b60afc21b8cdf08c638dc292ca2b12bd118e30e8890886f08944348799067e2b1473b87331c6a370a217c39f12cd0f6602a839f03de02f4740833704ea1bb43798033170203bc1ec82ff17c20c540ba817b030228cc6d082cb1231108e0d0864487b303bc19d82f8873f07bc05e834d944228745fc421b8436081219cc26d06710d264ee81b91a7e3b3c5174339813a3a5213cc98313d626ba0f7c0bd03dd094635a86131a810826787853283b728cc0cf802482531d6c2ff8b7e817b02f450540f18aa2230445f88c9155629a441e888d020a2dac3a28c690baa175c21b8128817b01542db80bd10de08bc2c582510992076c13e895d12b224f44b3896108f203c43318279124a212c47a40f1927a259c3a8895d0aa2256446088bf11922aac1048a69107a2234082839f01e22daa13ec05512ad09e6331873d0cd60afc13c41db83b602f2128c0bd0dfe18646e941db8dfe1e7440d40f198d204a42eb40bd8b76015437a80bd018a415c3d0824b04821d0432f8bf107a22c8a05ec5b712b2076c2db805501e213242c5904d017a255c128873d057e2584331866b04f3257c4858259034206d40ec425198e6230445f88c91556082441e888d12c231a44b1839f14d211e4117860510f6257412885510bae04145b58129825202bc5d542518082097c046822f12a2099c19e8883056e02441668902817b015482681db0b6e03c426480bd0dea255c23c811119be1cf415f8d051a562fb2088c8c1117e2a244b081111366253449a8aa9139d044663986051e6a04440fec5511f2507de49e9053124904464979053128d03c64b285b712b202f42db81db0dea044407881fd03ed08b6331895e83fb03c42de85bb1f9a36a47348a231c51044605e85b70b7a044466f873d057e39ec6828d2a822301542c58957017a0f0c11788c1117e2324534883d111a1d14634895d0222154461a85d50bae3cdc21b846502521b12088c11112cd02f602a85b703b602f40fe41f3936219a44b840bd92ca16dc4ac822d03e609bc19c82e100aa208413f85b703b616ec2c58975017a1cf415f8d2f04a21d2417b82ff1f9a0034698852719761b241c18ace84a309146d040bd88f2230445f88c9155629a4544883d111a3f1405e8f5f0aa230d43a6810516921d8479b8e3e845b01540ed898b043f307c4c341f38b6e076c02a81f303fb397c26441f392ca16dc2dd895903fa16dc37a821f03e6337a10fc5bb043e094402a81110b1616dc0ed8957118222fc41e8fc5045a02f2128c1fd1f9908b62db858b08f23d7c3a68922843f25940ed85b70dea3c2c0fbc91903e709d40da8e4a82230ce40888e4c83b71bd40f980550b6e162c0ed81f716622a54139895712ca07047438a57057e0e5439e8209917e20f43a2895881e31bd419c80f10e922a9c11e8d3108e21c7424484231a8d07de2dd85b708c607dc4df88ed122d07de51589790ce624720f8c98b131226144c6874d16a5076e2dd81f716622a5400481fd03b6070419e82791d79076e59886f504b206dc6f3820903b60f4c19e8f7503e21c72104c6f5185606ac12882290f1e1c6a0fec00900aa0ce4078827d142610bc17141f780aa16dc2de85bb16d2381c23181f712ae0cf450989651cb2337c7cd88c1117e11e454490491e5e3cd20fbc33904ea07045e2861b1d7907ce3088dd283e3087c1044111940a149c51240bd9362260c4b88fc31325015605e80550b4e1e94801405580aa1b9c088907100aa02f40f881f30dce38cc2b58c47006611ac2008eda83e7123402a89f103e2044437381f7006507c6088904300a904462de85bb006601540f8848d022202f4643805520161b9c60081f307160df400680791172225425e83d703fa039c29b86931cfe06f20fecc47004a095c64241f3891a300443785b7017a13047ff888f1ec62a547a0411180aa282c08881f19c661494648411180aa04446dc41a98e2608f434f41118b7a02f402a81a906fa07cc0b190650222) (q (ReplayFast.packedGroup 6 0x1d2c22888d111be2b04195826d1026305c35d445185b6013c177815312fa3d4410b839512aa257c4ab874506e208d66d1887482a733fc4ae82db009e304c5a782ef12ce09fc478895f12d2255c3a584510bae054c11a88d711ca2f2c3b282110d5e38fa24cce3d0065114644388df11122a24136874b0eca2b04180832b0536305c406881302e6011a177c88f1aea221400b874709d21d0c5a78c1319fe0b6c1368ea318ee06e473b82a70b3a0cac39986190c36077c0468cb9028e0bbc77c870f06820bf432f8301072a13443e18c93093211444b48d9f12b111464dc8993134226cc2288c3a911f0b6c442888192be02fe485867312a9013e16d82cf04da02fc02788930d022b8c1678b4f19fe256c4ae886f8a82259a427cc8313ad1f764c9899d0a822642027c2cf017e35d4442801715a613a45a78c1304da14ec67f82db1d4631dc0dc8e77054e39d46eb832b028e1864340808d009e0d041028ead1df23c2417e865f19260c041ca849918da11443c18c8288a32394471887715122d542284499933a38e452584ca817f0b3c5a78c1304da2b4c29d8cff05b61bf43ee84f712fa126405f8c771cee213c027868089331ccc24c8e07037e330a05fc6fd0f3609b41678ad3161202fc15c881310de07040a1834090df1bf43cd826d059e14ec15c88130382300c29947dd99fe0b3c5a786fd0f36304c1368ad30a760b6c5f48fdd109e220443784d30b721f7415c488199fe14ec167826d169e1bf43cd8be91fba14ca023c891008e298a437c26d059e319c601880d102606fc84c8009119d213e73b85330a6e134c229868e9097085c1da861918022ec40064279930609e4252481b8b262b0452587448ecf2adc02a852c8b2b0ee474680310b2914b63b3852d12fd1e3e63589d68f0b268c4d586a9134d1d6e4bd8371138116563778ea885b70b6c1678d2e85b7184416d8009153a1eb42ca8ad3059e09b463b875b17660f1468e83b506a60ecc0e0850f003218f401987c115991d6e54e87ad05b61c1c3ad47678a5a30722caca9d05b618447348831070a123c012863d1176020439f84c109122f2224dc9670a8e255a16dca9d0f1e1844006827314a639a43d387ad0e7222e4026805309362b34012863d071209cc56982cf0a1e0a7416d8feb064d126e3d687a70c22003445c82730e72126c37e878f0f42324c704805308ee16545d986d710260cac4b4878512ce356c4ab45958f5a1e9c308800d117209cc39c849b0f1e015c029804d14a61d9c40d865705b6212c5a642db85b625f42ca8e20909715fc308816302460a4c3a38e8f0a1d1d9e1ca87ad0f4e184400688b904e61ce424d86fd0f1e1e846498e0900a6013423b802f07722b4c1678813079a0a74195842f06021a9c4b4878311ca238c43b8a89098e1d9c4ce48218062097240dc65b12da3aaa3c7c611001a125c5d8475b8c2218f437886ef15d239a41bf8383006600640128ad3059e09b408b878f0eb620fc054814b10251e3e04e878e8f8302740ab878f80f6031a3adcc6506fe143a3a6c5ad0bdd003e007893c8e9320e46de82f88273046409c816083eb09ec0fa41c789d2122c0e38a368107122c25f8083008e002451b8f8f09bd1c460508f0c8e07068c01246ff897e0f8c399848b09221c3468e88a08dfb02544d589b70a7a263237bca190c161aca362c81d04c61acc306887a8d7702fc4068b3b11211a4e61084068d1f05242a945cb8f82213c23c8c69098e2ebc00183a08b8b04a44e845bb875216de1bf83dc899300943138c18885b11c426486ef085a1c722d3c9970cc626522a9c5c500aa172a296c47b08f22642264c3ad08ce0f72228c9a3135e30e44ca4437832606c40ee442f8c2218f21ecc3f30c7a00c412183d90e310fce31e844f0e460f661eb8cba87ab09bc14e8d33010237da1d8cb370e0e1dda1cfc7ab1a410c964c7909713850b1e35d88b10e35072e0d1863e80ab072c77d81cb00aa154a151c90b058e23c202ac0550b4e072c0f7c33d0f29072e3d28054817b0f4432f4055817a362c02a411190d23b441d48e1280ab01544b240f39d4a3202076c0ef16ed01560888493017a03b41cf83d91c22308c079805514be3f6c798412d8d961c7202ac0bd1c22124c01781ef00aa0eac22883b10896371c29885391b8621a46e28b2b01ce2b3438e864504ba07440e582b881e70f6405e811101da3844611839f092616dc2178055005e07bc192843714be383c76080a105560fcc224812d07ba005407985330a76371470c85890daa047c38e81d30546344a079c0151e1e340407988a90e3a074c151904b07a910de7088c23092616dc217802f08a233ba217c02f09262fca1ecc0ed017a3a0a1cfc0ed017a2872076c1ef017a00cc076833f174504b602a8513210903b605e81ef0222124c019812d18461e541cf87070152297c26e842f07b20e9c1e68b7710d219140769093057910be08880bd03de124c01980a914be0e7c4ba83a716ee03b40068ecb12310f666a98ad50c790e7e05e811103de00cc70a812d8926051c0a187c314bd044602a8111073e04b426486f70a5a10da096c39f022201540f780bd07b210dc37e8401025a1e4472188690a5a16dc399849b1ce6315c21786a70e261c4462983bd0b761cf44608a8912ce16f64ab8b0d127916ee15f8c971b62) (ReplayFast.packedGroup 6 0x1e9c3a1857715e20a943a0811f0236302450281d1165a1b341eb850f02220b665f786ed17722c5c019814b0f250446287852d048e06b464985c3200e0b642e983a907a20f343908b231d5a194c32b8207029a04440c1c1830147028c00645d3922617ac32c865f119a1ccc2e982ad00b117ae3848ead1c2605346a482ad0cb90b6619582a9017a1b5c38482d90b8b0e547098d490cb90b6616c89530b8a267a16cc2d91ba102f605e872087af07441eb457784ea0be419a82fd0f960aa475681810cb50f5e279888085b31c945268cce854b1e9c54e4247928a25343ae89a6821f0b6414e40fb81f61e9c3b8877302421d0c3a083d7004a088c39185eb072613fc1e88b0b00aa091c32e82a50e722d9470340fb8f4e1dc43b981210e661d041eb802510c6088c391871b089e17ac1c984ff1a960f445858055048e085c75686f10d0203ec08743d78f4e048401185770af6109c3748a2516da0c820e8c7a70d8e0f5c3a187710ee6048411180250856109c32281d10dd1216e42d877087af1b1c3d387230e821dc43b985eb215604841c9802507ae089c32243d987e60f6431f4b0d870a190a1ccc07b0731212e005861717f5026604c8fcd10960032585c77119a21dca1ecc3d91613088412e4af384ba1c72139c27104e60032567cacf063a0c7c3138af2959f1e7c5674ae380f62b8a579cc0719b52b8e166829c85df0bbc3bb4acf8ee61dd43698c0680eb01d40064ac98da6072a55fcb330dd12ade1e58ee08b6716c42d94aaf88b6154a554c703053516ce2d9803295470ee47468abe952f115c0a480328a3f06e460b8e77028e36cc75686810c3a197c05380990a3e3a3400b8be50356077228fc1b90cbe38f40198259054e07641e9851f0e392a561688ec494c7002c30e8cc292db18e4260441d92da19746618f1d08390e9e1d389de94c328bc5bd4a5f827a04ec15e4a5784de0bf2529c663139528de3998a358d3e11543514a2f892e12540064a2d86662a8a515c02f00620d024f7c9ef1ced28963cd90790afd288e2b580c480ef01dc0064a0f9ab2283c006480d84da0b3c5ee802d028e070c4064a0b8c222c84711863e940f080481549f18f4a33d2248c491091e00343998aae87b70ea41be83da93d7186c1da84db0b56137c1b884da93b704ec2f842298c7e18f40d1838d0049069e11481a693471bec6a647298e6e1ca24cbc4e309ba0ebc28949918c2238924c4c4c30982122c288498181c614da4bec1b90abb18642ae49798b7e17041d78de7006525c61668c9492df13e4687492392c2245e335890a8cf722fc46f88c110f219ea481c7a50b5a1e5a476cc3b14963182467c85d0c6e2ea245cc2cb202e302456848b78eae1d74455c03b12d10d0e3da8ccd068612a2452c33d067e2eec019489b802624840508b83027e36fa3d4cbdb1a7e184463b82750e0e1ea244ac59b11491f66719903a8f531cdc39a8ba9124a21a413b8bdb127a1d5c12f863f0c7a067c1b38353070a0d5470089dd12ae03144b1896112b61b64302847b197e1f642c7849b0f522572449c77f04761e0a42dc42b10b515e63ba857910d9223e4ac890b096309fc4af8957031a11e454b8b8482c730242588e5c81f303e40b181229097355c31e484999860d7432e478f8d5a0c3461847858ab21d6e3558bca8def3cdc25246c589f22c4235dc0230349035e29e847b01ad1ace630859b17851abe2b984bc8d531b1c4fb467394c22f1a315c4830c1621ea290c4ed075e1382266c26d1c4911463ad81331355054e5f881531d510dc626c81491a990da637d8b291a99011e16c8046864b00541f1431193ba0ed40dc861112da34fc6f9800d04ee305463e8b2685df10ac1508f3f09721602083ce47097901ae24481210c3e190c21583551f92009201dc05512b500765448a690e9e11ec57d8761094a085408384190fa61efc00e87ef109222ac188803b00d60a1417786f710f500ee001803b0c550c46534847b094a10643a7887906e20da435982ef00d600ec01c887b0cfa1482177ca69094a106467986c50f6109e627d87c684a70b3c023415388ea008c12e404f803e1612023ccff1826054c4ae8047016a25a2023cc1312d22d3c4b38b4f04f2340c1888451009e0bbc16d874715e613cc00b89571ea2235c468889b10d6237c4af895512c60dc412985ff0d52016c31a8673008e061448586d71db20a7c6eb832488a3124c42540478f0209b41958813182e203459d8046864b09cc75f4311982633fc0a9895d12b2164c4b4427982a60bbc5a78c130e8e013c67f82db04de1e6c64984c509e6114418889b704f2260a188ce03062213343b088d7113621ac357858f163e0c9409946af930225bc4d189a704a60dc42ff805b0c6a061414f44cd93ae163c4d543118f1e163c3c2415385de255c67f815312b909e667f82db135e0bbc3a3804f0f3611444d089b308f62f3c564827882a7304c4b4804f169e259c13f874b02a6219c534886b11be222446b8211820a17545e58765082a0854108831088a3085c30c84cd1a79054e0a9895905b6013c3a38b4f05de259c3a584f30d5e12ac228805b11c62a243b28301053a09c41398f511d86085a357c95f06e22552228caf30956016c3c1832b04da204c60b880d0b062cec5314153969e259c609896905b633fc3a3815312ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18642094089828e022246ecc01001922ce2818d78913b05cc0d2489b89f628f20e3c0a7038d21ce61288e510ee227426588730ca1223e26690751a5e1f6630a800c8f3f15042c68b97195106b63cf81ac848f1f6412348898372039415e488184e60a821bbc377185e1192436cc7f033601e2290c5af013e14822adc55b00cb01943f2482d8e7a230454485590e1610645e548238b16136467e877e8ffb166409585d6803b29a400e8ac68fb3015478b47cd85a213d444d47cb8b661e5239dc61b0c3a3dea375c4e71bf102d605180b500b11abe27e84bd1a1201ca33dc4f11241192603c87388b8f1d4c33d44cf8dd63aba24bc8691ec90e7e39d8092848709cc84c41a9848606a21bdc27706f50d3605588e68647381c794429f84da2b8a0eac49513d505862b9839e81f328bc0ea40f584ea28b2075c26d12e10396768886880f3123c324400d80f2003206fc0e5001902d606f800c815703ac00640a7814e0032037c06f001901ce039800c8097012c006405780ae0032028c05100190136026800c80930124006405380a6003201ac0350019002600480f4800f001c07a4089800e02aa043c49b12b501c6136808712e202846ce833f067a3b246468e9f0b8e070c038800c810f1ccc39b848b092e28bc24a834d05720adc0dd90931bc23234043872914620eac27a84e0810f28bc39b834d057205ec15b8de1010e03e419f8497066e06c40df848b08ee02d404489f102c20a7c06380cb09ea006214fc96312ca0b044b0873d0c0a07dc45f40f991ba28da043c737069a0adc19f849700aa0cdc15c8a2f037632346f084952126122c399829f053628c435783ab09c213d404380f9143a15fa14fc737069a0ae451781bb191a0adc6f08337092e1254849811d053e287419140b5970e02d21a6ca2f092e1cdc02a80a9069a0cdc6d0817b1c5e05f21a6c4cf145e122c0508da701520284652834d1d361e621a6c48b067a23c449282c500aa0d3425844cf899e1d1c4b241d9832a07623d9c07d0aea2c023aec75d0827104c7ac45838b0635f400640e781ce00323d3c94311c225423c4cc971f22234a3aec48d08060e143ec472f88f21f3439e47258e961e0c29d8af68e433d1c570471188f2167a385c47915fa1cf237ac37f1c091b4e01986f91b591abe2768b068d031cd415c817f17b903c645f80f111be224a332c07f1e75195e32b83191406244232bc7750afa21b204dc09b0d0117160a5882c8b3b123471984bb097a3b741c389d88aef01fc4f243c19362334c4dc42dd89d2299a0d5cd8d1cda13fc00b84e90cc9057e756865e808f011c16e86c3008e0b74062805502be15dc1e081ab158a0d042e243c1806206dc32d865f0c360f041dc4577808e031402a815f0de23ab40d5c2dd00aa06e42bb809d152a27bc6018b8c808f0314023865709260b4c5c38d89002e16740d58b348caf011c0628657002e199616981b90b3a2cd453181ab844206aa32bc0bd008e01540af890912be259c82488d112c617fc4ab85eb92b211e40fb45d380aa25a22e2c735182d011e02380c48b8306e432f4321823a089c14c83208b7f18545e244f389e6015405e8ef889ef258c3a9896889e702f41f2cc6f09e6273a16cce5318121b4c69240b5816a28bc39b82d505b20dec00c42d989ee122c24b82d50e2102d651f82d90916021c51784930e6e11dc399895d12ae02f44b48967016a02f449286fd12b6131c05e857f0dfa380c4338a6910d6210444488d70a3614742eb850b1dd21d941f280d3029e1a9c1808d3502460bf45ff8175146515de39b873318ed0b0647889250582242a16cc2d90f4237842df8a1a8a1722cc7c944f38eb226aa263c9570f6623c2258c95711e224943fe895a85b3125c24a8b3f0b8216fc6528f7e854b37841db8b66840f016c83a41fd8b1e30920e8c1b3149106364b388e112ae07f44ae40fb87d6394206bcb370ae62f5c35740bd83a21e9c07d86b7017a348c73190790e861d0415f85770b8a13cc4f6850b01ae1dec78b9007098e24944858959127a098425840d7a0f21e9c05e8e630e8603ec3a085c50a1627b42798577057e348c36786b703a2081c02a8bef048e097416c8bdf054a23c44ae89251216255c49e895b04c2063406b42079e2e24ec4e189d112a617fc10341ad953606b45f78bf8898f131c2ff80051299171683c81d1110115de3d387410e860afc83c80fb017a1dd41808e631a461adc0e8902509d2257c4ad895912c617fc2408925121624f40c6905310462f5202cc059001914b67568b0f006506b650985b3144102f607d86cf0f4e02f438581ad0f2609045ed825c835b1e9c5ed81ad03a203ec35b86cf165a02f4558825304ba090411e8d112119131e6788930817b1e9c3a182d301790f5e01985530dea28a2152c9311292081e130888e817b02f40d6c1d10307257c4b08667121504463328960817b0a943d387410e8603ec55881150d9e074435b8b2d091215dc05e84f314ee02fc80340bd82221cbc12f80fb0d6e1b3c5028489156204543d387430aee091c57882a503a206b43a0811f0236302459686cd0a1e0b6464985c307ae02f42e983a907a21c845918ead0cae194c1038183029902f6287832b055202f436b87090f12239443b89590b8a131a1ebc95304c224ea088c0fb0d6e1b3c2448ab1022a) (ReplayFast.packedGroup 6 0x2094183828f0eca042420d8bd504aa00d4419827f04fa26fc4e18d19041e0f9c64b897d05d626ec01c86090c0e1eec3de88050fde2064008848795f601b213eca890ea20c1c3b281091ada106c4198261103e20743df87db100a1fbc40c8a4d1f02151c13e418d8e661cdc03c8195031a3bc213eca890ea2358c18387651ada20cc13084a100c221ec06e8131090d0046196832f002209f2243cff515b62d24008428795121d4418387650a9a35b420d883304c20a1c243420d841a3fd2243c16b10f509562438a890ea20c1c3b28d6d08361a9c08187a500aa20cc130895b10f617ec267825512c61a7c0f185c520a20b9a2e2c261060e1d4408187a5151235b42438765083601544ad887b04aa258c6dc85b284ab1d4430686ad04a9133e37386ed12c622d44b0448795121d4418387650a76040c3d2805510661d7c130808712b6120428c895905d216b42728a7d06561d342f9890308da04ec53a43d78c2627e212ac83319ca19fc12a42878a32121c0b48e88820701545448751060e1d7c08189a110de1d9212ac0d505d5040e544830705c229744ae4035806a040c5448d6d1f6220cc12a86a70ea20c1c3b2853b050d05ae1098ea702d50a1e28487a11cce2bbc37387930656052c7fa81e30d42327c2298d2907ad095612a8b3e806b00d44b441038206095601a85d283db1bec2e24103820600d454483070ebe07b44d6884f15f613ec4c741ed8a121e84830874315e20afc4ae88251476061456e826102062a243a883070ebe09fc170890b10de258c25888f10ed21aac274828704aa25643158d0c831b078c0bd8bb505cd040e01a8bd112d100d60c6889b12ba06344198a890ea20c1c3af8261188235b43b286a7083614ec01a862503da0614109864515ba1f6c4088005038a0644437816902063b720f6c03515121d4418387650a760b8452e818d104a09845ea828f00b607b44ad82bf150e221413f848d150612f41c28503058225644aa88690f52164c4b08203873621ca0f6c035031a0c1c54482e114ba256c4b18543070a1234457403592be2a2418382e114ba256c5448d6d1f621d4418387650a761a9c0c6882504c20b842468beb006a0a3c02d84c117c612f427f839102e2133c7ab802100462ca46ec805f08b635a41018c9e806b2a246b686a70ea20c1c3b2853b17d60634246881f0cf2106c62082e114ba20cc13081890fb61efc40c88051f020c1401a80dd004e0cbc0f68ff49693009c06e48af8c2633720c6c77b15121d7c13f82e1031a255c412830704c21eb43a18029057e22bc4784b3f92b6255c544830715f52a6e30c8a9a9677016c14781850c7e19143098f6682d718b40b54b3986fa35e425f4b3783420c046c84b35a06e0bf2599c869056d0c8e7038323108a14da142c28520652cc681f80588e4f29a45448d630e4e4002594c05f0aa614c2593c86d05de360258fc0810c4d2c5e30182670fcd213e701884f0eca275a4c0ce07024204744c0840300b105b67d2816d056d2c4603984be961f089c08e80248f4f380c3cd87a68e9333ec0188b9a88ab184c5e986bd164a18f45cd838906fe00c467d84548dff09d437f83e30c1e11ac3a480f51d692c2e1ca83de960f25b434f419983320092581cbc504ea235403c820108aa28dc58144558d3e1a8c22a8404960731644f4ceb705ed0246048808f13d12bf657e83c4960322947514235846a1d1257ec4ff19160e2c03c817316412bde3088ae893cb122c2748be313ca12fa571c733145e196432d83b71f6925e64bc8ba695af20f46304a9f8c3618740064a9d872a30da507c0a709bd21be437895a8a5f09d46af848d178a0c14507903701ea14dc47580331e5614ba54dc6e50d3d2a1639b84ba94ef183c3a448ab8b1a164c4554a4d80da000456b4a49873625524b6c4291bb61c72330c661057a1c045fc431d92da0bbe604831d05dd25b6436896d0c4e020418f84c10c760e14440496d949225b454f87d98c2e1f62524c86d098225b61c6900885df15f4604862703460bbc1508735161a09ca177cc09034615f431384b914910b6616c826f12da30242b4876b03460bbc1508a498c86345c3ec496d84de21b456886270da20204796896d0e7128f62c68c9d187128b62d98b02944b15343eb45098a122a1250dc05716b9284e1278f428f471e445f685b28a13142419e833f006616cc3d18a1a8a13284c28447979ba61e5a284c0bd0a1213ec3d180550e860afc16784b094271e8c5de87ca940b186413a8bc5198e01e469a82011b823adc0198edf1829280e30d80a693db1bcc58149eb8a8e00722bbc2d70aed0336009843708e6141c62a83e306a6361c7fc80cc93cb10ac6a248cb859a232a4f0c4e905aa0b3c04149df828a36ea4ecc07301991c8e239872293a3153461f49ab8f4a2fd42d98790934f2d9c05382b30c3619822d5c5ab0b5e00ca157c735055d268e7568bf687a706e471e80e5182e39dc0a380331d5a09041538de707a61c72227c71b089e1c124cfc7a11b321bb46da8a8f0e320cfc226803292e30b444a6409b92a6137c26d809f0136268a4a9c73313c228ba4a6c0a113de39dc1da8868928b16846b349439f62259a3cbc5b30f2d244e2358718922324440a0800692233e2c0a0800891cf36cc15a462f89e2277a251c62f0945238619583108827)) (q (ReplayFast.packedGroup 6 0x204619b906b1cf605244ef480f806200b42a9409782b6025c06443718c22331431f41e595762e9c52a86ef06e103ee0f381e501f520364838ea8811309dc04448059726204a401c869014e2f72400c00d101a37ba1efc38b07be0f8c2258d51114237e20a9c7a11452054c2268ea88f7f09bc100864887e31efc1f847ff8ffe0e144f047ff891627840aa81c68ff321a415e457d8af630243b7893e85d715f417547f580560a1c175c62705d5058e0b180788fdf00c43798af28fbf1f7c3fa404f8046013a3f6c1931e791fae13688ca8fb7003425e46a58c321a9237cc07f16fa0b3453780788d4b1be435241ef8aa607bc01947d180fe0b5c7188d388f8f186c78d416b8e6e05aa3dfc85713cd1ef603c848b046306fc11846ab8dd20e4c41084748cdb0e3435542db92aa2494485866d05b62582156c869055a01623ddc01f025a08845194793872a2eca321c3210c851da65828ead0ebb374c019475190d20ae23a6c50109850c8e81b83228e43185430b8d868c8309d432080328d7b06841658c4e8d571b2432240b1821602c2076c48d0fa21f0c535405f8d5603b42468b4b0806187c02f8e3303f23d341158a1e8d5703b400580ef0cff00b413a8641866a178a316c8c30c0f3ec43b040ed81de03b47f88f470ba70cd441c40ed81da3d1c246814b02923f642e9805e81db12347a3802f01da052c7ec805f080e008407782ff069a05ec625848d01de3b7426081490296181c14a82ba8c0f12340778edd097613040a4814b1b36030c15d45d381de0be441c83fb1f66260401245d186e61c841a645cf891a0e143908edc8b8b185430b8b348b1b381c81b85368ab326d44cd8ef50b1a01544d44557a07e13722a6c299052a0782293c92b125a35ac493451992ba22ac4ac44cf923a26fc33389c681130ae404482b4894315c42ec44878c36187405244839cf20092078c74b01e1115645280e50569106e7568e9086f30ebc4a9837881370ebc27a809a87f32fbc646437b85a20dea1f3c4e7016d0e7e1c28868860f068442e864485d723140cf8c0885d3185c30a8b1085cf2c8c1208a8e859309b40dc8ea305963a846d9873b05390b0e10081f9015603841fc8024851f19041a98a3085171564658428789ce0e2c24888ba84fb1ccc517825582e618fa118c7331091087617784c1071a0e14431888084271e944d58bf50de628b2107c4911a1d08363ec84c08397000453941c581be00920c8c2cb111d06360dc8ea31d4222946ce8aff14c6186c7fc418b8ea61e0a0b5cd93032601e20b4c86906fa2a12084c37d097500de5278afd0e0e00da080c6b5153503765e980dd15921af431e8b2508aa107c7928c09201103762e88ffc8127087460340878cc6270a036c6130395017630c8a38808b07e417e40398e0e0d4c6314027959a1b2c745401194a6270a000c25512d22a243a88027038a00446b18000804f01745448751060e1d94412827f1fa6325c0028039010d004602e8a890ea20c1c3b2853b1ada1a9c0088833104a098417081c50002155c08082310a9a0ba474482bf058a256c195816911e2255c4ae84fd03162564049810912bd00065448d6d0ea20c1c3b2841b0022084c41982610f7e05ac402887b008a0cbc03680270002149a022ca890ea20c1c3b2801110663fd456d81690a32009e0088a891ada084c3a883070eca106c3ed88190fae203c3df8805106609840c88b551f02011406e802702620832084cb3b0f8d024e109883315121d445aa862d1f0221ec40c848509061ef2043c2310ea209840088a89060e1d946b6841b02d621ec10985cf104a0a2c250806d016100e60088a891ada084c3a883070eca106c419882504c222b41cf82c315b60a2c1188d19010e128401c406d80222a246b682130ea20c1c3b2841b050e289201ec0c70196141c00c40398a3202c2008c82504c20c1c1478bd510662a243a88d6d0eca106c08480110c4a00f403687bf1a3220143f7805d058a21ec33f82e705d604c401c848701b9021e5448d6d006a20cc3a8826110f6024c33f8ff480db20941308307051e2a243a88765021235b45ea8255006a20cc10783e705d604c401c818d0a8e1fe406e8803105e021c03689d4810f20941308307051e2a243a88765021220cc6b6820f05d600e41f38131031a151c06e88010ff21ab401e86a717aa095413f8c9711e2127c3a8875f04fa25a40438963156625f41cb895915d6258213ec551093e0cac29d87510ebe26e437e89b317d625f41cb88691ef238b45758f7c831b20941308307051e1d444198a891ada083c17580d3007a0044353805b17aa0afc13f805d058a21ec64b85fb12ae063431f863d032a0e1443480591ff223c2036c0930591017601a8964807b00444128261060e0a3c54487510eca04246b68bd5006a20cc1708477094200f402e820b0d5a083c1f382eb0262146406e88030fda01b416289cd131626a4309875c80bb00f4250810908361efc3f7827c802320941308307051e2a243a8876502122f5401a8011094200f402e827d80da0b144b2405d95121d4418387651ada106c12a883304c21fac3f787ff0f7e207c10783e713860bac197851901b900464128261060e0a3c54487510eca04246b6841b17aa00d443d8011058a01744df8a19202500463a8826110f62a246b68fb10cf2) (ReplayFast.packedGroup 6 0x28413a892109c60ed475c8c95057a305406182ad015608e214fc2cd04da218c14f8aa88c731f6431c8fac841b1ccc177838d04191c8630b86110e423fe41668810892b12547c5482984de0b3419b829f1586244415b43759e6e0dd23b5c6151619195e32b876b15b207e460447fd918222fc54488df0faa1dfa11bc23706611f6e28081088e8714ec25d86fc876f0edc0af40078226001a19dc145067519ee3ce8a8e86df0dbc33d410980f204243a1471f88e61e94173460b80e6003416f450580f2042438f443f859a2a840428b40881b09d44f4806980d20bfa1ffc48510f50fbe23987188587251439889e70efe1e041198346838b07fc0fc82c300660fd41ff81c4868f1a2c282860b081a10fc1a383ee8fa3000478c47cd80f22a4c38f43998a020e643e844418a021102140c86b100e0a045b544b1834212c426647ad9cd21ba23cfc06905ed15165108a1d1bc1130e19b8544895b272c02a89a484f71cf445f874b0b3e20b44fa427784f640c201bc61104ee00dc07287388923183c58782fc8913162c6498e33105109de308838b091209b413b8cd68913184401b873887cb3ab41e243258852081201bc32509220e2c7798b210f3e22741e28c0d10fa123439b861115961a9c3d686c70dca00dc57f83e5095a130c2b88489016627a44a7878912a112b628082de864b12441c58ef316421e7c44e83c50c222b2c256838b159a1c2403e83248f5b1844473838b1de62c840dc81bf113a1ea603c8b7c8f4f0acc6d9479f871601e40cd8b208f371b9438e475b8292276a3a1c079097612f41c3807700491c7e03c87da8d8723244468351196a0cc2108c74b1116235c47282108d0709b450446098a02213a2e7c38d164d171638f8a1c8a8b1bcc557868f028a09d453c8d610579142e5dc86ed151e170422b8de08a130afc26682a2898f13b426344cb8c220404372896c898f0ebc5b281d5145e283a258c7211db1118e30b873510fa06942e2804e88bf0e2c27c8473041e0f8c0cf8014841f0e2c27c84730ae2083c19244418442341401943e987d2151428d439b8f9a0dbe1bd8a2e86a3232444688bf11be1ff2062c0630189054653b84bd02a212fa0f7c19f118905462158585022a2842060c5550eb500d64b0801d12ae0b0413f875f12aa0d4428184e9002e14644ac839b03de25a43a5815112b60dbc49e80b3006a21d447184cb0f062d6c3e2808d05a60cac36b82a71afa0adc434840301810dbe0f782c102a2256c4b4895512c200744ab835109d225641cd85190a5e09d44b1887305a629c20a8c1ef12d21d2c160801d12ae0d4427489590a32140c478895512c225742408ca90f3e2bb4575887510ee054401a88e511260cc20f7c01d12ae0d442748959058225544b0895d00aa1e844ad8ca910ea040c0f7893c86a339b458a42c191360362095c4fb0abe426c24685cf1a120dcc81b40d9803a255a014c61d0c36361c231401d803a33fc01440bf82b6027406740298052257c00e87ad17b6036405f4029803a28fc00e8029144e04ac160892512b6151c23d875f093e007428487a712d20d4447889590b362d14098886686a3127c3af82e1096104ae06c849f003a03143cd8611127a04ac7c8802906a2107460883671216249413088f110a625621a8ca3f003904ae513801c81b3242400ec0d9003a04ac3c5801d01b2291409542a5854a0edc51789a709c504ae06c801d12ba1544095805512b61d3c3b086a7133d04ae4ae85510a32236c44685d508be036400e87a120c20b9a06cc01d0f421d0c16782bf003a036424f80550ebe206425840d9a0720072023c2750f061dfc19586d71bc6280435a85430c262b8434f89e300ae07fc0298dba803b25a424f801d12b603143cd8253127a02cc3d48046803b25744b4875f093e1e9c2a8851508f6163c00e82e10256237c42087830efe224c532851b0a3a110406c82e513ce1f9c34183511b9a18243da412b92ba1d7c24f87a70aa2219c46887650a160c04136812a803b25744b4858f08f61d7c24f87a70aa224f4098827510ce23443b28301003a2494095c2cf142900764ae855112d223445e5875f093e1e9c3b28215110e219c2c7847b10b2131c62082d50d8625541b7801d0bae238c0958cbc8263237c42087830efe224c28d851d0262110419848ad80ce27aa42ec0bd12cd03fe471887911ca21ac2a484a701fe1472023c0c512fa011a297c2750a5e017c2468d5f144638cc7228305188e07e442e47df8e621f4a21cc4390fbd22ae31b87389143037c02c40398c2231dc56289dd007221a2408d07517b907be284881103dd054e28486ed1b6a203c0a9488f8f422a3a19dc02d0676178a24ac615092a34f21aac61506aa18f2138c2711ab922063648dde8f231cd43c8406982262442030c06100d227ca42ec6a1206e100442bc0f500651e4630a9037201907be3ca879106761bcc0f7484f87162b2c174c73305d1212639984bc8aef11c41f1446785a23fe415c439980260b5c1cc8576875b0eb423583e08443004c1688467004a36bc1be81df03623fe44ec41df83ba08840ef4467870e119c1f142e78dda0b9c75448198f420b84408881881f313fc13a88d50916017424b8305075603e405385c9005a0cd44ef482f891613a469488bb0b09208643e8dce903324f45de89ed0f21))) (q (q (ReplayFast.packedGroup 6 0x35da02fc10f059e011c05e896701f202dc16a80c509e609d4429848d0e7201544b4805f06560ccc01980ed01d2183c13c89e50a3205bc25e863b15061cfc1c886370046109437440ed817a259c279805512d203b4475853b0abe146409840f9816e043c023827510a6123439c812b0c221ffc07c86150c2e40dc2f1880f0f2103e60238055017a259c429812b04ea123439c8611018a02dc08782cf0ffe185430b903709e625a402f832b06660aac63a803300b2234447584b900ee14ec56687650c8a0c0423140b7821e39c416a82cf008e02f413a8853091a1ce427f859d003e2ce407c86170c2202dc81b8a7707be0ccc07640f9838e011c05e896700aa043c42982cf05aa13fc2ce801f0222366c13c84f304ea123439c88490a76181c46c88a7030205fc77581671f62082c06285fb12d2017c17082ff1fb20af417b8cb90602088c6ee80f91fde00cc36b822f0bca16642cb89e7102e07ac34589c5137a199c48d41c7808e02f44b38055021e214c16782d509fe167400f81111b3609e42798275091a1ce4424853b0c0e234446f8e7112d20cac75b82ab1912137428c87828223043c16782d510a613fc023848d0b3a007c59c8e7104ea017c81b883906660aac019805911d612e46d7410f90a622144298a8710a6011c13a848d0e720444062810f0c2e184430a86810e8e3dec0e384b30645071e023827510a6123439c86170c2a40dc06280bd0982159c2b58e331baa2b343228fcf08c5044627d8746821f011c05e89670a3213cc13a8853091a1ce402a896900be043c30e861b206e04441958333006623ac0b7c53b02630dac303411184ea3e942f1410f963a031602380bd12ce01544b4885300be09d473782d309de031419580630e8e2a1c00b84fb0a32043c73b8c7511a2044429d8e3312b2096c4b181e1179e067c0b789728223031419588531cde0b4c0238a870e8e13ec02a896904ea017c2778063002e043c73b8c75112e123439c8b6f02fe02f44b38519086617ec28a849f11d603a481b82f10c2a18ec7d88d91030a04c4088899502df26ec10189bc82630db44b989770b22102c31a410f856632e40ef8ff2818b05bc169804704ea214c246873900be36146be82b70bc640dc1af8f4f018a32e2023c819008d013e0bd806902f9011e023885c8093188413b4047808e0b044b4886712b6214c1708049009e13a473680f90b1e256c4b487551f623a4c471877f20fe258c4ad854112d22f3c46888df184a258207cc9af04d626c2041c2cf1109013e4ad85191f6225a43aa888311a2237c3bf813107810126023886705821d7c429827511aa043c1ea8b030c42012462c8083070e05c421281c70b860ef402782f705f207fc7c58f04809f0cd4199804e81070124429810f0ebe0f5458186210e6609d446a88670582149c07c8b1109760544041842708420cd419985c3077a013a07cc75f0582043c293804918b2214c1ea8b030c421ccc13a88d5008e219c27485030b860ef400b80f90982183c53b80f505fa0cd4019869b0d3211a207cc8530a0613a4011827511aa109c21084b501f2016417a82d30e7e1ba217ac27517ba0adc5ed8d6f05ea1c3c35040f99972028c07a804f9c8a1174019404990a6043c3af83d516061884399827511aa0b044b4886712b61d5407c851906ca149c45e80490a06005c02784c10b0a0454090805905f2023419588ed0f06222c4c9404f90a609d446a80771ef600945ee81f904b612440f0404990a622f413a88d505a61cfc1c986ab0446013c0fc82fd00921302293c853110a13fc16a8e710dfe1d021b2c853021e1d7c1ea8b030e6609d446a804705820e444428e6f09fe018c7388151066a0ccc722803308d60f8438e8df506ca097207cc85304ea235443382c10ebe03e40e3882e87ab011c429827511aa1d7c160896912b61d5435386b9188e220c46888df07aa03e4685882e87ab214c13a88d512d2146473087830c92037c195869505fd043e0238853059e221408785270d7234c41ea410f90a609d446a886705821ccc31088dd2116279408785c3077a34c43df80a309de39141fa846988d211723dfc27510260bc402c452790a609d439c87bf146e3adc2068812808f1d7c4298275008e1ad43098b030c92066c56e40478ebe0b0443388530a4e011c4ae45278716221427f8e7107be326c238882e808f25a44ad858f10ce214c293819105a62a1c023452790a6219c29384e915a6200601a89248a4f25a44ad858f10a6018c433875504ea149c1678d2f00f22f74046880119720a7418a8d31159a0e34260842711161dfc3c186d706561c74402823d0bc5222e472887718722562293c86712d2256c2c78047806a256c3aa8933008e292c293486790ce214c443c0370f7a21ce3088bc490cf256c4b482c110ce094c3af888311a20b84439851912ba04c63aa854112b212040984883984e2572439c85300c609d424584e902a2214c543833506660aa41db803290cf214c3538a051f61206619b888f1031214e05e884f81b2259a408c895187518ee005848f0c920d6425d88b309810ffe3ec821c82133024084421d898208741c6863b201104be35a861315961a740978718855b18846bf4239910609941ff40c384ea2f14504861d0c360d340538e9f057902ae05080ab145e305475c8b668157) (ReplayFast.packedGroup 6 0x18b44b3404f800e01540188337081a09247408213101d001e00e8275066e050417c8301000e0154034814f03021ce409881e3009e008c0b781510dae3a042d98c8d0d1e3ee4267416f84ea015419b800700d2013c6d0814105f20c0415f8023023605ba0a0c27500aa0cdc0038069009e053c0c08739026205d401181411e2639240c1413182f604c4561417b866e35f41688ca51d021b5c15f827500aa053c0f1802302360c040a8816f92ce054e7d888d282a300744e989cd114626fa098c3371afa0b446528e8104ea0154027814f030205d40a086f31e2501a62f181530f3d001e003821304ea0cdc15b82bd03720afc011805512b601a47d8888311ae0256555873d008501a64e081311391010e00e8964800f09d419b82bd00aa01a4021817b000e0bfc0a28e810e0e2902021c01d004601a410988a90d4e09d419b82b7057e0af402a895b0ef6046c2f181c31886034c02186ed151e0bdc39c8e810e261b84180858b14f232342a982cd052a34c400a8e27085a1d9c37e81f10a3a21fc42f886b11b61d8c228406984ea0cdc15e80690e7205fc0e1861b0caa0d347408033089a2b9c38e4069803a008c0de804384ea0cdc02a8c150bc6015c034820505ee044c0214069866e305413a8055003e010e004833b0411008e0218275066e0af4034817d1056091462182050046007c10c8275066e0af404a81db0e6618542e880330de63a04226871c80d309d419b8043057a01a40bd824505e6178a034c275066e0bfc0898043057a259c02a8acd00d205440b78095191a002c60a8173000e1914017827d09c613741e683ba82df259c021806902262b341098275066e0adc15e80310376093411f8a2f03561c74322842502de11d41e584de83570a4c410416f884a321423a4151842609d419b82bd02a20254126880f1d01054613a8337057a185c12a409583861bb45d98e8108ae29e40194069803a044c566821301a60c0413a8337056e0af402a811b1e8a06e416582d103620734322832906ce01a404a807903de14440a8409580aa256c3bd80950ece1d9446b88d110d621042528cad0a3901a66468a2f09ba3a0427183cd0de62b52021c33704ea0154021806905ed010e021833704ea01540a982491d0226ac40780a709aa16fa0a9c5e3040a007c4884043866e09d402a814f03f6010a0a7cedf000d010e0f1821300850416561808504e1010e0a78e81008602a46db404392ce053c740827500aa0cdc0278da1057e059c046811b00861cf446088bf15121f8441e81530fba04120a9c6d7011a01544ad8c99187226cc08285170d22181437689b0820b1d941808ac30de605040194043803a01544ad89cd1336323c2ac89b50902326443a887710f23a4c28e851b0d5a19f443d810500862cf20a7c01d04ea015419b804f1b420afc046858b191a259402a895b0e7a22fc41e8c9912b1001e17b800705fd04c600e866313a504ae34f81c50d39046e08d895b0e9e259a08dc05512ce1d2c4b441118eaa148a087ccf51bc103b600982d100aa11cc28385b3017e17dc2f783e3023610ac220858681cb1bb43d14063803a2594335890b1a0a004c195850709ea14040198063127a0cdc4b4846b12ba14644ac895701da0e5432683dd0f0e0d9c472886b1f061b1c07240ed92d2204440d895b163213da072c3950c9a0f743c383670712239472a886b0eee14ec5b94063803a0b4425889251a0a141c4ae850112ae259417083410072018c29f896681b313d44ac850112ae11e4283895d0a320b4404189610962249401780d90656378419a8969127a1d5c40d864d0c9632fa06cc50709ea2564280895705a2020c4b084b1124a033e067837f1665033e657847912ba0adc13a85430c7a24f44b186c70c0a23d44b340bd8026020c1cd8d05017a03940d880d90f72033c657802f02ae214423881da81b3027406c40e58026077415d8a95032a03660198c1b1ff102f6682801320d200cc3dc846b1b5e0acc1f0835303ba06547fc40838372039430888e680730afc64b804712c219a44aa866312be01544ae806312ce21bc01c406380aa1b1c3ce860913ee27f46fd81210e6a185c2c0809919f23012023c3490372257c337845512a900e602a895b12ba325c15f86630cd2257c4aa839b002634144ac851900720c047c88337158609d44218a81028a0adc2a98a97089a16dc7fc4039890219a44aa874f057e1d945c888d7029e21dc6538c390c96023414080cf0a02255a01ac31705b100764298035003a1e847338b2f20c2054a00ec047127a018c07680b3017a259c00e8957006a018c0d5803917b500d605e8853006a018c4b38e6f100100d6076803500c6011c846403590a6399c01a806380c6020c06c80bd05ba213a041c0d90106094c0768a670a1e064457c40d984a6020c13f82db1639020e041885280c702f44b3806301b103ee34580fb0d1100a639a802881f318443244035924a02f401a896681db0b0442e40c582ea086a05bc9570a7a257202fcf4717123d22023c27510a6011c246805f11aa104c297405f808e214c13a80bd021e0b3c16a805f14ee02dc41c8e33204502de02380bd12ce09d4429848d0e7202dc07c810f05aa0b3c02f8a7713ca09e428c8055018a25a40748cb9057a05fc81b861b06b218ec0e184bf0a76257411f824d0e7e)) (q (ReplayFast.packedGroup 6 0x2b9412e413f8cf6048e0118123151e37843808abd08ae2ecc4a1412380462494091878d027e378435389431766112c57b8e690fdd092e30e861b04da0b347fc8e770051048e011892504da03cc091813f8c22250a079c78b0fee1e646f680f30065048e49280230d4e00ec18f81c1037e1bb43d2879902462d444a141238b1609b432c86fb072a2a5c01982b7028a04fc15f829705261ce403c835d07be092c1dc81231f6236a4381431f84da1ce47ae8e14849726740bd872f131903963d280e484871cf4098420f8f3a0fe42a241fb841e07ec5668608841f117c10786cb118908d655c83e480531844014422184da08b415c82b51c7a09240a386110c361cec0198243053a0ccc1e982210d9a3c52116c61d037e239a110c2cb12fa020c1e98e17004a1b5418f82c883e306dc0af40ed83720eda037cd9d049603aa023c9250072011c64b82c512c223c4037895906de341472d406f8072325c0238961124a0b14478806f057e1314205895500263154283847307c6214422c83a518e207c45f2836701da25a4206822d046a08842b8906c846b255c24d8234845b141c009822d07c5103647884730a0e004c1f1859b045b10340128389045910360ae82f50be1102e02384058cd22582201c4fd0582035a037c39500de3154524895886df16ac1b74401916e409a078c59301e10ff639684a282570ab4095421d90da0872155c79d0a1509363ac824c84930aac12443fb859a1f0210cc61504310fde00f8d3a87d314542e643e78a2a17221f0c5150b010f7e28a857e87bb145424e43d78a2a101207bc51501ed0f5628a85c2878314dc4ad43bd8a66256a1ddcf6f12b50e4681b895a81cf039c4ad437b87fa256a1bbc56712b50dc62b5895a86db15bc4ad40e381c6256a074c0e912b503be077895a86d714ac4ad43658a52256a1afc56912b50d661fb895a86a715b44ad434d8b72256a19dc5a912b50ca62d2895a8647168c4ad42f58aca256a179c56312b50bc62b0895a85bf157c4ad42dd8802256a16dc5b512b50b66201895a85ab0fec4ad42d39c0e256a167c49312b50b06246895a85771d7c08d8c4085671d7c08d876481f71d6407d42b18c22107214ac6b509950a06005837084f31d543c042778b2a0ef2135c2470f8903fe23d80fe84ab1e742e242218a020882129c48f1671035e3d580d6843b0bbc10e405580aa20a2127c41106ed093623d83e884930ac43d3423f90d2119a05ac8690169033616680cc845f1864369421b8eaa1aca10cc2730e41037630980dc8417186c759420989161baa102c27513d1080e377891283ff0b2c21b41fb8a021eca0f9c6ef162507ae16584cc83bf122c1f341d185ae12c205dc57b017501b6360806c82ff18740e8414b83e605fa0a1ce4102f502fe1a98ab680df0dec517862e80c7004c28380bf00c5011e15f8c97124a0b14478804712d225344ac81b903be027454a814b028639dc195873712fa27bc1ca806e83bf0afc64b81dd9d5a07aa031c1b9002607ea01ccc97124a018c4b081b9058a23c415f897d03d625c43768ead12b214644b484f7152a00e40ee896680c7018c72d41778046001a067c53112b502f629a895a80c7325c49282c511e205dc0da81b100c602740198ff9074a004c23583dd06fe08b2031c0bd124a325c16288f1057e00bc00987b90a02255c1cd89590cc6257c03180ce817b05dc64b81b50066325c49282c511e20afc05e40d9866a24f205ec66312be036405e41dd86560cd40ee4177924a325c16288f1073614644ac82bf1a0a07fc15d832b02ee3784019896900720cd408d896703bb1f4449e4177857e325c49282c511e207fc15d8013005e1ee40318925058a23c415f8c9703fe004c0ee81df02ed07fe682801303ba0274019846b045a004c0ca8ff9074a16da0fdc2a70931055e29c895a8073325c15f82c511e2027401c8961037225f44f78e771d8e0aec1ca873712d20cac0a1814b00df20443e1895a80730b144788039058a23c464b82bf12d219a44aa81f10a02255c116809d098a146424f847900de239443b8b4312aa03640f8406f92ba13145e389630c262f4c2a1819500de220462683830712107c36b87c90b1a341c4ad406f97a606542a186130d8e02740ed815700de1f240d58ebb1caa047c3bb406f86fe01bc61441f183e202f411641f19a0a004c05f847318aa1eac019845908ae1c646608be50bde1adc59640ed9a0a1e9407641eb837217041e28ac506be1cd428f41e388b2363c382824f05790786271844b16360eea0e2c7350c3a070430d81c4839b185430b80a6838f1d5c3c141c5814e0af200ec01d0c15070e00e8988837b00744cb41ab803a14320c1c01d05bd05fe00e89b482fb00743d7417b803a274a0b7c01d0a21054600e899a829f00742894141803a262a098c01d126d040e00e890080d32a2402a895b1f2229744a38103125d008e00e802312c9013e33789548047008c116896112be19c4018c55d0372242a011c54300461b9c35a86130d3a01545cd84531d01008e30986e70d6a1a7401180550c7e1d242a140238d6a0f5a004cfb11105001e011833704ea0154003802d00620af40dd824503820bdc17f8a1b02260022018c0070062008c19b805502361034122824903f6368474082bf009e029c5178bc509a616b41ac80430e86) (q (ReplayFast.packedGroup 6 0xf040b0c4df01de39120aec241097504e60748241098212ec03e816e81af06b409c84e50916035a09cc139039e100c27e87ab0ae6058423985f902ba056c55883e908b60fba09cc139039f140c3638b5682731eac2b984f90271061e3bb831b1caa183c25b880901ea20d41fa803302d70cd40a641638582061c067413988e620dc2fc81190ff5041e3aa8139097a041c03c859b1cc104e63078139023a0c646cd8108827310d4503801f02110446307824081a70b0408e811301230904260408f85820ef412085e68113034c431857b008602240b5813909fd022673280d310c615ec09c8317008602247d081630176073c4af896911e2257449e88b712b2146439e8e1f065e0cb424088c1117e2c5c2cf8879107a279c6538c39011e0244675834b0fce0b9408841cf9f42034c431816301760e1c2bd83170086022416084c1067a0b541ac800d1ed625a44b1819792ba25644b086730e7905e67c2826a82c7034c431857b0272140a0a2c2c1039e12f2069c043028a0bbc069826d02c628246049015123105164fd80d281ef370435240d39cca1fac07b821d1f4205e41af8c0902c6034c27384bf06fa09cc1508197014e290c26e8059075605141f340d382f230241af853b043a3e8418e8043011209b4715909512d21cf4069896312be17fc3aa88c1117e232443c88df111a06740d389590efa1204267851d0fce0b944a341a79a0e1dfc2c7899282f3087418e80430eee0ec4367826d05420a7416581a71ae205e432d891884830f0442283bc843b010c07b831d0102087405d8025202a246454f81e4847f05c44ae421d81ee010c044850b06be302425c84b5202a00544b4873d117e20f44ac8b0b186d034e46088bf10f2237c4ac84810eaa06742cd832b01a508365588776839f0b0419e831f097503de07b8c0905de010c80a852482e3163c13540c7818e22fa07bc26d0eee03dc24588ab02e103de3bb81cf0fd63e841a080f683af0dec26141cf963e08720ceca7f1876264a07bc16f01ed05c62458341098105ae03f829a8273218c18b886d0da20e341068643098103de0e184bd06ae342a063c8df04d5022673280c7033a05ac09c80bb002e0afc02182a3011215ec010826d0a1a1ce41ff81710d9a398c0e787ed09820e04053858300b23ce407b41cf84da0a640eb8241001a0d8c21887170a9905ae02180c7054606740108ab1117104e615f8043018e0a8c1368fa1033a15ec044813902d6064e0c88c7a82d709b460b8e77153e092209cc16b02de12f2063c19d0af63e8413682bf0cca01fc3f583210112064c26083811ff2016409c80c7039e08fa190c19d0af601fc14d80430b9e149214dc3870e990676021826d057e218c3f5829d05360204012819d054505ae14e84c1070e218a044c48b00f205ac0d8808882e30d7c245826d057e111c00b850d062e218c19084c10fda05c41c080a7019e0ae40da82da864309b4190833d03ae0d64006450d84da0afc14e850b8eee0d060408ab083af06c40eb8d7c848309b425b83810f9a160c0d881d78572075c0a382410681140e02184ff809e257a09bc1371ac913ee0df808889eb009460484bd023a1dda279c37d0f8d08ae3b887750456033c60783bc89df0b74067436986d2136a274c2d50d45045e08b8acc89bf03a426f8c790721137e16c861f0d39135e30e8bb6832b06540d98048896713c42d58a2f0966155a1fbc2dd07ee34d426544d58d3a2e9416a802489a70b04208841308bd133e3bf8b750ba9038e07183bc899b184458244cb886e0b4c262c2dd09870ca406744b389e20752251c2d5019d127607483c0893312043aa8d07112625142218445148d124e16f82c112dd123e0038950873b0e743d8448d8c22277478e863c88eb1fcc6304469978a0d5c595838f15a21aea233c1a105963c8a087c7a5021d118e12c871a88bf0e441de410f821e1e5222ecae908e61eb222cc7a513e22fbc6f087ca88ab02fc21744539d5a2b146e9803308da2c2438e44518c222b145d98ae7017e1c72226c6111d5a2ecc6e98dad1029112e3088ead158a2ecc6e98dad1e3a0ecc6054449859a1fc2069c51d01a62a9a220c6110ed110de17882f5004910ce79289fe885b11b419485f481c3038417c442981c602f21adc35b0bb90dbe1b3842e803b21a400e8fa281e70a5c079411584de0c5c568836f110204541f0442182ae0ef4210869285ff3d1c01985e908520bfa213c83f069a1da2212ca6116f62d9426b8c14836f184437881b704b2197c38e80bf0c79107e1de815706da0d4c1aa840720ee0094224825b02590dae1678275178a0dcc1b582e30c820b6c7ed81570756350a20ece530ee60d4c72a44138c2e2ff2208c615174110361698b7c8817068457486390c890e961b683a487f30e4402c43e587220f0201ac035062e0a7414d808506dd0bfe1c882fe87bf0b3c5bd43d38f3a15142618b9887731dac00643b796fa2664401436b87220dac30a8738874b0d4c012436f94ae0b8c06242b584ea347c19981c103060ad21aecea31d4206e451580a9142617a410580a685b70d3416d8032837b186c12580a703790cf60678f5b07810c7e4228bd91f3e0ef2155c50115590a9630e8f48827f178c40783bc82471a9c4928123027e378419e8254852f3784380878b05490956155879d04aa) (ReplayFast.packedGroup 6 0xb3c0c0875303161dfc19586d703760b6c0e081c50416208c3fc4165859e09b40b28739038a0b6a0b4c2bf02d200e20c0c06b043a31ec0c082cf02ce165c2c5806b0006255c27b896312be17fc0c380390e7a230445f87e111be06f45df80c3037607dc1cb847d03d106f64ab80390e7a22fc4608825124a257c4b185ff0b32165c2c586dd13ce030c0dd81f71fa60984666897103122e120ddc0c31279061e167806b000605920c0c06b0a3105a60dc822082cf01ac4ae41659ed609b40de8738828b0d4c25141199ca610741b6862680d7010c08c806b18f6059c08c413f8006255a035c6b70f5601aa08cc9690232349c3d586c7027e25847d0866b0cd2242c4aa872304b6096423983ef180e1c143bc845b20222f9a094c47b0a923fda08ccc7b0232131c27f41198232349c12380031f42255c4b1895f124a24f4023895908f617fc130859b0ce218cc094866f1216019c1ca814512a904663d582f302ca0464086c10d121504660dc82f30f561dc408c84730e121c54562865f0c362a8a049cac503721b5c15e808d043501ae3b882f31f421adc3d58d270c2629443b88093180a01ac60341678d6e1b9430c869f01271eac21e80930af1059616783230455051662a88f080d7089c51a86a300d60f5a09fc6c70f56184442d842e82331eac17987750ee22ac408c842d0bea0cec296411381de0cec1de4111859e0c8c5e281cd09b9042683a81a11bfa04741df8627060d020e15f86110106325c1518ac9053e008426440db88de0e2406d40f388f21e044a2823681b70b5421840d7875e379c2d58378818f0cec01940bb88f60a42032c54900c9026e1698ba881130be475b83291b8202f201fc2d308bd006e33d88a51bc211ac17340038086000c00d803f0d522eb43638c09044e231201fc0d70006006c3548bad0d8e15f2002c2751dbe0af2001c08901ae00e400d892512d2026c49e8261000a02ec4aa8003071600dc3fa82eb007e1464180873d08c2031a05dc0d7011224944b4809b127a001445b895d0072006c39e88bf11be20f405d858f0efe1b5c69f8961047e32a43638e47082222ba05dc09b0036036c202409b81ae25744b48089124a006c363809b12c203cc4aa8acb0c12231439a861311e202ec4b18b470ce62562079c09b080902ee0ef80bb0fea21f424840db8d8e104420488310c2200dc1af82c10eee346c11380d3022613d454d86e5077a1344552865e8137221c00dc01b0085010612c8bf08037257c628801b0046006c020848b01e61e2c14b88690f320ed45ca40418082091c04480d70072006c39e88c1117e20f44af80db0016187466e84771c8e026c80e8ca28137002c434861d0076329c61c8395011a06ec04d40db80f2022406b80410036249401d879d0a8a2a3c3768de108ae0abc77f895900721cf44608247090221ec130893c813706fc33040419c9e006e4b485030786022406b801b0086000e1608755060601e439b80391c8e000c39e80b3117e237c41e878319320cac0d88ca08037010c02085030112035c06d801b043a24944af893d016604244728aab168e198c04d41098eaa1dfc36b8c51075e3ac432c401b8a06036c273804106be051400d875700ba2524331894a8037044428180db0112035c020801b11ca2aac492895f127a2d1c33180b3013723c404d896080370b6c2c5835f00360df427384bd028a1e0c195849702d2042418284d91d9a0072088c50301b60d7c27384bd01120ef4490860e81b7022406b80390082140c1e1873d118222fc46f883d01b61d54492819d034e257c4ae823b127a2564130832f194e1204222887b0fc617f4426834e81b7010480f808901ae00e439e88c1104a010445f88df06be14644928503107a036c3c1895f021225842fe86b70eee0c0436f893d12b209841cb840117aa3bbc24281890f6904265048869020f0b6427940db81ae022412385190f061dfc135832b0dae24f44ac80b30b822e7c444404192d2022406b850307860b8406d83030086000e160875500f2059c23b80391c8e1cf446088bf10f2237c41e859f11261e0c3bf8945186e32644f387e300061ed442680410742193c43d40db92d2010c04480d70072296c08881650b1e140c06d80bb1caa139c3aa808914fe1dfc19586d70212195c1068106821302ec72a84e7011209d45e282f70302042400f813f0c460e9c129416581ae257209fca0314a9036e08887550112035c01c850307860f5439e88bf11be06740d3895d01b6073c10681070d6e1ddc72a831b070e11c40b281870981036e39e88bf107a237c460887905c204fc4ac823b0efa20f446f88790eaa120461b81370b3e1f8c42680030886191c3278f03103a08e2001c0030696036a09fc23b0efa24ac49a8bc70db61d54240849900060fb406d41118a0602241af829d041a04fc273801b022212f209fc0d70a060a74044803905361cf413a813f06563c02106c501055612f472a807d041904fe14e835f01120a8472a831b070e0aac260860f1b3604fa150c35f041a03a417c429d86be1adc3bb816f1ca90a6e1af80890b160ef4074820d063239541c3848881872f1430e80c284e7136c26e83b5054a40fa061cbc50186186c1998335014e3a7210ec58f12b9073e1af875518120c6406b80890072296c0d3819d0dae0cac32b416f85aa))))) (q (q (q (ReplayFast.packedGroup 6 0xb4403141098006050a06cc5210f9e3ab4571408381ca010c06c84c70212020c4c2866f12d5020e263808301cf25f42924083898e25a44af8119010619bc479408381f63ec41628b4711a62304186830f1512020c3c2860701ce1f4a08cc003022b19bc4bd410981b2131c498866f124d039e39e88c1104a29a40338cd919da12a41fe80e681b3010c0848925008e1cf4460897d020e00040c185250dca186432c855d1ba60ea40df822f10d2028c06c82b6821324944ab80470e7a2304544895f14d2041c0c788f112b2258c54c84790bfe039a083c00312cd04164c28671121d039e07d80e70ab6098c13288f881f7000c08d40e780ce18ca06ec9af0ce2245206ac5930e5e1cf41ca88bf16e21962062c4f907c502e63aa81a6816f0d6c24e4099859e0b6c04c40af85b2055a04cc4ef077a03bc0194083937a19bc4bb406b8582041a01acf470752196200dc2610b3629a4412883310f232dc315812907460934306847f0f6e03541f58687072e0bb2002c47b1891000e00d8005175a1aa40908023006a00ec00181ad041e0f841e98c048037006c021406180c22a4201ac035008501562d885b31bc23a5a01ac00500460014107806b006a09b4002801b0e7a0afc697805505462f7414f86d10131015613690751bfa0424712811d0e662ac43ce88cf084500d6464888d117e20f4460887914d204fc00180050ef61d9c00d8035048e2b3c01d80550a7a129c49e851912b2020c6344055800a006c0358acf13620154335891480ab00145678109029500d61368005159e000c18b833700aa20ac5618105006a10fc0628e0d048a203c24a82bc80d7006c363806a815709b416589908107175c4058a3d0875006e00d895e80d700143ce8bef0cf609546f0401b800a1e74337895500363142002c043000a25a2018c53d01050016002800300d602ac01880390e7a19e44ae8957016e020a018c04312d202ac00286b70cf201ac001895712ba02dc041873d0062257c30980dd0c7a1424568842b089100c6331867100622582041c58f08f61d5446088bf11920d44534887911be37344468083094a146c44980b9068a0fc2055c00500d6000c07d80af01ba02ac05981268157045408c80af0c261adc20987c917a618f41698da9164a067c1bf81db05ba0db4073877701562c3c05a8552824f0014057893c82330b3c5704115815e184c35b886905b22c945e940fb8086001403580af12be24f462886b70dca18644be869d01660b543418365201102be35b8161015e0d4c16a816f1a6a0b4a057c0f504ea395450382f905fa0b4c19a81f90066009416e836d093902ae0a283bd06da009204dc30105c5001600280428107153c37b400592d2026c00280af0d8e01ac001895708f6059c2c7853d01561cf401c8963010605c44b088e5199219ac4359033040e242a041c26d057e020c4c889550cea242a055c47b118222fc53488df094a0dbc11f409b92d20014057862501f6026c0b389630a7a163c23d87550156239447188e910d621e44468169094902ae0fe89608137001407d847b04ea02bc363806b00061024308842f10e6026c08a8367136600e439e88c1117e29a446f84a5095214ec50b877706320c6c26480ab065610944c983dd012611a2055c18b177e06742c586d7015503ee0028755015e01ac00189830b1e026c3b689870efe19ac33488e5121e25ac55586bd00721cf204dc0050b1e1d5413a80af0d8e01ac00184090c2210bc08a80390e7a22fc46f8a7f0efe0cac36b8dd308a100164b180050c0a04fc05789610e5617ec363806b081210bc04d818506ce00e439e88c114d22094252853b0eee0c041448924800b25a4057806b000a03ec09380390e7a22fc46f811904d6162c84682cf015e1b1c0a7873510d218f41c1835503b60db4067414f859e02bc363841f01f604640aa87390c2a07347ed81e101ce0eec0f1871d04b62f9c01283530eed0466167815504ea2f1430a81cd0722046401f82db06663b4a08cc1190ede0daa093c0af01f60b3c363806b000609b45d48219039a049c0a7858b05b609ac4728aab0e7a0afc15181b50571053e1678ba9039a08640aa86c709c613740a78109079a0edc322829303460e943bb4127862e0dac56840fb859e0f7c2208869069a02a45464005827e02bc035800501f600e40cb40ff92ba25645e3896081f702bc09f800512c219a44aa8109122d0016363806b0812184404d80390e7a22fc00285ea81771b5c3c94005885e18445e282d3037e37240ba8b650cb6112c53d80048137066c04d40af808625a40358003030202bc3aa816512ae25744b1895f016e11ec331866f0bfe19c44b0873d12160afc01c818714fe239447188e901fe21ac40388790fc2223425280bb211e202c28d85d50bae18c418b83eb08ca049c49e88610e6203ea0c3c32b1d4505a628d85d5068a0fac1e3824e82cb02bc3aa818100d6000c46088bf119229a443c88df111a224c4ab895d12c6257c05b824d141a17541a88438815f31ec035895f015e140c338873d02d2242a057c95f12c617fc27b806b12ba000c4ab8181118222fc46488df111a062c3bf832b0dae1b6c0578959030e059405981b90cde3b544aa40af91be224c41e8a6908f22514671874510f632cc4f3833104d2099c3378baf068610e405785da830f) (ReplayFast.packedGroup 6 0x30b2033c5411192223445f88df1556163c0b081af03ba059c37181e1042100d6080887d0fd100c607282cf01ea00d4018401d803a010a015c85913d500764b4895d003a029c4ab802b020d00c613a80f5013200cc0b2833505f100ae39e80090c4a365c49288c1151215441598301042a22fc46f88c9111a059c0ee8a690fc20b84393828512c203c44ac803112c63c8430286d903fa00aa018c8c9111a230453486790062346407282cf082a106450385d50956162c02d806702ae23c416c8f471661029e053873d11822a2449280af020e15447ca40af828600044a0402b916a00ac198847d10aa08cc0c540a7925e04ac0e58946803b0074021402b857603040f4401d92d200ac0598009127a007439e88bf12ba237c04d805f829e017c03c8303031d00764ae802b016624f4004873d0916053c45f88df00be029c09b815303fa0072053c01d117e237c4608a890b1e15040b089631bc607743ea401d84ea122c5e283730c2a073400e83f880bf04bc36b816102ba162c2c7832b01ca02bc02f402b8012053c01580a712760514497892b187a1b5c0978de2814f25a4083802b0e7a22fc46f88c1029e002400080a711be026c13a81f6814f05f40bc86d7025d026e07f89628057249408389690012053c015873d11822a240e5848b127a09d40fb895d01360e341c280a70d4e2b3461381c2814f09d424584130726029c12d802500ee228204dc1f104ea07dc39e88bf11be230454481cb01361a9c5668171184e03a46ca8f2081371cf445f88df082610443228185033e026c53f858f0a8206bc0e7402b8716139c0158287159a07bc46280250aee074c85541f78d6a2b842098078838703a41b8824081370e4404d837106ee009204dc1c309a6016c16d809b16bd07c624584eb05d222ec5e641e98f1e1f4a004c0090085079638685f083c71a9c57a417785820b7c07dc11301ca131442b40d581f6035200dc0fb003503ce07d80f28007000c0bb40078006001a0f0c0fb0ff9077607d8350839f03ec36141c581f60d1a0dec0fb128906ee0018e1a835f03ec44941ad8006126a0d3c00320cd068e07d8b9c832f000c70c418f81f639820c5c0fb081d062607d8d62830f000c735418180063e6a0bfc0031ef105f60018b5a82f7000c78a417581f629b20b8c0fb11a505a607d8aea82cf03ec65a41658006316a0b1c0fb1581058607d877e82bb03ec3c041538006273a0a7c00302f9052e001817a828b000c49c41438006263209bc003139104ae00189b6824f000c4eb4115800625ea084c003133903b6001858881af000c19340b181f61d82035c0fb0ec50106001891e8073000c4a840098012257a01ac2db05ba055a004c66312c200d4011800301f600d401d8009138200e44d785410c5900e601a8023000600244e08035124a3ec400189c1042629644a44009807201040048034808300d401c802304263ec446190448013230c01d8023001100e60018035124a00ec01c86ed00463cbc4e781090cde25ec4bc899d09021cf445f9053091d00d64b4895f0006043406b8925020e04dc0be814b12fa00e401a849f00d606e40a18ead01da0104019406b8cde02c201ac0fb0582127c1e181270e7a2304000893d01621864372803500d61a9c62388d306e2127407483010d2d01ae03586e50c320b0410184d502560ab41b883bd00ee1a3c02c40b181f61cf44608a89103e232444688bf107a22647d8860711a60c3c4ac895d12c602c480c85ff0c6a04543e941378072052c0a282c105be044c7568136828b051401c414b9f2225f407d8152828709d407780a9069a0cd452f814c826f04dc0a1414592fa13e423983db05820b7c0898ead09ae0e440ae4143958a170426b861b0d0a0f9209fc69f058e1c6c11e825c826f0c8c27282df02c504a607d8788824f07945d383af14aa121c0f882da82433ac40f2411581f60624314828316b221ea058c10b082e02c43eb8593108e06bc1ba40d792be25a439e8107021a249446088bf1512035c4be800881af00e408a80d7009d045654480fb103e274441e88df02421d844ac854b022a12046838c3b026e1f7a08ac647022a2562090c97d1f61045607d883d11be12042cd8d070b3e251444986e281af13e423983db02fe045406b4119917e12042cd85c71b99031623980c4822b29540528eac81cf1b9430c808388e62c1a030c8ad118100e6021895f009e020c01c895712be314407d80830e7a23044128a8914d224940838ee9031e3ec402e80e700c229b44ac40e781f6000c39e88c114d201745448d63031e098c13288f91f05018639586030c020a2c03040838106010a072c0e9188e0582041c95f18a2010c07289570106039c08a40838242045404180ad12fa04640938cde82430454001897d0285046e372861902322a7432c41198dca186432c855d075206fc43482d3141104564928047010602b408a84f102423ec408c873d14b223044a489eb023504660418047022a25c408c412793d62302090c9710211046e19182cf04e5045607d81151f62249404180ad023626f44e1899508f220b439e88d3118222fc186830f15121f844f588df107a1c443db87d30586181a08dc1151f62020c08d852501f60b440dc81dd11a62a5419a8f908237020c03181198ce2242a08ac08300062704084811500c7)) (q (ReplayFast.packedGroup 6 0x341c05d8c36803f0184033401b8c222b144ee82d114f63172005c00f0002002c4928107011e007a005c01d001e25a404c80010012002c01389250012184401a82b1037e335c1b38043000a008439e80390212050c0a9804100362302013c611158a06e436b8ead152a0cac13c809511c9002e000801d001e002c04c8063004e002428384730dea21a43088da90e720f74026805300ae335c226815b012e032c1e7865d0cb20aa436b814d0b1605844b4402791ca238c5558a89004e00bc66f814a805f151c7cb4027815e24a200fc01f1279008604789291256151c385401f8262040c41d8140801f002400e80990c22002c010800f04ea007c19a8027030608b415b8cd7070a028a013c02f006e20c430881db158a06e4246857502b20af40a48caa803f002404c861100160074010800f056a00dc3de8fbb04ea20c40008ead0066196c69f8bb308da06fc1d987bb19ae0c94012844b01be01dc3538059011a092417d830112d2007c0a5815100d630cc630401f99be05c445f8ad70211003e0048099006e007400587bd1062184400f81db158a27742ba86d70dde3ab42468f1d02b21ce43538cab09822c8412f858b00b6061401388e5124a05840078126804f209c555828d0485008601b87bd0c2213f4013841116a20a047fc845300e6056c75d401f806e18443de81550e720e7c66b401d80120264005801d009616bc028801f004220fc0c18f47066a3352010c01f0012002c04c801d00960cd4188401f8012002c04c8001003a012c02885af013e00fc052883f0306008400f86a70252041a010c0a90ea1007e052818304fa02a40df8869056e3ce40458021003e0e3c0d28644807f04c401f893c814b25a4308873d117e237c56286d711c2057204fc47309da0ebc1bc8e9880a316bc016861101b213c40ad809f0966138476b828f003205cc06483c51af6047c0f285f28097002426686111d5a00cc6a685e9079203f468f85df0012184402586c9071e335a025c00908aa1c7200ec611091613940ea804b0b5e137409d80a5039218445a8801d1bd5012e26685e914c213342f48ead09ca075424586110096014425085d909ba17843dd40a791860aca047c1cb0e7a023c4a040998086397c000800b0012249408381fb00c301844ab408f918229a44568ac680fb2b340ed8613089d00fe0a0814b1076040a00ec575146500060218009003a18440058001013201f401f833b01de023c060811302ae0b7c079408f81de0cec0178009013211cc01b873d118229a4544808f0a760bc417a8437034e0acc566830103ea0b4c0ab80a7002a039c2dd8406814f096c0cf879b17b21912047c0ef0676184408980bd05a60d846d486930d6a0654073403f80fa0264756803f0182023c16f82f5086e2b3406780e30065023e01f8ead01a61844236832901660ef441880e90f76009201fcead0c2211cc04780c3007d023e0f980d4807f11cc7568611007e00542dd8da9006a1eec01280e9093a029c1de403f806e3ab401f8033036e379c35a8acd0d9202da01fce3d0652075c0d9803e80fb0264308807d011e0cec07780f10182044c0ab80f385ea10ca078c15b01de0cec23985070dea17c47a385d3086d023e03e8ead011e033c06940e384ae1c6c2f6871c81ab17a416940d39d5a18443ae40cf813218442368329018202cc061c7bb086d030611882d2816718441de80cf01d210ca047c4730a0e1bd404740a78652101a047c61103e6023a04cc61106460b3c5828427011e03bc089842105ea1b9435a84d4811f184411a82fe80fb20c416082df09fa009c25e8b510d5e01f40cc401d808625a4492808f05c2007404c80a712c2041c4ab895912c611e4416873d0c0a1b640b488c1118e22fc0ba8a89113e237c41e826304ca06243c780f30fa60e7432840a792c2396c00584ed001204440474099801600240478099003a1ad41fb895701ca1cf405380f500660cec0ad809d02d5029e4608a6912b223c41288a9881331ad4072861306460b3c1de815705ea10dc16c84d503f23d1c8178e44811f0004021401d808625a40058009000207ec00e805f92c200ae33586691219007616f82c102261cf445f88df02ee007456680e901a60ef4194803304ea0b8a00ec2df0582044c26984130822162c194839102c200cc04786d708c5000639e8925020e0004460400b8086257400e800b00be041c323802a80cf27ac494405f92d2002400e80371062002c0a786110b1e1cf445f88df02c21b5c69f8dd3101a2eca005c969003a026402f80090c22019c0a180a70166002c01c4067803a026439e88c10012019c0058957006303c44ac400b859e18440188441069a002a04cc009003a017c1608611178a423202fc969003a017c083873d1182002430880670182249439e88c100ce00244be873d117e20f446f88c115121844562827513ba02647568a7b056603bc55a40c1859e347c16d80c280cf2a247ca89250aa202ba02fc969020e002400e88310c22076c1b882c1006e019c39e88bf11be030402f813881831cf446089250003000449e4067801220c430881db06e20b0403340618a8e11ec39e80610fc9002e077867f00161082053c0d50211019e5828d1f05b6038c019402b8e7a23040338a69131e00ac49d40999f56060461e859302c61b5c3ea8bb3026a) (ReplayFast.packedGroup 6 0x106c0f9833f02d9007e00f801912ea0634000401f800200645808c7a80330004015800b057e09b401c804b0546092c0308051005a34bc0318019003e05b411a824902b60fec01e8acd004a361c1c1842e803f0004697826d0dde28ac5d9801f056d018e0008d2f049611cc283841b0dea056c04e8d8701950186000802b00160afc01c804b0546092c4b4826d029e0144016806100320154566811700f6034437c81aa80c3000413682bf141600b408382a3049636a411081f30836120c0e0816d013a04f4180829904ba0cac065851903c60fca028c03900160afc015810d00970004136803703723a8c7508a2b1b66051c4d1824b1be100e6000826d0056002c15f8039054632540378d9d1456300c0df8a2f01422a34025403986ba0002015c92300020144136800b057e00ac03089610cc619a44aa847312be00e46fe8adf034241d40bd8d551e4604740128caf036a096c0968a2b0e090186000805100160afc066897500b712c40004059843200e2028c9230002053c136800b057e00ac63d80391bfa41d410c846702f604740da80d704b601f2023c6630c9a35ca015c1930001003619480c68017041c028800d0e7a2304544800b003706b4058400b801600ac353842f06ce002c015800d00a21844017847700350036000802b001a0144023800a80af18440174055829e2afc355405381560002028c0010056002c0168831004a020402888c3000201ac18082710f510146000800b00561a9c5a8819b0f51013608c897e808f212c206402b801a1494005802b1f6205c41808046809700040758d9d037e2ae46c38f3880570034292897d0015006e0d6802a801b0004005800d00362c0438f402d80021844734402b8e7a2304534804c8037000400684730016131c01b802b005a005439e88c114d22a2400d8611052a39a46d485bb083607cc0128407009600140d680b10d4e10bc1b3804d894a255a025c437067610a200dc00b001a00ac39e88c11512131c0258fb11ea206b44b1896902e2042c39e88c1117e237c3f0893d061225644ab801b08f209ec0d786dd03ce0712025c02b006e1864372804b035a02c43538082809700042ae81bf0c32106c10b83a9014600dc13682d306760eec07383bd00b2047c623402d8002002c136800d08e6092c28382cd083608b4016815b067202741958c03019617c46c3853b07521bd410b88cd1f621b5c66589688057000401b826d08e613e40158015018a1b141d680270ae212bc25c90951c561ce4329871c804f000427c826d08e6009c30e81bf0bd2297c3ad85f103da305201bc00103720b2c110402b800200dc136806300950036010800b001a00ec09188c311050036000814f00160034015873d118222fc5348a8911be16f4353804d20921844055842f1cd20d9c3748ef7079605f436b8bb2809b1864372897d1ba61c6c458825c805700340a7800b075e01745b28a2f0e7a230454490490b7a18444ee86a707b20da2006c14f00160f0c01b81210e7a230445f88c91512237c446804d005600347a88fb100d6258c085893d061225a44ae851902fa15540d786db10c9003600086190dca25f42ae82171ba606fc1d48ea900f200341e883cb097d0136000803704da0e64025c07f059a08b4448404785920002015c00b02421cf445f883d11be23045448037120a23bc47e88fb11ee006c35890190616046c61e87d30e6223fa005c107000231ec005805f034206440f58dfd030e18540bd838f0845002e0158c7b0016248c01ac00104da06840c881eb20ea37f41658d5502f6047465780251bc2096c379846b025900ae0058c7b005600763d28035003a017a015cc7b001600ec39e88c115120004136821900561a3402f403f80020b3413686650fd601fc0cd81bb17ba01e426083851ff100e67128000806b0004283847304da0864166845d1b5239a408b8d2d090606ec2fc402b800209b410c82cd1b5239a469784830602065c57d8a5d0fb6260a00ec00100aa043a005c10712c2002c63d801d000206b43358035121500760008c7b0322245a005c9610cd225543358039005631ec48580010016068416580cd1bfa41d439481870c8a0c0404280a70a760902005c00108e6184c35a801d0a8601b422e863f06fe00940cd807505a6132c05a80330352002a01cc969029e00ac63d89610072000439e88c1117e2a2446f85bd02fa1a9c36b86d912c6184c56f813e807325840158c7b059e00e4335890b000206846fe907503a2061c322817b023a02140768240806b2cdc053402b800200ac63d84930322017a015c96912c2000463d8191029e00ac39e88bf11be05f436b86d9025e258a015cc7b006a00aa01cc2cf0c2600ba01ac00104121f640ef402f97520002013c00109f21412010c27f0001007e1d98ff8803b0bc435f80da8037168419781c68003010c0238000801f06c40ec400b8d6a391438e40018002010a004c6ed176618443d283490f2e1c7c13b82251bc100060048459000100260008023000e1cf44608069020d0006007801d01320004004800b04ea006c00f8021030625a40218cdf1c3e22fc195883d08e9008613a8611158a277453d809312d1007e0028151021224ac47b897f0a8e21c200dc00b0132003c00e8009000202b400d89690086002466f88c1117e237c41e801f0212))) (q (q (ReplayFast.packedGroup 5 0x346200fc02908820cd4212401380b6007c56680590025006e308802900ae0b4c00d81bf007a2d9451980630cb6007c53d82f88067014c30886e5052a150c05f86588017002c4ab4013809e017c59582408003004c000866d159a00ac019402188f60192007c00f004200a40728045001d01260148088801b00a4171800d07790076004802900c218640028677040206fc27d80f700920074102402f858200bc6c480550c360e44048406381de38f40af8fb707520e42030c6190916362433b40058012000c00240018816000202fc4230001016e6fe800080b32b7c0004055953e0002028c2710001013e35e800080971f64000404783d6000201fc229000100f64258000807341d4000403583460002019cf2d000100c6698800080570204000402984de0002010c3130001007e18a8000803b0a4c000401b83360002009c1a1000100461658000800b0004009800904de001400d805f00220004002800904de006c009805f0c2200b400e40118002184413782cd0892282c364801108a5007602a86c90891006e00082d700b1003e21b800e802700140048001043236a4224400f801e0b4c07d4005800a1494002800100120b3448c80290836004619a8338801700c44ae4005820e004c00e80130002002c1cc83c3015a002400d839b12ae27ac2d3887511c60044002819d0172166c0de84450476011c2e5400b8016041a00ec0cd0001002e000800b019a004a00dc00105ae3174750824b0491006639e8a8b1ea1003e00080e5001d002e005801380020b5c004826f12ea31740dc824b1b65003e1008a070c4234c435c84e8801700041cc8013073600dc68281ff05a6255c00c800b010e12b2005c14f0016003c7a840199dda198c0bf400f91a2237c04d400b80020024072800b154e0cac19a80331c8a11ac16e871902ae0f04353858b0e49002e0008009060234c4238800901ca1ae416a816f0e32055c29d86d70b161792004c00100160afc00c80090546006c0d090751bfa061c08e80d70446003c00e800120ea37f408e8d3702f606840c38423006a0e3a00ec3b90001006e4af804f0002002c004801905462c0462840098042002c01c803d057e006400f803f12b2041c01d801d00be048c00486ed00362ecc46b839510ee329c4ae401d8002002c01e8957003e08641368107003200ec15f8da91a5e39a4241830115f6235c43b802b003a012a015c00104da00aa025c001001600e415f8019003e00fc4ac826d007625845ee866b011a30e448a403f80e2000201ec0010072007c37c803e8073007c00582bf00b5007e00f85250002002c00f801904da0afc48c80290057) (ReplayFast.packedGroup 3 0x9a008c01100060014151800b002700642a080dc8023002c0008009005e002c00180050546003e29d80188017000c4b485250002001402e8011020a0a8c007800b0e79000e00180530001000e00184fe802300740004003806e0006004800318f6002400081370cd619a4020804f022900064918013000200ac10f854708f631ec01e8005002e01640048029008e00e400882a70bf6021401a85e311c60cac7e8402b98f6013c004401398f600040028009008e00e43998615010a004a000cc7b0012000449140218056012c566803e801f1cf44608a8914d2002433c800f0a8e27ac0998afb1bd2008420c8631042a)) (q (ReplayFast.packedGroup 2 0x240148001001620c4018802100a203e2005c003000a0024005803b0426008c15180128017000c292800512d2002c7d8800f020a0a8c6cb817100320374180853b0a8e0004004800d0c3a0124077841a801b000400482d30226003420d861b0721003e00180050546002c29280150002004427c83ad001e) (q (ReplayFast.packedGroup 1 0x23045348a89001e339c00f801117961a9c217844b06ce0494099804c802300340d6400f80160004004802d0c2200a46d4841b0062009419a80e0801b) (ReplayFast.packedGroup 0 0x21810700160004016800d000a000c32380090066006c15180070e7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h64 h91 h96 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,Z1892,(R u57 Z2496 57)⟩,⟨⟨Z466,Z3739,Z466,Z466⟩,Z1272,(R u57 Z2076 57),Z2710⟩,⟨⟨(R u6 Z642 6),Z4029,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2264,Z2849⟩,⟨⟨(R u65 Z837 65),Z4114,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1724,Z2377,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3559,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R u70 Z1940 70),(R u121 Z2532 121)⟩,⟨⟨(R u91 Z510 91),Z3799,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1320 u122 122),Z2124,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z679 70),Z4047,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1528 u96 96),Z2301,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z886,Z4132,Z886,Z886⟩,(R Z1769 u3 3),Z2401,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3620,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1144 71),(R u7 Z1974 7),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z567,Z3859,Z567,Z567⟩,Z1389,(R Z2168 u122 122),Z2786⟩,⟨⟨(R u71 Z723 71),Z4079,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1584 u96 96),Z2332,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u91 Z942 91),Z4151,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1798 u67 67),Z2427,Z3328⟩⟩,⟨⟨⟨Z431,Z3689,Z431,Z431⟩,(R u57 Z1223 57),Z2016,(R Z2646 u123 123)⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,Z1428,(R Z2221 u123 123),Z2824⟩,⟨⟨(R (R Z789 u72 72) u96 96),(R (R Z4096 u32 32) u96 96),(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u65 Z1684 65),Z2357,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z1003 u116 116),(R Z1850 u116 116),Z2463,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1055 u69 69),(R u6 Z1909 6),(R u57 Z2503 57)⟩,⟨⟨(R Z472 u66 66),Z3759,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1291 u58 58),(R u57 Z2083 57),Z2721⟩,⟨⟨(R u6 Z651 6),Z4034,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1490,Z2268,(R u120 Z2888 120)⟩,⟨⟨Z854,Z4118,Z854,Z854⟩,Z1731,Z2381,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3568,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R u70 Z1947 70),(R u52 Z2545 52)⟩,⟨⟨(R u91 Z519 91),Z3816,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1353 91),(R (R Z2141 u44 44) u58 58),Z2758⟩,⟨⟨(R u7 Z691 7),Z4052,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1533 u96 96),Z2307,(R u57 Z2925 57)⟩,⟨⟨(R Z895 u66 66),Z4137,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1775,Z2412,Z3302⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3641,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1152 71),(R u71 Z1988 71),(R u52 Z2595 52)⟩,⟨⟨Z575,Z3863,Z575,Z575⟩,(R (R Z1400 u27 27) u32 32),(R (R Z2193 u44 44) u59 59),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z730 71),Z4083,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1650 1),Z2336,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z972,Z4156,Z972,Z972⟩,(R Z1821 u44 44),Z2432,Z3337⟩⟩,⟨⟨⟨Z440,Z3708,Z440,Z440⟩,(R u57 Z1235 57),(R u120 Z2040 120),(R u52 Z2655 52)⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,Z1451,Z2252,(R u120 Z2835 120)⟩,⟨⟨(R u1 Z798 1),(R (R Z4101 u32 32) u96 96),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1695,Z2361,(R Z3183 u58 58)⟩,⟨Z1022,Z1860,Z2469,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3495,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1073 6),(R u6 Z1918 6),(R u121 Z2516 121)⟩,⟨⟨Z481,Z3767,Z481,Z481⟩,(R Z1295 u58 58),(R u121 Z2100 121),Z2726⟩,⟨⟨(R u70 Z664 70),Z4038,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1502 u32 32),Z2274,(R u120 Z2899 120)⟩,⟨⟨(R Z868 u2 2),Z4123,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1742 u66 66),Z2387,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3589,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),Z1952,(R u52 Z2553 52)⟩,⟨⟨Z532,Z3830,Z532,Z532⟩,(R u91 Z1360 91),Z2150,Z2771⟩,⟨⟨(R u7 Z700 7),Z4056,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1555 u27 27) u32 32),(R Z2323 u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u91 Z926 91),Z4141,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1783,Z2416,Z3317⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3654,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1158,(R u71 Z1997 71),(R Z2620 u59 59)⟩,⟨⟨Z579,Z3873,Z579,Z579⟩,(R u91 Z1409 91),Z2201,Z2796⟩,⟨⟨Z746,Z4088,Z746,Z746⟩,(R u1 Z1659 1),Z2341,(R u57 Z3112 57)⟩,⟨⟨Z988,Z4161,Z988,Z988⟩,Z1830,Z2439,Z3353⟩⟩,⟨⟨⟨Z450,Z3715,Z450,Z450⟩,(R u121 Z1251 121),(R u120 Z2049 120),(R u52 Z2662 52)⟩,⟨⟨Z625,(R (R Z4019 u32 32) u96 96),Z625,Z625⟩,Z1457,Z2256,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z811 1),Z4105,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1707,Z2366,(R (R Z3205 u122 122) u125 125)⟩,⟨Z1032,(R Z1875 u5 5),Z2483,Z3422⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3524,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),(R u6 Z1924 6),(R u121 Z2525 121)⟩,⟨⟨(R u91 Z503 91),Z3776,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1312,(R u121 Z2107 121),Z2739⟩,⟨⟨(R u70 Z673 70),Z4042,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,Z2283,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z878,Z4127,Z878,Z878⟩,Z1751,Z2392,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3596,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),(R u7 Z1967 7),Z2577⟩,⟨⟨(R Z553 u44 44),Z3840,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 Z1372 91) u123 123),Z2161,(R u120 Z2782 120)⟩,⟨⟨(R u71 Z714 71),Z4061,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1575,(R Z2328 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u91 Z933 91),Z4146,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1794 u67 67),Z2421,Z3321⟩⟩,⟨⟨⟨Z417,Z3665,Z417,Z417⟩,(R u120 Z1196 120),(R u71 Z2003 71),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,Z1416,Z2214,Z2817⟩,⟨⟨Z769,(R (R Z4092 u32 32) u96 96),Z769,Z769⟩,(R u65 Z1676 65),Z2346,(R u57 Z3122 57)⟩,⟨(R Z999 u116 116),Z1838,(R Z2459 u64 64),Z3376⟩⟩,⟨⟨⟨Z457,Z3722,Z457,Z457⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2067 57),Z2700⟩,⟨⟨(R Z632 u69 69),Z4023,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1477 u125 125),Z2260,Z2844⟩,⟨⟨(R u65 Z828 65),Z4110,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1718 u2 2),Z2371,(R Z3210 u122 122)⟩,⟨Z1039,Z1884,Z2487,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3445,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1051 u69 69),Z1895,(R u57 Z2497 57)⟩,⟨⟨(R Z468 u66 66),Z3746,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1274,(R u57 Z2078 57),Z2712⟩,⟨⟨(R u6 Z644 6),Z4030,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,Z2265,Z2850⟩,⟨⟨Z840,Z4115,Z840,Z840⟩,Z1725,Z2378,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3563,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R u70 Z1941 70),Z2537⟩,⟨⟨(R u91 Z512 91),Z3801,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1321 u122 122),Z2135,(R Z2751 u125 125)⟩,⟨⟨Z682,Z4049,Z682,Z682⟩,(R Z1529 u96 96),Z2302,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z889,Z4133,Z889,Z889⟩,(R Z1772 u3 3),Z2409,Z3296⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3632,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1146 71),(R u7 Z1977 7),(R Z2592 u122 122)⟩,⟨⟨Z569,Z3860,Z569,Z569⟩,Z1390,(R Z2169 u122 122),Z2787⟩,⟨⟨(R u71 Z726 71),Z4080,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1644 1),Z2333,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z947 u67 67),Z4152,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1799,Z2429,Z3331⟩⟩,⟨⟨⟨Z433,Z3690,Z433,Z433⟩,(R u57 Z1225 57),Z2022,(R u52 Z2649 52)⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,Z1431,(R Z2222 u123 123),(R Z2829 u56 56)⟩,⟨⟨(R (R Z790 u72 72) u96 96),(R (R Z4097 u32 32) u96 96),(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u65 Z1685 65),Z2358,(R (R Z3180 u58 58) u64 64)⟩,⟨Z1004,(R Z1851 u116 116),Z2464,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3470,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,(R u6 Z1912 6),(R u57 Z2505 57)⟩,⟨⟨(R Z473 u66 66),Z3760,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1292 u58 58),(R u121 Z2093 121),Z2722⟩,⟨⟨(R u6 Z653 6),(R (R Z4035 u32 32) u96 96),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1491,Z2269,(R u120 Z2889 120)⟩,⟨⟨Z856,Z4120,Z856,Z856⟩,Z1733,Z2382,Z3245⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3569,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1103 70),(R u70 Z1949 70),Z2547⟩,⟨⟨(R Z522 u67 67),Z3817,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u91 Z1354 91),(R (R Z2143 u44 44) u58 58),Z2761⟩,⟨⟨(R u7 Z694 7),Z4053,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1534,Z2309,(R u57 Z2926 57)⟩,⟨⟨(R Z896 u66 66),Z4138,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1777,Z2413,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3642,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1153 71),(R u71 Z1991 71),(R u52 Z2597 52)⟩,⟨⟨Z576,Z3864,Z576,Z576⟩,(R u91 Z1403 91),(R (R Z2195 u44 44) u59 59),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z732 71),Z4084,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1653 1),Z2337,(R u57 Z3106 57)⟩,⟨⟨Z978,Z4157,Z978,Z978⟩,Z1826,Z2433,Z3339⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3710,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1237 u27 27),(R u120 Z2043 120),(R u52 Z2656 52)⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,Z1453,Z2253,(R u120 Z2836 120)⟩,⟨⟨(R u1 Z802 1),Z4102,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1698,Z2362,Z3198⟩,⟨(R Z1025 u5 5),Z1866,Z2472,Z3412⟩⟩⟩,⟨⟨⟨⟨Z187,Z3512,Z187,Z187⟩,(R u6 Z1076 6),(R u6 Z1920 6),(R u121 Z2519 121)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3769,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1306,(R u121 Z2102 121),Z2732⟩,⟨⟨(R u70 Z667 70),Z4039,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,Z2275,(R u120 Z2900 120)⟩,⟨⟨Z873,Z4124,Z873,Z873⟩,(R Z1744 u66 66),Z2388,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3591,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1124 7),Z1958,(R u52 Z2557 52)⟩,⟨⟨(R Z550 u44 44),Z3833,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1365 91),Z2154,(R Z2776 u56 56)⟩,⟨⟨(R u7 Z701 7),Z4057,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1571 91),(R Z2325 u125 125),(R u121 Z2942 121)⟩,⟨⟨Z928,Z4142,Z928,Z928⟩,Z1784,Z2418,Z3318⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3656,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1164,(R u71 Z1999 71),Z2632⟩,⟨⟨Z580,Z3874,Z580,Z580⟩,(R u91 Z1410 91),Z2203,Z2797⟩,⟨⟨Z752,Z4089,Z752,Z752⟩,(R u65 Z1670 65),Z2342,(R u57 Z3116 57)⟩,⟨⟨Z989,Z4165,Z989,Z989⟩,Z1832,Z2450,Z3372⟩⟩,⟨⟨⟨Z451,Z3716,Z451,Z451⟩,(R u121 Z1252 121),(R u120 Z2054 120),(R u52 Z2663 52)⟩,⟨⟨(R Z627 u69 69),Z4020,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1462,Z2257,(R u120 Z2840 120)⟩,⟨⟨(R u65 Z821 65),Z4106,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1710,Z2367,(R (R Z3206 u122 122) u125 125)⟩,⟨Z1034,Z1880,Z2484,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3534,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1089 70),(R u6 Z1925 6),(R u121 Z2528 121)⟩,⟨⟨Z504,Z3778,Z504,Z504⟩,(R Z1317 u122 122),(R u121 Z2109 121),Z2745⟩,⟨⟨(R u70 Z674 70),Z4043,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,Z2297,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z880,Z4129,Z880,Z880⟩,Z1754,Z2394,Z3291⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z2586⟩,⟨⟨Z555,Z3841,Z555,Z555⟩,(R (R u91 Z1373 91) u123 123),(R Z2164 u122 122),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z717 71),Z4062,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1576,Z2329,Z3052⟩,⟨⟨(R u91 Z935 91),Z4147,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1795 u67 67),Z2422,Z3323⟩⟩,⟨⟨⟨Z421,Z3666,Z421,Z421⟩,(R u120 Z1202 120),(R u71 Z2004 71),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3878,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,(R Z2217 u123 123),Z2820⟩,⟨⟨Z772,(R (R Z4093 u32 32) u96 96),Z772,Z772⟩,(R u65 Z1679 65),Z2348,(R u57 Z3123 57)⟩,⟨(R Z1000 u116 116),(R Z1846 u116 116),(R (R Z2460 u44 44) u64 64),Z3378⟩⟩,⟨⟨⟨Z459,Z3733,Z459,Z459⟩,(R u121 Z1260 121),(R u57 Z2070 57),Z2703⟩,⟨⟨Z633,Z4024,Z633,Z633⟩,(R Z1478 u125 125),Z2261,Z2845⟩,⟨⟨(R u65 Z830 65),Z4111,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1720,Z2372,Z3211⟩,⟨Z1041,Z1886,Z2488,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3446,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1053 u69 69),(R Z1900 u69 69),(R u57 Z2499 57)⟩,⟨⟨(R Z469 u66 66),Z3756,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1275,(R u57 Z2080 57),Z2713⟩,⟨⟨(R u6 Z647 6),Z4031,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2266,Z2858⟩,⟨⟨Z845,Z4116,Z845,Z845⟩,Z1727,Z2379,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3564,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),(R u70 Z1944 70),Z2541⟩,⟨⟨Z513,Z3803,Z513,Z513⟩,(R u91 Z1350 91),(R (R Z2138 u44 44) u58 58),(R Z2752 u125 125)⟩,⟨⟨Z686,(R (R Z4050 u32 32) u96 96),Z686,Z686⟩,(R Z1530 u96 96),Z2304,(R u57 Z2923 57)⟩,⟨⟨(R Z892 u66 66),Z4134,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1773,Z2410,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3633,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1148 71),(R u7 Z1978 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z570,Z3861,Z570,Z570⟩,Z1391,Z2170,Z2788⟩,⟨⟨(R u71 Z727 71),Z4081,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1647 1),Z2334,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z951,Z4153,Z951,Z951⟩,Z1800,Z2430,Z3333⟩⟩,⟨⟨⟨Z434,Z3696,Z434,Z434⟩,(R u57 Z1226 57),(R (R Z2034 u8 8) u56 56),(R u52 Z2650 52)⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,Z1440,Z2250,(R u120 Z2833 120)⟩,⟨⟨(R (R Z791 u72 72) u96 96),(R (R Z4099 u32 32) u96 96),(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1687,Z2359,(R (R Z3181 u58 58) u64 64)⟩,⟨Z1013,Z1852,Z2466,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3472,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1063 6),(R u6 Z1914 6),(R u57 Z2506 57)⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,(R Z1293 u58 58),(R u121 Z2096 121),Z2723⟩,⟨⟨Z656,Z4036,Z656,Z656⟩,Z1499,Z2270,(R u120 Z2893 120)⟩,⟨⟨Z860,Z4121,Z860,Z860⟩,Z1736,Z2383,Z3246⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3570,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u70 Z1950 70),Z2548⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,(R u91 Z1356 91),Z2147,Z2762⟩,⟨⟨(R u7 Z695 7),Z4054,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1549,Z2311,(R u57 Z2927 57)⟩,⟨⟨(R Z897 u66 66),Z4139,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1778,Z2414,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3645,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1155 71),(R u71 Z1993 71),(R u52 Z2600 52)⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,(R u91 Z1404 91),Z2198,(R u120 Z2793 120)⟩,⟨⟨Z735,Z4085,Z735,Z735⟩,(R u1 Z1655 1),Z2339,(R u57 Z3110 57)⟩,⟨⟨Z979,Z4159,Z979,Z979⟩,Z1827,Z2434,Z3341⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3712,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 (R u91 Z1246 91) 121),(R u120 Z2045 120),(R u52 Z2657 52)⟩,⟨⟨Z619,Z4015,Z619,Z619⟩,Z1454,Z2254,(R u120 Z2837 120)⟩,⟨⟨(R u1 Z804 1),Z4103,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1701,Z2363,Z3199⟩,⟨(R Z1027 u5 5),Z1869,Z2475,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3517,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),(R u6 Z1921 6),(R u121 Z2522 121)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3773,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1307,(R u121 Z2104 121),Z2733⟩,⟨⟨(R u70 Z668 70),Z4040,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,Z2276,(R u120 Z2901 120)⟩,⟨⟨Z875,Z4125,Z875,Z875⟩,Z1746,Z2389,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z368,Z3593,Z368,Z368⟩,(R u7 Z1126 7),(R u7 Z1962 7),(R Z2566 u58 58)⟩,⟨⟨(R Z551 u44 44),Z3835,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u91 Z1370 91) u123 123),Z2156,(R u120 Z2780 120)⟩,⟨⟨(R u7 Z703 7),Z4058,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1572 91),(R Z2326 u125 125),(R u121 Z2943 121)⟩,⟨⟨(R u91 Z929 91),Z4144,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1786,Z2419,Z3319⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3661,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u71 Z2000 71),Z2633⟩,⟨⟨Z590,Z3875,Z590,Z590⟩,(R u91 Z1411 91),Z2209,Z2804⟩,⟨⟨(R (R Z760 u8 8) u32 32),(R (R Z4090 u32 32) u96 96),(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u65 Z1673 65),Z2343,(R u57 Z3117 57)⟩,⟨⟨Z994,Z4166,Z994,Z994⟩,Z1834,(R (R Z2456 u44 44) u64 64),Z3373⟩⟩,⟨⟨⟨Z453,Z3718,Z453,Z453⟩,(R u121 (R u91 Z1255 91) 121),(R Z2059 u72 72),(R u52 Z2667 52)⟩,⟨⟨(R Z628 u69 69),Z4021,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2258,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z824 65),Z4107,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1715 u2 2),Z2368,(R (R Z3207 u122 122) u125 125)⟩,⟨Z1035,Z1881,Z2485,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3545,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),(R u70 Z1935 70),(R u121 Z2529 121)⟩,⟨⟨(R u91 Z506 91),Z3787,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1318 u122 122),Z2112,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z676 70),Z4045,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1525,Z2299,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z882,Z4130,Z882,Z882⟩,Z1760,Z2396,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3610,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),(R u7 Z1971 7),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z556,Z3854,Z556,Z556⟩,(R (R u91 Z1374 91) u123 123),(R Z2166 u122 122),Z2784⟩,⟨⟨(R u71 Z720 71),(R (R Z4077 u32 32) u96 96),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1578 91),Z2330,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z937,Z4148,Z937,Z937⟩,(R Z1796 u67 67),Z2424,Z3325⟩⟩,⟨⟨⟨Z424,Z3670,Z424,Z424⟩,(R (R Z1210 u72 72) u96 96),Z2005,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3879,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R Z2219 u123 123),Z2821⟩,⟨⟨Z778,(R (R Z4094 u32 32) u96 96),Z778,Z778⟩,(R u65 Z1681 65),Z2351,(R u57 Z3124 57)⟩,⟨(R Z1001 u116 116),(R Z1848 u116 116),(R (R Z2461 u44 44) u64 64),Z3380⟩⟩,⟨⟨⟨Z460,Z3735,Z460,Z460⟩,(R u121 Z1261 121),(R u57 Z2072 57),Z2706⟩,⟨⟨(R u6 Z635 6),Z4025,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1479 u125 125),Z2262,Z2846⟩,⟨⟨(R u65 Z832 65),Z4112,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1721,Z2374,Z3231⟩,⟨Z1043,Z1889,(R u57 Z2490 57),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3454,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1054 u69 69),(R Z1901 u69 69),(R u57 Z2502 57)⟩,⟨⟨(R Z471 u66 66),Z3758,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1286,(R u57 Z2081 57),Z2719⟩,⟨⟨(R u6 Z650 6),Z4032,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1488,Z2267,(R u120 Z2887 120)⟩,⟨⟨Z847,Z4117,Z847,Z847⟩,Z1730,Z2380,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3566,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R u70 Z1946 70),(R u52 Z2542 52)⟩,⟨⟨(R u91 Z516 91),Z3806,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1351 91),(R (R Z2140 u44 44) u58 58),Z2753⟩,⟨⟨(R u7 Z688 7),Z4051,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1531 u96 96),Z2306,(R u57 Z2924 57)⟩,⟨⟨(R Z894 u66 66),Z4135,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1774,Z2411,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3635,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1150 71),Z1979,Z2594⟩,⟨⟨Z574,Z3862,Z574,Z574⟩,Z1395,(R (R Z2191 u44 44) u59 59),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z729 71),Z4082,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1649 1),Z2335,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u52 Z967 52),Z4155,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u52 Z1811 52),Z2431,Z3335⟩⟩,⟨⟨⟨Z437,Z3707,Z437,Z437⟩,(R u57 Z1234 57),Z2038,(R u52 Z2651 52)⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,Z1450,Z2251,(R u120 Z2834 120)⟩,⟨⟨Z792,(R (R Z4100 u32 32) u96 96),Z792,Z792⟩,Z1693,Z2360,(R Z3182 u64 64)⟩,⟨Z1019,Z1858,Z2467,Z3388⟩⟩⟩,⟨⟨⟨⟨Z161,Z3491,Z161,Z161⟩,(R u6 Z1067 6),(R u6 Z1915 6),Z2511⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,(R Z1294 u58 58),(R u121 Z2098 121),Z2724⟩,⟨⟨(R u70 Z661 70),Z4037,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,Z2271,(R u120 Z2894 120)⟩,⟨⟨Z863,Z4122,Z863,Z863⟩,(R Z1741 u66 66),Z2385,Z3247⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3583,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u70 Z1951 70),Z2551⟩,⟨⟨Z528,Z3824,Z528,Z528⟩,(R u91 Z1359 91),Z2148,Z2770⟩,⟨⟨(R u7 Z697 7),Z4055,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1550,Z2317,(R u57 Z2928 57)⟩,⟨⟨Z898,Z4140,Z898,Z898⟩,Z1780,Z2415,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3651,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2606⟩,⟨⟨Z578,Z3868,Z578,Z578⟩,(R u91 Z1405 91),Z2200,(R u120 Z2794 120)⟩,⟨⟨Z739,Z4087,Z739,Z739⟩,(R u1 Z1656 1),Z2340,(R u57 Z3111 57)⟩,⟨⟨Z980,Z4160,Z980,Z980⟩,Z1829,Z2435,Z3351⟩⟩,⟨⟨⟨Z448,Z3713,Z448,Z448⟩,(R u121 Z1249 121),Z2048,(R u52 Z2661 52)⟩,⟨⟨Z622,Z4018,Z622,Z622⟩,Z1456,Z2255,(R u120 Z2838 120)⟩,⟨⟨(R u1 Z809 1),Z4104,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1704,Z2365,Z3200⟩,⟨Z1031,(R Z1874 u5 5),Z2482,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3519,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1079,(R u6 Z1923 6),(R u121 Z2523 121)⟩,⟨⟨Z501,Z3775,Z501,Z501⟩,Z1309,(R u121 Z2106 121),Z2736⟩,⟨⟨(R u70 Z670 70),Z4041,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1514,Z2278,(R u120 Z2905 120)⟩,⟨⟨Z876,Z4126,Z876,Z876⟩,Z1747,Z2390,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3595,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),(R u7 Z1965 7),Z2573⟩,⟨⟨(R Z552 u44 44),Z3837,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u91 Z1371 91) u123 123),Z2158,(R u120 Z2781 120)⟩,⟨⟨(R u7 Z706 7),Z4060,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1573 91),(R Z2327 u125 125),(R u121 Z2944 121)⟩,⟨⟨Z931,Z4145,Z931,Z931⟩,Z1789,Z2420,Z3320⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3663,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u120 Z1193 120),(R u71 Z2002 71),Z2639⟩,⟨⟨Z596,Z3876,Z596,Z596⟩,Z1415,Z2211,Z2806⟩,⟨⟨Z766,(R (R Z4091 u32 32) u96 96),Z766,Z766⟩,(R u65 Z1675 65),Z2345,(R u57 Z3118 57)⟩,⟨⟨Z998,Z4167,Z998,Z998⟩,Z1836,(R (R Z2458 u44 44) u64 64),Z3375⟩⟩,⟨⟨⟨Z454,Z3719,Z454,Z454⟩,(R u121 (R u91 Z1257 91) 121),Z2064,(R (R u52 Z2668 52) u56 56)⟩,⟨⟨(R Z630 u69 69),Z4022,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1476 u125 125),Z2259,Z2843⟩,⟨⟨(R u65 Z826 65),Z4108,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1716 u2 2),Z2369,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1037,Z1883,Z2486,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3550,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),(R u70 Z1938 70),(R u121 Z2531 121)⟩,⟨⟨Z507,Z3789,Z507,Z507⟩,(R Z1319 u122 122),Z2117,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z677 70),Z4046,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1526,Z2300,(R u120 Z2909 120)⟩,⟨⟨Z884,Z4131,Z884,Z884⟩,Z1763,Z2399,Z3293⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3613,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u7 Z1973 7),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z557,Z3858,Z557,Z557⟩,Z1375,(R Z2167 u122 122),Z2785⟩,⟨⟨(R u71 Z721 71),Z4078,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1579 91),Z2331,Z3097⟩,⟨⟨(R u91 Z939 91),Z4150,(R u91 Z939 91),(R u91 Z939 91)⟩,(R Z1797 u67 67),Z2425,Z3327⟩⟩,⟨⟨⟨Z425,Z3684,Z425,Z425⟩,Z1216,Z2011,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z607,Z3880,Z607,Z607⟩,(R Z1427 u96 96),(R Z2220 u123 123),Z2823⟩,⟨⟨(R (R Z786 u72 72) u96 96),(R (R Z4095 u32 32) u96 96),(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u65 Z1682 65),Z2356,Z3158⟩,⟨(R Z1002 u116 116),(R Z1849 u116 116),Z2462,Z3382⟩⟩,⟨⟨⟨Z463,Z3737,Z463,Z463⟩,Z1269,(R u57 Z2074 57),Z2707⟩,⟨⟨(R u6 Z638 6),Z4027,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1480 u125 125),Z2263,Z2847⟩,⟨⟨(R u65 Z834 65),Z4113,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1722,Z2376,(R (R Z3232 u59 59) u64 64)⟩,⟨Z1045,Z1890,(R u57 Z2493 57),Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
