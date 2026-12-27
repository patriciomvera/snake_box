import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 13422362629) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 68725718605909)) (node (node (lf 647185) (lf 3375385) (lf 647185) (lf 647185)) (node (lf 10920940892388331929608) (lf 13422362641) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 98531217785703672605851654) (lf 7181492323)) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 125356540198966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315628109) (lf 128108608659657)) (node (node (lf 87421711769747) (lf 3506533) (lf 87421711769747) (lf 87421711769747)) (lf 136351858475160) (lf 120960776315028) (lf 61030076833839))) (node (node (node (lf 1597603) (lf 770110) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 16643981317) (lf 29139809902627) (lf 29139809902627)) (lf 4765294659) (lf 14832804045)) (node (node (lf 1695919) (lf 3326241) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 13134550210374361710628)) (node (node (lf 100615582834835) (lf 3260743) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840803) (lf 116561655005256) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 61030211084331)) (node (node (lf 4093911069) (lf 3342701) (lf 4093911069) (lf 4093911069)) (lf 12819325099) (lf 122609976533143) (lf 1080995317645164718))) (node (node (node (lf 1122439) (lf 3326211) (lf 1122439) (lf 1122439)) (node (lf 1026919682161262724) (lf 12482723847) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 55531042021443) (lf 12913148743045081579550)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 128107668906181) (lf 61029808365639)) (node (node (lf 18143619768329) (lf 3391829) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 138552693194836) (lf 101716973625493) (lf 101716973625493)) (lf 1712209) (lf 68726792478821)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107757) (lf 14564368585) (lf 9445818464107210014896))) (node (node (node (lf 368669) (lf 3326221) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 1966087) (lf 127005875364007) (lf 127005875364007)) (lf 125908377247941) (lf 17248788697)) (node (node (lf 46731190542357) (lf 3391797) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 102266661453876) (lf 3154468903) (lf 3154468903)) (lf 12175328519692063703115) (lf 127558852591782)) (node (node (lf 119309428007061) (lf 3178845) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437260579116744491030) (lf 16107995236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6107586579) (lf 130307900350637)) (node (node (lf 14966595743) (lf 1089543) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 52232909905995) (lf 141303956185273)))) (node (node (node (node (lf 286739) (lf 208915598639164) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 14362001413) (lf 6644080675) (lf 6644080675)) (lf 105015844126878) (lf 68725718556749)) (node (node (lf 385055) (lf 3490073) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 14362001425) (lf 58827831894059) (lf 58827831894059)) (lf 118211393167559) (lf 7181459491)) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 136351656640566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480331) (lf 136905372803301)) (node (node (lf 120407060603027) (lf 3424615) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399019) (lf 1761367) (lf 7449927727))) (node (node (node (lf 172037) (lf 17249050873) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 139271) (lf 55528357437477) (lf 55528357437477)) (lf 5033746499) (lf 16980353181)) (node (node (lf 270353) (lf 3309861) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 10200875032) (lf 1417261) (lf 1417261)) (lf 99135754491495030974873608) (lf 130307766132901)) (node (node (lf 118209782161559) (lf 3424585) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661834789) (lf 126457259802696) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 61030076801099)) (node (node (lf 6241624093) (lf 3342703) (lf 6241624093) (lf 6241624093)) (lf 4094124085) (lf 999917878962077846) (lf 141303419363561))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 14227767303) (lf 56627600613411) (lf 56627600613411)) (lf 55531042086981) (lf 14967038159)) (node (node (lf 5570256915) (lf 3326251) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 12482723880) (lf 11879686309) (lf 11879686309)) (lf 8560226109437932765320) (lf 13208364209916567371846)) (node (node (lf 1261021641035644936) (lf 3539285) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103366442524820) (lf 128657222615126) (lf 103366442524820) (lf 103366442524820)) (lf 14027432137) (lf 68726792478765)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (lf 103916399665325) (lf 119311307448473) (lf 9445818463007429755056))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 1035927981531652230) (lf 16912449543) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8412670172895966150788) (lf 17248755921)) (node (node (lf 83418980732527781374738436) (lf 3522869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 66527500755045)) (node (node (lf 7969822190145161576596) (lf 3162463) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642742935) (lf 16108011622) (lf 105015642742935) (lf 105015642742935)) (lf 46734814781461) (lf 139104396091597)) (node (node (lf 12819095703) (lf 1089553) (lf 12819095703) (lf 12819095703)) (lf 4228309039) (lf 12765570287955625000986) (lf 140754200363192)))) (node (node (node (node (lf 1204357) (lf 17249050813) (lf 1204357) (lf 1204357)) (node (lf 3422904355) (lf 15301640197) (lf 3422904355) (lf 3422904355)) (lf 4228259873) (lf 12839492372788570325020)) (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 15301640209) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127007486173379) (lf 59930162520133)) (node (node (lf 47830836387863) (lf 3490115) (lf 47830836387863) (lf 47830836387863)) (node (lf 131953275011216) (lf 117660227125306) (lf 131953275011216) (lf 131953275011216)) (lf 14832738501) (lf 1117024664621465828)) (node (node (lf 981871590655615122) (lf 3359083) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576050203) (lf 52232641372183) (lf 132507192090799))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 10200743943) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624713411) (lf 1826911)) (node (node (lf 1319057) (lf 3260711) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 109961363914776) (lf 7315234859) (lf 7315234859)) (lf 114912455614661) (lf 129757943210148)) (node (node (lf 118209782210711) (lf 3162443) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464594523139899412) (lf 138551887888456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040730831) (lf 13355938164705535475786)) (node (node (lf 12684861595) (lf 3424627) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 136903762043093) (lf 141303419347177))) (node (node (node (lf 684626317392527492) (lf 3178761) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540137507) (lf 14630469639) (lf 56628540137507) (lf 56628540137507)) (lf 117111478853827) (lf 1004422578034032798)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 14630469672) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 13208364209366475784230)) (node (node (lf 101715094462613) (lf 3473751) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (lf 5839167571) (lf 13429788191944845393964)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 16711884953) (lf 203416228479026))) (node (node (node (lf 1417349) (lf 3178773) (lf 1417349) (lf 1417349)) (node (lf 26940786663433) (lf 327697) (lf 26940786663433) (lf 26940786663433)) (lf 56629748359235) (lf 1153043565163249824)) (node (node (lf 117108257235091) (lf 3473719) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 16107601972) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 66527500754985)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 136355146301546) (lf 855785096552431766) (lf 855785096552431766)) (lf 1531270608053633044) (lf 9298240007368016167116)) (node (node (lf 1318945) (lf 327685) (lf 1318945) (lf 1318945)) (lf 516127) (lf 14967087323) (lf 1153058409375531192)))) (node (node (node (node (lf 1335431) (lf 1153060608667254972) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 15704342533) (lf 11476967587) (lf 11476967587)) (lf 1441185969645944864) (lf 14832853149)) (node (node (lf 1433735) (lf 3522847) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 15704342545) (lf 129204227498147) (lf 129204227498147)) (lf 8486430125394151096454) (lf 57731139018789)) (node (node (lf 84022336846697872777953286) (lf 3342661) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 128655343566906) (lf 3557187603) (lf 3557187603)) (lf 1695823) (lf 1117024664621449416)) (node (node (lf 1946378261) (lf 3178861) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 1540282755446259734) (lf 131407411994799))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 12080021511) (lf 125906229436579) (lf 125906229436579)) (lf 46734143692867) (lf 6376087631)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 119311039013063) (lf 1892455)) (node (node (lf 7896026205551422750854) (lf 3178833) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464594523139899412) (lf 126458065109076) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 14564384921) (lf 141303419314385))) (node (node (node (lf 630801) (lf 3195149) (lf 630801) (lf 630801)) (node (lf 88859811120685952352403462) (lf 15435874311) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377182403) (lf 14967054545)) (node (node (lf 29138736029715) (lf 3227955) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 1966120) (lf 3288719403) (lf 3288719403)) (lf 58829979639883) (lf 131407143297191)) (node (node (lf 119309428007063) (lf 3391835) (lf 119309428007063) (lf 119309428007063)) (node (lf 1396149973036711974) (lf 136354072559706) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 6107619411) (lf 132507057873101)) (node (node (lf 86441664369572614550798358) (lf 3539325) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1135011022429913260) (lf 52233044189267) (lf 3080313))) (node (node (node (lf 1679533) (lf 3162391) (lf 1679533) (lf 1679533)) (node (lf 57727649128457) (lf 12214255633) (lf 57727649128457) (lf 57727649128457)) (lf 56630151012419) (lf 6913040483)) (node (node (lf 99516339658901) (lf 3391803) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 109963377180726) (lf 16040452267) (lf 16040452267)) (lf 6241787981) (lf 57731139051561)) (node (node (lf 50031738707987) (lf 3375461) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297241) (lf 138555109113976) (lf 136901614297241) (lf 136901614297241)) (lf 119311307415701) (lf 9298226494919463764140)) (node (node (lf 10805829789) (lf 12214255621) (lf 10805829789) (lf 10805829789)) (lf 4228341807) (lf 14698504347) (lf 1925339))))) (node (node (node (node (node (lf 286725) (lf 68726792364093) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 13422862408) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 51133398294557)) (node (node (lf 253959) (lf 3408153) (lf 253959) (lf 253959)) (node (lf 10920940892388331913224) (lf 13422960712) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 98531217821735768159698950) (lf 6913024067)) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 102815008792731) (lf 3539301) (lf 102815008792731) (lf 102815008792731)) (lf 136351858458776) (lf 118761551593620) (lf 7449960527))) (node (node (node (lf 873787397950718084) (lf 7382745150) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969251) (lf 16644087928) (lf 55528088969251) (lf 55528088969251)) (lf 5033730115) (lf 16980353237)) (node (node (lf 927837191354318982) (lf 3457315) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120453641) (lf 13134568224772871192612)) (node (node (lf 118207768879251) (lf 3342663) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 117661166649416) (lf 3959840787) (lf 3959840787)) (lf 7449731147) (lf 59930565173323)) (node (node (lf 6241394717) (lf 3162479) (lf 6241394717) (lf 6241394717)) (lf 12819325083) (lf 122060287959238) (lf 1076488969238724782))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 1026919682631049348) (lf 12483354682) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 46734412161093) (lf 14967070935)) (node (node (lf 3422740499) (lf 3195179) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 61029808365607)) (node (node (lf 18143619751945) (lf 3424597) (lf 18143619751945) (lf 18143619751945)) (node (lf 103915996881045) (lf 119861129461846) (lf 103915996881045) (lf 103915996881045)) (lf 1513254010252525584) (lf 59930565189709)) (node (node (lf 1302559) (lf 3473785) (lf 1302559) (lf 1302559)) (lf 8389107741) (lf 16711885013) (lf 8892402629997261095088))) (node (node (node (lf 630813) (lf 3162383) (lf 630813) (lf 630813)) (node (lf 819750800901554310) (lf 1966215) (lf 819750800901554310) (lf 819750800901554310)) (lf 7822338331541218279556) (lf 14832836769)) (node (node (lf 46732801155093) (lf 3424565) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 109963242962996) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 101715631349897) (lf 3195229) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091751) (lf 136354743648356) (lf 105015777091751) (lf 105015777091751)) (lf 1744981) (lf 139104396091621)) (node (node (lf 10671579287) (lf 1106053) (lf 10671579287) (lf 10671579287)) (lf 4228341815) (lf 52232909905947) (lf 141303956054201)))) (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 14362386518) (lf 2886000675) (lf 2886000675)) (lf 860289795624386718) (lf 68725718556701)) (node (node (lf 647199) (lf 3522841) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 14362484822) (lf 58827831861283) (lf 58827831861283)) (lf 127007486189767) (lf 106993846205060452603936802)) (node (node (lf 30238247673875) (lf 3547567) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849709) (lf 138550679928886) (lf 132503030849709) (lf 132503030849709)) (lf 14027432133) (lf 132506789388489)) (node (node (lf 102815008776339) (lf 3457383) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399003) (lf 52232641470535) (lf 13503516619794991923246))) (node (node (node (lf 303109) (lf 17249050865) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 1187847) (lf 55528894308389) (lf 55528894308389)) (lf 5570617411) (lf 139103053717709)) (node (node (lf 401425) (lf 3162407) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 98966247473176) (lf 3288703019) (lf 3288703019)) (lf 12101532526851584983048) (lf 128108474179749)) (node (node (lf 100615985488019) (lf 3457353) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661834773) (lf 128656283091016) (lf 33538661834773) (lf 33538661834773)) (lf 14027448523) (lf 61030076801067)) (node (node (lf 85837127663781805736280084) (lf 3482023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124077) (lf 122060220711062) (lf 132507192074449))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 14228185172) (lf 30239724216359) (lf 30239724216359)) (lf 97926090784102505085681668) (lf 14967038111)) (node (node (lf 82814444134824463330082835) (lf 3457325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685025453) (lf 13422362664) (lf 12685025453) (lf 12685025453)) (lf 8560262138234951729288) (lf 13208364209916567371814)) (node (node (lf 1261025489527685128) (lf 3359063) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101167217803412) (lf 16107880534) (lf 101167217803412) (lf 101167217803412)) (lf 16174948557) (lf 68726792429645)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (lf 103916399665309) (lf 136903762026649) (lf 811091))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 16912539772) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172896167501956) (lf 14564335777)) (node (node (lf 83418980840616371454885892) (lf 3359031) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 125356405981236) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 57731273498697)) (node (node (lf 7969822186296669536392) (lf 3244383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465954168998) (lf 136354877866086) (lf 104465954168998) (lf 104465954168998)) (lf 51132995510293) (lf 139104396091565)) (node (node (lf 14966579351) (lf 1187973) (lf 14966579351) (lf 14966579351)) (lf 4228309023) (lf 12765570287955624935450) (lf 140754200232120)))) (node (node (node (node (lf 1335429) (lf 16980484317) (lf 1335429) (lf 1335429)) (node (lf 6644129827) (lf 15301910628) (lf 6644129827) (lf 6644129827)) (lf 4094042145) (lf 14832853205)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 15302008932) (lf 96218878664867) (lf 96218878664867)) (lf 127008023044291) (lf 59930162520101)) (node (node (lf 47832447000599) (lf 3178821) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 119859250413626) (lf 3691421747) (lf 3691421747)) (lf 15906480325) (lf 1080992019110461640)) (node (node (lf 981886983952629915) (lf 3391851) (lf 981886983952629915) (lf 981886983952629915)) (lf 32439015923739) (lf 1540282755446358086) (lf 132507192058063))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044026257412) (lf 10201653272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13624729795) (lf 52232909938767)) (node (node (lf 1450129) (lf 3309863) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 116558433779736) (lf 3288703013) (lf 3288703013)) (lf 119310502125765) (lf 127558718357668)) (node (node (lf 6715326495144419672198) (lf 3195211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387141674136125476) (lf 117661971955796) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 13893198023) (lf 13355938164705535475754)) (node (node (lf 14832345243) (lf 3473779) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 119311441764505) (lf 132507057856721))) (node (node (node (lf 900799099506311300) (lf 3211529) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56628540203047) (lf 14630838362) (lf 56628540203047) (lf 56628540203047)) (lf 125907571876035) (lf 14967087321)) (node (node (lf 84672462880915) (lf 3244337) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906349229) (lf 15301640232) (lf 15906349229) (lf 15906349229)) (lf 50032947060803) (lf 131407277777095)) (node (node (lf 119307280507029) (lf 3490135) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307680279) (lf 126458467762266) (lf 34638307680279) (lf 34638307680279)) (lf 6107603027) (lf 13429788191944442740780)) (node (node (lf 4228112407) (lf 3441021) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 136903761928345) (lf 2039929))) (node (node (node (lf 1679493) (lf 3195157) (lf 1679493) (lf 1679493)) (node (lf 57727649128487) (lf 1187880) (lf 57727649128487) (lf 57727649128487)) (lf 47834058006599) (lf 1153043565163184288)) (node (node (lf 99516339626131) (lf 3506487) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 136351522422836) (lf 16040468655) (lf 16040468655)) (lf 6241755211) (lf 57731273269289)) (node (node (lf 50029725442067) (lf 3514795) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465886920854) (lf 138554169589866) (lf 104465886920854) (lf 104465886920854)) (lf 12544200348022960848916) (lf 9298240007368016167084)) (node (node (lf 2214846489) (lf 1089576) (lf 2214846489) (lf 2214846489)) (lf 34638576148527) (lf 14832853195) (lf 2072811)))) (node (node (node (node (lf 1597575) (lf 7449862207) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 15704563818) (lf 11476983971) (lf 11476983971)) (lf 175926021586976) (lf 121510733455565)) (node (node (lf 1695879) (lf 3178785) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 15704662122) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489704943750) (lf 59930162274341)) (node (node (lf 84023517438318590189256710) (lf 3162439) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 16107651130) (lf 3959873587) (lf 3959873587)) (lf 5436465223) (lf 1925227)) (node (node (lf 4093878299) (lf 3195245) (lf 4093878299) (lf 4093878299)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 1080995317913796814))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 12080701492) (lf 125906229502117) (lf 125906229502117)) (lf 55530236715075) (lf 6376087583)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 128106595147913) (lf 61029942616163)) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (node (lf 1387141674136010772) (lf 128657088397396) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 16040714439) (lf 16040960235)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (lf 4094074925) (lf 136903762043081) (lf 141303419314353))) (node (node (node (lf 237573) (lf 3244301) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 15436144742) (lf 100617059360931) (lf 100617059360931)) (lf 117111747322053) (lf 17248805081)) (node (node (lf 46730922074131) (lf 3277107) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 16643981352) (lf 3288719399) (lf 3288719399)) (lf 58829979607107) (lf 130857454854342)) (node (node (lf 101715631349909) (lf 3440987) (lf 101715631349909) (lf 101715631349909)) (node (lf 1396149973036711958) (lf 138553095848026) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 5839151171) (lf 132507057873069)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913244) (lf 52233044189259) (lf 25233924200))) (node (node (node (lf 918828892453732484) (lf 3211543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920688686960707141640) (lf 12215001142) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 56630687883331) (lf 7181475939)) (node (node (lf 117108525703317) (lf 3440955) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 116560447045686) (lf 12819226791) (lf 12819226791)) (lf 7315529805) (lf 66527500509225)) (node (node (lf 10404224882845128286226) (lf 3391845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 121510330671253) (lf 1957999)) (node (node (lf 10805829785) (lf 12214902838) (lf 10805829785) (lf 10805829785)) (lf 4228341791) (lf 999920078253801626) (lf 1925307))))) (node (node (node (node (node (lf 548869) (lf 208915598770268) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 14227767301) (lf 2885984291) (lf 2885984291)) (lf 105015844192430) (lf 68725718605901)) (node (node (lf 385031) (lf 3424537) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 14227767313) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 6913024035)) (node (node (lf 7822230220957683957892) (lf 3408193) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 128655075131446) (lf 3288719401) (lf 3288719401)) (lf 13758980293) (lf 132506789404873)) (node (node (lf 120407194837147) (lf 3359079) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 120960574849172) (lf 7449960495))) (node (node (node (lf 1089541) (lf 7382745150) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 16912449541) (lf 55528894275619) (lf 55528894275619)) (lf 5570601027) (lf 14832803997)) (node (node (lf 1187857) (lf 3178789) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 16912449553) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101532530700077023300) (lf 13134568226422339960868)) (node (node (lf 100615985504407) (lf 3375433) (lf 100615985504407) (lf 100615985504407)) (node (lf 92484965266054652776169490) (lf 119860189937736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6375989319) (lf 59930565173291)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 122060287959190) (lf 141303419363565))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 13422362631) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 14967070927)) (node (node (lf 5570224147) (lf 3260715) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 12080021544) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769540) (lf 56631493189671)) (node (node (lf 10330320810210796666888) (lf 3473749) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 846777897163456660) (lf 125358687682646) (lf 846777897163456660) (lf 846777897163456660)) (lf 132505178595529) (lf 59930565189677)) (node (node (lf 2214846491) (lf 3506553) (lf 2214846491) (lf 2214846491)) (lf 68723570810925) (lf 14564368537) (lf 9445818464107209818288))) (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (node (lf 1035923583015338118) (lf 16643981319) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8412634141899923931268) (lf 17248788689)) (node (node (lf 46732801187861) (lf 3473717) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 116560312827956) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 130857387475110)) (node (node (lf 119309428072601) (lf 3277149) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015777091735) (lf 138553766936676) (lf 105015777091735) (lf 105015777091735)) (lf 51132995625029) (lf 132507057823949)) (node (node (lf 12819095707) (lf 139269) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 52232909840411) (lf 136904835801273)))) (node (node (node (node (lf 548899) (lf 1711436585126035516) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 14630469637) (lf 3422871587) (lf 3422871587)) (lf 4228358193) (lf 12839352759550854397980)) (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 14630469649) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023060679) (lf 1876069)) (node (node (lf 47830433718291) (lf 3359043) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318457409680) (lf 109963645616186) (lf 97318457409680) (lf 97318457409680)) (lf 14832771277) (lf 136904835899593)) (node (node (lf 120407194820755) (lf 3506535) (lf 120407194820755) (lf 120407194820755)) (lf 33539064422427) (lf 52232641470487) (lf 132507192090855))) (node (node (node (lf 565253) (lf 17249018097) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 1105937) (lf 55528894341157) (lf 55528894341157)) (lf 97322144410151951708749891) (lf 139103053717661)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 100065759117336) (lf 3020251173) (lf 3020251173)) (lf 12101532530700077023240) (lf 130307497435301)) (node (node (lf 118208171532435) (lf 3490121) (lf 118208171532435) (lf 118208171532435)) (node (lf 29140480991253) (lf 16107765832) (lf 29140480991253) (lf 29140480991253)) (lf 14027448519) (lf 61030076604459)) (node (node (lf 10805813403) (lf 3359091) (lf 10805813403) (lf 10805813403)) (lf 4094124061) (lf 14564384981) (lf 132507192074417))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 14362001415) (lf 56628003282983) (lf 56628003282983)) (lf 97926681079912863791333380) (lf 122610245099727)) (node (node (lf 10134659219) (lf 3522861) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 14227767336) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769480) (lf 13208337187768711561254)) (node (node (lf 1261025489527668744) (lf 3408215) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103366241058964) (lf 136353804124246) (lf 103366241058964) (lf 103366241058964)) (lf 16174948553) (lf 68726792429613)) (node (node (lf 2080595991) (lf 3375485) (lf 2080595991) (lf 2080595991)) (lf 139100906021045) (lf 16711885001) (lf 811059))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 10200743953) (lf 22542605918217) (lf 22542605918217)) (lf 1630279) (lf 1153043565163249872)) (node (node (lf 86321931657363) (lf 3408183) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (lf 1053962173263995074) (lf 57731273498665)) (node (node (lf 7969822190145161576584) (lf 3277151) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954168982) (lf 138553901154406) (lf 104465954168982) (lf 104465954168982)) (lf 1531274456545771588) (lf 139104127590605)) (node (node (lf 14966841503) (lf 10200743941) (lf 14966841503) (lf 14966841503)) (lf 516151) (lf 12765561280206010400794) (lf 136904768684216)))) (node (node (node (node (lf 1597573) (lf 16980484285) (lf 1597573) (lf 1597573)) (node (lf 87650737709102135901454371) (lf 15435874309) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 175926021685296) (lf 14832853197)) (node (node (lf 1695889) (lf 3490077) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 15435874321) (lf 102816082665643) (lf 102816082665643)) (lf 127008023109831) (lf 55531981545509)) (node (node (lf 47832446984211) (lf 3195205) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (lf 15906611405) (lf 1117020816129425608)) (node (node (lf 1286173) (lf 3441003) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 1540282755446358038) (lf 132507192058031))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 327687) (lf 99517413499043) (lf 99517413499043)) (lf 111063963566275) (lf 6376087639)) (node (node (lf 1712273) (lf 3375401) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 117657945423896) (lf 4094042157) (lf 4094042157)) (lf 128106595147973) (lf 129757741613220)) (node (node (lf 7895918115861830975622) (lf 3293515) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387141674136125460) (lf 119860995244116) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14966972619) (lf 13355938164705535279146)) (node (node (lf 10805813397) (lf 3506547) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 14564384969) (lf 141303419347153))) (node (node (node (lf 237585) (lf 3227913) (lf 237585) (lf 237585)) (node (lf 88858040197222780681601030) (lf 15301640199) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 117111747289283) (lf 14967087313)) (node (node (lf 1220629) (lf 3309873) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 15435874344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979623499) (lf 131407277777063)) (node (node (lf 101715631349911) (lf 3539287) (lf 101715631349911) (lf 101715631349911)) (node (lf 30239992635415) (lf 128657491050586) (lf 30239992635415) (lf 30239992635415)) (lf 5704933443) (lf 132507057873125)) (node (node (lf 6375596055) (lf 3473789) (lf 6375596055) (lf 6375596055)) (lf 139100905971869) (lf 9150562459341049888920) (lf 25233924200))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 12080021521) (lf 26940786647049) (lf 26940786647049)) (lf 56630151028807) (lf 1153043564894748832)) (node (node (lf 117108525670547) (lf 3522871) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 138550545711156) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 66527500738633)) (node (node (lf 50031738724379) (lf 3260771) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974297) (lf 16644964472) (lf 101717107974297) (lf 101717107974297)) (lf 1531274456545656852) (lf 8855504637150434525356)) (node (node (lf 2214830105) (lf 12080021509) (lf 2214830105) (lf 2214830105)) (lf 34638576148511) (lf 14832853147) (lf 2072795)))) (node (node (node (node (lf 1335443) (lf 901214) (lf 1335443) (lf 1335443)) (node (lf 93469629776035) (lf 1966085) (lf 93469629776035) (lf 93469629776035)) (lf 175925887369248) (lf 139103053766869)) (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 1966097) (lf 129204361715875) (lf 129204361715875)) (lf 1646665) (lf 13134568226422340206660)) (node (node (lf 84023517546408279781031942) (lf 3211591) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405347) (lf 136351925076026) (lf 3691405347) (lf 3691405347)) (lf 6376005711) (lf 61030211084387)) (node (node (lf 6241361947) (lf 3244397) (lf 6241361947) (lf 6241361947)) (lf 11584834533905444192282) (lf 122610110881943) (lf 1080995317913796782))) (node (node (node (lf 319495) (lf 3260675) (lf 319495) (lf 319495)) (node (lf 810742502000967812) (lf 12214255623) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734412128323) (lf 6376054863)) (node (node (lf 3422724115) (lf 3506473) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 128653061865496) (lf 7315365933) (lf 7315365933)) (lf 119311039013061) (lf 61029942616135)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447589) (lf 16107864148) (lf 103916265447589) (lf 103916265447589)) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 3408249) (lf 14832345237) (lf 14832345237)) (lf 4094074909) (lf 119311441666201) (lf 132506789224625))) (node (node (node (lf 368645) (lf 3260685) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 15704342535) (lf 127005338427555) (lf 127005338427555)) (lf 125907840344261) (lf 17248805073)) (node (node (lf 46732801122323) (lf 3309875) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 16912449576) (lf 4228259887) (lf 4228259887)) (lf 12175256455500821782594) (lf 130857454854310)) (node (node (lf 119307817394325) (lf 3490139) (lf 119307817394325) (lf 119307817394325)) (node (lf 1396146124410372118) (lf 126459138850916) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 5839151123) (lf 139104127639781)) (node (node (lf 10805829783) (lf 57349) (lf 10805829783) (lf 10805829783)) (lf 1135011022429847708) (lf 52233044189211) (lf 25233924200))) (node (node (node (lf 253969) (lf 3227927) (lf 253969) (lf 253969)) (node (lf 10920940892388331929636) (lf 12482723857) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 56630687948871) (lf 6778806339)) (node (node (lf 117110136316053) (lf 3506491) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 117659958689846) (lf 16040452263) (lf 16040452263)) (lf 6241755205) (lf 132506789404901)) (node (node (lf 10404368998033204142098) (lf 3424613) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717040857240) (lf 120960776315076) (lf 7449960551)) (node (node (lf 10805813401) (lf 12482723845) (lf 10805813401) (lf 10805813401)) (lf 4228309039) (lf 1810525) (lf 1794235))))) (node (node (node (node (node (lf 286727) (lf 208915598770236) (lf 286727) (lf 286727)) (node (lf 3422855203) (lf 14228168788) (lf 3422855203) (lf 3422855203)) (lf 105015844192414) (lf 68725718605853)) (node (node (lf 647175) (lf 3473689) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 14228267092) (lf 58827831877675) (lf 58827831877675)) (lf 127007083520195) (lf 7181459523)) (node (node (lf 7822230220957885309060) (lf 3440961) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 16107618358) (lf 3288703017) (lf 3288703017)) (lf 14832738507) (lf 136904835915977)) (node (node (lf 102814874558611) (lf 3408231) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399027) (lf 990910679573102740) (lf 7449927759))) (node (node (node (lf 73733) (lf 141304224751857) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 16912523388) (lf 29140078370853) (lf 29140078370853)) (lf 6644342851) (lf 16980353229)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 16912621692) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101424440460528091144) (lf 130307766132933)) (node (node (lf 118208171548823) (lf 3408201) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 125357748158536) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 59930564976683)) (node (node (lf 6241361941) (lf 3309935) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 118761685827734) (lf 132507192107217))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 13422878792) (lf 30239321546787) (lf 30239321546787)) (lf 55531042054213) (lf 14967070879)) (node (node (lf 3422773267) (lf 3309867) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 12214255656) (lf 15906218155) (lf 15906218155)) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 1261025489527685140) (lf 3490133) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103366442524836) (lf 126458199326806) (lf 103366442524836) (lf 103366442524836)) (lf 16174948559) (lf 68726792478797)) (node (node (lf 2214846487) (lf 3539321) (lf 2214846487) (lf 2214846487)) (lf 68723570810909) (lf 136903762026697) (lf 9445818464106941382832))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035927981061849222) (lf 16644104312) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8412670170696942895236) (lf 17248788641)) (node (node (lf 83417800140907063963435012) (lf 3506485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 117659824472116) (lf 4228243495) (lf 4228243495)) (lf 120410416439491) (lf 1908841)) (node (node (lf 7969714099905612644488) (lf 3342685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107859607) (lf 128658296356966) (lf 101717107859607) (lf 101717107859607)) (lf 51132995624981) (lf 132507057823917)) (node (node (lf 14966579355) (lf 1187845) (lf 14966579355) (lf 14966579355)) (lf 516155) (lf 12765570287955625001034) (lf 140754200363224)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436585126035516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644097059) (lf 14630821978) (lf 6644097059) (lf 6644097059)) (lf 4228358177) (lf 12839492372788972978204)) (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 14630920282) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393151171) (lf 57731139264549)) (node (node (lf 30238650343447) (lf 3457347) (lf 30238650343447) (lf 30238650343447)) (node (lf 131953275027600) (lf 116560715481146) (lf 131953275027600) (lf 131953275027600)) (lf 15906513101) (lf 136905372803273)) (node (node (lf 837756402579759250) (lf 3539303) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115739) (lf 47834326425623) (lf 132507192090831))) (node (node (node (lf 1122437) (lf 141304157634800) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 1187975) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13356277955) (lf 9298154428528259072156)) (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 102264782405656) (lf 4094009387) (lf 4094009387)) (lf 12101532530700077006856) (lf 129757943210180)) (node (node (lf 118209782145171) (lf 3539273) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661720085) (lf 136352864600136) (lf 33538661720085) (lf 33538661720085)) (lf 14966989007) (lf 58830516477995)) (node (node (lf 10537361557) (lf 3391859) (lf 10537361557) (lf 10537361557)) (lf 8389107771) (lf 119311441764553) (lf 141303419363537))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 14362402902) (lf 56628540153895) (lf 56628540153895)) (lf 97926681115943859833552900) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 14362001448) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443753096) (lf 13208364209916567142438)) (node (node (lf 88520954929301) (lf 3424599) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163456660) (lf 138552827412566) (lf 846777897163456660) (lf 846777897163456660)) (lf 8855378520966094717072) (lf 13429720636300764741676)) (node (node (lf 4228112411) (lf 3391869) (lf 4228112411) (lf 4228112411)) (lf 139100906021037) (lf 14564270233) (lf 679987))) (node (node (node (lf 1286277) (lf 3490067) (lf 1286277) (lf 1286277)) (node (lf 57727112241189) (lf 10201735192) (lf 57727112241189) (lf 57727112241189)) (lf 47833655337027) (lf 999920078052524192)) (node (node (lf 99516071190675) (lf 3424567) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 128654940913716) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 66527500755017)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167352037526) (lf 16108044394) (lf 101167352037526) (lf 101167352037526)) (lf 1531274456545771540) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 10201636888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 516143) (lf 12765570287405265141786) (lf 1153058409375531192)))) (node (node (node (node (lf 1204359) (lf 16980353213) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 15436128358) (lf 11208532131) (lf 11208532131)) (lf 175926021685280) (lf 16980353243)) (node (node (lf 1302663) (lf 3522845) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 15436226662) (lf 102815948431523) (lf 102815948431523)) (lf 7896134315035445444742) (lf 59930430971941)) (node (node (lf 47832447049751) (lf 3227973) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 126456320278586) (lf 3557187619) (lf 3557187619)) (lf 8707854109071898132676) (lf 1117024664621465800)) (node (node (lf 2214830107) (lf 3457387) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 1540278906820018198) (lf 131407411994831))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 1105960) (lf 125905692565667) (lf 125905692565667)) (lf 1613893) (lf 52232909938719)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 119856968712216) (lf 7315267629) (lf 7315267629)) (lf 110514274869385) (lf 1062977070777794724)) (node (node (lf 7896026202252887867526) (lf 3342667) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1387137825643986964) (lf 125358553464916) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040714443) (lf 13355929156955920744490)) (node (node (lf 12684894365) (lf 3539315) (lf 12684894365) (lf 12684894365)) (lf 68723570860077) (lf 16711885015) (lf 141303419347121))) (node (node (node (lf 368657) (lf 3178765) (lf 368657) (lf 368657)) (node (lf 88859811084653856798556166) (lf 15301927012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907840311491) (lf 17248805085)) (node (node (lf 15944596496403) (lf 3195187) (lf 15944596496403) (lf 15944596496403)) (node (lf 1433647) (lf 15704342568) (lf 1433647) (lf 1433647)) (lf 50033081278531) (lf 128108608413863)) (node (node (lf 119307817394327) (lf 3359067) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638307581975) (lf 16107913306) (lf 34638307581975) (lf 34638307581975)) (lf 5704933395) (lf 139104396091627)) (node (node (lf 6375858207) (lf 3506557) (lf 6375858207) (lf 6375858207)) (lf 851282596235411612) (lf 1794139) (lf 25233924200))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 57727649128485) (lf 12080783412) (lf 57727649128485) (lf 57727649128485)) (lf 56630687899719) (lf 1153042465383121056)) (node (node (lf 117110136283283) (lf 3359035) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 66527500738601)) (node (node (lf 50031738740763) (lf 3342691) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 16913399932) (lf 136901614297269) (lf 136901614297269)) (lf 121510599237829) (lf 9298240007368015970476)) (node (node (lf 10625473221738958618640) (lf 12080685108) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228341815) (lf 14967070923) (lf 2072763)))) (node (node (node (node (lf 1597587) (lf 901182) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 1966213) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 121510733455517)) (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 1966225) (lf 837765199746654370) (lf 837765199746654370)) (lf 57729259987013) (lf 13134568226422340206628)) (node (node (lf 87421443301523) (lf 3227975) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691405331) (lf 138550948364346) (lf 3691405331) (lf 3691405331)) (lf 7449747535) (lf 61030211084363)) (node (node (lf 2214830101) (lf 3309933) (lf 2214830101) (lf 2214830101)) (lf 12819341499) (lf 119311441649815) (lf 1080995317913600174))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 12214919222) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530505150531) (lf 6376054815)) (node (node (lf 5570207763) (lf 3522857) (lf 5570207763) (lf 5570207763)) (node (lf 90673421238059478307651620) (lf 16107372568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035269) (lf 61029942616103)) (node (node (lf 13745439023113) (lf 3375445) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 136353669906516) (lf 103916265447573) (lf 103916265447573)) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 14832607389) (lf 3424633) (lf 14832607389) (lf 14832607389)) (lf 8389107765) (lf 136903762043033) (lf 9445818464107210014928))) (node (node (node (lf 630789) (lf 3293453) (lf 630789) (lf 630789)) (node (lf 127005875298467) (lf 15704580202) (lf 127005875298467) (lf 127005875298467)) (lf 125908377215173) (lf 14832836817)) (node (node (lf 29139004497941) (lf 3375413) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 100067638165556) (lf 7449485359) (lf 7449485359)) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 101715094446217) (lf 3539291) (lf 101715094446217) (lf 101715094446217)) (node (lf 1396149973036613654) (lf 128658162139236) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6107586627) (lf 130307900350669)) (node (node (lf 12819112095) (lf 1105925) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 51133398278171) (lf 141303956185305))) (node (node (node (lf 385041) (lf 3277079) (lf 385041) (lf 385041)) (node (lf 10920940888539839889416) (lf 12483436602) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 98530627489893313900199942) (lf 6778806307)) (node (node (lf 117110136348821) (lf 3522875) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 119858981978166) (lf 16040583343) (lf 16040583343)) (lf 7315497029) (lf 136904835916005)) (node (node (lf 10404369013426366930962) (lf 3457381) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136351858475188) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 725166411895472272) (lf 12483338298) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228309023) (lf 51133398294605) (lf 138554170359994))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c1ab824f183e2852490c6f118222852002c331048a0734084805b13ca00ac013800113ba001408989f9124228845f48283116e21144708c1713fa05ec5fd888f06e61464616c83707c2219404782e9103d305e5fc8c2b13e92fa612289f908220b6c5fc89f500b6279400089dd17d2023c4328837111e05ec18a8413182e302e1ca8c07909e23da5f4c51917f62fa44fe4bfb97f60dca490c02b004e301c0028113039a016c4f280030002277416d892113fa05ec447883710ca22b43ee808f04b226ec427894b18321ff45064bfb93ce277c20184010145248616d800502260cc409d89df13ce009402881cd00be016c4f2802d005600a4013800113ba2484047886310ca20cc41b8939111e1f740be89bb137a270c2ac884f108a212447b894112f624ac2088413072a28742a187cd095e15c43508a01140a28442a685c117f524860e689210822104c3ee89bb109e23dc4a58985072a1f343e78c2492430b6c02d80030002277412c88ad106e223c3ee817d13761564319884f1296247e2c98527103900161988245039a042402d802b004e00044ee891f13f2047443d887d10fe20dc41d883f111e219c458892102f600145108bf913ea30ac4708845116e302c1414c2b862a30a60158029066d302e1228be997f227d418a8413182e213c2088be8981328045fec48d1815001650489e50056009c4ee8005049a023c5fe8c078506300660388ba97fb1f744dd89bd1386213c422884911ee25044bd892b17d62804208813b13be279c0128051005a00ac0148413072a28743e687cf0b6a15343508571142228145fdc70b17ef117c267400594120914016802b004e001400189dd142a09641c6808d05b62804241828309560e4445e491f849e247c5fb8a2097d323dc209839497cb1bfc3f3491f82120734122824b049e2854504838d140230244f2802d004e00144ee808f10ce20ec48f87dd09062714462c4ab0723212c496438d805a00ac0148be9091a26f46058845140a25044bd85710f961a846004331848a0734084802b00520b845f2839107260e344628bfb049e27e45fe86f114422fe44fa833111c221144828414984f171c3f34bfd93f207345f2838d072604245fe4c2588fa164c29486c897f723140e682e117ca0e341c98391048a042402d89e5000600044ee8a1517f627e412c88ad115e22c441b883b107e223c433887f02fa023c08e863317fa308e37386dd18431dec4124bfd805600a40138283116e22ec422884911c2270c5fe4bfb942a09140898bfb0dce307e36e8c158ef6207a608c6e70df6280424686e097f7282450a89e5005a00ac013800513ba0a0c45d88bd1092212c4e1892d17d228045f584ab011e120c4338bef9372247a5f4cbe917f523160e682e117ca0e341c98391048a042402e805b13ca000c00089dd04e623140be8bef13f230445048559182a305c427894b135a30640478865106e230c1478c1d8d021f4260dc477095530662ac863308fa164a60bc02b0052237c4dd8bfd86622ff44fa4c1585c2279400189dd04b222bc41d8867011e18cc4104c1388da1b82608c2e100ba2794001800113ba162408e887b10fa21fc41b883b107e230c43388b1051e023c12c877f103d303e23686c897df016c0e6800105c22f941c9838d118a05f4139810913ca00b40148027000a2774089824f141228545fb8a2117de023c433883b123e1f7424189bd138621144248941125612ac500848d18162814606c5530ae1302e2d785a698132fac4958c07909230164e187da9807213c4dd87da9803284438086e097ff1f6c5decbbd11c12fde5048bed97ee28525f5c02d004e2faa5f3c5531409231613982e1048a042402e89e5000627744478893106e20fc432887b115a2314047828f17da27d45f789f917ce261442789bb17fb2fe45fdc7dd14412fe61bb836e97df09cc122802d004e044c1278a09142a2fbc5008bf714421f744e1884912562faa5fbca1d17eb16dc5f9c70317e320b43f34bef891a2e4450e877b0e0a1b8a5f6c245005a00ac01480270662237c470884f108a261449389bd17ce044c1278a09142a1f6c5108be914022fae255851b095d2fa624687070dc12f9e001800113ba047412c847d0d021dfc3644be580ba016c001800102f60a344498be3934a23125f0c315076a0cca5efc313049e0cdc36688df17bb276c4c24bdb888e1a825ecc6790d3d2f5e2a987d097ab16c42d24bd385b20a325e8c6b30d62144c3b3807a979f1acc358851308c52f1e29d8bc6979b25044bd85710d42035410f834c979719ec3a087309793276c4c84bc785fe028a5e2c67b0e712f0e4c28bc193b622d25dfc97b177b27444de4bbb86b21b2c5dcc8f1131726ac4c5425384a2094c5c5cb8b001d2ede10f86b4976b110434e4bb3909225fa5d8c11306b52ebe127835897532ea44a54bad908a238419a4bab908a25042b74ba9909e24fa5d3c6e70fcd2e96007822d1731216603381f710b2272c44e4ba390ca2e86033883710b12e7e41980dd173b20c40074b9b801e2e6603388311392215a5cbc359172b26ec5c9c9db11d52e461fb881e971f0efc4034b8d891a168a5c5c08f106a272c4324b8990ca023a5c3c805170b211c4e94b83935a276c4dd4b818252169a5bfc0fd0b052df607e834a96f72dd45b086e916d1) (ReplayFast.packedGroup 6 0x1b9c2d3846d005a009c49584ab197a2802683c42f093133fe67f89f89a0b1e1c40e4d0388da16aa680c3770fd933fe1bb89f499fb33a44584cfb8eca01ea67cc9c704fe22fe42688be99ef1d543e14c8193ce277c1308c809173270445c4c819902028a663ccf5101131ce6268bda800b00146398cc7144122c6016802b116133ae122837299cf117c3574cc98ed23322639c00518e6044c4fc810919d60f8464c8ce713e933d65c288e299cf339c1c583bf186330c44fe48c5918a2632679cb85128533ae0e6800519d631ca678c6790d9133be33c86cc99db327c5024bed8056009c5fc8377048a2fb2675c027005205344428847120e33aa652cbf9048a3292675c41b00b6279400089dd1042207c31e863505be32aa674cccb116d31ce0028cc718e5338624686da998f00a40138cc698e7016c0e6800113ba31cc1a8811d10f620dc447817b000a04245108ce107c20e2c64c89f519cf00ac0148027029a0cec66a888299c3288402d81cd000227746398351023a21ec41b888f02f628240028ce099cb0bec0514ce18052009c0a68883110a211442388e1120e30ac4fa8ce119c716dc66d4ce1882e0ebc4148a2499bf1c0c3f34cdd8c721e0c4124cdb86ee1faa66cccd51209335e28f881c99ab27444704cd38dde1f6a668cc0d141a333e32185a4999b249c665c9d112f533263b5807a998f1f64662c14d19872714660c973111131ce6398a08996332c43eb4cbf8e1e1f9a65ec7e70e1e287265dc42f0af932e63be86d0996f116c2be4cb591d6276c4814cb3908e26fa446c9c9111932c64df89c1120d32be3818a15049e27c2639c9f9000a00a40138c730299329e4108529103d31ce444884b138a220c42289411102213c4758109005a00a463983ed10420d643ec86310f9e28842b88bd5140931ce0e6835718e6329c5124cad8b6e1692653c885108e241c02d89e50002277420b841b075e0b6c4fe817b111e20dc3fd88651432023c3c1881e98e7222442589c518e61f6451085b7194d32ae047817d10ca32a64e5888e994f1f9c64dc9f1192f093c50a8703143931ce4158a1c97db329c3f44ba78c6a2082002cba7022627e40028109192e104420783e1005600a40138c730fb2288464c89f50676238442288b717d931ce015802718e5325e5d3811313f200140158029192e288464d8a25187a32944fa8ca9077e0cea654c02b004e23844738845109622dc4a38c9f140a170c3f38ca78dce328a64fc02d0052327264dc02b0052326c6538c9f13e9329e4148ca5805a00ac014802706ee1fac3f485c30dce28142a885711282211445b8ca384fe27c2650c46100f5327e19d83a90fee27f264dcc9b13e132762a885709937239c425894711c2211445b8829005a00ac014802704fe1b9c41087e70b1a170c2b88a0499330ddc1b64c97974e073402f805b005a00a400087d9137a21144a089cf1042163431a8571141a05f444688330ffa1fd44b089fd144a183464ac3af1011324e472827f1923212445d4c8f8fa2237c4ed89ac8edf1dbc03d4ba7974e073402d800113ba0f9c1f6817b023a223c4e5887a991b124c2d54c8b901232264de8c8793a2273a639c9c3109222ec5f6c27b13e12e9e5048c73144200140e6810900b600044ee8bed13f2047443d8837111e2e9c0bd4c858b621fb25d3cba713e1320e2d887ea974f00ac01480270b6e320c4fa8315066e238442288b7187a2e9c13f4c8386ee320a606c02d00523032641cc3d0fd5320632585a4982316c43f34bed93e230445f64c7f8dfe1fb2608cc7f0dce304263fc02d005600a4013827f116a22dc427884511d626144a083590f9a1f3c366857108da28142d885a698fb16ec3f34c7b9726237a639ca09000a31ca63cc6310b4931de4f88c758de231ba639c9f118de1b9c37886fb142a28042468c71982a1b6a637c02b004e31b6600827e86630cc445d4c6b8c9e16aa62fc9e513ba208440f852918bd315e62b894098d316b42d28c678c62208260fcc1f11d531963bd86dc98c716b42d24c6190ca317e3c4808e91d321344744005800a27c262ec5b717e1316e19b8c5991c2315e4228c55937a1f62629c9bd13a2238419b4c519096251a627c845124e12ac23685a6989b15c4625c97f13562512624c947188f25cc4734c45924e310e4e8894098831a8461fcbb311c930f64168a1c98771d8c3584c338cf230ca61cc02d004e0e3450087db138621244958c13982612aa61bc6c9186b2f744dd4c33805a00ac616c6a1182f2efc3ed4bfb88ea1b22458c6790d4120fe49583319356270a002c245039a04241988005107e044c4fc88b114422fec28c824500b6279400089dd182e05ec4478c2d06e530c63fb8a24982f2fe460b89f497f72fe44fa8bfb13fa305e1d48c17062a237c42788f7072a0f841b948b18dce09143788a150dba1dec458800318470b9c40f4c1f909e2fa64dd87d88007279400189dd011e096443388af937222ba458c6f1142a27e437382450df62804370848b17f627f431e83e7184520fe0028331048a0734084805b13ca00044ee8a09124228845f489f9023a2fe443d887d10fe27d441b883b107e223c43388b102f60c5461588df109e23dc60f808f05ce30be1d48394983f09144908a210dce000c4ee808d04b230463798a1d140216ec5f84be9848a)) (q (ReplayFast.packedGroup 6 0x44f6837513f227c4084802b004e129c3ed88e113862854424838d0c9f22ec122827e894f00044f685bd13e220ec08486e7094e1bc45028a1d142a12343ec86db137a1e5442289410c9d238641d89f10056009c1278c6c917b26f442288e1117934ae3e482f30f7d34a639f86a51421349e4de87d49a4b32cc3ea4d23935624aa690c649091216a268cc7930db5130e41d84c313ea00ac01487d9137a287442288e106760efc4158a2498b700ac014831318b531be1f0882098731cfc35749218dce00ac013837513f227c413f824f143a1bf450a44c392421b9c41d800113da00b401384c30fba26f44e18845109225044958c39193e28142e48a01183612ac50a846d143a1ea44f88c6f1a1b09143724c399a32130e49086e71076130c5028c3918eb344464f4c399242282463a8c391a1a27e2261c921000227b408489e713be009407e8c7502d6160c261805298eb1b9c41d87d713862124495800113da00b4013837513f227c463a8c6f143a285412287a90e0a2804255846d0dc9347e3118d1d88be161a490c921107600044f68d190fb226f44228941193e17145024d1b94321d045084c1b805a009c3778c1a9a3300044f685b91411345e16f841a9a2b1f6464f8d13988626f2688c9470fae212c4e24921924220ec00089ed021234444fc836d07c230e450487d9137a26fc42288471282241c64f8a0501fa05a41a481f1074e105a61cc10906de0db417d883b1872281462b864f93ce277c6068a0d0b4e1694327853901453446490883b000227b408489e713be00943ec89bd108a25046868c9f140a03f40b58053000227b441d87d9137a21144a08d0d193e281407e89f118ea2854687ccfd19ad34360848a090b4a342e3188c96987300044f6810913ce277c01280fd02d6160c2d384b700a5248641d800113da00b4013837513f227c44908c750fb228544de89c3108a21244a0892b19fa30e45048c9f140a17246854c39907600044f685bd18721bec5004921907600044f689f106ea27e4016802718ea1f6450a89bd138621144248941117624ac4908a09193e281407e8cfd19ae342e50086fb095631bc684c46d19ff09143714cfd8ef633b61f6881e99af32f450886f718de326e12286dc924320ec0848c391242091464d85a6987320ec0848c6f048a30e2668c6f7142232f622f8582995f0dec3f54ca586f61fa2462c8c50d9130f6122836e9813213c4a5859291ef16fc3f6483b944230f400089ed107627d46528a0918121fa43f588f7195d3026015802906f227e44f88313066e23844738845109622dc4a38c090fce32be2e58cec994b00044f685bf0fd600044f685bf107627d4015802906f227e44f88313066e238442288b70fce302601580270dce302261ecc3d1441328e1b789f8992f0fb44104c818056009c12786f304fd31a64e0894e97871b345e1827e989f2ea42c9498593b6252a41dc83b000227b41bd8109187a1fa43f585cb140a327c4a08945108a2124627898513f123de4a2884912fe23da604cc9704fd20ee504800113da0dec2df87ed021220ec4fc8bf9048a302262fcbdd12f13026373802b004e27c413f88b7108a25ec47bca1d11631b9c3818709081f103c50a483b93e22874373802b004e32bc381870904fe285467e8a10881f22c4508400588ee1b22000c40f144200043ec89bd108a250464f8a05139e26ec42788f7022627e4002813b021220ec1f08821103e18d450687f50ffa1fe451289fd14320ebc4038bed8e420e6241dc9e713be00941b9824513e2014463786fb0dee1b9c50e8a01142217042a68bf6894f1bc437d8c088003129c2078a2117da27e45048109005a00a4013800113ba1f644de89c3138a2114424884b128224ac444814d03e2071c08e887d1076219c62f8a1518d228142ba8cd1181a17f42da8a0d1402190c65144a7881e28845f689f91412042402f89e5005a00a4013800113ba1f644de89c3138a2114424884b128224ac444814d038e047443c887d106620ec49c886718be28546348a0519a216d432d8a010b5611b4253854318ef147466b4c6998d216b41f085a506e619246404c5f98be0f841b9824518ed25a64e48968994716ac339846d0a82129a604cc09142931d61278c74993700ac0138c7504fe285437d848d14012fb6207810f02122884504802d00521f644dd89bd109e2114475894117da16b45028571181a1f3c4f289dd07da207c41083590a5219041748c3192e221b6047884310d92fb651087d9137a21144a08a0907da33446348a04930b22ec5f6492d876a0e5a443c98513b62492207c109081e044c4fc8111187a221c01580290b86281465289f5193e251c42588e7117b0cec1df83a91861221e4fc888703e2336c4fa802d005600a401387e7197a1b9c50089f119360a0c45b88bd108a212c4708941125a0cec25783bf0a82289433b85fd0c4615d45024c9b8dce00ac01484130676287447287030e12212450a8a1112fe22c2443c027005205344438849125622ec016802b0fce32f43738a0113e22fac255827f05060c1423b8002881f28242db840e989f22dc01580270dce326c651440f8212282461e840f140a32f450087e70dce33440168027189e2502207c02b0052009c5ea86310fd63424424888711ca0534410840f07da0cec67f4d098fce) (ReplayFast.packedGroup 6 0x367e1f1835a9b030e9c2ce8589139e17f46c08a9f016a02c404a8091105619cc6cdc7f50ca136562ae8dae9b0336b454d4b99844608a451589e7014a170454180490876053400781f517312f366c78aa30b3a29cc37b822b14ee25ec4a0821f153601a44f58a870aa2369c5e68d9f06960d1c22380d5074e2a0c2b785cf14de040c05b87db137e2714423884b120e22246cd4bcd953625044d789cf14e608a4111822b14ee363c2ce897b15461bdc5438da70cf6154410f8a2b13ce029403489eb1b6a2a9c6c58a6f1b2a36dc1a68bcd0206110405b800f106220cc42b80670c0636026cacda71b2a15bc2208d969b6f2a6c10f894112f6273c5398229044608ac53b8d8f15461bdc2ce867b135e2a1c2a88da71b6a2a9c1e68a7f0fa20c8c1d385891b16175453787db138a212c44489bf108e241c05a80b3012a024c6cd869d153e1cfc4158d4f0f8a1c143d14d9b844608a451589e7014a11042b5800f106220cc42b806703ea366a6daca871b4e154433d8a2b13ce029403489eb0e821a746ab84411506173c5378d970ade182c0338857106620c400780b702060d341d38daa9b5f0c8c3e84d8b82c20dd41a68d8b14f5167654585b90b39361e1f684168b3b2a2c6c78aa312f62a6c33d8daf150e167455387411aae16d4541459d92f629cc11582290446363c5458d871b5e2a1c5378aa30dee29dc4a08a9b0cf6167419f85b51506355c223873f1b2a2a7c2fe8db3905620622cec97b1b1e29cc10f822b0452088c5458d871b5e2a1c53b894114de29cc55186f7153619ec34680b5016602c404980910b6a2a0c6ab84470e7e365454f85fd105619cc1a68d4f0f8a16741e6871508120e046d8c6d506e536be2d68a8a9b5b2a9c6d5c741100d368612786cc9b0f29cc1158a77139e087c54d8da1154e1d046c388069b5315542ab8b9a9b4329cc4a085ad045629dc10f8a871b3a368454f4da78cf61d0c224869c9b4302d4058882b0b6a2a0c22385750ae217f42a986730c862a3a6cdc41d04ea05326cac67b0d3a15d42b687431b4d363e539822b14ee26bc4bd8941043e2a6c33d8d951b36368454585bb15061be46c74da78aaa365a6d0cd9f150e171c54186f91b41369638188270fd1368e47589db1101368654d867b1b1f1a7439f8741154e363c54f4d9f8aa215c46cec0d50695366e54d867b0fc61f941bb8a7b1a9e1a7437c8a830b8e16ec5438a8b0aa2366a6a7c0b50166353a6cdca9b0cf61a34059857101aa0d346c48a7f18eb0f3463a4d959b2a36662e68a829b2f28ac4f380a501b603845cd4d95888e364e2e18a869b230fb41ad4d8f816a02cc04a8093104e1f246c6c7c50e061e8a6c5c3cd14fe362618d87d09b0f0e9c1a34d85812602441e684089b0716ec2d88a83088e2a1a6c0c7f5151d35fe40e8d7d8ef61b6a6bdc597094205226bcc9cb10692e8e5d1808e9193044c2cb48439192137442189369aef0c4c1ad4d758e721ccc27a84dc9ae71d045c74d718efa33b26b7c0df066932760718c9c9adb0ea420b4d6b862a0ea41994d698f8a2a7a6b3c85700cd359631886729ac71a642b84d618f862a7a6afc3bf1abb352c4044b87970e26fa6adc5511ab3038c2b74d578dea3556223869c9aa7313434e4b9d90662e726a8c4770b2535366a689c49a9f1cfc3e48a9e9a9b31442b74d4b93a6352642389bf0fb1351e1df88089a8b038c19a4c7598ea2a7a6a1c4470d3a3506625856c9a7f023c3c5886b12de269a69ec287051617a42f3817502f2136c26a8b9a9a7730fc34f4931939224c21edc4310a0a11a21ecc3db00ea0f6269cc50f0a161aba69bc79504ba1b7268cc4951a3134d60c285fa9a6714442314d31892634bc36d85ab0f2a1e4c09880a29a5f008424986db0dc21e541314d2d8b6e2d12694c5cd0b6e2c8a68ac6f30dda2d842a68b2699fb14442344cd78f2a1f1a651c0b1016a2a2c2db867498eb01ac03680b50ef21f224c8c99116c130ce3738033006a280c37c86b31425306e024814c93232cb437c8ad89243178459486f915a9178637586ed1595130e40689cd109e26444d687310bc21f42253c5cf0ce90e3624586da800727c441d802700560e3450086fb0fb6270c42488bb04fe091408484a719460e3441d89f114021bec0018a090056009c3ed89c3109222ec016892b095611b460d8a1504fe091467e86e4894f20ec26189f1071a28040018a09094e27d401586fb004e1f6c4e1884911760a0c50e802d125612ac23684af0a82306c50a830304fe09144de884512f600044f6837513f233f437187c5124234a2001c83b13e20e3450086fb021200b401580270fba270c42488bb125609fc1418beb09560b6c23685ab0c62208440e8c9703a61b1c00148bd8b66169a1c6c83b071a27d4253c02b005222f43ec438d93e220ec00089ed0212279c4ef838d094e28246198a151a2a28142e480fd02d228743828cd70f2a1e4c67e80a313f2077c1b64c33907600044f686f1186631d45088a051a1f117c668c5c916fd129e1c6800113da04242de84a7142a238624685a6894f27c441d86f1094d193e38286dc894f27c441d81090056009c47087d713f2270c424864f06dd0e3641d89f1000227b4015802706ea27e41c68a091a2a28142e480fd19a21f6c4e18849117609fc1278a15143a1c14687438d9076))) (q (q (ReplayFast.packedGroup 6 0x2a1c3178a6f150635fc54984470ada24fc4ed894b0c6a2ea454b8d8d1bc62a7a6c6c77b1b6e29dc0718dd31b1936b60898d9307da371c1ad4d7f871e2a8c03680690b8618bc2e68a830ba229bc5438a8f0ab219842fe86351afe29dc6d68a7b0226364c1f6895312e623cc1ad831b1b9936b653785fd06ee1fa46e088171b5935fe0718d891b8224fc4ed894b0b2611b423b8d7f152d0e3e5478635071d30de33d869e970f0d5c367486790ce023a447cb870fa9219623b8596908b30dc3ea472999121f521c7ca8f0ab2198451580a50bfa1f644de89bb13a2276c4a08959135e252c2f385e9103a20842c9859505d6149c0e984290182023c43289cb111e24cc1c78a870c462114553438f9b1215b40cc84f102f6137c1c787290fa1382e37e86ae98071dec3e248eb980623aa704c905082d381e2638a829c0b15646c94e03874e2022700c3b5101137e66a588049b871c143858a970cf22a4a5e0c7d104fe2f044d648479b86211c3188e00908b2a7c05a80b31bf21b9c3eb89bd108a273c40e88050ef61cfc3e24df9816a02cc6fc4da18cf23682700cc9714f537fe5ee89cc9b9303f40b748479b92211c6fec7d9154537e66a787c69b932a7c6fc8aa70c6217f405a80b3137a21144e7881d100a1dec39f86570f89211e6e485b1108e195c3f548479b9216c46fc8aa70c6217f41bb8a7714e60efc40489d3108e25f440e877b153e20b405a80b30fce1b9c38187c50e122a5c39f8de9152537ee45f82829bf3188c6e44df78d021b226fac313066537ce06a8dea9be30e041a54def825222f26f6c37f01fa0e026f5c4370b0537a61158bd89bcf08ac3504de58b7e32ba6f1c0b50166209c38187c69bc31cfc34e4ddf8ada2f7449f4ddd891a1c1c2dd84cc9bb7038c19b4dd9849e1b2a477c9c111dd26264e089889baf08ac1998c3f17b537563ab8a9e9ba71e3454f4dd18dfa2a7a6e7c0e31a9a1f6a6e6c7f714fd37266e486310fee29fc6e5c3e7104137266e1806d00d2190c3174dc792a625cc4794dc5929a27444d7459d8dce16725d4c55108ee111c2c98ba90ad9370e04a80910be21942425c33711ce212c4a38d889b83154438686ff15062a5c23b8c4f989e36226dfc22b067536f64c289ba9b771bec3ed4db98ec62a7a6d6c0d501c60d2453b4d93822616524bfcdad0669213e09e8416909316746c98153153619ec2e885cd0b8629bc5418a8701c615442238bdb14ee25e44bf884f1092252c4d689450fa215b42fe8db9153d36de2ca88250212044c1f08db69b7302d405980b1105a1f1c339877b0c6220942ca83e106a604246dbcc9914f536d63bd87c29a9f1dec40e459d82a62a6c33d8a9f0e1e353c541869f18be16726d7c5510ad936b64c288de9b2717345418d8d9536054c6d68d929a9f2a6c05a80b3012a024c39f8d4f0fbe36326a7c7411a9e209c5534dad8cf615442238571128a21244bf86a317b61d043738aa7153e209c6a74d998dea305c5ed4d898aa215ba6c2cc170d3d2e0e3e88b830fb5167637387030b3a2a5a6c1c25f0dc931d612f86e092131944339484d90562a7a419c84d1211167623b826f8efa1b220a9ca9b0d1a02d4059806d00d6087c2ce8845110620cc551826f14e608ac53b815306960d1c06a83cd0b6e1de454585d114de3664084811314f60db41f0881f0ef62a7c609c82d0f89054e33d821f14e608ac53b806b00d229fc60980d50b6e2a2c63a8a6f0b96174c0a98a87150615442238571127e213c4d68d8914f60d1c1b68d8507b931d65398c1301aa16dc545809301223664084811314f610241b64c13843e0d2a137c83315461674422892711da1f946d68a7706ee0dec5398a7b14de31d453f83e306360d6c1ac8113048a09bc136824f15162a5c2dd8d8318262a0a63ac833154616744228dad14ee0dec537837714f629cc3f287e31106087c6d78a8b0226366406a8c75069936660a480491b3131d634680b318e936be41985b7154536b61158a729b2b0c4c6c7c3ed06b1362e3818a9e970b2e144be4bcd86ee0d1a419c59d108a26f4419497b8dd21f52495c6f714e5215e37387d4906b1df4365483394e620c637b87d48b3b2a6c4d789cf14e6363c551859d179a20d4419885714de08ac53b83a70dee1f6c4e18849125626fc4238907044608a44bd867b1b562a9c1e68a7f1b2a22ec33d8a2b13ce02940fa85c11506012441848bb87ce105a42bc3a70dee1f6c4df8847120e26ec42788eb045629dc33d8dad06ea29ec1d3821f1b160f343e78a7f07c60d641358414906729cc5e6822b14ee087c4198a6f106f03f41a6483394e608ac53b821f069a363c551859d14e61bdc3ed89c5109622244e1884912562f34111822912f62a6c33d8a2b13ce029406a88bb021a20dc0a681f50b822a0c418cb7d001e20c4419885700ce36063a18b99888a1a725bec43b08de12aa41bca73106e2f3245dc149106f01242e08a82906b29cc1158a77043e0d1c5e6859d1b1e2a8c53989cf135e2a6c1d38d81106a2a9c3a0880c906b1bdc10f822b14ee16245be8a6f0fb6271442588891386212449588bb044619ec51589e7014a024451783cd14fe36542e08a8300920d2c06a80f7029a052409a81c7022629ec5cc846f08e6003c41a836f106e09144328281060a023a5ccc0490dee12ac25684f71731) (ReplayFast.packedGroup 6 0x99a132c04504c911a601a846888cb00d4232446b806a11aa11fc033047d09060198240847b00cc11e4e9180623a42722c5051c890f6e01a83da9d8301e41ef4c1d892a1b924d7c9d1135e307275fc7c10a621f2275ec42f0dc1265e4d589969d7712342da84c49d733ab43ec4eb79a9636aa75ac5b50b453ace19988e39382238a758c6351669264e4e889929d5f0a541804ead939e26f2755c55916651d6e3ac875b00f53aa60d388089d4f125429f486390c6023a752c2c7054139ee23b8e7a9bef11dc6fb444f895a12bc210844e9d470f1c4044ea185d60ba41ac4e9f81be0f1c19a4e9d834e0cd242fc06712de217a74dc6351d3315642c9450f8f82143c3e34e978626044c1ae8dc70b313a56643894c9af335e400749179372245a749c2dd05b60d6248ac9cb12293a4606781af02093a3e3bd8e8d88da1b6a745c11315653a263fd82a0939f27444e788069d0f174c3f64e8584a21a1436545498a9219ba741c77d10393a06318881c9cf739ec3644e7f874e201a73ec559166939ee3e5859699f7117435747738ece33ea3b8c77100f21dca48dc9c9123539e618d83f7072d39de12f8372880f07a40f68bd4880b101c04e84049ceb1bbc23b87d51b7a1662739c3ff1ce318fc4104e6f892e14b429d87c29cdb0e943fd82f9054139ae316862b00f539a6313862900f5399e03b807907ad39960f684089cc71ba43eb8c350d9939861a583470376040a72fc3af16312f3e5e780350d65350e33c8d429cbb0c6c1f183589cb726bc3e84bbb8d022eea462c0491189333666684aa9c5b093c71686c899cb01146724e59806200d42c14cbf8b7632fa72bc22b088e38e272ac7090d6d394e16583d69ca30c541898af69c9f16c42c04bd7888e2f5c34e8bb3136539361158e471bd1392e33c867b16cd3926674827e90c727244314e47987e0cca722c43109d5390e3648c5f0d3937163e88dc50b25390601880350b0924ae54b88f5154e16745518a9319460e3c2fe8613150e154449587d5129626f422389d11506273c4028a9f0e0a37024d1c9c9134538fe3828a9e9c7b023c08c8869134a21fa71dc315066538e62b68c4b0d4138b65dc83589c0f31142b6459d871e185c1c786130b39362e3a08804928302d4057846d08ee381a2cecaa71946167442380b5016217f45438e0f0cea17442e68a6f15062a7c54b855108ee362c54980b501661c243e487c70e7e1d543bd8a9b0d0225044e889870d921bcc53949419282273c4c989af0ada15bc40687330fa2110c21c8211055e365a6c5c4470dd615b44a089d1124e3884255459d871e1fe42ce4cf7816a02cc3c68cf6928727044a1459d9b16167470787e68b3b328c2ce86611c5938c641083e71c5138b647a8e2d153d25f64e0897c9c5b1fa45538ca3071e02d405985fd1c5a1f1c3bd86130ba22a1c5378551100a274c4e089430ade207c0718a7706ee0fb453d459d8dfe1674549488593822212651ce311546211c7078ca29c6f19e43768de69c13273c4e88e08925327044944e3191ea38c43ec4e358b5e2e32719c6fb14e538c65538e2f8bfa26f44e889cf071e32547144e2d816a02cc39f87c50f921e3437e8a9b0e822a4a715c6810efa3762714c7fd14fd389e3fc8a9a9c4b274c477835a91eb1fd41c74889921623d21c7c847016a02c4034806d071e2224317884d0ce9222631188889c3b08ac19b4e1b88ee38662c986c9137f262c4a8494f816a02bc5178095099a133c228849a9113211c05a838f016219d47078aa3137e1b9c05a838f151e2a9c4448a93015e17f437a86e915062a7c54b84cd08da123454586350ab2370440289d31382253c2c94e1382ce29ba6e0c0b501661cfc3a087c30f1a2a6a4dfc847016a0e3c05886751c2222245498aa70bfa1f5c4de89d1139e201464a87411c3629fa444c38f1b8201a4036862f154e26fc42385fd1c322a8c70e8a971c26222453b87d71c4726f44e889cf1a8d22262fe88471111384e37386ef1c25222670e8a97154602d40588675145e02542d185a5021220bc44484990e162fda444c42f090a160c54180d501fa1bbc53787d7138a25cc44481491c4301245394e1f874e322a70ecaa3016a02c433a8aa70b46169424684931506357c53b8e1d0dfa20ba70ecaa7154602d4059809300d627ac5178a9f14e61bec3eb89bd13a2273c64a8805101229fc39f83a70ff61f0c358877b0472207c01182a107c203441d24e19816a02c470786749c2f1bfc36e49bf908e02d41c780b10cea3844034806d1b820e3c3178a8f1516156431a8e171506208440e83e70ef629fc70e89c1129e26fc70c4e1d9b822a9c5478a8b0ab218d42fe895b13a6179c402871f1c371fec54d4e198faa164c37386ef08da1b6c54b4e1797ee38563858a9e9c272fdc5414e119546383e4168a9e97ef02d40578bf69c1b11b42c94c47988e2a7a6e0ca9f071e211c05a80b11b81378e3858ce69b8320ac33a4c478ec602d405988270e121f22409c46d0b450e3e547884700d201b42fe8661071e2a2c65185ad0b6a2a8c543862f1506154c6bf8a93102637024a3c947188e0cd26e9c4370ad9204e05a80b3012602543f988130f3e1e8c37e87c89b8302d405988131ad136de1f3881e9aff1bd4223894b9a2215b21c7ca8f00d201b42fe8559071e2a8c2e185d10b9a)) (q (ReplayFast.packedGroup 6 0x1a827b3c7851dc931ee63d89e29ecb15542ab8b9c9ec71c245ab4f618df22f6a7afc0e315513d763188f5b82122f522b0c56110713b9e37b87d71dce26f27acc75100ce26827abc7f316bd3d561fd88209ea72a5452c8ba29ea31bec5934f4f999633543508df3066d3d3606a85829e9716cc7a4c1290b493d1e3438f458abe243a7a1c24d04922e2a7a0c5410f893cfe2d9857c9e7b35ac13b84149e771acc3578f3985a208f279bc7630f7d3cae79585809e6b04a41b64f338faa2dd21d8c3b11e63089c1994f2f85060a0410182589e5b15842af817717153cae2be80d50d4e0cd41d388189e533a3c40e4c09981226ea793cf231c753c9647d895b1a7a0e52791c437043e1aca790c2631e3f008410b8bce9e3b11dc5964f1b8e122bc278cc87511213c5e29d84969e2b1fcc5954f138fe62dba788c6ff0db53c3e38486b09e1b116421a4f0b8dfa3a32784c3fb07f22e8a434c22907560c1c14388689e0f172c782c3790fd53c0e084836c9e0305e45cd4eff8fe62b5a77ec70316ed3bee2808d669df3269c3c54ef78e0e1f9a547ca8f0036005c00c895c9deb113400789189de722241ac4ef1862a243a777cee102f521a63a288689ddb0de43f44eeb90fa219a774c3150fa223a44f14ee799aa278a772c7f316a93b8e224856c9097038c4254ee199522e2276fc5590b29278e1d489e29dbb0c6c1ac4edb8a5e14e42664ed987c60ebc20a4ed7991236aa76acb050e822c02769c04905053b463b9807b08c21ad2767c2f905fa0872766c25d0dc93b2e38286da9d93011c02185a69cb714e424d48358d0220d2533cdcb14cd393652d8b06996b392c535c7410d39299e64b8af694c719ec34e4a5f96de1d045b04a5b87ee208252bcb1716060c6c1fb839494a700cc018834a949f07ac09a4053815e014a525cb0114662b7a523c583037a15f2521c12f06d928b600e8a2c947f01dc0c74a3b808e011437249cb8432272a51bcaab06f22b7a519c22b17c128be5808379157128b607b8a2786960d24167823e941f171c4f5c7070fd9278e18a822b0665277e1f1841493b7171c4e8c70d0fd9272e161823c93930c6c1f1824f06b232d420a49c184522f624dcc6ed1c99008e50f8022936f282c4db49b5940e26d24d9c9fb136526c651389b0935b288c4d649ab943626aa4d2ca031349266e4fb899a92ef27bc4bb4975942e25d24b9ca1312e525be4f9896e92c727fc4b1495d941e2572051c9eb014525664f5895892af27a44ab4041805e010201bc9e1006d2406012890080a700bc0294051805e0142026c0a70099012e053804a809f029c027404d80720132025c0390095013e01c804e8147278c051401b8036028a00cc0190145005e00b80a28047298c01149b7949e008a4daca4b004526ce51f8022936329ac01149ad94ce008a4d5ca5f004526965238022933728ec01149779466008a4baca5b004525ce52b802292df28dc01149639486008a4aeca5300452566517802292af28b401140998132008a04bc0970045011e0238022808b011401140418082008a01bc037004524064ef80228137026c01140438086008a033c90100cd003e480800e91432404450408f92de023a49ac96f1269228e4d288a290bb269442e4841934a210241ec9a5107921be4dc886e907326e441c48a79372229a43ec9b910f921d64dc887490ab26e442a4895939622524a9c9cb133524ce4e589629223272c49948c39396230a439c9cb10e523064e488c0915727244554879939221e246bc9c111ad243e4e88e5a921b27444ac48f993a223e2466c9db1199225e4ed88969217276c4ab42bf92160afa0ecc90b03b106ae48581aa91ff242c47f488b9216222a44cc973113121864b98860819725cc06548dd92e6257246dc97312a510b64d5842c90d326ac4344215935608523e8c9b70fa123664da87d091af26c43e848cd935a1f42465c9b30fa11a2e4bb868a914725d4345442d921e10b244cc9110859225e486842c864b236c192489591ae0c92437c8d9064921ae46e8324857f233415f486991960afa10ac8a30429076644c81d88357225c0d54861912a06aa065c86f0195023e435808e90bb21a4047406790c2019a42dc85b00cd210642e8066801f2104007483d907a003a41cc839001d3b1e3788ad89d8b117c3594d8d8aa23632761c67b17ad375e37c8dd69c8719e47214d438dd6350a698c01b1a6134be00d8d2e84a700f41294e6f808e39ba731c6791cc532e63408cb89bd31bb46f4411b8076046a184c0ab061107de05481f681d300a407440eb805203aa119c02b046508be015822e846300ac118411d8076047208cc03b0231095e01e825684ab00f412a4259807a096223fc03f08fd120e01f8482890300fc240444d805a1132225c02d08950136013804c8097009c0254543815a150a027c027009d039e01480e699ef1bf467b4d07808e341a699c0351a6533f601a8cfc8937011c24d4497808e125a24cc0470931119e01a846680a70104029454f816a153a080c0310201040e0188102820b00c4082430d81660c32187c0b3061d0c46059831083ff02c40ff4051808201425e9c2ab17a52f1e0238bc68267010c0994135808604d209bc043026d09a6022826884c701141314139808604e2231c03508c5041e0188106848700cc1214267808a) (ReplayFast.packedGroup 6 0x84c81d49c990521f9c1d48a9d143a298418a89e31c760cd45b0822117ca3cac5b48b3d0aa6351406e8abf1f762c1c4e4824f060a3b745c488ed1af21a0c48750d59c9e160c31090d3896a43462178464a19f432c5c450cd8c2616027dbc0e31f6d30c66188640a1973f3c46650c98cf6375a795c6231e55431e62485709a3f347c56c4f3d8c9619247c34d1f9a3e3cf2862cbb31195430e01c803d14aa1dbe115827e8edb1db43b750c19f6a08ac54850bf836a19da85dc4430949211e42390baa17b00c401a8a070c46161a423c0b1016a211c33b4d1f96ee347c6e550bb816202d433a50b98b8242de3118580a16b00fc01d8596a167214402650b180ce24f2857c5ef0bce05e40ba85ff17352e7e5cf8d66a15b1564855c7f516ad3cf679e8dcaa15321745c4896d0c82154c5d084430bfe15b279ec31516ea298450e8a9d165a0f9c1d486fb0fae26f466a88f9076235ac19a8397072a329c40f822103a202ec0cc82e5011e21745c48d79118e224c1478f4702f9347e18a8b7514c22a741f383a91a3e3cf43eb89bd138e335447c8833066a0e5c1ca8ca7103e105c0cf81d105ca41da79ecb7507ce3cf268fcb7507523ddc5b0831521521f5c4de8cd5066a351406a8b3d0b82347a854cb751e7b1f644de89c719aa20cc79e50a78b82184c7fa4b8d8b6a2e32852c6c90f96164a851c7030fd942861dc8808a13f0b7c1748280a13b0aec403509b876e201a84cc749100d425e1918396a12b16f47a45093849e3b72848c68504921b2a847c57d211b10c42828464a1171fd4574508988ee129242ac85510b5421e83484a4a10b154c2b6506b88de41aa841c45f210316bc2be507f8172046a83ec5b30b0141ee16e8280a0f318742c05077a09a07da7fdc2131ff5404618a85fd0bba393c1cb80d5202141d64718334867308ac19c8fcea0e7174c4e850718d621ad43868462a0df33d4700506d99ea0cd2835c55b0b2541a64c28924a0cf1fe45b750658e9a2e82831c5510b254176024905ca0c31c1c670505f82560db24f5c5d313d541767be84ad0872120a82dc5bb171941662e38ff4a0af14cc27550558eaa1aba829cd79205d30ee37e8c3aa0a32dc433d8b629e7b0ea479e504f809212aa826c85d113d40b637d80492059412e13086e4a093096c1b55047835e033c080504591f22412821c6f1049e1f5c5ca8edc9d3b0c5474e50418e02338281fc67f0cfa14045cd4cab862a0cd41cb839501ba07446554e9d87663a7281ec501174140ee461828ea07311b4256503787520e5a81ac221066d40ce3ec80e3137a33541d483349adf0c541d98d6ea0630edc40382b1072940be1fd83f9171140b663b8527095940ae3a689c0a0530c6c6cf5027872a0e64191817ca04b0c6c7e14a7794ee005c00d80191335408e3878af0a0431f6480fc9bd203b321c64a501b8dce1aca80cc1d30392052a80bc6790dda1a8280acca902f9404e18a83b51c02201c2808c0b18b206740d3839720230cd4807c8e311f53166306884112c9228e62c83348193140418a83b50c1a25844b38965111a019c1d882b10e92237c474839b138e05f43eb80090016032437888a3119940362e587eaa01700644b75009803226b262dcc5b13f1401e3ec8a6498170c5460541198b32164c0628118a00b2e144035003817215742ca50018efa2daa7ffc0d50b013ff606a8e4e9ff71c941474ff98052009c00081489fef239c66081489feb117c2be4ff39c760ec47f8c22117353fbe22c857c9fdb31641d8433981ba0ce2605c3b10562302c46f4feb8e560a3a7f4c5bf1e913f9e2ab80dd0add3f964c588ca8fdf174c38387ee9fc719e46eb491f8c7a247a7f0c5270b253f7e31e8d049fbb0c541da89bd1376321c66a88f91c02201c1d88e3b1f160cd4280822101ba159c6b3885b1072233444688c10d0e05f4147839a887b218c21e8b889fb711245d14fd98cf62bba7ebc0e102993f5622384aa9fa71c146704fd181c2036c21ecd67087a35e27e7c67f0cfa35e27e6c3a907ce0c5446f88e719aa301c6288905072e0e5440f8821082e10540e882e50a52065c1838863171221b444d8d67195225c40fb817d0c82038c2ae8d8909fa15c27e5c5550aae35e27e4c70f16ed3f1e7888493179d3f1610d829e9f8723b41ad882118f3042463c4fc181ca03746b3885b173a2154124804d04fd3e762e98f9c9f7f251c6c44fbd919a25e434f4fbb8b7e3c12326cfb904be16ac3268f8691c316f44704fb984be12547c34fb7888e15c27dac0a701560a0a7d9c4470df215b43e58bda9f630b7c174827c884f109c487443d8aaa10f42b64faf996623ea775c35b1d423bac08d4fad886e1ad27d5cf95051d3ea622386a49f4f16ec77b4fa58e12287a7d1c703143d3e8633d8b489f3f111c2ba4f9d8e1a1f9a7cdc24510693e662e98ef69f2f284c3b18a1e9f2b15547c9c68711ad3e462a885949f1f044c5544f8d8aa2235a7c5c31507663e2607283349f0f006c00b80449f0b01241404f398d661abc10b8f389f071d547bd4f818eaa2dda7bfc7610d693df602484ae9ef71bf43584f798cf61d0c3994f7784561bdc5ff8e3a9eeb08ac3524cab85ca32aa6a6cd4d0fb13dce341868517153dc62ff8ee29edf1e3436d4f6d8f0a207a7b5c4370ae10ec618a83b09ed30cdc2b4c7cb0ad2)))) (q (q (q (ReplayFast.packedGroup 6 0x27ec8b68a0b02260c4c01a80310b0e281c071833511be2e4c6c851ed802a004c00883bf23d70ea48f289b0a2db16dc72c8a07064e0054009801123d626c48bb916ca3d704ec41491e986fa1faa8b6c3bf13f60c4c00a8013002245b28f3c3a923cb1fdc4b151e38292368c1ae513b849e44ea7d2c03500663e943594e97849e11dc74b51e18e824742863c22b0df2431a836d06d100d477e13186e4a3bb1e0c431501b806a00cc80d51db9226214402680e308950ffe1ff835b23b3075441051d78e963dd48eac4fd1009474e05d817aa3a31fec4d551cf87fe043c1ad51cd8fb2472e6de8596a39300d4017854d0b6a133a8e3c7f713611a6646c87d1121e314447489bd0ae20cdc34c87da8c3b00d4018861ca31700d401786e7231630ca8e0c03500661f6c37386b32382284a85ec011002a004c4da85c5217947163118e40a38718d447988db1b25470637b89f2a37f26d48dec5b11cb146ee00a8013002216dc2e885cd141625dc50191b9888e450a8dbc015002600444da85c3217946d66558c58a367160c4da51b1884613728d7c88906b945e68bc88f2a23b154c88e51ad936a46ae2fe8e40a23b038c88e51a98b8a39628d3c5ad1cb1469646689baa347106c0d08414a34313dc27c8daea33f467420b81a3033e36228cec1a9034a36227cbca131f2e1ad28cdc3b51d71466615d8ba2a32f0ff4750881ea32b39044da461d8c3a16128c7cc87231e20128c9c56b066d46463c68fd2a31f310c48786910ad946363ec89aca317153426751898dee08ac6c24d49882e352448351878db64616370879504c5300e33c824f1dba23b44788ccb1922348c4c5869d050212bc365873f0606150460151838cfa19fc5ce50c7888e2f6c19b87cb218d38de00a801300221c0c4ba8e3712dd460600a8013002245da723ce471ee945fe3e585709fdb3fb40a447df8ce61f7c337516d8fce008c384916d142545f62e18e58a2f723648bcc8db119145de416802292ff1544071897f1b2545d67cb9070a2e70bac5d151718d9a04447a1516f989215b28b6c01500260044381870f12ea25bc7f18a02a2d703948b4c44908822e6a8b2c015002600448b25167919a27328b2c70f0045458e3408e18a2c31fd44ae515f8b5a160261bc22d186d45763b0875f00f5456e127868306ba045441c515981fa0d228abc07700ea1de28aac3a70699454e2cb9151937e1b32443c4770de6012436688870959453e127811308ee1bcc02488c912a22554648888b11120a040a5841106bd453638784cea29711ec23e8b8aa2930f4c1ea807aa28f0f8c1ad914591121f428a1c55101c6251c2b851418a9a133289fc42f093544f63bd87c0a277261c3654bad975a23b2170c2e104160a3289cc3bf045644ca712c3ed062638945c75137878607d420e513586b644541f58862a26725f4471869f22631f34199512f83c207fa896d0c50d3944ae33f831711ad44a61df833b22222e961128ba4a24f0f143a68806a24b19fc18b890ea2470ddc1b55121807e2e8488b511f972623341ad83590d06042c0878252a23b0ed4300911b866a31242b7511983c604ca88bc52503ae2e2288ac35b05ce0d72889c55b08de165a888c0d906320cd2887c3bf11c625f419d833301be03643e683170d3e1a843a5874d08762e6a650c5810b0606fc650508188b64202886c6230cd9442e00c801b0085414e237847320a5442631c8d049d1f1bf47475107848a44163c686dca20700c401a8586a2031c743a750ff8ff239142fd50fd8b4e43ee29c8d06a1f31bc43eb50f7866e43d661f9016a1e71ecc33b50f188c2382a877c0ad014e12bc54050ed8c722072875c635168943a62178462a1cf154c2f450e5819a0402871c6230c262d6a870c0c915b1437e8088394a027038c4514bbd977a0cd2808c205055a0a3a7fbc2090461302e2a88595139336f43ec40c99392302c064433986722e227d5c19d18b13e4e07181489817372c5308a1d153a0f9c7c985c318162cf27c9ca9d143a29847c98c0b876a0c5460589d3139a238c6038be1066a0ec41ca8397103e329c11080dd03a20b94433808f1072231c7d54c0b876a0c5470088070c12182c605885f1742267c7fb874f1466237c6038395072e207c65381d105ca2e227fbc3151fba238c7ca833501ba3fca7eec8fb1fb93e4e59e8a9d143a29841da83151fee274c4e688e3180e2f8419a83b1072a0e5c40f8ca70442035405d81d105ca219c0478839219a231c5ab828f0bc63e4a7fbcb3d153a28741da8e01202618d48088b4a907700a4013883b18523fdc4f650dd82963fb644589548193272486e83b5062a2dd45308a1d153a3ddc3ec8fed137a321c66a88f91c02201c74e850110be267c3a780c91fbb0e54390881e819326f46438e01076a201c2808cd51d3a23e47bb83fb07f23c2431c8fdd019143764e483b516ea298450e8a9d1eee1f647f689bd190e335470088071042207474e85011e12217c3c1899f0e9d436e30586091e1143664e6890b0bcd435e47f89d89393272456c503b8ae23cae62888d89a3f154456649c99a3e372c5bb831514c2287454e83a9139217442e185b7157e2cf45a58d450c6a3f324e4c3a907ce2a7453083150fea2d5c31c863b0c6a2d2c4e488df19aa301c4828395072e207c20a85e305ca0c1c4668b890e56) (ReplayFast.packedGroup 6 0x26b43ec89bb172626f464391c100e627dc76e89631012480e8ff89b0a4030054009801122ea26b437a91c113f61f644e3883323d6105c4dd8b93137a310c66589e913c2009422385750ada067c3e785570aaa15a442d8359040620e28f5c073236727dc018803322a946a621c8b9aa2ff111c8bf8d56a2eb005400880131a2a45d42db89b6a2eb46cc4fd83ed002a0044009807313ee00c4019834b06f625dc4b78d150fca1f8c4f489e1006a0094089863d0c7e170c2e68a07140630cc02486b31426111c6b2835f06b6091c125831f10ce20e45be906922253bce0898f909acb012447688f111e6310c6918cc111b636bc7be814b1f2217f42a081f11ac934560088013002a008c03989f7006200cc1a683a713f60fb40088013002a3bcc18d896323fe26c418e831f0f9a27a44f0802522ea20244e989d9131232cc41987d9194e207c4108417082a288c16f8631039607c44168cdf23d646a45c4867512de25d46bc8d150a9a1b342388a02a2eb01cc4fb89fb0022004c00a8ef30636258c8ff89b10bfa440c503860112ba0054008801313f60c6c8ba51ff806200cc8fec3cd069947ee089835e9de73bcc8e0c3ed13f5462e3f989aa9de701cc4fb8031002a004c0088033238223b447888ef1112332c621898b120e271c3ec8a2306960d341bd83a712de25dc20b8415060a0c1c0f981f5143e46a4416918b19be25d48f58a130cf23bcc8f7c9e913c2009436686cb0a4e2e245d08449202e1a7411185011f9615b28f5c03500661c2435951c1802a004c00891eb120e32cc8f791c1135947be8f58905190e27ec1ac835b021201cc4fb8031002a004c008803306960d341bd83a712de25dc1278113142e26dc72c8a07199e25748f789b123f3180440451ef802a004c0088023104e337a8f5c9fb06b247ac8d48a22a3d71f4c4fd835b021201cc4fb8031005e00cc1a5834d074e105c0f88167070147962a986010add46a64fd8015002600444b7824f142e2fcc50f51758ffa258a798c3bb1e6145861dd83331f2f0acc20a4ef39cb226d26b6c5b30b0525fe4538230855b149436440738022004c00a82ad13620efc4bf89ef00e626dc2dc89fb062627a44f08031005e0fb46b6835b0212059c0f88417120e238c19a881f194e0ffc05c8eea9adb0efc4f489e1004a23b44778c8719aa241c5c78d470666413420b8821103e329c15d850103460b7c0e58ba2934f1f441278ef2855b004400a801300e626dc4d3864312ba25fc4f790bd0aa618c44fd83ed0b720c4c4f489e1004a1fdc3f989ff14360ea47e18cd511f224347a3890f1c760e5434482ad0e5e42ba4d3c9fb12fe27bc85e8011002a004c03989b70b720c4c3fb87f30fea16944ff8a1b12ba04242a991470cf600d40198f96867317f43384073a2c20054009801112fe27bc6b685d112de46a4503855113f60c4c1f680731362207c6538e730672269c1ac433993d227845c48953077e00944768c8719aa243c5c7880906661c7419c82bb0c121d3a4d3c015002600444bf89ef12de27ec127824713d227841f68ca71ce6023c4d38b89103e0efc1898031005e00941ad91ef022a059c6bc81f1082e241c7ca878a9f47238c477883306660d64135904c80e727ec1f68015002600444bf89ef1ada17444b791a9140e15441898073006620a47d18975049e0d64476890f0cf245d45094fa39f461f9a8b0c015002600444bf89ef1ada17444b789fb06260fa4182824b06b223bc483904d136220a48b089fb07d218d44128789143e337c50b504d877e10527f8c31307d6045c1ad4f89844e3fc2749c3bd1f11361e13989f29adb25fc4f78d6d0b9e280c8d48a07002a004c00889ad0aa227ec18989e913c20fb43ec89bd1376271c6218b93130a20cc1ad919f022e46646c38417082a07dc749904c9b0f27ec3ec89bb0022004c00a89bd190e33545c98c4307da271c419919f06260d6c08b8d8723d5466631e84730b25361e4fd83ed062627a44f08025077e207c5c78d470666329c7508609233135b600a8013002226b44bf89ef006200bc3ec89bb138e2e4c4198d871ada47bc0b34d6d93f60054009801103e247941f18d6c9b0f27ec3ec89c7106626ec5c9897f13de00c40178015002600444d883bf23de059c0f88d86a3e3233c18451ef93f60c4c0848d90a07f27a44f080251b5e1a9481f86a0a35b153401151a992fe46a44f7519583ba04e24bfc9fb23e2004400a8013062625fc4d69195136247bc8d651e7888220e28cac011002a004c4fd897f135a47c42fe91e7232947de4f489e123eb20846538c30a32b0c4c00a80130022404c8ca51f39af2445a8f8c015002600444bf89ad234e281c07191f112ba154c6a651f18022004c00a89fb062625fc4d691a7140e47bc3fa89b0a3df0efc80951a7802a004c00880350062469c4ae86130b09469e8d391b3992e27ea8d3c0150026004431a91a7136d45b619a88e31af7274c6a3497f93f60c4c00a8013002245b45058113236620a48db80e323da25fc4a383351af618c42fe88e7134a33042e6814703e219c28d9c9fb22da282c0898313002a004c00889b1077e46cc2e185cd140e280c6bdc0e30aa2450c19a88df11ce26146608d7aa3670044009801513620efc4fd916d14160c4c01a803123de17f48d9894781c6251c6ad51ef877e)) (q (ReplayFast.packedGroup 6 0x27a40128eb913821a7440283c309fa2e828e3c011002a004c0518073006200cc8e391d113ee0ddc8ff89ad136247868aa8eb8a3a30054009801112de27ec50991d1187e37a28e3c011002a004c4ae89fb142625bc37680a300e647844cd91d111ce335462889bd0fba288c1bc91bd12ee281c07191e5238d47860088015002627ec50991ff23c226c28e8c015002600444b780a313f6284c0398327045647441bc91bd12ee281c071833b24270efc8e3521193f6284c4f4802509fe483e22083451acd483631d8820a3a327ec5098015002600444d68679133625bc8c491d113621fdc3f989ff143647ae1f39164a3a327ec509801500260044519874123a2258a8e4c9b5239226928edc111021a452a06fc3c701be0cea8e4c5af1cb14716300894aa37715648e251818456431c3e68bdaa2cb1df440f4e378dea398c250827e987b15045cfc3030f85294e21d867d0d410d164f0802506320c5c5ce40a3802a004c0088023014627fc0098011002a294c4cd83a91c6e26b44fd8a131eee27ca051d165006200540098011006646ec1a2899b014626dc5cf91c913492e7e00a8013002238dc4d69181140e27ec50986f50fba26f46658c4319aa2e7a051d1bb0026004400a803300620d144cd8e37135a27ec5099181140e1f644de8ccb188633540518a030dea2e7e5cf89f28147460450380150026004471b89ad0fb226ec4c2855122ca01cc8ed846d0b2e30f40848a1706da0dbc130848b0806028a8edc035005e15342644c3d93f6284c03985971cc6042461e508993f6284c2a0854d1406111c84451bb8fee46ea8e2c6350b2946ee018803300e201bc1a583dea35731dc2a15165806200cc8f580150026004471b89ad0dce1f744e18c91137a33546218ccb2302281c50f916513e545de23884aaa2cb1b9c4fd8a1313d2278400a8013004a00441158b9f134a1c144ba8de9202e1124220912906320c5c5ce88391f820cec1dd83bd10b53f064fd8a130882112411589e913c2009407191db1f820adc141512993f6284c11589e913c2009419b8f3101c63f025cfc9fb142608ac4f489e1004a111c5ed8fb31eea1f2c3e6867f0cfa14042b88e931e622e7a71bc9fb14264604503801500260044529899b225226c441487eb0fd217442e685b712ee280c50580e3088e15442b88945176638da894c013002200548bb80150026004489489a50b9a45943f85129a302281c0098011002a294c4cd83bf13f6284c4f489e1004a111c3f591bb0ba216dc3e789771416038c2b8893f128a25244a189851a4623a44e991990676351c5c791270d2e18243058067225224f42378543094938de71b8022a30346ac8c091c4a40b042490251c58b861faa8d5c0150022004c8e289b1002a004c00889ad0fb226f4643801300220054529899b2356351a903c3f1174548161f0836ca4071fe44ae51eb869627da8e0c5510b2d469e0e481cb104145d609485b9199d406e0ff86749f4b0bec13249fb93f63e945114efb900e361e643890493f700540098011004600540098011203600d401880330d6a1cfc3b189b10fae26f46438807171e0e9c1a689f685b70b9c16d443d841a080c19942db85b61052039c9f3002a00440098d8712ea01cc4fb8031006610f4509834d074e47044fd9175135a27a44f0802520361f744e189bb138e262c5c98833082a105c1838305049e0d643e6835f0d9a1b2c0e392052406149c0d185011745361e21e8a13143e00d40198d158dfa1aca469cdc70b2d10f68e08015002600448ba89ad1a2a1f644e3883323d6105c46989a5241e282c4dd8b93241a10546c382b7130a26f4621896f234e0c145039207087a173c4f7443d8aa247044fd89e913c2009408981f31b260d7c2cb8525048e218c77d843ca41f16d468a520da38227ec00a80130022345418f835b021604544f785bd136d481e00a8013002245d44d68d150fb2271c41989bd188647048cf85b5136d480618f8557121d361e00a80110026234c4d291c113f645d44d68d150fb2271c41991eb082a0c0c4de8ccb143e480c1228d8712de09ac127869f142e19ec38289ab0f1a3ae436f89b109721d5c3e151a7a2ea345403989f7006200cc2e48df091a7470400a8013002245d44d687d9138e20cc8f58415137a332c37a920724060b6c90091a7088a1a9434e820304d619e412b8309115e234a900c015002600448ba89ad23d647043ec89c71066105418389f2a34f470400a8013002245d44d687d9138e20cc8f58415240e480c16d86f5082e26f466589e9004a48040d18ba111a2469c1848a0704d63ea2901c9fb002a004c0089175135a1f644dd8b93238201cc4fb8edd12c63ae49015207802a004c0089175135a1bd48e089fb0fb2271c41991eb082e10544dd8b931386348c4de8ccb00e627a44f08025056e481c0d1850110b6359c453920d06be0d640e387cd063e0c7441c843b0d4208bc13a8305095e12ac28d8862a41b27a49038501004a470400a8013002245d44d687d9138e20cc8f58415056e105c0d18ba11276234437a89c31a460b6c8d38309140e09c4223920b895e4826255851b0a85481e8e08015002600448ba89ad0fb2271c41991eb082a0adc37a89c31a464814900844509f612bc13889f2a403005400980112402469c4da520593f60054009801122ea) (ReplayFast.packedGroup 6 0x4c22389a50e0e00d401784cf0a9a287a71bc707006a00bc24685bb099530964148a238b9a1f9a503c9fb142627a40128c4319aa0cdc19d87cf077a15c4224920e898f0eec116833a893704241b94345814627ec5098015002600441a2895d093626d48be89ad12f626f464384c713360e0c85e85c51362440c26bc5fd1a8d131e00a8013002200d40188033069a16141d385fd0c4620244d8449b93f6284c00a8013002225bc37680a300e6131c24d8983176623a44e187dd14460ddc1bc899b12ee08ac8f644c793f6284c37680a300e600540098011116e32444e187dd14460ddc1bc899b12ee038c71b449b93f6284c26b8a0b0ab20054009801112de1bb433c80a300e627a44f08025098e25dc24d822b0452088c4fb8377135a25ec4de89c3137627144e38c4311f2262c4c28cc1106630945038e411cc61b2c23d8fd11b12479430185ff13622e846b391ff17122e744ff82eb05ca205c19183949fa327ec50986ed13d2278401280db22960c1417582810286106a720c9fb1426088c11489e913c20094126826d1712218c8d980e11fa217fc5d0449b802a004400984c713f6284c26b896f0dda19e435c80a317b626947208a230b9a46b424d4e4193f6284c00a8013002225bc80b844108921bb433c84c712ee135c505855913d22784012897b137a270c4dd8c43131626146128a071fb61b2c8e48e411f6236245c4860317413f6e26b8a0b13f6284c4bd89bb130a281c2ac8015002600444b786ed0cf2270c4c58c2513d227840128f43021a46ea503c111140d3f060bb83e503b1390606d80e104fe09f409f8fdb140f18dc7c844c793f6284c00a8013002225bc3768679014601cc1bc8375135a266c4bd9189045626f480b8bdb19aa3f021a2c9fb14260054009801112de1bb433c80a300e6390450384c706f20dd44d6899b12f6462411589bd1386332c66a8e371922405c5ed8344898f135c505855113f6284c2eb8015002600444b786ed0cf2028c0398977098e0ddc4d6897b137a270c4dd8ccb18863244691898b130a30948df90650d961dec81f8111021a1e248e3822317b209fc13e873f027e0c0c7ed8d89143e182c84487c5105626c281fc9fb14260054009801112de1bb40518073098e0ddc4d6897b138632442eb897720ca472426b8a0b0cf2262c36591bf0aa226ec4c28c25138e20cc4e28cc1137a310c6658f910c7e40fc0fa878923dd4726183822904f940fe26b8a0b13f6284c00a8013002225bc37689e913c200940a3814b01c2036c7ed841b04fa0bac111914a9fb727ec50989e913c20094183830504ea3f6c81f5065a37e135c505855113f6284c00a8013002225bc376867912f6270c4c589bb130a30944e38833138a330464889bd1886332c1268249238e3e4483281f303ae052c138841aa0cb093412491c70aa227ec50986ed13d227840128b89229624cc06d8d890ae246cc0a3844904da07d4307906517b1471e4f489e1004a476a8dfc4d7141615444fd8a13002a004c008896f0dda19e44bd89c3131626ec4c28c25137a332c4e289e913c200942cb8e630d920444086824d1e862e24220889912221a7427a871f09c146ce4fd8a130aa215c422086ed0cf227a44f0802502920534088810d03ea3d0c13f828104520c148f744c7802a0044009897709ae282c4b780a313f6284c4cd838301c638dc493901b134a1734263501b8dda11dc72dc447209d131e00a8013002225bc4cd897701c638dc49380a30706135c50589fb14261bb48d98022893701bc01a802f002a133c26387e10936396c04f901aa36700d40179089229944a62a6914c9c83184c7204fc19c6e0d1627f84411f820d148944fcd99962f6a675cceb0d9538de4fd8a130456332c66a8de9202e0cec19b82bd077a484226bc4d70ffa135c2eb80730b1227ec5098015002600444b780a313fe38dc4fb837706ea26b44bb897b138e20cc40b83e71b6e105c3c481f323ed38de4ff89fb14261bb44f18cd5137a1f7451191bd140e175c4f489e1004a3f3226bd1c713fe135c40bc3a92365135e00a8013002225bc4ae91c713fe47444fd8a130cf2028c03991bf13ee0ddc26b89ad056e25ec4e3883307ce105226bc015002600444b7895d238e38dc4ff91d113f6284c37686b9014601cc4f489e1006a00bc012837706ea26b44bb897b137a270c4e289c71996310c6918833202e088c40b8a070aa615c44a580e101b614045d08d67173a45dc4d285b509ae11b426384cb0a9a1c4226bc9fb142619e44f489e11cc62264126826b09ae2e241f28414a2ef01248bb481780e201bc01a80310066205a71bc9ff23a227ec5098679014601cc00a801300221a6c8df89f706ee48644d68321049225ec4de89c3121e32442a98e37239146fe4fd8a13002a004c00889e3062a3ddc46f88cd1446154c8df521993fe01cc4fd8a130cf2028c038806f006a00c400a8013002200cc1bb8375135a25dc4bd89bb138e48644da88178b0a0d3440b83dca43327ec50989e913c200942a9844908822334191883910b6180c0ba921783ea03840d551d193f6284c00a80130022028c03989b913ee0ddc4d689e913c2372c31c863b1b6e1df43c489ab171247443f989b093730ea418a89b8a3db038c8f6833aa42b0f0c3038808a3a327ec509897b137a321c66586ed0cf2))) (q (q (ReplayFast.packedGroup 6 0x2d405886310cdd27264a08a97016a02bc3808bf7099a133c543846d086e272462bc551016a02c42c986310cde17f44a7cc570ad925062c480b5015e48444a09213138626ec4c589851c5e4294541894f150e15442c9846d1c2a1332852c985145602944f384771aa2166485287cb0aba156c3c388210d9a074c7a18a72929f1ae42c48e15129d484e2c492110fa925062c492110faa25044dd52118d7202d405780950dce1bbc8f98a8292832f740488093012a18d454780b10c6202d43378613150e154430b8aa70bfa18f431f8a2b014a279c3ea894b137a10dc6218c87128215bc4028809034a13fc15e8ba117121e2461186ce9c5f2a4c7178846a41f1604904c613071d47fe07e8580a3ef1a843e683369c5f1ba43ea884d154e38bc2c480b50162024404a866f0c6238c432851f3899a44fc26751ef875e2bda69dc6f9045634ec4f151ed95ee38ac58c51db906610528e8c36f1f4a0db28e3c1bd1a6646fe00f8102a08b0f8c18d89df208a0e528d6c34b068e06ec8d651bd868e46de1e483cb00f546ce1a583470d621acc0dd8513235b0b4c03d517197ba261485285930b321e1c3e5855b0aba45c2852cbdd130a42928c6c37b00a1457617f840b013e1e7a8a4c5b10af9442e28a81bf00f515862af8560a20717ec3fe81db035a063a371c54d0e0a29ec24685b51d76442c8a4910322ba11a41ed85130dc6462c7e8864b0cde07742d4518b8f26192429f46e38f2a1b8c8bec2ef0f85457653d8705091a16d4881914917fa38d40f586491fa234dc4d980cd0b0145268858a7b0e0a12342da854d1d76440c2888cfd0c4a2ff471a807b03d6195c3248fd10616335a885ca7b0e0a12342da854d099a410468c87951fa2192c2d4812700a1440e01086db0b461b843ca8cc8a18f24342f390e71042148c0e780bb03320bac42e88671712224c41c8fcf02f60c844874eef8bde179c0e7819d1ddd42f62a98b82a12720642c286ad069942264be88e320df44c435050658a9a1704336503f88da11dc57e8fdb8b5a168a5ccc74b17313f4653d8019002e006c4d94fb98c26457a7c3c81f194e469c16f8b8885b326f44e38c8711f220cc4049031100e0e541cb8ca7082e10542808ba105b207145c44f3d805a00ac3524ef7a4020c7441c4ed180ce26843a74ec98d2644c2686c3f717220d643bd8d0c92ef29bc00c801b002e25da735c31306b139a60f481349cc306ec0804e599c820d641ad824f02262aea720cb4721262c4271bc4c11a65344e2238d52802300448a44cc980223cf2650c01122151db6008876c989b00448ae4c33802232825ecc0111f712f460088f868c9b00443264ba580223b4204cc0110131025e008809680870044021409b8022026a022c011008928ee0088ec8808f00440234a1f802228ea50dc0111cd51dce008877294270044734475b80221d6a505c0111cc1281e0088cc893ff00445e8407b802201ea4fdc635103927de28284e893df06c40c749e98d02235a4f0c2c3053d26b611f834c901f0efc407499b889211045d245698f9a02f440e881f0d921b2c210820d05ce47ca1a2c679014601cc1a28568902f153438284c88c3b165c292859480e72f644e080728ad33d0c5c4827d056e2e821a2c24d1f621b2a051c22900e7088c5cd406f844a0c5c19b40358e1e288a019c5cd1ded00c66898570805f1544012c0e314050056098836c802741bc5f0401193f6284c039801500260044051802513de0de41ba89ad133625bc11586f70fba26f40178a1b0cf646243a08745136242f466589fb14261a84503856901ca4844487402f8022005400989fb142601cc051802513de0dd44cd896f04560de44d686f70fba26f466a8d6b0ff6258a012c0a300e600bc4fb806f03ea07cc01991ff13fe205c01a8015002600441bb89ad13f6284c4b786f70fba271c41989bd19960d144f489e1004a0f9c653881f082a0b7c4368b8913521e2c5d08da7005e27dc01991ff13fe00540098011006226d430e862322be257450588bb8c6a372a037c0a300e600bc4fb803323fe27fc40b8015002600441bb89ad13f6284c4b786f70fba271c41988ba806700bc4fb8031006645540374a17927601c602492091ef901be00a8013002226c40518073005e27dc1bb89ad13f6284c4b786f70fba26f46438dab135601c4037803100660d343fd83dc806b00540098011014601cc01789f706ee26b44fd8a1312de1bdc3ee89bd190e00d44d889f38e9a12e61e08806806b0054009801100e6028c01789f712de0ddc4d689fb14261bdc3ee89c323fe27fc434918a805f004400a8013005e26d409d8035136246dc09d83270706028a01ac327068a285c05180350972274c5c744b981460d1450b8327006a00540098011196646344fd8a13002a004c008896f227230cc2e38e58806b27ec50980150026004439f8741143e26ac3c6807300e200541c191bd0e063dbc36e8261061a1f0c73784b91cb100be07189fb14260054009801113e608ac017894911d2278c19d921312c500be1a28a1701c627cc051832702760e0c01a802f0ae1280e37c8447189a460201ac9fb142608ac00a801300221f3c2a88337136e239471b8bb3218e280a017c9fb1426028c193813b070600540098011088e26942e689fb14260d1450b80a3064e04ec1c180150022) (ReplayFast.packedGroup 6 0x1b455387d90122024c04a817f0c022a3c30582d91c510e3e51580a507de0fc45c442d9945602944f383af07ce0b620ecc239069905fe1c787750aa229bc2c4806d154e158c05289e7153e20b4551813f0fb217546a689bd138e036c0708c43190e15b44048805192a10dc27f82bd0e7e21045d0889302fe07646dc8a970e0a37043578a929b7328ac0528fdf1712365e1f78d8d8f12207a0ecc1110c7e469c1f881d8871f1dd431a8551071e2a4c7088a2b014a279c6cb438f80da2a9c3ba80b10bae0e3c05a8589012a0244328866f0c6a15442b18e0f1546175441787d90e1626f47178c43153615b43aa8dcc8eeb2a2c3ba8aa31c1e374261cc437187133ce67991e48eeb29bc3ba8a93151601b45538a2b014a024c04889e7012a36343188643151e18042a98d978fb235344de8c430ada207422090c69b1b328c545806d154e02d405880930122025433785b515061bd422387dd137a332c6218c871b1a365c54786012109365e0368aa70e82389a6c6c4470dea355c8bf8807100a1a9433e867f0c120ae46cb477594de328c545806d154e28ac05a80b1014a024c04889e7012a1dd42da866f0c62190c54786010aa61f646a689bd01c2310c643890d0ada47e440290e70bce207441084f11b191dd63ba8a82988f019c4b8477594de02440498095188e36e4547806d154e1f644e28cc1137a321c6218a2b014a279c3fe87f914fe2a6c64a83af07ce36dc3c287830c163ae441087490eea42a26dcc06d154e154c30087d91a9a26f44e189bb1886321c648856d23f2201421b844308720af435786b51b2e1b9c10f8a73009209fc107820d1199363615e81cf0a4645ca6b4c73f00da3ae45534c478e7e01b455380930122025475c87d9075e26f453f8c87100a180447ac7fd151d21361d7880690930f0420a477583aa072c710814a80db2134036415387da2ec2036c06d154635a439f88470eea2a4c4248a8b0b5a16d45438a83088e1bd43ed89bd1996054a424c0b5016223d43398095012216246cd41538d4a37540a947759b7235a2036c8470b862a1c2db8a8b0ba229bc2e68a831ad202d405888f50ce618c46238dd51526111c39f80b5016601ac0368a9b0eea054c424867b0d461b9c37589790f8e2a5c4c28d8c9ad323d405a80b10ce618c4059881d0ef635a2907c89b03ed432e05a80b10cde190c09f8a8aa14b0fbc1f891dca0f30d2c0668a0aa06b0adc20a4f298e821a7a754cc350fb138ce66a8c87078e3aa419d4e2f8aa618044de8c87121a201470ec5e70e3e207270ac5511c35384e5d989d5100937462db88469ac3111c3008e3897ef0c6c7f249c9921e23b45d84959929a364a4a0c0d51a99163e1df8eb8827f250454b89591ba204fa28fc317206904fe4a0892b17ee325c70a8e130b1e156c2ae87cf0f9625044ac86e715261f544dd892b17ee27244de8ccb1506310c4e18c911a46261409f8a871042207417581d319aa024c048809514f6358453b8e2f0a3e129421b857f14e6035470e4e2f945602944f38b891af20894350843700de03542bf4e13928225643738a930faa26ec4958bf7139226f45418e15130a208440e82eb03a6335451580a5012602444f380952332164c5c4886708de384c53d8d6114ee44945398839045602e418c83369c2728ac4f3811506a6432a6b0c94112b21b9c54987d5137624ac5fb89c9137a2a0c70a8c43138632446918985027e2a1c41083e1138a3304084837306da09141ba8a7314de483c024828101aa10440a6413f821202c40578551088e46642b6857101aa069c0b38a6f0226044409f8a7b095e13e451580a513ce208440e83e105d60dcc5c48245174247245394cbb907a0c924acc9c91506250454b8e150fb226ec4c289c31a4632444de8c430b1202544ac8a9312561bd45fb8d61150e20743bd86db1976125a6b0c109145602c405780a513ce154422385930ada15c4236846f01aa069c801816714de04fc25784f90dc2091453980a304fd25664e48941152e1f644dd898512b22fdc40e877b1ac22a1c2a88e8d0b2535867f78589012a315e24b86da92b3256455387d9137a321c05a80b30bfa201439f8c57103a1dec6b04c5792b22a9c70a87d9137626f464385fd100a1cfc1c789850b22184c5438c571b9b10dc35749599b7227244a08a971c2a04243ec89c3192226f466a8c430126024404a86af0d6210dc10f895914ee384c5438e2f01aa0cdc18a8dcc9c2702c405785510ae203540718e1292b31ac410f86af086e042454180b1015e01b411c8a730df6256454384630aa215c421780d502ce29bc024827f048a1b824acc45912b203dc717c58120f20e3a70ace33150e38544e48a8312823ca4717505382de05b406681389e5315440498091012a26f44dd8c43190e26142ca91bb17ee2a3c2fe892b0c2e15b45538e3f886e30e44024e33a41238544a08a9717ee38cc79485989c67272454188db138a38be71987d49c2b250454b8dd10dce27244a08093012202544958bf70faa26ec4c285990b2a46ec7c887cb0aba2a3c5438a7312821f544958bf7104226f4665857d15062a4c51580a513ce10dc350822320a638a24e4c941152e38fc4a089c912562fdc54980b5016602bc26684cf08da10dc3ec89bd1376332c4c285930f9620743bd8a730dee1a7439f8d6097ef)) (q (ReplayFast.packedGroup 6 0x13a2923c01f0269452e0f1914a8f6b19c43da866ea31712542a3918aa48b06d40ff52438dfa1b72920c601100948fe37a8447094948f638086dca4771ba4576523985e21f0a91bc4890b4548d63be8aeea46722ac4524ef79dee243a8e9c5ed0bce07448e9523186161f12917c67b170504b60968096a45b1cfc2a087be816b02d4028c06900a10d861fb831b06c1047e08f8096a45707ac0f6836ca4530b0418652278b6e168a908c4472421489613086dca4470fdc41252218a72339290fc211051d487631f882103a6166a90dc77d1c8548664858821103a179c17585231a7d484e36d870315e129ae33d8a6aa4231bac72152098e1e173426251af95c20c6c56f5181a2ce20128b9cb1504562b22525ca4b158d452e068818ea27f01a400b8ca0a23b1bb456c5119824e16925d6cbad1761445e03480190036005c4d844cb899613342858468a1e307a45e350db85fa2f42865c1310b492f460348bd09a1b0c6c6864fc78dfe3f1a65ac71b196930de3a28c368f3b01a40d7807a8f371e6c050879ca15f154c8574ef78f9a3bda851c6f92301028e01580a2933700ac4cd5073807e452a7a1c03d1e8540ae18a911c9f8f41047e34f53942a3d4a7fdc76521e1270637689c09fc31bec769426f8d0209ba7e2c6ed20553af601f91169d5b16b485b42b185623fea748c2f51f89278610c89e09d13034488c497580d2006400b801b12e90e361c68e7f80d2005c00d8019143d38c60f5837299cb01a46724bd180322f42645cc8b0fb9222e44589489c5f0de48394e29982a1f0a713c01d0472282a710c3bf1be9387e75e84629c23310c6d74e0f842e1b826fec12906ea0dba6e8c3e118cd370e00e8100992701246498dda9ad3282c83c801d23a1345e4a189d3100933de1da906c99470ed440342b585720ad413e4c65990e213261cc24518c92a9e8d7898e954709d42574a9f9d5a1f5254dc3bf22722a5e4e98806820b00740824a93882e107416e83089517007410b8a0a950f0c4c1ae4a7f8f12207c173809494e7387c3ea4a6f86262ec24f3c01f020123d64568258908f172c85140b5a29a44fc26640b38892252a058c2b7057a1072052c2b50611025633c86ca81231d0433d8dab0d3e0e9c10f834680db085c11f406981662a8c0368aa7012229fc1d78069150e02944f383e70162025454540b180d22a1c0488a7f14e602d405885ad0cde0e3e3188dca827f068c20b40b39c1e211a04ac13f0b8a352475c87d914de07d44de89c7190e20cc64a8ba7082a140415b8c58812302cc5398069150e02d40588091151616b4740866e81270c4c19a40918166024c0488095103a18d447a40b3908e01b455380a5012602444f380950ef61ff43fd8a8f15361df43c18a9f152e20b455180b315262a2c31a838e952701b45538a7300d22a1c05a80b1014a279c2d6866f0c620e3e3ec8eb9137a0f0c1e08c87100a20843028ba1071d02ce05a80b30e7e1d043e186fd15252a0e2ac86351aa129ee0d38c5892131cfc73f4847816a02c45398673108e18c4718484780d22a1c42385ad0122025405a80b1121229ce0349209150d28ae410892b83a616520bfc3e1103d02be2a8894a80d301b4553817f00d216e42e78a8b1506154449589bd190e2504621806b015d25061e1859d8c162022057c92b138e20cc0bf80690b722a2c2a8806d154e26ec48f859d027628ac05289e7015e25044208ba110c6227c1c781f71a2e207a495c92b1bf925061e08a2b014a26f44dd8c87123e201c431874d0e920fbc5498a9b153e207c67b8789152d02be0bf892b154616740368aa7027602944f3889b1ace07dc1e087d91d72271c15b8833083901ae30484430ad901a64958aa300da2a9c0bf8563016a02c40578093012201ac0348095027e2a2c65190cb0cde2a3c31886010aa6250464b882114f60f841f3812906ea29fc0b383df1d2204141d2801d1d11250605880af128205ba2cec3f112562a8c2ce8820925705fc2e88e0f108d1dd61bc87ec8b3b05fc0498091012a18fc31d8a8b19462a3c2dc90ca8ad3463c226417f82fe211c3ba855114de16240368aa70ac628ac05a80b3016202944f38a9f0ad219cc3188821103a1dec17587c50f8e1cfc373859d154617546fe87051b861c2c4de89bb152e29cc5498ccb190e243c4c2891f1b0a40ac6f488051b82364c2ca822321b6023c086886a8b3b1b9c3ba8a6f145602944f385cd0e121c0c5418a9314e62a5c80d847722e224922b4c56302fe211c3ba85890b3a175454f855100da2a9c6fe85fd145602d405980a513ce26f44e18c43190e262c2b7856d100a24ac39f8a970f921f143738dc30ef615a4487492b8d7217f449588050ada1c0461c417f82fe384216cc0e3077e0c4c5d6815282ff1dd43ec89bb0aa2247c3ba806d154e29bc3ec89bb130a0244049809502fe18045478551145602946e082d9071e2e2440f87851c4d0b662b187d30eea162409f85d5093a29bc2a8806d154e1f644dd89851b8220bc16c89c7106605fc304860b145602d405980a513ce24545d083c11d7235a415b874d0e9210545498a9b07de1c2c67b88670f862a5c3bd8dd10de229ca6eac0e3067537463e689c3131626f462185511456279c36486cb08f608342268839017a15c26e0c1110c7e16526dcc5291fc1247e4c2891e85b3) (ReplayFast.packedGroup 6 0x4d7e99d82fb05fe1b943895349a6a602741ed83e10e1e28fc9a45353a6760bec17f86e507c24d4c9aec6e7086e1fd49add30d0fae26f46658cd5103e4c1c98d9359963e2bd44f18adc947f119c235801f147d4d5e25f850b08d54d4e3fa809d07b64c841f0935300ee01e49a5934926ab063c06789aca6a70f6c234846b003e130425f8c6726a3440c337534b80ee01e41ee533b896a10bc23353218ffa4c8299cc3bf15d54c8699090ff00320bdc67293390d56087274bcaf116d22b645968b07157e3a5c5a550ff83da079487f53398ff2027499d9321003a39149a584c11ba24ce42fd534f9e521d045d9934d93aa21329a5d3211c8a0274010801d07c2119403b818f2693319c2fd534792fa3ca299dc7fd26754d1614d821ca687297c5bb534196d245945b7533f90622b3a99dd321267e1aac99d87f91c894cfe010846907b64cf403b801d031e37442fd533ba6764cf60f681e50bf54cee00c8ce505ee087299cc581266f06bc0c752698142027c00e87f904be087493482a300ea063c2fd85330a6e360a99ac31512594cce01887d4a6631a04365532f967a15445a5532d96761a0459c532b962215445875329804200742fd818f00ee118c993c4c1096a168a992cb7326473a0c5b653218ffa4c7e050809f08114c764be898926324c6e97f9314a6332d7c5a28b5d164e4c5e23b826ea62b1a8465a8aef04562b5a989cb7322ca2db2988c81f26124c1c0158cb515322974987d03d15dd4c365b8916516d54c2e983881ea6134bfc40f9307185a40068008b70a60f2d7c3be8b5ca60b2d945b68add16162bd492cc31324b14c0e5a58b6916de3c748b1c77d22c54c065b48e8316dd3c7678e8b68a5ff392c5af868116b94bf633d8c2ca5f70c4c5cb44bd897a4be62858462936f010c022837307c2026404d809702fe1dec73f897522ca26ac0238043104218c42d587f9136e2e9c4ae44f989f2316297bc6130b821534866911fa48a19ba7b9d11f119a0ff47b952f596da18045a952f388ee1544252839111b10fd63748095186a1f5a1f9c3f307ea2e223c0c24d0f021b2a978c50b0a2219da451c58501aa228a977c7c505da48a2976cdaf0ada154c5a144a78a9a129a975c5c125c14ba619188cca5cf16cc8ff4d6d81fa35b2780c1751e014b9617d8262a5c704841c152e18e02493296fc3690dc94b761da8ca325b7435c1cb52d981aa457a96bc1290b72169291bc5af246d4b5646a8a928203160c5238100a5a7196c32b857ca5a316841b952cf8926011a966c3bf082d4b2e0298166a593436c37052c789261b92962c6770c92153a961c2f10f893c3678686ab20f14b067cb830705053f5e0fa8fd6a57f44fc1b752bd81b6028a95dc7990f2e44fa3e3c7930f2a44fa166c7c70f7e0b3418652b99922348c14084ad060615043e352b7914e216a8edd1db13b14ad60db81fea567006c00b8019136d4ac61308bd90b554abe95781bd24a6040a957d2a902064ab603d84610af94aa603b81b525514aae1ee8077036e06fc954c54f0cdd4a9e505810300ea08fa952c0490fba330c0a44c6d809231b2951c6dd04c20e32950c52d092d39be1868e6ea53f17149298580a3bb08ec8d686b4a3431e148ee50bba34242ea8e5c55123961f5294ec6010bd91ec63dd87b105a94a6e122824f1bfa2c02919c3bf05b61054199916104d6095c9198230a5330fb4361881ea07b0efc48389d3209a105c5c78d47056e3e1c0d1903c86730efc48389d3082e351c0f8833899b3105466c8332a52f0de402852958b62168a897c677225e19b2949c2c505454a46130836aa51f278c33c8c8e9e2f1b7478b86e0a51b0ebc1f38c95109a105c20a86050c0e40d45d08f86a517181c5d152898f9a0e5214ec29d00314a1e12f8716a50b1ee433843d187a20f3c03d528389aa2e8a6f6c3471bda0d32940c71f1ddd49fe31a8e1aa4fb11dc6e24d3f903e329c69f5035857a40d27cbc2b91f2d49ee18e82471b1d49e693b8ad30de22d7293bc6e90dee2b52885cb650dee2b72034c06922154636034918ca35b01a48d651bd80d246f28d9c069236500460348010999301a46644ca180d232823b6c0690ed931360348c4c986701a46194bd980d22f62326c0690c992e960348ba4803301a400c401780d2005a00dc0690035286e0348a1a8ee701a43b94a1380d2284a3adc0690eb534c60348d30940f01a450349ff80d227fa5e3c069178d01ee034807aa34b15448d287d8972f1bc41278b970fad49d6382879309161b7a939cba716b549c633c86e90d3949be52e8a6114aa1d5439e461b80d2187c30d807aa4db06dc8ac4f298cf63ca2935c2d106994026034801b201149a629c853d1b05499e6bc8ba1062e3cc2932c06914361dda931cbdd1726492c3e6835c8a1b19c433a850d0a9d49864168cbea36f01a48db525f85a60b441a74d879b0e2132439c8731139402e034801b201543c6034836f0dc243c436e525d8b4a496e06681329c93392480b5259849e1bb433c822b0d4225e44c18b93117e23a41ac827d081a0cca92bc2fd04c5421e8438596a4ab16042c285c108c9494e03486210c4a01ea928c01d17f20ddc0668a26a49f01a400c80170036258a14fc2f7053d4936034845f1fea1abc3598a470a2a0b4403d524b849e1bcc36649bf937e1662924c5330866))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4eee1f38b1ea7732c7c5b691eb16e54ede58e930d87ce4c329dac3e716314ece58e8b0907ee4c329d8c22b15e94ebe3098cfca0872c7c58583e320854eb65b8883115ad4eae04f8e44a7534c6c3a08bb3138627543eb8ca316393ebe58a8b6315d640dc7d787d4a69b2ecc4e1934d0faa2c729d3d38d1012362c72f40c98ffa03229d1cb690efa2dba9cfc24f15b14e66384870f08c94e5634e8bb313aa2ddc6c58b6e9f433e845a2535396ce2b5c97d8b04a67b45943a387851ea529be5a78af5161629bc561530983d244fa87fcb75265e4e52064c7f9019138de2bb8e36a1af0ebc86b8e00819343fc2f880c8a2bb186403d440b968215445a740c9a6121aac87f85fd07c210dc9a9801f085e114c22c87f52746102c37f939f244e03249cc933d1b5e250c4e98af122ba4e0458c539f8bfa0f849cb840506ee4e941a583a701aa4e269c4880916ed4e264e989430aea282e9cf8b3a88171fd435584370dce282c2058716a2bb3804578440b8bfa10dc37393a70b5607a49c4915d081633943725389886e17f49c493a7a6f24e6c99e90e1015e2b929c4c3e10b560da440f877b0dc9282e2fe9397080a4e949c491750b560d945055389a70e380c4e9894319664e229d2c34d068e0dd408153a3a6a643fc3fa930908b210bc21b86e70dfa1c242fe93a50cbe19849d192c30b5607a420453a58b464e8e1f0930d27431ca49cd8c95168202bc5a7539fa2ca2ce29cbc1bd272d4d4e87f861326a5102e04f840aa73b2c440898aaea6a74c2435590ff0a2234cc71b9071097e1c2c3fa9352a7372c3c995894aa6a710142889353037a01ec417867503be491420482fb05ee0bc416a83d901de087404c53538a2218649a9807aa7332c3c8708ae4a6a720bc33a81df03fe10249c982f705e24d4a9cbc1bf06994e564a58b3ca7270dd41a553098ff24c229c8c1e9271f07940698096a1af435c1ca5043963e2c2c5b68b7920862b729c6cc9516294e2e2d184c10a2211ac2bb85a2a5870bfc9615309a1fe184c984440b8142102a984c7f526114e263ea8b3f1b5e2d32984c3e118ce4c229c2c31b22594c2621b90ff0a220f6c99d935719fa11ac26085fd0dce4c249c2870f0e0e4e229c2c5a30bfa1b9c9c383e1270a207c3bd853f0036077c4178674a70b1b9c38283e1261a4e141f087d7137a321c404881f1cbe1d049835309a1fe1444235933b086e17f437382ff05f61b94984870f27132ddc9a183e1270b4bfc9c25309a1fe144423584c12676168c21b85fd0dce4c249c3cb41169e02bc5bc5385900a274c4be869d26154c2687f851105fe4cec17d86e505e20bdc21b83e10dce4c342fe9309043e186403d8a7305a943fe3fc90fea70746dc1a650ff8ffa43fa919c43d246523165b88b2f16d62b6c5a68ac10d021df423b88c4a4df2cac56b8b67169249bc55e5381a2ca2c5c18a83b51fba328a989cb7316162db47158adca5bb0c5496e492da61a1f5c4de89c311f2262c40f92351ca247b44969312a3db2c5c8f68ac8a6ff1e7c73f537d8a0a10c4231448f8b4a123c2d1537b9a0e16aa064cb1f15ba032457a5379963a43845794e4195fa3904567535581ee03d41ec82d500f54cf658890e115cd4c865a58f1d0b3543fe6e890fea4df11dc82750ffa67a10240508e4526420bc417b82fb05fe101487f86ab07c210dc37385d70bf61fd499b926f0b02158c22c845f08c24d5404c80d103120dbc03d82a905aa0f641ba8fb926ce1b94986931326ef0e9c3ee8eb9137a270c4e289c7190e348c66088331c0643bc2809375027e31629bacff913d94dbe9958b1115ee2c3458b8ac9229e2aba99ec09f1c8a4cf2937c40521fe1aac99083e10812028417f82fb1c8a17ec0b8933724de007c068818906de4dbc9b386e526ea41c43f287e10a1619b29bac6ab0dce4dc41a68375269607fc2319373898212fc3375371a61a1f5c4de8cb311f2207c91a903713fa290453e903d163d40de18a9036a6df1aac2d585a5096a1f94231934b069a45d41c1526f8812028472285fb266e0bdc17d82ff0d5610dc04c9103031e10bc229845703621b941a6936f24de1c242a787dea4df0f84986926f163e2dcc5a08b4f16da2bd418a9370a4df102417b82ff0d1a0f84373926ea6e31a048d2536f8dca101434683e10b4616ac09485b720654db657890e1163540ce373936d163e2d045bc8ac315ea0c54819536da61a49be3ea89bd138632cc66a8d23131643bc40f923524de40f4615cc2b13f949be01f926f04de296287fc7fd0fea43fa8b9d17315c14da62d69368a6234c442fd5235a46a2bb29b5c77d10494da62d285a3227e123e097848f008d4d9e25a9360a6234cdc2c050ffa1fe10246e89310a6cb1c149b250ff813e43fa988c0a11c8a4c442fd53658dca4d862178496a6ab393c2e587e506de4d260688134a6234d2404e93370b02130417d82ff26420f8421b86e70b8616b49aa9361085e4c429b0c0a1092e4c46372930d0faa26f46598ccb26224c4a9afcb730efa2db29aac09d266e16042e184c126aa10bc3728714a6ab027499b809924aa062403c934b26a94d4e1ec82d4a6931ff49a4935303ca10229a9d34907b639942fd5337819e4cda9a4d3532692101417d935707b60f849af84c118ce4d829b1ca5f100d4d862fd866d0cde1f8488180d106dd) (ReplayFast.packedGroup 6 0x1b9c326846300ee4df437393b70fae270c4c587a90c6233ae40e8821061f0c3c9da47a98dce17ec0b8914b26e24ed49df877d0d0233aa326d3d5266e17ec318934b276e0d1c3ea837513862074691926f10420c3e3be93be82bb06343fc8711061e05743d4864c9e6714e424c483f907e3df26f8c6430b5a4c4472285330b451ea6355936d25ce0e045338631069615e492e464d82ba1934231850b00ee4df43d44d3594ce18c48d785fa8f5320bc32185fb0cda16e43d44c35874e03541a6415d8c9a1aac373815d08c22dd44628437186a34d49b64c358a82153c29593110b8a30d43ea4d35905e19b42bc85c51be10576231850b105e23140ae936c918b18c4533415d8cda19cc2ea815d02ca0d2a326cb750e024e8c37387d51386262c8f68b91160d0c3e0c687f90e220c3c462864d0e2d24b692286708c9b1aac064864d025e010c9348e4526fe3b3c50f85a10b3e4c44994464da6ca19341b948c58e021ee499345f9963220d458b453f8c6217ea068c0d100850c3e38880c90d561fe40c688c5125a118438b830f0a7e1914934809b27ba03442fd93c50a661b941b3834b26d914fe417892d0e2e39149b3937f0a9e098494386e50b8a1dec9a48e810bf50c3e38880c90d561fe40c688c5125a118438b84370dce39dc9b2830f26fe0a9c322809b06e64d5436b86d50b02034c2e285f90a7e15047998c359386348c5968ad91efa2afa496c463105e4d2c231850b00ee4df438b892d229617ec322936726fe098437282f9043a4f741a692e2925b4d949bf86450cda19cc1b681650ba923163fc8711098212fc380882f0cda1ee63189300831b1c449e886fd0ff2027c72293f70e16126463586e70d564e943dc818d0c8e17ea0c6c09d04d205c40c68097043a4a4c6f6892d27660f9c3eb8c3523d91ee604e86fd013e39149fb80c906e6099400e821b048a1aac21b85630dfa1c2c37385d70c8e34d48818ba505524ddc3de87b905aa231433853778552191c2b186e70bae4fd49a887b1118b171446287dd1386348c4c5926f106a2db49df9376a74b027c722809d08c601e415193a504d2087404b818d0bf618c49d987d51386262c8f68a5b103a4f1c3be8b04a74b027403c82a300ee4d2c32385fb02e2063404b93a5043a09149b893f9a76a4efc41a898b13861f541f38b1ca7ef07ac9fc53d18e221fe49e8845f013e3914230854f27ed4fe60f185faa7a3027c72293d108c6142c9fbc82f27eb191c9fa85faa7a320bc9e853f583b619ca9f9c0fb253d4f2618d93c8a7e30f9c58d52878b0219dc922815b01e2053c1b8928700894fbe94f83809b272d1c6c98aba851f0e6c1cb82e3051d4fb661489f4a7d7262c92553e996222bf41f18e40a7cf2be46a88b02a7cb0c6c6e247118fea1c42117d2b7045d4f8e1f18b06a7c34ccc0d3894a9d9b0c6c5844a1f9cfe3b3450f4bbd977a1f5a9efc31b1b594f7606680428e231fe438853db962a2e4458053c7962e296c5815379969e2d0457a8c9d15853ebe9d58fae949f063404b47a9905e19cc0ed81fe85270a4c10e47118f5203249bc8719097e12d42608711086e1b9c9d790cd27b61b949e293bd0c62190c9e3837306d603340a88a4ea7b71c4438c84370dce4f749ef53c58a6e39129bcd3790ef633f438c8e8127bd4de667e8719096a1c4421b86e70dca4f6c9f086310c8e191473f8261278a4de29f0c71927bf20bc9e153db88d201e43888719096a1b9403683db19fa12fc26084370dce4f549ed80cf0bf64f7631886470c8a4dfc13093c6a7b7287c76693510c8e191400c53d98c624f5e6e58b1a9c9b18c47268b1aa7ab4d2c1a647a98ff21ea29e9c3ed15ed4f4632393c2a79f0ed41cd53cd8b4e033451d53c987ee2e5a971c37306d64b8c02151afa66e0d32728ce51235d1ea63fa87a899430fdc57d47a98dce1ea49e487a9019210dc65086310dce4f1a650c6430c8a191c6508714a6cb09841b94ca1a6ca005c6508bd106e54d963ca826126c94f2638293c8a7971f5499989bd0aa2332c5a28b4f196a2d229e4c631086e4edc3ea89bd1996208440e93b527561df465a8b6ca78f4f1458e8a5b16114f163ea89bd1042332c8ca935b963e0fdc58551958f760fdc9ad4a2d82de28b48ca816aa787130425f866ca7832c7c5b68b7316164ea63be8b90a6b74d6c58a47bb8f762c029aec31b07ee39e45c8902907fe40c465383b91d4200ec5d1535b94d62c623ddcb051daa298a3d4c0c9275e10dc373935d2782130425a84bf0e0a19bc33690430f521eec13392f726b60f9c9da93ab27522b82133c46907b601e42fd91030a7e076c00e801704ce0a9418053c1a75e10dc373908d08ca119c2fd850b269605c49de85790b8a292e1c08349149626f43ea8b1d16c6379e5b88b2f15b62de4579867b0e8234ea525cccb27820f9c5258faf16e62b7457a867b1bcd4f0658a8b1922e619ec3504a4b91f2335452583af1cf14ef62fd866f03b64c429aec6e7086e4ef426084bf0e0a19bc97f93b726ba4bdc9ad87d7137a332c9d586a107ce45ca9d5c3e716294bde2c080f723fe440c9d592f6a6bb4ef438286e708d20f6c03b85fb2296076c1b9836d03fe09141ba87d726ba270c9da898b106a4efe1f38b16a77b423423285fb00ee142c8a583730e2a39dc36b86d504c2011429f818d002d)) (q (ReplayFast.packedGroup 6 0x4d2c11f93fd1f5e292c6f38b1c94971f544de89c31966332c691940921de297450c93b5261e2dca3decd35004210dc373856308aa15e42e2807b0f7a0e9c1ec8a2707020dcc1228a4b16f22dc45b1874114d719ec71b8daa94971f547dc89bd1386271c0158ccb190e23e4691883321de292c535881f250a19ec34e8dab0e420e6458f4a6ba75629ac9dd4a4b94ba4ed469f881f05be10523dec6e70f7a292c10f8373048a3ee458e8b7916e24d3c5b14fb98faa26f44e189c5138e321c6918cc1106643bc9ba8fb920664bf4942cb1516ca4a1c55c503396562b5c6368abc9f734eac97e93b49a6b4a14337418f8bf605c43fa87fd086e1b9c4f79337031e28fc7dc8075253e099c11f8a4b069a0e0c1b642a5a7fe10c49a687f500421fe43fe85fb003e10bc06484370dce1a34355845308b21bf469a85ab0b464fdc8a585b913de4cdc03a8133069a0a941c1836b048a099417e93f9206534d606493ff003e0084218934d0ff21ff4355845308b2115c37e87f50bf605c488186e726e202740c293f7054e099403d8373278234d43de83a70faa26f44e18c8711f2262c40391ed07ce0e646db8e790e422c123dec2d50f621ef29b8c1710dce27bc99b834d276e1f744e1937113164d249da830f277e37dc1f38b108f7b1ef4339534d8fea1ff49ff80c9086e1b9c3fc934d279618c4a11542b84c2509e6a786e4a797114c218801f0c8a190c323801b0e2e4db4726826106e64f2c1b5534d8ffa1fe4a1386e7086e319c9d593bb276a19ec3a0934d0d3950a62808806a84f18c437e8ceaa84b1f549db542396ee4d0c5ba87d5137a332c64388071042397c53193aaa8432b941158acca83f2074410877d280150761df8dd6a8374dfc410541987da2c22a0bcc97160150562a88d50a82714bc29e87c4a823325c582540f861a1f12a06cad50efa2b5aa05c3ed1609502697e8a630e824ec2a03d33b04ba0062a02c2970439500e1898b06a7634ec456e540187da2c0a9ffc7fd02b94c2e58083ed26154ff61a68161068d4fee10f86a4a7ab32d45c28daaa7970dd4133539b968e2d246b88afca7332ce459d8d7115f54dfe1f68b06a68b2d8c9e58b36a6774d1400c415d8fea057292ccb1515922c5c92c8af6a11b4eac9854467809212a2133d3f7026905760ae8267118a03249d785c308ce1c1c381908d08ca01dc28587f9277a18c4322864726fe41c6533939b2521119e0ae82670b86433446293af08ce4e6441680770a1619dc3f5815b225d119e462871308ce4db22fbd3dd23a1119e0ae82670b86433446293af23fe12fc3fc93a30bee3a049de426784ce057446284670e1e4db23cdc3f72615099e0ae88c508ce1c1c38784c126764d5c064846920e201e418887f90f36393467e82670cdd41c603c8377224601b49a58346918b1fd4462861320e14f463fc93c9a7464f149e3cced15ed4f169d18db6a74b40a458353a1958a376456f5071a0e24e840ae5351a1c22bc22fbce450bee447e04f852b223d41c6462815d0d5641c43fc93a50e121c3423093512767153c04f852f26214d462c080f70dfe1c243dc9350a0e3057435588c50ff2391404f85350a5641c49d2c5790fca0d2a838c58123fe03fc0ff866e918b05743559071118a4e86384936ca7371f841bc912e918b1c349be8d330d5601dc9a58711069a0d1c0678377118a17ea9bbcb5d15aa278c57650f5845643d44f14e37970a1a72388c34d068e0dec081415d8fea1c4471b815d0e024dda71bc15d0e2238dc38593778c2634ca9aec5a308da09ba71bcb7502ba1c4438b8e370bfa10dc37384b508be4e8432185a2a6ab4e6c80fd01f0fa938b61278e5c9be320241d78d4715c126de1d783bf15c11ca6092913e8c9b1ca40c6cc95163505763fa87110dce1fe40c6815d0e161bf432689b7086e37c471653299b6e47b2716d3b3265249a43eb89bd138632cc643898b23da4c4c7168b6716062bb41fb93809c5b38b497153298faa270c4dd8d2313162e4c93791ed1c5a2d1c5818abb207f044c8144e2d8faa270c4c5826f22ca1df41fb881d15f218c481f49b78c9a1c440ae86fd0e161fe437389b7086e4df4231807709de38b2971cb1915ae4f245824e2d8c8617ec0b8914b199e16ac2dc846d25c62c745b88adb16d62c243be868107ee0c6c71652e38fb626f44e189bb138a321c47c8d2313162e4c66090ef23da4c4c9ba935d160609bc58249b78dce1fe4388815d0dfa1934385937d136e34d43eb89c3131647b446283e70bf605c49b84d35963a2dc456d8b6b167e2c245a6831b1c561a042a88fe4936f1c440ae870b0c9a0634231937d0d564d2c69a464d8e22057437e870b031a1fe4064864d1be2190c231807726fa4ca42fd914b0b560dcc24c80a104c91936388815d031a1fe4064864d0dfa4edc37384370e161bf42eb93550ac61bf438584370dce175c1ec92e30d5617142c080fb01e22e944db936704b6086c5e887b10a8e1914336536786d605441b953558ac64edc93492e38faa26f44e189c7190e348c4c5883321de49bc971826f106a1df48b2803f05ce4d2423a881d03ae217423b896d0c814d261f38b0ca5c7285458b93bf15762db4943c3af109a325420b90350e8e07d462c52698b8a47fa3d4c1a308391936388815d0e16118c9be86fd031a1fe435580c9086e) (ReplayFast.packedGroup 6 0x5526b9c6e7017e1f744de8cd5190e332c6b988430efa36dc05f86e70fba26f46438ccb19aa35cc6ff87fd275645cc7944d73a5fe2d7c5778ad71676440c98a83bf045615ac19d484395da35cc5ae42038fba270c4c589bd1326321c6658dff25fe4c2c94383e728165004989931514fe3ca440d8741106a09bc6c58dab084213f415c820317961ccc292884305194d562d6857ca61b04240a551dd825e121402340bf8ffa02fc58e87f9261917e63fc87fd276d14fe5b4883516dd0a9603c91dc817f02fc3fc93a30ffa05666db8b1a817f17e43fa87fd0ff24d34373870b017e0a9435a87670ee645740ac42a5847608e43fe87f902b2186c8ae858500f60d048e8914b27ba139429f8cea82b34d543fa87fd0ff21f549c0830f137a270c4e38c43190e348c4198a0b19d6329c0ac8b6d16ce0ebc42689410e920a9420b4159994e1df43c481591532297450c8b731cbe2cac2c4884d128240d420b91a721514e0658b877d16314d566db87fd0ff22c5c58c8ac9161a36ec40e89c31922348c4c58df7103e4d5458840bf817e4f022fcc7f50ffa1fe4373936d1bfe1c2c2fc93baa6e703dc2c253719b6e2c3a3afcdb715c1073618d90371b3e073406082528243048402146a98d521d7c8d64e7b8d061b225dbccd5190e328c5f0873f176d2e1e23b8b871cf5457607f915c89ef21b449e84f6a69f07549a75357876a0c541ca515b8d0a456a9aac1d714fa29042c485d722ea2abc024907b186231dc23a84aca0f7093483d53538276046a9a7c1cb029513de25584ad09ee150a971c1f5174547ae3099268817f1f544de89c31966321c4c591ed23d602fc5b38b0306360fdc1d78fdd100d02fe9718e2b0efa09bc41a916513f229e457c8df708ea11c41fd8afd1e860c8c4d78557017e03148d792a51ada2ab29a6c6a7019147ae56a8ad727522b1a2fcc5f915c246d691a8db68bf31f549a785d7137a32cc6438cd511f217e47008ca30a024d348da91eb15ad46d61da831507ce0ec48b2881f1042329c6148e9d153229748da45f99386262c4de8c87196627f453e8b0d162e2b2458c85f90efa4e04137881d1bee11b429284710c62075c5888f43063216ac4d78109025202fc9528aaea69f1f5c4de89c31966321c4c591ed269e2bbc5768adf1c562b129a7d34f269b4d345b3534fa5c64d361f39380a67b264c3985331990e2e3a994cb3108ee2d3a987c40308020062943d41f28164a1a97dc24f1c560c4c5dc8d8ea50f4d4c577515d8c361612804c017201142ee30a915c9f5f184c2be4f0d84764e0a701c77d1c3137fe3ee8cb31bcd05664108ca7103e45943c48a9914ba28645b98b2b1692250423b863f2176218c6b383c1206a3ae20aac36b06e60e0c0ac81551a69379e40f923513de459454a8a59142a40f45b649ef9532297450c903d16e517ce5b68add16f22c2c97d8af4854b469c99e418f859e0f7a0aec18f0a2203240ae86131bcd05763fa80c9054a063c28885fd0ffa17cc0ae842f1bfe4e2c30989ee9bff17f421b86e70dfa11646ff930f16e937fe21785a30b561bf49b685b90dfa10bc2fe86e71e1a0e041b386e50ef62dd43ea89bd190e06349dd881e93df10dc373846b0e0a43fa064c7f51f5e063c28880c91bfe27bc21b86e70ffa1fe42fe934325fe4e8c40f9395275537fe373843701923ebc0c785fd0a220a9423593270ffa1fe494348c5877e2bca064c7f51c06063c2888faf13de1ff4462801f0d56032421b87f90c321b9c2fe932926da1c441d3912306ee09141a580d527124e8c9dd93bf276a06346ff9330a6534f040c693a313a626249944e038fea1fe47d787fd118a1aac152818f0dce10dc2fe9287003e10bc2d1934d1c064ee29a6c9d319665092701c5fd1be2380c9cb834d27fa040a988cacf168e2d2457e824f26614c3e9aa9386a50f4e1c9aa93b6a50b46dc38851df877e2bc2757c30b1d5d46be566824f15f5440e6a38aeea0e32dc40578b3aa0672b54a008e589f7319e40024faf8c26063a6f3c6ff0e0e11aa4f7c7090e1e11aa4dfcad916ee2d8458d8af10456004a3dccdf708ee26fa2f8cb0d15962ca47168af88bab0be417a86e4854b17c40c7c0c927fe007c218818f0ff217543dc89ef0ffa17ec88187df097e142c2a79357013e0a924f7c7b9086200843fe801f085e1164228871313de027c04e93f70f3e3ebc8ef49ef8bf64cdc4f793110fca379a51fc5c3276619ba3dcc4310ffa17ec384870f0f7228fc9ab8c6b905a4fd23dcc431003e440c2e18d348bab1ff42ea93ff0ff2063c0648fb918d618c481990710e0e1ee2838d35720e211aa525d2ff149541c6389807720e2299c3f29290a06718c437f93009f7331ac318842f08b21144389942b14cd3ebe64c936c9bcf0d249b64c6b8c8a191c00d4a4b92fa262434e93188f7b1ef45318aee8f7b298c7ba8ad68e332cac56b8b4915de2cec0178abc8bab1fe40c787fd0c621c0c67544c1959e2d1c7158afc854f20743be9410831f4ffc9a6818f003e10c488193730e3210c43fa87fd0bf6007c8818457054a027c2a7882f0ce50a96355936d13de46ba0c7d3ff003e10c49a691031a6a13049a693ff003e10c48818d350fea0a942fd817100421fe43fe842f019210dc37385d7031e02740e1818527ee0a9c63587150d721ef423585d500f2))) (q (q (ReplayFast.packedGroup 6 0x51d46db521ba11a4bfc9c4844724354e2658c8ad7289a2c1290dc7412435317e5878b2115f651345664bf797ee317a98dc4472635317e5918b4f16922ccc5a29477088e4c4462f8cb4a6b7007c0995195a712454a5fbd2ff28f651a45fb935b000a261c4c58ccb232a51f42a8844728f2232aa3ecca1161d51aea358570a8f74bfca34881e97ef2b2c5958b21161a2be42a88bf71c5551e6580831b162951a6a39947527021df42a8847715ae51a458254778efa2d22a3ac77d165551ce3be8b3aa8df23bc4c4946ea8e32c7c5988add289e2c2aa37c0050be151b65908afb289e2b32688cd111b1151ae0d39066a8d30c6c7f2924aa5b70c6c1d7884d07c64b6a7c6cf8d1699519e11d86b4a8cb2c6c5b49463960e38b456c546196ce2c147168ad6a8bf0b3c0d8807aa14b13f4852545d95d619e4576545b87522bc2151c2c7054551661d78b14a8af077c0f4816ca8ab4cbca238b06a8a7213458d545196822d3c6ad8af4a89351245b5544f88ee51367168bb92495512e58791af1dba2bea3d8c3c90f6151267168b08a88f0c6c4875445a7722a02a21c019003625caa20c74513810d563668355119950fe5ae8b37282a2d12a1ecb2116462b8c2a89424a8770c0c9fe543986360e5aa1bcad31c5a2c02a1ad34f00920c228aec07522b950ce64a8b10a85f048c021525f838e07da6ffc3a91635334607d90cc817f1fd405f4155a4be186a064d42f01fa3344064861a817f055405f8b6102aa2da40aa8dff16ed419e03389670c1d37fe0aa8dff0ff24c026ffc15516ea1b9c3ea8155143a2a743738dff20cd50c60da81b7069115fe6a385fd0afd50be2e491fe8193497c06452e99eca4ba45ce47b1852e08d43d8542d8d4230fc6fa5425862a2332a11c88906bd269e18d89a6a83f154457d4f69999633547b4890ea813007408153ff865a4cca9fec3a908294fe6588831515cd4fd60d18a92a7970ae440353c19b962b829dcc0ad014e2a2423b84aca76f2e643e5806aa5ab023c0d192d4a75b0cb42b850a18c1642826d4c5750ada03946d4509b8e9a426a2fccc95162d05560aa85f8a7531d0433c8e2b130e332c6439201196a46c46c584410c1601ca9cac9d3207a210e1f78842a717238c81e447d8f0e11f43645389848a0daa9c3c403080240225c2cfc5170a27ca90fcccb11f23f1442f8ba1118e2e240e88399243e0e5a991c0a90156106a805c01720154bde165830ca40f030c0a342dd9f62207c16e82e704f94756126878901294296280869c827f271c41989bd190e0f0c09f88089f5f321c665874b23aa49c2424c03f007a1b320aac7f902a916761838848870f0f1c2ce4155817e1c5437392ff070e2d7c0aa90a5275a26f46658de10b823eba6f0c6e7086e378406450a595ae2d9c5af92ff0fea1f5459d8b73104220743c48d051432297454c89bd1996321c7e291b1108725049034155870e2d9c05f8b5f02aa4bfc38a87f50dce1f544de8b7315ae1b9c42186310b82184c97b8d3490870c9c24e8842a0e3182c8ce88089087332c59d91b11386262c53f89c71066271466089bb17263f146438a1914ba2a642eb89411086019c5d08ca712462e24838863f16924294006824908fe1b328d8c4490e961a72852cb05194e321c4a08a1914ba2a644208ba11ace2e247b291a703aa243c20b83af22ea0c9455e80bd028d41c612786cd06be16440ea8c3090872cec50c8a5d1532206c3648843224211243049070870f02fc373838715aa2d748d89387214a4c8a9c3c6e71a4d429650a8a59152a332c6438f29196a362c6d5822909fa06a46b3881d214a20828d8cb5d25fe1b9c2eb87d5137a46c4991c7f516d946c63a08a15152a332c64389931e5232d46c58dab0572088c27e81a910be019c46389371ef22f2c39b8785075e0a327bcc52123610e1e0aa80bf0e2a1b9c3be9323070e20743fa8a7113e22b743ea8dff937a270c6658c8713163ca465a8d8b1b5609bc53f9165057213f40d49120870f4bfc24e83868857332c6438090870f1fd43eb91651386262c13789bd0efa0fd4124824f049a207419385d7268a075c2928993190e00f475e886711862fbc215890f070e37fc032828d1ef110ae292858b085611fa9a2cdb70ffa29f21c3c385070e36ac9dd4dff9222230c6ff53238fea02fc569877d02aa1c5437385d726462074318854d0b82184c33792f7a5ee15f2991c49d166e29545488a110efa4bfc3eb881d137a270c621898b04de1e0484891650a4a3af40eb89151f96219c4878bef264641cc6185323966e2d9400580bd08fe16246c493450c121132943c7f7162d076e0ed81ad03fd440e2a685b50cd905563fa81549bff225400584dd0e621ce43a282e09ae7184c83248438fae270c4c5881d0d92207c29281d71861080e1158f2882ab02fc97f86e70bae37fc3ee89bd1386332c4c9898b02aa2a945b68b6516e64eec56e932326be2bd441a826f27620e141f78c372312149475e86a10e86230c488842105c213745e241558dce02fc3ee89c3131626f466a8c87199637fc97f87151ae6055454c8a5d14322d7c5b38aef15ae440c98a8a7f07e2449c8eb83bf045617f421b833b01aa069c2bf8ba10b5e2e247ef8b4882ab175c37380bf04061f744e1898b137a321c6ff83e110861df441a881d048a18c43fe93a70bfa) (ReplayFast.packedGroup 6 0x4f425d8c5cd094e099c5d88de78fda0ddc9b64bb18cf2129c9c54a4b968e2bb456a8abb005e2ca2253c82d04ce129c517c5b70fcd20ee33a866d037217860ee81fe894f51ec6f3882d04ce129c1bb83790bc22c549958ae115922abc0128a2316191786a3d84a7252e0de41bb8de7075e17845ae8b4715da2b5455d8551062a00948a18b29086e173489445e1a8f6129c1bb83af06a2379c2f08a1114aa2a445178aeb062a4eac9e845e1905a099c3f3867928f6129c1bb83af1bce17849378d288bc351ec25385cd12420ddc1d783791bce20b43e982670bae154441d8a4b13ea28e453a8aab15c62b1438d847707ce3f7c80d8fcd2766249c49291d50c16182490f9170894f51ec6f38267094e2c5c58a932b15ee19e42f085d106f6058c5708e511592507458645e196222c5c1338aaf0bc22c342e680b48bc3453c56444a7a8f6379c2538b5d16062d1c1f1831b0aa217845d88abb06f64c722f0c8ed121e1fe472544a7a8f6379c13384a7142229545488b0107c60c6c2f0837b15d62b4c716892f91de40f22f0cb450aa2178455c8113176223cc46d859708ee02d459345e18b9a17445938ab908ee45e45d844a7a8f6379c1338679125e129c1d785e106f6058c9378b228bc32bf44168267156a02d459184470dd60ce456744a78cf2379c41682670aa217841bd8e51121e23b44c381631f7217c20b1c82d0a9a129c3368163229a133421793ae8bc315444168267016a1784a1e40b5905a153433a866d037207fc04f80b4925f51ec6f3882d04ce17342e8943d125e34a4375947e925f20b42e685d1287a15442f0c3e71f560c6c57c8ac70bc224ba7d5c5510cf2243c476898717623ee457c4de7961e379c41682670fcd379e59b85cd0b6e17447d583771bcd3eae2eb8faaa8ff34a457e908d159d50f6556831b287951be1f393d0a87b19e45588ab50aa23f967f28fb890770c541d7883b0cf20c54a3780e3066a239446f88e3131650f47dc8a89149a0f9c81e546f862a28c45368ab1156a0f9ca37547b84ce51aaa37d03d13123ee2a35c82d0fd13eae59c8a05150a2cdc5598ca115f62c845998679075e0c6c3758bb111da332c64388f9173232548188fab072d517e18d91451c59515659b8bcb1675514646b903c9b3f40f44778d9ea7a3038c83ad07520794ef618d890f11da054a9d9c5510cf232546db8dcb13a61e1c3c4863f1286235c433856d06420c8c8f352f3a7120d241a5934b28bd48b6167807a9f73154433c88cb1766111c3758fb925e61a743bd922ca7531f2417987a2a713033c0d78102a6e71fe458c52af8cf2111c79552ab8de62b4a908cd23095d099e3fa82669e573cac2b6430f90525152133c30f04ce2da28cad3b3277945767f280049e3b1fe43b841cd87c6073230dc7f90c352fde2238b2c8c374d0c9d18b6116962cf45968f1d2421099e187826726d91396a288ac2891f2624a37931084cf0c3c9e8848f017e0ddc5fb934d22ba0a9430d807b22924dcc2be85cb07ba0d1c11c91d1008613941334bf7817e0c3c5fb513b84ca448a5fbc7f90dce2fdc5bb4fe98c26170c2be4bf7a7122d82247c7f9061e4f2405f913b27521c3418783771fd22fdc713823b23a204bc7f483770b6e123c95592af069144ee3fc80bf27521c3418786e7232a4e8c58d8b6f0d0244ea8cad3a306ee2d2c5b7932f1e3a1a040bf9194a7530c3c9d48b7697ef0ddc5fb53a9861e4ea45b05443a7ba289a9d4c30f0ff21b9ca218b6f143a298454e8b3d15b24ea45835443861e1fe4a2180bea8d30b24165834ca8ab173466d54438dce4e228cacc99021246529c2c447270944ee56c8b0728aa44eaa11c01728854e2e56c8b0728aa23b47164d9d843e36729c4c37718062dba187c7f9061d4c765768a9514b2285458b93bf27164dda516c0fd06f6172c5164f4f9e9e261a98dc8c90226508c4aa526f959e2b9c18a8dd6a43b17447824de7940a2a145248acd15ca278c1f3938a925f111c23b83e70cf249bc80d8339124e249449789f91996310c5ee898510662e145cc919f243a379a937d44d1559486e11588cd12f22f6a846c447067131ce2238349068e035410f8c72808b085c0224fcd9fbe0f9c1d78679130e26346658c8711b62e644a0881f1aa21e2490f4d1f9a3e2b3a6f3c679109247546f3847708ea2a245d14de79092492c3648a790f0e2e8a187c0bf105a0c3a601c42b130e20d48b2824507c2448a5fbcfe91ad11ece10f8f28867301241fb8c02861f02fc18786130b8619b42be87b302b90c3e05f87090e1e1b9c1878b1716ba2d9c59c8b2916da111c1d793d4861f02fc38492ff0e1e1b9c2eb8bf7149616dc9138cdb08da486c1878b1f16622d9456e8af5062a0ea46eb430fa5fe0c3c19c931b27110ce65af8aeb275609bc4c48338861f25e44be8bdd1bce0c3c3644a4ba5fe486c5258b4f16e628945528b3116ca154423b935f088e390c36487430e8a261c621946b1b5d292e9c4908d24364bfc22394691432297454c8ad71692397c9da8b85103e3f7c525874b263a0ddc66d85d11ad249bc10f8fcd124d4c7698e93952469292e5258a96a8d351a45889479a8ee36daa34c447196a25e45ee9316a4372c3c62fd4731b6d2fde05f870925fe1c3c3738bf7244e11b462f921b163e2cc456e944d1615486e90d9389961a)) (q (ReplayFast.packedGroup 6 0x1f9aa6ecb61157e2b640128b2ca9b7125491354d98cbe1f9aa68cf2929a1535e258866ea9ab1b643e14ec180ee3b02a69c22b15b12fde5fb856c978f532c6728bc70db91e7e17f879ea947006c00c94a2a9a33ea459554cf95d60c4c58054cd8dc21b6c17e879e943f4b2450f54cb8dc2436c36d45338a6e14cc36d54c98dba14ec3705475a8ea2ca2a63c6810e65053e0a7866ea98b25f453152ab92424aac59347198e322d7a955d2ab16b9530e1f68ed4805f2d3c5a08b6516622bd456e802f1585530616587c8a6df008479d5163a6de006c00b8019256626944ba900b1356154423b86f322c552fe5258b5ca97b237c6fa4509a96e1abc284807aa83f507c57e54bb86263512a5cd1a7082d52de35982d10d5d52d69d18ceca9670c4c8b652bf97a24afa927d36f249e26947e8900b12ee25d48469422a96351cc59c54af9432297454c8ba2a95b284452a8a911745528e02380430b55524e094837929263cd2a1ecb6d16ca19e4a5140b58ffa02d4318943ca9571f243df82f3061952a6594947519da2be2a53d10f207952963a08aeea9471bac5ed538b86260efc1f68fc3190e3354487938b10110a9e153940110415286189929ca93f23bca3248f786f623daa4ec3a91a89526e5fc8ce519314c3698685aaa9332c1c6bb8af09bcf379c5b454978802100c5e8836ea92b0b4c1ef549399ca0dbaa48c6790dd631caa47c9431ab5479e4a188d70ada0c7c18e91e698071bb46014c4f8aa2313a67dc76519f51dde03b80750eed523603a823b13fd522e1bd9489a36e46f41a4823b01f201eaa43c6b502ba1ac273dc47b1cf5521659586f315ad520e3849054a9030fa483953cf86264f3ca28480f990e203aa3fc03f007600f48a9547b88f6112aa38c61d0901514618983ed28a151be1bc8e86a8db045c08a8b8a93a317344e8544f8ff24d8aa1ec7f919d550764a1856ea7d721c407353d1842e0992743c70f1d0d4f3e94c8d8ea78b372c58b4d2b905a1c3c2a68d2aa767351455c53af96c237a456c536f802e006c9b7538b8ace0cd24d2c017003600644d2536f803226d2937cb23075249ba98ec3a9062a35144f18aa89e830c0c7a052a9932e232a1f2c3e5206d4a96072856ea18f154c863529d877e4f42039c6ed00e52e1e3778b86891f0c4c2474c6d8df631b294bc55325390d163768344a18f00a48634cab8a5232aa039cf3d00e528fe3098a3e9f0f02ac7c350d7862a435a724c6ed1c91499637d92a4a4c706f4954521f849e498a904c6e914fd45de3799176a3ab1bb48ea47818d021e0267bc31519ed33462e28cd0a3bb0c549e751c78a2a49927bcc54d24112f661308bd889e313c47bc49f78af6471a218c43113ed01a61698068a2f302a4055841ca27b1d74358512987de1e24411503381c635326c9cd931605406e5998ab3207e2bea7f2c5bb0b4a47742d140b58fea02d27e6c3351f73509446f4f27a84a237c6a24f2396be2cac6eb8ad69d173a2c59940b584ce02d42db87e7105a1fe40acd3a302b1392e2db87e7105a4db2720cbb91c55379e59686f315b1317e5878c5f167132865878b3916662acc57d947d16422b348d7811308ee0d8498d88f10f964faa5d6c2392365186e28886ae891f038c5d640b584ce02d45a08b4f0aa2123c5bb8b4f16da20b46f38fab194a2cc45858ac3229e2b72247c0b516ee02d458f8af507520c545a08b4f0aa22db4133848f0eea2b0c6a287f911be2dcc34088cc891f02d45a78b6d04ce379c3fc8b730d0251c205ac0b5091e2c6c05a848f0ff24f12247c267105a379c7d587f9194a4dbc7d58e4b11de4fa46508551091e2c0c18d9032891f390472588ef0c3640fca3085f10f9a2b1c3be86f3091d392e1f383af120e274c20a884d103e0c0c39f913c9c832af45568ab115521a04a274ca19c962ce24f4c0e31286238c64e8f2306751dd62e88774816b4db405a8267105a379c6508eed0ff239044f48b17142a296454a8b3915da367c55d4e4196662c445048a89149a2b9c6cf8ab49c331df48ae49e993d229f4520932b161a2c645578ac9270211dc37980490d023f7c1378e19131a18fc40f839107de13da4f4c3af1c8215441d789e9236a0c546a288df11c6233434093b513dd27a6555831507ce27a2720ca05150a29245908ae515662b341f3903d08ee1bcc02488e312523c9c2554ca184ce20b47288e4119422c5c50a8a59152a2ce45768b03075e0f8c9e88abb0ba21f9a720cb1114122a245268afd15ce0f8c81e88ef1c81392e996946c9b3f0f9c7254ca1905a1f9c2e887f91ca232845878ae115ee0b645574ca1875e32846cf89f914f228f456f946f1559367e1f1855113d240fc4768cd5135e351457749e9955627b45188a6d157a27a481e4ca1940a2a145248ae515f6328455981131b3d379e4168a2297630b243e4461b91de235c3409460894f08e45e740b5894e02d42db826702c72fc45bb40b5894e2d0458f826716ee2d3c5b28b6d105a02d4598816306360c545858fab15e9058e2a886791fc902d641685cd0fe2058c05a44a7894e2c6c5b084a716d2186c91385b70b4a042423684a704ce379c5d88b069b430dec3f64d9f8636367a5d8d02911e22b644c586ed1b41186e2538b61094e2c6c2538b691762129c30d4fab86ee1fa25d8c4a717622da2725c3af062a) (ReplayFast.packedGroup 6 0x2d52abcd1e50ae25156598844716c935965a88b3515a22d546b28b24a6370d349c183c923091e9e3d3834d07a600448c2c54b29551e9e19f8103037a20623d2c77b0e0620b43f385c30b9a3eac62e8ca503061cfc3d387a50fee1fd45038769002218a40fc834d0ce60354318918515f62ccc5598b0f063631ac6d65185aade39f4745c3e7104939f658a8b0d15922c646b2c67b088e1be46a947a58e7e00748ab8711074e0b4c1ee87fd0f4a2cc45618add16162d041f68b4f16ca1be408984471aca0d7a3d2c80713a627544a18997103e207425986350f4a2d145998b23088e4bb23d2c6010bb65152259c3ed15fd060e3818183004208e47bd84b32aae1e943f385cd0b862f3a259c82d0e06060c11c86b31a6e00843f384b3179e304495084971b131e4c1664183905a060a697d5b113a531aeab78e7c9017121c8c241838e061f9c2e195af0e063eac8c287e9085e1acc35787730ec60cf4a4184910866121c697948d10161b743ca87a71d1631ac3bd818318c931ae30c8c6a98cb33b457f41838ef6175c3ff818302fe39b2427c6351049202ead787031f5646142438ca50fce34bc3f4842f0d661abc3b981950ec61cfc19e8341043e520c236824504c60b5c66b865f0cd607040b8880b0ffa213c5a78b33151229345048acf15fa2c8c5a183ed2482325c65389d313b218ec4a188330b3a42a2427c84f15fe2cd455b956f07da4c6a427c6350ab2164c4a6890d0bd2325c57d86011615202eabc880b109e56c447d93c714ce206cad98edd1cf223cc46d8c650b2e044c1d78ac298cb154496d8b40909f28f44fc8a7915f62c145638b0b155a2bdc30483af100e31944ec8307050e0afa405d5b515f62c2c5568af7283e202c1d783e713a627644a18c69106636244278596ab6b56c44e993c714ce206cad98edd11e6236cada880b158555e6abc8b4eab6b044c2cb8551100a2d02ad9caaf16224cac98d55b191de31a472e8aaf16224cac46455af8e062fd44168fab0fce46142e692a1092e335c13194c899af0bcc66b5185a30a555aad6d5570f26550a405c3af101556ae1f6835eab530f2c1d255a78c9632b2ad2c5792721568e87e8d07013e496aad0c90711de299c7ae8d90ab2f169c2d181eb2b2d567e0f5925aa78f36dc9e3559b8b62566aa4cd37f293156762fe9148a1fb16c487e559bab2a566c87ed0fd17a9566e2d895972b33027c0f58d072529565e92d81330b02007c3158464ab2b160c08080cd003e564e5ea8f330b4d540e2e59502ab231bd43ea558fa2622f6aac6c5c329e9562e164830cab130084ac3c2171e2d561623884751715560e210847e897712ec02955818dea42f2abfd1830d0e1d3aabed125062e1d3c344890ea0eb0efc83a557b8fee2c6a6cecd9d0ae155e657e92db162155de2598463092e15e48af55758a6613aa632c3af07ce31944828415082e3e1c0fa8ba0a5c7105420b830525c555ce2438453099155c633c8d84aadf154c2a88b42aadb0c6406c83368653332c7948225186e321c33d8d8b1b56429419483c7121e216c2b08c58aad702f40d28b9aaad30bcc3e1526d81fe0dec2e5926d02dd559e2d2812729453e8e1df83ed1a8e40f47d189d8aacb0efc3008946aac70fb44978152aac32c7467b8af2a0cb20ac83241c78392071c1ad5077aa8e2cfa80ec23b0d6107162fe901c832f07140cb9076aabf1d1c3a4885a9357006c00b8019135555763928394aab707dc20d501b8b9e19b264dcc9b06b13a2e00d94f891a72ccc5878afb1d16234c80d4f199e32039aaacc7670f85555e37e86daa947005ca5155558436098aaa9c24f0501554633d954eaa9b216c6b388392a9a045488a42c385860a82aa7c3132349547e092951ea38300fc01d91c1149955364318b9d022a18728e5c03f0076472c526554b888e4cca935cb7524d62d82aa4cb610dea2cb2aa3cb2f088e2d8aaa2c3ab1741550e37f94ca9c7b00ec71e5541aa322ca4a9fc6f516b93ade59f8b3b166e3adc5a0526fa4de2b9aa9ecb0d22e619ec6cc553b965a355c5b0530da61a2da2a9cd2790fad54de38280beaa6b29d48608a70aa6750dc58a526b8dee2b62034c06924d554c65b28cf116d954be11c86b4aa5b2dcc33d8b64aa570144264552985da2782a93c23b1efd54966ec8ad8aa471bbc3788acaaa430bb43e1551f86ea0db2986c6ef1659128e23684a326195476a888af4aa3708dc35855198dd21bbc593551792f62efc938551596ca2bd48c48adc8a1314cc72286af0eee1422a89c6a702b94d6666a8c87274e4d645b25511a06e2c7aa87cb7116c61d045bc550d8dea1bdc565550b877e2ef2a84c4870989541e21986daa23b44745b4505fa0be025aa59c3bf29653d3e33c8313249608ac7a755058cf253faa81c0f10b0505562e591ff01fa0dec0aa85cb06f62dfc0ae87ecaa030ebc4e788eca9ff2a9c3e7914ea9fb4ddc58b4c278e1a309aa7dcaa708ee1f2c4644aa788ee093c0898aa7249553e624b94caa9ef2f3c79d823d00f2118aa7ac8290fcd53ce299843329954a9e9538a26a9e31fa432d87eca9df1cfc3579342a9db2c6c76e8b0693d70dec4f554eb84c21b7aa74c8ef1aed539e69b8018a9cb1cfc7bd54e387da2c2aa70c5390a7a1b6a179c2f305de1b7232cc6590cba1f9aa6fc2f505f21b72329c6530cae)))) (q (q (q (ReplayFast.packedGroup 6 0x25748c380b4812b006400d8017136a154c6e3897320161be424e8409012a26c43fb89631b9a29dc0818ca5249d37362048fd10636006c00c80171b8e25cc4da8025075225dc7f185d119be25d204ac0190036005c4da85531b8e25cc80586f9088e18042b6894512922ecc474809514ee08ac1df906e812b2514691893f17ba006c00c80171b8e25cc80586f9136a111c2048fd1020632944ba8977049e02547be877b0a820b326e3c0190036005c24e84091fa2011cad6870912ea371c53b900b1b9a520c4d58681105a32944bb94ff18ba4aca6e6c01b0e12118c285851300f220b4a554dc78032006c00b80472b5a02d45478709136a0c9c6e385fd0c0226c441387630fee206473384630d5d371e00c801b002e26d402395ad016a2a3c2a984091fa225d43848dc713621d8c95083131b9a3caa6e3c0190036005c4da80472b5a02d4547855308123f444ba8709077e371c3408bcf1356087ca418df5086e45ba6e3c4091fa20c4c46689cd1a8d287e1278313022653ec6e38a86881344fc5e88bf914ee006400d8017008e255c0208901006e4a5c4bb8a1f105a495c2e189a50fce402c373870912e608ac20487f706e6445c1f094a6881344fc5e8840906e532fe2d88a3a943f20b400c801b002e26d489f8bd117f229dc94b897701c6287c95992a7016a32fc00c801b002e26d45478553201644fc5e88bf914ee269450194230e1253da953c0190036005c8b1c04717a21c0c3704a1f8032006c00b929712ee44fc5e88bf914ee011c8b18703143d458e2c480190036005c4da8975016a2a3c31a916301c6006400d8017008e0104627847724ae26928b1c0b5151e006400d8017136a011c020860113621fcc8b192578b9a495a950c6810fe626aa94bc379257d4a161f6831320e9495e3879140a3e703ec0fe8166a3df156c343890ea2af0dcc4d951358ff62dca863c5b5091a16a22a4c6210a91421e50380ff1d5941a624985a50247049c09194e7008541862d081eb29953b6ea7094cb03d6169a76cd0c7103914c62468ddd20c214c4a664d879b0e3b6273ecf111cc3495c37047c791c23f4c09387c69c231f3c19a4e09a3e6027c76d81b98cda19d40dc81fe9b1314ec26643e99ace44d41f48313063a0d7c125822e8eff188c7568e61103115a626c877f0e610cae6438c430aa647e4402856d057a069427f8d671082019c43b8919134238242b480e706563624abf890e8ad3002c05e85689c13310c2a9856d09fe243422384390e9e362407380bd0176243c39192969b13310c2b684ff1fce55f45ce4d65aa263fa254bd133152d358664390249a5f0a241ca4c57875a551261ace09101126b63fd8b0e91a72c7c3fe8b5a8f4f38444a6477984be43c41b54711aa0e14cc62b40cd944e0334953450f8ffa4f1a233c021085e461a09bc82710321dac503876901fe16144d6802108c9040e0c18703105a329462e8fab0fce1fa42e685c30206007c010918708da358409b87f70fea1fcc9e986630f4e234c39f876b102a26b406a8d651cfa1c448c3846d0c6a143c412877b0dba091413184670a82335a388cb45159e2bf45918fa10df24e12287c63520c5119e4a889551a4622249c48b01158e2be455686f9088e119a09bc70318ba20b47d581030042461c23687e70b8617346528183026e1e3436e824504c60bcc3e0873f0ff21fec2878afd15fe22ec57b450f8cc64f4c83495b12b66274c426413783061c0c41687e70b86040c01085cd1f563174652850f0ffa04dc3bc840b26561c44535c77b1b6d04de63581368ef31c0c41687e70b863eac0818021230e11b428787fd194a31740c185cd20d2086c388d3d3230e11b436e824504c656c4ad982f313a60ebc3e0873f100d143e3818c5d105a3eac0c187e70b8635840818021230e11b400f85cd194a198c83487111b121dec36e824504c60bcc66b850f0f82150439f9157250a234c53581371a5e201a388c183105a1c0c62e8fab0fce17342e181030042198c6b0801f186a33b43bd86dd04c60bcc28787c10ef2455c1698710986b2bec5808ac715f23b5409b86f9088e30d46a9506996622b0c56e8b0b16822d3c5b294550092232437c9069095535860818703105a3eac010918708da329462e87e90fce170c2e68183043e0cf41a0823f28d20b443e087c90ef61e342a0865f10324f1c3fe86631b1235845988ac315ba2c2c5a08b4f16ca515408990869ac3198c6768d60a10f1be48434e0f8c6a325a6b0cafb16022b1c57c8aff0df235826c4cced160219ec5824a6b98d60ebc5354c6ba3de2c2a535cb15161a2c44564932b273a1be4223908682071c0c41687e70b9a31743d281031c1e1c0c4168fab18ba1f9c2e691870f4b125c95080a11b11040e381882d1f56040c8c3466398d655bc599421b8ef64f1a09bcafb16022c145638af916163b5437c844714d5040e3818f6f105a1fa43f385c31f5631746528183003a04dc36d86e10ef61e4c86d824504361e943d3931b0c8e1ff42028103069a0e9c9a595750cc605c4a1c93d387ce4f4aa1cd4391b6e2bdaa1cd38911da321c47c94392b532c5458f8dab1631198e32385fb0cc607ba76aced516154e2676e939d06bd040e9c48103036a07ba98dc703105a1f9c2e18ca50fd200743d387ff26364e24081817f2b5156be5a88b5b0e82) (ReplayFast.packedGroup 6 0x142485d85faab9f16dc3f644a78042129aae6c45700f5572e3bd8f10ab931d8c38495c7a91a570aae2c7f328e5570607c95c0ab8720ac50994ab1032152c00855c186ea0d22adfc9a10ea54be60798096896312c497c4da59cfe1e424d5c7030ec61ac43579187104e00cc62e81031b4a0df43c8825f29ee08f421782cf0592555c40c89ab0f9156f679d87e906fa3e6473e94f709224d82addc37b0ba231faadccafb235e363a787c7551e1d56de4f0873c91fb237447e55b58a7207ac00b55b38b862fc2ad8c5c7249954a60a5814d017203aa9b7c7bf0f82151c21895290e791e46a6486e11e2e4d849b740458042007402286d50d611e3e3c78791002d56b6263833700de0cec18c83bd22d155fe414921caafb077c0ee8372aac743644025549974e2d2aaa2c60116ad54ce56f8e0f15cd10fe6bc843f1741544e37488ea9dbb0c6c8a28edc983b1e5c60e4dd5877e3752a83c5cb06f603f40b55501892a538494a54fb8c6a2d5aa6cc97d1286235c5ed832d0ae5529e6ac8abea94706cc03d548b8b864ab42c08fef01eb03d404b54818626376aa36c82d0ff64c02a1cd3930692289c11a83dca8630ddc5d6913b23a234042db8134a84733cc920513b86ee474404e81e9227546a62a991e50ada01ac07080db23510fe63c483f9103d3d163fc92490e791a0e3418f44a83f121c22884c4a73b36dc58e5389802e097414e879906013b3e12e8ecf0db94e162498edb9db6168a98dc079052e46dc1d252bf8b4e41842d152ada4a64ab2959c017254f192c2d292a183ba19ba8e3c58100d2471a94bc6b10d5e08ec230807aa4e703fc3128580a49f0b4411f4f3d9e7a284204cc7970f32005a04bc0970131026eaa487d48133026c04c80168eb326f4643880524e62d3a281c78d00f21d643e18503249d4a3ea808e5ca49f1fec39e8e912209480e071822b0626376c61f90a2a30f17445f951818f2a1e4c00b516f999216aa8b1c63516b5455e2458ecaa2832e244368ba113523ebc3c54ef589fa0e5c1ca819d04263bd400788391aa2216c143868aa27f2ad45678b23166600945a2511796220c6c57e50f786ea3cd285fc57d0b02116c859c0ff00f541be2e08ff4a0d3346483485a29c3b26f44868e1ca0171dec64d4c7998f240a2080c4991a0e007c0805009a17e44ba7f1c1dd0b493f46a1881fe9cff085c1314cd7848a490a166ccd70599380e07e8dcd8b8a42da6e3c5532301337e18d8b9306c21b0c128856111992a1e01d803d150e28f265fc81d05d620825e8c70321c12ee62ac915c970f08ac31190b70afa035421b90f696ff1fdc57b882916062ee43fa8b0115fe1fcc33c8b05158e1bb45e8870f16fe2bec2e18623216e1fac09bc33f026d2dfe57c8bb916022c0c376877d0cf220a42a98447184e2bf42db8b8716fd309e2a9927e97a31f9c62e85cd0b862bf4a0f8a8f08ee2be25dcc829160e1c243b1948d0d621fa4509833d10312e1e581846d0fe62c143be87f727a6168c318882496ff09bc4c3898d1de20e4456f84ab1bca01245564a8f8c6a380a53bc70d13b6117c613918d099e199482c4a3b8b6e53d24d9c32707520ccc4d9931d284126d656889e316a126ce9d98b36935720a43d594d892eb23bc46b86792a65011e289857c806f111c558401b86ee0d2200cc0c324c9005e00b8bd10032006c89f8037008e25d24d2c6f70405255e3a483c5100d0d1630487471009011e023877b1cfd011e1a2881e806f006c00b8019006e26cc5e8804707c244fc1b94901809213da023c01b002e00648b289ab008e4acc5d39202808f208431894a2806f008c804900b0de21f744dd8b931386262c00c801b002e011c4ab8901006e44fc12783ed24f60d7c6c787cd063e325c4da881f0d9a18c42c881d50f124acc5c485a91af211c42da89a4936b34143c385250d9d26c63e68317063220e47a188670f121b2a4bbc5c1228125be4dd8b93049e270c4c586f10d961f341ae835903a61a0c3679091130a32445c38113022a41cc5ce90b320f5258e2f684f5100925864b085011ace183415d8dd48813156431a8eef0b2610a426f434587c20fb48ab403199a6038c01840cb862a15640bc810d01b2444406588e6812b0c54947404186ba0d7c18f831d2901008e00c80170036008c04a89a50032006c00b80470082495a04ac01b0032005c4b78095136225dc2e580170032006c65f92b3008e0d14a1195ad12ea11dc38484091fa20fb412789b5289a492c4b1898f111239ac53b8b7f08c2522a4dac24f0de611dc00d8019002e255c48080370f961f3434286810d06363c4d588f111e61d54648898b11b61ac436785972332087c7d8946c9363006400d8017008e0d14a1195ad12ea025465f92b308123f448058973a9fe1f2c8a7434588123f4400b80190036025465f92b3068a25dc805950522c625d24aec3132ac50d1641680950b96337c4ba8679002e006400d80950b9628ec9598cdf12ea11dc2048fd107da32bc8058a77049e492c5dc8e6a812b006400d8017136a025438180b5151e154c6e3897312ea19e42048fd120160d144d887f728be258a1a2c5530cf2111c00d8019002e255c48080370c0233b46a1856d255e1e1c3a5893f128a250c18f8bdd176632444e98c972496250431d847106890256416801b0032005c2048047012a)) (q (ReplayFast.packedGroup 6 0x35444a8898b1a4625346658477088e19e489f8cef09562f6c13695e4839b157c3fa812b0e061b9c25e8eff1a7607343fb86351f7d073625e812b0dce1c0c3fa8d3b1dfe157c41381cd142a2bb45ae8a5916062b54a008313088e1fdc115863b24b225d4a7e83a911f6237ca168397172619f40bc883c839b12f409586e70e061fd469d8eff039a2bac5698f151601073609587030abe12f422381cd158e2b7c3fb809524b1073633c855f039a2b141f6824f1dba422a0e6c12b0cf2111c381855f0e1e1b9c25e8313170e27c4538863907da1f4446c888911fe1fdc1ac9259075207343f98f2308e2136c44c4d3b96a22b4457f8b5315d22e1e189824f2b71157e3fa812b0e1e1c0c37384bd104e1f3c5c3866321e657d4afb95f90abe34ec2a98aff049e3d3c6f287e92b7349f46c74f4f9a76154c2af812b0e1e1fd45c38703097a209c3fb8a4a9a77157c09587030fea2e1cafc86e715f643cc3e787cb2b7223c44c595c51bb1157e3fa8b870cc6209c2af8ce30fd130fe8b28b548abf1fd45c388270cc63eec7a7812b0e1e57dc25e95f521e61f3c3e586e70456157c5ed8c3f1bb5157e09587f5170e43cc41386631f761c0cafc870f2bee12f4afa87cf0f961b9c5028a8514922cd42af87f7161e26cc1f38d3b0fe6239446f8b3b28e62ecc4c58c0728821d0c8488f01206d57e65a98553167157de5928553164157d65a88553166d43ce568855315993d3e5598553156d1dfe3118ead0efe49148794b879e9e2e1c2d88827097a04ac381870f1e0e336caca87f72bea168c31887f319d557d608090d3014214ec29680790ed2503a5c3c8271e9e2e1caf9c5c319b557be5a38e8316912e1e2e187cf0fea04ac38184bd2bde15645a88ad115d22e1c5a955ef8f9e2d145678b47170e2b9a7a7c7f70f961fd4095870f00a61c0c37384bd2bde172caf893c5145a156477f8b51164a2b445748aff16a6162c7a755f18b9604ac25e88271bca1fac77f863117aa168c0a885810b0618ac86955ef904e04ac3878703097a1b9c3e587f70fea4e849e2959b026f16c409b87eaabdb2c0caf3d165160904de095870f097a188c09b8eacab2f168c2d3959703d6496c2c153c595fa2b3c5a38b111c5a23c44c58dd90fe651da9d0c7cf0f9615645928ad1156e2bfc5538b52a6a71fcc7abd2ff121d3bfe09587030dce12f477f8aeb15a62c045ae8f15a5f63d5a77fc12b0e063bfc3fb93c4907b0fb42c4927b1aee16dc3f5883d06fa21fc9a94eff9e2a4e8477f87f71b962bda77fc31307da2ebc77f53a1958a2b7c716908b8fee2b8278ac67902561c0c37388f113163c5484593a0a5731fdc7284f1591da335409586e70e061c3c78a92b9158e278c3fb8af6a57304ac373927d1dff0fb4412877d1dfd49f6478898b192223b46658679049e492c115876f0942405a78acae315962be459492fb1e2949be23b91b92899486e46f88cd23731fcc97f513f8cf249f2846c12b0e06422e3f992349f7f2d145888ae7159e02545a34fb9964e2b8c5868acb012a2ca277acb37161e2b3459c809515c904ae41387e70b86209c3f385d1104e1f9c2db812a94974aac5a88b2515a22adc5898b3515fe42345a947e995d2154c572412b8fd21fd433195e70fe61fdc25e871914962aac5598ab915522ac4095867b0df2486a70ad13f15cd292e25e87f72bce1fd433187e92bd61fcc38c8a4b164e2b8c590867b1f71292e25e87f72bce1fd433187e92bd6292c5088a5515222bac59b8b4527562d444d5831501c60ea44d98fbf2286032c46f8439180e261477a88cc949712f43fb95e70fea198c3f495eb14962b14af283a92371292e3f484bd0fe6579c38c867b0fee1fd433195eb14963ba45724a4b897a1fdc41395e70fea198c3f495eb07ce1be402487f30e3219ec012926f2116292c61086dd0db60914236859325722542525ca4b246a3852af5cae1161e541658a8ac9004a2c323f4c7f50cc6579c41387e90fe61fdc25e837702062dfc97f92ab1c3257a45888b1515922c34a828b16abd30c6c9de890f11da4fa270ccaaf156a2af45588abb06363862af3c82700694c7604f809d0f453ee67dc931cabcb2b2418a8ac4a3732aa45668acf23722b12af1c3e71625572656b8acb262e2b3a069c0d3012d3f667ec8aea82570c545878025155d010e0958042a6d70fdc9b550eb968e18d45a949aba1d62d424bace5111c625d4a7e44bd8e12209c3f389ab0e121d8c35882c90d5e209c2e195c9047a52ac01084bc93571d8c38488270fe61f243e0877b135602743ca82ff05fa1fd435786b1086e087c3fb95c90fce31742e185d10cbe198c25e8819003e0e9c09a837327a63944af1833311be239c60388cd18a24cb42b68571104a038c55b8aaf0bba40daaf1caab15d22b845738adf1d7f18d49ef49ab8ec6209c3848ebf0f821fcc3f387a30b8626aaaf0c2fd05de1f0282dc5bb0e0e123482d853d257d24d653e8a41011d13c6290828d118e24d4047863b09e1577e97890d2abbb2c549d5938d23b70ebc8ed4cfb8e1633eaaedcc87121a20242f483a702e20e92aeccad70e822b4aaebc4590d695756342890f041a1b3201bc037156539a68918e6917f1574e58d8b572ba322ec5a54db38c4636ca730ce610db523f61ce88fd0bd9422e31a908aab9711b4ae550bb9d12) (ReplayFast.packedGroup 6 0x2c1c5788a9d14c2287469d8d2d1c3220a45bb4e199a8e4a142fe8ffc9a5b2bc4696936c9a7700842498e7c9a5b2f3c10f87f71a7637d2521c3790b7e3d245c08e19148634b270cc5bf170212547a481ed292536b65e394c929c20da49584d3b877e2dda696d2cf0b4239da694c1ed178d338e741826f0c6211b494a4ce1a00a1a925e0d1810dbd2eae82d8ce0970f17345f94b7f96362d2c55f8b07265e4ef2553c4930db50d0e0dd82cf06860f5a50fc0cb15e22b6497d8b6e84d30bec13449b3819655fc58348f586263e8a465ccf31a8d22d66a3882781c633ca3bfcb0f2a0a2aba25ecac3168212f4598455f9fae180c5d58882897b2bd456e802516c90ce624c852d013e06e20e6d2c50ce104de381882d0b6e040c1be87f08257136494140cb826e209c0658ce30fee209c09b80cb1f7607342af812b0e1e1c0c25e8ef50b62565487e812f02621dfa065c7f7026e07342af87f502561c0c37384bd104e0ce40658b1515922c4c58b8b0f162219e47838aaf119645cc024847713fa290453e8635151e386c8b88b190ef622d449287571da63d0425648cb904e04dc0e695f3161d032e19c81cd0abe1fd409587030dce12f40658b37166a2ce433c8b332b8a49fa065c55f0fea04ac38184bd1196032c5a88ad116a6025457440cb8672232c41381371e0e0d442af812b0e061b9c25e8fbf136628545ae8a5915aa2aec9bb8aed009208ac47288e907520c5464887d101961dbc769867f1f9e0c1447a49b3897a04ac381855f0672232c7df84770dce18d43f992ff1c362a3c9839235012a2b5a465c8272be604da41ec47722a2354219cc137039a157c095870f0e0612f44138b212be63ee209bc55f02561c3c0298703097a04dc46587f7107a28b47dc88cb025612f441e87f706721c0c4d98ad3162a2c049378b449367232c09584bd0e1e014c09b883d145a3bfc38187f706721fd43738679278a18d469d49a78c6a2b42465c9a706730734095870316720ce441ed5f1026d0ce60e6812b0e062ce409b87f50e1e014c25e8a2d119504de2af87f502561c0c3fb833916062aec58b831b026e2d1c8758dac826f0ce40958703104e20f40e6813716710ce63fb87f327a6579c09587030fe61fdc38786e7067217c45658e4116550ce63fb812b0e0612f43f9855f0fea1c3c37389b325fe287c12792ff1c322a9c23b833916212a9e97f924b130e26347ab88db1192445a50fcad1159e2b2423b863527c926ce413883d026e269e3fb81cd0abe12f459b8afb161e46bc33c947d1db920f63fb81cd0fea04ac3878703097a20f459c959b119743ac77f483d9ca220f40e6855f02561c3c3738679134e2c845668ab3284246bc46549a7907a19e4728855f0fea04ac3878703097a566c4d38af915fe2bf423b86351b89269e09587030e1e12f4acd883d0cf239442af89a715962b3c554847722f5269e09587030e1e12f4acd883d0cf239442af824f134e2c8c5588113228a0d724d3c12b0e1e1c0c25e959b107a19e472889a715562a9c57349a782561c0c38784bd2b3620f433c8e510abe1fd4373822b1dfe269c55b86351569269e12788cb80922f0241ec1cd02561c3c38184bd15d62b4c5938b5d166e2c0455c959b143e2d121b8cfb71551055e0ab837086730f8c76e41cd82561c3c0e68acb0fea2c943818b29097a2c9c33c855f104e1fdc58693491f721fcca3a884f1a52336c4d38af8839b158c0e6883d067226cc3fa87f702561c0c2b1870f097a209c5258cdb0b6e34b219cc1cd104e39a46718e690b122e1c2b181cd107a1fdc193855f02561c0c37384bd104e4f4c8dc8b7f0fe60ce455d8aa9134e2aba19cd3d3088e0ce456a8b1716ce012418d8edd121e3cac465824b11da249c30185ff10d2473c7be84ab0a363d4a19cd3d3067227c45388ac915ae0c6c76e92af119a2f5c12886030bfe25e43a2822f17b50ce69e98447049e012419c8e4914fa29044fe9381163247b41148e391b4e3c544c64e69970e158c0e6883d02561c0c25e8d2d237204ac3fb87030abe1c3c3738b7f0fe63864af48ac9162e453c5884d2d8ac6157c09587030dce12f41bb8d690fe64bfc63983d300da49447344b87839a26ce41389758ba232ba41ec7f70abe04ac38184bd12ea209c25e87f502561c3c38186e7107a26aca1f89510fe6262c98c497596ba2c54580943706364d4c476483d8b1234b466d41cd8ac6157c095870f0e0612f441381cd107a3eec4d98aeb15721fdcaf58315243625d24d9c827039a20f47dd855f0fea04ac3818b8713662b445748025156d2e1e5768ad5004a2aea4d9c55f104e073441e8fbb088e19e44d98ac51552038c2b8893f119a1fdcaf249b38abe209c0e6883d1f7626cc555812b0dce157c5c38229044627d451c8a750cf216243fb8ae107ce1fcc8468aef1c72369c78a898d11b247543648825064618ecac24f158092111c6288cc1072215c47eb9177257938e6024897913022f746288cc1104a47547eb86390c7642a25c3c04913ea28e433c8447202e392471c8979130209242ff83910fee482c8bb8ae125d224e24d9c025012a1fdc557483d839a157c3fa84bd104e20f45a88ad115d2009490e8ab6907b1fdc0958703039a157c38786e7097a209c7df8635243a52fc2b18d51129a335441e8aeb162a25d618a89b2907b))) (q (q (ReplayFast.packedGroup 6 0x2e9c9f4475d8c022cf2079c75d0ff231343aa873f1e9a1aa45bb8f4d13a21fb42e895cf175a3284a1891d101e604241a483a7100e274c6348b571d4346ec5a54ca1994255147504f4d86ee2ddc7508f23aa8a2cf2789d2f516713a86402949f13a539a6aa48b568313062404b4e19975a4be41a44db9936e3ae2604c55118121f6269dc75d1f0128b62a8891e929f15444a74a1f88a654224d9c0170f2e0e324b7c5b51a4115963e588050aca1a7220cc6f7245d05563ed89c3137625bc4c58b93130a487c92581170f961f348ad8db91d42219a064c5d1019226cc0648829019228b459e8155016a2d5c2a98b69143e1fc41bd841915b1287e37380c902aa2da465787f3143d337e5418b4a8193055469d93411cd205545168b3d016a2d5c5bb86011a760324583934116d22e9c5a58a9d14c2287431886390c76169408487fb163636dc66f878910cd337e64a8db719be2732064c155145a02d45ab8d3b174e2d2c0648af11c32055451680b516ae2e9c5a590f71b962c6c20194930c923d2269dc0c915e228b40aa80b516ae0f841f3937f19322c6c66d81291a762d2a064c155145a02d45ab8b3d16ee18042a980c916d22a745308a1d1a8e274c4778c69279e2c1c1bc8f1307c20db479a8109169618d49904f13943a2a745bb8a61145a2cf40aa80b516ae154c5b486011a8e274c47793cf160e2e9c4108b4b1c3318c47a44a2d9e262c1c0aa8b69145a2bc49bf8a9d14c2287470c8b77273e12ea70cd0ab1e4628b478985cb0192055470c8f419ffa2d2a70ccb0707da2bc41898a9d14c228747e18c87283638643188b770b46341c296882922192a3e23b85590d022a3a791cf2316ee3c4c0aa8f4d11da33547a04f4d8fee51927a0cf2316ee28b45788f13160e0c4c2e5858301aa0cd4a2d957a9e47172c7a68a2d15e23c4c5838a9d14c228749424a2d81923c4c09cc0fd06f6014c93681391e4628b42309159245a0d2a791cf411bc904e6a83837b0b9637240ee95031ada04e2789cf230b963e645a58f131e0d3e662c48f231e0e3fa45ab86351f313fc65b78fb98ff64db27ccc15528da574a791c5cb06f21fb47cc86ab1f6e2bc40aa80c91e462d2c9a68b570ab21b9c31a90e116361fec9814fb781fa4e4a7ccc0c902aa172c1bc87130fd93c8e09490fc9cd3372c7344f13a5a63d2277ac5cb0fd939ae12786ed0edd39a63fd8b1a925f154c59e44bb925e39aa064c0c902aa2c1c25d8ced1c5f1fec9d1416f86263eda064c4bb15b205bc71780c915e22d8411583bf02aa2da43768f989b1745ac19d40c982aa12ec47b8b4b06f2174c68080c916ae32bc69dc63528d934b61cf834691ef0de42e9812921ee4744690930e897705bc58d83af02aa04ec6968b1b21c22bc41bd85d302aa340425d8b570193032405a44bb963657440b78b1b21c22bc41bd83af0ba6055409d88f71a5a04a46fe836d1a42474412d8e65293616a425d94569a5b2c6c1f38b69153a298458394650636207c47688ef0f0e1e2447c8907072e065c20b416f82de2dda20cc24f15e20c4c6c788ed135e3c4a0b7cef51052174c657415582de250c4e98945176624fc6c58d2d16961ae409d8a9d14c220a45bb8155167a4cbc48f8d3b06f656ec4f58b6115b2264420c87fd16ae024431a8601174e0fc490c44199286274c5b089f3128225244198a9d14c2287458d818d07ce0ebc6e586090c7e359c5d08863113a0c140fb84189a772cf44e98af1077e47e473441559b1620a45bb85d102aa2bc47dc8ff116c105560b7893f130a34b45a589eb06f6055407e805316ae416c0b5416f9b1634ec57889eb06f617440298f231a762bc44f5837b0ba2014cadd8b611b1620a45bb8b2d1a5a2d2c59e932f088e36bc2b8860101aa2d5c0b7816b0ffa07f40fd943902720074513505b821246ea802c08901161e2a69dc3271a5a2d2c69d8b610dfe38e45ab87751ffb4dfc5d34ff1864e34b45a585cb18fe0de49bf936d1f7f1ff47decba716ad34ee193936d1a763ee656c822b064e4db46968b4b077e1ff45ab863528361a343ba86e71f332a5c3fd8a5e9b1748746c54d7b928635ea6c5cd2d153a298450e8b0707da362c5b08fb906f62b64578831304563acc5bb8f99165a26443fb8b1b143a298454e8b0707da2bc4189822b1d662ddc5a589e311ca237c5d98b93130a294ca4c927b1cba3fc408a88390496219c85691989e9f156433d8f4e9f7317443f54fb784563aca7cecc4b1ee93d5e189822b119a52f27a7c31304563ef278fc6ff1dda362e5f286ff1f3a172c65295bd1e3e1e42696cd2d17571c1c5d54d2d8b7e34b465780531e8220a46c54f4186f616fc791d1ff0cce37226c5cd2d11ee1bfc5bb8b610b7e1b9c5968a43160e2cf422383ed1b1618045ab87fd16360c6c1d78fc3190e513a6c5cb7716c235843fd8b6f268619ec71b8d8a9ac32c6c6b0818c9e2b1ff458d4cc7998e0cca696ca43160e2bc418985bf153a298450e83ed1a5a31fc5b08ef516ee40f41df8fc311c6321c70c8807167a3b249c54d2d948616fc6968a1d14c22a745788a43160e0c4c1f68ad90b7e2f945b0822b1d663bfe5bb8ef58fee4db2759d03d077e3aca696c7e11a5939a65ab8e398ffa4db2696cad9160e2bc41f683131f86321c66a8d2d16c208ac6fa936d077e34ee3fb8b769a5b) (ReplayFast.packedGroup 6 0x28aaa2dcb490e822d12a28cb3b0e822cdaa27cb2b0e822c9aa1fd4a515d550e655e8741157150c618d8418a84f1c142a287bea7cf4f9c0f1801ca7cf03440f1801ea7cb063492193a6a78b16b424a85a2a73f144423242ad9a0a1e1c15652599386262c90489c7106649644de5393888e1bd43e58c2d1aae08ac11682251eca21446b3850109f615d425780e300954e2e3ea8c89070d4dde2dc8b80a6e70c4c1ff4bfb8f0e2fea962c3ed2079464e31d83f11041308e3c48c2307e925261df91f8925b1a548c94033905200ca413cb1b101b20345f98826901b17342e892c5104e040c2db8ae126561dfc413810315c224b455792c5161e16dc5888d5b1286274c4a488e901962c7c4db8dd5101a087ca7252c5a58a209a9a9c5c317e54d363188e34a64327ac09c530f8b860d0411d86ad24a6161a7ccc6b1252e08ec11c8f98a5eb0ddc12f92f4a6073fa492987ff046a0a6410e52f586d62fe496ac1e902694b3e5ec8372925b209c4968b0f258b170c5f98b1aa517170c8a49273225e486e285852ca21f085c11e4dfb9bf6260a496c827125a040c58d4e0d821a036c445c57111160522496c827125a1c0c58d492d95c2209c4fe8a7d148224b458885b714764e1458f86011626190c66794db0212383457b93d329d240f2706c827025e04c4a738b1a925b38342e8921b125a2abc5708b0d0aa227f453e8a410c02182c3048b13221e274c81e8b8f1ce24a2c421885f1ace18f448f899f103a24fc8d08c9d088e1d3a945c95726e5383670687e6a437209c7068032a21f2b844a188e3193a375421b821f0d6645ca721cbaf0f9a3762413cb1b104e35ce4168034904f2c6c6b98e43016a2c4c587882701961c2458f8601105a31743ba8fab16222abc5708f059af6356a6b9cf050ba235cc4134f05904e3c142db8d729e0b2bdc5578b0d162e2c444b98ac89c87209c2e18d73963632d63848bf098c304bc87e4c19a1fa160a5cdc6ed0cf2332c5cc8a531735303e23b8559124e25342cb8c19022213da5cdcccb19aa3f1406f91111735209e5648d73162e2c54376882718c22bdc6078b111636032c58f8679161a11dc9258987131a332c46d8a8316263fa421b87f9196a2c626b9cb1b105a209c6308c0f16224f4c5338ba71ae5318641385c3181e2c4458d8b17104e20b46304df39be60cea630c0cb163e2c544fe8a7d1482336c78387e715c245cc5578ac90dce1c3c54d8b85161a1d2c3a0910f1632274c81e8d471fbe39c41f78b891742181c3fc8b12981f2c6c0658b1f162e209c58a89fd14fa29042d88c0f16263184416926119b63c1c58692ab15c245cc5578ac9221e2a6c5c289d3207a1d2c6a3910907e20fbc9454c61962a2c5c56486ed15ee209c58b8b15049e299c318929517aa11b40848cef131e22249e9835e981f209c2d88b151636032c58f8b1715921bb43fc8b1927021d046079149086e390c23685a30c623a0a607c7410cf217f4402881d13a618c44c48c0f2529209e6308af71e0a02d458b8b13161e2c5433c8827161a1bac90d8b110b6e2c6c2238553019620b458f8cdb0c0237c457094d913a5209e55785cd1636032c4168b1f19b618046f8882715c138364168b1a98c32c5c05a8b13162a2c3c1a889fd14fa290458d80cb163e18047068805128227cc3a58ba12212299c9e3863b18c13c1605a8b0f1626154c58a92c50b7e3c1458b867913fa29f45208b1b019620b458f8caf28a22b82782d2c50b7e2bdc58d882d1e094b1658b80b5161e2c4c58a8b1124362c349628af706f23a1c58d52c5816a383c589521b8c6a2ea4300892da4362c7a297c54f013e14bc49652bd844a487c89252b1930231446d740b3a14a02ca7d3c52905be218a7bcc0511f4e3774246865d244d383658786010aa6274c4a18c690ada10dc2238b0d256249847bc8e0d16214ac6930863516214a0e37a9591177e298a93ec60b01c23532937c7d9137a321c304894f09fe2012936c941068a359c42191a1103d35ce58986311ae5496696a92519f5e48245d14e7187e239c2926c3ef103d48be31885a1284d0cae621832b23c948b618c80dd066d487e3e587cf1ed1486e0658b1aa3ab313494b4c3981f61db4357846108b2475403d436193a623bc5c88c3906c134be2d7924c87e70c6c41c8d7910ce0fcc69751ed891a16d476d51d5aa3603c28e1c0430302034a8dcc5c50b023fbc078452d8a9e14b432485a299573e2c655517b86a256822afc0e10abd364e2c48d92a0cb00a4ab5480b8042202a2b4c6f924f90646340856881ef188c832409781ee025a0c3c187012d06060c080968317062c04b412f825e025a076c0ed012d03c6078809681df03bc04b40cf819e025a05bc0b7012d007e00f8190803b00740c84133803a04ca09ac01d026945ae56e8c6d166133ce67991f8a17b1a0485e515b83e219ba8a8cec70fad45162a985ff0886252a0e6c62522be06d40e64d1d81f6189468e4cdf99be2cb289fc0c9157d443606a91e4a1e7198c5ad8b0b14de2b0c8e18b4e81e703cc3aa8fb8a15b0fb456f50ab943a298454e8b7701922bc455f8b0707da528459e50a981920df2846c0d5021205aa82dc70d2b61364e6c993e70b2a35440898ab09f331894a454f81847208727a6c63507da2bf23f1c66f0fc619ca079c7fb01e631342e192729943)) (q (ReplayFast.packedGroup 6 0x1564303891f29410d8e4de8c871a8e14046598801027e27bc653881f0f0a52820b0d5d9023a516c1b1815f14be1cfc0818703287e0efc0b09225002e139c40683e7062a20b49a987c128a20c0c2a8904d19b2132c483822b11ae1c745af44e794be1c0c1b1811d28b61b6c2368103287e20043fe95af0c6a4d4c3ba94512872038c3008c4e82c3297c38183630db6297c381811d02be1274248882d0f49047627384930b32058409883732bb21b5c73b811d08da0d8c0af95a702620dcc1228a5f0e7e2004a878dbb137a270c6438c911a461dfca1c90f7287e0efc1f395a90316034c3fe80f12b5e47e4a28477f8df601241408c3d0959058608e859909ce1254236815f14be20045ec801706e60b5c08494bd02521b9c38194392a1e57640248dbb24ca270c4e28d23198212b40a5901909f631dc0b0411d8b32139c24a846d02be297c400811d17b2005c1b982d7021252f409486e70e0650e4a8795d9009236ec93289c3138a348c66084ad194e20840a584fb269e05860cf94a0823b04c4ad384e70926166409895d91cee02dc0af88210c6205840c5811c82c32004a8795d902be36ec65381c3138e20cc4de8c87274e04fc401850102c11666273849506c6057c52f880107c21dfc00b84030fde1c0c36b950f2bb216646dd8305137a271c643883327ca200c20a47ef89ce12543bf801703ca07b409883e10926057c3f7825f2bb202dc08ec0d301aa04c42d281c30b120d4440092d72b4e16b4a1c950f28a21f6493289bd023a310c43e91e5194e20844b586408fdf0d8c36e477f87c20d8c16b826108021b742ccca5f10021664381950e8b3357641b1815f1b7626f44e3813f190e20cc9f28ca710061404a5c94a089cf0d8c27385ab2096164e324864b002d139e52f83632bb2057c4008bf52a1e36ec4e28cc1138632444de8c871b064ddca1c86fb00920424098812f02961b9482582451992005c14093692316104ca2884e723f256ba1b1ca5f23020d8ca2d81310c9616ac52f918106c6516c098897686c7297c1b18103287e16248c0877b02be4d4ca2885510997127402984cb024a17441bc81fb02d90d8e4008a5f0b1246043bd815f2a1e54fc37a89fb2b5e1ff4400950f0faa070c1b144cba8a2576424e9439004a251c3bf87fd135620721edce9b2b5d057e52f944f02be0b063c9915682bf513c52f815f090e0b0492b859300a10b064008a5f090e1c1436d950f2a8a516c3bd94cb13f61f64ad787fd07b5057e52f944f0e0a0b040af918129d6005a0afc15f00a2200426585992a1e0f6c3ec4599a4ae297a265ca5f0e0a5514a2d88010ffa1b6cad784698ef627ea1edc1c32a8a516c1b1d5d9137a321c9d385011006271c41988012b52372c1f3863d027e058620a83052941057e52f870518ea057c0778375144d057e52f83db02c21c1463a88010fde0db41b9837904c2543c00b854d0b9e07ec266815f18aa20049ac85fd0cde079c069416182c2525c1b641618e0a31d41b1837304c2005c0c580d302c2057c07884ca86c70d8c2018bc08583513c1ed954528b62004aec8a5f0e0a1cfc234854d0b26543c2cc8375287e1fbc73b8373016e098436c80170f860c0c18682c1059633f40c583a499fb0efc67e87411eee2c6267ec3bf16be29545088a91162a4eacaee8747207a0c5482688e319b2241474e91ef1f111fbe4008a5f0b26543c2e7854d0e0a1cfc67e84030fdd33f68c09239002d1fbe1f0943f077e57640fd81ed0cde17f46f88c8b103e273437b8c0716be2c5439093568b33200452f85932a1e173c2a683db2bb21c1439f836d06de1b6412f8ce50f8634a40fd8403060619bc0b485fd01de57744db86f71915164e41683790fdd11a6a27805114be1cfc400854d0b32164ca878d2b0b9a20b49a98017229a078497884688b2718c423683db2a8a516c40087d913762614410859307c215641b995af04c2191c00b459994be1534028943908da0f6caa2945b10021c1439f85992a1e33f43e183030fb2271c41993f728a21704ab583e11cee0db41b9838304c2025ca34830caad72e9c20d95af03e2184c33753f78fb2271c4198551239a302493e81110c7a49bca5083ef0836105409e88031a9933f61ed89778ef61b640bf83728b3315342e6882d26a625da1edd54528b6200452f87050e7e0f6c236848b090e4fdc02885992a1e34ac2e6854d105a4d4cada8977a29a33f4336459982121f648e689bb130a16643188976a7ef0494a73812092ef297c2a68705100215442ac94512b5e1704309866f03ba539c9ee90cc87b7551452f87052ad6049402886db0ef62004a2d8a5f0e0a495c4bb88172a1e51441ed8437129e27ec2fe93f72b5d55ae52f91811d95551652f94bf8e0a123463a9545026252faaa2c48d0b6a169aa9fc81f103a26ac3fe93aaaa335464a9f550996ba1d045b35507988646a2a82c6211c9d540e4a188d7063a46a2806d30b0ba20de480680b5260e20743188f4913550cae300832aa9d31c7c2f3500d94be20b48064947a8b615445af87470e922a445088a55076a0c546a2894711be238c3058ba1123e40bc7ee54c98316293c3ff54bfa3022a9c09754bd8926125409894e7025d048e2498495024552968c087c2a943527c5af874d295d527e3a48741295951b63a0874d153249445b34a2b8c7e) (ReplayFast.packedGroup 6 0x26f44e18c871a46262c9dc8849000a1b349838bfb1ce21d347a1925107864964404483d900205b4a87849d00b6546476a87d7138e20cc4dd8b931386262c3e7842125fe139ca618bfb1ae20ffc8cb813f206a52ba3bfc4e70c0e176465f882107e2528228ec80102da543c401849d00b654643eb89c7106645e497f84211386262c42489c51982346c5fd881d0efa4c1c410874d07e20a5492c847583ea069c60d446b86ea456214ac421093a016c400816d2a1e546497f87dd1386262c5fd8849138e20cc4e28cc1137a346c2738a9916be2e849288c2311a20fc40f98821286a106a0b6c49d0a3a516c0b6829508d61dfca1c8475078607d4a618c348eff016c2fe84a19c9e4524ad190fd2b3e489a23ac80102da3b54210877f2b5e139c23a8b5f0e9a33b43c48787295e18ec64b447580b605b43a0930a88d70a54a1c95d9009220040b68ed508421dfcad7805b25fe346c27394510aa618042af84a116be295454887492abe359c235843908ea3bdc4c3447590021dfcad794510c0210840b68ed51a36154c14a943909ce5764024855f09422a4402d92ff14aa2d7c3a4950312b61274955924b1bb21e0423a871f2942179c0e885ec88d711ac79544a18e821d3422392af14ba2a646b3846b8ada0c7418f8945173a348c8bb42958a3a516c52f85bf052a50fc4168cae852b108402d900d0dd61474a2d85bf100205b476a92ff052a10dc223869b28a238842c188e52bb203546488bdf094239aa14ac3bf0842016c80686eb100205b476a92ff285a08acaec416d8a3a516c24e805b116a05b414a8f4921f62e0214ac8b5107a50fc28e945b093a05b43bf842100b6346c2738a5f100250e4416894708d643f446587eb021204c41b286310c920d9caec801700921ffc68282d7052a065431294a11c9e01f404183f103e6035481e888502890a5603d830b052a353c180494780ee152c288912e91974a542178338916b14742db945a82db1474a2d849d116a3d241bc81291702014c0b6853903c2524a45ac83d287e20043bf95af0a3a516c24e805b28725654a28888781c61804465483d94be20364168cda8eff1474a2d805b14be1cfc3bf80b48f4b16c41bc83772b291dfe62e815d82ba3fa228ec8010a3a56bc02d80b50e7e1e947f485c302ba1f9a28ec8010a3a3b54210847700b64bfc52f8559105a57649258973130e50e4487831312ea50fa28ec51d287e0ddc21084770b12127402d92ff09ce297c400882d12ea336ca1c95d92556170c0249451016a198c6b495af043e157c3bf86330c6e52841268bc28eff180402d92ff084251fc68d8ba9282a20f45af8a91129a09243a495068a3b108424e805b2bb24aac28e803d049a09243bf9439101a2d7c548885988ee09bc8b2898d07e20e447ef8900901b01241df842108ee016c97f8d1b14be1cfc3a0822b15322e6c45b8927130e0a0c2568005060615043bd8c128eff016c2c48a5f201a1dfc3f7c82d1e0d1dfe02d849d2556576497f880128a202d43318e570c0256ba28ec05b093a4aac193842108ee4bfc366898719961dfc3d2851d28723c1c8069451088e4c5228ec05b093a4aacaec842108ee4bfc366898f117e430c1939535131a0e446608049110e4d3c140851d060a24023d2c82d14bd1dfe02d849d25565764210847725fe1b344c788bf21860c9ca9a898d11b6261c66a8c87077e346c273883d20d61f3c2ae8333066a3e240d38d468b331d247419165224209ba265c05b25fe10844248d1b09ce5284a36878116bd123e3038ea28843016ca8442578ab22e0a02dc80104ae543c02d882714be4d4c08194510ffa50fcad78601084222d4a1c44219002095ca87918714bd016e52f880104ae543c02d8ed507ee10848c394388843200412b950f14be040ca1f83b526a65144381805b1daa123c62e945a84af016ca61825707b704fc3ec43638612106a12bc05b2986139c653825700fa01fca50425780b6530c3ec8257138e20cc81a425789ce346c5d0893b235622746b38969111a200402d8ed5192e18c4a618ca7103e1f644de89c31376271c4868d23172620cc12b8089010a465c3c282e905be1f3c18d831f063a2d7c1af841508362e740bd8109100607dc0a0811328b6190486385ed289e108c37a84ae84af200402d8ed50fb2271c41989bb1726270c6918c970c62530c65386b91a36139ca508e71234e07541ff945b08360d7c18f831d04ae2e34a274257807a359c5d088ab173a24ec12b91ab0df609c42568421095d0586623864082bf154c22391c4823b1ff458c87411629016e08e945b1002057c27395d902c2543c37d8dbb1386271c64888331ce2016ca1f836300fe0c141f7841b027e207c2ce82e90f0a0a0450c804910b10d8e6dd89bb1386348c1b18e710df6139c26594a10786322a1b1c985100211cc1b183da89cf1d2c3a38b5e899736ec4dd8e71138a33044e18d23137a321c4008501099656bc1b194a11282068c0d3945123d6306ca1c43638df611cc5168c77095a514402491eb2871016e6dd89bb1ce226144e18d23192226f466a8c870df6351c860850106c60fbc265805b145a46645f587cf2a163cc453d405b9b7626f46438d470a021bec4e18c912182430c1df89c71066348c43194a1122624e402d89411c66068c8d5822b083a09d422744cb8a02)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c209bc7bd11e62b9c09b8af091e72aac4798ae526a62bc2479cadf022615448568ba715d21ff4413902911e6236c2cb881f08da1dec90947bd86fa1ef44ed89d115c5276e3de8aed15562b1456f897315ce16dc65a8af08f7b2b1456f8aed06fa2aac3de8ae312e62b9c2db89da8f7b0df43de8ae70b762ee23decaed158a2bac376945d0f7a02d43f48adf049e0144555811322a611b492b8af08f7b0df43de85c71773408c3f647bd95be2b141be87bd15da2aac571897315ce16c44edc7ed0fd61f7e41687128f7b2bb455589db15c625cc5738f1b19091e7e856881e8bab3c8c6a3451386fa31fa180c0c90b6e0c043ef85130cae18843128bd5252a439486885828a274524289842f22be0324180846500ee370c9ee90fd0fbe26445ea95a7105217549b6915f01aa452421b87bc8bab19245ec836f06e61f84694451381920c048af9149086e1f7c41485b7244e169c4df86490c9606ec00b925b0a264afc6f38af116ee2d841df93d51fe1144e82380d50e26412c2ea87990f3e0e945bb93430a26209a3efc0c90b6e1f7c91385a70c962ee4188925b2a092ee63ef92270b6e169c60887eb06ce48bc38949bf93ce370c9e647df8b6e304418080c917721f7c14a8713248a125436b850d002e16841b98401137e577c8a449bf8bfa188c4df4bb98b6e43523dec7fb26862b645b087bd130623a4578822b28060cda3efc5b70fd60c04854451399ee2bc2180c0c90b6e0c0460887eb2516336c31092530c461c4c18890d309261b5c2c180970682501498143118b6e489c2d3864b24b64d6c2328582860316dc0648301244e169c324864b0cae005c8af925b06ee340438982612522297c3724301905216dc06483011a02144c3ef85fd06221fec2db8d01296a2c1a3efd1492b46457a289c5b706021fb49c284950a2645248af84650682025c28585e19d9e4aca289c5b7270a34044149273019217f430986570c42494c5ea846527ce160c04b925d080e4c6c188d3d316ee35845834301905216dc93980c906024b4c2c18fe90afa2f549f38513052a1c4c9e284930dae005c188809708024c0a289cfe90b6e49cc5ea93e724ba101c3898311a4a620a424986d7012e4c6c981430190520324869842f00f21884285851322be057404b85e10c62192432585a10932005ca4d86d30dae0c443ef829b18de0c023efc40527121ffa2f0c5b724e62f542f087de97370b1c1d24a7b8c0e216a52fc2ff261119d67f18674946f4d6c24c49ef9276150a04acad9012a2da24bbd3610d6522d669c854e90b30c545dc425d8f222164050809d04ba53e4aa1842f1e75216679087908eff18048d445d3888e1d049768c4b14c5132e7cd836a88432c04582842102da132c563805126a62c0c33d8aad0ba61c3c57c877f108f1fbc4c38ce28fdf332c643869d100a10dcace477f960628f453c8afd22ca0fbc42c45d3a6a62c0c416867b147a29e46088afd0efa2e146db85d3130e332c4c98f290d3a1cc4a638e8322ca088c17184f08ba71df41378df708da495c57c44cb9602132c56386f90dda2be45078b0289972c04210837d158e1bb40818b02884305b409d85cb0fde2c04582867b0842132c2e9837b158e28dc1df8b8f0456274c4be88e31be61a8a2e9c84716061bb456344cb9d0e04ec1bd8ac7153628da210c7ef160204ec0b68af908420dec5638a370df22a6a210c7ef15f22c040b6884716061bac09c8ac715362b7a0b6c80114be05b4a27811d2a1e1084a1c84cb28de3b52265c801023a543c02d8421287240343a08a9914ba346c1f684cb287e05bcaec44cb90020474a878421287205b4a2785d314be1c3c6d04421827605b4a278a5f10020474a87870f00b61cfc21085bb105a153469587bf00a236243d1442190020474a878a5f105a200408e950f00b604ec0b6944f14be1c3c2a685cd00a238221edc5590c6e04442ca411d8fa6108402d92ff10021f644de89c3190e262c08e86e7017e0ab4ad795d923264854265411d82da513c52f854d0fb2271c41989c3131626f4210805b25fe1cfcaec9279023a0ab426583f1234e207c20d877b173d047640087d9137a321c1e188090c0e56bc1ed83e702390d8e8d3836289cf192491b42958c96432a0b6c8010efe127402d816d2a1e546421092ff1a361f544de89c3138e32cc621898b10662124273807d07e2469c40f903d10424c1ca1f863b2b5e0a54a1c91eb28a2105c223851d900615b214ac05b09ce0fc440f93070e9a10848b2813f0529139e210880102da543c6cb849d00b6546497f89c313162fec42489bd190e22d42c484e7294201541e189411012514430395af1862190c2d682a71e921474a1c48b590021dfc24e805b02da543ca8c842125fe346c273945b0faa11dca3f89bd138626ec5c18fdf1a46262c4c293b92baa20f498c826f1ce2219474d8b89018624446bc84e10876225a41ec6cd05d21b223bfc05b25fe1084400816d2a1e1274a8c88b50faa270c4c589bd190e346c2738bfb107a365c3bf8809057a0f0ca50807d07e2166441082950c624b5ca1c477f900205b4a878421093a016ca8c92ff116a1f544e1898b17f61dfcad788031b2e20f442489c7106616248ba94390a3a45e461888cb87e252e245ac49d00b620040b6950f2a32108497f8d1b28b61f5423b855b0aba) (ReplayFast.packedGroup 6 0x28ea32dc0d707ba2ddc32d88291f55196e1ee8efe8bc326148dd43dd8bc22cf489f83dd15e2038c54e8a1d14c2367c1df8b1b0ffa33cc5ab43dd8bc22dbc06493a301ae1dec1ee865b1c2e09149bf87bd0ffa39a4ae78fc7067a39fca6f82fb074a2084744863119591ef6583937f104e53b418d928f075e23bc7ee465ba27e0f74583865b1696044c2f08b3d16c220049a187770ffa2d5c8dd8e9524811dde5b7867b01922dfa32dcb610bc22cf406493a31ef22cb4223913f16de19ec400934301ae1dec56c899100921a744c083911d1a12aa1eec0d71a0216dc06493a325ea178499783dd10024d0c5b78b610cf6035c6808377167a17345968991144e035468943dd81ae0ddc2f0880101924e8c3bd8f11236608ec23695cf1696196c21794ef0d5e1ddc8df801b074e0f7440387fd13a62d5c6348e9a8cb7178406b880106ee573c9978b4b1a023eac2e686610cb64e8c3bd8f1108da2eb42848b3d092e22d464c93dd17d61ef245ac3e11f7e4c7a3dec10901a2165c2fd894d16ae194e64391f88bc303249d180d70ef6194c57885c30fda1ef45a58aa71ef249cc1808f111f324ab424a930f238e52dc45a857b0bc2025a3dec65315e2035c2e18d0126fe2c1c89f81131f7a1ff440093a301ae170c7f4865315e234049bf8b0716de209c1d7902906c223bc6d5890716c2105c6e5850914ee11840f88631147d194e2e180d727461fb43de87fd16ae0e141df832716de1e0c3c280c9153a2874530877b06fa23847888e1708da097c79d8653085e2d2c05b85590c6a3a6c4a68c69190e243481e9281171d1dc61f881f3259909662368e9a81af1dc412c80d70fea2d5c9d187070dfe2d845b7867b227e20a42e183010fee2d2c413863527be2c1c4798cdb15e1286e86e91ba8ee3035c3fa8b5727461c1c37f8553167a15641808b4a84b32dbc59e8a1b01ae1dc457887f7104e0c8418d87cd27461bfc5b08707165a111c35c87f50dce1e1450e8a9d227e2d5c56c8b0700920ddc639801109de157c61988b7124e482c49c893d00ce22ac12c91c89867332c6218d9d0d41286e5b78b3d27461bfc5b0870701ae1fd4373867b143a2a7489f8b5715b22cb44878bd70092111c49387450e863cac905860321611dc69d186ff0e0e2cf406494dc82e704447e040d7a7461bfc06b8b6116de1dc49a18c330dce2cb40b98a63088e057459e417393020e4406b817316964e8c56c8c33165a44fc02486ff16c21dc4373815d0c86489c59e846d1fa905ce06b8f1516de44fc6198b2d27462b6402480d70dfe2d845bb93430ee21b9c0ae8589153a298433d8b3d265e111c6a98a63225a26045d9832118a20e444ea806b16fa201c84d906481af2ddc9d186ff16c21b9c6198b6f0cf64d0c5308a1d153a44fc5968ad916ae1e143c18a1b13a6275c4be8f2914c62e648c989db044608a421d88671ace20e41e1860703ea05cc06b886094372a7450e8a61100a27cc50d4c338e0e4e8a601c5c302ba1fb254ac377180505be52c8a95142a2c0ca00816e98471bfc3574c1381aa2fae1d3801a97bf11043504bc3a5f2034a5e0c3c5213a44c204dc49d01352ee61f78f6c84ef089c54e8a1d14c209dc50dc6050c0e359c4edd19310c646848764277953a28745309285160e08ac5b08227043e0e1438d8801064e351c4e989cd13ae276444289891966242c419919313b606540fa9137259a2184135827504ee0f840b8853f028a1f5c0848b7506e639dc37f82610d62525475283a493b704ac2f685e702f618e477048e196de2d8433d88f311c22dda479c5c32b1a188c37387f70afa209c56c843713c608ac62048e196de2d8433d85c302da36ac4e9897d11c6238421b858301aa534c19d48e1a9a61a8a3ded0e1104d194e2d886530f7a3fbc9ee85808ca716c42d285a70a72194c22f90fd0dfe34a4ad3801726ca144a329c5b10b4a15f432985b10dfe1c34aca47bd8f7a160c52389e727b91ef608485fd08b204bc0208d4713a623bca4c479f869608ec61983488c5b537c91487c28b7b286c1e98a1b04760d3450d823b0c5a1db42bd86b489a723842de848d20821c0409385a30a7a4b221edcc670b55054e09d80cb227d0106562813715e6054c57686f115be2aac3eb89bb172638b457080410ffa2ba2020c9bb130a2e4c579824f14ea27d42698ae7022615648e683db0081134e6858af31386262c4dd8b9309a60424378824f07da0d643e68d030d99134e12795aa82a704dc5798aab15be2b1453a89f51472054c3de879f15ea1f644de89c71886321c486883311e62b9c856927b251a325c8c98ca7027e167431889db02120d6c1af87cf063e092c42e8b8911262e846bc817b0c0a134c2f649db94ea27d451c90c715c61dfc6318ae491e726ec4c2811323751e7e57887bd02a604dc5798ac50f3e2b7c3bd88f315d649ec85686b914ea27d451c8ca72326276c17488671a7e158495c841893b7397484548f3a4861fdc1228e5d15c11ef609b8c1f15e5054e09b8af3158a2ba43de8c1f15be2aac0898af30f3e1dec8568a7513ea28e40a9927b06be1f3c18f824505d21f644dd8985123e39cc2cb8b8908da35e436f911315c654dc57847bd826e2ba43cf90ad15561fe4573877b15e62b1453a8a3915de2bc43c287831fa62b8c02486fb0fba27146608821269e)) (q (ReplayFast.packedGroup 6 0x8ac05580a704f5090e42b91048483215c4e58d270482090c10b807905a22a743c68f450dbd14163aa850520a9349e4e588571a4e415454e4d2790ae1ab454e85058f1a1fe439e850524923dba198c3311f6933de4e18c91220e0a0265bc6010ff22a3242bc85715421c0c54e48578dce02ac0538857138632446918281048a32da666c131257532de54e86e7014e02b43c687050dca40e45404ca38dfa2a72614ca5113f629325f1c63d0c722d0a53dd35f2a6128ce1188d26933f42441248cef0a4e11fa453c07b24a632da41fc7730ece4fca2efc83f1b750e6e31289fe851f10dc2c342318462321c2818ca3076a20242808c29057600ac15888f9062a29941f39357266a08140ce885f1082359c4cf8965051e243c7b28cf6851f0aec34987250e9d08c666a8c87076a202474e88a7062a0ac4614802b190e0ed44048ca30a022f8c48782bb10be231c47c8cd5066a159c62c839b0bbe001c5248231051d229e6148c8719460aec1da88090a0200ac15888f919aa0c5451983e7266a0cd474e8ed1114e159c666439b9852321c65182bb076a2024280802b05620e6c53d4ccd8bbe3162614ccd517c1229e6438ca311f20c5448783e70e4a4d5a1cdcc87076a20243038ca30a020ac447c83151a562f8c4874231990e328c2b18749076a36ac40485fd0a020ac466a831518522f8419a8e9d1146316406a955f086e3d1c2c088a70b8a0e6c003803914623334118439b8a020ac447c83b5062a0e6c695890e87371a243a4839a8e771a0433c873b0eaa354e59b860116a1353e33c8b449a7316e488c4b8b94ca28845c5439b91f23d1c392839a9a57177c2b0820523b90e6e780839a97c70aec95b8be29a5353846944d1b8b8632d2681c3b5062a0cd45f0832714663d7ca104cfd8e0603225dbc21f1e1d26d66e986ae8a07321c5c78cfd0d1a05b43fc8c871a8e2e3c39f88f907ce4d5c14290e119fa1a340b68503266a1a3466a8315064e0e144da8bb729f9140e381878d220a3dbc7a280790a060bbc1864cfda1c2321c6a388f907ce4cd40ce8b8f0a021cfc18a9031056233544008c2917c2217c10f899f0e9e1c6c0b68f7b19fa158c05a91651e2533f66438b8f062a23e41f390311a8e14041589335033a3354614885f133e1d3c9ab872500ce259c67bcc871a8e23e41f39335033a2e3c2808315121e177c3064cf3967a351489f42b1953a0ac45508cd5190e2e3c39f8a7107ce020403f807d00b2015402b89e315222f8410f8f0f1ef652bc8b28f52976f19e42ef890e8563335402c805500fe020402b807d056252b45198a708563321c651873f05622a1466a8be1176e087c21b845f0d621b9c3eb89c31a4643ba158cc87056238025f1c6931fed0ac66438601194601fc03e805511f233541da831507ce0cd49ab933501ba159c0be890f11262f8c1584ccd876a0c5419a80d517c2087c6a29111146635bc7f98a4914aa33343ed8dbb0dce3b145224ccd807e270c6918427148a117c2e0857e884f1bec2554425884a109a664c607191532b68e9857298fb37f47d28f348aef15ec2bb879e984b0ae41178d670146246c0869471239927ae40c909301fe1db24aac67f0eef0c8446641a582520dcc13081a5002d1ca6948872906d906962dc8294834306840d2814c8b331d1c2cc4431859e06ec03d417f808a05fc38389eb08623de45b087a10ffa1fe43bb47e3903a1f8c40f48f793562ae45808ef3168905fe0bf8dcb104e20743fd80d682ff011459e80b50c62298450e8a9d15b22d8489f8b5716ee2da43768b850cf218d431d86390c022d2c2ea8d9710c6359c298937f103605fa2eac74b1c2646c2298c1f5078630d20bfcdb7104e0ddc7f288f7151605fc8914277a6a2209a022c0451f7230944aa80450192014429880b515e22ddc56c8abf26da2cf45ab8b6f1772038c2a98601077e17548b689d30632238c13b8dd492ab011463e80d726da1ff44aa4c7d808a3ee24e8cabf160e40fc5a54045808a035c386843126fe207a298c70d0a611f8e7a684b28f434dfc734473b96aa180459d429f8ff6209a022c70d08620a7c3fd873b04721ac47678c4d13664e5c0fc80450e1a08e43598021104e2744258838f0fc51cee38684310ff64f4c14f87f91cfa1234734452b9d622cca218c5cd1a010a7e3fd80c9184a03cc38686b10d5e08ec11c843108ba0144413829f14d61cf47a2852b0b9a1332218c0b508621fec39d829f0e7a1dec17e82ff22464f1a14fc827016a3a4414f912316ee0ebca328b3d16ae194c476473b8f4256da022ce7d0dc23c4439d804498df1c3463e4c258e1a3092633c22b077e351c54d8cc713a61d3418c831711c6362c8444c4b8e12311e3b99296988b18b4620c30d00f23d1261ec23700f5304e21b8f390f21303e07e879e97d74524727815182a243f25bfcc451ef928fe8fc8c1323c924be2a5892e91cb11dc4728cd5131620f46074a238de6333480b492f8c4244ba0adc5cd0c46206485b857d037612fc897815b0ced02566b98a230e1a1c1c4138b5716c22bc4497809492ab2d5c48ac9fb169523ce050809d0ca12386088810d1715113648a844c8f4f1e9c83148b586f23bd23decb690cb71a04a2f40d781ae2d2c1ee8b770fea2d5c31a8559227e196c58381130b2a255444490292af5035e1ee8b7701ae) (ReplayFast.packedGroup 6 0x398c52a4331817e1ae453095b301690cbe4a8898b19721fe452e40bf8d7200f401f86e7017e29941978a550cf233bc4c3898d1996236c13d8a49066229446f08fe8866300fc01e86e7065e2954677898d11b600ec2ac86350b350cbe05f8a6505631c24530427b8b124702121c76f146902fe35c87d3017e29442ac86e7028b1f6c6de90b4822b17a41c58820815b01544c28f91022a28b44108cbf06a6433a055cb5701962d62054d163169d029e28787e281031acc2178bce80ff1824771402780aa009c42a804e80fb015401380391745015602a8a7080b316f42c2846100220d3202bc23118a9015603e807f00ae020402a8059015a3d4c0a28aa10de22a741218aa50fae271c41980a70efa2a648bc83af1a4d029e03e807f00ae020402a8059015a3d4c05580a7028a2a843788a9d04862a943eb89c319220a041278a79048a271c419881f015229b41f0827b14ea0dd41b540a980fa01fc02b808100aa01640568f53028a2a843788a9d04862a943eb89c313160ac473d881d0156029c6488281049227146608331145202a44f28cb1029602e42c88b9d0d9209bc45289990cf21d3c119832f1d710ac603e807f00ae020402a8059015a3d4c0a28aa10de22a741218aa50fae207c1f080ab014e270c6488281049e29e412289c710662a241ab82b114d90d5e6fe827b14e90ac603e807f00ae020402a8059015a3d4c05580a7028a2a8437887d713863244140824f14f209144e28cc10152126c0a5424380fa01fc02b808100aa01640568f53028a2a843788c01028a2a841218a7500fa01fc02b808100aa01640568f530de2215c03e807f00ae020402a8059015a3d4c05580a7028a2a843788281049e29e47da821f01520d1c1a6837501aa29b466287dc848701f403f80570102015402c80ad1ea6051455086f10156029c19382b1137a270c4dd89c51922348c4c28cc105023ed4a9a8243043e29e4415807d00fe015c040805500b202b47a987f50fee2a3453e86c515120d5c5368ca301aa038c7568a8486af1d8c03e807f00ae020402a8059015a3d4c0a28aa10de216e409483571f5a43ba362c5591d361b1477843578ec615343858d211e6e44f49d442b1828a2a8403e807f00ae020402a8059015a43e47a941458eda051454e427b877e45e2121c07d00fe015c040805500b202b47a980ab014e554a0a2c24314ea02b40a2917926460e9c1d783e114fa33dc132cbcd0036448c64c821704ca44ec9ee82f5074a1ff40d7801e828b090c03e807f00ae020402a8059015a3d4c483827b125222e44428a7500fa01fc02b808100aa01640568f530156029c0548fb50502087c122824f14f20ddc5fc834b021203540a28a6d1d0e37f4a22424380fa01fc02b808100aa01640568f53064e0efc8bc89071172090ca5686ed2a69090e1218a99077e45e448388b900fa01fc02b808100aa01640568f531e1e087c7da827b8de635cc5404243877e45e44838929117201f403f80570102015402c80ad1ea6330c39f949f1ae62a043798fb5043e1b7c72a424188a215f2056c24304822a84056821f00ae016403e807f010201546b094ac8483090402b805900fa01fc0408055048652bc54e80cb154a527c0658aa50206330c53a4243953a090c55086ff0196060c5528a75230e4d4c62e8a6d150a2a241df89e9120e45e2121c24315021bec056821f0661090e12180ad153a1c043708ecb0ef646043ca82171cfe09ec544881d0c6a4d14546427b826245ba121ca9d04862e1c5504243a5d62a142468a890aa211b4056821f0156029c3ec89c3137632444c2827b0b2e091408492430ef6207c1f0835706e629e2056c0570102016403f805500fa0904a57824314ea32dc5508d6f154a0ac40568a90856308ac37b89a519d23ed2056ccb71542090c53a8d6f154a2a7437e8f7b0d661cfc05686fb1502117c54287d9137a321c1588a7d1a562012056ccb71542301421b873f196e2a841218a751ade2a9469180ad1502117c54287d7137a0ac453e888f1a57180469540ad814e02b42574d6f848629d465b8aa1153a015c040805900fe015403e8c3b295a08ac6b0c6f71f6a32444e18830996f32dc3b6c76d154932de120824314ea015c040805900fe015403e94af196e330a695c7fd1519330e1df8efb22f132de040807f00fa016402a873f293e1bfc358476d81962a72121c76d04862a82658cca319861f6a651c0a7015205323b6c05700b201f403f808100aa328ca5686f704821db45528cb7295e20c465889c5138e0e9c6608833068e035405380a9029a34ac5364cf787da29e2651ccb701aa029c0548ca30fb2271454e8cc113fe053407c8a6c8edb32dc06a80570102016403f805500fa029c054876d295a20c44e289c7198220cc0a68a6d19ee0d1c695c37514f20fb49914cf7874e45e23b6c0d5014e02a43ec89c3138a348c660814d14da03e43b686b50d6210dc373870121dd32de3ec89c7106645548bc4cb19dae1f5242bc3a7196245e236fc43721dd090642b87f3154a090455086df15222a743aa90551ef610dc10f83310df62a048c88de315122a1465b894e86630cc43eb46df953a02ac1208aa1014e1bdc42b8cf710610906120824382062a72120ca9d0482090c7c18a90848729d43f98aa50486091436f88b70562349e3fd8a7c8dbf))) (q (q (ReplayFast.packedGroup 6 0x15442e408f800e0154047484180aa210242dc05510bd019e02a806690af015442d485580aa2e82424c0551acd1f8e02a8f428f4f001c02a8d3c84a7015412946bda46a207a26fc055000e3f7c31a860113f620847418cbf232621b449b84df189e418c3d3894d08823b6226fc055000e19e431a86010d7a11ec2ea84df2ac6179c3a688dd13ae210a3b7c477189d1db637980048dbf01540038a0915ce2b3c5a788f515f91b4602a800715c62cc45008acb11ea2be2367c055000e2bac58094cf14222b4c7d18b6482df2bb456a816f16d91b160038cba8b7754347a88ad280b7016c6fc414596c62cfc5b586790aa605122cdcf2916ca2d04a9694550d41141e39e85071e89143e38291ec8957173ca9544a986de4b541b54427a4a642cc92a435786ae15f21edd2530b8242fa0aac055000e11dc0aa438ba4a6457a1abc94708c90d4e5fc9123243a4b52197cb07056344fc5ab827b8ab23afa0b0cb0701962c2a0a2cb1d15b6517c58440c59d9a2c72060cb1d1622302458740bf80aa001c47c831b1722296c1fb9029232e0ffc2948eeb011e031406088c7121e39e41ce82af1fd5020e7638b68807f2d3c6888b40807b08ec2bb86b4807719249e2403981ea06040e04007817e299460f80070b3628f2003c083017e299401c803b007e28d401e8a4d0b5a05145188007148a1bec93287dd01aa270c6918deb084d001e04185ad052a001c52c848d1c6a139c318942b002d051604185ad052a28d40038a591bde126c0b0812917b2005c6fe8373147236b420086fd21c2290201ec0bf14ca28d40418039007600fc01e8a5502c220c437b8a31138627140a28d23198215640a48a5101aa184c86685850b8210dc2138a44807b020c13d8a31007a29142e082b0807b001c52c80bf14ca00f401c803f1b7631b44e1821f1a46109c53084371a2909ee041800714b202fc5328039007e171413d8a451b760cbc4e1821f1a46109c53084370dfa291c4ff427b8106171413d432f817e299401e80390df633e46dd42b1810609ee00392e114b1058604180bf14ca00f401c8a5510621bdc4e18c91218609fc51c821f1f6d020e51a80bf14ca2fa413d80bf14ca020c37b8a550df62914524800714b226140b0427b817e299404186e70df629145308a49000e296402887d9137615344c291c1091a16d4266416189a64702043d1812545020e52480bf14ca472c05f8a650fb629240038a59007a00e44de89c3138a321c6488cc104fe087c13d8a3d010628e486180871462298461d8a69129245d45284087807200ec7c940838106290401c803d1386324413f821f1a46001c52c8a49017e299401f83e714c2207c3bd8fd3148a109c2238a552aae1bf4040408380aa09ec51e8039007a270c648827f043e0a0415989c5198226f46438589149202fc5328087010600ec4ee82b121ee28c40a4814b01c203548fe8a690822104c4108807191647e428081608563001c52c83e10802100c00b849514c2460496f83da84f700f44dd8b930a1d02fe05f8a451ae6298205fc0bf000e29649a98a60817f0ac45268039007e292405f8a55088e09ec4a88d2309561be451a40bf817e28c4158800714b20cbc78f40bf85622934524800714b20d4c52a80bf0aa200e401d80e3029222044c290b486a70ac45268a490aa200e401d84471116038c51c800714b2040c53042b1800e29645fa8a608487038c85141838b6e2f9205fca3903062982003c243071602fc5268353000e090c6378a450de628d2121c0bf149a0d4c121867906ae2952121c03d007221244c788bf056229541218353147221241588a55130e332c4c78007017e293435c86c5147a0ddc66d84a9190616ec10f8a4917b62912362c8890b3700f4287c03b2b550ac64c78889117e02fc5268353000e1ae401e803900760ac451c8a3504fe087c25495ab147912a66f28377190635a2158c98f1112263466082b114922a1c1a98007017e293401c803b1f763e4c51842b186a6001c05f8a4d056230421a9c35314c9126e32492d686a728d43788007007a00e401f87db13863244691898b050232e467786cf0606298452e8a550ef61d543e087c50e1629142a084ac800f0cbc5328a350de2001c534803d007e0d4c3eb40858b5e32f2003c32f14ca00fc01e8e630936270c4c58c910a1e23ec2548087010a00e40038083146a1bc4140827f10920c1c3e686810466297445288a90ff6230449a901107ce0ebc1ca450f9966126a254c32f14ca00f401f8a61105612a452e8ea9197112a6534849b137a08c43fd8a4089370cbc803435386a6270a1abca6106631c2462e432f905a298205fc331017e29943788a34817f00fc01e832f14a2156401d86350b3625444c580bf06ae1b4205fc03f007a0cbc5288559007618d42cd8951131632e452e8331017e1ae43bd8a6101e60e2e52a86ed146903ce41680f329063c3c3fd936e86af0cbc19885890d7630a2198c32f14a2156405f86b9007a00e401d803f0662299431a859b12a2348c4c58cef0d9a1b3c52a86810ef6297407986af086e298441687bf0a8215342548a4486a71fcc4c58cb914b90cc61978a510ab20512197c33114ca162401e803f06ae29141a98a49065e47021abc03d007600fc37787d5138626ec4c589850d9a1f2c43243538662299401e803f214e) (ReplayFast.packedGroup 6 0x11b4310831094972d5c0818b53105a25d46b98b2518ca080c0c18b510ac6292c66d83770b6e198ca484c658fa602ac5688c6515fe080c413818316a20f645ab882d020635cc4ba8b53164a232433c944d08da342c9134c659cd2080c0c183d906ee31941a182cf144e01b45ab882d19b616dc1a94c6596ae2e1e1bb882d020620344ba8d68952b1c0c3c687c084071fec10148c996862bfc568818316a2040c6b98b5311922c92101c20315d22d547348b5b152a32945a942039cd2060cad78b5516b62b445a88b57170e080c5d989d5171d2e1e568818316a21be43768b25170e2d4a54acad103062d443be8a9518c9307e1d7829e97cb1fecaf14a2f848a1dec9214183945e060a5f1c82d20b60112517c82d16ad060e0c18b53183e2adc5f18b5715a228bc5a189731ae62c92517cb570e1228ba0c1cc1f156e2f8c5f281831686170c59a8e6916b60b64652c10316ad307e60f8e6b16a5307e5688be307da28341278e6916b612ec5748f6319492f8e3e98e5715fe2d5c5688a0d0e123bb47d58ab715d20efc6b98d1b18ba2c9459a8663168601247388a85104e2f8c4e98943110a238c64e806b1fae44446ea8439183d2f8e59a8ae9141a2e3c4a08e871772064c7428be310c53a1e3fd8b549d0b064c52e881c9cd72f942df8f1e9cd31f4c0554e5781562d6a72ac865115e0952721d5870d6138f637e85049c4331bc4244e179fa638d45fe87050f264182709d0871b6538263b4881882570a24143812a83bf49140ef81dd06d937ce68d8b769077506c318883a9bd714e492e429b802e10048238deb01ea06ec14d83a49bd726fc87292cf093137961bb823b237920362e1880c9bc304bc8e84dd9880241226e9d59921f936a61d790449b431c240644d9f8b960dec6074d9d926221226c5c0970b013626050809d29f135e62d2926321c935be59186f3168d359e1b380d29ac301d4aac82c913fd1e7e07e83750b661e7a6a9c197082d354607f946700f5353e2d38d3f821240a269ecd192302489400b42d185a2008411f4d2b8b92161a631c7f7162531362d68b4e8daf184c36b911f09d51b5e30991948da728543be8a188d5713f42cf45f58572167e0d489348747352c17b43a1a4f2223a17bc16d10090a8e5bc8dab16c5064e3a487471091016624a849300b2025c07f86d304720bdc35986b5013a1b5c6268f8107420a8a02cc4950926318c6958bc70dfe0164097942f0b3e0e043cf40598926318c69580d3074601642c281b30bea064a02ccc63092a124c23086ab00b134ae096938e98c7125417b81e903da318a369c0970af20bdc0f481ed0b490bde00b8ce505ee3e0202cc07b04760d349c18059058a0b4c94b94870da63d143ff4d27a85e1692355c0d3036206041a686ab178d34864f989411091345641c88649a232d4c6a88b2499f32b9c2ac8ae894b3353c5a349a7849e198c5f189a714122d0c5918ae7156a180431d831301c601248f1856f0216296449f49a78c6a269c592914f156d0ace5ee8b931c850a061278049128622e44c4827f05023a14159877e950f29944778a8699ef21b44244ce996c2032c5b24cc5888e2f6c34e82bb045d0b661f682d9174e2ba2661c987190e25048c98cbb90c6212265bcd530d9d05be0b78b5c931b2b9c5748a8315c5236e7f691ba919319e49d084772496263446d88c91c1e2ada5c5c0cb1716325c0548635141a2e745744b8b94122d3c5ce8ae6815b53ec5a54007800e02b202ac055171532c602a8ed0984b001c02a8c249957001c02a93929947001c02a92c489f3015427c432b800e015419548e580aa001c47248e1800e0154470459980aa166264cc00700aa47d24edc00700aa276a633c055000e319a1f9c00700aa0fca095c055000e04aa637c055000e3e9a62cc055000e494225dc00700aa12ea62bc055000e3aca47ac00700aa23d2618c00700aa49b2278c00700aa13c2614c05518ad10fe02a8007087d307e02a80071f11301600380552b09300602a80072b592f36003805522811dfe00380550efd2e8e00380551db126c602a80071361102602a800708110fa6003805507d12e86003805522d12e76003805525092e26003805520e9258602a8960954b001c02a92e28653015400383289203001c02a890092bb0154003895c832f001c02a8196845f01541174aa1800e0154aa64a9d80aa557a54cc0551c792a4602a8f58951b001c02a929c9513001c8f34a87800e01549e74a85800e01546cf4a81800e4ba253ec05520cd29e60038055272929d602a80071861210e0038055108513de02a800709ed29c602a80071b5129b602a80071a7d29a600380551e01299602a800720792986003918294bb001c02a91a094b3001c02a8f7294ab001c02a921894a301540039266949b001c02a8eee8ac3001c2b04a4980aa001c8b84a45800e3e1a051c00700aa028a4cdc00700aa266a039c055000e01ca520c0551d7928f60038055215d28e602a9072946b01548904a31800e3f2a514c0071ec927a60038fce93cb01540038caa93bb001c02a902e934b01540038f08926b015462c4929800e0154775400f800e003a452c0071af1222e02a80071e49220600380551e5920e6003883890db001c5ce4867800e01545c44865800e0154433486380aa001c431485f800e0154436485d800e)) (q (ReplayFast.packedGroup 6 0xc3ca7a870d10521fac01987f501962d845b48af10fee209c04a89b90e7e056a198c0330b9a53d437380cb0fee1fcc4138b6916de518c56c8e41160d02a60548d7316ed0c464a68c431b5e15bc2208ba2815302a45bb427da32632fc43340a981520c440b1c82d12e902a60b1831106f20cc45b2805327622ddc05485bf02523cd45c08f4906de515c91040a9969e2cc40548b4102c60c441bc827d01560cc4a2a85d1105a11a43f88703287911a62a9897908d22602188c0a9168209f40558553066212f42e3827d01562cc40548b4116da058c1988b650dd60ddca2a85530cf230cc4a68a8306222d3a234c98518a246ec8468570862316dc2348cda84fb058c59880a916820cc45b280b50ffa209c13e8af5062a2b749d886f90ff22dcc2cd898311d20c445218ddb15850c4620588f084fb02a42e380b482c709f42e8816284fb2b741888b0b066202a45a0945516622d9437c87df062608ac44488f116ee20b43819105048a09f2478cb6516e654b4862859a84fb0cc45b2822b0626363c47688f11996243c6488f752a5a09f439f8303152922261988b65045602a45a087cb0aa61a845ad89830ffa23a44f1882690472f8c0fb47df95ea171c188470f905a0322188c0a916820cc40b19455260a0cc41bd8caf0fbe1fb20b1cb0b066202a45a0945516622d9456194e306222db405a86790dd602ac2a98163063e2b74024824f1c921c3c2af80a30bfe15b46a1894509f64842387d17708e224945ee924a82c70cc40548b4128aa2cc438780b50156154c5b28b6d0dd619e45128163121e4abc46680e111da17fc4bc8d8f175e0944662470f81522d04071831302c50c461888af50b8f040c5bb431196162b0c59880a916820cc45b2920315b9058e0548b4106622d945b680b50cf202ac2a9903a815302a45bb85c70e1e2fc2054c331166227bc0b180a918ca1284310831108da538c5b68b65161619e456e824f14460c6c58f87fb24964d7c4c78823111218c47ad835e944702a45858c6516da093c0b18b3113de12841988b650cf2363c31088f10622262c236924a93df02a4585833116ca31945b6867902c62b0c5a794ff15b902a61988b6518ca2db433c8b7702c62b0c512882d101a00d457a93b11662248456e8049194a2d3c9948a23086e10ec2228fe9015602a42ac8a491b8a386c492831706321e1c25688a513dd32965bb882d15ba0cc45b28c65006a20349d88af50b86058c3f38b6d2b2a10dc4a3901721a6260c2d188e90c62278c58f87fb1d062dca632d35316ed298652e88488e0f298435046599c6a3774383865897c7217444f456980ce24f20b1cbe302c63c1c2b488b4982714e41b781ed19c915a61988fc90fbd058e5f181630ad23f2409c456995ba2c2c5b6824f06622d9457a8b771b2a1c3c2b48b3097c73bf40b148c98ff62c7a0b1c5cb02c511a64168b76866337cc5bb88c906622d3c5f186ff0206304c9dd94e30ffa1e44055825f1e7211a4a7b4c1397c6461c561810315ea2d0437f8331169e232463287fd104e0ea418a8c13228531965f191870206232419886ff21e61e4412f8f3929ee10bc60a8f1097c737cc5f193bb06622d3c629c0b5174e02aa5f1c3310ffa02a45b68e8316e637cc05a881d16ee1dec38480f288d310bc2348f1092e3572c4fd433186622dda4b5c5b124e60ddc9568de108b20a92163c2372a360b1c10e48c98e1a17345f187e68e771dcc6f1461b85ea55522bfc7650c35159e46188668a8b03740728cf6851f17f406a828e891708ac6298830835b059c0d680d28523216c46a4279891615142664215877e0cec89880d50d4210dc2bf414b9192022e0558b590fb2271c41989bb1726022c1f88e71234e052c410881f0836105c40181d50ef608541af835b048a09cc127826b0f9a2d4c6c2924316a108560558b590fb2271c41983f10b3a28344de8c87128239c4045814b0c12210443b8855123a469c20b83af10b6106c181881f0ef620840ea8631196629944018b43138a33044e1898b1996158c57f821525ae2adc9a7814704f2012413a856b12e22c94352890f0a9a3f4c5a88b530e161cec3e142158ace4b5c0a38ab6829702ac5ac87d9138e20cc1f8859d141a26f46438941168632cc532882103aa469c20b83af162625ac420887710922304318841b103e02244e28cc1138620140a58aff18ca1f2c3e78a2925ae2adc9a7827504e20854390829098cb2834420887700ce268442a891d10b61dec0558b590fb2271466089c3131626f46a68971231e44044874971968602ac5ac87cd017a21ac073800d041a081c9a78c6d04f22c9423f86cd1fa62d4a0a5c7d9138e20cc20d89c5198226ec5c9927b06be0d6c5148271063e35340a580e692d702ac5ac87d9137a321c52548c981562d643ec89bd190e25044e388331386348c5a18a0d1192190453a897112d60c146cb83ef11422fbc5a9859d103e106c033877b03ee18247e98805164a13ec37d905c919302ac5ac87d9137a321c6e5882116262324525c3451d0d23260558b590fb226f46438a0d10860f0475c87491d0d1f4e637841a84070f040588eb88157080c4138ad103062d443e98a0d01562d6caf188c915d208ac18a8c5691932d5c6b98b25105a080c4138ad103062d444ba810316a619e45258b35101a2bfc464944d0942) (ReplayFast.packedGroup 6 0x1e3c17e82ff05ee448c4e98989103a27ec31893110b6e31743d581b8850302740508115020620b44ba8045050216dc66d83310c62489c51b85a4850302740508115105a25d42b1828105b20ddca4d813501990b660228115105a25d42b18103016a23cc16b809d015601cc03e84df0a8206e203ec1150206011441692ab0ac602d4055860112ea00dc4e991f9014e0af4289874b05b2111c97689451a46129425789412326149c03e44df822a040c022882d2556158c05a80ab12ea1f9401b89d323f20e9c26f85139356505a26fc55305b231cc33c8a5928022e9a16cc55314022ca426f8b22806f02ac3008553008a158c4be894318d222c42b7856d11ee00dc34884470e9a036c07088d715f20c745d042818ac6045408180b5015618042a9882d12ea01147d5825d00e61cfc3e083030ff6209c9e991db192901ce30085530ac64904a1189d312fa250c634856d11ee00dc2208449088e036c0708acb00e62ca212ed2ab02da52a49858d430ba62d9a0bfc64929b504560228801022a05fc14080ab0aa6180416c825d1572038c6bd957884bb0b6414080ab0c02154c0bf8115008a09744e9897d1286238c1b8822b0a263754558451384563eca12ec0ab0c02097417b42d9850202ac300855302fe045402289f515d62b8c5558ac5088e1be4024856d128a250c69189d31efa0bdc92091f909f61d34905893b10aa0ee414f4281850205fc08a80450ac602d43fe8bf3104e16dc3fc89b702da1c6442689d312fa238c16c8aeb158a2b8c1bec4470df2298a16cc563062a340c9d942819c7202ac2a9817f022a0114a6e8af084bb380414f417f82fe1c3c90e417f84ba05fc416828102fe0b6408a80451002158c8c380b5255605bc65b80ab0cf2154c30083bf10121b444e9844729b10b66400856321562b7c08a825d0ac60b648c380b515da517456287e928be0a7a16cc82d04ba0a068f485b705b21fe4055425d84ba0a0456f8af1230e48d467642819002158c855825d022a05b402288010ac6461c05a92ff29524aac65b80ab153616fc5eb425d8ac6097416c80ab016a1ff4413804106fa43845e8946a84bb16dc09b817f9002158c8554137905a47a208ac1150b6e32d4064825d0a2604542db8cb504ba04dc055860104ee1fec980863b0c720a044e991f9100a2bc49a083c7160e0ff44318a1d02fd0a0602281150b6e04dc055825d196a032413b87fb07ba2c1c300855312861a2c6f38abf165a2b641408b6882ff064c5b7411584ba04dc05586010aa601142b1817f0d4e32d42e887df0c6a364c4a68c87121a47e408a88048fbf1a9c65a85d10ac6011412e813702fe2b9c57e8b23159e2d1c55a8313049e35bc4d38c93176e57ba353cb4b04ba04dc022856302fe02ac022863501923a5a12ec25d0e1204dc05580c90d4e1c2430085531292274c4a194a68d4f3c6c12ec1370156097462e8af118ba221c89f425d8eea0d4409b80ab0c02154c022825d15c62b145738aab009218d4738855f1b961a9c06d876f127e273471f8dae8edf18d4485891f04fa17a4654817a8d4f18d43b78c4f12e22bb212ec0ab008a18042a9894913a6250c63491931ab218042a98ab515622e9c8cc91bb1fce0fbc54c4137808a158c05a87fd0dfe209c09b825d0f22097c79c94f7085e29ac788425d8ac602d437f87fd1c9504de0228563016a1ff441386ff02fe317406490e1026d05fe37f825c808b17340bf8cb50ac6011216cc5d70d4e2b9c55582d915bd1a9e3538ab51c1e2ab2353c60101c62524a5989d3291e2bf20bfcd730d4e209c8708563100205fc57847bd862a2a14016914314111a9e40085630d4e35cc0bf87fd015618045a58af101923c1455f46a7a4c21a9a386c31307da3f0a353c8010ac61a9c3fe80ab0c022bc46a389d311c6032455f8b6115b208ac6ea46a7a4c205fa345c02d005215ca2e3c90b21cd16fe1898ac68b37028c34f41cf875e209a0cdc0bb033205ea08ac2bd0bd2066c2f384f51042207465f8115039e1c7c29188270ff652ba297c0d7103905f60be8ca910cd0de6071832a8663299c3fd82a6865f1fec17b424b929a418a109cc051201054e1f685531886321c035880510120af404ad165196100ce804850b0a5d003e00784bd104e0f9c01980a91052032c50e913f15e22cb43f980d70fea2dbc0558095167a154c0a98a3b0b6e1b9c66d8b0715b201242af821319d21bfc3de42138636154c33d8ec306f23b743a287430c72092c42a833082a7032c3fa80ab01ae0f9c2df409590521fd406581530c46170c9458cdb065e2d2a007c4bd104e02a401981531052032c19383150752171c34687f51cd244fc596800f2b1a188c2e187f3012a1b9c37f857d23d23fbc5b7858115b22da406a81bb00921a0419a8dc311ca31845a5400fa27e28741d4831507ce2cf4679859b0aa6038c46f88e72236301c6289037072a15c40bb81790bba084c21c8825114a003c172872b10ce1e1c345437186e22b2a2e3c4bd104e0ea418a83e7015200cc3f980cb16c2035c3fa8b6f015619ec2cd83010b7f213c5a5459b967a33cc2a98c8e897b1fdc054446986b6368c0a44379a7c62092198c9dd10ce18ec412430f9792233439887330642056e26d84d5050e33da04ac8292b1a188c2e188190d4e15f2019c0a901962b642e680a90662)))) (q (q (q (ReplayFast.packedGroup 6 0x2db226fc3bf07524a1c5b64443814e003a212c31322290d862e0836116ba08ac3eb89bd1996321c66a821486c30d84673870b16d10f76385845f0b82153402884ce86c32da43b385c124a63fd2198c7d9138e20cc4dd89bd190e310c7388a2d1b5e218c4218803197e207c637841485b313542ff85e6853f310c3e5932d0ada15bc21284430a8a1a243428b668427111c94141cf8dd240d47cb957083072b547418ad6826f351c4e6890b10420fc465f83bf04fa219465485610bd2066c8b6831902f503ce0328308814f029c50a8183064e03cc9df94fd11c62992079c7fb0425029e10981830ff2029c14f80ab07ce0c546e58ba713562b3c504822b18ad029e16c882d014e03cc90e85c30fce35cc1098183064e56544a390d30ff6168c1c7882681e7060c16c8d732556029c2e1882d0fd61f9c1098327026e0cc405581cf01e617f45f540f3877e0c9c4008d470da21b3c4e98c8712fa1c344588ac7045603ca0e7c0a704260b6419385c3026e0cc405581831ae64aac400836107da073c2fe8ba70dbd0d861df8b01158e27e457c8b851536365c115874b01e6351c3038152839f170c19381cf00522e2a198c5c3105a1f9c0ae8cd10eb50b6610990e1053d084e109818302da2e3c4e9898912fa029c16c8d73275d0b6695582d91bd22b5c67195c885b32d7c67193188427060c0b68b8f13a62d7456a8b69227235cc9554183814e084c68d90e1104e1ff43fd82d903060efc2e18a1d16de2ee41a9836113120cc21b0c3f122c90d4e1df89d31a8e201c08a860703250cc64718c690662416466f43318d022b6450e8e4f1fea03545968de7066a09bc5fd847113610b6668d83dd21c2209c3fe81830b860c9c2fe86251a8e20744e986310c6a26240648b4b16de2f5467190e5197a379a109c0a71a362da20e7cfff1739029e00d8a05016a2ce405381cf04260a0657d91af04bb0fb425d421384261c24791421380362b3459a877515662cf462e8d73166614ac5908e711fbe2a0c23b86f300922544691912909ed073e00d8b37016a2cd405386050c0e2ce45028acd1b2e2e140a9c849022b464c884886281e719e44e9897d11c626245298333055a464c4d840a780362ce405a8b35077e28141938d4713a625f44c491932212029c59e8d7316421bac5669421198e294c4d840a780362cdc07980a7164103ce00d8b371a8e274c6348b39016a2cd403e85b715062cca053c5cd00fb32d459e404587da2bea01bcaef01c62af200dc037022a0114400856300fa029c2db80c901e602ac05a87fd199e190c41385a329b626443fc849307ba2d840a989d326c62e441d38c6b025e006c931940882a705b40848037022a01142b1897d11de534410f907906ee4e92079c03700fa03cc4e9894316c2011401b85530c022fda079c601006e01f417b87fb0319029e01b8b4b00fa00dc02285630aa22d845968e71088e029c0558f2325da18d449f852f17521c6c52a40a78ffa209c3fc8037014d02e605c835a80fb00dc03e815326fe073c07987a0839f00dc08a95bb008a2c1c37f8563094e39f4040823b100216dc0e78f231042207c31880d70b4a1fec084882706c232520e7c5b70dfe1fe466786432175054e02280371bce03240a9407d806e032408a837700fa20042b1803704261bfc63f94f12b9e198412e80ab039e2d2a12ec6ff06ee1ff43fc92f30a1217ea0e7c11506ee073c31a894d104248148dd4213822a0ddc2b18e27008a00dc05a8de71ad24744055821f02122b6455f8b2d143a2da402481cf110622dc49381491da609fc884919301b60c141248212839f04546218c87147d01f608a8563006e25d403e86e70dfe02d4055815306ee336c71385b722764744923810927ba006c1d391f913a631a47504153808a00dc2b180b5015618042a9868d15b22afc5968a1d160e2da412780490abe054c476898728ca1fec29f407d822a00dc3f38fab0b6e01f405580f38ffa1fe441380a787ba36da03ec037014e035c3fd93d32a9100de08a8563105a040c05a80ab006e32d438485b71f56029c3bd80f3054e18d4a3b90ea806f0a0408a882d12ea040c2b180370b6e01f45c3837727a22fe41a980cc80fb045408185b70ac602d405586010aa6011412e87fb104e32546e589d30c6a23bc9f4407380f2461201bc281008a0454416810325561f9c66d80370a8e005c0e1807d12fa22c40e780730ff64bfc9858d55295101ce2b18115020602d4055882d19b600dc1408547002e070c3f3854100e601f44be88b1039e490464389cd11de250c4ba8045104e4f4c2f890250aa62c045568ac7160625547e2877e839f05b43fd93d3194e4f1c41381150206073c3c482df05ca36a458141cf82da1c6c03e8115105a25d4081886510be26a43c582d9139a073a16cc8ef1286158c05a80ab0aa6011441385f1286e25543a686790efe235c18d8aac839f04540818563016a02ac3008553100247e43fd938d18d619e4544407d822a040c2b180b5015618044e991f9183e0bda039c1150206158c05a80ab105a25d4022807300fa32fc053878921d500de1408115020620b466d87e70ac602d405586010aa625d402282d904ba01cc01b89d30ff6073c8fc42d985b2192c33a42d9802e19240dc4281808a045441681032556158c05a80ab0c0225d404e82810ef6) (ReplayFast.packedGroup 6 0x31143e1424181562d6441889bd190e21343d5411d81562d645a88a0d16aa047417b8dab0d56298a0a0c1410e0a2d5a0a0c0ab16b22bfc59a92eb16a2024471a8b430d722834568888704822d6c4188b57137a270c4dd89c70a9a321c6488b93106612cc739881f13e604fc653877b0e521cfc3a587410f8621045368303113e3ec484f841b03ee05041f4472981562d645688aff16b620c46598a0d19462ba44de8c8713e612cc6658b35110e1d64403859f074e13f49fd8dec8483024407b8b56812302ac5ac87d90c6223944788b5711ee02441208b530e522d44382854d015623cc5a18dd1137a321c4f98c971ce232fc57f8735166a1704a0f8ecb0a7256d400b8e7706e60db40f38d670f1703c404b83828e6b02ac5ac8b43141a55bc4a0826c8e5302ac5ac8b4325d62cd47858c08848318c46e58e830e6904661208d8a812323dc0558b5911e22d0c3188a0d164a1f644de89c3137633544c58985192e39c465f906b01222ba41df811916a6344437784771a0a1f2c2ae86cd0fc610f472a4119964a04644578ad0823318c40558b5916ae23dc4788b430fb226ec64b809115d226f46438b8f1b962c4c40e8cbf1ce2261447281190f063a1a08cc6b910ca217c43e89a902321e2c236871b2aae0472048c63101562d645ab88f711e22d0c59287d91376325c57f881d197e39c44c289c3131626f46438ccb1ba2239449286b915a21bec4578ab706ea1ca428c853910be555c4d48b5101221e2a457c0ab16b21bec3188b5711ee23c45a187d9192e1ae440e8cbf1ce220844e18d23192226f464388e5009240b427b886510be11b445789a92aae3cbc3c58b51081a36aa492cb2501562d648358a0d16a6344437784771a0a1f2c2ae86cd0fc62b4247bcb5b0c62372c631465d8f8219743e148f18b263744318881d104212ccaf187fb16aa1df45a98261245e0dca473cad101562d6437386fb0dee1bc45928b5116a615343b18c3b176252aa472c77b1d0122de659877489770efc25d8313246522c62ae890e84a740a48e7810b04a522a61899196912f075c1738a749113153438587be8e6b3a1c58944f38e661cd434384f30a42367426e435d809211dc480878920f6207a119c0ab16b22834119822306ba309433e8bb4910f02ac5ac86fb0de21bdc5928b5325d62d42441ce2b16a520a63a58854901f2c9437d8ad08fe3360c96f916e8fd338d45fe915f0c96496a289cb131726144c18d91968fcb19e41568c588fbf164c96b47ab8ff62c4a3d4c6f115a11a6ea4694aa8d2f1fdc5ad4693840a0a321adc3a9070a578c6db8dcb194e05f420b8415234e0b7c42e896d0eea0d6c320417d87520c54483890511c623e419a8395206e0b940e880bb033205f21adc35b08f32c4c18a83a9137a335419a89c7106623e4af1863f082a105c81b819f148a02ec80a435b9b962c4a198c0ab16b21bdc568422f941a0aec420887710aa24ec424893101562d6434d86970d1a2004ad786930e822d5c3ec89c31a4626f4621822f14520d742b8890f017a08cc1ad886d168601c4592919116a60cc423c814a8663270c4c589bb112e33c429184e0846702ac5ac8eb9057628344248551066210dc10f80ab16b2283475c873f05761a6c42d8cb116a222a435b82330dce081c3448b828f431a1441c477581561f645ac475781562d646a58609192a292c589451d8c12253c3ec84ff101e26f21aec69b0a390d6e2b893e101cd09b63ec89bb123e49bc65d420986261f644dd8b93232e26f466a8c87121e2f041c3835d06b6082455a926f239a28d460542098fb2271466089bd19aa0c4c07194811a9a052413682088e332d046af8b3e8e1f0e94150d4df05410da61b490f08e131c042468131025e114ca798434839b01dc2d681cc8dbf2e9c57346d18f1a1f0a367c1eb254117c63778df68b9719e4677883d1ca9108630285f082c3058436f86d1160e10843fc86cf16061b7c583882d006a172c36887090bfa128457e8ac71602365c5c289f915fe18143038fdf1ce232ea384c6cf16061b7c4008b07105a00d457c86d108422c0456386ed0cf2172c55689f9170a1fec57b93d31b9636dc6358c95186a1e1c4e989d9039625f44198b9915491b7e3688d1b160d0d0664285b12b2a160c1a086b28d9f003c00d8afb26a62c1a2e5c6cf0da2172c6578adf0fce33f422146d195f6006c0b046cf905a2c1a09bcc390b01004e6a38cf5077e331c009833b0f9e0c5c2f485e7103a066429181368d4f31eca2446918ef6460441286310c6a34e45a646758ec630ec37e823b2b8517c64ad89d312c5174e5f3856087d70fac3028601140a21521f5ca0d166a182442a41c7938e20cc4dd8b9307d6071c20b45d1882a072420e42098c16182466a8c430ae20cdc19a892d04120f144bf88568b9b1cfc3ab876316aa084c5a845058a0a1e3431645bf938e20cc4de8c871086212442a881f18de2274aad453f8de2093c3eb8b9506bd149e1e187a88a272adc589903f07ee0c6c26fd1cf19310d861b0844316d50d8693c8bff24f2137c5ae832729fa0d843fb8b6c86c3140441889bd19aa332c1158a15077e1d34199913106760c5c18c86a1034e2e8442b8b39107210ec1b08b2889bf2da45ae822b09be44cc4e9852719aa26f440387dd0a25149e115913123122a6c289cb6b0196)) (q (ReplayFast.packedGroup 6 0x1d543c692431c7a0bd43fd89e11ef5009e12080ab16b203cc50687d9137a270c4dd8c43190e32444c58941004e16242a8807f13e634845168e711086024439a8821103e2d4c1748c6f0b7e0cc45688f85011508be0b6884c812339c462c408b81562d6456886f704822d5c07987d9137a310c013855100fe16246438941137626144e18c9119960d8c50686b9011627cc5168735197e0b7411985be804f02ac5ac8b5701122bfc12080f30fb2270c6918a0d16861d5c0488ab7004e2d4ca5f8b25088e1bd411787cb2666036c4f48a1715a108be0558b5901122bfc5ab8b43004e2d4ca5f8b25048203cc3ab87d9137a321c4a08ccb06c608ba013c24101e61d5c0558b590fb226f4643894119960d8c33c8027164a08be6cc8d57045e088c56840278cf202ac5ac86e91686024455b824101e61d5c5ab87d9137a321c4a089c51982270c4c58a0d093a27cc69082ad1b2e210c431814b1042009c9a7409181122bfc04892d686c709041df80ab16b203cc50687d91abe3ae44de860b0c121d346658cd510920cc476492bd14522e0c18c8ba126660cb4350424196b609043fb95e286b715342da81b88483207c3bd824116863d9c64c91a706b62d4c8b28ee486b7022457f8b57105602ac5ac80f3297e2c942e687d9137a270c4e38ccb1886348c419841b082e0c0c1d387c50f8220642a086e70dfa17f45a88ad11f66111c5514241903e3d9c07980ab16b22d5c3ec89bd1886271c419919f1996270c4158e71103e329c506886304821fdc3f98b1316aa1df45a98ad111ce19d45a888691b4e2122120c0ab16b21f644108ae90fee11e2044cb5701562d6407983510fb226ec5c983ed01122d6c3fb87f316264f1c5aa831b1cba1dec6b8878507fe09145a98c992486469433d8b5081130fb40558b5901e61f644e3883313762e4c4de8c870ac628344a0881f192e329c0e583c101121624739926f0e6a16fc17491fa811302ac5ac80f30ac62d5c3ec89bd190e271c41983ed1282072c1e08ca7192e28340a58757109221544b488d10c8202241b141cb882e201c20a8809206a0fac52240f381e62b420a0c6ef089d03ce5ab80f316a2090457f80ab16b205045928b350df6072c574835d156e1f744de89c5190e33041d58b5b06b60f0c23a880887571fdc33a87f32bc630fc5a9435d8b8a0dd4607435b81562d640a08b250df61f5c4e18d23137a321c1208aff16ae072c57480f3166a28341ad8809100a0e9c1e0846b156e01241ae885700ce245c49e91ab089d0d7637d84fb09fe177a1adc0ab16b2050459286fb0fae26f4643824115fe2cd4506835b100e0e9c1e0859f08d613e427e85df156d0d6e37d87d7138e20cc4e18c91100614042fa89350c1a0fc4058830705760d720e5c0ab16b2050459286fb01e62d44506835b0fae2c4c4de89c3138e32cc3fb8c87192220cc5ad8d47171e299439f850107de0fc40e589350c1a089c058830706bb259c7f088a103ed072e1df80ab16b21bec3eb89c71066270c4c589bd19aa283429381a72a160cec28f87cd0632087c1358f7b16a6047660286cc81e703cc5898141164a02ac5ac86f503961a3408e41cb81e61a5c58940f382822c940558b590dea090457f8b35141a0d6c57487d7137a27144e38ccb198220cc6e583e901e60e9c1d783ab08d62d6c8718ab706ba072c424844516ae36cc3f9873f14c62d521aece71234e07545a192d9028d072e6db8a5d1dc903ce1f386f50fae329c6e58db7138e20cc4de88f91996105c20a81cb148a0b7c4318c991136233c0fb835d01e621247cb903505564a2434f40f385be03ca1aec6f50fae329c4e18d23192226f4665835d060e29b442a867b1b010fa61208aff06b62ba459a83e702820eb420b81f103ea2adc2e2837500a63722120c0ab16b22cd41208b5b0fee2c4c1ad8ae91c06144c5f44241966a117c59a8b57096609043ba89bd190e0fb409f8ccb1386348c4dd8b93192e28346598a6515d2207c3bd83e9094a20141e083a7131604745ab835101562834346859101fe01ec2778ffb15a2220c6584591a7de0d22252c3c1074e2cd49298141164a2834401859f09f213bc27e807b01fe457c1a68b43043e117c35284a516a211b423b859116a60d7c37e8cfe87d30fb450683e90beb26f44e386ab190e20cc81a8806848302ac5ac83ed166a2834589824106360ebc22f87d7137a1aac64388f9206112ce2fa83af09662c4a2fac5f5055202ac5ac83ed141a1f64355c9bd027e321ca148934896702ac5ac835102822c942598b348beb02ac5ac835102822c9459a824107d212ce1d383bf15d212cc5a886f5023b1fec08e44b3847637b21f4c0ab1aba2d62120c0ab16b22cd458983af08be322a0a0cb5702822d4c59a824116a20fa422fc88715a10fa6385845f20aa2d542a685c1098a11b40558b590fae270c4c5826e8483024459a80f716b602ac5ac814116a6283437486790fae26f4643824107d2201c645874d0e9624d45f2813e87d302ac0488b3501ee2d6c5ac814116a61ba433c8241075e1eaa120c0ab16b21f5c4de8c8719961a345068b5505ee3ca46d590a50be904760558b5916a21f5c4de8ccb190e27cc08e414196ae024459a80f716b61c142a680ab02824bac5a88b5915a2221c41889bd1996321c4f9811d0f1a3dbc91282410e7e) (ReplayFast.packedGroup 6 0x16dc93992ad04760a541bb8d0118fe1aa47e8896b007a0a6410e866f04b6164a065c01d04ed02a600e88270b6e4d4c62e92611a3620b4641807d02c21e947dd894721a60e3c2d1407d905a320c9309353003a209c00785b706a20c6c1fb8fc300fa321c2fe801d192a209a03ec5b10b0245240a884a080b318d41ef402384320b0a00ec7fd004e00743fd8059004605841f68ba72735011e2b3828c803b01643fd8023003a4c2c023807d0dce317203ec7fb008e0164067940d004605840688b670f061e14a0080cb003a05bc36980a900fa16c40b692ff0fde23b44828fc324f61674153831f0c622f5494a810906be035c5d989d5100a17f4727914923fe03fcad1925d1d12116c08c8407263601ea06bc69f0d3a09ac20d91a3234e06fa068c7fb008e0164067940d00fa007406580a902da008c97f81610efa093c376940b0fde23b41af8f5d2821033e0118ced02c101f63fd8047019602a400d805900464e62023c4bd003a2d843fd8059003a4bfc023911d02da1fbc4c380d70046058488e92ff2a4a2da200ec01d001e16dc00d807c808f1fdc227401d803a008422c80471b3e368479d40478b62007422c8583148e1fec01189e71896035c0238e8124b9011e00e845900b216c4523858313ce416c1a08fef2b4e027c82d8a47189607740f592530a1a1f84152401d80b2008c067905b003a04e40238133013e07ac24c9294808f16c4ac9401d819e416c2d8805900460074aca90fd1ba604ca00ec0cf008e08dca028297003a01640118269074a0b4c068404782fe016482d85b100f6118402395951b421aba0bfc0cf00b2008c82d85b100ea291c87e8dd30266044607d838a81a3368435840cf8b62033c9ee85810c4a033c9ee950500f63c34067942f00b2008c3fb80a9014e0102067c5b100b22f542d3853920b6126200ec5b100b2007406780d1010a306200ec1110ffa4f9c00e81e717a9016601182c700b20edc39f817f087e4bac37f8c230d62118422c89cb089a16c423c83a508ea546c3ce94a30b0111d60bf8059076e1cfc21f82c70dfe1ac44e5802325d6308c22c844d08f20e9460887fd030e11d223cd501080e2f1a23ac5b127ce033c5ea86570b01113672187911b12098a21fc3b70ff610fa0bfc3b70ff605fc21fc16d097905fe1db873f00b20b1c97586ff18461ac4230845908620b3c11e83d11c8605fc72743b780460b1c9a985c300b20edc8548c7e876f1ff401387fb058e4d4c02c802302c20edc21f86e716962b645b78af11e9e2d8221fc023058e4d4c2e1805921521fb202cc3df058e4d4c3fd852f058e4d4c01193210c6218d402c8f7916950166163935316960b1c9a985c300464c845ea9295060249cc74486ff255a01647cc83c917350f7e3fe8026858f0b1c00d84bc858f008c0b083ed0ffa2cf43818c5d0a562082132c103167906fe21f8866835f186c97283a4808f145402340238ffa008a0bfc1bf07bd008e01184bc822306bc0d98e4e8047009c088802304ca4d4c5b0811126a61fec06b817f1229063e4e5818f074905fe08885c30dfe340497588b5052a05fc9c28edb1b5a0a6c5ec838b06e60b1c09742658222170c0538265196a2bc408885c3196a009c1bb87fb089a494ca458239237a11848a48b4b0c6a4c02226c0791bc9099608880a700462bac4068b6080471a343fd8111004e11d497f80a702da008c4068d7315da2bbc91a892115c6211c5738cf924fd008e08887fb08ea029c34685c315e211346808b4b0e260a541ed84e70792008c200826488eb1a349a983b71696113606b89fa876f4d4c5d5830082231fec3fb80a9022216dc22681c9803620b45f98cdb014e2b92088c7fd0fee02a400d8b330a56044457283b7167904463fe80270fee02a4331801b0a5611d45998b3b167a1ff401387f70152181c00d8acd140a20b401a921d16422acc024811114362e9c8dd81c9129a321c7428b8e82231ff401380a90c0e181400d8acd140a04340888e85171e274c4e688e318d2247c8358a5104f911d600d8b3316762b345028b3d105a00d490e8b2115660edc5728bb91a8e274c4e68c691216247c83585950026088447043b7905a487401a8b211676040c1bb8fab076e2ce4a5886e702121ee222fc2211149113e054844d80362cf21fec02900560cea1f5c82716390fa626d84d519ed0ede1b78a8b23a10eae51c831911610d8e12a820b001a35d2198c6f10706132a05cc0bd01710bd643c886320fe0ba41af42ab87ce29142098ca910aa0aac81340bf84be289c64680ee8013329c18d80bf001224a2120c44d10cd08ce3e586952665072e18c883882970ff46c640f38e920edc75c40aba32e29b2048c865064620e2044c1d303ae3e42013cb570156022457f8b59004e2d540e5858901221f5c4e1898b01e62c94a5f8b530d02365c8b28e83055a0fc453a40f395a2022457f80ab16b2090404887d71386262c69181cb0b12009c5aa8b5701e6052c28c8ca718ee1e0c1f0881d0a4a09bc2568b530092069455b40918396022457f8b5701562d640488b53297e203a0e5c02716aa09040798a0d16861dd44de89bb190e28b47388c3107824262048c0ab0f522d62013c027116e274a013cad101562d645ab802716a2022c5a986f10fae1fec4e38833048203cc4a085631626578c1d781ca8117))) (q (q (ReplayFast.packedGroup 6 0x3643389110cf62f146ba800d085209bc65c86ed1ca90dae2008261058e0daa3d2ca5d103d02fe1ba90f705f637f40948e65017d1e762a9803c8f231f8c15840938432024c13b478b8fee0faa3bac395073a30a43ba45eb8f061e1438f85eb02ee05d465d477582ee219a00dc721003629723b0c3eb0642033a3acc90d0eb2136c2f34759921a243c873832114d11d5e06d85b68e771efc2da81628e6b2b6437d8b2c8cb319645614577969e09a46048b408a6b14d42744393932624343e787cd0e6e0e4c2f643dd87ba15dc39d47298de22b1238cc3c110a91c5e2a9916723f11c560948b8118263d22389c3151f991c0e37a954a85f737f417d90f68dff07f430c866e82671f2c09943118c6a0c42353c6ed0d4d141637e85048ca31f3449643698aa655e20b9c1f302e50d961b283688baf175c32846e38bae1ffa317c5d70c5d007e2eb801e89db175c27644e98bae13a2013ca4f004d06260c480268c3f187c0134185830a009a323c647004d191632280268c87190c01346198c32009a30bc617004d185630a80268c27184c01344e389c6009a36bc02109263982099c7cd02650c462ac83108d570ff44b046a987da2a1a353c00d133d0d565ee83548a0b1d54282469787521ef2019c9f700651a560108e428abf154c2af4637805a30020aec15d07d505ce31b8172807f00fc134469180ee24ba331c5571c1919668b582688b6716cc83446418e0a202a2fdc42f2aed17d6a9d80d88be7545413445dfa5320972057c0af054917362e088a685b3154c16c45c38dd255c22a2c0290a8916fe37d85de8b7b0dd463e44ab89561312000c00111c116de0168ba08b634cfc13245958b264da213cc70504f116463c994268aef172468e456f8e02287a2a4c5c10a9114be38095728a5717148f9451fa97e1b8a28acc5b0549144e31590808a1b1d8480e45038c9634e227ed10b04d112c621784b089f317ec01343318ff62b8217fc53b21b61e8c17f837281af50bc06b42f185e20dca007c00f066113be007869089ab003c80044cb801e1a9a25ec00f0f1512ce0078590895b003c38c44a5801e49aa151c00f0545031600780c480ab003c02a40c1801e0302250c00f20a111e6007939c88eb003cab0444f801e41da221c00f2a8d10fe0078eb6880f003ca8743e9801e4e1a1dbc00f28910e0e0078f8c8703003c2f9437f801e50621bdc00f11890dde00790fe8683003c8214301801e37b2169c00f07010b1e00783828587003c41742b1801e2b6a152c00f14410a5e0078b70851b003c1bf4277801e2c22134c00f16f1099e0078b2e84cb003c5a64221801e2cfa10cc00f15e507260078ac0837f003c38b417f801e2daa0b7c00f16c5058e007871482c3003c5bd415d962e398c58a41518ff60faa057c02d142228545028a090dd202ba0a2c0971b164e7c2c1413d801e2de458f8b651dce2b7209cc00f028904ce33e867f154104ae0ba88488207003c5bc8b7116c623149ea40eda5fe54e44de89930e662b5c5af918915dd03660078b7481af03b406940d18ada15bc0708ba0819f003c5108b1d16e205e40ba83e881972b8458f8d5f07d50326007882f006502d618d9146815b423c39e40a98b7a27aa053caef13c62b5a03ec7f9004d00f63fa8026806b1ccc0958730803b0f845d3401b82ee0e62007c00f003600d401e8ae508862cf400e918715650076007801b006a00744138acd007a2b942818905167a35cc59083e7075e10541828417129a0c542218a050ee22fd45998ca718ae2e24432822101b204f48898838807b00d4007801b167a00d4007801b159a00f403e8ab30b6e007441383af07ce28140818cb5039202d459c8b3702c2009ca258ced049e2e144778787251e241c3a59193154901f60b180c8807b003c00d803504ca00d4007801b1666007441383e718a500d600e8827001e170c05493531a3620b43f387eb006a1b9c01e880d06f605849e9807d014e23b44778ccb190e241c6e58ca70c62099c01389ab21d618d431d909b0cf22b3c5048b23156a2e641d78aa4814f00744138161063639648148f8f27d100f62e180a9105a00d43f3800f26a6029c00e882715da0f9c056884d1b6e20844e992350c6231a401e8267131902b600e8827001e02a49a980a707ce20b401a8d1b0b861f9c39f816d02ba00f436f8026815300749b680cb003a209c1f380ad0152170c56c913f165a012406781611a0235945d38026819f44fc2e1801d104e0c6c1588113219a035423440cb815a02a4067802701962d2a067c5d7003a02a40078801169600f43ff40cb8b863fa423086131fde433400e80c90c861fe436b40ad81520c040078801003a03245a580cf26da0ddc05680271e3a300a056c01d1176209a054c0cb0152170c00e882701a2283c3f683e7103e4d04410877b0c62099c056922717aa4c9c24294432292494c3108235053246b47a240d1803a209c065837702c20c6c9e9918d06f6170c007913f143a2b641d780cf0cb245ec7e18b69082e16746438ced03e621340c687870a022a92067c01d104e003c1d78a1d02c24f4c5a589d111da23bc64388f9120e21340c689df082e39c45d3850103460aaa054c5c3001e29dc97580a715e100f605485b7060203240659273255a01e4296803d23aa549c37f90fd094220ec3f08576807b) (ReplayFast.packedGroup 6 0x1bac509830b10561b2423685a30cbe058c3e442ed8442185c2a98a13105605bc2fe94bf04ce113c96b82ed0392005c8c0856d061625143e287c11a4615043738f7d05610bb609894bf04ce08842fe92d70b560724236856d128a348c15886f9209d06ce2c180b50e7e06cc17682f90dfa52fc7058d311a650be600b8131142620ac3d1888905f21f1432f829485f30b249bd86b485db02d441587f707d60f9c50982a90442185c2a9829710021a342fe873f013a0b5c18587e702fe135434082ed0cbe16d42dc87c904ce072441286e70c7218ec158885f13421d4c27d84ff16fe15b2176c09d0fce05fc16b8a130c2e17f496b882b0fee0fac1f382a90442154c400868d054a06e42a68267104a18e431d885f13421d4c27a84ff1e5615b41918321128a30142168054836702d42c182210bfa0a5c39f82690e921d1c40585370366005c3f382d702fe1a0426a847907d2144409481c90bca0be4176880d0b4611b42bf880f104f19943e0480d8cc2197c97745e58e8e1d24152880d0bca11b42d185b504ce0ac437980490abe1662407c68105ae1d1c3a48221054a1cfc2bf85e505f254822f2cdb70d021d1c3a4880d197220743a486390c76023c43188c703260b841e1894101c207d44ea89d710c2265c2f28738901b154c4c38cc30c72576a2bfc2a50dce1b248848cc28a230dcc17e82ef0b4a198432f87c483671cfc05a8583101614dc1348297013a04c42bf81b30c5e144426a847907d20dcc9e886b48367070c15281b28aff02d409881c30b061cfc1348297054a15fc0d9c19503f206cc0c981ef07c21e922bfc6fd101614dc2bf862e901701e403a862f101604c414a85ab0cc2197c2da876d0dfa124c3e48d3305921ada405c7e70edb1354312c3df08f1160e05a873f0c26188c3129253080e0f743b68f4b0b5a3f6c14a85830fcf1bf469e45838932341caeb85830476279a3b6c3dd0eda1ef64fd82648edb1dec26a86159c164d84aab45378c2a186403d4015802a005a28bd3c30a6e145a393c695059e08f2391c76d0561193e37386fd0e1605fc34080eb9c36099a05ac0b507be02d407587e689df1dfc13340eb81d60884300829701b205b42a982a50e7e0dfc25d84d51c1610dc277819312820f0c4e98c351286067c2b944ef8f0a276a25dc37f103d11a605d85728867061427c43e38866415a0f0c5530f72180c0ba81e111f6256c1ce87270bd907862a98f9511ae1a24392872314d223f209cc8fb03c102d606c80b5043209dc1f583e3052e04e420382690d1a08c4482846784d209dc1528a6522ca238c25d4139807a03ac110855307d602d410c83a904ee0f8c0628297056204e432d817f1876087c6fa88df180e5574a124139856208842a983eb075209dc0b784a11ead02d613b83eb07c603140758221052e0a9439f80b5080e05bc25080d9105600f43a187450aa6235c48788cd11f623b44bc893f03c20e9c40c85fd14260ac409c8e5d048a119c10f82c91ec2099c2a687050f91119e2a9834d068e0354169857309de193c22141e1872e0e540bb81750e420a2442488250c72218a05ac3eb052e1cfc05a80d91ef6078205ac0d907d60a5c05a81e184ee0f8c3de40b5847208ec13b83eb07c603ac1108297054a19d413487490e8e0ebc23381e104ce33ec03d819525f2215444e850f04ca154405a81090226497c0698c350c0206220f0c29701d608841f580c50cea119c13483af0e8e1d24158823904ee0a940f080ef08d20994a1785b90dc6198e32185a488d30f8c2a880b50212045c06981711cf223ec47c894311de31a47ca890524f6467c55044678e7e119a05ac0b50e3a2e420f0c49d0e7e382c21b867504d21bf4158823b07d603ac1108277052e0a940e4804903c2107c22b86d700f609940ca85510226198c0c980b50d1221b20f0c67505a64bcc0e48e0b26fa09dc1f583e3018a118c699934b0ffe0354234811304ca1b8c32184f881d709dc14b82a50e7e158c0f08267101603643898269101a0c9c4078ffb0dfa3dec3f79297291a08e41588097032a02dc1c584b3253e2a7413291b7039221d408983eb018a012407583e308d1203e40680d910160784133827702fe203c06282b1104e08ec11c925324d207244b982650b5a3fbc6c5482786020f241e58ba4901f07840bf826704ee0ac4379824f02fe09dc14b837f09aa2eea406c2970e7e09dc40580d90e2609a410c827706260a9439f83ed18ae087c7bd87bc8e27188c6d987f7007a0fac389857d216e11841a181bb002230ec4ff8219056205fc37392fa9017078439f8407094203643fb83eb007a36cc31182770e26024c2be47138b5a1714132827b0391024e3fb86231056160406a809301fa132e348801081270fac1d382770432399c049871308ca237c2ac842f1726353c13241e18e7e1704405840702de036407b882b0c4636cc3fb854d0afa19dc2c081bb07d6116c22881e10b9a004421881ff058a0b2c10c80f1056208743e487c50daa132a405c3dd01b117de25e85f68fff0b4c1a447fd9bde3ccc7a547f9886e3caa357c04306e5119e37e84670d5d1fd61c284d508f1011e17180468fdf116435747ed974e09923f5c3df07d51f9e3fb82688f170f9c3c547e1908645923ded16502fd1ee603395be8f57135440e47a9921653a22e3c5c7127d)) (q (ReplayFast.packedGroup 6 0x9920f2c09f1c8a1b640f28403071a0e920f2c6e30c8e13e40c2914b03ca0dca27dc4b11c1500e63f7803889db027c098864b0b5617ec33844b78dfa12bc04e809f061a1f043e1854d0cd20a5430a44afa302489400b85472b161f0a1e7c06d29ca101a1c6c1e306e50d2e1a5826483bf01b4203873f03be3dea1adc6fd2302555c912838d21d1077e0368407016a006c39f81de869718042f541df8dfa382c1a58d190fce04c432582950b56077c2fd434b9c160b3c37e81b3013e39141a58457085e01ec37081b1221e46dc371864709f10d2e1678e0b0366027c0b286fd0696153467d843100f606dc8e1823918ea1de42fd84b7058e1b3c0b3434b813e5624231804303bf4d2c76083e9067a0db20d9c6fd2302555c912838d26c2124473741658dfa0f747fd87ef1ef60b3c218807b071656246c491c3061a005c8c085470f8501b605a801b0e7e20ac40c81b302ca08843fb803d05f20d6c1e7801107a60f6c2a586911ff601b40ef833f0b0a11549b084a9069601ca254c0172302412a1a5c09d25260c343e286d5043a569435741df8696077c339922b0bad01b61e9833d00da12a411f43cf8e7e0594110803d016a006c415881903661fdc17c82650ab20fac1f383a7069e1bf461d83dd0e4d0d3e10c8315052e0a940b784a10e861d141a7435b8e7e0594110803d016a006c415881903661fdc17c82650ab20fac1f38297074e0a946e680fd01f60d0c10c83d718760c54154816f09421d0c1a7c8d702710be62d68e170afa0a5400b91810fce34f4130904b258e0d5c86982fb1ccd05963ce801b0e7e20ac40c8165079e0b3c1e983eb187608640b784a11dd20ac20b2c5630e7e006c4158819052e0e9c0b2854d0a96099c1e8801107d6086418a82b1219205bc37e8c3b1c16443c70f41658e7e006c41580b502ca1f143e491810daa55f433981ed1c61059639f882b003620640d980b529560c343d6809d258609840ab8d9b25a2412a0abc6730cda4ad40b28156836702842a3879302574bdc3e2401b816a1cfc2fe801b0a8e04ac41586230c2e284c313862904420aa42a982f90f2606cc2c887c502de1284227826705960b24158834f04ca18d47958daf127e242c87385e70fee1d821a7c2210aa602842c98ea7092a13b4963849b0b5607248df8367004a0d3c10c42f9816a006c095817f052e1a042ca86170bfa284c311822109aa0be431a826510560d6c3fb83eb04ce18ec2a982a910020a9431782b109361bcc0e480490abe1ee427d84ff1c0e12ba317c2670442146415284470dd615b4795893f06462f7436486cb08e21e422cac4d50256131631882f88257006c2a3873f080e06cc26a812b0c8a19243de41b381421e4c37e87c31ac20c32095c269080e006c050809f016a0a5c152873f02fe135409581b30c26494c3de8fdb0b2a11b4a8d86e70dc6459413787b107de26241a9821883670a5c05a801b080e05fc26a812b0cc206cc133868104d21d1c3a4851901420a9411085e5128631a44c4876d0aa6235c26282650a761dfc3ef81c88a7708344098cb8898b18d4a0a41b3852e05fc34084d504d21d1c3a484070036151c28c80b5054a1cfc1ee822108f217941ef85fd08f208843858519014206cc2a988d70c5e0c343e1853b099a1314028845d0c9f0dd4a44462f84d236dc10c8d4706320c5c40e881f13aa18ec1f78997008e015426d873882571a0413487470e92151c28c809f054a1cfc095822108f217944c4862f04ca1c8c133870b07be06cca55462f813e151c095847906b6099c31783de86b7027c4b7812906b518be28c82a504d21d243a382210bca17f48c9916507c20fbc431819312860a9424f91e50392039487b82188bcb274c3f0449f8aa61a044a1898911ae1dfc2b6820d106a127c65c412b8c261ef47a585ad0371006e39f801b0cae1954095862324a6101c288857f8c621eaa288c6fd17623dea095c01b0caa195c318873f0256164c325851114260c2c3e2877b05f1144605a8297080e1f9c741817e82570a5c00d86310afe179411082650aa2195432b85fd054a1cfc2eb81c30bd6284c09582a902de12843a185110fee0fac1f3832306421d644a688250ef61e143c187bf00aa1c1483582668bd70a5c110817304d1179600d86550cae18c42bf829702fe1a0411082650c621cfc2eb84d5263a1efc3738c2704ce1c2c17c84068b071ddc54041b380f201d4317401b8b0606cc00d812b04d2099411085fd052e05cc29b85e5192a1faa2f2c29704d205cc2a889cd07be0fac23c871d09aa509437e948d043115fe6e587ea82e71544152863502e60f0c2a0c19303c332fc4ed41738c6a27ec40487a9139904ae346822104ca15442fe8297054a200430b8a130c521fdc15483eb0c6a0f9c095821907520c540f0851105b21c944af88ff072904ae11082650aa20a5c11d867513fe1354327401b8b0608840d982650aa217f414b82a5080e05bc25086170e861d1431a85110fee0fac1f3831506460c8441287210f0a1e0c2f5895b12be250c47f81730732006c09541738aa20eb461488570b6e219c43a857302e6039a288c8d712b6179c38f82f98f1620920d9c583016a1cfc0d9840705da135441584a105f20a5498e865f0e750be696b82210c2e154c41585fd002e0d6c17c844f1bbd0be60bf816f04ce) (ReplayFast.packedGroup 6 0x7fc290d21b27b219ba28bc03d0fee02a4288cb4b0c6a4f5a265c4cb24d200f47a08db3140e03fc3ff450b93a22c6a265d2e71d5a16b4709857d09961fdcacb842f08ca142c9538e4d24b9132e2d68ead01fe4ab411d8300884f03f426542d19c06036441587f7007a0fac1f380a900221a442d687ec815320ac6d980a90ed6281c3b480ff084e0b441a644ef84ca0fac45d803c8997116c69544c583ae24aa25ac09f1bd5056e38d801b054a1cc40ad8732861709dc91183ea85db00d4415849f26d618c488140b58442154c38d816f006a20ac00d80b502fe13547458631220608846a18266816b52fc158844f04ce088438d816f00360bb201ac71b003617f430b86230442154c01a817f098a05bc05a87050562099c22782ed9a820df205ac71b098a12d401a817f016a132c15840b5898a12d43fb83eb006a05fc509876b0c46185c41587c90f7e1dec3c980b50616164c17640b5816a0992265ca130ed6188c2fe86550a9a151c06782ed04c913163fb83eb006a05fc30b86230442154c509876b0bfa20ac1528c3b1c16087c11d85110962086432a865f0b460c5413283e7075218d419988e3111512d601a817f14261dac311882b096a30ec37e8e0b046e14442588e60896b1fdc1f5827707ee031401a817f0c2e188c110855314261dac415871b003605bc25088cd12f20ac41be82670e0a153428787bf04ca1dec427428b89360fa40d240358c2e20ac3be828b0a9a00d43fb83eb018a3a2c318863504ca16d414a8f49037100d6509877d0d02185c31182210aa60aa438d801b11ae23ec4ca94c70fee1c6c00d873109b600d2145c77d0d02185c31182210aa6284c154871b003612d446b88fb132a1cc4a6384db0fee00d61f583e71d160a2c31d8034897b1bac76144b594261dac3fb82670efa185c31182210aa6284c2fe871b00360fac0628e8b062a18c431a821904ca0f4c96b8d4302de08ec35a89f70699127e133816f0dd61df438d801b0d0245748968265086e4d5422743d1a7f20e5c588428990822592067c01b052e099c0b78221089e4ac41be403587d60a5c00d873305121cc4152803509b2033c1d6909700a90f3e3008d1706d10e36145839c869f18046e3434b80fa135219cc5c90af9082e2dc820a83c716e42c981e2853718c431a82650b72078e0f18d2684e7460436d420b8b26559a088c1112559078e2dc9384831f184c837401b8036036205ac6351d1501b678191ba8073180c0ba85c70ad900569488014803702d400d803900da063c2bf81e503c608820f2d2d707ba16b48af82951fde168c92284990a8e19ba0f1c297016a006c01c817f00da1cfc075818f0afe13540f18624811b023434085250a4209bc65c873905c2082c1d783e704aa09cc20a41e3a5ae072413487470e920a940f181e5221217920f2c55325ae072434082a51286262446b81e5052a168c29d8017091213ba0f2c601054a16d424f826683c709a43a38749054a0b5c741863b0c7217944318943032603848f241df8c8619242c9864b07ba16b48af857d1fde341c3fe93cd04b61b8c99d82390535063e01c84d51b6e09941f5816393f60f7a095c54d0e161a6a075c7f707d6135401e83e702c620ac01e829702fe1a0440c87f709aa131407582210aa60fac1d392d70392063c09586730a96004410c83151e4d04ae415866b256a027498e812a831f4b5c14a92b50ce103ae41587f707d60f9c1ee81630b5a03ac96b8fef0671058e427826482af19240b9406d8e7e006c01c840700da055c2a384d5105620641d387f7007a0fac1f3834f104a154c2ac8631044209942d6866c82af151c050882b103200441e98073061a058ca0985170f8901b639f801b080e20ac40c803900da1e8c0ab801107a6152ca07415782de00e40bf873f080e20ac00d881900da02d43d1818504ce1bac26a82970d0208640ab87f702e60fac01e885904c906162a6812a82af00e4203873f003620ac0c2881880db00e405a84070e7e006c4158819013a01b40ab8185889e20ac0b7817f0562058c03983d100220fac87a821882af027441588190a9a4b0c0c287c505fa055a0c2c82b0a9a4b0c04e881905de055e0ab803d0bae16d41b9867702524ad2036c0b5080e05bc01c817f00361cfc01e81730bae01b407b86eb04cd05ce41588190b5a3ab42be81bb01d6341c2e6854d096a5302075cead037616b441585a726ee132c872406d880e00f401c84d5052e05fc34082650bae156431a80f701d500e60368407079e00e437e82c900f21cfc05a84af013a008c0ef801b02e6027c37e8e0b0bf610bc14a84970a9a07943e1417380da101c1e78039046e1bf4a4680750e7e02d4257809d013e09a400d8e0b1c8a061411081730b260d2c32341738e7e02d400d806d080e1bf41e784af007201d4a46823704d2077c04e8023013e382c72281850432087c14b817307d61b8c1f38be109f2237c0b88c07206d061604f87ef00860614a6480d309f212f437183e906d9061632381e71a52063c3714039879e1cfc05a806d080e1bf4257809d0046077c00d84b71c1606147fd807b03ca07e463a8038830b1cfc05a806d080e1bf41e784af013e09a40ef809d004612dc7058e4500360a5c0f28c7502e61b8c32384f9030a5734013417384420f7c2018601074a05cc0f381e30b56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc9e988210c6a2ccc5a28afd16922c4456785532861026e3f981370fee026c12b83e502b1114632192d687cb16d438083e4887b1f5c40e89bd138618e431d89af13160c5c41a8d971ca910e64de88211b6e335447c89e48853190c2d14397872e10a43cc8592886312343724429872e33348634397891a412c1cb441b8b6a1b9c0b083e5891a3b6a1eac3390ea10f4e0fb80b0814b106c052841687a33a4c624919e879b13fc2808dae84ab083412a42578fe6026c3fb839304ad0e5e2c98b8c87272c6c6db93a31636372c3188b8c84af03641cb8b4b01262cf43fb880116de2d849f887450e8612945b78b610cf62c6c50e855110422e0c31f863d06420c8c6db839304ad0e5e3fb8093143a2dbc59e8b6116964cbc58d93f1094a19ec3ea8821170626f431f863d06420c8c665869d1b6e0e4e22087851a2907864248a7d0c6a0782044c441063205942db88650112467a1bbc40107d21e5c24a87f118390d5e6658c43121e4eb45ed43438c06067c6a643398aa63dc217cc63f022e302a04dc7f30135061640e8c770a4a48fa04dcb6f0fee026c9f8853b103e2cb406c87350f0a1e0c3be858901b2024c59e8b1b143a1a3440087d5137a270c4e388f91a4620cc56c803d2326276c8a2886510ce226c49c89991852150c5f78415082e4174183819703ee1d4c1cc83970c061cb41c9409b93221fdc04980d9143a2cb458d8b3d16c2026c223867b137a332c0c28da71b6e1d143c2803d0aa6276c9f0884884af2cf450e80d90a224cbc1bb93e114f9072e21c8164836b10e426d846f113106162fa8b3c82e70f9c1d4831519b20c0c61087c282cb0c5c0e5415782ee0f920a7c2251859040609d82c681ef002c2148a4c8153023c77c40938126188c0a7882b01523ab42d6829502ca040407b92450ec61f9c0ab867082cb3ab431194bf036a139c0b980fb140d03de0548093029e03dc080c5ad0c4615f475687f710562e0424d80fb085e126450382f91b6503de31180a90b5a15f40a78093052a3ab43fb882b0fe60d5c922842f0cee19c42a38631095233aa054c14f0fee1fcc0498101007a03dc05487631b66059416840f7807a1714415862301ee153433b81fd03f6281c2eb8db3014214f40c240a98fee00f412b8101007a188c2e2857d086e02a2080c14f0fee1fcc04981b502021d8c6d98165007a0b466758635162251e45a341b59056188c2e081b484af099445d83ea82031fdc2778101086e00f4054c0a90fb226ec4de88f90fee1fcc13d82d110424d249d593b50dea19ec97e822b159e579412b42d18c6a2c447d083a907ce50942f183d084f72b9c31a93c0820302a43fb86230b0a040406a803d0fb226ec4c289bd19aa15642ca8ba70c6a46ec48f9349275641ac65f93c100de00020a7c093026e053c09486230b5a15f45c0842f052a126c00b8ead01e2096c9b3840104f5053e09b8ead012616b414a92450c4615f43fb814f27b2535c2d1427ba7b216920a7c093026e3ab42d68295248a1fdc31185210af904069fc8ae716220ea445140938c4602a408085c50126053c41587f701ee153433b81fd03f6281c6d9833907ae394c16282cf08a23734a0987c501e2436c10e414f8fe604dc13d8092826f1fdc29d409382021714311814f0fe61fdc01e93d3026e09dc14b8ba704ca41f479f80fb140e36cc38984a1012504de0a781010c460f3483e80fb140e36cc3fb80a906860e9c06a85c527a61fcc72882d1026e30ec3738bbd0d790b4605487f70c4641f407d8a071b66399c79f846505a210bc5758adf15c62b8445e86f502121f5c5ca9028879b053c3fb93d3020202a401e85c50c461b7c2c082d18fee02a4728882b01aa03ec5038db3074e394c5de86e704361f020a7c0d90fe6040431187f727a602a42bf8f3f20fa035416884610b8a299c9a086310076153c0a785a485a339444c882d08203188c08085c1079a20ac0dac54d225e19dc0da8580879b04042bf87f304f50b465788dff177909ee3fb93d328364d349a0410185a21fcc3fb8101079a09ec01e41019056188c0548ead0b5a1a441e98763103206ec218912f137e30ec2a3810087a716b4311857d10560d5c2179596879b4f4c0548e510fb226f44dd8cd517264fb44108ca7007a2e9c2c8863b15ce2bf45a48b11115235dc6ca8f4707522194085843d10710b463f9803d1e8202a475687f727a616b49a0941b007618c46bc427b84ee07241f5827b04c907b619188a48153380c05483d507a6173428b80a9002218ac1e983cd074e0b4428987f3105600f43b4854b0d2216b43ec89bb138e20cc0f6898507ce2c4474d863513f611b4675877b2096503a0f6c415082e0c0c0f887c90f8a19cc29e85d7263a07b40f58db08b2b2ad445d8aae8b232e9c55a447388e618cc74c457f9e8200f228bc0a9079a4f4c00883a705a2145c289882b0ed2152c3ec89c7106610541818c150f89145e1ea83d30b99144e05480110c56144c75685ad0afa2044019451381520f3429d40a98fe602a2265c4cb17d10a4e60b86a4815302a414980fd21710a4e05490b901fe02a428b851300f616bc3118119046a1fdc2bf829509ce005c12d82928aff384c05486230fd24f2229dc5110079142e3e785ec8153188c05444cb9726142a054c5170fee132c23580a91d5a16b407f82950afa) (ReplayFast.packedGroup 6 0x73e33d8ee883732f7c4d840198fe600620dbc3150752437c6b541779b4e30dc7c58a29109104ae18c85b7275a1a82068c22b0aa619ec3ed8419137a0c5c18c8ccb188630dc35080c10b6d029e2dc81768033026c41580a70ec600f400180d10fee024c0db801905a204ac3ec86e7138e20cc675863103720f9c6db877b246a50ec3e041b9962e1bbc586854d111216d496b931d037104ae16885530faa26f44e189c71886335447c898b10663034675812b07ce36dc91a820f062a3bc481b91610bba0a7a095c35116322c5c570938122ca20d41f08245087a0dcc094800e803306dc04d8003014e03443fb8763105600f409581cf0dce154c3ea89bd1386271c6218c91131620cc6068ceb23260b44318863925ae00641f38db7041e50348a283390efa365c55e8867009230a49608aa486732d9c55d87850092219c2af830ba582215200cd19316322c5c9c08ac9161a2abc4d7826f1b2e424460280bd0031073e3b195c6836f026c00180a701a21fdc0498c5e81a31bf441587631c1600f404987f70cea30ec10f80d10aa610dc25787d9137a310c2b685fd1032119416783d7096e06dc3bd8db713f613b458840d1961e2b941f383150752336418187c10ef64dc2053c7f7007a029c001809318be0b4493c80d082ef43dc1ba871481a3154c97f83510faa2e0c4de89c71996310c419840f19d6464c318863925ae05dc5af93b516322d9c55e80b3039e0c841918d9701a2180ca57417782ee1df4422830b08da3ad2185c7d52326270c4c58d23137a332c2a98b830efa20d46cb91651b6e08344ed93ab26922abc72a893901660d620bbc7d5137a332c2078b5d277e11bc58b40cd986e2122060c5530c064a92053c0030136024c3fb803d01820334a5f81770aa616ec3ee89bd138626ec47c8d23014e2d7c58a8aeb275636dc1d483151de20b663958394814f33542a9830b1b6e029c33d8785284a0b62185d53d163105de5028b3b166e2c3c5728b210cf60f9c37a87d726e226f43c1878519aa23e47788d6b206e089444040cd8006026c06094bf007a1fdc04980bf0b761f6c4e18d23137a310c2c486b92326033418593b527560f9c1f7934906722b2455789db02ed0c2e2dd87db2326271466093751386348c64889bd1996207c653830b07e61e1452e886512722fbc2378ad3164e2ae48a2854320b911be2a987db232626f4621833906cd0fce56b8abd01522cac024909e86cf1f6c4dd8955194e207c4e38833137a332c33d878514ba2e0c4328867064620e46148441082a4f8453182b710910c2e58c8b1515922c345578a5d1b4e05da066c5bb0fb6270c6918b3b161e2c8456693711566372c3bd87830f0a2404318846d0b561b946c183670199030604d8003007a1fdc0608b4527562e9a060c03d01261fdc176855306a20c2c9da83e707e20fbc5888ac90c6a1bdc41884190182302c40e89bd1386030c236877b0f0629746658d231d962a6449c8da726920d6622380708617024c3fb803d05da2e9c2a98a0916923e845678b1102b21bdc4de89c31376332c486890f10d225546d383231b6e464c653878514ba2194424883902ea180c26d850a85db2c3c45d8b32834b126c0d242d9999616ec2a98aeb15de3f645628ae31b4e276c48784470e0621c449c93e1017a01c40734177888e24e403840038fe6000c13b837f0126088404d829702ee1fdc1f580c5007a154c16c817f0cb60ac216cc093044220ac3b18035007a154c40c83a70fee0fac1528c3b0cea087c10c8e3b11be301c485942502ae39e41ca86890d0e05e4143872f07e618e451e417780060a5c13b80930442026c250817702fe13543fb83eb018a0b64132803d0aa60bb216cc0c507d600d413b882b0aa24ef4185849f039218c42a6901a82ef000c250829706fe024c110809b0fee03140bb8265007a128414b82210aa623344bc816f0036143c133837d056105de06285510fa2236447f88dd007a154406283eb054a18d418582d90f061e143ba82870e5a1e9c2f7860302ee2982001c7f3000509465c9810b278e329c8c98d971b220d6443282510d8e1b0c35f85d306a9042e5c991930155000e00187f727a6042caf641378de22b1a085c137000600f43fb85890126042c3ec420f8ef62224a3a410ba7a626f44dd846f17261f348c993c7194e36441ac919727021b4c004820f10ca51840858687107111be9e989bd14164f1c2a994472701000e3fb93d3026e026c0018c3b0cea087c72887d9137a26ec66a838d15be35ac57b438d97264f1c5178358800700f4049838d1ca2000c28f8b0115f62c1457c867b2b01000e3ec93c70ef63f4c001438d807a024c287838d16022bec5828af715f2154c33d86f51b3235fc38188210faa087c2ee80d5137a0d3466588f9074e355c5f693c6871b1f64001c6b9137a26ec4e388f9172620cc9e38a67194e464c3bd838d0f9a326c6c891970dce000c536867b0e562cdc58a8b27228a1dd21c6c38d0aa6243c18d8b19161a2c544fe8785088e1bd48a28d9910ce4f847cb8854871b23e459d8b0f0f0a0c6c432890f0ba6178c1c644659cce38221f2d23b15d504de3f981370fee4f4c3ec89bb17261fdc650803c826f026c09b87f70dfa00f49e987d913762e4c5d393c715fa445c8054257967619ec59b41598b622d1209bc093007a)) (q (ReplayFast.packedGroup 6 0x33546d38c371f3e0b44a5d42138006001c57a8aeb15ca1f644de89c31996310c6438d23005e1e348c88ae30dea4edc57184470dea2aac4fa85890d722b1419085bf00e211b428d893912761b9448d8245090631b42aa822927c22152017c00315ea05b4017924115c604ce3218b8c808f000c00394bf008e04cc5028b3716822c843ec86f5041326f41948231135a2cea099d4bf026616ec3ed89bd0ff6000c1048b1504622d92104cccb041208c48b98ac9155e2c3490f80248413000c5618b3104862b72099c003297e04cc5b28ab902da038c8cd83cf07e504ce099816d04122af41098ab0841305b43ec8eb9137a27141e283c71996310c6438cc1006e0d1417b937503c301bc4244133800628945b98ac31662038c37a959102ee26f458f8c4306d20f7a023c003000e52fc2c486b915ea2bac5728aab15c61bd422387d5137a270c6658c431a464edc017878d158a0c842df807108da146c49c86e52096360c48d916f0906107c097402f80062bac57a816d1fb2355a003c02f000e05bc10c82210392099413b80470562000c18982690456212c044c60100f9011e189822104ca15440e4816f00360a5c2508047121e272440d8958800f00bc044800715662ccc57d81130fb226ec4c291bb00f9001e0018007005e04cc508820916c904ce003802f0112078400c87d9137a26ec6438b93130a0e1c893813305bb038c16e4133956a2ab493782f90266553a16ec7d9137a310c8f2807c83c3000c58580031586038c189800309162b72003c02f011227d45758ae515ce0b3456f87d905f226ec003807c8113000c16e8257011205b475c80190fb20f141e389bd190e0bdc304884903c2082655c8b4516021544089820883c301bc55e8ab52aa22ab2037c7d9137a335462180e300de28a42b8865107ad02260018b0b16ca54b4561840b06260aba017c003005e0a94134816f043208840e48265150a0fac04487fb0035022607183bf171e41b44e983170632250c4718d5b193a131c30585b6805f000c3ec89bd138a32cc6658c8719aa33049ba8089058e07840178b3715662d045669421077e27cc5c7841b0dee037cab683330e962c8418b885714a620e2017c08903c21f644de8c87188633541b88387058e1c6c4e28cc126ea32cc20d802f15a62ae45a28b8f1baa14741138cb088371e343828ecb220a4894243825f1366010c1b683e114c90dc6001837116c9078600187d9138a33049ba89bd190e26ec57a8aeb15ca2b9c4f98a2d24de210c5d3807c8113000c16e808916820efc21f40898fb226f4643841b00061f644de8c87084a27146609375138e20cc4dd898519aa310c5a78b732a5a2b0c20584e526f228b448780e3224a131c224808903c20fbc8cf442580062d9420dc16d171d0dc60018ac327624de4071863685bb000c3ec89c519824dd44dd89bd190e2bd45758aef15ca2b9c119c9f31ce228b4618402f800600bc2dd938b0faa27146609375137626144e18c91137a321c621823306e2449c03f8e1504562124515891f05ba218a12bcb37159a2cec12b8b410e8246221f9c3df16290f5e157838da4fa0c5c18c85b686b71bf422641778cf61f6c4de8ccb19aa4af40bb8ef0855f038c34c42339a3e08ac90f404784ca072408983130442038c2a8890f0fa22724119894d11d213141fb861d00de0cd4157804686b317042674247848e33da19cc2fb27a237f201bcb5f165600dc8bf4337962a2c3c6ab8b0c865b404c556432195562b1472d8ae2861f106c4c842d1835229f2166cae50aa22b9a15fc5531d55001e5728ae70c6a001a14fc4a516c22dbc56c867b0d3a2efc4184233a5521cca107c87b10ce046c21241f9988603046068038839f1a0c3d0890e836b151419b868f0465056e6fd869e81d721fc08d40cd8f1a490a05fc6a70446366205ac3ff1931026e3ec838d1375024e66a8c431bb6038c6b14039999600e461b8c430cf64af4514890f063216dc2b8832d25f901ce2ab85551386262c4de8ccb1092028c48d8a2917b61a9a01ec67b0e8a08a434f40399b4e033201ac02d005200ac8fb89f4803314544fa4011993e2822001c7f300320a5c04d80350036024c11082a5000620ac3fb83eb002205fc26a803d1d1618c431a82652206099c01c816f0ec603aa01cc5530d021bac25e84471a861a741918603061e25e2008c0190fee0fac04d8297006a024c1108003105600f42a98011064e1194039803902de1d8c61d8e0b06b6206416784ed03f20f5a039c019012608842a983e7013600d4001882b04ca18d401c816f0ec630ec40c82cf184212da01cc1cf056100463fb803d00320fac14b801b0126088415280030136086433a816f05620044a5f80bf016a099c22181c90c0617fc37c837d1302260c1c8807112762154614828704520c1c15f40118032026c0018219056219d40b784a1012608843fb803d0aa60fac14b803500360a9441582650c6a056c40c801100e61b9c382826708863b0c1be8d1300720c84191897913020c3c4c281b50f061e148dd858300024faa0adc635056219d40b784a1012608842a983e7052e006c4158a07102a0654ae081c902b6249c4a68e9b1b8220942368a5d0ef624e476586db04ce110c06786e70bfe01c20adc2b10aa6332c4c9890f06fa0c84191826702b61534382877b0599) (ReplayFast.packedGroup 6 0xc33c86e9144a162409d87d7137a270c4dd8ccb257a262c5c982ad009e243c2a985571462190c84a8b0b26e6083a027c0030cf20ab42e78313009e2c2c09491930cc501be012800700de49e401b4093937a011e95e8046806f1f5c4de8ccb257a103c01b8ad50cf2011a037c003000e2db433c86e9169e102c012897b137a270c4dd8ccb121e262c4c2847d1456013e0018679144a2b749d881b8807300940038039012649e424e806f000628945618b6d1616038c374867912f60c4c4de89c5055e3da46658c4319aa4af49008cc10aaa3844514822b045a20e4428804f0342215c4cd90a50ae9024e049806f0dd22aec07187d9137a310c11891e507be2c5a049c0031586000c5b6897b1386262c33c86e906a216d42c4849d055a024c38d82dd000625ec4e1898b0dd226f495e8cd51886332c33c80e3144a0abc0598571063211040b288a5133a22b448e958319de20f412a91891b7e0af43a8409380062db44bd89c3131626f43748a7b16e611b40fc8428807300e403786e915762d1c3ec8551137a310c6438093193a449c1c6406f8faa26f4665840f0faa26f4643912718864e2c95e80470f961f3433c807f231e078455d40478faa26f4643912719964e2c8d8884914522e0c18c85b727fe30b201cc003144a2b0c2058b6d169e1ba433c897b055e26f44e189bb1886262c4c2937908fa370422081651b2e2192012c003000e2bd44fa8aeb07ca2bb401280390faa011c4de806f15da2b8c1f2945d0faa270c4c58bfb15d636640018af515c61f544e1898b2412111ca8b874b0576000c5558af515c61f544e28cc11386348c4de8c43088e27d45628321044616fc038877f1272190c43191a7094500e6575800707ca2bb40128039000e011c00383e50fae26ec5c98adf15da2b1471683308073000c2da8aed07ca517457589f515ea00e409486630c021f5c1d089bd13861d34643898b055a464c4a08c58811303443ea4039808e0b7401c404780062bac5768af507ca1f544e1898b241226f47d78c8728ba27d40b6923505ee170c403881f103a211430582b9146900e60018aab28ba2bd41f28b830faa270c4c58aed055a27146608aeb137a3ebc665849d0b1227d4562927d1f8a212462c891b234e02fc01c80470eae481c2db40478112252a01cc00307ca517457a87d51386262c57682ad137a332c575816d246a1a74ac18844804b000c57a89f515ce0b343ea8fdf137a270c4dd8c43190e262c4c29071145631643a693cb0b85001e0128221043205bc00380390f8e113c023827706260ac400187c704ce08640b7826904260b4416ec55300f90b4637c82d10456280c17c867f0cfa0b7217cd0c51ec1084e001816f043209a414b837b2191011e00182670b7209a415281290562198c37c860118cd00e60128221043205bc01c804704250b762a2874b1f3a01fa168c22b0e9a0f1472342138562000c13386f904d20a940448c66808f000c01c802504ca08840b7826900fa011c30083108073009425082970036088410c816f04ca0ac401c894d000608ac2a8826914562ee45c789d3139a25f4471912b123e1a8c916844100a900e6001933104d10096001802516822b9401c87d9137a08c44d640378dee08ac41889bd1996321c66a92bd224e0e1c8eb922d109216dc3834025806e009400382130f8e16ec3ed89bd05a208c41218037000e084c3e380250b761f6c4de82d10462335466587c70ff62c348b989b72b1d0b460018cd51886332c5b28b3128aa4af40018add2762428c7ba8bdb1f66294c8988501057a1512123c7d913762614515826c80df04ec0374213842600dc123802484af328c57e424780fa08a63008d5e8427000c5a7840b004a00dc0018b65144a1c6c27e8add27621f6c4de89bb1996310c66a8985008e2cc45018bdb1f52039476483cd057a2a42023c78d00fa0964765403780062bd44fa8025000e04ec1148036805f2c5419583de804b0094017804682ef1f6400c80d1865626f2023c00316e6000c5b28a2509fa2b740bb80d111a500be0b6858e804b00dc4de8ccb190e00bc57382cd004900de5758831158900960018af515de2bac4fa89bd1376321c4c28a2d145627cc6184007800e00dc11081c9008e000c8c88267043205bc13487fb05620fac0128315076a1f2c6eb4047800600dc0e482210036084c13b8219000e09a42508313048e038c02342478e0a12342da854d08523aec2a986010ff1084e01b81c90442001ca5f821901c6000c1348047879e0f7c23a40378006001c0238213006e281459b8ab316822bec189803923222c843ec86f5137a332c6438cd5224e3a7c566942123ae55b46368a53048d00e60018256806f000c1098047006e00e45b28ab9299e404c1da82438ff62c5201cc007006e4644109803905ba27b45589591045326f4037c32b00f900e6001919115862cc40719591137a310c1b4807c806f000c1098047006e28445b28b5f15722c040b680e30fb2466c75c9423137a26ec1e283c7190e33544c98b9305ee0d14a4093731152216c4248a5d118e207434984f2806f084c0238007045205b400c87d91d7226f41e283c71996310c64382f7248218243218849171a01bc01b8ab10dea00e2114c003144a2c2c5b9952d15860c4c07182af0aa6190c5c68b310dea56444de8ccb1886))) (q (q (ReplayFast.packedGroup 6 0x2ad201bc679009600e401b42f9990e449c5678e711a8e316443191f10a4d085666a8c87199608ac10a42eb95aa0d846a3424d81da093419842dd822a2124168c3c3199109360cc803528ba49e457687d71386262c1569209158a26f46658fc5138e20cc4fa80ed0e360e144db875f07ce232c09f8bcc81db066401a80070ac603b40b692ff24f254e48c489bd13e20ca456b40ed82da00d493c8aed15de2b1491a87d707ea207407689bd049a09246658c87132649c44e088071796207c1c484f08333000c01a8b6d0cf24ec456e8af524f2001c2b195390be626f44e18ccb19aa262c0cc80030e362db456e93b1202e13fc57a88c90006289416883b1152106660018b6d1996405c27f8679055a29fc512935f14f62dcc40e881f212251040eb83ab033229d216bc315185d0b461d98f76836f000c58f93bb036d0abe5c983f718f22082144c03b091a4afa13dc9bd04620fca12bd3d304871f6400c8cb314c904f6309866f03b613e403e85331c8a15f2081c00329c629ba032c003144a2c7c9dd8315075236dc6e58ca702fa4ff4465841705be31bc467830900c201948b0900f055500d601a8103027a06842c7413d8006040c1ef813c844b084c02782568427328c57c41e19696074e4c285590c6a27ec48f8a2b197e02a20b9c9bb0ab218d470e8a54806b000c081803516ca05cc99c8eb881d3018411383071e620cec20e831903ee21cc07441b5930a15640da84c5174d05ce0018b6116ca284435c873f02da1c6c0e986e70b7646445a285590c6a15340b981e10a0213d486c8d4682e72b4c11381730485078631a855919621d3c2478607133227344fd89a3200a29520e9c00316ca05b4031ca33048500d608180350b1e018a0cdd19303c1018e0018035020617cca9687fb027900d6081806302da00d437b87d9137a08c410440358e961d343eb89bd138e32cc6658c8719aa24341188833091e00d442d88551092235444e888d077e29948c98ca307c20fbc43385190c722074291819b158e2a4c0fb813b22220b1c0bd80150bde1564567419b845636fc199819b0f9e17ba031c0030206001c2b18a2509fa2b749d887d7027a26f41c28ccb19aa243403181d30331018e03184ff0a0213d435091f70f9619fc33e91d30bda224405d883883a7000c3a291348333000c3eb9193138e20cc4de890d19aa332c51281d3041e0ef47648dbf06661a8405e8199033e1f3c18b850b082e17a421183ef0c723452107c00323262894548884903c3297492689da83a7000c51281e103a508263fd8ac883f31c142a6835883c3069c0d4833a83a70a24308410382062b140e9800315ea2bac41889bd190e201c37b888f199627d40038563012601f47ec41d380062bd40d0c07d02d902ae1fb83ff0155040e0018af115d62b1441889bd190e332c37b810313ea2bd435c80072a6642b402089f3232600ec653813f0f8e082c57182d714da218c33d8b991091040e57581030dee2b12081c0030fae26f464389bb15d62bd40038103111e201c4db83df000606a457a89b713e62bc44fa86b90c0a464c42a884903422b8c0da8ae70b5a00ec14a801705ae276c0dcc7fb15dd06d60278a5d13f50686a5f8ae70ab218d448f827c8207000c57a8aeb0fae26ec003816d0e82040c03e414f8a9a1c14316410395e21ae48c9810315c6013c57385ad00760a5400b82d70ff629b41f38ae0820752fc3fd827a812706a434f90a5057224d2027c9850ab22e9c4fd8a2b23320bac0544007800e03640038b3d000e2d84027809281c7000c5bb404f800e038c252804e81c7000c0038b768127001c578404f8fb226f46218cd5190e449c0278ccb006a024a027c7cd009d024e04987d8809f1f2c33f867d00fe06d2012c0e302fd001e012800702fe05bc110804f01c71bb4158404f82fe05bc0278003043209a4071800304d219e4095821901ca0a941bd81030aae155442b8839257a08944c38333055a238c53c412b8c121752081c679121e233446b898712f2273453282ad2362210a072c3c70c1603948b6404f800608640b78269009e038e3a683c5045a2a5a027c00302de05fc33c826904321f3c0278987055a0c6418b82a501c6110422485b70a8a29e4305941c81c7000c10c831507d61fec08140df878e182c072911a81a309bc41a916505ce28e2027cccb1886321c95e890f224e0e1c0954025800e009459b8003140a2b945a08b390dd2013a025c6e90faa270c4c582ad137a321c89380370f9e01bc0258c5880df18fc41081d31ce9013e10487d48073156c2ae803880970f1c64581a7177900e60338849123221b4225814e806f1ba43ea89c3131626ec90482ad137a321c893898519aa2e0c8928a2b06260c6451c8c590b2e172c54c822b01bd00be30080af011100960018025006e2d94508803902761f644de8231005d00e60018b65157200e43ec4047843e375201cc9bd04622c5462180e323ca0f7a01bc007004a00dcaa0804b00721f5433c9541137a332c20780468073285459484470faa00e44de87cb0cfe19f46658c43190e1c0c9db91270a89012e0019541144a2cc4a2a8b6d0cf200e63ea8d99137a270c1158225045a332c62183571a461f3c6558a2900c6214449c8a71241606a4809804a806f001c93b8007004a00e4037804f000e00da027c00316da) (ReplayFast.packedGroup 6 0x9942a88269046225341339199120a01f414b801b07ce36dc96692dd0f0a065a08bd18104d20fac118890511da0ed437e86b90d1a410413292a304ee0fdc8148e5d022e4f1c20d8ca705b602a20bec54d04d208c448285cf07ce372c96680658c62456a023c3df0486004c346804713ea0be45708065136e0f9c0be85630fb23ae44de89c7027e321c4198df1206a077e280893482fb0f9c57382f913ea2b9493787d91d7226f44dd89c7027e310c643883302fa40d4658417d930a0be40798ae713ea2b94166926f145a41c4515826d134a3db2032c2f915c2004c37e8589070e2aac3ec89bb138e2e4c41980650fce070c4db875f07ce105416f8c9880cb2b847288adf07ee465c26f404784861ae4009804703be0ca4126806306ae01941d48dcb1b6e39c418a8ca702fa4ff420b830518de2914536889b04ae0bac3ec89bd19aa47bc71d911108bd095e126813b01f607dc1e882b883bf011c1218013136e077c12b87d91d7226f44dd8cb30e7e321c66a8231130a37c46158b11161a2abc5328f7b1ce20fbc10f8e3306661aac3e7919910c5095e4db82570025077e0ef80fb9ff6184c2e2883f0b023dec8dc80fb1879095e97581df80fa015c4fe8b0f16220c5c58c40478486004c37e8133070e011c175806300ca09ec1d483150df6404c5de82b901aa184c8af40478486004c12b86fd070e190c09987e7052a04c42d685ab0fb2077c24989bd19aa08c45578047179d0e1e2dc8edb0246198a0efc1df18a9090e1ef8242862f49bc3ec8eb9137a26ec6598749190e28b44218a6481a30efc4de89c3138e321c66a898b10662e3c6a389571fbe365c7388501011e24d446a81a703460cd4549831706321bc40684037806e26f2121c243070e08640bf822107d610e61348231120a0ed418a82a501ca2a141f38db71196105c653878910450e1e1c38243056e0be415c806306ae1f641d48438856f26dc15b89f515ca2bb45708ae7059a0f9c3ec813f1d72271c41983f9206a091a15bc057136e2c5c4fe8b11161e49bc3ec80cb1fbe3ae44de89c71966182c53c82bb056e335441982031baa17446cb882288871bc40cc4095a06a02521c3c243070e190c17c82b900c60c541d49013045a4b5c1754387870e2b8403e91b4887f17f48ad41c787ce071c1fc8c98870f26dc121807d0fb226f44e18c8719aa077c11889cf13160e1c6158b1715922c646cb86f10b310f9658b90f91591090e12183df06970fac1a58db684870f7c00983dd0ac61a3412187d9137a271c64388f910660f944fa82f915c22b9c4db8df1100e39c41f38d490a0204fc155841487cb271c41989c31a4626f466a83e5087e1c6c22143e5852209ec126806306ae01941f283f91ce24ff43778fdf1ad609d427b4443937a33546158231162e00dc58842438c26004c32181e51ca24f4c1218aed158a2e5c56f424384860d0221fc9bd138608c44c58b17161a2c449c085f116310e064fa832b15c90a3e0c988490c0a2012145ce3d13963e0a116c3d7070108ae30085531b9e0caa0efc2b904622c3a012cc430c02356c1954015a2ca01f41904013804a077c3738035043205bc13482a5000e0dec11683eb0516005413282b104561be413385c107be18d43fd801b09422e3c4e989cd12fa238c48586a31b7e0a3c009428b854a09a413b837f06260a2c532801b0942235c5c78e251042321c2c682650b5a1c32012c035004a077a145c2a504d2441c12e41df806a0a94134816f04320dec11681de802b00ec14583e9058e005221ec7af0cdd08b618a823107ce2414410904d103e315c4658c6f05be08ac11691f0884b0e94823915e83bf0fac3fd801b15360ac2012c02502dd000e00181de8847000ca64441b8006119a205c0030cb1102600186e2880f000c2bb40cb8006032a064c00301910fd600184ac8547000c15143f3800631321f2c00326510f660018a7a807f000c01f43d78006538a1b4c00306d10f3e0019454879b000c20543c7800631aa1e2c0032a590ef600193248767000ca8843b1800654721d5c0030a110e3600184068713000ca77438180060e021b8c00326bd0d86001931286b3000c9a1434180060d021abc00327750cc600184fc8653000c51242c380060b0a190c00316e50c460018b0a84d3000c13442f980062bd2175c00315850ae60018b408523000c5b6427b80062cc2126c003169d085600183d88413000c5b2419980062b72031c003163d01863a68828806f321c6a38b8f0a0208c44868cd51376271c6598985106629947ef8e711b2e219c43189111266254c44d874f00c202c415d860d03ee55b420440358006066401b8b65006a018c98392ff16be05b493c81b78fae207444789bd0bb64cf2031c03524f2000c01b8b6500c62baa0ccc037006a2bac93c800316ca09ec3eb40ed80064eec8b281b6814b1ba43eb89c3131629fc4de8faf0cf2332c643804b138e20cc07691a707e204fc14880a481db1ba433c82ad14fe1f9404783c311aa4fd4645404b8e9a201c15c869e80731ba43eb89c3131626f401c83b9199100e6643909b0dd219e41568faf18b226949064037833203b412680352a7226f464392791996103c4e388331386262c118800705d600dc10485ad042900de7d78679055a29fc64391270ac60be411582150b8a38cc3f280370ee2)) (q (ReplayFast.packedGroup 6 0x1941098503048608b2109c00f00ca084c281804104870b1c06b422b89fe0f04658421380260f740078065008e0efc28182c701ae090c3008553191640cc12b40d78262100c1b6400f80ca011c06b800f13ea0be45768ae30dde1f5c4de8c871b2e084c57291f9228a0f0416e42138fae270c4c58aed0ff648d4577881d04de02563188094801f035c0238013001e28541488b2915aa0efc6dd86fb191632cc2fe860114ca2ce407d9400801f035c03280470026548c10987dd065209ec0cc822d137a270c4e38c431922262c4198d972326045444d800f05724514060884907760c1c113841d1fc207da007c25d0ff60dc4190881f07c2003a109d52304261f5c4de89c3138a321c66a8d231982123c884828126ea08ac56680e916420fd41df8d9723262404302911110ce11c45284281aa461f5c4de8cd5190e32cc3fd83bf1a8e365c1fe85fd06a6299407d940a842704ec109822901d1084e2dc8111055209741df82130dde1f5c64589bd0c0a33541fe826d9b2e0b7212ec5b9022220fc6f78f4b025203ec3fd82ff0b26096e32a86572461084e5008af907da084c659825d0fae1afc40f4215964205e43778d2481af01941c2804700260f7406b89f505f22bb457286010aa62b1437890f91916223c4de83c10786310c4868d972212464c0cfc2dd10ce13fc27a8ca91959035e2da801307ba1c2c2a68065008e035c10282c700a213342448485002e0854116801307ba090c3008553033e40cc3eb82578de22aa2121ca05050108566ec8de0840b0a440c1c2291671035e2da801307ba1c2c0328047030628541488b3915aa18042a9894911ea2734581890b025225bc00b84010b4e0dcc7a4848505fa096c17786310cba17a43b9817101ad060e2da8065030608b47a486310ff60ef20c1c013008e04ec2da83dd00ca03a42a9819f0fae1bc44f886a9158e3d2431887fb0305067e3008e2281d3281456683bf0de243e464589bd138e181466a88331b2e464c07482dc82f328146518afa82af28240768b32804b285459c8025168d045e0da8957051d03b6621837923c903763fd8360812b11b47ed4065808e019404a8269054a08640bf83eb062a08c41da88ed120a10e46db83e718ae08843c48415174e3e5c08a8265119e16b41848295076d025603281c3008e03b404a832905f20a441ab831501ba09ec37787d7137a335447c86831ad60b5c1d983f9221208140bc8d1481bb025417c80ed07520c541ab82910652011c00983dd0572154c06e409581da011c009868d136e045c4fa8aed07ce055c57186ef0129055e1f380130a9a1c2c1ee8ae523f236dc4ec877b246a20cc3aa8b9f0829045e02b80ed80ca011c0318ae113fa055c1218117032e1f5c2d68cb3052a4f4c5324065808e004c0328269054a08640bf83eb062a08c41da8905042a10e41f38dcb232636dc1108ba71712315c96684151f2e135413280d5043e067c1818c6f10921d541c582d50c0a0a1486b40df844209a481581c880cb011c06f806505f20a4413d86ef00c61f5c4de8cd511f20fe488480ed2326159a032c0650bfa352c6f84243962e1bbc58642419fbe11ec12040df80260f74023824306520be4148806305720c542a983570752037606f8417082a110c2a983150fae2ef44de80dd1de21a0c34288a51489090e03285fd008e090c57689b70e52322a121c05702ad073e1968afa82af004c1ee80ca80cb011c0328157039e05f65768ae302fa2b9a0e7c1cf03e30a44126817d04f5073e02b8197962e2c44586817d950636f4669415780ca011c009868d02ae27d417c8aed15c22b8c37783e7012b1f5c80f89bd138e04fc3028c8710660254426415780ca011c0be83290522018c1ab827b062a1bbc3eb89bd11f20ec40ab910907f2372c2f18179039e21920bec065008e05f44db80470026457c06a80fb1ca24f4c19a916d11be23a46038a670bba176499a87d1162e27f42ef8af681f716b42be84611fde457c0f286490006341c27480fa82fb015c08bcb1713fa2c3c5868cd30dde08ac4de40fb8eaa1e3c39e829d27990196032801307ba011c15b80e5849a0d5c5d3406580260f742a680470b6a039417c8ae115ca26dc30083e71b96019461a40e58b6a011c00983dd0196015c07240cb80c62c3c30080ca81cb0c541ee870b0a9a0a441ab82b90752154c06f93fd082e0c0c0f8866f0c623a0c19087550f1e197206fc9071966235c3eb86bb1b6d011e1ef8243008e09a410c83eb01be072407280fb0026045c04f8315054a1bf41f38db718ae1dec10f89770db503ee134821907d608c447682a501f616b4542822081f70a543318d3f04ed037e02380130486086407281c304d20fac1188905062a1bf409d838701f60994110855101be0f9c8268dcb04ae36da08bc26907d608c448286fd0a9a045c29b847907ce41343bd83032ab1045e9758221026609a40be869703910396023826904320fac1188905076a0c5415280130486045c0cb8613044211e407283e7119641346e58a8504af4b34637920e832f090c8c0804704d2086411888ed00261bf40cb81c904ae09dc912801704d2086411888ed00261bf42a38d190c8a099481f82770dba1c4436d825f09f212440c48d61047a27fa0cbc0470486086400986fd02760e1c07d819684af335c72e41978442) (ReplayFast.packedGroup 6 0xd400392eb077e1f5c6458cb30bfa29941f085ad22be0694019857c80830f7c023403784522cf2003c00f01b2010400780e3006e015c003800f16d2287459e8b4b077e3f7c3ec926f1abe3ae44de89c71966182c66a883314f239c46cb82030576218c6ea920e800f1f6400783bf006e2cf450e8b69000e1a341a889bd1386271c6438cd5132608c44c58833128225246a38b8f1636365c46584510c122afc7178dd50d56207415d88ab1182218c0468cb0806f003c071800f15e2158c04280350d1a003c5b48a1d1696454401b877d103a18d40684085806a003c16185ad0182021498681cd0fae4ab44de8079190e14b426b912e8083015c02080198fb20064659800f26fe2992042d083010a06f44f38dc30bed030601a800f0182032c07140c19e9637bc29c87fd1a0e008406040cb806a003c84185fd1a5e1b9c8ef8c8a8183003c0df8f3a808f003c02340b187f6483203bc48d0e0231d438485aa80eb18fc7aa4057801e2bc2023c0571635010600780e280472d9c50c8b49160a2caca42815515ad003e0078023008e0104132804386fe2e9a020c00f0082008c023806d0026010c30080b11abe42b45d3406d849a0f5c5d34043827605dc009cb331c1e2bea007c0410046003c023801300ea0e1403b80b1058e014406082bf008601b4134821904ce0ac41108e710092252430095650abe273418c876e80db1f645d389bb07c2261403640c18dfa1de42a680870a5e100c82f40b1857e09941268ae7156a2ccc300903280ef003c0208023008e04ec021c013008609a410c822104ca25244fd89d30ef631a412c955680871ae400987d9137a26ec4c2804300cb09344fd8e8f1d35010e1c08cd5190e0efc0ab8b8f091e0ff431a854103a501060118013001e1ae402392eb00860a340208065032a4bac37e87730fde0d6a020d2eb00a60102032c01900ca09a410c81c904ca257413b406580321f644de89bb1966321c5c99533020608944ab819b051d010603281fb008101967fd86fd2302171482981fd0ee627fc03d951b0592358441391b88087004c011800f0dfa019403a807708060b1c3bc836d1e76116402140778026003c011806500ea0dac37e87fb1ff6011c8c080170dba555c2a3825f0922358479d82a100f606cc0c380f50e7e034c0848365074a0e9c03b826904ca201c74a91ba80ef1f6475c89bb0bc2093203ac013001e011c145840880cb1bf497585c5107e1fbc7bd8695024212bc07881fb2595010604e92eb0dfa014c6d285c50dfa27fc03281eb0a55008e009800f008e008c05880c100ea0b1c06b80410196006413b837f00ee09a2065c013001e011c01180b1018201d4163864b0dfa34c406b8041171a02743ec89bd138a32cc660937501961dec36e8e7f179d032e40f83d701da05e203bc1c904420c4c54640758026003c02380230162030437e864b171a037c06587d9137a34c41638cd500ee01d439f8db905f20ae41758315293901de921877b278e04c41b740758fb226ec5c982c7048a397403a8e5101d2010203ac13104be0db49c8810700ee01d4231823d0d6d037e10c80df07d503a61e381ce8183192c04e86fd0f8e16e40fd812703c616a40408053042e059c9218105037a10f433840b180261bf468c9181002e532ca739041154e0bcc00986fd01621d942318f3a8163004c018c6fd09f61f0a011c6fd1a323fec2d6938500620274325820b0b4a07a40ee812d05160194011823724a60e2c03d840903761092032c6fd1ef60e6c3da40318dfa16b49c28d192302005c5e394e70516102401880650ee61d9c07a838a80cb1bf4a6f82f30dba57847bd87c3047a0b3c332842480631bf468c801705e6460441f865d0b65003e0238065001e09a410c837b0ff605fc1528269052e006c26a8681171e27544cb94c703221cc48c98e8322ca0b8c26d85db10ca059426140258d0226f46438993100a1cc42ed8e82801f011c009868d001e00c40f8817d01821f646af89bd0c0202c401240c1877e030450a8b4716521f646af8eb91376181c0e981b5032503062b1868d01630efc3ec8d5f1d7226f44e189c5138e32cc06086050c0e33546918cc110663fe48848d97022a0d4c4898939109200dc2a182bb01622c8c19d8143028103061df89bd138e321c66a8833091e351c5c783fd2326365c08a860511360f4c4244031801e011c009868d093a0f7401882f915da2b9457386010c6a49bc5d3894f18120fbc1f8824080630f7401883290522093415c8635174e3f7c203881d07de0fc423d86c110ca05948d2403187ba060c11483dd0d1a2ccc50287d913f61df401b400f808e084c0dc800f13ea0be45768ae315ca1bbc300914519160f04136400f8372011c10281b90426003c0e18065008e03a4194827b05721bbc2a991450fb226f46218cd5018244246cb811510ca21241dd803105d616e414a822c806300c40e58d4481d3548c3eb89bd190e252410a80e90202035a0dcc00f00ca16b414a822715da42b48b281b8844f003c2d682950026089c50a829128022c0c5328313173a32cc62b80d50fae087c2c086e70735089e00785ad052a004c10980470d1a548c11687d7137a32cc6438cd5091e0efc6a38b8f1b2e0ff42fe860506a6328c2c08cb1158e0354113833a8427011c00983dd042608145764213801e)))) (q (q (q (ReplayFast.packedGroup 6 0x2406080df0d1a1d546f180370fae02444e189f9140227c46488c808183030402e8af713fa4f4c00c80090eaa378c1f28ac9006e2c344dd8b970a7e0acc3e687cf063a0c7c1aa87892326301202ec0190012017458b83af01962ce43008d5c81970f7401b88bb203e2d1c2fe85ad052a03ea02ec01900ba032c06fc0850fb103464b78ce48197017c02e80190012030404287d707ba548a042c3e7137a271c0428c871066213464a910922ca02c41fc90350a0252ba060c01913fa4e0458c83e51592270c01286f113161d243a3878105b9017600c80090d1a1c6c02e805f0fb2012e1f383af137a271c0428c87106647e44268c95140a012a02fc01913fa2c3c1f28ac90c02154c4de8cb30de2322c4478c4307820f0c88491931b2e0b7442e842109fe224c234817a80bb00243aa871b00321a346f195230fae26f44e18c871a4644248c98d9710be268406080bf109a017402f874e8183001c3aa8de3032e2b24586879f155e012427b846d0b5a0a542d1927301f61e3c2c9825b255902d65c993c722ca1afc9c08e5d1609006600c8b17277e0ebc50a807d16ce1f6475c89c7010a20cc0c9881f1196297200cc0cb01a200643eb89bd1886004403e87d71386262c4de8993190e310c00c80090d1a030405a8ceb1fbe1df4340883522ca18fc9b88e7b05ce217c1a29071126e166426e873081a3162403e80c101971bc403e8ac9281a36da060c0090d1a1f5c4e1898b19d602d4340883522ca0ab444b40b5a76a2c6450c80908033001c30992690012063c00c85630fb227146609375138e20cc4de8c8700121a3401b80b5162e4efc56a85f9109a02142ce81de816b1f644e28cc126ea270c69180b5017f0f9c04840b595922abc5868b111ce2365c0248477014b3f7c27b401180222812039cc47000d00dea918b290df62b5200cc5ad0c8600d43098fef0b02168c25a84988013002400c80631b6e039401b401980322d743ec93ab14222c544de89c7010a321c4198073271902463eb901f137a271c0428c87106601ce4269165009740d42808cb08033006450a8b17277e0ebc3ec8d491d72271c04280611066291420a40398fae407c03989bd010a321c84d884d174e1d2c49a4019801219e437487d7137a270c4e38ccb190e262c419840f0096482400c803900af2c449958b0f1282091a00cc6e90fae19e44e1898b241226f46658c870096103c4e38833003200e601c805700ea1f94042c3e7027d015e1d783e71196326200cc0070ac61ba43eb86791386262c1569209137a332c643804b081e271c41989c519823ebc0048b11003239c443287e5122e0f0c64585fd034e149c0d19269155e053460d827504e21a84a3d815c808f23ac81f4033800e170408c4009808e00cc2c4808500122d7458a8b01166e0ebc18d87d9137a194c0e34009808e02149e98033014a002450a8b03167201cc0b095410b6a153402b83af0b12190c04689cd120617e421f84168013011c04280a527a600cc2c486e90fae26f44e189bb1996262c5c9840f241200240398090814b4f4c58b89fd15ee1ba400c87d7170a14fc4de89c3027e262c8ec87e4811b0fdc18d8b9314b6465c653808c81232beca3e831b016902361ff8a74808f011c042c20905221ba433c80330572018c19487d7137a270c4dd8ccb13160fe415683571b6e0dc40429271088201f42a980b112aa0244487408584120a4437487d71b6e0dc48b283f9138e20cc4de8c43057240d403e811513320f52023c033008e2c540428b36808f00cc0238b17167202161d78d5d1d7218040d04073875e1f5c80f89bd138e04fc3048c871066426c6e58db71196388420a40478dd21f5c4de8ccb1f5e103c023800f0cf21ba43eb89c313160ab490489bd1996321c025840f138a33047d7835100661624587801905ba210c4a084511042326442b885b00e62abc0f981d517de243c0a380bf017a21aa023c03903421ba43eb89bd199619e4643804b1376223c40392710772167c22088490aca160a01bc07d06e100ce93c80370522018c104819900660c44a898e2c806706640318033006a001c17585ad052a0a4433c832924e61f5c4de89c31a46262c53f82ad0162219407181ff1b9636dc318877b06e2168c2d2875b08da1b341248561121e0c8c3f1841f025e011c480827a808f17342a482991e8900de02392790fae26f4665840f13762e4c4e1898b11f2321c2c493d314ce00dc0428009160617e41d785dd1cf100de00392790b5a162430992690afa10dc01b8b1715922c5457b8aaf241214fc0878c98808f00d493c87d7137a332c20789c71066321c04283af008e407a042d279137a332c20789c313162c5c5648b151f5e48247e282dc806b16b43098581006a15f202bc3af0dd22c0c18d87d9137a26ec6438dab02150026058803922122c049ed831b07ee3974004868304a5011e42683e7082a105c3038605206a2154522403780fa00da020c52905be29d201bc16d25fe1eec34e879a806b190c14a8429266e13e403e8e4509c60f8a019c00706723eda00ccb1713fa029458a400f864e001e00780d9001e2bc400780e30032003c0208037006a001c97580330082001c35c800f143a2d2c59687d91abe26f44dd8607190e045c0e94033806601040078036806700d400392eb001e1cd40078a1d0586) (ReplayFast.packedGroup 6 0x26f4643818d0bfa180459e80a913761c6c35c8b2d009e2d2a054c0070b5a4b9c8af80c90af9027603e871b00121ae4054809d0fb226f44dd8c870231027600c807d015216ec3eb89c71066271466089bd190e26ec38d80090d7203c480f80b10bfa1814060859526ea074c5a28acf07ce0ebc04e40f1961a013c58840a980fa00642dd87d7137a321c07880f3109a271c419871b00121ae464a80b10c02200c9b883e71b96105429482df015103ce5868b0f02be2c52078c00900fa1c6c00c86b901e24f4c2dd87d71376271c5c988330b5a4f1c5338ca7232618c405485a505d20b7c084835f078e1052078c019001202ae003878d0b5a00ec93982950eb612a42498145053a141c056409d994e27cc55240999642013c5994077800e43dc6fe825f19ca03bc9c84039863602aa00cc00900724bac04e80770fb226f4643818d01ea002401c809d0fb200644de8c87031a03c46e586310bfa1c040968099075613e204cc0070e7e0e24358845d08a608ec11c818900f501de0048039013a0064380848d299a410429e807704350066004803900fa4bac04e80188073027404c816d01e600e43ec89bd190e04149b14039800e027401c809901e6132c2528b610fae02fc4de83a71cbe332c3d988368133027404c80f30fb226f46438125031904b63ec89bd190e213407840f3801200e404e848d01e61f6204cc03927a6027403e9549001200e49e9809d091a16bc71a8bfd1db607ac37380990fae10c44dd8245172653b201cc09d025a00e4097816d0726129407a888e825f00e4096809d001212943eb89bd190e06341cb80f480730274252812f025a2c6c3ec89bd1886004404e8b6116964fc401c412f82660022096c12d0812002409683970e36027425287d713761ae40f0412d813a12943eb89bd190e06342fe807d02da17042be8437053d041e252888e81e726ec5c9800901e62c6a081c5c1051103ce6868b0681e32c6c04ec54d001203cc04e873f020e014416987d91d7226f41d3810301e2001c38287730a5e3862081c09d0e7e002408187d9137a321c4029191024b03d403e4107813a1cfc00481030f8e041c3ec89bd190e03d44024107800e15340798103001202743e385cf024a1cfc08387730ade07f407c86191d720e9c0e081d90311049639f93d30eaa04b407a8125100904b6003875b01f207f43aa873f080a002437f86190c8e191433b87b72712493c8f0409d80120484204809c81e3321c0b6884d01e1027600380090206027407982d300a204842a687050266041c67d80a10a5e2eb4533807b0a6e0624318957509f10276004812102061c143e3809d020e0286a468006813b001c2e780090f8e0484081854d0e0a041c67d8e0b1ef615bc03d8437047204b415f809d0bfa1f644de8c43190e15b440483af161d027600381fd01de19bc04e830d0f86460408f818102d20cf40e0409d814202742eb412d8dfe191c32291812ad2005a092c9d319662e9c0ac41218a9a1c143c686d11ede053c1798c408233074c07a9432822f001c929842700f5040e00480f30206102401941158a9a1c14714810f800e03f4a34929e8067001c2a687050b82184c939803324d215f42e6823505a604f422d8301235a191c16594a48207001c2a6870502061b441ed82cb05920c02081c0070b8249cc3ad40f3800e15340048705297e03a407980510fb226f46218c8702061414a468cfb0a5e021c160807b09d60274186810b057e03d4402873f1c161f0c21b877b0ada4dc2085c5370c8e10ca081c00901d21f644de8c87297e040c083c16d1d72041672f87d9137a310c00889bb190e21345878b1104662c52081c0e9297e1534382878d1ede489403e80f5100a1cfc368814f188103d630082ec81e7001c00487050b9e0dd4043877903f6547c09283e102d203bc2438c7081d3170407480f300a209e420480f4820317042a687050066097ca73957d0d9e19bc6948e7681eb17042a687050c2604f4019864729cd03ce003854d0e0a1704a0f9105010e097c01980972386494c3ad94690da103a600392eb0e0a03a2078c00716322b2458a86f7085503b63bd955681d303f41ba8779144d037e0ba8603075a485a042c13b0109006658d80191679032e4de8c4300220cac59e40c1a4d2001a05fc7d719124d8a05acd0f000d02462a989b4810b28740448b3c80bb42f415c40198c02408200ac00701fa3edc23582cf253d002600c80e3002a00641ab8063001201741a082b9174e09342a982910652066437890f9138e20cc884916501620fe46db832110c6219c3bd8d3b00be09ec8a28c29082e105418383431091017e003870b0a9a415428686b10f86114c11c830d05de04bc178405d802a0064031829100120d0400381990de222ec87c824d13861e7c69182eb221202c41fc8dcb0c620fcc1ee85a304f6012e2368900802b00641ab80150521006600c8b69003200243468b1b143a3b1c05f40198032002402e93d300962c5c58183af0636017c59c91f90e2e36dc4e68c0702161cac52b405f86360ebc50a83dd1652017c5b387d91aba3ae40798cb30c0a04e202fc71b02162b544dd8dba809701749e980190012024402f83af009602143eb80b5139a47e4505404b875e1a3438d804b21f22b1c566831b23f209444e6405f80be024602e93d30032)) (q (ReplayFast.packedGroup 6 0xfc6d780bd08821f8c43780af840e09fa04cc8310522365c433893311860d444e388331386262c4de899300120e1430787fb0352068c1908371083a42445e9800c8113001c00c8209033220c44dd8985137a332c198800901fa022402985c500b602341eb8ba7049a16046b68621086e4e0c10f87fb078a1a82046c00706ea05ac084812923760932044c0190412066441889c313160cc400483df020a0f5c5d3824d1c2e037200cc08d011216ec00c87d7138e20cc4de8c870012024c197813b0c02181c3028a05166e2bec4f99193108221241f68c97113e207c0fb87d2811b001c04485bb0fae26f4643800901ca49a202dc0070c2649a200cc0890126002404c80190ff6016a00cc007002a0dd42dd80190672023204cc007002a0dd400486010c0e181408b8a05159a2cdc35c8831137a26ec64389f31092066c04c8dfd02520bec06b825f17b245ba044c093011202bc24e80c10f8e045407a8df8822b180400940c1800e04ec93c9539022e00644de89c313760e842c48ccb1922262c5c9816d081e1c6c0608ad316ba2c0494d9193029644241f68d8f06be043e42e831f01d5030664582bd0276464c1e180610fca214ca008ad514da013484f881e815f001c2e780fd015e001c07e854d0b9e0024382810f283e0304929862100d24e0c3e187c9046a46043338657022a062c08f83e103dd02be0049539137a321c07285808113024c00480b1020a034400cd2790276045c05780890faa322c00c8b37167226f44e183c107e20f0c4c587e481a3001c1ba8dfd1e6a04a406b80d0822f49e43008605140a2b3459b8b39170a09b2082c0071f6e11ac16783cb022d03d639f812102d903c656686f7166d02c6058800681db001c07e907d01cb17f419740b18e0a021c053c4032a3d00b630085530059026e3fd800881270f7c004402d929600b4044408d94e60d1a01cc039000d01de2d692ac80eb001c077811f02d1018e5e1800680af049c091827280733cd417d931f1cca04a46468076806b18c437f4033814e001a017c7d5137a26ec62189850022022459c8b3315062c8200cc821005e18d459940098032038c00480330126102400c80090066018c01c8009006600d4049801904f61bf4050806303321bec1ab80670fae270c4e28821192233043188db70ef61b74aab82450102087c205809d0a6e015c08287730e2206c427c4067800e024c37e80a11ff601ec07f861f0b0a1164079825f03b234dc9498f80806b002400c8357006a2e9c1269191081100d600c8063001200cc01a803986220c6c1ab809a806b1bf40508cfb00f601f4043810b1b6e0f8c07640338032018c19480090d7208241ab803304f61bd43eb89bd1386271c66588f9192220cc6db8dcb006a0ae41e78039228a02c42a9846f1afe4f8453685dd05d20b7c1728415073a066415a87cd041e355a01cc0090032018c104803304f61bd401a82b90fae26ec5c986b900ce0c4418d8039011a19ec8d240678032018c1ab8209006609ec37a803505721f5c6e58db7138a33044e18c91137a332c1948057049a0f34738807d0642369c1b3405784f6162422882eb0332011e024934f213e326201ac01900c60824019827b0dea1f5c4dd8009006a03942d682af062202ac2044035800e0064031820904f61bd43eb89bb00fa184c1e2926905d6011c00380190c2649a417580630dea1f5c4dd8db706421e141ab8ca71b96270c6918329006a09347388867033201244808b7d0b1625540f68b82806700641ab8063001200cc5d3824d0a3e2e343188a5a806700641ab8063001200cc15c8133079a04cc12687d91ce226f46658209065201f41988321078a02cc1b34033801203a401940478622011c046404f909226943d24019803201d40278057167a180439a864c80af013c3ec89bd190e514c03a804f0fb2271c41989bd11f2321c03e818d01e22c6c4018b3d21420f9c20a88cb082e2874155404f8012013c0498409009e006403a80090dfa024c07a87d91d7226f44dd83a71cbe310c6438b9300ce0e1c0088105078e4f1c3bd87852486091472e83c100ad0416003809d2b821dca033ceb90fb226f46438805138a33044e18d231922002400c804f26ea21340d486fd161a2c3c5648aaf0782182437d8067127a01c421b856b0d66306c10f84131da5027600386fd094e382c9be809c81eb001c027801900ea002437e84a701261cfc705937d013a4f4c70586fd103e1dec7309243096245f4131409d8dfa028429b8f7b1c1612bc323810b09f201ec22b842280eb027403a801916361cd432685fd117602a45a5409d80ea013c04e800880eb352c03a80f528a501d600380f500fa006439a87d7137a321c0c685fd10062c6c6e589c710662714660926901522afc9ba8b4b00ea18f40788b6f15b21d249f88aa481eb001c004804f00321bf405080931ff601ec07f861f0b0a11643ec89bd190e03cc11c81d912123dea079c18901a655d427c94e120c207aca7c40f18e8e2dba066cb210df62b32048c73f012103260b98b32813b1024049c6fd014238f474880cc809f013c00c809318aa05b46658c87100e397c1d78b150cf60cda049c04f0812013c0b680190fb23ae44de8e5f1996321c17b809d1e7a51642b1867b012502761d78b0d0dea2c52027c019013a01f400489910fae) (ReplayFast.packedGroup 6 0xa441ec8371106a0ab474191651ae229040eb88c300ba00f48488a3505c228c4070800d178a176c6a6405d8056012c3ec809b078a270c4c58291055a0c845dc8e8322ca075c04788b307b229044888d71106a0dc44de899304aa01741b140bb8c063532054c1f5233a1072025c02b01c6004401582eb012602a435c809b0642082400483850fae26f44dd890d130a464c0cc804b049a156431a8ba71c0a3b7c74c8419123e32fc13e83e107ae0424061885f01ee0dcc05d892309020914111849d0815012e015809b0642024c00882eb0fae02a40cc91931386348c2d680bf06220f5c70b8ced192e329c13d87850c62012c2d140bf807616b40048e17052a041c8c0801724a609842008eae8153026c049802b06e21f5c40e89c30c6218d44c5824d07e6204c1ec408581aa014a015c08500561f544de8c8701360bdc3ae8092805702a4049809b02da021401586b90fae223c05f89bb0c0e181450e83c11092066c0f040a9813605b4042802b00220b0c44785fd0b5a02a42be810f225e12fc0814085813605b404287d5153e26f46658c871e7a0bdc0d480930c0a18041e08b3b0197066c4244085813605b401586b90fae223c4de89bb1996321c79e88070352024c30280cb0782021442440cb8196026c0b6888f012618143eb89bd190e201c0d483a719963cf42fe802b0b5a15f421b810701ce087c1e086a51092066c5af41078b5a043c01d801100120a542548d3d002e07fc2498bd91a6a100408d922f1ced032e049809b02da00443eb89bd190e201c1d3888f0bfa014401585c103f2385c13c84370202039c091821f052502160cd81d3169100ae049809b25fe05b404287db07423ae46c289bd1386181430383c10056262c42480cb03362d9a065d1930fc902d63008092810b4bfc5af9307036d004600880e3016a024c04280ca816b041c00884a5016a1cd2091cb450c6a505a083c093010a00445a58123002a3ff2042c011020e049c0928084824f004404180858012004408383df01120212083c093020e0044187812380220212083c0110012023483e85fd0246041a065c0110276032a092c4d30e69041e00881068197032c3ec41238ff60d62003cd51000d047e3ff8006823b4b9c003411b828a001a08cce19000d003e00786c4822f11ac0034097812e001a08acfb7000d044687b8006821f49cc00340ff801e54a207ec4a7000d03e6a34800680d301a400340ef8856001a075d383000d039e180800681cb35b400340d3a36e001a068d1bd000d03065d680068177003c44a40b9801e21ba053c00f0649026607f8006811b03f40034057867e001a029c34d000d01361a48006808b003c073403f8792001a017c3cb000d00b611d8006804708d400340198472001a009c375000d004600380090032004404980130dfa00bc022806d0f8e014c25380568027024c008801303e200441488093033204ec2c491931b2e442442e887f00460f5c188853f172e0c7c08d4023800e004414880090032066404490f9137626144de8c4300260ae404985530b72014c327808d0b7a1d9406a8f6b2a5d004e00480190022066414886f1007e43e44e1898b01b90046003804d00120064029813b00261b9c01b802f008a129c02b87d9137a310c008809907bd004e003804d00120064029813b0126008c37e802f008a129c02b802d0025015e00386fd1a3216e436b81e300ae4afc077879505e606b43b98030808b001c01786fd291a03f47fd91b7096500be00386fd06ea193c8d98765014e12ba011c093009a002400c802f0fae270c4c5804501121fec01182a70c6a1302022c7d713762e4c4e1898b017228145668b2115f62ce402291930296093c93d8baf0f9a0c7c08e40b9827600b2044c0070b7203f46b6811108c23c32017c00701260134004801902760dd41ae802f067234b479a400596422ccca39932d0009013600480190b9e153405c8093007e02d43468089009902e6003803f0e1602842b78cfb236e01ec07c81d9030e06bc93a80b9247a297c06940b9800e46dc736923c811304ec05980b90fb2003c300855300120e144de8cb31886321c486868b248247e44a09193057a022205cc3ed026e5002059cacd0de22ce2026c0930032002401f80b502761f5c4de8c43009a004404cc32b0025013600c8009007e1f5c4dd8b93012602d4346813b0b121f1c0268acd15f62ce48c983ed02962ebc884810f0a7d013600787d7137a24346438c43196604ec00483850aa61804345924123f20af48c98941009a02266538c311962108427f84f50ae6474c05d8f18809b1f5c4de8c871282464c92091f9057a154c3008c430d162434004838507de5004884819e807f001c67d864e8033003c09d8019033208241988831137a26ec6218b9301120ae401f8053079e01341eb8311194e207c04991930aa60da45d393e101720bd49f5404d8572261409d83510126464c1b480d5011a16e41268a2d174e18d48dd83ef20062a6201fc01901120ae41048199106226f4198813b007e0f5c1888ca71042024c8c9806d0c6a1f1c1488d970cf214fc42e920101d500fe24e82b9106226ec4c289c3192226f46218ccb027600241c283510162034414883cd049a365c33c891f1456218c43280b3121e2144026803f013246ec0618a98807f003c12682b90652))) (q (q (ReplayFast.packedGroup 6 0x641f383af0cf200f4110812b005247e423c8dcb13b21e1c31d804d90662a92025c0091c6e213201ec0050012002c0e4816f1b2e1bb41f583e7075e19e42d6807d007a11e46e58c95186a1e1c318863b13a627640fa85a310ce25f44c4883300c211b420a869f04d61b3201ec00b0012365c5c286070c0a054a01bc00505620fac0b7813b006e00cc1328015044222ec004800b000a09942a8817f0dda19e40958d9707d6006438d803d08f2372c64a87870c7e274c4ea89cd10be0e0c4aa8937064628e402a84e1088210b201ec0050012002c0bf86ed0cf204ac1328d97170a182c42a8dcb0c7e18f44334037801200140bf82b11b2e0f9c1d78277076e33b447688ef0f0e23e44838d531cf100a6002834a803300143fa4011800a1eaa005c0050549002613480058012038c0088009001600143738019012600a43ec89bb130a017418883d700da325c40f86310ef601ba014c00900160014975827b0df60662012c77b1a11006600483310009002600286e7005200243ec89bd1886321c049860101222012004c009006e2cf2004c009007a004401287d9137a310c6438019012500f601b80cd0009002600286e70052002c0508cfb00f60024069802500220b4c3208118804b001437380290016028401b86b9001200ac1ef87d9137a310c6438059004a201439f8e0b036610dc0e190850191009600880290fb227146609375137a321c62180370d1a181c0124037802200240058029000a4bac39a87d9138a33049ba89bd190e26ec1ef809b007900a6002809b005203c405a83a2805300142dd84a50022014400586e7001200a416985c10a9a07e4a0f845b01a603440268099012e008c2e640298022026c00285bb094a014400585c104f204042fe83a28017001400584430521002e01b800b0d1a001405980930aa6180404d87d91a9a35744de80290786310c6438024806f0014041800b000a0f7401b400d813201ca005d279000b00140718011000a012c0328311001a002c37e83d7192e207c318877b012601b4037cb8d154e490c5e78245043e102a032c00b000a012c00687db13762614071805d801200ac1ef806500b31bf405087e7297e100c09880d70c9603f41b98d310846359c02b870e8017001400587db1386262c06e800880170014148804b0572004417587d91b2e270c4c589bd06a200241c2809b06420dc4340883504de459415683f1011e217c43288b31246024c2a989fb135e083405c82550016036c061926508fd012e00280e3000a012c04d8321002200343ee800907be2ee44ed8871138a33044e18c9125d609ec17581990092158c37e8ffb0142034c03d8195013203fc029821f008e0a0c1268411174d012e00280e301260014148800d01360c841b8868107ba09ec3ee8a8f138609344c586c9012a2072002c0050126026c00887d7138a33040069375137a321c621868d05a20096025802516750016049809b00221f5c4e28cc1001a00149ba89bd190e26ec01e82d100221f5c4e28cc126ea26f4643804b16dd00f637e80a11ff601ec0ca86b9007a012e0cd828f032612e201ec1d3008e2d22015c6fd0f1a141482a84b10db5009630091f9248208ac8424005800a009404d8b4b00124e8c0b14025800a00ac5b4803d143a009201ec09b16dd00ae0028b3d000a026c5b493010c6216b404d87d71386262c2d1846d04de2dba012c7d7177226f464389411386262c3409165055a0fc40154005804a0012015c86310ce064c4478eb90c121c62012c00907be1f5c4de8c871886003434686010aa647e4920868b057a250484284ff019632c200cd1f9074e443408f40058fae270c4c589bd13260034008809b0056009459c8a05166652c49968b3b000a365c41a826f1fbe39c44fd8e7b0e160914236854d10be014456684c9126e1f8c2298d75016e0a1400c821c804b00ac04d87d71386262c012803d00120164153403d968e51dc9884025801a00ac04d87d7138a33044dd89851386262c008835101260f7401e937505a2464c0128ad516ce2d1c5948bb908e6012402e40259386262c6cb95c900961df4012405d80221f5c4e28cc126ea270c64889bd190e023c42e8863116621dc797805d027e03fc0c984131d7101762068411101205340d380fe8097270c6918b2b1692012423b806f014900f655d8abd156a4c5c558402b81360034008800900564e64169803d008f16b40878076807b01e401680d08057026c3eb800900562ce450294b116760f7c168802480570034008800907be0f742d6802a804b270c4c58d970b320092015c295021e03ec3b980770c4200b407589f7000d003601580e30056082402582b900220bac3ec89bd1996026c1908da70652066401e800d1092038402e855301750036023800d0056012c15c87d901360c845dc89c31a46082452e8863103a207c31e818507ae0934a5f827a80bb0044028802b0332003404d83c500960ae417587d9138e20cc4e28cc1137a310c1048fd703ea0384024814704f6042438281330a9a09341e680a9233e4f84181827507c20f5c21b8d85102e1cfca6a8372808f00ac0cc800d00220bac3ec89c51982270c648919307e239c440f8821049a011c099827a801b00ac02582b900220bac3ec809b06422ee410489bd1996369c1e289c31316264c1948009070a) (ReplayFast.packedGroup 6 0x5bc11783e71b6e274c4ea89d90f06250c4348833233e01fc027400f80124b6c6c38dcb1b6e07440204007800a00240058001000604cc2278267000e07240b7822100fa0a5c00d84a10562012437c837d025626045d98cc1072227547eb807113e615a2003c0050012002c0038265000208840078267089e154409d816f00fa0a5c00d84a105621be4067837d225a04ac689860b176602f402289d510ee27cc420400f800a0004110800704ca1544006800f07be001400484a107d603148b3822e801f001400185cf0a9a0f7c09083eb0eb600d46e5400d800a000c38285cf002602c43bc808707d607ec03a8db7090e35f2003c00502de000400187c704ce113c15886f900fa006c250804b0fd50006002800100061bf4050804704ca001c02180070002000c37e80a124a6011c7fd807b001a4bac2c284591e2e097c8e181b30eaa1ab40758408800f000400186fd0142494c7fd807b001a4bac02d8007001e161422c80f305a60302007c00301160002003c00300024bac1ef80668003001400a800106fe1fb40048005001e0804000837f000e09dc00a801102de000c2d68e170ff6099c15882d3052e006c25086f919ba03bc7e184bb192e464c3e7831f0f0a18c402a85a309b610ec2368a6311322602007c00500020dfc00a87ed0002001c00185ad1c2e046c249802d0c96168a000c005002a001c0018033002e09940008021003a39dc09a89fb013e1dec24b8d8280030014004816f0066099c00a801704ca001c15886f9039201242ac863500221fec14b801b0942003c2fe9253103a2014ab1803f0f061e144e984db12fa00a434f82230001003e002800900221fec250801b052e05bc0198267002a005c132800705621be40e480490046003c2c2843708aa03ac10f815b19c210345d3400f800a05bc0088015002e099401982670006001c15886f90ff60a5c00d8023003a107c0e480490ab239c431a80d5013200dc46d8109021a003c0b881db003e079c01d803d0af210bc3378d350ce21ebc36d403b800a002400d95630c0a00ea007c0050016107c250801b052e05bc37c85590c6a0d441c28373074a0914142804d007a10dc531912d1306003c45f80ae809b001400484a100360a5c0b795630e6e181c302899501464d1a01ec63509a2136421a846d1d322e9c4a883ef1a4613da01dc0050012128400d816f0bde558c4ad860712fa166a01bc00900ae0e7c1b680ef021225348dd4023812e00140b7858524aa10dc03c8a63047e2ecc02989d5074e0a8a00bc0050066000c0088007007616b414a83e9021e460400b81ff04c2412c91292c706e6168408d8d35280e008c9294033800a005400380030e0a385c2a685c100a2099413c84cf0c6a0404929857b103a03e40348db4805b124c9ad85a6805300244be88851e52052410f8084802b0f7c008c0050012002c00381c902de158c1f583af07ce004413b80c5002a099481f88ed190e23e442689f3192a39e45d3874b033a24d200ac005001209dc1f383af000616b470b8fc3190e23e4426822f192a0e5439f878d0bfa0a140564011800a0fac15880070392000c07482670022099400a88bb00f900560028009001605bc37c83e7075e0a5c00d84a1045e36dc6e5804b13aa27643c1863f088a21a40264011800a05bc158800301d2099c37c83eb015616b400d84a1009610dc2be84090c25001e002816f0562016c003801104ee005400cce0f04c900560048005000e0ac40b780030f8e039407687fb04ce10dc4e9829700361be4a624011800a00242e2808d020a045c08a8267074e034c10f86f90c421fec2c3801b086e3382003c0050b8a016c1f583e7002a09dc06287ed00120f9c08e81c51f85000e00280290032000c13286350ff61eaa001c005001200a4001822100320e140bf8033052e006c26a8681103a490440f834f0c7618e44e989d507c20dfc1f683ef1286265c088885d0e66072410880a701b64792001c005005200cc26a87bd002200cc1ee80190112011c03c803f0ece00b407580e7000e27dc00181e480671fec00cc0050012002c014801102fe0fac01b82210aa6180423c83e7003232546e5877b0f0e1e243aa89d313b218ec31a88670562250c45c88ef106609941db803300be0724133804901be01ac379830a806f00141f58db7000a0fac01483e70fda001426a80110eaa1dec01485ad008e01e401695d7007a039c162873d1e8a00da01ec0110eaa011c01695d71efe01e42d68de300520a5407d857b00a60b14283873d006f14d42d1402987be00a2008c0050022099401e863500c900460028009001600dc1c2817f02de19e42c4805d039200f415886ed170a365c00882210c0204ac03783ed00d901be00580090cf21bb42a98601221204ac6cb8b8500de01b6036815280df002c0048b850cf20fc4421886710ca274c4ec885517de250c4c488d7078607d407081ab1f3e031c35380b880230024002816f02fe0ac46cb8b850dda00f401b85ad000a05fc3fd8297002201bc31d8e8280230014004829702fe0bdc00889d30c6226249ae406f8012002c303860510aa219c31c8e8280db14c4004406580221fec01b405d800a00dc01987fb04ee1354676403d87be00de00283eb07ce00dc1328ba7005100de0028009001600dc0e4816f02fe0ac45c286ed07d6)) (q (ReplayFast.packedGroup 4 0x1c00186fd014233ec03d854d0b9e0f7c37f838f07d5003600380030dfa028467d807b000200ac04382c1021600341f18e4500a2205a007c0050012000c00386fd00020884009801506fe003c00b881f0ef6490caab80811cfe186c1798e3d00361024a11803101aa1dcc017811e802f00140008015001e09dc00180070dfa004c07e829b192d003e00282770b120f7c03e83eb0036003a00ac0010006001c37e801301fa00ac02c87e70262192c2048d31013a009c03187728027143c0014007800a004c13b800700320024002801306fe000411080070c02000c00a8805103e274c3bd8fd31286005a00ac009000a000c0008221000e18041c69191089e42144a189d3192a0542009c009000a000411080070c02004c00a844f1a2e421200ac013000e005400ec009000a0994001870500020884300880513a6250c6348daf086e153412c84aa802b52fc0014013801200140008221000e18040b780030d720e343a082b101ea099c227801d0026005200ec0050012002c0b786f900021d2c11080070c02072402490850abe25140308d23142d004e002801302220ddc01c4017889e421200ac2651b5e074c49f4011800a0dfc13b89d311de31a41af8597004a12ea003c0050002001c1328e71056201f43f580050012002c14b82210aa2) (q (ReplayFast.packedGroup 3 0x88400782650aa2002c30086351b960fac00680fd104227ec1f0877b00560a84aab95db08da092a006c0050016003c00a801b0039002e1ef80050012003400d829700160dfc0008221001e09942a883eb018a0ebc4268db713a6273446b8c0705b10036001808b000d002e00280090016003c132800104420034133800700061bf405085370aa200ac1ef809d052e006c1f58773075e0f9c4268dcb1b6e06544e989cd0c6218fc31e877b1286301c388806b009e13e41438171073100360048005000e000c37e80010442003c1328551001a09dc00981c90226005400d8011109a1faa00ac00700061d540904013800a) (ReplayFast.packedGroup 0 0x800501b100060028009000e000c37e80a10002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h56 h58 h59 h63 h64 h84 h112 h122 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,Z3915,Z792,Z792⟩,Z1571,Z2335⟩,⟨⟨(R u7 Z287 7),Z3432,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z976 u28 28),Z3991,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1769,(R u57 Z2499 57)⟩,⟨⟨Z468,Z3613,Z468,Z468⟩,⟨Z1158,Z4070,Z1158,Z1158⟩,(R u6 Z1925 6),Z2676⟩,⟨⟨Z607,Z3782,Z607,Z607⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2166 u105 105) u122 122),Z2819⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3933,Z847,Z847⟩,(R u1 Z1644 1),(R u112 Z2366 112)⟩,⟨⟨(R u71 Z313 71),Z3475,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1803,(R Z2565 u58 58)⟩,⟨⟨Z503,Z3647,Z503,Z503⟩,⟨(R u57 Z1234 57),Z4102,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),Z2704⟩,⟨⟨(R u6 Z647 6),Z3817,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u125 Z1469 125),Z2214,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3327,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z895 u84 84),Z3951,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1701,(R Z2404 u48 48)⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1839,Z2606⟩,⟨⟨Z532,Z3708,Z532,Z532⟩,⟨Z1309,Z4121,Z1309,Z1309⟩,Z2011,Z2758⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,(R u32 Z1496 32),(R u112 Z2260 112),Z2907⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3380,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,(R Z3971 u56 56),Z942,Z942⟩,Z1736,(R u112 Z2473 112)⟩,⟨⟨Z434,Z3564,Z434,Z434⟩,⟨(R u7 Z1122 7),Z4049,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1876 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z569,Z3742,Z569,Z569⟩,⟨(R Z1348 u59 59),(R Z4149 u56 56),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2083 57),Z2786⟩,⟨⟨(R u71 Z721 71),Z3897,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,Z2287,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z802 1),Z3919,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1584 u96 96) u127 127),Z2346⟩,⟨⟨(R u7 Z295 7),Z3437,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z3995,Z1019,Z1019⟩,Z1777,(R u57 Z2506 57)⟩,⟨⟨Z474,Z3619,Z474,Z474⟩,⟨(R Z1186 u56 56),Z4074,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1941 70),Z2684⟩,⟨⟨Z613,Z3787,Z613,Z613⟩,Z1430,Z2170,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 Z3302 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z3939,Z858,Z858⟩,(R u1 Z1653 1),(R u112 Z2371 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3495,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,(R Z4015 u84 84),Z1057,Z1057⟩,Z1822,Z2580⟩,⟨⟨Z510,Z3654,Z510,Z510⟩,⟨Z1274,Z4107,Z1274,Z1274⟩,(R u7 Z1978 7),Z2712⟩,⟨⟨(R u6 Z653 6),Z3825,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1482 32),(R Z2221 u123 123),Z2890⟩⟩,⟨⟨⟨Z161,Z3335,Z161,Z161⟩,⟨Z902,Z3957,Z902,Z902⟩,Z1710,(R u112 Z2413 112)⟩,⟨⟨(R u1 Z386 1),Z3525,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),(R Z4034 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1848,(R Z2615 u59 59)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3715,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4127,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u112 Z2048 112),Z2762⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1512,Z2264,Z2911⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z949 u84 84),Z3975,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1744,(R u112 Z2478 112)⟩,⟨⟨Z443,Z3570,Z443,Z443⟩,⟨(R u7 Z1129 7),Z4054,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),Z2649⟩,⟨⟨Z576,Z3750,Z576,Z576⟩,⟨Z1365,(R Z4154 u56 56),Z1365,Z1365⟩,Z2126,Z2793⟩,⟨⟨(R u71 Z729 71),Z3901,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1539 32),(R Z2299 u61 61),(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 Z3188 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z809 1),Z3925,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1595 32),(R Z2355 u48 48)⟩,⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z4001,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1784,Z2547⟩,⟨⟨Z481,Z3629,Z481,Z481⟩,⟨(R (R Z1215 u84 84) u96 96),Z4080,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u70 Z1949 70),(R Z2695 u84 84)⟩,⟨⟨(R Z628 u69 69),Z3801,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1442,Z2188,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3317,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z3943,Z868,Z868⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3503,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z4020,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1826,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z519,Z3661,Z519,Z519⟩,⟨(R Z1290 u28 28),Z4111,(R Z1290 u28 28),(R Z1290 u28 28)⟩,(R u71 Z1994 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3837,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,Z2252,Z2896⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3351,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z913,Z3961,Z913,Z913⟩,Z1721,(R Z2434 u127 127)⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),(R Z4039 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,(R Z2620 u59 59)⟩,⟨⟨Z556,Z3721,Z556,Z556⟩,⟨Z1322,Z4133,Z1322,Z1322⟩,(R u57 Z2067 57),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z701 7),Z3875,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1517,(R u112 Z2268 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3412,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z957,(R Z3981 u84 84),Z957,Z957⟩,Z1749,(R u112 Z2484 112)⟩,⟨⟨Z451,Z3577,Z451,Z451⟩,⟨(R u71 Z1144 71),(R Z4059 u56 56),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),Z2656⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,⟨(R Z1373 u123 123),Z4159,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R (R Z2141 u44 44) u58 58),Z2800⟩,⟨⟨Z739,(R Z3905 u84 84),Z739,Z739⟩,(R u63 (R u32 Z1544 32) 63),(R u125 Z2305 125),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3210 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z824 65),Z3929,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2359 112)⟩,⟨⟨(R u71 Z309 71),Z3467,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4005,Z1037,Z1037⟩,Z1795,Z2557⟩,⟨⟨Z495,Z3641,Z495,Z495⟩,⟨(R u57 Z1226 57),Z4085,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1958,(R Z2699 u84 84)⟩,⟨⟨(R u6 Z638 6),Z3810,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),(R (R Z2195 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3947,Z880,Z880⟩,Z1695,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1830,Z2594⟩,⟨⟨Z526,Z3689,Z526,Z526⟩,⟨(R Z1294 u58 58),Z4117,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3854,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,(R u112 Z2256 112),Z2902⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3373,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z924,Z3967,Z924,Z924⟩,Z1727,(R u112 Z2466 112)⟩,⟨⟨Z424,Z3557,Z424,Z424⟩,⟨(R u7 Z1113 7),(R (R Z4044 u56 56) u84 84),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1866,Z2639⟩,⟨⟨Z563,Z3735,Z563,Z563⟩,⟨(R (R Z1344 u28 28) u59 59),Z4137,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u57 Z2076 57),Z2782⟩,⟨⟨Z709,Z3879,Z709,Z709⟩,(R Z1529 u96 96),Z2277,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3422,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z970,Z3985,Z970,Z970⟩,Z1758,(R u57 Z2490 57)⟩,⟨⟨Z459,Z3591,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4065,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1920 6),Z2663⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,⟨Z1411,Z4165,Z1411,Z1411⟩,Z2158,Z2804⟩,⟨⟨(R u112 Z769 112),Z3909,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u63 Z1549 63),(R u125 Z2322 125),(R u125 (R u121 Z3148 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3178,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3916,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2336⟩,⟨⟨(R u7 Z292 7),Z3433,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z977 u28 28),Z3992,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1772,(R u57 Z2502 57)⟩,⟨⟨Z469,Z3614,Z469,Z469⟩,⟨Z1163,Z4071,Z1163,Z1163⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨Z609,Z3783,Z609,Z609⟩,(R (R Z1427 u84 84) u96 96),(R (R Z2167 u105 105) u122 122),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z849,Z3934,Z849,Z849⟩,(R u1 Z1647 1),(R u112 Z2367 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3483,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1806,(R Z2566 u58 58)⟩,⟨⟨Z504,Z3651,Z504,Z504⟩,⟨(R u57 Z1235 57),Z4103,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1974 7),Z2706⟩,⟨⟨(R u6 Z648 6),Z3818,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u125 Z1470 125),(R (R Z2217 u105 105) u123 123),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z897 u84 84),Z3952,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1704,(R u112 Z2409 112)⟩,⟨⟨(R u1 Z382 1),Z3519,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,Z2607⟩,⟨⟨Z538,Z3710,Z538,Z538⟩,⟨Z1312,Z4123,Z1312,Z1312⟩,(R (R Z2035 u48 48) u56 56),Z2759⟩,⟨⟨Z686,Z3862,Z686,Z686⟩,(R u32 Z1497 32),(R u112 Z2261 112),Z2908⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3382,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z945 u84 84),(R Z3972 u56 56),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1741,(R u112 Z2474 112)⟩,⟨⟨Z437,Z3566,Z437,Z437⟩,⟨(R u7 Z1124 7),Z4051,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,(R Z2645 u123 123)⟩,⟨⟨Z570,Z3743,Z570,Z570⟩,⟨Z1353,Z4150,Z1353,Z1353⟩,Z2117,Z2790⟩,⟨⟨(R u71 Z723 71),Z3898,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1535 32),Z2289,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3182 u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z804 1),Z3920,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1586 u127 127),Z2348⟩,⟨⟨(R u7 Z296 7),Z3439,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z3996,Z1022,Z1022⟩,Z1778,Z2511⟩,⟨⟨Z477,Z3620,Z477,Z477⟩,⟨Z1193,Z4075,Z1193,Z1193⟩,(R u70 Z1944 70),Z2685⟩,⟨⟨Z618,Z3789,Z618,Z618⟩,Z1431,Z2181,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u112 Z3304 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3940,Z860,Z860⟩,(R u1 Z1655 1),Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3498,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z4016,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1823 u44 44),Z2583⟩,⟨⟨Z512,Z3656,Z512,Z512⟩,⟨Z1275,Z4108,Z1275,Z1275⟩,(R u71 Z1988 71),Z2713⟩,⟨⟨Z656,Z3830,Z656,Z656⟩,(R u32 Z1483 32),(R (R Z2222 u105 105) u123 123),Z2891⟩⟩,⟨⟨⟨Z162,Z3337,Z162,Z162⟩,⟨Z903,Z3958,Z903,Z903⟩,Z1715,(R u112 Z2415 112)⟩,⟨⟨Z391,Z3531,Z391,Z391⟩,⟨(R u70 Z1097 70),(R Z4036 u84 84),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1849,(R Z2616 u59 59)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3716,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4128 u56 56),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u112 Z2051 112),Z2770⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1513,Z2265,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3976,Z952,Z952⟩,Z1745,(R u112 Z2479 112)⟩,⟨⟨Z446,Z3572,Z446,Z446⟩,⟨(R u7 Z1130 7),Z4056,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),Z2650⟩,⟨⟨Z577,Z3753,Z577,Z577⟩,⟨(R (R Z1370 u89 89) u123 123),Z4155,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2135,Z2794⟩,⟨⟨(R u71 Z730 71),Z3902,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1540 32),(R Z2300 u61 61),(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 Z3192 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z811 1),Z3926,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1601 32),(R u112 Z2356 112)⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1031,Z4002,Z1031,Z1031⟩,Z1786,Z2548⟩,⟨⟨Z484,Z3632,Z484,Z484⟩,⟨(R u57 Z1220 57),Z4081,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1950 70),(R Z2696 u84 84)⟩,⟨⟨(R Z630 u69 69),Z3803,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1445,(R (R Z2191 u44 44) u59 59),Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3318,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z870,Z3944,Z870,Z870⟩,(R u65 Z1679 65),Z2393⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3505,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4021,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1827,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z521,Z3663,Z521,Z521⟩,⟨(R (R Z1291 u28 28) u58 58),Z4113,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z1997 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3839,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2253,Z2897⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3352,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z916,Z3962,Z916,Z916⟩,Z1722,(R u112 Z2462 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3547,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1103 70),(R Z4041 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1857,Z2626⟩,⟨⟨Z557,Z3722,Z557,Z557⟩,⟨Z1334,Z4134,Z1334,Z1334⟩,(R u57 Z2070 57),(R Z2779 u56 56)⟩,⟨⟨(R u7 Z703 7),Z3876,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1525,Z2269,Z3052⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3413,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z958,(R Z3982 u84 84),Z958,Z958⟩,Z1751,(R u112 Z2485 112)⟩,⟨⟨Z453,Z3578,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4060,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1914 6),Z2657⟩,⟨⟨Z587,Z3763,Z587,Z587⟩,⟨(R (R Z1374 u89 89) u123 123),Z4160,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z2142 u58 58),Z2801⟩,⟨⟨(R u32 Z745 32),(R Z3906 u84 84),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1545,(R u125 Z2310 125),(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3231 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z830 65),Z3930,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2360⟩,⟨⟨(R u71 Z310 71),Z3469,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4006,Z1041,Z1041⟩,Z1798,Z2560⟩,⟨⟨Z496,Z3642,Z496,Z496⟩,⟨(R u57 Z1229 57),(R Z4086 u56 56),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1965 7),Z2700⟩,⟨⟨(R u6 Z641 6),Z3811,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u61 61),(R Z2196 u59 59),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3322,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3948,Z889,Z889⟩,Z1696,(R u63 Z2398 63)⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1835,Z2595⟩,⟨⟨Z527,Z3690,Z527,Z527⟩,⟨(R (R Z1295 u28 28) u58 58),Z4118,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z2003 71),(R u125 Z2728 125)⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1492 32),Z2257,Z2903⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3375,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z3968,Z935,Z935⟩,Z1730,(R u112 Z2467 112)⟩,⟨⟨Z425,Z3559,Z425,Z425⟩,⟨(R u7 Z1116 7),(R Z4045 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1869,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z565,Z3737,Z565,Z565⟩,⟨(R (R Z1345 u28 28) u59 59),Z4138,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,(R u57 Z2078 57),Z2783⟩,⟨⟨(R u71 Z714 71),Z3881,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1530 u96 96),Z2278,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3424,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z972 u28 28),Z3986,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1760,(R u57 Z2493 57)⟩,⟨⟨Z460,Z3593,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4066,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1921 6),Z2667⟩,⟨⟨(R Z601 u5 5),Z3776,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,Z2161,Z2806⟩,⟨⟨(R u112 Z772 112),Z3910,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u63 Z1550 63),(R Z2324 u105 105),(R u125 (R u121 Z3149 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z798 1),Z3917,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1582 u96 96) u127 127),Z2337⟩,⟨⟨(R u7 Z293 7),Z3434,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1004,Z3993,Z1004,Z1004⟩,Z1774,(R u57 Z2503 57)⟩,⟨⟨Z472,Z3615,Z472,Z472⟩,⟨(R u32 Z1168 32),Z4072,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1938 70),Z2679⟩,⟨⟨Z610,Z3784,Z610,Z610⟩,Z1428,(R (R Z2168 u105 105) u122 122),(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z35,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z35,Z35⟩,⟨Z854,Z3935,Z854,Z854⟩,(R u1 Z1649 1),(R u112 Z2368 112)⟩,⟨⟨Z315,Z3488,Z315,Z315⟩,⟨(R Z1055 u69 69),Z4011,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1820 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z506,Z3652,Z506,Z506⟩,⟨Z1237,Z4104,Z1237,Z1237⟩,(R u7 Z1976 7),Z2707⟩,⟨⟨(R u6 Z650 6),Z3823,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1475 u89 89),(R (R Z2219 u105 105) u123 123),Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3331,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3955,Z898,Z898⟩,Z1705,(R u112 Z2410 112)⟩,⟨⟨(R u1 Z383 1),Z3522,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),(R Z4032 u84 84),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1846,Z2610⟩,⟨⟨(R Z548 u28 28),Z3712,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R Z1316 u89 89),Z4125,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2043,Z2760⟩,⟨⟨(R u7 Z688 7),Z3863,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1499,(R u112 Z2262 112),Z2909⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z947 u84 84),Z3973,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1742,(R u112 Z2475 112)⟩,⟨⟨Z440,Z3568,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4052,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z572,Z3746,Z572,Z572⟩,⟨Z1354,Z4151,Z1354,Z1354⟩,Z2122,Z2791⟩,⟨⟨(R u71 Z726 71),Z3899,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1537 32),Z2291,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3183 u58 58) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z806 1),Z3921,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1589 32),(R Z2351 u48 48)⟩,⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z3997,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1780,Z2541⟩,⟨⟨Z478,Z3621,Z478,Z478⟩,⟨(R (R Z1210 u84 84) u96 96),Z4078,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u70 Z1946 70),Z2687⟩,⟨⟨Z619,Z3791,Z619,Z619⟩,Z1436,Z2183,Z2833⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u112 Z3307 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3941,Z863,Z863⟩,Z1661,Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4017,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1824 u44 44),Z2586⟩,⟨⟨Z513,Z3658,Z513,Z513⟩,⟨Z1277,(R Z4109 u56 56),Z1277,Z1277⟩,(R u71 Z1991 71),Z2716⟩,⟨⟨(R u70 Z661 70),Z3833,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1484 32),(R u112 Z2250 112),Z2892⟩⟩,⟨⟨⟨Z163,Z3339,Z163,Z163⟩,⟨Z905,Z3959,Z905,Z905⟩,Z1716,Z2419⟩,⟨⟨(R u65 Z396 65),Z3534,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),(R Z4037 u84 84),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1850,(R Z2618 u59 59)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3718,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4129,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u112 Z2054 112),Z2771⟩,⟨⟨(R u7 Z697 7),Z3873,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1514,(R u112 Z2266 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3979,Z954,Z954⟩,Z1746,(R u112 Z2482 112)⟩,⟨⟨Z448,Z3574,Z448,Z448⟩,⟨(R u71 Z1139 71),Z4057,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1903 u69 69),Z2651⟩,⟨⟨Z578,Z3754,Z578,Z578⟩,⟨(R (R Z1371 u89 89) u123 123),Z4156,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R (R Z2138 u44 44) u58 58),Z2796⟩,⟨⟨(R u71 Z732 71),Z3903,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u63 (R u32 Z1541 32) 63),(R Z2301 u61 61),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 Z3193 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z814,Z3927,Z814,Z814⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 Z2357 112)⟩,⟨⟨(R u71 Z303 71),Z3456,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4003,Z1032,Z1032⟩,Z1789,Z2551⟩,⟨⟨Z490,Z3633,Z490,Z490⟩,⟨(R u57 Z1223 57),Z4083,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1951 70),(R Z2697 u84 84)⟩,⟨⟨Z633,Z3805,Z633,Z633⟩,(R Z1450 u61 61),(R (R Z2193 u44 44) u59 59),Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3319,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,(R Z3945 u84 84),Z876,Z876⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2394 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3508,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z4022,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1828,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z522,Z3668,Z522,Z522⟩,⟨(R (R Z1292 u28 28) u58 58),Z4114,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1999 71),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3840,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,(R u112 Z2254 112),Z2899⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3353,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z919,Z3965,Z919,Z919⟩,Z1724,(R u112 Z2463 112)⟩,⟨⟨Z421,Z3550,Z421,Z421⟩,⟨Z1105,(R Z4042 u84 84),Z1105,Z1105⟩,Z1860,Z2627⟩,⟨⟨Z559,Z3724,Z559,Z559⟩,⟨Z1336,Z4135,Z1336,Z1336⟩,(R u57 Z2072 57),Z2780⟩,⟨⟨(R u7 Z704 7),Z3877,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1526,Z2273,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,Z3983,Z963,Z963⟩,Z1752,(R u112 Z2486 112)⟩,⟨⟨Z454,Z3579,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4061,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),Z2661⟩,⟨⟨Z590,Z3771,Z590,Z590⟩,⟨Z1404,(R Z4162 u56 56),Z1404,Z1404⟩,(R (R Z2143 u44 44) u58 58),Z2802⟩,⟨⟨(R u32 Z751 32),Z3907,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1546,(R u125 Z2312 125),(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z3931 u56 56),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2361⟩,⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,(R Z4007 u56 56),Z1043,Z1043⟩,Z1799,(R Z2562 u58 58)⟩,⟨⟨Z500,Z3644,Z500,Z500⟩,⟨(R u57 Z1231 57),Z4087,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1967 7),Z2701⟩,⟨⟨(R u6 Z642 6),Z3813,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1454 u61 61),Z2203,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3323,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z892 u84 84),Z3949,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1698,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z376 1),Z3514,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z4027,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1836,Z2600⟩,⟨⟨Z528,Z3696,Z528,Z528⟩,⟨Z1306,(R Z4119 u56 56),Z1306,Z1306⟩,(R u71 Z2004 71),(R Z2749 u113 113)⟩,⟨⟨(R u70 Z677 70),Z3859,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1493 32),Z2258,Z2904⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3376,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3969,Z937,Z937⟩,Z1731,(R u112 Z2469 112)⟩,⟨⟨Z431,Z3560,Z431,Z431⟩,⟨(R u7 Z1118 7),(R Z4046 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1874 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z566,Z3739,Z566,Z566⟩,⟨(R (R Z1346 u28 28) u59 59),Z4147,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,(R u57 Z2080 57),Z2784⟩,⟨⟨(R u71 Z717 71),Z3895,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1531 u96 96),Z2280,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3425,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z973 u28 28),Z3987,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1763,(R u57 Z2496 57)⟩,⟨⟨Z463,Z3595,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4067,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1923 6),Z2674⟩,⟨⟨(R Z602 u5 5),Z3778,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1422 u84 84) u96 96),(R (R Z2164 u105 105) u122 122),(R u63 Z2817 63)⟩,⟨⟨(R u112 Z778 112),Z3911,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u63 Z1552 63),Z2329,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z800 1),Z3918,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1583 u96 96) u127 127),Z2339⟩,⟨⟨(R u7 Z294 7),Z3436,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,Z3994,Z1013,Z1013⟩,Z1775,(R u57 Z2505 57)⟩,⟨⟨Z473,Z3616,Z473,Z473⟩,⟨(R u32 Z1174 32),(R Z4073 u56 56),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1940 70),Z2681⟩,⟨⟨Z612,Z3786,Z612,Z612⟩,Z1429,(R Z2169 u122 122),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3301,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z3936,Z856,Z856⟩,(R u1 Z1650 1),(R u112 Z2369 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z4012,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1821 u44 44),Z2579⟩,⟨⟨Z507,Z3653,Z507,Z507⟩,⟨Z1269,Z4106,Z1269,Z1269⟩,(R u7 Z1977 7),Z2710⟩,⟨⟨(R u6 Z651 6),Z3824,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,(R (R Z2220 u105 105) u123 123),Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3333,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3956,Z900,Z900⟩,Z1707,(R u112 Z2412 112)⟩,⟨⟨(R u1 Z385 1),Z3524,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),(R Z4033 u84 84),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1847,Z2613⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3713,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4126,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u112 Z2045 112),Z2761⟩,⟨⟨(R u7 Z691 7),Z3864,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1500,Z2263,Z2910⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z948 u84 84),Z3974,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1743,(R u112 Z2477 112)⟩,⟨⟨Z442,Z3569,Z442,Z442⟩,⟨(R u7 Z1127 7),Z4053,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1889,Z2647⟩,⟨⟨Z575,Z3749,Z575,Z575⟩,⟨Z1356,Z4153,Z1356,Z1356⟩,Z2124,Z2792⟩,⟨⟨(R u71 Z727 71),Z3900,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u63 (R u32 Z1538 32) 63),(R Z2297 u61 61),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3184 u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z808 1),Z3922,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1590 32),(R Z2353 u48 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z3998,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1783,Z2545⟩,⟨⟨Z480,Z3627,Z480,Z480⟩,⟨(R (R Z1214 u84 84) u96 96),Z4079,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u70 Z1947 70),Z2690⟩,⟨⟨(R Z627 u69 69),Z3792,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1440,Z2185,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3312 u96 96) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z3942,Z866,Z866⟩,(R u65 Z1670 65),Z2380⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),Z4018,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1825 u44 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z516,Z3660,Z516,Z516⟩,⟨Z1286,Z4110,Z1286,Z1286⟩,(R u71 Z1993 71),Z2719⟩,⟨⟨(R u70 Z664 70),Z3835,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1485 32),Z2251,Z2893⟩⟩,⟨⟨⟨Z164,Z3341,Z164,Z164⟩,⟨Z907,Z3960,Z907,Z907⟩,Z1718,Z2421⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),(R Z4038 u84 84),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1851,(R Z2619 u59 59)⟩,⟨⟨Z554,Z3719,Z554,Z554⟩,⟨(R Z1321 u122 122),Z4130,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2060,(R Z2776 u56 56)⟩,⟨⟨(R u7 Z700 7),Z3874,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1516,(R u112 Z2267 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3408,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z955,Z3980,Z955,Z955⟩,Z1748,(R u112 Z2483 112)⟩,⟨⟨Z450,Z3575,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4058,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,Z2655⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4158 u56 56),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R (R Z2140 u44 44) u58 58),Z2797⟩,⟨⟨Z735,Z3904,Z735,Z735⟩,(R u63 (R u32 Z1543 32) 63),(R Z2302 u61 61),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 Z3194 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z821 65),Z3928,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u112 Z2358 112)⟩,⟨⟨(R u71 Z308 71),Z3458,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4004,Z1035,Z1035⟩,Z1794,Z2554⟩,⟨⟨Z493,Z3635,Z493,Z493⟩,⟨(R u57 Z1225 57),Z4084,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1952,(R Z2698 u84 84)⟩,⟨⟨(R u6 Z635 6),Z3806,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),(R (R Z2194 u44 44) u59 59),Z2844⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨Z878,(R Z3946 u84 84),Z878,Z878⟩,Z1693,Z2395⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4023,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1829,(R Z2593 u122 122)⟩,⟨⟨Z524,Z3670,Z524,Z524⟩,⟨(R (R Z1293 u28 28) u58 58),Z4116,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z2000 71),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3841,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1490,(R u112 Z2255 112),Z2900⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3372,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z921,Z3966,Z921,Z921⟩,Z1725,(R u112 Z2464 112)⟩,⟨⟨Z422,Z3555,Z422,Z422⟩,⟨Z1110,(R Z4043 u84 84),Z1110,Z1110⟩,Z1863,Z2630⟩,⟨⟨Z560,Z3733,Z560,Z560⟩,⟨Z1339,(R Z4136 u56 56),Z1339,Z1339⟩,(R u57 Z2074 57),Z2781⟩,⟨⟨(R u7 Z706 7),Z3878,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1528 u96 96),Z2276,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z964,Z3984,Z964,Z964⟩,Z1754,(R u112 Z2487 112)⟩,⟨⟨Z457,Z3589,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4063,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),Z2662⟩,⟨⟨Z596,Z3774,Z596,Z596⟩,⟨Z1405,(R Z4163 u56 56),Z1405,Z1405⟩,Z2154,Z2803⟩,⟨⟨(R Z761 u48 48),Z3908,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u63 Z1547 63),(R u125 Z2316 125),(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,(R Z3932 u56 56),Z845,Z845⟩,Z1640,Z2362⟩,⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),(R Z4008 u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1802,(R Z2563 u58 58)⟩,⟨⟨Z501,Z3645,Z501,Z501⟩,⟨(R u57 Z1232 57),Z4088,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1968 7),Z2703⟩,⟨⟨(R u6 Z644 6),Z3816,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u125 Z1458 125),Z2205,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3324,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z894 u84 84),Z3950,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1699,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z377 1),Z3515,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1079,(R Z4028 u56 56),Z1079,Z1079⟩,Z1837,Z2601⟩,⟨⟨Z529,Z3707,Z529,Z529⟩,⟨Z1307,Z4120,Z1307,Z1307⟩,Z2005,Z2753⟩,⟨⟨(R u70 Z679 70),Z3860,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1494 32),Z2259,Z2906⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3378,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z939,Z3970,Z939,Z939⟩,Z1733,(R u112 Z2472 112)⟩,⟨⟨Z433,Z3563,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4048,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1875 u5 5),(R Z2643 u113 113)⟩,⟨⟨Z567,Z3741,Z567,Z567⟩,⟨(R (R Z1347 u28 28) u59 59),Z4148,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u57 Z2081 57),Z2785⟩,⟨⟨(R u71 Z720 71),Z3896,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1533 u96 96),Z2283,Z3095⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3427,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z975 u28 28),Z3988,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1768,(R u57 Z2497 57)⟩,⟨⟨Z466,Z3596,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4068,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1924 6),Z2675⟩,⟨⟨(R Z605 u5 5),Z3780,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R Z1423 u84 84) u96 96),(R Z2165 u105 105),Z2818⟩,⟨⟨(R Z786 u96 96),Z3912,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u63 Z1553 63),Z2334,(R (R u125 Z3155 125) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
