import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136351925076026) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 8120885333) (lf 141304358887615)) (node (lf 1450129) (lf 3825655861) (lf 141302345474209) (lf 3522857)) (node (lf 102815008776339) (lf 4228309023) (lf 16712016041) (lf 12080685108)) (node (lf 6641602578041397330052) (lf 127557309071496) (lf 16040927409) (lf 14630469649))) (node (node (node (lf 1613957) (lf 16912449622) (lf 1613957) (lf 1613957)) (lf 16040452267) (lf 999920078253867210) (lf 8658083961)) (node (lf 29139004497941) (lf 101717107875993) (lf 8634112179769926238370) (lf 3408193)) (node (lf 12684861589) (lf 4228358193) (lf 1071985919098699946) (lf 16912523388)) (node (lf 127005875314855) (lf 15906480331) (lf 2023635) (lf 92369177608216))) (node (node (node (lf 630801) (lf 128658162139236) (lf 630801) (lf 630801)) (lf 12148170899) (lf 139103053766813) (lf 1157564759124410592)) (node (lf 47832446984211) (lf 103916399648939) (lf 57731273252903) (lf 3539301)) (node (lf 2214846489) (lf 1613893) (lf 15906676941) (lf 704519)) (node (lf 101716705222821) (lf 14966972619) (lf 136905775456441) (lf 125355600674856))) (node (node (lf 1302673) (lf 846777897163456660) (lf 69825498701911) (lf 3195149)) (node (lf 101715094462601) (lf 8389107765) (lf 66527500738601) (lf 3449251)) (node (lf 15235113123) (lf 15503777987) (lf 16040911055) (lf 17046683655)) (node (lf 129204361715875) (lf 14698569923) (lf 2072701) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 119860995244116) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 8120885273) (lf 140204310257855)) (node (lf 10403094675) (lf 3825655833) (lf 9445746397716005126304) (lf 3424565)) (node (lf 837756402579759250) (lf 105015911309471) (lf 7449976939) (lf 1089622)) (node (lf 8412526040113757855876) (lf 129206375243971) (lf 17248919729) (lf 15301640209))) (node (node (node (lf 581639) (lf 126458467762266) (lf 581639) (lf 581639)) (lf 8781505959783715651750) (lf 999919527894007962) (lf 8658067553)) (node (lf 99516071190675) (lf 136901614280873) (lf 1603338648727093284) (lf 3547567)) (node (lf 10805829787) (lf 11806492702015035408416) (lf 68726792429613) (lf 10200743943)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 1728691) (lf 10201251864))) (node (node (node (lf 1679505) (lf 128658296356966) (lf 1679505) (lf 1679505)) (lf 12550824099) (lf 139103322218701) (lf 3219847)) (node (lf 100615582834835) (lf 105015911276699) (lf 1612349146650951718) (lf 3506535)) (node (lf 123705863954585) (lf 14295802051) (lf 139104127590605) (lf 15033171975)) (node (lf 8560118009301034123428) (lf 16040845519) (lf 136905708339384) (lf 138549740404776))) (node (node (lf 1433735) (lf 1396146674501730326) (lf 123710025195679) (lf 3162383)) (node (lf 101715631349897) (lf 139100906021037) (lf 1908967) (lf 3187075)) (node (lf 55528894308389) (lf 14027382981) (lf 140203773485287) (lf 11274616849)) (node (lf 1053937981860438178) (lf 1531274456545656852) (lf 141304224653501) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 8120967193) (lf 1153061708849987774)) (node (lf 12013723795) (lf 8120639541) (lf 15772459235) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 140200551833775) (lf 130307900137643) (lf 15301640197)) (node (lf 56628540153895) (lf 129207314800843) (lf 17248690353) (lf 15704342545))) (node (node (node (lf 1630343) (lf 139652607492186) (lf 1630343) (lf 1630343)) (lf 11215841098488869093392) (lf 123709890978005) (lf 141304359002337)) (node (lf 99516339658901) (lf 1116994424628740264) (lf 128108474179749) (lf 3473751)) (node (lf 10671579287) (lf 13624713411) (lf 15906726093) (lf 12080021511)) (node (lf 1384489) (lf 1695823) (lf 16712130743) (lf 138548666662936))) (node (node (node (lf 1417373) (lf 136355146301546) (lf 1417373) (lf 1417373)) (lf 1387141674337476628) (lf 9298167940976811344076) (lf 3449251)) (node (lf 819742003801809030) (lf 855787295844155546) (lf 8781695141208057757862) (lf 3342701)) (node (lf 1008894837687255184) (lf 14295867589) (lf 69826438324327) (lf 15435874311)) (node (lf 8560118009301034107016) (lf 15101206735) (lf 1024091) (lf 12080300084))) (node (node (lf 1695919) (lf 135802505322663) (lf 140202699612319) (lf 3326223)) (node (lf 828746454143238280) (lf 851282596235411612) (lf 15638257833) (lf 3441021)) (node (lf 125905424130211) (lf 15638077637) (lf 140203773485231) (lf 12214255633)) (node (lf 7315365933) (lf 990909030104334484) (lf 1153060608667254972) (lf 139650191573046)))) (node (node (node (node (lf 73733) (lf 15301640278) (lf 73733) (lf 73733)) (lf 12819243183) (lf 122610379350171) (lf 70927023841401)) (node (lf 7748434236364146507923) (lf 8120639513) (lf 15504007363) (lf 3506487)) (node (lf 14832345243) (lf 1144019321196298398) (lf 1071986469458690250) (lf 15704342533)) (node (lf 100616656707747) (lf 7315497029) (lf 1153052362329948336) (lf 16912449553))) (node (node (node (lf 11342651529) (lf 136354475212896) (lf 11342651529) (lf 11342651529)) (lf 797232803100295312) (lf 121510733455565) (lf 17249050873)) (node (lf 6641530511650192507012) (lf 1531963) (lf 1044961022799544484) (lf 3514795)) (node (lf 14966579351) (lf 15235342531) (lf 130307900350637) (lf 12482723847)) (node (lf 89464347826477860678582280) (lf 14027448519) (lf 1144050661371723958) (lf 102265856147496))) (node (node (node (lf 253969) (lf 139654620758136) (lf 253969) (lf 253969)) (lf 846777897163571364) (lf 9298154428528259072156) (lf 3178761)) (node (lf 2214797333) (lf 4094124085) (lf 1908841) (lf 3252619)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 17114718443) (lf 16643981319)) (node (lf 102815948431523) (lf 1843409) (lf 1040443) (lf 126455917625396))) (node (node (lf 401425) (lf 9076626847213796245654) (lf 106390194929471084095471648) (lf 3375401)) (node (lf 102815008792731) (lf 1135011022027194524) (lf 16712016101) (lf 1089553)) (node (lf 99517413531813) (lf 114362498449544) (lf 16040960233) (lf 14227767313)) (node (lf 15906218155) (lf 120960574849172) (lf 141304358953199) (lf 123157785346106))))) (node (node (node (node (node (lf 1204357) (lf 138550948364346) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 5839167513) (lf 141304358756543)) (node (lf 1712273) (lf 31339772813353) (lf 1153045214564942032) (lf 3244337)) (node (lf 120407194820755) (lf 8523341879) (lf 1908905) (lf 12214902838)) (node (lf 8412490009117514285188) (lf 120410416455883) (lf 17248936145) (lf 14630920282))) (node (node (node (lf 73735) (lf 17046683734) (lf 73735) (lf 73735)) (lf 12819226791) (lf 999920078253867162) (lf 8658083937)) (node (lf 46732801155093) (lf 136901614297257) (lf 1876069) (lf 3440961)) (node (lf 14832345237) (lf 11806195463340117327904) (lf 1941613) (lf 17046683653)) (node (lf 100617059360931) (lf 14027432133) (lf 2023603) (lf 100065759117336))) (node (node (node (lf 9887797121271134814212) (lf 136354743648356) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550856883) (lf 123709890928845) (lf 3162371)) (node (lf 47832447049751) (lf 103916399648923) (lf 1612349146718330950) (lf 3359079)) (node (lf 2214830105) (lf 55530505150531) (lf 15906676909) (lf 1106006)) (node (lf 128105521160357) (lf 16040714443) (lf 140754200477928) (lf 126455112319016))) (node (node (lf 1433745) (lf 1499191) (lf 69825364451415) (lf 3244301)) (node (lf 88520954912905) (lf 103916399665325) (lf 15638257893) (lf 3473785)) (node (lf 8338730055520019054755) (lf 15503843527) (lf 16040911023) (lf 17046757502)) (node (lf 129205167055019) (lf 14698569875) (lf 70926889492573) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 8120967253) (lf 140203773386943)) (node (lf 12013707411) (lf 8120639543) (lf 1153045214564843680) (lf 3473717)) (node (lf 981871590655615122) (lf 140200551866551) (lf 131407546245323) (lf 14630469637)) (node (lf 1368103) (lf 129207314784459) (lf 15906513073) (lf 15302008932))) (node (node (node (lf 1122439) (lf 128657491050586) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 1810525) (lf 8658034785)) (node (lf 117108257235091) (lf 136901614280857) (lf 1603340847750348836) (lf 3457347)) (node (lf 10805829783) (lf 11806492700915523780640) (lf 13429788191944845393964) (lf 10201653272)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 135255098540210) (lf 123155503644696))) (node (node (node (lf 1286277) (lf 136354877866086) (lf 1286277) (lf 1286277)) (lf 12550824083) (lf 139103322218653) (lf 3227907)) (node (lf 100615985504407) (lf 105015911211163) (lf 135805189808295) (lf 3539303)) (node (lf 123705863938201) (lf 15369543875) (lf 139104127590573) (lf 15033491552)) (node (lf 8560081976655523119240) (lf 8781650092566125297862) (lf 140754200363192) (lf 139649252048936))) (node (node (lf 1695879) (lf 11437260579666835849238) (lf 140202833862863) (lf 3211535)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 15638257833) (lf 3219847)) (node (lf 55528894341157) (lf 15637995717) (lf 131407411994831) (lf 11275477032)) (node (lf 3288703013) (lf 117112149942421) (lf 140754468831452) (lf 128655075131446)))) (node (node (node (node (lf 1597603) (lf 139652204838996) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 1794139) (lf 1153061708313116862)) (node (lf 14161207443) (lf 66524279119913) (lf 15369789635) (lf 3408183)) (node (lf 10805813403) (lf 140200551833759) (lf 131407411962059) (lf 15301910628)) (node (lf 56628540137507) (lf 129207314768067) (lf 1153052362330144976) (lf 15704662122))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 11879702701) (lf 123709890977997) (lf 17249067257)) (node (lf 117108525703317) (lf 1116994424628740248) (lf 130307497435301) (lf 3490135)) (node (lf 12819095707) (lf 15235326147) (lf 15906726061) (lf 12080701492)) (node (lf 89462576903014139050622984) (lf 6375989323) (lf 17114783975) (lf 139648178307096))) (node (node (node (lf 1679517) (lf 138554169589866) (lf 1679517) (lf 1679517)) (lf 1387139475112755220) (lf 8265136760400524181660) (lf 3482023)) (node (lf 819742003734659206) (lf 846779546229620890) (lf 9076843046387410583718) (lf 3309935)) (node (lf 11208532131) (lf 15369609413) (lf 69826438291535) (lf 15436144742)) (node (lf 96218878664867) (lf 15101206733) (lf 1024059) (lf 119858847760436))) (node (node (lf 927837191354318982) (lf 7010591510958326464662) (lf 1008928926708908190) (lf 3227927)) (node (lf 828750302635278472) (lf 1135011022429913260) (lf 16712016101) (lf 3383707)) (node (lf 99517413499043) (lf 14027366537) (lf 140203773452495) (lf 12215001142)) (node (lf 11879686315) (lf 120960574963860) (lf 139104060407996) (lf 116560715481146)))) (node (node (node (node (lf 1122437) (lf 15435874390) (lf 1122437) (lf 1122437)) (lf 16040468655) (lf 121510733373595) (lf 70927023841377)) (node (lf 1220629) (lf 101717107974313) (lf 15504007331) (lf 3522871)) (node (lf 10805813397) (lf 1144019321196232862) (lf 1071986469458690218) (lf 15704563818)) (node (lf 127004935774371) (lf 7315628109) (lf 1153052362061512880) (lf 16912621692))) (node (node (node (lf 6198790635083801870468) (lf 138553498501216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282405043) (lf 139103053766869) (lf 141304224751841)) (node (lf 7822230220957683957892) (lf 105016045559987) (lf 1062975421309026468) (lf 3375461)) (node (lf 14966841503) (lf 14161633475) (lf 139104127639757) (lf 12483354682)) (node (lf 89464347826477860678565896) (lf 14966989007) (lf 2039929) (lf 11274993704))) (node (node (node (lf 385041) (lf 139654889193596) (lf 385041) (lf 385041)) (lf 846777897163571348) (lf 9298167940976408625308) (lf 3211529)) (node (lf 84626873552489231146975240) (lf 8389107771) (lf 66527500755045) (lf 3375481)) (node (lf 12013854883) (lf 1630279) (lf 16040943823) (lf 16644104312)) (node (lf 129204227498147) (lf 14698586323) (lf 876635) (lf 128654940913716))) (node (node (lf 663569) (lf 9076653869361651826838) (lf 141302345490653) (lf 3408169)) (node (lf 120407194837147) (lf 1564735) (lf 136904835899561) (lf 1187973)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 17248936173) (lf 14228267092)) (node (lf 11879686309) (lf 5839052823) (lf 141304358953183) (lf 125356808634426))))) (node (node (node (node (node (lf 1335429) (lf 139650460008506) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 8120967255) (lf 140204310388959)) (node (lf 1543675923) (lf 66524279136309) (lf 1013431976714698912) (lf 3375413)) (node (lf 120409073901723) (lf 8523341855) (lf 16712016041) (lf 12483338298)) (node (lf 8412526037914533249156) (lf 129206509478091) (lf 17248919785) (lf 15033171985))) (node (node (node (lf 188423) (lf 123159932829786) (lf 188423) (lf 188423)) (lf 16040452263) (lf 999920078253801626) (lf 70926889590881)) (node (lf 46732801187861) (lf 136901614297241) (lf 1603340847951945796) (lf 3473729)) (node (lf 14832607389) (lf 11806492702015303909424) (lf 68726792478821) (lf 17046741118)) (node (lf 127005875298467) (lf 14832771277) (lf 1859795) (lf 102264782405656))) (node (node (node (lf 1286289) (lf 138553766936676) (lf 1286289) (lf 1286289)) (lf 12282388643) (lf 139103322218709) (lf 3187075)) (node (lf 84023517438318590189256710) (lf 103916399583387) (lf 1612349146718330918) (lf 3408231)) (node (lf 6509830169) (lf 55531042021443) (lf 16980484301) (lf 14630469639)) (node (lf 101716705222793) (lf 14966972615) (lf 1153058410315186360) (lf 128654135607336))) (node (node (lf 1695889) (lf 1396149973103861798) (lf 123710025195727) (lf 3293453)) (node (lf 101715631349909) (lf 103916399665309) (lf 15638257893) (lf 3506553)) (node (lf 1351717) (lf 127007486173379) (lf 17114718415) (lf 10200743953)) (node (lf 129205167022243) (lf 1744981) (lf 14020102025498287898684) (lf 12214517814)))) (node (node (node (node (lf 1597575) (lf 128657088397396) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 6510256153) (lf 1153061708850118878)) (node (lf 14161191059) (lf 66524279136297) (lf 1153045214430625952) (lf 3506485)) (node (lf 1286173) (lf 140200551866543) (lf 131407546245291) (lf 14630821978)) (node (lf 56627600613411) (lf 120410416439491) (lf 17248886993) (lf 15435874321))) (node (node (node (lf 1237127) (lf 136354072559706) (lf 1237127) (lf 1237127)) (lf 3288719401) (lf 68725987057755) (lf 141304359002361)) (node (lf 117108525670547) (lf 136901614182553) (lf 128108474425541) (lf 3391829)) (node (lf 12819112095) (lf 1450199766641705027) (lf 15906726117) (lf 11274616839)) (node (lf 8486322024707362447494) (lf 15906611405) (lf 17114800375) (lf 128653061865496))) (node (node (node (lf 1417349) (lf 138553901154406) (lf 1417349) (lf 1417349)) (lf 1482805) (lf 139103053717709) (lf 3350935)) (node (lf 100615985488019) (lf 855787295844221098) (lf 9076870068535266394310) (lf 3178861)) (node (lf 725166411895472272) (lf 117111747289283) (lf 9298226494919463764140) (lf 15301640199)) (node (lf 8560118005452542083208) (lf 14027448525) (lf 1040509) (lf 100067638165556))) (node (node (lf 1433759) (lf 105015777091735) (lf 140202833862815) (lf 3244303)) (node (lf 720660063086346376) (lf 139100905971885) (lf 16712016103) (lf 3391869)) (node (lf 95119098552483) (lf 13356277897) (lf 131407411994799) (lf 12080021521)) (node (lf 7315267629) (lf 121510330671253) (lf 140754468831420) (lf 136351656640566)))) (node (node (node (node (lf 873787397950718084) (lf 14630469718) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702699) (lf 122610379350227) (lf 1148553160883421374)) (node (lf 12013756563) (lf 3825541145) (lf 15369789603) (lf 3424567)) (node (lf 10537361557) (lf 860289795624386718) (lf 131407411765419) (lf 15435874309)) (node (lf 56628540203047) (lf 981897982156300482) (lf 1153052362330144944) (lf 16643981329))) (node (node (node (lf 9739988966106397196292) (lf 126458870415456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879702697) (lf 139103322218715) (lf 141304358969569)) (node (lf 117110136316053) (lf 1116994424628641944) (lf 1062977070778040516) (lf 3318163)) (node (lf 14966579355) (lf 13624729795) (lf 139104127639781) (lf 12214255623)) (node (lf 89464347826477860678582308) (lf 7449731143) (lf 17114783927) (lf 98967321215016))) (node (node (node (lf 1679533) (lf 139653681234026) (lf 1679533) (lf 1679533)) (lf 11363464596172608667668) (lf 9298167940976811344028) (lf 3514795)) (node (lf 1253401) (lf 855786745484361882) (lf 9076870068535266164902) (lf 3342703)) (node (lf 11476967587) (lf 15369674949) (lf 13503584176538449985582) (lf 15704342535)) (node (lf 102816082665643) (lf 1712333) (lf 1040491) (lf 123157382692916))) (node (node (lf 139273) (lf 9076653869361651925158) (lf 1144037465621381278) (lf 3490073)) (node (lf 828750302635262088) (lf 1135011022429913244) (lf 1908965) (lf 1089543)) (node (lf 125905692565667) (lf 15637979273) (lf 140203773452463) (lf 12482723857)) (node (lf 11611234469) (lf 117112082825364) (lf 1153060608667254972) (lf 12482953274)))) (node (node (node (node (lf 1220741) (lf 15704342614) (lf 1220741) (lf 1220741)) (lf 11745452199) (lf 122610245066907) (lf 8658083965)) (node (lf 29138736029715) (lf 101717107974297) (lf 15772442819) (lf 3350935)) (node (lf 12684894365) (lf 1144019320927797406) (lf 1071986469458493610) (lf 16644087928)) (node (lf 100617059377319) (lf 13758980293) (lf 1153051262549885104) (lf 17046683665))) (node (node (node (lf 237585) (lf 139653010145376) (lf 237585) (lf 237585)) (lf 12550840499) (lf 121510733455517) (lf 17249050849)) (node (lf 1237015) (lf 105016045559979) (lf 1062977070777794724) (lf 3391845)) (node (lf 8191210140627843104918) (lf 15235375299) (lf 139104127639725) (lf 14227767303)) (node (lf 101716705222823) (lf 16040730831) (lf 1693423836756508728) (lf 119858042454056))) (node (node (lf 647185) (lf 828761849185206420) (lf 1826911) (lf 3227913)) (node (lf 88520954929301) (lf 4094074925) (lf 57731273498665) (lf 3408249)) (node (lf 15235080355) (lf 56630687883331) (lf 16040943791) (lf 16912449543)) (node (lf 129205167038635) (lf 14295916739) (lf 876603) (lf 136351522422836))) (node (node (lf 1187977) (lf 9076653868811560468630) (lf 141302345490641) (lf 3424553)) (node (lf 102814874558611) (lf 4228341815) (lf 15638241449) (lf 10201636888)) (node (lf 125906229469349) (lf 127556637982856) (lf 16040960177) (lf 704529)) (node (lf 12685025453) (lf 1540282755446259734) (lf 141304358953151) (lf 126456320278586))))) (node (node (node (node (node (lf 1597573) (lf 14227783764) (lf 1597573) (lf 1597573)) (lf 8707709976289488486564) (lf 6510272537) (lf 140204310388927)) (node (lf 10134659219) (lf 3825655849) (lf 1153045214564941984) (lf 3391797)) (node (lf 120409073868947) (lf 105015911309487) (lf 1925227) (lf 14228168788)) (node (lf 8412526040113556504708) (lf 120410282221763) (lf 15906709713) (lf 15033573472))) (node (node (node (lf 319495) (lf 125358956118106) (lf 319495) (lf 319495)) (lf 16040583343) (lf 990912328639266970) (lf 8658067577)) (node (lf 86321931657363) (lf 101716973658265) (lf 1603340847951945764) (lf 3522881)) (node (lf 4228112407) (lf 11806492702015303909408) (lf 68726792429645) (lf 1187975)) (node (lf 127005875364007) (lf 15906513101) (lf 1859763) (lf 116558433779736))) (node (node (node (lf 1417361) (lf 139653278580836) (lf 1417361) (lf 1417361)) (lf 12282388627) (lf 123709890928797) (lf 3195139)) (node (lf 87421443301523) (lf 105015911276715) (lf 1612345848116068390) (lf 3457383)) (node (lf 123705863954589) (lf 55531042086981) (lf 16980484269) (lf 14630838362)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 140754200477880) (lf 136350717116456))) (node (node (lf 1302663) (lf 1396149973103861782) (lf 140202833862875) (lf 3326221)) (node (lf 101715094446217) (lf 139100906021045) (lf 16712016103) (lf 3539321)) (node (lf 29140078370853) (lf 1035941177349128326) (lf 17114718383) (lf 10201735192)) (node (lf 837765199746654370) (lf 5704818709) (lf 141304224653533) (lf 119858981978166)))) (node (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 8120868889) (lf 1153061708850118846)) (node (lf 10403111059) (lf 3825639465) (lf 15504023779) (lf 3522869)) (node (lf 4093878293) (lf 140200551866527) (lf 130307900334251) (lf 15033475168)) (node (lf 56628003282983) (lf 129206509461699) (lf 17248886961) (lf 15436226662))) (node (node (node (lf 1368199) (lf 138553095848026) (lf 1368199) (lf 1368199)) (lf 3288703017) (lf 68725987057749) (lf 17249067261)) (node (lf 117110136283283) (lf 833265998702641304) (lf 130307766132933) (lf 3359063)) (node (lf 14966595743) (lf 13356277955) (lf 16980484331) (lf 11275395112)) (node (lf 8486322024707295297670) (lf 8707854109071898132676) (lf 16712130791) (lf 136349643374616))) (node (node (node (lf 1679493) (lf 139653412798566) (lf 1679493) (lf 1679493)) (lf 1387141674337476644) (lf 139103053717661) (lf 3416479)) (node (lf 711652314142883974) (lf 855787295844221082) (lf 9076870068535266394278) (lf 3309933)) (node (lf 1008894837821505680) (lf 125908377182403) (lf 1957999) (lf 15301927012)) (node (lf 8560118009301034123400) (lf 1712335) (lf 1024107) (lf 102266661453876))) (node (node (lf 1695903) (lf 105015642742935) (lf 140202699612367) (lf 3293455)) (node (lf 828750302635278484) (lf 139100905971869) (lf 136904835915945) (lf 3416479)) (node (lf 99517145063587) (lf 14027382921) (lf 140203773485263) (lf 12080783412)) (node (lf 4094009381) (lf 120960574963908) (lf 140754468700348) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 15033172054) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 122610379350219) (lf 2105473)) (node (lf 14161240211) (lf 8120639529) (lf 15772475619) (lf 3473719)) (node (lf 12684861595) (lf 1144019321196298414) (lf 129207851638955) (lf 15436128358)) (node (lf 96218610196643) (lf 1053955576194228418) (lf 1071986469257216176) (lf 16644186232))) (node (node (node (lf 9740061023700435124228) (lf 128657893703776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686313) (lf 123709890977949) (lf 17249067233)) (node (lf 117110136348821) (lf 1116994424494424216) (lf 1062977070778040484) (lf 3490145)) (node (lf 12819095703) (lf 14161600707) (lf 130307900350669) (lf 12214919222)) (node (lf 89464347826474012186542088) (lf 14027448523) (lf 16577781943) (lf 100066832859176))) (node (node (node (lf 918828892453732484) (lf 138555109113976) (lf 918828892453732484) (lf 918828892453732484)) (lf 103915996881045) (lf 9298167940976811278492) (lf 3547567)) (node (lf 2214797335) (lf 1548349) (lf 9076870067985174806694) (lf 3482023)) (node (lf 12013838499) (lf 125908377247941) (lf 16040943847) (lf 15704580202)) (node (lf 129204361732267) (lf 15101206733) (lf 1040475) (lf 125356405981236))) (node (node (lf 270353) (lf 9076653869361651925142) (lf 1144036915530023070) (lf 3440925)) (node (lf 1269787) (lf 1135011022429847708) (lf 15638241449) (lf 1106053)) (node (lf 125906229436579) (lf 127557309087940) (lf 9372022478413690945710) (lf 12483436602)) (node (lf 12684992683) (lf 990909030104334484) (lf 2089087) (lf 119859250413626)))) (node (node (node (node (lf 1351813) (lf 16643981398) (lf 1351813) (lf 1351813)) (lf 12819226795) (lf 122610245001371) (lf 70927023808609)) (node (lf 46732801122323) (lf 136901614297269) (lf 15772442787) (lf 3375425)) (node (lf 14832378013) (lf 9371806279240076607646) (lf 1062978719843958954) (lf 16912449541)) (node (lf 127005338443943) (lf 14832738507) (lf 2023651) (lf 17046839422))) (node (node (node (lf 368657) (lf 126459138850916) (lf 368657) (lf 368657)) (lf 12148170915) (lf 139103053766861) (lf 17249018081)) (node (lf 47832447000599) (lf 105016045559963) (lf 1892455) (lf 3457381)) (node (lf 1318945) (lf 8338874188302428700867) (lf 16980484325) (lf 14228185172)) (node (lf 97318121824393) (lf 13893198023) (lf 141303956299961) (lf 123156577386536))) (node (node (lf 9961593105864873607174) (lf 846776247694688404) (lf 53332690034775) (lf 3178765)) (node (lf 84122774184073) (lf 4094074909) (lf 66527500754985) (lf 3424633)) (node (lf 12013887651) (lf 56630687948871) (lf 17114718439) (lf 16912539772)) (node (lf 102816082649251) (lf 14295916691) (lf 745531) (lf 138550545711156))) (node (node (lf 1319057) (lf 1515577) (lf 141302345474257) (lf 3457321)) (node (lf 120409073885339) (lf 8523341883) (lf 2040041) (lf 11275378728)) (node (lf 125906229502117) (lf 127557309087880) (lf 17248936169) (lf 1187926)) (node (lf 15906250925) (lf 6510272597) (lf 141304358887647) (lf 128655343566906))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4f441b85d5107a173c41d85db104a1e1c3a5870f087e110402b82e91102168c44688a3114e227c30848a7913a10640ea82d091470c3c1868072913f04f441b85cf10761754317883c911b2204125874b0e1e092400a85a90b4604f441b85db104a173c41d85d5107a11bc1c684290592222e3178610910304f441b85cf1076176c412843f0f0e1c3c220805705d2175441e8881059a07e44444881827a20dc2e7883b0bb6209421f87870e1e110402b82e90baa20f43a5830f061a01cc44e88810bfa151c2f648818b9e20ec2ea883d10ff18bc43ec5650c1921be35e86c78dde1b720a8c0c3018205422ffc265098a1a5c2f8c6d70d8d05460c9819510de000209ec13d101621fc2f8883c827b222c41d85ff10fa07743c3870f027a0e7c2278056827b222c41d887f107a21f42ff85170a22078c0f281dd0f0e1d2c38785f30bd6223416082c5057a0bac00a805707be0e141ce85ab00e60fdc2fd80870156054409e487f911620ec2ff887d03c607940ee87870e961c3c2eb8881104a0e4c1c8838b10fe00540398057020e092c22088a08be30f942f885ad10b917c63c3887d0bfe0774387888b1076227c1758057073e18bc2f8489f911620ec43e85ff0a22227c445883b10fa17fc28a851103c607743c3874b0e1e0e7c02b81191146229c1878073078218bc30648a790fa17fc288888b107607743c3870f073e015c08c88a30a2a2296317860e911717fc43e81e303ca07743c3874b0e1e17342e8883d104a0e4c1c8838b10fe005403980571116041c125830f024a0b3a451c5a30bda17f416748a1859e04ec211488b8bfe21f40f181e50f0e1d2c38785cd0ba220f44128393113a0054335c107084517c643e85ff0a2a14440f1866b107617c415e88810c1e20f2335c7870e9617342e8883d104a227430645ff90fa07943a5870f0bfe169443f88250ba220ec33588a08d7f194c35f4883817e099a43cc19104c919ae387874b10fa07942ff887f110517fe43e81e303ba1e1c3a5870f0bfe19ac41e85cd0bae20ec4128105020e03fc03988790a76015c28c843f07921082335c5ff10fa078c0ee87870e961c3c445883b0ba22094082810701fe2274335887900ae108444cc3ad0a31222e44588991125227e31785f0913317fc43e87870e1e0464165853b113117fe2ff8429104a174441d852f111617fc21488250bae20f42e888891075220e41285d70ab220f2287c50f0b5517fe445887d03c607940ee8883104a175c2e8883d1076227c2ff88a18a5e14622ffc50d0bfe17b244fc5a70a1e17b430182ce912b0b3c2d1860e91071e1c3a5870f084e227441e85cd1076220c2208056911721f40f181e50f0e1d2c38782c5111620f444a883b0ba2209443f8429113b11c42378072912b222c41e887d057a1e1c38788951131226e327868704a1226631785590c1e225e2cf8518911721f416281e503ba1e1c3a5870f0b9a175c41d882505d6015c441c43f084e21fe1f183e1002921f63c3870f10fa21fc2d285a705a6220c445883d0b9a175c41d882505d60ba4213888f887e015a445c88310fa21fc2d382d305aa16943c3874b0e1e0c3c186866b00e6147444a883b0ba220942378428910721f443f85a705a60b543c3874b0e1e220441e830f061a01cc1c28391111521fe43e87870e961c3c43f883d112e19ac290888305a60b44124824b111e0052441c74b0f0e21fc41e88970cd6148428d887d0e1e2254446883b0ba220941c88073061a220c16a489790fe20f443e87870e961c3c18782d105aa16a4124824b002a223428f889510761744412847108512256175853a911b1e1c38783930712222e41285d110760bac174805690ff21f43c3874b0e1e17342eb883b104a21fc1c9888105a6220e124824b002922062e6883b05d6220a43fc51f0a760bac22082d30b52109a43ec7870e961c3c43f811710fa04140838879110e19ac41e85cd110620ec29d8880910f146c29082050742015a43ec87f022e1e1c3878825110e174443e487f8f0e1c3c43f810701fa20942eb85d1107a20ec29d88898c5e17b243fc7870e961c3c43c8889020a03fc43f801504920b34445851b0a4214ec1c8883b00e6173444648899112042c08c88250ba220ec449c52f0be5222641285d11076175c41e870f0e9621e43c380f90a76222243fc7870e961c3c08280ff10f60e4c29d85211076173443f48918446058a447c7870e960e4c1c7882500e6175c446c30d1079222e09987870e961c3c11380730ade0f0c41e88810b9a175c41d882501fe14ea443c8250ba220ec44087870e1e045c1748057073e221a444c5590a35221e41285d11076175c41e88858c5e17aa441c7870e1e17342eb883b104a0ba41c5805691031e1c3a5870f0a3e147424e849f002a041c08088250bae21fe41e866b8ae215bc03946618cd6192602186490cc121f629d883a8c87190c000487b893a0e4c28f4879893a127c00a487784ca1b6c43ac6f30d2121ce2ea883d0a7b18bc2f7453b8a7a14ec02b4871872211bc21048678b4e168c433486f80be191c375866a90db19ac02f486b8ca21bc2434c33306621462433c1a109a5219605a83f490c70a5c3db486186aa0fba3e6c28b05221f3242fc819080a20ca42ec85d10be201c202880a90bf102c200881690bb203c40f83ff1071) (ReplayFast.packedGroup 6 0x171c2e1860d04fe13642af85010af21e3c3b585ed05ae247c178876f061605a43b98191049e1bcc34849458bae1e0a469c5af11a5250e31c89418f0617443cd493f810601fc49ac63f0915179e2f38049008a24d422c464f89f2193a49ac4f50c9d179e49a84f50bcd24d6048808300fe0114024853f126a124449b8453127713d446d49378c7a122a49ac53f010602040228049126a123c27184b50b3a18f41aa8452926b14fc041808100c601942bb862f09ea16720a8c26702a20992336c66d00bd1ade35c86b69267004408386a6915b18cc3cb86370c0b18143c346ed8f2e1816202877e8a1f181428c409192661dfc048847b0c661e1c2028796812324d449b8933085602443b9850f0f2e13fc2da85c28a1f1e6c4a2850e8c9f020c03e88ac8a1f16d404180810b36143c36e864f0dda24ec16d87770616183a287c4d90b7a0a5c49f4091885602444998937126a1e6c041808112861e5c4a3859b0b32250436e864f0dda24ec16b82e105b6173c2e8876f0eee1e4c3c1823d07b6106416782d30c12143a4a3c9450f35250e3cd8943128b15642e787929287020c04084ff0b35250626c85bd051a24fe281876a927b0644134493b810602042f285cf0a4624e63c985590b3124d649b879b126a189c3cb4935926616b449a493781220194030843b088a11ca49ac617119924ce048806500c211d42188476926317343cf492b847a0b3a361c09b12551a4634886c304ca131417d854f0c1d24be057825e925b0ac405a82b492570d041fa40bb817616aa494c169094d23be4778690924f05a425445e7810602042cd85e70b2d2496273859a9247148c25249218322131234ac6e10d2902ee0078011094102463bd877f12421dec03e809100fe02ec079876708061dfa05dc0910efe1dec041807f00fa019439380450df6234423d892308061d9c07680bb002224942e185af06ce0dfa492c08300fa019439380490df613e41ac84ed06ce0de2491c2ab124523463bd86550efd02463bf877b012219561ff878681231dec3bf89210ef6117423d88d10efe248c03f807d008a1bec04880c9054a02ec07a4091817a1dfc041807f00fa018439380490df61dcc069800f0022021c047809101ea09fc156876b124a1a6432a86b307fa0d6c1bf84f906b20de2492c063008e09a4133819105f60c0c17e878f0f3e1ddc2d7860f05aa15a40f448d180fe01f40308727124a249c3cb88d101a20aac07a492788021dfa492c77f00c21c9c04380d3124223462d888d09247100c3b3492188021e5a046c0450df6023405d491f80c6018417388d106291bce3798684923b21bc25344d7834a135a48dc1a509a5246621a85ee8d4f0e5c21446578cae1a9a48bc29f0476096248ac0bf12270bf413346eb8322131a323c6eb0c8d1986330805e92230b64193465f85220b6412746458cbe010a321c6450c850bd6198839d06b10bce17a805105e5243e1ed8422921b17bc2f6844f119d242e0d081ce92130e9c1d184b4920f22741ca4905875a015c225854c92070ea41ac49018ac6166a47fc0470092020c2a6859c911f123c25c468f8882223a33fc4e9099d194e33f86530dc616f2338c68f0ce216f247ec3d9090523ee2ce821b0b2523e61aa83f891ef062c13248f58402015a479c2ab0b8d23c627f85c891df1bcc35d46af8de61aba476c20104b923ae2cf817d09ee12da474c54705da17b2473c3d91159239624885aa8ce3195c373464d80be193433848e38b4e146a470c29f0b91237e17385f291bb150402b46818cae1a0233ec6e10cf9236e1aa84b4919f1514467486b90d61a2246cc24306160b3a46bc6bd0cf52356111807291a7139c2e148d1853e171a377c6a10d0f1bbc34346bd8dde1af2467c54700ad19e643a86788ceb1ae433a48c9919216f2466c4ff0b85232e22186df86a20fba34fc6910de61a7a328c6510dbd232636f86e10d45231e1ab8056918b194c33f48c38abe1652460c54b00ad22fe2af860e917b18cc2e148bb87b2122a457c8af0cfd22e61c98428916f195c34748b58dba1bbc3438252853708ec14d82788d5b1bbc35648b38d7e1a2a458c89f0db522be36b86e2915b0d541c046c78d8e1a1a455c4e7115318fc2e148a78c3216f2451c2830322094c2638685113f1bcc361489d873e22a2446c4b9096e0eac2a180568bf30f1c2fc48818aea0f1c039487383ca1482300c5af0b5517e611380728a7b16b4319860c827b04f441b85cf0baa20ec41e88810a7a18042fc8881027a20dc2ea883d0b9e20ec2ed88250f0e1d2c38782eb05d2015c4398423084a16841c188a30c2921ce09e88370b9e20ec30085f90baa20f415f862f0c25180609e88370bb6209430080ff0f0e22042e7883b0e1e21cc1748057113e15142f54601827a20dc2e7883b0baa20f438787870bb6209444085f90e962274186862f112a183c2f582eb05d2168402b83a1084d17e609e88370baa20f42fc874b0f0e176c4128567113917e6440813d106e175441e85cf1076176c41287870e9617e430088a30786109415f85ee8bf3220409e88370baa20f42e7883b0bb620943c3870f111a21cc1758057114e16842fc842111530e842f542c38b520b0c21148a7827a20dc2ea883d0b9e222c41d488d827a20dc2e7883b05d221ce440813d106e173c439883a9103)) (q (ReplayFast.packedGroup 6 0x27be0ac81e693db19ec0da49db93b617641ff882284230bf43f841bb80ea01e40dd420d841a08440da49eb91a61c5a4f4c53f0e25279e24f81db0a350296052825093b7269c15c85d90f3e276c42d49e5801a002401749e388221ec24efc48f0a5a277a4f0c4910a7212ea4efc4e3096d27760b484e10ce319c412749db8632204a18bc5ef0bd60c5c21149d98a7617b24ebc3c111a10c6621d85ef0bd608141ed8655063227540908057113a109c044898693ab0f6c21d83f293a7155c26649d18a7e12da368c40b10b1010e29580430da1273e3c687510cc127360b486c2939716f436e86c38d7a1a1c25486c304a5272625c84b5040606020b3c167049d271e41e8823138b0ffc40949c389e612da4e0c859107a101441149bf8a7e26f6271848f11b526ee41d8857080a20822e3c5b1054a171a4dcc52f0bd51e0e3c1800d0012002c33749b78b5a23324dac811136720ec4d8c3ff104126be3fc89ad8fe626ae1ff87f493530a942e249a78bb2177c41849a5848a06aa3dac29705221ed2399c2d90e65268e2ec85d70fed26860eb851c878b0eec1e2837e933f0bf416d8324933b079446e499b826a042a4ccc84709c21f2a4cbc221044a058a4cac1e512e2146a4c9c9710a31264603883c10a421cac0f3498f8ba6173c3ff498d878a0d9a4c5c5d10b9e20aa4c2c985131321542928846930f04d40844985894a211a4b5c52509491bae3e5884f0dd61fc24a2c01f003a0972439c06b00ce11d240fc57f0b0a14623eac5d30b9a20123e8c139019d1ede1a883788e9f1d6c3a747a38272034a3d0c49909990a5614a87b705121e8214ac295050e1e8a3adc75b102e10243d547af87ea048c1f74743812210e43a147638ba2174c3fb475f83e6146a3adc40508221ea23abc6f7080a00523a9c66f085a1bda39fc00f04821cfa3a7c839103e101c3d7474b8faa1f4420287dc8e8f014c084472182aa1c823a1c417087a1cac02b473f815e1cee12e825b0402060a39bc4ed0b911cce147872f82d2093a395c51903f21482390c1f503011c6e26e8944802b1c2400a470d8e0e1cda382c7030e651bee390872e8def1c3c39546d98e3a1b6236bc7250dad1ae638d86b88d6b1c0435a46b38dfa1aca355c7170d551a76389869c8cef1bfc33b46738e0a19ca337c70d0cdd01ce37d80728057006c015403b803600ea00cc075003100de03a80368033008c00c4037804600da039c6f700e5003600680728017002c0394009801201ca00ac74300291cde39f80148e671cdc00a472f8ebe0052395c74b00291b663ad80148daf1d8c00a46b98eae005235ac73300291ace39580148d571d4c00a469d8e9e005233bc72f002919ce39d80148cdf1d1c00a406980d20052033c067002900c60188014805f00bc00a402b80560052035c06b002900b6016801480871a74021405f8d6a017a000c6d90001199e36c86728cbb1b6432e46638d721aca196c6d70d560cb2088c6770221017e337805e8087199c021464b8cc6010a000c64b0001025e24f8872812b025404b491f87c6247a499c3e3126523fe04088fe92bf0ab44b548bf8b6622fa494c5b712bd220626e8928846300c444040c5804a031201ac0790461006600c8034806f006401b49038042240a1b3c03106cd02e600e80b88473020411c414d80fe053201dc02b007517e601885f8819f00b406740d1805a03420d6c02f035906a601781a881a700b40694189803e06220a7c07f029d06be01781ae835700bc0d5435980420d620c3c01f030d060e00f8182830b007c0c24181803e0602468c39d11a10bd601082f4930713ec2e44981824a116c4bfc05505f125f61c8842092f70e4428f49798b2a0ef42ce456b8722125c2b5851892ef0e441e546e1807203d2344c6e10d1125d62d9860e92e704d416749718a6214cc02b496f83ba0b32334c66900bd25b6109821104c9199602186b50cc9238e3d38409100d191e32380008417238c166420984160824132496b8a0a172a4b4c15b02b20b324b3c1f5059925960f282cc92c70f642cd496186a612d246ec2d5059a045c44340bb8a86237204bc0970175257e0d0827486330f6c21d85ef121e0c5e2108205022e227402b427b863201b418b427384f6168c139491b893616dc48d495d889e113402b495b8892112c02b495980a60154178495782760c6a4aac4db0b7a22c42634953850e254617e8264929f18cc46948d5805e23524a6c567061a183a4a5c2350ace166a4a4c01d00420fd24a3c4f3097925160b4893f12511ba63ad80728677108c212833b072d19a63748668927f22cc12748d186620e5a45ec01d0242233a32ac01d00420fda229c30b04f90126229804908761dec3bf84350ca922b62d688bc809322b4024869189fe1a42024c091009122b622988ad087624fc46849358efe0ffc3bd48ad8f3624c449a85af012215a4456860c927f024449f49438ad2183249ac4e70f2616bc35485cf0f351aa631c85c28093020c03f8045009224d422d45518aa2248234dc6a90d35250631b848a923f004404786a68bcf145c16a4459812a0422229c091010601fc02280490bce114c49b84588e4f18bc379c55f0b6618322f3c5e70f2e250422286048d23020c03e872700ca0dfc1c0834906cd179e4a085e70f1602440238045128625143cf85ad0c22) (q (ReplayFast.packedGroup 6 0xc217865507b61c3247ac4110d651a862d086a10e11227e2d0860c8e470b3428d82d70a461792375c88f0e2d1abe23884208d43008400e8007000a000c20086a08bff06442ff852704fe0a0c4a2870085830b040f346a187ea1c32346c1e30a3519560038005000610ac21786550e191536313862b0df61c3c2a68a1e8d0b1acc05fc0bf0029035e09f80bd003a006c06b80ed0df916fe18182648a4f001c00280030b52149c2df468387b20e0233ac4e10cb705a448e85bc8cb304ec09a82d08c8b11ac43f464388da01ca255c3fb0956053a293c007000a000c29385e38db2170620080148b7f2524386454d88021c2229cc4090d65149e2d188cd0c7e149a29bc4030e1114a607a80f10256053a293c7090b52252438784c987fe1c1a260c3c1084d12ae096861087f704bc0a743b38a7214dc02b435f816a096a19bc05300a21532196c4ff07010c6619b83b906cd03de17682ef00ad00ce2d785b1104617042df859f04fe1e7c39289c5068200cc07b87b3055a0d7c42383530a7e0c062f685eb096e049447a40f78066271441185bf14ae1e7c39280f7134e2014486820f85d20bac4ae8057075617aa07bc319087617bc2f582e905d60eac02b409d81fe109a01ac4030f6500ce41189c50066211c1aa881310b616c43f885af109e17042df859f04fe0b8420187b3055a1f2c0c8809d02ca00d4127409d896e14b401bc5cf10a900d634586850be221d413483fb07fe20f42e783d9099221542a7852d0b2500ce42d89c5068216c43f885af104617042df827f0f3a1d841af82ad0f660b8405f803502d60cb4128868510ea027401b80330cb229041d88407014220f406dc3d906fd00de13f85b10b5e208c4e2834106be06c401b809c81430cbc1b3409d8b621fc413f85af104627141a0835f055a1ecc05f82e104a21a1443a82670602083c34486f10d1a19d42e085bf0f3a1d8439180a101b604fc0a28403107a204c04e85230a4e192407b83b110d9027617085bf013a28a2196c09b0146204c203883d144a04462e88830813b10ac2f285d10c5220c4218883c806b208c05f885b05c206c4427834104fe1e743b08723049e1a2c342868d0d0e1a2435f88750d5e19d435084ab095209a410782670a4614a429384c103260bec17e8301100a00d401b80a10c92191443683b101ee0274321832d07660ff207bc82304fe036c0a28403107a204c1ec83490b3a0d9c0e2837e814302840a180da806b0b84126865b0cba1924341810d0142050c01a8a4f065603dc2f1811086bf213c3f8879d0ec21f2c0c8816909ba27fc35d86c1113e21d434086eb098a09a40db835f12da030c05f8a1a938b16c43f8824d0b5e213c2e085bf0b46167c13f89c510b6293415687cb03222924170824f0d161a1446285f110ea099417d82fd100a2914423871b09ba148c0da84c50456153c2ca4a45897227240ba8721059a0b5408b82f8938b16c42d7884f0b8216fc2cf827f148a1f2c4e2880514a2148c29f884714a70b6438d4a518f96292442787f1032217b425a82d7108e093c26e868b118a17c45294a4b94961baa4e2c8230b7e1e7c3928a510bda17ac174895b12ba271441e4a51948a1f2c2d7884f04fe1e7c392852314a20b5c175871b1182211a528ca450b3e17042d785bf0b62168c13f8a510bdd29162d887f1104616fc2d185a104fe0ab45224a518a461fc4126884f0f3e1c943e581911492294442384dd11021aec360889f0d02294e3758a4b036d294625c88c10e4204641694a4982ca05a45284a45849a1e7c39287b3017e2914529880514aa1a4c13382fb1492295a52ac7b3148a09343cf87250d0e094416b85ed0bde295452bc403102529561fa895d141207e41694a5385fa0b64133889b91361a4a528c4b9108d29362d087b3148a208c2d887f1017e093413f885b149a1a1420188751026099c1fa87af05f6282452782fd1009293e2d182cf05aa07dc17c4a4d84fe0b841284a4b86b600cc1be4a4987ea0fbc504895d148f0b3c0fb82d4948b026c05183f51025290e0be84b69483099c10783010cd128fe097814c947b0a7c14e874e827b04f42ef87f89477174c51cc13d0ff128de3c3800b00121bda4e9c49713a528d614f8274841f099c1078268918f0fcc1fa8125118d28ce01c837c946313842de4a2f8016003401649dd85262772516c557099d28ae00e802107f128a61ec848c944f18f42f546c78c7a17ba04fc6c704a1000604f8000944b0f6c21883f29447008c013874d144305a40db48c18a92230250ec1bb02d21e22048c0911439287e00e80210e0e11141fc409180fe020c048848c943b01fc041848a943719a432c801893b710c44ed418d831a1312062c0c505721f524edc3db10c103162ec89db10b618e42ec89c0810b02140624a19873a109a50bc5b111e121ae4358250942b16c415288f0936326c44084a138b5e1cda508c987084d282e5058420941f14b425a49d189c6123c4e84a0d893e16aa505c135084d282608a80890171281e26f819110ef21dc2de4a058a6a17ca4edc2b90faa276a501c2db028a0c9a3b7c76f0012003400586b49403047c07a493d817a24f24ffc4dd095127f6005867693f7002c36c49f9880a1df24fbc355097927d61ed83f293e710143ac49db93b6176441e49a98b6226a24f8c491096d) (ReplayFast.packedGroup 6 0x1c1c3bf470f8e2e1e5c387877e84ab0b5c12a472386660d6238bc7170c7218cc498879a8e3b041c21347178b3e2332389c0830102148c29289388127024c069470f880a1e1c048c63701211c2607a80f3010e034a26ac59f09a91c1e20287870e031c040484703816a0fca380c63d0b9a1e6a37fc37f01420e0200fc279003e09da37ec1e50a3d1be611e82590deb0b8c17280568de3127c285820311220b9a375c24904961c12359c6150b3e146a356c5a3059e0b5409281f700ad1a8615482ab00751a5e1d6812500ad1a3e089810a8d0b19c42258327041a1a0e17485ec8ce317bc2f582eb04190bbe0a082ef0bdd19be275819f099d19563b9800b0012003438246438c4e188442d46358b6e133c2668361034a00c2260c3db0982243a2ffc7670016003400486b28bcb0a04132431987020c641be420f90f2206a001c003041d03de00180f68bc7000c517456d800623021d9c0030765153600189d88603000c180453b8006231a18bc003062d14de00189e48a4f000c4ca44ab80062672034c00300d110be001887287d3000c4c9439b80061d0a033c00300cd00b6001802c80d7000c035402f800600ba018c00300610d1e001895c8177000c05d43278006256a173c00311b90b060018970845f000c486422d80062412106c003119d063e001868e828b000c44640578006015a0a1c003110d0506001853a82570e741ca40d983ee0b0206bc1f503cd033e1428670809f096c12f82a90305006e31885ea802f0b842f24007892e155c2684005831e08342624003800e001400180170bc6005c3418007000a000c52240178006001c002870d1456005c36c804f0ead005e0018007000a1c3438480170c7e1a1200bc0170e1e101c37e82a5003502fe24b856d0d1901ce09880ce809f001c002800308621114027404b86b6255200ec4350bd5006e025801d003614a2027ca4f0df5013621083c90a31008630a857f0c21007e11181aa802f04ac38087030a4e012c00e8007000a013c001801f002e0bec17e83030ce61c94026870f04be0b9c37d8a4108b618a42178073009a04ac3808003000e0014381801705fa19cc293801d003e097c1738a410e0e1bec387862904ba0084378865101ae1c74155840d0d6501ce16b8527000e001400185e50b9e174429186b90cde156405f847108de01cc1f281e3083e147205fc6150b3e168439182c508450136381801706061c9431b8007000a000c00b804d0db21c0c18187250d42266a026c70306061c942d686351335005e010812b0e021c0c293804d0096007400380050006007c00b861704ba097c05f871d055219dc06c86fb05ee18a430e870f0e4a234c32a85ad129a1aac2ff854f0a7a11ac32140d9800e000c0028527003a007c095870104ba02fc38e82ab0d660364524870e81b302fc38e8a1f02561c04293801d003e001c001800504ba0aac29b86b2817f008400b8007000a000c2a6402182561c04293827f1289005e09587010a4e007400380050006007c05f86930d2e1a5434d86bd0d5a17c435186e701ae1c7412e825f05520aac16b86770d660c9c192822d045e05040a281430e1e12ac31f865511a61aac0108713002e1a1438640178df21bd400b84c7098a0ed44368649068e12941cd80d907d10086010801f09e62712342ca1b1291035e293801d003e04ac380825d000e001400185bd0dd61bfc1538a550d6502fe3818007000a000c13380d70d46194434286d902561c04293801d000e0014001801f04ba02fc37e82a70cee16f4375c4e10dd61c4a05fc703000e001400180be8d0b1c0c133812b0e02149c00e8007000a000c00f825d05561a12264c63911a5035e381826702561c04293801d003e097c16b80d6895704ac38087030a4e007400380050006007c12e82a90cee064438b82dd8c7e234a095c70902561c3c2558725000e001400185cd0df6175c33789a70991059e16e816683d707ac19244ab8006001c0028a5d0e1a1c24095870f0956101436c44ab8256294437e804b003a006c00185ad148218b42558a5894bb1c2409583ff0e1d296e27584ce949b078c16a40d781ae0c9a095c007000a000c095801493d7089c18e499b8e06149c0258007000a000c17d82fd0c22183c339846b08da119c4cd43e583c60c3416a412b87ca04ac39289b78c6a26da095c007000a000c09589e98b9a1bea095c007000a000c09585d70cdd04ae1f2863b0e060c0c00380050006294437e812b055a19dc14089e904ca06444f549e98c7610d42f58a4d0d261a1c127816913d1296607680d30f4604dc30843e587ca1c1c00380050006100436c40a585be0292488c28105fa24421f2c007000a000c1f28a1f0df628ac2188a4e8257007400d800301e203d409580d294af13bc2e44a5588120052217c70f000e0014001842e94a3000c003800514a200524cdc99b00e6088416a4a5194a2101c3874a518e1229442018a1e94a3000c00280070df61c2400e84030e1a2894527c5d10cdd2936003800500060b5c17086fb0c7617ba524c4070e1129161ff80149483012c010801d009e0fd451583db08ad286e2d088cc8d071c3c27f8682938b12e43a9c59f0b851bae010801f09b2137c375442f885e1d4a341c02100361a0a4d3c021003a10ec48ec3db07ed1956010801b09b21a0a217c007000a)))) (q (q (ReplayFast.packedGroup 6 0x159c45240b987ea1ebc05c4a7189e20d844334a6f854229ba4c9c573132529be1898a6d819609ca52dc55f14b529ae1c9851894d308642cc4a678012003436b4a65879204ec113800a94c7166c2c981ff0471298608e814c94bf0034004800b00292976315881686af015c1ab83ee94b3110c1f94a5782ee097252ac1a7062209d2529c30b0c291e6e234879a82b7056c0ab81ca82c3147428c816103cd2946058825a949f06842db82789493015c522c58f0b0a081a51fca3f084529061ed890f147f108407f838b00ad1bbe377824e92df0ba44b74725888a1c9251ac50505461722517c48d147e120a50fc5dd0bb61fda4fec22f13fa287a515c4ff1159287e2f685eb089a03da50dc1710971280e2f785eb13fb151407b49fb8ba61fd24f7c3d90b3107860f0800a93cb111400d499b87b620544cd85df0fe927662d088a4939f174441049c585d6269e1748056934b17bc2f582eb0ad9266e4cd882307b6175c40a499b933620844cec62f03e208bc174834693370f6c342c5d1102907c6317867083df18f434241ed83e207b20f5c1ef03d521861658860917b156c2ae8008907f20fc24e849f0ced20fe28c851f0442156c49247c181560fca34bc6970f82137c41f469789b613843e14045808a1a5a350c0450d411ab602286ac8df3011437c4685808a1a12338c0450ce1000e022800281ef011407b45e3808a178a2b6c0450ad90ece02283b28a9b01142a64301808a0c0229dc0450a750c5e02283168a4f011429344ab808a12aa1f4c04507d1002e022800a80130114004400d808a00321a3c045068d02ee02280ba864f011419342e7808a0b9a160c0450581192e02288bc845f0114117422d808a08b2106c0450419063e022818e846301141184145808a051201dc045007517e602285f880af011402b4143808a050a0a0c0450281043e12782530952043c1cc864a82d7136c0b584a703e2093a4cac4e90ac2264e1b18454932301140328009001a002c018845492e7136c25249718a5e14724aec045087a10e402b495b8b520f741ef825d02de00b249ac0b512692526101825e928b011400689fa8dd3011423784710dd124e62cf85a107591bd602286f4926b0d7c12e8201024a0bda498c0450282146a492c045001a27f2337c0450b6e09e4269866f099d1aee08c8714864304ec4b941b58506064426e816909521aec36088750d0222dc13281b50642093a486c5a30b4e134c3d082250351110e0228443088e015a088c9050222216a482c5cd0bae20ba47fc51f0a3208840f348f3808a002c004800d0ce5235628c88d50a39181e2cf86070a310546145815091c301142ac83e90a3a183c46ac49f10c3087c0f342ef808a0bbc2f546438c86215a1d6c04506aa218425a84b90f5e0eb41018056912316bc52b4873877e0cd41ca479f80260e3c0f4479b808a0e2c02b843701f6108a3cbc5750c291c5609887148f1f1394267464f8a06193a39bc737008a071401d478b818e019a3c3c1f304711dfe10082cc8de301141c9838b01fe041c02b86f100d11dde1cf83968ee71fec0b487b88ed704dc18a47678852108408c81088e37014422d4715811e0422389c0450012178a383c2f50852108408c83a908b51bf609082f88ddb0c442b8860e8d230114005800d00121bea33ac37d06fe0e8c1ac466f826e17e2327c039039d13561128064881b10343d44065808a0192268c045022a015a22ac4d509a11146228805308a9181614986748a6f18a450144ef8e2a273a0e3c28f14a5059e147816682ab0f244c840d98ac619ba06bc49f0df900ce2d68032812708744f7409182be0362046c15501ad020e1be83b907010206022800b001200343554073811e01ca03fc0ab013101f602288d480cb002c29b4045808a1e2c04887870c0a1e5c327893480c70b84030c281049d012605a82a704b9011e18185e4808b13bc3cf86ed0c661bb402284ff01050116277879f0dda16b43bf876711e61bb4277879f008a16b438385ab0efe1d9c03f807d00c2011c2e3809301d9011e37684ef0f3e01242f580450b5a1c1c2d5809100c2019404685c307b615e44484045808a13bc3cf86ed0b5a1dfc3b3863311e501160e386ed009213bc3cf862d0bde0b5c2f5852300ca018c030876f0d221dcc2518047008a0a0404082f0838f1bb4277879f0c661e6c389806500c601843b786910ee61bb4277879f0946011c14082e10ba61ddc040c249030e02043b5871b10e61e3a040c6ed0efe1d9c040807d00c60ab40e381d091bb079428d48cf833209d2463c2a7016a1b82389c4ef0e261e7a460c5ad0e9d1dfe0488787080e1dfa041c4ef0f3e128c04180810b36156447f489b86920fba448c473113d21ce31988728cff16cc2af867e8ef714042e446918d221bb239bc32d01420dfa348c5b101221e1c3bf840707fe1d9c3bd82a50e6e1a423c9c5b111c11c0611d8a348d970a5c51845bf8d961a6c2df46ed8f2e1816048860489df02443c386ed009217543c985cd0f3618e44dc41c789de06bc0e3409181221c043cf488d854a1722135c28b04d5221e13b89a504e521ce04180810abe2492051c28901460b8444d88728cd70f8c33548738606220a3a1c39308410c9619c836683db07b419247258c6217ba38bc10705a51c3e29284a68e0f1c5c3cb870f0f3e) (q (ReplayFast.packedGroup 6 0xc3410f8307153602fc56c8adb0b4e041c1c582d30f821bd41f980ad00ae0ba427f8503100e2b1456fc5cd10b12b162e68539904610243d9401595ae2aac1ed8087059209c43a1866b1482243c034806b03ba0afc00a84ff0a0625145628a45030a1c0c29c4ac591fa2b1256ec28b0b792b5e04382c904e20bd4524871d15ae2b6456d83c9001a13fc2e04adb8a3214742d282cb084d2b66113886900d12b5e21084250b4a0b2c28f408789ea021a4bec3e312fa0022569c13300ce0f8c2114087810e09c41648ad315560c6c13882c915a62aac04383db10e2003400481c308ce2b5656284ff0db12b160068ab980121d5a0e1c3db1572108a043c27105922b4c55583db00e2089c10f821915362b44434859f0b4e0e2c03483710f820fcc08a80af015a243c56a8475010e14140c28a2f0c762b12043c3db07e6289c13d8087015e086410f822304f22b140e182b695ab02bc1ed87c10432087c30184670bd62b140c285050e9d2b4e17a8a4915a21d1c559842102aa0f24391805511a91d1e17a8747001a109c1ac85a500aa23fa568c22713422352567c66b15821082566c00907821c761f1871c8b831b642e0870c957b216455e85bc925f09044974abb87461194533800d00122aec3484acb90ba119400680091593297c200870c859313d4164420f8fca083c3dd4ac78f6a16f2562c0af015a0bcc10380569587204c553c82308022162136c0ed04da03d237cc0c510091286038831485931be4553827114f6041c56082bf0be60b245558ac309420c741a4806889430f6c210830d156a119c304800d0b5612843ab84e70dd12b0e1858a8695832344198806a957f08ec12e47738ee61f3a55ec7f1050a1f8255cc11507e52abe153825a954f1be453d8133151704544fa458f8b1e140c0c282f3040d1be637c82f5155e2a2c2f5860304e218f455c83e1154d2ae617a8ab907c610ba55cc427020e10ba557c271155e2ae255dc6190db12ae655c8a8692d721bc4b54ab985ea292455a800d00121c3452f840109fe2512557c6f905ea09c41868aaf084e0afc2f98a86952f0a4414087ec8df309c454b82f514921be418d4ab789fe1e9a37cc2f5156a1d1c37c4ab588de1084559c3e107c601aa37cc6f9084a003400484670e1a00541ff8a368e8f0034004874706b12a5e03682f504e22abc54b842115660864113807106e22ad242ac8550bb217543ff4855900a177442a4ab58b3218f423a4ab38c0617aa54bc2f504e22abc54b8420822b022408a4ab1931e200c2ee8852952f086411383710b32180c54b4aaf87c20f8c0344aad9022102c41d4aa9902210044104a1190061f7c39987c88983014c02a82f684e309c45088aab00162aa42604aa185c21f5a260c4c1142229ec15f85f304e22aac55044c184e2284455584c100152aae09d8133121d13062608aa9893e2a6a260c06d14220f6c00784c114f5284627a8a10954b077c0b14aa3861a0c3c0054a11942209c4009835905ea0154551813b00160c340ef807d04922a9446f8aa902c6140c0c44aa98b4a2a9e2f982bf084d2a9606b8a86930b216c423898515212a8e06b8a8b084a0414550c00b061a2a1e01b8a86953f1b2c3dd4a918d961f2a508c013001e2a442d284ad06b20bd40298a1108412a4627a8a90953b1f542ec88029537089c10f851a9533119c42e4a9184e20dc4009835905ea2924029800f0016042411384250a322a4423a8a27152f1f54543ca8710b52a5653e881295272a1442c4a91801e0424212800b0432089c3018598949304ec09984248c370c4c188800a89830fcc08ac11502110e8e30d88591492216a138c3a304e201bc00784c1021204544fa4a8d8b56058c2da81ac874713d41d14a498c4a20f21d1c4ff04e201bc17a800f00260d64029810907451be6237842487471e9c212427180e209241d184c107b60b2c37c8495096213dc27181630b5609c40d646f989fe1be242fc4a912d61f6c0b487c48df3140c1d184c1057e29241e080d70df211941ed885e950f1734548485f8682136442f461b950e186c42b4a878c32187c41d4a498746130415f85f30df203fc16583db09b210841c18391076e015c2818a870906185c5248173151a00dc548c5d510a52a3642c87cb10aa216c42387e10a4a1812543c34110bf17cc1f9885f0c8729dc321485f93822a1454387b50e96217c2de86dd0d7a12a40b485cd0f912a1e05a874e950b1754428498590de261237cc4c101fe0f6c037801308de2a341c183b706ea140c37c892d8c6e120a37cc30b00ae053c1f9892d0e1228240b986f8874713fc27a83a294ff29fc40943a38f4e004c17a835907462a142bf8a86951f2084202883a951b11bc2b28a848c37186c41c48178472202e3208598900f211442687c90fde06d43ef46018936180201bc5cd006d1eae42f88428f4f119442e440d881a1eac3d3840710151eae1ff84030f55103640b840d100d2a2e21282bf0be52a261488a06950f120c42e4a8588420f6c1ac83a306d60f2a541c2eb00ad2a0602b838b07d104c609b813105a922c6098808f01a5131626d84c5116216f253fc40b107929f620088228e870f843a14a678016299a53dc3db098223442134a798b32164c10a81f309ee08e253bc6270c3a21622b4c5690c2929d624784e5075929ce017827c914b) (ReplayFast.packedGroup 6 0x22c04988c1056d024e281809282bf04d41f9410394160e2c03680dd121e04e4234809902be205a06ec0fb0206057c02b409389d2022c04986430faa1ea2049c08b15b213a400a809306a20fcc06e81e70afe116423482b688b32bac15bc0c50faa200a0f3c643068213640c1846908b2031440087fb0f721dcc3fe87b50b7a039643789fe81bb2b64045864309d21d1c00a809307e604d41c8835106e2070c23a878708b2079c179859f093e145c15b818500ae2914103848d145e08cc06e80e5110d1e1e2ae8a9d14cd079e321851b08b207840f381d70983178c34841e780ae079c056806888b302dc057805713ce2a7436b413588422bbc213409386b20bd402980550842109c09a898708b21c5400788bd11fe14742cf809304f9022e56c808b06d60dc44bb801509d21564481895d13ce140c46083ed10d213043d4878708e20e6c20b85a70a3a26840fa81f704be178a3c3cad906d60dc44bb80150ab2240c4ae89e70a0623041f680210c26167c2d1881f0a36106c0eb81f503ee097c2f180670132031c3a745e38012249447989450ede163e34e82db13b913062ac85b50e8e008423884171342178a045c50306e22b642ac808b0b3e146428d838b05ea0fcc0c185fb0b3208543c341838846070c268808902bf279c033408b86e225ec434858f0a06005456c84e90ab2183c0c185a7103e146c17a815f07e6022c35586770ce61b64382828b0fa1060e00a8ad9004211c428184e90b1e0dc44bd886906ea16ac24f8a7307f6060c158880a83072ba41ac82f500aa13042138183022a097a539c05306b20fcc05980ad052a1aac33b86730db21c143e8c2fd140d163e1b8897b0a0621a42c787478476091412386b50df619dc34e867305b6277436c458f802a2b642da802108e21564307850310e216ac24f82b70e8e0d441f98057022a109c3e885170b1d1f4638180af0fa229ca3a3c2f50e8e1474213821d0e2a09f215bc05306b20fcc05980b7015a0adc13b8275005a068c3894aef826a0452576c82108121ec24c2c643130a21622f1c0090bc6019413e4aeb86e2120a56ccad910a92ba6381874e95cb05a43ef4ad99562221456ac43b12052ae6237847115c529a6004810892f7119c31b8483118310c448147a99006215c3e487ef051a0bf4534458195721ba223dc4650795005627f8014859308f456a40f5843e08641034015802a0d2407a409583ba147a00ac095063e005204ac09501ea0cc4197837105920f8423d8429059621ec543447b812a03d4198832f06e20b2400a813b0f4e11ec00642c9861a0c3c006846f0aca0f2a07ac50301e90aee09d8ad881eb1ea41aa8015075213a41b8837501ea1ea44ae843b07da10f421883db012a1904164897b118216e418e8137020a04ec56c85810b560aec56ac249030916062d3849f15c90aee0ee85ab0a36160415d48c18612230255fc51f07221734533497b8862257411e86f504b6021c0fa82d3020a28f418e486990d220ec315885681eb00543d48431012a10f4187814f061625741f683a906ea25ec10081f50a0603d411e825b05a60ad445880ec92f7021c4bd497788de15bc4bb497b861603d628182b101e921a631386291071021e11e80868f53005439fc4f51205186e165842885770b1c15d8206857f0f8415f460b851a281a15fc01107260afa20ac43700ad025627a8094881f103c20087a8863f10d442e4155853a2afa04ac015012a182c09d841715a2055443483c90019055604a80150c16105c568813b02aa25741f6843d0862106420a8375027625ec27f861b08ea0c7c2178ae1013203243a7461b827611bc30d831482ab0ea4481872300260554006460b802a0dd41b88ad507da1cfc305497b83b6002c24f897a8c1710ec21884ff0c1609ea07ac0f50e9d182e305812d04da03143fc87a508222002572c09900cd1cfe00a809506e20dd41d4836b0ab221a41ac8431087a0fb421d895d12ee156429e861b0e7e0c543b58ae88e7f140c274855905f6087c10c8a9b0b32127c30b80690b1e1cfc13f8a690ba61f8c3fe8801140e1ee2534c7ef109a215c50387c88c370c4c188861b029e002451b894504da23d2305c60b06350b261138a68812b13fc1648375012a00542188ae507da0c6c09b8ae9825a2b9e076874e95cb0054164843106e2025421d84ff0c15202e384874e8c170864113880a812b00541648431012a0dc427f846f0c16180c09d8a6915c71ba456bc00d1573002c55c409585920f6c56c801507da10f42188375012a13fc56b4ae1848a091c0354ad795ae0c5215fc2bf08512b66037813311a210a256bc3131183053c136874e812b0054164837507da10f421883db00e201b4468814f0852042404780ed118213a404a4ab780e211d2164c01512060dc417a82c915ae04ec23d8ab7001911ee10c822700e204ec23a847b0b312b5e00a8ad585ea240c00882bf07c210a2562c80d0802207250cc8111042100442b42c980220afc1f084290276180c305846f14d2003215fc11902660422138c581040d005627a8014810f1bd412f4015810e2b5c1ed80150be60ba417582bf1432015a00ac2c915ae2aac0438015158a2b34138834913d327a436b42c995ae2aac0438015158a2b3416482710c1611bc233886915a92b1656b83db010e0b241388341044e))) (q (ReplayFast.packedGroup 6 0xbd4214801106e21c8c21781090252122c40f83a3152510be0458091075213d4281872305ea0d641f081830e0e10dc02b8095068213644c285cd1431100e3fa84030f49107e17f8210874728642e988bc86eb002c564408b89fe0d2404540e58aca184c2c683ca8117039400a8183004216d404883a908620fb421e808b0d5a0dd408288b1029e2b9a072c349012210ec1aa801506821364045873f0a062a1c21d8431074625740ee841f0b4e127c523810701c9107e21d895d0a3e106c0ec84ad148d060e27f8091030610d42584333836a1fb20c1c42f10ba060c2338a868307107c1998091082e1dcc0c184b190ba10be1a4841f8122005404583a9083e13d41ac441f8832257421881d9148e092c20f41d98492076416a441f80d22ae421743bb8b621c020c1c46508d20032048c4ff01220cc41f084210306119c1dd8090830702440c183310666013442a441d869a21643118838869b1884315883c8307024419883e1084e03fc0c1834d153210721a6c5f3069a269a20ec09106620f840c18a0b083a0d343d381ef08e91076048833107c2109c07f8183134e17ca0c1c0910306119c1ddc34910b90b161458862830702441988333009a2a1a0aec3bb07921662026c3e1141601343b9800c820716b4319894c812313fc081815d083a022c00a81830122108c47a82c50962190a048c015011610740ae81030306185c2f38091083e1c742138a0b00d20b1428e85eb0ab22aea20fc61705ea000c321846710d1024600a808b083a057408181830c2e17ac04886428307185c3bf85f5030619ac51f86d90df6077430c84b10dad060e3bf81830e3a282c36c86fb00d2189455d84670ded060e3bf8617083e0b3c168824b03c6145403388951575040e28186af002a022c0ae81830bce13d4274841d0e7e13641b881028bcf035c20f82c282070b5c081859f0b4e0b2438e86d90d6a00bc01686770d3a09f40b480cf0e090b262d3841f0bcd040e1a082c9073a0bd44e286b30592107c25682d503ba078c28a8057024203940818acc8d5f057404580150efe140c357477f84922592357c4e909ea060c0ae808b0e7e005426c85f306821abc359c27101c91abe1a086af083e0b3c12580e48d5f1c744f444ad849627a2164c427058a147a048c41d095a0134045855908e209c428d809306e201a404888e50bf6202a161c24911c509c6238824b020e0f9456641838a06060c39f815d0116107451f81dd08460414210839109d200541a084d905860b3410582c904e10b0e33582c30402039424f84ab132e002a072c6d90d6a1a743558677158e05a407244b18ab21aca0c1c08b02ba107451f81dd095a146c258827102ba022c20e84210722108c0828a3f03ba12b428d84d5096223d433582c308f61bec03484ad0a36156455f415d82ba185c2f586ae82bb140c357808b083a060c4eb842701fe057427a873f09b217cc1a082e900ae0d445618a85158e1b7435e85d510821f6c49387c48d5f0574543418382ba022c4968249083a00544a981d9059a0ba4543415d8a06022c20e892d09ea13a439f801506e2060c442897b0fa203fc1248ab90ace077c16682f9046608a42cc815d130d060e0458249083a00540c189530b3e07643bf86ae92cf21442e788568d5f022c20e82490b561abc4b3846f0bf60dc45524967849210844a988d103b201c454649538842108c1ce80ff00ad24b620e808b159e275c38e86b9125a175436b492d8db2119c3ab48f5883a022c51f82e90be51fae42888410fb61f143f58169019d11ee0ec8162883b13fc1ed808b083a07bc42e441d802a022c27a83db06b2015439f85030312014c1b582f506e211ec20e885c8b832b943e4447b87b60f8c2e0441d85f225dc2d485a5059e25a420e8953090615fc23d48e383ca0b5239fc08b002a08f439f88e307520fb44ae86f512ce021a471c4ff01161cfc1ed80150e060fcc05b80af11c60d4411e86f500ae0b340ec86d911ea1bda471c73f0116237c00a83db07e602dc11e837106a224b437a8057059a0774543473f8e7e13fc4714aa58016254c4cb82170b31261e2fd85aa91c7217404588df06e20054471871d125a261c5434a7390a21b2c3e249dd86061fb24c3c0d70b8125de08284690849254e552800a925b119c496492b8ab22a02471c23d073a0bd437a84b1059a24ac043810709a207740ec8ac0834f069c13a408b89fe022a09ac3db026a29ec468806f0229057e1ed815e917b1fcc20087f4910f06444a9481781961c4a108c2111009202e53c851a8ffb02cc52c404d872201323f4c2910fc11f5e1c8846508411f46211842708de2342207c40f11c51abe238806f002a00842d086af08460e74468855901b91e1e15b805685fb1fd43f282fd041d022e27a808a8a1f143c210409f813e16f23b9c5190442147a3a3c00b0ead15a62b889a084a31fa43eb828504a1145e0b6816288b3053c07642b78ae2075c28d41e78b6615a20c1c615084205861e188d081172b640458ad502c216941ed89b905ea207a0b0cad901162b5444289b90be615fc31e816106a2275407b818302420bc44f3842f01561d3a0f0c3030fc5058656a835905ea01542108a0b156e0582045cad9011616941ed890306b20bd402a85190a3e207c47f855b03c221742348aea8127127c0f0851a8117) (q (ReplayFast.packedGroup 6 0x29140eb85fb128211bc2388691001a178a4a0c74300421634569897c8bf715642cf85a10b6a17ec31287a90e86108c06e85e2925b1564233863707b218342cc859f0ebd2126000855913ce077443d851b0a3a0e4416482fb061a0c2c187800903050b262cf82c9004107b60f683db125a0b0421e8848925b07b4045862310c61d6a470c92b11c2015a47fc4710c25163637d85d30ce50b2e2d086090b6a0b2c21141ed83da2172087c08b0ab224ac02b859f0716043c56d858d0c1d23862cf838b11c121863018861085107b600084670c6e07b405288fe9247044c21148ff8c6e1564233860d0b6a167c44f86130c0e2a6c28d8393059623fc21142cb81ba0b2c18a48ff882a07cc4f7486f816627d20acc21d02b206ba41ac10700d51cae395842e8c9720d4202881a883b0a14133400583ca058a000c503000213d442c88ff0c961f2c42384d9083a0a5c2de86dd0d7a00141f3886e8c9718f421a864b152923fe28184f500021f2c42d884710b2190c54882970dba1af4343800511fe20f454a84110f66218c3f0872f85c21cba47fc623158522ce46f85850ce111ee124847a90df0004561480f8582024a0b5c24905a50006000880f10de185c20e816b086a19c2030c4a91166018210fc21f059d233e0ea82cc912710ec325c22f137217ac106864b022e29ec48e486f8c860002407c621000120360068a368ff30b042ae89a08beb27142fa47ed848a233a04ec39907b612ac36c853305820e4c4ae809c83db0f5c0f640018a060002052c5870149010e02184288fb301ac1cb4093893e1894005855d01251f462e987f88f8712741c9872a8f4f03fc20a87d1023a122216fc38b01ad039624e83930c4a1a3404840018002039416f852f15091b3642b845b8ba620021f3c3db08760fba072c001150a0b7c04580010d9e039421d85f3123a04842ec805705d22002072c00101ca05ae2ec880081cb13d400082df01161b3c0b587dd07ce039412186cd02760c1c35983910ab625c456d81dd031d0f9e00082df09ea022c367816b0fba039412186cd08b60c1c18485a50c4a1aca072c7c7051e210c0b4880f10961fb43d380e503221794349868707ce094a0b5c0f70cd217b40c7857f03ba279c43d816a8c37173c42844ab87321b6424e8a6a88b70c2418386b30722156c30d851c8733127c12484aa860b092c22d42df8002173442b416b8e0a1b62021c0d7020e1b62000c04309ea000418283af0f8610ec0b5839905bd1f0e27a80430b9a2112217c95d1481010e000830507b6010c21d852f11fd010e000830509b210bc29185330b0a161c160895d101a224c02187c30fb20a4c32d4043912613640218ac710de00123dcc7cf0c0a1ee2449c95d07b6212605b83f2901b123408d8a24885f10bc2e6884c885f0004182842f0116010e28385cd0a561c7c3cc87c9101a1f7c2e08042901b218c4f143af8a620e2c1ea835108720eba3e2c4110ec91eb603b807906510e664e2889285bf03143fd416780122492021c605052e1b2c36e86bd0d0e093c0b389ff05be0e6402146cf8a5e0e2c1ea843f075d1b362a9896f150519a607b85f28ccb1de4200877c8aa70b3c16680ff04a90c16000830502d62172295c5d9147107b6298808b03d90d163bc840b0f090c162e68aa884ab077402b41ed8a620e2c21983ae831b00a401384c682d710d431e89b8821f0e2c1d740a5890614cc20a400189ea00042ea8841158a29cc36e86bd000a218c3d68623082220da002c4d90682248c00a400189ea136454385e10baa1e443aa8719108221243ed87c50c0a05a414985230b7a022c36e868704aa20340b482930b7a1b7435e84a90c0a0e6437185f1118a001437386570d0e00042a9810f060a07b429586cf014a1992087c2930cd21b340b5852a800305a414985bd0dba1af425483450dc617c43438605031a059c087800104a5095621d891d0be6026c12a49278c7a23f247fc08b07dd23d621888fc91c705a438748bd87de204a0bbc17702fe063c5024177840214d4248817701ee0e2c47f489580de11a419d487d8a7e10d451340c9819200b2432c85d0e9e218e1ed886490730464214480b87b610c438147d1947e10942d4851105a51e9e4ee88588f4b257448746eb887a1baa38bc30f06160c3400487168eff03fc17c471785f60c341878716871b0e3455a47178caa02044a289250d220a3438b473f8d2a1792391c46f10f91c6e167841900411c5e3138a068b7f0c24183800a8aa306442df85508e0f092416a8229020a002a382c24b0e2d1c0646f817f031d1bde4ae86ea88b7041c3358a47059e10a44ae8415024a0e7c22d46eb882a2172359c00912891abe20a8a3e8d57090c375468d8aba1a3220ac433082918961c8855b0a31188e21885e787b60fba258ca4712b910be1ed808b08620fba1c6c38d00d50dc61c6800c86d7015438d4333909a1f2442b87ef15121f7a17ac20105f1060e35a87050d561b64544867681230f8400681050851022e274801589fe022c048831f0029039642587c70666210a00ac4ff011613d404883a906b20f84008837105ea060c3838429086e10bc00a81090252250200ac01501220ea404584f506b20f840c1870706d610bc17a8429020a039431b800d095b159c309442f81220ea404584f506b20f840c18707086e) (ReplayFast.packedGroup 6 0x15da2c7c6070c7e163a32fc0a51159196e3ea8625953a216a303c6251362181c2e989aa8c4b28ec41d461b855a1722303c7f30ba620422fdc83d0baa20da2c7c0a50b9515a600883e30b1e10a219dc2030bd9045e08b811d067610941db84888a9318e4474818f1405088e11181ae806b204c01a88228747019c035806907e10dae0048568814b13fc052431f877e17d2165c12d09150296000831f06d6000400a831f0c2e21a42ac889f0c1a167c1d18613014a0f644968a9b082a0b2a21fc549087e17aa18fc31f156117d621086bb0851178e2a581750975163e1e18396894301bc250458d8b6a0c4430a45878ede197c4794375801a00241ba408f811e247c214839f08450ece21e895d076627840fa851a85ef050c0fb82f68b0b04b409b80f28aff0e2c44c401589ea00522bcc62f112512ae1878067060b0f8c18243838a8602ec07f87a485d3124431242cb88461224164c129022629a215fc38300ad03d61cf8428802b000407a82e9002909c60c785470d0500861d583ee802b005400080f500421ba44b382710b0a0b0407f82be84e3078c2b3830d0d1a0b2428e409d8dd2159c186809d04e2010e12584b08043005400080f510ae010c01085a1060a0b2c2c2857f095600544b34043802a000407a8857061a0c3c359856500861c8c44f859f0c360e8e1c88509107221c2072c3910e55010e000863710ba000400a80f510ae0c3418786b30b0a0f6c30d839101ca010a07ac00101ea18bc4498a99063f00043178893063e0e8a1b5c62f0ab214bc1b5860c8a130b0431242cb8c26156430d41c38c6e142207ac6cd002b03d40e1858f059615e400a85cf155103d600a80f5158915e6474818f116500562c78001002a142623388f4802b070c16583db0eb6219438180b5002a0eac4ae8203010d0b2e000850915320b2a2b4c00b001a1a72165c5090002070c07a84d90a0615a4562857906160b2a2b4c00105d307c40c7854705d22222284c0010ad2119c000856908e211bc26c8503158e1b8c2f8858f1126070c07a8587108a1a4428485b51299161e07a85cf0b1915a626c85030002163c44981c301ea161c2b28717004216d42b444b1883212c22c7c0010c5e18dc07a858f0b191426284858c8b1f173c547458d906e101440e45878a1e15a62b48579958e1b8c2f881ed0a13173c42687df0fde1f2449085090c0915a642987db0aa70b843f5450f8b6a294a0f6c5cf1089070e00081ed0386143c23384350745143e0f681c311262172260c87f0b6a01bc0388565062a184a1f8ca69001a1a9a1d1c3a30b420c5a1d1c60d0af2221217ec3110c1d0b2e2da802083db000431781c3956203d607a85330582161c2c28001038607b423387a683db07b442e42bf87ca168c4a641ed81ea0b040e180ff00021564299852303da13641ed843d085e21c4213847104e20e4c15b876f00160a4434e85030cb6249215bc30d073201a20e1c0f50b0a00040e184670149070e42e82b701ea0b0400085850a5e148c0f683db10e2070c2388503057e174c3d486910b6a1bb215fc7b90ff5070e1ed842301f6070a15bc0f50a661bac160410f801223cc3b7858f124903d608782bf1126143c00081ed021e0afc16582fd009a11c4049846f0116140c2608093030a01341ed806901ea0fc447040f585e6156415b80f50c1d0bf623880930ab210ec28182fc8597000415f83a30ab2043c1ed860d0c26167c2d185b51536181c28d83150ed60e4c16580dd086225744f3806700fe1d6a15fc0010c5e07b42a982f3021e022c2ac8503057e11bc2388093030a0bf402684c1075e0f6c034856900ae0fc605683f08ad3075c52242fd88e211bc4ae8417073615a424e84c0857f043c1d7855307b6022c0008559057e1d0c21180dd022a247215fc4d903da140c56386db10ea1ed42a980010c6e18bc15f80210b6a1ea417e84050fa10afe087895d000218bc0f6855305e6140c2ac89e7030a29140eb84d9158e1b6c43a87b50c6e0bec15f858d0bc6002418987a9041f1f44202820e8bc70f6c0458391085202241fa4553800218bc287c503021e0f6c0f6800109b22b1c3da88490dba257451f868704e2013423880930d6a1a7433b872f0df50e8e029805511c10dae28783a2809b12741c9804c821f140c0f6800109b22b1c36e868706d6043c1d1c18f11090b7e1ec89230911043e1d181ed09b22b1c36e868706d6022c000810f0c5e1b3c0c785f4821f07b426c8ac70dba1a1c1b580010ab20b7c08780ff0bc620fc2fd846f0e36154a41fc093061e0b0a38dc0010c6e21722f1c5590b3e168428d868d084607942388aca85bf00042ac84151302178c16f87230aa71c5c30742df8002178c2ac855300a60e2c16f892b0a3a16942d388610e35154e00085e300ae03fc2a980210bf60c3c04945538c06105c2a985a7103d17ee00080210e2e0e4455984288bc715642cf85a30c4a146438b839f0aa50dae000855913ce21241b5862f0a1e1c8c306860f08e2178c20b88848bc72b443b7800d001223cc41f87330d39143e02885590b3e24c40fb888886d7000449688490ab2279c0c282f306d617ec15b87230c1a183c23880f5001a00242c642b78ab2279c02a859f0b4216d428786250a360adc3d48393059623fc2f145fb800224b41b5884905e615644f3818500aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec16080dc81cb15bc1c8809701c91c1628e81f30b2d12b618684ac84c70c2c131456988762ac2229c10701ea15a421483b70b2e07cc0fe870484c7098c2da82430a1e291c2b38565020a114a36ac6d50aa91e3e24a8175096d1dfe124800b03be2a8c1664605908a1f7c30287c8895f12bc04545538d0e263c5088844871b0e342e787da80870c340218068871b173c2a943658b6612641b242218b66088424d838c8a4b2144421852510ad09464228aa104a11cde170809e8e2b29ec1f747078bea0e5c3bb80530e291aee11e808705c607d4169453d8abe14f200bc2e1002d17e62fc870889ab1d9c1b884d50fb11ad612184b08c7711bc238800c802f21ac00b40e587b611bc2b7839101ca10a424e88348c030024006802a8bf3053c08d811f07e515ce05583f484e319bc4944103814616bc13881030c661fea081c271014616bc273863302061c8c2af89908a4f0aac50944cd861a149a1b2c57306ca13322c7c3030fdd130e26182d484e3028c2d788ab04e115260ee85330a3503d608380f50cd5135e029897e84e309c44e385490b9a26ca26ac3c3077e135a07ac0f5126511961f083e308c90b2e165807d0bf2133a232c02f0062134a19bc2490c010cbe1b087368597134c26a84cc84430f0c1df84cc8147028c4db86a0838b18fc4af4181877e0dda08bc2490e0e0b3416a81fd0efd028e35085bb01461e3c08b40a38d4218fc27f83d90b96170c2d88181014618ec2c784650d69060647d84690595028e48e86a109fe18fc2e185b10b46167c2e581ef07b20604197846508d21bfc41c84ff12be0714051859b0b3a088419b88b30599060627f863f0d76119423481810a8602ec20a80ff14520474167491d8d4213fc31f85c30b62167c1ec891d12460cbc23488fb93d623ec18e492389fe1aec2348922923b1a8427f863f0b8616c42cf85cb03de0f6448e8923065e119437f8925107320e40748a2908661064356492589fe257c0e280a30aba166a491c2e90a5a060248fc493092a01a248ec469060924662d1859f03c60b9a2a8c76f02ce003404086550aa21ae248ac5a10d5a108a486c2a90b9523fe0fc88b305a500ce01987e091f708642cd48f58a5a124434640a38d22297c3da8a670caa17fc051876e8ee71b3c25a83a100ad0c1638c8105060a0b0c033471980da01bc3b946618e321d543c886608e231c443a687890cc1087e10f82d2843716742c9821b047123ce1248a0c8eef10a43bb842291c30a0413348c18882063c2b6817b096d22ee10081889167081417c4279805a00bc13c489987222acc21344ab856e002c55184aa90df15fc02b45418a822582430c05102fe0512380c4910a6a1c04424c4bb011612da355c5cd1041114e032800d0e26195435584528987291c0f4435d86ba130a151c5b10546260a41fc4f30f4d1fee23887f9861e18423f9c65706511f3e18784aa856f0adc125810707c912ae08282c300da11c43b984aa8f83141430d47738726024215bc57103c60adc24e83930a411a862dd87730d4209c631c82710ce11a864da8a2b0b9a271a2a4c8110b9a204a08bc5490f9e045c23284ff0c7718fc1ec85cb0d421bfa2a4c63b0a921fcc08b463b8ba618ec3ef47738ee621723d3c491141d1dce4d7877314561e9c2a485d90fc10a7e2d8829f11e11dce3c787730f82119c40085d910b11f063c7885c830318fc27f85cb07b21f042ce84b7001607ec0e081808f1f1dcc3c784670ff2201412685370c7710d431d85eb0bde0814178811d0c7628a23fcc78f0ff61fe23e8c7d10b8520e62e185cb0b620aba3fdc63b086a17bc12685eb040a0bc408e8a288ff31dcc3c787f388ce1e9a3e8c0330b951e9e2e987a68f8318fc27f83d911f51ee61ff8a5e8f6b0024006800b0e191e3e3c789ae8f4f176442d478f945603123b9c7730f1e10d4493479f8c6e15643cbc3d90b251e3e08b86cc8ee7045c42e44598072116226bc5b709ad1bc631e88e9064e280a2a8c28f0aa1144628886f0876712441d944c18c5e130209ac3ed02691d6e09d8ad28e6f004c486472f887a21ba395c0510ff10ade2b882b6834f16dc0d3471b8b66296a376c3df0f81135e24d84d68dd716d452a468f891e1e3a03fc3df00fd149e2d98796883f127c29342b98572107a2f1c4950bc5197e11f8a568bf716c451a45f780e21e7a29bc5f7153910fe094868e82570cc40954045840a0112195c07700f20caa201c53513e10ba629682e882c70efc1bf41178cbe14dc0528639022e26e421a843f02c626a4201443f892210fa0b1c52f0c7217b44dc818f03ee21ec0fe897906ce16542ae820115aa17ec4af81ad0b86172c1be859f0b42168c07080e70a3e058c20d8099005517ee31c89b9086a100e0628402822f14dc2a486390bf610d448c85eb12b2045c10645fb8cbe17ec06289ac8807100c3f9465f8a6e02942d6862d0b8510fe21f853f0601163e15585ca8a6f14dc2c780a50cbe1aea367c54309691aee31f83d90b86172c24584830b3e1ad40a58415028a02ec0fd859c8c0f1dcc046851e8a6f26bc32f80c4851314dc34f8288865f18fc2e5832f0d690a2614489148b1f181c2c780a50d760cbe31f83d91176120c074832d06fe0cbc46046bb814a22b435ac63f07b2122c241811f082a0534037806d0e6e1a9e2ce859b0a66) (q (ReplayFast.packedGroup 6 0xe44382409d92ba156421e82c113ce15e451580e5085e1f3c0ee89910b3e169c03286010a3a185420d871705a608dc17a81ca81270f6c00b88711456022c02185590fb2024656b86b28117010c51581a3002e0ebc2ac857907b601b415b858d0116027421e895d0582053c04887c30e56075c11980930b3e169c248841b00d2185417d8109015e026406888c7126a1ea413f845b021e1b6c43a820e82130bcc10381850e9e02ac03f86e1017a09fc08486cd021f077c2de41098db621d413387ef0ba61f8a04ec3db0086108c00b82b700da2a2a045c06d00e216cc0f384970595010e238846f14562b8c00b809d106a005c021808b013b257420b872a8087010c1a48a2b08e211bc2c0409185821e1a045c043069211c400b8a2b0e9e1bb4397880f00d1010e238846f1456068c00b85590af2010c2f3843d12ba15c41d9841705821f0c395851d0dd201943488601011a07cc0e5810e808711bc51580170af2027415b84ab125a18ec3ab40178af228ac4348043002e022c21e895d087202441a483ed017215a207ac6970b7902e6515823d0dea098c04386bb1246096c0bc8173020e053c15a802b005a03b2048c839002d022e51583db15d2005e00b8355008615e451583db012204d405c855f02c2159c2b284290bea0b24045891d007203b205cc91d002e02e421e8091026a0d441a48355008628ac0d1857907b603d430a82bb029e0424188826d07e20db41b9803915c20f2c045841b13261354137807e82130f6c250870702bd03d600b843d012204d41a48355008628ac0d1857907b616cc2da808b007203d403783cf02be0c7c1bf40f587b61ddc383815f025203b205cc017012204d44fa4091802e010c51583db017205842b38565084210a407a8105012102e600b83511456010c0d1850f017210f44ae83ed022e0754287857907b622c4069824b11fe114a05cc0430a1e005c1aa8341145615e40d183db0842108c33588d1077e088408280ff079e22c43a7815f06fe026c01c880712ce1f3434b85bd0dba1af4343885f04a1005e00b891c811f06844c940178bce10e44ae843d0212010c51581a307b6005c05d878f0d9e15cc24983a2802f179c21c843d0212023c0218a2b034615e41ed80170b6a02e41f883130c2a18442af8583128a022a05cc3cf07020ddc01c83630115005e2f38a2b0af210ac08483db07ea026c05c80168213010c0848a2b03460f6c1c185e7137a12f446d895d087207d40bd820102ea169c249826308a60b3417d8182821328ac3a7808f008628ac0d183db022a10e40848181020a0c3c08b84290d5a184419a858306ed042607a8107021210a20c0c0431456068c047811512ba098c21e842b0af20f6c04883cf07020ddc069803906c6057c04d8017151e1a5c1c64091801a1acc0488776822f041418786ad0c2904561ed8421084619ac08283710212002c1cb80310c020f543db4109879e0602047ca2b00860f6c038806d0ace179c21e81170b1a0424008808f0eee04540eac74f02bf053c0ec4109822e179c21c843d00da01c40218a2b03460f6c3b38397067a1dcc51581a30ace01c42f3843900da010c1ed81170ece0e5c21e8109066a057c2bc808b14661d3a045c1ed0115057e2d987a0822f179c4ae82330856010c2b38a2b034615e41ed84cd061a143c0ea86150452167c2d1818b0d9e233c16b874f07ea026c00b87cd0b8200e43d5811706f9005e3ee88570a4a2a5c00b411786b61faa045c52502bd010e515874f0116010c515857908de11c400483db0e06045c4b380b9931e2a3a021c0b90af2022c007846f08e2002400880431561077e3d584db0c95074e01c81ca834713a400a415f8fba2004421884b038e1f1a05cc46f08e2022c00481a30172057a0d1c08b14560f6c49940b9802215e4083871d04960c3416784d7072d022e238846f14562b8c0ef8351069202e4238846f1456159c034823f10d604d4158843d12ba08cc0e989410346022c2cb83fb0f460dcc57342b188de11c41a8834900d221ac0afc9d702bd077e41c80b8832f02ec49d4117861a219205cc47108de28ac57180b9069228ac2b38069022e10f44ae83ed0466074c0d183fb032e1d3a0d1c311034608a208bca2b0e9e02e453d834900d2275c08b815e832f1e8c077c0ef01da00e415841178ace11c4237857914560c343bf80ff03be22cc17c83fb022e022c11981a3032e165c15883730e1102e6238846f145602e4374863b0e8d02e61ed80b909ea247c1d640b98bce10f42bc83fb01722ac20f6c697158e154c36e41d988b20ac407740b98bce257411984170832159c2bc8a2b07b60c3445581d5096207643d182d10452169c3ed833f008a062c00a835b0b2e0dbc05c80f304fe07b43f5896683db07b442047eb92aa192a2e0c697158e1b7434387eb04a2173c2e088fa92931db450e8768928b00e437f457188e211bc24f800b0ae20e6a4a0c045129124ce2b9874e925b03943e7800892530acc0e444fd89fa286a19ac3bf066a1dda467c30d119d24962cf861092470c3c0828a46923b28ac3a7409188360414048874691f71f7c06787ee91570c2c35a486b8dea1dfa432c23d0961076620c895d03b2010a41cca2b10c91f6e3ed8361067d20d651583db15d11f6e24c849b00d110be2a4842e8fb31d0c21084230716) (ReplayFast.packedGroup 6 0x216c2758557092e014c017806f0faa146c28c81e5000e06fc13989d30b421e6c095837a800f13ac2ab8497000e133c2d0826e805f08d411582630fe20a2c42d8009005e20140af818b132900be11a80090ad6098c18e805309d6155c24b83990386146443983c1071e001c01780fd0d5a1212075c4eb0aae216413c8237046a06f402b80eb00120f4441184090512052c3d940eb84f208dc2ab84eb037a015c42c849701d6001c26785a1104609bc0a385190b160a262008813088612320dec53107ae164a075c279046e13ac0de81bf10b2155c3cb82c10b16051c245848d0272110c09180eb081d057e4cf869f02bd09e6275855712c509ce265827284db09b43214273892e21cc232826f8f3621ca136c617092e21642ab84eb02120d3419389b884c716dc0d084eb046509462b18561001108ce24b8a2c84532b7c42b422183a624a20dac4f50759060e05a820682cf2574381408f86220c4c0478008829f009401382690e69045e248853501e717ac25a80b787520c02040c313001101ae2f7844b0a9901a628e81430b320cf41e8839480cf02dc0a0406587de0fcc1d584d0809f0144091804e806301ac0348067001100ae27088e2801707cc0e5400789d6001a004c713001a002c0328009022e08842ff802b0b62171c152827904e618cc121831a8057045c0158a2b14cd00ae004800b001a045c1148655044217fc018802b01e60aac156876f02ce13fc1be834106aa1a742e68117001a002c00486fb036a132404040f3844217fc08b822903060034005800900561c4c50980f301e202d42e6811b0df6053c31e8445038a26e42a842218012002c006811714be00c40158407044108a608b800b001a0024018802b0e1a297c1ff8221901a036e27f80da84231c9422282050035083e1e987b6840f11141f941178d66002c006800915921acc103820f0d660034005800900021d5c005800d001200c4015811707b20de208bc1170bfe102452f411782560d043c1808103060034005800900561c4c11482210b4a0fac07680f109ea140c1a8814b087e09fc34e816700ae045c23b82330422189c37d820d110908ce006800b00121b7436d86bd10ea27fc0b4876f053a1aec32a88870ce5045e006800b001213d434e88fd124e185c40f86910b7a25ac08b4229888a174434842218682003400580090e061dbc27a85030d3a059c149816913fe1b0435f88b70dc6084430b8aeb08ee161c12782e103e21bea107c6b300160034004803100560dfc1ec87568307002c0068009006200ac26c81830102088410786b28443002c0068009006200ac26c82210cea060c040869d09ba19dc2fd837f07b2203452f8093080e17fa110c00b001a002401884d900560dfc1ec880d06fa0d543dc870c83071364005800d001200c4015806508aa081c36c85af0306170a108c5bd09b2002c0068009006200ac107c4db06d60df41bf835507b21c34205880c840f002c0068009006200ac3ab83d909d20dfa0e8c1a31075024e01c87c112be0ab42d085f900de01b437f85910c9e024c0e841ff82222a1c4ae84970aae15220a6c6ff00de0f14241848b023e05320f6c99b07e507861ee834f07ee011425d41df8f0200543ce41d98ba21fc400a87e683af0b7427385cd03ae22b441e41d78b9a075c4a7882283af173450982ab09ce101c45687b283ab014422b41c393a6155c439851882eb05d441e87f110b6208c3d98805052a0a220d1c7b1080e20820c1c58306fd060616982cd026627aa0bac211057207820b0c98910b5057e15c8264826b291c37e82ce822b17542eb882a81df0fd41c085a507be160c31a831881cb11cc00a84748003005400040dd8022034a052c5eb074e1232021c3bd0792122a01ac3dd07be1b5a00bc0171122028a00bc2ad0069005600b804308ce005429e80a2802b005406e804308ce039407780a50ab2183444f859f0212105416f892a821314cc3af859481df010c23385590c1a227c2cf85490d5d03962d98942802b037407780150e4603944b340ef802a03bc35980dd0212259a087c437082a022e0bd8144802b043c4c780ef021e037409a81150c4e022c0218467002a0f4439185650b26166c2d081ff082a1224210842302260afa09ac04308ce1bca08bc00d0012002c35c410f81ba043c00b8aa8822b010c233830f020a1fec48a85a10866108a087c10901ca03bc02180170c8a0dd2084c04308ce039430884350266292444e889481df010c23380dd01de042405285670c2608644b141098b6615d430640ef81ba010c23384ac81cb16840218467086a0c5a06ec637008503462b3807e818f04143bb40b983361c6a04ec1910371024e0a981ae812310043a0408b94be005c20087b48087005c021894f014501fe2da82fc8087217400bc1c3002e15e45158868802f024c4ae80170ab210f416089e70f86022c02183af0af20f6c03f809d0122019c06e8241015e026409b86150b3e0bdc28d808d125d027603f80170ab228ac0d1809312ba10f416080d113ce1f0c0458043075e15e43e7892d0172180401883ed06f901fe049895d002e156421e82c113ce1f0c04580431456068c1d7809d0122019c06e807f0c2a04b4189876b0e9e02ac077407f8b461d3c063807e8123005c51581a30116024c2ac895d087a0b0404880d1879e))) (q (ReplayFast.packedGroup 6 0x1be427f85b1111a1f84008885b05c21f44147816900c60d0449f89fe80c7090c077838114120f3c09a824506120022030c2e1108e213c3e584dd02d21fc403180610d160d0446285f114960892081c1f30bc2040a130c043138e06f4008826107b60442130c4ed0b5e274c1b0849700861be412585aa82eb05d4293826085db08ec197823e82eb010c17685a3047608f4183801102e90c1e15588f085db09840b380110221059e15580a302ce02d4476835e84c3010c0e0417f816a05fa099c191050605a411689ec801f04cc00741f38022216a0a6c51b0a3e0f0c1ca40e9859a0c2418380088087010c00889b705ba028c0884043829a13fc31f85cb07b223342d0804307ea039c19640438c7e23342d0859f09fe0b740a685cb07b226dc1a4835104c2036c07380e9144a2964245804300e201b423b404394c6010c1ca86a70aee15f40f9851e84c3028403883c714c505361ec863f09fe00ec16e814c84b713e44568011037a20fc1aa81038ba60c5c0818110848316bc3478a7506aa042c0a9888e815302a404c421f8aae146a003c4a30b76266426d8007109d07860f0821f0846109c1e0800883c30414450417f83c205fc29d83f504b60d3c11f41e184ba09842d381e1047d00c61a382ed089e0d1c2b6817f0062097c2d38241047d00c61a3817f089e15b41f684bb0bc600c215ac2a505690d9e0ad819b00150d6e2b382a484370a9c10d4359815603c21abc0010b250d0e22188fc82c317842e68161002a03ca19fc637067b253419dc2a50c190cd61528612864f150c49d431f89e2000218dc4f3115100c62498030862f004403543018a06252a096c12d126d0076035801d009f0c04027406b9006196c00a8762803b0074402863100d1007618b852f003a268a034c0150a5e15644dc844b064e1124034806a862f18f429b4313834216dc057827c810316d40404301802a215217ec72709d60a941ec894a85e7189c39b41ff83fe196a16fc02f159d059e1ed816684db11144934247802a2a52122c24304d902be53880ae82170f7412340af848a042a018c0af006103f607e80308203040401840a7814e00c2055c0ab006102a60548030820f041c018424787be00c2044c0890061042e1238030801f003c08542cb8166111c47c42c9902217444044113823a044c07542bf8b1e216a15ac7f900110abe1618a65012d092e124824a84f702d40aa422d850613744e6422583220a0c26e8a20843702d4294416391a20edc01c816283831ecc4118407107906fe1e7837e802f005400b41bd837a00540088a86837b0044079c98b01e6214a0b6c9a5068e152c3414115831222ec19d40f38bb620ba068c0f905a9004627f801080d307dc0fe80688103191406680d1010100460df8639002219c429786a90b5a2152069c5a107e5026604c8030819b2294152888a802318e400885c2805b0334016404f943e1ffc2ef882a802306fc10681230a8e0d1c07980450a8a168c0088115009e0ad4069801300760d641964115837e151c1a3818f01e614bc116820d0232011429181bd022900460df8547068e03cc297820d0a8a18e400881bf0a8e0d1c0c780f30a5e08b42d785a3041a046402285230c720f3c0b68115009e0ad4009803b06ce0df208ac5ad0b6216bc2d18855059e0bec08a827b0fc1034e154825a802308b42d685b10b46048c08f8119008a240c1b980110026172c027816d055e03b406981370d5a21520dfc6390bd617b40e08055089211341d281bf121a086a0dfc639024a086c0df82f083831aa431c85eb0bda049402b80f7138a07f42ce83d90c7216b40e085cb134600ca0e0c5af0c72224c35040f38c7213cc29f822501e6167c2e285eb0bda04940fe805707520e944a381c1043503ce29f84f30c7203ca05bc0b70bd5089631c84f30ea614fc31c84f30b3a24241804217844a085c2ca42bb89ea1502120c34f097502c60588a00847f08fc120803085730c9c00d42a588d60a9215bc3c901c90ad61558a508563124429689c2854b11b4004424b849600c214ac2a114d90a262ad855d001109ee423884f0fe21f2c141828884f3191c1a1864884e714bc2ae850d0ab6142c2ac8009026604ec139827904f60b4c2d4842902210a2644088ef10f109e6184862506121f52139c04514920442137c51b0a420e841ca426d860e2932131c0b3024a0fca11ac867149d08ae16982cd02660c720e1c2ad112106fe0818451037b18e40b6c95f081905ae21e80a2815b02b4018415f8e8619ac018414787c222e2075c1e502d503661ef83dd006216941aa84fc801705b4005851680a7110c1ab40358b460962017c3e307c200c2003c9c109d6155c136885901d6001c017853107ae165a017c85904da03ac27580530466066c0178035152900be2758233000e125c06c819b028e14cc160802f104503ee07d8426828f155c24b859708fe11f41e88009028e11943ec4147892e070a029c3d91046168442c826d01d6001c27585570b2e0b04299802f8802102440987fd0f65001e31e85910b1208dc0038481005e015c0a58538805f155c24b802f0b4214640a38822805f13ac2ab8497005e08ca003c2370aae125c003805709d6014c26785a10a32208c1cf8147873a100445e4053846e155c24b800700ae13ac017c1bf0a320e741c04007846e) (q (ReplayFast.packedGroup 6 0x1df2039c0370f2a016402d803f00ba00f4020803109de137c03982970b7901ce01b8795052e055c3b686e70cae1b8c462879d00b2016c01f805d007a010401884ef006e1e5426f807900ea01dc0dc818b03221dc411d85b506560ca416b82db05f61dd413a827d11b20a7403941578dce195c01b8795052602da01bc037055902de170832a813b016402d803f00ba00f4020803109de01e403a8283013900de01b827f050e285c3b84037816e1db401b80310362055c19587ad05ae0b6c17d8775047a06143b883030f3a16b44db86330c22183c19082b6830b08f448b83bb02a606ac038821d01d1055e05b876d00b2016c01f805d007a010401884ef00f201d4351867d02ae136426e8789115a1e740c2879302ca1dc40c881b2830b016402d803f00ba00f402082b102ef175433041578cfa1db402c805b007e017401e8041006213bc03c80750372064414f8770816f00dc02c805b007e017401e8041006213bc0d8824d051e0b8419586a30cfa02dc38884dd129102de2e7879105c20a3c01b832b0d461a241588165049d00c601880b7037a1e5205bc2390eda00fc02e804100b600f402c80310cc202dc15d81158b9e1e6205bc2390eda05dc0b280b70f320b8431386ef065502de11c81b1022a055c0c284e30b4e272425980b704bb18f4154418584721db408a803f00ba010402d803d00b200c433081b10e220c143cc82bb02ae061211cc115036213a41764177822a05dc12e879482ef0a4c146876d04761dc208ac2e90f3200fc020805900b6017401e82df0e2209dc3ca84e102ee05940d882390eda0a4c0318617022908e616f82770f2a05dc0b28239007e010402c805b00ba00f438884e1052e018a174c03f0082016402d805d007a0b7c38882770f2a13840bb81650062198438786c10d020a5c0dd42df8efa0b7c3ca82dd0f0a09041ff87788483139446982410af626f216fc6650efa26f405d8409080a1d94165878482ef00fc02e804100b600f402c80310cc205dc3b682770f2a0b7c3cc830505d21e22182c29302d2138401588d703750ba613b879509c6223c1aa866485bf05dc3b682770f2a0aee149803f00ba010402d803d00b200c44e8871102d21384031804f03de18ac3c242ad80221e6213bc0310379097613f8a12806f18a430e803683af00443ca417782ee1e5400881d70f3105de0bb827f04ee09720bbc27702ee08e631387990c560856378878482ef05dc26c84e10f12123c25b82bb0a7e021c3cc81898ba61dd20bbc25f02130b5c464832a8063125c084879500621e24296893b0cc9018e03185bc806301e40848795052e01d427084e9006205dc36586e3118a06e40c58233042a16cc3ce410980621e640eb810882ef1e6431386290f2a0b743c24109821205dc4ef878882ef1db401887990362128c0bb85af0b661e543ce84e105260624457894882ef155c018879909d208cc0c5817705c22314352807900ee0a3c19583230c2e187417d89750f3906261498619146105de0b4807900ea0a3c0d94109892e06c439081090312080c10f410983621c8427487a70966022a031c8af037500c6084878909d214d400887950472018c46f80310cc9018e20180630e0205da11cc1b109d204243c484970a6a100c390821e821313a40d880110f2a138408486170c5e1e7410ac29709d201e403a80770b7a1b8c37388c50cae06e4194818b060608cc2db87708213125c2ab852f0a361654084821504710aa64fc878485470d241fa42778efa098620484010ef202d43b2425b8bae1d12123c0331381070e4ae824683831684465406190262a9c019c1c100c218fc28085c30066172a0e0c9c70382018428081c3055a1dec2d88092831f14b40c741ff821629620c7c491109105163138758821f189c416408b892e087a01bc79d136e1e12019c061055200ca00bc015002e00dc1518060806f022c00a885910b6005c3ea803711ea0ba45338309060a1ad4123408b8116138c087408b84c2063c2f18441086a0054196825b03ea08042d384930df2041c1694017802a1fc400b884f021e022c42d84350876063c22082610bc60cb412d80a302f6169c24988590f9609dc30586f905f6041c523410f802a000419780608117005c00a808b00c205ac05180bb12ba05ec1aa89468117005404584950926169442c810f107a102c20888130f660d540ba410f802a10c454a408b802a005c0458859021e1f84430830681170054030808b0145043e00a801705c207fc40980a310b229dc205883d086e005400b884f0fe2043c0a287cb02ca137c06741ff864e257200bc015091e005c42c82df107a138c12d840b03fe204a16fc0150862204c00b82df10b1005e00a8061091e13ec00b808b92ba10f4045432f89f60002196c2610ada12f2183c41512ba29fa16fc01514f9098600a8435087620f44098261091e1a843684277802a0d32130c4af04b7005421d8813086a20f446080610da1089601782df13ae109a072ca0b01ca108207dc02f024a048407d83930131069e2db81a7102e09da0f9c431020a11a4487417581560fd2081c013093e0532077c2010242015a046c69f12a1018e24884030a6a181c25a812b06a60d2c038808d02990186008885b04b6010c3e5884702ea1f84130884f0206004427f885b00c216c4446803b037a) (ReplayFast.packedGroup 6 0xa4200840508121cf43a4872909ea1d3426386c90be2198c37183fd08ba00dc396826d0eba05143654037816a231c01b8039054e052411f823b01ba03c2034c495092605d202dc5a10b4a12fc3a68319096a12e402d810b0e7a0ffc200874906361d6202dc74d02e200ec02d87590a5a06f202dc401080a1cf402d874880c71d04200840508121cf43a4872900bb26f402dc2cb017501662748901043222fa020c7630bbe20ba01fc1e503ba040407c838900ad00f6036806f01d208aa01ac011105900c6018877d006a101c3c24035806a1e544db803d0f3900c63b280350f2a00c43b4803d0f3a16b43e0403d813a075c01ac2a9006a1e6401f804100b2016c02e803d02121c4403184db0f1a01a43ce8049031101a601a809c809316cc040403583de00fc020805900b6017401e81090e22018c31e80310ed2136c3c68069031601243b880350eea0bf44a8879d0d2a1884351807280c703f401a85bd00c61b9c32b807280c700d401f804100b2016c02e803d0b7a01d402786610dce195c3ce806305f601dc2e7855f00f21e6203bc069006a0cac16b8969009205640d782cd0b4608f4452807680eb00fc020805900b6017401e81090e2200d4034818b00ea13bc262854f009205642de86e70cae1b6c43a877112a20cac031877505ae0bec166820b047a14bc03bc76d016e1e6203ac0350b7a1b9c32b86e50d6e1b6c43a8069031601243b8807700f6155c08a895100e6018c3ba879d03be0bec040807900ea185208ac5b300e61e7203cc03500f201dc2d9811505f60ca208ac60f0c620aa2084c05d00b60164020803d007e0424296853f022a1982084c12d055200c43b484f700d2062c0248771006a01e403b81170f3a042417d83290d461a544a885e50eea1db44758080822f04b4018876909ee017402d8059008200f401f81170eda290c2488176821318dc10b8335054a157c4928109035d04b630b82a900621da427b806900921884313879d0f3214fc10b82b905fa1e3c0d7411780d2062c024877100e60c0c39f86a28213054c25b40cd893605d2039c0490ee200d403c807706060ca2034c2a9007e0174020805b007a0164018876900d21e3427880730466198406685d50f3903361ec84f10c6e033207ec0310ed201a43c684f100e6185c310862b0f3a1e141ec80cd8abe252c19d406980e6033431587850c421e7430b805d00b60164020803d007e02043ba86270f3201a42ee8660819b01cc15480310ed2140c024877101fa1e6431e80cd0f3a0c0c03184db0f12175408b8790819b00c43b4850307b203f43cc863d009203344a58081062a0a9409640fd8b9a1e740c480818c6e0cfc4a68565056901d622e87990f0a10b423c407380e601d40ef85df0ee901d603985d90ee9018e0248771006a018a039c03500f2017402d8059008201dc01e803f01020424277807500e603f4351832881fb00c43b4807500e6140c01a86510b7a136c3c489390ef2102c07e41098efa16cc3ce840501fb1e140f7809d8b9a1e62031c06315b902060248771060601d63ce81df0efa101420087850ef2070403a85d10f3101d64e2872480e7187c30c878503de1e62032c0fd00ad0126032803500621da43be840908021d943bc82a1009216942d085a9021606643f682fb0f5a1a8c32885bd09b201cc337878c80cb0aa430b86210c4e1e74040879880931df42008779055201243b6803500f201dc03a86e70cae0cac19480b705ae0b6417d87990eea11142f98243059a0b3c0fc806480eb00c43b4877d08121d9401c82a108021de402480350b7a1364039878d034229d448581cd03f6061c24d80af04e101ce26c80310ed21df42048765007210043bc82a909b6239c3c440498092055c3b24049847600c43b4877d080a10043c28779006f012401b4035806a0aa2024c04902de042a01bc0b5009205e452c403580621da414c828b05221d943b8876d04761df420082610ef201240b7817903fd00c601b8795052e00c40848764806301cc01b8795013a1e6430c805900b600fc02e803d008200c427784df114e00d4031c07700f21fcc373403580b2016c01f805d007a010401884ef00f201d401b879509be01cc04e8799114e1b8c46281b903221dc40c586e70cae1864031816505f60bfc19580b70eea0b5c3b6823d053a00d413a4109806e061204ec09d0eda0854039805900b600fc02e803d008200c427780370f2a137c30f865300e600dc3ca861f013a1db402c805b007e017401e8041006213bc26f810900b2016c01f805d007a010401884ef00f201d401b879509be06e40c88771047606ec0b28259053a1f1204ec05900b600fc02e803d008200c427780370f2a137c0d8824d013a1b8c462894904ba01cc01b8795035617643ba816d068906ae0f7877510fa177c3c0409d806e1e54039805900b600fc02e803d008200c427784df0c4216f2039c0370f2a06ac3b682970f3a01cc3cc862f00b2016c01f805d007a010401884ef09be06cc2de862b0f0a02040f787710eea027433c8886836706ac3b680370f2a0a5c3ce80730f3218bc02c805b007e017401e8041006213bc26f81b10dc61b9c46286571292027429f87711112020416b87850c560caa0d5c0370f2a1e7403987990c5e1bc44fe834480e700dc3ca862700e506163ca81578812)))) (q (q (ReplayFast.packedGroup 6 0x4442dd803480b7178408880f30ec60c3c18680090ade0ec42e8830b0fce0bec38585cf120a167c01885b30bfa20b40878829102a182c3de805b104e14b427b8519076e164a02dc28b09b62b7437186db0be221d4133826500ce030c0ca835d00b61b5203cc35506fa0e041dc832506320eb202ac05503a901de05a817f0cbe042a03ac0b5054e00e4381895b01e101b624f851e8077005403681050076004c03b8075047a130c09d890f08762a1a03ac0770076004c08283db00f210ec505890f044a0e1c03a89c50a8e17ca03cc06f00ef00ec1ed871907261274505895d03ba0254102865880df0054543403d820a01b452382cf098603ec17c403b80de041403b87a503ba243c00a824b148e00f40228079061200ec00a808b0b7101e60828077121e10ec0f9824b0f4a005401d864100de077401e81fd008a0f6c21485ab092e144c00085948077041403b890f08761e9400a824b148e01bc0f9813707b600ec01988f300f101de037824b07b604ec09c84b100ee282a037c3db049601bc063813b0962041438a4077820a0b3c523838b058603ec02b4075802601b41ed895d03d2282c1fb8659070e271437e4073805e041c213406b845a1a4a018c0110b5a00ec08840218b42110c0108056800700c4001827880cf000c018815080c7000c018886c80bf000c018866c80b7000c018864c8083000c018805e807706f402d85af0076071403a403b808616bc0518623008216843eb80a10076036a02dc5af0146016c2d681bd00e6018c01985a302ce01da031c43b0cd2019c4ea405b802216bc2d880a300b61414049806303a1016e2d780a300d625740de85ad0876031418b81dd02d600cc2d885a30b42167c160854900b61a3443d82890302106c0d6813105ea11ec03cc099015601de2e681d080d716842d780a307e606f42d685a30022031418b806b05120414555813480e7168421c86de80d716bc05185a30b42167c217854907362a0407f81e10242034a031c5ad00bb1734019405b8b46167c28f8521058209cc06882888087071402140418862028a01bc0d7073e040a016c521078209ba014c04100d5009e2dd8a310f5500962e681d8804704ec23b401b847e16a405a82a28007000c01487488007000c02d8759006e1d4400d875d028a009434d86e70d96018c3a6401b80b61d6401187350516053c03d800300b61d6401b87510d361b9c00d87610c421b2c4df874c803701ec222801b03e21ce200dc07b088a006c349868700061bc429f87310e661d32001c0030e59009602d875900461cd414580370ea2009c012826b12260c0c39c80490ec1000e001805b0eb201dc3944029813a1d02001c0030ec2016c3ac807b0e8210142eb87490b9a1d143ae863d1125000e014805b0eb201ec01b87510e8210143a4800300921d742e987388053016c3ac80230e6a0a2c03d80370ea2009401485a51336042c1ed819b0e8a053c34c866307fa118c02e4023806e1d4403d8023021606942d2802d00bb19fc3b04023805a1d8401b87510b6e01ec02d875901221ca4011827f052e0a443968731034208ec13d829b14de1bac0b78009019201cc1b2402381221ca43a0802d0ec2016c3ac8079006e1d442db807b00b6000c3ae814514ea008c39681a1054213c404780af04e9000e3188211088a1c940c183ef04c6000c178402d8e82016c3ac8079005a0174396402380f6016c3ac802700461d3451884e10dc6231451181b70e62059413d405d80b61d642048729052e188403d805d0e9a28c427086e3118a288c12d880b0e61017602d875908121ca403d803700ba1d4204ec05b13e501de2048740805b00dc3a881a109e202bc016836306c201dc04887290542069c064849b0cdd02463a0805b08121d6203bc741006e1d44057805b0eb201dc527402d8e8200dc3a884f10342016c3ac85b709a6246c22a8499005a08d403bc2a100ed00b601b8751005a094203dc73d00b602443ac4073806e13ac3a8405b8e8200dc3a88027004a00a402d873500e61d2420387290a4e1cc414082690d32198c469807b0ec211841fe407b802a18b404e874480e700dc16e875080b700dc3a884ed0e8216bc2fd888d0e52010c2038748806f00dc3a040538286079417b403780f61d84029863300a601ec3b085ad006e170a029c05b0eb2136c3a680730e8a014c29685db0ea9014e02d84db0e9a137c396803708021cf44fb835501b205ec20287490f5e014a03dc07304b5016e0398745004e0094014805b0eb201ec1fe86b10be2131a03dc46308be00cc4db874880ef1024394405b80e61d1401b84bf004a00a4048873d080a10243a48729031a1b1436486bd0cc60ff422e84630ec2016c3a6807712e60d0403d809d8ba21d7203dc631088a121c1f783f901c60c6203bc52300ee27943ae40778a461e7c0b0405b806e128c1aa805b00d20eb2039c0730eb201dc03cc4050e9101de039875900ee1d7431e889300f101de039875900ee01e6200873c80ef10c41ed80730eb200543b08619004e00a44ed874d12aa1024394870305221cc203ac63f014610c451283d91452046c5174073802a1d8400885cd0eb900de01b84ff0eb100de26c8027004a00a42dd80370802101439e8749098e1b242f886630dc60ff422e826d0a061d740a28ac6806f16ec26c8027004a) (q (ReplayFast.packedGroup 6 0x20a40c8801b0db621d44a887f703de016c417401b806a20b4152863707b2016441483010f7a137c03387e70516205401180690b7a189c200882f1012276400d40678c6e0a94034807e80371c944f2801b040d008e03a821905f601a401a882d0046180c188830d0fce1fdc038882707b20c0402c85990f7a20a4291860b038e189c03387d280e308641ec84f50b35008e03a8071004501d6152895703de0442034c069134607bc482406b84aa0532034c35b1061019609d83c9001100fe0f181dd007e00241c285f700c9019e378882e80bf0a9400f405d806a007c416403980721d8a02ac827002a211a002c2490009014608583ef07e60d440568056809705742604047861e0c3400485650a5e012c43f83c1008e1472025c52f0b3e146c023c2bd0bd9010e3de80150f9500e62f08111131618dc2ac805a805700ac28e403189fe22b402e4019806200e44da8031003220ec01cc63f1199006600c81a280570e44004401980ce285427f87ef0062172415587df003209fc51582bf0f92211442d85d7105e0f6c015884d00d621e2015c0311456216c2e1863f018a200c2eb882f0e5e0f6c19b81bd04660b0405f81a8803300c418d89b5048228ac42d802b0086175c41786a10e5e02ec00c402b80620c6c0e8402186160e6200dc5e9088a04841028057014a0e9c241812f07560fbc1ee802114c2120c097812100ae02d407182f1041e0cf4118898c80330d5449d85a500d1002e2dd801b0e96009c149800b080a1d3c42e8039013602cc0558047106605a4129868b0d7e006401385bb00361d2c00584050582083441b802b151d00662dd885d0e9e00e405580190c2e17ac4344047892a065a00cc5bb0e9e2174059809b004e006c3a5800b080a006402381971065011e1498169116a28c200cc2930362169424a849b10661a5c00c401f801610140238015003d011e2dd800b080a14ac4e04039804e16ec00d874b0526002c202885d07f20d54419834102d2138425486bf0dc628c436088b7049e0b5c30b822f10d1009e00584050b7621743a7803906a2009c02b872f003d00e600584050b7621743df8047004e1d3c01c83f90166015c28183d50701009e00584050f7e009c2dd885d008e1d3c01c804b07b60c7c1f389d5069202ac028816301ca0f14210405180a2050424f81db13ce17ac284821f0b061bfa025c00b080a007a023c5bb0016101442e80470876007a023c00b080a009e51d8a8e8037002c20285bb0e9e217400d87bf00720a9c0238074803716ec42e874f001610140d8801b00ee0f6c00f401b8b761d3c42e800b080a006c431801f827a209200dc00b080a16ec3a781b1058a217405a801b06820d541a8883309c228ec54780f704be059425486bf0dc616f430b89fc801716ec3a7885d1336007c52e800b0e961c0c00d80b507ea0d041aa83510096208402a87bb004e059404389fa80ab00e415380478162086a013c8190fca0a2c2708047004d012e40c899b016a0fd41a080f704be2abc0b287bb153e1384023c6dd0d7a12a2005ca5d0fca266c142804b1032002c3dd84e1003305a44e5400b8032011c04d800a808f140c1a087e5050a012c40c8a5d01aa011c40d84db0b7a1b7435e84a902ca002c0f6805f0316074c11b805480bf0a1426d85bd0db621d437185f1098e1314132826912da0ed409380850cce017a023ca5d13360fcc0238055868e25743428820808f13c401c87e5008e08dc0e5820303ea022c40e80550abe175441140558b2e0da422a404786920a144cd819f0336062c278803900f600243c580ed027e04a404c824b0fea0234488400b8fca011c40d850300720d241a8899b00f2015c11b805507e602ac0ad819b0936002a02ac3510fca01e402b8237008e206c0258503069201542a38ad5102a175c411862f118501ee1b181be80ab015400a86ab104501e639780b3102a07b422789ce808f0a14025850306a2206426d8a5d008e015c05981ed089e0bcc41040198fca0a14025881913360fd404d80790032140c01c8a3301060ce4066832480331f94142804b1032266c1fa809b00f200e41f787af003228cc1c083a500ae08dc52e804709b6206c1b0836702e9011e11b8039050a16f404f86dd0db60b5c343887504a605940e5818b05c2011c41088230a8e222203cc7bb09c205a412986870dba29742de401993360fd404d87e5050a012c40c80d509b2140c27487bb103606440b4822d0266228c33d86930d8a08240db887904d2248400c8127076a01ea025c99b06aa01a40da401f8b7621744cd874f009601dc3a5809306aa29d427a83f512720eb403c85a7092a039c06f801e81271eec40c8a5d153e1b7440c816909c20a4c4cd86c280ef1c0c51e8077003602d41af81550e760fd4092817306a2015a025c503012616ec42e899b0e9e012c04e40938b761d3c42e80b30126047c0f6409d80720a8404e8009033a028402b835107020e941f7404b8b761d3c01c82a110ba16140658313052a03c440d80790316066405a8819015629743a583490522012c1be409d80720a8404e805701060d24050819901920d62050c1cd03f6073a04ec351079a0e02049c2a10dc10246200881480b70444079833d00b6023e48c833480a7127c029403589fe22b401a40678a02019a03dc65d00bd019e018861a806b) (ReplayFast.packedGroup 6 0x127404485a500120444003851d07820174554400b8a3600fc28c40098002006c2e881110012167c306800b1041002600081110012003c309400b8022006c2e888570222101431b813c80130044001851b000200a40028519007e078c00d85d10222143c3f7800b108a215c17d830f058e00241c783b7070a0a2c03580170b4216cc2fe8821109a136c009869b0dce2b744348aa9088e120a009c267110602f400987b0802f0004088860d001f004400d85d110ae044431b8a8e80170044000801b0ba2215c08880290016000c248851b000a146401f81dd1042003c1ce80170c2a1ab401184010591005e000800309221464007812b076e044428d801700220004002800309221464014801b0ba2003c198824b0042215a007c0110002000c24885190052146c0f18111001e0c3c00483b7058e006c2e8800510ae0064010c8e502162aa200cc111002f17f453c4013814e0262007c0110002006c2e88857022200a4005850f0fde0a2c00184910a36001428c803f0c2618540f386170b42168c42684bb096a0b3c0b284d905ae033c56e87df0db61bd40be825710ea0e243e4893d0131003600d85d11375002e00880010036174442b80290222000c248851b000f078c02f40038a5a0044000801b0ba2215c01481110a66000c30b800710d2002c30483431551001e008833f10d1000e00880010036174442b80290222000c2da833f003d000e00880010036174442b80290222000c0248a8e80070044000801b0ba21fbc4228857120a141c4268003000e06c4146819101ea255426286db076a084c2aa88750da609a40938040800f0004014811105f60032001c0110002006c2e88857109a136c3f782c1021a148c38f80290222182c1458add000e1b7436d86e7032a064c35e88750cae129c252826703d6003c186830f00120ec441080c30182000a007c00100520444006c00b0022006c2e8802710ad002e31b808f0101001e1458876800b0044000801b0ba2215c01481110026079424f8021012e01441cc802d04de1fbc1db852307420bec145800b01d60b5c01b81430dea04743ef8007001a21143028047109a136c56e80cf0db6059443a88f70009003600080290a5a0142005c00100520e6404b801303ca127c137802d076e00040888029001e04640898013001a0044000801b0ba2002c42b400d8c6e1222003c0110c2e12244344001802a196c0008105000e092c08381e5093e003429082e700a214441c885bf0639003600a865b000204141444007802a196c000810501fe0e4c1f0800708420a2424e87c310dd001e00a865b000203fc20c82c10099000600a865b00020e4c1f08063084e173401981c3028e0e4c00640018022005432d824b00020b4c07581dd005e1bdc0f040018022018400a865b00020b8c37a82e50716014c0398045082a0e942bf8641092e0d5a000c011002a196c030802b0b9a190c01982d70fc2000404b805100d20e4429680250076211c0b28007019d000600880150cb6018401584d70c860064125801702be22640008245001204ec09c803c8003004444c815f005e00542e687e100660b5c1258413004a000402b8121013202f409c800903c60b5417d88e10d261a6c34386e7049e2af40b28007031e0152000c011004a226401780150b9a1f84019824b0826077452381fd0402081428d82fb0eb601f424b84910002213c423860b000e010c17981c90396026c15980e10131005e008802f002a00ac2e687e10cb60184321801900660b5c125805b008a005c03381dd148e211c04d851d05f6001c04c83910b7a02f409886db001221d4122841d0049006600a802b0b9a00cc3f480150056173401980610cb6104c17186f505ca0e2c029829705320a2c03980430f661fc420a83a50afe032400c402b8022018400a865b0496215c015829905220a2c3d887df0fde01a4036802f015100ae00880150c86018432d802b05c61bd4172838b00a600c4039402b80c2005432d824b00ca0914034802f00da0264090813511660af4184802a80db004400a865b00c201a442b80c915d901a604b82c3072216fa032c061002a196c12582bf00ca01a201dc0150cb60b0c002803b00f901a600888571552289454740658022135c3ef885705ae026c09080ef026a027c02b88b300a60af426c81fd0a36125c11182210665018600a865b049601941c885130a2a142c16a8a9b001200ee01d806080cf005401980170fc2211c003809e80c3004400a8a190b9a0182032c0150cb601942148425005e0794036804501d5019600880150cb6092c03282af00e6105400f822880cb077452382d3044e081428f85a500ca10a2031c0150cb60e4c1f08147084e00c4006c00d0f8500c60088857082a2574556400d879212740ee8095040a0b4432c8227001900660088111005e196c121831f093a026432081230582164a008c01100620062001c00300c501761ca812b073e0fda01bc1e5008a00da02dc12505f1001624f800480b30c5c400403380662162028c49f11b9011e24d80b88073183c44e8896806b1564317852f1112011c30789c505d6167c44e83e88037017401a882d0122006a011c10b1136014200dc809003600e4136882e803700e4417801b106207bc2ec87f68037019c3f38035105a0a2c31b82a500d20f6418080590f7a))) (q (ReplayFast.packedGroup 3 0x111431e83d9145e123408e86c6801f0054007841f002d003e007849d0a3100262ea80088033109c00d4017820e006a00ac0ff0035004e082801a802310ec00d400f8726006a006c38b0035002e1ed801a80130044428400780222172002c0010a5e222431789b9000a14bc01a8559002a049417881fd03ee012c498849d120e25c2002c52f0c5e00d42ac88e90bda0bbc07b8039073e2352001c0150bbe006a000c00100de03ca000c001022215640088001022200a40048003000a127428d81e3054a0032002c011000a0024000801b0ba2215c014811104960f9402f40058022000400d85d110ae00a400280030016) (q (ReplayFast.packedGroup 2 0x2454a400d83de013a005c1ef0013176400e4003801e0024005800300b1002e4ce8009801200541234009801e00242ec80588013005412380090bae002a004c015048e00242eb800c80130024007c015003d0036008852f0be627140068019001e004c1444015888a005431e83d9091a052c10685ea802b) (ReplayFast.packedGroup 1 0x2000c00480050019000e00180068013000c0038009001600ca004c00303de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h96 h100 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1100 70),(R u44 Z2226 44),Z3246⟩,⟨(R u71 (R u70 Z344 70) 71),(R u32 Z1376 32),Z2477,Z3515⟩,⟨Z618,(R u32 Z1540 32),(R u120 Z2691 120),Z3908⟩,⟨Z892,(R (R u100 Z1851 100) u108 108),(R u120 Z2892 120),Z3997⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4130 u107 107),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1152 71),(R Z2323 u125 125),(R u32 Z3271 32)⟩,⟨Z433,Z1409,Z2537,Z3615⟩,⟨(R u70 Z676 70),(R u32 Z1589 32),(R Z2752 u125 125),Z3936⟩,⟨Z933,(R u70 Z1941 70),(R u121 Z2937 121),Z4015⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4148,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1252 121),Z2365,(R Z3313 u96 96)⟩,⟨Z490,Z1459,Z2604,Z3783⟩,⟨(R u32 Z745 32),Z1693,(R u120 Z2791 120),(R Z3959 u107 107)⟩,⟨Z988,(R u71 Z1999 71),Z3087,Z4041⟩⟩,⟨⟨(R u71 Z301 71),(R Z1321 u122 122),Z2388,Z3373⟩,⟨Z561,(R u32 Z1494 32),Z2662,Z3861⟩,⟨(R u65 Z837 65),(R u100 Z1775 100),(R u120 Z2838 120),Z3977⟩,⟨Z1043,(R u121 Z2107 121),Z3158,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1116 7),(R u44 Z2233 44),Z3256⟩,⟨(R u65 Z399 65),(R u32 Z1381 32),Z2485,Z3566⟩,⟨(R Z627 u69 69),Z1572,(R u61 Z2702 61),(R Z3920 u107 107)⟩,⟨Z897,Z1884,(R u120 Z2900 120),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4134,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1158,(R Z2328 u125 125),(R u32 Z3280 32)⟩,⟨Z450,Z1416,(R (R Z2565 u49 49) u58 58),Z3620⟩,⟨(R u71 Z714 71),(R u32 Z1612 32),Z2771,Z3943⟩,⟨Z945,(R u70 Z1949 70),(R u121 Z2944 121),(R Z4022 u107 107)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4153,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1260 121),Z2369,Z3320⟩,⟨Z503,Z1466,(R (R Z2620 u49 49) u59 59),Z3791⟩,⟨Z772,(R u100 Z1721 100),Z2796,Z3963⟩,⟨Z999,(R u71 Z2004 71),(R (R Z3102 u108 108) u122 122),Z4046⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1346 u25 25) u59 59),Z2412,Z3382⟩,⟨Z570,Z1516,(R u120 (R u100 Z2679 100) 120),Z3866⟩,⟨Z860,(R u100 Z1826 100),Z2843,Z3981⟩,⟨(R Z1053 u69 69),(R (R Z2142 u41 41) u58 58),Z3199,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1129 7),(R u44 Z2242 44),(R Z3260 u125 125)⟩,⟨(R u65 Z408 65),(R u32 Z1388 32),(R u121 Z2519 121),Z3572⟩,⟨Z656,Z1578,Z2736,Z3925⟩,⟨Z907,Z1892,(R u120 Z2905 120),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4139,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1186 u56 56),Z2356,Z3293⟩,⟨Z459,(R Z1423 u96 96),Z2583,Z3721⟩,⟨(R u71 Z723 71),(R u65 Z1673 65),(R u120 Z2782 120),Z3947⟩,⟨Z951,Z1958,(R u121 Z3029 121),Z4030⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4159,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1292 u25 25) u58 58),Z2376,Z3333⟩,⟨(R Z525 u107 107),(R Z1478 u125 125),Z2643,Z3817⟩,⟨(R Z791 u96 96),(R u100 Z1730 100),Z2817,Z3967⟩,⟨Z1003,(R u120 Z2045 120),(R u61 (R u57 Z3111 57) 61),(R Z4053 u107 107)⟩⟩,⟨⟨(R u71 Z313 71),Z1366,Z2424,Z3390⟩,⟨(R Z577 u108 108),(R Z1528 u96 96),(R u100 Z2683 100),Z3876⟩,⟨Z875,(R u100 Z1837 100),Z2847,Z3985⟩,⟨(R u6 Z1077 6),(R Z2165 u108 108),(R Z3208 u125 125),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4125 u107 107),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1144 71),Z2306,Z3265⟩,⟨Z417,(R u32 Z1394 32),(R u121 Z2528 121),Z3578⟩,⟨(R u70 Z668 70),(R Z1583 u96 96),(R Z2747 u125 125),Z3929⟩,⟨Z926,(R u6 Z1924 6),(R u120 Z2909 120),Z4011⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4144,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1210 u96 96),Z2360,(R u120 Z3301 120)⟩,⟨Z468,Z1428,(R Z2591 u122 122),Z3763⟩,⟨(R u71 Z730 71),(R u65 Z1682 65),Z2786,Z3951⟩,⟨Z976,(R u71 Z1991 71),(R Z3050 u107 107),Z4034⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4166,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1317 u122 122),Z2380,Z3351⟩,⟨(R u44 Z540 44),(R u32 Z1482 32),Z2647,Z3854⟩,⟨(R u65 Z830 65),Z1744,(R u120 Z2834 120),Z3973⟩,⟨Z1035,(R u120 (R u100 Z2054 100) 120),(R u61 (R u57 Z3118 57) 61),Z4057⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1372,Z2459,Z3508⟩,⟨Z609,(R Z1533 u96 96),(R u100 Z2687 100),Z3901⟩,⟨Z882,(R (R u100 Z1847 100) u108 108),(R u120 Z2886 120),Z3993⟩,⟨(R u70 Z1093 70),(R (R Z2169 u108 108) u122 122),Z3242,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1102 70),(R u44 Z2227 44),Z3247⟩,⟨(R u71 (R u70 Z345 70) 71),Z1377,(R Z2482 u108 108),Z3547⟩,⟨Z619,(R u32 Z1541 32),(R u120 (R u100 Z2692 100) 120),Z3910⟩,⟨Z894,Z1880,(R u120 Z2893 120),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4131 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1153 71),(R Z2325 u125 125),(R u32 Z3274 32)⟩,⟨Z437,Z1410,Z2541,Z3616⟩,⟨(R u70 Z677 70),(R u32 Z1608 32),Z2753,Z3937⟩,⟨Z935,(R u70 Z1944 70),(R u121 Z2938 121),Z4017⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4150,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1255 121),Z2366,Z3317⟩,⟨Z493,Z1460,(R (R Z2615 u49 49) u59 59),Z3784⟩,⟨(R u32 Z751 32),Z1699,(R u120 Z2792 120),(R Z3960 u107 107)⟩,⟨Z992,(R u71 Z2000 71),(R (R Z3099 u108 108) u122 122),Z4042⟩⟩,⟨⟨(R u71 Z302 71),Z1322,Z2394,Z3375⟩,⟨Z564,Z1512,(R u120 Z2674 120),Z3862⟩,⟨Z840,(R u100 Z1778 100),(R u120 Z2839 120),Z3978⟩,⟨Z1045,(R u121 Z2109 121),Z3172,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),(R u44 Z2235 44),Z3257⟩,⟨(R u65 Z402 65),(R u32 Z1382 32),(R Z2486 u108 108),Z3568⟩,⟨(R Z628 u69 69),Z1573,Z2729,Z3921⟩,⟨Z898,Z1886,(R u120 Z2901 120),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4135,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1163,Z2329,(R u32 Z3283 32)⟩,⟨Z451,Z1417,(R (R Z2566 u49 49) u58 58),Z3627⟩,⟨(R u71 Z717 71),(R u32 Z1613 32),(R Z2777 u56 56),Z3944⟩,⟨Z947,(R u70 Z1950 70),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4024⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4155,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1261 121),Z2371,Z3321⟩,⟨Z506,Z1468,Z2640,Z3792⟩,⟨Z778,(R u100 Z1722 100),Z2797,Z3964⟩,⟨Z1000,Z2005,(R (R Z3104 u108 108) u122 122),Z4047⟩⟩,⟨⟨(R u71 Z310 71),(R Z1347 u59 59),Z2416,Z3384⟩,⟨Z574,Z1517,(R u120 Z2680 120),Z3868⟩,⟨Z863,(R u100 Z1828 100),Z2844,Z3982⟩,⟨(R u6 Z1069 6),Z2152,(R (R Z3205 u122 122) u125 125),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4122,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1130 7),Z2276,(R Z3261 u125 125)⟩,⟨(R u65 Z409 65),Z1390,(R u121 Z2522 121),Z3574⟩,⟨(R u70 Z661 70),Z1579,Z2738,Z3926⟩,⟨Z913,Z1895,(R u120 Z2906 120),Z4006⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,(R u120 Z1193 120),Z2357,(R u120 Z3295 120)⟩,⟨Z460,(R Z1424 u96 96),Z2586,Z3722⟩,⟨(R u71 Z726 71),(R u65 Z1676 65),(R u120 Z2783 120),Z3948⟩,⟨Z972,(R u7 Z1973 7),(R u121 Z3036 121),Z4031⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4160,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1293 u25 25) u58 58),Z2377,Z3335⟩,⟨(R Z526 u107 107),(R Z1479 u125 125),Z2644,Z3824⟩,⟨(R u65 Z821 65),(R u100 Z1731 100),Z2823,Z3968⟩,⟨Z1031,(R u100 Z2048 100),(R u61 (R u57 Z3112 57) 61),Z4054⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1369,(R Z2430 u107 107),Z3425⟩,⟨(R Z578 u108 108),(R Z1529 u96 96),(R u120 Z2684 120),Z3881⟩,⟨Z876,(R u100 Z1838 100),Z2849,Z3986⟩,⟨(R u70 Z1086 70),(R (R Z2166 u108 108) u122 122),(R (R Z3209 u122 122) u125 125),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4126 u107 107),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1146 71),Z2311,Z3267⟩,⟨Z421,Z1403,(R u121 Z2529 121),Z3579⟩,⟨(R u70 Z670 70),(R Z1584 u96 96),(R Z2748 u125 125),Z3930⟩,⟨Z928,(R u6 Z1925 6),(R u120 Z2910 120),Z4012⟩⟩,⟨⟨⟨Z188,Z4145,Z188,Z188⟩,(R u121 Z1246 121),Z2361,Z3302⟩,⟨Z472,Z1455,(R Z2592 u122 122),Z3775⟩,⟨(R u71 Z732 71),(R u65 Z1684 65),Z2787,Z3952⟩,⟨Z977,(R u71 Z1993 71),Z3052,(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4167,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1318 u122 122),Z2381,Z3352⟩,⟨Z548,(R u32 Z1485 32),Z2649,Z3858⟩,⟨(R u65 Z832 65),Z1746,(R u120 Z2835 120),Z3974⟩,⟨Z1037,(R u121 Z2096 121),(R u61 (R u57 Z3122 57) 61),Z4058⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1373,Z2464,Z3509⟩,⟨Z610,Z1534,Z2688,Z3902⟩,⟨Z884,(R u100 Z1848 100),(R u120 Z2887 120),Z3994⟩,⟨(R u70 Z1095 70),(R u44 Z2179 44),Z3243,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1103 70),(R u44 Z2229 44),Z3254⟩,⟨(R u1 Z370 1),Z1379,(R Z2483 u108 108),Z3563⟩,⟨Z622,(R u32 Z1544 32),(R u100 Z2693 100),Z3912⟩,⟨Z895,Z1881,(R u120 Z2896 120),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4132,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1155 71),(R Z2326 u125 125),Z3276⟩,⟨Z440,Z1411,(R (R Z2562 u49 49) u58 58),Z3617⟩,⟨(R u70 Z679 70),(R u32 Z1609 32),Z2758,Z3938⟩,⟨Z939,(R u70 Z1946 70),(R u121 Z2942 121),Z4018⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4151,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1257 121),Z2367,Z3318⟩,⟨Z496,Z1462,(R (R Z2616 u49 49) u59 59),Z3786⟩,⟨(R u32 Z758 32),Z1701,(R u120 Z2793 120),Z3961⟩,⟨Z994,(R u71 Z2002 71),(R Z3100 u122 122),Z4043⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1344 u25 25) u59 59),Z2410,Z3378⟩,⟨Z565,Z1513,(R u100 Z2676 100),Z3863⟩,⟨Z845,Z1784,(R u120 Z2840 120),Z3979⟩,⟨Z1048,Z2117,(R Z3184 u58 58),(R Z4067 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1120 7),(R u44 Z2236 44),(R Z3258 u125 125)⟩,⟨(R u65 Z403 65),Z1384,(R Z2487 u108 108),Z3569⟩,⟨Z633,Z1575,Z2730,Z3922⟩,⟨Z902,Z1889,(R u120 Z2902 120),Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4137,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 Z1168 32),Z2332,Z3291⟩,⟨Z454,Z1421,Z2570,Z3708⟩,⟨(R u71 Z720 71),(R (R Z1661 u41 41) u49 49),(R u120 Z2780 120),Z3945⟩,⟨Z949,(R u70 Z1951 70),(R u121 Z3026 121),Z4027⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4156,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1269,Z2372,Z3328⟩,⟨Z512,(R Z1476 u125 125),Z2641,Z3810⟩,⟨(R Z786 u96 96),Z1724,Z2804,Z3965⟩,⟨Z1001,(R u100 Z2038 100),(R u61 (R u57 Z3106 57) 61),Z4048⟩⟩,⟨⟨(R u71 Z311 71),Z1354,Z2418,Z3385⟩,⟨(R Z575 u108 108),Z1525,(R u100 Z2681 100),Z3874⟩,⟨Z872,(R u100 Z1829 100),Z2845,Z3983⟩,⟨(R u6 Z1073 6),Z2161,(R (R Z3206 u122 122) u125 125),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4123 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1139 71),Z2303,(R Z3263 u125 125)⟩,⟨(R u65 Z411 65),(R u32 Z1392 32),(R u121 Z2523 121),Z3575⟩,⟨(R u70 Z664 70),(R Z1581 u96 96),Z2742,Z3927⟩,⟨Z916,(R Z1900 u69 69),(R u120 Z2907 120),Z4009⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4141,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u120 Z1196 120),Z2358,Z3296⟩,⟨Z463,(R Z1426 u96 96),(R Z2588 u122 122),Z3756⟩,⟨(R u71 Z727 71),(R u65 Z1679 65),Z2784,Z3949⟩,⟨Z973,(R u7 Z1977 7),(R u121 Z3038 121),Z4032⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4161,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1295 u58 58),Z2378,Z3337⟩,⟨Z527,(R Z1480 u125 125),Z2645,Z3825⟩,⟨(R u65 Z824 65),(R u100 Z1733 100),(R Z2830 u56 56),Z3969⟩,⟨Z1032,(R u120 (R u100 Z2049 100) 120),(R u61 (R u57 Z3116 57) 61),Z4055⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1370,(R Z2433 u107 107),Z3437⟩,⟨(R Z579 u108 108),(R Z1530 u96 96),(R u120 (R u100 Z2685 100) 120),Z3897⟩,⟨Z878,(R u100 Z1841 100),Z2850,Z3987⟩,⟨(R u70 Z1089 70),(R (R Z2167 u108 108) u122 122),(R Z3210 u122 122),(R Z4080 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4127 u107 107),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1148 71),Z2315,(R u32 Z3268 32)⟩,⟨Z424,Z1404,(R u121 Z2531 121),Z3613⟩,⟨(R u70 Z673 70),(R Z1585 u96 96),(R Z2750 u125 125),Z3934⟩,⟨Z929,(R u70 Z1938 70),(R u120 Z2911 120),Z4013⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4146,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1249 121),Z2362,(R u120 Z3304 120)⟩,⟨Z474,Z1456,(R Z2593 u122 122),Z3776⟩,⟨Z735,(R u65 Z1685 65),Z2788,Z3957⟩,⟨Z982,(R u71 Z1994 71),(R (R Z3074 u58 58) u59 59),Z4039⟩⟩,⟨⟨(R u7 Z287 7),(R Z1319 u122 122),Z2382,Z3353⟩,⟨Z554,(R u32 Z1492 32),Z2651,Z3859⟩,⟨(R u65 Z834 65),Z1760,(R u120 Z2836 120),Z3975⟩,⟨Z1039,(R u121 Z2098 121),(R u61 (R u57 Z3123 57) 61),Z4060⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1374,Z2469,Z3510⟩,⟨Z612,(R u32 Z1535 32),(R u100 Z2689 100),Z3904⟩,⟨Z886,(R (R u100 Z1849 100) u108 108),(R u120 Z2889 120),(R Z3995 u107 107)⟩,⟨(R u70 Z1097 70),(R (R Z2196 u41 41) u59 59),Z3244,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4113 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1105,(R u44 Z2230 44),Z3255⟩,⟨(R u65 Z396 65),(R u32 Z1380 32),(R Z2484 u108 108),Z3564⟩,⟨Z625,Z1571,Z2700,Z3918⟩,⟨Z896,Z1883,(R u120 Z2897 120),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4133,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1156 71),(R Z2327 u125 125),(R u32 Z3277 32)⟩,⟨Z448,Z1415,(R (R Z2563 u49 49) u58 58),Z3619⟩,⟨(R u7 Z703 7),(R u32 Z1610 32),Z2770,Z3942⟩,⟨Z942,(R u70 Z1947 70),(R u121 Z2943 121),Z4021⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4152,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1258 121),Z2368,Z3319⟩,⟨Z501,Z1465,(R (R Z2618 u49 49) u59 59),Z3789⟩,⟨Z769,Z1710,(R u120 Z2794 120),Z3962⟩,⟨Z998,(R u71 Z2003 71),(R (R Z3101 u108 108) u122 122),Z4045⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1345 u25 25) u59 59),Z2411,Z3380⟩,⟨Z567,Z1514,(R u120 Z2678 120),Z3864⟩,⟨Z856,(R Z1798 u107 107),(R u120 Z2841 120),Z3980⟩,⟨(R Z1051 u69 69),(R u44 Z2132 44),Z3198,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1127 7),(R u44 Z2239 44),(R Z3259 u125 125)⟩,⟨(R u65 Z405 65),(R u32 Z1386 32),(R u121 Z2516 121),Z3570⟩,⟨(R u6 Z650 6),Z1576,Z2733,Z3924⟩,⟨Z905,Z1890,(R u120 Z2903 120),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4138,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 Z1174 32),Z2341,(R u120 Z3292 120)⟩,⟨Z457,(R Z1422 u96 96),Z2579,Z3716⟩,⟨(R u71 Z721 71),(R u65 Z1670 65),(R u120 Z2781 120),Z3946⟩,⟨Z950,Z1952,(R u121 Z3027 121),Z4029⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4157,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1291 u25 25) u58 58),Z2374,Z3331⟩,⟨(R Z522 u107 107),(R Z1477 u125 125),Z2642,Z3816⟩,⟨(R Z789 u96 96),Z1727,Z2806,Z3966⟩,⟨Z1002,(R u120 (R u100 Z2043 100) 120),(R u61 (R u57 Z3110 57) 61),Z4049⟩⟩,⟨⟨(R u71 Z312 71),Z1365,Z2422,Z3388⟩,⟨(R Z576 u108 108),Z1526,Z2682,Z3875⟩,⟨Z873,(R u100 Z1832 100),Z2846,Z3984⟩,⟨(R u6 Z1074 6),(R (R Z2164 u108 108) u122 122),(R (R Z3207 u122 122) u125 125),Z4075⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4124 u107 107),Z35,Z35⟩,(R u71 Z1142 71),Z2304,Z3264⟩,⟨(R u65 Z412 65),(R u32 Z1393 32),(R u121 Z2525 121),Z3577⟩,⟨(R u70 Z667 70),(R Z1582 u96 96),Z2745,Z3928⟩,⟨Z925,(R Z1901 u69 69),(R u120 Z2908 120),Z4010⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4142,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u120 Z1202 120),Z2359,(R u120 Z3298 120)⟩,⟨Z466,(R Z1427 u96 96),(R Z2589 u122 122),Z3762⟩,⟨(R u71 Z729 71),(R u65 Z1681 65),Z2785,Z3950⟩,⟨Z975,(R u71 Z1988 71),(R u121 Z3040 121),Z4033⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4165,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1312,Z2379,Z3339⟩,⟨(R u44 Z534 44),Z1481,Z2646,Z3830⟩,⟨(R u65 Z826 65),Z1736,(R u120 Z2833 120),Z3970⟩,⟨Z1034,(R u120 Z2051 120),(R u61 (R u57 Z3117 57) 61),Z4056⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1371,(R Z2434 u107 107),Z3454⟩,⟨Z580,(R Z1531 u96 96),(R u120 Z2686 120),Z3898⟩,⟨Z880,(R (R u100 Z1846 100) u108 108),Z2858,Z3988⟩,⟨(R u70 Z1091 70),(R Z2168 u122 122),Z3211,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4129 u107 107),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1150 71),Z2317,Z3270⟩,⟨Z431,Z1405,(R u121 Z2532 121),Z3614⟩,⟨(R u70 Z674 70),Z1586,(R Z2751 u125 125),Z3935⟩,⟨Z931,(R u70 Z1940 70),(R u121 Z2936 121),Z4014⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4147,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1251 121),Z2363,(R u120 Z3307 120)⟩,⟨Z484,Z1457,Z2594,Z3780⟩,⟨Z739,Z1687,(R u120 Z2790 120),Z3958⟩,⟨Z983,(R u71 Z1997 71),Z3085,Z4040⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1320 u122 122),Z2383,Z3372⟩,⟨Z555,(R u32 Z1493 32),Z2656,Z3860⟩,⟨(R u65 Z835 65),Z1763,(R u120 Z2837 120),Z3976⟩,⟨Z1041,(R u121 Z2100 121),(R u61 (R u57 Z3124 57) 61),Z4061⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1375,Z2475,Z3512⟩,⟨Z616,(R u32 Z1538 32),(R u120 (R u100 Z2690 100) 120),Z3906⟩,⟨Z889,(R (R u100 Z1850 100) u108 108),(R u120 Z2890 120),(R Z3996 u107 107)⟩,⟨(R u70 Z1099 70),(R u44 Z2224 44),Z3245,Z4085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
