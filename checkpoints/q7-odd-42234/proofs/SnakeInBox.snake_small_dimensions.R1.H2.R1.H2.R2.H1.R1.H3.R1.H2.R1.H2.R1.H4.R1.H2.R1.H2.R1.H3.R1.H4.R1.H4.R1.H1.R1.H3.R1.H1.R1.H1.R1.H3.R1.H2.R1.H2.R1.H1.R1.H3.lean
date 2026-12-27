import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140203907735783) (lf 286739) (lf 286739)) (node (lf 24741763391523) (lf 15301640199) (lf 24741763391523) (lf 24741763391523)) (lf 103916399665325) (lf 6241804309)) (node (node (lf 9961593105864873607174) (lf 1153060608667254972) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 12080971816) (lf 128104447402121) (lf 128104447402121)) (lf 292768064666468384) (lf 123709890977949)) (node (node (lf 118209782210711) (lf 3277079) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (lf 56630151012419) (lf 59930162274341)) (node (node (lf 10805813397) (lf 1105925) (lf 10805813397) (lf 10805813397)) (lf 66524816023607) (lf 1679437) (lf 9150634525732254580904))) (node (node (node (lf 172037) (lf 132507192107185) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 11274616849) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 14430036119)) (node (node (lf 1187977) (lf 141304358969569) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 12483723322) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 14698602703)) (node (node (lf 84122774184073) (lf 3309867) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849709) (lf 16107880534) (lf 132503030849709) (lf 132503030849709)) (lf 8486430125394151096454) (lf 61029808365639)) (node (node (lf 12819112095) (lf 12885426181) (lf 12819112095) (lf 12819112095)) (lf 101717107875993) (lf 15906513101) (lf 130857723322570))) (node (node (node (lf 1122313) (lf 8892402629997261095088) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 15033171985) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 1794139)) (node (node (lf 1220629) (lf 3162371) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 117659958689846) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 6510215200)) (node (node (lf 50031738740763) (lf 3350935) (lf 50031738740763) (lf 50031738740763)) (node (lf 11289668611578869858322) (lf 136354475212896) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 114912455614601) (lf 1908841)) (node (node (lf 53330676293657) (lf 1966085) (lf 53330676293657) (lf 53330676293657)) (lf 33539064487963) (lf 13893198023) (lf 139104396091627))) (node (node (node (lf 1286289) (lf 17249018089) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 92369177608216) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833759) (lf 53332555816989)) (node (node (lf 47832447000599) (lf 3260685) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 6778626117) (lf 6913040483)) (node (node (lf 1286173) (lf 3342685) (lf 1286173) (lf 1286173)) (node (lf 252231819058266134) (lf 138554169589866) (lf 252231819058266134) (lf 252231819058266134)) (lf 58829979607107) (lf 136905372803303)) (node (node (lf 8265006124671624773776) (lf 1474567) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466155389082) (lf 132505178579145) (lf 9298240007367613317292)))) (node (node (node (node (lf 1204357) (lf 140203907735727) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 15704342535) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 139100906021021) (lf 6174687252)) (node (node (lf 1302663) (lf 1040446) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 109962437656616) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421873) (lf 139103322218653)) (node (node (lf 7896026205551422750854) (lf 3277083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 486444291670442020)) (node (node (lf 14832345237) (lf 1089553) (lf 14832345237) (lf 14832345237)) (lf 35737953443865) (lf 5436448837) (lf 61030211084363))) (node (node (node (lf 1220741) (lf 141303419363537) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 12214255633) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211759) (lf 136903762043081)) (node (node (lf 1204243) (lf 141304358772929) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 14631207002) (lf 129205167038635) (lf 129205167038635)) (lf 141300197630113) (lf 17114554527)) (node (node (lf 101715631349911) (lf 3162419) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751766697) (lf 123159932829786) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453701) (lf 468430992672604198)) (node (node (lf 1302683) (lf 14362001413) (lf 1302683) (lf 1302683)) (lf 106115288703129) (lf 8707854109071898132676) (lf 130857655943338))) (node (node (node (lf 79791760605864921497911300) (lf 811091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 15435874321) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117051) (lf 50583642390554)) (node (node (lf 10182728842672787832836) (lf 3227907) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094042157) (lf 126456051843126) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 17248821469)) (node (node (lf 102815008792731) (lf 3162439) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058213) (lf 128658162139236) (lf 12685058213) (lf 12685058213)) (lf 128107668906181) (lf 66527500755017)) (node (node (lf 88521357631641) (lf 16912449541) (lf 88521357631641) (lf 88521357631641)) (lf 279256166205636634) (lf 16040714439) (lf 130307900350669))) (node (node (node (lf 1417349) (lf 68726792364093) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325284) (lf 105563317338136) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371810785588751483038) (lf 68725718605901)) (node (node (lf 84022336846697872777953286) (lf 3211535) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 7181492323)) (node (node (lf 6241361947) (lf 3195245) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091735) (lf 17047617662) (lf 105015777091735) (lf 105015777091735)) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 2885984291) (lf 12482723847) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 8855446076609906966672) (lf 61030076833839)))) (node (node (node (node (lf 1335431) (lf 140203773485231) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 16643981319) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 1761367)) (node (node (lf 1695903) (lf 141304358887615) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 125355600674856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 15101288655)) (node (node (lf 31337759301653) (lf 3293473) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (lf 118211393167559) (lf 15638241445)) (node (node (lf 2214846491) (lf 11274616837) (lf 2214846491) (lf 2214846491)) (lf 11511056563710617518104) (lf 7315497029) (lf 495455339820105802))) (node (node (node (lf 73735) (lf 141303419347153) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 12885426193) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956063) (lf 123709622395033)) (node (node (lf 1812127763) (lf 141304224555201) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 15704948842) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 1144037465285836958)) (node (node (lf 6789122479188201341064) (lf 3309875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 16107913306) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 468418346611163204) (lf 128108608413863)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 9150449853405433594024) (lf 7449747535) (lf 59930565189677))) (node (node (node (lf 7379454313395251101828) (lf 2072825) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486285992611741450374) (lf 1966097) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117039) (lf 14832853147)) (node (node (lf 99516339658901) (lf 3178761) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315365933) (lf 138550679928886) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 17248821457)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (node (lf 1499191) (lf 139653278580836) (lf 1499191) (lf 1499191)) (lf 8560226109437932765320) (lf 66527500738601)) (node (node (lf 123705863954585) (lf 139271) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559979) (lf 53331750395977) (lf 139104396091621))) (node (node (node (lf 1679533) (lf 68726725247036) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260913) (lf 6510321693)) (node (node (lf 100615582834835) (lf 3326223) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228259887) (lf 119859653066816) (lf 4228259887) (lf 4228259887)) (lf 1026932878448541828) (lf 7181459491)) (node (node (lf 4093878293) (lf 3211631) (lf 4093878293) (lf 4093878293)) (lf 104465954168998) (lf 129207314784459) (lf 132506789388457)) (node (node (lf 3422871587) (lf 13422362631) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 680003) (lf 69826438291503)))) (node (node (node (node (lf 1597603) (lf 9372026984762365821102) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 17046683655) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 47834259308566)) (node (node (lf 139273) (lf 141304359002353) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 136350717116456) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 17114603735)) (node (node (lf 252215324504653832) (lf 3227943) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 35737416605737) (lf 123159664394326) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173379) (lf 15369543845)) (node (node (lf 4228112411) (lf 12214255621) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 14832738507) (lf 131407546245323))) (node (node (node (lf 1122439) (lf 132506789224625) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 14362001425) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 1117015867454570648)) (node (node (lf 10134659219) (lf 9482770506747171700960) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 17047126142) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 53332555735073)) (node (node (lf 7969822190145161576584) (lf 3178813) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405347) (lf 125359358771296) (lf 3691405347) (lf 3691405347)) (lf 119310502125765) (lf 1071984270166769830)) (node (node (lf 53330676293663) (lf 15435874309) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 14027448523) (lf 68726792429613))) (node (node (node (lf 368669) (lf 2072757) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 140200551866551) (lf 1810525)) (node (node (lf 30238247673875) (lf 3326217) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 6778560579) (lf 123709890961569)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (node (lf 30239992635415) (lf 138553901154406) (lf 30239992635415) (lf 30239992635415)) (lf 1663051) (lf 132506789404901)) (node (node (lf 123708011454621) (lf 10200743943) (lf 123708011454621) (lf 123708011454621)) (lf 104466222637226) (lf 132505178595533) (lf 139104396091565))) (node (node (node (lf 647185) (lf 17249050813) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 16107372568) (lf 101716705222823) (lf 101716705222823)) (lf 35738221944865) (lf 8389369885)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243495) (lf 128655746220096) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 59930162520101)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 104465886920854) (lf 129207314768067) (lf 132506789159081)) (node (node (lf 11476967587) (lf 14630469639) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 5839151123) (lf 132507192090855))))) (node (node (node (node (node (lf 548883) (lf 132507192058063) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 15301927012) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 5570600981)) (node (node (lf 1302673) (lf 2089087) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 100066832859176) (lf 97318121808009) (lf 97318121808009)) (lf 292768064398032928) (lf 139103053766861)) (node (node (lf 6715326495144419672198) (lf 3162395) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 486445941139456068)) (node (node (lf 12684894365) (lf 1089543) (lf 12684894365) (lf 12684894365)) (lf 31339772715033) (lf 5167996997) (lf 9150666052578913616040))) (node (node (node (lf 303109) (lf 141303419363561) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 11275477032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244535) (lf 118761685827734)) (node (node (lf 1319057) (lf 141304358969537) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 12886376512) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728417) (lf 17114554583)) (node (node (lf 101715094462613) (lf 3178801) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783081) (lf 136353804124246) (lf 106114751783081) (lf 106114751783081)) (lf 8486466157489772093574) (lf 61029808136231)) (node (node (lf 1319071) (lf 12885991488) (lf 1319071) (lf 1319071)) (lf 136901614297257) (lf 14832738501) (lf 130857723322538))) (node (node (node (lf 40134926082057) (lf 9445818464107209818288) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 15033573472) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405495) (lf 51133398278171)) (node (node (lf 1677893651) (lf 3187075) (lf 1677893651) (lf 1677893651)) (node (lf 4094009387) (lf 119858981978166) (lf 4094009387) (lf 4094009387)) (lf 5570650179) (lf 53332488618016)) (node (node (lf 50031738707987) (lf 3178821) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090997) (lf 138553498501216) (lf 12685090997) (lf 12685090997)) (lf 128106595147913) (lf 66527500755045)) (node (node (lf 87045020344130017658339344) (lf 1966213) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638576115755) (lf 1695947) (lf 132507057873101))) (node (node (node (lf 1417361) (lf 17249018041) (lf 1417361) (lf 1417361)) (node (lf 57727649128487) (lf 12080840728) (lf 57727649128487) (lf 57727649128487)) (lf 7084410014100092207262) (lf 6241869901)) (node (node (lf 30238650327059) (lf 3293453) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992677) (lf 128655343566906) (lf 12684992677) (lf 12684992677)) (lf 97926681079912863791333380) (lf 7181475939)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (node (lf 279253966913847318) (lf 139653681234026) (lf 279253966913847318) (lf 279253966913847318)) (lf 12175256455500821782594) (lf 132506789404873)) (node (node (lf 8265006124671624741008) (lf 1474695) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1548349) (lf 132506252353741) (lf 1957999)))) (node (node (node (node (lf 1335429) (lf 140203773485287) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 15704580202) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557138605) (lf 5503483924)) (node (node (lf 1433735) (lf 8523726910) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421857) (lf 1135028616763637916)) (node (node (lf 1253401) (lf 3178785) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 486445941139210276)) (node (node (lf 14832607389) (lf 1187973) (lf 14832607389) (lf 14832607389)) (lf 66524816023593) (lf 6241787981) (lf 59930565173323))) (node (node (node (lf 1351813) (lf 141303419347177) (lf 1351813) (lf 1351813)) (node (lf 30239724216359) (lf 12215001142) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 119311441666201)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 15033860192) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 17114521807)) (node (node (lf 119307817394327) (lf 3195187) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 125358956118106) (lf 132503030833321) (lf 132503030833321)) (lf 57729796874311) (lf 495453140528185382)) (node (node (lf 12819095703) (lf 14362386518) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 1695823) (lf 1941613))) (node (node (node (lf 110512261243017) (lf 811059) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875298467) (lf 15436226662) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372719) (lf 414381199000682522)) (node (node (lf 86321931657363) (lf 3260675) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 128655075131446) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 15101304993)) (node (node (lf 120407194837147) (lf 3211591) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058197) (lf 16107995236) (lf 12685058197) (lf 12685058197)) (lf 128106595131529) (lf 66527500754985)) (node (node (lf 106113677910173) (lf 16912523388) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205571098) (lf 1958095) (lf 130307900350637))) (node (node (node (lf 1679493) (lf 8389492828) (lf 1679493) (lf 1679493)) (node (lf 3837174991453258285064) (lf 109961363914776) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9371810785588483047582) (lf 68725718605853)) (node (node (lf 84023517438318590189256710) (lf 3244303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 6913024067)) (node (node (lf 2214830101) (lf 3309933) (lf 2214830101) (lf 2214830101)) (node (lf 101717107859607) (lf 138555109113976) (lf 101717107859607) (lf 101717107859607)) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 3422855203) (lf 12483354682) (lf 3422855203) (lf 3422855203)) (lf 68723570860077) (lf 8855446076609906933904) (lf 69826438324303)))) (node (node (node (node (lf 1597575) (lf 140203773452495) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 16644104312) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 47834326425623)) (node (node (lf 1695919) (lf 17249067199) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 126455112319016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 17114603739)) (node (node (lf 18143619768329) (lf 3227941) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781505959783715651750) (lf 138551887888456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486189767) (lf 128108474179749)) (node (node (lf 2214846487) (lf 11275378728) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 7315628109) (lf 495455339820105770))) (node (node (node (lf 188423) (lf 141303419347121) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 12886089792) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 136904298930329)) (node (node (lf 3422740499) (lf 141303956250849) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 1966260) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 1144037465017401502)) (node (node (lf 7969714099905612644488) (lf 3178809) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855234388183685070992) (lf 136354072559706) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 468414498119122952) (lf 131407143297191)) (node (node (lf 35736342749213) (lf 15033475168) (lf 35736342749213) (lf 35736342749213)) (lf 9150418326558640242840) (lf 5302214727) (lf 68726792478797))) (node (node (node (lf 237585) (lf 2040037) (lf 237585) (lf 237585)) (node (lf 8486322021408760414342) (lf 1966225) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117023) (lf 121510733373595)) (node (node (lf 702645114753925252) (lf 3211529) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3984766962290204688420) (lf 139650191573046) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 4899512387) (lf 15101206689)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930791) (lf 128658296356966) (lf 34638441930791) (lf 34638441930791)) (lf 8560262138234951729288) (lf 57731139051561)) (node (node (lf 123708011454623) (lf 1187847) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559963) (lf 12396576851988690042896) (lf 132507057823949))) (node (node (node (lf 918828892453732484) (lf 68726725247036) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 125354526933016) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260897) (lf 68725987057741)) (node (node (lf 118207768879251) (lf 3178773) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (lf 1026932878649892996) (lf 1876069)) (node (node (lf 6241361941) (lf 3285391) (lf 6241361941) (lf 6241361941)) (lf 104465954168982) (lf 120410416439491) (lf 128108474212521)) (node (node (lf 6644097059) (lf 13422878792) (lf 6644097059) (lf 6644097059)) (lf 11658630518499585654812) (lf 679955) (lf 13503516619794991923246)))) (node (node (node (node (lf 873787397950718084) (lf 9372026984762097385646) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401632412) (lf 5839044630)) (node (node (lf 270353) (lf 141304359002337) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 138549740404776) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171361) (lf 15101255839)) (node (node (lf 252219172996694024) (lf 3162411) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 11215841098488869093392) (lf 125358687682646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127008023044291) (lf 1062977070777794724)) (node (node (lf 4228112407) (lf 12214902838) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 15906480331) (lf 131407546245291))) (node (node (node (lf 1237127) (lf 141303419117745) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 14362484822) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 1117012018962432152)) (node (node (lf 10403094675) (lf 9482770506747171700928) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 102266795671606) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033730115) (lf 6510313552)) (node (node (lf 7969822190145161560200) (lf 3277117) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691405331) (lf 126458870415456) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 127558852591782)) (node (node (lf 35736342732825) (lf 15436128358) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399027) (lf 14027448519) (lf 13429720636300764741676))) (node (node (node (lf 630813) (lf 1876149) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 16912621692) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 6510321755)) (node (node (lf 47830433718291) (lf 3178765) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 5167980613) (lf 141302345474257)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (lf 58829979623499) (lf 136904835916005)) (node (node (lf 123708011454617) (lf 10201653272) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637210) (lf 132505178595529) (lf 9298240007368016167116))) (node (node (node (lf 253959) (lf 16980484317) (lf 253959) (lf 253959)) (node (lf 97318121824393) (lf 136349643374616) (lf 97318121824393) (lf 97318121824393)) (lf 2398355985748246003744) (lf 105181121531399715726917660)) (node (node (lf 100615985488019) (lf 3162391) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468967) (lf 16107700288) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 55531981545509)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 1515577) (lf 981897982156300482) (lf 136904835670185)) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 6107586627) (lf 140203907735787))))) (node (node (node (node (node (lf 548899) (lf 132507192058031) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 15435874311) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021045) (lf 6241689621)) (node (node (lf 1433745) (lf 1040494) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 102265856147496) (lf 128104984289445) (lf 128104984289445)) (lf 292766964886405152) (lf 139103053766813)) (node (node (lf 7895918115861830975622) (lf 3195163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 119860189937736) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 486445941139456036)) (node (node (lf 14832378013) (lf 1106053) (lf 14832378013) (lf 14832378013)) (lf 66524279136297) (lf 6241755211) (lf 1925227))) (node (node (node (lf 565253) (lf 132507192074449) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 1474577) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 123709622509769)) (node (node (lf 1450129) (lf 141304358904033) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 13423247432) (lf 102815948431523) (lf 102815948431523)) (lf 106115288670369) (lf 14698602655)) (node (node (lf 119307280507029) (lf 3211569) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 138552827412566) (lf 132503030849705) (lf 132503030849705)) (lf 8486466157489704943750) (lf 495453140528414790)) (node (node (lf 10671579287) (lf 13422362629) (lf 10671579287) (lf 10671579287)) (lf 136901614297241) (lf 15906480325) (lf 1071986469458493610))) (node (node (node (lf 79790579942186610048679940) (lf 9445818464106941382832) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 15301640209) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405487) (lf 50583642456138)) (node (node (lf 1946329107) (lf 3195139) (lf 1946329107) (lf 1946329107)) (node (lf 7315234859) (lf 123157516910646) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 15101305049)) (node (node (lf 10404224882845128286226) (lf 3195205) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622757) (lf 139653010145376) (lf 12416622757) (lf 12416622757)) (lf 119311039013061) (lf 57731273498697)) (node (node (lf 87046200935750735069642768) (lf 16643981317) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638576115739) (lf 16040714443) (lf 132507057873069))) (node (node (node (lf 1679505) (lf 16712016057) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 100065759117336) (lf 26940786647049) (lf 26940786647049)) (lf 9371810785588751548590) (lf 8389369947)) (node (node (lf 47832446984211) (lf 3326221) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218149) (lf 16107651130) (lf 15906218149) (lf 15906218149)) (lf 112713432342723) (lf 6778806339)) (node (node (lf 1946378261) (lf 3342697) (lf 1946378261) (lf 1946378261)) (node (lf 279253416822489110) (lf 16644964472) (lf 279253416822489110) (lf 279253416822489110)) (lf 12175328513094859710530) (lf 132506789404841)) (node (node (lf 1335331) (lf 12214255623) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 132506252353737) (lf 69826438324327)))) (node (node (node (node (lf 1597573) (lf 131407411994831) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 1966087) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 50583038361620)) (node (node (lf 1695879) (lf 8523726910) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 119858042454056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744829) (lf 1135030266232406172)) (node (node (lf 18143619768341) (lf 3211553) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (lf 118210990497987) (lf 15906709733)) (node (node (lf 8117414157133615939732) (lf 10200743941) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023577) (lf 7315529805) (lf 59930565173291))) (node (node (node (lf 1613957) (lf 132507057856721) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 12482723857) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956087) (lf 136903762043033)) (node (node (lf 1812111379) (lf 141304224686305) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 15302295652) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 17114521759)) (node (node (lf 88520954912905) (lf 3227955) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607917) (lf 126458467762266) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453641) (lf 495452590436827174)) (node (node (lf 1302679) (lf 14630469637) (lf 1302679) (lf 1302679)) (lf 101716973658265) (lf 5436465227) (lf 68726792478821))) (node (node (node (lf 6198790635083801870468) (lf 679987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 15704342545) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372703) (lf 50033282596890)) (node (node (lf 99516071190675) (lf 3326211) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 16107618358) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 17248821465)) (node (node (lf 102814874558611) (lf 3227975) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148056213) (lf 136354743648356) (lf 12148056213) (lf 12148056213)) (lf 8560262142083443769540) (lf 57731273269289)) (node (node (lf 123705863954589) (lf 17046683653) (lf 123705863954589) (lf 123705863954589)) (lf 270248416591036442) (lf 1712209) (lf 139104127639757))) (node (node (node (lf 1417373) (lf 8389492796) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325256) (lf 117657945423896) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9371806279240076607646) (lf 6510321741)) (node (node (lf 84023517546408279781031942) (lf 3260687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719403) (lf 109964048269376) (lf 3288719403) (lf 3288719403)) (lf 8412634141899923931268) (lf 6913024035)) (node (node (lf 4093911069) (lf 3342701) (lf 4093911069) (lf 4093911069)) (node (lf 105015642742935) (lf 139654620758136) (lf 105015642742935) (lf 105015642742935)) (lf 120410282221763) (lf 136905372803301)) (node (node (lf 6644080675) (lf 12885426183) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 712787) (lf 69826438324271)))) (node (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 16912449543) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 5839142982)) (node (node (lf 927837191354318982) (lf 17114718399) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 128654135607336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744817) (lf 15101288607)) (node (node (lf 18143619751945) (lf 3309861) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 139651399532616) (lf 1450033) (lf 1450033)) (lf 127008023060679) (lf 15906676933)) (node (node (lf 4228128799) (lf 1474565) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 14027432139) (lf 486447590205374506))) (node (node (node (lf 319495) (lf 141303419314385) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 13422362641) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 136903761928345)) (node (node (lf 5570224147) (lf 141303956250817) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 16644472952) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 1144034166482518174)) (node (node (lf 7969822190145161576596) (lf 3211577) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855301943827497320592) (lf 138553095848026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 468418346611163144) (lf 130857454854342)) (node (node (lf 35736342749209) (lf 15301640197) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433495704) (lf 7449731147) (lf 68726792478765))) (node (node (node (lf 368657) (lf 2039989) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 16643981329) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309487) (lf 14698504347)) (node (node (lf 810733704834072708) (lf 3227913) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879686315) (lf 105565599039546) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 17248821409)) (node (node (lf 120407194820755) (lf 3244363) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930775) (lf 16108011622) (lf 34638441930775) (lf 34638441930775)) (lf 8560262142083443769480) (lf 66527500509225)) (node (node (lf 106113677893785) (lf 1105937) (lf 106113677893785) (lf 106113677893785)) (lf 103916399583387) (lf 12396644407632502292496) (lf 132507057823917))) (node (node (node (lf 253969) (lf 17249050861) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 126454038577176) (lf 92919941079177) (lf 92919941079177)) (lf 35738356162593) (lf 68725987057693)) (node (node (lf 100615985504407) (lf 3195157) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 59930430972003)) (node (node (lf 6241624093) (lf 3309935) (lf 6241624093) (lf 6241624093)) (lf 101167352037526) (lf 129206509461699) (lf 136905372803273)) (node (node (lf 3615787041520735256611) (lf 14362001415) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 11658900734477227884572) (lf 6107619411) (lf 13503584176538449985582)))) (node (node (node (node (lf 1089541) (lf 9372022478413690945710) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 10200743953) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 14564384919)) (node (node (lf 401425) (lf 141304359002305) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 139649252048936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 17114603727)) (node (node (lf 252219172996677640) (lf 3195179) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 11215908654132681342992) (lf 126458199326806) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127008023109831) (lf 1892455)) (node (node (lf 10805829787) (lf 12482723845) (lf 10805829787) (lf 10805829787)) (lf 106115288719513) (lf 14027432133) (lf 130307900137643))) (node (node (node (lf 1368199) (lf 9445818464107210014928) (lf 1368199) (lf 1368199)) (node (lf 100616656707747) (lf 14630469649) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 9150593986187843141784)) (node (node (lf 10403111059) (lf 9482770506747171569856) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (lf 5570601027) (lf 6510313504)) (node (node (lf 1269787) (lf 3277119) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 128657893703776) (lf 3959840803) (lf 3959840803)) (lf 119311039013063) (lf 1071984270166769830)) (node (node (lf 53328528777241) (lf 15704342533) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399019) (lf 1712335) (lf 13429788191944845393964))) (node (node (node (lf 630829) (lf 138555109966004) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 17046683665) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866527) (lf 53332555817037)) (node (node (lf 30238650343447) (lf 3195149) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 123709890896033)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 279253966913945638) (lf 16108044394) (lf 279253966913945638) (lf 279253966913945638)) (lf 50033081278531) (lf 128108608659657)) (node (node (lf 7084274890716363292816) (lf 11274616839) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 132506252353743) (lf 9298240007368016167084))) (node (node (node (lf 647175) (lf 16980484285) (lf 647175) (lf 647175)) (node (lf 128104984289447) (lf 138548666662936) (lf 128104984289447) (lf 128104984289447)) (lf 292768064666533936) (lf 123709890977997)) (node (node (lf 118208171532435) (lf 3211543) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 59930430971973)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 35737953558569) (lf 1053955576194228418) (lf 9150666052579048063176)) (node (node (lf 93469629776035) (lf 15033171975) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 6107586579) (lf 132507192090831))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203907735759) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 15436144742) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 6174687300)) (node (node (lf 1695889) (lf 8523726910) (lf 1695889) (lf 1695889)) (node (lf 128104447385737) (lf 105564391079976) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421881) (lf 139103322218701)) (node (node (lf 7896026205551489900678) (lf 3244315) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 468429893160960036)) (node (node (lf 12684861589) (lf 1187845) (lf 12684861589) (lf 12684861589)) (lf 66524279136281) (lf 7315497035) (lf 61030211084387))) (node (node (node (lf 1122437) (lf 132507192074417) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 1474705) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956091) (lf 123709622509721)) (node (node (lf 1712273) (lf 141304358904001) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 14362771542) (lf 129204227498147) (lf 129204227498147)) (lf 141300197695665) (lf 17114554575)) (node (node (lf 88520954929289) (lf 3309873) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 139652339056726) (lf 132504104607919) (lf 132504104607919)) (lf 1646665) (lf 495453140528414758)) (node (node (lf 12819095707) (lf 13422862408) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 15906611405) (lf 129758144315562))) (node (node (node (lf 79791760533807327459983364) (lf 9445818463007429755056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 15302008932) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405471) (lf 50583642456090)) (node (node (lf 1946361877) (lf 3219847) (lf 1946361877) (lf 1946361877)) (node (lf 3288703013) (lf 125356540198966) (lf 3288703013) (lf 3288703013)) (lf 3615931174303144902723) (lf 15101305041)) (node (node (lf 10404368998033204142098) (lf 3342661) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 126459138850916) (lf 103915996881045) (lf 103915996881045)) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 87046201075363972919820304) (lf 16644087928) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 279256166205636650) (lf 1695943) (lf 139104127639781))) (node (node (node (lf 1286277) (lf 2072701) (lf 1286277) (lf 1286277)) (node (lf 2066251531580122365960) (lf 102264782405656) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9371810785588751548574) (lf 6241869853)) (node (node (lf 47832447049751) (lf 3162383) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906349229) (lf 136351925076026) (lf 15906349229) (lf 15906349229)) (lf 125907571876035) (lf 6778806307)) (node (node (lf 4093878299) (lf 3178861) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091751) (lf 16913399932) (lf 105015777091751) (lf 105015777091751)) (lf 12175328519692063703115) (lf 136904835915977)) (node (node (lf 2617548835) (lf 12214919222) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 8265082710607389065360) (lf 61030076833871)))) (node (node (node (node (lf 1204359) (lf 131407411994799) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 1966215) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 6174572564)) (node (node (lf 1433759) (lf 17249067247) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 123156577386536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389105) (lf 15101288663)) (node (node (lf 13745439023113) (lf 3277089) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452263) (lf 16107765832) (lf 16040452263) (lf 16040452263)) (lf 127007083520195) (lf 15638241477)) (node (node (lf 1302559) (lf 10201636888) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 6241755205) (lf 59930564976683))) (node (node (node (lf 1105927) (lf 132507057856689) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 12483436602) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956079) (lf 136904298930377)) (node (node (lf 3422724115) (lf 141304224686273) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 15436513382) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 1008926177661403294)) (node (node (lf 119307817394325) (lf 3277107) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607913) (lf 128657491050586) (lf 132504104607913) (lf 132504104607913)) (lf 44535120437257) (lf 131407277777063)) (node (node (lf 1564831) (lf 14630821978) (lf 1564831) (lf 1564831)) (lf 106115288604825) (lf 5436465223) (lf 59930565189709))) (node (node (node (lf 7379382255801213173892) (lf 6577340466) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 15704662122) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117047) (lf 14832853195)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 136351656640566) (lf 7315234853) (lf 7315234853)) (lf 111063963566275) (lf 15101272225)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 7969930299079227113608) (lf 66527500738633)) (node (node (lf 106113677910169) (lf 17046741118) (lf 106113677910169) (lf 106113677910169)) (lf 279255615845777434) (lf 53331750412361) (lf 139104127639725))) (node (node (node (lf 1679517) (lf 8389361724) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750308872) (lf 119856968712216) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1581121) (lf 8389402717)) (node (node (lf 87421443301523) (lf 3293455) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719399) (lf 117660629778496) (lf 3288719399) (lf 3288719399)) (lf 1026930679425286276) (lf 7181459523)) (node (node (lf 6241394717) (lf 3162479) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552431766) (lf 139654889193596) (lf 855785096552431766) (lf 855785096552431766)) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 2886000675) (lf 12886007872) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 745555) (lf 69826438291535)))) (node (node (node (node (lf 1597587) (lf 8855513644349823500462) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 16912539772) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 5839142934)) (node (node (lf 1187857) (lf 140754603065534) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 16107503656) (lf 1400875) (lf 1400875)) (lf 141300197744801) (lf 15101255887)) (node (node (lf 252219172996694036) (lf 3211559) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 35737416622121) (lf 119861129461846) (lf 35737416622121) (lf 35737416622121)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 2080595991) (lf 1474693) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 13758980293) (lf 495454789460115498))) (node (node (node (lf 581639) (lf 141303419314353) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 13422960712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 1117015867454570696)) (node (node (lf 3422773267) (lf 141303419248833) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 16912908412) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 1843297)) (node (node (lf 7969822186296669536392) (lf 3309881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959873587) (lf 139652607492186) (lf 3959873587) (lf 3959873587)) (lf 468418346611146760) (lf 130857454854310)) (node (node (lf 53328528793625) (lf 15301910628) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405299277976) (lf 7449731143) (lf 68726792429645))) (node (node (node (lf 630801) (lf 2072805) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 16644186232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309471) (lf 120960977551514)) (node (node (lf 1237015) (lf 3293449) (lf 1237015) (lf 1237015)) (node (lf 11611234469) (lf 109963645616186) (lf 11611234469) (lf 11611234469)) (lf 5167947843) (lf 123709890961617)) (node (node (lf 120409073901723) (lf 3342667) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307680279) (lf 136354877866086) (lf 34638307680279) (lf 34638307680279)) (lf 8560262142083443753096) (lf 13282128667113555558440)) (node (node (lf 123705863938201) (lf 1187975) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 114912858317001) (lf 139104396091597))) (node (node (node (lf 385041) (lf 17249050845) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 128653061865496) (lf 128104447402149) (lf 128104447402149)) (lf 35738222010401) (lf 8389369933)) (node (node (lf 118208171548823) (lf 3227925) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468971) (lf 126456722931776) (lf 7449468971) (lf 7449468971)) (lf 47833655337027) (lf 59930162520133)) (node (node (lf 3394471143134332141588) (lf 3342703) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 855785096552431766) (lf 129207314800843) (lf 136905372803241)) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (lf 11658900736126696652828) (lf 5839151171) (lf 13503584176538181550126)))) (node (node (node (node (lf 73733) (lf 132507192107241) (lf 73733) (lf 73733)) (node (lf 8412526037914533249156) (lf 10201735192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808193998979228) (lf 119311441649815)) (node (node (lf 663569) (lf 141304358969585) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 12215287862) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 17114603679)) (node (node (lf 88520954929301) (lf 3260715) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 128657222615126) (lf 106114751783085) (lf 106114751783085)) (lf 7896134315035445444742) (lf 61029942616135)) (node (node (lf 10805829783) (lf 12483338298) (lf 10805829783) (lf 10805829783)) (lf 136902151184567) (lf 14832771277) (lf 131407411765419))) (node (node (node (lf 1630343) (lf 9445818464107210014896) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 14630920282) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 1117015867454455960)) (node (node (lf 84672462880915) (lf 9482761497348356702400) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703019) (lf 109963377180726) (lf 3288703019) (lf 3288703019)) (lf 6644342851) (lf 53332488618016)) (node (node (lf 50031738724379) (lf 3309887) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 16107962464) (lf 3959840787) (lf 3959840787)) (lf 128107132035271) (lf 130857387475110)) (node (node (lf 53330676293661) (lf 15704563818) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399003) (lf 16040730831) (lf 132507057873125))) (node (node (node (lf 9887797121271134814212) (lf 2039929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 17046839422) (lf 22542605918217) (lf 22542605918217)) (lf 140200551833775) (lf 68725987057755)) (node (node (lf 47830836387863) (lf 3244301) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 6778593349) (lf 9445746396616225063072)) (node (node (lf 981886983952629915) (lf 3195229) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 279253966913945622) (lf 136355146301546) (lf 279253966913945622) (lf 279253966913945622)) (lf 58829979639883) (lf 128108608659625)) (node (node (lf 8264866511433774596240) (lf 11275395112) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103366643761306) (lf 123709085556937) (lf 9298226494919463764140))) (node (node (node (lf 647199) (lf 16980353213) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (lf 292768064666533920) (lf 139103322218715)) (node (node (lf 118209782145171) (lf 3227927) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 138551351017536) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 59930430971941)) (node (node (lf 14832345243) (lf 57349) (lf 14832345243) (lf 14832345243)) (lf 35737953558553) (lf 1053962173398221003) (lf 9150666052579048063144)) (node (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 6241804357) (lf 132507192090799))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1494278855099d7028c050837b071a04e450f4ce9908a211c40087d114961d0c5234cdf99d628ec66f865919d2287c2f680a50146336c5158a27072612d41f1840f10de296a674c0a3014233a2675ca3b19be196405180a1010e020c03280610d92290c359868d113a28cc6738a1f19d304cc0608ccc99cf070435e4ce587f211b2671c0d719b9338642d8a4699bf035c51d8cdd8bda185a66dc0e10c2d336605380a50ff61f044214cd78fc6210266ac5ed0c0d334e3f1872499a3029405083a318cd333e27a8550999b17b43044ccb836e1b02648c0a501420dec1c38c909993092c39f4cc784961cea662c8ad14a5330e213888899831f943924cbf8bda19bc3044cbd866e0d7a65dc0a501420e8c14a4cb98fca1c9a65bc393096932d626e8702996717dc4604cb18f5a21b2657c22f0e5132b62f885f3171932ae37187af09c21c0a654c337109d2e6e3f18734918b25f446248c7918e13645cd4ca7837e23a64748080979b029c052806500c620045e687df1081329616682c70909328e3cb87930b0e158a650c7e5187931ee63d8c9f90b2289a64ec89914a5326e40f8880979b029c0528899179932663b28a52992f17b430a4c959086294a46dc8db00bd31ee6398c7a99270f8c4374c91852609145154c7b94b6293c52387ad18f6323e5218c8d8cde21aa645c74f18dd32264528a5298f71b3463d4c8785ee0a72642c8b714a5320e21083d8990313442a848c38fc62212460c8c3118131fe21083e3096131ee0538a4f14b60294032806318f6199451f869314be22143f18a531086211438687de98fb13fc30a4c7b944e216c5238c798f5a21aa63bc393069d31d63d5886a98e7216c5134c718f5a31be26f870298db02043f988ef12c625d2635c2990536191c322813f028615842ad8b8c92a325ec4a844198996165c2784417883201b420b4c2f8bc630ba634c39b18cf09141494be188262f82632c80504921cda631c39b06e1312628e8c4898c3169c03986890fbd317e2d184f098bb20144224b998d0a2e6262dc5c50b72211262cc3af03b604e262bc5130e6931563b1873698a70cbc2564c51841a313e11d8290989b14443114c4b847a0dd2608cc11132931264018734988f089439f4c4584960dd2621c437111131064de87ad136930761798482982321644e48c051822307261ec42d110d30765f789b0980b2fdc4d44bff93722f744da493d81021104476897312792fee27f872484cf2fdc1334bcb8cfe2202133c26713322f2c4d080d7132a2f9c22789cd17e710844444bcb979627141c689a90042007c08e81c1182226c2133c99504ce273460e89a917de1a644d84be5874e2ff2133c99517ca099a5f1c3a717c5099e00f8021179627141c38bf3134204740d888890046007c210835b086e26741fc84b1095e0c541d3826697e70e1c4d48021003e04740e089b111e21a644e64be593522fcc4d08be5180a27225f2c9a117ca273445389c097df00940108bee97cb26544d08bff1106007c0108bcb138a0e1c08e81b110ce008c35b88b911122214210835b086e1f8c4ce83f9187e26445f2826b187a2fea61fc3a7065e12aa61ec023003e2f9413589b90eaa14544d24bf3979627141c38021003e04740e089b111e22fcc4e648f1885a2222467c081119e23c261dc7ef110930e60ac83e0986f1f4c0394c358f7e2102619c5150c4530c63eb8846985f1f4c4234c0f8fae303a616c44f17cd30ae370884e98531b843924c2789fe309637087289847110c1b94c21848a1cda60fc45907b5307642c89c89837145439a4c198fe2221a60bc30d012930563608c138b622212608cbcf0d1e26b2604cc091329303e3ec807297ff2ffc4d84c0d86160f82605c3e307b51cb63f2872c920725ec4814c0990aa2712603c1af08d524164be8904980b22bc4e04c038c2a30062db888497ff22dc4e04bfd865e12ca5fdc7410e6a26e2133c26713212fe620283da97ef009401085ed0c152fd61f4886e97e722944e04bf187fe0f6a5f7c66f0c1d2fb6400889697d709141ba4be988922e2a5f3c39306e52f963a58023003e09aa5f1c32f09690dbe1ca836e97c310440394bdf872a0dd25eec6e1004a008c3834bdb8cbe21ba27ec4fd0e4924664bc891897b313d430a4bd78a2a1cea4a6c97912992f56374884e97a717d45e8c5050c292f3e01280210bde182a5e6c80110892f2e42a89949793009400f85330b5e14da48fc90912e6247a5e3c4df0e0d2f163708704978717bc4274bc185da0a725dcc5c917712efe15887a8977b1fe43d44bbb8dc61eb43c84bb9862202525dbc6e30f2d2ed615083dc9767039c0728bb1846208cc5c1cb83000d2ebe0a483da975b062c1ed4bab888e0f6a5d4c4d90e052e9e070835e974b137c3034ba3845e0d725d0c89507b52e7e44c8b9d8ff6225a5cdc8c5000d2e663418072972f116c1f04b958f461ea4173859b00e52e4e0ff81fc91bb017c0e288dd12fa2432474c8e91723017c46388dc918323040034b8f8af21e9a5c6c00700be23044bd88da8f9f239c4bd89588f9b1f3c3e6807297170fe41ed4b89886e221a5c3c4df160d2e162b984ce97070204462897d11d12e06474808096ff132c3d04b7d81f2188a5bdc51516f3091439d4b77957a0e2c5414b75953e2dce1c08aa296e32d945a5874316a9) (q (ReplayFast.packedGroup 6 0x6a4bec9e3003525ee4ed801a92f3281c00d49739406006a4b4c9df0035258e4f5801a92bf27ec00d495393ae006a4a0c9d50035022e045801a8113022400d403f807e006a01ec03d003500e601c801a805f00bc00d49319302006a046c08d003500ee01d801a80bf250402f40079282001a46cc94111b102064b180809223258c48848d792c6235a470c97311c123364b988cc919725cc46548ed92f223b2464c9791191244e4bc891291ff25e447f48f792f223da46ac97911a924a64be8928925f25f44b4492d92fa257a495c97d12a524764be891c91eb25f447a48ef92f623ba48dc97b123523ee4bd88fa868324bc1a0492992560d02477c929068123b6496834091cb24c41a0408191de0202470c8ed0101017e472805e91bf237c02f48cd91c2017a003c8cd000d232e4658006919323240034df78dc62f0a6b4c7451ad12ece0198bb2976300d45d84d738dc235ca396c6e90e5935e601f8d789b630e746b84ce9913233a2075c03301d50c7604e831c8637027418d41c38136070a0e3c09b038d071604d81c48417008c105420980460822076c03301d903a601980e8846f00d411b4235806a08d211cc0350471141e01b85068a1300dc28444e3804a138a023c01f008d011600f80448bab027c2ea45d3813e174a024c01f0091032601080c89ad70b5c6d8462d814e35aa1d2c62d074930d63ac8c3499a31da46684c5f805a317a2f5c0a70bd5149601f85248a3f00fc28f4523807e148a290c03f0a4113be01684ee80a300e402845e7814e179a2f4c0a70bd1034e01480d281ab00a406a4333814a0cca198c0a50661077605181dc83c7028c0f1404d80720132027c039009d2f0615f8bc083bf028c0ef4bb9807e2ee2081c03b0205041601d8104820f00ec0834255807a0952127c03d049d042601d8108866b029419a42238056088a0f0c0a303c1094e01e825284af00f412b4251807a0942278c02d09e113b601684ec89e700b427942218056088210ec02b0439087e015821e843700ac10d4d9b8146366a6d9c0291b6535562cb8d54883300b420c4df583161a346f9c071083d37c602581389bdf175c2a74ded8a3a1cfa6f5c5770f4137a60ea84b49bcf172c2de88449bcb20fc2df88469bc715dc40687a09bc3012c2aa4ddf8a2a18942a64ddd887a221a6edc04b0275376610b82949baf1e7432b4dd582ae0f6a6e9c179095d37462dd87349b9f139c267419d833a0f6a6e6c1a907b5372e3e187c500e5372615483d891cf239c0404dc78ad61e826e2c2db0569363e27f8d8e9a1313fc6844dc38dc61fca6e0c2fd05f60d726dfc84d06c1238e02f896311c536f62fa86149b77212438145a1907e16844224db9834612ca462c8c5000d36de15783d89b6b213466d494592fa25126d9c0bb02f603526d8c1f9044136be02581309b5b07ec1ec4dab89ea1cd26d4c22506c1369e36a84aa9b4b18a43114da384621bb43934da18fca22126cfc5d30f9f1f3c0404d9d85620f626ccc4f51b31366e0ce817903bd363e6c787249b3317342a74d9787c621b26cac7bf0f8221726c9c65f10d536462ba84ce9b1f212430c4d8d916e17944224d8b81ae0dda6c4c3e107b205f45ca4c3787f212aa3eec7ab0f451f563ea8c368fb71f6c03887dc929325ec4a44d87848a0dc26c2c24518c5360e2138abc88cf092c1bc446588ce023c2324d8189fe186a6bfc0e10c3535f633a8d4910dd35ee21f88889af3115c5dc46898d0e1a240394d778cb6339a24ec49d091a0dc220ac06f00e210526bac1af08d135ce3a187289ae311346b7c0f506e535b657183e915f135ae2d085e69ad31b846374d6786fa359619b842306b9358e26f8b04982f00f460b4d619012116c44b4d5f864a357640488449ab717bc5d24d59942602526abc6e10dc62d4a473c97b11cd3556265857c92df25ec4b74d538ec6294a6a8c08101d223b44b9890099b3294c44c8cd918f5353e06b86189a9b11641bc4c35814e02943fc8c349a97029c05287ab1086211c3fc8759149e1eb45234d4982da1af26a3c6e90fca33e26a2c7e3188d350e50f80f9145535063d587e30f4534fe1d784aa9a7b02f41ed4d3b83821b0a69cc0a7014a1f8c3f288430f82293a69bc0a7014a1eac3d688410ff2293a69ac7e3110d34ce3b78a529a63295c697c8b314a533ce210842719e534b62fa8c7c9a57109c4434d298ede211a1adc35b0e55349e1af8bb306b923ae47580809a4b13fc30c4d238fc620046888a4b0e922fea690c4211119347e06b81309a3b1bc44274ce9814e02943a08ce89a371dc45114d198fc6210a648c38f1922288a68bc5f519b5345622c88969a27293c3fd88429a2320043fd8a4b0dd2293a687c7630ede292c3708a469a1b1b846574d0b90361e821d2c0a3014203e41d281389a131ba43924cd389ea334a683c7e3112d341623986bc9a07230c4214d01814e02944558761108933fe3d5870299fb029c05085150ece18a42aa4cfb8dc233e611787268d8b1b145134cf78f82294a67ac75914a533c607c839d02711b1642c86c499bf03e409c46c58d8a0194030868d0d1e1a2a362c659010e020c6788a5f0d661ad4362867f0ca2337c52d8a33111221bc210842707c633ce1ed8a2e99e301940308c9f0d1a1a4c3454cef8bda31f2676c0a70142021c4eb80651316) (ReplayFast.packedGroup 6 0x185405a80e89df702ac2fc86169deb2e4477a8b809df31f945ab4ef78b9e1b0277acec1182619cc72e86c0803f008400f826702313bce2fc80b10c2d3bc60ca86bc9ddf240c46d4e518b6e185211cce5115722adc11c885115693bb627088e89dd71b8c5584ee9818e047211ccaab150208e444440c591ce2e047508edd0c12181c27084d911b603144624ee789be14ca771c76318353b3676e860684732adc51289e1132a108421d84370872109c54f8aa310ae2ab47718a631dce0e3c11c8203040e3b32773ca27132e304c44286bb0fc61fac32c8ab315621f043d0857117c22202766c8e717023a8426b8edd0c11135e06380c311b6135c46248c792562e0211ccab7084e2a8c42b8aad0ea210dc54f84390876108451289e1132a190411c8ee314c63b9c44287e31dd2182c26f8aa5118e30ec2db8aaf156618543b18c1b154d231e5c08081118e25d419f8ecc9dd321242f687071dd217fc7604ee991d623fc5c08905109221342f9870501da045c0de8ec3028e0b141e64ee78ea228944f089950186180c4638b81182a304c61d8885021a045455787e30b6e185c1358535154e089455285150e7d231e772884f0e0e0cf44634ee58dce1b944624ee3873a3b8c1b942398ea2109c5518437153e10e421d8421156e28944f0899507c60eec7728a6304723b9c304884f0cb21b8c4408e6915613b9e42487050e0e0b442ff86bd0d7605b46098ec28473031c0618603109e1b9c37288c51182245c49c83f705920b441348705178a1b9c11c4ee5873a12b418a8269044a0ddc771c0d701f23b8666e8aa69dbf1f9459e4edd8be217cc4624edb83f60aca76cc5ed164d3b5e580842315a53b5607c8c329da7092c3508eb8986718ac6194ed18496147475c4ecf89be182a766c84f0dc61b843f94ecb89be1d4c3038849178d3b2617982fb04d13b1e42b8a449d8b12fc4274ec391ce2e0446d8ea109c2183a26bc5f109ae181a760cc130d750e965158a1f074a28ea48fc4df0e150a7e0a3891f053d3afe15387a29d7b06e423f4ebb834612c275cc013001e00f23cbc7930b0e1e5a75bc0430a6d3ad62e18d549ca32ae4555899513c2289455b8aa91ca23ace42b8aac9ca3196c2f786471112050421c83c51ca13ac626f8aa49d5f25642e94ead8dd61bb45c14eab8fda221a754c6631cad3a9e28a87631d4b1fe439a4ea38b121b0a750c6710cda2e42301c8490c061c1a74fc5f10be6230274ec66d1d0d3a6e3a98bc69d3317f44644e9791d623fc0764e958f7a017c4b64e93949228144744e918eaa2c22747c1c1023514a629486ba8ddf1bbc746c5fb109d3a2e116822917053a2632e8e878ba21aea742c1b109613a0e3e8883c9d0303e41b94e7f84de09b40f382389cfb25244a14e7b8b9a1aea73cc8f7120d39de21b835e9ceb336c5664e738b76179a738c43b087223a2737c6e3109d39b646588f89cc3081c1f2831905323982735c143171939a63e08ab29ccf23dc46f4e6592ea1fca731c09f01361b0251fca3f0026003c008895e98d731ac3c94e539ca605120b1c1930162058c0a24e618f620b4a72fc6e10dce396a72ec1c3119a243a72dc0370b661424003894e9cb319b472bc4e10c0d39563708b2c9ca724145c04e518cb6213c30486470c8a1b9437386bb015a16b45c14e4f8bde185a726caa307162a02725ca81070a2a7a724c3bf0c8d391e19b835c9c8b0a8c3d24e439682197c5994e418d561ab40094e3f8b7a171c2aa4e3d88460fa423e4e3b856236222a2c5450a92210271cc973196226ba71bce3715060e3c5324e37870e0e145304e358996195a719cacb0f5a2b1a718c1a902b938be1c7804304dd38b65a88751153938ae0d181de9c530c2c18781fc9c4f092439f4e258562372c3d14e239b961e82710c0930b861ea44fd82b29c3f1d8c39a4e1d8b8e170c2674e1b807e00ec3114107835a041a70cc5c70a4932e63748cb89c2f2cf432f8b2e9c13382470ac8891b07310c6c14e0f9c1e384e5b187ad16a138460d4815a9c1f2d8c7028b509c1b355c705c7ad0e05382656a88f11575381e4d789731c0b1b8c3814e0396ba1eb45a54d0d96a22a745ad8d0d15a538062e5881b1bff023c3594dfd904620ac3d04051814201426fdcb390cbe2caa6fcca6f01c22b0a6b5c0ff06e52fc616a87a29437257c32f89da942f01bc0ad4a13807e00f439f4a0f8dc208bc505c84f0e52184e3098360940f1e844fd87e0940707ec1b849f383f227ca4ffc579099d27ee3d082db0f5127de0e08389090927ce16b821a93df081c5e249eb8e862f7200dc9c30035279e4d589ee93c7268c4f549df9336279a4e5c9cb13c5276e4d989de93af271c4ed49d5939e275a4d7c9bf13a926064d3898092fb265c4be497b931e25ea4bcc9bb12f125ce4db897292d3264c4b44963933e258a4afc9af12bd262e2218bf0812b262c04a49539316254a4a0c989128100e60138038805f260c0174931803a24c24c2c02b1ad501460138050809b009c026404f804e013a023c099008d011604c80448093026402440478062011a022c031008901260188048812b261404a401380260252008c0110129003e00780948037283c00d49ef93ee006a4f5c9ef0035279e4f3801a93c7285c00d49df93fe006a4edca130035275e50d801a93ab282c00d498193e6))) (q (q (ReplayFast.packedGroup 6 0x4344f390290d1e257a814c5ef0cca1822813c7230c294096163847ca047090c39e50218eca1cda80fc2af07c14076452801aa0370c1c3d15019862211aa606c06b1346266c033800d001600242108423112e258c34e869f0d2630325cbc2af172d38c603589a31336019c006800b00121084211896307b61a4c718501790ae272a131c315044a009c015874104c60a3c4c9501589f61852809c4df134d3c664c48983003a33543858f190e0d40462f2801a981b38c4606809480d7002c004800d00d63f9e4e3885512f9286e7da801a80d73f9c1dc899b1436273c2378029001a002c004802b132e21641fc89cb069e216c1bd83a7075226dc4b4897b0ea201ac4bc86e1045e404439387b70f721eac37083b91312260c006800b003a00243f187ef0fca1fc44d787a30f420a5c157901310de199433c895f172215dc5c0818f0129404e3db87b91312260c00e88692026031c0b686090c1e045c426870101ba07d476e8b80a0231d44436886b13de19dc33c901280d73f9c004800b001a265c42c89cb005600a41fc834f10b626dc1d38969075225ec4e18751202201aa809c989003a3fba808c069001a002c004901113021d8c80982b5100a0c1c39b5013855e1fe41278736a0230034005800912d226dc26f80430a6613d470382af0ff2093c39f4e07936e00340058009137e123e3d68e0680d7286c4e7800b132e216401580291fce0fe41a783a710b6217c034806b07b2108422284470922123c443824f012a1f8c39b873f0a2617042dd8783177a1f7c421500f87c6403632c886ea0171fac47350098b1e21aa803c3d9060e0ad2802c02d004e179431285568a5f047429785d2a00722243238421200304f41ed4fff919a24ea7fac8af18a53fc67fa89ca9fdb21544e34f7d8052009c7be4fe79436273c4cf8c431335286e4cd800d001600247fb89cb1fce11242288453012a1aac353869d12be286c4d585f50012002c00689cb133e0cdc4cb885b1fe13f9e004800b001a3f9c7f688969ffb16d47fdc4bb0ac53fe664983da9fef003400580091feb21644be4ff38052009c245848702613fa607386169fcf266c7f38fe90d3e265c006800b0012114c4d981a91716267c19b885910b6272c3378ff19f8626da7f7c8cd12760fca7f4cfe91fcd3fb6453801a9fd3003400580090d521ab47f44fe79fda3f9a7e9c00d001600242f785ed1fa53fb600680090016202400d4feb87fe0f627f4c95f0bea26aa7f3c09500160034004880700353f961fc83d89fc70c141994fe181ae03e47d94fdf887622227eec48302da11f27edc5890b1633527eccfd708fe05bc0b58ccc9faf05d40b88ccc9fab12e42844fd393ce1a8c4af4fd184860c8c1894fcf8482112c1bb4fcd887a37044434fcb855e1e8a7e4c133131d3f1e216835c9f8b15444c04fc39f7a21aa7e0c8491312260c00e86770cf217fc38187070f72080c6564fbf8df6182a7dec84f0dee181a7ddc44f17d935066a089ae9f6b009c0158fb49f731a7c04a4fb7836204c27dac32f05293ece66e89aa9f631cdc18083309f5f1cd439d8805049d3eb6006800b0012006a7d5c6e50dce23027d4c7c10f413e9e39480df1d153e9627084d917193e8e2f68cda9f43068c0f047cb8f720fbc43947c98f961f240394f9f845e1bac1b080e511913e76037806d0fbd3e6e3a687289f331dd42ab4f978a0614145c14f9588420f6a7c9c4c90a493e460708a7e9f1f0f6c16c83e09f1b0f6c1ef83091b893e2e1f881bb090907760d181dc9f1311641ec4f879486004400789da9f0b213c1af835d0dd6036406e8bb09f0706940814f818bee13dc30c4f7f8022004c01d4f7d83b604ea7bdc7f90e6d3de62fa884e9eef12646174f75813e026429b8a349ee70c7473f4f718bc61b7a7b7c5ef0c8d3db619688429ed717dc4274f698a1218627b3c6790cee39c27b2c0eb06bd3d8e5c08ee5109d3d8626685c10a3d3d7e34d86971d713d76060860a8d8b028c05386c50dbd33c60ed862719e13d6e01b80330c313d6646880469eaf017c4ae4f5589b6198c30341c7921e071a7a9c66f17e93d4639288490c293d3e33a8f4d87da21ba4e8cd7d1d0e236a11cc9d104713d2e17982fb04d93d261f5886c9e831ed44364239957208e47a08f4799862a8a7a0cf41156d3d1637682290e4d3d0e265859709d93d064578ab29e7f13fc2984f3d8bde181a79dc4f71e653ce60df81730d793cde178826c9e6b17b45ec4f338bee1852798c76718353cb63308f2c9e5f2d7c3718b4c9e5b04fc32345858c8e16143264f2b808614ca794c1a90cad3c9e0e188e1121d3c96360858b0d793c3e3aa80431e1d3c8e126873e9e43091c1b84f1f8b6e14c278ec22f1c8d3c6e3ae8c1a9e331b9c372859317193c5e02285349e2b027c04d86c29e270fac43682c5078d3c4621d8439170108e611c89d193a22ae2787cc130b6e14d2786c7b913dd39de19b8e769e17222421c843b10de21ac35d8ec107d616344744f098b2a179a783ca27001e004c008897c93a32aac337886f10d63b041f583ed13a22222782cecb09be1edc1018cad0c0d27463378a2513c2265421d843917022e442c686ba800f15944ab805f13a2001a058c1970162051a781c19b032a046a780c6e10e8e1c1a77fc01112d13bf600889d69d0f19cc74340b58c36) (ReplayFast.packedGroup 6 0x2426f886d0df221bc33786650cf226cc4af87b911b6411c30585ed20931a3c4f350478c02213c05781eb11dd41163db867710e5410e4688044a08313e42994fb980d6116444b8371061e3ee281fc43111d13fce3378cd48903002c004800d09023f9a7dac5770ffa1e82240c4811f6a26ca7e2c34f12f93ede2f6884e9f6b0dec6a0c029001a002c004802b132e21641a789cb11b30f8c80e448190be0dec7f689b700d601a40148027001a002c004802b13863fcc4bc87430dc212044f184d512f60e3c4c98997065e3ed442c834f05161de44e583e307f2089412089a719620acc3938d41191512067f689b70dc21d0c4e186b706f600a4006800b001200ac1c5838d132e264c4c78859069e272c1f184810ef2269c64584df0f6e3edc39285310a6616c42ea804511b225727dbc06b001a002c00484f509fe279c07c86270c4512067f689b70dc201ac0168027001a002c004802b052a0a4418a8325044a1ca427a848106e603e407a89ab012a13fc2ee8fc4890301ac014802708420db47db84809fe70dec035802700563fcc4d1838b13261d9412282909fe70dec03590410896113404a88031fe6264c3b28fb49fe701ac225844d012a0dec014802b071e265c4c7903f069e0db47f9504180d60dec006800b00120dcc6c38969071e3f844c7503f80d60dd439f80d709ea14744d58f7d8bda186226ac06b004e33c47be863109a940ee2bb886d0f5640d62e587a0a05f0654444433586060cd27f6c00d0016002442d897c9fa70e747ddc0f9184538c64538fba9a3f0c341284ccf84a20de2177c8a705dd266e32c886a89ab269c0148027135618ec31b85ed09fe076c68f861885df113c44b426385f20bbc23e406b932e40bc006800b0012270c718899b1fda265c03589a3004e00ac667847d08fe0c5426a8981208626ac131877920760a5411283ad1fa5098e03589a31fda38c4006800b0012098c667847f09aa260482189ab08fa40d41658989003a40fc822898f0c6226cc82088df0b1a164c35d5041801a002c004902b13ae266c7f6806b134638c4667847f206a13544c09041208626ac4b4903f208a17b43a88983003a235447b80470192182c38084d904d6089c46450458bda336c4cd504384c601ac4d1800d00160024315862512f607044d950419c62266c006800b0012098c7f6833b06be0364072898f0c56279a81fc00d001600241318fed1c6201ac4d181bf1fb226cc31289e6a07b0cec2f9884ea06b333c81a503b804e00ac3bc828e89ab333c26a9035801a002c00489970d7321b481b44d5801a002c004902b13ae1d3c03589a31fda38c44cd8ccf08fe11f44c48983003a0b2c81a816f0b26237c46d89130d720d8c1ae819310960cec19c88c909aa1c1c1048265062e14dc29985af11cd1ae64c490350b2600747f6806b134638c4006800b001240ac4eb8ccf08fa0b2c23f816f1722256c492874f05de0c6c13084df0a6e14cc35c90398b5e175281acfed00d6268c718800d00160024667847d0596265c81a87b7206f21644e55035801a002c004902b13ae1d3c03589a31fda38c44cd8ccf08fe26244c1801d09be183c303816b109a17cc2f8860311be0d740f388c8999f266c006800b001240ac4eb8fed1c62265c03589a31312260c00e885913960fc41f7903510d21edc46d8ccf0e9e137c3078607109a180c74f81e706b9333e4c4806b13460024005800d132e0f8c42c89cb07e200741f790350f6e237c47b88691336098c4c08ccf1366339c4c7862b135617b46668fbd0676032281ac009001600344cb8859139621ac03589a30012002c006899707c621644e583ef07e2266c81589d71fda38c44c48983003a19bc33b89b311be333c4d38e391916212c37386e506be02ac4644ccf932e00a40158009001600341a789c3133640ac131806b005a009c31286310bca26ac4bd83b50bda03843bc8ccf0c3138e626f8c8b1092182a718c9971c720024006800b00d6268c2398859139638c44d990338cde1af2718ce3907c601ac4d1899b085a38c44e7503189fe174a816c7ab10d938e6006800b0012265c42c89cb205a216c71c502d938601ac4d1899b085a273c21087fb112e2294816502f90b626da816c9b3001a002c004899710b2272c80ec66f10dd098e03589a31336098c47889ce84c70024005800d132e21644e582630cde26cc332869312bd3f4e4bd80e106c5098e4cd826306720cec426899700d6268c4c48983003a21bc43583f107de216c4db87b711be2324606c4d90c0d098e006800b0012265c60689b310b2272c337885b136e01ac4d1899b04c610b44e78fd31f85303603589a31336098c21689cf00120034005901d04c6266c03589a3085a30344e742639fda098a7dcc69d1f713fb64cb806b1346266c1c08fec9d9b26244c1801d0e521c9c2db8b811722138478087030406164c766502b90aa265a7e4c66510dd098e4cd835f01ae265c03589a300ce00a4013800d0016002442c89cb04c626cc3378fa119ce3f22733c4e11cce0322131c99710b626dc004800b001a21644e5899b06be0d7403589a31312260c014801d005640ac23f848307c60fc41f78263069e40b44af868f13560384072898f075a25a4113825b1f4a3c62816c5ef0cca3f0a815c0d70052009c006800b001206c4099897b01c2)) (q (ReplayFast.packedGroup 6 0x239c66780c709ae198c5c8455d801a00240058fed136e019c4b487470dc21c745e389811d9a271c31790110ab93ece06d86189d9b3fb44db800d001600244b48f0109b213843a386e1139e25ec03389ab0bea286c4d18029090226244c1801d10be0edc5e88eed1f661c9c78c8ecd1d9233345c0866717213ece03389ab1dda17d4006800b001225a45e889891306007474580c31e7f40a481b4eed81be3372766c26b021e33724e7c00d00160024014817700d500ae006800b001200a4035802b02ef0e5c4be402b80ce26ac2f68fed136e1904006800b001225a43a38a1b13461b84014848100d625ec0bb839913ae2f447668fe10e4e1f8c7d980df01b6273c0158203178a09ac13487ab021e0c547768ccd138619e479f8843115a272a4e7c7f10d26273a7d9c0671f653c6618c820704d13bb67f689b71312260c00e8319062e09947768f189fc33b3403389ab001a002c0048969045a08a466e802b9312260c00e802a9d9b019c4d585ed1fda26dc006800b001225a43a386e117a226244c1801d0c3235cc39280df01b608b47458b8109b2131c49587030b0e1e242b34ccf9fda26dc2f6860b09b21d1c37089891306007408c811d01be036c0dd8e8b04d609b410383171d99267e3a384ff0d73137c795455d805a009c0068e190a9d019e033855d0d1e26ca2aec00d001600244be8a1b134600a4035800d001600241cb885912f6272c3378ce682ef002c004800d12f9019e50d89a300ce267c0bb825b999e265a0bbc00d00160024033899f0d723fb44db899702ee1ee481b4177801a002c004896912be019c0bb899f0d723fb44db87471436268c38e8029090201ac4c48983005a009c00e8399072e275c4bd8f01040617bc3058607018e030c2c9865b1722236c4d988c11a822604312825b09ea153c2a985e50efd096e7f689b70dc226244c18d73098e08b412d855d1702109423e4d41808641020bbc99f1fda26dc370899702ee0cf45e14177933e01ac50d89a31fda26dc3708029001a002c004839702ee25ea35cca1b1346265c35c8ccf801a002c00483e9206d1ae6006800b00121ae20bbcfed136e26244c1801d0bde138426c884f067e232446f8667027e06ec063817680cf01ac033842108b222244e7499387e21356335886e80cf0024033871d09aa0574006800b12fa0024006800b12be21644c94a1b805201ac006800b00120e4c4be499387b6272c1f18fc889ab01ac005808f0202333a1e8c10106f100ae06f80db1f2d00a626a83d1001a002c00480291326286a014c00d0016002400d800d0016002426a8fe10ec625f47f689b71a820f440358029001a002c004802b069e0f8c437886d196219943d589af12be40ec7f883710896113404a4ff1a03609427f0cd411fda26dc26a83d10052003400580090056265c1a783e3196221b446c89af0f5626cc45b90489a83003400580091fe1286e006800b0012286a4c9c7790035135626a8d41136513561e8806b0052009c26a81db1fc204c226acfed136e269c26f800d0016002426a8741208a26ac2f683d100d601a4014802b1326265c42c834f07f2272c1f18e0710da1eac63e89bb049a1cbc829c2b30f4541164d384d50e8201ac829837306e204047f689b709be00a4006800b001200ac4cb8859069e272c1f18e07208a21b404a87ab20370c3c80d50539fda26dc4d384df001a002c00483d100d6112c22680951fe24116006800b00121a844af8fe78bde19943034fad895e12ac41b88b8932701ac004837106ea113408244d5801a002c0048fe707a20034005800909aa286c4c944d59fda26dc4d3874f10be0f444c4898300520034005801d001200ac7d6899710b20d3c1fc89cb07c62364822886f0cf221b465884df13663f043d587b9135e182c46d905312f21b8478084d5109e080c4bd80af00864104460505380d601a400587f90e6e1e8c12682b2a0a31f94443504b8b9a3f1618a884087a30034005800907a2006a20dc5cd0aa10f461e8800b001200344be806900ce00a4015834f10b2106a1e8c029001a002c004802b07a23f1279fcfed136e17342f289a709be3cfa1e8cff707a141260168027001a17948028551107a17243fc85249f73177441e43d187c6003400580091fda26dc4e583d110da1eb44df43d1801a002400583e313963ee44c0904b00d600b4013886d0f5621bc33786651366257c2f29005207615444d584f50a4a17b430c87f901ae1e8c1e883729f73412c006800b001240ac4eb8fed136e262400e874f09be411443687b910de19bc33286791366257c02f8fb912ba273c826853109ea3a944bc84ff2091413660985d4a097003400580091fda26dc0358989130601a40338029003a00ac3a08997069e21641f1841b139632c44d79045209621b443787ab0f7219bc3328679138626cc4af88db20763ee44e7904d134e137c5e388490dce1b94370860b118226ec06187f9131e1e8c1e882af06e603d404a504d8ef21d8c826904f91861e8a826c06b00160f44157825106e13ee64528fb8a09700340058009005600a44cb834f07c621644e5806700d2106c1dc904b13023fb44db8741208a01ac1a88989001a002c00e800910da21bc3dc86f90e0219e44e188db0ef2411c4b48fc10c15412e7f689b707c641141dc806b06a22624006800b003a) (ReplayFast.packedGroup 6 0x346c05380a100ca15542ab8d33899213c268dc36f1496029c050875d1e6a1552648c37b0272324450f436f8c22029c0508fa706de346c51b85ed0c2a13d469985549a37274c05380a5012e261c27f8c7d0c363d4442485f90bee1f8c3f287ef11121ca45298a4f03361efc7458d1b10813e9e38e80a70142021c3a0874920ae28da1b7ca471f4e0dbc3624fa79106184404180870d650dbe6428a3311e228ac42f8743198a30ec64288831176289c51986e113a6025c4c38889110a1084218842f0fc61f944708a4f1202415451b84ff1b021ca405a8fa701ae08941b78a22a0ab1c7430880a70142021c82a90578aaa3e4c2ab50558e3a184437980a70142021c032882b20aa153c5bf84f0a0ab149426687a0986f02940518c36a093110c824817b1715412642d806d08860e4c1a7837107b20f6c0fd8179043a09c4255504587d22aea820c32f107d101620283d88c272134309503b95762bac6a38ae2a0570dd468f8372a037005c069501385621e9a808c401080601ca802c65f0c913e9e7a886150c361fbc42485f70bf23e9a74cc5a7031601ca6efc5fb1d311cf62f28763145614546ef9013200a13c42d2873d0d2e404239ec8050e7a0c0442050138ec63c6c624880520231a6c7af500580321cd439d880500113fde3228f6f111216d40cc80ad02ca0bf447088eb170224244648ee5028a394e19e884e9b3f221430384e109be3dbc4448ec10d76066417e8d9e82d31934322819902d2394a7f6c7651fc3090c39b4cb58f6e32d27e5ce870d761af42e7816d11d13f06287873a9f6722747d8c8151eff114444b4f5f94560044007801313bd3cce2f288b70dbd3b4e01280230e153b4681e833911913ae602f896d0f75351621b8b891a8a0d7271dca1f0022004c007897a9c4b06fc33886bc9c472c7478e8ad89c3712e4799400980123d7a703c0091efd1f2600487c89b9700247684d8980123ae2674c0091da5333e0048e2498c3002471d408b8012022a607c0091c45022600480888077002401d408d8012023201ec00900792f860048e1a807f002401f4a138012284a3eac0090fa91a260048688973300246c44b958012372a50dc00918c127de0048c0e938700245f049bf80122e62039c00900e526ee0048b948f9b00243e649b799d2294a4d9c18b02fe0f724d5c17d02b5269e16b82b2934706042584997801200f401f87410e8625e43fc8738931f2f444c4c5031307159c26342618dc20254035825b04c112062f287630aa101ae5e289ef00d509867458b8104d20b2c5c8425b845a3b24393417781be185a04ac20700d7080c5c640298736110c6c3401d87360dda006c0e1022d002e0808372801301ac006800b001200a400e8177131d01a64078fca805b089478c402b9016225a00ecff70039009e44c8896803b286c006800b001200a403589970732275c7f689b7072a25a43a88393134600ac4dd8989130600b4013801d139609841f880690902260412d866f1f8219dc04a89b311b626fc70386e309b21c1410189c311821d8c2f290050aa226ac27a8fb284b701a4004800b001a21ac4e54095801a002400584811302265c13083e3005201ac1c989a304b6258c4e5802b137619944af89c30ff21d8c70f87370a260d9c1268dd501291206034899704c20024005800d139600a4035839313460fc450d839913ae3fb44db839512d21d444c48983003a322c26f8e390dce1b9475b80c310d6162c5c64069932e0984004800b001a272c014806b0726268c1f88a1b1fda26dc1ca89691312260c00e87ad10d226bc782806913010986004800b001a272c50d8481005201ac4cb839913ae3fb44db839512d21d441c989a31312007465889af04c2333c7c589f710da1edc38080691722269c79fc95b1d9b010c75b90390a6501a601589bb00d600a44cb8395072601a43d589c30ff21d8c7d88ecc999f0034005800913963fb44db8cb1135e00ac4dd831513861fe443687ab199e3b344c04ccf801a002c00489cb005201ac4cb839913ae3fb44db839512d21d4413082650e023adc29985af1fda26dc3db8a1b13120074437866f0cf23d5c2ea4261805626ec006800b0012272c014806b132e12041cc89d71fda26dc1ca89690ea232c44d7886d0f56270c3fc8ccf062a098438390131d9b00a403589970726268c01589bb0ec621042e685e5136607046ccc66f0d850986240802b137600340058009005201ac4cb839913ae0e544b48fed136e1d4465889af10da270c3fc8ccf062a1eac37b886f0cde26cc130826b008626043b185e51081098611282610e7e1cdc27a87630a66269a667cfed136e1d44006800b001238bc1348981044a315250dc00d00160024014806b132e3fb44db839313463fdc4e589cf8f720fbc43649c78ff21e822aec1a50209135e3b28c20805700a4035800d00160024015839512f9019e06b83788057019c4d5800d001600244b48a1b13463fb44db802d004e00ac4d985ed2056273c4bd86390382267c4c086151b321b02015c00d00160024015895f1fda26dc03389ab0bea0034005800912d21d1c50d89a30dc200a4240806b139e25ec2ae8203132e0e644eb8bd11dda135c6b987271e7e3fb44db87471312260c00e80c31f2e0c5c17e826d022a120a26bcfed136e080c103898913060074116825f1702)))) (q (q (ReplayFast.packedGroup 6 0x14ba64cc36f1486295c4a98a4b0222287c0e0838d110a294c3f887ef0fca1f8c237888313a6029c05280970f56307442188bd10ce0b2c3de896718f7322447342cb85960b442424c1d8b2616343614111990a03e4088836f1486295c4a98a4b110a1fbc3708097130e18ac51b906b1916222416790731c4a3a745c84111810a020c043811092a7295c4428c8506de290c0428083010e33f451d8c1d19d6254c21782f30906070450f80f902230444783495392a6222261bc2c90635254e67e8a3b14ae109c5178431110a0dbc5218c850fc6326438e89d3012e261c71289531ece28dc26f8e9d186e233c473897711b60b3c6e18c8a986f173c78f495392a63c5c51b495386de290c0428083010e137c5e3891f1092212c37187ab1f7a182c527865b018228fc3d187a1056215e44a98c3701fe02fa60eccfd147632140428083010e307450f80f9111210841b983971e0d307652b8cfd14763d9c51b836f1486321444287e306a211bc44181c1071a294c63d87651446010c08e811b0156322477b8e97085e307274bc9d3012e3a5a7b3c8850fc63c5e7718a5299fb294c52b810f06de184444287e308de220c63d87630c6d31ee61a8c7a99331d043a8906e96f71d0437980631e2e2dec52b8cfd14961d1c51183a3197632641104cfd96f6295c6688cfd14461d4c51b4b7b8e821d443a1874f1446292c5bd8a369e2f1d0405280a110aa295c3a887431446292c1ca8c6680c315e40304db38dc21c9a6a5ca530ec234da69cc65f18f134be0fb821c9a231b843a38cf89157294c4558d3899e721647834c99814a028414a81f70525325605280a100c621544318295052607dc1104c8591e228aa030c08300c230dc00a82b102b530de042806312a605641594521899a148261ac36f014e029442288410f8222f2362c16f08fd0dbe1b780850106021c2f685ef14761a3c51f436f86de294a317c8890336185a2c5c443186d0dbe64a8a5b06de28cc31786c50c6228dc2c58a5f0c4e28ec05280a3116e222463e8421149612c46a58d96948f1f8c69046c586de28cc64286c486df325452d862f19e6189c3188a3b146e17b431984db06dd18ce1f8867910dd0dbe3178cf30c4e28ec2f6858b14be325452d863314ae300c688810b0d6e274c04b89871932291c4668b9111ce243c8399071038a221c52582f314a6120c1c58381144628ac3b2836e948f0fbc4e98097180621b447387b90f6a10bc5238a4f14a6221c61a87f1149532663178cf30c6228dc3138a3b0b16297c3198a571a22325452d810b0d6e025c4c388d11216256446d81c51a460e2c1c08a23008a28ac6978a4b19320dba697c74909fe413429a4d2387de21b4165848489b719dc26d860699e7162c52f863314ae325452d846f0c5e028c05080850106018c0308087021e28ec8368a3f0cca17bc69188f1111228ac07c83970266107c6d98cf29a47028c050813b1a3703043044d118b16297c644c431111118ce31786331a5e1b122c5cc890b1531ce1c083628b17162c5294a2791a23c5a472c64510d615643d587a08b1734442c5862f0d8a18c451b88e5144e292c3ac8a4709be3352513c8e50c5e1b143188a37144e31ca688cc951a36296a639c0a5014e210c3d58d690e1a291a513c62f0d8a18c451b858b09fe23943a087e31a221c92472c58b0c5e1b143198a570c6228dc05380a51a462112366cfc309c518be63985ed143e336c30b8a2b01ae18bc52f8c9514b6021404180870d26346c51f8f6f1f92289c09e83e3185a307c82f462f8d9a1b1463985ed143e184464a8a5b13a6029c0528097130e294c44488850fc60bf442188450f561d04317863b0ec6343c3bc876f1496288c523884f18061c14786886b02ee336c30b82031ece020406d88e48c5f31cc50f862f0eda1ddc3b08a37148e288c4cf8a4a9a6307ec1f046cd9a6232246398a5f0d9a043a839c9d3012e10bc2188b80a0e3274c04b8c3b17023fde2178c1898e731cc5238a3b192a296c4e98097010a020c4c380870d321a3c52f8a3f0cca17bc3048607110a13647fb4d438af2350a67bc3e910d933161f7847c992b331464a4cd9885a2e9a64acc950d8a33dc63d4b798ebe2de264acc9519b21b1264aca5f014e029444287e3192941be6108a22a0db1a3c0878a3a9a8707944a94ceb870233ac1c68d42a0d71d3c5e35069836e1af2833c2cb08f909fe1bc827f06e541963d68704a0c723dc06450618c8a1e24442505f94662fd4517505d82d63d5e7ab85d2a0b7256c2e94d1b810a020c043866f0cca290c3498a3e9a27056432b4cf5814e02943d587ad1a2532463fd8a4e8b171a6451d44f79b5a093a1b7c0a5014209141d08292821f0dbc52584f719ea043a088c0a301420e5c09c410f86de292c27b8741148e346c51b8cdd01ae028c05085ed09be4054303860b018205cc5138133143e044407080df021e28ac29b858b13a6025c4c38889110a108417e837917ce2e04112824514662e4478c8a228683232c1a044f79a3628dc1b78a4b19ba035c6488c73148e1d3c06b89d30146028404b89870bda137c30a86070c1613d427b80c102e63bec0998a1f01c2043c51585370b161cec1128245144602541355059910a1f8c82ac5ed1b5736ac30a4fa790b63c1a648c0a3014232426a9c7ab1081346e1b78a4b1aa6) (q (ReplayFast.packedGroup 6 0x21143ba8e669cf317b42f28e6798fa2a925ecce2f0bda2f6272fc889110a191417e85b518d938be42a88c3157238bc5594e5b91e22ae2717c5cb0d3e20247834bd997b2215439a8761156538863328cd49c171b8c7054e0d89fe30a2703c4ff0e8a30a26e1cca9153d36ee5508337153d36ae036868c9b1302f40ad4d4b90aa2aca6a2c061001e381a6a1c66f0cca2ca269bc2ab07b134ce2dc85950bd1343e12083709a0307840f18181009604da5ccc061055e2e6267ec6e11f6d33ee22f8cf59022225a676c0610022004c00789ca99d71494670c5530aaa16742784cd9900e2d9a668c303052533060d58bb8997b012c14a4cbb80960a4a653c30f010b01840424c9f80c21ab47208011001e3d7c01e803b06f1283e3a38a0e993b0cdc6a24c9986fe336264ac7851c1932464258ed0812b008c04a4c8f806e3e5a642c0351d1531be04d8f2698af26e474949ef8e8e27ba60bc4c11cb513162628e5e979b172c7104b7b8eaa38ba52fc6e91981296e3a38f0c94af20147f64a5390161cfa527c39b1f9d292e1838eda8a43170429049a783f2269a521c0bd1f0528ee0308011001e004c4bc4a3780c20044007801313c528ce62b8a2e8abb02f42ae4a2f80c2003c00980111425021e0308c16810b00446c4408399ba2c92030c087010602140308f0694570cdc1b04a238726113c1b84a1f866e2f524e9c4371c8d26de060860e932f06e4653498790de1af4168902f1f9521ce32f86ba8c5311641b8406180c233822c5c0f9072e0dd21fac01702b50dbe0648e790289018e16682c904d101860428083010e3c1c42a806114be2dec64e8062814b07e410e40979ffe0fd2031cb7b14ae018452f8a53114e28cc031838b136e288a031c99714a6296c4db8c6f16f6018452f88a71466162c3dc87b70f5a293c0528dfd0c52287c439836f1446208c41587a30de6274c04b8063130e21bc5fa83e307e228bc4668b91056223e4469821d069e0e5c5158f05146e011c6878763207a292c064822f0c1e1c04135436f8c52287c1b78a4313a6025c0428083130e021c06080cd0cde18cc304902911b63a7c6a18a3e936f18a450f899714b6294c05288730eca1de41d68a4b146e1b84637886f07c62f1c26f81ff0c1e03041a74997810a020c0438f06814f0ac43d140a58b16018452f80a7014a1eac3d68c91108121ce5bd8a570c52018452f86f306de290c04b89870e821d0c3a789b70ea2292c51b8a5314b6288c69b8bcd1d4a229c08785150a1e28cc11f8a3b132e02a433788730f96333466a83f11ccd2dee64f8b7b14b531be1b7866f14852dee5bd858a98ab08f41b84c35884632f25bdc06114be33d4529499f8caa0f6a455c47f090a0bc418d47238ff6229c31ec449112d18a664f8a5b06de290c3378a5300c2297c2c58cf5114e339c519458b86de323a1d5cdbb0c0d0e9600c84f087331b9c0f387048223113c631410f90023152030c0850106021c0308f068147230433888da81431fc444382f91b65019606b8bea80c3028452b836f1486216452d866f14a6019451980a3021e0fe40888a2b17e630fc511875110d631e43d58a4f07b22e2c03087a10fc61fe467d8a4a80c304f41b78a43010a020c0438559200a018451f41118726162a087c36f10b2296c521866f145e0dbc52189d3012e261c7a78f0a81430dbc52180a11496214452d8d4b19190286050806514660214041808714a622d408783ab1e0d043e05280a31a4212ca050c6e100ca28cc05380a50fc6294c45a8843108a1eac3a0877518de28da032c6f3014e029444287e3021e01945298777192a2112032ca23022228ec08786f3014e02840328a53073228dc31487751f3234cc2aa4399821e22141cc8a4b14a61b84642811114762dec3f180a7014a31bc3d5884310c221021cccc8506a2043c08883a514762dec44287e31e6228dc02184df0a6613d452987610e690446442810f0fc60dbc52180a7014a044450f8399146e1c8c5118a53133e18f45254723873228dc08788850fc6321405380a519a2292c370874514a61ddc65d884103fe1eac382439986de290c0888a1f03823214442810f010a020c04388ab0e460e6478348ab86de290c6688a4b115640cc52d4723822218446428885021e1f8c37987230106294c3ba8ced002e00644a9c10520551c8e2f687671b550446442810f0fc604445258a5306de290c05380a50c7b1d84680884114b614be3d58c8c8223043c30880a70142021c38e8a5319de28dc31a87751f323e4c2aa410f86de290c52b89531496220c23788850fc61f945278a53186a1fc43f78c8506a2274c04b81111476043c29787230d823264085863d0a4e174c63d895899330dbc52181111476295c4a98a4b190a0d4444287ef0fe2294c441846f0fc61f945278c350a5e1c8c3608c8913a6025c47588cf11fe257481880b48e471d0c1b78a4313a6025c4c381bf038206e447588e711fe236c05a872309fe28dc3bc8a2307163c62297c36f148617b472c411186de290c52b895314961d0c3708111143e070464c87030a5e163c751452f86de290c52b895314961d0c0888a1f071a070464c8bc5194a22143f887ef13a6025c4c3852f18f6236a297c95314961b841b78a4314ae1d0c64c87030222287c1c688850fe21fbc4e9809719121f3c0e086c11e72) (ReplayFast.packedGroup 6 0xde2837c0170209367e32d85ef1b3d36260d28d88a0631b846454fff8f563b427eec75910b93e0e3ac87369cdb1d3c26f85309cd322b441e4e2f82a20f7a1b7c36f17e62ae265dc2a90f45313607c8c4c96e71f9455848218ef232ea3c6c387153d0fde45b904086df20843538aa91cd22ac43558aa70bea1a745558421132a278430b8b7308de113c2248a9f15420dbc07283371e5a213c37786f10f161e344658645078e24ec33782d107ed2dce41086ab154e1a9c55485f507462ad434e86150c2e39b47348ab1155616f4449889508422a8c7178aa108b22a7c1b780e516e63e0c55686e3109e2acc19c884320620c547ee4f838c2a28944ca89e110ae2adc3378e2519aa18243da87b30972236c7ff88de9c5f20843538aa91c5e2ab442b8ab707d23f22717c8210d4e2aa43558aa70bea1a745558f2d0c2a39a455888951c5e1b8c427833d067e40c46bb8f82a06328944ca89e10f621ebc46d88c10972196c66a4f83932a278438184b9119623e432d8eb381921822736ce69156220843558aa70d4e2aa42fa869d155626544f087ab06de2a7c22c844f15422a8c7598d931e5a0cf419f8ab710ae2ab432d8cd50c12339c26c8e6d01910dbe7348ab110421aac55386a7155217d434e8aab06de112455083371d67213c6c986e31d662ada1b7c35110421a9c55486ab154e17d434e8aab012606bc55184630772185c66d80e501ce389432d860906de3dba734c8210b8622543d086a715521a7455587ab1b2639a455b4821912a06bc4108f0715460c2422d8aa11f062ac43d187ab206233dc55b5031835e3c1c18488951f062ac473487a29f0740c454f81af1e0e116c550833720de2adc42b8aad1f0639ba837c1af1e0e116c5509031153e0cdc4108aa308420fa467b83c70f1a3e0c42750558f5633da818c46108be3c1a7ffcc9106ba0d7c42780ab03e623027fcc337178538be1d18ab50e821d0c7828aae9b871de4423487f8642210a410c45308a23c1a365c06110fe208455786cb11021f044fb8ab103b21f9469084ae8d97018434486cb17970cb425a487f80c20ffc43e89c31542178c43f81d30916127c24d88430fc6172c653837117122a7a43fc06107fe2a844e185e310fa21fc42b8aad07462ad44108aaf0e861b7c5e588430fc6172c6e184871b66223481882251ffd370e259906f06223c1a5e5c0611386178c43f86df07fe2a8443e8857155a0e8c55786e1064e0cbc24c9055154e17b46e188a11e0e172c2e18ff90b5215243c0482180c2215c5568bcb100a1fe44018ab11e0e1b8c717832d10421a2444083ff093241544508aa1154e2a7c838c5ed195138be5e5880510063c1c0e9906f1c5e2a943b185e5108e21f40d784b0a0df074c836c1af096538be0308857155a0e8c55a874f09be2f2c40288031e0e1fe455886e30fc61c0c3d58e2f11020ffc4e184871542178c42381ad0e5e22347ffc37918e92f2e42b8aad07462ad45e58763154a3ffc3d587c11562417e3718c8a9fff0e8c5e58763154a215c55684df1ffe40143b2805110862204193849f09321b7c8189055154e18ec2f68f5d0261415634b869b1e0d40c606b861d1dc14016030887b1eda1a227ffc061105a178c4e188811c5f196433f8e2e97972f2c82a8aa697973fe43d5873510ae2ab41d18ab518923b8c28d8aa509be1d3c5e58e0515613fe6030883f107a0cb42f18689138622025e5c0610f821e8441e85950af6270c5e54fed8ea63caa7e7c0fd01113e6621c8c189ecf33dc5514f278b723c22717c6070bde2aa263ac437153d0d9621b833706c92f660778088874721545598855074638bc55887e30ff6221455c48b384722a82450c1ad10a706bc1b943a390aa38bc5588f270f561e843d18f671566170c4298f07035a22cc4508a9f06e621941cf83a3107e261616a83309143215463a8ab9114222d66218aa0914321547178ab11e4e1eac3d085c310a63c1c0d48f6710a22adc4508ff8916721547178ab11e4e1eac3d085c310a63c1c0d68ab31ece31d455c8863116a0dcc55188f1153d214e42a88531c5e2ac479387ab0f4626145598c75060e0bfc1578aa1116608e43bb883f10c60a32459c8551e4e2acc3d58f6718ea2ae47178ab111662f627cbc0610da607645ca88429f2709046314c75914221544288ab71a96227c44b8c751ecd3e0e2f685ef154e1a8c5544f67835e21547178ab10f421e8c2e183091e0d3cc63d58d689e4f228442a885110d62ada717c8551c5d3c7e3d68c8c9e2f08fc1484e2f914238ba786c24d0e6d228642a8851156e19bc555866511422aa43478aa69e0b06bc39b87351def171c0434edb85c60f62717c851156e214c63c8aac97b3018442a8b991542310c6618a9f15460e7c1b88307060212b425981831375228642a8851156e38bc5ec8ab911421a7434f8693112e3c1c554845b08a23a5e3328e8b954239e65fa8aa297b321545ec8aaf156639e43ba8cef154939e6717885517b22abc4288ab7156622cc73c8e8b1d2e20f43d58edb1dee3c1a76dc6911db53bde42a8851156e1eac34a8edb95523b46332886a9d2f21544288ab715660c9c1818aa31d2e20f43d58ed1173233dc5504ed190aa3a8e6d08ab09d2f21544298aad15660c94540830105fe0c0c432882f06e21e8c54f8ab11d271f946884e8b8bda))) (q (q (ReplayFast.packedGroup 6 0x2e4e8c691b117261c4c8eb81af0021475e18691d5855607f28e9c45b08ba00425c9d1b1231a0064268841909de14ec0d791130022389c5c951c99c062d9a5c9c1af0022116c155808717250f4e1e98656972710848098b93239147465a39051169146c638791b0a39f0c4418487a2a3630064278841900de46c28d1cd572345473645b8842a39733dc58051c99aae1d048d1c70723462d428d8c1af002a46c28e3c46108be00428e2c17b02b5470e11c8ae4a38308e457451bf96de2d848deccb916b14636387918ca3771ba439351b98bda2c82845d08b151d46de2f68ad8a36b1c0c8d9d18710d546368c680910832005400c84f100de46c60ad8656a35f106432b51ad96c62dbc64a8b50a3572d2458d8b47161246a627f8a5ea34f325455851a59c1e2dba8d1cd57110e1c1c8cc4ef99df22d7a8cccb490fca2d1a8c6d18d003246648d0c7750eda13ba8ccc70f2331467e5b7918f168946668c6801909a21d04278841909de01c42ce87630ef2404c6ab80930842195c1eb86910d4e172c8cc81fd03fe22248cd519d8e0e2d3a8cdc70716a1466612a8443232a465e42c836ea32b0cc445e8842a3272da45aa8cb916b9355e6ab8b490dd22d1a8c8cb271fe62d128c7c66f0c0d46363539188a31719bc59f5189884246128c3c66f167146164448b68a30721ac3378af29f0b10240394ead9f0a213c21e8eaca3032ec41ae517f8f6e45f616888e8a2f701cc8bcc571181d45de3d187c3172a45d68088e2ea2e706ac0d283e0a2e3069405e8108a2df1d0c6d9516d886610d45c0516b843245a61d3834ea2cf08b43f48726a2cb1a6c34b9115802244527b8c8b71ee1458e2ce85a30dbd458622584b2a2bf0cbc3b28292a2bb216455c515b8ffa1ffc6a25159908620f417f82d50ee20cc28abccd50c0e17bc58b515589ca15448a9c595099d3c5e1068f16a2a30cfc427514f8e6a1cfc3af824ea29b202c60d514b842a0d3a735c13f1cd5439e28a90e6a2930c341275147883215428a1c6ad2285451606680bea2871aac042514185a23f2a89fc8a7112d44f607883b6a27706a41f08dcd05b20ad2720c6ab1c82224c4478c9f227309341bc83d10c42389a720c6ab0d5a390407f800f21ff117c8474e418d561ab4720889708be28ba720c6ad102a200472090ff003544de1b6873ea26b240c0a240279012009a899c927115544c61208378a25f117c2308012a25b1d9400d512b86460a2a84dc81321352f5e1228bd6a253118407a8376a043200481051278af21e82839c51b007d0f461e8837920e64394890803a87a311841e8512583822d12891c101089a0de2887c51d089a112c88751218a361cfa88fc39b17d5447622183daa23309141cd87652231446e4e18880a23333046c251178606210a88ac00f00262752889c5cb035e0c440084ee983763ba2888c44d010e0e4c2258d4506e9443e0089100a21b203c4068d44a217200c4028d44a213211441e82e10661441e48988dea20b15e483e5103872a361a880c51b0a3a003c01f50ff849600444098deca1fb004c007801113cd43ee1ca8beaa1f3003c008801a81db02ac07650f7900e329a87ac40d03bd40e629990390a6d43ce1ca8d0ea1e32c245898cb1161943be1c78043023143b61c7804304d543ae39b824d146543a616e8332a1cf1dac39c50e5902620546a250e3869e04c40c181e0a1c30c9442050df86020cca805c7ed201543761ce8c22a1b7114c44b50d99ac2225c4038d44a1af19bc4378d05111143562c58e811b62434e34b8086a1a3199432550cf906e20ac17450cd881a102c03950cb844a08bc2c58ac6a19327ec52550c7880e3722862d0c514d20e0453250c5871a0e1c55e50c394ee0e3457c41dd83ba1b7a860c65b0d7542fe1228110856f0b6415b50bd809a153a85dc2ad002142e640a8896a16f0ff41fd8072a16b10242038072a167110c1b850b195160e2c577506785a2419a812c2cd204942be1eb9076a15b1ff43ff800ea1571e843d3830b0ffa3bfa854d0a715221d2c5a350a78e861d445494e99969e1d4454d406180c23a62004c06100111f2603087c89b9701846e54ce980c233a2667c061199d31860308c60981f0184607401180c20042007c061001d004e03080129c83018472047d580c21f526bcc0611af11a260308688972b01845ca4a1b80c2286a4fbc06113ed270e03089c2937f01844df404d80c20132027c061009d2ee60308bb880e7018403949bb80c226ea3e6c0610f9942961688feea1470e8c55a885b169942862f885f31761427e03083d907b60aa40a88072a13b1d8c401909b8a261ce284cc88916dd425e0308085001e004c008803f0e71425637087430e05337e1d08cdea0cb1b8c832509385c60882848c3a11d013bf603080131df9356603086a70d523562847c897194e0de2846cb69085a2bea845cac5045e2cea808c0612021422617382e5069d421e2f686090d7a3bec0b5810d0386032447a890c9e731aec79c8f56a10b01843e687a29dff01840098efe998301841ba873b19821cda6e6c1af1b99420e187824ea103005c00a84f100e2088283fcaf5165635dc539507d8f4e1e8418582b2a0f70184008800f0026258a83cc4230702349a83bc30905653e6e1178f9aa0eb1704266857a8aeb00642ba82b497af1dac5eb507381fe) (ReplayFast.packedGroup 6 0x195a4e3cf43138e1e02922c4190f41490e75f808889db2c945ac8c7d1625126e2118ad087eb0dcc1b8803b048e3512051c0a306d213443a084ed18be13bc2a485470ec61de46ab84f1083201bc32b8e111b1206a40549243115a1b7c44083f510b2126c1b986cb246d490e27684ef01461de442c88b2a46f29744e68a1916a22bac5b68b5b153a2b4c19b822f070a213c38385f11a1a36cc1ae8203118a16dc8b651c583524712276c0a30e8248dc27685470ec6134462f86950d2246946aa84f10cae01bc0ad923b116e0c9c681523ba31a285c9169197992a465c44244ed814648dc62f836909a213b4037923b0e82490670591a4a47f201419391cca47b310c5674e0ba31a382c919523b8d22355434a923b0f02195c6c4913102b548ee32b8d8902b648e61268378a46f028c1b4874109de152429d85470ec61de491b84d1246148de62f84f10832195c03780711c2236240d480150c461acc04985cb04a246541bb9235872622ca918d1a52462382c444523395d210dc5684e0ba45e10dc705523195d22d645b08ad10fca2e22705ce0b15bd48be9178ac69c17382c571522f959638cc702522d95be109c57a520d95d2109c57f4a1795c6109c57c40a386d2028c62f802708321aa450b40a389de151c34980a30d461de42688741241a229c247880924570c9c421448f8d4e1aa4247415b801e056a906d1ed0e82489c268920ca44f2ba45b58a9b15a22bfc1c284232311028e1b486a90d4e028c1778809194e4672051c3690d521a9c0518027244b02148cecd4506f1028e1b491ed0e8213bc3bc86a31aae134462f84f108321aa432b806f0b021a4c0ad8d8901520de4112920d169e272450a8a5916862d645b58a9b164a46746b98cd5040e080c28180a2a41b483464a921f9636461c66a520d9ada482680e8b3ca3db1d8c2774491a22e21bc63c8d6c86d31c3c1b443d796aa1f945ae4369a43e12441b483d70b461964279877510a210521b4c70f06d1468e184830305d10da690f83690923473c5bf81af24190da61eb85a309e615241b4921f0922196426881af2412468c8f69205244a11143508012a44b26fc203846b0612488632883dea3db11548f69204a4130f5c1b486590829468e3519204890f116c9124369a43e132c24883d7090e26fc1b4895385521e9a1b4c48709220f5c4df86850cfe168c27987790ec6152c2a491db243e13440d78369088a48349044369880e489c3a091a3244211ac00c801708ae078442c80d506d20edc4a951a388420c2418182e903fe468a914ccd51649121e248921f244e13440d78487239e2dfc3fe8012a44f116c22e92258d4e004a911c7710ef213b2910cc0723db115c350801123d9487e1eb921d8e1e317a90dc1ab1a8912463878490a433193c3d085cb1035485e1c28ba2a42b1a0403952138bda2c9243bc09110ed484656c80e114cd483e11c91b70c0d48362e58012892312441eb864f240206bc62f8019179a004a905c3e9154546265748ad116b23c7454d511795be2fd457a48958622445a43bc09308d9123e67680130022003c247449187ae13448ed8c5f092222540d789bf10ee004c23485cb2312482619691e690ef0c441818877240f2164559487790ee210a44ac1af0cb2224c44a86a30d4e004c1818843240b3354590449187ae317c8ed842109a21d04248918ca3ff472443544878842121a248c659035e224c44a86a700260c0c4218415a39221ac5b343d78e1e124420a84190f4e0f5c32b44918e1e12425c9c00f23fd124620a8b930921480e563838714e5124620c81af24022f3420c8490a4030c443d044158e1e10528ffc88913a947f600785c31a2547ee4f3898119de25e28fccb6115a22d646a38a9aa3ef2c945ac8cef162540ee570903b1509388e5608e23151547d600f898ca3e746dc56c8cdb14cd47c61f48afa86d304cc1b4813aa3df024c2314b7396e62aba8f6c6a10026003c5f051eb8992147a8f2c0bd020946be5b091978fca2d62849c5470b3a179a20ad1970829290e6778b2287a70f4c44048658cae0564432803b205510565c98415212610845215093835e13443a086a70026003c676848f935e123c4b94415882a108422d919714871344243c741231910560d791db082a290c8498469235e121c2e59189115e479c2448880a12710640d78a16948706bc21084d10e82463420c8a178d4e124632b84878026003c50b84f088cb2c1c59d8cef163110568ed91d708322e4c049808f06220c34181865723ba15242a591e5082a119422591e709221acc4288486892322c4440848b0dbd121e39f877f092221644409093090e0a2a248c491092e290a8f3c8af1085119604784191726195c8f2841508ca47742a483030622024c8ed91d7084246148e288430ef222b4359862306d23624036817d043a0d3c1b74415811e114444983f59102216420a817d07ea13c28f2d1e523cd471605d91c4a3cf462418683110d2613443a091e723d3355c8da51e7a3ae1cfa8f2c3030622476c26891e71085290e31180bd23ca290a8f3c7410842224c8c651e5a38a04ea8f1ccef164d46d65b38e0323694786701886ca38721548e151df96a22c545b78b5b1c2635a28eec4ef09e6005c50b51db8a8e167427951d98b3a210a8ebc53b099213ba8d8c21105d1463684c88891c1d)) (q (ReplayFast.packedGroup 6 0x271e3b18765138d4aae38780a30036106468951eda22a3d7c4788a368e5f1c3c8f6872ea49b171c2e5873e8e5f1c3c051904706d213443a084f109de10648eb80710ed6344c79482230e5e006c12486a10d22172c8da873f199236b41ff9185a11a4612124d1d504920042397c6a7003647543978a12a45f0a940fe4817912e1a9c7148816a36b46d490f51e995ee10b4564497b826625ea8e8c2b107c146ce5638af5085a47428d4d22f10da10b48c7caf50f5a2be2823d21d208d438e5b78b59164a2d848d48b12a08f215438791d709de028c1b492a11a26216426890470ec6463c8f4801b202649348e48741236646d435090e2a36b46d43719286a36746cc5a7524d8122023c0ab881907c207ec39f51e98e1e13bc823876310b2475c1b487410d464934928518f8e1e13bc82380a306d24a8468986950ec61a4400d90e38022092415591d506920f62823c70f09e21604051885909de0da49508d1309a21d0482391e90ef2463c80990e325563ca4350801105560f641f191a52156465c90452ab90b2134468984f10b02463c809928b2349091e008824723a9438e387836901464a843a084d110b2344c2788581208e13bc8f48779231e404c6ab854b0d4e1aa4351801105560f6495481ff21c54aa6383921ea1c70fe490f83e300224754123810906960d0c87192a5a41232c45688b251f4629f290fd21f169d463e4b48979011625cc01789411396023404489db0dc219bc8c787070be217cc04a91f98c1e05c443751e9a08e1c3c05188592542344c26887410036404c8f450478e1e13c42c080a310b213bc9508d1309a21d043478695254a1de4349904723f2355c0ff8707254d47e63a084d101464a8442c8d130e1e13c42c0868f0d2a4a942778779208e1a4c34a868f1a261d0495391a50d2247e44d78c95139547e600891d5048e4aa42f68d5725521c1c92e8c0323f2008c64a8703245e3d6c5268b530f7235ec05088e8a5532c745458b1f1d262b02953cb51215746644425047877219043c29013215625e44b9802f126225044e589e70dc233542f687070cf2182c10388df00be236c4278957208e263c64852a581464a8434a870f1a261dfc00d820d0d224a92846d08d15994a968ea823b21f147568ea8010a5471fec8bd481b8f42489440d52a18e1e10626ffc0931bfd4a7e126837081474a7c051870f09de1dd4559529f90aa028a685d225206a342a94ec75b0ece13ba94dc8551d1648a294cd2691649462e8c58b6698c7318c5ac40a38e1e028a6b3c22f1acd482e9058aa0a52f03d46a2529595ca2fd457d529381c239da948c19b17014a3e5fd8aa482470dc40918378a51b2b5c2138aeca517221494387e516b22c747f98b3aa50f2d8458f8ff3167948269048b60a3f7003c8fd4a1791124a1c50b5289810a35141bb52878fca49ea942c38515994a0e5c48acca50302f401d4ed79dae2baa93fcae90cde2b7293eced9233d49ee570842715ed49e62168ad4a2b345643d142899f5a0a242585277863e0ba2922c337070a491293ad0bb03f9007601d803d003940d62bb9034a4e728dc83d8cc32229355632b86a71aa949c690583c708462a8a6e9c17d1ba5463e7c3918f19d949be12383789347061c4d1526d80da053c04582b2a4d7398c52052698cde2c62933c4ad09620ebc6cd5107a20e082292fcafb08462b3292ec60b02e6181a8f9c337159d284e5178e27142547960728c8e9c2b056c70a9053964e2b4c7d18a7e82b747cc55d40b9817200ea051c15b0146481a631c66f1675056e0ad8695014647940ad869306d21a44829877f21f24974183926518c637aa912c7a106161e9a829d22523c93806183873e8efb2b7c5c48ac682b747940518369244a056c3be8091011e06b40d1881b1c02414c45c87a305b20b542588deaa0a7023c8294e019d7e1e8c525837924c937ae5b48afb19862b923bec0a323ca48940ad877d1c0237ac359525da4ba1e8a3bec0a323ca48943be853b0a92056c311925f01fe49965b49263959a310c572526195c2310c564525f814647940ad86a121f2022c688925d8fc6496e4428b6882b7479435386a918be13c420c806f0cae1e84408815aa4ab08ec0fe525390220a8c3d1415582aa0222926cde300561aa44478a530f460c1c51752259bc6317c278841900e21e9c79490bb20f94796051836909a21d0462f9253249a495434a86910d1e355432b924b23ca489292bcb6907af0f5c4425255a49a317c268874109e213bc20c91d710ba01bc2a486571b12188c92a51e584820dc41bc83a123c9494e05187830a7615243bf83690e82494c92b52599c52389a92bc4d109e2106442e806f0cae3ca46c4862316d24954348815b2472382a92acb6916ce47245729205231a33dc337843715e62f9c56252538d4649468e484d10d2648145b391871c0a2d72927c8852349464e1129192a49b4724268874109de1dac6ab8693082a2d9c3819186a497382c5b4524995aa10b455d524783a63cca922c4371745344685d87a28147317c0518d11244601bc03885970cae384400a907c9a23028c1b489c70ec6344420c8f28a4873ca42b8808f248a06b434a80bf24864652922c14b02aa490c0394d11a48a1f8c3ff90ad0ffa329c8ad80111dfe28ec4b983791a223d7a89ec37906e244f401d4f43a38a) (ReplayFast.packedGroup 6 0x355c954921f004621845748a1514b22a6c5a18b252452081c101866d11b6230419f8fb690c332546b692088513028c265865707aa07847a18f2906d21c3c430828909a22d9c8e4874116d221b44448d6d1c0a48b2144c0171c2205e403689ab00321344144821d16d22acc63b926285131d0470588b90511382e3488013064612ac1cd924a90c313441b480a307aa132c79481e10cae005c4d58e1102f21c3c50b806d09921d047d08765234a382c45e8861012620148498eb49c171a4400988051e46382a7d0c4d10e82123c8d64da787d22c0250bc7411b4e3eb450b87630ef222cc1c99230942f3eb43a08a170eca469491a8e0a9b4f22dc34884b1064e004a50bc7410f020cbc255839b2481123e50b888487ab028c26583d510b23ca41b4848f0d4e004c0138ab2891f0f5442c848f156521e6461873e8e270c1c185873e891f028c389807109960f5438791db03c23ca4264801906d2123c3b28da71f42201439f830110f2210a7d0c3ff10f221826d3c8811046401c39f47138146132c32b815107aa1c3c42c81e11e5212dc1b484d100e613cc15e84070a4e0f6415080130b561a843488713240a2da41eb871d164249ac5fb85ed0c2a14245558ea112951c4e3b1848f8146132c1ea885903c24ad21eac0a3099607843a083d50d461c3c92880a30996195c0a881e107aa1a8c3498f290d4e004c849870f09920da426892b310123e8424787630eca014439f8307049a45c490f863707b221741a583e302664a92247c70f09a21d046ab92a903fe123c27291f7243e32544cf448f80e60a8419082e9202221721eac0a30996078432b81511e520da41ea87130e1e369c24784e50f0621748819184891f1d04268870f091e004c1b480730542217480883d89b4f1c3c6d383f910b9369e3a084d102a21c3c247801306d2205c03984e50f060c8c7ee8ab3074e369c2564fdd9172499a700d08d111134de8c592048e5f0a8493b471387aa028c26581e109a21d0438789c687ab028c26581e11e52195c1b484d10e821cbc41188370e261d6470083e307aa3f741fc88bd0d22004c189824d1a6d380638987630eb2208c264801906d20f6427980711c020ad28c9cacf085a2bf2823caf511e22b1a3bbc7f312de2742389c837104605441b484d10e821c4c1ea870f10ba40441fc84e5117a4ac43478013133e0c4c8d08225192a46fa389c36909a21d043899047234a0f6438984d10e821ddc2728781232622f4347899f232e46865a38b0919de2c6a8c9c8b7187e06c4855919716c240cc59e477789a21ddc03950478e2621724cfcb0d16a633bc58f47778542004c350869125151c4e268871309d24ac403980130542433a397c0a30996078432b81511e5213241b487770eca267c397901108020fe42ce8861100a3ad642183010e7d34de69b91a496ef2ddc1c08385150d34de8c691a915fe23c4568486180260cc43cf472f87b2218417f872e90c3006443082b4933f1c3c42e4861933e004a3bbc0a30996195c79481e10e1e05441b4877710c21394039901107b20a8416a879f002521861b484d10e821e044308013064a1cbc1ec9011235a1674681499f8f3e227e16a83d890c31344958481785420f623cfc5bd0b96210a3bbc0a30996078438784d10e8225ec55c472f85420c2c8ec807283c33ca481a92250025028e0f088510146267c3cf8eb51e52078482383690eee1cbc35380110eb61c3c94e8861102e0b8c277877b04451d6e44f8d608e5f028c0f0899f0f3e3ad432b83690eee4a741ea84d10e821cbc3ad89c787ae46b23adc7410e261d6c8c981fc8eef3ad468987770d46271a3bbceb50eee4aaa4cfc79f03c2028c1b48eb51a263ca44cf86a70d46271c69b8010938f279c00d87410eda1dd43b0889f12e626044bc889709fe1f8c614499f9d6a3ca48d092ab1b5a0f6415580110b8e172c39f925690cb462c43547778ec21ddc6898741135e27544bc896910ca351c4ef479f8e5e0da405192432542271a397d1a103c1151e394884918f907860f080a306d2151c95c854706d2028c0f09243138e0da44cf80a28a8f028c0f092bd0a8e488c2cb92ba8a8f4af41b480a303c2490c387872f208e1e042a3879ea487404c32a91d08f3f4aec2cb90b50f3e4adc4be479fa57619541f082a9055e1e7c03983fd030e25f492191fca57b078405183691b3a07840518369257a1fec4cf87a0a57b4af42cb909ea5734aec2cb92bb0caa47441f082a9055e01cc0c3801b257247f295ecd130f42230c4ea52bb8cae0f543d352b9835a02fa95bc6a902b22e5c8fe41e18e5e078482392b59aaa2ae28d3cb5f1b422d5a6aacb73110925ee85591a7156d123e3508691236907860f080a306d235540ab897b091e1a9c0088809055608ec1928312891f25ec0518d5502ae0784387872f208e0da43a087810a8e1a9c24780270021123e6aa815109a2123c15583d92566107c03884f0a5672024453922a92f7411c55941e18e5e028c75a8d1312f226bc0f08da113a90786051870f06d23ad468990472556195c0a8808d011600e401d8f2909a21d04351869313ce123c44c8881211e0ffc27780d513be3e8c0f0854912f54ac63508691255f4a2c93e52ad959610b457c52ab9d6a271e689801a8e5f028c1b4872f1bc601a438789c725560ac4008815707c1))))) (q (q (q (ReplayFast.packedGroup 6 0x47b6286803ea3b344441b94a6187160e345304d8f86f6363c71b51c3a5062b928d6c0f10075363e068834e98eb1bac3924b93959a0e1454b470d90b61c321adc4ff06b6363a386cab31726216c38647978112278c045839325111c363868ab48e1f233c4ae91ac8e1b1c343cb87bf0ede1dc43a091c3154231d45578a8123b21f8c3d191df154a0dbc55384ff0e1d477e0fd8ff0a3bb2a946778aa6a3b3221c210843b084e28944ca8aa515462a9c27f8bfb1876363c39586eb01ae0894642837701b60e745314c75955e2a047258dbb18ea2e8c54f4f9f91d61bb47cf51c3a3862a828eac38f14c53cde1168f36a3871a3c11c51ad8a6614d42c485d48f2f216c95a43bd87d60fb41de87971ce126ce542838515751c3638689b2a32f42dc88e51938cae1e741ef509387f60b6c1ec4fe3917212d27eed19316d93b868468b128afb15f468947118ede1dc44d98fe30e22216c770845b08ba1a9c7834ee181461d0435386a9232e3b8400891d51ac20aac6d688a707c2054420f4ee18d4e1a8c29186a9235a3b844538d6123fa3f72770c3e30d261a8c20f815107c20ad41838fa106f2035c7704fa1933e2abc8498fa1192e4a628d6c3d907b60ad40ac86552353133c04551978d261a8c35385231f1e056432a84cf12fa0a940fe83d9044a0f8c4cf8aaf0dd21ca4849cfad154e21bc27f908d8cde2c1a827c809064e0c4a7f1c9b310b63f8c5da904f114e37d41b79006a09f2ed46b086a7209e37d422486510d520f8400882b4a09f1a9c80391d31ac20ad491050078ca20f6a7f1c69310c13f76009897c9f5b2c4c27f8b249f4321bc5ac8a9b16262b443748f9a9367215c4d94f4188ae11540084efda39e06bc70a49b390b626ca76dc50d099d26ce4d98ab29d6b0fec6d6922e936726cc5c9c85b157126ce4d9876f0ee22eb482782a9056209445c986950d4a37348fb83e3175a3ed443788850cb21f8c95d917b0ae20ff42f3919497273ed45d6904f05620aa40098d45110a1f8c5c987a122f6108432a83db06f20ff48f64e15801e3bf26d5c37913bd360e8e78db6976b19f490a4bada39e285a5c7cedb0435285e3ff8b98936726cc3b78b150ee22d8c5ad91e316b61d0454e86e922ce2dbc50c89cd14ba0ee43478b451afa3a1c337886f10d61af43da8fcb037242924e3c44512f526ce42d8d54930f1ed45c648a39112221417e926b141226f45b08b0d167a19bc4c38c8c863b239c491831c90c301c46d5481b87b60f7c18482b48eeb3db4039476d87de3d023b3c15917151c3e1bc86c981ae3df22a5c7b710d515261cb83708a77360c76b449b99aa2c7a20accd521f90da624d8ae882531eb457a40a38252028c32885a306d210542a5868f0d461a8435286c90a9214ec3bd86231a8a470c387881b137d1c3e5d6868c8d93028c2d1870f09e51b1e85b83dc8a9704a4428854b06d204a43498415014619442d1865909a21a34036818503161c3c279877b11460f6c94d454b8252214420a81290146168c1b4870f0a9637fc27884f30d1a00643bd876700da486415a89b32385152e38784150252028c32785a309a21d0462f84cb09e648943b389c6882b04a405185a30eda1dd4279428995ba2fd457941298a961b1c35183690146194420a89bf05123ad440d81290992495c5b49263110a1f8c79146c7814604a432c84d1240904a62a586c906d2028c3288415137e0a243638eb510360c8433f86850992168c32c87410e1e13cc2a487630ef204a46ab84d110c221fe42c8d5490c32d14580860719ce17cc53f8b7d246d04a645789c3096212b471581290c45206e2038bb48d8f1b2405184150cfe26fc32885a30cb20da436346c98146105433f89bf05121a9c35488992126004c404887e8d8f134438784f30ef23e3c70a44158a96028c32c86c70e1e1052363c0a30b461b1c346818b030a152c144865106d213443a086c90d461a9438784f3234a1d8c1ed8a1724751b2605185a30d8e1a340c5854b0512194432c836909a21d0436486a70d52424c00992b30e1e13cc3b19229243e0f6c43046c989a249f436484f30ec64a2a364c4d10eb24aba363c0a30cb2134434792050146168c34080730d8e1b2414484cb0a9613443a0832110861f8c3878693249d152e1448019002e028c32785a306d213445bf8b8f206a48943f184cb1d6a004c35481ad03463e8483e806d05b20b54346854b10361c3c279876b0cb2134470ac859241d152e83e806d1bfa1fe442b8859096213cc06a85490a961de4099825106f238527d0c6a9055226fc442927c85134874051c28910a2028a451c8a309623f8c44b4eb58d421a94009475b8b962062265c6910d2a004a051c0a309961d6c0f084d10e821c3c8e48d369c2319bc5624e0b8cde2cf269bcb5d1c0a2d2a63bc3d905fe12b2397d0b70e5e01ca4bdc32709611d6e05184cb0eb60a243ba876d002e13cc0378e110cad1d6e144885105121d843ba876d0146132c0f08f290eb613443a0885512f6477a3adc6a70eb6004a4d5c7ad19ed0f56197839b09550a2605184cb002e0f5414486571e5207844d588810e1e2164794865723ba2acc44c876325690a2614486a30d2631dc2688d3698ef0a2434986a72126028c2658f2900261a8c0f083d5002e195c708816100de12dc268874125661c3c27987630ef2) (q (ReplayFast.packedGroup 6 0x469c2048ebd0f8a2e543e18b6b0f564b340a88bb5156a40448c952cd991a2d02964c6bb172216bc4ad92c89d7b102475e920f90b22ad275ec4091d7a469a893cc61224e275a75ecebd241d446e21792369997017c5c8895d1995409e3f785050e49332e5c085d319953af62048b6b0e1a2d345ab8a990f021d04813911b1d7a2b9c61d8a5b0dc22d049188a55142227148ca8888a457174c35d4ebd87f248ac9458b8b07b215c475e8157055e3ed4009522b9f6a11142238e14a237179445b86950d2238543ff922aa04f2bf48138cc315cd409e88d8bf3251601c42b885e1118622f481352c9970246c62e981b90d7d446e2f292b125161a4477e4ebda02605644eb493f97ea2b9a445c2a72361187604d809d0905102649f870d0f0210245a3861d103f2164557461d93722814524852716b218742c087c30ae2178405185a92562196459d8d7d191a22144448ec1111518765ac89b9140a2924293861d15ee207c59d8c631afa323444288891d821edc445c7b905fa3af240fc8b711161eac417881f111221b47cb8c7e911722dc2f286950d22221451d87e3245518766618ae11112108484f9011155d1026386893f0f0218743e080a325921024445911aa38342d43e088811046427c7da8dfd1b0606bc688857923fa25ca88dc8890842446c4e18859213e08e456f511b88423e14916488b8f82028c964867f115a179444086950d22270c8e087ff215a132c008897288131f0405192c90a4e1d04445911b08114b2e0078efe88132a3c51089dd13221b844428c3b11121fc421092cb0cda19c442c8ebd04720af454280730812427a88dc88b0f82028c3a0911aa4ef16bc392511ba592149c93b926b0dc222143f8924b223549de37088850fe22f74925926b24ed4b263e085710bc21a0c2d4511b9112108461d86e10f824b24965865910b22a8c457911aa5971af435d902f11ce25642e984e10b1a1c0a964caf31386216484f92bf84722b7293bc889084230ec3e08527198610c495b9277257e4b1e2b885e10b514afe42c8aa11f0b427c8638f84a4ef239c468838b0cb226fc35e8ce7057a11d402380c5040609ba445c7c10e8219fc45685e510b2220495886950d22270c8e087e30ffe42b4653888b1b66132c0088eff084208bc89e89dea383210c3d182ff05be0cc230ec70d127e1e04293861d136a29145008b4f23822ce48c38d7d191a21bc4428c3b0d760b443f8858d1d7947062f292b12382280452289b5110a30ec44487f10d1e2c6c2f684410e4218528e0ccc315be2224210909f20222ab230ec70d0f02149c3a0861d132227745108a9b23822a3c6be9009191a028461d87b91d79470637091c1144227744c888850fde1fc4444868f08822a2a8e0ca2113ba264471dc8850fde1fc44e792bd1111187671d926b0c3946567a78e708c3b465471d86e10e1a24fc3c08741110a1f8c3f787f117ba492c4448441257e45e444484210dc233fc3a092c7164a1a843528ced0c3a470485b8db68c3b1a943508ced064e1084866927724660e4c9548e8117ce12b4026861d106a153a8bcc06f22f14b1e44484210dc2492c5ee900914b649045559277258b2b74961ce711e9b19e47a652bf8dc22f749258aff15e64a6e8049240a32b38ec386893f0f021d04935846f117a221494d87e300e21f0c2b885e1204f465442182ff0f4938ee370870d127e1e042f292b1204e0dec1c58385071e1a3c34a8691257e38ec51852bfa57e38ee45b85e5110a22243f184210eea1a040ec8f33096618c41938e3aa57f27b45778a370bda300c1758cdd109e22240cd88eb016623fc0745027927e1c343c085e525621d0434786950d22409c94d92be8eeb2e543ba5277a19a49dc5c552c18ffe0c9c2228f9709614afe94e86e124962f744428c3b11121f8c210844115de43f445b83271f2e12c48668aa6a04f026404e8a3904da17b48138884a53711bc44492bf14b64a6a93bc3d902a249da95fc46f253a1b849258bdd1876222495e929ba5362ada95ed009246d4aee0e08c1d0d86162484a52b990b2289295bc85915550bc6764888705e20be41344cad84061c04307860702e232b2958c7c301464942957c86f255705b436152a98726144428691111ad60fd26ccc09f0136366452052a58cea4a861f8886ea53b08b43f88db2a5371084906928ba022427a941c4e1245249f62c98702a4ef0aa403952518f8615c4927c67d0b511b161f886c510dd40263db90092129492e01b80350e5148be2b885a8998b0c646624d558cee33542c8886a927f1c343a08d55245e24fa75ec05f172225745c085d3205e1b0267fc74109a233fc051493f952a2d4c5a48d5710b224fa04bcb91012e3af45c0524385ae029249fcb61111222143f88c3b137a28245268a5b246248dc9208b3d149a28244de8c3b111222143f88a5b246248dc3478b1f088333747db85ed033602cc30a83570102323c49f833d08814906646866f1afa3c2c91dd0a510dd48de319903ea46b19e47eb886ea46313843db8702a45f355438687411b422a4c5a3922f137228145249065192a31e465882070b1e24ee0ba88cd1276236c44288890fd6402c738843107e548be42c8b58a447216454d522187260dc290ec3ff1101486622183d8a42b2a4467c8ac6a41f1c3442e520981ae2f9a902c0d70235) (ReplayFast.packedGroup 6 0x11bc88e83db15a610842228385045e44541b186a10326421c593492f904a016c38687810d221a5445b85e5222a0c9c4978ab8a3370c9c3d58e130ffe4732497c6910d2a44542228b5116b61b843a083f918ee24bc1c984f51a19209638687810a4e016c54e8b6f16a22d6c3a08b0114b620948bccb450dc2273452e92310cde389435d8b9112b6174c2d89276904b2c045b786910d2a44543478b27153a1d0476c8cdd0c2a140c8bc92b115724044412517996a21b849188a19139a29747098633109e02cc0354825a5620abc1ef91750caa05444125151a24e236a81fc6e1109e0cf419f92310cf2236c4a8903f118232544c74cad968a1d047a78b5116b61b8491889cd14ba0fac46d894910d628643c08a9d0a4e32b48cd84d9224e08a419e8f45184a3f0c2db85ed0a0d449e74f91511181404e3e19012a07f13642ff884f067e0cf4460503591b62e44473895b23610a961528211219d3e1628184c69dfb0aa41ef4ebb85fe210a74ec1af1d75391671781511c570c241ed49d7864e1ffc7cb49a595ce32a4567492f89621b3c0ed804d19fe153a3ecc7d908222202451c0131f0d20965ca87ff1c891d9e85b84450961102e00a80d288130e9c10a828a80b7016c43f840a87a7137c7ba405b881610243bc805b16ae2c441e98ae711460f4c57387c11986310c44489a515fa2b3c21088af065e0e6c45088810f3e12cc3598e81082638aa1e9c7c101461d9c4978571245e344c41a882507a6449a497c7c1216a427c7da8efc914726fc3428cef1646330c4eb405b881610243bc870d00b62d1c58488a315be330c621888919de2bd4563842116360e6c35086a51f264a22451c7c101461d9c8e0806f00e248bc412917a8ecf26fc327895280b740fc02d8f8515c21f0474e405b8ef23e143a08767110a1f8c8bc87c110b21e1481a88850fe21f8c9358c3b11121b8492588671146179c0c78b8111ea24bc555805b251a0cbc8f347679f0a40fc3e088ad25621a3c34886951102270c44492731c121d9c210824100cd1d9e3b38d8115b2330c5774f85910a22243f184211f0a431c92850e3a16a220281fc9bf0c9e22143f189fa9d3b330c4428af70fc622bc197888123ce1e842ca89c29147179c4448421110a1fc43f18c3b24d61b849258bdd10ce3a746618c431e2223d44978aab00b6228c5764e9d95ae41ec645906b064a0b3c8f3926b15ba2b5474e8e25207d42ae1cd8c551ad6007249dc8591559174642c8aa680b72f74370906b19160b3c75086e109be322c303860f0f7a17cc02d85d1183a14dc08a80c891472afc4e1839b1fe9102e3a0870d08121de420588a321c646ac6ab90ab149228144dc8b0b16a632d46388c79127632c2855d0ab18764b0c27f8d8101ae3d445ee919514be30944448f3b176608942108acb06ee0e545b952e382de22aa961cda1163d42ae6d08b0c9147102c20487790e1a1d044514c718f721c14166886c914742ac91b8d5711462c2c6388b52914722143f2868f1145490663c8b52a46f46bc44249d795fa1f14442888918861f8c2108acf1d7e0e6c6b589d70af2303a4d2c8851112330c62187e308422bf44d28ace9e8f3d1c5505195813e026451c84ff0a691d9e3bc8ad7110a222462187e308424a344d28abe88171c34204840b16ae2d343b38ab4934b0e6c1978779256222dc25984ad03b2074c0ed80730eea013c17185dd05160904042476796d61d9c3708ae70e8230ec91892df14aa28444e28889198610848ca8afd134a2d023b3cb6b0e821de458886e11876137c5e392310e060b3c3d58a551422271444288890fc61fc42109237224e1d9c57e440b8e1a102c42e5133996a212426d5031810205bc899440b8f0a1c34204877925c6102c50a8a5916b22d3c589903115d21b8461d906b059e2224210920d1e2226944978b431d3a1ef2205d2e30e1a10243bc92410816292450289b916162b8496f88851112108417e927b087626946318b3b1f9621ba920c779136a29145008b0915be22246618421245a269459c8e9d2481269695892e488174b8c3a086e1134a30ec2058bdd0142492c93592c2a58b4b7c8ca52c3911240243708c8b0f724af492092c48817269497184090ef21d04958840b00e6058461d888511121fc421092e50dc2137c83580232012322c7ba924b0f7239c4973440b857a30ec44288890fe2108420592e7198627b451889a120124b0a973c99d13d228b495e8ad488170cac20549a58dc24b8c20487790e822b5c4d292b119862224576842125cb0cbc1d388b7219a12b2958c5e32561269651a89f1134a3b845838bf524624902205c3a7081622dc25652e388123af444288890fc61084928928aa5c3137c64a454b8ce6152a75ec7c51d794b7e3dc8f48a5bb234c4ad804520714b6e7da92db0021441600c9104a5b71ffc68852d9916e2f8a669c579099e334c60752d7875e076c25a52d58af227ea969cae117ea2bda968cad717ea2bb2967c9630112023401c803d17ea0a2c1d38a36a59b2d3c818cb5920622c4a809c5712025276e33789daa4a301bc8bd5175a2ea01ca91ec22522dd469e5d68010a327178c9284ebd88020cac1548bb5842a0ba2204cbb50812483a5dac409234e10245da8b6b1d7a20bc41587ab172a4b345738cf715fa076455a8ae7081a32dc91e4bb58812))) (q (q (ReplayFast.packedGroup 6 0xa1e20b821f0ef2016c3fd8287069233fc35388970d524b6c32788810f460b6483b464f937e1a0c19585e710850d2602d87fb050e1a8c20b821f0ef2029467f8f390a7e1a9c35484e125b63a2c32c81e112f2003c192884319a6179c151834889c333bc5ac41e18af20782143c05b014a226442e421f814a016c3c0821f09c21fec45386a925b6193c88286a7112e114414346c38d762aaa327c7fb114e1aa496d8f6d0bb6225c2288013050d1386391805a843f029402d87fb043e105c2708b9f0f4606bc96d907689c3029442e4417814a016c35486a70ff61e8c1578f06869301bc951421f80b61fec036821f11321a9c44b86a90692193c44082d913750d269008f06843f016c34983490ff63afc10f841709c21a9c44b86a92346004c007897889c3016c1a484170ff63afc10f90cf0546110635386a91e0d0d2602d87fb19750a1e007897c829f278c4e540a580b61384415882f172a1f143e186a3029e1aa420680a50ef20e9c5f184ad030211441a7820d0d4e078e0078013069102960f187fb0d520a1c697821d014a1ea42bb8011082b11448274287881a1aa417788970d4e363c2108451001e3bfc83d8a3b1e3a3d7a0f1c4492515053e02d885919fe1fec270882b0d461f0c3e28b950f56053c3bc8637082a1104966886d07c6078c10686a7112e1aa4043927483c71b0c3518f39112e41dc3548cdd01ae0a1c0f1818d0caa1ea2143c3ad050e04da361c0cf1e8615e44bc453f96263b8496844418f8a20ac3fd88970d4e1aa432787a9217641da143c287069d10563bc8151251645d45cb82b108ba1a8c353848723f50d2687e8a3b19de26020a7c74100b6216467f87fb09c220ac35187c30f8a2e5441687ab0f02149c20a853f029e006427886c3244e21b41f18349009a18e441a434981a20d2422046c3912e1a9c8e34441869e0dec1cb8441244e225c93f842119ee3c2457b434983fe02943d485770692225c8e38655244e06340d886c310731af414446c3a4fe461c67b8bc515ed053e351814f009a18e436184f1106b153c3538524829f053c361c5790f5241dc44b453f8ff614fc052864f0f51053e0688979029e02fc06b80f3233514fe42c87fb0cb206240c5834f08820e5c67d88970d4e24bc8978461225511064359226882b1f0c3e28b9510b2100c0a8928b22ea2e5c158844108ba196435386a3090e28dc00790fd19da28ec7c386bb12e625a420a8ccd0b1217b46eb44e199fe016c3fd84e1114e1aa496d853f0ef20cbc42186c300de1dd635385e68d871c8c693453f80b633fc27080a31c5e1e0496390cd0a7e1b0c026872300da44143fd88350f451b0e03683a901a207548b4453f89c2028c7178781258e433402d8723114e33fc42c87fb0eea01cc2e688390bb614fc75f86c313fe229c86d82ef112e38dc21084512312003c7c389db0d751b0e1d484b5095a06c40e7845119da004c00789db0d863e1a270ccff00b621643fd84e1207e01b488287a322f2467e4bc80cf24da25e405f86a301ae466e66e8f399e722c9241ad077106945e635492da9e734a645778bf515b120d602d88970d46386441a8f38a07f138467f805b207e349e95188590ff63afc10a832b1f6a1e8492985791a4e272c4ed92cea07f016c3fd80a31c5e1e0496380731d7e138467f88591f6a1e84929857912f2349e354800e93c7258c5fa89e293cf17b47ad918718c619bc93f8a41207d25e64e5896313c6276c5fa44e19c5e33fc02d88590ff645e4037816100da100c0a8928b22ea2e5c60f842108ba1e8415891fd0aee15e44e58979005e24c44a089e312e6277c4ed86a30702279c20a85ed09c213643e58bd111be3244693517980b61fec95182a922ed45a64538be3069e12bc10e845325b544ae51b8ce71f0d421e079803a9e7318e42a74f09957a2b5478e8a869c5f016c3fd864f0f41375e73189eb14b62f4479c4cff8d26016a5eec30703f6095a220c1511bae38ba02dc05b15662164220470d8c620eb406881d71bb5110602d8b6900b61c345a5805b08822f745b28b67167e11bc5aa8a0d1382294494d444180b61c345a5805b08822d52656c6050e0508ee11d912a92c3017c4b0867a88832f7402d846f0e8202844448c3b0d1e28344e08a510dc211045904bdd80b61c345b28b5516961d045068c3b17ba1b84442888915f61fc45288b6718e24af2497ca6714d22fd453e482587fe111493383da80b7016c55c88590e1a016c5a88b5b0dc22db45b788250ef22c544978b45195a19bc26f906b10de183c0ff83e3018245a455c4cad80b620943bc8b150e1a2d443a08b6f16b61b844978cb5195a2c02669c8431e121e92656cb4516de273452e866f1c4a137c67387cb11be467c30788f713ab17cc064492f80b620943bc8b1516b61a3c8f1482580b62dbc3868b6d0f022a744128aeb125e27545a28aeb0cde32b443749d596a21d0434786910d2a179488a919b164e2d6c50c89cd14ba190476c86e1109e296c9189095067e40fc26c887107da01aa497c05b104a2bac5b7870d0f02149c5a88b5b0e822c041f4886f10da1ee48bc868f164e2bac5ad8a19139a29743208ed9207d209602d8a9d16de20944978b450e1a016c5a88b5b0dc22db43a0866f19fe31e435e8b6315720fe46e6908702a205645ca8cd325b62752843c3f91b9a) (ReplayFast.packedGroup 6 0x2aca521ca2d1fdd283e19b8cfc937f15dc5034979866e41e23e9c1a1035604e23bac3a7041a0d3a388cae50d8746e46548acc8a7f11442298cec89c30ca42554487802643e216ccae519ee2bea0f1cae9164a41c4568409780b6025c3b781e316ae2c443518a42854b121c5ab41e3812e1dc43b7805b05b2215c35386a90d461a4c15284e10e221f4c3ea81511d7e078c22d83db07c640447d041e38022078a152c76f0f7e0a948d381e289c3215c415871085b3025c42b805b0d26025c3b786a30d521a9c3b8874109c247dc16c899f137e0d2429f86c319fe25e43ba82eb141e349c193886f10d60f8c3d584b1095a4acc1d485e700de077a507cb19135227d494c8b031582283c437886b086a45023bac77521f925e62108451141e1dd60078a3b1ebe398477f46c38d863b8478e929885b31fec3df82d90eea1e8c68891591eda4acc15946c390d61b0c78387ab0b9a4aca270c05b0d26025c3b786a30ee21d0441588a71046224c27089790a7f216c29f4f6798c64b4a29fc53f1e723a2c78eccef18c525e65ac8b6115362c4c59286e909fe1ca47cd861b044a019c56844e18d261a8c35486a70f461e84688829723be15e44bc800f054614fc79c89bf254613848cf8e8b227a36ec9388e109cc31ba45054a0f9c462a2c1c28ac0814b216c55b409780b6025c0528a0f1ab2326e22d8026941f025c02d80a51ab20a945af845b16d62d5c5a686e114aa1d043208dd6854b2eb45ca8151172d031620082a4814b025c02d80a5018a009c6ac40c5812e03145a649e78f82473a062c05b018a2b3c3518b570dc22c8c2f68ca915cd029604b805b141e229c4f3805b141e025c229845101492ece5ca8fb4941f016c349809716822b9c5b58f5315f9279e6ac897d9012225a243cd67159d0316230845f014b1a9c70a409780b602946ab80970d4603145a384871691031602d869300b6025c45389e7089203141ff90071936225a062c09700b6279c22487410d4602946ab864117663c244be86a70d5249ac6eb89c9142a2d645a18a9b19da17b466e8e2f22ce20245e882ef15a20e140738a0f067203124becf090ef225f4693cc6319de3b825d9c7411aae2d4c52689bd163e2d8459e89bb250e267c91885ed0c12137c3bc8bd1152a296c35e905d0d75279e02d809713ce216435386a91e0e114401349e78e82016c04b86a3014a355c3208bb31e12279c57485ed109e0cdc5688ab7185a0bbc35386a9101235124f3c7411e121eb48328c7919623b4c16689e69767293450489bd163e2d8459e89bb250e2b8c91885ed10d613647a78fc30f720cf48a84487963629144da88a70e822ecc56f848716121de454886a70d52349c75f8ac69a4f459c1c2822f1cc1121e52289b51a1213fc3f187e70e520bbc2438ac697671d045d98b090ef22a4435386a9155a282c5638cff8726113c944880905dd282e1c2822f066e282a5d9ca45136a342427f87e30fce1ca45d982ef158d2ece19b884f0bee2ecc6c0482d90123dfa243cd811e762eca04bc05b0d26025a1a4ca49232a28d204bc05b105a025c67f88590d4602946ab874106921de469386a70d5249ac75f8487136a28045a38a9116362b1c90a921f22ce17b466e87e71c362f540738c9111d5121e935848724d63c244e48a1516b22bfc5a18a9b25062b442f68cdd1c4a459c7178bd101ce23a2243c6a90d4e190463c8dd70cb2116c24391d323fa276a784cb191e3e2c92693c3490ef2149c3a0805b19fe1a8c05288591a4d0d2602d86a323421d04052805b0d46267c67f885906913986394861317aa185c19c833b1cc13afe22c90d9211d39860738c8e99ff016c04b8cff10593836008801312e533fe35486a71ac23c1a04bc82d077202946ab805b0e82190444c88a50d46224c9358cff0a4e1de46938e0d139228545ac8b4f15fe2d0c5929283153638942f68cdd0716459c5e88e2f17224a4404b4e2f8f6227ba706cdd7136a28045a38a9115ea2ce490f8b1b230e459c2f686330d7621bc4358bd10b120b4481a4dd798f2325465887ad20ca00942c783e302ea0b341ec88db052e25443c98ffd0f29349e6ab8b4916a62d8457c8b3d152a2c7c4dd92310bda375c6664cff8e82267c1a491a099a71874518434992fa3b8494c92e1069132ee3948359109d26ee7058b6092fb31e458984df245120b602d897d105a1de435386a910b22a845578a8115463c1c6b3802708be2a7a416c05b105a25f43a086a30d4e1aa44dd885906de225a4dfcae115b22b5c8db8c7c93771f8c4048a3b0022003c00990fd130238344b9497d80b61a4c052882d1aae016c3a0821f1392285452c8b59169e2bfc5748b4316c21a8c79c83490bda1de44278bd1244e2a6c19e91671cc21a9c062818f19da25a6404883588be225a416c0a51aae016c3a08899114a1a8c10f8f3924d6272450a8b59169e2bfc5748b4316c217b49418e250692213c30a8779067a0cfc2818a9b1192193e73088de869317b4276421f892249fc8c38e0b0f5a33dc78f8af2814b016c3fd80a5043e20ac1a4805b0d521a9c7bf8f0688830ebc259434980b6087c1a48b9502a22e5c0528440882f116c630808a8693087c3e087ab014a2adc143cf671541053e0078013029d087e02d87fb043e1de414388a7065e210c16c86930ee90b6603780712545)) (q (ReplayFast.packedGroup 6 0x39c0728a79191e0eb402581e52301018e5ae925f0de61a8c6238ab305d61aa43538a51141a270459f91b915f62d545e88617192e31f471280d70a0623d4566845f06e610141bc913106f60e5c5728225152e29e40e091a70532018c1658319194a0b4a47accdb01ce03945c088f5128a0324305858909c5497e92f8b5c880b116c8478379117e0c1c2024205840a1c1292fcab3167e2d2c78f885916cd311e5b286a315664cb440a8b2115f62b9464b8cdd09ea035c9838acd24be0e0419b8c4706b94cb640a845b112e216445f5289862a4a22811c76b20454cae587852925d14ca608d8a1ca64f091484d53258ec6025a937c45f24dd4c8e1d0804b24e14c863a88a9696eb2dd455a513188be44c23c6c78d14c537c61d78df0902f116c40b45898b1e162435d531f96c21b8c5a752838a1e133a722ce452505309e5898b25184e2d3a7b5c6eb1ed54c761cb8372a6371d245874dd98652376298cc32b042a0a5266bc5cd19ad4c5e1c68a78a3a71d0c3a48b08850f1eb414351a980e237cc35386a923a6116c715815907b60f6432a91a905694c56195829505ca21028e9c0110556474c1ec4dfd901637f42bc851f14a6021c183802b10561e8a6fed2ff1bfa0c240154273865212ac13982e8a6272e9c5685311914e3ec25c2cb85002547ae8f592a29a7f073c69f441fa5c20c141f083d902a2107c6f9930f8bce2102986cb5f169a1eb45b5530b8e9e1d4454453098a1e1532983c45f247142e622f90b8a60b15741bc53038d4e1aa40094cd185da118c0438cd09fc3203c7f053019982361a97fc80f0f514bf600c80110a3e205471352fb902a022c2878734a5f3146439a4df5849a1ce22becdf31bea15f297bc30718714bd60478f8ea5e7319400852f1999a2c92977c2d505694bb657f842d15a14bae2e385cb0e694ba659091b90c294b9e32a83e09f1f3e3c1f04305860a0c0439b52e1860e0c2c39b52d185521f143d152cf96964ac683292b0a59b1ccc4204df380de37ca2e0c5c50b823322963d2a3010e2ee439b52bd862220625c2c51917094ac648f8b0ca55b325c58d52a38e76329c39a529d8b8a170439a45c98e6e172439d4f1d9e3a2c2a8add15b172a1e9294dc6e90f254a464438b68a51b2bbc55e8fa314d14a2614b8312825338cc956842d02514a1e19882d505be0f62941c81700e549f62f68ac0a4f301bc03687e0a4ef26f45048a4d11d149d64da8a01148a23a2939c21f156d49c6192892f84820a4a41cc66f125e070441c474596b22d3c37087449c5738ac1ef526d908e20f41828330a4a72bcc928c8f1158949060808d44a45f21bc436922993761eb48c3521f864a0a4a90ac95d0ba51d163a28bc6a4032ac43d68aaca3f70c1c18683d8a3ef15542a9859d0bd147be1af8e7724f1343e22a8d0e86fb0df4540422385c6088a8f2c3d9083f0b9c20f4c4b81f2312a8f1c5a509e5471e4bb87f2a2ef32345b350138562471c8bb87fd0022055c1ef90132021477e06680ef017d471e3ff82af22ed4706808807302a2206a6a6c0851a8a35347af4f8f9f1e0ad263ac50318e946c62148c8ea34f07047928cca882f105c0ac8b96882f204415784170af21ea28cfc889110a10843f18c60a3372d1c6319240a3132d145b78e131919460e6d08b48a2f312d418184ae9dc3039c8f24d59972a47324bec3a312fa2db45738ab510b62d5c5a68d5910b22daa6accb230bda30ec5a08a1114aa27144448e59258925f68bc83a316ca229c3538d591dc225f28bcc3a322f22b9a8c0c29505220c0412b517995fa2d0455a88591ea62daa8bac45f21e545a65398cdb158d459e67b918293cf279c013462d908a18b441f4cf588a233d24c0c00f002600444c051658f7e473a8acc867043d454619482171979378631885e51bc130c62f08c3080d71d1c035435b8e920d6a365c8b10d9544be22f912ea2831d548765005835e4012868c5ef21a141262019048a277202c351802b0d561ab4043873f145e0c243d491cf0b3641d289cc35f01ce03948c042618e8e0982785ce631e15332e7318cca9f97398c7e5406b9da601aa505c74b141538064418e00904b0c8c41246cb90b21b2a1fac39307e9290e4ce8a42863b027418e4c77888a31da897c81522714016047913a9f2f22dc80246d58daa3e5a64fc6ab193d35063a180a08e9b1d346a049d78daa275a895c7472539363e6c78e4a8f2f02343cb50f98dd2459a86ac39721a933a61268ce8882f204420b440986521022626c62b1899372e1268dca8a770ee429d47d9915e1f6286cc69922c915d604985749ff7160c7fd406185ce018265ec3af1979433e04d809d090942f60dc86bca0f71fa411991baa0f3355c427441b89ea106a838d1b9164239d453c41479206051a659c5f919653d9e0ff834e934f48944d387a6974f108c19b837f174d034e7b38b58817702ec0bd80d2a0bb1d1c8324e79a0ba39e455b505d9d162ba2827c5a70b3e211a81fc30d04ad40d62d387e08efb1df45a8500789be2c52706c00f1c193ff642a8ab89f4321545504f9b83ee00f27c3c5ed15150fd688883f48207005c0814f7f96e62ae278ecb0d0fca2c5277fd19916a13b8622884531c290bb604891ee853f11f423f82ed03220a7a75fc58f24f9398655686e1155d349e1cb810499ff18e485e4cfd90b6) (ReplayFast.packedGroup 6 0x18c40886a300d6078c1778b2100d6018c0f1846f05d6081420b806300d6034c0f1881105de2d9a102c81105de2cfa0f1c0630d46078c03580d308a2204414c8b19164a0814590429980c6078c03580d308de204417585ed0532126c4538327012e21142e68c9719ba3d6c35d866f0809126e23782eb16ce105e33785ed1afa333464b8cdd1eb61aec35e85af0a510a66031841703c60bac59d89b114822b1456e8337043f17b442786ed192e3b8466e4205914e0c9c04b829883c701ac98886a31642018c40881e31e6a3c8a0f1c5ed00c601ac98880d310221aa43538c9719ba13d406b8a53060e1e8c3d487ab0af219545099177158a2aac66d914514e1034e44e8cf480d71a8c031841705d6078c291806b15ee2bfc579866f13da2bbc4a28d7d0a0a087c666406b8d46148c03184171e721a8c1758063082e078c4be85230afa0d440698205128a00dc27a850319ba035c03587430e96126c7a980a5169d126e8988a8e80d7035c937926b17ee17b422f849b0ba238947a980d70f0a2adc879885b15360de45a7838b044a396478c8e9500d51746937845f168633dc3d591311fe20de2102cadd24fe339c51689e9128a14146668cdd217a08122becf3905d617b42be8af3146227b456a8abd15fe2bdc19b866f1ed625147e18d7d0a0a13fc47a86168afb0bac2e880d3128a00dc282850317ee49ac2be45d195ba27a45168ae115d249fc4a2850509fe3fcc85e86bb119e162490a457d92f22b447088bf48a47018c4f39206893717b40548efb0116182c26889fe840b3bec6a841e3988e018c0f184f513ce105c351894483c7204435486a70d463a9470f8dfc80c70e8c0f186a300c611441028b190936009c40488a7064e025c5928299907e21143d585cd0531126e3518b21040b018c2288205101244fa173c4ad096642dc86682e703061072202c5ed16b22d0c56885050d761b0466d80e70ce231ba14cc86d0d820f8c742420583c6018c23782eb040a283459f918b16ce2d542f68d7d199a2f4410fccdd0a521af2102c0630d46078c42b8d5719ba035c1028711113a114435486a7211d081644e845107fe0f64185889683c71a8c03193111642087c102806326221aa435386a319ba325c06b84f525463ecc228875d2392219498f8ab717ce078a102c0631f664c443518204843f018c7d9881526221a8c2288c9709ea389c102821f25f64bdc39c421f992e13d43ae87db01462acc7138b8b02b215f2102cb3f16ce19bc9958ff280c70e8c351820500c6174479c4063843e1a8c1028063053225140698cdd24d6101459e8af915c63d4c5b044058a0614145fb80370bda0bac374884f0166101424d866f1fe61af443785890a4635f466685298326043463745238cde389485e88e707de236a24dc0b301ae0bac57481e3067a117c647837301be0e5c53e440595e62b745a1828922ce0cf43198677130d0a6603182050809018e03186a3043e08144be889910b21aa4353926b155e2a8c64b85030a0a337406b85ed1eb62fdc550897921fe2a7a102c063193608145af8b4116d62ad442d8f1f169908160318c9b08b6087c3518641040a2c7451c8b1f164a1ba4553885b0a462c6a102c06319360a64293821f0c82126c42d845b0bda355c1758bf7192e33747ad926b040a466c2828529167a2be45a489bb1c4a1d0c91887cb259114a6935852315ea2ce48c386331fe621bc85e858907de49d2102c0d71aae0bac5b08aff16b22d0c5a78e250a0a1d0c655820515a244c41b9837915360dec1cb82251e32332c53e42058e86141407280e71702323c5c887b10409148e3a18dd6893717b414c852705d6325c66e8f5b24d62aac24d866f1fe61aec35e85890b5e174c0c987ce8937018c64d8ab685a72cec3a48b0685330a6442c86a305d60b4c4d489f516322bbc5819299164a21bc35e83ef03723f2a169c29910b21a8c10f85ed10b60b4a232d1d31616107e3a78b4685a7267c23284ed1e3e468214cc29905a6101655b8e790cde2aaa169c063043e025c40486a7113218b4181802685331a8c553806319361a8c10f846508b61a8c35385230bda13b43378ff310de13448d483e31c89087e35180630d521a9c10f875918ca4b1c951802709ea0a6442d92fb05a6251214cc21f10b61a9c35186a900c6087c3ac92a310124b1c01384f5083e251210fc6a300c60a6442c849b264a319497d8529043e20242024945992e3ce2202c405192e2c7c5778ad913562c92294c80908b6056461c83db05fe40442f0884100c2166c689449b85322164351849b0a51087e10f8b4e8a533ce410f8cdd263e035c98381e28937018c22d80270d46126c58d8b3916122d3c2f6866f0c0e14a464b449b8d46018c22d8027128a2c344dd84df09352516031845b004e1a8c78486a30d4e018c22d80270d524bf44048d4b23d625126a5c6a30d4e018c22d80271ac21aa497e88091056028c4a2c5ed19ba325c06b84f50afa056405f83db01820f8c30584df21e115f6045873f099e0c1c973440589ea387a18cd1b70c2a2b62169c01708b60564013857d1c550a66031829905a6117c013927285a71a8c6dd8ab1155a1b8c7db8aa68533116c013885c80c7352c5b286a31642497c6238ab305d6018c3a08b5526361d2c54b821922ea2d544e08a510bda2b3430b8c9719b6)))) (q (q (ReplayFast.packedGroup 6 0x42092c62301df1abc03186b2817b216409285c90a4a03dc07980ef02561dec02d80bd0d86057407c83af009624bc4f38323061a0a2c204820d00e600ec272856f1db5279e6a2846d0a220fe41ef82a9056201cc01d84e51bdd24be22886ab1a891726092812b0ef603bc292877301ee03cc02d8779075e012c3ed85c90076083411d8d450d2e45d22e4c0bd0d86149407c80ef02561dec02d87730096006428685c90a9e13948668073042a10248d182568d870ebc06881d51bb517268ed84cf0b2a16e42bf41258a4a03dc07980bd075e012c2e486c30a1a153c8a980bd075e04946ed81d521e104961d780d1023e0492361c03b041a08ec6a285110b7a153a2e4c52501ee03e407980ef02561de41d7804b0b92047c0ea86c31a8a43c4272803b041a08ea361c0930d8600642728257113b102403946c380761dd41fc86ab24c9172609584d10ef603bc02d8779017a0ebc6ed80c10b3b182c2a2c5ef1661138602d877909c11496077812b0ef6016c3bc80d713cd016e031805a89c32cfc10cc205228e1822102c5ef0bda2c5a095c0ef017a012c095809101ee216c102801919d5081605e83af0256073c6ed80ef01ea012c1a69180825702f4025812b040a38fc6a24205817a43fc07783af00960c8c65e8293041a09043108524825703bc05e83af00960334068811f040a02e409585530a1614346a28109064624ba102c019041a216c6278011211e1444670412b81721394866807306524512077c0bd075e012c3b5889101de351428990ff0aaa03342df8c2118360422077c76b075e012c78b80bd01de06ac0e780891bb6143c06885550aa61674092d0cd09c201ca05ec3af009608143b58f17017a02442e486c3219902f602583af040a1dac4488219024a04ac31586310c6a351428980bd219a22742a2834e913b43343b588911a8a144c42d8c690212005c42c84f1096a15442ed88b8817b08143b5804b017a14e2448c24306460a4a361c0ef0112143c8aa45c9824a08143b583af00963c5c095834f2262351407781ab011212ac287854584e21cea29cc5130833175c2a840bd824a081442d82190ed60ebc0258f17025618c431a84e50a7216942d1803b1e3203c405e885908320d3c8988d450b921cd413888031fc5106620c876b07c60fe43618293048611b425988b922161512361c32f0cae224210cc2050ed6049431883af00c608641a78cbd07c6103c1978890843308143b583af00963c5c31886c307c6103c866889d064609c410c489d8ed60a4c12181ad1139279e5988e4f164122760318d4521ca144c2eb85510b4a2104448cc5116cd1b0e102876b075e012c78b812b2262086413884b5095622442298a328433426c6a280ef1f820222102c12b0c5604941d782191a160d3c361844907b612ac69e9171034a09c410246c384320ebc31881250c5604ac025885b1a1645dc44e914b069e018c8cd84ab050a0c8c8d38d4315ca32046a289e70d862d52640c0630b7a171c6409156a34f2c945a18b352343196c20d519b90b6224c8bbd14b0eea018c25a84af064611242298d4510b22f348bacb671a8647fa8a5c8a717c5342e10c80630c5618c406b83e3081e31445928e4f166931466a1886e8433035c3158d0b02560ebc025832f0ef2208465e81f7228a4334106862b01ae086401d84e51a16012c3bc85e118a2154210cc62b0c6218d406b83af009603c468587790bc2314410c4d0b99ba2c8210cc20d0432154426884190b4a2164685832f10820a4c18782569a172dc45908b3f236a335468591479a86196c59a5145a2620a4c255836d04ad44c6049808f06460a4c04384aaa1ff0ebc0258ddb0aaa154c0ea859d21e343348a5807298a30ebc02590f101e6144428680f7007631446a250f1875e012c8788293197a07dc2928db101e209046a2850b211d149612b8093011e1492878c4f501ae0cbc7f9508f80760424803c20d047a0a427f9cf7d16413ece26884190b4a41f44238b71236914962928f5b802e042279cc1ab08d93c6607781cf1b5d3c266c382451981106e66a8dbd0d76134420d4b8d815e05c45c64ee18bde2cda742c0f320e61cfa73cc2250e71391676c8fe9164d06560ca819306bd390614e87949bfb401c5a8437f86fe29ea6ebc7c517e220fa202cd45010a10126b7c85b1449354642d8ac69a971ecc3da88de935f004c0078011135d34ce543838f14d1349e57d838115991a4e0e2848280c71a4c0314d1388a212b2665c33715c911060e7844099374c4c53e4c65899a147a623c7590e6930e68c39116970f0d4472049e7873a35ba4d5ccf915091b0e5a586e10d85267e0fd824e930f21645504979997a07dc12b46a98d52236a4a2c2d7056923d66ab8fb690cb216455147cf8a0a325a388c0f526391aa646080e50c2d1a9e01b80331efa27d2351cb6526422d2a2e8cb6516961d3c587457d9622137c5a64529970e2ce2291cadd158a108c579449b866e3f0a14cc6e1195108161b88d2706f1025e699914680c70e8c35486a700c60044981800f11461a8c87e8205053233b44ed8a3b0022003c01f80390036025c2f68cef0c0e26042688e7b0aa10a660318298880b3c1c5ef92ca85331a9c3548cf2840b018c98186a90d4e003c008801b03c7200451740d380663542031c3a300c501ae3b48fe080c7) (q (ReplayFast.packedGroup 6 0x191c322897302ca12ec26f8c911196230448388f911a205140648049036a065c08d4fcb80263c1c6d5911500c628fc008800f1f4e25cc81b8fc18bde3f0a7cdc5ef17a93c666d5911500c628fc00e80130022003c2108cf319da19947e489e31bb70f8c1ed813d1edd272e67989ca9b57007451b80130022003c6a2808500722222451c5f502d2185426085648b3b34d439c4039884210b46d5401d802600440078f0710b625cc01c88a30b3a445442c8ced003a376c7af4ce5945e28ea00ec59d222a004c008800f17e600725f0cec118de1af22cec59d00c628fc0088013001e3c1c42c8ced1f92006c1f1914a8b3b00e40d88063147e167445146cf836e3f2a01cc03921fa43644418487116e09645f086cf1e0e101496c8ce517c92f8601c90fd00262f823afc5e50ef2155238cc0110026003c01f808514a61cec4d7875f0dc625ca01cc0130022003c01c8085090e0cbc78c871913020e8c7cd8a3b00b634b451f4f9b8022004c007803f010a44b439d47198022004c007803f00720214243832f116e17943bc828f0aa2211c38c8f9a9f670cbc3bc8d8c9f3716942784f1985260e9c7834edb86c20d8c19d833923613b6622783769daf17bc709c66517492f86007801117c137fe2f2854e87eb0fd44ef4df980da0aa48424def9d0e35f44e88ef51e1e239a6edc6b7001e00440098941126200bc4ed88891af610f46be8c8d10de3b048bf4db58cde2dba62cc62d18b244226a9c0f701e64bcc01d4d3da54606b43114d0b818e1822675d0830e7532fe6198ee301ee442a65ec55f0fce1e4265bc75120c932660318ac315e22cc459787fb05dd320651e806314b91b362f78fc910d6181c16881710b22233402f88f9128e25b464080c9000602bc3664c818bde181c2c884df0f76032405780ad109e1e2c8684c5d815a3dba62cc5e700e20cc2627c48b00c611024f3cea50ff241d43d0497da13a3512414caff10522b424bcc5c3024924be7088ad0905323c45b7477b9b6a3262359c5ed16311abe76c8063040918d655e904515a117261ef83d9034e406229dced70a76492229ecadf15d232c4571450b9c662b42270ce4724220d8a245ce1316dd11065958b350f5a2cba20ccdf9162d102681482e38c1609ce58984df169d08ee2f1926c84432b0c2168af0842f0c1462e41c981ea07240688130830f21ac437858702ce4292097cd43166a196c5a1412b86ea0dcc34d90d2824b06b407740d58a1e139c2a840bd80960ebc4488097065e457c65e8085039e02f403682e505ae0b8c10b8273096a1f4c0d5813101aa420409287330a7a4c52092c5511052387a05ec04b012e0cbc1d7915f197a08fc05e81cf18d222440398221024a3e6c28784e70aa204ac22084b50356061c098412b9052453a092c3af01963c6205ec06f00e2178411084eb0faa4b342a84097875e012c05e86af025e1dac4488f17025601cc04b832f22be32f40928085039e04c4066823b0a1e3e6a092c5e10a72200c2d28840812f012c097876b075e224404b80cd1e324bac00740978d5e04ac039812f075e012c3b58f17024a025c287801a824b139400d4097825e0ebc025876b1e2e006c092804b025e1dac318885b012e4a0a095c12f0ed604aa097c859024a18d431586af0c6202f41d7804b025e030442d90f11b5e01c40d881cf0832142c20481ff0b920cbc41082250916138405f86b30ef6057c61191fb0a491dee2f0815912fa25e449787430ef525e63bd86c3125f2ce48c386bc8ef7318c35e8b3a8d8736cc5e287e31aa51ace5ac8b4f16d6469c3a191bf215a45ea2e4c12f01820ebc05e81250c6a18c442d8daf0362142c20481ff16e217245ac8b4f16861b8438386050d7917261d7812f0182049431880bd1b5e06c48198b3e883302f41d7812f018236bc0d881250c6a18c420c850b8ef2016c59f850b166a167632d86bc8a17350c35e4419817a0ebc09780c11b5e073c35790f100961024106850b05260cbc1918419011a121a20cc4e50832004a285c0bd075e04bc0608daf039e1abc878804b007a13942ce80870833142c20c459d824a18c405e83af025e03046d781cf081209c4270862b17ce37fc29244e1824a18ac31880bd185a1382245c12f0182102413880bd075e36bc0e781250c5618c42458be709c3149404980ee881302f41d78daf069e127c65e412f824a18ac3188635075e04bc27a885b25d20cbc410822508122c8c58e8d73163510262048b6b197e2d02204c5ed08121824956874318c5102630492ad184a318a097c1250d6604bc06686af0b921024049862b0c6218d405e83af009613842ce82930a4a32f40fb8c2d068e08ec45c8cb68d671abc2e484090126049431586310c6a02f41d7804b10b643c46d784e10b3a01c42eb82930a4a32f42a88be721ba07dc24b8fb28d5f02f41d780d103aa36ba2e4c0bd00960ebc0e78131011e049431586310c6a13842ce8cbd0a4a0d1c2268d3e8b3b0cbc59085ed23161822292c3af009625e4149423b875e012c98c823b00e5102609286310c5603ba11dc3af00960cbc2f088210aa2139401e412b842a0ca465e4125817a012c1d781370182049471f85c70b7a1de43b5877b00b6153c268859c824b02f46f881cf00960ebc09b80cd18b203bc09591ed009602f46f881cf18b20492095c20d0476) (ReplayFast.packedGroup 6 0x206441f832b00e626045698b6d20822c041c08325062a20f407e8b450f4216e4793800f029225cc1ed8403157125ce21081ab0342120c0e08ab914fe0eb40688dae90771fe43b28819107e0c94195883d0f461e842ca85b9001e3dec52590b51b9920668ae8b6f01fa22f44b987bf0f561d944c08a571ef608fc41d8819168a364c59b800f0d4a266e6fe919090771d943fc873509ea3dec112898115a62db44a0883a92e71d94197851f01fa260456987f916da21044b982250e6a13d42dd85e7107702f47718a7f164e0e1c0708dbf0c31147e3fc87c3108207362ca87a081fb1d943fc8b6d039a03f428f87c30bc6210228fcb6d039a22b407e8b6f0eca20ec3d5899b115a1d9407e8a5710761eac5ca87f90e6a272c00786910a3d272e4e5851f0296195a41dc7f90da31b44420451f96de3b4459b40fd916e22b441d883301f909ee19c8fa481fb0c9419587f913be01cc07e8dc7001d03f63fc87650e6e0cac3fc89df22f62cdc039831513022b4c580838116de1d9411f827b1c7a1e8457585970ade00f40a98735007a024428f80fd017e278e06090288a3f13d4593851f0bea155c3188f910c31277e3b287f900de278c4ef87a093c70c940078de300de1d944f341cd8eca073419289e325d6003a4f1c7f90eca278c39b4a0b8f86178c41e49e393020734197832b0eca1fe44f187c10d121e8c3d0883d1102292c2ca90b493c72db418a8ad316020e045b78e3d15d6278c5ca8ab9080637324f1c7f90f4220f42ca89de839b1d943fc8b6d0b4221142ee8a57001e07343fc87a913bf272c75241cd8eca1fe442285dd107e1eac5ca85e50f7e2d443e08a57001e2c543e285a113022b4c39b81cd16de089411f8a4b13be052458083811916212c436835d07c63e524efc08f0566276e85b84470961272e34a9074935f292c7bd4981848a25ce3b28f7a92d7199459b4963900a200c007495f90061c8c2e1924d21922ef24a0c5131c3d24c65c088cf172225dc80487f29033024c92692eb0eca093a3e3c1c10cbe1af23cbc8a91f611e2e35586ad0a2a408c00742d585aa0cca3afc01900e2169483e472b95b20cdc5604727872e3a0238cc8011dc5121e318804b0ebd10ce4628edd0972182a1adc45f08c24c9c00741e3809603e466f81a31a0102163c586448093221417e8888807f0ebc5fe403988c2003a00dd1691635004e17685cb112d004671f91f6801f00440078013003600e488a835b03c628ea01cc00f010a00440098d4506b628ec01f80490071101633b87b310d500fe01f871880931f8c517403f99e633b4202800f0022004c210843311060d6c51d8487001e3c1c00880130f2e0ee41ad8a3b00924b2c01f8941126226bc40c8faf0e821d643b18973130232c463c90650dc632d40ba82071fdd10ce0098011001e258c38c8421086e10ca38cc013001e00441ad8a3b007e221c3f18a12890f1fe400d440586b6339201cc039110d0d6e009800f00220d6c4ef8085080a10848ce44358b12181a202c1f3111244521fac0430e1d0d6e0178a3703e623c488a402f801e004c00889cb03e6445402492cb074638540098011001e00bc4b18f07248a0fd2100c7bf0f4500be0f9911511120044009800f1a8a02141ad81f3222a22143f880110026003c4a08931005e33741ab821e805f0e8c70a81f3222a0124965874b187622143f880130022003c4a0802f087e2e041178385077210144a688ff08de24c487e84870e5240f421a884d1dba17c41b0850701d6010c8a0826d04020c7221ac3a31c2a0124965874b03e644540088013001e40f41178729110a1fc461d8941126200bc4278c910972130430381690869121e498802f1092212c37686eb06c2232405590290c1210d64af868f13b510ce4ef87971e0d10162028f0686b70d6c4ef440583e64454237888903e644540098011001e250401784210f2e3d7c21e843f187623aa1adc44306f107ce0318a3f0bde07ca0a7c04925960e8c70a8d4500260044042800f0716053c51b41f38026004400783a31c2a07cc4b986e100c628fc6798ced109e01249658a5b0e962504498802f0cca40a4918860709b20d6c1018701171a21c21adc063147e004c008800f03e625cc1d18e15090e0124965874b0dc248c48148a5b128224c4017905d0e0a26bc3d587fb0f421e8c2ac857b21a201c40b282b311be32446a641f38026004400790170746385402492cb0022004c0078063147e17bc6a280850cca3f241ad896313c607cc0a78f5f045e3924723435b8022004c0078063147e3f2481481710cca21ac1688931128217bc303859111c625ac46f86f3005e353432284bb19222f543dd41f38026003c0088d4513c630b478341b5870a08bc7238433086a0cdc5e98f9f1415065e11783850e961c9c425836106ba066c375872b1e8a0d6c07080e5191e23047ac8f36829f0dec1c28ed913bd01266d591150022004c0078063147e012433289ca809309640098011001e012420289de8093004c00780110092258c19b8dab222a018c51f801d146e0e8c70a83810bde3c644a08931005e213c303814f0c8e191438c84bf1c8e15642c18a3b03e61b843748e6b1c1a26bc15e87c720f9012600e8a37074638541c08dab222a018c51f85ef04b2004c008800f126200bc1dc8fcb06760ce430486071f4e))) (q (q (ReplayFast.packedGroup 6 0x19bc237809715ae21bc3a784df226632341688a4302e2183a8a3d0f715ba2a148a3838b22962b528a3ca8515ba43dc3378aa1228e452c4358add0cde2674516916722c22b6a8b3c6cd2051458642d8adf0f6e2b743378ad50f96267451689e900c62bac760914fa23622228a5caa110b62b7c337899d145a11bc4378c8d0f6e35f48525147a1ee2b743378aa110b62b7c3a88abb133a28b48a286091cb2031c43587b9107211bc7f7886e9073042c56e886710714516085886715ba19bc550885b15be31e4571899d145a21242f785ff15ca21bc9188adb0f561ee47da9145107320e456a514588de44445f38fef01ae031c8a250f7930e2ba2088c2ef1b6243dc08841e3874218ac0f1514582da045a8a0c8a91d190c963128324a15f219c8574b8d80422e3265ec6e9197944b60a992f482bb1fe4607414d90161e82044c14d0111054e0a9808881ff03fc04440cb81960222066c0cd011105660ac8088815302a40444017802e057200ac01502b9041600a810482130054084420f841e0a2c1468773009d445632d90bc9eab17bc7aa505d874e4172885c093011e03ba87fc8a921fb33ec6c850e9a5da2dba81ad035153d43662f78af0a1932d0c57f81c114f940ce25a9033095d42be8b3927ea12736d45a24d6b9fc2424a62acd6b18aa0222856cc971649426e2f68c02a133139c9845093801e2034519508f86e20c046c845ff909221ac2ff8702830b169c25784ad030a0b8403945af992e335435e86bb1c36070c2d7890b1292142283ac06320e940ce18190e8882f012420b40f181ea03c4819508982da05d435e4e898cbe17d46be886f1fd23a2435e83eb1cb904ae07c812a8ce719cc43550858dc22f0a841c65f167d42067e48b30a0ef1124257507596622d9c59f865f14a227043668218a0e7324c2574d3d8a3634f282ec40d095541160d792c69dbf2cec76f8b44a06f258c39c5035954610b455c5033970a022280fc51b0e6909561868254979b0c247918c6525fd004e015880b035e03bc0098bcd0b8e3322343c6871385406619391e69ae335c400750178bde2a327f9cac10bea2b0a7f1c091011e20727e5c69d004e25a401c4faf95e2109c56d40bf817e0222013c0271b213bae7758aac9f4f06bc44b40fb82fe0f6a01dc0fb00753e7e1878301107d3e560ed88b7096933a62c58db119d13e464b48d909eb30c9c22884b287bb21bc32383e3027a0f727a1c0d71c9d3cde42084a110793ca654a87ad15211da62d380610ed13c666e38896913f12ac44f8bcba1be0dc2208c68908222f2a777c32722c13b6622782ef100e04941b94e8d83b618c436f4e858dda213c0f8872899d733ac39a4e499162220270ac13f079138363558cfb0f3537b60d780ee819f033c0444d918d3a36426e3c5cb01dd36ae25784b506060cca6c8c69f001d358e2e38d4d835a003a6a2c2450eca4c02455c8e7124622aa680c7fd0ffe003a679c66516611e9e33288708b8b1e8c2e287a699cb20346f64cdf8f461ea42cd857a9477225c6b08a37835e003a517c39b1845284e22a901e93ff05b463749fb8122024c234446b8842361a0d3c3df07b2069c23549df9dde058a4e5cbb11b651f8666d8a708f93117422d800e8f371ab4007476987b6424c0bf80728dd72b146218adc8c3f1bac746402f88a6114401745458a360c9634b8d3c85c7003c127924c85b70b9410e4285a5d64a8a140d0730a3a003c1fc844702a60f6a0e6c59b20ea073213ec86b16dd01ae76989b4807b21643f087c9012e01ac06080cd007a022411f820d03fa0b6c3ce82b1206a3d0c2a2827c807b01ac1a6803d0fc6202c92d403d874e00f428c84cd0a36006403580c110b21f843e480970502281c3d489fb0b4e284c4ef8323001e3ca4102827d84fa0b8a140c03d0a32090c00784cd0a3601ac06088590fc21f2404b8a070b4e3ca41028b6704fb182c814861e807b01ac066809710b21f843e491e304fa203439f823f1b2200f213ec06b019a030404b88590fc21f248f183a70f560a1439a873f0ed2090c11f827d050200f44e5800f0fa627fc21081cf08a612d445c8627040a0b8c30583250cca187e6b18b2a850b01ac04b88590fc21f248f187990f3603341a684cf011208fc0fe40f3888e0f62035c3a7069e03cc0e7806b19ca0a0e406880f001d01ae07981cf03b60e9c42c87e121e2166c84485c70eea0e9c0078a3b101e0c8c121806b25fe0abc25688b900c6057c07790731d0a02fa079c3a710b21f84878859b069e1f248449035012e478c3d580f3050a09c4141873b026204ec27a80d70c3e3fca079c3a7069e1dd42558421145e28dc51d8093101a1ea483b90af089247f405f80d701e62d9c67284f519bd339639a82770e7d337e7be832517fb199458b4a3b94264bfc0074a37834e477a517c3a7095610843ba8089099e146450987a90fc6202c9484a13a0ee0c244f3c447001d1f86037806d081a03448b587e093bf12ac096828a9397090c13e8d3f001d25ce53f838715a520ee566838714f120668e18b68811b1d94197828c81174444881408981120234045800e864b21ac84c41cd8f321cd207ec0fd168a07343d587c116de36d443541cd9032260456987650ff22db4820883d107e2c0418a838110762dbc4b981cd064925ce5808ad31c7a2baa192c7f90eca) (ReplayFast.packedGroup 6 0x30453380c90752076c05484af026206ac96d49ab9112300488d41ed8182199456d806315d6064456b885b15be137c7d08ae70e9e22ec4ce8a2d13d20f8c434891f0e0607fc16681ed10961b941a788df14860dec464846f0156030c8f78a67072e2aea1d5cfa115ce064456b885b15be1d3c574913309be22ec4ce8a2d13d2181c1d5860f10de21342f785f10be61ee4060860307c6290c56d88df03fe025403188c9069e2a1457581e706f60e547e38aba9177064456b8aa110b6216456f8ae909be19e48fc48398fde13f2247c7f91ef6375c525427b8eca0cbc8208841116e3c9a0c8c191091e09ec570448f9f42064438e805b15b61d044ce8a2d13d22a8442d885915be2ba437086651f9248c443582d115ca123c41c88bb15d626ac5218a3382e240a24d5cc3b229d20e67d081910e3a016c56d8aa110b22ba442d8adf0cca21ac5728779150a31e457187ab0e821b842f78cf90fc6174e3d085590c89123e332899d145a2b7441c8a3322cd09ee3b18ae4803b21f400e419184f62b847d08ae7133a28b44f485d315d62a8442d885915be2ba461d917515423e84573848f15b209ec570885b15be216457485d315d640240c88ae50bca2b546ca89ab116e1eac8c08d351079174e24781910ba62a8245dc8a52295174e0318adb15b22674516885915d219945729167114a042c8d4914a8323123c56c827b15c2149c56e85d315d6018c56d89870321174e56e883906a223c402488bb15be174c42c91ea891f09ec5708527173e2bac247916115be261c2e9cfa115ce2b7441c899d145a27a457490091a8235ec61d8b81119e25742e98e3b172219d49574e3b95d21ee4646448f973e2bac24783511c12458471d403f83b622dc01f4e3b891e0d4413d8ae115be1b844d58dbb0d1e2f0c56d49ab84f62b847d08ae715be1d0c370846f10b22ba457288b70bca40246ca87ab107a211c3f1832f135536567d08ae70e862f14435886d059a19e4521448fa1ee09ec5708fa115ce2aec8b08adf091e402460d8a6708de2674516868f15b617bc7688fc9233a429260dc39d0255123e57285e504f62b845cf8aeb15aa1a6c6d0848f1876222444280491a0210c48b08adf1f422b9c4ce8a2d13d2306c42c8ae90c66273c4984c1b90ba36547344b9f8d32018c56d89870d9b2b7441c8a330bde2ba432f899d145a1b343044a338cb617bc4ce8a2d13d218240638aa110b621643038adf15d2396426c886b1f8232443dc88de84f72b9413d8c1b0fc61c644428aea864b1454192427b84f62bac56c8ae5192e13d44618e1e9177215c20b8ae884f722ec13d8ae5114e4c4440090db146509ee8d391b721ee2b541a8827b00c624367048aea84f718cc4ce8a2d13d22b6c33290291f86455c3e59167018609ea45dc83915762b6445d8ae910ae24349088db124762b92486c83923b638ea45dcad910722e7c71d88bb15d6229457248bb9c762b5455d88671f422b9c44188bb22d6355484d925b110e24343f184d71509496e4ce8a2d13d2446c4e791a6921b2aec41c8fa115ce18cc6aa85ed0d6e1c744ce8a2d13d2221c66287e31542236c39b873510b6092c2878adf01523eac4864b9f957620e456c8b9f15d62b9445b9181111149260cd8888973f22a45cf523b8bca22dc10b89631465484656c898715d23e84533846f133a28b442e9211199a031c435886f1aaa4292908cabb15b2199456d9211242b338c5f35211957620e43489110a3ff09146c2839b198147f63329294a3f744ec015844f002547de2e18deca3db06ac0824c7b939e31ec4e8419183222ba28f5c99d145a2aec6dd821ea173076c1ce84b29f4f1de46af4b9fa1723642231cfcb0ff61f045cf91cf1f4e118a8efcebf1cad476e4568ae4a387162c1208008832326742f7865b0c1221bc0b8860710d6164451682d111b6240c32380ad028a064435e51bf8bde191c3228c5d028a01fc2b250f5865e229c2278c2d236a2f940cf90f4a36b113c1cd84ac803b0cbc2f287791f66211c4fb81d90b963a742588311003946c63a78e04a353484466e51a7a2c22b7a8cec6791a15466e06080bea303426c8bf8e3b08de28b44f48049127945fe0cd8cdc9c7738ec8b0c85b154138ee71d8ae115760e8c5738ad522c22bac572916b0c2220e435b899d145a27a456f8aa110b22ba48db909b139e32248bb8ae313022a14486884b1f8619dc8a7490d8ea2322431989cf21363edc91888db1722237c88d894911ce243444382f305f63b24241826d0406071402188ed0226000c7b451778c66101446d911b2016221a818d03111d138ee1d18ae715aa45845508aeb133a28b44f4885910b62ba471d8adea2d72bac4ce8a2d13d20dec1c58aa1150a216442d8ae915be45ac71d8ae0a2eb273c3198c8911d145ae88182450eca3302474d0091a8223a28b0cae5229720e47c88aba907320e48a3c3a315cd21e63108878a28b40bc35e4839a1ee2b7455d866f228e452c8b08ae11542216c56f87430dc248c443587b910720e344378d7d148520e687b8add1576451c8a591611542216c56f866f15c221ac3a186e12462267451691450c12031c41c846f247545865508245072a440c660876515c9452e550885b15be299c337899d145a27a443587b70f72459c56d806315d63b048a5914f15a9452e550885b15be)) (q (ReplayFast.packedGroup 6 0x5ae433914302d6122c1a8912f193d05ae0db914302d604041bc82451e521cc41b9808f0a3a13d436480090a4e380c1cf810106f208941b9837b1c061eac433930d0ec231e439392008ec31d54021826d209614d20b5c889228606dc28e84f50012380c4338dcb001e0de41b882eb01ae39a407c837b0e821d843b28c79261a3ca402190ef0a6a046c781858d182605ac12e439f873e1a6c4318c588b3b463c24886c510d2164c2ce5143836e147451b842110ce117c4294f7390ce003c3558852836f1b240db842110ce1cfc791914310a506de36481b7091a3a1e7918df58d2e1ce634d800e86d71a5c00741b790ce1b241a881b709163c8c64f42e98eca091439c41b7801206dc8c786c910ce3c8c4e88d7d00923a1c44484410862197c760825c836f1b2466480091c06219c17480d7020203e407f8c79203e135c39f8f230e823ca4078822506d60db400780430b5609b408c811b062a06c40b584b3095622dc45383e3091a122c43781b70b263696024825c85d3219c1748da490a7222424546c990ce0d9c70140099c0614fc004853d90062502004c53f0012219c701850f0ec61cd41b3c8011186122a004ce030a7e1d8c004836712c637d40074367a402380c3b18cc710ce1b241c98367225a219c701853d0916200470f453d892221a48c78867198614f22cec47d062e09721b3c42108c20d9c2ce848a8d931b24429400989ea14fc0048c9720611b2600490311ee613d43644f739c061d8c39a87e31002219c442848a8013380c3b18515198e00240808f728013219c3d58e030012145476a8c790c461894246866f19ce463c6d2cbe7240100263b18515198e06bc4b18739049a0db40438da50012265c2ed86ab117a455e24a8840a29f135c7014ef38f5a1edc5048a4d137a4b14571441fa3a6107a6f2ce03065e1eac8e6848d0cbe35f402486bd205e09724e8c6a50d42003a40ec83f1bca207247dcb470f5a2d4a0b1cb490f6a29144da865f1c9e17d435e819313a221bc323890311f63bcc0b180e907d23a227dcc8b712c63ee4778514b8aba2f9a888d30d20c321549004f7392c6407c07f4ef192c6003c193883e9cd3146c28e810125e603fa71dc3391a39354e106808c8a5b0e842964ced8c4603dc1424c2794ae003a3bbc51b0a3a354a296c0f917d514ae246888900923b047438ef11afa0972244c32f10810ef6246926b1afa3a1c2448ec1077912368888b388913219c91443bd910a0124444886704ba3f7c8178c89087e066c360850b0c363604296852b077a2d244da8af5168e2b7c3da8d4b172200a448c89251ee63ca21dec7ad0f7226f43bb425d829e2d243dc9276829f1ed43d6927481e347243d5837b1c7639a412e8f2919da0e8c98683850a16053c6d88963077a1c9c5f3929f06e240c406b800f049646b428c87351c9e110405180f0877b39a412e8f2907464c341c2850b05d3113c5f9848a829f33b412e8f2907464c341c2850b1cd238ec1bd91c90f56053c393858b1f4210842278d1f091607dc0fd83bd091a12541a782e901a2313403987810bb234d442043bd8b161c9c68f81f71f421e7c1968489069e034462680730f0217642e5883c829f38ec12e8f2907464c341c2850b1cd20dec6d891c9077a229c22790611dde309c0a751118f5a2cf2830c44f03b6371c89f43bd84ba40c41d1930d2152355c734846f1c76122c5fb86a70bda426c317906110d23f5c66a90390b222d245228b471dfe42941de9050a0c31a9c8188bf7239221bc91786590cf2076c81c91ab209b18c479950398f5a1ee452688e916a540c658f87ad163533b6900825c8a7f2c343d68b0884bb2adc54d825d0a160e1442a930c84bb39a471d837b23920974453848b17e61c9c1b980d7010509761bd8e3b1cd214fc245825d1f82476407a8ced253e48da7e0c44b089a003a7d0d1110e4d097612e853f07464c3474c91c909160dec3d585cb132e3e848d782251a420dc27d0d1c916c21eac4cb91bc8a7f47241bd8e3b1cd21eac2278c2d1b621c9c29f8c27900e44fa29fcced1eb24acc369812484bb39a412e8c270a7e2dba613ce3b1cd2014412e8c27164a2fcc90a4f5d9eba0d3a613cb610e4e33c4674844f088204bc24585ef20c1097671d8e6916c22d6412e87270842113c828848a84bb0e8c9868e9915362d645898c2704ba1d12734cfa1153639a457f4fa19e523e8457a838b21453e8679487ad15f239a61c58d949c7739a463c8e3b1e5139a654d8a7d1c770e3c6cac3a3261931e653b87ad14e5300645b90cd095e12b40ec8b9f865a01ca29fd1c91002229c29f889693570cdc737453fa39218f45748b4f16c2018c220844f0a7e142c19b89aa9487229c40085bd107926ae73785f50d562c924cbc763130f176c41e463d914e200431e4913a0920e4c2218c23171622ee45d81a5002922ee94081a5002d13be9598d9087571aec35e858d132d08266a0903083db33041b84191930e2a84574819115ae216c56f84df075649fc3328adb03da182c34791b683db2ba41d5866515b6018c575866f24fe19647d08ae703222b5c42d8adf0e9e44cc26f88bb133a28b44f4860103da21b465887ab15ca1ee457181e111be236c02f84ef11ee244c4ae9193209a40e4736804113562b548668a4301863adc7d58707109e07ac1044a43916e) (ReplayFast.packedGroup 6 0x22140b384410fc6016c41e422d800e355c0cc924b18821d8412e903921f22d2203ec0072152219c078848b033230ec794807d18f2380c45b885f0ec21eac29380430f020ef418a832d064e2dec136822d079e10fe461883c879f0b3c2e685e30bba3adc039800f0e0205840c79274877b001c6ab88670332380c45b87ab108e20fc40e85e30fc60c4467c850b24020e4c600439f8bca370a1b3c5e325ca48020ccc00711f501f60858e030f56219c03e844100121794277848b02cf17bc3328761110a22240248f6f0c8a06642da816704b901f670188b710be001c3d5886700c6016c34a86910916003c19388c3107d002629f8867000e355c62084411f9219942f79029109e181c0b880af09be03245a48a4511ee352a003c8672222001c03e88670012122c701848d10ce018c220816b068b1994248416b914a35846c840e38636120a004c007231e219c00488f10a1501fe3a7853680fb001c8c788670012142c03f80e30772219c003918f0ec2018c220865f10de3c5416883f100fa40c42fa8e4f0d7a191c60889de80fb038c4338063000e463c220865f10de0fc41f1807d0d761af40dc84731ee61d841758e2b04ba04f42d6864881c7219c003849101c6197c627407d90ce0024285800700fa40c48c786ad00ff23c4245407da31e219c478848b00c6110432f85f5092221bc323845d07c64002003c8671c060d9c03e800710ce00242858e030f5601fc24688b7107a20fc2f1832d00e61a7c2458889084210dc0b590b7175d01fe0038e030f56219c03f848b00c6229c2208345107901fe337886700fe110403e886f01c60f8c0b1c4471ba901fe43380090a16197c6be8ec1029d01f600380090ec2380c3d5886712c63ee4246807d0882197c0b1848b00fe05ac1cf800f0b5614ac900853f07f2176c4cb909d1082379424a84f6873f380c4b187ab000e3ee4246886700fa11041938841068b17344394163914e290c778407f90ce002403f407d80fa219c031848b01c7219c004850b188605aa051c5db001d01fe621850a80fb018c3d58e03000e3ee44b188670012142c03e8445001e16ac03f853f0bb6455c4cb407da402018c3d58e03000e3ee44b188670012142c1fc8b8b00fa03bc04985ab00fe14fc84e85db091213da03fc867091612342958675029d01f64b1901f02b23124979400790ce002428587411c061d8c3b28f2901e201f40718063091601fc3d580a3000e1d844428889188610fc0b581630f6a1eb43f5927502c248041fc8b8b07b2055c921800f170a056475a80730bb215a49278d7d0919058e43380090a16038c031848b0e82380c3b28f2901e21d8c03e8889087e221403f871d141229340b1800f0b5631b20b1c0e310ce018c24580090a16310c0b5800702ae2e2c55840e39c06219c3b1853f00fa11bc004850b0882038c0078345091618f46c886ad02d612348188e6302c50d1603e80e3001e063c43384411c061d8c29f8761009222140b3825d182616dc3f58e6d1691059e029866b10de059c3248647098616d43c485651412231a03fcfcd087a0cdc443816b0fda01fa071c0e3091a219c70187630a7e110432f8f150b5611bc004850b1afa053c245863d0d5605ac81881639a2e058c74487ad1379053e3b08d7b1b49038e2d58867088201f4004850b0ec236442458049111210fc12e866b10de059c32385f50d2e40c2003ce0310ce1084003863d10a501fe5a4853f1f9a08ac17882f3109a09b40ff87012402010c1fc8c7907523d72003c4211c061d94794886701e201f4004850b02d60cdc0a780071c8e08ac4298b490f7210843b0886700c6114c220800f0b5649dc1f68e14800f2d243dc89bd02d61084433850b0ec2063c23680630882050403f833707920f3c723835f10d20fb40f780e30c92191c2618006829f219c285816b066e10843b08bf30916018c2298441001e16ac0a7814107920f3c434878f0c91053e3d68a45136a28043da83370dde391c1158227029e39ac1f683c880fb219c03e842108a2214a03ec8671c061d943a0839f09160bac3b1853f1e5211bc42f80090a161d843d58889188610fc0c88345091a35f403e825c868b0c9c45b923f0bc61d9c85b81db03b231dc1d983450e5d0e7e701832710ce1eac03188a7256611042e6839f0da6178c25890cd24010e7e439848c82d72b8c3d68ade80fb01e403e8bc9110a37bc3f587b916910026701886700121b240b59031073e122c26b80f1077a11840c788890c5e066c2fa861b088213d43488f23001d1186900816b10ce0e7c245903110c61d8484d825d08c2167463c446188c20e4c70180090d9205ac26b8867073e122c0789031077a22dc6d881db1dde003c3488889088210849048e4e90c7219c1cf8049091516762f6919c88c305ac8188867073e122c0048761231e118479480f120c24c343aa83bd0d6e32242ce8077062e10bc24186c5110e331417d87ed04da26f402188dc8b3b426c64487610b3a4a8412e47618f6e1ecc5a4459d9912164c84d851d8c660972230c6c9229d0e7e0b590310d92380c433806308820e7c210844f08c2117c22c800f0b5614742e382e88a3b463c2fa88671e5203c42ce86170922064c434847e873f219c031844102d640c43648e0305de2fb48c788a5091a197c6738c7924020e5c0dbcf4306e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93439c461ba53e4a5c1b942a38ffe1e8c151917a8bef177c275855686fb0df43d145cf860212aa2e4c1c10712046a2d6c1d313b516761ec85c9034e0c3439b456987b2115c22a800e8a7f024c04786b481bf037c06d8b8286b70d6c88145379e0a225a295cc230aba447228ecaf10cbe2bfa285cfc1253e003a261c7f90f45129e06780be892b1bcc42f8e2d0e8603f45ad448d8ed6319a239c44f073a076c85c84af05be2f2a20fcc89201622121bed2e1130a210212dce4f021a1af20cbc48d08e62aa41be8ab715020e8c55a841f155e298c54f81970fc62a045578aa31ace2a8424a889b04b5125624a8aa2832f2a7c5318aa3144a26544f08197154e1a6424acd77155511ce031848c86fb2a0420f8aaf153e298c551837d08e62aa40318e5a88e72a8c1178a25132a11cc55380e10bea18647768eda88e72a8c24a8e5a883f2a7c5518e5b1546298c20f8473156e2a7c68b8aa7092b1a643e38aaa88e7298c54f84731f462a9a239cab3083e2a7c551837d150211cc246cab9091340d4444447394c628944ca89e10d32200444c8aab0d562fb4356913b1476021c5588aa11f063594556822719ce26ac32e86611bbe193a20fcaa900c640d4554841b80c6222455c43cf9896470a1dec3112435096e44b845b1b2108b641a8d908333074c007412999522afa071c3371bed01f64338d9500b301f40cc80071aae31043b0886700b2122c031844101c604a479480f12152492c11686650bde3f243038609109e0b4446d805f12de251c32284bb171a138c0f58f450f5a096c2da87f484bb19948b3422d8ec201d403b807904b9053e18a884282530ef4004886700b2122c03184410252123432f814f08b212420a7c00910ce01642458063088204a42469201029e31e41d6822d00fa14fc02587d31c061de40038d5718821d84668845b02ce003c81885db0a2215521dec00910ce01642458063088204a4246865f10de376c248422d825212340a7822d18f1053e43380590916018c0a78440845b219c02c848b00c61104094848d0cbe380c03e853f0ef2012c315841b206104a6701807d0a7e1de4433805909161794452805b9abe364202cc009231e217c03e853f0332001c701886700b21d0402d8779187611047948c89132608b202cc07d0a7e380c094848d0bca00248c78199000e1eac43380591e5203c485480e3187608b4218902f110e120c3f18fc480b304a42468009231e01641c683bd18f104a60cc8009231e3fdc3b08c3b19124a9412e405983320f3c02c40e3801218cc8c7405984b20664004918f1fee001c6ab8761249630ec07184310252097463c805900a60fc40dd88aa81c70664004918f1fee31043b0861d0d8a419c5c8825d124a40bc0714129883e4804004918f033230ec7fb807d0a7e1d8470181290862082412e92a50919107e1d69200877b01f429f8009231e380c433837b0702142c90082098096401c2f286311bc2155c26480cd235a04da03ec07d10ce122c004918f191208221b3c8690c0d08260cc8009231e219c830930d00fa122c7fb8527000e107c6ab88390ec2147203ec07d0332082463e90308413082434c848c8413219c03184411882197c78a9167029f00243e3918e80fb219c0a7807c82db1ca417d8724829f001c6ab819910ce41849868527083e00248c7876110723fdc0b6886f07e2053a0b6c86710d205b435b922e82db219c830930d0332149c003841f1aae082441c816d08821a3c24642098a4e001c4339061261a107c004918f0332355c620903109fe17d42fb85f90882018c8ca924b17f61ca424582fb1dfe20e464487b918f6321447488eb0e1e0fc446a886f008a0e34104407d8916018c03e416d8012463c3b0866b0092053e444843104b901f62f784408013219c888814f02da01f4031800880fb06640b691d310ce14fc0038d57091620e40cc816d23a6219c03e848d1afa122c1de80071aae492c6209039029e31e40cc816d10ce14fc4448d7b0842066c2858d81073a3a04818414f800e355c0cc816d23a6219c03e848d0a7e492c42f8c411c061eac23987ad09120d9c24588851afa22243f19039029e1084779902f20d2142c3608e170b9a016c79b883d10820f641968327094e280c15a436788e61eb403e848d00c6385c1b34489891a06640038d5710ce20e42e7848b00c6385c35d447388e62d240cc816d23a6219c03e848d077a122c03184410cbe21bc1f18e03114e43e483d8f290a160cbc8da4473969206640b691d310ce01f4246853f077a122c03184410cbe21bc3da80071aae492c62086cf0d790ef65a48da1033105b60cc8867077a122c1e783bd10ce122c0cc80071aae492c8c1807d091a219c1de848b033230ec2938c410ec21eb43dc8a4d08c240bc474867502da21ba230cc3b1afa3d5c36043cf8e86460a0b3c65f02cd0ef603e848d10ce018c220865f06cf39ec03e848d10ce018c220865f1c06001c6ab8c410ec21eac95981932062059e43782d102cd064e355879a82cf17d430b90890d7a3c544278647032602cc46d83c1226901f670187ab00fa179427787ab1c06001c45b807d0bca219c42f8167091501f6701853f077a01f4197853f10ce0ef42458889084222143f1807d1c061eac1b391cc877b066443380630d3211046969030873f22dc197839e82cf) (q (ReplayFast.packedGroup 6 0x22dc0ec884513b6026204ec027044a09c45148941013a026c08784210906391c51884491459043e44b889b24d501fe4368c7f110d009e0138a3500fe35bc52240998bba003a013d26b14a2009c524810f14ba230c0338a21004e29240878a5d213a09c45148fb321ce28c451c842d0131016e3bc85e500b5009e1e9802724d51876138861d1451009e51882711452009c52e861d885a0d22013ca3114a21b0c52c8941004e108430e46c384e228a44a0809d0136120c71e842d145a05ac52e43d387a6294235fca591482197c35f43d394060f4c5124277865e09da1e9c06714420cbc3bc807900ee01d402b805300aa216c1d39275051a1d0c0ff8bc50f560e7c6cc401d803a0e7a1a4c9410c3909de1d788208133019c510876b1282027404d80990906287405e8a3081130224039409984e228a44a0809901362eaa138ca2500ce28841ca827107a649aa138d26b00f201dc03a805700a6015413b885b24ea01fc51a827102021a5c5f2407f8132027c26f807e84ef2e141a48a1d1282026404d920504e328740338a21072a250404c807900ee01d402b809b00a6015487d8c570e8604740608a4d069e07fc5ef822504e209dc52885e50d8529364a0806714420e541f18a51149a433c5184349943a25040338a210132026c1a4920521f50d2651a807900ee01d402b805300aa315c3a4834897cb25040338a21001e43cc2108fc119a52f2e1229020928328944a0885914b2290433789411e2a29024a0c37b00ce28844a08a29070e0e0450e8a3103b6294401f842114aa222452e4bc98b4e34644434a55916e24924a0c37b128228741c68a2514622944526ca4d00ce288445b8f9110b2297452c800914a9022e401808a801322dc197888708422f9460084ad03a60f8c680886d00122ebe3b88c2e94ab22dc0338a211f22297442c8a59065e29344438421180212b42f183e3205a210a526c06714421f8c528832f1f6628d40278a4d0e821d246348a48949b019c5108a510fc63ecc51a807900ee01d402b805300aa3dd442d84df24e925061bd8a2507a725041e98b849283019c51089410ef229424a0c0671442082452843d3946a1d3c1e9459589ea3df2033c09b013e019c3608a4080cf0e8c52a8067071e287403a807700aa01e402980570b2a315c3a58a4d144a0e2c518885914b20d2431881db14a23ccc32c88b706f625042109072928322244a04a4d87462954033838f143a0e145148a25128215265f9872680cf01d403b805500f2014c02b859518ae0e8c52a874b013a026404d826d044a08bc5148549143a293451884830842019a526c549143a01d403b805500f2014c02b859518ae027404c83a314aa1d2c136822f1452089404d811b01ae28941c983748a932504444807500ee015403c805300ae165462b809d01320e8c52a874b04da08bc514822508421524512406780ce046a501d2b914b1250652e83a314aa28944a0838507160e3c5148a31143a30b407c80d719ba28e24a0ca2514ba01d403b805500f2014c02b859518ae0e8c52a874b013a026404d826d044a08bc5148a231462120c210837106f20e5c06b93288b2b28944a0805500ae01d403b807900a635bc93a83a314aa1d4450181ff0b2a419493b4a3d8cb22202501ca25149a015402b807500ee01e4029885b24ea165442c8a5900fa280c060927714a240a478f8e39147a290451a868f14722ebc79a8e1e975f1a544b14a039282280c50e838f00aa01e402b807700a601d42ca92770132026c08e885b24ea01f42dc87510dc632b2501c595140628c44a0838b219e18741f1834f10b60e5c2dc8a290cca10b46404a0380aa01e402b807700a601d42ca9277075221641a78a5910b60f8c65892749283216452c45b980fa21aa2caca2510b6165452c8a030b722ebc12c885514aa366404e8099013e29443fc8f7b1d4a22dc505822509ea375c866807304da14d469781d906f6363c51a89411f8212ba5d7cbaf17072e0c52a4baf944a1d445c24bab81c2046a2dcca250b722e1642d8a448b73294404e8a31170629541c580990ea2280c2dc4b8390aa2892526c85514a916567638a51140609644288a550ea216544578a310716280c04e80990b7309b41128f7a8b2b1fe43e087a30f4220fc41e8dd705fe16e42ca8331001e270c039888102fe2eac2474a03949a015402b807500ee01e40298a0324ea1d041e98a3488f7027404d842308f529363b18a5094871cfc886837494071d64528450790da2f142ff83ed07d619d488342299e8a08a461285b70a0d1b760e986dd1a0247324efc3a91f29125624a8b688cd3277c335866911c5277e437886b07e21edc47142018ff208024dec131026a18c4028496f8076003a4a3c8a910162372492cf591b2123ee3708b1a91bb225c2288d90918f229443448ab884244fa439d2eb208921a667a8d9090c71d9482045338eaa14ca25ec4bd1d89214e19388b703b63e54259806111291f4e5b785b38cca29744e691668b0701c4036868a898b12fc3228c970b0613142d984e31cfa14223e3cb6f0cb2324c770878f0cb2346a3cdc58b1a3e3a023c7c34f0ec3216c10e4739809e3762397c069001d1c96569838515391b3e113836081b70b34883809501b6185a364c5070b66191233ac6e71ca5193e46f88c909761912324c0f906f2) (ReplayFast.packedGroup 6 0x24bc43742e1806a0e1417088b715990b8601a83850c62216456882e115a60ea40ed8acd1e66403c1a4cbf3095d0b8601a8385075209b456642c791520ea40ed8d9108a212bc1f190cd0bbe40348a0426d9152076c49241e1896a0b846d541c78c62076c45b8f3310a612bc01b8d9110ee06bc35a418f8b0636aa03dc1db07521a6c74686970bbe003c8669178806f17944298df4806b025c911807b10b600d404b8a911506042c0e3803710d62a5c02c8ea720263e1c24d8a84806b025c0858a93038e018c54e8c3b152e00d401880271522018c54e8a97132221bc43582d10f56016496d9013031e2a141f688e8838f009c4c881e080f7009c04b885b152201ec54189910752071c42c834f153607fc92182db04da018c54e82c71526429c3708705207a1c1c02c84d918761e8c3f18d7b13950b1e04b8a8300f6216c1d481c710b22a6c1a7826d00c62a7416d924303fe2a441639065152a1e8c6f187e3101e2e2400780f313650b1e04b874119d613d428a8c97151509b601380971322042c0f0c25d1519071e42d809700f6030406880cd10b22a6c0e390291519071e04b8859038e2a5c4ef83270995071e54d8a8f0cde2a5c43580590f562ecc15181e1001e21846e6910480f7025c2078a9b07c621bc01bca97006b19643378a8f0067076c82640319042284429b8a0507a601ec4ee803713b209b44f6838d0c5a27f435389e100662794122885b072a43ec8818a01020200c44f8851521ce290c34b8963257900ce4108a1107a6286413689ed006a00cc0e3426d941a14dc502846904da27f450080310d4e27c47538a091e3e187450a426d940201ec4ee8537140a00c435389f11f661a6c4b141c7885a31ca01bc537140a01ec4ee86a7128227c423d803190422844018803710a101ee4108a1100f61d4423d411b9b6204664b190ea80f71a9c1e98a191042284403d8385071e27944ec854913c101ee4f0802706ca2794018803504d607fc13682c70a6e281403d803312fe0d244f6839310b2285423a89f919d2276408c811b018e03041a783e3219a21bc2c0866f119a071a23ac5ef0cca3f241f18d1b069d0d261e98a1908ea27a40188537140a20845088037084e283444387e31dc60d244f8447586ca2794018803504d607fc13683d3143214dc502803317e61c9c4ec811b09ee27b423a888889ef0fe41c98fbb21664124221834f06e6092c80d80fe86cb00d412c83d3143200cc1a8836506c62784210842d0a6627c429b8a0513d227b428a83f907b21c4c27b8a030e7514ce4108a11006200dc1a4c3490a650f4e03189f90bde27842ce885507a627d429b87191409280e3b18a0c92831dac455c5150c5633b238cc719141921564f883490c0d167603189f90cca16721a4c4df069111ce454847290a31d3c77344739f2211ca410c85513c11f5e44b91cf03251b0e1ce844f1d011afe0978bf48c5b00c40198e8e8c3b21644f045bb8742312a2cec859142914de1d18a11006a00dc6b9847b86922782234c85b13c10f4e01980371ef90d2642d8a0084e30efc44442578ec6085a087c02719ba039484d888900920d5c7b1409f93f611a41888bcc813b2ba47e48ada81370ac41548153029215bc0394079811e02442b481a680ef214490740758ef24102033c62d0b76211202bc8551551015633b8e5680a7196c6ad4027970649ac02a805700ea01dc03c80531ade49d404d8a510e8629243a78a3500ce28840138a59013a28c419788b700b63ecc1cf8a5d0fc6258c3d581d300fd02760138a590d862942013c05500ae01d403b807900a635bc93a809b0e9e28d452885e5004e019c5108743149208fc121874104e222b400e8a31013e20f43e087d71b8a027408785370b39043e02a805700ea01dc03c80531ade49d404d8a51115a019c510874f146a00745188027044a09c451489411aca28b204ec271145225041f190b50139027e02a805700ea01dc03c80531ade49d404d8a510e862924400861d14b9027623d8a2c813702745f98a03004e089402a805700ea01dc03c8053013649dc04e8cb9149218745188a511186015402b807500ee01e40298d6f24ea32c41f1806714421d940138243065e49ac45b84b1108a074c04c409d80aa015c03a807700f2014c6b7927514a2026c04f927714ba32040878a310692108412b816b148234e4400809d14b1095e0138941219e0f8c1388bdd07b1043e52e805500ae01d403b807900a635bc93a8027044a229c31e844918ae341c8b7409f80aa015c03a807700f2014c6b7927524ee1b8c013822504e228a44a08a2d066e274c42785ef1901026e528894100aa015c03a807700f2014c6b79275004e08941388a290136315c8b787e3013e28c40878a2d13a6391c4558a5c821f027c518805500ae01d403b807900a635bc93a8027044a026c62b916f0fc609c45ee8a5100ce2884087903f199e0ff451283df02f61dd2087c05500ae01d403b807900a635bc93a8027044a026c62b916f0fc609c46308b9904ad027e4a08027044a026c1388bdd145235948678349145a0f8c641409b94a22504013822504e228a404d809f0ff2043c5188d650c3a28b452e8c8102d6027435f410f804e08941388a291282043c51689d31c8e297421088a717d9043e0338a210eca0cbc28f87f9004e090c968807324d6))) (q (q (ReplayFast.packedGroup 6 0x12ac115888f063e437c39f826d90b61dfa0dac1b50456108444487d3166d08ae2578837095506d642f8b6911720d220b1c85f02c64c940da4163875208ac13690cd028618ac42c86a502c6103c350800f012e06d419384ab08420c441e9846180e603443c743d380c64b5442d88892311058e0a1862b10b2018c115826d219a058c3528271012e0ea400c885b115613c42a683d3038e11842ed85bf137d11862f4800f25b60c9c41884b4838f42a481d8c432311058e031814304e2025c27a851510b60d940b181c684db08ac13681b4881f0334843813484db050c1d4826d07f20f4e1e989d084db050c65f85e110be4c9403181430c5609c404b83a904da04d4230854d09ea103a230c06f1b12165c2d1865684db178442f932500c618ac42d836509ea155409086228457216442f8143036a09b40a1851509ea217c992822b04e2025c031840f90b60d960c890a918863432136d325045618ac13685e10aaa0cce093862284db075431583a9219a1a34039826d069e084431181271b12421c71a855284db18ac08fc11f0c4508ae0e781c713a20fe404b83a9088a38ac1ec82a1055e0aac8e0878f02b204b48aa41c787f21434288800f088a38ac1ec82ab02b106d60a189d100c6216442f88b9075206d40319264836b0fe463b414390b200d413881c700c6025c1d4810b08de149c0a1812f20ea0b5413681b508421144229800f066616ac10283371c8e0d7c112909d2116388c7f480e504563524013803111ce23cc759422b845608cc54941b5804e11bc085806304da0f8c453812f095e06c419981b50d7a2ca44d8916685ab229c03183a907f22fa422483651ba612b40e7832d002e0054066878e858f0bfc16a426d825e027443781b5804e00c40978205166a2a6c59289c9058e2d0a0a1c0270062018c10280970752149c0ed88a904da0d9420783e3219a177c04e9141066e1964427886f166a2a6c59289c9036a191c66a81430989103e6d5903303c212bc8d18d9086cb0fe483b41c7838e09c401a80970752042c1b288590a4e11841f183f908d221bc207833715d111a6621927e88c3149c2309299213635ec5fb85ed10b611a4305858f08ea0124013803106760ce44758b81192210cc26c92ac88eb009c018909b1af62fdc2f68fcd1f6e12f447388cf1702250c4a784e31dca1b840728f6888d3009c0189299213635ec0b984691f9a239c4798efb019111a6018802702e60cec06488f30092239a230c85b081e213419b8609032203041a7924317e60f62207c031004e35ec7e6840f16322d0c4d8909b1aaa21bc435923522f9103e01380311f9a35ec76088e711d62e044a188ff081e26a45458b25191a11842f98edd01d61b3a230c6071f8612f42c884e2881f009c0188fcd1af63b0447389431f6e1aec2f68bf719aa12fc7ed810f09c50d960858859004e2c9c5a289cd08de424c5b78cd510de09f491a8e4505a2164472e86bc868f00c40248d7d17c10cce3668ada858f3cb47f481b50b5d071e1388035012e076c318836510b211d40388581038e22dc29f8333075211bc23483b907f22d9c25582c7084222244b542c790de21ac59082b7804e2fdc23041c790b211d403883650c62076c1388035012e0ea40e38dab07f211a20e3c3a906ca216423a85df081e071c1638e8d0b32169c31881db22c601c423d8f370a9a172c6b186b5026a0adc3fc8e19003241f215bc347056e3f8c287873303fa033223dc40f07520d9442c84750bbe3a340ed86310b32169c32c807104e200d404b8763099611ec060813501ae06b408487c71cee0642265c7a11a02209c836440f87520b1c42c84750bbe076c3188e8d0b32169c32c809707f212bc223800f0b96265c41e876f081e03043d0847b999a2c9c9618b1c88eb18c4866836503b609c404b83a908ea179479981c70d16216c068840e88eb0ea442d8b6916420814598803117ee35ec727810f01ae2d3c4f1813488d32c845b4846901ae04d40608c4315b640a457444699cee393c56d440f869e04d4921917107bd0d961d486910d2a003c16381db04e20d94621840f07f22b92207cae507a711141ec82ff09550d961d486910d2a003c5b482c78c62076c2f288531e6509c60138031006a025c1d4846f1506216456883d306ca103c138806315a61a3c442888900922b0493e82c71ca218bc49e44619fae4292163c027006221bc1f6886b05a20f8c4cc8ac124fa333484d8d550c5e03047388b91069e221c5c081ff1d9109c6561802706ca2164568840f10de17bc4cc846f058e19143238ad304e2061a207c3650cb218c40ed8f3315990f4e04b8a830ea235421b2c85915a2025c541846f125e2b340138ac51332042c12e8ac300c62b4c646886f1d82216c56387b708c20b8620b8ac0854717bc32d8608806b11bc01a838505c22b14151862b158211a4561806315a6105c20742a3806a0e14170809707520d941e9846915862b3442c8385158a2b4449782a319191186013803105a226642938ac71c663a9c564912b08c240bc4ff42a38f56216c71982a3069a490c09a87a301ae340466e80f715810a8e7da834f1b1e030415186091ebe1a9493e4469804e00d41c289990216097420743d3806a0e141e9840f90b22b421e9c1b1006a0e141708ac51c221af21b2c035070a103c56882e107c6) (ReplayFast.packedGroup 6 0x2aa238fc8fb1639061e32386451886061a38cc2d703f91c4e26f8bc70e060b3c2ef470f84da07f2283d0b709590d8e070838306c500c60188c90821f00c40874027804e141a334c0270cd11b3e0138eb881b700c401380da8c9f00c4013864e84bb009c12e40df8062009c06f43ab8062009c1d5441f8062009c20f46cd8062009c49e46b1804e00c447446a9804e459a353c031004e45da219c03108651a360188027126118b60188027171918760138031114517a601880271f49061e013818687eb00c401383f4843f009c10f45df804e441a2ebc031004e1aa22e7c0271a9516fe013913881a7009c06945af806232ca2cec0271d29160e01891268a9f009c01892c48a87009c4b04537804e3fba18ec031063914ce0188027223513de01380310e1d138e013803122d9132e01880271cd513160188faa897f00c4013900a897b00c40138eac8953009c85244a1804e428224bc031004e397a23dc0270062367a0b4c031004e05a223ac031004e31aa234c0311bbd0256018802701290986013803104c110560138c8e87bb00c476e43d780623a7a1e9c0271d410efe0188ee4874b009c0188ec286cb00c40138f10869b009c0188e70869700c40138ef4868300c4637433380623c2a18fc03111950c4e01888c485cb00c446442d780622302150c031004e2e02138c031004e23aa136c0270062239a12ac031004e233a129c031004e2382040c031004e0202115c0271199087601388e280bf009c02f4213804e237a108c027172107f601388da838f009c64241b5804e2ec20c7c027006230ec4428da1009232244678957192e1b84332871f0a0648c42b2864482c742bc435415f80620d020a1d30b1d222a42093d065024d001e003886a824f2d3c98f82730e0d048642188950661047e1ba91ed06e103168f98ae6813b49845ad407b8ef21532020c76b1ad500460a180110d3200d60a1801100820ea401b885904e200d403d83e307f21a3c28a8b69193a027203dc14300221a6c1d480370d2e003c5b4804102860ea404b801103b6145444287e30e7e389c8a485ce8083050c008868f002221640a183a9006e01041fc807b1152076c04b869b0d2e003c22280c509562cdc5b78ee112d60b1c1ee40c58d361a5c1eb8889001e0abc641403783b618ac01b8f3280f721640ed80970752063c03d4041802221640a18271012e1a645b3804110de498c4b54041a4c62a7459b8aeb16b63b844b58647066e0efc90b401180220fe486683e3028621640b1812f0c5609c401a80970752216c1a58191036a0cdc0208cbf018a04dc06b886f06c22a6c1178b588083064419b83e3025e047c28a862301ae010400786b11f621c4c40a8451094236a4189411f825e2d544378b35210a2d3a062c3e30c561784020800f02be0c9c09384a30c46150c6ae86b080830644355886f18862dba008c16310b2050c3158271012e0ea40628011069e010427a85150a1a1444066885b023e04b4090815f1b9a1ab41b2415f801e1ac44538f58824342a4038885f1b5622e43568120823f42a427a811f0242073c07b8138824301bc00a800f1c5638a40c88b55066e071c83c90bb0f52166c688411f8c4204e40e786b1001e229c1938d1280830ea4008834f018a01c40a188590c56025c42f811f0c4603dc0908041081e216c670874102be153c26885a50b2e08443b1822b0842095488981fd0f420c240c9918c842336ac3bf88b9111e389c0c9415f8bae178400792590efd010627291530a9d00460628071012e1d840ff821303f207dc1a680c500de058c42c81430c5609c401a8097075206d400a815f07be064c228841503220cdc10886210022439439f401190be18ac854877f04a600442558041062a09bc54b4211882a114431581351866188c85484f516aa071c83c881119ea12a418941c7909232bc80b41b5839e03dc09a415f802a0f7c35885c30b9649343d481c6818b058c0a1862b018a057c10881b5039e1ac41998e3e836b08440a1862b0c4608440a18163018a057c3158097075203dc3588e3f0b7a04842a6834f036a0ea41a7816300da0b7416b88bb09560f7c43b42118286058c062815f10b218ac42f851107521ac431081cf035e04d425784ab01a22e7c45c415f8c560ea435581930d5a114410e81d500e60c7c25688a70bd2094c2868621102e057c108812d0aae216c2784211869e084405f42538c56188c0938010843b064c22886ab0c56025c1d484af0956229c18f85e900e6034409a834f0c4215340dac85b074a0872062c163028609c401a81b503aa01cc06281d500e6025c1d4885f03260c7c22884ad114e223c129831f07520754315811f0c460b5c06b88bb06262e2c1128ccb06c103160e7816310b2050c31583a910be03145b488b90d6222242888421023e0b7425642538a2a09b2062c1cf02c6050c1d4832d018a1ac43158511023e0b943cf40c5865a1dbc3b181430e82058c0e7862b04e2025c1d4882b092e208c06286b10b86047c16b87a51aae094c1ec903a84a70cdc6218ee1109d047e08f834e818b208c3b7876309ea14441b2800f018a0a841298312836b21640a1862b0752217c0da850d0a22150c2078139027603dc068800f00e60c7c10884ab096a468c228882b117106d60b188590286025c1d4810b10be06d40c98451095e)) (q (ReplayFast.packedGroup 6 0x263f180088777180c4338059155229bc1e78473166211bc1dd43cf94de180c237835108ee2b6c02c8aa906f609641e7809707222c5c1028b05126a137c66a925d25be10aa301c47715b60164554837b00ae2ccc4d68af107160e341f48a8d14de28b458b820510b62cac5988209160a137c3a78cd524ba32c433b8b2f0cea260472a871288ef2aa44708aa900b211dc1bd80571666180c537838d070e2bc456183f908862cc445b8c528c072aa402c847700ae2ccc36a8ac30702180c57846d582162aa402c847704b21adc1bd8057166626b41e78b17040a1b545788b3104122c1426f874f19aa497433b89cf0de3084496e46d59552016423b860383b60fe496c8b3088ef015c5998a8d071e0e2c1c28a6f15e2227c561405995520dec02b8b33165211dc546838f07160e145378af115862cc402c82d51f762cdc20b8b1680b3237c5958aa908ee015c5998a8d071e0e14561837b10ce04bc594875111b2180c26f8b0510d61bdc26c87b700b21ee45988a6f135a2b6c7a781fd0b06079433a82051d4e1e6a23bcaa911c22aa41bd8057166611dc3a0874f0e862c1459686d51586440c50a90fa8dab015c5998381070e2bc404b8a6e88ef2ca4433812f0daa21bc23b86bc8dab219c0978af110d62cc43db87b91652015c5998f1f165e219c0978aa906f626b443783e30c06137c582809714de0e1c561898121ea2cb459b8d411876451443092ab0d61180e303860f01823d9c30143d59b360f522dacc3b0d61159e1978f948a03364445f439987320ce41ae44c7a1aa004225bc1710a6d129647183d8893f2164554444188b2201c6e381250352280202ec9ad059e08ac47c821112b607f44a887010dfe1bcc43384410df21eb45988aa903fe177c1eb82590c0e0d9c305884f0cb219bc6a180c1015e082c51282d7162e042c76684b7009a2c1431285e51d4e2cb426384f50a0237fc278806f00ba3ccc92381dd1a021b520eec49f094a0d3a02ecaf103ba229402e44c7898e30a42da856684172cc443682cf135a08ac47c821112b607f44a887ab0d6e219c2f6820b146a1bcc3d686ff0df2182c220884f03d602bc2ef82d7144a263c59687f91d9a2c143b185e5107a229445b8b3713e22bc2105c2cf043a2454367820b03d61bc47db4a35935a21b41678701043a1b3c48a820b03d63472376c6ed05c928c6596885b0e862caa516c05716660dec1c58381151a0f3c56143678e020d9a37dc4d90df600c44274a2996b6018c5964a258c1649740644a21980635543874a1d92c63e0a50cd2e1056928561b68cc094231fe44204975a28a3b0436647f7855e003a1a3d145068d068619784ad17c641040d08962810b197c322855b01090fd6728808112ea1fdc3a484ff0e52213c0f883f50b9128363a48d08810b197c6c9808502cd28263708f78940b1b84612816d0b91280e3d58d92866735f435d886b10de0ccc2c684a891cb21244724a01a00a34c41bc49ff920a05924fec8010eb23a0a4fcca611a6510a6119842906b910ae33289ad0cee08420cac42b032a11fa44ec5dd0bc622dc97290cd17c606840ec808711391516312854493eb08bc639489f83b60e5c1fc8443095e22dc44f45458a2a1d8c663854501fe188a229cc4315b511462288453001e229440388dc93e3322484d89ed809209b2331c55b0cc619124f4c3af1bd127961c985e30bba3f0460049e39aae322a4f0c32f25ad20ce2558833095d27763a19067204a2f120dac5fd036927666448c3b04d92746172895493974a74632423b80e208ea4c2c7a3130a210a4dfc1d101ea04e24cfc4df0ea638124bfc13f063f032418f88f88c1b0094010860c92d735840c948a191423c624b0c891001d059605681650289250e35e81c104b924f61f6834c9263196c5d2415382a60f6a492cc8900920a8247dc12f1ab5218660988608eb7112c89b8fc1101a1d6a475c0ab01a523a6183899e8f4b1e9442741f783ee0942473c45918c1238e0be88ba80cf0cbc3b280670e6905e630f85be826704cc0bc80be8d1b087449342dd91fe09c2149c5130bb61552148c29105ba0a4a0d1ce3f024a03bc0d1813880bb01746448b3680bb015c5998633166e26b4442804904da2aa4471805d080a1a3447048e3935a1f1c470c85b1655237e42d8aa884131de410448db8ec6200412b910887772bc40ed83a9166a2a3402b8b330ea22cdc1dd8ac300222c1402884df2266233c313813b0182183c3058679109217c42f9809520d5233e4d68b17040a23366bd810e87772bc40ed835107762c1402884df19e22c5c102860b018226f406b861687772bc40ed80370c623ccc58b82050cb2426c3178fc31112012443783bb0d9916b68e685dd0bc616b400748cb8b5e07f2464c9f3171d231644b91f70f411726138891904690e260e88bd9026504764e18e4881db07041c485c901da0472460c19f06e522ae0d78ef6914703fc815488fa4861ea2428c8510ac921861368eae90bf11649828c1e90ab20343d4485192560a8241bc4f5188d00e622f8038904f31244b18f0d001d208e7a38ab890432ce46738a72902f4044715481596da2d448b78b5a8fa7392c55a4147837e06e40a381fc8f8f273c31981fc8f4b0cdc55b8be915d11e7e65d8618854f0a9c039477f85ca09c23b0cb2d18fa2c1239dcaa70bea) (ReplayFast.packedGroup 6 0x2bc41e78adb08b200245c3849f162e2ca40978cdd19ce035c98e8a6e879f127c55483cf170e2c5c2279214883322645f643cf80122cd435f8af0877701f467b436784da410c27b41c587423512045c5e5114a236a004c00915e20d9c0e28b3107762cdc20c808b165a0f3c59589cf1912012458b89ad040a18cc51043cf962e20dc64b408b88462cc40048af107762cdc0e2853f01160d9c1e78cc31912368461d8adb00922cbc2298259250e116c595876f0f7e0c0a22dc057166610640048af107762cdc61d8c89009209b44d690090f8d0f3e1e78af088a702044938aa908462cc45468419004e0024578805716660eec59b89ad072a0824537885b1656273c18d8f8b0d61108e55483bb166e002457881c5162e2c144788ac31912022c2119103151a114c537839706e6035c102861688a7015c599875507762cdc0048af11662106401388f10e3a22140248c8911120d9c35b80431e1e13dc138825509ea24644bb8c471cfe1fcc59584711961108e582805716663cec4d68b2d0ec236043a484ff187621242fc80d70e5208940e38377072a2a3220cc49f16690eee0e28b1707762cc4452808b17da08143b043bb87762b0c02b8b3300122bc41c08b31114a36442f28fa704ae2a34596822f1aca05ac56d425f8846097a1ddcb31114a36441b38834838b071459843038da220fa12fc33707d2359471e83c7044a4a220e2c1c51551088647183e0838b022c6fa8699166e002444482211f5e1a5c0e2837906e60c1c1a18568838b022c6fa8699166e0024442888904423ebc1b38621142e2cbc3f28f231659039e91c824d10f1022e598808b0842015c59983bb1126117c22d8ac315b60cdc0738b050bca3e9c12b8a8d242e2cb2073c05716660d9c04583bb11261a6458b84191656116c56d845f15860cdc0048af107020c0c1758421135a149c3a78d65174e30d479d80e701ca097c0e28a8d0eca2cb43b08e0709fe16fc11885af0b62289a0e2c00915e2015c599838115b630d407280e7174e359435b89ad044e0b5c554890b10b22cd41f486c5038a11fa12fcf3b107e21143d585cd07320b5c17288d104e213ec30a85351092011412f870488330024578845f1586116c56d830d06063e0c5968d67151a1dc441f87ab0fa233dc59a43bb811600245788b3707760f3e4788ac287770024578845519862b6a1b3c8c3166e36444048b3086930e7430d4301865e2eba004c00915510bc62f2876f1079026e3d08089855e0aa404d800f0ad615d4044420b888a279a045cd910775002659888b708ee009c0048b371f222b0c0458a8d04162cb411786991b222c5c40483270f2e277c53784191b7e336a105c00909b62cda045c009166e022c26d8b2c81172cc445b8009166e016c582847710b62cac370808b00ae1804599408b966222dc0048869166d002659888b708ee114c56189e501160cbc00491cd108a1e5c3b2858f25b22cb421081d920a22e5459740dba46a2882045c47708a62b0c1a48a6f151a009c045846f0d6e26b442d8b2b079e2c141808b17040a05dc84d92351aaa036c1788a2111124b7c36640db935a082c101836701b61b945d443cf869229bc5468057166626b426f83cf2266182c92e8ecd018625644ad84c50422322c16787068117015c59986d51662015c599832f0c06022c51844539186114a2c7c32f074e12b2004c3a70011114e59888b708ee015c599846f135a1be43ad879713be29bc22983b9119e17342f28b05009e22745468eb70b1e1eac2d686d3138d163e435886d0b1e05d429b82cd0f59233e23b86f916621e5c4ef8453077229bc45b846f108a47343d5886b10da23840ba89ad119e0b3433b8536919f05d402b8b33135a2f143858b2d0b1e1d8c3b28537160a2a343d6c2c916f51e5e1f190cd10da178c3d591cc8eb71d6c46788e08eb72cc41938df48e271edc10846f99662015c5998603065e1b56546875111c1180e3a08b31116e015c59988450b4236348668b0513be1d54027889d15191806595807d1915136e45487970d3e2374409800e88ef216459a430188ee0c0459844778d2e3f02180c9e5110611dc596839300ae2ccc1b88be712263004112810100e2292c1808b2f0fca45bc470430180de34043e1915b239a15ac180800e88ef0e4c31285450a2a188c6fa875b253d10ae43389ad165204bc19943cf80ae2ccc1e78bf3089e2cda1e7c75507260dc45f3822501ae43b487781ff01821804649834e86930d2410280f90e4e30b41ddc42111122cda1a4c3bb160a0d2430384df11c10d261e7839310ce04bc0ed8473166e2cc445b8348879f015c599802707762c1426d8a8d0eaa01444d683e311b221b44378b290cf211cc6788b37162e426c317820b05e2288412a888519de1ed48e343bb88560eec64983ce885708146268fa0879f015c5998393151a0eec30480c1069e216c6d881ff1656490c65b886b165e1eac3d18d0116610eee4338659025e00cc598402780b22aa41bd805716660eec5618381070e0e145788a6f151a00440ed8b0516624b6442d90cd1656178c52a874f004e2cda1ddcaa911c2180c02c8aa900ae2ccc1dd838f151a2cc445b832f13ca3e4459b80270e821d0c422808b1659009e546832f00b222dc23b8adb15520dec4d680091f6621144218b050eca1eac89980271659)))) (q (q (ReplayFast.packedGroup 6 0x18c004801b02161274568899904b912760318009093a0e0456a8af515de129619b8a08893b0e8c031800906ff03145918a091699006e00d835987464314567837f15f9006e1ac801b158e110655d86e108810d6642685f5164a2b6457783e910de190c1e4401b80361b8442784e10e560cdc1ac8d2515ad114e1d189a48883213c0948c7d0e550f3e6dd8c2b15590d7e1d18b111ad22d32155c2ab06be45946c8435f855622945ce43438c0e009435442ab8ff61efc3d0855910ae09e60318009025e17bc322417d914a43f2082c063014a05f408280a500c605ac1af812f04f2442c07c82aa84f311640318279079e18a41cb83430326217a1afc3a3014a2172185c0630012064c2a9410588b20de40828467049a3e3c09e830b02d615d2185c0a500c605f68e48b6719e621aa082c45906f2018c08281fb07c206a40be410587460c2c0528d5708b20dcc1bc82251f1e09445178105072a47240d484530fc615ac8f083e3156a2ab47c4916f052e1e4c5a9430b8746029422c837306f20c1c1ec834310b90aae48985b915fe29f46738b4284f33e3c15584a4820b11640528373072a28bc1bc823d061609e413f816b200a064c220810501dd0c2e7ce8dc523c9088603e835e820b16f442040a584423e2422c810506f20c1c0fc8dad1b8a0294031888319fa05ac1858d4304fe1c6c26881930d5e181a110c5f904420292185c2511002311c3ac85c7200a425a110c16b07c6018c628410588b2018c082822107b104161d1810508b2018c155809306160c1c17f8d150c5216fc1ed849d0c0205ac88580ff10b6188407c8df3076e15fc3b884cf09ce1c54987460188b216fc1ed85f987c6029403190808b7f018c22c81050556024c0528009250222ec037857f0b7e442c31084cf1a86134479e45bf80c604f40528009110605ac34c86af19e6191a155cf8f056a01b445d410588b2018c2df82ab020916fe8b9817c8b630e8c5b2410580c611641e7862901ae06b40c98105072e018c0048e4f154d15d60318009025e3dba2b5c45906f23364653417d87b205f41f0455b8e36216c464409b81361e8a280c0cb017d114e1d18501112d00ae1d18501005505ee55b9011183e3e24229817b055e1e3c128839710bd154e7278b2487eb0e3453f41f394fa2bfc031800903e635dc5a141f38746018c004888316d60d4453e86b7114a2f2c87e8b5916c20fd42f2869f0aa63e9c40381f28aa708b456843f5964a17d43748b131f5a1d24506816d1dda0fd229fc6070c12031c2f444f7889e11e6450847906e20c3c0c94479906a064a1b0c0630011004e89d801281bb0cdc06e836083f307e44a244778062084a215caef1a2e29a2207c65b15e50f3e0fd82211b59067e0cf81de86bf364c555426398762492102cffd16d901662b0855b0e31015e108905a804f418c1094009955210ac57880091652009c53781c100ae2ccc1c68059135a3224102842f10b22cd460a8d23044f09b46be8f2503f90816444805883cf307433940278012216c5958859166a04bc013886e80b32aa402c88e083cb1c9c355803880b32aa442c8009165210ac578805914de06560978ce6828f21247df405980b20794554886d08ed0166554814700120164424884b1f7a216409741478f6e11da02ccb3703ca0024594842b15e201641318205081e17c42f685f3109a042c55489ad032a11fc83381b9028e084c1e488ff15b603ac1af8ac308b21c9a0cac10b00ae2ccc2158af1135a10843938ac3032a0f3c10988ff05ca03ac1b08231044e079c5968a8d20d613da207c009165210ac7128af084c701640048b2908562bc40f2810b15522cdc4d68e59109e098c561903d06720f3c71282f2879f1ee423b42f3842617a447b8a2484c700245948057166639642158af1135a0f3c1cb8b2d04c62c5c2c58727044a108401c916f08fe11f483385ab037206fc179870e84c70f3c59680091652015c5998e5908562bc44d68bd1081e098c2108ce306e5098e23e90671fb207f4136826305e645ba207c1b922fe11fa02cc0091552016423b4219837e1af20f2caa9004e11da02ec511001d009e085800908562bc44d68d4307de0fc443587b7042623dc013860713aa183a013caa902160024594842b15e221ac0138a8d075a0fbc4d683f10f6e084c47b81fd1662219c26884df09b22c1435e804b0ef206c402e81e50002032410c862b081e14342a9405d90d61edc1eb8fc30c5a1822013c42b15e20fbc4d683f10f6e084c46a80571666009c0048b290ea209bc101805c84df3b2c35e804708f209ba29ac32f0eca379a27bc941160912f61228ce51f823612215c42b1551116e45783ff0892225c6e381a91741036606c84bc887b10f460c43f385a224e46a483f288572cc42158535165a216459a802709ee2b0c22d8b2f135a1c8c3fd88a708e22b6c44b8b17066e10840178f6b0b5616fa29ac45b165e2cc43fc842b2622229c4af90db147d13ee097886a89ef13dc1e7842b966e216459a846f001210aa27bc35108b611bc27b8c99166d13de42c8b35165a00245948c3b00ae2ccc4d6891315b63d3c7ef842311c102ae0558312893f1ed47a44471914e20b40c9445b8f0a216459a800910b604bc2dc44539f120abc0c94423a5be1ac20bec17d00290f3e1e78adb084618f459844239552) (q (ReplayFast.packedGroup 6 0x7f41f7886e80370e8c5a08b6b0cde004c10289c5164608645fa91470036002480e83ef025e01bc2c0857103fa05745ab8c3b027b32244f6412f87462ad45f9928a803717b43378013040a1e146448497074619bc009820517ea451c4448421110a1f8c8cf85ed031e2d343df886f0136302a009c7fb00360bb4009813d025d0aae0128cd513510a9602b8d3a825f018c0048883025e1abc2e941f383e62c9212fc25f156d07ce03180090bea07cc53e8cdb15a109e62b2864a82f71edc6c941298a0604a463a413d82f60bb400d86ab0d5a003c5cb813d0ae9097e32f8aaa832b08c46d18d730b6e1fd20bdc2ab00360bb40be819504be09e40bd825908de018c00482a505d61d0c5ff837f05c60bbc3dc8add0a462b1433483e9066e0e04493847d08520c6a1bfc01b05560bb40be846f032a097c0bd806300120a9417586e115d23fe456842ef80360aac176817d08de065413c806300120a94175874317fe197c4a142eb96762d6432f92d2854b2d3c56f8dfb17e905ee2378063001204bc0bd8b43169e17bc5d28b1303c6432435e42798746018c00d82ed16d6390c0be893f07460bb400d8b6b00c6390c4b58c9305dd097e3fd819304f22e640be82ed00360a9412f8b4317ea2b7212fc27900c600243fd82ab00360bb40be81950326097c15282eb0e4e0d5e6738a7d17ea299a175cab717ea2a82152c01b05da018c097425f87460bac2379227054a390c32f8b7715ba097c56242a5854a2fd4435899d15ba2b7c5708a8515761ee41178d7322de16dc1d542a587462b9c1528a9884f3064c00991ce839b272c39a4195802605342ac82ed003609e20c1c0630012482c5ed8aaa82f704bc5fa8190802705f4237801b00c61f140bd8183002620ac0e68f7b14962ef20c1c17b172a05843d582ed003605f423782ab00c600240ca837f03060d5c23182e315d22d3c5928b5914fa07cc2fa87430dc242546738a9b178a213c32e833f094b386c04a446387462dac7218ce714f5060e1d1806300120aac00d82ed02fa1eac0bd8195172a118c1bf82e302c22ba45a18b4f164a2d6484a85f50e861b845e2884f03fe0cfc7278e1b09da162455b80d7012a0e5c0688a9b1b5e060c1a7437f85c62ba459285f5053106560bd87ab05da006c0be82ab06fe0652231c2e316d50dfe031800906fe0b8c57485ef05310dfe1bf8441874621721bfce0d11261c9a0cac17b0f560bb400d817d00c600241ab837f032a29f21bfc0630012006c0be87ab02f60b8a1abcb4305c733dc6c98adc82f71eac176801b00c613ec0bd896b0f860bb455b901105dd05ee1bf801b172a05843d582ed02fa0aac031800905c605ec27d89c916862d3c5928ad116b242542fa83810dc21d0c3cf8bc5109e140c0f5833b05ae393c2c4835713ba07f20bdc2e300361eac17680630012110427d82ed02fa11bc00d87ab06fe1fec473910b08c63454418882b0f8a1f0c5ca82ab169e2d6484a8fad09a205ec2a8804b03e511062208d931b7a2c62231c4591ac6171c1bc8373001e09441d08dcd1b2e07ca171c7fb00c6006c88582e30e6a13d43d582ed001213ec220cdbd16490b8e3fd87651056345451d8897035e170c5df82e286ff0e8c3d582ed0036018c0048b411b262daa177c193112636da0bec17d05db1f0444c801b0ff61f5c462417d85da0bbc1558af502fa018c57f851d10d6018c00483b915fe14744d087b70f7221bc184ca330a6d0bbe391817c85db05f400d872315e505f6155801b0ff6018c004817d05de11c40eb82ed16762b1458c8b39094a2b72176c17d0556018c00482ed133a2ba456f8d931afa2f6c3db84a885332d645688299169d0bb644184710d5e006c031812f03ae1fec17782ab00c60024323813d05da2d645688b4f0dc21e92176c64711ca2f6c1e0884e83af11c4453801b0ff6257c86d80ee82fb0aac00d806315e62bd457f8ad50a3a436433a8607203a182402a8fc309b20fac316412982da1fd200dc7fb114a04a400d88968253231c452816b08c5006e0b5801b118e05f43fd82ed02522bdc1d180630012006c3fd8699118e05f41768129163a17d45708ac9066e2d5c1558b4716b226e421083e9070221b436287b90f6e213c37286e70bad04a603181af1b22021c1848a5325fe133466f401b87461a640be82ab00c6002434e87c906fe1fec155817d114a231c210869d0f92118c00d85e502521d043a18845169e2b7c5638af5062a0e0471e41298ff60aac0be88a5118e108434e87c908c6006c2f2869900c60024094899d15d22b6455d8ad515be17d41c086e10d8a213c19c833b03ae21ac3e587ab0f6e07f441e82d70ef2140c5428cbb13e9075e34e87c9118e04a4452846315d2018c332800882532294463869d0f92118c34c806303ae2c945fe812883af0aac0be88a5118e108434e87c908c6006c03180090bea110432c84e103ae199464d41d78bca229431886df03ae36445ca889489c3018c00485f5055605f44638af505322af2220c441066e13846158af489c30cdc5fa8c2b169d1106568863510dd05e63bc804b0c62415a00dc699003504a65928bf515dd006e1d180630012220c00d837f0882474c0bc86af025105e638e884b0e3e1b844da8bd302f104a6270849d02522b5a270c72b109d127627f879e88832b1c7f984408037) (ReplayFast.packedGroup 6 0xd845578085154626541438aa702fa2a7c6dd8d6517aa187c0da417d913205f2143caaf1a5a0d82110c36108c62abc0528aad0e8639845598287156e041454f8221154e17d424e428786c2220c44c816b12d62aac3578930836702142318063028302145518aa106c205045588995036617bc0428aa315420f9c1f280a5155a0d845588aaf132a2f5433a833f050d06ce212814107960f2423e847f057e0a6c426833f03660a1e02c864c84bf2ac41438ab6814b029442b825e863f1ba43f384fc84bf021455b920b1f920d82052caaf1566004c55880851546118c4ca836110ae2adc1d080a5063e2a7c3da816b1556097c43783f10b9e1e0c4268469046234141ae47839c762f5419d80590d151bbe33285ef15560a8c81e8e3b0c0e18cc327431f86c22adc4358665156d096e435816b04bd03960728312810b1e6c559825b153e2a9c3c18aab06c2393c0728d170bea26540098ab1010a38ec55b845b154236ec32d8ccd1e5a1bbc18f479b88e22aca042caab132a0214553425b8f062acc555836108e22a9c76c865b199a0e7412d8a628f072acc354878284af095c6c847978f1a00fc321478395661e0c0b58dba8f070d840098ab10d322a9c2fa8bd509b62aba042c5f501091e060438a1c83db1d8c0f64761849607b2110c361002625ac4528220861b162c186872682db49246c040018e5205b42e4800101a51d7e157856884531d1c11441278f0a049a35ac393211d1a2e426864483431d940d044098bde102204dc0a7013507261cb81c888b711c422d46418c821ad232bc6410d1500563208014802f190400b457b8c8215ea004c657001105560aa800882b3056400445738ae60022342c6850011194e32980088cab1954004414b82960022328c651001105460a8800882af055c004456d8ada0022341c68300111a9635280088d2b1a5400446918d220022347c68f00111a0634080088cff19fc004467d8cfa00222bbc57700111a8635080088af315e400445718ae200223aec0190a3633aa327c0210c9d1d6e33291be8e7b167c5e44229800a08a2093c6f3024d06861d381a08e77199462e472b90ce48ba2a7c54b0a9d1c8e32088fa8e2b0fac49e470f889e3c6208dc7630235062e1ce8d7081f7062c07d46638bde198a133c743178903ce1cb879a80f303cc03c40df84ce037a104c397041117a635490f4882322c420840bd8ed602f22efc0250bd1008e01185de8897112c7c9445b82d6116a37cc89913f90d267e0834885271d8c149435b8ed60d6a372c76b23fd1b56453805a8da70e4c8ec46d19006265a0c2c061030916ee2dd91c28d7f1d7484c401d91620072356c5970ebd1aa64538f908d471dcc8a84617874e43c206ac75d01a90ac62a2873c81130ac404445479a4e16c224ac4950409123644c8fca81fb004c07e42d385a6175a235c9b3228d106e861857e86ef3a642a843359c5a0812148c9eb1811068e4b184d682fb25a40c9406582fa0412031ce4d0c960dec551838d14c601945538335091a018c552804b03461dac5f5829124e225f2031c065154e0cd403140659c9a192c551838d14c60dbc84840638c960dec1bb8aaf0c223934325837b00c6019430b40639c9a192c1bd873b00c62ae4235888886ef18446c080d706ee31f4210841b0e750cd6726864b044a09145578335154a1d2427f8546866b39343258245066a2a8a246c64b071a298c07a837b22520ddc325845710450cd61c68a630347068c55940b58e9213fc7a880b50fde1fc416e41a38c9639343bc932300962abc1bd848d0d460cd41bd864b1c9a123455786a300961de40f181a28d47393402587790c6218ac5558aa70d462ae403191a100111a8e751862b154e18c4555864b1c9a1de4991837b1e8e215c556847b0012337406b87c11f6a003c34fc45706e512365518ab70742004c55c848d0c621a7a246c3a100262ae45518ab7091a1a7e86b8aaa891b192c72687792646012c1bd8335937e37842e38f06852309142468291066a361a339c01315650e86551838d14c6393432583a10ce60a7e6fa8241053d0e865588ab7155e192c1d08105030519ce339873b154e2abc551838d14c6393432586a31efe2acc34f8e668d472a9c5518aaf1c9a192c1c68a63110a2ae45588a0d154a2acc34fc77926463642339cab1155e018c1d0cda115710a7e07c83a106e907be0f7829e8a03421c280466986e20e4c1cd823887470e8c77c464b87462dd2321c3a30fa518fe1d186a28c770e8c40a40c58746031231cc3a31e5d03f61d180fc8ba30e8c2e8457d874615f231bc3a319fd18a61d18fdc8c430e8c9134603874644f2300c3a30c6d0ed61d183b4876f0e8c1db45f987462a622ebc3a31681174e1d18afc8b7f0e8c31c457f87462d7a1d8c3a307610ece1d183b28aeb0e8c567456b874622e22acc3a3117915461d18b6a8a470e8c45f451d87462c4227dc3a3164513861d1863a899b0e8c31f446387462ad2214c3a314f50dfe1d18b5686370e8c5a642ef87461e0a176c3a30f010b8e1d18b70851f134484a420d851e0ebc027418f841a4952097ca4f08962f9c11c401b8746006c5a0812f16d504f60808c44825f0e8c3378013040a11bc5fa914711e2222456784211d8204f40978581203a0f8c55a909f0e4e216c004817b20fd04be1d18219138a))) (q (q (ReplayFast.packedGroup 6 0x4c5c57d411f847a047a3c9c53b11111e36125811e8f0715f4381475d91121fac17e862f0d991be60da857f0a3a267c18d46e78b862efa00cc019199e2efc037857a8ac70a8c5a1449383b2124c6ac428d8f2a1e4c3f5856285170a2c1468779009d1b1e417882b09590f2e1fc83ca8d5709ec3d0455180ee1542351c5790f41194e752851f1ce6284213bc277007d02f605e84628b9f073c2e746518b8a0aa44a9820b0ca61b1a1e5c64b00d2203410583ca8c9701a405387a10aee15e42b8820b001e42dc0a9464392c61cd2292c80d0a450d4e3ae87a0817b2acc05e864b0ca2190c37383e3065e1aac3b28353184e0dbc69f43539006374442040bd95662abc37383e30d561944321864b06f60cbc1a987410e921d0c5528aad009602f43518525226221040ea85e100e50d4e54f80a515722abc37c8ab11efe0d4c8dd46f98c862a7c0528ab90dce0f8c1bd86510c960cbc7ca8aab021611bc3c287830df22adc61d8d7b087a1e1e12a896d04da19bc64682d107e61eec7a7834118391e0e3218a9f014a2ae437383e306f61944325832f1f2a2aac4ca846f0df22adc804866f191a350461d8d7b0f7209b40fe83ed07e50d4e1a988868ee71e84968875d8ae201ca04dc1571a02026a373c6e715651cb6458867f11011c2e84d8d7b05411b9e32186510c960dec19786e71f2a2aac37c901d156d1be61b78ff48dcf2a7c0528ab90c961b9c55b83ff11691b9e373901d15551bbe4428cd70d751b9e325836f0f2d1aae32886430c960dec3d58ab3065e172455b86ab1556365c7ca46ab8c86192c3288ab30b9214bc55b46738e061c2c37382cd0045172619789f7115e1722328c78d08c5191e4e88ffa8b9f03dc3158df08b9b012c3b986311c7d172620989e88a4715dc3d044fd8cbe0d1a13bc8b71386104c1ff89f70bc621dc44a8a36817b09dc3bc832f061e149440180bc89730544004449d84160f6a005d29f00150b7e2f28843107a0b7c3bc8330834b06941bc4469801e258c791445f812617744018843107a0b7c3b2833088b3394c2c1406d80e201b432b44258afa181a1f2c51b099d0f863ac882687b319f434080728017002c00743d183a6258a180c8b706010f2e14d800e877b179469443a18ee222dc19781d3185e276a1b8cceb25460404369431f801e4bcc970831e84bf097c3ae420d909e1e1c442408d865e0834046435d8c52221a1abc53320a1023e342808e863f05641f041b5836a428a0fcc44307b242cc63b84ad1b5a4bba047c68300e5005600b8015019901e604781f900f10c663f5888485eb0ffc143865107b50b5e457832f104a2072160c2a112561b8c5db8ca3000a130452f872d0e8e172215fc0f9247208b2156ca5708aa09341db8370853b12fc443429b82ae0f6a143c8af2439097e11688051e19096e88190fb0eca09144fd8101077a4bcc89080fe845b1a94350800e844319c46854219a38a00220dac6f3036701dc6ca4193974a14720a2c07d028a2164592414580fa051442c8b4e828b01f46ab836110b22d0c32d836100fa04145748b610f621ebc4e485f519aa13640a241838a06325a0a2c84f1ede0cf42654141827e050405281450325053606185de828b216422f90f3011e024c3d591c91022383468886990a463fc45114141814a004c03e817d08e22bfc009810506c21aac01c87270d322d0c32d8356827f029442c813f014a05140a68bed0281053601c8813045a216c3d58361239201f45a786d10e462c4a0a2cb87014a04fc08283610282229c452885b00fa2d3c5b08ae9164a272498f8b430f621ebc2fa8145109e3cb433a810b067e0bca0a2cb4315fe35dc53e414190b6472209fc7ab014a0d84009880b0f460504126845f19f63c8c15782ad24420f44885889b09ea0c6409f90ac82831eac0a6880b002636440a28d1508b2026c5fc8140828b053400991fb10b205062918c2d032625e209fd1f11f9102965598057810a2aac45280a500ad00ae7f0802a810b02143d5836100ae364c55b8ab3113202961b78bec810b04fc1b080851546265435d86bd0b9a0704052825d156d029602b8ab306c219cc05288990df22fb477588951ef2064c553413f8cb60d82052cab3109a02145518057132a0d840098ab10546196c0579115014a339c32286471c4a1aec06485610b9a23cc37c890305ae2ab433a8144814b0d840428aa30d6e004c558884b156e364c0c187b30f6a04143778a9e80af19cc0528aad010a0d845598057156e097c03e825a80af0d842f7814108c62abc0528aad0e862acc44c8ab11cc226545ea80570fc61f9c3f482a104e204fc702870503d606cc5508d150df62a7a0d9c99506c20ee419f8dbb05ca05f425c8dbd154d04fe1b089950f5e1ec43c4821103662a8409f864c836726541088085154605ac55583d30431015e2318aaf014a2ab43a18ab106c22f540a0808515462acc44c81b31cc226548b78c2903e206d43d787b104422a844b5816b154e2aac71290c10a0a015a110c463155e02945568743132a0d841dc833f1b7612340be8aab154e3cb463a8718836b07c47028705197a1e4c25c82f505820a8448e8313067e0a720a0c1b506c202145518ab3028205ac88a8aaa836b118c0428062836702142318063010a0294556822104be06cc2318aaf15621d0c18f8ab31542) (ReplayFast.packedGroup 6 0x20164028837240d212e5638c4315bd20de40f8aad0bde2aac4988aa4903f295c1164805a40e295c6fa47f7814e0ffc3e6c20b096114b61cd852d009e319a3d7c0a7115e1fe43e0886282770ea40ea80d102750a163b585150d4a0a123c4cfc1001502ae84d80ab06c918ae31587319f82186a315d2430b8a1ebc16d45cf814e110c7f5405d81f218ac2e78a4f00b918ae3158b7c8293029c1ff81488ddb17bc32d90028d0b17b446642a99dda1b3213ccac514e2345c58c4149855205246c1822d1b9a371c13c8df906a51a0e56f8c8b15ad1946621815a84f3029c1ff84b90aee09e20a4c2a9014e21d43e68825029212e42bb800e8553029c34286830f9a01cc1548650877f0efc38146c1a3aa2a02331c0a71162082c8638feb0d12198a336c7ab1479198e0a487f68b6f2c844428889192e337417e85b703361fca324c39b048a447c2258d631485187e496884b067e477c18984d9100a335230ec5ed154d043e6bd810e8293029c1ff844711020f6c0a487cc821f043c553460390963ac438145978c7e34da24bc5970af511fe30f86ed109d029e05388590149103e6dd8bc280731a746c8803921e509e66e680ee82cb17bc30384d90c122f3c403884f066e00c4483895502ca09e2131c2210299029e42c80a71571039e32d8496814f039c053847f10b21e145558263081e125a131c7851986098a24bc5ef228a125c21a86070c8a012461d84bb10a1098e32d85ef228a098a075c90101d5098e13184968b53411c23d925288ff21948ae920701ce21541f382ac874b09b447982910e861b841d281fd23be4aec4ea43e78f82026c1f386830fd10f9e50990b507b60f7c22b82a9001e01cc2bb8685097106fe0df83e708fd1676011859d04cd161660383da845308a4101906a806321346068030886b19b421a42638cb6098c6448905024317bc090456f9b422bda2b6c7e3106d039e42b80e689af10bc828447d8f6232943824433861a08b220fc5f30be207f404a894907ae2f1c11442e98f6232945e2427f8dc61ec426b40e781ce4572090c60902ca3dba073c0e7014e01240908af315f22bd4207866300a61aec8a288608243039c05388851912330c13f8b391692196c2f787eb0242182213fc0e7014e09fc23d8b3c84ff221420f87eb12b2198c13f865b00a648aa073c0e710fd0436644884f10c202cc36081c101a503a602485ed0c5e337464b884f1cb20a84366833f067a02ac069843310c2043436040e790ca24ec23e80e911121084073822c81d31c740748b1f110a0124644909b0fe503a69038889110a012464484210fc61fac129890110b20ba4371835102162a9c66e8fb7016603a2174caa719ba325c06b84f506e60ba41db44d7840e1c1216fcca1158d09fe05392b6846b38ac11641219ede27fc49240a780ee457442c8aa3240e215409084d7055a216455188690bde0ee442b88590f0a322440f8c3b1fee0a8449580a7053e2ab47308aa7100e213c0a7ce4f111202cc30e40a790d2216442b881f0f822eb4456814f0842431c3448881216a178c05388c31309029e7fb8c89187609c448c85ef04b210841a88aad1cc2213c11a916f0fc6029c16f8a0b0ade477407f827e89af481c090885910be3d1a265c45903f905ce7178743195617bc37184cb0e0e182c30381730dc6025402c8f84899713642ef84cb0cce3dba090d15d10ae04821e1c7e5109e19d4446843908760f0a260cb1b0e862c72090c12110b23dfc442445f8e86297a203caa7155e3dfc9474121a40e048442a43c5887610e43a886e30bde39bc19e833f078a19347b7858507861e242b08667012a1c1216ec4df1d99048642c8aa302420ab66618190848f135c11dc69512c5048642c8aa310b22224210812104760ab46fa423b8d2e1922090c85902422224217843108420d445538eeb1f6e337444280b321361f8c16e84c084470dec3e98e4d17d603d40d1412190b222b433f869512c6135c4138881080e42d422f82230bc608ec123846902421cc48eb86030ada16a2413c69513ee21f40a88e2b104d225e0628fb6829f1f0445688870fc64b44344814e912717bc50f48798fc60bc478e43258ec60c92434c7c1115a19fc3f490e290cf2afc6968ac090bf1fe43e088ad00d24b443448881216a178c5058765130921763578ad316c626ac575485590b22ae423ec8590911053e44083e3216a11f42f1814e90930e04569429f8fa60a7c7264835906a203c6fa48358a2a3a1a417c483186e11fa416c76b1e11164e2c8859319a920ae2b885a8846b07c411a48278d22003a40ac4d90efd204e20f81fc815717b479d8cdd1d9e19d405548118bda043a406ca13001d202634a800e900f17bc7544805a4ba19ea1a9c7cd06a51fee2c181fc8feb199c685440b881602ec7c64661837e198435e44c19b7a393c27a80d701d20ba41b9810b076d05a600184c102d11fce0408e648cbb197495d47c98f922bca2b7c56f0f411fa62b8809b00111f5e5528aa71a5a2aba3e9caa3071a298a3e8c33f06251f265a2842715b91f1e0f580228abf11fc444912514fd0f0e19f83c3176e15842af877e885710ac55e47b3960229fc3d98ad28f772c543a78b508f672bac5d38b268f5f170442a47ad8e862d423d2cb4515e63b7c61e8ac48f3f0e2c6618a848f372c041c58a9c8f2f)) (q (ReplayFast.packedGroup 6 0x1d943d5807d0ff20fda1f2c153001d0f5645b92c11be90f3e444804912e904760ec811c846f084429b8917066e10dc4e98fcd073208da1e2c2970ad10ebe3fc837d8bca1d8c1be439b864e003a1b7c5e50ec620f21a9c5ef08fd0c7600e8b6685f30f5488e42f5803a2dbc6bd89c910222c92158c01d15d200a456842ab991a2a3a143c8b703b63bbc6fa4277865e0e6c14582411be909a6768868e84a3297c65c905105f2105210fc4151409054633282ab04b9026e0a88b950135077e31285e50dbe275c6fa4099916e0cbc1cd840f051634041208099239906963839095059e1f1a0d1c62f144106764ca825c82fb007422041498af20f9208ec3fd0f9902b63fc87631b1a029e19380a58d22202203bc8b7065e0e6c20781a280cf0cbc3b28c68803b215c42c9207003a029403380a70f8222c4365836f00ee1a1c344832d0dba12c203bc0a71162220408e84990bc6340a00ec463003a2a0405280ad155a2ac4371875100ce01dc0c880a7132a1b2c13f8cab02921eac4fb8e050e0a058426c82030ff5052633f80a70e5a047424c85e311864732056c0ad014b029455c40ad815a2ab2087c20b001e038e0e984ae815b02b40538067116205240ed80e307fe271c4ca85ef1bea043a071c0ad01c62ac20a4c351014e019c00e83b30d95038e0718aa0815b00745408ab100ce02b45568aa1132a03761e28888815b2ac455680a7116202b44418885014e0ffc7bf82b10a7a373432040ad814e0ffc55285ef133e137c3368606811f0cdc1178db3174643e406e87e709c60c74189820304d1019e42c8857011e0d8455c8067015a2ab44ca8a9f0d0a2a9a056c01d011e0d8490380a70472064405686a1041502b605383ff05ea0f6c0a889f6811f029455c808f1555028e6fe8606811f007411c80e7132a029c2378089910a1fac02488890cb617bc15189751ede19148a28e3b015a15843bf406790b2029c903808f02fa022405183ff00ce2ae43768aaa8113023c903801d014e1f0405183ff0886262c2e782871b3a0224157817f1f52057468082512245028e903808f02fa0074459408f814e481c457808f01460ffc221898b0b9e1b5c1ce855d1b360de44e384b103f60cb415a40a38146023c1a880a515720074053846f04722b8c56c85f50eba2212051c08f240e00741b080671165023e0539207003a004c3e0808f01460ffc221898b0b9e0a1c6ce808902fe3ea40ae8d011fe20692051cab9003a4afc00e80a708de08e40a48ad8811f481c009801d07ce22ca03ac53d0ec6145435292a280cf029c45783ff0886262c36b815102ae0e744fb81df050e12c4196808e803b215c0518859154e01d490380a700ce00740ce85f5043e2ae422d84db1b7641e210fc0a7118e2ae20cec01d06c22ae203ad20700ce0074246915c80cf028c42c8aa7240e00740ce806700ea17d405388af0146087c22d8dbb20f2106429a8dec843f007455c419d803a028c90380a7065e0e6c8ae80a7115e113c6dc870e80eb21640098ab880cf00741b0915c803b481c05180a700ce007442c807500ee1f5c053832f115e1d9452b8de7033901de05383ff104e1cb203ac85901462a9c13b85f500ee481c033888300ea087c6dd884f06a61b8c8b443539596336c53b427780ee481c03a8067014e0cbc45788591b7623d43b28a571bce202210fc0a7115e09da0a4c65b11124514024812112ea24143854067a40e01d442c814900ee029c19788af0146087c4128353163a0674401853d00cd067605383ff0fee082c0ce800e86a7481c42c8149155e1d9482c421f8322187410f8dbb109e1b8c16bcc431595087e6218ac682930ebc03b871d1aae028c03a8883240e21640a4821f0e821de4203421f814e0ffc19788af05ae27dc43d84b902a2316c24e41499b760644290884e80ef481c42c87af155e01d4053920710b21ebc3e080770146052400e846517fe0d4c433821f0cc60a1c2ee87fd1f2d087e2f780bd1b76064442789d30e3e08cc10f4353814e1f0433f872d0fb21a542098d0106a5052642c87850ffe028c42c861d029201d442c83ce8a43310c93e4075a40e01d442c8ea3014e216488c8aae80eb481c053839b065e22bc03a8d01089a230425940758a421f04053832f115e210c03a8f271f5109de13b89e088233e8c21441038f060c6a051c85910ae481c2bd8ab9014621fc08192070af617242088805168a2d4441bc05316292016903810308221e143ff44118b9210423ffc0e71555180e225822c8b93029c1978779115e30c44e187c100ea3a746804411845a1f0405387ff244a3c9c80c43af955611ec5564103a40e040c05381db0b920ebc31384111ee20472081d2070af6040c55c457b88e2029a081c57b0146481c08186028daf029c1ff81f88c07029c1cd801d00ee11946ab8aad014e00741978ab1154a2abc5e38cb903fe0894145457b8146481c053801d020601dc2328d570d1e17bc2bd884f0f56180c556457b814e17bc4278aad1b760a1c32c8eb10c0d040e90380a7003a028c197852102061a3a290c0a70f820cbc457839b0896103c680800f0bba479a207c1d3089a12ca081c0a70f8239842078d0123ce1e842f185dd0af6148408e81030dae188a207c0910cc6103a051d2070eca029c19788af100a145461889c31d3a258c42290230145) (ReplayFast.packedGroup 6 0xde55c8037016226543448aaf154619942f7886f10d60fbc7fb849d0b0e191201bcab905f202c412f817d0d122abc01b8aa71a5a2a940a9811c806f097c34d868902fa097c01b8aa5132a11bc1dc821b14c617bc7e48ed11eaa4674254421b916e189c0ed836b064e271c3b383e3201a3dc201bc69b006d054e12f844702fa0e840e9876f116e3f2476883e30f5612c4178832d1fc636740a9821b09ce1c6a08ec76f0736149c45b8ed10f5621e444240378ede22dc18f847f023a013401b84d3216e1264827411d863e18943b785e5116e15542fb85110cae003c193811c89a722dc0ed89c71be911fe18f88b706020cbc7d986570b96047217ccab905f202c412f89950d122abc55084350d362a9a21ac6651aaa222461d871510dd0be6344843505f21964058817d0de6265455c8aaf15422a94435886f1b420fac1f68f550d9d10d655c868904be0be432c8aaf1d1605f43b7839b1d45109e5708ad91a5a2b5a190c4e919ed0be617c80b102fa1bcc4ca8ab90d122abc5508aa51eaa3b447e483eb07da368436742f982fa1bcc190842715721a2417c8aa0884f097c0be876f07364ad2190c25f02fa02c418f8e970d110c7e31288b71e6607646fa87d5064e0ef2058c17d0162097c2138695086a1d644b1831f0d020f643ea86910642003a18fc31f0d2211fa247c243243d0c7e2f2848f009a035418f448f8d22309a21ac6950eb2258c21a8691001e11fc34083d90faa0c86190883f0db6210223fc9630eb2003c347847f0eb21f541828302886b179431886bf063f14f43ac8781063d109e55c80b104be05f4379868915421a3c21a82f99546482c2138aa70d1226546aa886d0d8a0be483386ce886b2a840be820115620be6344849f154e265430e8d55213648d43178a21069a3aaa100c8b70eb2123c10040b1957202c412f817d132a1a245578435154e187491a862f05f22a8c7fb8a2107de21b43da90671562203481a42f9955e0be475141798bca05e217cc7bf0d22082c17c83cd8d2a3402058cab90162118a162c8b70ee20cbc207839a8163097c21a864b0d121adc4ca8aaf15422a9c30e8aa5246a3e646aa84ff187618bc692874904a60a8412a81a31d0a24244ae83eb016217544368531058a134c3e883cc8c9710d412f864b0d12482c4ca8aaf15462a84553861d084e1b144368f9920ce068a325c64b0d11145e3b785168c9705f43b78995155e2a84553861d246a18bc7cc8a21093e2ac428bc695073513a683390510d9d10d6347825e87ff1d2c3a48a8887371efc1cd425f84be2aaa1f2c41715dd0bfe3fc82fe84bf2ae412f868921ae2a8a12fcaab04be1a22072ce3b01c9097e237825f003e2ae212fc17d07ca0ffc21a875904be2ae4237882684bf312412f820b0d4a0c7a24bc7590ff208043df864b0f4227cc94e871b16fe125a21ac3ff1165007e32f84fd003e0cca1ffc3e5157205f4197875907fd0f9655c8aab10220f94344410d9876194c3ec808311e2325c6778885086a1c8408643fd942608b21f2c17d0de619bc6468bef228a21bc76082d1155e2a8c3198ff70d4e09b436788f30b223074303860f0382275217cc09b23a21e8c3d087730d460abc2bb83fd07c901b603682f9215642dc2b9851709d2133a1ffcc8d0cde0ffa17cc4431fa60be2408c811155520a63448827882e2a9a412d0f7082e2b62408c46f132a1a24337833282cf059c6c943cf8cbe0f3a2b7c56f15f1203634a809b0d2220322d6c0930ffa16b2404c69508d1201625f8ddd04d901b6517844b2481007600e806c8ac700742b14657803a195a032c01d00c9006e00e801a83e700740f942eb803a0baa1b4c01d06d10a6600e8298861700741854105803a04122a9c01d0aa51c8e00e87228fff007493c47fb803a3eb23fbc01d25e1049e00e812681e3007407847eb803a424a3f3c01d21911f7e00e88288fb70074874427d803a09f2204c01d081109ce00e82728fb300749094635803a18d23ebc01d1b691f3600e892e8917007424542e7803a0b9a3e0c01d263d1d1600e87448f5f00744dd4783803a462a3bfc01d235d13b600e84ec8ebb007494c472f803a49fa396c01d2391188600e86208e3f00748d24713803a48ca387c01d18c51c2e00e920c86ef00741bb4083803a020a377c01d1f391b7e00e8a068dbb00744e446d7803a2d822b5c01d0ad5156600e85588d970074568468d803a2bfa344c01d156d1a1e00e8a7c8d0b00745ac467f803a2d0a336c01d16dd198e00e8b128ca70074592441d803a1072320c01d0fbd18ee00e8b4e8b9f00743ed45c9803a2a6a2bdc7b90e25158600985b884673704119863a846b026c11a4431803a48da040c743014240243708c71010240bc21886c50a6b1a3441740818e8630ec05085b501020fc449392e310dd148627184d587da1352271d2df09b730ec80484b9869a2222147c5e5073e01ec3d5828e873722dc680883d107e17741cd449d93b2264c0fe42a98552222220ac84d067e18bc20a8255054236f44ab89830625117632f85b8805700743b5804108ba00aa246c5250e5d11fe0e684b888b710bc75544418f5601f43fc87a30f420bfc3b18f271d76261217fc7a31bae20fc17f8330883315e43d444138f56194c03e44079b26197c1ffc7ab0ddd0fde2fa8885180618bc02487f287cf))))) (q (q (q (ReplayFast.packedGroup 6 0x97e01b839301921b843a18bff18e207d45758b690d1e0a1c2f7866514fe19d4427833f0a7d08f601b89e5116e0e4c20782398f5601f4680884283eb1d0c5ff80c902fa06420d8c58312b105f6290868e8193032436e868521ee19b431d867f1f323f7c61d82a102fa1a3438581bf13ba0f4c1d2417d8d0a19b431d867f1f3230ec7ef8271129a0a8423d86e10dba18440be87e30efe0c7430185c903ea08a43d58b9507ba27bc0b08e59042103260d890a917fe032410d8c39044600dc0b187b91a8230ec0fd81330a422bcc3e4843307d2157a0fdc16315ba1cbc1d58ad4819306c48548bff08de03245a88b39230e0cca064c1b121522ffc30881fb16b62d145758a9d0fd6296c37092311e9e08ac20f88f90cea213c3048607067e098c06441fb88de06c48548bff041e4b7c0fd8b3b191a19bc7a78ec10a963c7c07387ab00fa0d3469a81f483f74b7c80486e102fa04cc29087e31dbe2cfc0fa87ab172a42542ff816109b2132a0fac03707261a8c45187a10f4615dc0fd8fc10cd106c612c81b1043630e43a181631872086c5ff81f504472bac3f58bf5160107d63dc81f484372cec33792d283eb020456a813315e506c601b846f089606c42328097041a47d40fa8153045907d63a18ae116764b7c646866f1e9e3f7c760854b042207f437e86ff0dea0a842a78607110e21341eb82f705f607d20d8c44b17fe06c45ad8b4515d62d443f586e118e208b42f782a304ba19d4131860683632ffc237820f03622cfc5aa8c8d1e9e3f7c61d8f990542085e2bd8b4a836300dc237820f17fe0e5410b8b471672461c7cc8c8d1e9e3f7c61d8da110de16e43d580e705420f8c1f582110b22079c30781b1018230fc1a78fc10aee269a10bc03708de083c5ff839525be085c59d8c8d0cde152c7a78f1f0f5601f40738ec1069a221c3f186a318aa148c7e0421788961484116420f95c22b743978adf1a82323461d886f07e64514136420d8f5a2d6a100d2df02662a3c9228ac4836f43dc336819d98861b2a0cbcfcd18ad05f68b78887044a1084334415396a22ce4065c65f0665015e02b8aea817b2bdc4d08af515aa2c045798085a5be04ca01bc037156501ee15f8455045901de1fd8dc880db2c8453c8d171599018e085825c80af0f3c56e403788c600dc03180bd0446015a031c06300ae00dc05e8077150201b48ea846280db00dc05e805700c6032c0be4063806e01b4031846280db118c5558085006e015c05e91190d820dec11c8aa1069242cc86e8803049646b428c8c4702f9015e02b8463032e00dc05e837b15722abc03686c10fa60cbc45b817d058a0c043b88ab1033a414421084b3095a0b9c0ec841d073e1ce2036cab900da2a9c5578197006e02f41a8810b036e39340be815300f62a920dbc10b0d1226540be825d15722abc0cb806d110a477428b8b72833b110c283419788c601b455c8aab006e018c237882881f72c641698b3b160e2cf476f8d0881ab36c468040b58ca61a1403d866280ff2b6456b807b82da02d2036c46300da00dc05e837b01aa22dc14386c1065e2ae4344817d0ee20b14180807b1efe013c9388dd9103a01cc3d581d900fd01ee2f28625073e067413b871700f5035614f80bc80db118c01b806302fa065c3608771065e01b455c8689080e2aaa036c03706f602f40be81970d821dc4036804f24e208b2036c037017a018c360806d06f60cbc0db80fb020203fc06a85730896003a0dbc23d041d03ee07d822c80db110c036419d8a1a14447e090aa832f05f401b8063017a03e47e980fb15721a2455588b30ee20cbc203822c82d322143f280e682673d3c26d40fb80c602f40978aa0805f076c45385e5006613bc030869d1b2200bc4bd40e588a200fa01bc057006d03562868dce806f2ae401b80d5091102c63ed8888806f2ae423780fb077204cc01b871d016217bc553899518060fdc31788890092393c6de81690d9a039415040fb81aa04cc01b871d01622ae46dd85ef154e0fdc1068ed10d1103560998037016205f406a80fb032e2a9c0ce83b71572222421081b6833b17bc3ac8c21048a2de46bc837909ea353a0cbc037026602c40858ab902fa067432988850ada36f207dc82301ab04cc0be80370eb202c412f80770196065c22680d509c2080410b80fb0cae1da42d1855b035a119a10bc1d31ee206a48cb4201826605f412f8037019602c4100819115721a242f7821b233a298a06ac17d04be00dc09988b70196065c2268077009a1d642f280d5042e125c89684670ec2157488e8f77232d085e12f817d006e04cc0588201042e058455c81910d12086e2f7821b004a2a9c558849f1112221417e81a2843738845534217816205f412f8037026622dc065819700ee013422687d506de0ef4196807309d6120427a873306f2035c2f78619154d065e3ac89631e1a311c2e3800e819701dc45b81db073a3bbc06580910691032e3ac8963001e1cdc62385dd0496146441e91ad0faa032c4de413384be00dc099869b02fa1d646248963001e0f8495192f31e36295c18280510762065c3ac901f0c4e1ddc09b80cb0faa0c0a099c25f006e05f434d88b70eb231244b1800f07c24a8c96392f31e36407c39b8217064e295c7cf85e300a21f5417389a30766189c3bb813282f334043d041538b9a05e208ec1010d3d) (q (ReplayFast.packedGroup 6 0x258c7dc8d8d0dde0c9c1968073001e169429c4303840e14da180c0371f660f4496c42d3916e1fe40568fff06dd038e04c808f01b600dc45b839305e21d8c03e886d07c6046422680e2813300dc04c836100260a3e768885b00f9026601b8099051e216c047915905a60bf670480fc85a724342ac808f1c122c042208cf6851f00dc04c8559011e058c3d5828f0ec61fe44c08f0d107e2fc4198428f90b6456204cc037011e1d8c23782f900220bf404c828f10b60b4a170c2e115a50b4e1698301168a2d4456987d70d5e126a180d29305c30b8456242fd806e023c17c8ea710b60bee2dc87eb0e5e310c70842f9806e046c17385bf0ec647fc0268293024a1b4a178c0370ec60e4c3b08ea50a7a0464287803b0da50b9e01b876307261d8428a8bd705cd0ba66468a7085cf00dc624837085a706c4593428f94fe310c532409995d6299c55d8ad9110a336c6bf87e309ea39e4309408f811e026418e41f3821605ca04cc03710b6023c04c836103e647f2133cb4b1dae2c3a0f9c08f03e60264133808f01320d845a58b5515ca2b343708ff884cf00dc45483610726113c87f86b50e5a12b41f187a683e7023c18e80db011e02641b081e595ca0b8c5ff8b551da22cfc32f8f4f17b60b442f790290c0e1644109873b06a60cf431683c1097643420b9c9c104b905068419294811f036c147868502821724047809921ee18ec00986d70dba0d8434c86531f360cf419f81728283023c14786850132004c36b86e921ee0d840a081bf9ff21b2a0a2c8a500b5050601c8036811f0a3c047809906c20504343867f1aee1a320a0c03710b60504047828f0d1a026431081bf006e18ec2e4867f0d0a004c1b08653028a17d47278661212a099c83c8e1b0b1202cc04a41bf83ca00da0a0c0db051e0b4c04787e70d0e096433f868d0132004c36b868506c218ec0f987430cba0ba40a090f70dba1b2c1b4907b037e14d20a0c63b0cfe43dc1b08141212a17bc2b1867504c50b4e01b885b051e023c04c90f706c218ec14c82c58e46198a14cc67f0ef2012c2f791a10532078c329408f851e1a1404c90f7011e1aa4365833700261b5c7cd8360811f0a3c342809921ee023c33183611a5a11c4329408f81b61a14162868708de004c36b86dd06c218ec3a182d30b9209fc17386cb135617f42fd808e85cf00dc453839309ed0b4e01b80130dae0d842f488930d950b1601b8011185a1b0c06b910b06150a3e06d828e853f2f3c12e429180fa21ac32f8af307762b72147c099050f004c134c07d04bf3b441b0425187da21c2119cadf041f31c429b41698cda05a433f41f5910e2e241a6849f1595065e01b839300de07d2094c3ff16161d5454940998132036e42d80368133026406d86dd0d0a43dc336863b0ca61b840cb40db81b602641078b5b139a2c9c5758b5116021b843a183e917ea3afc67b8cb118e21abc33a867917a215ec0fe89710252160a107c0db041e0a7c5a3420f81b609a406d80990dc21d0c5ff8c711a82083c7ef8f4d0b69083e56c8ad5236e18cc6448a2081b7036c31d86850dc20264329866d21ee1b740cbc7d902fb213c33a87430dc2409c19f862f23be3e6412888150829036e0cb817d032e026406d8b5b164e2bac5078ad281b7065c930819701321b843a18bff18e2350461d80db1fbe3d3435840db95b22aec8db8d7b01b506c66218ac0832f00dc23780990726065c5a38b5115be2c6c4da8417086a17b459c8f4d1f32068c1f5849f169621b45a487ab036207d660081ef8d223f020d8c571079a1e820cbc0990322065c4dc8b5b163a35542f68c0325be3d3425c419783220264370874317fe31c40cb8b270d5e19d442792311e9a0cfc0fe85df17a20bcc4a88459192a09dc4c441978e862ffc0c880c99e9a138a04cc197019202645a88af519862b7a04cc099032e032429d81b116b62bac5808ad30dc21d0c1f483371f921b1481e8c7119620f1c1e481ef1c8d06c604c819701921e4a0cbc099036d032604c80c902fb212c5a840c9819202640be8b5b15d62b4c3708337109e17bc347417d813205f404e419584ee09720bec0c9201206543a18bff02f90656370874318e22ffc064846f0d1e03661848fc8819311bc04c80c9168e2d4459c8adf136a2b1c3be91871f3235ec61d833713a639dc3f2886f0f0e128406c40c9813203245ad8b45139a2bac56986e10e863c7c7a7854b066e31c402f81fd0466213c4bb819507ad032604c80c915c22cec56492df0cde3d3c6bd854b1d820cdc0cb40c981321b843a1829118e2083c09986ea813307d433690f701920264661868c813319b418e803707261a1431d86e10e8630ec7cc86dd050e0264312869b0d1e4aa42f78fdf100e0a3c150804d1bfe1344383909524ba0b3c10840998d0e1a1431d86e10e8630ec36e86b70cc609cc3a28c8b03fe1eac04c85c91d6e1d34101858d0362175204cc03707261a14197809905161dfc91e41f584be07d45a38b51053f2bd456f89b5245a2fd43628677064107d612f80c903ea2bac5808bf50cca1a3a0fac25f03ea09a65708cc315ed097e064825f16a22b7c5a38f9904d22d1c3478fc9187617bc7ef866507da0fac303859124e9097e064825f053e2b8215fc44b1be90a7e96f8b55006e26e41c9828714ea1a3c13bc5ef0cca40a433a80c30a7d) (ReplayFast.packedGroup 6 0x21b46b681ab07d22bb482f8af483572b7c3718682827b2bb43a78af481ff2d4458a8dfd0e9e383a003c057011e001c332801103ae015c09e8143039a11bc04c807d10da0fac1f6806b011e001c0d581f505ae06c47ef8405213603fa0fac03707261a54348850a83af015c04780070cca023c0088057000e1a3c0d541cd9bfa383a0d5c07d0303461c846905f0f5d04f602b807d1da200dc0478765074e015c03e801110da0f8c8ff85b9027a065445b85670d2a163c0278180832b461c3a7908c827b00dc0478765074e0964237805700fa004438e809910da0f8c1f683eb027a22dc2b392d90b1e013c0e9818190ee258209ec07d10da01ac43587af0f9a1fac8c3908d1c0a137411b40ff83fa12fc0fa409980fa01ac2dc886d02ea2b8c56f86e31d7e08ca02bc09900ae00440518665222e2fd496f89a10329028e56b8ed715bd015e008805704ce026202bc057011e075c04c878500221c742f780a307ee2c0c7098b1a814737f47108b2680af02647ff8099011e075c00880570bde199407f80a30cca17bc6218abf174a2b1a07fcad7174a2b7a02bc037011e075c3fc846f01320d441c98057116e27947b6923f0f421e8c159813d0b82344202bced100ae199443782d10bde183412e827702a5026604c836101fe37aa0b0c68f0f0503fe1b080990022023c07f81610f5621b443583e30cb206041779265006e0e4c3b082db069e08643cc81cc83030d8404c808f030249920c6c4df0ce5060601b9103089a192207fc03701320044047836102c2478c0a4819103020bbc5b4815b07262fcc1b9876101fd06061b084bd02b50586047836101320c2c932415b869a2da20a5c5250d1e00dc1b0856b0bd620ac866810913d207540688323031a052c0074109806e433403986170652222c06640998132004408481ab0f5621b4047815b0d6e06046028b9502c218d41b081911886369a0b0c161032200dc1f1814307d20fac5768af5150e137c8998e39123e017c06081ff12ba0d3c766839714d106ae0c0808f021200443fc87a10f463d8417d808f0ff2060400887a11ec2149404c81091012056a0c0c08f01320424347815b86c21564220816282130264047898105f9026601b83610f0a00440478099054e014419087c3172a1f14866813b0212056c8294109806e0ea40ea80d1026220cc3c781ab021104ee01b87c3219a1f145ca805106c20e4c0cb8601133604ec3c6878f17e6060441943218132004404782a70ff21e843d1830b1ec20bee474873e82b700440ad808f0e3a1944444888500922afc5418a6508763c3c3f942a7806e0264008808f0ff20e9c4c08765065e03f428f90cd051e1eac3e2886b054e013c8af8a4b039a2ef2153c037065e11bc1b089df05c2310c397428f8ff21aaa04cc011011e026414787ab10d60d84347819103c21faa147c08f103e050c3fc83610f421e8c3518571248623a439f84f503220a9c1478c43162a2a746fe8f2b14fd0a9e01b90cd07520d3c06680d1054d0a3e55f8a83158e1ae453241e198861f3204cc03706c20e4c18587ab0f862e5443590cd032e1fac5f986c71892002a008c1e106c2026400891fc83c3026457280990022038e5b48cc315f502e601b83951059004601b885b006e023c04c80b901c600441b0806d06c214540f0819f06c2202c5298ed111d21f720f0c3610ed645340cfc07d1da1038e1b0813f1da102e605c8fff01c502e60718099017200dc42d85ce817300dc42d8331006e026407187ff011e1eac1c986e510d6196443683e3051e067c3c682db069e406c10c80b90aee1b4a0cfc0370dca0e4c3478b690ad62fcc0f0819f17cd0a3e01b83930c561cc41a785770431038e01b8321051e00dc19080e306de216c04c8b4b05f60cac1a2885c85f71a3c17d436f806e216c047809906420dbc03e85b923c205d4372819107d60df65a591b916ba165c73783718cea0cfc2ef436f8d1e036c1b4c7830b710d366218acc86430c841984345836229e49498acc86630264932432d8fc62062195c09915c90c8604780e308de47d418580990f0a023c38e8257106a16dc5b4425784ae2da2185c037072614947e086d3253e353212bc0cb167d038e01b808f006a0ea439880e301b601f47688037006a023c1d48731013201f443586910f05038e047810b1daa05442924099811e02642f280e3114a095a071c0e306160c843d58e0906590c8601b808f0642038c04c83af0656216c1a2432b806e038c047832101320ebc347885b06610c860718099011e1d8c19587ab069a0d4c4368d6d10d6036c1904353806e1794318885b075a012c98c85570b4a19021a6c0e3061614ec047888901f90cae01b80e30132023c42d832b00fa0d244368d6d09220c8633280e30616026434783210f650d2601b85e50ec618c41d6804b090e3c5c149850f069203341c4432b81321794047876314220cac3fc89af0f450d264b190e1001d0c2e01b885b01c6023c04c854506160cc603e849110da35b4190832da3962baa190c86d02ea30141908cf707d62bbc7ef85ed00922882190cad515b22b7c64489cf063f426c353430b83da1fe4184866510d61eac1be43098ec60b4e34a811883db00dc122839503d9038e01b885b006e023c04c80e300220b4c03e85b910da0f8c180804d060a199434a43058ec6))) (q (q (ReplayFast.packedGroup 6 0xdc02e885b02f6062c003817912e60cbc03f88b706f61194027889d10da0f8c96c858f03a621dc236808706220a2c24981ff1aae1c148d5418b806e0cbc45b87ab073e013c44e8695047105ee01b817900fe017445b800706f600fc2b38421081a43342f1869508da22545ca888916b62bac56986af143e2d8a0bcc03702f2216c02e832f047a3b420bcc05d006e216c197823d116e365c0f7858e810b21b41f18084829b00dc0f792e480ff00dc02e88b7000e0dec03f814d1c6e1c9401a862703b6014409cc13901ee0dac19384b509664334210873d1ee1053601b807f00ba22dc003837b13ca1a3c06d812905da3b443d580f1047a20f419387fd037d04a601b86250d364aa460d804d1bfe1a5c6fa8fc11e42300427288a2813b2a741c78a7e810b211452384ac80ff00dc02e800706f6216c03f8085011e25cc2f78665013a028c303802504ba0e1c26a8ac909c62b1a04ec8c31f65023e01b862703b600fc2b381af08da43342f188531ee10216347805c80ff00dc02e832f10b608f4768844b0d2206fa02ec05d010a023c06d8037000e1c9471b803502520274235807f17fe0e141008ac6811f00dc042805d04b2216c047803508ca01fc58a8bff16b62bac5a28ad3164e2d4427f8f4f066e1b84394884f18e232d411888ca80ff01fc375408f800e09dc5338387157501fe01b809d187611bc003810b006a11945ff807f1e9e3e647ef826d068224cc0f3839106960cdc21b8f1280ff001c56c807f15ae22241aa8d80810b01742378085029a036c047416789fa032c1c78990811f42a45ff808f0cbe364c06586bb16b62c9c5a8858d0dc2059a047cb3915ba1354047414d806e021402e885b029a2d6c4e68b45164e2d44370817b02cd053601b805d06a2021442d832f04b211bc0a68b3b16722b744d88b190dc21d0c2fa884f111230ec33a833f087610e410f414d880e032c3a08bfe810b00dc02e814d010a216c5a28aeb16b62a747a78b510dc2296c357919106e2213a042c03710b6053402e846f000e42a45ff817904a2209412b838f152602145484179829a42a402e8bff02f21acc59d8b3915ba2c643178f4d046505e60a6805d21522ffc003837b0262062c2b887c31b6205e20c5c1f70af215dc01b8fc103161b4c79091ac83ef00dc866846f05ae08645f9834f2442442c0fb414d806e216c0a68b3b16722d1456e89b10191053601b885b06a2017400382cf16b62d445758b270dc21d0c7a78c7105b229fc35787eb232219d40a68ccc85b300dc4e6825908de042c04b8391162a24d465a8210859f00dc42d805d000e0dec0e18131059e15e42bb80370896047c4b786d2859f301423782cf05af196419942cf806e2fcc8a58008838700dc12c835108de001c0858097072211944998935126e24445ff88251fbe3d3c0e18c1503ce09b41088f9925be2d1a0f0ca8f070a2b1202ec03700ba0644003885b03c209da159cbff04b909de4b98277054f2b141c38a7084ef3d3c7ef8257070e2b244cc8233158d095e7ef8f4f14ea263453982339876108a0f0c05d03c21bac5a241e1806e064402e810b10b600d42328f4f03c2009e5ff8b5b16a21fac5698dfd0dc231c481e860f2462009a0f0c05d02160644045c46f00c707841a3405d806e0644237800700ba08cc42d90a917fe018c8548bff02a6094404580cb071e2a72119c03700ba001c1bd819d04a2216c01b86a104650946547838f14e108ce7e081bf24420c1c790830f11461064098419d886600da02ec037032211bc003885b00ba11945ff860302a6135404780cb106d023e59d84e31689017601b844b037e16ac42d832f04b20d44237877900ba180c332808f033a2ce44d881d7a5be09da0cec5b9140606720dfc03724821b4a0cec5db0ffa210209fca7f08f629ca098c66f0b71023e53a8a7f14e629c41c889330cde45146a0826c8117263453a8a7f010a29c2033c1db02620304204400781b6001c18e800721ee023c033808b06c2004c3e081bf21ed022e18e863b0116198c09f801302031f04645408b970e0c7401b83610ca617d41ad83770b9204fc31d80130dae1f047188e05109e1c14346808b067e19fc33085890949019e003831d006e216c003806701bb1a343368cc321ed019e003863b0cda43dc04781d70cc60404391819d0c76198c3a782730bde497420480531eaa1b7438e80671836446432985c901ba0fda033c2730cc618ec36e8687009e030c03385c91d9a25644ad84c5077e08441678e9a820319b408081f50339040631d86630e9e09cc33680ab02020672055c63b0cda1b7432980ab11110406331812f01f20404343804f00ce172479584f50d4211a20ebc0070c7619b487b808f03ae08cc11bc713111108ce36e82f10dca1b5c06e85c883af18ec33686dd03ae1adc056868f0dae1f0432987d91f6e0cdc19e909b0d963f7c37283770c3e0d9475582a083af19b40ce867f08de18ec33686dd06a20bc43e082e70ca6222484d80e8825f04bc11641b18bda068a0c6cbcf04ad001e01b885b000d0266210888920a5015e43784b70c1d001e003836100ae067a008c66b04a1001e02b807d000e0b6402b807d10d619940038057002217441b491e108de02641f5807d10d605d4347837d04b2174403e8b4b161e44cc0c6400780ae004400381ab80fa) (ReplayFast.packedGroup 6 0x155a097c5551062130a045c4a7006d019e01b800b000e0dec0338e370e4a00d4028808b116e076c31381388117001c005806703c2023c71b810b0e4a022c235408f8b920e1436540678002001c1bd876500ce023c192804f091e37d2047c00700ce000406d837b01221d94047804f091e1334624800f025e34f47e7412f899a188c116851b220210240d4919a8203200c2ec8840811f001c00580670002023c4b940f787c61caa06ec6cb070e1a1a047c8850fc63b8a033c0370002036c005800706f6025c047806701fa2d4424580a396c62c546fe91b080cf1d940518066817f0b1431d40a381ee1ddc3214067800e0dec0488067046d024601b823f1aa5019e01b80db065e025c3b2841300ce309c04888c3203d024601b80cd017e3b440aa40678eca3122005c03710b600dc003800b06f600040338d45012227e4074810b0f36028c028815103561fe4348861b013e074407a81c906ea26f45ca824b0d460332051c03706f61d8c318853d02321d8430d81d101ea108409a80cd0a1e34d439a409180ce001c005837b0002351407490b10f3604cc1c580dc80cf00dc0058001000e0dec03389f91d020c346ba406784b600da005c03710b60004003837b0016027488c80670f1a013402e81e7007630140fa815103ae028a01dc03705e20c14048844d0da6300401d84e50a1e1202033c001000e0dec005809d021602140a880370236198c003837b0c76021439888030126446402880671ac64934664836d235a300470e86ad01e20402055cf4300cd027634b878880170004003800b223202ac336809d0236036c4cd40ab806e216c000800b2232001c09790f700ba046c0558662825f0004005911908de001c097825105f2059c098813b061504be000800b0216046c602825d111200dc003837b0e6210849108be7049646b428c85ab0ae6133c8f184f3061616040c887150e55002e000800702fa002c33689cd15d62a7404e838f01f20974097400b8002001c1bd817d03f60174000817d000e11bc1bd81fb04a2059c5f986a1001507ee5f98e8082fb1d945eb832f0a5901762e4838f0d0d0006003805d000205b629d888900fd058e370817c827f097434740c98d1a0e04365407f90922c02000c05d000e0dec03f800113f21e6c09590b101d200dc42d8007027e2fdc064413f95260e2c57b40c9800e30ec064838b19123fdc5428a91054233dc91a857a800300dc03f835100ba001c12c813f0d0a19b4346838d0d0e08242dd80db0cc6194c3fd863b08ca30ec0b68f7d0dc2000209fc05d000e058c0fd80bd027e00dc42d8c05000e086c1c680c995aa032457a421b980a299c5368a6914e64b7c10d41fb806e058c03f805d0216082406d846503f630145708b5b168e2c2c58e8af724f60fa469592df226617b484d92351912315c33a82f305ee0cfc1e341fb83f62c9c58a86af18f907ee60282ad03f5086e91a8c890b6907ee10d8aec82c700dc42d8037000e017403f85bb017a07ec01b800700ba01fc2dd813f017a1a3c5ff816304b9086e56a8af50dc244cc96f8f4d107212e20fdc743033b29cc1c68af482c70e3456a852115e904fe1fa8b00817b29d41c68af680ff0174003807f017a03a6346838b0b9102f6003805d00fe1e6c05e80e882672a1c86b8a8e81d3001c858879f01bb105c57940bd806e001c05e89f880ff017403f80dc817b0c346ba872680ff00dc02e80e9006e01fc02e885b000e04cc23281e3017a0e3409f8a70826719945ff82eb1da2088c61c82890f7230ec050813303f501fe01b805d00fe03a6074885b04361d0c61c40e9806e017410d822301d2216c61c40e982c6301437087b9014230ec0fd813316321acc0be407f80ba001c0ce80db017a0e345338f5314e1017601b800706f6017434280e90d0e0e3c1c385c90d96216c31d8743043e089403f42319a022e544214225806e216c342866d0cc60cbc45b840f13ca18ec11886d71972089414581ff0e8908c645b8d011e62210a10fc03700ba1a1400380e90d0e0e3c2e4885b0c761b843a183870d960cbc33690f70dba0dec03f88b7081e0e7c7d987ab0fc6340436b818b0ca61f641e182018dc218542828503109e1c0c3c8833f067a191a0c5c44b06d501fe01b805d0d0a001c0748687071e172442d863b0dc20e1c365866d0dba11bc33f8c3b08f6180c03f40e980ba19b40748713111219b2074c03706a20174003837b21ee03a40c541f7806e0d440c5c10b0cda152405a40e9806e042c34286dd006a036c31d86e101d2131c01980850ca61f6432c8183109e33347b7833f067a25fa074c0370d0a18ec370803506a219b436e846f0cfe11ec2198c3b00ff194c074888880bb001c03f818b013a017406d90a917fe09741c78a9315221484542418b831601720bcc037219a300432b8fc101a21714921834e80bb01fc02e88b7000e0dec0bc8e370e4a076c0f7c0a717e612ca0bcc05d01b6029c0bc41e795220e3c5394179916e001c1bd823d10da0f8c0f784ac810b22dc0ed8eef014901fe01b807f00ba001c42d8179010a079c4b981f7240608047ff839e84031d0c2138bff0a41079e042818b80fe05ee0858150810b00dc0bc885b065e017445b800706f605ec4b9818b03ce17943bc808483ef29d41c38ac8833300dc86692e525b221dc188819883cf)) (q (ReplayFast.packedGroup 6 0x26c0108b8b17e6266a010c03707f208d2003c0370002025c1fc83a90ace11bc0858fd3005201940fb8151223a026c03e8c8d01f5000601b885b000e0084000836100b247f2003c0390042001c346838d0d0d0166000801300e100e601b885b004200041b08007007203a402e91fc802319942f7801110e2213c1f5833f067a0f0402c90d080bb001c01080390002004c078825f01d100e601080070072151c00380390042017406480010026018a02ec007004200e42a38007004200e4064800106c2004c0a28290807300dc02e80390001018e01081aa80bb0084000836100ba018c0a080be80c70174010800106c2004c0d580be80bb0084000836100ba050418e405d806e00041ad802106c2017414c90f680bb000400991590043036c0008063000e008471b805d0d52019a02ec00700c60084000805d04a2019c1b0865f0ac1008606d803700c600041b080070042023c616808d81ae03e42a9402180c60004003802108e62e4c003806300020d8400980f11da10086085806300020d84003808d03c20a8c010825c811b042c0728001089e001c1bd88a708f1018e01b885b000e0234031800106c2037433285611075023606d80370152025c031800106c2174406790f70c761b2c1398663066e023434c865314121a144a3872d0f821c0a072c00101c705cc1b040cf806e025c054800104ce0d82054c037012e00041b0801301ca216c03880be811b014c33f407184d20002031c03710b600dc00080630bd20c7401b8063000242fc2f4844f06c2079445490ff0d6a47841f191b480c700dc0008c2d01ae0d8408580f9022205cc2a9404595f60e2c54b400180022b9407180db008a00040038067006e018c35b8001008a001c085807108d6023c01a808d250a02a2046c001008a01c4003808f00c6042c046407180020c740318c1b0216301412e806300e2001c1bd86910e6101c6031800115ca01c45908c1b02b501c65fb807080c70004022800700ce018c237800101472da40678b3e80c7042c0008ae516d2011423780070146023c03181e0814700045b4800706f607ea033ca79071e2a5a022c001000e011441d803700ce1adc12c80010216025c06d80a302020c72051c00101460c72080c00115ca02a660285d1161e2d2c26f913325be3d3437840a38002042c033808d938204fa022c001063a00dc022800706f6023400086e510b61744051811f2206113488f906f01522b9406b8c050ba22c3c5a591b916424b7c89986751e9a3e0438c40a3806e440c210911f10b612f40518d350399011601b808d22061084122885b06a2096423780070216025c1c8893711ae01140008b69110e1f8c39f84f50ba22c3c7738b4a811b023401b885b00ce000457282e317fe0afc59080718bda01c4342866d02c618ea038d23516d20b8c5ff8fdf16aa08cc5a54067806e216c237810100ce00040db8b6900e22b92033c1010002001c41d8001063a00dc000812500ce0404237818d06d2042409687ab1b2e00f2096c571065a1e82084c037219a13cc01e8149029604240c4817f0eea1402092c0370202019c000846f000e00d406e818d0509040601b806700022da45f991028147443c89b40678002001c033883b006e216c0008b6908de2cfc05180cf9642105c18e40a380022da459f82e317fe2b947ef844b037e16ac5aa8f9905420c747a782171919019e033808d80024992033c03710b600dc03383510002025c0858b69167e070c05a4067800211bc18e818d0c05002e01b87650e1a0d245ca83528003001c005816d00ce002c00380011c6e02340ed88b70e4a023c085837b02a207ba046c0010016001c235806708de1c94047807198860b82000c03700ce002c000800706f61d941978071116e00fc06e808d009e2274422884712c606642d381d309c23dc2046c0db07ce365c180403f806e22dc1978765007e159c86685a1035e258a038c00101b6001c00580cf036e01c4153866f00e716e443587ab051d01c600580670002036c06781b7065e001c1bd8601025e01f404680710fc6258c443842101ee34fa038c00101b6033c003837b0016019c300812f036e01f4046807300e2166c2d380a3039e04b40d68134814701cc00080db019e001c1bd800b00ce180409781b700fa023403885a70b360cbc3b285a102023d6c09680a2820300dc039800101b6033c003837b0016019c300812f036e01f404680710b4e166c19787650b42024406680a322e23b4400440a3806e04d409b84a3069e09d439b408d81462d42038c073065e00043b288410b3e0404067827b000e0dec048800b00ce180409780710572036c04681cf025a049409a412d836e01f47688218812700dc0668bd9026902360078bf31fa101ce01b800101b6002c03380cf000e0dec300812f01221d9486680730dde190430b8215263202340968243106606bc2364073806e433419788410bce024c43b82bb187e07545da8072825f00dc1978765051e2e5406881d520ba04d47f08f38819f00dc00080db00ce002c003837b006a16fc09787f9019d04be003800b054e04c406e40cf8eca04bc067850f1d49033e01b832f0eca147c86680911c3e3dec2a0827510820d3c0678b94825f00dc19787650a3e433406d915f091e4c641498a4b001e01cc0e58be3025e143c3d184f11062) (ReplayFast.packedGroup 6 0x2a74580879b168a152c4e687eb04fa1f2c43786330af607f4469826f0e02080c1eb86068097001c2ac8027009603e43b18ed10f560bfc03e40f9821642a415940f38ec603ca025c0070ab2009c02580f908821d8c436807110d6461c7088e0b01f61d4415540fb8dc621ac0ba800107723b4c75f8c7111e214da07cc08f00fa32343d2404b806e00040258741215203ce08c84570e21012e00080150b721cac1f1804b0ec6373408c404b8002461c0038bff009602d4319813307de49a438785ed2256068a05ac3e515e5012e01b83971d0203cc3508f40804f001c01380f90cda012c05a80b1006e17bc2dd81c509d902d601b804b01f219b400382090161012e01b80f90cda001c34683ad0216012c44484210fb610b46c387270169012e02580f9804e03de332810b0bde0d0a013c0070002009c36e868d0c7619b407b80ab0dae1f0407c866304e61d3c65587030f621a3c3ec925d102503e6336800b090e1a1427a845e81ef19b4003868d01c600dc025866d02160d440e280f1886602d2025c66d000e1a3402580e391e21b2a025c67f000e19b434681c503c61a1401ac889085e0432013c001004e00d402580ab01fe0004055807d000e038c09e868f10da0fc41f78c050b7219dc0fe80e50e9e411a072cabf16062c346bd909b1009038e00080ab00fa0964003886d00d616e434780c9019f2bd45a48b09163632241f785ed202a1a9a064c67710da05d433985ff2562137c26c8605028e0b3455f8477109d02ae01b8ebd01360f6404ac009014a15c440b404b804e012c3bc800b0c621794243855709921a3c70c4035806e000401382590d1e082404a880d038a073403e886d0b7205d46ab91ab24621c146388c8b0bfe008c5868b0b03d62f52013c259000e042c01a80ab017e37f45a88b01168a2c543a7871f203a03f41f88026817f023c05f81950b7102fe03e8001077221b403285b907e20fbc8c38e110f5e0e0421683990dc6419475f8022811f000404d808e815700dc01a807f0866266a03fc01500fd025601b83ad0e823c24232407f80fa06042dc4015802a00f201ac001000e042c01a8095139a2d443f58ad316022d1403f827d0c661f2c43785b90f6e15ec10983e3013623f401883db0d7a3f0c21081b90bda17cc7b24095806e00d43bc83ad00964c6400385590002025403880a9091e3c5c15a80f7034d02a603b85b880e3000404d807100ad025601a800704b2025403e85b9191a461c33c86771c221ebc57989cf070210b41cc802320c90256000809b000e00d4047c01500af38ac2c24035800e1de40f181ed00ae01dc01a87ad145100d62ac80350b7101de8c387430e1d00d6000809b006a01c601b8001202217843e1843e80af001c0858bff00ae2c9c5a887eb0d5e09f491a87b91f86333402a8213015e418a02bcbff002a00f42b785b91aae1ebc8c386770e1e1d74638902706ad00f6000809b006b2fcc1ed4015806e00041f1901110de1cac3e186590fd1001e01b885b0002001c01e8015006a0c7200ac03707520fe41b08be908923f9492182c7069e12ac06881cf002900d6003810b02e6001c5a58037000e00f40008071113e00d44e08b0f0c7e44cc26f846f00020ee402b867900ee01f48f092b1060619ca03bc037226611bc00083b9152e2b340398b5507961eac4368303123d01ce26f822f0dc23c046b9903d09f20252038c037000e00f431f800108de042c1dc856b00e200d40328b0f169605cc01b863f08de00041dc913300e60f2c3d5886d00d63234435891f02ea14dc1038a8e80e718fc59f8bff0cde015a038c03707520fe422184ad058e486201ec03d000e0c7201ec0070216038c003810b02e600dc00380970ba2000423783b9007a01f42dc91e100d619e433b8537059a4b3a01ec037012e001c00080710d6e174412c810b007a2c3c3478b210bda2da4601862f16aa13fc6c080d7145e2b3421e836680e300dc00380970ba2000423783b900ca01c40c6803c80e30004237800716d22cfc051866f191a45147e9886f159a018e3378ec100020ee45aa83f3087a09b201ec03707f200f41e5405790de21ac168800107721edc26f8056807300dc2f7800107f2400c07e4007806e00041d483f9000e0b5401c85c90c760ddc031805104e601c40ed88b713be271c257844706d6194c05580a680e300dc331800107f219fc39180670dae049c65581ff069e0304767860f0be217cc338809480cf00dc00083f90042026c17a911d0d95018e01b800105aa19b423783b9006a0d447e9811b0ca61a1461d8cdd110a22240cd87f10d9900e601b8001000e0b541d483f90216018c0a1803903b622dc4ef89c7095e111c1b58c0504ba029a01cc46f00020ee401c806580fa16e4395806b230e42340ba8e0b0dc631c465a853680c700dc000800705aa0ea41fc846f006a110c824811b113e42a403180771b3a2e543c78ff10245018e5ff8001077201f42dc8d5710da461c02ccebf02ea083a003c03700020ea41fc810b012e159c003805d00b21b74336863b0d96198c33f82730e9e0bd43918d7b00421b5c18c8e051956049c3d8880503fe07f41a78671136d017601b832f07f22fa422488a724cd016612c8059032a01cc232405980b200e614f803880b31cac03e85b9191a461c33c86770a5219ca01cc0370002)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2d58bff0cca3b4443782d10bde018c79e86330b22017c36789571f8613642b2868a8313000400b809b01560ff4047401788de061c00080d9002e11bc0318099014a028a031c66500c621aa04cc001000e020c04d911d0132033a00bc46f002e061e6ab807d00020ee443586790cee2ffc436853718e20b0c5a38b511692466494d40e981d20cbc08781d9172a16b200bc0171da204fe00080eb845a036622282af02cd005e237801700c717bc3328001077221bc30382d1004a164406c40178002005c237800700422da453c8acd0d1e2cfc3c1906900c621ba00bc07b0106047422180eb2156447468780170459042e5a38b5115ea0b7c5a44027800e29a45778d17000e00041dc8b0114d22bd45778af7187602841544007804e0c740c38006808b1fb40d84007804e001c02283612309011606d8001034204fc013818d034606241b0818f0d6e001c013810b16d22bec54b804513822c844358d5510da19e41f7909b036208ac2998c89062e06420d1c1a306c2001c013918483470684000818901ee115405241a18346068476841a386c20684003802716d22bec4e08b5510da0fbc1f880db191216d45a541a181b6061c0c78007004e0d845908b6917ee2bec84d8633033732240cccb4b16aa1ee43584191921e1a4a0c7c1870d1e06220c6c7ab091a1cb209fc457027d06260c38361004e001c5b48b3f21ae2bea0c3c02703e500de1e580368303063c01b417f83ba00da0bec58f006d05ee44e803682e7068401b416d93ca00da0b4c89f006d059e7f2803682c7118401b415f93be00da0adc2d5006d05566008036819b033401b41518bd200da0a5c281006d025e04b8036828f185c01b4141839200da09fc711006d04e698c8036826f1dd401b412ba5b200da080d0cd006d03de881803681e3404401b40eba09200da074cbe3006d038e1c9803681a7103401b40d181a200da067cb8b006d03061a780368163100401b408d880600da041c3f9006d01ee1d3803680e70e5401b404b872e00da024c3a9006d009e01b885b004e00040b580490cfe009c00987c100020414365863b06c2001c34686dd00020ee42f7865b109e44540188907024101261438026808f2c745a985ed18061db4353403587b20252013c0db000e009c02585c90c760ddc336803500a2011c058866304e618ec003868d02160d440248c890812030403986270ca6426c4448e4f085e3bec0694049800e1a3434787d9174a497404640478cc619b40038723016219b4003868d1912198c085800106a2011c03d87d90ca6020c7678c03009223aa023c03706a219b408580f0806b012c003863b004e03a42e4866d06ee00d402380b0811b1b740008659012a1b5c655827f1025011e29380070d1a042c00083b906a203cc0a086850fb2194c7fb86e1180618bc136827123be213c4688047019e023472780b301a5033e32986dd0fee335405784d9038e23b40f5826a811b1a147fb82a1125a24741a886b700020ee433d880d02ea05bc36b877f090a3d145e082c0806b012c003866d0d1a038c01b804b0cfe001c336868d000203cc3428169086600d2039c037072e023409b404b804e001c0858001009603ac0a180cf01ee27345a88a9d16022c546fe8ad31c1e18cc12e9133012a01cc3408b5b172a1fe43b940f7804e033c02580f7000204043478138819f012c0678037072e04ac0bd40cf806e0e5c01380eb0286012c00380010d1e00f440681cc807b3014000803d101a01f443681750cee033c01b83e300020ee42ff92b103fe0b341a78537018238e45818b0d213618bc35341238286046c000880d00fa278c8d540eb8096009c0858123028e16cc00380eb0cca04fa075c037000e2ddc08590a90cca05ec435861117fe052c57a8a91168e2b1c8658c89087a30ec2168fc718e6094c19d80ea8297001c43782d1029632241f885b523d222220a5cabd029317bc0c341478246012c000817b028300dc1cb858b1d0204748694123806e012c01380070002048c0a08335153a2c045698633028a026c04a867d07b2404477e414596a201f45b18e0f0bfe1b8c13f8e3b207a177a0a0c007024a32fc09c813f90d616e43d583ae8273001c60280010cb2025403e886d027204fc09dc751150e2a0c54a8a8b139e04ea09cc07d000e04e409fcaf5158e2c6c5a483ef027735ec18f4139800e049c4e7813591e204be5658ac1025b426c64486a6824f2af407d8af8824b00040928101820221ba092d0a917fe00041dc8659012a46cc03e8d570bfe3afc43687050e0631c433c853704261bec56481111595025604a803682470004293804b004e001c34780f321522ffc08d8b51153a2c043578b2716b618cc02a8a5b00be08745e88957124220345a88a5b0dc200041dc807d16c6383c38290f91ff6080c720411b823600f643785b907c600f208dd0a917fe0d44000880d00fa21b40ba86770236047e57a8b4716920fbc088411ba15201f44368d5717fe00041dc87050bfe1c0c638907909b214dc10981eb129a057c059811b213632247be85b50a11046e58f8b1d022330ec1ab41098f560ebc03e41018b720f8c07fc09b01f338ac052409581360252079c0f3006d012e085829f009501fe07d8e108097009c025814300fe001c08580f916a1012e01380070216012c5a8833501f3) (ReplayFast.packedGroup 6 0x19600080170f560634034815708ae0f6c1f1806510dd018e01e8017006e01660008083000e038c295403d802e000400a803d10da0f8c116880f00fd001600b801500da0164002806316962da403e91e1011e049a036c007002e0054002806300da000400b8015000e001402c806300d621b443583e300eb3734946828300ea029403fc2af1c5619543d4407596d249a43e6877b05d101ae0008017002a1eac0c6806900ca21bc1f18dcc80cb02943c14063848a000403980f708ae343c926800e80b3001400a8017138200041dc846f0052018c01b91e10b7205d4022c6770a6e0b345a5906516b900de000800701b200dc3d5886b0cde029435992690fc21f32002c259008a16e433285b9002a00148f04045802a1e140128017000200f443683e3045a203c12182af030238ac8908158807b005c00086a5031900163478004802b00542dc8665002a01f443685b902ea01ac0328001077200f402286b70cee01641f7821103fa256c48d8951012a028c0e680ab000e01d403f8e0506323fea051c095002a01f4003801700d616e443680450cee05d400083b900ca00f402c83ef03fa27e402680a3153a2d445938b631c1e1abc0a28e6f20ca13440f588ef090202cc2ca40a380fa21b41f785b90cee05d40358017014602ae5a4812d1635028e293886d07de07f44a882111296001c026800107c61c742ff80a30dc6381407d84d109b204bc240828d0a260f12051c00714ee2a5458f81b1213610bc18b888709063d2c08981151efa3f5430540958d1e011203fc00700020ee495880750dc61e545dd81e9190d01d653b8a9505ba2c32022c007002a01f400b886d0b7205d4035800107721ebc3f59187000a41943718e0505d203ec13f82031d7e14dc10881fd11fa25440229269191216bc25f8c031ff61e42022c61100ea42342948043191203b201ec01500fa21b42dc817500d6019412c8005012a0734347803d00fe03241f7812f16922c6c0228c3c807b01cc01e4095802a005c2dc807d10da0964002867702ea1a3c0f6807f07de023c5a88b630dc6042a047c07d10da01ac1f78134800b05d403e806b0f5e1fac8c390650dc60b3475f81fd0046254400281e9051901665438af500b22be2043c007085501fe032801500fa2c040938af4802b1e14012807f002e00043fc92d100ca00d42ac844110d600543f5407f8f0a0194012801713020004055808e80cb11bc0318007012a021c026801700fa21b42dc817500d611bc00083b900ca1a5433b853705920b3418292b114e62a445bd8b0880cb025400b807d10da16e42378001077201943d787eb230e0be403f4087802e01f443685b902ea01ac000808308de0ee43b2807b0122018c33b8537057a206c0ab815912c61cd450c87370a32021c0b3409981c6027204ac7850002009401080988103055c3b1909d206e0924287815880b309fc29b401780b209a400b4059804e005e0409257010201f4768808100fa005c003809500b221ac43683ef02ea2ffc05780a3153a2d6c53f8b630d5e2c9c33b90f917a208440bb82a0814702bc04a80170146049408d85270245028e040807d10d61ebc8c38cab014502be040807d012a21ac6ab92a71d7e1a3c3f580a397fe01f4436805907de21ac3d781110e1d0256040846f030d016657a8bff1aae01f400083b910d6016443640818f0a009404080951642028c57d8b6917fe2d5491a8ff71696273c0d840a38102025423780a3000203640524095800e020400b8bff027e27e43478afb000e29e459f8b69038232246918c15044e3fdc5aa40818f0a0094000809b0102025406183d88103047c00b800713f22ffc0408015153a2d445ad8a7f168a2c0459387eb2322333431986e10f9e42f495d8fb709b202bc130411f8002026c0038081002e11bc04180d9223a033c052842111120b8454e8b5b14fe2c9c117836281031e14012868f0101030e0588efc81030204003801514fe2d1458087eb19cd02060008785004a008202ac00704f1005e00b8269002e009e1b08785004b17bc33280010772018c437860707e20fbc012902910d6164402f822b12ae242432284bb0eb5005e0138d5700fa005c12c800700aa030c4368bff0b7205d40c386650cee0fbc02f89570216047c040870309b21c1420d828d03d2008a085c6af03122d42040c017004e01f402a80c310da09645ff81870b7219dc08f80811912011a02ac0271aae01f400b825910d621b408581750bfe015463881898e0a1f1c42740c3804e00040398d0f0b7219941164027800e06240138a79164217b40c78665018639d20c7d2350bda2ffc00083b910d621bc5b4859309523224601819881870004039866f167e029466e84550482362a013c01703121e140c78bff00020ee401385ef0cca40a47e4825d0c660fbc303886b01861644327805f045600144ab89090eb5063e00b800703122ffc00080ab002a1abc5a88b5b14fe2c9c58087eb168a46743e58055174a2f441524189831e005c0c49184831f001c0c48bff14f20004039811d1a1e003c2d5818f0cca17bc031886b233a066c5b4418f80e6343c11641898c221e140c4818f17fe19942f78fc910d60b4412e806320523cf431980c30b221b3c29f8213174a3f0c37b84d903e2253419c86c90e522b220c7c1890f0a0004039811d1a1e)) (q (ReplayFast.packedGroup 6 0xb0c71d8619207a305c3ca4039804a07b400187410002145402b81570c8500a60108259004a000c3a0800101fa009c4c080bf0ab201c2010c03d004219942dc866500720092010c32f00061d0403d8007009e0a5409c80251122024400080830042206c15a807902b2059c4b192f9258d0086003807b00020094027915f012200a4041802101360a3c06783df172a478c3ce81071156133c045403d80020094014808308de0c0401e86650b720094003800101fa3a9c00f86ed054d007e00f8054807b0004012853d14ae082c0078157019d00d60128001004200da018c003000e29cc3a78a6a805b001c21592511689009606d800305c600b41438031004a000c01682e3000e00f48fa8035001a01f4768886d0d1e13042f6909b0c5e010c3a18b4915ea0fbc3534043805a00c4012803d000600d4171800d000e01f4768868f098217b431791f5008e2bda006c00723ea000c0008785004e199412e8f3d1f923b4400685910dfa0b443674035800e00c4012802d23ea000c03b85b910de21ac3c2803505a213046aa8cd5246a1bf43674035807a00c4001802d21521194171874100ee156443587ab006a16a4038403580061d040008073023a343c6808987001d00c6001846521520b8c00080310daa0172018c00321520b8c1978001010611943a08031006a22dc6c6817d0fc61084443803d841a000a01ac003015200b2018c46f000600b485482e300020ee403280770062130466a886f10d6164415b4031805a000400190a905c6019403b846f004217bc3068f3d1da21bf40a9402d800618ec3a18684804b000c003819d0e8602f2001c0db0005005e0039070800b16442544003800a000c18e400d8bde1fd2001c005000600343294003800e001434380010006004c08286cb1a2e0d82006c007000a1a1c00080030026041406e83610bde1b2c36b8e3b0f8218ec238816b0d1a19fc3f385630cb611f41318f3c8007001418e80050c76001c34380030dae32ac36e80250b9209fc00b81fd018e00342f7802c802f00f4002866d00061b5c25f8884801b001c012804d000a172401a803100061f04343800d0d1a0e3431d8ee90376031c02181170cc6035c3b1868f0bca194c3ec80171fb2497418a826508421f6c268870509021eac9668378807b0014006868d191219b2012c031000a19b40068024806b0014336800d0d1a001c34380030dae116c31d87c1071a1b7433f87e719120c6423e82a107a61af2018c005000610c43364003800a000c18e402d8cce182200bc1bb1fae1212001c785000a001c343800d0d1a0e34336863b0dba000400b86b7004e17bc403800307ee1a1432987f91d4e198c139925d006217247f68ecd09ea256c39f802d042100c6002800d00061a143368025804a2222001c005000e1a1c006868d0c76005c0008027100e17bc3368c890f0a0e3436e83b90dc2028461d89d904aa09c4150884f12ce253c4ab803d0ca600c42e48229000624a4172842d09b227743de9094800717bc00180b70aca1932018c001004e1e1412c8035006100f600083b9029d00c600386870d1a201c1c686dd0d961f6c19c803113ba199c2ce4035800201cc6878df4804f00d405880fe802f00043c280050cda19fc073809b002e1a14444842107b603c4046857102b9005e002866d000e1a1c006868d0cfe1f9c60a8c890f0a039c1c6863b0dba000437080a1021a09b412a82a10c22248c4a780170b9208a41ee82211cb207f416589ee802f1a3412c83fd0fb620ba006c005063a001401386d700c618ec03388b7001a17bc00b85c91cde32ac13f803d008a1b2a01ec0050bde1adc00386870c761b7419c833b1a2e14fc3298667064a177c1088f3f0cc5005e45b8016801b22dc35b80050f821b5c003863b007a005c36580dd0b9240f4655827f0d1e001c34386dd0ca61f6471d853f0a8605bc063800c80cf001401386d708de19b436e8001077219fc04480050c76009c36b8cab0cfe018c33680070d0e1b7401e86cb05ea35ec18c8805103e172413f81fd0ce206f435e4027800a009c18e403d8002020c014803c804f018c00080d90106001400386870ff2009c45b80ff00ca011400a86cb049e345c329814b0e7d018e002868500ce018c36b80051b4219b2033c0050639018e0008005010619b40038687004e22dc07f80450d96345c031865280cb22dc06c808300f603a2031c005000222dc02286cb010603fc2f7863b0dc2213c19c80070d0e201c81e87850dba30ec21e8d7b0542059418986590cce13640ef81a50e9a198a022c001010600f4221817c804f1e14002866d0c7619fc0738066804b108407b87da800b00141b0819f004e001200cc6950609005e0008083000e1d940b9807b065e1bbc2058c77021e051c40185a0802b1b9c00c4005804a16e43328007002e00942dc801523c20f8c002800100c601143c183b5169603e405d80c103fe38048328b62808b11bc00a80250b7247840ba89c100020ee4022406382c20004003878301f21574052824d08aa0de201ec0070002447490c80e30176490c06040258f0a00940028017002a00f4031806500d621b443583e30002001c03a40658002005c032886d07c601a4348875f014901a60008dcd01de01a417792ea80d300040038dcd01de371c24685770b7a171c36f85a50c6d) (ReplayFast.packedGroup 6 0x335427d401f8006000400385d70cde3a9c2dc40058002304400185d70cde0d8400240118002001c0718011116e065c04e816d010a44643c680a70bf20134207823100761be2008c00100060c6c00385d71e3e15fc297830a8013001c0398d44800f036c00080070022229400f8013036a0dfc1af800909f60c6c02d800106c217d42e9837f0afe06d42fc87470042451c08285750002000c2e9837f10da0fbc1f88bd506760ce42ef8c948043000c33283e910e1007e00180010012174c0038011114a25ac8a383e9002606d443640118006000400383610bae197c00981b510d5002606d800106fe001c00981b5001213ec00886a90aea0d7c01786d5085217e4070822f070605ac00085751456451a008c001001213ec1bf8007002615fc374801f002204140ad84110ae900460008003182206d42bf83610022451a00fc001000e0d840048013036a0dfc1af84fb0bea15fc374805d012e0544229400988e2001e06d8001040a22140008003000e081400f866500120ee42e9837f0fde1fc464482531212048200fc00106fe081400385d30012007c2bf8c891876008426b82a08043000c01085b90006304433b86790421008600180010ba6273c18d401f8002009c00d40178bde109200ac5d30bae006c09840098002081400385d31986451a003c001063608141bf8007001222dc00b801f0bf21d1c01080150afe008c0124015800213ec677851d116e008c2ba841101b2179404188b700923a34087801d0b96170c00a8c0f00de058a011c08301c6110c0b49219223a12b42579243017605fa010c001000e002400b801f040a008400080030bde1994212402180020dfc18d85f90e8e00842bf8023004b351c2ba402381c604a2010c08307a9007e0008083116e0814032817d0746348200bc0010012001c1bf831b0dc2451c2f780170bf2007c27d8cef0a3a008c012802108a50096000820509f60dfc18d87470bde10a40c180250c2a14148958e4f1e8a037a012c00106fe13ec102831b030617bc37087ef0fe2213c19e80df1c9d00862f288b700423a32011c0011822000c1bf831b0bde199437082050afe06d41d184748043035407188b700422e540c2806101a23f0406085c3111d008607181790b321e8200fc001002e001c2f7800906fe0c6c37084530002000c18d85ef0cca038c0948020802f00046088003000e17bc3329147001222dc1bf831b0dc201ec197801709f633bc00f851d047a103c7d987e31a0211d42bf4017802e007a010c0010325007e00085ef06361b842294017865e01ec45b840f031500260008007040a11bc0008c110006032c2eb400780020dfc18d8205000e0024013857f002e15d400f8e930bf1007e04188b700f631dc0524017804e020c45b80e303f100260008009000e0dfc18d86e10d1e225c27d4009982200048a3800706fe0c6c10280170afe06d41d180090bf21d1c34784fb0bda0802004cc110002038c042914706360afc27d85ed1c0e080428e8741073e007c0a6859b014a293c2ae8008803f0e7c7d988b701c60cbc207808502da065c33e818500c2051c5dc812b2036317c36c854c802f05b40cb88b70d2a029c118400d8b72000a003c0011822000c2eb866f000b11bc199820480071544000c005063a036c0028001001a004c08286cb004a001c40083610d0e000c1bb863b0e9e198c68b878b0ca5003606d800d004a001400183770c761d3c33181ed0fbd003606d800d000a0004012863d0cda020c23786dd00060ee41bb863b0e9e198c180867f0112039a006c0db0002009431e800500060ee41bb863b0562207c17a400581b6001400180010c7e00341b0816b0026117400b400d800a000c0a185270c7e0cd4006807d003e323443685b9002e05d4332868f180a008401e813b07de2c6c5a4845b0361008601280030e820b4a00fc0050006001c012800d00fa050c31f804d191a16e43328019002f000c59c8751151d00360028003066a050c31f8025000e3a9c00b89f9001a04cc05a8751230e208200bc0050006001c012863f02863a9c19a846f00b238dc006801f0069001606d800506c2008400185d10cca16e40128001005601040418dcc800b036c0108007000a01f400b802310da16e40cf81750cde47d45b48b5d15f62cfc1f7845b0d1e06c45904023800e1e5a00bc0210006001c01280050ba21d0400080830b7219943c1869501f202ec09b81590a1e1a4495140058042000c2e880250172001401180171da2199479e86fd208d005e01280b900420a1400b4023892a2d42002c001077211bc01190290cca2f3c7e4886b1e7a05c40024023804a000407580368043036c1438023033e008c0108007004a000c07e898106b200a4753813d006235dc332800d0a523cf2014c785004a1c7400383f706b2021c5368d77001a00b2011c021000e000c014807d004604f4018838d0b7221b40ca86770cf20fbc34791f503fa00e43dd8003025e0394216874f110e010c5a44039848e0092011c02900fa0084003802504b21c74001852703da0d642dc886d07c605d48fa80390cee00f41f7805f12ca1d5c0228b6315a61abc3718e3b207a008c2ef8708808b001c8fa81348087322425f403d800e0d642dc867723ea01f44368175004a1c7400083b915ea29a455e8aef15f214dc07085ed0dc6))) (q (q (ReplayFast.packedGroup 4 0x10841b08205000a174c0038009001a008c8a381b50afe0c6c4e7886d080a14cc1f185ab0ad20f6c14d92430102093400740238776000a006c001000600142e980110032001c0138309228e415400387f90f4214947b0880880170004001801106c200142e98007001618a400687f9004e451c011829720aa1e8a011c0030002174c8a383e9018a0f1a006c0010006174c18d857f001a19dc33c89cf182200b2005c0010032002c00880050046002437c85f88047001c02583610ff22604013869100a2186c04f80f503a205044de8375172a092c35180cc8017000c0008361002200142e982050636001c0058109004600a42bf800d00060d8433b86790002304400185d30056273c0fe402d83fa00ae00085d3040a010c1ae40298002000c2e98027004b33dc8a340238002001c3b18631009603cc3b08119228e07440498d2b0a1e2e6a00cc68f0023000c0008015000b00041b082050022001401184fb004a10a400c804f005217e401580270df100ae000857507064a4c8a34029916e001c3b2832f02f608ec4224019804a001400380ad0052013400c4029800a001c11d8fb2804b000c0008005116e0c6c0038049007e17e4012851d0ea6029c0af80d30202178c34a8239046218e408140258092179401988530149008e34780048043) (ReplayFast.packedGroup 3 0xc2eb800b1b260012006c003000200143328007001a0c9400b400d8002001418d85d7003e014c28e400b88de00040018c11001206cc00982050aea00143328148801300240028ed10005002600180010012174c00381b31302006c084857d00063f9c00240098006002476880048013000c000800703660bc42be80050cca0084000800703660bc428e831b000a026402985d6800b000400c84fb001610a40048575000a0d641b085d3040a004418d9293228e009c2bf802b0045002600080090bf2003437c800106c2081400285d3191200342bf831b001e0a74011c0031822273c319840503f9003e00080031822)) (q (ReplayFast.packedGroup 2 0x92004c001000a174c004857511e20812003c00300020054002c0030002001433280170002003427d80090aea1044000800f0c72002c2f28007000a003427d88b700120124019801d10a63edc50d80c50da2020c087400f8002003427d800b001215d420888b7000e1fe43b18a0b009221cc0aa400b8002) (ReplayFast.packedGroup 0 0x3000216c2001c0db0006000400285d3000e0024009816b036a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h42 h44 h56 h58 h59 h61 h64 h106 h111 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z846,Z3965,Z846,Z846⟩,Z1512,(R u42 Z2124 42)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3208 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,(R Z4032 u26 26),Z987,Z987⟩,(R (R Z1611 u64 64) u160 160),Z2359⟩,⟨⟨Z519,Z3427,Z519,Z519⟩,⟨(R u71 Z1142 71),Z4101,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1758,Z2560⟩,⟨⟨(R u70 Z670 70),Z3896,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1382,Z1905,Z2697⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2889,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3981,Z896,Z896⟩,Z1534,(R u111 Z2214 111)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3296,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,(R Z4049 u26 26),Z1032,Z1032⟩,Z1628,(R u111 Z2419 111)⟩,⟨⟨Z555,Z3524,Z555,Z555⟩,⟨Z1193,(R Z4128 u56 56),Z1193,Z1193⟩,Z1795,Z2606⟩,⟨⟨(R u71 Z720 71),Z3913,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1409,(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,Z2908,Z141,Z141⟩,⟨Z929,Z3999,Z929,Z929⟩,Z1555,Z2276⟩,⟨⟨Z421,Z3317,Z421,Z421⟩,⟨(R u6 Z1063 6),Z4067,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176)⟩,⟨⟨Z596,Z3613,Z596,Z596⟩,⟨(R Z1237 u26 26),Z4144,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1832,Z2647⟩,⟨⟨Z758,(R Z3931 u56 56),Z758,Z758⟩,Z1434,(R u71 Z1997 71),Z2781⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 Z3089 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4015,Z957,Z957⟩,Z1579,Z2333⟩,⟨⟨Z484,Z3376,Z484,Z484⟩,⟨(R u70 Z1099 70),Z4084,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u42 Z1710 42),(R u57 Z2490 57)⟩,⟨⟨Z633,Z3749,Z633,Z633⟩,⟨(R (R Z1346 u59 59) u155 155),Z4160,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1869,Z2678⟩,⟨⟨Z789,(R Z3947 u26 26),Z789,Z789⟩,(R (R Z1480 u89 89) u125 125),Z2049,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z866 u26 26),Z3969,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1517,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z4036,Z995,Z995⟩,Z1615,Z2371⟩,⟨⟨Z526,Z3446,Z526,Z526⟩,⟨(R u71 Z1150 71),Z4106,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3901,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1392,(R u6 Z1918 6),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2893,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3985,Z902,Z902⟩,Z1539,Z2257⟩,⟨⟨Z368,Z3300,Z368,Z368⟩,⟨Z1039,(R Z4054 u26 26),Z1039,Z1039⟩,Z1633,(R u111 Z2424 111)⟩,⟨⟨Z559,Z3553,Z559,Z559⟩,⟨Z1200,Z4132,Z1200,Z1200⟩,Z1800,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u111 (R u71 Z727 71) 111),Z3919,(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1413,Z1952,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,(R u57 Z2926 57),Z164,Z164⟩,⟨Z937,Z4003,Z937,Z937⟩,Z1564,(R (R (R Z2300 u47 47) u61 61) u173 173)⟩,⟨⟨(R Z442 u26 26),Z3321,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u6 Z1071 6),Z4071,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),(R u111 Z2464 111)⟩,⟨⟨Z609,Z3642,Z609,Z609⟩,⟨(R u122 Z1313 122),Z4148,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1839,Z2655⟩,⟨⟨Z766,Z3935,Z766,Z766⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2003 71),Z2785⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3178,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u148 148),Z4019,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1584,Z2337⟩,⟨⟨Z495,Z3384,Z495,Z495⟩,⟨Z1105,Z4088,Z1105,Z1105⟩,Z1725,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z642 6),Z3811,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1354,(R Z4164 u56 56),Z1354,Z1354⟩,Z1880,Z2682⟩,⟨⟨(R u1 Z798 1),Z3951,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,Z2061,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3973,Z876,Z876⟩,Z1522,Z2170⟩,⟨⟨(R u71 Z312 71),Z3246,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4041,Z1001,Z1001⟩,Z1620,(R u111 Z2410 111)⟩,⟨⟨Z530,Z3473,Z530,Z530⟩,⟨(R u71 Z1156 71),Z4110,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1777,(R u122 Z2582 122)⟩,⟨⟨(R u7 Z688 7),Z3905,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1396 u26 26),(R u6 Z1924 6),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3989,Z913,Z913⟩,Z1544,Z2267⟩,⟨⟨(R u1 Z379 1),Z3306,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,(R Z4058 u26 26),Z1048,Z1048⟩,Z1637,(R u111 Z2432 111)⟩,⟨⟨Z574,Z3560,Z574,Z574⟩,⟨Z1210,(R Z4136 u56 56),Z1210,Z1210⟩,(R (R Z1820 u44 44) u164 164),Z2630⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,Z1423,(R u7 Z1968 7),Z2760⟩⟩,⟨⟨⟨Z190,(R u122 (R u121 Z2973 121) 122),Z190,Z190⟩,⟨Z947,(R Z4007 u56 56),Z947,Z947⟩,Z1569,(R u111 Z2306 111)⟩,⟨⟨Z459,Z3351,Z459,Z459⟩,⟨(R u6 Z1077 6),Z4075,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R u111 Z2469 111)⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,⟨Z1322,Z4152,Z1322,Z1322⟩,Z1848,Z2662⟩,⟨⟨Z772,Z3939,Z772,Z772⟩,Z1456,Z2022,Z2790⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z4024,Z978,Z978⟩,Z1589,(R u42 Z2342 42)⟩,⟨⟨Z503,Z3390,Z503,Z503⟩,⟨(R u7 Z1118 7),Z4093,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1744 u106 106),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3820,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1370 u89 89) u123 123),Z1886,Z2686⟩,⟨⟨(R u1 Z806 1),Z3955,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R u57 (R u42 Z2072 42) 57),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2856,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3977,Z886,Z886⟩,Z1530,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3292,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z4045,Z1013,Z1013⟩,Z1624,(R u111 Z2414 111)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3501,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1174,Z4124,Z1174,Z1174⟩,Z1784,(R u122 Z2587 122)⟩,⟨⟨(R u7 Z700 7),Z3909,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,(R u70 Z1940 70),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z3995,Z924,Z924⟩,Z1549,(R Z2272 u106 106)⟩,⟨⟨(R u65 Z396 65),Z3311,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),(R Z4062 u26 26),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),Z2450⟩,⟨⟨Z578,Z3598,Z578,Z578⟩,⟨(R u57 Z1231 57),Z4140,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1827,(R Z2643 u113 113)⟩,⟨⟨Z749,Z3927,Z749,Z749⟩,Z1428,(R u71 Z1988 71),Z2771⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 (R u121 Z2979 121) 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z4011,Z951,Z951⟩,Z1573,Z2329⟩,⟨⟨Z477,Z3359,Z477,Z477⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u42 Z1701 42),Z2474⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,⟨Z1336,Z4156,Z1336,Z1336⟩,Z1852,Z2674⟩,⟨⟨Z781,Z3943,Z781,Z781⟩,(R (R Z1476 u89 89) u125 125),Z2040,Z2794⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u122 Z3197 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,(R Z4028 u56 56),Z982,Z982⟩,Z1601,(R u42 Z2348 42)⟩,⟨⟨Z510,Z3417,Z510,Z510⟩,⟨(R u7 Z1127 7),Z4097,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2548⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1374 u89 89) u123 123),Z1895,Z2692⟩,⟨⟨(R u65 Z824 65),Z3961,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,(R u57 Z2080 57),Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2838,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3966,Z849,Z849⟩,Z1513,(R u42 Z2126 42)⟩,⟨⟨(R u71 Z301 71),Z3211,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z989,Z4033,Z989,Z989⟩,(R (R Z1612 u64 64) u160 160),Z2363⟩,⟨⟨Z521,Z3441,Z521,Z521⟩,⟨(R u71 Z1144 71),Z4103,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3897,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1383,(R u6 Z1912 6),Z2699⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2890,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z897,Z3982,Z897,Z897⟩,Z1535,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3297,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,(R Z4050 u26 26),Z1034,Z1034⟩,Z1629,(R u111 Z2420 111)⟩,⟨⟨Z556,Z3545,Z556,Z556⟩,⟨Z1194,Z4129,Z1194,Z1194⟩,Z1797,Z2613⟩,⟨⟨(R u111 (R u71 Z721 71) 111),Z3914,(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,Z1410,(R u70 Z1949 70),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,Z2909,Z161,Z161⟩,⟨Z931,Z4000,Z931,Z931⟩,Z1561,Z2283⟩,⟨⟨(R u42 Z425 42),Z3318,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u6 Z1065 6),Z4068,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1658 1),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z599,Z3632,Z599,Z599⟩,⟨(R u122 Z1308 122),Z4145,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1835,Z2649⟩,⟨⟨Z760,(R Z3932 u56 56),Z760,Z760⟩,Z1439,(R u111 (R u71 Z1999 71) 111),Z2782⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 Z3091 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z958,(R Z4016 u26 26),Z958,Z958⟩,Z1581,(R u42 Z2334 42)⟩,⟨⟨Z486,Z3378,Z486,Z486⟩,⟨(R u70 Z1100 70),Z4085,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1716,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4161,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R Z1874 u5 5),Z2679⟩,⟨⟨Z790,(R Z3948 u26 26),Z790,Z790⟩,Z1481,Z2051,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z870 u26 26),Z3970,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1518,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z4038,Z998,Z998⟩,Z1616,(R Z2380 u106 106)⟩,⟨⟨Z527,Z3469,Z527,Z527⟩,⟨(R u71 Z1152 71),Z4107,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z679 70),Z3902,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1393,(R u6 Z1920 6),Z2706⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2896,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z903,Z3986,Z903,Z903⟩,Z1540,Z2258⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,(R Z4055 u26 26),Z1041,Z1041⟩,Z1634,(R u111 Z2425 111)⟩,⟨⟨Z560,Z3555,Z560,Z560⟩,⟨Z1202,Z4133,Z1202,Z1202⟩,Z1805,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3920,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,Z1958,Z2753⟩⟩,⟨⟨⟨Z187,(R u57 Z2927 57),Z187,Z187⟩,⟨Z939,Z4004,Z939,Z939⟩,Z1565,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z448,Z3323,Z448,Z448⟩,⟨(R u6 Z1073 6),Z4072,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),(R u111 Z2465 111)⟩,⟨⟨Z610,Z3644,Z610,Z610⟩,⟨(R u122 Z1314 122),(R Z4149 u56 56),(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1841,Z2656⟩,⟨⟨Z768,Z3936,Z768,Z768⟩,(R (R Z1452 u61 61) u157 157),(R u111 (R u71 Z2004 71) 111),Z2786⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u148 148),Z4020,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1585,Z2339⟩,⟨⟨Z496,Z3385,Z496,Z496⟩,⟨Z1110,Z4089,Z1110,Z1110⟩,Z1731,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3816,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1356,Z4165,Z1356,Z1356⟩,Z1881,Z2683⟩,⟨⟨(R u1 Z800 1),Z3952,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1490,Z2062,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3974,Z880,Z880⟩,Z1523,Z2185⟩,⟨⟨(R u71 Z313 71),(R u111 Z3247 111),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z4042,Z1002,Z1002⟩,Z1621,(R u111 Z2411 111)⟩,⟨⟨Z532,Z3491,Z532,Z532⟩,⟨Z1158,Z4111,Z1158,Z1158⟩,Z1778,Z2583⟩,⟨⟨(R u7 Z691 7),Z3906,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,(R u6 Z1925 6),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3990,Z916,Z916⟩,Z1545,Z2268⟩,⟨⟨(R u1 Z382 1),Z3307,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),(R (R Z4059 u26 26) u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,(R u111 Z2433 111)⟩,⟨⟨Z575,Z3581,Z575,Z575⟩,⟨Z1212,Z4137,Z1212,Z1212⟩,(R (R Z1823 u44 44) u164 164),Z2639⟩,⟨⟨Z742,Z3924,Z742,Z742⟩,Z1425,(R u7 Z1971 7),Z2761⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z948,(R Z4008 u56 56),Z948,Z948⟩,Z1570,Z2311⟩,⟨⟨(R Z469 u106 106),Z3352,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R Z1079 u150 150),Z4076,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u42 Z1695 42),(R u111 Z2470 111)⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,⟨Z1327,Z4153,Z1327,Z1327⟩,Z1849,Z2663⟩,⟨⟨Z775,Z3940,Z775,Z775⟩,Z1457,(R Z2034 u56 56),Z2791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z4025,Z979,Z979⟩,Z1590,Z2343⟩,⟨⟨Z504,Z3412,Z504,Z504⟩,⟨(R u7 Z1120 7),Z4094,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1745 u106 106),Z2541⟩,⟨⟨(R u6 Z651 6),Z3823,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1371 u89 89) u123 123),Z1889,Z2689⟩,⟨⟨(R u1 Z808 1),Z3956,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1502 u26 26),(R u57 (R u42 Z2074 42) 57),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2857,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z3978,Z892,Z892⟩,Z1531,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3293,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z4046,Z1022,Z1022⟩,Z1625,(R u111 Z2415 111)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3517,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R Z1186 u56 56),Z4125,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1786,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z703 7),Z3910,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,(R u70 Z1941 70),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2905,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z3996,Z925,Z925⟩,Z1550,(R Z2273 u106 106)⟩,⟨⟨(R u65 Z399 65),Z3312,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z4063,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1647 1),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176)⟩,⟨⟨Z579,Z3602,Z579,Z579⟩,⟨(R u57 Z1232 57),Z4141,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z751,Z3928,Z751,Z751⟩,Z1429,(R u71 Z1991 71),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R u121 Z2981 121) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z4012,Z952,Z952⟩,Z1575,(R u42 Z2330 42)⟩,⟨⟨Z478,Z3372,Z478,Z478⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u42 Z1704 42),Z2475⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1339,Z4157,Z1339,Z1339⟩,Z1860,Z2675⟩,⟨⟨Z784,Z3944,Z784,Z784⟩,(R (R Z1477 u89 89) u125 125),Z2043,Z2800⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u122 Z3201 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z983,Z4029,Z983,Z983⟩,(R Z1608 u160 160),Z2353⟩,⟨⟨Z512,Z3422,Z512,Z512⟩,⟨(R u7 Z1129 7),(R Z4098 u56 56),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,Z2551⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1375,(R Z1900 u69 69),Z2693⟩,⟨⟨(R u65 Z830 65),Z3962,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,(R u57 Z2081 57),Z2834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2839,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z852,Z3967,Z852,Z852⟩,Z1514,(R u42 Z2135 42)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z4034,Z990,Z990⟩,(R (R Z1613 u64 64) u160 160),Z2365⟩,⟨⟨Z522,Z3443,Z522,Z522⟩,⟨(R u71 Z1146 71),Z4104,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3898,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1384,(R u6 Z1914 6),Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2891,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,(R Z3983 u26 26),Z898,Z898⟩,Z1537,Z2254⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3298,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,(R Z4051 u26 26),Z1035,Z1035⟩,Z1630,(R u111 Z2421 111)⟩,⟨⟨Z557,Z3546,Z557,Z557⟩,⟨Z1196,Z4130,Z1196,Z1196⟩,Z1798,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3915,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1411,(R u70 Z1950 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z162,Z2910,Z162,Z162⟩,⟨Z933,Z4001,Z933,Z933⟩,Z1562,(R (R (R Z2297 u47 47) u61 61) u173 173)⟩,⟨⟨(R u42 Z428 42),Z3319,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u6 Z1067 6),Z4069,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),(R u111 Z2462 111)⟩,⟨⟨(R Z601 u5 5),Z3633,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u122 Z1310 122),Z4146,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1836,Z2650⟩,⟨⟨Z761,Z3933,Z761,Z761⟩,Z1440,(R u71 Z2000 71),Z2783⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 Z3093 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z4017,Z963,Z963⟩,Z1582,(R u42 Z2335 42)⟩,⟨⟨Z490,Z3380,Z490,Z490⟩,⟨(R u70 Z1102 70),(R Z4086 u56 56),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1720,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z638 6),Z3800,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1348 u59 59) u155 155),(R Z4162 u56 56),(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R Z1875 u5 5),Z2680⟩,⟨⟨Z792,Z3949,Z792,Z792⟩,Z1483,Z2054,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2844,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,(R Z3971 u56 56),Z873,Z873⟩,Z1519,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3237 u47 47) u59 59) u61 61) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z4039,Z999,Z999⟩,Z1617,(R Z2381 u106 106)⟩,⟨⟨Z528,Z3470,Z528,Z528⟩,⟨(R u71 Z1153 71),Z4108,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1774,(R u122 Z2578 122)⟩,⟨⟨Z682,Z3903,Z682,Z682⟩,Z1394,(R u6 Z1921 6),Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3987,Z905,Z905⟩,Z1541,Z2259⟩,⟨⟨(R u1 Z373 1),Z3304,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,(R Z4056 u26 26),Z1043,Z1043⟩,Z1635,(R u111 Z2427 111)⟩,⟨⟨Z564,Z3557,Z564,Z564⟩,⟨Z1204,Z4134,Z1204,Z1204⟩,Z1806,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z3921,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,Z1415,(R u7 Z1962 7),Z2758⟩⟩,⟨⟨⟨Z188,(R u57 Z2928 57),Z188,Z188⟩,⟨Z942,Z4005,Z942,Z942⟩,Z1566,(R (R (R Z2302 u47 47) u61 61) u173 173)⟩,⟨⟨Z450,Z3327,Z450,Z450⟩,⟨(R u6 Z1074 6),(R Z4073 u56 56),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),(R u111 Z2467 111)⟩,⟨⟨Z612,Z3645,Z612,Z612⟩,⟨(R u122 Z1315 122),Z4150,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1846,Z2657⟩,⟨⟨Z769,Z3937,Z769,Z769⟩,(R (R Z1453 u61 61) u157 157),Z2011,Z2787⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u148 148),Z4022,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1586,(R u42 Z2340 42)⟩,⟨⟨Z500,Z3386,Z500,Z500⟩,⟨(R u7 Z1113 7),Z4090,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1742,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3817,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1365,Z4166,Z1365,Z1365⟩,Z1883,Z2684⟩,⟨⟨(R u1 Z802 1),Z3953,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,(R u57 (R u42 Z2067 42) 57),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3975,Z882,Z882⟩,Z1528,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u111 Z3257 111),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z4043,Z1003,Z1003⟩,Z1622,(R u111 Z2412 111)⟩,⟨⟨Z538,Z3495,Z538,Z538⟩,⟨Z1163,Z4112,Z1163,Z1163⟩,Z1780,(R u122 Z2584 122)⟩,⟨⟨(R u7 Z694 7),(R Z3907 u26 26),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,(R u70 Z1935 70),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z3991,Z919,Z919⟩,Z1546,Z2269⟩,⟨⟨(R u1 Z383 1),Z3308,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),(R Z4060 u26 26),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,(R u111 Z2434 111)⟩,⟨⟨Z576,Z3582,Z576,Z576⟩,⟨Z1213,Z4138,Z1213,Z1213⟩,(R (R Z1824 u44 44) u164 164),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z745,Z3925,Z745,Z745⟩,Z1426,(R u7 Z1974 7),Z2762⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 (R u121 Z2976 121) 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z4009,Z949,Z949⟩,Z1571,(R u111 Z2317 111)⟩,⟨⟨(R Z472 u106 106),Z3353,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1086 70),Z4077,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,(R u111 Z2471 111)⟩,⟨⟨Z619,Z3665,Z619,Z619⟩,⟨Z1328,(R Z4154 u56 56),Z1328,Z1328⟩,Z1850,Z2667⟩,⟨⟨Z777,Z3941,Z777,Z777⟩,Z1462,(R Z2035 u56 56),Z2792⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3195 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z4026,Z980,Z980⟩,Z1595,Z2345⟩,⟨⟨Z506,Z3413,Z506,Z506⟩,⟨(R u7 Z1122 7),Z4095,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,Z2542⟩,⟨⟨(R u6 Z653 6),Z3824,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1372 u89 89) u123 123),Z1890,Z2690⟩,⟨⟨(R Z814 u145 145),Z3959,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1506 u26 26),(R u57 Z2076 57),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2858,Z35,Z35⟩,⟨Z894,Z3979,Z894,Z894⟩,Z1532,(R u111 Z2203 111)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3294,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z4047,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,(R u111 Z2416 111)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3519,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R Z1187 u56 56),Z4126,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1789,Z2594⟩,⟨⟨(R u71 Z714 71),Z3911,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1407,(R u70 Z1944 70),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,Z3997,Z926,Z926⟩,Z1552,Z2274⟩,⟨⟨(R u65 Z405 65),Z3313,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4064,Z1057,Z1057⟩,(R u1 Z1649 1),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176)⟩,⟨⟨Z580,Z3610,Z580,Z580⟩,⟨(R u57 Z1234 57),Z4142,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1830,(R Z2645 u123 123)⟩,⟨⟨Z752,Z3929,Z752,Z752⟩,Z1430,(R u111 (R u71 Z1993 71) 111),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 (R Z2998 u106 106) 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z4013,Z953,Z953⟩,Z1576,Z2331⟩,⟨⟨Z480,Z3373,Z480,Z480⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2476⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z4158 u56 56),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1863,Z2676⟩,⟨⟨Z786,Z3945,Z786,Z786⟩,(R Z1478 u125 125),Z2045,Z2801⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u122 Z3202 122),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z984,Z4030,Z984,Z984⟩,(R (R Z1609 u64 64) u160 160),Z2357⟩,⟨⟨Z513,Z3424,Z513,Z513⟩,⟨(R u7 Z1130 7),Z4099,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,Z2553⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1380,(R Z1901 u69 69),Z2694⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3963,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,(R u57 Z2083 57),Z2835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3968,Z858,Z858⟩,Z1516,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z993,Z4035,Z993,Z993⟩,Z1614,Z2369⟩,⟨⟨Z525,Z3445,Z525,Z525⟩,⟨(R u71 Z1148 71),Z4105,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3900,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1385,(R u6 Z1915 6),Z2701⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2892,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,(R Z3984 u26 26),Z900,Z900⟩,Z1538,Z2256⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3299,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,(R Z4053 u26 26),Z1037,Z1037⟩,Z1631,(R u111 Z2422 111)⟩,⟨⟨Z558,Z3550,Z558,Z558⟩,⟨Z1198,Z4131,Z1198,Z1198⟩,Z1799,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3916,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,Z2911,Z163,Z163⟩,⟨Z935,Z4002,Z935,Z935⟩,Z1563,(R (R (R Z2299 u47 47) u61 61) u173 173)⟩,⟨⟨(R u42 Z434 42),Z3320,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u6 Z1069 6),Z4070,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1661 u161 161),(R u111 Z2463 111)⟩,⟨⟨(R Z602 u5 5),Z3641,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,Z4147,Z1312,Z1312⟩,Z1837,Z2651⟩,⟨⟨Z763,Z3934,Z763,Z763⟩,(R (R Z1450 u61 61) u157 157),(R u111 (R u71 Z2002 71) 111),Z2784⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3158,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u148 148),Z4018,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1583,(R u42 Z2336 42)⟩,⟨⟨Z493,Z3382,Z493,Z493⟩,⟨(R u70 Z1103 70),Z4087,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1722,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z641 6),Z3810,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1353,(R Z4163 u56 56),Z1353,Z1353⟩,(R Z1876 u5 5),Z2681⟩,⟨⟨(R u1 Z795 1),Z3950,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,Z2059,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2845,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,(R Z3972 u56 56),Z875,Z875⟩,Z1520,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),(R u111 Z3245 111),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4040,Z1000,Z1000⟩,Z1618,(R u111 Z2409 111)⟩,⟨⟨Z529,Z3472,Z529,Z529⟩,⟨(R u71 Z1155 71),(R Z4109 u56 56),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1775,(R u122 Z2581 122)⟩,⟨⟨Z686,Z3904,Z686,Z686⟩,Z1395,(R u6 Z1923 6),Z2710⟩⟩,⟨⟨⟨Z88,Z2898,Z88,Z88⟩,⟨Z907,Z3988,Z907,Z907⟩,Z1543,Z2266⟩,⟨⟨(R u1 Z376 1),Z3305,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,(R Z4057 u26 26),Z1045,Z1045⟩,Z1636,(R u111 Z2430 111)⟩,⟨⟨Z566,Z3559,Z566,Z566⟩,⟨Z1207,Z4135,Z1207,Z1207⟩,Z1812,Z2627⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z3922,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,Z1418,(R u7 Z1965 7),Z2759⟩⟩,⟨⟨⟨Z189,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z189,Z189⟩,⟨Z945,Z4006,Z945,Z945⟩,Z1567,(R u111 Z2304 111)⟩,⟨⟨Z453,Z3328,Z453,Z453⟩,⟨(R u6 Z1076 6),Z4074,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1687 u105 105) u113 113),(R u111 Z2468 111)⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,⟨(R Z1316 u89 89),Z4151,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1847,Z2661⟩,⟨⟨Z771,Z3938,Z771,Z771⟩,(R (R Z1454 u61 61) u157 157),Z2016,Z2788⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u148 148),Z4023,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1587,(R u42 Z2341 42)⟩,⟨⟨Z501,Z3388,Z501,Z501⟩,⟨(R u7 Z1116 7),Z4092,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1743 u106 106),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z3818,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1369 u89 89),Z4167,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z1884,Z2685⟩,⟨⟨(R u1 Z804 1),Z3954,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,(R u57 (R u42 Z2070 42) 57),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3976,Z884,Z884⟩,Z1529,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171)⟩,⟨⟨Z315,(R (R Z3259 u123 123) u125 125),Z315,Z315⟩,⟨Z1004,(R Z4044 u56 56),Z1004,Z1004⟩,Z1623,(R u111 Z2413 111)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3500,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1168,Z4123,Z1168,Z1168⟩,Z1783,Z2586⟩,⟨⟨(R u7 Z697 7),(R Z3908 u26 26),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,(R u70 Z1938 70),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z3992,Z921,Z921⟩,Z1547,(R Z2270 u106 106)⟩,⟨⟨(R u1 Z385 1),Z3310,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),(R Z4061 u26 26),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,Z2435⟩,⟨⟨Z577,Z3586,Z577,Z577⟩,⟨(R u57 Z1229 57),Z4139,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1825 u44 44) u164 164),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z746,Z3926,Z746,Z746⟩,Z1427,(R u7 Z1977 7),Z2770⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 (R u121 Z2977 121) 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z4010,Z950,Z950⟩,Z1572,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z474,Z3357,Z474,Z474⟩,⟨(R u70 Z1089 70),Z4078,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u42 Z1698 42),Z2472⟩,⟨⟨Z622,Z3670,Z622,Z622⟩,⟨Z1334,Z4155,Z1334,Z1334⟩,Z1851,(R Z2670 u56 56)⟩,⟨⟨Z778,Z3942,Z778,Z778⟩,Z1468,Z2038,Z2793⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u122 Z3196 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z4027,Z981,Z981⟩,Z1599,(R u42 Z2346 42)⟩,⟨⟨Z507,Z3415,Z507,Z507⟩,⟨(R u7 Z1126 7),Z4096,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1748,Z2547⟩,⟨⟨(R Z656 u142 142),Z3825,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1373 u123 123),Z1892,Z2691⟩,⟨⟨(R u65 Z821 65),Z3960,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1507 u26 26),(R u57 Z2078 57),(R Z2831 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2886,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z895,Z3980,Z895,Z895⟩,Z1533,Z2205⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3295,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),(R Z4048 u26 26),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,(R u111 Z2418 111)⟩,⟨⟨Z554,Z3522,Z554,Z554⟩,⟨Z1191,Z4127,Z1191,Z1191⟩,Z1794,Z2600⟩,⟨⟨(R u71 Z717 71),Z3912,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1408,(R u70 Z1946 70),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z3998,Z928,Z928⟩,Z1553,(R Z2275 u106 106)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3316,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1060 6),Z4065,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1650 1),(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨Z590,Z3611,Z590,Z590⟩,⟨(R u57 Z1235 57),(R Z4143 u56 56),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1831,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z755,Z3930,Z755,Z755⟩,Z1431,(R u71 Z1994 71),Z2780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4014,Z954,Z954⟩,Z1578,Z2332⟩,⟨⟨Z481,Z3375,Z481,Z481⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u42 Z1707 42),Z2487⟩,⟨⟨(R Z630 u69 69),Z3743,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4159,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1866,Z2677⟩,⟨⟨Z787,Z3946,Z787,Z787⟩,(R (R Z1479 u89 89) u125 125),Z2048,Z2804⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u122 Z3203 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z4031,Z986,Z986⟩,(R (R Z1610 u64 64) u160 160),Z2358⟩,⟨⟨Z516,Z3425,Z516,Z516⟩,⟨(R u71 Z1139 71),Z4100,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,Z2554⟩,⟨⟨(R u70 Z668 70),Z3895,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1381,(R Z1902 u69 69),Z2695⟩,⟨⟨Z845,Z3964,Z845,Z845⟩,Z1511,(R u42 Z2122 42),Z2836⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
