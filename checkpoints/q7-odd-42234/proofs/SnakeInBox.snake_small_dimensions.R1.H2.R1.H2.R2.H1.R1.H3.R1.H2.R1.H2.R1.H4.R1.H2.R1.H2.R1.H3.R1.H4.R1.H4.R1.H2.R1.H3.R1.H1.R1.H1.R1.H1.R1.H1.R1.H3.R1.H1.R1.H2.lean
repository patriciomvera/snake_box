import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304224522429) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 15435874309) (lf 56627600613411) (lf 56627600613411)) (lf 95507501207548606221221916) (lf 6510157849)) (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 1187912) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1581121) (lf 1925351)) (node (node (lf 7895918115861830975622) (lf 3350935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 125356405981236) (lf 106114751766697) (lf 106114751766697)) (lf 118211393151171) (lf 1941613)) (node (node (lf 6375858207) (lf 3408241) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 136353669906516) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 132507192058031))) (node (node (node (lf 73733) (lf 141304358756543) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 10201653272) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971885) (lf 68725987057749)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 16107315312) (lf 12684992683) (lf 12684992683)) (lf 141300197728441) (lf 15906676901)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 128655075131446) (lf 3959840787) (lf 3959840787)) (lf 58829174300739) (lf 68726792429613)) (node (node (lf 35736342732825) (lf 3506553) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703145) (lf 16107913328) (lf 106115288703145) (lf 106115288703145)) (lf 131955422757008) (lf 1657386792662171728))) (node (node (node (lf 1630343) (lf 141303956250817) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218145800) (lf 14362402902) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823350956063) (lf 1135028616763637916)) (node (node (lf 46732801187861) (lf 3244331) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 10201333784) (lf 7449468971) (lf 7449468971)) (lf 11880072519325024026691) (lf 131407277777095)) (node (node (lf 2214830107) (lf 3424599) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 138550948364346) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 139104396091565)) (node (node (lf 10699336765825203077155) (lf 3506559) (lf 10699336765825203077155) (lf 10699336765825203077155)) (node (lf 34638710399027) (lf 139653278580836) (lf 34638710399027) (lf 34638710399027)) (lf 14765695124) (lf 8892402629997261095088))) (node (node (node (lf 1417349) (lf 3449251) (lf 1417349) (lf 1417349)) (node (lf 58827026554915) (lf 16912539772) (lf 58827026554915) (lf 58827026554915)) (lf 140200686117047) (lf 1004422578034032798)) (node (node (lf 1237015) (lf 3408183) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 11275075624) (lf 35737416622121) (lf 35737416622121)) (lf 117111747289283) (lf 1080992019110461608)) (node (node (lf 12684894365) (lf 3359079) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 1785928) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 69826572574767)) (node (node (lf 88253503491431971867082756) (lf 12482723845) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 104466155389082) (lf 5839167561) (lf 8523849851)))) (node (node (node (node (lf 286739) (lf 140754468700348) (lf 286739) (lf 286739)) (node (lf 56628003266595) (lf 16107044869) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187741) (lf 122610379350219)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 14362484822) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779568160) (lf 1925283)) (node (node (lf 18143619768341) (lf 3473729) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 136351522422836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1035941177349128326) (lf 62129722712109)) (node (node (lf 14966595743) (lf 3539313) (lf 14966595743) (lf 14966595743)) (node (lf 66524279021593) (lf 14362083414) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 131407411994799))) (node (node (node (lf 1122437) (lf 140754602934462) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 12080701492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401697948) (lf 68725718556749)) (node (node (lf 1812127763) (lf 3227941) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 16912621692) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545776) (lf 128108474179749)) (node (node (lf 1270031589472165906) (lf 3244363) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 31339638464533) (lf 139650191573046) (lf 31339638464533) (lf 31339638464533)) (lf 129207314784459) (lf 139104396091627)) (node (node (lf 87046200935750735069642768) (lf 3375485) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614280873) (lf 15301640288) (lf 136901614280873) (lf 136901614280873)) (lf 5839151171) (lf 1657386792661942320))) (node (node (node (lf 684626317392527492) (lf 1157564758855909568) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104447402121) (lf 1106016) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705583) (lf 69825498701903)) (node (node (lf 117108257235091) (lf 3178801) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 131951596797976) (lf 11879702699) (lf 11879702699)) (lf 13624729795) (lf 1071984270166769830)) (node (node (lf 2214830101) (lf 3277151) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947542) (lf 117660629778496) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 100344827939109294114947140) (lf 9298240007368016167084)) (node (node (lf 11476983971) (lf 1089543) (lf 11476983971) (lf 11476983971)) (node (lf 94902964506261946789871642) (lf 138553901154406) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1761367) (lf 1007699))) (node (node (node (lf 918828892453732484) (lf 3178761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 10201735192) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309471) (lf 6510338141)) (node (node (lf 47832446984211) (lf 3178809) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695672361) (lf 131952670539816) (lf 62125695672361) (lf 62125695672361)) (lf 1026932878448541828) (lf 61030211084331)) (node (node (lf 14832607389) (lf 3539303) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 15704342600) (lf 66524279136309) (lf 66524279136309)) (lf 7449747535) (lf 69826438324303)) (node (node (lf 99517145063587) (lf 589829) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 8120967255) (lf 8523833403)))) (node (node (node (node (lf 1204359) (lf 69826438225983) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 16912449541) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021045) (lf 122060556427466)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 1187936) (lf 3288703013) (lf 3288703013)) (lf 106115691421881) (lf 195720318328868)) (node (node (lf 88520954929301) (lf 3178821) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827363070096) (lf 105565330604086) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 40136939708425) (lf 68726792478797)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974297) (lf 131955757547606) (lf 101717107974297) (lf 101717107974297)) (lf 62127843418185) (lf 140203773452463))) (node (node (node (lf 1105927) (lf 141304359002353) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 12483354682) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3227943) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 98966247473176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602263833815416992) (lf 196819964190790)) (node (node (lf 102815008776339) (lf 3391821) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 117660227125306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 981897982156300482) (lf 130307900350669)) (node (node (lf 864779649745649808) (lf 3473789) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136902151184537) (lf 16643981408) (lf 136902151184537) (lf 136902151184537)) (lf 5704933397) (lf 141303419363561))) (node (node (node (lf 630801) (lf 3195139) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 15436144742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96111964126363120197550110) (lf 122610245099727)) (node (node (lf 99516339658901) (lf 3309873) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 98967321215016) (lf 11745452199) (lf 11745452199)) (lf 55530236715075) (lf 136905372803303)) (node (node (lf 6241361941) (lf 3408225) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091751) (lf 126456722931776) (lf 105015777091751) (lf 105015777091751)) (lf 15906480331) (lf 1957999)) (node (node (lf 24741763391523) (lf 10200743941) (lf 24741763391523) (lf 24741763391523)) (node (lf 94905178124557991190806554) (lf 138554169589866) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12617996332616565440534) (lf 2039929))) (node (node (node (lf 253959) (lf 3244301) (lf 253959) (lf 253959)) (node (lf 102815948431523) (lf 12080783412) (lf 102815948431523) (lf 102815948431523)) (lf 140200551833775) (lf 6510338081)) (node (node (lf 118207768879251) (lf 3391803) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494582086001678942224) (lf 100067638165556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1630279) (lf 13355992207901063725098)) (node (node (lf 2214846487) (lf 3457387) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 17046683720) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 110620845065368920025317422)) (node (node (lf 125905692598437) (lf 14362001413) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860061) (lf 8120885273) (lf 68726792364093)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 139271) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138589) (lf 120960977551514)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 15436226662) (lf 7315234853) (lf 7315234853)) (lf 141300197744825) (lf 15906709733)) (node (node (lf 828750302635278484) (lf 3342661) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3557187603) (lf 14631223350) (lf 3557187603) (lf 3557187603)) (lf 12101424440460528091144) (lf 62129722662957)) (node (node (lf 1318945) (lf 3408249) (lf 1318945) (lf 1318945)) (node (lf 136902151184567) (lf 1785952) (lf 136902151184567) (lf 136902151184567)) (lf 101553901283135817486237712) (lf 9372026984762365821102))) (node (node (node (lf 581639) (lf 141304358904001) (lf 581639) (lf 581639)) (node (lf 31339370061861) (lf 1105992) (lf 31339370061861) (lf 31339370061861)) (lf 35738356211759) (lf 139103053766813)) (node (node (lf 29138736029715) (lf 3457321) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 10201137176) (lf 4228259887) (lf 4228259887)) (lf 5570601027) (lf 1612349146650951718)) (node (node (lf 837756402579759250) (lf 3195219) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524836) (lf 126456320278586) (lf 103366442524836) (lf 103366442524836)) (lf 6241755211) (lf 139104396091621)) (node (node (lf 3422855203) (lf 3383707) (lf 3422855203) (lf 3422855203)) (node (lf 9150449853405433594008) (lf 128658162139236) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 6241820693) (lf 141303419314385))) (node (node (node (lf 9887797121271134814212) (lf 3285391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 16107233392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405471) (lf 140202699612319)) (node (node (lf 6641530511650192507012) (lf 3424565) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 11274879016) (lf 16040452263) (lf 16040452263)) (lf 55531042054213) (lf 132506789388457)) (node (node (lf 10537361557) (lf 3391845) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168982) (lf 138551351017536) (lf 104465954168982) (lf 104465954168982)) (lf 14832738501) (lf 69826572574823)) (node (node (lf 29140078370853) (lf 12080021509) (lf 29140078370853) (lf 29140078370853)) (node (lf 104466222637226) (lf 139654083887216) (lf 104466222637226) (lf 104466222637226)) (lf 14430027926) (lf 140754200363192))) (node (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 12483436602) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751548574) (lf 1892581)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (lf 56630687883331) (lf 130307900137643)) (node (node (lf 4228112411) (lf 3211631) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542169) (lf 125358553464916) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 132507192090831)) (node (node (lf 8412526037914533249156) (lf 786437) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723839311917) (lf 8120868937) (lf 14020088513050138345532))))) (node (node (node (node (node (lf 548869) (lf 139104127525053) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 15436128358) (lf 30239724216359) (lf 30239724216359)) (lf 95509714830349899919622172) (lf 8120967193)) (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 14227767313) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 35738356260913) (lf 1892547)) (node (node (lf 7896026205551489900678) (lf 3375425) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833321) (lf 126455917625396) (lf 132503030833321) (lf 132503030833321)) (lf 127008023044291) (lf 62129722712165)) (node (node (lf 10805829787) (lf 3441009) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 138552693194836) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 140203907735759))) (node (node (node (lf 172037) (lf 140203773386943) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 11274616839) (lf 127005875298467) (lf 127005875298467)) (lf 139100905971869) (lf 53332555767837)) (node (node (lf 1812111379) (lf 3359011) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 16643981329) (lf 15906218155) (lf 15906218155)) (lf 141300197728433) (lf 15369543845)) (node (node (lf 17044376608787) (lf 3424585) (lf 17044376608787) (lf 17044376608787)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (lf 1486230763086635074) (lf 110016382146554406048989228)) (node (node (lf 53330676293661) (lf 3539321) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288703129) (lf 16644784248) (lf 106115288703129) (lf 106115288703129)) (lf 5839167571) (lf 1657386792662171696))) (node (node (node (lf 40134926082057) (lf 1157564759124410608) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 1785863) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 34638576148527) (lf 1135028616360984732)) (node (node (lf 83418980732527781374738436) (lf 3260715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 125354526933016) (lf 4228243495) (lf 4228243495)) (lf 13356277955) (lf 16040911047)) (node (node (lf 1946378261) (lf 3178841) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 139650460008506) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 139104127590605)) (node (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399019) (lf 128658296356966) (lf 34638710399019) (lf 34638710399019)) (lf 14295793812) (lf 9445818464107209818288))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 17046683655) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117039) (lf 1144036915530088606)) (node (node (lf 30238247673875) (lf 3424567) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695688745) (lf 125355600674856) (lf 62125695688745) (lf 62125695688745)) (lf 125908377182403) (lf 1117020816129425576)) (node (node (lf 14832378013) (lf 3408231) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558581) (lf 786504) (lf 35737953558581) (lf 35737953558581)) (lf 5436465227) (lf 69826438324327)) (node (node (lf 88255274378863047984037892) (lf 12483338298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1548349) (lf 8120885333) (lf 8389615723)))) (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 16107217008) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472891) (lf 122610379350171)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 1785873) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779502624) (lf 1053968771944300706)) (node (node (lf 2214797335) (lf 3522881) (lf 2214797335) (lf 2214797335)) (node (lf 8855234388183685070992) (lf 138550545711156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1035945575395639430) (lf 68726792478821)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (node (lf 94300641436780481776779288) (lf 125358687682646) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1712209) (lf 140203773485263))) (node (node (node (lf 1220741) (lf 1153061708313116862) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 12214255623) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298023808194401632412) (lf 68725718556701)) (node (node (lf 5570224147) (lf 3309861) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 17046683665) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595545760) (lf 130307497435301)) (node (node (lf 120407194837147) (lf 3260747) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782372) (lf 105565599039546) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 132507057873101)) (node (node (lf 106113677910169) (lf 3391869) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280857) (lf 15435874400) (lf 136901614280857) (lf 136901614280857)) (lf 5839151123) (lf 1657386792527724592))) (node (node (node (lf 756683911430455428) (lf 1157563659344281792) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447385737) (lf 15301640199) (lf 128104447385737) (lf 128104447385737)) (lf 69823216705567) (lf 69825498701855)) (node (node (lf 99516339626131) (lf 3211569) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 136349643374616) (lf 11879702695) (lf 11879702695)) (lf 1630403) (lf 132506789404901)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (node (lf 11437233557518980268054) (lf 14631305280) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432139) (lf 8855504637150434525356)) (node (node (lf 1368227) (lf 1106053) (lf 1368227) (lf 1368227)) (node (lf 94905178124558541550665770) (lf 139653412798566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839151175) (lf 1007667))) (node (node (node (lf 253969) (lf 3227913) (lf 253969) (lf 253969)) (node (lf 10994736881380318609451) (lf 11274616849) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866551) (lf 53332690051153)) (node (node (lf 47832447049751) (lf 3227961) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446957) (lf 136350717116456) (lf 62126769446957) (lf 62126769446957)) (lf 1026937276495052932) (lf 13355992209000642732106)) (node (node (lf 8117414157133615939732) (lf 3359083) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558569) (lf 16107044936) (lf 35737953558569) (lf 35737953558569)) (lf 5302214727) (lf 69826438324271)) (node (node (lf 99517413499043) (lf 1089608) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504349) (lf 6510272537) (lf 8255266875)))) (node (node (node (node (lf 1335431) (lf 1720444884832075870) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 16912523388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021037) (lf 999920078253801626)) (node (node (lf 401425) (lf 3424537) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 15301640209) (lf 4094042157) (lf 4094042157)) (lf 106115691421873) (lf 195719848296484)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691421747) (lf 12214403126) (lf 3691421747) (lf 3691421747)) (lf 5436416071) (lf 68726792478765)) (node (node (lf 14966579351) (lf 3539315) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297269) (lf 136353804124246) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192781) (lf 9372026984762366017742))) (node (node (node (lf 73735) (lf 141304359002305) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 12885426183) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244535) (lf 139103053766869)) (node (node (lf 10403111059) (lf 3375401) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 100065759117336) (lf 1433647) (lf 1433647)) (lf 1597507) (lf 196819964190758)) (node (node (lf 120407194820755) (lf 3178833) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 14631256122) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 130307900350637)) (node (node (lf 1335331) (lf 3506557) (lf 1335331) (lf 1335331)) (node (lf 136901614182553) (lf 16912449632) (lf 136901614182553) (lf 136901614182553)) (lf 51132995624981) (lf 141303419363537))) (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 15704342535) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96114251527134608856825886) (lf 140202699612375)) (node (node (lf 117108525703317) (lf 3326257) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 100066832859176) (lf 12819226795) (lf 12819226795)) (lf 55530505150531) (lf 132506789404841)) (node (node (lf 6241624093) (lf 3490145) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091735) (lf 128655746220096) (lf 105015777091735) (lf 105015777091735)) (lf 14027432133) (lf 62129856929895)) (node (node (lf 29139809902627) (lf 10201636888) (lf 29139809902627) (lf 29139809902627)) (node (lf 105016045559963) (lf 139653681234026) (lf 105016045559963) (lf 105016045559963)) (lf 122609976533143) (lf 25233924152))) (node (node (node (lf 385055) (lf 3260685) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 12214255633) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833759) (lf 6510321745)) (node (node (lf 100615985504407) (lf 3440955) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645491191824) (lf 102266661453876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56629748359235) (lf 13355992209000575352874)) (node (node (lf 4228128799) (lf 3195245) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136297) (lf 117661971955796) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 110621361578709332567638062)) (node (node (lf 125906229469349) (lf 14362386518) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977645) (lf 6510256201) (lf 1711436586065690716)))) (node (node (node (node (lf 1597603) (lf 14093884496544365527102) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 1105937) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472885) (lf 122060489179290)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 15704342545) (lf 7315365933) (lf 7315365933)) (lf 141300197744817) (lf 15638241477)) (node (node (lf 828746454143238280) (lf 3162439) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959873587) (lf 12214599734) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 68727060930637)) (node (node (lf 53328528793629) (lf 3424633) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107875993) (lf 15302606948) (lf 101717107875993) (lf 101717107875993)) (lf 132505178595533) (lf 9372026984762097385646))) (node (node (node (lf 1122439) (lf 141304224751857) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145828) (lf 14227767303) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738356211743) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3522857) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 116558433779736) (lf 7449485359) (lf 7449485359)) (lf 5033746499) (lf 16040927463)) (node (node (lf 981871590655615122) (lf 3227987) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524820) (lf 128655343566906) (lf 103366442524820) (lf 103366442524820)) (lf 7315497035) (lf 132507057823949)) (node (node (lf 2886000675) (lf 3408255) (lf 2886000675) (lf 2886000675)) (node (lf 9150449853405433495704) (lf 131956697071716) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 5704818709) (lf 141303419314353))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 16643981319) (lf 1400875) (lf 1400875)) (lf 140200686117051) (lf 140202699579599)) (node (node (lf 7822122132367603810436) (lf 3473717) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 116559507521576) (lf 16040583343) (lf 16040583343)) (lf 55531042086981) (lf 136904835899561)) (node (node (lf 12684861595) (lf 3424613) (lf 12684861595) (lf 12684861595)) (node (lf 101167352037526) (lf 139650862661696) (lf 101167352037526) (lf 101167352037526)) (lf 15906480325) (lf 62129856897103)) (node (node (lf 55528357437477) (lf 12080685108) (lf 55528357437477) (lf 55528357437477)) (node (lf 104466222637210) (lf 138555109113976) (lf 104466222637210) (lf 104466222637210)) (lf 122060220711062) (lf 17181909176))) (node (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 12885426193) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751483038) (lf 1925349)) (node (node (lf 118209782145171) (lf 3309885) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783081) (lf 117659824472116) (lf 106114751783081) (lf 106114751783081)) (lf 56630687948871) (lf 16040943819)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023605) (lf 126458065109076) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 132507192090799)) (node (node (lf 8412526040113556504708) (lf 1089632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311901) (lf 5704851481) (lf 1711436585126035516))))) (node (node (node (node (node (lf 155655) (lf 140754468831452) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 15704342533) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187765) (lf 8120770585)) (node (node (lf 1695879) (lf 3178773) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 14228267092) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738222010417) (lf 1892515)) (node (node (lf 7896026205551422750854) (lf 3408193) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607917) (lf 128654940913716) (lf 132504104607917) (lf 132504104607917)) (lf 127008023109831) (lf 68727060930667)) (node (node (lf 10805829783) (lf 3457393) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 139652204838996) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 140203907735727))) (node (node (node (lf 303109) (lf 140754603065566) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 11275395112) (lf 127005875364007) (lf 127005875364007)) (lf 7084401006900703232156) (lf 68725987057741)) (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 16644186232) (lf 11879686309) (lf 11879686309)) (lf 141300197728417) (lf 130307766132933)) (node (node (lf 32437673631771) (lf 3162443) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661834789) (lf 136351656640566) (lf 33538661834789) (lf 33538661834789)) (lf 120410416455883) (lf 110016824881924623630434348)) (node (node (lf 53330676293657) (lf 3187075) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184565) (lf 16913219708) (lf 136902151184565) (lf 136902151184565)) (lf 5704933443) (lf 13577312605488510795824))) (node (node (node (lf 79791760533807327459983364) (lf 1157564759124410560) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 1785991) (lf 128104447402149) (lf 128104447402149)) (lf 34638576148511) (lf 1826911)) (node (node (lf 86321931657363) (lf 3309867) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 126454038577176) (lf 7449468967) (lf 7449468967)) (lf 13624713411) (lf 15503777959)) (node (node (lf 4093878299) (lf 3277149) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930791) (lf 12885491776) (lf 34638441930791) (lf 34638441930791)) (lf 7315497029) (lf 139104127590573)) (node (node (lf 11476967587) (lf 57349) (lf 11476967587) (lf 11476967587)) (node (lf 33539064487979) (lf 131956831289446) (lf 33539064487979) (lf 33539064487979)) (lf 120960574849172) (lf 9445818464106941382832))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 17046757502) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117023) (lf 1144036915530023070)) (node (node (lf 30238650343447) (lf 3473719) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 126455112319016) (lf 62126769446959) (lf 62126769446959)) (lf 125908377247941) (lf 1117024664621465768)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 15301640264) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 61030076833871)) (node (node (lf 88255274414894044026257412) (lf 12885426181) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738222026805) (lf 5839167513) (lf 8389615675)))) (node (node (node (node (lf 548899) (lf 2089087) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 16643981317) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665325) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 3211543) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 1786001) (lf 4094009387) (lf 4094009387)) (lf 11806208975238511067168) (lf 1876069)) (node (node (lf 1677910025) (lf 3547567) (lf 1677910025) (lf 1677910025)) (node (lf 8855301943827497320592) (lf 139650057355316) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 44535120453701) (lf 59930565189709)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719541) (lf 126458199326806) (lf 106115288719541) (lf 106115288719541)) (lf 62127843434569) (lf 140203773485231))) (node (node (node (lf 1351813) (lf 140203706269886) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 12214919222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9298010295745849426076) (lf 12839366271999003951132)) (node (node (lf 5570256915) (lf 3162407) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 17046839422) (lf 15906218149) (lf 15906218149)) (lf 9445602264933595480224) (lf 1062977070777794724)) (node (node (lf 120407060603027) (lf 3293515) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 12482838586) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314800843) (lf 132507057873069)) (node (node (lf 106113677893785) (lf 3416479) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288604825) (lf 15704342624) (lf 106115288604825) (lf 106115288604825)) (lf 12470386349580669698066) (lf 132507192107241))) (node (node (node (lf 237585) (lf 3162371) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 15301927012) (lf 128104984289417) (lf 128104984289417)) (lf 69823216672815) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3244337) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 138548666662936) (lf 12819243183) (lf 12819243183)) (lf 1663171) (lf 136904835916005)) (node (node (lf 6241394717) (lf 3342687) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835849238) (lf 12885688384) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 9298226494919463764140)) (node (node (lf 1400995) (lf 1089553) (lf 1400995) (lf 1400995)) (node (lf 94905178124558541550665754) (lf 131957099724906) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6376054855) (lf 679987))) (node (node (node (lf 385041) (lf 3178765) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 11275477032) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866543) (lf 53332690051105)) (node (node (lf 84023517438318590189256710) (lf 3277113) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446953) (lf 138549740404776) (lf 62126769446953) (lf 62126769446953)) (lf 8412670172895966150788) (lf 13355992209000642732074)) (node (node (lf 1302559) (lf 3391851) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 16643981384) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 69826438291535)) (node (node (lf 125906229436579) (lf 14227767301) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860085) (lf 8120885321) (lf 2072701)))) (node (node (node (node (lf 1597575) (lf 1720444884832075838) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 17046683653) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021021) (lf 122060556427418)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 15302008932) (lf 7315267629) (lf 7315267629)) (lf 141300197744829) (lf 1603340847750348836)) (node (node (lf 88520954912905) (lf 3227973) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (lf 5436416069) (lf 68727060930661)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719529) (lf 138552827412566) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192777) (lf 9372026984762366017710))) (node (node (node (lf 188423) (lf 141304358969585) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 12886007872) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244511) (lf 121510733455517)) (node (node (lf 84672462880915) (lf 3408169) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719403) (lf 102264782405656) (lf 3288719403) (lf 3288719403)) (lf 4765294659) (lf 196819494158374)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 12483035194) (lf 103916265447573) (lf 103916265447573)) (lf 1679437) (lf 139104127639757)) (node (node (lf 2617548835) (lf 3539325) (lf 2617548835) (lf 2617548835)) (node (lf 7084382990303170461848) (lf 17046683744) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 46734814781461) (lf 141303419347177))) (node (node (node (lf 630813) (lf 3227907) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 15704580202) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405495) (lf 122610245099679)) (node (node (lf 117110136316053) (lf 3375413) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 102265856147496) (lf 16040452267) (lf 16040452267)) (lf 55531042021443) (lf 136904835915945)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (lf 14832771277) (lf 69826572574827)) (node (node (lf 55528088969251) (lf 11274616837) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399583387) (lf 136355548954736) (lf 103916399583387) (lf 103916399583387)) (lf 14899929286) (lf 141303956185273))) (node (node (node (lf 647199) (lf 3293453) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 12215001142) (lf 129205167038635) (lf 129205167038635)) (lf 7084410014100092207262) (lf 6510321697)) (node (node (lf 118208171548823) (lf 3522875) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494649641645356941328) (lf 105565196386356) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 56630151028807) (lf 15906726091)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136281) (lf 14631469140) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 132507192090855)) (node (node (lf 125906229502117) (lf 1785861) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977629) (lf 8120967253) (lf 1711436586065690684)))) (node (node (node (node (lf 873787397950718084) (lf 141304358887647) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 1187975) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472877) (lf 1810525)) (node (node (lf 1712273) (lf 3490077) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 15704662122) (lf 11879686315) (lf 11879686315)) (lf 141300197744801) (lf 15638241445)) (node (node (lf 828750302635278472) (lf 3211591) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3691405347) (lf 125356540198966) (lf 3691405347) (lf 3691405347)) (lf 43435877294147) (lf 68727060930605)) (node (node (lf 35736342749209) (lf 3449251) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297257) (lf 15436824678) (lf 136901614297257) (lf 136901614297257)) (lf 114912791199888) (lf 9372022478413690945710))) (node (node (node (lf 1237127) (lf 141304224751809) (lf 1237127) (lf 1237127)) (node (lf 10920688686960707141640) (lf 14228185172) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 69823350956087) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3162411) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 117657945423896) (lf 3154468903) (lf 3154468903)) (lf 5570617411) (lf 15638257863)) (node (node (lf 981886983952629915) (lf 3277139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101167217803412) (lf 131953878499386) (lf 101167217803412) (lf 101167217803412)) (lf 5436448837) (lf 132507057823917)) (node (node (lf 3422871587) (lf 3441023) (lf 3422871587) (lf 3422871587)) (node (lf 9150449853405299277976) (lf 136354743648356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 121510330671253) (lf 9445818464107210014928))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 32438613270563) (lf 16644104312) (lf 32438613270563) (lf 32438613270563)) (lf 106115691372719) (lf 140202699579551)) (node (node (lf 7822230220957683957892) (lf 3522869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 117659019165736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 97926090784102505085681668) (lf 136905372803241)) (node (node (lf 14832345243) (lf 3457381) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 14227767368) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906611405) (lf 62129856897071)) (node (node (lf 55528894308389) (lf 12214255621) (lf 55528894308389) (lf 55528894308389)) (node (lf 855787295844155546) (lf 139654620758136) (lf 855787295844155546) (lf 855787295844155546)) (lf 122060220711062) (lf 16712007864))) (node (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 12886089792) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588483047582) (lf 1876163)) (node (node (lf 118209782210711) (lf 3211583) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849705) (lf 14631206964) (lf 132503030849705) (lf 132503030849705)) (lf 98530627489893313900199942) (lf 15772246187)) (node (node (lf 4228112407) (lf 3309935) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 128657088397396) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 140203907735783)) (node (node (lf 1368103) (lf 15301640197) (lf 1368103) (lf 1368103)) (lf 68723570810925) (lf 8120868889) (lf 141304224653533))))) (node (node (node (node (node (lf 548871) (lf 140754468831420) (lf 548871) (lf 548871)) (node (lf 56628540153895) (lf 15704563818) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187757) (lf 12691900401952093700120)) (node (node (lf 1433759) (lf 3195157) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 14362001425) (lf 1417261) (lf 1417261)) (lf 11806208975238779568176) (lf 1925315)) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 131953475846196) (lf 132504104607913) (lf 132504104607913)) (lf 963883583311200390) (lf 62129722712141)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023577) (lf 14631485526) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 140203773485287))) (node (node (node (lf 565253) (lf 140754603065534) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 12080021511) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401697964) (lf 68725987057693)) (node (node (lf 5570207763) (lf 3195173) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 16912449553) (lf 12685025453) (lf 12685025453)) (lf 7121298999747529801888) (lf 130307766132901)) (node (node (lf 32437673615379) (lf 3195211) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538930286629) (lf 138550679928886) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 132507057873125)) (node (node (lf 87045020344130017658339344) (lf 3219847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 101716973658265) (lf 17047437438) (lf 101716973658265) (lf 101716973658265)) (lf 5704933395) (lf 13577312605488510795824))) (node (node (node (lf 6198790635083801870468) (lf 1157564759124345024) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 786439) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705591) (lf 69825498701911)) (node (node (lf 99516071190675) (lf 3326251) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 128653061865496) (lf 7449600047) (lf 7449600047)) (lf 1614019) (lf 131407143297191)) (node (node (lf 6241361947) (lf 3342685) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947558) (lf 116561118134336) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315628109) (lf 9298240007368016167116)) (node (node (lf 1351843) (lf 1105925) (lf 1351843) (lf 1351843)) (node (lf 34638576115755) (lf 136354877866086) (lf 34638576115755) (lf 34638576115755)) (lf 120960574849172) (lf 9445818463007429755056))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 10200743953) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309487) (lf 1144036915261587614)) (node (node (lf 47832447000599) (lf 3522871) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605737) (lf 128654135607336) (lf 35737416605737) (lf 35737416605737)) (lf 954875284410613892) (lf 1925227)) (node (node (lf 14832345237) (lf 3457383) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 15435874376) (lf 31339772813337) (lf 31339772813337)) (lf 6376005711) (lf 61030076833839)) (node (node (lf 95119098552483) (lf 12885991488) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311931) (lf 6510272585) (lf 8523833451)))) (node (node (node (node (lf 9518817198302440767492) (lf 69827243532351) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 16644087928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665309) (lf 122610245001371)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 786449) (lf 7315234859) (lf 7315234859)) (lf 11806208974138999439392) (lf 195720318328900)) (node (node (lf 84626873552489231146975240) (lf 3490115) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855301943827497287824) (lf 102266795671606) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 4899528773) (lf 59930565189677)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974313) (lf 128657222615126) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192783) (lf 140203773452495))) (node (node (node (lf 1613957) (lf 141304359002361) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 12482723847) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 12839492372788570325020)) (node (node (lf 10134659219) (lf 3211559) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 92369177608216) (lf 15906349229) (lf 15906349229)) (lf 9445602264933327044768) (lf 1892455)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 116560715481146) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314768067) (lf 139104127639781)) (node (node (lf 725166411895472272) (lf 3441021) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 136902151184553) (lf 16107044960) (lf 136902151184553) (lf 136902151184553)) (lf 1744981) (lf 141303419363565))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 15435874311) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216672799) (lf 12913153249393488019486)) (node (node (lf 117110136283283) (lf 3260721) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 139648178307096) (lf 16040468655) (lf 16040468655)) (lf 1613893) (lf 128108608659625)) (node (node (lf 4093878293) (lf 3375457) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579116744491030) (lf 125357211287616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832738507) (lf 9298240007367613317292)) (node (node (lf 1351717) (lf 1187973) (lf 1351717) (lf 1351717)) (node (lf 94905178115550791936065562) (lf 136355146301546) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 52232641470535) (lf 203417839091762))) (node (node (node (lf 647185) (lf 3195149) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 12080021521) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866527) (lf 6510338129)) (node (node (lf 100615582834835) (lf 3359035) (lf 100615582834835) (lf 100615582834835)) (node (lf 91880723694654925561987088) (lf 139649252048936) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1026937276964839556) (lf 13355938164705535279146)) (node (node (lf 2214846491) (lf 3441003) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023607) (lf 16912449608) (lf 66524816023607) (lf 66524816023607)) (lf 6375989319) (lf 69826438291503)) (node (node (lf 99517413531813) (lf 14228168788) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 5839069209) (lf 68727732019261)))) (node (node (node (node (lf 1335443) (lf 1720444884831944766) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 17046741118) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138605) (lf 999920078253801626)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 15435874321) (lf 4094009381) (lf 4094009381)) (lf 106115691389105) (lf 1603340847750348836)) (node (node (lf 720660063086346376) (lf 3293509) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187619) (lf 117659958689846) (lf 3557187619) (lf 3557187619)) (lf 44535120437257) (lf 62129722662989)) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719513) (lf 139652339056726) (lf 106115288719513) (lf 106115288719513)) (lf 101553310987325458780586000) (lf 8855513644349823500462))) (node (node (node (lf 319495) (lf 141304358969537) (lf 319495) (lf 319495)) (node (lf 31339370061863) (lf 589831) (lf 31339370061863) (lf 31339370061863)) (lf 69823350956091) (lf 139103053766861)) (node (node (lf 1220629) (lf 3424553) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 105563317338136) (lf 3288719399) (lf 3288719399)) (lf 5033730115) (lf 1612349146650951718)) (node (node (lf 120409073868947) (lf 3162451) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 125356808634426) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 139104127639725)) (node (node (lf 2885984291) (lf 3359103) (lf 2885984291) (lf 2885984291)) (node (lf 9150449853405433594024) (lf 126459138850916) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6241820741) (lf 132507057856721))) (node (node (node (lf 630829) (lf 3260675) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 16107044871) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405487) (lf 140202699612367)) (node (node (lf 117110136348821) (lf 3391797) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 105564391079976) (lf 12819226791) (lf 12819226791)) (lf 55530505183301) (lf 136905372803301)) (node (node (lf 10805813403) (lf 3375461) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168998) (lf 136352327729216) (lf 104465954168998) (lf 104465954168998)) (lf 15906513101) (lf 62129856929839)) (node (node (lf 55528894275619) (lf 11275378728) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911211163) (lf 138554572243056) (lf 105015911211163) (lf 105015911211163)) (lf 14899929238) (lf 17181909224))) (node (node (node (lf 647215) (lf 3326221) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 12482723857) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548590) (lf 12986944728738600452128)) (node (node (lf 118209782161559) (lf 3178813) (lf 118209782161559) (lf 118209782161559)) (node (lf 97318524526761) (lf 12080185396) (lf 97318524526761) (lf 97318524526761)) (lf 56630687899719) (lf 15906726059)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542185) (lf 14227865684) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 140203907735787)) (node (node (lf 8412490009117514285188) (lf 1785989) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311925) (lf 6510256153) (lf 1711436586065559612)))) (node (node (node (node (lf 1089541) (lf 141304358887615) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 10200743943) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472861) (lf 53332555767885)) (node (node (lf 1204243) (lf 3178785) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 16107044881) (lf 11611234469) (lf 11611234469)) (lf 106115557171377) (lf 15906676933)) (node (node (lf 828750302635262088) (lf 3227975) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3691405331) (lf 126456051843126) (lf 3691405331) (lf 3691405331)) (lf 58829040083011) (lf 68726792429645)) (node (node (lf 53330676293663) (lf 3473785) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297241) (lf 15705260138) (lf 136901614297241) (lf 136901614297241)) (lf 131955422773392) (lf 1974385))) (node (node (node (lf 1368199) (lf 141304224686273) (lf 1368199) (lf 1368199)) (node (lf 10920724715757726105608) (lf 14362001415) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823350956079) (lf 995415378645057692)) (node (node (lf 46732801155093) (lf 3195179) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 14630977560) (lf 4228243499) (lf 4228243499)) (lf 5570650179) (lf 15638257831)) (node (node (lf 1286173) (lf 3342675) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 136351925076026) (lf 103366241058964) (lf 103366241058964)) (lf 6241787981) (lf 139104396091597)) (node (node (lf 3422904355) (lf 3473791) (lf 3422904355) (lf 3422904355)) (node (lf 1531963) (lf 138553766936676) (lf 1531963) (lf 1531963)) (lf 14765695172) (lf 9445818464107210014896))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 16912449543) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372703) (lf 1144036915530088654)) (node (node (lf 7822230220957885309060) (lf 3359031) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 14631108648) (lf 1450033) (lf 1450033)) (lf 97926681115943859833552900) (lf 1117024664621465828)) (node (node (lf 10805813397) (lf 3539301) (lf 10805813397) (lf 10805813397)) (node (lf 104465886920854) (lf 14362001480) (lf 104465886920854) (lf 104465886920854)) (lf 8707854109071898132676) (lf 69826572574799)) (node (node (lf 55528894341157) (lf 12214902838) (lf 55528894341157) (lf 55528894341157)) (node (lf 103366643761306) (lf 139654889193596) (lf 103366643761306) (lf 103366643761306)) (lf 6510272597) (lf 140754200363192))) (node (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 589841) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371806279240076607646) (lf 1876131)) (node (node (lf 6715326495144419672198) (lf 3277119) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607919) (lf 12080382004) (lf 132504104607919) (lf 132504104607919)) (lf 98531217785703672605851654) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 3375473) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119913) (lf 131955623329876) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 132507192058063)) (node (node (lf 30239321546787) (lf 15301910628) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810909) (lf 8120967241) (lf 141304224653501))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ecc306881d101210544fd841300d220143a18ba90f0a30945d74c3d8c1a30a45d687e7176a1f8c5d98b991522292461e881f1802160430b83d31011312e2a88804987b30a45d687e7176a1f8c5d98829105e2ec461e8831175e312c54889fb082a01a43068b990c2a2e6409b860d149227ec3088c250a4e2ea4630c67f0039312e6148bad0fc62ecc2098c3d8c1a30a45d687e317662e644058c030c293006237846d011918366148bad0fc62ecc5cc8637152227ec31c8069082618cc3f38bb5149218341ec83db054609b409a860b011a201c417882d0b0a30f2306c60d18522eb43f18bb3173218dc54889fb0c7201a420987e7176a292422d846f08d611b45a6808d163630ec62483df026e10c452489fb1896007460086851755300633f8ba90fc62ecc3f38bb518ae2ebc3818c0098af1e0c418882498031f8c5d98b990c6e2a444fd863900d21f9c5da8c010ffa20bc4188bb1175e0dbc3e98753038e266c158886105be260c3d14c018ac21f8c5d98b990c6e2a444fd863900d218cc5bb87e7176a1f2c41287510b0a201c62b82ad09aa3004347895710ce237c4b083490d62038427c85dd1711312e2b084310fc62ecc5cc8637152227ec31c80690c662ddc3f38bb50966312c41287510f1e161462b8baa98bf256462ec9ad1331315e40387010e8a0ab45d48c0118ad316e3e98bb098030d841b18c0098af1f2c5478a4713f2315c626886711be0d2407085dd1712316607580e9189d31364ab8c4c98af1f2c62ac3470d66314e4728c51930e259a627c20b041a2ffe5ff800e989b30143474c4b903e20bc4188bb1175e0dbc265867d0d061f4c2c48ba91756266c2c587030ea621844c187a098930f5c30d460d98522eb43f18bb3173218dc54889fb0c7201a420986330fce2ed43e58a490c1218341ef83db04da10c422d846f08d62d340468b1b0b0215f4412882f17620dbc3e9899710ce237c1a480e10bba178a619c46f0cba20b2614cc330dfa30a2623c3db188b065430a4c43826e18524aec86312b931060738348986f081c1a34c29985230da61fc4f716c530de61b861b173130f62ea85e2986f30cc13c827517322a4452489fb0c3230ec5da87e1176630dc31c80689877196432b808c986f18dc30c4c33952227ec61483df186630dc5da87e117662e6420a84130c3230e631b8068986f30cc61483e115222924237846d011a2e6432b861a986730a41ef83e1152229246198bb508de11b4046852d173130d620a8c1298671f845d98415186930a661989fb149230a261aca9113f61f845d98b99082614a40344c33826e2e62618c87b185f0164615c85310dd30961ea815b07a604d409b8c2507c61f2c5488a4913f630ac00e8687175a1f8c3f3870317662ed4205841308222d340348aff0c6e149c1bd86110fa6195c4cc899b011a217c43088d712b2260c195868f03ba133c570855f0b161e843d587510ea60b7c5d5821d05b930b63a986b2985706cc1f187cb152227ec5478a4713f21a143448bab175a1d4c3f187031766102c2098411169a01a457f85350c6e0dec3e989971332266c433885f10c2258446b895913061ac4196868f0f4212d428680b7099e15942cb85c512662ddc42780bb109b21340074c25826e1a343cf8a4913f60abc612874918531a1c344801c984b056c54889fb055e01a42a8855b0aba102c2088b4d15fe0dec3e9899910be3092613c00f00b221344d2886c984b27ec548812f18262eb43f38bb50fa21f2c46b8c030c220f8c20584110ca62d3457f837b18470cb405b85c50bc530761a38997183326e446f4c0398062ddc3f38bb50f9604bc09b81350e022a4452489fb183a02342b086570c2215f429585810a4a007403482710e8a1d041ec8ba9175e10c4235845b16362d3460c8bb1184320bc4124c19951e291c1b787d3132e26644cd886710be218446f895913060d1c1a4868f01c2136c26c86850bba2eac5c48753041a03ac3d080790b2e306443c4c1d8fce2ed40978a9113f611b460e855100d2307e15183d8983b1f9c5da8c030c22194c404882f0bc5306e417882698071f9c5da812f026e04d45488a4913f6300c046846d07b209b413b8069182e007260cc9a51265305e27085be982b25843584c038f962a4452489fb151e158460a851b0a5a15fc2958525175a18543f187e70fd62ecc5da8b35026e04bc00e8069036609c4143841307b22024405843108d620c441787010e8a0ab458d8baf17622ea460186850fa62eac4cb899913361d4c433885f10c2237c4b0896b12b2260c1a386b10dde1a3c3d0820d04ce14f428688c70b2e217449a4c15952227ec30c86110cae161c5da87e90fce1f8459a8bad176604bc609880b07aa1bfa609c7370e6a01a2608c52d181f195c3084c0d880a0f6a605c4471029302638a8c0787ee1fd2602c4d916c5300e1b0836918030ce457f4bff80f221444d3887a97fb21ec03c4bfb8fe62fe643089ae97ef03dc2ec4bf5819e170a5f9c5c90fa60d841c3837b15822bfc2f180d50b82200419d4bf181aa170a5f7c0d506792fb61bd8b1097d72c445f4c38515a52f9e5f38b890bfe2d7a5f3c5e90bda2d8a5f2cbe316220dec5784be386d20dbc57a45e397c6178c5b985e916ed178e2fa85e317112f8e5c08b930bbe2ec25f0c02b0162056409c807b00d1) (ReplayFast.packedGroup 6 0x37262188447095a102c53c4dc78ec61aca6e2c3470462121a6e1c4d70d1d21662d4884c8c5f01644398859128a18ba6e0c0e71b7f10cc1a44dbd8e02202a6ddc2070d6936e638684db0d1d36de3f1870b0fe936d621e8c7b868e31ec4714db38e061a3a428c9a710a136c60d2848e9b5f068c618cc3100f1305627b85950f4225fc4dc8c149b5b0c4c1a44dab8de61bb429d85229b531f9c3b18d6e9b4f067c21d848c9b4b02f41964da387ca12226d0c1fd0d65367e1bd8d9d862a0f941954d9b8ca62a325fdc6450c2921b6436805893372fec4cd484f89b21a3a426c84f109936661fb87f69b2f02fc1964d958d1e2fec4ad4d9380f21dc4440894b12f9364664d8690924b26944924429898a153427644278852018c2134cc3907e363c654873f1985363e40488070c7a348a6c6c7e10fee26a443389b71815362e1ca8d89843e095a654c41f1951361e1ca835689cf15642734d85807a01042ee8a409b0335f43a187451b01360e6be87410e7e360661c80691aff107c4044d7d900a201c20e8c398c7230e26bdc5810aea1f126bcc461105135de20d833a9abf357c1974cfd933e1f4a46bc1630aba33f242fc8d710be35d64cc87d29ae7111c68b4d71940a1c2c4fe4d6f887a20526b6c809100e18e46094d6b86c21f6a6b4cd650fe5359e1b087dc9acb32544d44d638eee300a6b0c6471ab5357e18989dc9abb26e44ab4d5b887a205a4a0c99d128135661d587da9aaf0eac3ee4d5598e2255a6a9c6dd108d354603c845111ff21fc4bd88fe9a8f108c2108d469a9f13dc3584d4d819e04dc05a4d4b8c66202a6a4c3e7079915a62b385689a8f1cfc0344d4585f6129a6a1c4050671220e1d08307094d217603c885d1105252643f88591292193a6a0c3ed079934fe09b861a9a7b34944fe4d3b8986142269cc313065d34de1c987dc9a6b10444054d33826e0f82698c73b00d134be20d88089177219445d4d2d8eda204a45bc99d116d34ae64a89569a530b5c23d4d279a421fda692c027004a1a4a691c73f19f934865fc88d89a3f1d643584d1d8eb21aca68dc45506b1346623583da9a2f191c40b4d1592b222d2689c78f104934464098c95129d32ae4138cab1051343e16b808c9a1b1b443eb4d0b89e21ac2684c3930fb5341e68089048ad315a44094d0591ee100a681c3a50fb5329e65387d29a0326b446b4cff99e2204a4acc9ad12b133f63a0806899331f4c3ac8c9898f731ec40a4cfb8ec61ae267cc8df1372240a67bc861133533d64648895934a2252679c3e3091133c64db8cef90ce33b64cb87d299d721844cd87d299d3205c2b98814912f269c44b4ce78e2a1a42671cce311a9339620583da99c7219c4db881699c30c1c2574cdf88220f6a66ec99f18a21aca66dc4e500d133661c9835891730f9c3fb486390c622e266bc7cf11aa26e44c54cd58ca2334e296861a99a31d140344ccf8daa33361d787d89997219c4db88129993225c4d3888c998f1df44134cc58a061772661c63b100933064cc8cbf935a26aa65ecc9511a932ee32288169963237c4338cb099730e943ec4cb79832235265ac45b181932ce1c683589917322c45c4cb1916608fa657c6550bb932b619788dd90ca2372655c65d0f0a0232654c41d00d1329e4cc8ca5935a235c1974ca3871e0d6a650c83d0fb5327e1d487dc993b1a4c64dc95d11b5326640a8c97932e32564dc89b6992731c44cb4c91933626744c14c8f8ca61772646c4f50d61322e4c3899e916326544584c8987321f62643c3cb11df219c4774c85804a008c1974c8387321f6a640c4f10bb1214e03c885310f531fe36687d698fb1cbc403485390a6225c0944c7b933a26f263cc3a510821f6248fc995123d317662e88d698ef0e4c1ad4c759136230e4bd88c298e70c541f6832a98e326e44b04c6f89b21a4a636c41700d1312e2a78c4a98cb0c4c4db89bd10ce218446a890311c60cb424481090691318e15a826698c324944d28910984716146114c3d8e061bb261dc70b0dd530a63858c070dd630964d4896b937225aa611c2db0119300e41a882497e71a1400e460d98522eb43f18b99176618346118c0317e6183430a8b9898472fcc61e860d18522eb43f38bb50fc62ecc5cc8a91149227ec20a841300d2308c30b8525180220b2611cc29175a2fcc61e87e7176a0f4c4164bf398522eb45cc87e7176a29245488c3b08da30f44138c29175a1f8c5d98c2317322fcc09b87e7176a29244fd882f10622ec45d78c25175219f46304c2398522eb45cc8bf30c1a1f8c5d98c039806202a5f9cc29175a1f8c5d987e7176a27ec5488b990c1a30f45248c3b08da209c4178833169a194c5c48bb117e6266442f88d70f961864631880b07c61054208841315fe01a41bd854d1845318e6148bad0fc62ecc3f38bb5173229245488c3b08da1ffc1ed4c4d8ea62eaa61fc5510c3130f66148bad0fce2ed45248a91173230f461d879117561f8c5d9860d103a208c16a8809082a27ec2098069100a1d0c5d4855b0e02104457f840b169a0f8c3298b8905b219643a883e1026e318c5d88c6516360d8c6268867187e3052626c7cb11aa0cb405b85c5189a2dda635c36305da081c0ee86b318d308ec633c961137222ca632c35f06ae0e7c0804c6398522eb43f38bb5187a2e644118a49152230ec16a83e10fc6)) (q (ReplayFast.packedGroup 6 0x29e2765c4c90a65219e41a849110ce1e0c3c28ecb1da53b5636b87d69da7023432e88291da306442eb4ecf948a0232766c6d70d592aa641a8aa890cf20d443387d69d931efc3e2873f0b39219e41a8491104e209432d865d10ce194c36b86dd0f6e3b24238808d1d9700f402085d89d930f8c23a82cd0f861c0453c8d9b862a0c4c5874a799736272e56f8ec106ee0d9458847b78f6e16742aa880490cf118c20e841f092602344e58d2300d220142aa87c2892320d42e4805b00ba026c04e88671cd637944048a950e020f8c7648a791d96209c3e286dd14da12445388425062a366c760836514e912462e4886709222022765c8351d953b2641a85c910ce20241f18de50e02102c2088a7d14e23b24765c7ad0fad3b267358a95013a026c41a88270f8a11ac36e8a7514da0c4c1b18ec09d8b02346008ec49d8f11cc762c65d10513b060ee8ec11c413b0e52e808c9c3f387c2ee4879934a21e2760cc9b06553afe26285329aab1ac46aa868e9d7b00ac0b28d229a8f37944048d471d72348c75dc02b005e171275cc1650b81351e57c89ef1a8d3ade416882508b6212a75ac31506553ace235835e9d63314c1a34eaf839e1a42756c8350fad3aae3f1870b0fe53aa63f08dd69d4f1f843f94ea385da1eaa718ca811c62219a74ccddb0fe53a3e4ce895a912726744494e1b9d1e26fa433ca8d10ce18cc70d4e03906e1f6a5f9c43d1d25219e5468e9910ce2a242eb8e030baa287403f8ea301e22fca752c8411a193a8e2eb807b139e287403f805f01fe02bc2e185d700323a2433d84e89d430ed43ee4e9f9082340a74ec6fd0c3538fe71f8aa09d270c4c6cc83631d253a6654488670bae175407d8e989d371b5c3ee4e99943a01fc5f9cbf31c3d3a5e3f087151a3e3a5673187f2924726744914cef8ec6384a46fccef11bd3a4e4d788e306913a46067833a91cf24344734e8f98a21ac2746c6b11d1713c42ea4e89803202cc6f44e878fce2052742c6fd07c138fe3ac87551c7d3a0e1d684a69d031f2c40a4e7f83ba0cba73ec8310efa20926f9ce6d1211372604d8099086237246f984ae9c3b027404d87510f8638743948a990ec62a726e4c09b0132372273dcd1f1c16205a73cce0b102539de17687031b9939d624a83389ce710c41ab4e718eaa395c6fb4e6f937e1ea4736c987130939ae39c809d013620ec36b87c69cd310dc40a4e678e061a4262cc34918b20d1a43ec87d00f1254e4aa89529ccb1f8c38287f29cc3006409b8de89cb326bc430c86111b238f41964e518eee20b2720cc250dd938f605b85c29c6b1c54347486790ce2a245408e318bce2a426cdc837013602642308399095d33b63f283ed0fed22e63f288b895531b743eb48679c8233b443387db1549219e7208e3d14ea366c71a8aa9155a386c322861d1ca2219a676ce411c7a29d46cd8e3515522ab470d86450c3a0d8471888671549266e3e987151335219e3f0809b013233b443389b7102e356c2188a7d095a0f8c7224e3194ea1f843eb8e310bb213c472c8a950dae1b3436d8aa1153229b43ac82071026382c35b4e598fc239846ad8e5914fa0e945384e61936e26f44338861135225943f9871515421b743688a6d1b762a62718c7d714ea1f847308e310762356453e8a711ab60fdc7264e6398e226a2730c6d70d9a1b6c5508a9914da1d6472fc207102639764de8e5b90c225943594e5986260d843f0809b0132205c6ad843114fa12b41d783e314da390e3fb81dd136a23741954e419c7a366c71a86450c3a01fc03d86650c16390c7208aa49caf1e8472ac9b71ca726e44bf4e419552394c4208aa1155a2aa43f08e550fe626a443389b71c81395655087150e0a2a5433d8a9c9ca729d455687e100fa01ec53e847d1ab626dc43389a90fee0f8c1f383db14f1394604c809706c20da41ba8a7114d2393e06a811e9c9b35943fb4e4b8fe639266b288129c8f266c3e94e458fee33ae67589ae9c7b38f45528e43952217fc5404e3d9c7229a471e8a909c832aa43f088131bee1d6471fca9d0d022a6271ec601150138ee65f89509c73026404b8e3781ee0e7c08e4e359c3601fc03d86330cc938ce3a986b09c6301ec50e805f139e03fc00c80af09d2170a640c0e1190138be189832a9c5b0f8c38088069c5702dc7114e25886238943d14e2981c21762713c8df12c20d1c35984311c4b1d4441343bb819e0cfa1dbc3b701aa0eea711c4cf0b8538860ee86909c3f132c2844d5d9aba237a70bce171521387604e809b10761b443e24e1b9c362a426fbc7e71bed386e70b8a849c331c043474e178be62a0270ac0bf065d384e10386b29c2310f46ad8e0f868e38364de88e3933a238a705c9bd1c1326744b24e0783ba0cac64d8c6e9c0b03dc08e4e0380be016c3214e01802e00643454bf3943a273c3418bf29bff0f8c3fb4dfd85da0902248c7db092201f403d84111a1211d26fdc2ed0f4537e61f1832a9bef1d544094df58c6618426f9c39914e937c61ce835a9bdf0f8c4054ded87521f626f5cc5f0d2137a6299861a9bcf20c44034de5906220126f1c9c312171224432c865121537864db886712ae1a426efc4f71bbb1d8c3584ddb935e3766430895b0d21375e32388129bab0c6c1a44dd384621e8a5fccbf912b537461c983389b9f16543d04dcd8b2a1eaa6e5c4f70d69) (ReplayFast.packedGroup 6 0x20fc6c14c298fc630a26b9c7e91ae53d363a98d4e999b1b6c6664c01872e3002076c03501d90bce04982f285e3024c17842f581260bd20d3c091034d06a604881a88187008c0614c0b8fd2302a177c09305dd079601281e483c300940f041e3804a078a108c0370421083e01b820e842700dc10944fd807213f227fc03909fd137601384dc89bf009c26f4597812a165a022c0210089166604a85989e431f846034f1b8fc2205261dc7e318753c1e14f8f1a9a7720f479049cb874a350a2d0c3a11e0d027604e89ca8b3f010469d44e7805e139a2cec09d0b3d141e02085068a170104285450980821422275c02f09d5012e01d804a861702742d040d9813a1672015c02b01b1036e01580da81bb00ac06e409b81360c2a184c09b06110c3e04d830e8623026c18840478076011a024c03b0091318e1448c62835f02640d74c238082308a07fc03d01fd040601e8100820700f40814227807e089a082c03d0209037e01580de861b026c18641b1813206c2115c03f045508b601f822c845300fc11444ed805e13b2274c02f09d113be01784ee83f700b40fd41f7805a07da0fcc02d03f1060e04c81829e3b00ac78e4ebf8a9a3afa214c02f08513cf60d2837909113cc60b486431dff019c21748d7907e235a779c8411dfd26ae2f38b5c8aaf2ddc2ab8916930f395440a48d78816235c2584985835a12c22bdc7bf0af61f1a2abc5571de5143628687a08aaf2ddc2ab89179e9a2e022abc5570932245c4b2c6d50fb9256e2968588922f3cf45bd85570932115458a845b170a10c4240822f150627b4420883d16fe2e0c5bb87590fc220544de89bb137e26744d6898712b625944d58985122e3cc27afc3671881245e3f087591a3a1c543488d1f041a1e8434787f5052e165448b4971930e25c27aec1f104b13d6e37c86189e930cac46cc99d11b125b64cc887b935a25b20abc157095521be3f08f4b0ed201e443d89a710de3d24389871100b13d660c783da91af201c46b88089eaf1cac39680689eab1c043d14f539826201a7a8c27507b121e643c80789e9f0a8c13f4f4d8bfe2d727a5c62707fe1fda7a4c7f50fe60ffc1fe862500b13d1e16382c5068d3d162278f438c96205a7a0c0bd07fe0cb279fc151065925264a4807890eb01644a588748aaf155c79ecef917013cee3f18f398e0a1fd277ccb5d0bfe2dda72bc5951cae3aa22abc5571df22dca2abc5571de70ebc3ed49b79de61e822abc557075e2d7441b8841107a2e145bf8b8316ee16544db87dd0daa2dea79bcdf71e6b35947324f3381c20d2a4dbc9b71e632de4782c6db0fb926de3f087150f42260c4bf899d137225944db8d1f09e23c122abc3af150a27bc3a88f311e662dfc36e83070f7e12a43e28409080e155c0344f338ea2209c5c28759199e2dea798c83710822e145bf87590eaa2dec3408b7c9e5f12f43584f2d8fc21fd248bc4b5122d2146428800e922f1e8c3d082ef0a7a234426e894b122d3cae35b80e109e2176a794c2ef1857016461588ca9e4f016426e8871122b265448a4f2585720adc1a34f23816e0cb2489c9a712253c8620588069e3f1c0c5be4f1d8162056406e4f1b838a07ea78cc1c907b13c5e72a87a29e2b0f8c789c9ad13561fd2788c29f07b13c3e3c3882c9e1b0b441f048ff84161aca229c75b0eba01e447f84529e171d8c4094f0984f60f62783c1f31a853c164098f038c8a1752780c6531059060e0c18157035d3bfe36e87d89dfb1b6c3ec4efb8e2a3bd2729c7a112c3394c4b04ef996ba179c5bb4ef78bd62dda77ac7a31de71fd4698ccbf13011d2639e8d308e8f1d1c03387489de31f8c61e491b934a246a777c21f06ad3bb63818de11bed3bae18d844707993ba660588151dcf10dc5884ee584460d7a771c06500c61d2a770c63310123b7e30a8611055e056c62580689dbb064423cc1950bad11de23c808708ed3b2e72b8c0a9d932b845d78bb5166a0bb421b848698bb31741954e278c7a18ec0344e1f80ca019c2124d8f832a11ea6c2c5950ea61c143d04d478fa6324c35a4cab867a0ce40b280da9803117c079835894f32cec1f38b529397155c2ce44919b0a2914248496786d6219e18d8433068d1ede36e8dec892329e42488835195629e441a84911c3e1e141668ec90dba36147628b9d1b0a387c2388b19106a124453c88671802387c3c282cd1d921edc3e1896713c62cb459a8af31a46108c6c785f3165d259e41a849114f2361470f8785059a3b24765831b12ce2b7a4c6c98d0f9d259e41a8d6b040e387c1668785106a124453c8ec90f6e1f0c38084311b0a219c1a38e2711ca26e44c3895712ce1ad44e58d4710063b5c4f787011a4605a44048d8f02ce2be45ae850f0d2e073c19f49cb93961a3a765c6d71735387e2488a791c3e023262ac20718a9387e32e8ed09b0b29e424888350b92194c41488251ac636143c2808d031a064430a861b0bba18dc76548679d8a29e441a84910b92219c3298829104a36143c2808d0322387a762c8351a19343e01f8d0e90cf29e441a849110ce3b1476dc7851db311b44134ec5948a3b1253cc65b18ad272e26c8b6090cf20d44338de70e721c0424887d70dba1eb441288270ca6196c32e8ecf08c611c46cd89cb14f13b5e6c78ed3805600bc2e149cb93962ccc1f28b4a94f32cdc5a783e5062a))) (q (q (ReplayFast.packedGroup 6 0x504051816f203304a406188891131405e2238348a02b1d8c48789bb1025404e1cc8b54a0232da44f58a811fd52a6654c8759179a2d545508a0b1fd52a665018a9916a23fac5e150099ffe2e9457e9009174d403e5b882ed1b9940267de8fdd20122e4c56e837f19e2403654489f3102e204c21b8b491fd62e3c3b186791719402e8018bb0a0132e642f48ba2a00f15dc06c4fff97363f4c7ff8ba515fa3ef47ee8315174e27d45218a8b13ee2b7c5468ba303ba3f3c1bf9003169626644cb8feb12b2340464a8b9f0d220cac40b88130ed21c3438783eb200b112c2248c30a0070dfc3e95001941e2a947f58bce9fff3ef45c385af1fba2e9c4fa8a4313ee2b7c5468afd174a3f3c0ee831516963fac5cf8ffb137a236447189310b5216ac7fe8b19088e0d941a383491d6a0cbc0ff80e707d6215e061885711153ff66418b4a9ff73de44098df716321d8c5d08399173a3fe636887d89fef1f6c1cc839f156d3fd642a88c104d13fce1cf87da9fe337dc5744fef911221c27f6c4471f222c844ef8a751fd73f6c31e863b1fd3304c65488069d9f2a347674fe787ca3f9617689c69fc7239c1a34fe1862a243a7efc3b10fb53f763f48ba69fa73f4c5ba4fdb900a202420f8c129fb3223c43e4fd79ef2243c4dd4fd5834e216c4504fd397323f462ef8b869f9f10dc6718a129f9b225c5fe4fcb9f960e141bd8ad09f972b5c1bf8af49f9310dc5a54fc78fa63f167e2837306fe2bc27e2cad106d22b4a7e1cfc11dcd284e1f28a129f831fa45994fbf8fd23b9a7decba71732191c5c34fbb86360d1a7dcc26f0dfd3ede2e184c30bb13ed632d865d00293ece7ce84cb0bb13ec62f48adc9f5f164c2c78c309f5b035c20c833a9f573eac569838915653eae1ba8373155d3ea6590870b16393e9e57085ff15b13e961c4804304853e8e5898f7916593e860c481ae9f3f1f943f18b3a9f3b010401e85d89f372b245628d8515713e660c981029f2f15e42ce4f9595923a8c5574f938fc62e7a7c0c0ff0bb13b9e7738f809f2310dc2238b109dcf205c7bc8ee69f0b3e147c7cbd30e162f027c6cf79164637dc5904f8b97a62f645e58f898ea61baa7c3c18f02713e163478bc09f071c2c3474f819656356c5874f7f8d1e24fa530ca61179a1c2c5dd4f7d96363dee559860116253de622388169eef2cd47bacb2d1ee7180455a4f71959e2ed47b7c60116e13db65778bcb1b762ca23cdc5870f36198e04386668cbf198c044865e9ed7021404086669ed31f943f08b429ecf064c0804f639ec63d967b285ff0c0a2b027b2cb630c062ae27b1cbb1159618045b64a358be228d2626cc4d17593d860e383388097025c0254f078b8617042ac864102c63396025811e94cb2994569836d155d29961c1836b156529863828715177129765d486031585296638a8b9a94832afc0738b188be329045c485f1158129563438689003929265228a49166529462e181670b7d293607d835894931fd41f68afc948b1f945994a418bd2180c55e4a3d932217a44d34a21802e288251cc7e519da1fcc38a8b00946b2ec45c985eb159528c61f687e50e2a28a469087f4945b019409c4a2983ba31ca512cb1d073e2b0a510c0cf143b0cf419d82ab03ed286e29785290c1213a42df4a13862a0ddc4f1c1dd0655276e219836b090d273e0d28383091d271e18d843306d6081c1a389b999f2121a4d6c1db0d210076505801c934f27cc4dc49a593de26b24cec9e7134d26564ef89a49327284c4ce499193f626524c7ca0f1325263650b89909317281c4c7497b93d626324b9c9db131525564e9897a9297280c4b9493f93fe255249ec9d7129524ee4f1893e927327dc49e490188aa3392046c9cf127500ee4e68938805300a401d4031939200c200fc01f120100b60168f06809700a402540478052011a024c0290091011604780330089005600a808c8027004c04640118022023200eca59003926e6520801c935b28f400e49a7946a00724d2ca2d00392676530801c932b292400e499394ba00724c8ca650039263e52a801c931b28e400e498b945200724bdca21003925ce528801c92ab293400e494b944a007249fca31003924f6522801c9277287400e493994360072041c08300390206040801c8083010400e403f807e007201dc03b003900c6018801c9203271c00e4085810a007201ec03d003901664808058801f240400748d39202234a463c901118d01e64a58078925b252c496487392f621ca42dc97b10b5215e4bd8856925725ec49548cf92f6233a43bc99510ed21564ca885491d7265447548a9932a22a2447c995111d22264ca888890d72654435489d934e227249bc9a712e5249e4d38926917f269c45f48a7934e229a443c9a7110d22064d28880917b269445e48ad934a22b2498c99d1261243e4d6898c8a9326b42a448f1935a23c2486c9b9121d07064dc81c091eb243447a44c192aa13020aac95502a91f3e4c987ce9263263c3e7490f93161f3a451c9910f9d16b649e85ac913b24e42d64881926e16b243fc93f0b5921de49d85ac8a9324c42a444c1921e13020e0c8a30381055644e815480f3220403c487390fe01e202cc87700b121c6438805890b721cc02c400f90b6003a42bc857001d215642a800e98cb0d9c63244538eb2114a74cc7151d31313e01b8c4e9b07) (ReplayFast.packedGroup 6 0x4252816c813205a1b5c3668bd70eb22f2284cc9bf1cda426280dc9c310ca26ec47889bd11b20c5421b83e5203542663eb87db0dae1b345eb8b6f1792165480f8759164e1ea41cc82ed16b142561be8ff7164d41165768fcf2089423e3008b6e99c70efc6718aad211b421c5c24ce3862a338c54289ef15b62a0c51d8fe90c8a192c324864716e63b7c31b8c391ad642345bc8d810e8a2d1c21b83e5212a423c40a8907120a2364478832d079a0f2c0518143212f0b04429509587ca0c544de89bb13862364478886521270cb41e684871e7a1224051814105c2030c444887ca11b2a144f78fe90c8a191c5b98edf187218e431b908d120e260c4de908f0e020abc6098d2305522df45bf8755102a302c6fd8431162a2d1c848c3990951423e4f78a85100e0f8c65482a7168e10dc243881505da1d445bf87c3200e175276fc8091dbe2012846c1dd1d1e236475a83e3100e407638086909fd327bc54283151fd22de46c08b47086e0f941bb901d102d406605190189fd327bc54281dd1f9e2d1c6c18b7f1dda2df47edcfdb0c6e18e47f44ce3862a0efc3198809100a0abc843805f0b82338c5f08bfaa117056c0b286190b8a42262bf8ebea10f18cc4048805055e3aec770908302ca01a46258619210b02c47c350838c661702671c2af07c63aec2e085bf0fb602dc0b2855b06c21094034832d1b92338a840c5f315ed27ce4f98b98a0ff1d546054fe78fae1f6c36686d707620e7c5d58baf169a3f9c58d507d91ea270a83dc1dd1ad60c541978a13017e41e65a690779fbe2b0283ac6cd0dae41ce5d58759175d40ee3eb87db0d9a1b5c1cf83b1179640ec5ec507197960bb43688bd893e727cc83346238c46187c617503f862a40fa2dac32f0b6a1a4a837c5f7157d41b63ac8c0aa0d71f5c3ed86cd0dae0e7c1d88b9d17421d64774506999360cba7fecffd1631419e8318b74a0cb16942d3884ca0c717cc5b050618fae1f6c7fb906107622b0c55986cd203e2b12830cfed203e2c427f6cb4f0d9a2d42661c5f315b127ce4f98b98953319144fbc0e10bad27ce57e8ba7153227cc6618adf1fda2e6c1bf87d31332340450989f7151a2e945cf8feb16953fb67f68b9aa0bb08c47dd4fed9fda0c5432289f7151a2e945d18b9f0fb6175c7f5836101c22d2c21b8a1307ca23546808c19120a0d2479e8b19073e2afa7f6cfdd1f9e3fb45ed904596b23f7c5b790118c022b327f6cfdd1f9e41147ee8fcf03ba0c543ed901120ba26ec40b8fed0c023fda82ec36120a9330e6618ade9ce31c0c2ca8e70a0b73f1456987d3192e3de2661cba7153227cc5d2831520b6330c3228b9b174607742ea87db09e20d8482a8963130237745ce8d0d16c22e843818fc38b2a1d543d04cc3a0b62e6c0ee8eed20ba26ec7ee8fcf1f86330a82fca97149e30c282ecfdd20b62e6c0ee8eed1f9e41741b087db1987283c5528b5719862f5282ec1dd062a415282dc3150b5e17247ee837f173627d454581dd0fa626644ac8d01121e1a44349832b065e029c386870f09720fac440886ca0b3077482a5057939e276c567839f165141564ac8d010d2638ac1974a9995322e62829c0f70bad2a6654c8ba30bfe2d82828c20504022ffa827c3e5065941367698cc2a0971d545d05011a0222d12824c7d3208f0dfc7d35045a0022d5a821c397208303dc1ac503f87d240e60ec832a953327cc54c8ba4a06f0bb44e74a998fae1b3436b87db1fba2a6432285d509e240dc5da8aef17b22f2c5b8867b0b2a2f4c3a986b118e225fc7b887a907620bb45ad503797422e743ac86b118a226fc40a8c0b086e2c641cc8b4a95331f5c36686d70fb63b4c7ee9037161a2b4457f8a71160e2c0c57b8a990eb216544de89bf1c1239b43d482ed15ea3fac1cc8b0519de2bc281bc7d70d9a1b5c3ed8fdd20722ed481b9029153140e63eb86cd0dae1f6c81c8aef17b22f2c5b88601159e0e7c1d8903b96523f9c5ad5039862a1f6c1b087d70d9a1b5c7ee8a99137a26ec4df89c311b238244788e6d10ca321433d903920761d8c80a8dc70d6200dc27885d50bb2064c3328561207e10dc1f2832d1d6a0f2c1e68487036a0ad42448093014e12f40b78bfea07f1f6c81f901f206a18047fb8ab307622c4281fcad715b23f7c81ec601155d40ee5738b69203e1804590839f158d40e636686d720462f14572902f178618043aa8ac50f520ec41768b50a06f0d841df8ae11756407c58d8399169a0f947645013a06a16548098b22a06b2d141cc8b12a0672f342ca8b68a0632494436502f8d9a1b5c811859517892a6640b8813086e2a646fb8763178927ce4f98fd2a05b205c7bc8437164e32245ac4ffb902e3de421b8af119122bd27e1c8171ff63f226e2c361062a0efc1cf83b116322d2c7e18f9107ca26f44e188d911c621946e28eb4a01305a431f4fff9ffe2ddc2f08b629fff177c4d549f39ffe40244f98ba4a057345c79e902990ca270a80fcf79088e0d94103900c93e72e9c4f98afca01b38347dd49f397323ef47ee902715ba40344de89c31c1221944f98b49086e0f941bb848705da407a4f9ca8913e612047f58b8f0fae1b345c68b5f1b8e18041038ff7162d409e2f38b60a04b0bb41bb8486a0471b345b3502187621f7a80fced5172140764de89bb13862364478886520370cb41e68f3d0912)) (q (ReplayFast.packedGroup 6 0x3f7c4e942e1937a236474781d3004a0c541708449086e279c53e8a7b146621f476f8eed100e0f8c19680bb19c70a2442a42e1937a23648468e8f03ba0b8467189e714fa3bb476f4ce3938621941f28489090e02441768ce314961ce452b42e1937a236484689bb11e2238c0ec81d303ba0c5440383e3065a0f341e580bb017e04a444c889b112e223c46180ed06920b8485acff716210b864e18865137a3824244848701220b841188bfd04d2371c52590b38cf2293a854c077062a204c4de89c31d1e2364432903f2152112c46790b31d6a0cbc1f180bf100e1c042dd9060a167112c40989c310ca233c4de88d9062a26ec47888e303ba01c4853880907c60cb41e680bf02ee0d247fb8a752155429e0ee8e310c3e429c6c0461f8be62d92038c1d303ba270c43288cf00e201ac4de88d9207e423418a8c851382254c4dd88f11d1e29f45a790b31dda1ce44048b5507c60a2419683cd017605bc42a88710c3e164c33b50b39386219446789bb11e226f44718315100e42b41f18b11079a05dc1a450b1990642aa857cff713bd42b64de88d9100e0f8c19680bf1fed42a603b8813137a26ec47889c310ca35b446c831521520f8c75a832d03ba02fc83050a980ee204c4de89bb11e2270c4328d6d11b2423418a8c851d1e20244038e310c723bb4856832f0e0226f474790a90b7716ec34b50ad937a23648468315190a077485450ab963a277c6c050a9937e39b484890a78be627aa848c7011a4636045258a9317763f3e3d187a105c63eba776c70113ce30e43a28e21169d35b646c908d062a3214471843707ca3f3c79e84871d6a0cb41e682ed0462074c05d81291f76226414488551456287c5258a57073e1b5c3ec42898b4a24c203bcd6b14da275c14486450c8e2b7476f86390c6e0c541df8077102235b456b83e50a922abc770c0bf1e7a36e6683832c8a93175c2ea80f501e204e430d857d099214cc3448f9c80ef29b44eb82890c8a3b7c61c82870c6e192c51189d514d601dc56b8ca9100e0aa42a48815181610c48488ad28a93275c5368a6b13aa288c144864b0c8a3b7c61c828700ee2b5c6c08ae30c6e32a44038701137a3a3c46c8691211a36e203bc43700ee2052144c2891ada2b5c21b88171ad6270c43289bb11e226f446c83e5086e288c4ea8a6b1d6a233c2a480769adb275c5368d8315d21d5485448eb886e01dc40b4289902626f44dd88d911e20a241f485491ad63ad2144cd6b0512112c40989c310ca233c56b8a6d13ae360c5748d8115c6204c4de88d9211a26fc73683151dc23ad477683e31ada2b9a467c3e5033e1222144c813137e39b44dd88f1137a23644eb8a6d0fa20c548538053050e0fa461c88050a923ad419880bb017e0a241e783cb0252111c21b889911d60e2a144c7010512097c3d18ae70e522ba22a4c3e913ae29b418a81df05162b8c1e58d81086e2b5a28ec0e7155d01de4de88d9211a270c43289bb11e20c5421b83e519c6121c1e683cb1d6a0cb403b80a3036e04a444c889b11522154467885b03c61354178861f0a3a1c5c2c98548a14f35ac85350a99fb62b9a853c813137a23644eb8a6d211a36e475a83e307ca20244038ad70c72304c6918d8115ce2ba47768ae2a11b0c541f58fcd81820cb26dcc9bf1cda26ec47889bd11b23a3c51189d514d60c547708ad7086e0f94671832d079a0f2c03b80bb036e04a444c889b1152230c42d81e31b7209a2770ca2313ae27545368a6b1b02360c5718ae903ae3fc443690651261338e4e18865137623c44de88d9062a10dc1f283cd07960cb424380a302520ad47e64be193e60efc5f087e9155a42345ef4be193e6338c5f08ee0a14b0054008803ea1470cb40a183cca143010c12050998dda14ec37949f793ee0d22770cee117b5424e44b88bf04d20f3c845c0a3025140060fe823a9dc317fc5b74be1877e2f8450b8aad15de2e145ee863306fe20244028edf07c60abc84f8bc11b021cbc845842497c32f847708b809fe31c5c2c987a09fd3069c33b4ee195b60dfc51d8a8313de2a147f486450c9619243e98edf1332268c61c89591a0223c44328eb9168e10746c0880716f21c047104eb9862a10dc1f2909297c318cc75d8ff117c20dfc1bb8aa516ae400476f8d811b0619145de8bd503ba3bb25f0cff10c66202440282af07c63aec1df90991d72191477086150c22017c03f8aa517c2427c2e28a95213b1cbc75f4eb99fe218cc40483e3100a3aec1df8eb9213a427c8508d810e5e1ce454e8df7154142863198ebb152a3fac6c18bb91bee2eea84fc1dd10be3ad284ec6331d762a948008d831bee2f5275cc633101220141578eb90849426e0ee8696a13318cc40483e3062a421684c89bc9fe318cc40483e3100a3aec18a83bf14da2bac76f8ff1137a42647e58c4b883e32a4625855b0c3242142e24ff18c663aec5368edf0c8a205c21b8ad71fd6360c7f88ae6a1332364822c32d205b02dc2e04ce393e6338c5c18aed17be425481686450c8e2e543eb85d70fb603848229099177e1b5c3668bd717921d6440a8c0b086e2c9c1cc8b58a1331f6c84a831503ba42645ac8399164e111c1a4905511c1426618a843714260f9446a8d01183224141a48f3d164e0e7c5665045862a26f480d88e316b20e6480b8b26a05b2bb48228bbf213240b284ac36506ee) (ReplayFast.packedGroup 6 0x21e442e889f129a06a42f2864e9c3b2ec46e4c5f916c5285e54889fb1b022ea40ee8a171afa1c04348895f11ba41ea50bca9113f636045d481dd0fd20c545d8837f213e0f8c3e98999133e265c6808863192a0cbc05f8ac1142e205454889fb1b063f6c5f0cbaf0eaa2eb250bc5af0862111c58d839709520b7c11d81fd06ba03dc2f1402f97c200bc5ef8a1719c717dc5664aa18b4a169c4284a9d8fd21b5c3668bd717921d64103900d1029285e5768a1706fe42545ed4a178fd22bb418a85f517b6285c5ac843707ca2a245098bbf1fe61f5c59386d70d9a2f5c7f28bc8951323546808c951a2e205c5ca86450bae280c07b8b26942f17d47ef8bda940723844dd83491532205a4e6c8b5047500be5f089f3005e1fa44e689d38bee2b3a4e6c7e90fd62f4c5778aad142e17d45ee8fdb16b60ddc50b8aad1fb62d6c7f989d3140500be0178aef0bea2f744e6837706fa279e5ad8fdf159d273657785f517ba0c544f38a89159e27345ad8a9587ca3b82544c9e715de17d45ee8fdf16b6280e1f2831520763fcc3eb8bc10fb62ca450988d51a023064482834720ae081c83849e795de17d45ee83150bee2b3c4e68ff313bf2d6c4e9c433165127365568a171b023f7c6be8bc1159e1c040ee80bf1b220cba4e4c8910446177432890a49123088c28290a4805f00bc2ddc5f5013115260478093048502662f98b6c812f0aec162823a80ef01c405483cc80e30d247a38fd901d901868298b2480bb338c44c405b8bea2baa017c077005e0d941bb837d216a01dc1be837706ca016c7fb8a7480b70c5403b805b06fa0ddc1b28061217a42dc6c18c1300ba1d547ef8ac880c3201c402841d215d016e1be837706ca0d8402d80710c8a191c04b806103ba40744ab8c95102a10c485b8edf100630e415484a8812f29d45348e39151101c61b2837706fa016c3808361102626f44df8e8f11b239b42a4880907c616ec19880b700e2025c04c811f14d116ee1be837706ca077411c87a300c22a547358aa08a93204c4de8e8f06ca0ddc1be805b1c62429c038d01d00c33fdc855405d9fbe2b1a02dc807100a107471890ae805f01dc848802f00b60174322864b0c92191c408807100c2387471f4061862a0efc030880907c63ad446a88ef215901860308fdf0bee274a030d0bd1b0617dc6098c390c6e01843aa8b8f0c6e304c2a48ac680e30c54403880521720f8c20e8e3111aa30e460c88ef139227341e683cb058221cc44890bb069202a42fb80ec80bb017454e80711c623724404881707c626f446c8eb480e301dc02e8071102e10c47bc87010902431a038c701062a26f474788d90b750176403880507c610747188eb51872235464a8f7913bd016e03b9091005e0c541df805b00ba1914323881113ce01c44798a0310120f8c856c3cd140f048430a46718ce21222501ca070e020c5431c82e107ca3b024f3c3bf0ea20c54403880507c6387c31c8eb5084a235468082a711de24141e6812113ce280c854cb551ddb1d546b6c75916a6282e3408b5094073cf424382ed00c1279e3e180d90aea186a02ec3bf00b601dc017805d00e226f440b843705c218e44f38d6d169d279e40483e31d6a236c4ae807700e226f440b843713cd27fe26c869693cf1c0434b84d916890b864f38d23182642a2038ce8f11b23ad41f183e51dda202202ec3bf100e0f8c75a88d5192a3b9c40b8437218100be0e781dd00ba2a744038805083a38c461c802f13fe1ab476686cd14161d64501405d80e207741df82e10c8a016c3258a07217d016e02d805d1c6210944044a07940e42b43a28c391dbd42b65038edf0c72348c85650bf83ba1d441df8807100a387c31c8425054e42fc5a790c316aa19e4864c75916a142fe40382a7100a18e41f188110c8e19140ee8751077e432468089051e7a121c85f82ed21860182864c807054e201431c83e303b2074c0ee8751062a0efc846832d017602fc85f90c300c20bb43aa8761090e241447883cd079631d60948c7504d101860308ac90a922e42861c6d70f7d42fe0308b8b0a922b0a170c3bf1dce205c21b82e10fb20e7c858c5f7156d35b6397873916a637dc5aa42e1969e3fb436b875916a901c60ee83151ada0b84225864b00e135b66b68a9d940e42c454a8e1d0e5e2a843aa8a9c940f27fc3978739140e1d5450550b1a17a36046c190ad9826407e5dd8755177135b64de88d921710b866b686450c92191c1704d6d938621944dd88f1137a07746b68b4f203e1cbc39c90a996a61d545aa501f83ba2d3c18a90ad1622407c33c8b50a12301dc854864b217e424440a8c0b086210dc8618dc9216242ec38090c7a18e236c4ae8e20a18f0c5475a832f07c602fc40490c509520aa4857d0af187143161d88399156542ee4038805083a30e44efcc8313bd424618a89bd137e3a3c46c8e6d190a423481f8eb507c60f9440488071c6218e477690c521764242862c9bd11b23ad41f188070e023a3c18a85bb8b760cba85fc07703ba42fc40a8c0b2186372485850c3902a10dc77490c18bee3fda85fc07703b2077401290a90c8e19243258645062a26f44dd89bf11b223c4736908d05c242e485d90bd212238c440483e30c2a04846e483cca17b18e46bf50bb8e0227244e689ff0e723f3c50550b9900e20141f1841d1c620cb461c80bf216f)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c876cb2516ae2b2c8488aa520a6410432a865108ba3b0a867c013131d432e59290cb159542fe867831507da428c8559085135e26a446c88ef192a321475a903f065a28a41e683cb1a2e205440b81d301460b0432581291132226c44488c3018609a43b1893110ee001c8728a9318fe2a5a842c31507da33b430e90e1210a205a002c64b07da1fd46438ced0c4a428c18a90e310b6001401a8a2b11360d2409488e111e20f32851c31507da428a855c31507da42fc876831507da33b43fa8625190e42ac8708817137a26ec46c88e311e2321419683cd10e2028c80e888902ee030c1a48603164942fe18a83ed217e43b64d789a911b223bc64a8c85065a0f3468b88170146192c09488991112030c4988877000e43943018aa2a17f0d0c18a83ed19da1fd43128c872156438440b89bd1376406c46c88f1190a0cb41e6885b016e028c44580c30c0642fa870c66919d9433e86f90e106ca0ddc1be90cea1c30c541f690e1162a43ac851cf4b135e26a446c88ef214543ae54189ed062a0fb48758817137a26ec46c88e3197e23c41a48ced079a05dc312901ca1d728ec54189ed062a191c8718b7321d332fc50150e194762a0c4f6831521d2345c40b90e121ce4392874d01b19062d1a873cf4b1a423d02872c6490c960c541f690e3135e26a446c88ef192a0cb41e683cb102a02e484b50e38c92192c18a83ed19da1fd43128c87185e21d45fe897521c620544de89bb11b223c480e83cca1c70c541f6876b05821d841e5872311e623645144c87862a321a7f7cfef0185438655d8343218219147ef881720362d1a86fca8313da2e041bf87d321bb0c541f68999132e32fc68088f1192a33b47a583cd102e1894325901ca0f7111c21b907b15a62b5c7d38c8315d54356322864720a62b7283dc5b9077e00bc7b4907b06c21f6c86a50db816e0cc286cc6d71911435601783bf1ed216e483d837f088e2c941be8acb06c2435286bc763178d43562189041212342445c950d3a05a0cc2868c1d90661432e322864720a62e4a83dccd7086e111c83d86012195433e7fb8b14a19b0fb446c8315065a40fc6428ced1e96189442d888b0186029c498507b888e10dc83d50cba06a1f6a28fc44908960c541f68649102221f45fe8855185e424c28f87110dd5430e224844b10e62ff444d90c2a18f28cc7ef8a1ea18733b431283ed0fea3d2c2258315185e0a3c1e78129015a2432860cb151576414c5b94cd787da0c5466b89af11b20cb405b8cf7086e111c3e990bf964a2d5c0258b6d1ec6179c1cb8b9301ee046a66bc31507da33b430e90ab19ae236467b832d016e1f4c856c5c1170142ae55185ff14fd335e66b8f65820e3d8a66bd0ab19ae3d9456550ab8bd242462f38b6ca077074c6134cd799ae2f9c5c94cd7886e111c218903b19ae28cc8218a2aa077279482189dc9dc3138c2df4cd7937a23cc676862507da1fd47a5844908960c547708669102621bc81d83cf051e30bc43a8bfd12ea1d7c3918cd7145140ee225831507da335c80ec315207e0cb442d80a3113604a2770c9bd11e633b431283ed0fea3d2c224844b062a19a4409886f1dc20f3c147887510b62314134900d801200342d64ee18892111c22580ad0252226444d88b110ee21cc42d800d1a5a076481f82950426236c431823a8b7300bc2dc8bb515de3b844f3c37f06ee0df44f38bdc9dc3188467689af11b20c541f685f5065a28a45ee80bf178240ec56745b9805e0efc7b4900d203a2b8484890ab216e0c541f68ee1102e26f44dd88d9197e0cb42dc8cec9dc30c541f6817b079a23cc46c832d14523b82855d09115c242b485b8a8f13f20c541f690bb2156205285dc76b0ede42e65d68681175542b68488ae1151e27e452390ad216f0ddc1be9078a16b0c54857c931135d42b618a83ed213e33a4855c9bd1376236465f88f1211a40fc67683cd0c5241c444a886ca13f0c541f6887310f2226c84f8ced0fea18a4315886d190f40fc1478c8711a9427e18a89af1352236447790710799424657083ed17620dfc84f8ba918b6265c64a8e3f1029407618a83ed0c4233b44d488ef192a0f341e58815102e345c160864500b617cc2fb8ad9135e0fb4848836506ee40747ef8b11214f414c5a4509191b20c5419685b18b6224c2030c0c10661016e324864b0c8a016c3108ced135e23642d783ed0bc617d42fb8a5b15462b2c5fe889720e20d940305071862a423419680bb025140361df802f1ed2111c21b900d20e2424458d509598a2228a848cc83169941c621b844720e243045695071886e42441be907121220df421b84471fbe4072848c62119da26bc46c8437088e0c541f6832d017e41ee80e8fdf20e33fdc7c8501d9fee2aca806d00d00b62b82806c5bb17620dfc3e989f386fe0c541f68999132e32fc6808ced065a16cc486402f877e27cc0178a71161640348438af8989718cc402880918963b7a806d08115fd3f9e583875916053f665828755160d387640488070e8a30e250bc43715e2320c57a402f93e60efc0178bb31522285c8438b76942f2ed45708a8f148e0c5450b8b4d07ca0ddc70e81a914260cb4770cba9017e3f9c5604e6b989a2eba71fc6790cf62eac71cc763175906a61bb83e5086e1fa418a88d51a0223bc64a8905079a0f2c40a8817091205ec16085730282) (ReplayFast.packedGroup 6 0x2b9c3408ae49503063c30c465f8a42283c0179127223a1e7c4248a810cbe17242ff87e9102e10dc21883bf1f453fa67d78fe895030dfc3e989991a0237dc18a86331d7617fc2df85c1016e0cb419783e303ba202c5b2855b150144760178a0f223944ae0d38873114144763f48817086e17fc88e4f879f0e1864894c6891d7d449e50787e91ef217fc7b18be72233414c5894f3f84420d5a540ca8116d232a479f4aa582b202c4015485f862a0efc42f4a0f8a421fa418a802f077e191488c8aeb17b62e8c5078aa50c66184430a812122362054891912516ae20fc5ea8755179e14a42978ca910163cfc60984e902b21712892c31507ca3cf41e688f11209448e5d18647172619148658365222e44866808a02a23719145d186330c2a191c5c9844721962c9408385d72236170288fc5950f421ea414a82eea23b2d1441f8b6aa23703ec0ac802aa23314842ff8b6f0bfe191418a83bf22322b7c879885f90be445a88cc37f0fa6191418a83bf133234045b091178c663aec2df85c10c2a184405b8159016204e4262854d065a022403d83e30a66304c4054da5862a369288acb11214e2ada886cb2320a62e42290c521221a2ec2889c44720a62c6a886cdc916ed425e18a832d079a0f2c05d817b212d44262fb8b749e7f1cbc4054da587d63cfa6a4c547185d2a5645f8268942f17d458a49e7862a0fac6d24917862a2a522dcc5f515b514862dd8916805f16e401783bf1ed22c345378a2713b22bfc568910913ce26f44dd89c311c632fc478887b142e1894313910d15e20c6c2239111185e21b444a88bd1a920dc41a48fbb01ca038c88281ff04060f341e8884d17fa1fc413487690a421baa6a4c31b088e3524888c3ef0fea0a3c1e54d499562111c313862514de276443688950fb60c6c1b083b106922bd48828d48a21b21947f98ab1221a1f6a887c44b08922ff2886c36107323fec57a4a17997e285a86cc5eb15f5285e45c8af50fae1f6c1b0839915e2111c7dd8207160634343668a39160d279e2dc802f077e3da4586910915fe279c3348a1693cf2bfc8868ab113ce26bc4da88e310ca436450bcf79142e205a87dc72113594366322864715f6175c3ed80e106c23fec57a839915e2405e18d90169ff710dc87149e794de289c4ec87f70fe622e41f783f115ea43647bc881710263fec578844b089243ec4f38a39185e2c1c5fe86d11a5a2c0a86cc8b915ea43646058c8315e1443657f8ff315e2111c7bc8c0b1ae6191486c8afb197e35ac86e510b8c062ac2884c5b9220f2c24881caff0bfe2bda60ec207183a1f4a86cc7f70fe60fbc1f890d88a97152c06c50fb99121b5c3668fe6a1c70f9c0d28488a1bb414c578831b140529c65388011002a004c4b950d995fe19243258a6f144e276486c8bfd185e1c7c3888b010cf62c1286cc76f0ed642ee58186811609279e38f871b1602436458345b98b72279c5d3509f8bd22e5a4f3c5b913ce2b7a7fbccbf19d9279e4f3837d06ee0dfc1b285b91fed3ff67f98abe9fef2e8c7fb8b189b8b18845ba49e78b722b7c2dc8b990b720efc0178f691ffa428c4fa8a43151643743e98ba313ce235446e8c95136a438c40b49e79516290c4fa90a313ce28a45cd8dc5157e4394835c817137632fc8424dc59b8a26a464a906a9b8b2a2c52189f52146438c6e287da9ffb427c21b84471ff93e8e7b18b5f1f46410c5a2509f974610dc5a58447163210c42f48603170e410c55f49e7862a0fb44f389f514862a2c5ba862119da26a44778c950796205440b8ce90582192c84f4c879aca205a4f3c9e7190e2dd2830cb7b0eb22dfa643c31507da188467689af11b2321475a908d207e0cb451481d3017e02ec3108ced135223bc4d88971086e290c545851f20c1279e5ba85f5174516e66438aef13ce16e46438aab142a2ed418a802f07da0efc7b490bb214641dc5ee910311aa237460c88ef136a0f341e58ced0fea0a3c312885b113644141a48b291fe643ea882c177015204a2881cb8520ee2f741df8f6921460c541f6832d220626bc4d488e311de0f347b780a3159e030c7f98885165222541a481770251440e1f6831522030cb405b90ff99da43f630e85c0a177321c5da907717ba42ec87dcf6f159d42ee7f98b2908663f7c5ad507b8bce2e5a83cc179203941de2ff8b70990f16e41df802f1ed241ec570907710a60dfc1bb837d20f22ec2429ca8f13f2291c18a83ed190e26bc4d488d911de325419683cd102a205c6748143014642ec0bd8852990f0c541f68ced0fea151c64390f5028e05441e6832d11b223ca87cc147079941de21b8b4d21f20dfc1be9077176143e621b8b4d088e2c6c4a38c83176143d6316885b1289251e67583ed151e27e418a8ced0fea251c877c151217f217c19649478a8e18b44a3805910be40fa83dc5b9005e0efc7b4907b217e43bc1b090f506c229b47e58fc507022abc2f48add20a6410432a865108ba005400890f7802624f287ac7db15d543ce7e2838121aa2aba877c9d514d60c541f690a321de205c4de89bb11b232fc4788eb5065a33b41e683cb051606dc051862510e221d442d88a9118a226c0f181291b6e43c60398268a1df428c5118a6b062a0fb4325864921c226bc4d488d911de325419683cd079620540519096a17f0efc7b490bf06c20d941bf837706fa)) (q (ReplayFast.packedGroup 6 0x3fa202ec8d90fd20c545bf8a5714122d5421b83e506ee233c1968eb5079a028c0e9805d20e127ce3f4831513e62a243258a81086e0f941bb82ed102a121c3b08755120e241446c88f1207e0cb475a83cd0796028c0a181d318e92a263f48817086e2a065a385f3168927ce3f4831516fe295c54f8b55159210dc1f28377102e345c40a8ce90c8a2e448298b2314063404478908d212d16ee1be85bb13e6270c4328a8094fb16543d449f386fa1fa453e88150eb22a2446c89f3122e284c5bd8a9d8cf22de2544c907150342444f94a7d886e27ce2fb8b468b772dfc5aa8437122d0b8617085bb1749217e1be89e7207e30ba2ddc05b005e20ec2dd89c310ca2e8442f89c1886e237e1f290248b7716ec017805b10761fa418a8ba111be10dc1f2837705da205c24386451f7a241c55f85d711c6414c07083491631237e017805b10bf20f45a5462f886e205a2ddc02f00b620f42dd89c310ca42445a545bb86fa20ec41e85bb0fd20c5440b881519d2192c5218a8b16962e841f29091224a1d84483887311b2226c4f3832d017204a22ddc83d1f910b8602d85af062a00bc2dd82e111be26f44dd89bf13823e1c46c88e31cda254c5ac8841211e2b341d8862f164e0d941a480e10fba012c54e811b1cfe2efa317cbd711e2284455385af0fd20c5462d885f1ada012c5b7859513e61e8431783eb21f1217e5eb875510bd27ce2ca85e70cee2e540cc8e0491bf2a9c52f85af0fd20c5440b8d1719d219143258b950bae03848478acd20a62c9c1b2834914062a2460c88f112063ae45ac83b10fba2a7482c8bbe85c316ec02d85af0fd20c54017883d107618cc1708815137a26fc7c38e8f11b2238c7368b5511be2adc2e085bf016e27cc5888365068e0cbc196823107c636f43d149f3899e0e7c3ee8a8113e60cc41f1880b0e021a9484d8b4e91bf0c541df837d020e18cc2e085bf222e02dc552832f065a18640ee83e30afe2d3c84e880a85c318cc017805b107620f42d787e9062a0efc46f8eed1d7626f47c388d914fa2adc58883650b8202dc069832d05c237ba75dc6331d76205c32286110c2a17042df84c5154a034c0648139011244a40404eed8b5e1fa41df8eed1f0e42a2776c633102e191430a85c1154a034c064839f027206340c5835891bf00bc02d883d11be335e3008b4491bf18cc2d787e91f0e449440b812117f516ee02d802f11be26f44df88d91cda16ec1b0837d1dda335a62dc6450c8e316a7b2c693177d35b61748d6d0f513bb621b844b062a20f441d863313ca29ec5198b550b8202dc77683e913e60cc41f183eb10161c047e749f384721ea42ca8b4487d30c541f490d08b7700bc02d88df137e39b44de88d9086e111c4f98b590b76423c66b4d6d8b2a2dba66bcacd088e2c9c2189041172a179c5b749f3886e112c18a883d107618cc7c88b5513e62adc1cf85c10b7e1f7405b8a81865a0cbc1f181dd10161a945a749f38c6628cc53d903f062a32144f38eed1f9e1c0440583e32089237e21b84470fd227cc46f86450c8e2044540883d164e2b3462dd05317292a063f48ab7214e3ba24f9c4370fd2041c46f864513e644bc5ac49f3907a423a46fc81311be2d6441d8b551bee35b24a3ca0f0c31237e420883d17ae37dc42fc75917a21a045e4465f950218422ddc399107a2c9a27fcb810b762ec202dc65f1746197c57584ff005e1fb4422805b06ca2ec41be8361090243b22dcc8890185016e5d88aeb07da1fa418a85b910be2e043108ced135223bc64a83cd0796205402d88168b732ec42dc8aea8cbf13fc3f4865f15c20dfc46f8b7713e6316a46fc5af06fe1fa44a3405b8582016a32fd0471f4e13fc2fa87e90cbe437c42fc7e90b76335a32fc4ff0b7316bc3f48cd7214616bc3f48cd7215513fe27f89bd19ee16e48058ae08b7313fc32f85b9013302645c045b9937a33dc80185b88cbf13fc4de88d90fd20c541df885f0c8a197c5758bdb1746446c891837d222d197e27f89bd19ee3d9427f89bd10be191446c8315077e197c879911715bd217e42f88df174544de45e8268a26b13c45fb513181ee410424e811c9cff02dc73f5091886e416e1f28f3c9ecb400c57648df90be2b7c32fc65f09fd217e27f89bd19ee217c576900317b5217e2d784ff137a248c47188d9062a00bc31988df15d63e1c5ab883f17aa217c592844706ca0d241a380e116da16542f38b930bb217042df84f1016e133c28c8235065d217e27f88df1eca2b2c1df885e9f0f1fa41bb901a90bf217c848462f8a8e18ba46fc7e9077e180c32f8aaf0bd22b7482d885f8c66170406480d30b7e3aec829865101ee17642618f870081197e4de8cf7200513fe18a852109fe2ecc5708bb106fe197c32291311582217c7de90531636444c2eb80e111be0d2242fc64515c20dfc42f8bb2a2671d545d747078b221c1c3d051318c8a2e64083912f8c6642e630a8a0f954a170232fc7e9005e205c4098437169a20fc5d78df70ba31d6485c44ff8fd200bc5078817102610dc32f912f17b5002e061800b014213fc2e8512f96ae20fc5ea8759178e37dc3408bce8cbf1fa45078f79005e197c4228b270c062b341cb8acd0fd23de45938817086217a48208b94a25b063c05a5127954a186232fc7e9141e204c40b8437005e197c56b883f15d244766fb8fa38eb2) (ReplayFast.packedGroup 6 0xdf487383ed135e26d446c8865204a438c53d8a3321c916ee21b8f9116962d2482985d50bae2adc85c80fb06fa187431a8ced005626bc2e188d9098628a44ce867f169d001e2d783ed0fd20c5400385bb102e26f44dd8f8711b232fc676861d210a17041b080b7066207743ee86d7169d16ee1f687e9062a112c22484371f22279453d8a33156e0e7c3ee86d70da22d3c5a88b4503ba0b8443c8c5b135e3a3c46c869309bf38ac19842e18eda13d470d8d2c800f1fa41be906b06fa10dc1f687e9062a001c1968a29016e2d3c2e0861d19da26a433c867b192a2d447858b52800f1fa446a8ccb086e28cc53d89e50892112c3f488d511ba23bc64a89b510de430c5a98d2d1415001602d805d07da1fb43f48315005e21040038645000a3ef45468ba105c2137c55f90531e0e2c6405b844706ca448419642e19516290c4fa86490c961fa418a837d21ce439440885bb221e26bc4d888d91cda217c81f871b1f9d0016323864b10820fb43f4831505c236f400288c306ca438485189af1352236447188ef065a0d241e680a301da332488248c38c8e1924325864507da1fa418a8faf1dda19a467689af135223644778c95079a0f2c40a87610eaa01e443988c51136230c0948053028609a40e983309187002405183e904d1001632386450fd20c545048a9f15922e44461905306ca43a40024dbd8c8e1924325864507da0c541df8447102243144618faf1dda36f467689af136223647369025208a400c09f90710e0a1c5484785d50bae1f7484b8ab316422c7407a80f10d9a04e466a861b0a5e142284bc7dd0bae175407b80fd01f62b1c561813900561b3466a859f0b85423e5c7867b171541c632386450f42165455c911916bd4116174871d0f45409601180250661400e2248975200a3fa638d87a09ddb287c5159053147d36f622384310c8e3bb433586270c4a19147d788110c92443c8028dbd1fd13ebe5338a7320a62a1a461d10d15910b86325884107da1fa418a837d21ce0b847d790e1135e26a446c88ef065a31cc81f83cd079602e40e981291136230c64a88150ec21d541344faf86fa1fa418a90e707da19a467689af136226a446c8e6d12e223bc642832d18e640fc05c81d31f5e3f263008a369f5f2044224864b0fd225d428f8eb981261ea273fd10f200a217c6dec2e90e3a236c73687a6943302e40e9851e938b0254048867692872d84303c5e7170d16ee3f483bf19da3d2c52486250e3a27d4545900489bf0ec455f41418bd62e1a003c05b005e21042d7805d07da1fa42dd8141137a26ec4df8e8f11b2248c7048cbf11e239b46768f4b0fea187431286070e3a1c544a18dbd0072271450c8007006621c448a8a3709be165428c4dbd8fd20fb43fa871d0e0a33b4312861d1e960c546de90850796170405b8331047239fc3ac8eb89cff18742e080b70662074c0128e7f1d7319cc3d44e7f8ec209a4462887515361a0454b4dbd8fd20fb43fa871d19da18747a583150862112c22384491b7a3bb42e08975016e0cb419882390f521d7c3ac8fc89b7b112422583ed062a170405b832d0662009411c89750f521d6475c4975812a3eba4a1c7e906c2431422390848c0f0c545048a9f15920ec42e080b707d20cb41988875046607744ba8bbb0e46371c3ee86cd178905063f488171ef210c48628141143e28ac8208a370bce28fa0a0c7e91ef2431440b8449089610c4409884109021f446de8df70ebe1d6473f8fc9135e26a44d988d911de254c0a08a6714e6410454341418892112c21885af07da1fa48878879117e250c80186270c0e014c18a814902820cc4805c3cf03a609a2801c879128616bc8958fe90c0f19dc2ca86069fd3187431285c11dda02dc1f48c2e9f931f741f68ced1e961fd4312871d0e2a3bb482f86cd15862c748208b8a9ddb27744f8904113a139fe3f48f79218a21046de88130eb239fc7478eb89d77179c53f4eb98fba179c8118b6503ba339a73fc7e910261d643af88170892112c1f689af19da3d2c3fa86250e3a1c543ee8e7f13fa1b345004e7fa0be1b346f7c5e716c936f63f4881708623de45918ac91ada41045c84d6d8bce2daa62dc3ed19da3d2c3fa86250e4221b22ddc05d07da0c541be85bb137a26ec46c8cbf22012a2605b90fc8b77016c02e802f10821fa47bc837d05c228c42dd8f8d0cf62c722ddc7e910260b843ac837d14620e642dd49178d9a1f722ddc6010fba408c5b242e18c022daa02ec05b0fd20c54017805d15da29ac511883d15ae10dc1f282e115b616ec32286490c8e2b744758aaf20a6175c56980e106c6280c1a48d0111e2239c846909713862052475c379122d16ee41e8adf15ae1fa421b8817138621948488aaf1446275453585df15ba16ec1b0836315a6414c07b86550096046c08e815f036116ee18a83e50fd210dc40b89bb11e20f2c4e18865137a236475a88cf051623aa170c05d15da0efc17086450c8e2b7c56e86330bae18542e0818b01662a94069813885c30174017805b15da20f456b84370fd2205c56f89c310ca424455783150fd20f9421b89bb11e20f3409086330c3218542e085bf098a15fc0648ebf0d1224f202ec05b005e0b8402e85bb170527ce1cf87dc8b7717cc5b7405d907a20ec2dd89f3137a26ec4e188f110ca01744e08a808c472ff443986231142))) (q (q (ReplayFast.packedGroup 6 0x20543aa85d08b330fb42d844df8b5e1fa4429406191b20cb2005c02f00b600140038847175e111c58d839900c22ddc005864504722b048898fff171108e62fd8b62801700145bb805b088e2c6c218802f000e2ecc1f68ae1151e27e452383150472002c5608fff20822e2211cc3ed0fd2235446e8c95136a204c67687f50ebe18a4315871d20090186017805b000a001c423844716360e645d78bb307da2b8418a84df0c8a204411c8ced135e26c474788d91246382473685991582444c3ee8b890c462ea40ee871500c1188e36685bb96c6353c5d5459990220fb454789f9148e0c541be8f41065a40fc05b8b630086166480285911fd116662b785671c46146211cc81107da1fa418a861d0b8202dc2cc87f51dea26bc46c832d04720cc226fc05b005e00140038847088e2c6c1cc8baf17660fb43f484df0b6326ec65f87f50b331c1438a8bad0cf62ea226fc3ed15c21fa418a88130fba41d45d481dd0e2a1fd44d78e8f11b2018626f909a800f2b845478a470fd20c541df883d10762d345d7843707ca0ddc7648907120a240c46c88f1192a40fc75a83cd0796205c674881503a605ec1608bfd0eaa2a52002c005000e330c56d405d8bee2aba003c00500ba0fb43f6805b0fd20c5401783bf000e2b7c0308ae91082109c56b8599102e345c3228add0bae03842d88aaf21aa2b4c1b183491d2630643368903091116c6083837921c642e4482861d1fed16664208ad715be16bc4eb8a6d07da1fa418a89bd1376406c46c8cbf11e20d841bc8ced0fea0f341e58aaf0c3a1c04090825b0b8216fc3ee80b701a61eec19881cf056201a428fc54d0c3101863f48061102a1d547d142e9997e2382030c9d514d60fb418a89bd1376236465f88f119da3d2c3fa83cd0796444430e86250e0a1c54438885b10ea22a444d88c500c204a400480a303c60cc2030c07304d217040db90da800f016c0028a2314d601741f687d10fd200bc2258447089210dc5698ad7073221045748061155e43543ee800719da26bc4d889a911b239b464a88130ebe1d6443c8ae5119223a4366838b15b22b8c63985950e2a077c17787aa80c3001403040c18b2a2b62030c60115b1001e57484370892112c51189d514d61fa43128627000e26ec4df8cbf1cda1fd438e900512ea21d43af88d105de1ea2003cae9223a204a002c05d07da016c3f48315005e001400382e91082030428f862119da26bc4d489b511c623bc64a8865079a205c68b8ce9102a05ec32285bb00c2024c53d89db1f5d147e06087e9168e0ddc80d90a3102e345c8758645218103061f683150a3e0df43f48b470182406c40b42e98fd20fb418a82e90b32191432586490c8e16c43108ced135e26a465f88e3192a20542dd8061150e3ebc1b28a028b7700d401b8a1f147e0d3c8298a2a80c30c544d488ef07960b041e689af11b240944398bfd113642d42d38aa10252074c03045b185d2166432386450fd243041b290a321d516661f687e9102e26ec65f8ced0fea18845bf87050e2a2df433d8b7885d31fa41f6831505d2205c060851f8c42002c1f4cd2119d903061be80c10fd20c5487389ed14764392174c37d01820c5487383ed137a26ec46c8cbf11e240940058c73207e33b43fa83cd07962dfc0e986250e0a21d480e88c521e1001e21b80071501002e1be8d96800f111c42080070c8a191c00582e921823ebc776831507da33b44d788d9135223bc4d889711cda20441f4851f062a33b43f485b1135d147e19882390cde17cc3d48b6a87d30c541f690250fd231cc196903f211a074c05d851e85d31884860400b87da0c541be80c1001628ec31080bf19da0976690832c818317dc541400b8fd20c541be90e707da002c67689af136226a446c897111de4094639832d207e2862005c7e9062a0df487388110c921894310866b13da39fc5bf4007888e001c86289c50b7626cc4a988c30fd226a464a881311de26bc4a088d9116e10dc224844708960fb418a80c100a6015c0ec83e90c46002c05d85f310be443c42e887d2256225c49a886b116219dc09480450b320f3c3ac82e904ba084c11e400b886e1124223844b08622c545bf8abb0ebe1d64887885d2256221c49086772082030c2ca8b730b56002a311c449088e112c2188621162a2dfc55d875f0eb2443c42e8887124241040618b730b56179c00540c18b7626cc4a988c30fd226a464a8813062a0fb44d788d9204a26ac31180c10662074c2f98a0b10be443a505caa11261188e3f48813062a0fb446c9025086e112422585f310be188c5b549ab888e10c458a8abb208226ac5b949c5947617cc51b48c3950618844e2485f8ebe2daa2ddc44908960fb43f48ced1e961fd4312862113da2a0c51d8b7f0e3a1c544ba900516f21d7c40989bd137e38248668e6d0fba1ea43668b5d046e2dec27a86b6800f112422583ed0fd20c541be90e7000e26bc4d488d911de3254639832d207e204c0e980bf150628ec5bf8df70ebe424c88740078fd20c541be90e708920fb467687f50c4a18844f68a8314762dfc382871d200a21d43af88c5102626f44dd88d911e231cc83c900a800b01741f687ed00b61fa418a802f0b5e001442380070c8a192c32385bb10be230c8519085135e26a446c88ef065a40641e648c386ee0d9488a485f8fd20df484287e9062a) (ReplayFast.packedGroup 6 0x104c20a855b00d142d60978618a157258c35950a987b60a841f0445386263884760820712ae0fdc6388c190d660d2c1a3817d08a5429e1f38fe499231e8464887d2a1470af40dd8266a13b0f6c1ef82d31e9d425e0ee8dd8a033406434750938eaa1a3c846cdfb1d2f25644c04e7388d60f62556c53709b92a463f2891d8c1a2cd2489ca91002600444c845cd88e604022dbc1fd1ce514f61fe87210fe914363f087150eb22ab4409850d0d62355474b89631c12009c2a18959197e260c34887f51c461e840a9829700b215a433589350a2a165a286c7590fc22ab440987150a1a15bc29e898313023a3c65f868f0fe612d42db891d0b9a13f22dbc543122616dc26e508587260d5a82ec03920b914f63f08759155a204c2b7850d0072205484281810e2a388c3d0887910ba24cc490853d0d1e25744d887f30a7f14fc33585968a7b15bc25a853d09fa191c2cb4aad8eb21f8438a89bd137626fc7478e09197e39b4348868f1a4a347455687f30fea388c3d18297036a150c15b8153185e21d446588ab05de3c840f0450d8eb21f8438a908d102626f44df8e8f1cda1434347508d8eb21c548468e2313063a3c287868ea11b1d6438a908d211f144c3d0508d80721d643f08715130626044bf8e8f197e3254348868f1a4a1fcc3fa8815052e135c0a9908520bb30bc82e50858eb21c5416182b91a3a41e64b087a2a0ef0e8c6a15075906e3f7a838c18b01fd41ae3418685131541762b7905783022ff2822c21f073a095281fc0b906320cb2812c3f706f223647478333065602f405c83170d221a4c38f872109a2309a66dc5c10b8605a466d4c6d9f5a31b280ec013002a00f280dc5d90b06167a80cc4cf0b7d402e18287c2a00706dc14582689cff39fc4d84faf8fd223cc4de8fae9fef1c543d04faf87961ba440a4fa3912a44127c3c8f51369365e1bc8d96884b0abc2124f07898613a2776c8db12ba399e0ee8e669d93204c6fb875917853ae66d98d2b1bed39fe73687a09c7f00cc01b8a4b1c77077411f4e23812a3ae270dc7e9089238163b0881499a31d0c6684dd389b236ca665c54903ba2a4a546c605158d29b6121823f056e0bca474c4db0e2e426a309c37f06ee2d5a119ca13173500be7e587d280170efc017800b161a2b4457f87e9151a23a4536884115ea10dc11986450c8e2bf457d8613117226d465f8865152a2ac48298cca8c2718743108af90b82175c2df85d5015e42e407a80d3022604e46de86130afa167a665d0dd06d62bc2119c84115ea10dc1f387e915fe2b4440b89bd1376270c7478e09197e219445c861d0c422be454a85bf099e374c6658dbd16061f7436b82331601374e558861d0b8203242df843715fe332c6de8b030ec62c14263868912e536f636887dc99970d84664c67509112a561c18ffa84671a4c35982310466121a536ca8d00162c343f48a6f144e276457f8ad1160e3324325864915ee16546658a9510f234844d48c9514da205254ac76105c62a52665c64715f619142238af120a6332a690ccc319ca21b4312871b0fe5339631383f10fed33260178a8d0fda211c0058b0711d22c343f48aff15a22bdc2ca804b1992205c4de89bf1c1239b467287a10e2a2c043008ab10762179c57d87dd0d9a2c0c35983b103fa081c57880f71c0a12741ae4ce594da2c1a664c00b161a111c578843115fe2a34474802f0fda211c57b85e715f63324665c601156133261cc904099870fbc62dc71d0fe92ab668e87151ba61a42546c00b161a1fa457f8ad1005e2c2c474883d10762bd4583843705da2bdc2ca8a8d152b39bc40a4a8d90762c1c5868a6d8eaa1d6485d4a19870606942464a0b840e3eea4ebc2010d6526ae2df8941898a153427448e98016441a461c61503532a942e2400b805e00140d4800a8cdf13645b841a995de06a4025866e90a717cc5da466f976a0ddc5ad837d159e0d94594836116e2179c8988b968c4738ec33b41a995de06a45e081dd1452236c46e895d136a33b45da8621170a18742df84cf0d2508d63408bca83532ed40d488dd136a33b430e8621170a2dc42e086010b7e2b3c27180c90cfe26320d4cbb510a60fb418a832d016e31cc5778bb516e206a4322866f0cd218042f385c319da2b3c5cb84cf135e414c2eb88e31246175459480e109e20d2c11a851883532bbc02d8bdd18e60fb418a832d016e2dc402587ed176a06a45ad88470dae180487e8acf19da1f744d789b5073e238c4328b290c4610cc82e41a980b62f741f68315065a02dc5b88bb510822f642ca860121fa2b3c67683b1023e26cc0cc89530ced002e0028bb5005e2f7c00581a890bf18cc2df400b8016214e5c285f316e1002e577883d16b620ec5ec82ed06ee0f940058d01120a276c4e7848f20ae2ca4567819900962dc408e85e701ee2e5a005caef107a2d6c1bb83e5062a002c196462395de2ab44e7848f20ae2b3c0cc8ce48ba3069406145b182420f3a2ccc0b70b89137e05080ec835300145ee800500b741dc5da400b816e420c5d3400781a61702002c02f00b6001457080071766002c4208b4d09be2ddc3f4843713f22a3c2cc8815148e06a45098e3f175116661bb83ed062a26f44dd89c311b232fc4788865211a33b41e684890c5205bc80e44df86ee10dc26f400b800a00bc02d800717661fa45d7800b0b32)) (q (ReplayFast.packedGroup 6 0x1f4a92ec71910d93a061b5843d040e1acc4b48c5111ce26fc7409106930f1d544c38dfa9cb7081c72d525b8992142292cc7291009495e0a68488a4ab0fdc929c3130659494631587f6a49f456c6ad50bb85ca42ea926cc7708f9492e3b0844d1e3549263b78f1aa48f1f941f387f4a48b0fe424345678ace15cc3d05243887a3102920c52f0c2138967128486a47f0bb42474c9786de10f43e98c971d0d48f619e80af195548ee2658508a3b70a542434e318ea61c0c6aa4e1788623cf26cac13707bd2a163858690811b0e541ac407f87ee0cb203ec7151b2901ee62889bf1d51017e718805f1c2e2a142df84c709d238c470b8a850b7e131c2e0807d00f601fc02f867b0cfe14cc04680b123b548e68c18488a46f19942eb52358c423992919c1370c3148c66c28621130232fc732522f8b2a1364916c7a124573a5c34752299c162052913c4c709d1489626391d8a4473c641134105823e04740578104a44303542e0521f860e1efa90ec41f1825486e0ee8d911425486636e839d0fb1485e20883d8a42b1c0c3755213961e2d0c6778b3aa4230d6c8c78358a41f0ce4207c40d081e01a2906c46d0f1a20b2905c2b91c09482636a8c9ea40f1fcc3fb871b07e221b2902c3a90756011a901c67b0d022c742868b1ea40319540998614a3ff15740b48068a3fb104c40351fb9012201420a8d22a3f3304c2118808a3ef3a3c3494dc38e3e370a8fac65d23e7119441451f1906647be3c88463104d29d653a8013002200544ca51ed8cfa19fc4ca46718ce219a43fb4671936a219433842bb902a33a40ba82bb17f91a5e01380250d2d1c8e02c89770e4547ae3e98c5f1b65437e86f861494d329a40098015002225528f4c31306c60d1a8f3c165005547963a98b04a3c720a47b3835ea3c347741a38349040e039c56251df95a22c0c5788b0715ea3f9457951dd971a282c59851db8c323b3a85dc2eb186127ae4f590baa18727ac8614c6d93d631b2862c9eb218940764f5901c99a327ac668473193d61cc27a9c9eb1ea53fae4f58fea99b727ac66d4edf93d63b7a70ec9eb1c393f6e4f58fda9afb27ac6be489193d62242852c9eb214927264f589c8989727ac625408393d6020a7b5c9eb1ed502064f58080807b27ac01e408593d6021201fc9eb007d01064f580409f6727ac7d948d793d6235a713c9eb1c4d1d264f587489eaf27ac7ab4cab93d632aa691c9eb1a4536064f58d80995327ac6544d8393d6360a61cc9eb187101a64f58068982727ac6094c3593d630d2229c36508a53c9e65f890f0fe63d2c25c86250c423c9a8ecc55b09d1475e2a885329f3b27ac7ce51d5854e0c328e9c9eb010202147ce8666a3a3056c09c51cf853e09f28e6c41b02c620228e5c15f095947260b181aea38f057409d4c5d86d20c4c62e87d2a0af159c82b51c586760cfc1d481f6a38725ec4d385ef12a947064048167067546fe4f58f9d147946f60dd8210935b0fdc3fd41d58d2226b40ea4c27840a025c35941db83b607560ea8c26a3770e5422a8eeea37327ac01f803d06260c544ca8eb3127546de0eb8317065d46d61ca835c87d30fa463951b3831604028d8c3f303be0cca8d7c6550bad46b628485dca35718746cc51a98eee209a8d3c50d0039469622f8100a3471d8c74351a189a21a4a8cfc2df090d467641b87d8a33720f43ec50458daa41128ccc78b0cae20b20bac17302ea205a8cbc2cd0619465641687b11051464e1cb919181ee346a8c7c2d7045146364b087a8a3170e646504f158d660f6478a8962a3130bb41fb8ef4a30f121c8c2c7f5230732fc48251818fca1fd28bfc7e30fed45f641c8461104d45e61619178a2f706f40da832aa2f30adc2435177863e169c487517588220cfa8b9c5f712a945c63f1890ea2df20ec68650d1a1a212228b6c2ed14f940e61f99038a2d70fcc19591698522121a8b3c62119d933ce4328cf2a2cb09e41f051639152078a8b0c56f0d61457e16d847ca2bb09e423683e0a2b70fdc21e831306c626f44e1915991b2238c432832b068e08c48abc3f7090d455613f83de81d70c4c1b1843b01d60d227e6c3f51f99368e1b184331b45454e3aa8e86a2a30614082510da21a205a8a7c7db0fae1b6c1da514d8e2a1fea8a5c1dd1d31452612e87f4a28f1da443c5145889e0d240bf8816a2870b4413f4c5b87fa316a072c44f01ca0d228a0c40310b623e289fc6290fe544f625b8522a277239c1a5440190b623e42004d218fca348289cc20706e6337666e87d2a263102c1ec512f8f42144c358512988b620a2892c40507b1233e21a88cea2471fa42258f42829712340a58486a2431d7c3248812a23b075c550511b843a446617d82dca22f086c22e835ca22b11347a38814a22728f44c7510d99d22522883c43d068d39a63f48e68a2031f846cc50fd83ba37ae6f587d2a1f3225c8825065a0ca22940f04ed381ea06c24fdc2ed040e41e435949ef87661f6a4f5c9eb1da627bc2f989fa93b70bb44ed50f383ba0bb46ec8907090d43c608f811b21db06140d850eb906e2672873c45b106e20a2872c18d0c35438638a801ca1bf15fc30c50dd831206c2399c1df0d211cc6399873100d1436e1d590d581aa0cea868c3e3067d433627c84fb17fd4316210842300d1430e20984151c4e01a42ad8804a177421c3198809100a) (q (ReplayFast.packedGroup 6 0x10436453af8e521bfa9d6c05f0c6a18c403453ab81aa4ea60b185c0a71b0e4406a938c824b21c4092887ca74f0aac0fd53a5873641029d1c379207d4e8633e867f131d4e7e02f90c5100e4e76156833ea19f017c00a90ce9d87017c32b86591d854e6e41392ed06bd4e661b787d2a72f2f6421e8b549f33174c7cc539598e236ea9c9cb1b040e2eaa9c8c43d069144de1b791370fa54e3e7198c530691103e02f840ea71b017c86a833d18da4e2e155816908554e2615782ad06814e1e7fd9183248d4e1606883a306754e0e3108eaaa7031a0c342893ca6ff19fc33e893ca6fb017c0348c390a4e184287bc05f002a43da9bdc1f306794de62c093778c36323c308937582ba4c529b9c5d71eb302bc07f4d0588da0f6416a882c890706547ac417d86ca081c0ee869312ae257c6388c191176237435986b5068e0d2c613823b06560cbc2b8817d0526120c0a788791a094dc600b8c77072602bc50e536f9cba2062937c75924de34729b6c6310c314da621e8818a6c72e9c3f08ba4a3832f5c3f08bd89fbb017c8fc936326d21c04397880318261cdc0ae81671fba47041ef833f06c209ec0e791c5173637ac5d14fdd9fba47e49b18b32a6d3017c7ee91f9100e10842088e27165e2cd42fa85f7167e356455a53678bee2ad29b2c05f0026004400a893aa32f4da437f4fdd80be47e49b183bf1fba4d942108803083643142a78b991c4e2dd49b58ba1232e20a441385870f1a3b3c32e8fd0a32f2d2c8cb805f07c60efc34486870d0224e45ce93670dfe0b6c3c5801108e606440c68b19045a02d47f28337066a031c56f8049049d4dae3bb86ff104e4da6344936785a609f29b2c05f23f24d8c7a98b990c7a2dd42fa8ba30fb60eac837536380be18dc31c90c51ea547e602f91f91009470602f841123823d4a7edc05f0fce1fa43f084551f822d047ed8b3aa6c3017c41e8fda9de70ebc779512d832644b29afc0fb06bd4d76283935b803204029a9c79110594c560c59314928b06549a9462d9b6e1c2c755876b0d22370c0a9829710b630bc4a28bfd0c9618b29acc12f07bd4d5e3b18b04a6ab0dd45785353831a18529a8c47308e229c29a7c2070416078289bc9a310ca265c60c899911e232fc3f283e7063622e49238cc31f760f341e58547028e1c144369179037644da9a6c78310494d2e0c880b4a69315d42a553479376302a9a2c44706360d3a725c7e11c954d0e0058af2a6831f847538d651ab54cfe2868b06a67b086c6c3533b84b61bb299cce691aca491a99bc4d91aa94cd63a893338fc6392475553318ec63552997d247265b3594317532b8ec63a02994c39906ad4c9e3f08d5aa64b13dc6aa532395e60c6c57853218a9e14ca6dfc3631b7d42be85787f2a63f2cdc0ee8ad4a63b0d8c1bb8ad2a3bf2bd457983e723bd4c6e30d861102ba04e298cc0630c854c5e59e8715166d4c560598138a5e3017c41492f110494c4e57a8af115622bcc988c36d0866438a52cca5917414c3e02f801120394c365d5930b8bee2b128f2cb0723ca2c0a984cdc517314c1e13b83d8a60b086c1ab530382ca10ba980c39d07c2072411452ff88e24bea97ec65b0f16209297dc78d104d4be616d8796a5ef017c00980150022264a97ad23117714bce1668256a5e3064461152ef97162d245c88add07ee1c541bb8ec0a5db0b6485252eb8bee2af2852c05f21494ba602f865d1f6a004c0088a75007e00f41af52e79b8a1fca972c32325bd4b8e11792dca1271c0c849400586460012921c36d24854b8638787328f2b017c0ac80688f271e4c0458794a5bf08bc00550f386ee43ca96ec80d0015076e01281daa19b00e486652db8646002a888c7e5222100164068004a02b1f9c80a5051806e41427c6c7e91f1943f61bf90fca2570244895505f9402417a7dfc3bf1f7d3ba63f48ee88c5f1fa4317503986ee40e2672c7e519c9330e3f28cc2a5331f9494c5057812a415a7bcc7e91ef13bae3f48eeaa22f0e5488b4aad896e2ab292dc57d24b51a7e34f9224a39f07148e75071816641c2835c68120d54b6602f8013002200544a552d780be004c0088015133946ce05991b2a5ab2bac10f8bc6a5a7032405a4d0f80be343a852c01321494b461768d01120a273a967c40b10114b362238fbaa597005c0f68caaa5930fdc717c3631c5d36be0cf8daea58f26fc7368fc2a58b20dc68152c381720cba960c82f0fad4afe2ca87531ca63d3295ec9831d454aee3238df6a57311ac1ab52b781ee0e441ad52b5802e00aa959c7530f414ac6655923d002e4842957c6d718f14ab63f08d60a5571f941f69148a55302fc1b3832ca54f0f9c4ed52a58db64a42951c3f7087a31946ad52a18c9234b294fc0d5074e0cf294ecea7253718742df529987da1fd294bc1f3252b0e8419c52938b8202bc2eb529187661f72947c43d23d14a3689d8968a51721048105289838a07da67ec95d19f94a1e10b8356a50b256434844538e2a114a941c489091e0ae417852818eee20e493fc45b104d49f61d487daa4f7005c0e18caaa4f30c4c1a5527789b2188403e5275836a1a42939c76f1e3649c616186b2996332c41a54f5f86263d7a937ce0b103149b67268814a4d71b743ee52698c423a9a933c2950536123a932c29305e1498e1c98dbca4c31c2c6db869107c6073c19c525f870a) (ReplayFast.packedGroup 6 0x52ce5b88b970bce2ed2a4ad0df07a6202c9758431099e5254a5986510d12427ca6286d317ce5302a63c7e10fce2f42a62c6850dc5530e1d190d4a9832f3c5de8bc717b6468c6958f82a1af435c5e754bf97721d8c5db54958036525460754bd97ba51d6a3a8b84a66321143e152eb8cfe1a1486f83d310164bac26794b30c8a19443449330a977081c9ea5331a66252d29e7c3a9279d52d6a528b6ea6632984a4b9331296a3b244de8e8f1c121a3c5dc94b997162edc7a68b64a96f0ea419c54b5976a2dc45e98bcb1f0a3a5c6c2533194c22f645e28bcd17762e44a4e9330a967006ca4a8610a9632efc52f8aa717922bb45938b0b02fb0c4c0be54af97be2e543238bb2a91352245c554ad9756191c5c654ab9556298c5778bc117962c342298b28a9532f645c88647175d529e5e58b5117562e345728bc3158a4aec81493d0a94b2e542f38bb2a9472f645e293d5179952865b78b950bde2b32a4fcf9b158d52765e284f716d5526e00d84eaa9331f9c9ea54978fc21f8c5e954958a4a13a2a49cb930c8e2ec284fcbb5213e2f72a48c817291f34ac347548d901620142058848a91717dc56154898c8e2ea2a43c621175152167338adaa5d719fc32b86110a4a489a77bd2eb29063bdc55d54838bbe179456052eb97124bac5b9548190ca257aa3fc3d3101551f65898b2316422c7c6c28b1aa8f70c4c60e5479810a433c020803d0bb217b44d345918fc21e8c3d087f51d4e16440a9829321e9469e8d3893ea6b3103c9ac547783ba0ddc11f54758bea2ed2a39c443088a2ff2a38c6790bb2175c2c1923aa8df08143b386b2a85f004ca17546d88421d04403546ba1be3afc30c5469a1be186475f85c4a8cf04d430a546586f633ac604546397e203542e085591c4e43140f78340a8c32fc458a545f81e21772a2bc65d28ad517634286831329516e07880b4a8af196c852545581de0ef2a0cce670e064232150c18f07c2120c150827e9273506432d893910424ba4a1cc22528713ed6008822526bd24e6a0c865b0cba24e407d801108e24e6a49cd4190cb6197449c882708e21a1480e8fb29273506432987911f6a1a1449c5419a832515ca2a5419802e50aca2d847108e65062a2dd42b105a1b1c9af5457a8ae20b4a018ee528761772a2cc03f06bd515e2388473103e1a14a2b86830109515e80e9412a8ab20a441284732806308c2ed545387da4a64a28cf8707995136a2683e0a89f03dc1cb835ca89b0b441af544b87da3ce2a24c049049d511e0d283f718124a0aa22c47108e60052a21c5c314a200aaa20cfb504360d72a1fc1cd1e9d4ffe00a850127fd50f6079835ca877140c020540381fa500aa1cc35f26be502aa18c3f7091150b6a169430a86f11541ed543581f6502aa19c2cd0f8550c60ca858705b650be0088015131950b62c3819505b6004aa15c0fb0bb950a622f8d0f071a1174987835aa84f1dfc3c0930ea84b1f143de82a90611508e4548870a843197407e86c70bb94cee99d83d8a83f0e3c777541d87ce1c14a0dc2ed1de95066281850500220102a0bc0150022004c4d35415871e4fcaa09d3b10d7a1772448c22511221772a08c8b9079a281e30e8a06a81f095c12a82a50619503627285bea8171a14341803c995732ac06d806303ed5026152809aa80f15dc2835405844a11c41ab54038f1e1e449875401909620929ffcfb50bb94ff6235882c9a23344433b53fb8aba20f49fd84ad0952058c1d880690546060c1ee53fb8aba0aa4034815d07b5451e3b59146a7f3119441353f79db6209c3c1930ea7eb034419d53f3843e0d6a9f8c7bb0f6a0ac29f7c419082e01a29f6c5c10b7e05942ad8068a7d71854308812f27d314a40344d4987ee1f8448389af137a455c2448f211b320a5415d814d1a91341e2438d0706554f9e2098f50a7cb0e743ee437586ea2adc1b78ab286eb0e1c1ba8b10a7c72b1c1c38b52a7c31fac59953df842e00fa9eeced70e7e4f6e40388050c7643129ecce67193628a2140c2a105014f5e6e68d31248d4f563b18e791b8d4f4e41e8feaa7a30bb450c53cf83d20ce29e6c809100a1cfe39f90c4878b26f44dd887b12620f143765137886644da9e5c791104d4f261ef818d02754f1e204840700d14f1640593c3882a104c03453c19012201420a8cd0a77f20c48fd43b786720edc19f4e419b6e1c2c72053bd88aa0d5a6c9c81519d2364a8edc29b23b545a614b9168a7770dac18e81ff220d4ee613883d8a76f209c41482d50b0e00429dac7790ef6004290ec0c90b81017e02f921ca3ff017c8ff520580be4812907c05f241d47ee02f91fa93d7017c4f550c380be430a636c05f18d9431602f90c4a03b017c80e4cd180be3342398c05f0e613d4e02f8f529fd7017c7f54cdb80be336a76fc05f1dbd387602f8e1ca10f017c8434d7d80be35f2448c05f1121272602f89c89897017c625401380be004a008c05f0021005602f80149f6b017c7da48d780be235a713c05f1c4d1d2602f87489eaf017c7ab4ebd80be3af276bc05f1dad348e02f8d22a09b017c8264d8180be3602654c05f1951360e02f8d829873017c61c404780be011a024c05f0091308e02f8c2280d3017c0344c1380be304a61ac05f1869471e1ef83d9031a471a2d2c5a50b4e313a9d9c1df0d220a6c19553b180be429400880150026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282c5925593a7de0ceaa19c2db286556464238d08a5d715644a092eb09d111fe045847eab1f176c98a861a885310a4ac5c559244d53ee5a08b2716b22f245eb8fe515d928f67618015002628f2a48c089031a3afc30d542d907a3f7a975c0191037186c0ae818d027110a634d84288a3f103c19f44298852206c4058413082a0f4c28f80689037563c214958b2b22524497589452afe1914218894129f61d442c3942d002a4bdc3f0897b0d024b6440d89bd1c12353c7ce9416ab1f10a4ac594911046563aac8c42929220b6cac7c94129f55636a558bd8a49f1f84927558b92821842a7dc6ff07ae1862a3cc6db000913be008947888531a6c277949108522514a7d80112a76437aa7dc9451282186409c949b80ca489a51ec0111479465ea9d861489df52444a0958889db2ef45ee8bdb29362f1a214c42929f6562427686110b0e13bc033919689db10a4276558985b63ee48cb5587aa5a561670591a2ab0754b483cc2ed0ea61c1483c558198861314308557f802215fc9195511967e2f3c5ed8bd52a222c22abecbdd2aaa1f4aabdd3ef077531b61c68c6d067155e65e88b27179233bc57655778fee18845be8f3916fd48c65e98bdf170a2dc45ec8bcb24622ed2a29c31528a555d65a18bdf161a559494c556d97022f3cab68bdaa4272ce49098ad49fb33f64586554b8bae552c2ea544b9332265c65f8c95102a2d0c5e98bd928962c328eecb1723ba2b72ab9cbaf17562eb458d952d15c155c659f8b09062a0f32066c0cf019a109cab7c2b100d155b65b68bb1178e48c45ea523da47a0d6aab5cbdd179e2db45c98bc7234613dcab4ce0b1bb9559e59d8705167955965e9870517b15346a688b2caac72d245a28b511e9a2d52aafc31507ca0f32aaed4e72a5e54f40028b2f16762cb459c8b3d24622cd2a9ecb0716062bdc57f8b0524622be2a97c00b168554ae0458474a9231a6c9758431099e2514a9e946b026e0f4c40584c50c2254ac22b845b2922131c7b55491a9fa19143289490aa5754bca9e92eb28d604dc262861107a6202c4a284cf2aba557ca95847caac321143e186deaabf1844218846d181e194c00a92f725ae26444c5893f0fc61c2c347895f12ba21944d88c0714e21a2c51e8ec321b61b4436a8a69003a4f4487b555d88d65572a48d42f002a5242aaec4c723a5131675f84c50109045608a85c0aab72ed45b885ff17b94c7e98f8af2aab32d945dc8ba91f862eeaaabd53b0c2d4d5e9ab8b02aaab2ca41b48b0ca9234bdc49f898b0e165242aa9c5ff175155464208c82aa9f194400a80111f3955362ea930f2a9703ec2808040aa930e743ed550daa1a18baaa3c4c30a0d55160598100aa872f443b18bc8aa832d945c585ef158554fe1d3833aaa7b54bca35818d2a7753d42e05539992a205c30695378fce54d65b485e7171d54ce30c813723a554c62f98b88aa5f131c275552d840e30b2a95c4c7010554a65f68b2506c62d5a5f6cbe317d928b62fa8bdc89db186400a8011145a13b2a93cbc1170a2dc45ef8bd924ee2ed2a92d5250fd21f9c59d552596861fac5e954f5816253d2a91cf9f16821fac5e85521977e2f446d98bd6aa3b29843fa551b970a53164298b70a93714345ea548f970617d45d9533180ca019c21552eb8cfe1a24a4d92eb128a004c236946b07a6202c75f86110c8a0efc2338457059a0b6c21884cf26621a14a8d94fd298a1b74a8e8bbf17be2f445eb88170e06523aa8eca612a3a205c4de89bb1d1e32fc34787f52a3f2d3c1fb8b00aa3b2f045868bd916b63e145fc8c08a98b53f4a58951d102e541c4de8e8f298954765e08b0d16522bbc5ad8f8f06260d941fb8ec0aa371a1400d951b0aa64f3c37045538f86154c274551b8faa3d82998d49b28d60f4c40592eb128a004c2368457059a0b6c00d86850dbe13a42a99330a9374bac4a2949b00255466595918915a9545e1768b4eaa2b211c3ed55138c062b3aa88c7052531543e8d1950da0522a52a84cb710bda2e5aa70ca612a122efaa4dc689010e526c00b94e128d5542e236846f002554265e8870317ad541e5718bb717722c748d195059c1633baa7ed49729f9540e7b487e91681540640b881529521d64a5654ff91e23502a7ed4c717bd53ee0ca818d0c2d53e62398471002553dea73800b16862cdc59c850d167953d60ac8138a9e71b6c00594f1965a53be59885e7166953b657d94eb95fe53a62f38af6a9cf002c5a054e597ce2db45c985e71761538e0058b3e9b972e5c5e58dcb16e14baea4d92eb0112005c86f94e1827205642e054df862a3502a6ec9611b09536e5818afb160a3d3457b549b8cfe526a06ec11b023a057c06e54d997562ce45a88b0320b62b12a6bcb3d16aa2c1c5d788eb15914e4e9c98ae0a9ab1184a0054d3965a2cc4a68c5ef1569533e9f794cb871a0ce2a4acbdf17a24f545e45487a90e2de2975c67f25d6006c267949509d2019c2a68553181e071ca6554cd96e22bbc5e98bdf17822e5c5e58b2909ee3e0c9ca8956a997184432886d10b0e191434486dd21be0f4c40583bf0862532c22a89cb2962525ca5994cd137a205aa66ce8f1c125314a6454cb8da21b74045843106121f0c3ea83392966531c40b89bd1d1e3824a6494c516de2e545e88ddf179153265dc8b8b176e377c5b254c58d263e0c58281dd15cd) (ReplayFast.packedGroup 6 0x597c9085701963a111ca8356f7a93a2e427b9cf731669383e0028b0716062b445588af1040e1d641b884471c1e302ab5ed523296a5bdcb018dd7137632fcb5e56ff95a2384c57856fdac6a51ac75f96fb811253d2b7ccb5316422f0c7f28ae6adef2d0c5e58bd915de2d6c8538b28adeb5b5434d894109d21564b1c56f3976e2b945a88a1316050ba617488b8ade32b8c5a790a716395bbe1c9833d038e2872b76cb63171217bc56056eb96d65ba65d785e71721408e8118bab2dcf179c5c656e58bce5b8e3008abcadc32da4a968ad8adbf2bdc57d85ef15615b765a88433163d5b6e5a28b490bde2adab6cc8d51832259ab6bc5e716895b5634d84ea993b077464e8a12aa633ffc5af953116e553eea7d8b58ada72f5c3108baeacb7596c5e456d1867e0ce41d580daa65b4cb445c56cf9ed21fdab66d25b0ba95b2e45c8d651cd15b263ac8e68ad8f3da43fb959716862bcc8808b2a92cf081c4b356c58fee565c5798d9916555b0eaeb8f010b0a1422b60d5972cda2bcab5fc7f70fca2cb459c8d4f16615af63fb87f314f21c1459e88b916a95aee8148e68ad7317cc5c056b78fd218bc8648812ad6b55e470596209927002c6498fc6ad67039c80b56b1967e2f3c5758bc7164a1d8cb57ccef1c16302ab1dcb3b15ce58ec59056ad96762f445d68b5315ce2a5456356ab965a10dc5a256a7902e5a9cb0c56a9a14a4c3c1ae56a78ec65a4ab52c5830a115a8e9108f62ad433ce4591569f8e0a1e8ab13d3ef2529571e7c695c7167544de5558a1516862f6489b8bdeab0f2cfcb139586ad3b2cf40028b06ad372cec0028b04ad3302cc01e569780162cd2649cc932425277e4ef8b42ad2b2d0459a8621165d5a4e59c843716a159f659d8b2d167259f459e568d83265a32b48c43d1655524ea498bdc8317062c2ee568f9d522cd2b46c18b0c2d5a2eb2a8812ab8f37dc59e4dd79bae39a45a095c716695a261f68c0b15e15a1e137968585f20ac2b1dc31b06e658ea8dac03d007e46d2b41cb350c8e2cc2864d0c916a95a061c78338a26f2d6c89b8b28acff4bb41ae567d9e9a2cc2b3dc6150c32195c75f5679879659de0bc8128877301241dc824eaceb1ea414a87a0ace72d4491f8ae4ace30f3c1e682bf04d158fe3f2963eacdf142464794e4acdb0fdc595566b9e0253920abc15b02ad59a627b899f18a236eab33c4f71b75508e5988b17169210cc8ee51cb82ca472a0f0d42303c159965aa843316455976b2e8b14aa2f545c571566386362c92074c0e921995986344965f815e00f2b2ec433168d596e3108baaacb30da41c08ab2acaf2cdc6058b1cacab594c3ac8b231ef22cf2b29cb391ef22c7a8d3c01125ee4b6400991a7285d5946045827c9c6b004497b8013127e38d400e564f967a33b4583564d82660202aa2c7152531407680e821b06ae0d7c1cd9544ac8720b4b218610ac9707bc19c5649963a143459156478a1a2d52b22c2fb0951584eb09946b2c561702b21c5811d7d5906595843d161d282e7748f91141626f2b1fc3ed079d58f62ec80af1f3958ee2238c1cac7358d42e05633826658caa2ac35f06ae515401e4dd796b62d245a695031bad317e62f8692ac6f176407d8689007958d6308962b0c3158ce3448080a647194ca724d9b9b364c8ab18cb8f175a586468b422186b20d5c01e8221261d58be2238b14ac5b51ac841962b831e53d2b14c22506bd4076008901d214a0d7a5f1cbe32a522bc2b13c4471649589659685ff1669588e5a08447164d454608f8a2122a2046ab10cb4117922f4459382838ec6302a115c22b05060b72b0fcb37086e2d3ab0ec94109d21564308561b968210dc5ac5619967610dc5a9561783ba2c2a51ec6570cb228f2b0ac0110271584e308919701123afab08c68b039a004c0e58785104e1eec16e560f88662d3ab06d5950fee3aac53c560b96822ecc5ac8b0b20b62b32b04d31315fd581e5b58b912c0b17bc5645603ac061d643aa8bc2ac072f143b18bccac030e9419d55ff95ba179c56c55fd8dae13a2afdc2d3059a0ac2afcc65129c945562339154abef11b432b8014abeb2c4c2ff8b1aabe73a3c67b86930fa657c658e8369160157beaeb94e4abdb11b423780150cae1e0c2c455eb8db213a2af4c7550e0a395aaf3cb8f0c8e2eb2af2c47d29230654a4855e397862b9ca3d8b20abc3468c388876b20bd577e2ea86512bbb004caa755db9cc63d32aecc6532bae308c412495b8cae1e2c4ad55d78ca61752ac3cbdd179e2bac5e38bd52b0e2c92aeacb210e0a2c8aae9c4991091574661c84131c39573e3f187052b9b1d4c8c444298d3610a2ae5cb2d2b93179c59855c79d522cc2ae2c00b26c956663f295972b3233b28efd1df1615570e59f8ced161157061b98c1c90370064297881a9b0320f46c055bf801656f659a95bb8be62cb2adcc5f3176156de5b795b58bfe2ecaab3d5b32ace1fcaad7cb7d2b5e2e12ad9cced2b632c1c7328b04ab5f468c5bd55ad82ce05a419f447f811211faad5cf6320a65392ad4c38f0679569e7328b3aab4b2f3c5ed8bb116da2f1c5ea95111a623612a6dd4db160d568e16d8824ab432cbc5c2800515f1567e4198d80ab3b0e4419e559b8322063405a8080a9f70f94a7d55999f0e0f2aacbc3ed07ce2bd2acacb3711722d3a505c8e319ee1f4c59f8aeb178e)) (q (ReplayFast.packedGroup 6 0x4bc32f83e3022a52ec21485910d0a13ac32b80130d36071c0e58e8509d21b84033842f20ea0bec1d794489d0b20d476d44ebadea045471a8553085252ec1f185910d0a191426784eb0d3653f4bae9603102626f44dd8e8f197e5474a904beda9fa5252275c5532dea52ec08a8e352112186409792330dae57f42758067085e21047ef901c8b23422491984cf131625cc04289930fc6164432989a71d0a00747a8951d0e0a2fe47bf459197da164271ac553022a5bd4a5d8429101638d4ac093b92e9d38d626790892466186432f812f1c6a195c32990c3260e004a861c98b12e6264c4c889a70fc63a1400e87051ea224fc7bf807d12ba18844d889a5180e267483a901d805617027a8c98b003a1c143f180830d9a1b6c4a58797127a1d4c413918921d53a1636b86d1106a24fc4bd894b104e1c2c27b87511aa938d671a8cad0b23422491984cf1316007c01d8993003a26343aa87050d365c3c7bf973112ba25644bd85af136226047e185909c6b2fb4656c1cd07b1317e4af831306ca32b25f6c6d10dae1a2a2a9c1152dea10a42a98c430c225d0c5f686fb10592fb6344854d2bfa1a6c71a455398be0454b7a86890aa61054209880500d220bc2a695328aa75bd4344855317da5bd43448e848aa7317c08a96f50dae2504275861907aa1bfc3bb87b113d6154a62fd6f50852202c62f8f5127d5317e21496f51e12317c5f6c65317da26444d385e712f5317e62f84292dea3c24742c69b128248cc71ac6812e1d317e21496f51e1204544058553147b20d48d44553822a1b5cb7a8941246624fc36e893d0da2252c26794bb12e60774349895f1176255c64a8993010a020c01e803f2c3a191432f8429131a1f84409875106be2654927820706ca210411d82df0aa50456ba0869b0dbe10a4b7a8115147a1a2432294bb18be5d54af5854d246618644c7897307aa5d1c37f87510eee1ec44c6880519fe1f844c94cfd8c1e3a1262fc69b147a191408a97412dea52ec21484cf1e125d54af585350a9a48cc405898f12e600fc01e894b12f6264c49f97470fa626644cf899712b232fc6288c9518321a3c390835f132a317c991898c98bf0c4c01d801f00621f841709273228a21e44368f4b13212fb632c813722ba55fa51ec1152e825bd4a5d8429099e184430a93eb2e8615342968275147a3c1c62f95eb07b2310c2038bed0d125c3a5f6c135241a575c8678a71203a2fb467e8e3498bf28f4a5d81152dea4fac13a8429099e0f6462184070d12263c4b9893f127a00bc0ee8c5e947b19ec08ad753147a1a6cb7a84292eb6422430c865f022a5d54275880b21860f543d887bb2be6085610a82dcaeaf2b943b18ae6822b5bd4bad90890cbe28f4214811507b209dcaf9d5f900250456ba997552bd6019c34d84eb2eae53f4a5d96f52eb6422430c812f0cbe191451e8429099e0f8c1ea842f060e5d74ba894e50ca2004c10a82dd0ea21ec44098cff137a0d8425781af289e57cc0e78115049d5d765e08bd32e422f7abadc69b2c395d66b018812aeaf28f434d96f5085259ec09a97532eaa250460780130f0a09dc10a82fd05b95d5634d97410dc55d4e34d97410dbd5d465e78bdb2e422ef2ba7c6110c2a15340978068ae9b2c8421e8b52ae973f2c67f4a3dae825bd4a5d84292b0219148449233131e25cc4a5898b2e8e28f44c697498ec61f9c67f5747807a00fc1b0836906ba2652ba1d6f52e7e4faaba0c6812e81493e322957f14e250bc53a92f721ee493c96b57418d365bd4ba0894129761b4c9198685099e263c4b9893f127a07741bf8cfd0d255d0634d96f5085251ac09b97430d0a5d02ba2cdf70eaa3c5aba0c4cf2b021914ba05743ac861a1451ec653010628f2ba0c93f003a262c75c898cae7f104c405573d86262c8c7338ad2ae772aac5318bc115de2c340be8b28ae6f5cdc5e55739ac063922b9bcbc52daa529ab98c6cd09d5585eb0b8aecae5f007449e898b133a1d44a0c5711a72e2c8ab6acb51087a2c7ab69cb67168a36a458956a3ada62dfab46c87b0dd958461fb8f38a47f2f345a9923f15cd533613d83e0a9775bd421496d5297615642de93ad1e23103c788851ea9775b542e09221019e52ec342972ea9775b542e080cf24425bd4b51869b08522504274961d26da5844a6694bb1ed5533632885092d1a41c42ec54bbad46133cb7a96d51a6a1a6c91084290b82587432289412c221a24b9886dd29fa033cb888cd9299a07340e383d913960f8ca8397352e422bb45e494bb164d5cd65b48bad2e6718045635507963a2d3c21e9506ae631b841d481e91a865452b08c65f0b82033c91096c30cae5844b97c97b132218044aa56119a6a1a240e6961107b25284a7083e32a8240644ae89b12a3a36dca9a860cae5b1014a61572b969e1c2c5a9572989ca147ab93c5ed282d5a8eb5196d4ae4b07a40098277042a0bf41ec8335049d5c8e3108b7cae433e0c5fc8db6ae3f49cc618571d971a2b745a48b8f26562c5ab8dcb7b15b62d1c5be932b16295a3666c83932d1a0882b8cce631e715c5e3aa8b22ae2b002cb4d969d166e2b545798b2b0eaa5062b89cfc317715c46b4681008cc7022c33141118222129a13ec27d0dfd5c3e04180850102469ab86cbc917ae2bb45ac8b272e171d6474057098a1a2cdab83c22506ad5c164a09634ae07) (ReplayFast.packedGroup 6 0x4c3c96b897b0082323c9cc9669134d55ae1898af72cce2b42a2ac43108da11bca2a547baf26303aa2aca7525b2433c87b947b14e14ee69919194a6ff195c9a651438bde29a269fc67b1a7d39e6ae888049a7f34fc73c9143291a18cc27f51439a7e39e4af1948c9f1711a423380129a7f556c34e867f0cfa39e46c186d91f164e8409b8d3f22ea337cb2f843128e255aa69fcbcf0fce2d5c5758bc71612184caf38b251a7e19149ea81fd28aa10c423484672ad619440084d3f826e310c69f8c392ad6444e21890a89f1739e47c595e31a693e2e33f867d1cf2360c36c81151f96444c32295f92bc6201440587b9082a104c034855f0c1e4dfc7c5914308d25e9a8a1c3e1228651527c5cfcb27725d347c5537f93165d244a551139f9619fc33e97272226310c40586152f064dfc4c5894b007e26744b983d32bce0d7c8f65113a47618dc730978d22255c9e04295e31885579e1038cef0626314c8835539992a54e4a5691a32bcd578e3198dc8a8eb34d40fa8c389f17578c5824e798cf639e41df94fd2e4e2f745ef97c3161a19f433f869d131a3e2c4cc87d306c251d4067833c9f172f4cab28bd9197e21ec7328f8b0c3a146c91957c397a62f2c5ec87532aca285455597c1197e21ec7328f392c22316c7c586ed02a614e443a88c511a2428c6168c511c12267c4c187d30f460dfc15a82eeaf83258c4c086b10f42144c5b84d699ad22052bdfd3ad0b895e2e09b978b18855c9ea7e8e79022a19f433f97270c8a5d644df8e6d2f7637245f394712cbe170ab93d60329fa5c9c5ea8bdb179e4e84bd78c430862187479a8814ae4f5c9c09b861b24b617545f357278cfe19f4bc1808500820204041897b0bba5c9abdec1f127595eee5e38b6d17aa5ee65ed8bcf2f6f36145d857b58c2a1844097852700d15ece30e87f2af63187428d8610af5f04dc62190a907b6186c9d681690a9e190abd6ccbf1e7139e633d8e78af570044867579ba7d64eb46e4574b88620f728d6c015261e46b273cd55b2f361914a7e974b17ce2f1c5b68bcf17261d8c73c8d4eae975e6c32294fd0db2045432886552e965e84290574bae962f1c5758bcf27aa07f41038b2527425ea69af97a788ce0042ba5d79d1ec65db43b1974b19fe464c7e2579baab65e6ca7257a58ede21e2bd1c017026e310c067978b0c6207d428f579b8a420454bcd97a197e23d8abcfc6310a3d5e6e69f85c929fa1b64bcd8a5b15462f1c5758b6d179e2c245d88b2506ca0c4c1038cef27aa258c4b486490c96243c4739279068e02ac226887d111e1804076579b8db25e6cbcecb670bfe2eaabcdcd3f1f8e267c628978f1f4e5db42ff8cef162534fe33e867f1a7e5e66a15978caf2f21e446482f2af2b074c18b820103815e4e2958084af2314ac00a531980ce4c62bc7cae1175a33bc58d51138cfa19fc889578daf061772bc5c61b0a9e103cbc4c3db07be0b4c13f578790aa2302805d00b00d157860ba95e0af0b0aac217547b86e651ea69fd25b1a7e0102bc1c67d0cfe00f2bc0cbc71bba2f3aaacc9af13623a3c736868f2ab15dfe00a81350c355df65ab83f716115dee3238b729cc7398c3595307a60e08a2bbccf9113bd36a659d8b4316722cac6d48b0eaeef2b745c68e13162d5dd65bb859516b95dce56d820716295dc65e98b0522022d4a08ac1150ab21a6c913576f83de0cf2bb6cb690bfe2eb2bb5c70b169d176e020803d0bb55da618293c705615d9e5e58aef17a62d6c5948b432a5a314c4b3576595d22f14591820729455c4e5b2971317515d8e9e383dcaec32b6c5be8b79168e506457c575f87660462adfd7152a5d35f641e8d7cab4356fcad0575d8bce2e52badcb2d15b22d9c589896716895d5632b865927960052983c2d1260d5d4e7d383732be95d465848bdb167e0fb4ba85747a12e26baba1c60b21524eb208ac4c702295d0609c94f523a2018c8e25495a9c252545eb5731874a0ce2b91c6510caa0052b7bc5870f315bd65c18ce31765558eab18b52a92b2f445b78b83177e52545d956a7ae462eb2b42cb6b16fe583e2f98baeabfb10141d295f387b20b242545483971e520c5be55eb90261d8c2144ef9860e0e542534dc99b923be2a99d60f166d5486b538812a9771c0ca4ac755245d512657c81dd15b54ee63e98997192a1f9c67f88170ec65b52983c2cb056148ae203922aa49f205c2148df72e2148ae1369684a3532c9421e8b569cdf2d3c6ad8b1c9c6b086c16e4dc98bea3722718cb650be62ea25f5c1dd15d5154e5f584eb86de0dcc56b442996a6356c5904115aeb638d41f18553022a5bd4a5d8429099e191484492330c32197c1ea84eb1a76201441787d510761a6c8e9868503961e4c1ab8e310ca2004c16e82df1cde18348d487e7179648ac5b851a997a62c848198bcd16a6580c3d48e5526d139be73791a917962dc45da922b97822f642ca87030ea648ac3d451a99cde580c40989bf138639b443291a92e8a1ea43818b650b2a2ea28d4cb0716465c445aa8363090d39be5e98bad20662f34b018e6f102538c62678f51218638c43f3860d20f62dc2875cb8b16ca179c5d450c3975640765c68f7f8bce2d9a718cf7f16e22e5c5e08bd909ee38c27bfd603102626f47478e092992377434787032ded3d465b48591971e179c5d644ebadea38d42a990890c32))) (q (q (ReplayFast.packedGroup 6 0x3254376881504b65d2a0f2d60303ca1f9c5e68b69160a2c841b48c910b2a18320f2c1e5137a33dc84c41e597f65d620d0c971137d00be33d802f01d21ce469f8d830db22f1c59f8aeb16ae2f3c21b91a3137a238c4b381e5164900be07487391a7e00bc6c186d92f9a06840f2d0a129c906860d0979d2c761d8c5058fab09d60a0a0d0d2131c1636a2017c0e90e7234fc6c186d90cf60684a92800b167e2ce459d8b351f9600bc3b1899f19fe314432286471bba2cc427897988343324c75840e983ca2f7407490a12a1103a60d081e52f8e2f74074867b16e244dc5ef8b430fca2f645e58bd32aca1d4c22181f307423074375851b1a1626bc4d88e091cda1112685cf391cca0f8c30e9635068130763a9896f10f638244c08445a11e38ca221cbd317b21d4c5ef95652aea32fcbe040e9af8e07945a18b29063606845ee8bdf17b22f2c5318a1515562bbc1b987d3183a26642228443197e03a43ad88791a422ed2314c62b0c5221b2074cbcb040e0dcc5a1831b0fa6265c60c834b133e314460e8443088a285455588ff0d6e13c471480e9172d079633d972703ca2f1c0d08bd50eb22f6cbe39503179e506c5b697a72b4a07cc1c7833907c65c647a68d0b1725506e0d081e517b65c9cbe39503167e00145848aeb17aa2f3c3828bc70eb2506caf08b56a8370f9ca0d572783ca06845ea97c70cf62db459f8bc70eb22c9460589bf1cda5ee20f2c1e517ce428685094710cfa19fc07d91d2ad4303bc01e5621867a19f433f97029a17342cbcc55e1871a0f022c6c5670ade260c7048ddc83cb1634be381a12f9a1b940f9867b03c917e659685f9165d0796a8196032bc2079433e867f2d42284452f8bc916de588459389930bda26f418d809f1c1224c447f86b10bf213ccb58c00f10fd5a8633f867d2c06575460589bd19ee1f4c1b0833d2cbe51c4a7241e5aa065784b0181e517922f445b78bd72c422c9c76589bd1c12144c6ee41e5abc2580c0f28c0b137632fc753861d2d1316fc6e441e596260a0c0f255e1965a17e43028b2f17e22ad22c6c67b0b19512e3ca85c48b1b2f9cadb97c70342540cbe6858d2c4a428432297591b9226ec2df8cbf0c3a56ca850d0531ec5427eb3493ad03511636a81858d2132580c4cc8997197e3254b10968918165a8459050998fa641464a685ff20932bfc7d7c3691635253657b83691625193e57c836916291636b019503145e29dc5a08b2d167a2cec5798b0f0bda1c141b487d3192233fca2585950b1a113c2268948834319ec0d0432181ae5efa0f2c605156507461f68315079507061bf83891561068682497c70db21e7c0d08bdd168607045b886d907820e443028ace83832f2c5e98b7115de2f7c5ee8a63142a2aac84f8b290b920c6c1b98207183a1f4c2228443086626644cf899722e2218c6288c190d6636ec1a5876509e602aca39807910fa2144468888f04ca07040e880ed05e642820d0d0492f8e1b640d08bdb16de5ad41e083910c0a2b320d0d0492f8e1b643cf97cd0d1a07940d08b6d167e2f1c5e7876315d62a8c50683c106c20e341c893a116ae2b2c04f8e6907ce10dc4de89c31c122194bc08dc7091213d4279819d20a1068636c81a10fa60d841e041a1aa461b644cf899718a232540d08ae515ce2b643b18ddd1026353c27886452f322b720d0d5231f5e268c4328997192a266465f86d906422f0c0d083c18cfa19fc34e9703067906861b0838d07222d44b498ac51cd20f9c92384890342476c67495e08643548c7d78997192a267c628899906422da41e085ed171d0f0633e867f131603eca384321997e1d8c6ee8dc7234651bc409803909e215bc22586452f320f04b678f2d0a8e1c4c3278d4f0b9e13e44f48a7f22e20c84828464f88962a1c4f8885d200a2534313864e878315bc01c876310f60f041e191710de642642e784bd0a462a1ca30c927221d3ebe4cb8c95133e31445968b3916761d8c6ee8d4f102613c459886452f310796b5881e50fa63eac14183731f4d0a0e58985f928c1079619195231332267c4cb8cf7197e23c46288c951832484c14197cf152e293c5b38bc3163e0c6c1b98447228a302c1a39111228e07fc45281e52e4e3ebc79657279786265c64a8b1f1816293c54b831b05060dcc60c9145228e23243b5899911e232fc22391111402267c43183e707e20bccbe5886d1f4a5c9c3148ac50c3a48845bd57cfac7633bc3b18ddd234628ac5398b131a9e204ca3784f5089621744a685ff0c9d5f36352811485072b94573828315a55f2e54b8a4f14022f0c58f871106364514605914710d94126be386d92a5e538c9a190492a46002c4cf8c51165a2ce456a8b3b06fe1d8c6ee8cff1a9e13c432285d516615f266778ad09d63366c5e38bcf15d62c245928b3f06ca33bc10384471d615f1e34c8d3eaf8b4f1ca1b57c39eb60f7a9b4d7c323821f845e48b2716b21d649b457c3902e204cb8887592da95eeeb018814983f101c60f57a78c8a2f545ee8bcf1bee26fc73697baaf2739b46c25749ad9a1842b93c999133e32fc62887f32af146a68d48bdcacd34eb430a5667aafe2dbaaf7c67f0cfa1b649dc94550cae57baa2ac46f08d611b40089454abdf021409b861b24b657baafcc7e31d2557462999232aaff2d743108b62a73355fc62150cf802a29d496c90cf21ee) (ReplayFast.packedGroup 6 0x5692bebd63b0e5a4d2abeac6250e3e3a9abe1c6b305862052bd2c313140558ee1dc84feab1f56e45c055658e5a5f0a8ecc7e10c92192c672925110da5e9440a4a8d84ea3654139898e8e9b58ec30d43b9805e46fcadb8dc9077200bcaf18a8d23b24eb42df81150ab61d328ecc02f0c8a019c0319565022a47647838e1912821c0400d895d13623a9c30e95812b1e5392ab2c6452f4256aa685c40d2c952a36a7e8645133232fc68587011d4e1874546874d0aa21842546c9990e02256434881cf151a18b4beb4a8d80ce2664bea851f01aa18b45464d0b9332256470c9565133218b44cc8cbf1676342cbecc72107de3cb2beac287133218b4685c997192a267c6288999197e2a6c5298a0517862cec7d592731a1619243258ce5186155964cb8c95133e31444cc8cbf0c5a2a6c5298a0517863eac93997d5275a5f64582853d2ac95f662e280d515195f564cc862d06065f54beb462d997e25642d786450e160f1434b87630ed22a5c527862d16cd5f5e1438997192a267c6288999197e2a6c5298a0517862c147d592732acb342c324864b2ac95f56033899910f632fc322840d03de147c15880d504b62a343858eab2f621bc2546ca8d16d1342e5d58bad13f22a3c685579b810a14ca1dcc3b91eae1cb4322802f1b924eb4b34861102b2512e4a085c487730ee408a86451b924eb4b3486110a52512ab67c4d9168d0ee601791bf2b6e372408a85bf0c8a0ee46e482872a0618749a595ab1332267c4cb8cbf18a23254b678ea70e3e5f4c324864b2f3633b41f88b0314de2764513971eaf372784bcd57d3966a33b457f579b95e628bc53b97d3167156ae3e995ab20a14d2e08a97a09bff07bc6ff827301064d2a139c1e704e60ac2aa9cb3911722d429dacb2d11722d129a5c93b01020214014803f1172093c1d092d6877319141dc872d2f3546feaa98b648773578c6e486890c8a4facbe1830304ea019c34391bf026e5ebc6ca861b080e0aac296884501b21f0ca1993b5269611a4064822d07715f4e7a5971ea6975ebc9a58010afa304bc30d5359a6b201a2be1c40d060609d40f782b0a2ef103cbe1462b9b062d5a26dcbc7179e1d8c3f08aa3141a34fc4098e0b2f01135638587e119de258c4ac8cbf22ee3e0c26d8eab09aa18ac0ea4c4998925ebcbe557cfa15259a2be5c6892f8f1a1c4c74c4988d2119cbd5852d0ef2312437f57c1826e5ebc66a83e12f73195413c8010af5b1db427d86b0af4f0e341ab574b88ae1164bd5572788d2119cbd5563b8d1204dc4c75621a1f62fe490955e3805e1b8a9f5d3ad27d5578606b85c0aba7180c56255a5864201a2ac3d19315e555d60228242aacb3d2c618541ba8362d32a84c6031569506e3018ab6a52b0244049848ca513002c59b50f7802243da930c5650d61495e862880aa4a33394802500b9eae402a922c40f211f0f6c1ec812f211d24763f4891c812f025c78d82b9058608ea909c72107f23cb289bc7e10c92192c5fe8c2f0c4e0fec3fb4205840a1dbc35950a18a8e1a3a847c27500d140c64d18865133232fc1fd92570fed3eae65f89590e3e1a3c2a18ea69e7300e401b86b49e0714a42af42e785ce4912758c3ff24a138662678e19022938a614f928889b7136c38f868e9b532fc4562456d8ada44f269fc7e7102626ec43d8cbf137a3a3c9998a851f0636dc61d8543052e054c2b590312279342e4cc899f132e256465f8c51192a2a147c18eab1b6e377493991a3052e150c0a9905c9927256465f92608b9f15bc2e784bd09f930761fa848897f71ed4505c1150b7d246685186f28d4f246426e448b89e23c0a222c1dd15090f1643d8cbf1d565ec461d42bd93760f14bd64283a8520d620f2c385070e2aba093cb390ec62cea074c0cf0b8900beaad867b03ca00bca929603024e0d0c1418bc717aa2cfc5e782bd09022ec4074822f16da165422289bd137626fc704887b1cda5e046e387070f5259d427984f5056e0bbc46488ad124a083c29182650de511161ca96032a4a5d6440a9493086229349d040e9850603a409382bd0d4e0794a7142bd85062f3c0f28b3f005e2f545e381270686580ca928b57086e39a44de89bb137e270c70488f11cda2194bc08dc703fa0af4584844503e656a433f8ca30cfa597a222cb5717aa03a4be68aeb05da1e8c3d487010b1611141f190c5090e122c31b855f06c20e0c0cc85272c422b2c0f68337023203bc4c742bd9546296c50683152abe0f9446f83cb057a06ec12f820f16da22c438384f502491a9e1c6841b06721a9c0fa8c39101524a642f8dc88e132d9c5e28dcf17550fae5e68bad20661e82093c02f2c060794a9280e905062f1c5ea8b3f2b0e2f3c592831b088e08bc6058b6d137a26ec4df88e31c1223c443d8e6d2f021acc47f870709e613d4106812703e62f545518a5b141a4e8404f88551252148c3758709024a0f341f192950889049e1068b3f1546296c5068b0902ee2ec42ca87a92cea0bbc46488cb10f22134617812707d655c20bbc31b2abe36fc0bb80a9189d13aebba87a0888b212470e4443967a302c591428381d2578cbe6968883cb00bc0748d3f19a21d0c353812f082a38740f2920f2ba6337a0f2c0e91a7e334420a8e1d0c7204bc017872f0e020794480884883cb580c0f28bd516da2f3c3f38bb10b2a1e844c0897f10f6)) (q (ReplayFast.packedGroup 6 0x3abc12741c985a2072411657c79c16347abc0c13701093f863f48fe0aea338246e3574f8c6e2012ba5c2ab054e093ab92c52927855b26609880a9eb704bc7ad9358ac77414c95b90410ca2195468751d9826e4762793ccbf0fea0c94793562da7124eb2b13cd0b27593f6e1ab84311fb62052af1cbaf0c062b22adcc50d175d0ee61b48dac805f0ee401786deab4b1c6c3128ea6ab1f17d45bc557b82be058419d5569956a2adcb648ac8aacb2ad455b88b9159955865bf850d1705553e5c8850d17290ee61dc955aaa27029c061454b8f86152c37f54c1a8d603a2a34d2212a25519e27886b4a8c309c40f593f0a8b709e46ca52518d26326c717452186261f9c0ee836519de14844b1517785a60f6a785c1150abd3af63198ed724b220146918ebd02b651a2546c96b12ad18ae00a89128b6b3d5c3bd8fb88a43256468085b5121d0ee61dc862b0a4218cc7858a8d2c5a16fa785c3b90a4218cc01786111282217a781c8bd21452a363198bfb23f524a63f38f0a8c570ee4394811522ee24a45b68a8d24a22cfc3f4945b0c5626ec4e188f110ca3c0c58495b9170241345ab85c5086e557c0908bb10d0e4244344898f1596597c9694f038e52045492b91f90f723c0a315d2510c55516e319958ea4a31ca408a925128b61ca492893c4951b24a41dc8a8d09fd18ae59f862f0c55494661c860b24a1516e294855f0f722012928c413240309d41ef517792520ee45b68645151a563a88ec959121e4474349492992520ee26ffc395250e29348da49298e5204544944a8d8e52045431986150c22202c92085c50a521e54b19841329e9252659a831515fd13be5af864716c5136e5478948877300bc1dc84ef151a2ef426d8bda951b00bc8df95b72f3a0ee427794fd18922a344de8e8f1c125db47c1850f1bb934fe0a69282989327a453f8b690ec6204c69f9568951b204c3b1976c89df539462484ef167e2ec4af18b6d07722f6c3f08bc7005e2ef41708aa314b6283429085af0dce17245469177137a26ec7478cbf11e237fc70c8dc32fb2339443a885b118a48048c88b08a403226c18a94df03a224c405681290b5a01cc0068268a32303a4be551778fc2205c3178f7908622d5c592839528b537fe4ac8cbf1b8618b2546cb3f0fc218749d68631265a1cb41818b57151a26ec65f86872b8607bcabd8dfe951b205c7bc8431164a1a241ca8a4d2f8d13bea728c4909de5f04be544efabc614846248bdb0fc246444dd8cbf0d0e2a3427787790ef65eac0ca946689df578c017852118922f6c3f09191137632fc3438a8d16da1a244c78137240248cc66a84ef0a520364ba582fd22ee2d5cab08b090e023c82546c61d275a1fdc396830307c62a328c8cc4917b61f8429083b9005e205c21897cb026e42a49284c49805e46fc2908c49232251844de89bb1d1e32fc2ff8bb31c32530494d97d2a8c34644a8183b9102e10c462495e30bfe58947b1862f1ef22d3458d83ad28c14646624954f2aca26f467b87d30bfe53947b1836115fe0dec1b48b4d23222c6aab2cc492b6a31241dc87e1102e10c434485ff29ca5f043438990aa9f1484af1802f2aca49469d685bf022a250485a8f56a2ef55948bb4c498a420ee4af18b6f24a2569457b8c49137a33dc3e995ab29ca3d8c1bd894d0caa03dc5a28689222e553a624caf7165a1f845b38a7f146e27a43738d2d102e3de462484312d562c4cad5839529ca3d8c32886552d52086ca2755a5965a1f84a6089bd102e3de421896ab16260e84a3054c19d1e3864bd05251abc62dbc3f08b670a420ee49288af716c656944cc8997197e3eac64a853d1e965302ad2caf70fa653947b1836106f6253407b8d1b168953064f48a7f10da2dbc3f08a371a5a204c40b876f086221e4227844116262d141ca9461a9ca516e8208f62a11f11549e3908ea4a355949d691770e56282a8bbd3ad248a4d6403483d7064245dc08a4c49862a0fb44cc8997197e34044788fab192a33b4bec8817221e401445f8151028e0cc4430c1d72ce118b6bec9250877300bcaf183b914b62a8c5e38bbd16da2f6c3f08861179e1c2c3b18c491702516c584862d167e5d4494c84d709a226bc4d889a91c1225c464a97810dd620542b794610a4518b63f08bcf29fe2f1c3b18b6d1546296c50683bf0c5a258c4dd97811b8e20542b782c3030201e443c88c5298153fe9708bf90a79530638590a31c821bb41ff896f10da3a3c6e1545b978e1d8c5ed870b0fc21914a2d8b3f26722d5c1d083c512c626ec6e38815181607f421883571649516e5e3876317b61f84322862d1376205421897af28b64eb4b3497b52e9e18442e28135131e2fc43ca80490a4a5c92a2dc067081a07bcb139681235131265e38bcf0ec62ef45ed870b1546296c26c85f3266e53047c193250ade06044ab894918e20b0c6e3486187722f6c32295e32c7656944308c49275a59a492086110a5201a40968689131d312659f8b09178e0a1c5d88c490d0e26a4477949317620fb45b686011ec6432c77581210d12263c8ecc0c928b531263248b09167e0c543f08aa314b6283432295c30c3a189430a925123b20484a7f89ba90c32c245ed8aa314b6283432293eb0e5a0c0c08a8c490d0e2a3459283e3080e0c4c5ab91a92a5221846a455a5ac76191401797d7275a4904308961d0a52) (q (ReplayFast.packedGroup 6 0x20e4ad58cc12d891d3630a85c5031a53d2092c67f050902660178125277e02621e4cc390e8247f20f3c55b0b7d02660179323024a00bc04c845b232902660179195079200bc092846d08de5eac9bf83c9176202643da8115005e1ee41e4812508da11bcbd584312c2a2c945ed8bbd178e178c5e78c4f1726079c1898b0906421d343458c59275a01a4292861098b31034a30474d899a132caf641e788da11bcbd585e3179e1c2c2b084312c2a1d3462186150c2251ec09783d307ae149403493f128c2079c584977d15d654a4760474d8e161f8c5928aa314b6283430e86311d5642bc4d789b50b523a3c46c88e310ca31643a68a8506c2073c9074c4f8fc615845928bc716da5d2430e86311d5626bc4da8e8f11b2238c4328a851f06073c2688c4f16120c4c3a64c4f8a3e2fc49b9474d96ae2c945518a0d16125df4a948e9323d2122419680a102e2313a2f1c52d0d0e1d32092c125005e20c49b58ebd0bc52fd641897f6850311942318280824b0f24017812510722fd41e48125005e119423197ab10724dfa5fdd2eb232d04961e484ff005e0494a474bf5a32a3b0c4c7c785104d1fbe4b38b2485034dfcbd54125805e1ec4b3587ef07922f6c5de8b3f16ae0f9c6db89af1d1e2a140e789b510ca26a44778e0911c6236465f9721099e1b9c5d88bc7005e10c4140812515d6284c5848bf115960e0c871412597262f6c54284cf0e162db427b8d4f09ae134435a87670eca49d42df8431039e2cfc5ed83e70fca2a8c52d8a0d275a18c4143898f164a0c6c0bb83cd269e22a4092498f83fa08bc2188b3f17b61f945518a5b141a0d0c239820f241a22c40929570850300bc41084310f761ed45ab8bdb167e3b44bf68b0917e22b2c871836106da0e0c5928aeb08e25a0419e9331050253d406680490c36093cbc893de8fdf1fbca47802e8fdf00bc1e48bcf0eee2f1cbe989630fde194c4108ec317261eec5b684f70d6a07f416e826f275a2fea3f7c02f07922f3c72883c917b62d5c5d88bcf0f6a5f4c8c88963022a2f1c3f78bcf10361a244c78b93022a2db427b8d4f0d6a0b145fa8b3f16120c542188bcf0fca296c506861d275a206cae19599050e1a244c789af0376027c49882690b525e1a8c8c905022a00bc3bb83c9167e3c0421886892fda2c248c88bf10d0e4eb4565898f21c6033c1b0833d03de2872bf6c90511c2416c18a8acb20a6175c59280e11b7d5f4e59f8bdb16ae32fc45c861d17f50f2601783c91072523abc5c37f14515a265b98b8927062e529fbc46b27ee4e6ab33c013002a24fab0ac46b23294efe9df8c390e82104c6f343c9805e523c017932307913c966218dafa6325e2a5f1c0ff0bad0f263da811507925a224fbd6a717a10f266e487b5022a1ec401788311e4a0f24a728631275a1874371802f18663c049fe843108da27dc5f881ef26e6147a4fbd1ad0ac20a1c5f187d31332265c4d18959197e30644328daf13ee3aac3f18b4f1b322c024fbcb2716160c4c4fb4daf97722f0c5e88b051536294c5028b53175a2da459094311b8647a41068dae9bd3585400a8de8ac6711c44134f25805e3c94a47d4e526d7194c8ca95d91da3194c7684f25805e4c8c792534baa465834b4a94872d4e1c2c9238b4727062d32805cae3169e259c58e4f259b92402c792520d994656a49c69181815e0402805c7b526953c9601788310f6a04541e495ab133232fc79285bf291e548cb069695290e33d43858b05175a459c5be4f25997e548c30e960d176617fcbf64d9f875a12ba489c68901050f261e4802f0eee1ed44894cf5ab2e46021e4c02f0eee04546e483c9107233d4412845b241a16fa67ac3c91b92045467a85be9b3b5fec30a4cf5805e20e49b587770c6a5fe480543c9805e0f243bb8913afe653921e4c02f2646244c6e4811507921fbe92096330c290f2648997ef005e56ac4cc8d01197e1b8c1178831084e372408a879f0c3a4eb414386890fde3674be98b5916822c2c5d983e506f60c546cf8687039e599c9f8809f04b646540b689a310ca265c60c899911e210c4239848709120f245938f25034604a467a82f0afa700bcbf7883112261874ad58999197e5fb42ff97d29b3b56ac4cc8cbf1b3a5ff6296861b29ea170a6cec011002a599a3f7cdc9275a187448997ef005e56ac4cc8d011062109cbfe81cf1ca211c45f187ef16b22d046ce8b0a8fdf32fc4ac95952d8a1a443f287ef15e6317458757fd84de4fc2b19d6332ff753d42e24913805e37249918912a41b4eb4305827507c1244e3bb93eb241a1a1c13a86ff1ca214b42378913235a17a4a0b57f9afee195c06c536b80ca019c9b557f78eee2092bfacbbf18de2e0a74ec1371d3a3652bf7cdc92fde3d5c31a95e0afdf4d2c6e4432180c60c82b33d7ef13254ed65b79667276953e6413937f29f15fce3298824a6d74dac03457f188ca196441557ef927622e44ce57eda76a2dbabf5cb89172a2cc48718b48afd303c401e57e7a1ba04129b5c52926d55f965a688b916695f8e6288e6d0eba1acc15b87a2afc318cc4048805082243142ad85512c6b58d42e24de39bc6468abefcc130c7230d440457dd8b8216fc552946aa217442c57f57db95e60e0455a57d784ea3652be5c6372786201a9eacc390ffa0c042544eaf8e061f9cbac93d52e8a26f40fe82df1d1e) (ReplayFast.packedGroup 6 0x31262778c48ac9f1d8c09286d70dba1eb471895ed2bde596c3b1800b078a593c4b18d4f2eed596e5988d4f18a226fcb47564f8ec60f14b17c9631376371c8d1961583fa10c484255efaa46175427895ef1676002c6848e9f2b5557be38587631bba35544b184cf197e5ecc2df55ed97822cdcb8095b39a12002a718c1250dae38c45db8bab17862dec5b38bc90e1613649c18bf90d1d38c609286d70f5a1b74718951b2b663a2c5e88b6f177e586caa196b529ce468c1c989bd13763a3c7048cbf18de353cb4481cf20a64ac2745c1250dae1eb4a8d95b32a624d2c4d48c952bda3a2c5b496ab234557b65dc961f234538c67188b8316de3f6e2f98bb29c63049436b87ad0dba3f6c71881250dae1b743d68fdb090257b456c89e9146e29fc5b48b7116c62cb4385926909aa002c4d78b13206a3a3c7ef92b1039e2a12af6c1250dae1b743d695311fb657b4745ce8b0be62eb2745c70b0ec63a2c99b55ed8f5a214a7edcb2f16fa2de456d8b852016002c1d283c512c626ec6778dc7162a07f47ed55c3935e3cb2ad9cb83168e2cbc5be8b79170a402c3859338ab572cec5738b2118ae2d4aad4c70b1f0635544ab876318e23db2ab6c01901fd554eb178b2ea97f175492d9374a69f4d5c586520d96d21d8c5b85095a97e2f02805cb7d0ec62e123d6c1250dba1b5c41a882926d64dfc41287510f0a1eb408a90950e9a187431886351bd211cc232818d0c36146c9a7920d16622e548059776a69f2ce45db8bc317922d443858c3b184a491a906d52321c23c944d7960c9e4b238c7048f24a1c32d045b78aed16b24834593500b92c625a443d88e72aa630ec8055095824a20d49b595309e4b353cbad4edf8c663b7a768c7432e9d1b969bc97f08bc70d945844495a12a36ea092c02f01323c942f1849517aa2f3c76886e516da56a4ab6812526f243849a755a997b62f1c3a98b931a9e38244c197b6a6eb18449ba861aab4f039c1b8834a9da33c9424a85e32f9a02645d88b6d1da24de4a4796b89da3026424a85e31da25392372c0990dc9567e4b5897eab33118c23297aaa8a30c6c3f283e7248e10cca2842e585ca1d7477d55959bf62bd2a95cb4715ea385455b4f259e4a026424a85e32f9a54ac9bc948f1b91564e2c08532aacf2f145aa8b2312ce2ba2aa9cbc316a62c844b38ae68457006c1159790aa573c9404c84950bc63b445f354d5971e31045635331975a0694563519583e656a2768c02f1da24cc43084ed1805e1b9441288010c6e30e4acf81f11da219fcaa59194a91f18cc6ce53f1971a1d4c5c84ed1987220947808ed10ffa4fc2a30c0892a553b467688f00a8a7022400c852b0272186a63ac15b00d105be2438489056a05bc63a5401942e2c6a850c5f71565150e2a190a0a7e357ec23a53df987220049dfc1ef2d014ee65aa83e5160d29e653c96f8a7431d4c38291891655281e18a8cbf11e2559c5038d40a6f302240438796a1c316149bc4e8981663a2430d854f0c293c966e48f25013212548708797010e178c5f3934f805e5f346ce863123294cc692d95d6a32b19f491d853326ed4386792802f0b0a16049bb8be6892b19ec2f14125af9a026401788251e02212c24d84950e9a118c9d681f10d320492792cf252b6d433e34e83389e4b3724017809928023c942f1802f2f9a20b43a6846508c618d4318867b1bd13c9601788251e4a2f9a84cd5b32b4e593a792c099109600bc2f197cd011236749d6861d01163c0437294d5093612540f8867b2a46049438087f3135e33dcbd09098824b19ec09282b09cf320a416d8ed10bae308c9bc930e9bcf061c0c8811c906356543f987f7262e1c541f38b549057004400990e1127d1fe61d095928f770c0425347b98fca514a2f1c6df013300bc991802f01321eec73c90cf01321ee401787bb1cf2178c6f347bb805e4c8c3dd47ef8fde2f1a3ddc7b909fe00bc3dd88311d791eee3dc8bc7005e026459f8b6d0db22bac3dd8f25164a1fe49b58b9309ee315c5ab882b2f5611948ca482b8f0a118c41547f98f7200bc3dd8f25164a2f1c04c8b3f16da1b6457588390ff22d5c5c9920d89ee315a792cf25232a11ccbd54f2588e246523fcc7b9167e2f6c017883916ae0f9c3d887bb178e0264be6867b179e1fac36c8aeb1e0210c43a68ed10c3a5eac2388b250636259c47088e5197e23c462887f907961ba470947bb805e4dfc01787b901325f343dd4c5792ce314c6dd47bb9072022c33d91950e9a18c43dd87b50cfe1a749d08285019a170a3dcc099005e1ee473c8c571e4939e639c8e789e4b02643dc8f25219f483401796150db219f433f93b91db6464422d90cea41b00bcb0a86d9107219f433f93b9232211b4867c011219d3c9604c87b90cf6379e6f3802f0cfa19fcaf78f250109464623797af010139e64188e789bcf00bc33d96150db219fcaf793b91bce5e8c22d846d08de433a872c73d0e9204bcb344de7805e19ec33e867f2bde5e8c04247b9805e1ee462bc65317cd2fd65bd965b2aa51ee604c802f0f721ce44188bf51bca379c62b8c390c6e18e415380d90f8619f43c291951bd214cc87247b9805e1ee48ca4e518a9e186a660cb2f2ee63eec58a4c4f95a2081c58147b9805e1ee49b58be68f731ee46e441d18fca07423dcc0990cf6548cadb80992f9a1d3430e97a1005e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc44f88a3f15f62c5c3f283ed0fea28e44d78b491d1e24c4a288ce70d1e12e40568c2d83ae5ac227dcd9b0e2a13ec5878b2d15e62cd427b85951b422cac1b18e590ea230b272cc3f7105a3a2c30e92eb1cb24532745c945232d368641b90751d1620a455a8b3b0862039c1b3938e89f71f946cd8715147233d44d789b113523a3c4718e09126239b4bf188ef0d2e3ce42d485ab1b42353c35886b31c462c4c57b8b4509f605de21981769b4326bc7478ce70e2a1a5c4d488ef0ea21d4c416843129d607440eb81df1fe928e641b9075075e20a4412804908ca1d448cb91c90c3a4eb451c8301135e12c47048da12e952feeb788715024a375cb5e81d50dc231b46bc8bfb16622d7c5c48cf50b2a26bc4d88e8f1cda38646c287a1171e1d44416847108e6170ca0b94f519a52fee6bc83430e2a10d45968b350b2a2fec616ce531a9d2fee3a88753105a2cec238847326ca2fecbfe44358e2a08bc3f28cf5135e26c44d48e8f1c125f8c477869719ce3ce4a75831503ae077c49885a90b56215442888c1115e083c35a86b3185a13dc2b8826914fe2d1443e843503a15bc60ea96eaad7b52d40ea90eb2dd61434a5954fba9f62d02b5cc011127d5a8e26c8b6aab6756cc91896a3292a1434a43568fa482184492d86890bba50ac01e55b3a9c248c4a4a8ea72b6626c45dd8b6517525e4c5dc568985ae08b2b27cbd70eb22f7aac4cbbb0eb22f029c4cb4117062f7c5d98acd16b22c2cb0d88eaa60f15743a7513ba60e56241af4c6d9bae44ecbe685bf2c9e44ec636812503aa19ec9c487d5074a5a229c4cdd7275a44ecbe6867b0c6219fc1909389019e19f46f44f259c123c94bbb4c57967a2e44574949d1646315c5aa564f824a375c89d97cd0db631b40ea8c490cf6593c1d2929b2d79593e89d8dd72f9a16fc0928dd72276075431887db108e4fbc867538983ea0cf289dcdd7024a075489d83a9271216fc0ea8dd718da44ec09283a927125a3cb2783210c624eb45f880492d6a37a4b5a964b099a5d2c30d822d010e04e26f4c081010a020c6f456b59ec2072cba5568f824a1a241d4964f0d0e020401f80291b3a4eb4ba5964aa7132504b0e81150c2213843a785bd27115a26414882528c24be2b35d6f1166d599eb2b8bc0acb7580c3a98bd298db04941c98c6d0db60f02636c1250726375c0ea8c6d1892596c3a38e01022a0c84a29868b0396071c63b9085067a11cc06a8100a8a7514c266944526ea3362b2dc6890d0e58742e180cf2cbe00fc63b4c6dacb61d1c08a86e10b7e342431893ad108e07bc636565b87261a242c886872c3a5c3cb27c0e9019e5dbc9d6518d8b2a0bb48c686b6a14f2b8458d90a71699585653c8b3aac1f2c54bba8eca88872f345748b232a0a110aaf7d65f143957b63b19338ab6748c428695612c1e2daa89dc1d50dc139fe73f87f29c6338c45a14f358022599a745c8371052209423184650f164d926bcc8371af138c6b848b3c9b532eec5dc8ba9290e2e2c79a92ba83ab049436b86dd009607546b18da916722b945e58e31189252b40058591163e4544b29844706362b144de837111c64782718cda916f62d9c2f98baa9b5307540928d630dba012c36b8da916e22d0c7188c49172e13dca978b9715de164459491511eda0c6c1038acf12d20dc4073913a9c6304940ea8d632a3636a60ea81251ac61b7436b8e3116822dbc6248b9509ee2ecc576800b0b2236a45934e3183aa04946b18dd718923a2c36e86d729e2012c005859122a256cc7188ad9168a2d8c277950d157156ce5c48add16922c5c55e8a952b5733e44b34e319c622abc2f58ae09c6313dc2f78e30a2a303541d591509d17049442081d51892358c36e86d71d162b645b18b2d16be002c2c88fdf16262ae4223820701ce0dc46b994ef9c1a0d32745ce8b29dd56a682a89629d17049442081d51ac61b7436b800b0b223f7c74596e317113a2e74591a58bde2aba745c5ef09ee2b046d48ab29c632adc62b8ab29baf3124a984da99ae6382c6dd4221a85208823d6d025135d16461c986892dde4844343965e83ab049436e86d70f5a075442087b5022a164459c8ae5176e2eac5e58bc316ce2f245a8870b07ce486c9239721160626d426c886516f62a546d44591824a075442087ad0b222d045ef8bd116de550c5ac8e69137a38246ee8d4f09e217545ca459183aa1ed408a812510821eb436b86dd1d1616fc30e859115de2dc45a18bc11f1e2ed45ad921b161a2fc46e5c601159d1646a9185912c1a26a464a96310ec6375a2c8d5230baa13c4b0689af136a38244328ddd2d5a414cad541d58f5a049436b86dd03aa2ce45728bb717562f2c5e18bc90e161f6c2c88b0303ba376c94c459186c20e946ac8b51270e2b120eac7ad024a1b740ea8b4117a22dbc5d9975d17be175c2ea87db01c213c41b08ddd12d2239c80b95b3164d075671887ad024a1b5ca9186dd2bda16445e98f8f18922e5c5da8b4316e22bbca9781d51fe60e4c5678a2119264694482896316b6372c1c1961521c5075627b8aab14c628545778b291eda56a418d896318a2135c26888a312b232fc2d58ce503a946961d28ff31926258c6e581fd18ee469484254bf878a258a624d4bf0bad164609286d70dba1eb471895ed2a4657bc6248591024a548c36b86dd0f5a38c4af695ef2c9e) (ReplayFast.packedGroup 6 0xb2c116473f8e7e3792817c705205e39fa994d3291b3561ee1d48f04b0f3195c32c987126c961de56b952d162161d633d8590b0e74c4455e587188e25d72870d0e1172961be5a78d97158561b65d6986b8be62da2c34c9bb0c5d4bee23192faa3a3186470091d0b0cf118cbae585980220054c2c575d906a263ab6cd6d914255adebae96b6b0cb16cc19658638ea660a2c30cb131fca2b62c2fc011002a004c4bd585d94d24bfc563585b86f22acac2cc0131349215e1b18e2f065a075c42b5857854e1f0ac2ac83b1da9614e36e9822b0130ecc77e409d8f7e02743e257a18dae3ab205dc86d10e2213445480bb065a0cc41bb81e28e671c643994f27804a3c9abcbc3f72f4121be3b5886e857b1c1415e5715901a5c52903ccc3240d54064069500930f1c0c4c3541d802e50729c2c47128710a860ca82a09007200c69d441988324e12a31c3a728c5596e3cf965aa7db47fc9f6544786f2511a7e7ce231f9d0af63f582bcac2753d408d560dac2616fa903c7e5240d3d6e7ad8068a49f203492742bb81260aea4c3c7e7130d128e1c684a29d1720f4745514d8d5e45324dcc3631371549ea7e95269f3f3e7cb064ecb8fd23b2a83ec7e920f90f0633c83c084430e3411044db948e136a9ead1ff27a958460499796abcf0ddcaf35065804a4192af9c7e32c21504e22b95f2a34f00548d353fba61e504a150c0870541200e40193faa73f019c9cf52e98cb64ba2971c32325c520ae00a882aa9ff1f8ca7f55fd88ae57f2bb4c0672ed13c460338f10adfb16f4b7e4e418fc639029bbc65326ed4aae18a92aa9b7f0c4c6df49c9844a2722003c635000d58ee1c8963a8b6b018c2da565b8d5e596ab1fc3152c7d206e40d9240a9bf1f94a6f55f7832a57da9f6c2af27d9473624e91ccaef30efcbbc456d8902602229bc5370ad954a61919528b0a30e346bb513d8a6e44f2a81c80d2a0547fe15791feb09f0244049848eb09b10fc3b78818b097191c4945849814659c2c23d6ab16c62d1457b88eb157161165b18b4515ee424455c5833b0662cf2c21cbb716f661065d5983f978a2f0cc148b66a0fb10dc734907d2abd60f6266868ab07742c45a658398aa21d2ac1bd0532a6160d65a68b5330522d12c19cb55306310dca6b582f968e2be498e8cc0b05b2b3c58688eb16b5110e5ec8443178960ae2fb8ac8b0531c0c91758278c6e18e461c8d23100e0a9cc125701ae022eaac12c7c70af60362c11c83b0fad5af6b5e8afab0432ee45b48e0715cd607e70690169ff722e48c18ffab03b06946f15681b02e2e12251c1f32d02128c12c581b9636259c570581984ca36aac0bc9d3176960561d287dc90b316ac42c581393763a1ac08c00b301f2ad459785f7166960364708f5eb0172adc2f78b44afdf10dcbf75809afda0db45585807818e0ceac02d0912052345a8b9d1731321600ea30882caff72adc2198ab2acbb597458a8b4715760db4bfd5801906a20a460187831ac65ffe0c697fd8c2a186c2a7867d0a655fee5bb8b73168e2c5455d97f9a1c65fde67c8dc0afe30e4c3ec57ef87ce0c54bd04dc186360db46e057ed86c60d9c55b57d3ab564f42bdbc9b510ca4c42bd9d0a7175d5c265a3965d2e122c522f2cb490bca2ada616c4b918595eae18d8b1121c62acaadccbb317522eacadc8bb4aac355845bc57a3a0e2175abd0c379017e01860308d48af271364b90578786c6280abb7c9d317095d767f089baae9f0aac034574b8162056406d5719824a1f72b84c36d21c54cae5da8ae1169a2eb49958b1aae032ea45bb8bb515fe2b845d6852116355be6b7896f90c855bc62ae96f0adf305a40b184b0ade315543e356bf8fae04960928dd70c66170430a85bf02b2045460996fcad7b2cc45b98b89169223ac55e559583ba341aa8ccb8b15f62d2456e9419171d53ae580870316095376aca8ad0a9af535c5bf54db8032564c30d546d87264ac2a0ec0fb24214e8697c8801219d4be670e8ed121894bae1f28c64a3bb2dfcb8894d69feb2d3c59b8b0117822de45d48ac3086e23aa745cc390c7218dc1ce8d7d19520c049ea84b108be06ba6d0cb451692179c5a64d419afa20f41d2841b1a5e30e415683388887580c2214c6d97a61c0c6fd8bfb9d2e1a4251ccbb515c22c6cb858b4c940f20eca368c3927991cfe39f880891eb1b6c1c983c0824b04945d58b6718925b9a372cb7b09f717cc5b34125989252d46368bfb1b36049427d97cd1bae075451c8c490db63fd4a91914d140e1b94b0a8e8b0e0a1d4ca8c46e5824a312441b86e5105220946ce84310ea24be430e85810c36048447a8b31161e2cb427b8da091eb0fb46a088f311ea38244da96be940f31248a68125167a2e445b58c57106e281a8a6cb0715fe2bdca6d94dd16093fd633d84fa97f73124a5a812509f65f346eb81d5147235e436d8c6d0cf6548c5fd8e8b167a2b549d08b3a9d1731245fd83ed1d163fd456c8add15ce5c647a64ff587da0c5462485bf0b86187405b96c5135e2364704832d06ee558a745c3ed062a2ba45aa83770b7e170c30e80b704ba5b12503c829104a10c43a88a0712c6353a5fdcb0723ca2fea72cd77718a647725fdcaf315a22c14a0e8af4937326e48f44a399892049427d8c6d29e513ee62494b521d65bc40928dd72d7a075437085af18da1c545fd8d9b09f6)) (q (ReplayFast.packedGroup 6 0x1e8417585630a4624bc46390a318c606fc1a74215987e1a64a9883b30fba32f4b019889317627bc10a801b099a131c2658fb30baa038432297231f2e5c344de89bf11c639b4136824d0e020facc63843d319509b661c860b100209b41ef424d9016157c9e14215997a580cc4487930d16071c0e693910c8a194432a970d002648ec4de89bf0bb2238c73680e13186085461c860b10021ff4afd90a8842b622430c8f1d025e06c408f824d042a10c41e9880b0e020facc6398cb9b5a2c0c57f98c9960e2bdcc318b00b18f2c7458f8b1b1646618c58958c38c8a5c344de88e30a36183c62283e1303a53ac2188dacb1132d54c1a8b4ea9d753ac5834dad86c636b2c0ecb1d16421c0c59153918baa175cba4850901ea2004045847d07b132f65e58bc1176a2f645b8986317a53116b01970d137626fc43d8e6d07d61f9c3754699987e54c4622867d0cfe3e74c638699026e2dec5bb8b4715f22e145be900b31861f9c32286510caa204cc2c89bd1386238c4328cbd23ae622265ec1373186194432a985915f22aec36d8cbd0fae2c54c0e843d24663cf429983e30e86202a8a7c1f10d5932f609b839d01f6293405a846708d2037c31c93988d3319fc33e8c45187e54c47ce8137318619143288655002232f48eb98c7076a453c3ee981d28e21a64070880b07c65314b8689bd1386238c7048865272255ccac6843d14ca12241a481a506262ac2c63c67d318b19fc7ce80f128e1475e09b8f8b01f6119c05a83db02ca037a65ed531187e19f433f8f9d026e630c32886550022191462286db1e0a1f5c1b0839d0766607491991d71979607661c880104da365265ec1372466202c75f83e3082a1ab406f81cf016a0384c0b970d137a32f49c8831316062bfc57a8b05156210f4c0e5391a1422c6a65ed39119795c36b8698c52da94e4646c88e3272254aac62d70d12525d3265ecaf116422c7c5598929197a3852c61c5d50bae3a242be861aadc317ccb708b66af732584a96558d96a22b5c5a98207293151d62f98b12a8b717542eb84c926d341c430d4c3faa624da4344867b0d0e3d6cb8797c1026e47b466a8655318a00448af82791b2a103c2068529187e1bfa9b4d5310cf64da4bdc9560a6d319ec1df953128ea1fb4adc862131861a1c344970f2f8204dc66a98c52b1a4da474e8f3118854da609b8cd50c8a19549b4801107c6516ac62c46708d2469ac61d4750fda211c33d95b92a621a1c344970f026e335491d813719aa630c31089ef0baa17643228655261e09e46ca83e313a64da63f687e11c9a4da2befc2cf04ad51d633d95312fbe5ee4adc947519c63e2e82980f7073e41043288f8b24215ee6be598bd026e631466a83df2f723a72c5ec6890d0e3e72befc67b2a6262f4bef8ce32b715f7ec6397cbafbe5f2ac63d53131861a1c3448f9d026e63146ca8e9d07b609e432a847cb18b20049e185292465630e1ce86870d1262fc526813701f611a466a98c19a1e0d6ac5fc03d007e0d6ac5ec6870d123e7407881370bb2335428458bba0a603dc32898b9a4761762c5bc4b108b24722c5ac25d0fed62ce22d88371007200c96758b1aee65262c57c52d0c31242e21e87e11e8a356c5fe9137185e26d40d183fb121562b65ef95432b0562ae41a87b6b1531c2c9a058a796b22f445938aed0ea627eac52d183139d48fe5a99331247d3bd65db8b4f15c62efc5dc82ed0fc61d4c77a583d963627ec57052f5a5ea2eea1eac3d5307a186297acbb717522efc97a8b64866f0cdc1ef58a3968e2de45bf8b8516fa261c56d58a197522ebc5d6898715c128e65d58a39175d5f5ea838bc0ae1b580c40c51ed826e3a748f6861aabcb0ea4935558397922d645ef8aed1d022c9a926ce2903ee0aac6ca4f5b88223d6cbeb93e7007e020c040803d24995586ab08b7aa8eb5c345ef51ed8a52103a61fc74f260e30fa7adcc391a6a1cd47ad51918cb246424a5c67f0cfa47b400e898b132624f44ce958312954d6695f8b44a5f3103c034812f2f11311697c84111da219ecc508c450ffa18dc31c8c3928ea5b4490781371b2a1f5466f826d2bca1ab2622c4111a6a33443a18745025e4d6466f909d04ee311423e58a18cf610441c9867f067251d4668812f2139627e742883526fe6234a0b589d92264664c4192d89d6742949878eb314e96216742883526fe6204c4292d6b137244c8cc988325ad6266854827eb12f0fdc81b4869b04e47ea022c86910da01140ec8242b12b1c14c49c67b175962465648e85106a4dfcc468a68b11f2c1c742883526fe29c4c46c659311711bc414588995b60ddc58a97730626441ac43c7a31be6123a768c82f1c3b387476893c29a631c6c2c986250f4234c44d658858cb220a2846d08d1c415f2ebe58804ad7311bcc41515dad72620c79a8913922604dc8ae5883826a5334c3f56b988da542c23780152d7161fe043865930fe4642c40c46d08de4b5ac3fc52f2efd244e3438912981f195c8cc852d0f16303c30d9319260e0f5c37f40eb9c12238c18980eb126216a42d590cd10aa1ac43ad887c879320ec1e491faac931a1c3448084a6030d64980835eaa9f553c5c55599ac922c9aab0d56117093f5e3f287e917bd3b0eb238b4e931f1fa418d8fd6850320e4140937f1d8656644c7428190720a04414587d83e619fc6f2c25904aa) (ReplayFast.packedGroup 6 0x17dc05d44fbb08e2cb205dc8d91b362ad455b8ab113a2299c50f8ac715662ae4bfd8e1107ca45ac7e6870704160a2405d416f8152328c0df8dd70c8a54c40b78b3517562ddc4fc8a8f169a2ebc5da8b1b15822d8c3f48fbf086e0db418d8a0305c2243c4de926f0b4a238c072416f837e19ec37380a91bae08bc65195310c8a17240b7976f09f62aec3008b5c89f713ec54083230bee1d6455a9569143e2acc5618ab92ff6233a372cb4313be60b45c2461fb06a2d42054c1bf1bae08bc65186452a6217241d98f050dca549465e970d042a580c4de98431d1e382478e84f10bb2038405483230e32187c73dcba9175e2d8c6e98bac8e332de45bf8b7d165e1c0cb07461fac065c344de8e0911fe3ce474789bb2a4a187c59e8bbb16d62f3418d84d918de243c347870f20c9187eb01970d137a382447f8f391d1e26eca9295bb063661ac30f887b0e0630f4348825f20ca243a054d70d137a238cb019843042a02a473d98890e3210f46d68afe9cf7554c5a38dad15f11c66c44843d1b5a6322372c22f0b921b9c0b783230d12546c3728b3517562ddc5238b4d17522ebc58d8b631f7e10dc93784d9137a263c1058e8f0d261a3c38c90648dcb1b945958b4716a228cc5aa8b11168a43245a78fbf1f22233e26c859526de3b2c4de820b0e32263c74790650d251b9637288cf2aa62dfc59787e91cf613c42ec868701e22692467c8cf150317cc5b548cfab761fa421b8e7b09e217640bbc0f10d0e00f20b7d51b015302a459a8bab13f22a3c5a6891d175e2c6c5b18aff1f7e10dc9378e7b137a26ec17084f311c623c40bb40a9950202a45bd89ed1476554c5bf8b1515f22cbc93787590fd25adc105907d1cf612f405696b0815313ec6cd80a9167a2eecb3293b9153e295c5048b2316d62c1c3f48fbf06c6136417089bd1376270c88e88e310ca47a4467917917f902a66cd95bb1f7e26f44dd89c311b2238c70488f110ca420421b87e90eb20f9483e83cb28ea368c6df8e2f11fe0d8c0d180a922d205ba651ceaf19455526c2096e09d5f3abc4239548a7bf4f7c63b4eaf9d5e328e0258ca3037e375c3229531308260cc1c998b90dc21f72c5cc39311eb23d43ee5833ad025bfcb4b98332c065494bac89bf1cda002cc36cb2d22da2b52c20d63b01ee0e7ca0e80dca7bf343c66c523da14a503a757c39d037e328ca9295311bae1954322937d1e0a1f6c10d8cbd2c06610cbac89bd1c121ac427885d901f603dc75793df247a07a43459741307f133430c4eaf809232f4b0198431fea60cc7579761b0da2df2b7fc00b1655328e0df867b1946164437089f32dc3002c7bb4ca3873a54c40df8dd70ca219149be821b2dc25bfc3448ca30d0e03ecc5f56ffad0260ccc20983f2dfe2eac48e9760b07f2decc1f8b2eb0832cac5a8983f8fd25d82b7fd8352dfe5d82c1ad693158a2c0c4758b38aec31d6440989bd1c121ac427886872c6d5bfe3f495baadc303dcc5c55fba9fa5b84bb24dafaa6236bcba455b396f62d1cabbcb7d15b62c54af38af8a8b72f445858bc915da579c59350d1969a2ebc5d98bad2be62bfa61fc39d1df906fe0df8c3f21a251b2990c61b26421852868d45b187e06fca7e88472a621f5c3ed86db06c248c4ad986452e1a26f44dd89bf1386382465f8e6d10ca55e4ab9947d2b1a10f4abb867f1ab2527c33e869d28e20694b2f90d0aaef54f41fb9576ab6754c42ea85d724b6186c09b9782a8b730fc0df953128b651b2ac2cbd116162d645eb941915d951b6ab0952725ea56ccb019840a8b719f433f933ba8e21a6607d8f9c837f30fc34c8e01037d4c36b91868a997b32f45c243d5968e60d45aa4215842a2c52188d603169e2c7421e82ea837f30fca9881bf06220f54322865501fe1764278908dad025c344de8e09211a2dec68f8b7ea11b4c3468f982b175d3c76358984287ab175ca2d907101fe186c30a808926410c460df8699187e1e4ca988f1d2b0a0c441ea4c6daec22dfa1eacbcb16b62f045ec8aef17a6596ca0c8c6d161a073ca364355960a2f348468ae68623580ca98937d08ce194432286e124761f5c3ee85d904da0d54b9a87e7102626ec43d933b1016104c18882dd039a0f5299dc7010ffe4ceaaeecba917762ee45b28ae31bee56be72a916cab0b17542658f9d039a175c37097490fae1f74400835307b13c76a988699187e0e7497c937d0baa13c42658f9d250e10c478e939196f62e142758b7c9e3b3c7465e537d8ca21954aee52f988ce4c1278ed6030baa13c42658f9d250e10c4175986d308213aeac28ddc85d72edc5dc8ddd1c163a1a0dfc699187e54c40df8b7b168e2de45bf8b8516fa402c38198bb162a10f4ad789bf1cda13aa0dfcc3f0d3254c40df8f8b05d5318e3818dfa989f2f0c7408ae6988b0d8c1b58ad0918f2bc45908b111646506456942eb94725f5c3708cbd0fba580c1b083ab3112085421e82eb0c8a5c344de88e31c1260fcb7f86b1190236b2175c43d0baa175c27880e105d636b4627834c85d7580c47288e318a226f4358824d9d0e2f0a10ad8c7164106fe61f8699077e54c41d998bb197a580cc44821508223d84a9f94b71f3a3ecc06881cf03de12cc0708c3925f24df469a85350c8a1c04b868c45137a26ec4df8e8f11c621ec73683eb0fce1bb4c63843d037e1a445dd41bf8f46))) (q (q (ReplayFast.packedGroup 6 0x346c07e8455149a0d5c820908d25f24a1c85291b50a56140430d8611025e3a2c32185550aba1624343879310820c1c36e87c6845703dc1cf98c1208102a617e821b04ad017602e8dd70c8a02a41158a071c0e3a745fa4cc19c1a3b9a5fad51b2a063b9c4de89bb11c632fcbad8cc117ea2f22660d5031dce26f44718f810be6554c5a38adb162a0dac6604f81966a606c5a64e9d815257941154e07815208ac503953100ba375c32283932bca381ca928e9d2c764ac40e78f812a42546a7c0c9bd13763a3c65f934b2fea4ed274ec3931d35381e05495e530e908aea98805d1bae194432280a91c0e08ac41d8e9d1f0218dc31c8c39304e036469186dd100e0a9c3e187512a5e002c23b8b389f0320244028e1f1a46056c30c84cd0a6508ae11586e529ce54bc0058f6926865bfc56a8b0f22b63b9a372c6dd252108aeb4093892a0608ac77389bb138632fc43296c70c421b9274ed53100ba375c32a8651015220ecc1192590dba30e430485b52b89381e0548f9100ba54c4025954893db0e7478248699aca477226ac689008204dc8f686551f32004405a8335047345dc1ef405daa3602a41e484d529fa08e4a98886900ba05dc4f68e011c0e194432a923b1f01381ea9881770c3d36be3e387bd059e0c22679c4cb0ba927b63d686451d5e26f47048a812f1e2eaa3d6c67f0cfa54c46d780412f19135611c953110d201740bb80a907921a2434390650c8a194432a84d52a361f840df8b77168e2aec58a816f30b226940d2843d1ab609e44e18cf31b291356ac1899325ee1d4413c8d95081e1cac29486fe847354c4434805d02ee02a41e483ab0fba1b5c11c98ad2a365c6ca8387ad16a227945198a7b16222b5c26a8b528f5b541c19b84d90f5a2eac5e1938317f23e0a3d6c3370be64caa19bcb67241a2b647408b1284731a243439065143a031c8e941779f160e4ca0e92b1038e62fc33e96ef1c525d2c19b405daa3602a41e4886900ba05dc11c822b2b6621a485890a1087a1eb45818ad1269e2c141038e871c16371a3d6c5f7158a2abcaf38ac6847305dc02e80a9079253f44349531037e2dec5bb8b4716fa2aec56d8b5d17062be41c181a507ee378c21887ad047204dc07d91d726011eb65c183f714762a0c4f68b7923ba07743d642398cfa19fc4d241bf950208e4560417780ba21a4a988f8b037e05dcabb8b7a837f2d445888ad716a62bd43b1831306ca081c709958d12d219144738f330bad05de43480a907920174a988f8b02ee53f40df8b1b22d22bfa0dfc86901520f2402e95311f1605dca7e86211c0e191475789bd1376382465f9771220206fcbe48b029c0f21a405483c900ba54c47c581770c4253f42ea85d709e203c4bc18f8d274245a44d48b03272a2b420bbd45b16b1017643480a90cf64bac0bb96f51d3a01744f68a8314762d1c5bc8abb162a2d7457c944902de10f48128d4880bb19ec9758e9d04565bd48588a652916428484083130bee0fdc02e8e0715713a76b7a95310d121a1c74e89ed150628ec5a38b7915762b6c5ae8af9289226941c190252f8210c46a44e9daa621a1c3448e9d0ca21954ab385f70c56475c4c855678caa194453491d712a93a76a9886870d125a3c7988e9d22e505dea98868902ee52c632886890d0e48ec7ce93b981e217629d0c621163a2c4c5698af1037e13640ee91f7135d05dea9881770bad4da65c18bbf16de1364a5852eb90765f2a944c70b160949be07e930e99c7338c5c14869aa3602a436e8c9f10d147763fb8f2d13ee1c2ca4350658d0e1a248f69649010602048d64869a0ca21a4054516986260fdc21e8363140632fc680890f30ca1fda651d475163521a636e929110d2328a88ec1fb1bc921a641d8868a193175c846c39d25f24df2832c0a91f230e749354f8d9d4e4404bb8870b16013c764d78d989d5f57acb6a88169c230fdc6324ca384562a065408b5d0bee2ae2540c5f31473180455d461f8baa175c92d936884572ddc4fc8a47151e2d345d98b1b15822bfc21e83132f2d06fe5938d9915e102a60df8ca3015208ac51c861f1686277c5e58b5b17b22ca457797d3159d187e0548ca3147208ac0df8dd70c8a187c4de89c311c621947088eaf150217ccbad4eaf97562d44b498ae527a22b12708d56716792a06aa9977324dd11de5958ad51d022c3a115c0a9194606fc115952f17b25d9c1d587dd088719ec370422b8152328c0df8dd70c8a08ac3708d570c3e26f4471975b1d1e2a0494484d900164c7c349422b994606fc0548dd70c8a187c4de88e32eb626fc7368e0900963e5ca9884770caa38446ac83ab108e1f74be6867f0cf64e8422187932c0655cc2ca87a10f521c0416f880b24ae108c210855f036208ac08f965f0239384665181bf0152375c322861f137a238cbad96970be62a065bd9553305d27461a490172d21233e5a189df170a60b45da4719966a2ddc5a68ac115fe0f946cb46e5aaa62d1c55d8af920b62cba30fd6551f7e590440c45a58db61f5a0b7cb4715760db458a40bb8db60ea4c3e40a98152328ca9881bf1bae1954322816f0176423427885d91c0203fa05dc68d1e0a0d841d480bb166a2d345da8b1b15822bfc7c6843725d502ee8ee95250dca571c4e1886501762d1c55d8b1515f22cbc0d28da28177571c4e18865137e39b44de96030c3e) (ReplayFast.packedGroup 6 0x17433c91b4a59f20f496752a980ba54c495497af24d94aa602e953125524bac97ac5050ba94bae31b86811cc249b2954cc4324db1a0c34285daa4b3177c5c75231908e1f5a906c9ff16d147b604580892f2218428ebcaff160e2be457b8fd9305147465808313163946d602e8c43234d44ce3aa8b7c97c32f845da49d393a644cc5da49d393a61d54c1545e58bca2d1a8d3c6850d0641ac4c6801d1322269449f94bb12f5462ec1d8b46a2ef62245a35173962a2c6c589922f1639450e33c805ca23b260c4d78dfb1cca2b9a850c56d30b53e3630d81371f194236237846d086229c4a8598811d66005400892d925ee43dc850801c9af742346bd50c9a41a2d9a6bdd30f1af542361ce92f8981f303c566474f8e9e423285ecbdf177e2f5c5ac8aed130e2f42850c3f705da081c4dc508dac8e2d42832c67d0cfe020a805cd3301053e3633e867f01093e2e103875918f53d863f088171aca3cb278acfa92e9a10f4bb54ef5876a1f6a768c7e124d93b0e043808b05aa4bb41f083d904a604bcbc243d58f5a19f409b83d524653a2e59b8b3916862cf42868b409cd70ebcb224e07a82e375e8a1985e9b031f2c3f38b7d30422c126bdc39d1be2343c1ac43d58a6642a41ea4d6f809209626b4c7e11ad13506aa78b8c99470c4c9544c0f958a2b242868ac290d33b0c5a847ad8cfe19f4bc194588e9f580c6b745219652566458f450186260d8cc5a441d83ea0cfa1eac065085d08861e28980842b629c5eb4177a9c23bd45dd405daa6201743298dd721ce05dc41a81cda6d61f5a0bbc1cd2a6201743298dd704420f54607841d02ee0854a7097490c3a575c30f85210e9e496c28083ab1ec2186c1e996c28e9f194caeb85d709e2140407096c308621eb43a78b5116062f24afc8bc28f5b2d1c5be8b832bf22be23a7c74f2a7a1eb499b85f31cd51eb61898b6b168a2da41b1938e8e9f2ecc5eb8b6f30c62f421ead5310f5a01721aac089186611bcc41937882ef54c402e86531bae08840e693fd31761d443a781772dea1eb4607858129c21074a9e861107aa3cc41aa83f71ce6096c72047ada476575a3a7d53100ba194c6eb846b073a432494392f901fa553220ed2f516f10886329882f184220a4c468c230ba90736a98805d0ca6375c33f81cd044219eca98805d0ca6375c76897492632107413f894b0f5a3cc46ca45218ca6575c30f85d70a025fa220eced10ca611b448997af12950886a98805d0ca6375c0e686db2522187a0e6c67f1da2194c23597af2f3219f4020405d839a0174434874f2a6207346eb865500ba0884a36883d1afa350485e8fdf1f42462c20e8c3923fe0aa425883af15025c0220ec809083a60e48e84221839a1d3c6eb864500ba36041108e9d1945088602e8d810e9e54c40e68dd70caa19441cc8521283a557433e82208e9f01740e6874f10d321047798fdf1d3e60423a7c67b00ba4d84adc874f1501200e5818b0d16164cfc580474faa620734a588dd6817f02fc198458980ca018c3a7452187323c12175d7391d4d09de8058b7a839b01742c4880305d614840e6864519462104a988d7b04ee10141d295fd1ec24c3213bc5892a62017440182eb0a4207343228ca310823f7c32a8d7b1c0203fc32883bf26d209dc7008fb284ef004c22b82ff04ee072c16e83d90ea20f8ca7e951b10d2204a6bdc05d0b12200c1758521039a19146518cf390823b52651d4fd24625d644de89bf1c1239b4ab9957928fa57ec5bd98b116f92fd65028a53153630c25f1c9fd14962a4c61841cd80ba2fd442082eb2a62162429088031fbe2f8c7008cf3038e07344e58ca30862116407f85dd09e24e44b80930b2e02546c275986a99470efc9b494fd07b20f8c2ea84f119462dec5be900b2ee62de43858f149947328c5db8bc32f262d9a651d4fd2a36477465189af1c121ad46ee820715cd33ce67985da97c754c44208fdf2e921b5c3ec8be3092e116422b96f1235a190c6bd97d097eb0baca9897492632148402e946d0cfe19f42ed81372f5e186c22b854f04fe4f1c6ca452185d60174a98852110822fd43438e070d123f7c65e4e078caa1944be08457002132f68b989a497eb54c470386892a62175434380408a430bac33d805d2a62148432886550d123e32290c67b05d61a2474542eb8b1254c402e883d1fbe200c3c984591b024d8470080ff08ae350417584f10bba1944b91801330b229d4a1790f71e6a29c496c852113150bae02e879308624d849c8805d1b061e4c2188d7d0e0236049b08cbd2c060bacc21933709d62da2401c05d10062fd420285a1279e3bcca368f8b1d152fd602e8803075e2fd47798f8b1e0a51b27ccc3671c293e2ea98805d1de6195432888030d123e2c7c6d1a708ae5f04343970e9f173a7402e4bf5aa6201741d788032e922fd474e946d10820c1c36e96f89d3b0ebc7824be3aa6219fc98c97af17c60224043813501025dfc13f854f2ec52fd6a98805d100616241d7974926321a245fa867b00923a2c36e911c9d1754c402e8cf32e1e381ebe0813708b2115c66a91ac97eb54c4503c6890bae03c4679803c90070ebc41e8d7d08164b3c7ef8c3927aa0c04c5b458980ba11542c48793073254c48208357149a346cbc181cb317e08a434382cb05a20f840c184af108251b23c9c83d10051626a98805d0732)) (q (ReplayFast.packedGroup 6 0x5f342e14f31936e3054809918915b139aea6994a118ae29e43828cb907ce29946254cb996a22d349ac8b4898af315c5e24c4b94f21c146258ac515ca2eac5a882ed034a621a625ca792f663c944c18d8530c22d124c8c8371322312c32b8d12989720dc4c891ef1b5241d47984991906e264432b90e72d7d26464c88c4b1e9e36a483a88370022118c97d8829104e4edc700865325da0b3c69987d72942548cbe691d7016e472c06781af265212bc256836107c616fc30e9023316a45324c8cda9106e264432b90e723e526464c88c4b1e9e36a483a88371f423dac2318e6b1052209c32987511f6a020c33f86e119713ed641b90751b523d3c4c88fa11ed6118c4148653104e1d447358c4b0cfa3ed465cccb920153dae0098f6a989720dcc598c4a9ed720dc00a879714ea1a2c4138ccd08b63dac18d893a932336a483a88370d121a1c97d8991008202144aa95df0bd6505a8f9c8250b024c6a8ebc5c32f9a469e3a3811499a7195c66951558bde617a7d0cda9106e35e423083990ca6209c7b3967e9cd70ebc41b84631cd60bec41484af02c23e82805d4a12c0e5504a70900b15c22b94808cae715b24afc56e500ba01645348088e211d2e51f2805d00b16cd4046709914d12c62564710500b97862eac5818fe38b2a399c74b87a09f6b19f43704f6ba1ee005453492d90f2e29d400e898b2a5a209c103837112d210c47f14f4f9b5241d441b937f30ce3cc600980150022617c53480412bbe269e2f789a69e1f11841cc83589cef13dc103837101ce4a346dd4cbd8da232f26d4c8370cb247ca6c0c6d527c932ae6558a1c8a9f017406f854f0cb211bc7878685026a11bca2d4cbd8efa4ec22a7c0df0a9e31b6329953093a72dbc4d2d0111765231ea7089a52a3e231c4ae89b1270643424d2cf3b135e3a3c46c88c725522c02463cdd3241a2b640ee8af68f33141c36445d3aaf606c22a7c05d266e017406f822b002e04dc62180110c361e3c296852518424c32115c46d26a50686342805c81bf01742a786850d02037c09a819528b5037e02e80df0da2068411583c990823222115c1a101be0f2402e86d10d021a14341854f0ba6194411587990022119c7da47998d0a1a0c65e45d38cce198c7b585830af2161c09b93990d924f3c98c821f061245548ff87c08343017406f86d1034209b642087d68343037c1e4805d0da21a0434286830a9e19140d0813706a2022c3c08663047209b42e986c91a1e51b22e9c5d3016a0cd43ee426d9cc23cc4ae841a18cf21a14341906b28ba26444c689a5127e26744c986213151037e06f805d0cf21a042a786450342194498581370022115c11c879307c653f4a709527292a47744d49559192a204ca248be1203e44cc5e6927716d1068602e80df0cf21a0434286830a9e198c7b5813727324f3c30e84311b5235f42058f4f1b29037e02e86790a9e037c35f91a7034254c432897a88343017406f8679234e04dc34086850a9e0d44331823907c6017433c91a70d7a1b54340854f0c8a09b420881a10862628c2ec80e101e2605cc5189d30f32628cc4488c710325cd44de91d70d87238c6d641a180ba19e48d38d3304b604dc85486bd0daa1a042a786450d8648cc28d85d901e25a043cc81a12266274e4e99734834331b4c4488c72e6a10f43f38e8703421bca3cccb4f203e5772361cc391e610d4623e93ce84db53f4a7093b481bf017433c86810d0a1a0c2a7864506a21b0c2c180412762199c09b85d3047202d43eb87dd07c602dc19a8165108e09b41b080df246608ac1d9851b0f32096c6998431314636045ec8b5b161a2f4c5778bc10e0643ca6c0cd81249e26f473b8fd92016407a73bcd81249e26f4bb089bb10f6622437595dd201653aa3ccc7991fb22f8480f900b130626f4a458bd916b62f4c5b88e7715dd522e6c0924ea0173a3c46c832d2e7a5d823cccc6d0f322ed45ec8bd316e260a45e047999b02493c4dd887b0de65d821a8c05d0d021a14341854f0f32022c2c38085026e4f3c1a8847c8f33402c68787990d91402e80593b10d92020ca36c2d11a65402eb7b82d52015516e04393ce9c9b1f847268812a8b30a7413f5449902637dc80f96a3226550be5ac843d164d4ed677f93b50fe94f563fb87152a3d4f3ec4c83e0a76b26bc4d48e8f192a493c5c28bd917a64e865e08dd316e14e465c58b1d1ebe2b0a99acb97161a2ca47af8acea5d756145df5133a2662dfa954cb7923a261ba906ca8524193bfe5ef8eff164d42f65b5875516d1407e80f8bc09dff2d6421e90bc8a9f01742a786d107921a143408eff026e310c728861b2632022c29292ea9dff49b499a4e51826e39446214e6180ca3bfa2a7c05d1cc2022c34186850d02021409b8c430c36153c954930da6324bae321827f02d23652954ce6100ba1a143418085026e186c2be8c430a9e1a04045808925524f0c6ca8f4f1a7611f4a15953086a31b241a887dca36b1d5499f4da9a9c253f4a9394951b521fcc4d49559192a4bac40a881709b25dec5f04e6180ba1a0498691b5026e39467288e608f330b6c3cc533f8fce4cfa9b5d717118d4da63aa87e70e064cfe37581a11d0d4cde9369530a66b1a0c342867920d626344c889a5007e269c0208993127e188432393350d914c3602e930b8cf2469a975cb5f16c62dac95d8b68a36b) (q (ReplayFast.packedGroup 6 0x1d1c08a960d17e2170c30e8fa1016e140276fcb131d87179c58b454b9646575495f8b20839b264400f882f106a194c2a5867b2db652840e68e93886a4c5c38a8ba915862e2c1698b1c839b07346114cb99bb2075c0754c2397122c6c59a8a91158237041f38f1311c1073641181cd157a179c55c41cd839a2c4c2f78b16955310d453282152cd61c54a69924707ce429c4d789b130c2238c736859528463a8c7ca8dc115a5152e329801f106a20bc4c894a10a9629e65aa8b5314d31c1465c454b803e20d43298435132220bc2a58d9b29a63e848508e932baa1c142198ac7171e4cc40738c4090472cc42f58ab48a97152c41189a7809202ea411d4d314f252822a5d4e1294232e4b7694d3248e26c44da8e6d10ca51f4988949e886b2b245918baf17222cf4169d7f7262108565628ae5171a2ce458f97f7254d0736bdb9246803f264410a801f0a96208c84381cd05a60d0c97f8c3f073a1f6409286570cb24bdc96c8011214a0054987941726ca004c79a801d18ee10d2411c2150d12244cc46854b13de1a7c412878b002229a4c2f8015235a269a34fc6530cae381a169c2d32d7d183e6cd89af136a2364432860f2c110b4e0e6854b13de085432b865905a6209c3c68e0685a7152c4f782150cf6085441189910cb211d40e682d31552421c3ed8a1b06c21bfc380869f0b7e170c30e80b7296a308c73ccb2b25562bd2611c24f00ff366c4d789b511b2219403f9608955349f42a5c01f042a110c3eb41cd8ca639e4412403b92821a7c37f401f955208546b18659039a4dfc00f8e85313e617c018c5e70c55007e10a8777104e10c46b1865926fe3af437389910cf6152c23885911fe653e4c3c944530ba4bdcc2f92d7002218ac87b8f3526a20de4871801f006200ec0ee9025120d152e10a8777104e4dfc4c88f9b05a60b342a5872d275a29d634f85be849f33d44d68af2842b264412780890116195c9bf8829104a308c3a885812bbe184430d861d275a29d42358f8d07a60f5c10a8d0b13de2a947614d0b8752342a10acedf0e8e0c3c15881cf038e07e46ac82151ed62f2210ad4e11972085472cce591df932e65aa8cb916a53dae5e28bc3176e3c763f18e989cb3375c6a78e5912c62ea41e28bac9dfb5ddc5c594bf171d396660a96049baf2dac58989fb15b129d612786572d7d25864b0916c849f26441278a750f2e209441397f30cb2005400880130c56505c4c5801d1cb2375c4f78d591e9e423272cc99125ae4c3c6878431210e11d49b292f71fe631dc1f3870514d24d4479e9183253129d612789910f3e3af40e68a7513de356475687db0dae0d8472c988d310a623c700801500264bdc87b8f3523720fdc4c5870b1d8139660e68a751d5a1b5c6ac89ef1fe63af412789912a463e6c0ea960d1ed61d4432c861d1dfa4b5c78e8a7094eb093c53a8e5910523c9632c8e069cb311cc7034a758f3e093c53a988d313e4554c484c41869233e4a184a759d7a093c4c88f9b1cb262ac36e8d9b0fb20d8479288290cb24b5c534862b25ee505c53a93650866310467c90e29e4b11d4411818d0c3613349904e599322093c7cd8e591e4a20a432c900a9e4b11d441198009cb326441278f9b0ea23af47b5900b0cb220a4092843129221f643a683610c3a39647928f9ea0174b64534985f282e29d49b290f7063639da7cdcc03104e196423a424f9322093c75e8edb0f0a61c4bae95232fe60b3404e86d70dba3dac7cd8d590fb658341b0861d0c620364a19870120162b945a88b39176e486c581500bad8a26bc471900b28453e6e4c8824f1db661c43c297f32eba0b347cd809c9f6b2d4455b8b49168a2b5c73b8b109f373af436e86d71ed616747cd85bf0c3a4eb431880d9286647fc156833906c23e7c4d789b511c62194a11900b158a3ed45d5500baeb6179c7c04f25935e26d47048f2510ca16ec5628fb596a22ce49888b1e9f373804a214f6ba1c22f2277ec8d91e4a39aeb798b388b3b1a7c08a424f810e26442ce8825104e5fcc23684711a1e421ca91824f13de1f6c6ac8ec306c2366c8ef80b72dfa53ec2df861d316a565cb36424f886211b423882cd1dfa421c4c894a129a6093c53cce6b18ae313453c8753158a3c2e3008b669dfb421c4c88e012942534c77e8e6b18ae313453c87050ea64fc465c8ac5163e2994bfc4efd80921b6c77e80bb04a60d847d09597039e31cc46d8d0111b239b46288905135e558c8688f3d293d1676785859c9e9f27ac42f4f0b9d8603243eb89ef20ca1b82761c7d72106170c7a791a68c1f0fdc195459d810e1d4416d92ed059e0b547b58f9b20ca1d1c4c888290ca6478c80580490b3a093cba183d907c2183c7618ded1e16103a761c2cf05b63b0c8f381150b89093e832804929c2021c74983a9049e071c0f780832e824eb4c1f4e938ca6534ca5089911b363e8467a8e93135e26c430e8e091cda558ca3e836328a24aac09080b71f69402e2ce855e9f3718ccbf0880913d6479c2e2455f9cd652844a5974307b20f843a3900b2a820f8c207860f0abe133cb9097349ed734cc7b54e93aa46534ca5095971f425b144d789b1136a238c7048e6d10ca558ca3e8da306c614042198e9329aa04247cd8ac09f6b59ec2e24f6b9c0216947b54fa1a29a2c0a7b5ce011322421c41486531cd64e6c0578f4f8fae) (ReplayFast.packedGroup 6 0x260c7048dba98af40445704c158fc657324dcc31306c60fdc54f8a5714122ebc5c8949d179a2ba43f18dbb12c632fc680917122fe3d2c81c832b0b5616a4312903a929701fc33f801f106a20bc4c88f6b009219f405d91911296040c6a64177aa3e05da285c5eb17210b964ac8cbf2032093e30e8eaa805301fc00f8835105e26440148a790d12626c41089b9310100a603f801f106a20bc4c8824f05ca244c3448aa902be142c1d98105005229c632b89b98a5a186c34397808a17007c417807f049e3dac4c8883505ca1a2453883f7182a1b843ee82f706c2142c5db989d15ca1c5421890f28a170c4c1fb882f106a264497789b90e2a142c7608ad88a1713dc28585e715c126e68ae951715c646641038431137129c63438a70982b264400f882f00fe1a24554815f12263dac41a8bc516462e44a4e8bbb160e0d8c2858ae90766041401486570a5a186c09b8a548053004400a802882bf06c40af93a895530224c3f450b862636ec0ee95a885cb3daca708fa107ee142c5e18b1f05ca2eda285d4e11ed63e8418582cf06c60c4c55483f70e8e538428583b30fba04542df85c30c3a02dc4bdc25d1359142ea7092ef02ee3b0456c92bf15cd0c2e1fb8b2317762f34172c36306261f8cb908e2b2291093e03f801f106a20bc4c88049049e142c4898689045a25ec60a82e516062b145d58b8d163e6274850830a85cb315c4fc8a47151e18345c48b1b17522bfc604871507ee26bc1728cb898af244c7bd856d2dca2ae45af8af7034a039c1898c4108624664c41985e94e3244c8c8897314e204dc6694c4bb0fe3aca60ac91315922c8c5d78b91160e06941b680e70626310421891993106004400a801c92f7342c1d493ad281e16742df450b8a16157e5628f0b1755142e00f882f106a53844c882cf0a1615b47d083f70626157c4bd8aa9971227a65b18bad2bb643424bdc31307ee256c4f48a3714fe2ae45af8b6916ca069407387e30ea631048a48d311df626dc21d80bd0b1e42ea4adc3f70b2a5ccc415c7e30ea626da2afca9f14ae28245648b9116d62eec5e687e329fe5c846db914909ae26bc05e8dd9126221b40eb88588a17007c41a824f0752581c2858b8916c62ea45d68f4d1926258a285c50b0a972ae42f58b5e8a170ea4417883529c2142c95f97328a172e3c6c2898119262e2a167cb1b1626152c58b424f80fe0b3c127430b834a039c189843118810b3e00f8835105e0b3c9f5806706161a2448986872322142c4ad8e0685ef2c6c5898af1163a2b4c2ca8715212e4af2167c9130cae3c92127c01f106a20bc4c88e01049e2b145c685ef16cd093ea709607059e1d4c72c824f30790b3e5638b8f0bde2da2127d4e12c0e20847cb97350fc61d4c2af8dd704b636140e6d59f0dd901fe0e68c491322368403f81cd024a1f741d9801f106a26444178f6b23be53ec4bd83f7049e2cc459c8b3d161e2cb456a84f705da081c4dc8431105a1d448c6424f80fe073409287dd0766007c4c88835105e3dac8ef94fb12f6315c80e83f730c23b0c7f285e715b901fe0e68c49003e20bc03f94a0842b59a49d68a0e80ff2644b6d807f2dd903ae2f78b6280ff01240e68125003e20d44c8807f042a093c41680eb0cf64de2075c1cd1322007c092804900fe0854127882d01d620d4417867b00920494a918fa107ee4284167808b0b02184498d861d275a005c6cc81f1045a26c44da82531cda219416f8db1293d0b3e09292ed0f2e5ff416794f504a65ef42e0424fa8c2093c33d97fe849f518423a8d0f059a094c0f89669275a54ea10ac0eb039a04944c88ea081d7007c41a8049132202ec33d8435042a2994b0a875329a60f9c625407f803e20d421a8049039a26447498aa901d620b43a88d6d00fe4de4343961d049e2cc459c8c151659093e6cd87e507ce33d44da88652c12428471e914880ff264400f8835039a01246b6882d024a0bdc1b0882b105a264403f9247049e4d9430e878d2c86367203fd2ed009201fc30780b7039e170c129961d059e00526b6c82d024a0ea417b808726f2503c344822c85ef20b409282f7105746642c08e0126350bde91e92ed2fbd03ae7498435024a10c44158d9b05ee063430a861d049e26bc4d889b511b2238c432960929b20fdc8508f3d065632149c8984f15662af450f8ab503ae5f8c3f280ea85ef366ca30843108ea343c17b82cd06c2094c0e7860f248e2cc45878ab515e6039c0d28c40905704941d482f7010e0634a0796692d6a08b217bd46108ea343c97941cd803e20d441789910ca6195c32c881d039a52d44158da085bb5b5c5a4426f84de0bdc16e482b905625ee7b58bab175e2c6c59a8a9115fe429c1b183b3254a1f745d4871518124aac4d780b71d1e38642e1482b9dfa19ecae58a1b1dbe3dac6cd87e507ce35b4415945112f6048457d936d06c645249138e3c90571c0441587150d123ee4343893f275a48724bdca1b28a204849b685e70d121a1c913897b1f1b03242e14d6d9ada2e4277ecf6b2a463e841fb8edf1dfa0d8c7c692a52c2a57cc4d788e32846179cbad4f8da9c23e345988b3916764afc5964f6ba44203541d5962d1ed53e3618d83e70fca041c2d794e10e8e3dac7d0924728a20d8c8a489af0146050c47180c31b7e3e8c4424f6b87562fc408a87dc9dfb315c1d992a50fba))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a60d1848892f72c840668b048deb2c4c0668af68d3f1a141da80cf0d06470a305c01f0d0a03041b080291322217c2df85c329c2187405b860b1ed60ecc06486f512f657dc34f899292f75d54413893f2e5e25ca34fc6572bee62044b980cd1329182e2df860b275a007c4c8869f0daa1bd43eb469f876a103411c869e92ab3b649d8494b8a3e103414f83de8183007c48b80c1003e09bc3ed87dd105e469a060c01f0cf2007c13780c0927b20b40c68683264124ee3c798028dfb1a0c283426f906a3fe2060c991003e03044b2826f0052217c2df94e10c3a085421acbd7086a2d5210ac9d31b423e7c61189b1136a39b4432821505da373458992a7165909be00f89170dfa09ba34fc6590d3d1bf63ed85bf0deb2084ba145cd8efa300a060c029003e2644060896514a2196402597e684df030400f8dbd12ca1f7442f85bf0c3a18c4137920f14421a0c342906b039e00744c98f1d127d09be2e180b70b7e187442f899129c200a400f86af28865ebc218826f061e2f5a137c26f16b22ecc5768bd1177e2b3458593d12902399a137c26f05ee299416780cd86260fdc4bd40c18052007c35789911ed636f44b287dd10be16fc2e194e10096187405b80cd1bce20b43a892eb01820c3e1858b5481830304137cfed020b2d4c57a8ad70fc6452a060d11d1d1e03044c08cbf135a56c2066c15f020900a600f8681003e19e401480cd128209bc158d2270c6258e2142c6832c3909be4a0801f0d0a0d0c34192272c3a18c432b86592466020c75940cd87260e741cf826f003e1a140fc885f0b7e170ca218631154a02bc06686570cb200442389628819b00644c8932129b6022c6018285061e1d1c066426f87260e7c235885f0b7e510cba197ae8053007c33c801f005209bc15896fd1b7a1f7484191a68563007c014826f05610f5623893ca8563007c3ee85c307aa0ac432b86591ece4f7ca214029803e245c014417782ee4c6a060c3eb0f421e8ca6e95171cce030457043d5803e1f7452885c30562510ca298685317d0ac605786bf06b509be235868506b250148d993ce8053007c4c88ff31ed636f44b287dd105e53843a381150b7e170c30e80b7005209bc5ac8aed177e2d0490d8b0a84df368410a821b29d90976a748afa84370ddc1584215abfe2b820bbd7910d0a5e6a014c01f08d65d0c35d882c803f007c32985d50052312423584cb2d8501fe5188ad6803f007c41794b500fe19ec014807f0d12007c4178177106a264410d825d06c20e741c981f9084e085432b8659143658e430e93ad0c621a1c913826f0b86004405b80af22761c0473c82b1059f2bfc558860115ed0ac695589ad166e5d1c56a421580520e4c344839d03f2086c10a86872c39085610a8991003e20bc0148177084e20d42e18aa50c361bec37a86fd105a0ac4238830e84bb01fc014801f105e05dc41a825d0fb909be00e893d127e25544b9893b133a0e0c518425d8dc20974092421b803e20bc0148177106a0e7c3ee86e1024a195c32c8821103a286cb549639043609bc9d64177868611ac48986892332312a03fc029003e20bc4c8807f02ee19fc16783930cfa62fc067833d067607d4351832108550b3e014807f003e20bc0bb9523059e20d44c88a791f420fdc1a1894b06c20e741ea96fd0b82187484c89b1136a39b443285cd247d252e1fb8f050fba5f341ea83790e130ddc55745cdadd61c142e68bab16ce16544a545cd87ee30543a98ae11e622b721eac5bf0b86187405b9099316a26bc18a8e092cf905de014801f105e26442358177026e5ebc68c86572e8653041ea42cf8052007c1cf87dd2f9a170c0648177024a195c32c88212d5219f479f808282ef11ac3d6407f9322007c41a8a79005220bca70874700fe3dac1cf87dd1f421b8408a85bf0c3a26b44d789b11c1239b412e812527fa4ae43a881fd0d661c2203fc991003e20d453c8029105e01fc7d08177073a097416793fd08d638049bc810106b10b3e00f8029132220bc41a8a7900fe3e840bb839d2e32097632b865910424c14b54417787ee53840bb825d1b6e301c5638ae70f960de4760425d935e26c484b8e6d15d22b8456c8ae51b0a2b9a03fc0290726380403f81cb007e133412e821b098e0c8416794532c4e1842167c6570cb2005212ec22905b2463c9088f67105901fe1c98c770b9a0d5a014c01f106a20bc4c8807f00522d645d982cf04ba194c2ea84f117ae2f245e8875316de187c2ca8e331c12260c3d0916d29c24a9457642cf92261a245548a7125ed097600f882f296a00a603f80290ca6175c00f882f106a0d5416789910c3e5d247b591d90c3a5e0c12e430b96462f344f48b0684bb175418585c3016e0972167c9130d1229c4987425da9c209745a88b55169a2d145a985950fc61d4c73f425d859e09745e18b1f160627a63f1895b87ee140212ec95b13d20fdc4d6831306c609724f4caff1602479457b8b05078a26046c2495b96362c4c5788b210b2a0fdc415430b89865872167c30b160d00a6014867b059e430a4a5cbc51d462b92167c01f106a00a44a58fa1132229e441782cf254a5bac65c89e91712256c5af49e993d2315c4ad8b6898af4afc4dcc5eb15710b3e00f88350052252c7d082cf132229e44dc8c5719736254382953498af315c1768c15175a2e3c5b48dcd09ee) (ReplayFast.packedGroup 6 0x12a425793c727de0abc0b0842c97cb2cbcb2e8b829553007c6364a799d2e3732538c3932809195e36a8656861f0c3c59a4a21975a2ea457f8e6715c127aebba8b7e884b20242128804932739ec5bb49918992186a4bdd2332c7125ce5378ccb14d5255617e8e3492772eec5d48ac315c6545c4e78b4e92272cd455a8db1165504460888b0090971ac45e4481daa522f94584481bacb24d54558479997a22f5c7c48bc88f1b5bf48414757845a09423a6c1f104a113262be84c9264104e60328527010204e2360ce8f2031194e3f186eb184a54721dbc70525550a063f18d33246604dc12d851b07b61bc41f18971136236da10acaad18c244f20c5d257218a4e72088cb1d2a664e42060ce1f1015026634186850105007e36083b70316007c04c81110eee194c33d80c11e02206c1408509042a064464742818eee30442968635275a4ddc7ab85770501085608886530eee3c040c591ad10360b34b0e874d0c6a18c47ab8214876f062c00f80990222194c3bb93eb0eae4ff4033872d103a03643e082a7054a0c0c41683b728a91d5e3448a708d83194c0c586c11892030237ecd4f17111b06088865327d61bf4360818b003e1d5c3c596b9261e0054b374757803e044432993eb1d6e1bf631987372e7d1b0600f94e50ca60444489878d010e007cbf98f0108c6212c319948f248219ecb0e458590663faa280d677079d0a0637f829d0f810446329818b003e04445b68bcf17622f1c3608bdb0fc614041408bd50b2a1d4c3828d85130221ec7c4851b0c22187473f45018182194c0c58c490182172400f81110d82062c5e786530b5e24ec04c86fd0c3a4eb431887570f322ef40828585164a2d5c5ed87e314b62834584977d1b3226bca948e8f11b20c4c280832b215e3e0c0538c2c8dfb062cba446c18ca6062c00f86332e925392088c653031603040888c4886ab165495941118222030436086330c624eb4329818b081e341437e845b103a5cb47808f1107b20d543cb82712a964dca37ec0c102221b043188633275a194c0c5801f127602643ab87990b0b489c5f8861e82230304329818b0222312217cc3011eb9044637e801f0d8218cc06093ad0ca6062c22d8407103a3c041aa8f630baa175cb618585098646b417c85c30226044237ec0c10ca6062c624801f0d8218cc0608631275a1874329818b127602643ab895517ca1e64bb68ceb0df91e66872867f0f3219f42ed46fd8fc63aac37e8b4e92ab1b0431995b68eaf11ac3ab493b803e212c1aa95d91051219e18181ef04b1207622d883910511e6609b8e5129b6186c2ba87c1053a0a9c6ca475786864ff485487850f0604d475946fd8fee1fcc6cc92892a3d1b060c586532e92030234fc0d5068119661818259055a1f02329c01f26451096771842483171a0433c818a8457567c3d0418b8182194c0c5877d0dfa0304329822b03161df432c86312fe620e434f81778ca6022c282893b285605da32cc18b045603043be8f010ca618444a0874c8457062c060877d0ca608ac61986588d772efc58590fd15d90a1609993208317062c06082850ca61e3c34fc5d50a060bde03e85d6850b062c060865325ea194c37e801f27f61a7c31986ba831703040c58653050a1e3c728926c850b194c115801f18663adc9d886330509062e060865303160bdc319801f0182194c34f8f012fe6212c2328659a5ea4fea17bc6c10ba9062e06086530c2218544a082f70cb21b040c591968cb3194c32c42f78ca61854308801f0456310c09a97910bb60bdc009878f1d6d11d6341882d08ea24ec16b87988dfb022449e46f58d061a1404046bb8c22022c0438ebf1b391a7e3c89353104a118c42546598e9a20b232bc7910c17087437e86c8861f2c6c4338b4c8617135c61842f78d0a1aecbcd882d0aa251fa158c3ff21e90a16621868528f5086e0d58e82842b03643e04105979e2ef43858bda8183007ca72403f9dda284a014d46b0b7d007e00f80290ca6175c2ea85050a0600fc340807da6ea14cc9908065262900fe00f86530baa140c2828685007e39447ce4029803e1a04014403f8d02007a014c01f0cf200a401f8941056100fe00f8ec50052007c14280c10052033400f86851282195caa3807d246600fa066c7d5022a27ac3a3403f8fae2074341803f0d9101f631892268053007c762807d0182007c4c8885f0b7e170ca70861d016e00a47b583b301921a143419381133a264c10d8972805316fc31885c314a201f4014801f1322033449d810528862a9400c9320820b033c34286831bd103362df861d10be01f40608029003e264432b8659019a1b541d487d72886207400c80110a0e087436440cd886a538410a407d803e01f441a937f0da21df4c46895480fb007c34280c106c200a44c8885f0b7e170ca70861d016e01f47b583b3019203345eb8b5917662c9c5b78aed177e2c2cb0b85951d460c4c82a8980819b03345aa8105169d033618582f7019a1a0c4b9407d8c1616fc9d682870b8602dc30e899110be538406083610052007c34f83a928862a94bd7861b0862146ca5a830f00fa2d245888b4f16a62adc57a82e5301901f637a897b0eae01f458d80cd15fd1d5e58e80cd160101f62ca87e31cfe1d5c1df8eab05ca01f474c89b1120a009c26b8971252a1bc412d81b704ce365446283e310ea)) (q (ReplayFast.packedGroup 6 0x3c9657b8b4516263c7621e8dac9df753ac381981d2e9a36b45a94e5397b22ed45e08b71179616545e9965b0e061e844c18e8f1c121a3c28786b08e6f019c417883d09e23c1c7c6885f0e6e0c445ec8bb517822dc45e58bd30b2a596c35887031ca51cde34487368623580c1888efb1e033c04785c7e7173d3c0640a8eb79d6e2d2a77dc9bd137e382473686b1178a2eac5b38bc30b2a1c0c3d04eb7887a2c6239bc4cb1f39010636a8ce70faa01042df8efb0651010636a8ce70faa1b6c42987371d6e010477dce271002592a020cce7105e20f436d87d50daa214c07d80fd008217542e080d71df6431477ed64b00d13bee2ad84e1022a34d4c5f8665250e022c6c740419e0e130c2cf80410c76156c04592871a6a11ea75bc6db0daa214c39b8eb71ddb170431d92269dcb0de48274ed9966a18045964eb781f6526c0154eb3a052416a72cd0830c66449a673c7d70fb627bc36d86d507522f961ce898d86521cdc429d01b0bad1cde26b87338112064c2cf85d489af3d6407f85c1003218ec27443298b86510c0578019046b175cb5285d882470d0c1918cf72afa0c4c5e08bdf11b208d4091836307ee0cac0ee926b15dd048e5ad812317b205564208fde82472f7c4298bc11d1e1c5480c8bdf17821c54189823510a6382446c8e8f1556285430e812309ae2f2c71087330d1e2f946e184cf176a16547c685c3016e0cb41ff8f290f56260465f87f3292e1a1c344898c824718745ef8bc10e2a08d47048e8f06ca2bbc4b28bcb19ce1ccc3478be51b86075c194832709a22aac5318a150ff62ed44d889b30b2a39b43d087ab0eb60bbc79488c9109a21e4091819b02a908d64298bc111b23a3c1d983b1073e2bbc5ad8b2903ba38bc1f183f717be08d44038ed710122f647138e670e6e2f4a11ac8d917820ecc57783b116b607741cf8b291c5e0fdc5ef8361116e3a3c41d8bd91cce0bb45e9823b040e08d226bc853178223647478aab14c628546de89650fb62f64577804b03ba46847418bdf107a2d6c8fb84cf09ae3acc05b91b7065e0ccc8d88e589d67047c08d85c702c643b2750c71724b9214e4298b849d2f233c5d34e9383ea01a2741c1dd0e2a376227ac4f309ea2ffa73ec4b509f939eea348bb49cf32084a204e59863221341fa886c80c30fdc0304e51a3fe4f6a71ec6d50fb138d65c29553314538ce80f96668ccf064c330c661003a199a715c8071c0f157431f47f981aa170c3fc8559244100be00e802e9c03168c5c34de9a6122e926a0cd41172d375e1c0831925850ac64ac92e1197e3aac6db8543056136c60e786929b53035c1d593ab023d31a61b5820718d2384a6d0c41b107a201a6cfc0f12815233e4678d9592ca0172467c39d075e2e9c1d483b301be233a6b6cb850b7e5f343ee4d4d96522d0c58685c907ca10cc699cb0d266a2b3c47189071e7934c67738d652d8d341602e8b3299730fdc21e91011a9245644da4c8f803a2cca636c379087a490c62bc8e31a9130b62df89412c7105ce59f92ab161105c60b9817106912aa600e805a927b17fc5b5482da27a207e13386f08cdf2e143378bc0886b10d45c047ebafda0d1a3c8c36d15951e3e4c087aa8caf11ac414447595ae0e2455b422b8e3644fa0bbc791104904e62cb82ef11a624d203ec9af1c1238ca00fc1ab1b3d007600f8c2d00ba1a04616801f00ba19e400f8c2d00ba2aa403e87eb191e04e465c801d003e30b402e8aa900fa04e43be94e10ea236a42a7822b003e30b402e8aa900fa1fac09c877d003a53843a88da90a9e548c0bb8c6d08ea048426444d98daa37b223ad88909b211d2315d5ad2da108ae30e96950c2a197c090851b08ea08acc4484d9a9c2195ca7084d928a2315c5e8417797062dfc4f58e7e8273022400f893d00b901f600f8c2d0a9e017403e8aa90c5604e441b881f0fd605dc9fd4139985a007c2a7805d00fa2aa4689801500260044990931b002204e4299462b985a007c02e807d155220a441688350ea21e3c315401d803e30b402e8aa9105e30844148787003a323c3f5c01f2a6108ae5be8b2f16fe2de44f587eb0456485200ec01f185a01745548c210f0e1d444178d131cfa01f40088679003933d6bdb88b892c325847094cd3826a4c8239ec73d0f8105de044850502ee14949bb4ccb96a22d9c8b68ae499873e045d54939868624e2647c191031a26446474cb9a80650846478ee526be50ea636cb3516762cf459b9829165918a66618629240d2f963ae8be498c3081c1204c5796de60a45df4c4b8efa20e44124c33818e4652612c6851439308e0f986ac980b04bc6684be5841a1aca4c5cc231675231e6128b528c57004400e44d9b03a45ca21acb6d09b22ef217bcb77180a2ea200ed8590c560054009985f1e6a262cc14801c80fb007c616805d0d0230b4554807d003e01742a7868301160bda03ec01f185a0174340808b003e30b402e8aa90a9e1a0c03e84352641195e5eb9451164511d66198b34886b021ca7a808b0f224d4c33c88251842300c23884630d0a195c23a804b0faa584c50e843517ca5bd446394828993186c26485d4985b007c61684fe98930f9ca084c3397662c6c5d68b4d17521c2ca284c31966a2c6c2198b4c985b007c6e44c25968a374c5a74c23965a374c59b4be986de2fa260ac1c703f53046176957482c3) (ReplayFast.packedGroup 6 0x16f431f4fa1803a2c645a58ba1173e1ddc8be4f9f951600745554f9b8c8e3e565948f75803a2c627b7c5c10b861394320407b80f6353a737cda91ed62fc491085590c8137062ac85c082ff3764ae14099813237040bf8bb49b8302646e08ec51edd37066de83ab01322b3c00e8abe99c72d6c4cec01d1695136e00e8f00813336f41d483930fda203403b873f0cf21b4463c84db01322e643688c790cf21cfc6de839307521fb4406807709b602641d58995957e24fe3008b60850317ac56340998fc21a143418281013226ec65f87f707c626548358eab127d265692683ba85031a0c342899519c6033c926979e81331a0434287e10fda0264218843d1e2a5d345a7899d2f5e5d0c14040998d06205c40a86450ea2587404c80cf249a5e7c07444db9b7a0e4c1d583610e7e19e43688c7909b639bc6e08f749cdf1cfc33c86d118f21a047cf4dc1901a277c3f089a9136a32fc64a88651a2e5eac6e08abd14062aca6e0c80d13be1f843f690e32fd6280c58844db97525f9459a8ac1135e136c4718db9969a2c6c5608dc11669026634286f5013202149d8473fa4c61cfa67aca1d015e32aa39fc6d1193e1cfa671d45d01d22504919473f8da23ab430e873f19c633d2262c4c523a60204ac0955699eb33d46de83ab1b7217042df8685019e1a0c34091d32b025bf26dccb871b1b17ac55f4ce38c3a338c39f4cf58da236e4671c6830b82033c3428f9c933b1a14341899c8e7f187439f807710764f3239fc61d003a20d439f8de882ff00745cc416fa2de01de7ca80770da2355c8848abe80ef3e543688c790cf254c46ab854f1f361a0403b89af2aca3e7c7d0407799c605bc9b3807716b62ca467a8ace80ef05bc47185c921623da44ef8a6507ce22e47378ffb1b1a26a418d9017143e299c64a88ef265a05fc674807682df2d1c55d8b8502de3fec5974f9b8da231e42a78f950cf2355cb4a8fd71f4618847cd8b47170a24141f38cbf0d0247727d1cf950da2355c6714fa18bee2e0a7cdc6212e122aea7cac6d11aae3e5a26dcb1b06362d341b68f95265a5b2c4d7857311c603947a384da9f2f06fc5bb4f959d563e3e3408bac9f03153c5cc4f5d87be0f640c6915e844f089c36449df93be5de4b204f259f522c9a78ecf8f17bd3c065cd8ba50e162e7a520ca41170d38067008b749df72e1c5b08ee98bde2afa772d7791f750c2604583089cdf2c6c5888b29164e2acc7fd8b0e9b731f741d596ec81d703ac5c44cf990a6167c0448f5899af0e7c829904101ee2fdc2c18edd318130ae1898db893a34aacb3691488d8b42a498183da8d87356c21e830d8d8626f2126c7e11b36274432285d701c230acb63861d0b8242e405b86c5049a32dc1864c2b935e3ba44da49d18fc2274405b85c10c3a34c2015c02b13bb17042e1855909d200642618fb701fe064c2ea402b93ba19142ea85d7015e510c01584c300ca13a24eec7dd075e0d8407c8efb13ba2f7c5d98acd164e2c2c5ac81a5087a33e424449dd99ae23644d788d5192a03e43ee8361075e3bec7b887dd075e08bc16787e11cde3b943f0853d1ab63c846cc89dd14e62acc58d871f0c4e30aca234cd78fba0ebc7808ab7169a1f741d78cd69e0303e43ee8361016e0b3c67c8f0106593bee05b89071206236464a8be51df62c2c57a932715e13bee77d8f0186263df277dc0b7120e23641968cf91dcb2adc76ccb450c022d3267cc3f713a52f965ad8b0d165249545ef49d19b36540c4e8890709ae23645788b11209e2c3a4e8d5031dce26f446c830d2c36582a186cd9b2c120cb41fb83ed165503e6c298ce7105e20f402087dd2522327c1b0839d01f22f94186863b0c66200434086830d0a489c2e180b72cbe58f42eb85050c8a19942418d9b1ee254944e8924f137a236467c8ab1156e413c55a4cf99db261143008aff1dca2d324e8cfc10d8b2c6426bc903192a241c4718ee715322742186cbe500824a44673882f0fba0e7407c8049193e20f4c2985bf0b82250472c8cf909ae130c28284e900ca019c01592930cca021c18686c504a5394e6cd924f137a270c47188650492441c1a384471655135e2ec85d50326135a67cd22700ca019c015801703f52f9633c80f980821f741ce8361193e4a44673883d105e614c5f28e5309c6214c07c85c106bb1ccc7ac40f9a0e20384400867f0cf63e7407c835d04720d421aed52506ba2d6c5da8acf161a2ca45a181a51b4633e46df435dac060d744de89c31dd3238c432824c9ca7010467385bf1c4e1ff48a74db987ca36e46d14be580824a4464f8be50fb91cde9e183da8ab72cf468f8b388493092458d424d9b3609321aecee92c822052126cf3513a209265788ab316224244587404199ce20f441798530db61f5436a804128c6093407b905317ee214c2c18a5110be43743328e371dba09241ae424d907a20bc39b8e270b7e1704267885301a6032407080690ab6138408a8f9d0d1209345ec8bb517822dc45e58bd30b2a596c381922c849b09347298f30849b580c47288e318a226f4b8686450baa13c435896d50499394eb018f251e6a3bec4bf8c951e011cde417883d0e6e17642ea80e101e21914c5e8e532c065c344de89bf11c639b47928f311e6a3bee77d8b4f16023c7458e4f3595fe2d3478e8b1a9e635c445aa8b071b5a2c8a77dcefb1b9d))) (q (q (ReplayFast.packedGroup 6 0x38846ae8c3685b730dc56f42ad99e23c6a13dc2ad0d0209ea156c27904720f6423382db20e211e419f833b01161a242ec81f7055a1a1c26a80670a623ee223cc23904f20f64233907108da02c434385d70d12474a13dc27b06720cec71483d907be063485c801084f740641c9919d1c5209ec19f86870102597c05883db233211e400851998112466423e519d87b20f7c8a7818d20e200448ccc65b0bad42e60588159027619442c89372a033272c20283a51c520cec1ec90b907be115422b801101620564838813b0bb21a0480c5197904a209c76d8195002146461ca8d1aa31b103c19a9012a2cb119c8b2517fa78620ec31d91faa2e70ec43ee4d6d8c3a35b45d3516f8112022c23d515d96d62dbc5b2850d16cd45662a78b992276153c831513fa27e2dd28aac9431731453e1ef83d9031a11f28a6c3b312c945067718806a27f41bc5cc513b8a9e2dd2893c63500b944769e383daa1ef01745ce4f9986263e62621d24118860202879cbcb16b62ca45778967168543b61c99211010e06441149084a1cf55ec0d743c18d9a08bc3cf90e716360e4c1e050e7845e38241a1867b2ae5439613d83dea1c71dbc224881488c711942318010a1c32b3c3aa8ac6855b0ab40fb50d18daa0e843ee50c38d2e27f285cc45907b1427622c80109fdf1d545ea4fd38da60c1c1284efd87423eb49f78efc9f6701244334fa3825618627c0c7810efe0042524d4e114913d7633f97831f653d6e3f48b971e2300745c34d0b97b639345ee4ce1803a2e8266fc01d174531f614e809a94eb0e4482047959532405a3a5c1d7001246dc195814f1fdd1bde32e865b00211a869d696348c5700d401b927914550b1e40982c7102d176e36a800487770eb467043118db64672122cae7073a2c82119c4730021062e5a5823315bd020e1d28ca080cb1044032801700320c4404180cf238a019c06dc4e90b850216045847c81070c4406d85db01d20194417883d010a10440c5974b015e08e47e9808308fa120c2eb40838822021403280e901060c440c580af002e5d2c1dd86af072631dc2c88339048a327a188c3110c56021477b462b862203a403280170cf60eec0599470877710441ef978900c618aa041c0e9010619e45ce4083810601940748017010a10441dd818b2e96032c1ef862b2f1218fe3408b9c8c57019c151863f1a69062e0748065002e10448e2806700c618fc0c543bb81b6019407485db105e20f420880cf077603e476e96ef1c5211f41ef808b016648da041c0e901062e1a0e2c3930675020e04181c50623019420880cf077607d471385c0838b03a419b40838bb620bc0748065107620f4042841114ea036c2188083174d03a60328019002e176c417883d01be3f44621923301d23d6c84440db80ca005c2088cdf01623c448e24083866e006400b80cf07760cec8e283a90726019c156829f12963d74098847d011614c437f98a1173e2e8495d89c310ca2b7c4c393d1158501962ed883b010a10440418d35038a0c44032833b01b65d2c77186f707bd0cde5cc85df16e9019618881c5010634d420883a9066e5b4403280630f290cde15681c703ed0c4618880831a6a1d143978411038a0214ba5867f2f110c460418d350d4245d20e2c0831a6a07140f3ccd101ae45d435585c6838b071404185db1a6a20ec18881e70e950c46af08c12838b020c69a806700c60a8c3a290b1244e217a041c5db107620bc41e808508221ff47e891c7038a389c31e8d0b04ea0a7c13883391f4602041c987d501061ab42418a7509961a0c2ea97d72e6e5cd4995831117b22e5c5b88703257d0c46188971d09ee0cda0e2c62b038a0a7c0408c7d0cfa3e0263ec08101b619f48e245db8822202463e85db003a3f4631980de98fb104440388090aba31f400b8f811ea601a484e80b1273d3e0603181672389176e20888071012157463e91c70546389c034862b02ce07148e2408588220eac86a83390676153c06880c721620a7c0348085100e1574404408588220eac86a8f8108220eac19d80d121aa153c06390b10672071414f882f0bb63f42041c13b047211f41ed4081810a020c04080108bb70eac19d80c701a243542a790b9010a020433285daa1733ecc34380f502765e22858c41121613f467e88b7494eb20f453a8b4aa1634f2490b4a75907a42c43198a751a6942c62a78b4a98fb1044403880918fa33443a2815d2b5a07b4bc450a79796429600e8b9ca11b20dc97d92fd1d9f47d4767506b8842201a78fcf1f16f1419638983fd1e590cbe3888ea685370cbc195814f05364502827c373040e4b322b7cd2d0eda15bc35b503b88aa0d7a81cc7cd1c262044ae04f9d9966002a72dc37b1a9131b640a8e5b137900c627b938e802b0c4c6364013887a0d8c18980608023617c00a801300223e7401894169d9f00747674d539aa61f6a814c11f1ab101de03b9025875236f2811c3a92bca545280ec3b313de354e6a987dca037214c2e150198b06187a809cdc10b8540465c2862117bd00f607886850079402ea2f926c9fdb2dc42d784fb01be2d82703cee31c0d3f961d2908519663b4e1118cf482df36f41c9816e823f0eac6d480d51cde046c08f883d1da5174e1d58e372082061c2e94fb7a86a50527d4c09917491e56207851f0f2a0f7c11c86f7287d3e8e2ac833f2b5a) (ReplayFast.packedGroup 6 0x3e4a9b94b28e8b1d143e58c6b17722b9c0ee869306ee41a2635c7450f961f9c5778bd917820ddc38181dd20d21a3a53cc4e519a24f123cbcb530fce2d6a3a2cb050fce2c3220ac3b31c7900c68f98f0b082a20bc018860d05b62e845cf87450daa1f5a0bbc8291a2605dc23780108e8b62cc56f8b4b00ca2bf45b086570cf22e6a32bc2ed0e0629e473344159f262e92018c031173d04ee176820706c61f2c20a40318cae47cc0328afd1e160b6c417813b163262cc5a5836317422e743e5860d1eb62c645ce882f05b627bc67380308caf45648f9441583ba31ac11d87511166209c60c8431186d0b569e08e270e8a47f2018ca41170e46b45b08431006104ee2358657104e161c9bc879727360b5473983e1082a02cc09d4f0b9e162e9a7adc75316c22b7cbdc916c9b6b1d646da4f3f8d5e2bd45688b0d1fce10f46364cb986ee32e2741cc091d0626ba77dc3af12c93ba64348b58981f303c56747099dd22adc3848ab09dd33ba41be837915ad3ba657a838315a115b62b690a115e13b9632d934c9c0f2a045bb4c6f97522eb43818bae884b10947038c6e9daf20dc6414ebd8c022afa759ca811f2d32de7f68b5c861f2c6c57f831313c61c6465b830e9c5b4a4416d839d0092095ca0782cd1e7e4d7c04049e38ada5fb457a49a78db64a444d3498d80ba2dd241dc0f90cf2017436d9291131a20ec5ba498d81f219e402e8b98907703e402e906e8f9f60b45a14491877e421c5ce42db93c60b6c41d8d09131a20ec16d87cf1fe6124475e98230da261545ba8e2d065137e60058ad4931b124475e898c8f9f37e416d8ebd10763fcc7748b8685b7278c16d87ce93c7124475e904d16e91f3e3e789e310764f724f1c4911d7a2dd23e7c4911d7a1f3c4c6ceb316e91f3e75e98230da22e742488ebd16ea3af458c98231d7a1b7456f8ebd16c2608c3689855131a366c3e78ab11cee2bea3e7d8230da261544c68ed71b36278c75e81dd06ca2afc10380431cee08fc5988f5b11761f3a76bc49130461b44c2a8b6516f22b0c4c685ef17151246248942d0b5e3af489f4e1f86b20d5c7b38017045131be4038e1f2011124663784911c2b16bca984df99d7a2d82637cebd16c220ec6378d591d7a37e2637cc6f1d7a20ec2fd8ffc9c03179c5cc4c6f9d7a608c36886dd30aa2e6c56f8b19173a2e9c5a58afd0626081c76b49e39d7a608c36886dd30aa20ec3e689e31c0212445d38adf17362d845ce8c6f1632081c70a942d1ab22d2c57e8ed786d645fc8834e159d7a278c89f4df98bf62afa637d8230da23af44f198550dba380441d8ff318de2bf41c992b1283a071c6554c6f9d7a20ec7f98abf30462d84c2a8b9b0dba2b7c3e6837d03ba37e46378c9b1c2937e675e8b7513c741344f18df910766154c1186d11fe634241948eb31c5b3b5c70f92269bf320ec4f18ff31d7a3bea4f1d04d13c60b6e41d8d5905b5278e41d98230da2615436e8eb3209a3af433789e327ba26324f1cb4917162d7c58b8add171a2cc44b3917f27ba2bea337c7cd16c22b7c55f8b191cee2e7223cd55317090b6e75e98551736608c3688ebd173a20ecc2a98230dba1b44896849108f21fb44f18df905b628cc53d8ad71622081c1b28ee5165605f475996ce85b7278c6fc8ebd1632608c36e931d0da244b424898550fda0b6c57790f312ce3acc337973a85b70c4c75e98230dba10f416d4df99d7a2bf24f1cebd15fa23844ac883b30aa608c36e86d1225a124423c8df923ea278c5698d9b03ba3acc6378b149bf32394628886311c2256456b8b11040e36ec0ee83651bf208fa4f1c8e11a02256441d985530461b74368912d092211e498e91f515a6278c7168e20a3eb3af4c1186dd15be45fe4728c5110c623844ac82071b760774a3b8df98a221a4a23ccb6515ee2b645a28b1316ce2dc418981dd06ca081c21e910708f223843808d011bf2201a896cebd16c23af4c2a8b9b2a623accc1186d10dba44b45988afb16922c5c56e96d9171944b6c1186d11d7a2e7475e8b1930aa608c36e8ebd2a623acc89684f71b762b7a896c9631a022bf40c58b329d7b608c368883b1d7a0172759c83b22fe3b5a6efc9df16622e2455e8afb16922c5c7598d5a98072b9c56c8ddf15b902d605a80808deb44b437a4785802219843c28c02a3e74f845cf49e395e22c744f18ad2925b20dc93f4159882245d41ef80b102b242c229bc267118a24b429b51e790521196232801093934adc07b8c0113913f2e00e8ade9f632b7c570801d1f8a3f2c568800b15aa11541b08381155e41047d851e595ce1c2c57151e38eaa3b2a715ce2b101145062119140a3bf2f0400e8b9a9d8f4bf497f8ec70021476657d8afd0c8e007458651d7803a2bf28e9ce131631472e4b38b9c9bdb1b6c6f651c780ba2e92804c8052012201a068c0d107220cea065c0cb0101470e1d58916a3734b1c95d51ad905e469e414882726f246862c38660a33b39546fb51999d260ce204dc4ab09620b3404d50b9a2da395473450199de62d6cbbc9025161a0f9469983b31b7934ce5da8b5b0b9234ca07dc21f0da63bbc9f98191284e502c34286c901f603bca0380490cb207ec12a4d5d873650f2428d183091d1dee33d8bc08eb71de43bd80108a63061c0c2835e89ab1d6c93087a0810b022404244d390a2134c61744798626)) (q (ReplayFast.packedGroup 6 0xc426284fb295d13165eb8bc92a862f447648eb9137a26ec4df8e0910f639b426a84c489f702cc5eb8bc9003a2f7caa18bd10b5e00c4322858d0baa13c468f8d5512c6382443d8983098b1e643d085950429126e748860c854b362424d941e850b2b041b38b1a84af3e0436442498daa0e74152422793c62acc5788379162104ce57a843d1619044658d8f9b162d006606086d5016600744b287d7075e044442387810efe183400882270031044636a80c102660444045860a826725941ce9209229a1b5400e802a822303044b2839d075e0d840599209229a007401889d30d06183400c847d02222504274863112f504462df85c30c3a02dc55286c52d8e366c4d789a9136a23644718c9510ca2f9408896312c121c2c4e840198c1a1a14059801d0daa1f5c4b283af108e0e748a689d3241200c409980190c8a065437a93cf2dfa16fc30e8d31168640645cb41fb81ea46ba060c0c10766365206fc2bd181503061428ef3003a037c02e80c108f6277c059804904920b7c0fd836127124d2c4da88652c12455c8c542498092092400e80df0182017423d8d9b0daa02cc12b825306c2073c9c4934b135e183c46c952a8493007406f805d018211ec4ef8d9b016609220fdc01d01be0174060847b13be366c36a80b303f60954124c1fd2d024e249a589af136a238c43282490fd658220fdc28506060174060868503f511ee36a839d0d0a0124152d0451b120a940fd4285850a030405994e1003a037c3c6968127124d2c4d789b11d1e39b44c98cb70b2a1e8489985f721c10a161d78d94844f195400cc01901120a12074cd8100b90306904805c816702cc61c8797098a108406081ef296d030607480c108f63bda0dfc08b044d030616d80e901821e5c00e874508f6037c0df40c1818203a43cb84c50e8a11ec02e801d01be0e4cb77868519562934ba5801922de4c82060c0e90f2e13143a2847b05b6017400e80310c8a1954328801101820e4c11293710d0a32aa060c0c12d0113163a280e900ba007406f84c50daa1f2c27d8d9b073a087c341860d1dde4fcc716916f0cce3a223e5c01d119d13ee23d801d01d2037cc0787cf0e8a11ec00e82db01d2037c7fa878d0f96231c703875509f660a46e98c9b0e31231e5d68ac716fa23ac58247cf81d21d1423d918a8f97586421b875522ed1e365aa8bd930622cf2262c4c50e8b11ec0598637187235f441e8ca9055214cc1d2847b107a03a402e8ccf003a037cc084533896212a40c391c888f714cc6508533016630e4074805d08f61084c03860c8bcb2d7c5c58b890e8a2e3a23dc0e908f61794a984745a9762e4223dc2db01d2017400e80df229a11ea299c01d01d2037c16d83b107660e7c1d5847b93be002c0d0952e816714cc05980e900ba007406f839f003a1834077835906b6251435f82d7233611ea2f2c39f00ba15b65fb86bd0fb914ce074805d0cf2007407480df016650b416d805d229a1794b42856d0a663c7c3c68b2e8adb277c4ab8959192a2604719870322a62d6c5da900f15dd14ce4ef898b2742231c4c985330eaa374c2b645e581d25d820d0cb3b166a2cf45958ad5165a1d54ad79152816703a402e80b324120682187d1532c610686074805d03421d143cb80b3061e007407480df05b606fe0df8e348adb42e45714533968a2d945b4898715b10c3e00b801d01be0e4c187920919e90c3e00e8cd918ee251469440b38f2e1d1416d80e900ba007406f80b30c220c3c6c095be861f191416d80e9003a037c4ef830f170a1f3c5da430f8062030692789bd1d1e2a044c940b38e8a007407480df0f2e068400c82db00ba146c06095930a6615fc2be861501661774adf86d50d9207f410f89df0ada535cb5e830f07c6202c38085e51a9a2d6a2f2d1b524b22df22b6c2db01d2017400e80df0062277c2f296bd2b7e34cc36a86c903fa0c3c323856d1ca503062a880c08f2f03a48a1478d96fe2e144f58b1522663b2a3a2c0e900ba007406f883d199e34bcc08460d8d0618320d0c0e900ba06843418080834303a40d0460d8d0a0202262c2db01d2007406f95be82fb2dc495f8bca81d303a43c6885e81d3217c31992cf02fa2d4c5a682db16aa00745ad80e91692191c267946b025e29e475c8b4e81d318cc967801d02fa2d6c5a982db16aa03a457a80f90b7e170456b860d016e034c53c8745169e4dac0ee8c5f1ccd05f631992cf01d20074018817d160a2f4c3cb85bf210602dc0698a791772131407c8ae706ee07743a28b212e9a0c4c6528a02898b3d440bec0e90c1a131416d87cb177603a458386330fda16fc84180c919ce03e45748c6b0b7e133c54f8a57077e1a1466b8bc502fa2c8a673c4c505b600745ec8031172252a467386852eb22f14b0189bd1c12353c5b54ce78c6616fc84180c918d7131c04047cb8c661e5c2df908301a629e23cbc0e90c1b18ccbee44c58c1a18cc96780e905b6007401885bf2106133ca35812f154a29e426287450f2e03e44a086110c8a5d644de8e091d7252e23cbd7d70e064dac21e868f1a565eea3a2c39f0b3a1f72262c6330b7e51ac09b801d0d0a1a0c262460d81d218cc00e8b0d176a16fca35812f14f22f043068aef0cae2dc2306c0f9296500c6018801d29fa54947e892cf0f2e0194306854f05b616fc84184cf28d602dc0978a790e8a) (q (ReplayFast.packedGroup 6 0x20526f3cf69262e1fca6efc01d2a493656348868f03ae134a6c4c17b030255c26bed2991f0e07426a6c67f019134ce77080c898931f9462444d78686135a06ec56d01b925ee1b1897a9a6320346ef46538dce194a3a7c7e10e9d31061898c409a57531c8ee4c338fda4d2a615c2db2359293673d8bdc8f1b0d8c615471992921c6232ec78d005d05be3f490e2826304c4a2d4137a04a05ba067d361016502060678080826304c404040c5818a0202064c0c90101031e063808081ff04dc04040b18162020204fc09f0101005e00b80fe8203005c080465b9866197432d8d0f149930ce6198d2b149b0d6452697829a5711cc6874c3398664b2caa54c3394ea03dc95b847308e24ffca2b88910cfe08a461980809a532b2455b8aaf11be2ad2693ce551b9d346e8c1960899cf01045644cd795be3e2c5ce4ccfa85e2f7a65bc13315e132ae37b8ca5b1160042232c83725f62094414878b08c9326e5d98b59034a2b32635cdcf1bf62d1208bc0d3022d29e686c8ab094cb299455b8ad706e22c4252ad01117691f7e526928701010b8e70d82e31e2d04b609680808b7b3f5c7b48b40883b16f420e93ac853f059c7138633019e0a7c85847978aba12ac2548163055201a2307cce1295104f61ad81cb2421010607880410f2d037607b839f009650742e980dc808303c454f8a5714120104591860f160e29e409e8b5506c62e8400e800717b25c443ef81152f9a2eec3c68e1918263a3c6a48bd68fbf010459180f1178a183c583813d16aa2e8400e971117b20d8c54f8a57141229545eb884712f61f7c10383b315d129565d090830166032452a4c3981c249e209eca7907621f7461c813c94f329e462b8f8d16d63d74b744c578c1e2c1c0208b2301e22f14574820716d62eec09e8b5522fe47a4670939694f316fc95285c3016e187453c8c5717ad29e63f68a7918bf33848e04a798c1e2c1c0208b23027a256c5aa40ef81aa0eac0258da917e240a48a884e521aa5d3c19e404194f201045f88b06808329e47f9839f01e2317c5c880f720a62fdc52885830a1201047018e7921ba012c71b404194f2317c5c88a511fe6414c1cf87dd01de43744238e370082012a077cbd914f2317c5c88a5101ee0e7c3ee83431942346c07794791679317e1918a791f1a0e7c3ee80f10b9233845ec8c5f194252a48e0813d0db65a7422a835703fa2954a514c5f99c229e47f9884718af217c5d04a79873e1f7453c8c39af9a2e8261ac0d52b3929e61cf87dd1fe629e45d088c70ffe045253ccce1177603c46008b91099e2dac5e28bd914f25384b019324980303dc4294a7994aa489c0648dc0827b04f48b9460f9ed62e82172d225022904f6078813d174229542ce8f8c827b1e345d040ef96462ebc5eb907517b203c45dd80ef14aa2f34a70817d05ca2e444b189811376183a077cc0107623e3407792d30b3a346c09e49e386260d9482c456f840e22d44708963137608ec8a282050ade58424c5c20706ca38ea332c36b0cc925ee62b91e88fd70dac18987ea91d733845ec411d81ee0e7c025811c8827233c2098c351c4e2012467c8090c7a3d4a078c0f12dd501d603980750ee104761ac811d0236379c06981b0918f02cc319908301a65b223f5c1dd0fd519961fb83131c8503c667080f11ab24824025811f2d0903c607882a187620a82306cd27065503c607882a18fba183435e93b881e315b45918b0716aa0d8c9cb831317b22a7c52b8a0907662ba434086790d0a18345dd80f103ba175c2ec87eb0a0a2f5c059971505421992450c195279d1fae6a483f71e911f3e33d80b28f5b366454480128adb0e7c2b64799a54a017434083548f2f01745d042eb81f21352057c05d0fba02cc00e80310dae5f342df861d015e2f4c5ef8bcb16e22ed45ec87050b2a596c73f40af80ba1f74be685bf0c3a170c059801d0fb61b5c4238f050f2e0bac057812529e619149be832908ba513c0fe879921322fb23ccc6d700625ce2057c4551a3602bc3d642eb80ba5f342df861d0dae02cc01882eb175e2eac5d98bad2f1e1c1474a42eb8dae580c02e97cd0b7e4eb414385c3016e187424080b300620bac5e68a9b140a2f445e18ae720662c845b48b050bce0d941038313171e62d463d8e7f06520ffc227844d0e36041c5fa885b0c9222840d38d1085d71b5cb01861d016600c417586d7179240bc5e242eb8dae580c059803105d631444df9759102a191421881252f5e19fc33e808085d70074b0180b3006255e46ee84f10f325d9438282ea8f33191432385d52eed1e5e02e87dd2f9a16fc9d680b3003a1f6c36b8847082e433a3c6c3550dc11dfe00e8f708e8b3dac6e546f5975638e45da460b80321d8c5d5801d0032425405995430e161d8c1aa86dd00623bcc5a8860b171a57943ee935706c20e747908b1f2daa32fcbd2460b803200742f390c88b771b94af28328898b27e45478b890b762bfc158896286ab006406080b30e8e182c08a801d016656e4a708031098a05f46a085bf0c3a1fcc4d789b1135238247368c950c1e2f4c5ec8bcb06aa2dc2307d4e12c0645741f58dcf178a122e494848b1bb905f6a70817d2c06457403d8e571789182e059801d09a9131600e80b32b72538426244fb8bd6303a0becbd302fa2f6226ac7d70fba0ebc42344c5977e02cc00e8bdf0b5e) (ReplayFast.packedGroup 6 0x173466387bd08e615e465e40778b9219e416d83430f0a312c6868835001603bc03b478585b619e47928e8d09263a5475c8ff9074a1c04368800b0efa20e49fc87849d730b6c7928d0505a65caa74ac2db106a3c746828e0dad6638346b94e899e0239d600e805d026e153c0608e4f8016046a512c7ed003a3c7454989fd1496312c53087010c3a521c2df85c12442045405b8dc125162d3c0098a250fb9379e34286989b3f07a47e94d2d9b3e176201ec503007909861308daa9a0b3ae45d449c98e261c2c5f146e38b92191c37144938926341472791e51a5a04141b98f251bce3a244e48e948dc73ae4a4444939d12393c8f28d2d020a0dcc7928de71a0a0d84a7087011d2a29d495b918f038639d495b8a75231e070c72886e309260ce2371c6e30af53ae63858bac9d2b393c7468e4f1a5a3a4608285ed1ce53a365c7870b171534b67448de71a0a0d84a708dbd2aa203bc6964e899c9e379ca7091e51b820dfc08288411ad539ce5b4870b16c9393e6f3836129c22bb47278b0b06fe041442087da9c9f2bb46f38d0529c2393c7928373020a21046ac4e5388ba117c0084e51a85229d24e4c9c91e01393e5b794e11a0a379c72795b50209393e4208ff29bcf34141b094e11bce2bb45ac838506ee04145858dbd009636a48e34de79a0a0d84a7091e51bce2d3c1c28377020a37046de804b1b5234b271cc07b1715379e8f28d0506c253843858b53070a0ddc0828dc11b7a012c6f38b7d1b5303546d490f09bcf16bc696c05d1e01341669691e518960e0cb958d2d23ca312c1c4810529c23414aa88f249b834a245804d2d9a0a3c94a708aed159a0df41c1838916162d6408288411a1134166828aed06e22b32682d1e506e2312e563870b158520e641c877d0f7a15e462548f590721df493f46cf9a5a1db48b046658d9e00ba23bc1d70d250c2e1b48313228909b6369830726921f020d0cfb708f5046e59a811b2b762cba08dcf7704da046c2b694f082372cb4136914d15aa046c5798b0f06ca366c23b89e114ee28bc0d090751fbe0ec45a18841107a245c59a8b3d168238e459b931f262e165473f8de70c1a1d7c3b089af13520ff41ff8e8f11c6325484d914506150686136914d15aa046c5798b0f08ee2cac0d08b411c72199433c8b3683432cd45958b2d04da453456a811b15e60b6c59e81a1168620bc63f8b370cae23d20d0c2db16562c3c136914d087a1a040d0411b84da046c7bb82aba29a03ba0d8c43b033a123208dc26d166609b46828393067a0cec1559209122e07dc00d8dc109d103ce1c9914d1fe6035486d804b023636a472780f3094a06c2682c26d191f170c599c6850d060202598c19102011cfe344808088ef2cc45878477167a0b6c5a08b33003a2d0cade8b2f04da1cfc57986d10c3a278453b8a2f0fae170442080b700262caa598c477167a09b436883c9165611dc59e82db16822ccc00e8b432b7a2cbc136873f15e6187433c8681166e006459d870b263e3c844d78e8f0b7e133c34a4477991e11dc5a149138d0202ca23bc477165656f4597861d04da2ccc7bb83b10b8216fc48b970488ef2cb459a826d08ee3dcc8a6986d0eaa23d63408b3a88ef26244328481166a2034ade8b2f04da3ddc33a85e7229a2cc456a804b0ada40a41768b0f13be3114246426d9a0a11dc13688f507323a2247ac91304da0e4c47a84769227323c4894e31833238da489cb2b1c622b547288b3d05da2bcc1bb8b39166a09b423b8b430eb2394cc368b41108e2624b608ff310ca244a728c4770dae09b43ee839f1eed38d634c885284db38c471a8b391c622b54587826d167a2bcc6478b431c862cac7bb8e9108ed390e3ac8e4284db11dc36b8ead1c6209b45798e3581de3dda136c2db168211dc36b8b391c622b54587820704da2d0c58789e114ee28bc59589df12f538c623b86db1c62394459880f9168238d459e8ead049a2d0a71ace3507522bcc7288b3101f22d041d796c11c7238c41d98ab51672323c5958b0f1686277c3ac8c651029394671a83b329a138d678284769c6327b423b4e1fa32a355633f8a1b8cfa020223bcc8f08ed208e97885d48b6b233c72891f888ef2cd459684772b91156e3318d8f1c3d11de23b8b328a130e746a9424d85b61b9412644779a0a11dc16d8e3916862ce42848b0f0ab62b54103882303aa1914328865526ca526459d8a1b2c7216d49d648238fba1f5c1b0884113be208c35a84f10baa176432280e129de3b9a411c96918a2239c4df834d15323b9a2adc2db16822d0c739824dabca3bcc113824c8a13341459b847705b62d0459c8b430a122cec093870b0ab616fc267868f1aaa255c64a84f10baa1914494455b8e1618747539333135e19147048e8c8a131a1c34496370d32175c328850888ef2d0c6828b39166e2cf4718875916822ccc059863308ee208c59880f90b7e38d4b1c84cf263e14bc349963712ae13c4638855a90472cd42f38b2c88ef341459a80cf167211dc73980f910453a461d88e89966619ec0574e7387662ce400e805d1ce6354c73dc0b30c66217cb1c8e798cf62502739c01d019e3bcc5a092a51c6139567b5805c9ca71f3c5994e4386ee0c4c21e8c549c775d1c6034ddf9bbe47ca71ccb410b7a00745224e358b2202ca719c0b70169381e3b78e069c5b3eacb8f4e07887e))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc0028d4900c20e744718b231e625acc0848b9109ae368a1dbcb5316aa0edc57a407d80fa3992151cb1115ea0c4c33d8ce316ae00c433f867d0cf216fc2e18a51016e0324b2f80b1044e38e415186ad0db651c47da42a38e0247fc2ae8cd100d22d6415183df13a138e66718b570cfa19fc2e180c9044e02c42df861d14a22bd433d81cf0d3a1f741da81f11c4e2d6421783e92f12046a671cce30cfe19f45a294712fd2181455b4ce3969217b45a24cdb867a07d466d833a996f191c67149d981860024c2446aba48a1a2429486310847186434380fe8843108c713842113b1108e65b8cd101ae108c2e286ab067d32de6aa85c509ca495a0f3c1e713b3389c0fa8d55067d079e0f38d3488db2094413846d0ded06c60d8910b161106c60d891d7161a32dc71c86811fb106c60d8805d15f906c65788ad115ea31141da81b115622bdc2f78afb06521f743ed86e10f6a045457e41b19606081c5588a6f13b2289c57b80430bde2bec19487dd10a61b5c0708b0705da37f4459886318324e54484834d069606c421c831f063a13d265bccb70d022bd45688e4d1605314e6298c369c9b3a045784cb7901a32dc5688af100622c147268b032a0a2052686c80d1a19393658283b5101a32dc57a8ad11c722c1c4c38917160138e61da8dbc9b832f7c5ad8bc117b23a0c57740db9eb255b406d474f8e9e36ee40f89ba9af314345ce4d7195a63a0c5784d0d96063cfc5784d05a0f23d32663cb4923122b7265ed2dd023532be4d789bd1e8a21ba656d551189532ae5db909516ca2f0471c8ba8994b3c3c6bc917d0b0e199a640cc932c5d279e3c18ca4903f256465f868f0fe612de267929a85730fdc0d294ff180e26bc4d889b51d1e23646ec897110ca1a3c9d181d71e7a4a0c24788c911960ae445e884d1b2a12dc4f3881e98973df4601ca61163a00c4112815516221b940778ad31c762bc2600c76300f529860188225073e3fccaa88dbd0fba20d436e804b1b5224646008a6116a22d4c5a68b5b0ec601ec08e8b4898034d3c57f8b03161a01ec08e8afa94c300c41128c07135e38245308bb9176e2f04a6491351bb929860188c07135e382471d8ae515de0474601491996ca2b645a28e3b15ed1f0e24782df0f85242e2208f428f0b246467d42ad87f6189c72242259ce61fb411282ad02090b1635a82c50d6116ee1c890d4844b1fb41128f00879348e43fb4353906a3a147728caa844b1e14746807700ba34141a98225189601dc53085bb0792047419447bd873e0e4c19444938fba34dc1cf8328844b01dc02e83530b7e4eb414387bd1a0a0f24b9587ed003a3c7423980311ae2089478a84932bd6468c40a89af14a62a6c3b7913686a71c043c28e8d1a0a1fb400e8f1d07925cac23980310f7a4a846b88225022a1f741b083531e4a3c5424991a3102a241c5298a9b0ede476c485435380ee1c0408a87dd10a61fb400e83c90a1234dc1a9800b0236131c91386991cc232b23dec9bd09261e1474680771a0a320460087bc99030f243c28e8d00ee01744de84931a0a26ec65f80312e5616fc30e8d991b82312eb1d87bc892701dc02e801d0f0a3a34530802b07921fb400e8f1d1e2a3c9470488e308e61e1474691e50926081c6dd8c81069900ae36e95e50dca00aa3c2c5e71a090f2665787ed079204143c28a61108201dc3808c4b1d1a1f5c7ef8329022a3c02625c7ed0792041453088411ce617bc7ef8c4a995f29843f683c91d3e04123c2c7ed07921e12512c31303ba278c2b749919d3e0ca24c7c01d173d15f63898929234641746ee447380ee11ca1ead8671dca3b3a03bc7ed1e0229843f683c9020a1b442be884100ee0f543ee801901320ed23cec0ff01690f563f683c9020a29842be8d0507aa3c7403b88411e2a5cac79286d1006245343ee91e507563704005915b02364ab440b8e8d1e02191434185d50d0a03fc4c84785820a3a24530457d8fda29841e48d0d0209141e41a81770af2465a1e4ce73055b17fc68240778fda39cc1568e8d0f3a01dc53086d1079101de1568e8d0fda39cc03b879c844b1c7c3888bb88183160c2be861080ef263c53080c1055a3a343c286830da2141c34286c900ee089408d86e38dc600424c7ca610f0a5cac3f682ad1d1a1a14341807702363c040458a6124c637043f683d51e3a525c1568e8d01fe437c9e78d050c3a10c48808d651a2d1e161568e8d14c21a0c3c29263073a03ea41cc343270a4ba2156cd051ce61fb415681050ada1ef63008c4a8d8f1b4c10f86c8855b17fc73940c1818229847c087bd1d1a1fb407e883881831fb4530877d1e3a03040828f810f7a3a3407e87510d8e0d6c1af836108620ab241cccaf1e0103060608a608f7b29843c280c1a4c637043f687811f023414060811b08d23c0409a8685279d1e762f681048f0b1fb474846e388d204c22bdcf811a1e1b2226dc7bf0af61e72060c7ed1e020304191801d001511ce5db870b1785030653087ed077e1b741ea8f1d08e63a3478080c127ca0932239ca610dba0fb418a87ed0dc611cc31086271e02136c7928447131e3de42d585a9137a23644718f5f18962894945870b2e56294c502885689b73e44530447394c21b741f687011c9a4cb43a8972b1082487a1eac7ed09b501de380867905b601dc792926300161b4441a83d50efa) (ReplayFast.packedGroup 6 0x394c06085dc9adb03fc30c9725188d0816102876f087e48a264dd1411c55315e9b1854f0b7930862188fe4939b366c707498ba11e18c44a24123976a2dc4091907a8ef7035466d41239ee2048c2b6839f0a2303dc09e41239652012c7b894c5170a40a45868aef02462f7c16d942d17b228745ad82ed0a222f2c3bd820706ca07744f189cc8a230b6c3408a1c82473dc4288812305422d6a091c51100963dc4a628b8520522c345b8867907ee12043f68b291782326c09189af1b6e1a045e9451180963dc4a628b8520522c345778b2916e22f2c0058c21178252ac62b81dd13c6055445a896316b6262c7b683f70a224942610c04b1ee253145c2902915de2f2c1038b0d06ca380471c8b5b184218746b685bf0b82044e08988529c73055433d8a1c9c0319ec0184c218626256c6cc80b7135e170c4718c209b8333b45864d91874a211a4c8cea51321036e2ea85d90326036a68dc0c90b81338e344918d01020cfa64dcb5b17b22f7c5778bc103ba1c546c892c899032e945a58adf0e2a4622626c3d908d2119c0084a1d99022f4c5ec8bdf0e0a28744d88e6d10722dc45ec8dcf176930867998852943b3dc45e98bd9143a32045ef8705176a2e1441c8c2115de2dc46e789831d1e31345e08eab1cce18749108b0c989b00c441c8bd919022f7c5e9870518422bbc62683b107562d6c8c48b0c989b245c0578ba6984328746408bdf176a2e145e9914d17962f64382803116e236144c0881f254a2f020c3c83d074a106c25484b1030e47340d74a1d974e2ed45e98bd9246a287201fc46d007e287600e80b317bd00fe236803f174e4b045d24839876e20e400e91549233409c5cc483997c211b45b883b720f52086040833a8e8b3f2c57746578d0a1a0c0408c24876f11b401f83b70e8a0ec432b4745807e1f7232bc7d7106e2dc46e58be0876f00fc3ee83b70cae3aca1dbc7451232007432b8361143a00fc34187d70cf21a144c780b70162597c04085d7104220e4362811b076e308464d8b0b0f1a2c9a610d4e12556346c52443b7876e2d624c7c5c12b16170a48cc65708da3dc23a2c03f258211b46404657931e287401f874508da0ecc1d5891925822f845868b5b16e22bbc32b8679178124661d583b3143a11b40188919161a3704574c84718fd246650e83b30756263c3a28031003a24645ac8b4d15ae1c1433c8e90923328741d983ab131e1d1448c8bb316de2c2c57686570cf22efa48cc3ab076628743a2803112322bfc5708e83156319e45d44919931e1d14382801d07560ecc50e803115be19e448c498f88da263a50ec74508da393400e8b9d0e8a11b4726801d1c7123aeaf98b9e8e8b11b4475453381022872248c44515d111b64068be108da1244673446d901a00fc23685330fba1f5c1d888468a671d545d6880d21c21d543008b688923180485e446d816611b45d0403f8e8a02cc5cf803f0e8a02cc825446d8eaa2e7a01fc745016600fc5ce8745016638e45d0403f8e8a02cc5b087451d1220bc059803f1ab23af45cc403f8e8a1d447448c2109221bdc8f8882f08da1b54366803f016614cc57e874502361d4460d843101662d2c55888df15bd2ac608d80b3120e23640c5453380823bd2248c74501662d843a2849101663802212ce2723fe1092248c0b3170d10961548532807f3a243a2882f1fe61d14417803f187e1b543a88c1b08c211ac21280b317421d4460d846b023620bc0598e39092100fe3a28751184220bcb1986f7016600fc5588ba119c6313471c96e695631b34875403f8e8a1d443468c1b08d6046c23080b30dc210943cd973515622dac56c8b45007e2bda558d7351d2a2ac43818ba09d2b40f45704ab195622d5490d8b0695632d2c01f8ab10c0200fc57f4425905e02cc68484249d131d14640c0b3174d1d1664086cd1d121d14744801d1d2a1d546738b6b0c022f8274acbad1d12007464086cd203e2f4436a8b690e8e045474a861d0b7e5a9a74acbcd003a3a5430090e09d2b00c45e685f316fa2b9c7b5914b16093a265cf8ba519021b5456f8b611d123a546408eb91d9341d455f4eb98ea224b408d86cd174218049628ba915fe0df49ec4e95a0962e9a744cb9f19021b34a7086d500622e847448e9517662b845d48b4d1d062bfa74acadf1d232d2c748891992322e6c32b8afc9d232efc5b7865716153a2664086cd0daa2e6456f94e100622e945a5899505da012c71e92e7136239b4739cdcd16c138f61d58da89903580c6408e4d003a38f2726d65b179538f65ce8e398ea62e7a671cb670ea62da2640d60311d51a6e34d85c2931f263c5e947458e8a02cc3a381150b7e32023a2c01d17b22dc480f835515de02cc5ef80310c3a32045f08e9903ba1d147ec4c81803a02cca93479b96665bba331c3931901142e6738baf0a161a1c34086890d3258dcb5285d684fb16fc3408689003a2504274961d1c6a019c3cd866304f9251634389449977593c5e44ca38d561a242188cbb18852a5e5a88a4f152e280458f96d50fd525163448c4301fe459430c90df0022251467e4c5f87da328a152cb1b176a2f8460541a18cf20682124c39d0d0a38f442382a50cf20922623cc470472185430c857f0021311e09a8c4697231f9c3aa921493a32a94362455d99c2046c18a83230fda317c5aa8a9f1412295c673836117b2)) (q (ReplayFast.packedGroup 6 0x187405b86790b8201746f441f1850a09f46808cbf07da0c5436d86cd03e223ec196931d169523ee3f287f70b631fb45448de8850b34041f6831504fa3a740918e0306c20cb405b801d197e1f943f687f70c3a17046f4427d91f634041f6827d0b622d344208a9d17522aa475a90b715c21b7490c928b05092aa60ee8ef315c12a7613e88fb0b6233cc5a645b184fa23ec2de88f1197e1f941f683151e964a643fb87010a8e187454e868d1552073c01282991d9a19ec43a88ab000a08bc77981e3169606dc2d8946a955309f454e86d707da34046b38eb4953b32fc3f283ed0fee187494c85470e023d2c13e879f153a23ec2de88f11a020c5411286e715522d3c5cd89fd10821c8c14c91110662111c05b8b1d0b8a04546444aa9997e4a6411287e507da1fdc30e8a9d1a020c548698cbf25321f941f687f70d0e14f437385471e9616f44788315004a075c43a885b118a226cb388689013e04a4039844b04d20742285c367303e3de213ec5bd11e2340465f87e507da4a643fb854704fa1a34aa2853d1b6e54745d78ce71412189c43a885b0a16231444d8b231dd6111c1b381d118e640fc554427d997e0fb413e8ba9175e3cecc49427d9a5609f440687ed000a1b6c26a427d997e1f941f6880d0fee189c1df861d25321c0454e85bd11e22e6c5db89fd17765474ac48f3b18b634843438895117a09f46e54e998bce35026e5c3ed077e2c74b2b8eeb088e26f488281d111c64d14105820d04d134ae3f6880d0bb613540024a9d997e2a6c02e8a9d1a56459c5584d2b997e1a3454d805d07da1fb46954a9d9536017465f83ed0fda2a743468d2b8d0234aa54eca9d00b92a6e65f87ed1bd233b247dccbf1e422a6c34682251b961a044c68a9b1a02284c4068323077e37e465f83152202187447d8d0107da1b7474ac7dd0b820d847914dcb997e16bc8b38b9918831a0402e4a9b997e3c8418a88f1086e444488085470b7a537c0a38d011536321443a8c7303a222ac0db92e303c52a6e47d836106ee2a6c74d8ae2953723ec1b0926a91f732fc88088f1086e537c0a38f210a8e074418a91110b7a34043f283ed11f6008c051887510e221b445588c51112225454d8dcb1812310475a837901863a462d9890e988306dc62081e29b972dfc6cb8ce6988344040a38323077e08bcb4e95f31553400c0398128953732fc79091010a8e23c421b94df028e0c5488885bd07da1f9468081d1151223ee196833106ee0de401281b719ce21d460488fa8b7b16f47cf477f8cf62a6a2decaa914f616f4541877f154602446808cbf0fda2034880861d188229ac2e080b70f1a14245394c41886e01bc036806b00a20244026804f07da284c1bb8a930cf619e45fa8de320bd2aa63bf8aa31a0231044208aa918e63bcc53581dd1daa2a4a620ca9f197e31026e0c50d1e0a2a4a620c3ed25323cec38a8a9b17b319ec5494aa995522aac7798004955341d47798a6706fa29aa3bfcd0107da0c5455480b7065a0e04533837b14f60da45398051009a01b4037804f00d61dfc5f18331039e0d84bc58a6b0fa216f45418cbf2532089438a8a9f060e2a2c3438e4d0192085c1284b978da6487a554c5bd150632fc87f477f8fa216f45418d01197e1f941f68315077e2a2c7cf92990fee1c0430e80050cca1704321c0b70662073c356867b2df916f665f8ced0c422a3a031c01d148500ae031801d024600ac1aa86430efe18cc5ec8bc117be1c542de8e8f0d1e133c516c687143b1a2471c45bd803a018c5e0802b17b2048c321877f1ed618cc5ef8715176a4eb41aa861d130626bc6e082750d122dc46e7875105a71a1c01d8e3880570074091802b0f950ae69d697432f4642a214ec6dd1ed63eca015c01d0b7a048c031802b172e2ed49d682db17be1e7c594822f1f3e3bcc5ad87d906c20ecc1d48acf161a0b4c07381a518822d0c21882b90d121a1c14e42b997be2f0450a8a6317a653f478e82b88fb3007493581228b7b00740918f91003a018c09185bd0daa017431883550d0e13a42e1801d0246018c1aa85bd0daa01743448b71176a03246e5474d83de0cf439ec687010116f62de8643803a1f2c09145bd80c60074091835517b20e745e0861d0c664eb431889f317be1f640248847211e0c042de8259039e3a62031c01d00c63a444f6812289b719e470f805c883b0f9c72242d981fe0f7a031c01d0cf207c40318a2d17bd0a7607f90a883e300740178e950245018e33c801d0cfe19ec031812300ba28749d68631254a07c4181804904a608b404582d901b21cf2031c01d15522f743e9899900c64eb475c4063997e18743f6801d0cf653f43fb83e31d9e2aa433c8bcb17a63b945ee867f0cfa2ca403380630c8610745868dc10626366407f90a907be08e45ad84312d120a7426d95c109321d3220ec1f5083a1ab2772cbdd17b233ac7324ecf803a1c0433d94fd0fe53ae600e94bc9d2b1b6c0174aa9803a3a545868eb906c22aa47828bdc9d73048c577837f17b93a5600e8aa917ba61ec0914e91803a556a516c01d0c662ed45c2867900ba28b2744d58121121862365c6cb005d3936369802e8e9b1d345774c118cbe198430848fb9156078a435c87510e223ec4358c11080505960b481651f4614bc05a4e398192170a6e0cdc1168515f6388857c9c1f0e5488b835926fa) (ReplayFast.packedGroup 6 0x11c280850b88962a8c34082db00ca1d5c54f8a7714f61b2c1c1898910ca4a5431484330a151d5e20d97308d971e7c41c8e228ccb1a042258aa3009e01bc028806d009a01ac5fa8093012a0eac06a8dbd14fe2a0c54f88390f52260c7478dd30bd118a61f1841b309e29ea2fec04b0a03140453f45ed901a3e7a2f4c679152516f63e98c8b0a9116ce0678a8a8a1737445394501951e17cc3008a831cde299a26cca870bda29fa250caa3089729fc2ff8a8e884f482c17743cf97be550c42543cd8b8a133c6d8438bad4202d2172c0810b810a3e13996870ead08b6003955a82470e846a1402b92ae26a434887f5039e0f8ca5b4007a96608b4003812305d61b6c5d3802b05ca16fa003c007045b3a5c091400782463bcc16d901d024657940038ba700565f72003cba702463bcc5ad8bb50056170405b822d168658e4294852f000e2b3c0d2838b051e2c321c5c1231f221e34594428f87521f62003cef305b63dac00380c9084e3d5c034830304e508b60918ef305b608b480e8ace845b00ac4a285c11652048c7798b5b06da041c05b802b05b62f7c5da95e50d122c345528c4307ee18645f28d01120a385c67e4217826e074642384d880e70c8c13e800b042e08bc14780250b7a23c465f87e507da0c5494c87f70532151c42d889b121e07440398009036e140210bc27d02f232fc6728bb482f300141168cbf0fca0fb410b87f71a0208bc0bc86271b4a0dec5a64179997e4a643f283ed0fee151c1478299004a16f4478831510b6226c0bc41d1851e23c40e881b700e508b665f81f1042e1f941f687f7051e23c418a8b57086e0744a6f81b7028e243c9718072842f08b414788f1197e1f941f687f7079a085c0e881b7071608bc13e92da87171f9418a8073121d085e1478025197e4a643f283ed0fee151c14c85bd042e08b41e6885b11da222c08384811a020c5422392e307160cb448785b32a250f360f88627176108b610b88f11a0232fc3f283ed062a1fdc1168627028e36941e6836108623ebc8208be6845b32fc94c87e507da1fdc2a3828f053200942de88f1062a216c44d8005045e05e64878073001206dc22583ca80e70a3c65f929905321f941f687f70a8e16f40128875118a21c4454885b113623c418a81e31b6e59c4056812900e605e454d42178c5207c410b8bd5159217f42854217879e085c55f86031731085e0f883cf000a0c1c65f87e507da1fdc30e92990e020a3c0e78e4d042e1ab436586650cf617a427184e50cf2012433f825304b216c4a3584a1045a04b4168956e842f0f3c65f87e507da1fdc10b86650d9718842fe8ac08ccb142c55d4217997e4a6411286e7079e1f941f687f70a8e0a3c14c80250b7a23c468083150b5e085cb2c832d1b4a216c43a888b118a142c4ec42178b5e32fc0f892990fca0fb43fb861d044a1a1c1e780051c9a0c1c2a3828f053200940e785bd062a0e541288217013e142c50f8ac115863d2c0eb887110aa243c2d48abd0d32383a285ccbf25321f941f687f70a8e0a3c14c80250b7a340418a83811e82180c87a43cf997e07c43f2828f039e09f418a8acb17462ec41e78f4b25ca2bac183890f0a162c941ca8d6e8a170a3c0128cbf25321f941f687f70a8e0a642de885b113607c44788323077e3bac0568129220a362428543cf8d9639345f58bbc851f0c543f2890f1a020c541f68331197e1f943fb81510c3a4a6405b8eb503e216f447885b3014e22541479111079e05e409488991112199244ac0a70b66054430e8547016e008c42d888b0ccb030c1c090ac8c871a6405a444b879e112c094462984fa0c8c96f8629153a32fc94c87150fca0fb43fb8c5b1e7623c44604629877e0c8c65f81f104fa4a6438087150fca0fb43fb861d0c5216bc680831517462ef4a7186650c8642b2314ccbf03e218a413e8b810fca3ac45ee83ed0fee340418a92e3112a3a441984629997e09f494c87150fca316c1f68f3b0fee23c454e8629170a4b8c460c895028e58fc52c81b722c6230244ac025197e4a6438a87e507da1fdc2a38c5b1e7616f4478831510b621d444d88ab118a243c0f18a59015a2ffa314ca9d004a32fc94c87150fca0fb43fb854718b63cec2de88f11a020c54758862910ea225445e88ab14b22aa4196837f03c600245ffc1b72cf12aa665f87e507da1fdc18a8e90953b32fc3f283ed0fee4a642a38c5b1e7616f44788d01062a3ad419883810046054442d88751116231474889d89537400c0e84a598fca0fb418a83cd2c7e0afc801478b94b628345ff45e98db20c1c3c586ac8b631b64183839504b109f600e81f117462e6413e836106d20dec1c08b1916962afc23090410bd22e1a13ec01d197e1f941f687f71a020c542d8832c83e309f40f88cbf253208943e588f111f61f941f687f70c3a2964544c8350eee209c21881d104b600ec2df427d8f9609f45d348fb95361f2e13e801d02461f2c13e801d024623ec36a802b1a020fb418a8e9491f707c413e801d178200ac680895907da0c5402e85bf1c323a523c5c4e5304915764138f0f0f16199a0f8c27d03e227b4091801d0aba1b5c5d081f1197e0fb413e89ed0246007447d455d83e209f44f681231dae007465f83ed077e1f74756855d11f73cec142c67b173d07c66808cbf0fca0fb43f6831503e21f741b087f7065a))) (q (q (ReplayFast.packedGroup 6 0x297c4b4883d117628cc5239477144603e44e2403983aa018c03e8a4b05b621045198a63006e00cc01c86b512d222ec4739477251e288c2848a2a83ab018c531807d149600dc01c8a270926295c4208a3309b21d8c52986b505b6298c3578037006a25a462888e7137e1404517862f268a19145218a2b03aa34da280c2db14be1f8435786890d0e290c02e8ca301fe0204318894b2759136616d8a5f0fc21abc01b80390d72258c62889bf1cd22054409811b08621914521805d078a1aac529449380c6298c03e8a4b006e14343ac8d1d14be314441e8065137e28cc7348a2e80fb01f40318a6280fb140426c84a1147e1abc01b80390a22297c3f084931082295c3ac86b718a226fc409864514865d2430e807d0a91124e52f87e1144e288c01b803914660ddc2858a57092633ec2a4c67b14a5124e2508a3f0dae291c5118a2714660ddc52f86af12c625a465f88e71b3218ac30e86211476124c77085198cfe38d2285c037006600e43ac850a8a23140451384d9144600dc019803905b620f452b8a330eb20ddc285c6b718ce37f2280ca470a023f2450f450189b2291c2508a3f146e012c08f85f31475136635784d9144e269c70f850089b3128451f806314c61abc26c850180ba290a26cc83b14be1f8436d80350fba27b474e8361145618ac519831317e623841fb861d1a023a5225dc5e7148d128652385e7146d120e2418a57149600dc0198a2328ee38fc710837d14661c5450f942d14bd120e525803700661b7451194771c7e0df45198841218d112e33f867d1c710e263b184eb09764cfa05fca451749024e5a68baf15c24e4c6fe4091a3b22bfa047c087011231348a7406f8f3e360c036cba105b62e8a035cc0b0222204a028cced07da26bc46c80be809f4f54753404d809a2a1c75d8a8e809b02442258aa3011e29ac0268aa701f2120a026c08f14d6112c551804f075229bc1ce8a7306260ecc5338361009a29ec1fb8389120e241446c8cbf065a365c05b8a830b8218748808f9e809f01342258aa3011e29ac02780f90bda354a027c0910896120c551404d9f3e024c553808f14d6112c55183af009a3bcc54f404d88962a8c035806d009e01bc02680510122417c0478dc114d5024e22585b315450246547844b1546023c53580911df629ea048cf9f01262a9c3f0808f14d6112c55186d50122360464f8a7314de0c4c21e836307120fdc48383c911b218743108e951505024e0478a6b08962a8c4b28f9f011e29ac2258aa3012602441b083a907660ebc1ce8a6f14ce29ec539843d0626123448388e324862a1c07c8a81151d0e163428e38847b1f9c40b41898e0a20aa047c08f0941025620d94ca811f023c5538a8b1f3e02cc04a8bd882bf012c71e80ef107a3422087d0531c6e06240af409580d601b4027806f009a014411e905f011e2a9c16d8a9f0eb2388c4bf8c951306382445b8e8f045e1a3468e8e1303fa29cc04a8a6f12e60014710837714ee1c0469d8a7a812b01948428a7708621fa440a408f811e29bc3f6822f0bf9023e0878a9f00d601b4027806f009a014411e905f0126025404789830f521d647cf408f94fe023c54385e7151d023e11e88b7011e29cc1c2839f045e14421c4c3f7309d043e0878a7b07121362047c06b00da013c037804d00a208f482f8093011e0d9463044d980d601b4027806f009a014411e905f2aa229cc1038a6f06260d94049808f14fe09044598c7118320d2c07084d9150e519c2ec44d9908217bc7ef8a668713043c74f8a7a821f08f41178481071229bc08783610706299c0258da909070174545410f871229bc11e822f021e613c94a83e307ce10c453b84d914e610f45558353106a20a44138483234113666e89085038608a404582d11899043e1c48907116e224c537806b00da013c037804d00a208f482f8093011e02442a48241039e07f41038a73072631dc19e80e1016e043c53380d5256e29fc54185e1150d0e26117832306ee0fdcc278907116e25cc3bf83f706ee613c4838923116e01ac036804f00de0134028823d20be024c04780950fc618a438089c914fe152412081cf040e3b34539867d0cfe133c28c84f726762a1a1c2ca67151e180453f437390823fe211ec04f00de0144036804d00d61a045fa8093012a14040e7867917c608f454f87030d2225643c7423d847a2a9c2858aa30a02073c2de838514f6360c545423d809e0144035806d00de013433c8be30a162a8c28081cf0d022fd4049808f0bd22a14537895f1176152411e8373071207f45398a67256e1362285c681009e0144035806d00de013433c8be30a02073c285804f00de0144036804d00d62fd404980950a9222d445b895913062a1455382db153e20e438187a48a17013c037805100da0134035868117ea19e45f18501039e024c04a8d670da22a7c41c87030f4a260c7478a850a162a9a2f4c37f03ba111468a85488a0312842808aa70d02142e0598a8a8a031a04018850114de013c037805100da01340358bf50a1618a453d8ea50d02013c037805100da01340358bf50126025454f88390f4e260c7478e670bd118a61fb8377230a613a285c06f00da01ac028804d0cf22722280c68108962a8c280833d067e0d841d283ab07c629ec533984f0a1624245538e6d01321b2c54f450188962a8c117866514ce) (ReplayFast.packedGroup 6 0xc4b7887b1c12260489742b7937a26fc7048e6d225d08de3f387590b1a204c4de89bb1c1221ec358856b1f1104e63f38759056e0bbc6fb800312e221ec4d889810fe614fc3d04003839a04e40c085fd116217a449786290fce1d647c486ed000626bc4d88e0919ee39b46e387d30f460d140dd8237041d000e79687f302a60a3429c85110006148a177c9bb137e32fc43d8e6d0fe63e243d085390ce6165a15bc139039a1f9c3ac8933126a0adc2f688d3102633fca4c9745088226ec11b8cbf10f60bbc796828d0dd904e60e687e70eb220546b484eb19324cfc4de89bb137e14e42b58e09197e21ec7368dc71e5a1bb43d187a10ce60a3424282370a2604e215bc91b0bda060432684eb071213f20e6c7e70eb20adc4df915324160afc0e6969e856f1d647368c510f460adc6e344fb81fe3a22266c83913d1132633e867f018d103604583951ca635120f4c73b0d5907660ec83fd18b9059650a8a010ec62812091c1e9024500a60b28029003604d404388a1026a00a4266861a854f4df426441658d0e00a2047cbcf160a0da45904089844a1fca017cbdd19ba2f2a014c1350112185431996692152116400e8165108a00a413a808f054e47fc0c8861b139a1a2405a86810df6032401787bf0bae13ea0b2c135011218543199669003a42a422c802904ea023c20683e308d20644218861d000e3b7434480b5016e03244e987e10fee26a464a881702221364489895b1ac22bfa044c029032a064cba181650cbd00a60448cd3032a5d0c09a802893d33fbc5e749d997b636dc5de49cd939a19f44ec4165826a0f6c8548529299a059403449d98cfe19ec09849cd832a022433d867d19a51ffe33e867f05b1071e1f18e1d08224f0c20587ff10022c245ab81cf003a2f7433d86790cfa071c5e78bc701fe1f9c3b186190c2a146c2928645102626f44dd88d910f638bc3798b2504b65c9c1f047ff9c3a20043ff867b0cf219f433f802f01fe3a2435649c98d12103c13a82d8938b1c4c388850a934f337ca4945e39f8a2bac2f18b2492f7278c470497587ea27a24b9c9cd0235248e36d915c8cdf17b428544a189422eda24ac66f09ee12548d2491393e22e540098afa8f172b942868ae2809b01343c54723809a1c8a476c04d1fa921ae026886a8afb01342be40338066013488648c18066289245ac033009a32ba459c04d006636522b7c0330add2266019804d1aa1225602680331c591fae02680330fd5224e019804d12f51eb6019804d0f5921f60268ea089a7013401984d28e9701343a544f58066013427a4879809a00cc72d40138066013400940618066013403048758066013465c42b1809a0ac214dc04d0535005602680330029078602681e090b300cc42c48578066215a439c04d1e510116026804490e300cc02690ba90df00cc02697ee8c5b0134019862c88030134200486d809a3c9a42ec0332c21216e0268033226d215602680331b252136026803328e520ae02680331a911f8e019804d228d0aee01982ba83b700cc02681da8fb300cc82b47a5809a4332229c033009a114a3c7c03315411dfe0198fce8eaf00cc026910e8d97013401990048d73013487a46b7806644aa355c03312e901c6019804d00e1003e019800e8ccb00cc42a462b80662132314c033009a2ff22fec033009a21f22f6c04d006621e22f4c033009a21722f0c033009a21ca03cc033009a01e22dec04d10b516ce026887480b3013402c4549809a21c2288c04d185d142e026886c8a030134019886e89f756e427d8d4089b32d3465b8b488977382c6a744a196062b9454b8bc8890701dc723447386b62cc41ab4419831e468220ad663167d0f46b298bca876f007420d883319350b269fa806881370134019831b18163de42239017228a15cc03880ab121d00d620d809b006a41aa11fc0c7067505161648c7c80fb106c20c96c880c70f2c1e88145220900e63f08f94806f3dd4290403589620aa404d4033946e291c01985ff14b500ce51b8033097628fa019c23f0072293c031807d149600dc01980350ada35645158a2706261054511836503ba32c2031c039149e018c4898a42847f28dc5238601143d018e03e8a5f0072293c0318a57148608fc5118681003108fe41a8a63108228cc03e8a4b0072293c04c8a270fc238ec340847280c7297c0318a33106e298c51b823f0fc201f452587150f3e291c52983b71f8660a44c0881f147508fe01c8681149d018e3cf848100c6211a03ed0b3007301f401c803700663ce44b1896912b222ec26c8a4b047e128451184831c7e51dc1be8a332042287a250c23f1e7225a4473807d09420d841ce862a894301f401c87da847f01f401c8a2724fa01f45138f3912d200e4511823f1a1228aa11fc039094228fc03e8d59143e239c45d8037006600d41b8834b069a08fc18d81cf0a1513664b488e71176128451f807d007200dc019803509b2289c6f68a230a0208fc0e78d0914560d2c1a6831b0a17046c4e58a331bfa10f452b835314c5140601c8d6b00f913664b488e7117601f401c803700661f5c3ed86d70db60d8452b8a230c5637f41cc8a328927101489494130ded07561d086d903e60c1c12c867f0cfa0cf40638048807300e403eca5b148e17fc51b4039894228fc01b803300fa292c0318a6303aa00e452b850d1a3a)) (q (ReplayFast.packedGroup 6 0x17be5b0811d106a0efc76d85a50dee2e1c2f789959ab22afa4b0d5ab2621250e16d8fa885c71d84171456f83ba0c4c1b2832b1d823404390856e927f17bc5c348eb8e2a0bb48c3411d973201b6003834115be00543e8906316ea0474018936327a601b45a5858d173a5c2c58c899505b61b844f9458d8d0200c20b1c6250c4e19ba08ec11d02c62e844208fdf1329047600387d102c601b45d2801517360d0456f8b4b0b1a2bf4475811d12333c0471d48eb969600545cd834115be27d458c8eb70fd504762c6906316ea1a1c1a08b610d021a242f38b87023a38d4194458d9696001c3e8816300da2e9400a8ba1068202645ce858d173e16448318b75068224fc428c0ef157d16361a08adf002a2e6c3b186631d022c620b1c0151736001c0b18ba50a1a2e748318b7516c21a042c6460781e603ba2fbc75f0c51163600a8b9b0e2a1e7c517881f1301058e0b1883d06da046c68183410015058e0b18b19132a418c5ba8341023a250a0b1c341000e0d0c56f8b4b0b1a00545cd843d130e1a045cf403585b620f41d2841b006a47e40b18e2a86db1f442fb434182762e641b68abf25221b745d0914d173a2d8400a8b9b0682001c2f3850d170e03e45d2434186da2afc94886dd174200545cd8b6113de0d0430e882f174a1c543038dcf0d82260a303c36d157e4a4436e834116c2453430e88390c0e16fc2e08853098e59821aec5bf06ba17021a0cb99140a0d0457e885105b61b744208835174a2d2c0038b9907ee44044da886525222afc79e85091d6d21464288b7511d62e9407c915491d72e644758b9d229a2652475cba1002a2e6c38a834115fa21445ba850d000e20dc5a589ad135e26c47478e6d0d1e133c5b08ba1173236143008b9f145a2afa320c6871c710d064288b75002a2e6c1d48b6124fa455407c95e50fba2e945d0896517322e742868007106e180455f8e3d17e20354910824b0ab219040b4834090a3418c5cc44a38ede2052186c44d1c0904ee8338b98822f0e9436d92910092128c868987c802b19ec09d801516962e64420883d106e2e9408b86cd12862e745b08007173e24cc5174117802a2d2c5b08b9922e63af200acb611732005457e811710463af208bcb750be62e6200ace01002a001c5cc813b105e20d41b68abf12322e1c1868b19174a2e841b192a515be0bb4428895b016e0fdc6cc89b510ca123c0cc9067254a170c7b7867f0096138cbf4811690a30fdc33a88510f5b19ec475430d92322e1c2408a23050b27b4025810f01b9005633c87ad17421b5c511801515be0a145d28b9d1aae27cc1868afc8f5b0a14406848102761e7c423458d973a1d6456f8b191d6e31b22aece5d10290db649f8b98861b12044fa8b191d6e081c449425583e61b6c1d4825504b20b2c33c91d51ba2379200ad2a5227e27b49528049050a2e944069363002a2bf490480ba802b2afc58c836d09023adc4fa8313002a2e1c87487ac850b0c34c3d830d00ca2e6408d87d100da2b7c5b0828521710c363e8806d15fa455441d8adf0cfe19e45ce8e43163219f499d428585b619ec41c413b8fa2289c5a5855d000e0a141a1843d12c231fc5ce89e700da04ec2c68759107637b440a8a41061a2bf24f3ca2b0aba001c5138b4b174a4d8c63f8b9d050a258455f843d0eb220544de8e091c262b7c6f68e1115f925864b08c7f17392586c048adf144e2d2c2ae8007050a10f44fa82070b1a2e944498d5915f916363578b4b15be0dac1a187d100da0b6c09d8a1f1c86046c0328d0c850b2c646848afd050a2e9416d8b19187e15747f9867b1072001c5138b4b0fa201b456f89610b1a046a4b0c285174a0b547594285963230fc56f8a2716963b545d08c7f1a122e7457e95cf0509169608d8e8513ce20922c3cff31631157663f855d2f422c6433d8b9d1732289c5a58ba110722d844b085a515bd063e23588270b0e61c49fb8193031e4c022aecb991fe62652230d08d08c21572517cb9f17322e8441c87051b9d28ae76a8ba0944f3f7c5114a2599062c62511c9951731287e18d844719ad1e4e3818fe28bef2e8c0368b99316634ec00387010f2610c42fb8b9f22a626fc7368fc316c117de9e9915882772e8c0188b9902762c6450f841316ea17dc7fe4a1f974604ec58c8b9900623f040038ec7170e3fcc6c6418b96960f9456f92d1031504ee5d180310276104c8ac413b974600c433d8b9b17322d2c7ee8afd00da3f040038681173a04ec56f8a0593de2652043c08b010e19824f4c5fd1162083a4e6c371186d0c461d78310933b26740034935922e364463f435d86ba214a3cac7951ef124ce4c1897f1c123254245491b8c9a27b4489c67d11a71a6490847338e66214a06dc5591e0e036a450c207186e441c2188a3d000d208e1d5877a8f7f012c71e46fb8ea21d6460d80068cbf314ca964187907a3f7c0c3464d8c9a138c3de464d8a321ef22cbc8230bad163621b96bb11bd15ae5b28b4f13b637cc8b642a98c7617020c3c1871a5e0aa4713453f8b8a13949f7451395822e2458d80e71e69121633080112b4620a2238c11b086e424469443898c8a37d45d1430981aa0e9c9bd40d99b5e609418480d883d313940f442efa54a01246669209094602ea15bc0d50722336a11bce93299d08ce23882328273034c0b54003846e1d6409c82b71bee) (q (ReplayFast.packedGroup 6 0x238c28983b723b2384455e43f397560edc5c643e995c20edc56e43c3975a0edc5c7417782ee1f5a1dbc64706db0cec003417782ee0cec003864706da183c1db87050e2a2e3c33d9488876f183c00386471f7a136432283b70236049436a8add16be0bb49eb43b78c1e001c3238fbd0fda153c1e18681171a35043ac83b687873ef42a7860f000e191c3f6846d076e35041aa837f2a310ede30780070fc2191c36d8b5f198e4764300882315790db619d80070fc205dc3238fbd09b2191436886dd0dae2e34092805d15ba2e2c16c8b8f1d1a5c7471d866323b105de26c864506da05dc36886dd0dae0edc414882508de1e0c24243b797562ea43228fbd000e153c2d782d9175a4cac37a866309890b6601493eb0d121d6c39682750d0e1bfc16c934930ad05de5c487ed175e05dc5d5833b2b721b6c5b18ae11a0a624a0bbca910c8a1b543668ae117523a0c57f837f02ee3ef21bfc54f0b3a323a1b6ca9109b2191408d83e706763ef40038125086e1b4436a86cd29522b845d4800b11d60dac68481108683330c1d98db88677007401a4339905220943c18462866f31ac6e78ad8853f0e8c34f427d96c61bf45d5427b8836530c9e98f6282b3106c2c28feb27a6413413d827d291a389c13a93e702b2126414f8d7684fb3fac3978c130e6a3eb406b8efd093245d4714921684f718ccb64812f188d07169e9818b1ec5063ea068ca8831719ec343868901923bb471c4187862e0c64349800f0d4d059e31e8d2282770dfc09d41418b66234209dc1dd194d02fe86f8660806b00545cd834115be04745cc818f174202fc5d2882f006a2d2c176813b173e00fc38194190f462bf44c4914110ca050471583e3139e26520a0c0bf174a04ec5cf818f174200545cd834115be00d45a5811d173200fca0c8afd00ca046c38182ed0f462624432882f1a122c6421993d110a104ee0c78ba106822b7c01a8b4b05da04745cc80bf174a20bc00a8b9b027616d420988cf15fa046c1f181dd06ee062c18a8d07157e10cc2c3413b831e2e841a08adf006a2d2c176811d173202fc5d2882f02762024715816702822bf403281c50676046c58c83ab08662afc50c890711c61a048e54141817e2e9408e882f02762024715815d027e201c3808b75031e2e841a08adf006a2d2c1768015173627d40ee837702820f941f9811b1a322c640c38e8f116e236447489ff1f3221aa0c3c0bf174a0474417813b101238ac0ae8035169600545cd818f17422e641a08adf05da201c38081dd06ee05041f2811b1a322c641f9813f13ea241c4c18da71bf63a8c355875d0c7d05066ec89071306389209dc3e3031e2e841a08adf006a2d2c17680bf174a00543408b9d02762bf4032811b138e164458c413b802a2e6c08e80bf174a20bc3408b9d07c6063c5d0803516960d0456f81dd02762c647f9913e82770ddc176831318d2341c21886fa806b047401a908d170e02fc5d28585066d00d61a08adf002a2e6c08e818f017e2e9401a8afd03ba0db408d882f174200c45cf803f1cce255c4af8c7112d6306446e8c3d027650b455f837d1d6a0f8c1e18807101210941cc8b192a5a3d7c5ce8b8723de1bdc2cb413b823a02fc5d2882f031e005409d83e3100e3b8c715413b802a2e6c0c78ba10682047405f8ba5006a2bf456f8b9f1cce257c46e836d02360c540ee882f06560d9451240359b42061c01a83b6817f09f408e80bf08ca20dc0c78ba106822b7c00a8b9b1fbe2afc9628afd06fa28c408d892d0f0e2e742308453163102fe13e818f0fda2e845cc834115be00545a582ed028202fc09d8abf04f6625c4e78a1915fa0f8c21883db07b23c24714833f0e7a5d2a13dc13b157e2e64884818f17420d0456f8b4b173200545cd8715121239b47518141120e3a3c84b8afd120a32fc3f680bf04fa0ce433987fa82770d0456f8b4b031e2e8400a8b9b0e2a04ec4c18b9905da39ca09dc13b031e2e8400a8b9b0e2a0d0456f8e8f212e1a4457e81cf07562fba0a0cb9920ce0d0456f801517362d2c0c78ba11d062bf43df834115be00545cd818f17423a0c57e82ed04fa1c545cc8abf07d20f8c1f3811b04f605021f4d8a50fe90ce634383e30d22073c671833884fb063c5d0801517361c545cc834115be00c441c827d169637ec4c08cbf103e4b9a13ec27d15fa4b1408e43d5874a20dc65a912909261064496427d831e20e45cf8031174200545cd8715023a1fb45cc834115be0c8c7338c8112ae257441b896b13623bc45248f3b25ce022412d845b07c63f7c30e8a0f07b9063e1a08adf002a2e6c16d8ba50bde2bf40c78b4b04fa00c448c427d86822b7c2f78afd031e2d2c1bb80151736077416d8ba5023a20d45cc87771ac6209c13e811b1db6465c23585791632509418992c90da223545ce8c19114109f61bb81dd14520fa446a861d1b8a23bc544418f8bde2bf416d8ba5023a20d43cf8481127e2afc1ea8b87031e2e7c7d092810eee046c413827d086260320c7c5ef15fa0d0456f893f157e0df400a8b9b03ba0b6c5d2811d106a11144ab895f18e22374639811b0b4a23d4496818f173a1d448e943d587aa047249fd075023917be08e85ef1d922d8449f811d0bde0f5641a83d48bdf047441a8b4b0bde342458c45ef8bde046c4a18b9d05b62e9408e883517320d0456f89611329) (ReplayFast.packedGroup 6 0xd841d58b0b2c2e08a45ca80df177e093c5e4831306762f7c12c858d1405096606f9055177d093e189824e84532c9c3ee83ab16160c4c06f8361067645cc6678aed177e08a45e4824f92f630da114c7dd07560cec5ef8b2722e6002c5a08b5916162e942e494af0d0a1a0401886c30d060384064879c8443153c08e412d8676061206fd4b50cf20884576812d0dae0cec5ef8bc913a6355c3ee928b16160e7c5ac8b272bce037a110c12d0dca274a096cb6f025a3f6c5c1418580ba0472036c6a5022a01b2096cb6f025a06148b989a4830b19f433f94712cbe1a6a096cbd716de0cec5ef8b591766211c3eb8c7f0db62f2465d8aed22da24cc06fc67b17a102460e18228802f005cab695ee80d71f6c3eb83af0dc1006600c833b1f7a450c035809106d901ae00c806b01520db44068fbd00ba153c04c811b1cea2104666800a803301ac1e180a90c8a00641d280df10821edc1b992af07d20fcc656812d0672001a096c645101a52243b18cef297e3ef206fc0190152191419d8fbd000e02441d280df0fb904461d28d552c020cf420b86a32f7d037e36681250d3a272a048c06b01bd006601a80a900320ebc0358ef306aa1b6c952804905f2191484f966909c61394034867f0259006600e8007012201ac1e18031015219141f4800b023604443428679291200644208fdf088a25744d880890c3a5604461411187d2024400e800b023606140888365062601ac00383c300621914a568763040e31ec218822108d65222110c3c52155061600e8007015219141cc8455277a072c0c2822905a20f841ec80ff080e4eb4bda418580d602a41b9867901bf0064a44406b8152191423280070cf652240358681023620347de80a90c8a52b4092850d295231e4779800a80d720347de80a90c8a153c34094ad0a1a52a442082d88033183c28694ad0e2a20347de80a90c8a0f0c00c83e900d6046c2a780df0122399c4ab895d12d626c45c897b11d4d037e1d2865680d7183c28694ad101a3ef400c83c310721c543f080a90c8a002c06f83a504420f1416f89811376159c7fb806b22a61d5c2188927210a336411195ef030a27ac2d185e481bf183c28694ad101a3ef400c83e9078620e438a80a90c8a002c17180df057a0e9411083c50222454c16f8981086206042b3908519b217a4111892f2bde54c40c2c4b30c1e159c05483a5101a3ef47b5935b09de061438384a70a460f8c32940df8c1e0f0c41c80de8443183c32283c3107208843d14177917e18a2054c03502ee1fb400e8847000e1f84127811b0152096414e8099012207c44dd806b0d0219e430583c2853b05dc3f6801d108e096436e80a90222093c08d800709b24a4414e809103e223844828513076e61ca14ec25902ee1fb400e88470dba017494880a9049e046c26c864507520a7402493ad01760d6434492412cd25874b268d9c86b3007400383c3044a182c99c4259849e046c05481110636007426c800702ee1fb442383e900160264a56896711c232fc47884370c8a3122054c01d000e093c08d81770fda211c05483590786096400e83d3b0ea002a1acc0a907d2136400e8007049e046c21b83e70c8a0d6409294ad13e61d8c8d189bd1376382465f80731b6e0244a4483930cfe13bc90890ed1a9e4d6c27589d728de27c45c4809f0c9613d21acc0a9003a001c127811b02ee1fb44238259a4c6001404840a989b20074003824f023610dc054805d0d020d62054c39d02ee1fb400e88470dba1364003824f023610dc3229291009202a41ac86890cf61a1cb0e82590122219c19080810856471212cc6dd2522012408d801d000e1f8419181f1213e26ec3968303102a09643a891cf0cb24d2437f4359878600740038359092652b21acc01d000e19143b191a3137601cc1e2809109b65222127c01d000e1f840bb87ed108e1364322854f005211bc1e18419049e1ec47c089f307ae0f4c6f8839d1af6072c1ac85810862186c308953901fe18744d4867d1d5652221e9c64509b205dc3f6801d108e001c3f0854f08de093c20c87b113e60f5c0148f8107a604f21ebc54f005246cc9ad861b0b024c82127c54f083213640bb87ed003a211c00387e108de00a412783d70faa1ed408a86d10dae170c09e8a6123010f5e0bb87ed003a211c26c80070fc2153c2378419049e27cc3ee83d386c20e4c04883f707d20f0c00e80070fc2109433c846d08c20edc0d28abc849f153c1e18029003a001c32286dd073a4a446bd8049090a46cc6f893f306b2072c21883d307ae03fca9c87ff23da26a41279488890b186cb3485750cb1106626c81770fda007442380070fc2153c2378111083252b404c8485092719e400c44858122001c26c83e90cf20d8c18983f7087a1f84a4482250fd6008c8a44419803a001c26c8111087a05dc3f688470fc2153c23783c3005219143b191a313760f14a4486d70cfe106441181030cfa35543ce441982221364048841922b61f741d983e888df00a432293eb0eb61a24033872d04ea1a1c62186ff139203fc30e852d012242a46cc8011086226bc8b288e3022236b44ad80e11c6511b600e8645295a002c6f1811b086211ae33f84638cfa03fcbe74461803a001c27786451712002c08d867f0cf219f4a5680ff09ee59a488984ea884b52241128e3a8833044426c843d137a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c58e8461164e00e471d870105a63c920fdc2a303f61f72230cad305b62c7423086810dc111865918b2110725062078c2a301e22c9c7a78b1881e3356457889ef15a63f7c58887d701e22c7c23086d71646573c33d8b2088c32c7415187d71ab22bc47ef8b1113de2b4c01c8e3b0e0203c43708c0305a71a2401a81150c8103c601c8d5915e227bc5698fdf16221f5c36880f10d9a3a0c58e42a396262c6c2f98b1483f70ec43eb82a3164e2c6400e884705a618740fd83b116220eac57883f700721fdc4d48c95197e0074594867b0cf22c8458f8eaf07860062151cb190c660a8a212cee11a9a1702169c7d7076200742e082a3108e07ec7708d4c83f707ec58e42a38b8202cc3438689019107ee58c82db164e039458a8ead0fba0eac58986e50d1a312c58d85e700162c5c08d81fb0d121d6c169827904ea4df49f540378d1a1fb43cf803716262c4415180e5162a00e48a680ef1ae107960f284748833083421c834682e3268c4328997183210ec0b88488804300840128242880f132419e43e9904643da050c36f06262664680832d134621944cb8c1922d60ee479e8549014216e21ebc36f087a0f143348d5a878b270c4328cc886db01e4468433b875a2612197cae512522b9a036c0070fc21fb400a832301ca354c2848361131a0cbc32280190baa175c194835d098603842ac861d17e613a458c86db00da1352197c0e5002a001c4c68323065e26f44dd88d911c632fc880861d06ba170428980b724aa3b7a197c015000e1f846ad8f7c8547180455941f18c4a0cba03dc0070fc21fb419183bf001607c428489bb1dcd005619d803505462d44003800502362d1456b804b002a03945a38b4d06460db458882d116a61d8c03d8b490786043c4ac8329088a131c28c8b4e8787258c4dd848a86db2d4400387e115ae00543cf80e5168e0f0c33d8b4f0ade0ff41b643c395ae2d441038365000e2d4cac68cef0c8a00644b485d711ce30e21b6c36511810a8e5a28015169a1b749488601156d01b636e92910092001c126835d10a619ec9d6907105721a8c18182a705ae094a00ac99d0fda03945a38b4d064620347748847168a179c5a487d700da0a8c3f68ee92f9a0052036c7db0fae203403687bc86b306742208de2854b40b40094233887a224a110c6850d06031c612421781420d220d0d1c3025904de189843d2f0d039619d80e4808f011c902937a81d329c437b8137072603a466c90850cb63b4a09bc2330a0a50d42ee40e98ada0682072c221042e03942d7906300ba153c09b811b01d2002a110ce150b5e04b410b856d0b5e0a947db80e520c6153c340811b0442089441c821701ca001c31085af2d9662246108d68854b16bc1ac82a484431fb41108ae886b3085c2d78359042e16bc003856d00821e646bc92a517350d660d0812c842f16bc10b80e520c60174366854f02362a049528d570015085e10b803485c720e47248088842f039400385af00ba153c08d82e3042e04dc6208839181651d210bc2170b5e01742a7811b06b2039400385db28ea03948b389af11b2317c8b985f315710d6684080e485c716bc07287ed18ae18844dd8cbf1882022210bc0e5000e1fb42d78c570c420d64831854f05c6277c65f8d1706da153c4ef811b00ba001c3f68c5716262d145af831b14060dac1b18ad9042e2bda1b6c5f301c904a609488970c510d6631089bb197e00d4171c7ed0b5e315c3fb805d0a9e5b0409b8830854b002c8ac811a82ab18bc5a640e5806a03942d78c4081cb385407282e302aa039417183b1054a380c5da42a58b5e0d644c98957192a03943f6880d2b7200d42b6854f054a046a1acc0e505c60ec42d7891702590bde6de812c81cb16bc759403386ce5acc22380e51c3600ca171c9f90b5e2d341718aff06b22b0419d8007006a153c17b4359867616bc3f6800706b20db458d850901b90db61718aff169a2a448b4435985c62bfc5a685af003200d42a7811b11f661a217bc86f02350b8e17b867905c50bde2d7812d067616bc17b8ba9169a1fb40038137042e2ebc57090931f1d0b8e2d7812c84430e6448b419387e21b2a0c2cb5316aa2c445a88ad70636197a01fc681007d037e171818501be453457640df8676064c11080df045e0cec19cd2db0235037e0c2819301be0cec5ef8b0b026e1a04a4a42e385c62b320c2c33b03260612171cb6f032617ec5c142d981b62642168c94500521a1c89393ad0eb61a247ab827501fe1bfc8b2852d002108a636a84d4832708a44e940178d7a17542ec8193002d0a7626e8692835f0d5417585090d120a7471a81150e66138478393ed0b1206bc20695de853b16fc19486311df908a606f822925221b7401a83550d0e167450e424fa0a62fdc32284f12f8e204a114c229073e093c09e80f7296909662c1835b032a343a127c24f04523fcc4f9833b0da2211a127c229073e27cc19d8bdf049e181c65e86bf2779093e114955101be0cec12794f71ed62e92127c39f06764ef48c981fd295e2fb44c58ba484532bb406f8bbf06762f7c59382291792081c1278fdf10822f5c68e8963174a3dac4f18b0a849f08a40778b5915da2c9c5e4820706762f7c06f8bbf16164a3c8bf8b6e845308a45b782a1294908a611486d101be0cec3408efe84532c9c57680df177e0cec8b987dd199e) (ReplayFast.packedGroup 6 0x454401861d275a0d942e183131ad23a9c14380b7089e26bc4d891491d1e39b41ff90c30efd08d6027813d06ba187c15c8651087507e6058804f106e01aa099c0b1010a06fc0fc804f0162456404280f901be089409e80371de61b94af28353160a4d3c00381331ad24cfc01a861d0a36251a0fcd15901f2037c02781f91de61b941a9806c83f302c404281bf86aa00d2058c0b122b10306072913a816319f433f80c12cbe170405880ff8c6a00d2058c0c12cbe404c034803501825fa4b2f80490b82170c80980b1009e021409e97cd015e0ae4153894b0fae5a2424c82cd0d46094c1da40c1809e08d2058c04f0cfe02c4b4c901a809f19e40278085044a02fe13780de809f19e402780350da21f740278683027a124c060837f076a45640148085017e1a140df801105b603fc11c8e391cc2489a0dfc08b0d0603fc1a840c1a2b200a47c086850da2124c09e884101821f1404e8577037d03068ac837300521b44249813d05fe0c1424b849f244600449d680c104ad02fe47a8246809f0214137842f0926013c06f8019010a1d1c1bf88390062001c17188130c3a26f44df8e8f1cda0fac01a837f22b202140148685019a07e42e288c3154a02fa0fcc68309f503365059172809f021441c837f092604f401a801d016603342c28847009e1f6c4ac83b513020cdc02040cd86fe124c8ac868503f202140598747005204f415089dd154a3d6415385d92456140c9d684fb0b7d013e01a801d010a02cc1bf80df000e20e42499159006204f442383eb0fb61f5c4c083b5019a32fc02085bf0c3a013a1f5c585066e0fac583849117750dfe8ac837f080a0e9424d437f80ca037c2178099108e00d41bf87d6896f2bec5a492a31579124e0428493006911f6042826f816600d2123c6d10efa173441a8e85232e141ca12826f0f8a160c12386c8810b02148ac446389a618a2217c01d0069108e85a8034810b1a24042803504f209d401493eb275a00442bf8422810b021434480350d0e03fc1f04085810a0b4634481fb8d0e072e07f8034810b00d4042843b315e18c49d693c7240102163448029003a10c409e808508fa457c0e586150c3214bc68d8681005204f41ae866083970074003868903f6037c3f0861d275a08e434083e323fe1fdc7dc89a90c12325440b96cd003104f68ac8035003a00a4003813d0d0e251434086890cf618cc31893ad05a203fc06f908f04ea211c43495b9215245943f083df1fe610c400883e3081e303c66a88032056350209ec035016645640e5813d07320e7c1c9842f13a2263a217c13d072600d40e5839f22b200a42188467002210bc552898e885f02cc06f8031003a001c15390df0c3a006425b41cb827a0e641c980350166037c0189159003a001c014867f0cf219f432680ff039610c42339539002253b44d490df235600520e5c67d0cfe03fc9e7808708c504f6217803522b204f43ee87db0b3a16fc2e18a51275a072c2c684cb0d7a48ec2c188d30cba414c62c92b48b1b456401a80292bbe17542339742839719fc33c891a827b00d409e8679015d04f601a80b301be00640189159003a001c014813d0d0a1a0c07f81cb0862119c00890df0c3a12de643808883975c1c9e7413d885e00d405980df22b200a409e84b708620d5c0e5868b26b627cc530865c896f00d405980df003a32ac112803122b2001ca9c895713521a3c25b8088885f00d41ce87dd0db61b7436a865c82d305a4217447ba29a11ea2c4c22517522eb45d58587903e0f0a2c2cbaf169a2ea457f8bad28322b822c0c19f088212222bac023004a0cca2b7c0c30661071e01a87cf0c8a071c4058c050c29153e08d8b3e8a33001c5ee4513917a2494133913d0ddd13be0ee90fd02760cac0a7887c89b7202ca0693c286b70d6c93d921089b302ac03844d59b8e06ee10781bb001a36aa10bc6810d0a1a0c098869911220d7a052c0a5042d03461c890c501a246621e2c437078a19a431744d19aaa1a8cb9444c984d2018a263c0d52a7d003e007887e898b0c6433244c38986192431440758c9601d440944c39332265c65f8c950a02204a245d1bd00c5121641991f11a26479a23ac5931fd111ce226924888df0e3453a8cb3094e03f4873446d8a0a095a1dec6691d4d02060648081077911ae189911488cb51bc3678cef234624a40c0889888c3205415f86ec8877115c84e43278e3619ba18ec71f0a21070e19e82e5038611ca172cc1705c90b660c18ef885a71b3c44a42c58d220c9c3fa42c1887618a2094d275063a0d1a01acb9916c200d42ff8ba281470f9418a8907120a2364478832d0796557c160817b0146050c09442a380e635d20fdc6330d0e35b208ec6b5058a27a2078c2d906b900e6268868e806f2c6c7bd80f103f61f5401c8af1006e2c4465090751082047436d89650a41047615181fb023a1b3458e803915e200dc5888b1315a62c6c078884116462c8441c8792854703c401c8af1006e2c444208b2303f61f546508b2720ea480c594411d80722bc401b8b1101e2210483a81fb0faa3284290867b01e207ec3ea803915e200dc58890751082328429080af023900e61518f6b163100de24081fb054600e436d86dd163a2c8c5898b1b006e2c9c07c8ec2807303c40fd82a300721b5c16980352f9a217a169c4811eea211a01ccad303f6)) (q (ReplayFast.packedGroup 6 0xb6c02580bb1cde00a405f87db106a001c06080cd120a0f0cc3a96ac819b001c014811b01be1f944ac8cbf019a587c21b96ab1a4a2d346e1862d01b7192417040cd800e012c73780df30ea00a408d87e50b12089440f8b4f15c62b0ca878bb8818302fc3ed883500d701ac01b40bf81760e4c01b842f00d502ee01480bb085e4d0a05dc029023602ec3ed8835001502ee014811b05b6037c03989bb11c21f441b080bb006e1e5402340bb8052046c16d80df002a0e7c3de84cf017602fc561860116c902fe1a182db01be00a4b60811b2e4232746fc8245106a3b1a05dcae1193a2ea2058c029023600dc18d91e1202e1474a1140858fca2b4457a8b01086e23aa035c3430052046c035808514c901ae014811b000e0d0c035808581de002a035c2db0052046c3f4831b088e280c65f834306ba1874ab28ed905b6037c01488b9023501963ed87d713de0ea402786db01b60ca2027c5c10b7e044c1ae402b95fe01cc470402980d600a401588410176013c7ef96e316bd013e05d804f1efe02ec014802b1082019423e80df016204f401b8313009e02140188fdf017e2b1c55c8495003a300400340bf8bd602ee014802b108202c409e803700ca0c4c035804f17122eac5708fdf16c639dc560402b80d611f406f8019005202c4027813d010a00c441c802b000e5d644de8e09017e5ddc05d9572817f11f406f8085006201ac027802900560064058813d2ec902ee23e80df005200ac042803100d6013c00380192eb226ec65f80651e9626fc73680bb0c3a189401a80bf0bd6527c1d880ae817f11f406f8085006201ac02780290056001c00c9759137632fc0328c5b018226f447188d9016204f401b83130e8e1e2c49880cd06ca16ac2d48c0f190a039c2a4834b03fe199205dc47d01be021403580290056001c00c85e71e6e2da2014c0b1027a00dc0328313005201ac027808516922d4c5a88015169a2b5c06f836505b62d54c3b865f18a210c44df8c2b2576001a058c085017e0194014806b009e02143f68015075e3a747798e032b7205f46a0406580ca01ac05888411d3e3f7cb6f40b180d6019416d80df01ca00a45a48af5168e00d47b5980a80cb00a4035804f010a02c45aa8b5315ea019453480de8163021413780850162272c05d81f3037d02ee1d287dd00d6037c00c802b000e0e940428839009e00c409e80370dc202bc56f8e5f173902c603594ec805701ac0278085106e116c8d34029a2b21204035804f010a04f43e880bb00525c740234029817601ac08a86e505b6037c00c808500521a34112804f090204f401880370162001c21e84b72a7200aa05dc085022a040c09e803702ee1b9405d84f7085e001c21e84eb05022eb205dc177022a1b9403580ba82ef01ac08a82db01be006404280290d1a08940818481027a00c401b842f000e4cac6b09341137a1874360413382ee099a08ac0290d1a02140df808500521a3408a826f29c104560278085107204f40358031022a183c2179764822b040c014813d006e27ec23e80df0a1a1d12081c04f214e013c5d5806b07e600a40428bc302062f14381883900625d644df8e6d1b9e2d9a081c085009e2f0c01482db01be1c2c0358b8d027a00dc1f98bab085e001c21e8f610bd600d41fb8ac51ed62c0a058c06b1e2100a63e88029008f10bc28c4029810a02fc09e80370902021401880b1137a26ec46c88e31c1232fc02380c10052040c1898d9906c6321430e82a482070214112813d006e10f4035804f16062bec57f8a79254a2b44622956b186d03c62f380ba805304f40428047044a0304411806b1aaa00a205dc54b16c5011e072913b010a120405889bd1c1201ac02794c9090202c44dd8085006232fc60380f1137a38240238e09027a00dc035804f16062bfc7098a79254a2b42023c04f027a01ac4118d55008e02ecbbb827d0bd626e46a78ac481e30394406806b009e021409e8277212a4d5c6aa8823005300d4014867f020619f43ce40b1809e04f4035808500620064757406b809e021409e80b1026601ac1a9800701e2541c099808500d60d4c003804f03f25d5c09e803701e208d45a8836b17861da43b596d505b602c4250816501be04541128031103e238448289bb14064eec1738eaf063e19142eb85d501c20d34118895d13623a9c30e85c10b7e488467c42318d221a3c118848d029605d42314235826602140358353000e013c0fc975701e2045405882db01be089409e8031006e1d8c1038b532e9a207c1b588e113760d3454c842883f303c408a8085016201ac16d80df044a0d4c003803103f208d42c38b52846b07e403582db01be045404280b1044a013c09e8353000e04cc0188037087a3a046278d69102a4cfc4ea861d137a26ec29c85bf054a3a3c65f887b099e3cb490986ed0d2a054c0db81e083f301ac16d80df01e2045404280b1044a013c09e8353000e00c4b6a8dbb102903c608a806b108203c208ac06b05b6030406f40f180d602c4027813d1fbe03c2035c085017e10bc04280b1044a45640358133009e00c409e8037000e1d3cbeb406b8162013c08a883d00d5045609980b1009e04f401b83bf01be039408a8b7f2ac22dec56d8b7907aa114c57c4115809e02c40fc95b9027a001c04294e10e8e037c41c8133006200dc01a8235008245ccb9680cd0f16) (ReplayFast.packedGroup 6 0x2ec058802900620064a9089bb137a38244e188652d5a34dc36b8c93299103ce07880df017e00c4049802b0052046c41c842f000e211c079810b0fb634241b0803713be0c6c63d818509ae081c9888aae821703c42178847012600a406f80b1072600d4bf8855b024903ce2178007017e024c014806b178a5a4ca5340f184de02fe04980bf025902c600c802902361f9405840e98c6600d205fc099012602fc07480f90cf61a242c880eb8e7a2772074c02b01325b942a540bf885e03a481180be81d303a404987db0fae0ea4027844281d3037c04c8093085e211c05d80e90206013a074c0df085e211c04c80bf0176354a05fc0df0032024c014811b0fca0264c3a80b1800e00a44ef8a65016102ee003802902361f94049836107520e4c02789df003202c666080b08133024c72a8034812702ec049802b01be039404c8b5f16e600ccb714099817e1b54366804b01d6174c04c879b01d1026604c959101d702fc36686d5013200a408d80df0fca10bc00388471ab2299401a80eb106218740788681186503c63668029185903ae01b8029023626bc4d488e3018332543ca40bf813210bc91840939ffe00cc015807b8b9203c2019c0f3055500ae217803300560e4c0498baf0052046c03d8107017e2e246dc88e3137a30c400387e9061e1a04a80402b805600a408d842f001502fe0498baf169a00ac570802902361f4405f8aff018200ac05f8aff15c22d340498baf0052046c07580071382241c48288d900e6284c06f8ba902131f3c01a40eb806600ac03d8107017e24e41da40bf8fa2011c014811b00660e4c01b831b186200ac5708b4d01262ebc176807b07061fa405f80cd1cd226f44e188e310ca0d24085848c819b1a0441c40bf97564e4c6da40938056024c027802902362d3401582db01be024c05f8007086e00cc03d8ae1020e03344a48aff076a01cc4dd80eb103219143418de70bad03ae014811b01d623645098ab081d700a408d843705b6037c1f387e511e626bc1e58f210dd23e3a066c2db0133026406f40bf9d8a013a049c2db01be006405f89bd085e00a4049811a817f0b6c06f807b0052046c01981071712238c6dc839315fe01cc4dd8019085e024e0aa8006806701ec0758033122e00ac570807b00662d8c021842f000e2d341c1802902362eac0278baf20e602fc7348aff137a22dc1e08d37012500ce014811b169a10bc00384370fd201ec0158ae1070627e45d48033175608140278baf20e60bb473489bd137e270c7048e6d10ca347c6fd87a9091a052c43e8565033a17b2019cb4d085e001c0158dbd175e2b845d48029023610dc066402b805600cc217810316ee039406f80bb0259040e07c8d52806710bc03d8107075200a4015810301be03e438c88d51832325416d8baf02362bfc4a4839d006e001c3f4803282070e74015802901ca2ddc08186dd1d5a093400341038052046c1d48aff00e62414470839d006e0d840848ba900f62d345d787151b46040c9554109805601ec5a6802902361f4441d86db01be1f941f387dd13da327c1b080371862252457f807311c224145018da30a3200747568baf0f5a26bc46c832d020704246df402b8056043a073c073137500ae08182db01be039c5c4802902360e741d4802b0681043e9358103885e039c014811b000e1fa40818b4c81cf10bc5c4807b020e00a408d80070176037c00c8155137a26ec47180731b722bfc93181d081771a04137407b958202ec8a680e700f60b6c5a68029023610bc00387e9020710dc8399501137a382413e40e7817601ec560914d01f204b205dc42f017603760148e4e817701ec16d8ce7169a2b84560802902360eac05d842f000e10dc48b8ba9019b261c7c740bb825a01ec560815f15c201ec16d8ce7169a00a408d87d115fe02ec060cbab008e02fe4e087592d7502ee0148ac100f602ec6188ae100f60b6c6738029023602fc5d486cd2582002a05fcb4d15fe0ddc014811b07ca25241769594817700a408d8ff3105e002a03dcac1169a00a408d80df01ca2ddc05f8ae1017601ec4828bab0f7e2bfc1bb80c1006e0e7c6de891719ce28c45d440c195c200a408d92a7175e1b44756800a817f2b041d9842f1aa501ee56080df01ca2ddc3578029023602ec4708cc30f7e2bfc025810f003210bc03d40bb958203945bb8029023601cc3df8afe80d7013c025802902362d445d58ae5178a01ac05d80bf1606174c56293d1086e429a05fcae517562d44014811b07ca0ddc81b96731c622b1205dc04f178a2eac0148907121223647368ccb107202ec33d8e6a817701ac5b38bab0096174c3008ac480d71f4403590a50a3101ae5728b51006e0dac014811b2dba013c5e282ed175601ac4e08a1916062b141f486e11aad01ae014811b0fd20c6c26b404f809600a408d82db01be1f9407280bb0dae01ac5a88bab16f62b9450087dd2f420d840039693017e00dc027831b0c3a135c43a9311160639bc56240bf8052046c1428d3716065364039890480d70b6c06f80bf01761b5c014811b2f421f74005839300d502fe072802902362d1c5bb8adb00ba371445c89af11c6259c01b80dd1d6502ee16d80df01ca012c014811b01762d1c5bb8adb00ba2dec5ae8b791b8a22e44d788d911c6284c4b38af9006e174c51c40bb85b6012c05d8e6f0abe))) (q (q (ReplayFast.packedGroup 6 0x54c4759804101be01b40728b790e2a27ac00a8029023641d4003804f0ada00dc765883918822dd2036ceb303420172032cbfb1b9d017600a8065085e1fb402e80290236002c00a8ea5045101ae24280de80bb005401a801d00ba3bcc06e405d80f619ec03f803500520074003805d00d604949be806d002a033c06f80850236200c06e87cb13765a2c0d780f7222d01fe01a807b002a033c06f801900fe007400a80cf000a19ec74c407f806a007400a80cf01be001c0428029023641cc57f807f102501ee00a8035019e037c00e8007010a00a408d806d00f65d64a76807f8f9626ea03dc03500ba0054035865d015e5f341d8832880d700d400e8007002a0174014806a80db00d400e8007002a033c06f805d0052191400c812500d745cc3ee82eb073225ca002c015000a2d7407280658056037a027c0df01ca5582018c02b002900162178015000e001474f80830062457401fc065002900c60188b5f002a001c00283a50fba3a7c04189350daa013c00bc79b002d001600a8af7007e20f4420806b0fba00a408d80050bb6248a035c02902362bdc00a803f107a037c03989bb11c200c45af848106c21e5481a403f8052046c57b80150fb60ebc002403196c600540158031007e10bc003806b002a0e641b9914d0daa0124124406b807e00c4014811b000a2bdc33c879a809f0054014811b20ea00cc005403f809e172406f801500620d0c014811b00d600fc65283d3195901ae2178015009e00a408d8007000a2bdc032c1110069013e5b380df002a00c4014811b1de62dac01f83111c3e001c57b875900e626ec754403f8fa245740234031876e00540428029023600dc03d9075285a3f7c00380df1082111c40b89bb00e62bdc01980ef06124572015c0cf00690056015801505ba1f44023807f006e01ac014811b07ca10cc00a806d005602140188907135e26f46d195011cd218bc33687f7007d00c6035807f006e00ac1b1802902360f942198015010a024c027864900622af479e8c6500c900c600a804f0152037c4068fbd0056192c324809300fe00dc014811b0866238c03583630062366c1f288d9065a029480b81071cf601c426f8b7320fa22347e690f8809f0054049807f006e01ac1b180310052366c471811b202e03841f288d9065a02dc02780851ef234c44e183b310ca368c0cc8118812701ac049807f006e0d8c014811b07ca236421988e30062366c19680a50aea00ac00a80b11ae626ec4e1886512ea026477b85af10ae16a47f0409980fe00dc03583630052046c01583e51ae6270c4328da30332236447180311b36405c070832d016e5d7c0274093812600ac00a8def1715024e03f80370052046c04c8f79012626f204cc015101a02a47de87cf01bd024e03f803700d60d8c01880291b36238c88381fd11b2026408d83e50866013c00a80851ef234c44e1809310ca467a04cc07f006e00ac0358029023635cc4dd80730212037a049c6db0052046c1d98251039e3ad2042c02902361f443f4804680d700c400a8afb29d200aa00ac01500d61abc096406b802a43dc0278015005645345404065814639a200ac06d00ca00545a880b3085e00c40328af500520ce200ac06500622bd4014811b0d5e10bc00a80df01f2002a032c07f00da01ac357842f009e03e4423806480d701fc01b8029023610cc049809900d64a940424099812631fc01a806d003a1f3c423409380da00c40498b03013202ce36a842f05d502660188b0115ee01b4583807f006e00a408d8c4503622b4404c80df0166276c1f188c7006902ce036802b121239b4066916c813301fc01b8029023610cc01887e52d8223aa049c031005201fc6cd803702360f941b18093013202cc0358ae301760cb405b898e817700ac03688db1cda1a0441c8ae70e060cda059c07f006e0d8c014811b086600c46cd87d101f2037c3f280731406011a04cc07f006e01b401580290132046a049c07f006e01b40158029023608bc03580930133010467389dd034a02dc3c6409380fe00dc014811b07ca10cc036802b11be241c46c8a13019a15aa03fc07f0b5e02ec096407f812600ac05f807f16f615b4540407f885e039c05f809300da00a4003807f2d2602144f98285073e040c370408580622c0c014811b29b2241403980df01f201aa03fc007012601b4018802b0052046c04c856d0e1202cc06f88472d8231fc0428073120a24ec238807e8167024c2b68035006202cc72c8e7910bd039e05f806d006200a45e2809901ce5a7400340e780da338205fc42f009e0e7404986af020604b2049c0932a6102ee6c0804e812700c4015809304b902c63f484372055024e014804f00da024c217802b000e5b94014811b0fd200ac55c8b4516be5aacc02409980620262049c9ef085e211c73d803480db10bc014811b0062002c00382db01be0394014811b0fca00c4015806d15f22d1c0398437120a26ec848862f1a2e19140548137218101b603680310126026633c847a812701b48a6800700520b6c06f824d012501b6014811b05b6037c3f28031005610bc003804f0dca142401b8d9b044e024c26b806d2625024e018802b0052046c00c8a7901ce3efa027c42f01ba00c604c80bf0062024c02781be81275794018404f8062012433f8254806310bc04980bf01e2037c079804f000e) (ReplayFast.packedGroup 6 0x7d4bb482711436147a11bc38d1f5a0ae411b435d8cf2244a1aac38d1f5a503411b43538a3605da1a8c455057203fc9e397c500d20f64138834d8cfa072a1a4c45507b24ef4a0984a91e3251620f5c15d03d60d0615280688673242c6748628866f02cc03b87e7016e205467483370ea21dac07d850b01e2307219bc7e712161f8c40a4329907e0c864038805054a32a2043c2f7010d0c7e1be806c85ef02ec082c5f30105021e346810505ee01ec826868d020a01ec05781190e1e1c3438080e9010e0c4617f85c0800f03a400382ff861e0bfc2df430f82ee58ac01a42ffa1123afcb7d82da810f03a440583e30a3202ec0578d352786021c036819f00fe020c0d485c10d0a1a0c06442e180ee02a40969252835302bc03580050976612a0cfc0e9016614643f3868d017602dc2e085bf0106250427081770236032414282a100220acc342806b0b3e24a45fb89c305c203e4096886501f61222043c0b30a32041c0d48431088210fc07c808705fe26f2043c0e9015e021c10b806b033e24a2043c0bb015e01fcc25808700d50bfe03b837901d2236470493a305fe01fc18780878d0a1a0c0e593cf010e0b6a187c06b000a0c166a7808285ff02dc041821700d6001435986b122f613d210bc2170d0a50e434182850dc506a603b80bb020e03a405785190fce3cf44818c95102e067e322811b05b615340d440fb8346067c33740f180ee0d8407880df01f602fa17bc0af01461c0c02742218d0a1a0c1c896a127e6088217ac0af0e0a028a177c76519190bb65f480a906d602fa110c67904410bae369821f08d90b5e95b82d714e90b9e21382f485c70e3c3a64001862e0002001c70500050b763418384806b186401a42db8c2a00d2166c52b00690ae63188034855718e401a412b825600d2097c12f006904d609a8034854f149c01a42a58c6e00d2150c65500690a7e2968034850b194401a41cd8a4a00d20d7c52f00690626294803482c71c143f68753003a16543d0898110f610bc11681cd12fe3254409864b254206bc3768189051a058c73f42838fda007460442818fda00747a5427d8fda00744cd40458fda00746cc402180420112000c0010e9509de1b4846a84df1f8445a425d8d2e22ca0c9c3ef0325014618a805084af1aec04242558fca1072013c02709a5078601281e084a7019c4a5424d88ba4cf2125c38d0505092633c8656848f47fc3cb418587360612122c5f90a9d08d6bed854e846325340414229abe2013a113c64f00f507febb680ae83f3555428c41e7ac4a153a0e8d3e3015d06fe52e804e83633e9c05f41af8bfe02da0d0cfb1017d06767c080fa830b03dc9f9417da2060dec0bccb450bfe2d320bbc611006905ce30b803482bf4df401a41558c3600d207dc6c70cf2132c07d414b961602141bd8b58827b19f433f8698826f3de40bc89ba800b001486b4081800a0202047c005011d04b6002881c824b00142f1402f800a00ba08fc005134d046e00283888233001466f4117800a276208ac00508290136002804c822700146854111800a2932087c00502e5042e0028434820b00140824109800a5c9a081c0050fdd03e600291a881e70014bbe40f1800a54a2077c00509d903ae002951081cf0014a7140e5800a5232070c00525a9037e002861281bb001486540cf800a3d8a066c005146902fe0028aea817700145d840b7800a2832059c00516ad02c60028848815f00145e740a9800a2c92051c00517a902660028842812700144224085800a2f6a041c00516d901fe0028b9280f700145c04077800a2c22036c005159501ae0028bc680bb001436f404f800a2ef2025c253075a0122020d11708ba3e7201fc00509fd00ee48582c70bd900de00294e4803300649104033808629b2018c00506ea2c943c88b56805700145ed8bcf177a5df4b90401d806a001400e955b0fc20014adb8bda805309e4233895480332fc42ac84c7253e518c207938a802f352c01a40158822079a003d0830069001601a805d0052006401b8015074a021400e80cf000e037c0028baf002e20e45d68813137626fc7368679192600c200bc68100510016002805d005600a401980172dc900c600a80cf01be0074003802900ee5c4a014c0350062005c5c68037178a00545d58005003a033c00380df005257a433d8bc2805300c401b801d002a033c06f802b000a001c00b8b8d178a2eac0148bb70e2a05f472b87510d1201049d6803f128200ecb288c10808300ac00a805d074a019c3438efd0a6500fe015805d064200a49f486a0802f00dc00a805d00560e943ee92c50106005c01a8f6b007e197437081af0d1203aa00bc01500ba00ac1d287dd0066245c90480168033005402e83a50052191400c87dd0baa00d435e812480331914018801500320fcc0358015003201047de4031805600dc018822f0d5e012c370803f00b9012e00a981500b900c6357801500ba00ac1d28031085e01ec68180830fba01b402780d5023e404c025824b27de0a7a027c03700ba0054557804f181d01ee018805d0056001401a8f6b0bce2b02018c42f0d5e00dc00a805d00560e943ee8031007e1b82018c01500ba0e9435780310fb600dc08b95b90c020012036c03700ba005456e8d41009f1b6c1774041819e037a01bc0151d3e0172015c01500ba0e9417b80150056)) (q (ReplayFast.packedGroup 6 0x8c42ff8afe81d704e43468373024a04b41b0807706260d9c036842f03f203ac18387390e921cec393801d010a06b41c5808f027e01b405b8701045e04ac21d854f00e60fb494c87b91afa26ec7b089af02f6097c132826319d223642f68629110a229449881e30f1e02b42b7412b835a0c1c38084a7095e0f8c20487af1e5a3d842a789a90c8a047c6be8c9502ae096c743801122360012075c42f03f20dcc03b836700da0c4c09c8701024a04b41b080a3038e007404280bb013204ac0d581ad00221cc417d808f01d626a464a8f451bee0dac3228161048e15440bb40eb810a00743fa80eb07c610ec254412b838e10bc04c8085003a01dc09c8701025a0d8409589bb197e01cc3fa854f07c608fa095c1c7085e026405d8085003a028c0fc837300ee0c4c09c8125025a0d847a282af05f600441b58247095604ac223854f08124f1c3988551011e37dc32283988257454c40b80af0c8a1cc409582da86d71c04218843b22a62054674854f015e1d842f0862907da4a643dc8d7d0e62226c45f89af200604fc46c836a855f007425884af23fe0abc218843b102e10b4322815b05b50dae8458330838f1cbc21781c7086207e404787e7099a028c38080bb102a26fc736821b9b9e020a0e3c42f03f21cbc047812d06e601dc1b3806d19a206b4266841f01461c041b084ab094e1ff416f8f1702bb1f9c83f8813038e153a0abc1ab043603d41578c75032d04e6217905101060dcc828807706ce04e4051839103f21c04096836106d61cc4397801d010a02640ab8645053e05540ae817682af165409f856109020e4c3b081571d4e26a44d98c9512a63d1435b867682af187414f8423006a11fc0ab43939c96204c14f861d137601cc211854e86d70e4409c905101460dcc03b836703f204b41b0808f099a0e4c042816306d50e66218824702ed0e4e3f380a30b2a01b43808cd1035a0e4c69388148727334420f87430e0210c4223838b0956153c16f87fd0f4e071c8ce433b883e0cea09cc7010e721d2439d8727085e04e41c8d049017504e60fc808f024a04b4183837306aa00741b08077010a0d9c03681ad071604e4142867900d600148d18d6913764cfc30e80730a3605cc097854e871710c422384a7278e153a09cc11f00fe205c7b089bb07c60fb465f85df0a9e3a9c03d812f0c3a04e21c4c12f05b50e162cc833086ff192c324880f10221ea4b3a920b06da0b9a1bdc18902ed0dce1b98b1a86eb17fc054437381520d562ff8230861306ac7c042f58162202215fc6c5016909c633f826183960b6a11fc43b095508de0218371048108261598266840311342f6418f86ce01b20c6c18d02e502060409702808f2fdcb5290528027011c009803e80970c1c0258fd2809b17a4026892f3031021e33f834d0472057cbcc925b02a9005611f93c08027021c02780af0026063c04282f5002a153c33c800500d6021410081d500ee01cc4dd89292346302c08f84310152023609e808c8403203405f800b03765abc05441bb846e0d5200ac087009e19e40c7808505ea004c043804f002a02ec057870100d60014130807f023e612c4de88e303765cb42d0827100da02fc10083550151080610395a68377612c4dd887b197e26f470480b700ee0a0480a89c5115a249442c82010fce371c47f97ad041206ea100d84b137a382410085cb19f5098603580850e221c4c38085c9057e098405f42bf80d60efc2d787e7016e075403b867d057e19fc04f81cb06e626f44dd830912610dce3f388132346191421882db07b60ae49e343098e221c4c3f38cbf10f60a044e285bd117a16b425f84bd0f090afe03b87110e2616bc05b870112c632fc8b88281057e2714004800d110109862e480850fce0c24628826111450d9612d912484c316bc05b82bf0012003413042bf8fce31444df88130c964a848d1896310f60efc15f8133097e1bca184cdc71c260c2215fc3bf0fce02dc4b18c51197e21ec4df881323464a84322864b02661bcc6d5851b125e05dc02c8271050201da099c2bf026509863f385ad001e2274495820113ae52644b1864b0c9221ec1308628861307f40548455027a0d7a0c7c0e90026021c0278701031e202a009c08700260d94036808501d2109402741b38cf2013a009c087002a02ec05780b70e261c441ba87f10c4e152444488a906ca02cc2d780af0fce013c05d80b700da0c2403b867900d60dcc4de89bb11b224c4039854f2a26004c198832d0152037c33e81e3036603240e5838a86eb02bc0598087009e005405d836500da0c2403b8045135232541b58373a34624a421e80dc86d719e40354309901a02cc1848679017e01ac00282b7015203e41768c5486c71b641b14365820e033a00ac015019d0d8e0f984d10d590d062a78115062a387c03b42f785560d02153c1cb0169005600a8087009e00dc07b9470802b0bdc03d8363010e013c38080a9022a0c4c03b830901aa005404282f5085e024c5f880d989ca147c35481f501b108fe40382a52785034608a854f062a01dc1cb841b30a2025406881ed047e0a9c152830e86c700fc1b18087009e033c1b2854f022a0c541cb807721aa035429f4365819e5cb403b83130152464c01b4363819e021c02780e905720d8cb96807706a20c4c05443638a9e04549c6831500ed09c615c80ff00d2) (q (ReplayFast.packedGroup 6 0x36c03380eb01ea03147a286290a2214f439081df1bb503163439051025a005c0378085010601dc03289bb00e6153c34497e9039602d406480c481eb11343b7820d0ab903ae14089a9192a03ac22684a281d70a044d48c951e8a26bc7048e8f01b617f40758645140d03ae05b8817068a1a2435a868709e6143c04f84770cc9019ebea8bf91b85007e183801f0f8100b603780850ea21d6c3bc81c7035603d42a7843b054206b200fc06f010a0c1c03b9349005a019c2cd801f0a9e071c3a880ea803f0c1c21d80eb0eb61ecc00f40eb8dfe072433d8c1504a100b69a498250f661bfc0e482510cf600b2047c01700be0194092812d011e03ac08581311f021e0407a845902be06b2098c361025a0494032805f002e023c075810b0da60c1c3e0868302ae10ec09c86850261055e282816082730c1c33c843b0d0a004425393a7043a3f4a085c1ab1f022e5c34184a5093a1a140e583da81d704b4092806500be005c0479051002607e41b9854f02162e5c18480ea8217111c369830700ee20fc04281c707da1ee47b08751024219143e0826d201605cc2aa900681d704b4092806500be005c04786d3060e2e5c3e3982507763e049a48555032a0632047c1f920a20dcc03b8005011e153c0e39051002e04b40ab8084811f414400b812d024a0c1c1b0808f11ae0212047c1f920a200140358013011e01dc1b980bb0216013c1df87e70b920c4c05b8139137a26ec4988cbf10f6419414081f11d4e49a437685bd0b6603ac80688c50412057a09cc7e7102a24a41a2864501d6398c75340eb8c3a03aa085c7e70272258c4dd810b0d65071e03993468337188405d41138d0e072c1ef4017a0a202ec00b842f03f2044c82880830146017c1b98595033603940e382278d0202ba0e3c54f0dce1d540098eca8337044c828819b01d201ea0cdd0510209005e21781f90226414404180a3025a02ec0cd854f0816005c06241b5853e10ea00bc05f002d066e82880830b2a01ac3ac8373025a3b2c00981c50189044e217811283333b84138414d861a204c3ec8814822707e48288085003a028c1b980770626017c032812d024a0d8405d816700fe044c0a686450c9619240cd81b50c52113418689bd137626fc4718e0900e639b42a781991ad2004c340806b041a3cac1a741998146020c2ca861d0c42066403d41b5a0a201dc04281f9017600740cd80a30106165405b81b50c4e189428883fd0e3a26da0dac12d00be414403b808503f202ec092837300ca120400e816706c2044c0a6819b0146020c2ca80b7045e39fc38d871d0a220ffc1408ed1136226a47368c9506fd06b609a8196833706b4051414d8146020c05d8595010a007405b8149029a1874310862500f606d42888c5b135232546fb8813033602ba0dac0a3010602ec2ca8085003a05ac4dd89bf00e639b42a78199035b13340cdc75902f506663d08ff70f52004c02782df1dc216fc2e084e501a6032403493c704e5063e3b085f682d70c347a285f7102505360a486771a2225444a787610ebe32fc64a8c5b1d4e3d1419341498502189c3114113813202ec042801d0106028c1898107045e12040cc818f00a60ffc140819b029a05244d789b1135223644718e6d066206b4089816b02f613320d6c0a3192a0c3404185950c9201e446882e71b9a325418686490bfa22a4447871503c600240da80ed06fe0d3a0c7c0bb010a028c05b81070902063c336864b0c921adc3b0844d1ad21c6c38e88ec831f026405d80830146066404286751e6e02bc0b5817b8d0201aa0b5c01d0eb2044c40983e3137e12c473682df14f9059e2f3808282c315e4805415780be0ca2085c345102903ae33e827080bf0dcc02f836915fe0d5402fc42f0176020c02f80c58be6089a02fc12d024a019402f815703f2021403b836101d60c1c380837302161cac7ab81ad01a60e2c0b08f6107c60fb42a780ff0189058632280ff289605da085c12d024a019402f815703f202ec085808501d601dc05b801d04521c041b9808f0d1e255c4ae8e8f192a26c413783bd102500f6696803d0bad055e1838d23107e0cea085c06500be133c075810b02ae3d5c06980ff0b8d055e26780eb0106042c287842f00ca017c0ab808501d6023c03b82290e0207e43f3813912c6377416e806a82af059c2df406586e6206c0c7807680bf03ac114870106e604b482880770146020c21781f902ae023c3a384cd0fce017c05d859500c9055e0968125085e07e40759051010608a4380837302f6133c08585150316021405d8157197e4a720abc18b010a007403b831301461c041178481130226ec6e787ab02c23d143af816b0bda26bc46488d905ce0a1c1fe81df02ad05ee21781f901d641440418373014608a43808125045e04b4347895712ba256464a89b11302058405d816b814601dc05b84810b2a17cc3d5807b03160074042853d2faa0a044394065a3c6373c0328983130225fc0eb81df1d1e21ec64a868f0dda2e4429b8df682c3017c00e830c80bf017c3808761061a26fc7368dcf0175055e9838384827f075c29b405f8fce1fa4057854f1826017c0d682ab018904e64ac8cbf058904ae4de89bb137e3a3c43d8e6d1b661a442fa8b91187a1e8c3d08291155a0ad40db858f0a262442062c12f21ca05ac06281af006903ae1b980eb06d2) (ReplayFast.packedGroup 6 0x2a4047851903d6133405780130176028c0aec0831b9e03a44bf8c9502b9023e00d80a3009e14640f584cd015e02ec047824700f507ee02383950816115448092f9250e44c40c187bb04fd023e00d81eb0a3202bc074804f0176028c041808f0c8a39c2064c0c901cd07ae0ac803f003710bc00d418b802a0c4200dc05b1b9203a400d8425019d008680689e88037053c023801b0836008406785bb1b9104e6165940881230b5c04892b68257011c20d80d701d25b22072c35b0d1233d202bc04708aa44c200dc1eb00ae07ac072801b004204ac3f4800b03f6580c5f385ff049e2d9a095c0e500360084023812b02725a6c579931f0e06411c6f5412b83d60394010801b03f6580c0c58ddf16761c0c2ff812b1026191482996828317006c0c5802083f706145f341eb81ca006c0108ba9123a2f846378aff21fa2b845f38185049e2eaa0c5c0470273464c5f340e59b92062c00dc01b1d650326023840b08aa240478481fa803706fc0648021008e102c22a8901030644c40ac80e506c20aa420687bb04fe006c3ef85f081cb008402384552262096c48081590272060c2d787d31332267c4ac8e6d01ca085416786031cce2b1a072c04708aa102c1ca91bb0f76129cb018e2705be3d540724139975a24745608be115fe30f41c081388043053c6e481eb0042001a0f5c1eb04f637220f5c021019e041c00b87d31332265c64a8c1903d6090c00385f504e1090e06781070042005c3e98999132e325460c81eb02b2285c0ac80212b42008400b87d3019e041c6cd8999132e325460c81eb02b208bc12187e90489090e3e98999132e306464a88f122420c348a286290bfa225c45882ab048907ae58d891d166a2f9c2e4809a82b3062c06740218042053e49e8bae804300848df40578bfe2d92010c021019e011c02b807d008e3f1c4cc89591442053c2fa8286829f005c7e38999132e325443d8047081616bc10a80e91016098c38090fd1609015e067804700ae01f6b968dc880af008400b83bf0fa626644ac887b133e39b44cb8c9500ae011c03e85f50aad01f607482630bfe2da202bcbad123a2f846378aff25c230f434881b7016100860108ba9018a563a010c0cf04e6008402b8016804309cc067805700420314a004057808e102c03e90771c520f7c0f581128043033c13980570fa626641df8107008e031434080210f9217d41368af880431f4c4cb8c95224217d43e9899912b2349456d802115f1015e3e98997192a266468083bf020e011c24087ed163627e448e8ae100ae2bfc18981dd00421d7c2b48c910e2e0a6a02bc04702b23722010c7d3132e32541868c19133e218c736899912b2011c24087ed06260c2c0ee813b0bda31740a788f708060a4c43e805704861eac84d8517004101be0af806e84f709ec02342af8fce454c3aa843106ca30f210ac7d3132e32544cc887b15c22b9c3f38b9123d644842ff821485571fa483692cd202e0c6c223848a84e309c45bf406f80de0b6c09a8010854b2cdc597884f165909ce157804708160aac1528c1300d209d4180827302250abe023840b10165b24211829f0df210ec89840c5808e102c07480c507125b22154c1c103410a1e1438b7884e333c41384291808e106c94b428796fa2be42ab948484e32df423c915284db2c545bd90611fc244e4597855715b5098e6fb8b910c8a0d4a101cdf722a619142188177183e60e2075c5110b6603ac31488ab068e080c0f1425f8c92192c12f4105820a01ea00ac67f0cfa04f40e5801504c2057c233944c802b00544008086845308a416b815e84bf01e407d88d1041108a695b80f703fa519c2ee4047808e08a401f4251924e44f2123d829010508fe07c8e86846321ec4ac8db3227a2e42114c0471b9100569e0801505563342104c48d24ca12220dec1bd041d034e3e989991a0225642f684ef13d249d4069917a833f0774800417390e221f43d1413992da1f4a058cdf722a61d542b3818102e5011e21780470cf6001c02382d501621ce409c8046831b22f42854157862e131209cc0e909b5011e2178046813b0bf404e40d387ea21f2023c047019303a42e081790b7d011e116803701d2023c150815f01921914023804f002602bc0ab89bd1d1e033c09c807701d217042df80d3099e063434a83e32786077c29a819e82af02bc3f38813102e0014218943901f10326074841304f202c40ab872903124f12023c0470fce07fa023c13902fa00dc074808f0c8a033c2e085bf01a606349e184e101921a140238cf11d5d07e60c482d1006907262e28941006906b60d585c482e704cc61e413982e604e4862863b0822062418782a882e705cc09cc0e9085e04e44058729016216d209cc42f01d204e42e041ab806a422416d413981d2035c09c82fe831b0bd4691880a827304e469a417992820c3a0b9c411000d0586343873f067d055e3ad93ae8273202469180b082630dbcafa412d82f202ca092c2ed0aa602ca085cf1d180e2f7a080c0a5018503ae21c82c0818b03a440596c90e6a04bc211857f08761cda047c9ab02ed01be14f817680cb1154111835706be0e5c080405f8db2308a016c6f10dda1da4291401f8d121a1c4104017806e10bc8288361025a0494032805f002e023c340806b00de021400e81f9010601dc05b8373017600b400f86d90452))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c5e48bb317be1f4c4cc899f132e2564680887b18a2325460c86cf009a00345f385c902ea1f349d9818b077e05ac59391450bc217a403c900d125e231413381970dce0b440e2868f097216b405380ab217e0ee41f1843121ca0f7404f8279035e057c0aa41c5802a1f4c4cb8c95133e3144367804d18321f348a285e912ee178447c888b1332256468093b30e4a0154201832d033b180ca894197800e00545ef8bd12a860f3c25e8daa82d7001c0b58bc88317001c00a8bc90fa626644ac8d0102ea1f349d9899f18a2265c64a804d0d9e30644788bb31682448c2f08079113623140c58b272c464b3480b91a3041613220c5c007002a2f243e98997192a267c62886cf009a2ecc89185e102ea172411785af0686403408e84f117ee274a0c3c007002a2f2436785fd116217a44978bd12a8613520bac015000e2f243e989991fc2243c5a08313164e05ae1ca84550fbe4ef40fe8cdd0d0e550a006c007007a1f4c4cf89991a0225645858a1109021e7c06485af15da585c12b800b29ce3d942a2829b06262c9c5f3800d02bb0b44be28151857207e20a0c0151e25030600a87d3132e32544cf8c51009a26647d58959197e025c4d18865018205d4220903102820822060c0150d9e0134068807907f6234469f8e44812f005439087f5052e1a42006c00717a2388438686931422218c62883cf096a00340c3403d885e08b401e91030192039404b86810b5e46fc00380150f3e5384117946504fa1f4c0a886251332267c4cb862712b232fc0398e6d192a430c62d91210b66016428888d1125e0b9c11887ab16a619ac0b580c082a3001c00a879f29c209f43e9899912b232fc86181192a39025e8df9103007a03943e9899912b21c5404b40c1967646ec590409d9832030201ec03d00b5010e0fe80ab24f100f60a7800702a2010c04986d317ce033c696803d0a0a057c3c0809c81fb1b4c10f80fd1f020bac04e8010826b2d3458d843d105503f609a80fd054211a4298819682a3001c00a8043220605445df8b4f02ba33ac603415d800e046c5df4151a20605440724043a37e010c88180e502ba2ebc5f3811b0fa6005450486af1332265c65f8073192a306429e97d505023a9c59e85110c3a46ec5918f4504ee130c42a8bcd086201bc3c4827922350576369801b17ce05742ff80cf162600f4696864502be140c09b821d0d0a079c02581cb274e08e20aec0c90b5e27e43e9899905623e3a072c0072b6d010e881804300162cdc0038bbf02362ea43e98997192a30645f38b650d022ee40728159800e00545df87d3133232fc3fa83fd132e325443d8e470c4e18944fe80950a0211845f140e5802a0c2c30280e51639010e8818be70086054608d87d31332256404bce210361010e003800b2206585c12b80070fa626646808b41142212043408bd10e1a0a6c1898b272326274a006c007142212041898157164e23348c98acd00863e9414a8a6c8003077404b82f30476084c00680011f4a0a7209cc15102a60cca095c01518161bb4146840082371a04112411982a61a442a182970d7103a60ef8dd881cb464c56140d1802a0b4a064cdc9007d006e1ca801a818b0b64a1b405d9582464c59a401b8036012410f819d08be3572026c0150ede5f0a023c01507fe43bc722401d800e02a428c8085016e03e43f580b280370c1c3698d8a802b0074003c01501ca09ec00a80e50842005407280c5008e106c02e80e90036028c697880b002602bc0278519000e1f9c3aa804d0406073c4dd8d4310f612641b286ec818b011c82680d0811f038c0ed404d9bc21a4454682ae802b032408c804d0cf60134064851901ca02ec00a80a9002602bc04780a3099a0572026c0c901ca013408d80c501cd046e0648077009a02fc027851901ca02ec057808f014613343c9808281cb00fc064c05d00350256324876919fd015e759983717ee03dc1cb82592085005602e801500ae011c04a81f503da0e3420d804d05ee0d7440587430592033200ac42f00ae006c06480e500fe006c02680e7008e115410b801481cb006c28c80c9015e004c05d80a32372020a02bc42f0036013c02680bb0146011c28c8057083602540e780e5099a004c0578de125763a1c03f843108de04e4bd340e58036015c0268047012a0e34c288681023601fc0ac809101c9046e0958ffe80af006c28c804f009a02fc051807701ce015c12d81eb099a02bc3f38e67151a30f2064c01b01920136026805d80ba011a026c04d003601fc041801b0bce02ea068c01b0231023e8268046809b011c026805d907e0c843a08d2305ee35fa026c04d0522006c08c851900ba004c05784cd011e006c02780bb0146020c0688dcf0236260428d887b1721034602780a31ce2020a047c01b00ba004c08c80bb0146013c28c84cd00f648bc041405d808e071400d804d017601ec340801b009e01ac05180470836046428c87590106017491787011016023c9df82f6811f011c20d880b07420bdc18081ef051d0136217808f003614640f584cd015e004c05d80770146011c10a867900d6062c03d81fb2326020c2a780d1009907ee00d80af0cf201ac28c84cd002602ec05181fb0a9e0c54041804d8fce036c6e78983130225fc144893110f632542d38e1b224601320c5c08f03d619e4074818a842b006c05d81050036) (ReplayFast.packedGroup 6 0x4340d34001885e001c00a803d000208b4adc88030fa626644cb8cbf10f6325460c800917922f1402e80730a7a0a0438a827d22423a2c3fa861d07c6098c5e1800d00de2f9a006c01501160acc13c905f189a0c2c58f4009802a001c01e80010fa626644ac8d3d134621944cb8c95133e314473688032b7208b4367804d00123ba448585ed0bfa22c4006964f17ae33fc7f888150d6605cc32294af199e10f406983f520a606f481b8c0e801b005465f853d05022252004c007002a0004116803d0fa6265c64a899f18a201343678e6d1332200cadc84810012593c5eb8cff102a212c32585ed0bd22324490800d077e22641899139121e447c2e7400d802a001c01e80010fa6267c6288997192a08b4367804d2b7203242d788030012593c67f864b0bc2191ca5786b3102a539c745822f02ea111c0104009802a001c11687d3132e32544cf8c511332256469e8c19197e56e4039853d0502143474580d1061614845f391932bc5000601e979d002a001c00080c90b5e1f4c4cc8959197e34f40048bdf161a2ed45ad807305020174022810b16861874168803505b606bc14f800d02be00443338195299a0afa006c00713322f7c0398b4307ee459413c8b2907c210c40504009800e00543e98997192a267c6288999197e25640048b0b15fe2bd404b890b055a0342004c0070f3e00345d98b59004e00245f34027802a1f4c4cb8c95133e314402686cf121617b44648629126e17f44d18865133234044ac805300aa0fd40d1928303ba3884349832b0e4a055c25a8ddc801300543e98997192a267c628804d0d9e242c3148887134621944cc8d0112b216bc00481df276646c494283190ba2499a004c0150fa6265c64a899f18a20134367890b0c52221c4cc8d010b5e180c0138009018646da013c007002a2b342e487d3132e32544cf8c51009a1b3c31488870bfa30644d089990b5e009c3e69513027600a421e881509b20ee2014c007164e44d408e4027802a001c2888959121e0c4c18c8157164e09740138bf70a7613c4260400d97ce1e7c01485af001900a600a87d31332340465f828107fe2d3472280c103ba04e2006c7d3133232fc4ac8097132e32544cf8c5119ee03440068b4d088221e2006c015000e1f4c4cc8cbf12b2025c7d585b3118a15244448997183232544cf8c5101a20c2c2858073009a3404325890b19fe205c4948b5316562c443a8843104d61a24006807515ae0b4401483db215205a4037400d802a001c0398b2b1622243c0ab82d109661b143214001807a03240068001013e011c5da94b30fa626640398b4312b234f44cb8c19133e3144431818b038a076c577802f165211540cb8d8717a607f43b38cdc805f3d1c106802e83b7077461341c5800e00543e98999121e256465f80970502017402c892f0b6625f44628549122a142c039899f18a221ec2d781c51e3a2f4c7c28691097213740eb82ef1059071600a87d31332243c4448b43132e30644cf8c511a0225643cf85af0dce09ac03a8aef032e2ca40cf843108760d1c1dc8561041602ac3b98f2f0cc9065e22a819683170c4c594860323262b3a02ec0150e3e18947234047802a1f4c4cc807312b232fc04b8d3d132e32544cf8c511a0203242d78fab0d9e49cc023828101a215242d985bd0a16192c7a288891162247c462892904d62f9c2e4805d00ea40341078d47097a17fc27e40758f9a04ec0c5951280bb005406487d3007a26644ac8d3d197e025c0398fab132e32544cf8c510d9e49cc023828101a2192c7a2881717ce17242188549123e22c448781570966017411781bd1a8e13c42798e7d0d1e08940cf96371b35017600a80c9102e10c402e8075033f0b440a8911c80eb089487e832e80bb366c8219508808f00543e9899f18a2265c64a927313323eac0398959197e025c60c8d010b5e0ac459a8bad17ce01d4023890f01a216cc285830b118a2c6c135805d08aa062c5708197872a1a1c3ef418b83ba5e543498dd7097218aa03ac0150fa626640398b3512b232fc04b8997192a267c628886306262c6c0c583ff00ea39120c5c313163601cc59a845524e63eac240879f0a9216cc0ab88d109660bcc344869923220d7c0cf8ae0813f005457f8001007a1f4c4cc89591a7a32fc006848129da027c672862715e602243fb83e302d70b441ed82390876057c076c29f02a9027e00a8aff161a1f4c4cc8959197e025c4cb8c95133e3144068864b224633fc579934f002a3eac57f80d108023d147228af100eb187401cc06f05a24592000c00d007a2f2c6ba8001019216bc01e8b0317ce2eac00a807316721724240879f0fa6265c64a8c19007209dc58f91932ba500e600a8cbf0a7a2804bea82810b7a01cc28889790a1640343e98997192a249445e887b12b2099c04f80750e163e0c542802d007221b204fc015197e14f450097d5050216f40398511201a22bc2a48889013e08443e989971832325447e888d0f9a130c42a8451069602ac30180ec813f1f340ce813a800303242d7803d16062f9c5d58015140212043cf87d3133232fc03997d5050214f459c854900022b944878a010626055c58f84b3072a11543ef4001802a1f4c4cc8cbf2faa14f41408549122a144446588af132e32544cf88631a0225640008313121d0036003801509021e7c01e80c90b5e)) (q (ReplayFast.packedGroup 6 0x2a407c82e11e7a040200ec79f01661464042824304820074115818b02fe02fc4d789b503be3824432804d0bda2324178928322ae069421880f9274a01b200ec79f0166146404280b70e421c7c032864502a20b4416d81550c3a03fc14f910100d226bc4da90a91c1221942188109009a007412f40658e3e1c8438082410486613409f803b01f618a43a8850b008605244da858b10ca1f0a021c1952faa0a042884021804200da016c04f00ee0214064807f012a003405794ff016e045cbea82810a1600b44de89bb1d1e2a140eb832510b205a2016c085009e5f5403b80c9012a003405794ff016e0a042858925022e0f8c11e813f008610c428080a902da006ca1b8065017e0f640e5844504b612cc4ab896b0059025608d8084804f146403b8085026e002c00d80a8801b009c753861d0019009e4d48c95021a10c40cf400980ee02142a780090e161d8c013402180020214027802101461c5404c80ef0a3202ec03b80b7012a153c05380bf03ba05fc1f183fd07fe1a0405784cd1cce37844ac810f130202a40ae877e821f11548c9943707b2060c0a284ac814f013c05d80ef012a153c04280a30e2a146405b91bb0152029c05784cd29fe043c0ae8df70c92012c041859500ce083c1ff850a821f53fc38a89bd137626fc6f08e8f1cda1a3c6e781f8814f46ec0548313045e021438a84810a3202ec04180a7021e26bc4d889a911c603a47368c95033a373c6e682730ebe0db4131410f9d4e187403740a7843a1e2422b82792231025604280a30e2a146403989810d02133410d404b8fc617b4226813a80870574280813f027619241004033a322093493740218b92000428c80bb009e0324010806b012a004c05780a7000201dc0278085016e032401989af13523a3c4718445150a1a3c05f81cf03ae006c054831302e612e436985c90b5e003c021804a806700040278077010a53fc05b97d51d560a042d980590c3a2344497810f150a255c4af8e8f192a25ac45d8083006602a4189826f02e604fc61d8649097e148a019c79f0902000400d9193017e00cc036410f839e077405f86d30096087410c815f0d060982053c0010a3201dc0278085016e03242d7854f021e0c541f6929902fe26bc0eb8e8f02ea1a3c05384b9001d025600080c9009e00840bd4015802a02520a6c015029903d600a80f484e7005418640db802a036a058c015016100b600a802c8297005419c4007800e052a138c0071d1500ee00a803a8057001c015409b802a026a136c01508c9045e003811681130054044426b802a391a131c01505cd097600a8c9880c700540314259802a120a12bc0152229093e00a830a848f00541e44245802a1b3a121c0152541081600a820484830054485423b802a381a118c00714a908ae00a8e3a843f001c6674217800e457210ac0151c89084e00a82c684230054115420f802a26da106c01518f5080e003956083fb001cadc41fb800e27da0fcc01510d907be00a903083db005475841eb800e550a077c00701dd078e00394e083b70054b3841c5802a54720dec0072c3506d600a9120835f005485741a7802a19c20d1c0150575067600a9144832f005462d4195802a14f20c5c015180d060600a8ce882eb00544984173802a24320b4c015121d057600a8f4482b3005468b4143802a356a09fc015102504ee00a88148273001c5e8410d802a205a04cc0070131024e00380928217001c5934085800e0212076c00716b1034e0038acc8187001c5eb40bd800e2f22050c0071765027e0038bde8117005461e4079800e10aa03ac0150fe5015600a86ec80a700543754047802a1fd201cc00715d900be0038b408043001c00a8519017601dc04280b70d5e008400980af000a53fc013802f135e26c44d48e8f1c1225c464a8f830d2230ec376804d027e204a017d4ff2faa3aac140861d0b66144446280290c8a192432581770c52146c99f8c3b05865d444b74029802a24a4a4c89bb21465a32013c015062a01cc1f681c71d82258c4dd817f0d9e371c026912303ae27a2010c519017616bc37380090023067c168843b050a03b2004c007002a01dc04280b70a9e0c5403983ed12c626ec367804d224617f403c86291112231400480110fea043c0bf89af1352400c49888ef2c7e050ca894011802a0fb418a872100220a0431389a9316a1834477814310c100260038015010a01dc2a783ed016e002400887f5021e05fc4d780b903be3a3c12e40118e420c72004c01507da0c5431380bd316900062178001160200f45db800917762f04ac48ba9000e005464c8bbf0fa6265c64a88130302266465f8c5b133e314473692a1050211d49388be2801310bc004400d85a2067c0da80348013001c0008bbf0012547c01e8b0117ce2d3c5d48007002a2efc5e08e45001a18741e283d7166e00e458e400997ce00045d4800700022f045df803d0fa62c044cc8073166e03242e484810f3e00340ae8008801b001c00a8bbf178242545dc822519fe192c0ac4009800e00045df87d3133232fc01e8bb7160203242d78b1d23a200241fe8f2d05323172004c015000e2efc3e98999121e265c64a92a108e630648a285e1201a17b444f8629114e221c65f82811342254c4cf8c5110c634045f1885d0c4a3a9c2a0800903c6067469c4009a072081c12086770696) (ReplayFast.packedGroup 6 0x19fc015861d1cca624a015cd330b81009e12e80c2802310bc001c0e50022001c116867b004e2eac5d68003175d009e00385ff03fe2d9c0018b6a8023001c11681fd0bfe085a006c1c1063e01da003c02b0d5e004400b800d02fa001c05980f301e201dc1bb83790eea1df47c080bf01c201b400985191aba0614218801b823e3d82006c42f005619e40198519002200ac00b801b034201dc1be806d017602141a180c9009e03740ee80270a9e464c04a800d015e2a145fc802c8067004401580170036411c881402b885e00dc025851900d600ac019801106c2005c03b806d06fa02fc1bc80b3060e1b6405d8085008a08d4020807b0c4201440e78d6e8083021403989bb2246090c1f6831500da17242d7867b015e004c02491a3008e16c42188449135e073c6ff85fd11b205d419884b3017221da019c04b00ee004400b8041007d00ae025806b0a3201dc00880170192013c0208077002201b41bc80b306fa02fc2d780bb016e02142e480170686020c021854f08aa00cc0158dff050a0b349e382b902ed010e06d831500e60fb44b189bb009a448c31485e1117e010c4d789a911b205d4477900d023a27a427a8dc7017202b419881df03b501068298bf70b060d0c05d8519020e0374042836102be010406f80b3017e4be42cf85bf0a9e1874996404181ee464c020854e80b732fc672912301a1012e067801102fa005c07b90532326057c0be8017222e01048238af2802310bc008403b997e21ec03a80530c3a0d4a008c0110cf20022008c011007e00446e4402b88aa464c062401d8d96468a008c0090076021405b80770a3202ec035801d017e002c2a780110166012c05480810055012e1038232802300ec0048077003a002c05d85190022059c03f40118a9e01ac05d8077016e021400880af0026001402589bd1376382465f887b0d6641940328f0300a9012e2a780bb010a172403b80b7001216bc025808d0151007605d851900b602cc00e80ab0a9d00ae03f867b015e004c015984a815702cc0358519010a19ec0578013000a062c4d889a912e2325402989290a3619140aa867f069900760428073086e26ec0ac801c80b701ac05d8519016e021402d83bf015601fc08f867b015e004c002984b137632fc8328065117a00a2055c05b077e01ac05d80b7010a16bc2e48045015219ec18980af0026001402589bd1376238c0ba8cbf10f60a040f8906500ca01540298059117a12fc851887f01560d2a025c313048605748d1804b089a178403289af136223640ba8971201a0154099828b07fa0caa032c28103e2019202dc06b017602142a780731376016c03f984b00e319ec057405b8a9e021403989bb224601ac12183ed068216bc2e4867b015e004c002892923464a640e38431089226bc05480dd0bd223640ba8dff207e12cc43f403b80121e7c038805b0076027c5da8b0d16b62bbca9783f724be0854313862517ce027c5ad8999197e062c4cb8c19133e31446808bcb15de0fdc50a868d01022dc45948313259207640b881d30e460bbc075403b97ce01c4005805b007600240588aff014227e45a68ae124be33dc0408134816301c4005805b007600243e9867b132e325404081ff0bfe5b4a040c67f0cfa04f404082a68077002401796c11656278459c8b3515aa497c10a8999133e265c313814118a2325411d857d0075016e02d8be6814f03fc034405b80b601c4005848103ce00440538bab175a2b843e9899f132e314464a826c814f12040f380110fa6265c64a899f18a207fc2ff81b104da2d9a046d19308aa19fc1a8867d027a0984507903b1e1a057a038d10301ca002403880930546079c046867b0162139433d86d9304a0c0c053806880e3440c03880e4814b180c069407197ce002403883070db219ec05284e509c6631402480a70e9219fcc1284e309ca4f1c05381cb07b601a424c82f881631d24053c12f01fe06aa052c009011b112c067406181fe0182038c2a32c490196832850a80c30ae4034404588aa023201dc67b167500ae6b2818a804311541ec4009885e0006000804f0042002407780b30a320214079807701460a0c4d48c950056047c09f8681099900ae04285190e2a05fc0eb8283135e03a44d48c95017626c44b88e6d0b9200740588226801300840498001010a03cc0598519017601dc02780b70012047c03f802b00d600ec02289ba807701ac03f80b30a3202ec0428159086203e401d822b017e3bbc1cd80cc80771a04009402b805626f44dd89c31c1232fc43297ad00861604314843f0ede45e49b7402b8f3e090c12081430426019401d85fd0456062c0bf88c9135e26d40ef81d705e23824432811d091e13e43d280fb02ae16ac31281ae801300840498001010a03cc05d8009008a26ec0154045997e045c113402b800202ec010809300121724059851900ee013c042801d0a9e1a0400980af0456062ca7f80bf136a219404180fd00ce03e419b401d8482021405b831500e639a421b862f11c224142b9905b00c2037405280708013000404280f30166146403b804f019216bc0358009077e007400980af000a00ac0c5817f29fe30a472089af1352075c7048c95009a14dc494401d810a03cc059851900ee02dc2d7801d137a26ec4e188d911c632fc43281952faa0a0402285bd0c3a222c03782d122ca))) (q (q (ReplayFast.packedGroup 6 0xe3c000405d885e017200fc00101aa014400c85c10aa6007a02ec0510082024c6e48001000e017402880d517e2488406c80ff0e91017600083a703e6101a020cdc900820002028c00100fa001a019c001080a05aa003c42f000e00cc028401180020044026cefd000100be00082191b3d001e0038be680570004369941f282a45bc0c8857b04424d72003c0010056013400383610086079482082d722de363c07b8cc5005d00ae0158be6809b00cc026805080b703b41b7810a80a3001c098812c809b00cc0268be70002001c0f282d714ea363c829404d8066001c02680ed070e372400c80d2809b372400080331c3e2f9c0038009044a0064a0d81d1070e2b1456795ed1569006600c8000809707340bb403380662f9a024c0011dfa0ae42df817903850116000801d008348845f882b9244d00f6000926f049500ce003802b2ea6372401280ce8057000406780f71ca2414c2c185d8800f001c07240238a161b2c01e401580020e34124401185720b92003c0070cf210bc0118011006635d41128959197e011c15283e7168a2d3c4278b468023001c011803309021f4c4cc8cbf12b2004412c82250fa6266465f804707de0fc44ac90c3132e325411894872afe07ec42781190a860054891802b0a1500f63f1813a8073530c000403399d6000401180890c3a48840674011844a430c044804702a62cdc2a18010805f000453a92b70446343c063959a80471a04003401f8c3a09aa003c42f000d00460018b37012e1002003cdc90022027c00f81bd01da001c011810b0cf607ac64b81388047000404f80bd1c3e00e492f8997192a468c01140119b92007c008800116862d6c12a861d0221004600f8033005e277c003868d0fa6265c64a91a3027619ec093816500222d4a019cb3916a25a4c5d583e7078a069c996402f8002001c15b80ce805b06ec000402b83261f8c78d401f9b92001c067801d80020e8c3bd401184ba1f4c12a8999132e268c0088cbf192a219492391a323b6151c3914011886e07ba006c0010572062418783cd0679001e5f380071b91002e0fe85f50405001e2e4800b001a001c3e9899912b234f44cb8c19133e314465f8011003a2f2c5948bb523be2bbc7b6831b00ba339487d8e13186e14442b8884c803b1f4c4cc89591a7a265c60c8c95133e314400e8bb715c6413c58e401d997e5f6400e8bab163e0f4402e8ce522460c6c12b86490cdd007665f97d900b62b848278b1a802300043e9899912b234f44cb8c95133e314459c8b0f16862b5459a8b3721f6057412188950c4e08541f183fb1656530ca84400d805e027c050810b0fa626644cb8c951832180c04d4007845e0034003800107ce002c24089df0fa609544cc8997134607bc30e8959197e32544328d3d248e121c24491db0a8e14440d18110801b002c00e800d0002002c5a88b4f16b6506c4f28b1124420c6c30e802d07e20852006c001004a0e8400587d31332267c4cb8c510022256469e81bf192a0032008c001074208b437387d31332256469e8997183232544788cbf003e2edc5d48b1d02de090c891831b259a405c22386290416444444b88bf0021007e00086e70b5e00ac1f1801e805b1f4c4cc8cbf2fb2265c60c8c95133e314402d80d1033a2c6a015c7d3133232fcbec8997183232544cf8c5111e2085402385470e2a00ac672805b0b660f4458f897d0c920c6c12b8771181500ae58d86b9028e3baa012c7f9000100765958b3913c22c3c5a18b35166e1f4c4cc899f132e256465f8c51192a025c122815d112a189c10a808907c6006e00083a1003d002e00580bd013e02843e9899f132e314464a804d0036005c052401b813e00bc3e98997192a448c4cf8c51133221ec1a1822f030e00240008efd049a0ae40af837a8017002c06780178002024461a400b845e1f4c4cc8cbf00161204003924700120892005c7d31332265c64a899f18a200040058017283608a45a840178002256469e8cbf071e3bf412685350572057c1bd8225001a011c5db8bc117720fc41f78245003900360008cbf12b2324c5e18bd3175a025c02d400b80020e3c5958b371dfa093464982b902be0dec59d400980020e3c34386890e7e007c34c82e3016a056c03c400784e22ce44f08b43166e1e7c0604003864600060038001000600340428077016603cc051800906c2005c06f8379017e01b40c2842f1dde1464218800b009e1c5400d400980160022011c67b02710036000817d0065002e33c8003885e001c00180ef017601ac00380230145000600086790049000621780370016146404280070146013c38a80250176000400b807701061654015800d017e46ec340854f099a0fb4107402b804a000400b800b030a464c0734025885e002c0358007005603ba000c42f000219e4012402b800e002c05180bb0047008c04240258016021400380a3017601ac00080238106058c038401184d2018a005c0e5085e2f9c022800b0022005c82395870551004688180cf008a002c11687d3002200f44cc8997197e340464a8c190092008c02580252496093c020802b16ee00b40c7814d19221c147c7404b800e053a024d19303cd01160088033002e010e0c280ce8083065c14081b50c5256942884033802219e401e402596360dd45894023804600946af402d832e08440f685108057) (ReplayFast.packedGroup 6 0xdc422397d919ca00444de8e8f11c605d4542868f1baa12e4047401180f2111c0c0815d0045003600580150001002e03880070176153c28c800500da000400580b3001a00c404a9386801b0004021802a80170004032802f00210016217800500130174000400580e2001c00280450012049405485190166153c21b83e70002046c9238f611352027408f4009800e01c42a7804501761464059810700020d0c06e811b265d001602280188007001c04a8001885e0004a988003003e001c28c854f001a02cc000807f00d6001473489bd1c12001c1824005800e1464001867b00090006038800700061464004800b0cf6004c002800100be01ec07c819b1ad10006003851900060024005867b000a02bc0358001017e020411f95050151002e00380090166153c00580208013001c0048519001a01dc01980af0026001400bc0bb000e01c403d862124d2006c6b4400d800e002428c806b0a9e002c0578013000a02ec003807900e201ec31092691ad226c44d48971192a01541218265078e1d5c3c781ae801719ec0014009800e000c00e80bb00da001c0388003005a146403580090cf602bc0098005001a35a475384311362035c4b8800a801b01c403c83bf090218743138625001a26ec65f887b008e015414680c0801b24a43228198801301c4003800301aa02fc054837100d6081c24085190f3e153c08a84471f76083447088e511c61db43b78cbf11e2218c4de91112246217411b80828007002400195308013001c28c8009000601fc0668007011a02ec030808305a206a2001c071000e005c03680030166009405f8383009e146403582052c4202ec00483bf006a001c038807900d614640578013000a003422083590c9635a40a980290c4a0632006c00700e214640028013015e01ac0278027011200344d789b10c923a3c4b886291f060944029402780e201e431386250b66144446286290c9200a2012c007045e000c059801700da02ec0d280090f3e009401880f9004e00d6028803e804f001c03880790a3201ac0578013000a378c8d18d6902a60fe44dd89c30c4a16cc43d886511a2015424682b504110096004801700c64be40af8eb3000e01c4004806b0a3201440578013000a00ec4b189bb1b8e16dc7434017800e002400180b30a32009401f8007017e01ac00b8051015200147404025800e000c00c803e8013001c03c8071000602cc2a780210a3210dc1f3806b009e02ec01f8009017e5884102802500da2a54a8681a50706241c48282471d1e32fc2a1885a804b01c4003854f0a32009408f932d0c3a02b2012c00700e202fc00b80ad020618741744021800e01c428c8013000a4ce2004c0070a3202ec0278019004200240664021800e01c403c806d0166153c21b80a9022a00c498893871ff6241c48185470e42189c4718c950a2210640a5400d800e01c428c80af000a4cca001c00700e2146405d800d000601ec31080211376177c65f807f00660222010c00700ee0084168803300fa01cc03f4021800e01c403580af0026001404491a3003726c4218897107b2002e12d80548007001c00680bb09021464035800b0152006c05f805b015e33bc70489bd000e01e4038804f135e5f544b780af0026001404481170c4e000a00dc0410019002e058807708aa50dc0058020801b001c05d800d000e0412006c007004a0454054854f01761464035800d017e006c022806c8037001c0388079009e03d4103844706e2273410688e111c61db44ac8cbf137a43ecbea8ce5224619ba006c025006e001c0388079045e16bc28c854f0152111c035804f0b9200340578013000a468c6b480271375003600380650152153c027804d0572062401a801b001a04841f1895711de3baa012c0252a62015c012c007017614640128083019e001c01c8017018e01d403f81f70d1206a2012c093009a0ae40128049049a057c025803c80f3001c05b4071800e021202fc67f0cfa04f40e580b501921d2402f835d00f2021a02fc05f09ce06aa000c0710db200040f48749012202aa00fc0df01a2007c2e2407388620562037c68501b21a0c0e581ac80bb036434286830396018202dc07701ca0382028c15105a2028411c83df00de09d4053402180ee008471480d28083036c0084027997e011c0a989590d22025c2a180c50b7a40340dc8168800f001c067400b8306026a003c00b0082001c21780270cf202f2013c00b00a2087c04f805b00ba009a003cdc9000e032c05082b90159002e6e4808d000e002c056801f857203fc055807300d1002e00f800a80c3030c03081c8803f02342e085c30d060ae4274400b97ce37240058007011a037c2e1400b803e0174217800a803f014402e8007011a006400b85c10b86007c2ac81e3014202ac072ce290d12044a001c003025500061b1800080bf017c00040e182c2000206fc4d10001036e091800081b32ccc00040d7a24a000206ac1d50001034ea65800081a3355400040cb8b760002064c0cb0001031e61a8000818b000c0f040c384a60002060c003080102e6649800081635cb400040ada4420002055c51f00010296a0f80008143103c000409b91060002049c38d0001024606b8000811b0354000407d981a000203cc335000101de202800080eb105c000407383ea0002038c1f3000101961d0800080c7)) (q (ReplayFast.packedGroup 4 0x34000800700160044007854f00ee146426680170012001c007805d0a9d003e006807100f2002c001800700220004027800501521464266907f088e26ec15e8d6926d232fc25f8539038a5f641f88059125e148c2b18eca800b002433c80090026003c0029530801f0004006800b0012004400380710026001403d8015016614642668019017e02940078431050a00ecc0940198002003400180710022001c0278519099a318c4c08cbf246a02ea00ac00d0002024c009807701320d22009c0130cf20022009c00b00e2001c000800d0a9e14642668013267202ca009c00d000e0004001801100e2024c0278519099a02ec04185951fee02e44c04011801a07fa007c009000e0424052400d8d020022005c00300e200240038715036500262178007000601c40358083001202bc0b180ba80130004003867b01dd000e000800701450006003803f000219e4217800900050016340868500de036434182b901fe072c06180688007001c038854f0a32001403680010176002c05f800301660e0c08d93868007001c00580bf0176153c28c800500da003405483710006383403f4003800e01c403c85c9000a01b405f80a906e2153c2238115009e16bc00080030d0202bc0418067002226bc74788e302ea1a3c6ea81290972038c007401180e2) (q (ReplayFast.packedGroup 1 0x2c00180050a321334027800f0a9e004c05980f9047e35a49b489bb0a7232fc43d9213038a022c1f183fb04b616cc8a788c50566099c0db8de08027) (ReplayFast.packedGroup 0 0x85e002433c8007001a000403880790022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  intro h44 h45 h52 h58 h59 h64 h100 h105 h112 h113 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3200,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z902,Z3927,Z902,Z902⟩,Z1502,(R u44 Z2241 44)⟩,⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),(R Z3992 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1587,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z522,Z3613,Z522,Z522⟩,⟨Z1200,Z4056,Z1200,Z1200⟩,Z1783,Z2753⟩,⟨⟨(R u7 Z706 7),Z3827,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,Z4120,Z1391,Z1391⟩,(R u71 Z2000 71),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3247,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3944,Z935,Z935⟩,Z1525,Z2341⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4008,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1626,(R u113 Z2574 113)⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4072,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1864,Z2771⟩,⟨⟨Z751,Z3863,Z751,Z751⟩,⟨Z1412,(R Z4136 u45 45),Z1412,Z1412⟩,(R (R Z2063 u100 100) u112 112),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3308,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z976 u52 52),Z3960,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1544,(R Z2379 u112 112)⟩,⟨⟨Z440,Z3521,Z440,Z440⟩,⟨(R u7 Z1126 7),(R Z4024 u112 112),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1661 u49 49),Z2626⟩,⟨⟨(R u6 Z635 6),Z3719,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4088,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),Z2794⟩,⟨⟨(R Z814 u49 49),Z3885,(R Z814 u49 49),(R Z814 u49 49)⟩,⟨Z1429,Z4152,Z1429,Z1429⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2908⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3333,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1017,Z3976,Z1017,Z1017⟩,Z1567,(R Z2430 u112 112)⟩,⟨⟨Z474,Z3574,Z474,Z474⟩,⟨Z1168,(R Z4040 u112 112),Z1168,Z1168⟩,Z1724,(R Z2696 u100 100)⟩,⟨⟨(R u70 Z673 70),Z3784,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,(R (R Z4104 u45 45) u100 100),Z1375,Z1375⟩,Z1958,Z2815⟩,⟨⟨Z866,Z3911,Z866,Z866⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2225 44),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3207 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z3931,Z911,Z911⟩,Z1510,Z2304⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z3996,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1610 u64 64),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨Z528,Z3617,Z528,Z528⟩,⟨Z1210,Z4060,Z1210,Z1210⟩,(R Z1795 u100 100),Z2757⟩,⟨⟨(R u71 Z721 71),Z3832,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1395,(R Z4124 u112 112),Z1395,Z1395⟩,Z2005,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3948,Z947,Z947⟩,Z1530,Z2346⟩,⟨⟨(R u1 Z379 1),Z3491,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z4012,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1635,Z2583⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3665,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1283,Z4076,Z1283,Z1283⟩,Z1886,Z2781⟩,⟨⟨Z761,Z3873,Z761,Z761⟩,⟨Z1416,(R Z4140 u112 112),Z1416,Z1416⟩,(R u57 Z2078 57),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3315 u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z987,(R Z3964 u112 112),Z987,Z987⟩,Z1549,Z2390⟩,⟨⟨Z451,Z3545,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4028,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1679 65),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3754,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1345 u59 59),Z4092,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1926,Z2801⟩,⟨⟨(R u65 Z830 65),Z3897,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1449,Z4156,Z1449,Z1449⟩,Z2170,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3351,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z3980,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1572,(R u44 Z2436 44)⟩,⟨⟨Z490,Z3581,Z490,Z490⟩,⟨Z1176,Z4044,Z1176,Z1176⟩,(R Z1742 u100 100),Z2704⟩,⟨⟨(R u70 Z679 70),Z3792,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,(R Z4108 u100 100),Z1379,Z1379⟩,(R u7 Z1968 7),Z2820⟩,⟨⟨Z873,(R Z3915 u100 100),Z873,Z873⟩,Z1486,(R u44 Z2229 44),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3935,Z921,Z921⟩,Z1514,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),(R Z4000 u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1614,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z554,Z3632,Z554,Z554⟩,⟨Z1215,Z4064,Z1215,Z1215⟩,Z1803,Z2761⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1404,Z4128,Z1404,Z1404⟩,Z2023,Z2850⟩⟩,⟨⟨⟨Z88,Z3292,Z88,Z88⟩,⟨Z952,Z3952,Z952,Z952⟩,Z1534,Z2360⟩,⟨⟨(R u65 Z399 65),Z3501,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z4016,Z1105,Z1105⟩,Z1639,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z618,Z3672,Z618,Z618⟩,⟨(R Z1294 u58 58),Z4080,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1900 u69 69),Z2785⟩,⟨⟨(R Z789 u112 112),Z3877,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1420,(R Z4144 u112 112),Z1420,Z1420⟩,(R u44 Z2121 44),Z2890⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3319,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z3968,Z999,Z999⟩,Z1555,Z2419⟩,⟨⟨Z459,Z3550,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4032,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1696,Z2678⟩,⟨⟨(R u6 Z651 6),Z3759,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1353,Z4096,Z1353,Z1353⟩,(R u70 Z1941 70),Z2806⟩,⟨⟨Z846,Z3903,Z846,Z846⟩,⟨Z1454,Z4160,Z1454,Z1454⟩,(R Z2196 u59 59),Z3052⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3375,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1035,Z3984,Z1035,Z1035⟩,Z1578,(R u44 Z2442 44)⟩,⟨⟨Z504,Z3591,Z504,Z504⟩,⟨Z1186,Z4048,Z1186,Z1186⟩,Z1746,(R Z2725 u49 49)⟩,⟨⟨(R u7 Z691 7),Z3806,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,(R Z4112 u100 100),Z1383,Z1383⟩,(R u7 Z1977 7),Z2829⟩,⟨⟨Z884,Z3919,Z884,Z884⟩,Z1491,(R u44 Z2233 44),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3236 u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3939,Z928,Z928⟩,Z1519,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z4004,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1620,(R u113 Z2568 113)⟩,⟨⟨(R Z576 u108 108),Z3641,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1226 57),(R Z4068 u45 45),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1822 u52 52),Z2766⟩,⟨⟨Z739,Z3859,Z739,Z739⟩,⟨Z1408,(R (R Z4132 u45 45) u112 112),Z1408,Z1408⟩,Z2034,Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3299,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z962,(R Z3956 u100 100),Z962,Z962⟩,Z1539,Z2365⟩,⟨⟨Z424,Z3512,Z424,Z424⟩,⟨(R u7 Z1118 7),(R Z4020 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1649 1),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3699,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4084,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1914 6),Z2790⟩,⟨⟨(R u1 Z800 1),Z3881,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1424,Z4148,Z1424,Z1424⟩,(R u44 Z2130 44),Z2902⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3324,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3972,Z1003,Z1003⟩,Z1563,Z2424⟩,⟨⟨Z468,Z3566,Z468,Z468⟩,⟨(R u71 Z1155 71),(R Z4036 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1707,Z2686⟩,⟨⟨(R u70 Z664 70),Z3776,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4100,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2811⟩,⟨⟨Z856,Z3907,Z856,Z856⟩,⟨(R (R Z1476 u89 89) u125 125),Z4164,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3988,Z1045,Z1045⟩,Z1583,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z513,Z3602,Z513,Z513⟩,⟨Z1191,Z4052,Z1191,Z1191⟩,Z1760,Z2736⟩,⟨⟨(R u7 Z700 7),Z3820,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1387,Z4116,Z1387,Z1387⟩,(R u71 Z1993 71),Z2835⟩,⟨⟨Z895,(R Z3923 u112 112),Z895,Z895⟩,Z1496,(R u44 Z2237 44),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3204,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z903,Z3928,Z903,Z903⟩,Z1505,(R u44 Z2242 44)⟩,⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1055 u69 69),Z3993,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1589,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z525,Z3614,Z525,Z525⟩,⟨Z1202,Z4057,Z1202,Z1202⟩,Z1786,Z2754⟩,⟨⟨(R u71 Z714 71),Z3828,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4121,Z1392,Z1392⟩,(R u71 Z2002 71),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3257,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3945,Z939,Z939⟩,Z1526,Z2342⟩,⟨⟨(R u1 Z373 1),Z3477,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4009,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1628,(R u113 Z2577 113)⟩,⟨⟨Z581,Z3654,Z581,Z581⟩,⟨Z1269,Z4073,Z1269,Z1269⟩,(R (R Z1874 u5 5) u45 45),Z2776⟩,⟨⟨Z755,Z3864,Z755,Z755⟩,⟨Z1413,(R Z4137 u45 45),Z1413,Z1413⟩,(R u57 Z2067 57),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z161,(R Z3311 u112 112),Z161,Z161⟩,⟨(R Z977 u52 52),(R Z3961 u45 45),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1545,(R Z2381 u112 112)⟩,⟨⟨Z443,Z3522,Z443,Z443⟩,⟨(R u7 Z1127 7),Z4025,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1670 65),(R u113 Z2632 113)⟩,⟨⟨(R u6 Z638 6),Z3725,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,Z4089,Z1322,Z1322⟩,(R u6 Z1923 6),Z2796⟩,⟨⟨(R u65 Z821 65),Z3886,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1430,Z4153,Z1430,Z1430⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2909⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z3977,Z1019,Z1019⟩,Z1569,(R Z2431 u112 112)⟩,⟨⟨Z477,Z3575,Z477,Z477⟩,⟨Z1170,Z4041,Z1170,Z1170⟩,Z1727,(R Z2697 u100 100)⟩,⟨⟨(R u70 Z674 70),Z3786,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1376,(R (R Z4105 u100 100) u112 112),Z1376,Z1376⟩,(R u7 Z1962 7),Z2817⟩,⟨⟨Z868,Z3912,Z868,Z868⟩,Z1481,(R u44 Z2226 44),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3209 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z3932,Z913,Z913⟩,Z1511,Z2306⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),(R Z3997 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1611 u64 64),(R u113 Z2537 113)⟩,⟨⟨(R u44 Z534 44),Z3619,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1212,Z4061,Z1212,Z1212⟩,(R Z1796 u100 100),Z2758⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1400,Z4125,Z1400,Z1400⟩,Z2011,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z3949,Z948,Z948⟩,Z1531,Z2348⟩,⟨⟨(R u1 Z383 1),Z3495,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4013,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1636,Z2586⟩,⟨⟨Z610,Z3666,Z610,Z610⟩,⟨(R Z1291 u58 58),Z4077,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,Z2782⟩,⟨⟨Z771,Z3874,Z771,Z771⟩,⟨Z1417,(R Z4141 u112 112),Z1417,Z1417⟩,(R u57 Z2080 57),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3316 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z993,Z3965,Z993,Z993⟩,Z1550,Z2392⟩,⟨⟨Z453,Z3546,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4029,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u113 (R u65 Z1682 65) 113),Z2674⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1346 u59 59),(R Z4093 u45 45),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1935 70),Z2802⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3898,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,⟨Z1450,Z4157,Z1450,Z1450⟩,(R u44 Z2172 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3353,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1028 u5 5),Z3981,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1573,Z2437⟩,⟨⟨Z493,Z3583,Z493,Z493⟩,⟨Z1178,Z4045,Z1178,Z1178⟩,(R Z1743 u100 100),(R Z2721 u49 49)⟩,⟨⟨Z682,Z3801,Z682,Z682⟩,⟨Z1380,(R Z4109 u100 100),Z1380,Z1380⟩,(R u7 Z1971 7),Z2821⟩,⟨⟨Z876,(R Z3916 u100 100),Z876,Z876⟩,Z1487,(R u44 Z2230 44),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3232 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3936,Z924,Z924⟩,Z1516,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3434,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4001,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1615,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,⟨(R u57 Z1220 57),(R Z4065 u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u44 Z1804 44),Z2762⟩,⟨⟨(R u71 Z730 71),Z3841,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1405,Z4129,Z1405,Z1405⟩,Z2025,Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3294,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z3953,Z953,Z953⟩,Z1535,Z2361⟩,⟨⟨(R u65 Z405 65),Z3508,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z4017,Z1110,Z1110⟩,Z1640,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z619,Z3689,Z619,Z619⟩,⟨(R Z1295 u58 58),(R Z4081 u45 45),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),Z2786⟩,⟨⟨Z792,Z3878,Z792,Z792⟩,⟨Z1421,(R Z4145 u112 112),Z1421,Z1421⟩,Z2124,Z2893⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3320,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3969,Z1000,Z1000⟩,Z1558,Z2420⟩,⟨⟨Z460,Z3551,Z460,Z460⟩,⟨(R u71 Z1150 71),Z4033,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1699,Z2680⟩,⟨⟨(R u6 Z653 6),Z3762,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1354,Z4097,Z1354,Z1354⟩,(R u70 Z1944 70),Z2807⟩,⟨⟨Z847,Z3904,Z847,Z847⟩,⟨Z1457,Z4161,Z1457,Z1457⟩,Z2214,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3376,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z3985,Z1037,Z1037⟩,Z1579,(R u44 Z2446 44)⟩,⟨⟨Z506,Z3593,Z506,Z506⟩,⟨Z1187,Z4049,Z1187,Z1187⟩,Z1749,(R Z2726 u49 49)⟩,⟨⟨(R u7 Z694 7),Z3811,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1384,Z4113,Z1384,Z1384⟩,(R u7 Z1978 7),Z2830⟩,⟨⟨Z886,Z3920,Z886,Z886⟩,Z1492,(R u44 Z2234 44),(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3237 u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3941,Z929,Z929⟩,Z1520,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z4005,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1622,(R u113 Z2570 113)⟩,⟨⟨(R Z577 u108 108),Z3642,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1229 57),(R Z4069 u112 112),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,Z2767⟩,⟨⟨Z743,Z3860,Z743,Z743⟩,⟨Z1409,(R Z4133 u45 45),Z1409,Z1409⟩,Z2040,Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3301,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z973 u52 52),Z3957,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1540,Z2372⟩,⟨⟨Z431,Z3515,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4021,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1653 1),(R u113 Z2621 113)⟩,⟨⟨(R Z628 u69 69),Z3701,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4085,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2791⟩,⟨⟨(R u1 Z804 1),Z3882,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1426,Z4149,Z1426,Z1426⟩,(R u44 Z2132 44),Z2903⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3973,Z1004,Z1004⟩,Z1564,Z2425⟩,⟨⟨Z469,Z3568,Z469,Z469⟩,⟨(R u71 Z1156 71),Z4037,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1710,Z2688⟩,⟨⟨(R u70 Z667 70),Z3778,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4101,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2812⟩,⟨⟨Z858,Z3908,Z858,Z858⟩,⟨(R (R Z1477 u89 89) u125 125),Z4165,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2221 u108 108) u123 123),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z3989,Z1048,Z1048⟩,Z1584,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z516,Z3603,Z516,Z516⟩,⟨Z1194,Z4053,Z1194,Z1194⟩,Z1763,(R u113 Z2738 113)⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1388,Z4117,Z1388,Z1388⟩,(R u71 Z1994 71),Z2836⟩,⟨⟨Z896,(R Z3924 u112 112),Z896,Z896⟩,Z1497,(R u44 Z2238 44),(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3205 u122 122) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,Z3929,Z905,Z905⟩,Z1508,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z310 71),Z3412,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z3994,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1598,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z526,Z3615,Z526,Z526⟩,⟨Z1204,Z4058,Z1204,Z1204⟩,Z1789,Z2755⟩,⟨⟨(R u71 Z717 71),Z3829,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1393,Z4122,Z1393,Z1393⟩,(R u71 Z2003 71),Z2841⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3946,Z942,Z942⟩,Z1528,Z2343⟩,⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4010,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1629,Z2579⟩,⟨⟨Z583,Z3661,Z583,Z583⟩,⟨Z1274,Z4074,Z1274,Z1274⟩,Z1880,Z2777⟩,⟨⟨Z758,Z3866,Z758,Z758⟩,⟨Z1414,(R Z4138 u45 45),Z1414,Z1414⟩,(R u57 Z2072 57),(R Z2882 u52 52)⟩⟩,⟨⟨⟨Z163,(R Z3313 u112 112),Z163,Z163⟩,⟨Z981,(R Z3962 u45 45),Z981,Z981⟩,Z1546,Z2382⟩,⟨⟨Z448,Z3524,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4026,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1673 65),(R u113 Z2636 113)⟩,⟨⟨(R u6 Z641 6),Z3746,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1327,(R Z4090 u100 100),Z1327,Z1327⟩,(R u6 Z1924 6),Z2797⟩,⟨⟨(R u65 Z824 65),Z3895,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1433,Z4154,Z1433,Z1433⟩,(R (R Z2168 u105 105) u122 122),Z2910⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3339,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z3978,Z1022,Z1022⟩,Z1570,(R Z2432 u112 112)⟩,⟨⟨Z480,Z3577,Z480,Z480⟩,⟨Z1172,Z4042,Z1172,Z1172⟩,Z1736,(R Z2698 u100 100)⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,(R Z4106 u100 100),Z1377,Z1377⟩,(R u7 Z1965 7),Z2818⟩,⟨⟨Z870,Z3913,Z870,Z870⟩,Z1482,(R u44 Z2227 44),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3211,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,Z3933,Z916,Z916⟩,Z1512,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3424,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),(R Z3998 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1612 u64 64),Z2541⟩,⟨⟨(R u44 Z536 44),Z3620,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1213,Z4062,Z1213,Z1213⟩,Z1800,Z2759⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1402,Z4126,Z1402,Z1402⟩,Z2017,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z3950,Z950,Z950⟩,Z1532,(R Z2351 u45 45)⟩,⟨⟨(R u1 Z386 1),Z3498,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4014,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1637,(R Z2593 u122 122)⟩,⟨⟨Z613,Z3668,Z613,Z613⟩,⟨(R Z1292 u58 58),(R Z4078 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1892,Z2783⟩,⟨⟨Z777,Z3875,Z777,Z777⟩,⟨Z1418,(R Z4142 u112 112),Z1418,Z1418⟩,(R Z2086 u45 45),Z2886⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3317,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,Z3966,Z996,Z996⟩,Z1552,Z2401⟩,⟨⟨Z454,Z3547,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4030,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u113 (R u65 Z1685 65) 113),Z2675⟩,⟨⟨(R u6 Z648 6),Z3757,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1347 u59 59),(R Z4094 u112 112),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1938 70),Z2804⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3901,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,⟨Z1451,Z4158,Z1451,Z1451⟩,(R u44 Z2175 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3372,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z3982,Z1032,Z1032⟩,Z1575,Z2439⟩,⟨⟨Z496,Z3585,Z496,Z496⟩,⟨Z1181,Z4046,Z1181,Z1181⟩,Z1744,(R Z2722 u49 49)⟩,⟨⟨Z686,Z3803,Z686,Z686⟩,⟨Z1381,(R Z4110 u100 100),Z1381,Z1381⟩,(R u7 Z1973 7),Z2823⟩,⟨⟨Z880,Z3917,Z880,Z880⟩,Z1488,(R u44 Z2231 44),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3233 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3937,Z925,Z925⟩,Z1517,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z4002,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1617,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z564,Z3635,Z564,Z564⟩,⟨(R u57 Z1223 57),Z4066,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u44 Z1810 44),Z2764⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1406,Z4130,Z1406,Z1406⟩,Z2028,Z2854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3295,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z3954,Z954,Z954⟩,Z1537,Z2362⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3509,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1113 7),Z4018,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1644 1),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,⟨Z1307,(R Z4082 u112 112),Z1307,Z1307⟩,Z1905,Z2787⟩,⟨⟨(R u1 Z795 1),Z3879,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1422,(R Z4146 u112 112),Z1422,Z1422⟩,Z2126,Z2896⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3321,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z3970,Z1001,Z1001⟩,Z1561,Z2421⟩,⟨⟨Z463,Z3563,Z463,Z463⟩,⟨(R u71 Z1152 71),Z4034,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1701,Z2682⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,⟨Z1356,Z4098,Z1356,Z1356⟩,(R u70 Z1946 70),Z2808⟩,⟨⟨Z849,Z3905,Z849,Z849⟩,⟨Z1462,Z4162,Z1462,Z1462⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3096⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3378,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z3986,Z1039,Z1039⟩,Z1581,(R u44 Z2448 44)⟩,⟨⟨Z507,Z3596,Z507,Z507⟩,⟨Z1189,Z4050,Z1189,Z1189⟩,Z1752,(R u113 Z2732 113)⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1385,(R Z4114 u45 45),Z1385,Z1385⟩,(R u71 Z1988 71),Z2833⟩,⟨⟨Z889,(R Z3921 u45 45),Z889,Z889⟩,Z1493,(R u44 Z2235 44),(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3245,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3942,Z931,Z931⟩,Z1522,Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3456,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4006,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1623,(R u113 Z2571 113)⟩,⟨⟨(R Z578 u108 108),Z3644,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1231 57),Z4070,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1853,Z2768⟩,⟨⟨Z745,Z3861,Z745,Z745⟩,⟨Z1410,(R Z4134 u45 45),Z1410,Z1410⟩,(R (R Z2059 u100 100) u112 112),Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3303,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z974 u52 52),Z3958,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1541,Z2374⟩,⟨⟨Z433,Z3517,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4022,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1655 1),(R u113 Z2623 113)⟩,⟨⟨(R Z630 u69 69),Z3703,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4086,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2792⟩,⟨⟨(R u1 Z806 1),Z3883,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1427,Z4150,Z1427,Z1427⟩,Z2161,Z2906⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1009,Z3974,Z1009,Z1009⟩,Z1565,Z2427⟩,⟨⟨Z472,Z3570,Z472,Z472⟩,⟨Z1158,Z4038,Z1158,Z1158⟩,Z1715,Z2691⟩,⟨⟨(R u70 Z668 70),Z3780,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),(R Z4102 u100 100),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1951 70),Z2813⟩,⟨⟨Z860,Z3909,Z860,Z860⟩,⟨(R Z1478 u125 125),Z4166,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2222 u105 105) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z3990,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1585,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z519,Z3608,Z519,Z519⟩,⟨Z1196,(R Z4054 u45 45),Z1196,Z1196⟩,Z1768,(R u113 Z2745 113)⟩,⟨⟨(R u7 Z703 7),Z3824,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,Z4118,Z1389,Z1389⟩,(R u71 Z1997 71),Z2837⟩,⟨⟨Z898,Z3925,Z898,Z898⟩,Z1499,(R u44 Z2239 44),Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3206 u122 122) u125 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z907,Z3930,Z907,Z907⟩,Z1509,(R u44 Z2247 44)⟩,⟨⟨(R u71 Z311 71),Z3413,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z3995,Z1057,Z1057⟩,(R Z1609 u64 64),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z527,Z3616,Z527,Z527⟩,⟨Z1207,Z4059,Z1207,Z1207⟩,(R Z1794 u100 100),Z2756⟩,⟨⟨(R u71 Z720 71),Z3830,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1394,(R Z4123 u45 45),Z1394,Z1394⟩,(R u71 Z2004 71),Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3947,Z945,Z945⟩,Z1529,Z2345⟩,⟨⟨(R u1 Z377 1),Z3489,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z4011,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1634,Z2580⟩,⟨⟨Z592,Z3663,Z592,Z592⟩,⟨Z1280,Z4075,Z1280,Z1280⟩,Z1883,Z2780⟩,⟨⟨Z760,Z3868,Z760,Z760⟩,⟨Z1415,(R Z4139 u45 45),Z1415,Z1415⟩,(R u57 Z2074 57),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z188,(R Z3314 u112 112),Z188,Z188⟩,⟨Z982,(R Z3963 u112 112),Z982,Z982⟩,Z1547,Z2388⟩,⟨⟨Z450,Z3525,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4027,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u113 (R u65 Z1676 65) 113),Z2639⟩,⟨⟨(R u6 Z642 6),Z3749,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1344 u59 59),Z4091,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1925 6),Z2800⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3896,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,⟨Z1439,Z4155,Z1439,Z1439⟩,(R (R Z2169 u108 108) u122 122),Z2911⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3341,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3979,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1571,(R Z2433 u112 112)⟩,⟨⟨Z484,Z3579,Z484,Z484⟩,⟨Z1174,Z4043,Z1174,Z1174⟩,(R Z1741 u100 100),Z2700⟩,⟨⟨(R u70 Z677 70),Z3789,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,(R Z4107 u100 100),Z1378,Z1378⟩,(R u7 Z1967 7),Z2819⟩,⟨⟨Z872,Z3914,Z872,Z872⟩,Z1485,(R u44 Z2228 44),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3227,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z3934,Z919,Z919⟩,Z1513,Z2317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),(R Z3999 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1613 u64 64),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z548,Z3629,Z548,Z548⟩,⟨Z1214,Z4063,Z1214,Z1214⟩,(R u44 Z1801 44),Z2760⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1403,Z4127,Z1403,Z1403⟩,Z2019,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3291,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3951,Z951,Z951⟩,Z1533,(R Z2354 u45 45)⟩,⟨⟨(R u65 Z396 65),Z3500,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z4015,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1638,Z2594⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,⟨(R Z1293 u58 58),Z4079,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1895,Z2784⟩,⟨⟨(R Z787 u112 112),Z3876,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1419,(R Z4143 u112 112),Z1419,Z1419⟩,Z2117,Z2887⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3318,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z3967,Z998,Z998⟩,Z1553,(R Z2404 u45 45)⟩,⟨⟨Z457,Z3548,Z457,Z457⟩,⟨(R u71 Z1146 71),Z4031,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1693,Z2677⟩,⟨⟨(R u6 Z650 6),Z3758,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1348 u59 59),Z4095,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1940 70),Z2805⟩,⟨⟨Z845,Z3902,Z845,Z845⟩,⟨Z1453,Z4159,Z1453,Z1453⟩,Z2181,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3373,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z3983,Z1034,Z1034⟩,Z1576,(R u44 Z2440 44)⟩,⟨⟨Z503,Z3589,Z503,Z503⟩,⟨Z1184,Z4047,Z1184,Z1184⟩,(R Z1745 u100 100),(R Z2723 u49 49)⟩,⟨⟨(R u7 Z688 7),Z3805,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1382,(R Z4111 u100 100),Z1382,Z1382⟩,(R u7 Z1976 7),Z2824⟩,⟨⟨Z882,Z3918,Z882,Z882⟩,Z1490,(R u44 Z2232 44),Z3167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3234 u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3938,Z926,Z926⟩,Z1518,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z4003,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1618,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z575 u108 108),Z3639,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1225 57),Z4067,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1812,Z2765⟩,⟨⟨Z735,Z3858,Z735,Z735⟩,⟨Z1407,Z4131,Z1407,Z1407⟩,Z2033,Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3297,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,(R Z3955 u100 100),Z956,Z956⟩,Z1538,Z2363⟩,⟨⟨Z421,Z3510,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4019,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1647 1),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z625,Z3697,Z625,Z625⟩,⟨Z1312,Z4083,Z1312,Z1312⟩,(R u6 Z1912 6),Z2788⟩,⟨⟨(R u1 Z798 1),Z3880,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1423,Z4147,Z1423,Z1423⟩,(R u44 Z2128 44),Z2897⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3323,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z3971,Z1002,Z1002⟩,Z1562,Z2422⟩,⟨⟨Z466,Z3564,Z466,Z466⟩,⟨(R u71 Z1153 71),Z4035,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1705,Z2684⟩,⟨⟨(R u70 Z661 70),Z3775,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4099,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2810⟩,⟨⟨Z854,Z3906,Z854,Z854⟩,⟨Z1468,Z4163,Z1468,Z1468⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3380,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z3987,Z1041,Z1041⟩,Z1582,(R Z2459 u64 64)⟩,⟨⟨Z510,Z3598,Z510,Z510⟩,⟨Z1190,(R Z4051 u100 100),Z1190,Z1190⟩,Z1754,(R u113 Z2733 113)⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1386,(R Z4115 u112 112),Z1386,Z1386⟩,(R u71 Z1991 71),Z2834⟩,⟨⟨Z894,(R Z3922 u45 45),Z894,Z894⟩,Z1494,(R u44 Z2236 44),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3246,Z35,Z35⟩,⟨Z933,Z3943,Z933,Z933⟩,Z1523,Z2340⟩,⟨⟨Z368,Z3469,Z368,Z368⟩,⟨(R u70 Z1089 70),Z4007,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1624,(R u113 Z2573 113)⟩,⟨⟨(R Z579 u108 108),Z3645,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1232 57),Z4071,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1858,Z2770⟩,⟨⟨Z749,Z3862,Z749,Z749⟩,⟨Z1411,(R Z4135 u45 45),Z1411,Z1411⟩,(R (R Z2062 u100 100) u112 112),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3305,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z975 u52 52),Z3959,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1543,(R Z2377 u112 112)⟩,⟨⟨Z437,Z3519,Z437,Z437⟩,⟨(R u7 Z1124 7),(R Z4023 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1658 1),(R u113 Z2624 113)⟩,⟨⟨Z633,Z3706,Z633,Z633⟩,⟨(R (R Z1320 u89 89) u122 122),Z4087,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2793⟩,⟨⟨(R u1 Z809 1),Z3884,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1428,Z4151,Z1428,Z1428⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2907⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3331,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z3975,Z1013,Z1013⟩,Z1566,(R Z2429 u112 112)⟩,⟨⟨Z473,Z3572,Z473,Z473⟩,⟨Z1163,(R Z4039 u45 45),Z1163,Z1163⟩,Z1718,(R Z2694 u100 100)⟩,⟨⟨(R u70 Z670 70),Z3783,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4103 u100 100),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1952,Z2814⟩,⟨⟨Z863,Z3910,Z863,Z863⟩,⟨(R (R Z1479 u89 89) u125 125),Z4167,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u44 Z2224 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),(R Z3991 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1586,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z521,Z3610,Z521,Z521⟩,⟨Z1198,(R Z4055 u112 112),Z1198,Z1198⟩,Z1769,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3826,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1390,Z4119,Z1390,Z1390⟩,(R u71 Z1999 71),Z2838⟩,⟨⟨Z900,Z3926,Z900,Z900⟩,Z1500,(R u44 Z2240 44),Z3199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
