import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162391) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 118211393167559) (lf 69825498701911)) (node (node (lf 117110136316053) (lf 3440987) (lf 117110136316053) (lf 117110136316053)) (lf 11879694504) (lf 15906611405) (lf 15839568036)) (node (node (lf 120407194837147) (lf 98967321215016) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 121510330785989) (lf 139104127639757)) (node (node (lf 123156108132508) (lf 116561655005256) (lf 123156108132508) (lf 123156108132508)) (lf 34638576148511) (lf 12765570287955625000986) (lf 208915598639164))) (node (node (node (lf 1417373) (lf 3227941) (lf 1417373) (lf 1417373)) (lf 102816082649251) (lf 110514274869385) (lf 140202833862871)) (node (node (lf 10256777044239291965458) (lf 3441003) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12550856883) (lf 16040730831) (lf 6913040425)) (node (node (lf 6241361947) (lf 1474612) (lf 6241361947) (lf 6241361947)) (lf 1116994424628740264) (lf 1540282755446358038) (lf 8523735119)) (node (node (lf 55528894275619) (lf 136353669906516) (lf 55528894275619) (lf 55528894275619)) (lf 1144019321196298398) (lf 9224371956933029609626) (lf 210015244501054))) (node (node (node (lf 5570207763) (lf 3522871) (lf 5570207763) (lf 5570207763)) (lf 11879686315) (lf 58829979607107) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 103915996995733) (lf 114912791199944) (lf 59930565173323)) (node (node (lf 14832345237) (lf 117659958689846) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 999917878962077846) (lf 1144045712696787118)) (node (node (lf 1026919682362613922) (lf 138553095848026) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 945866985711370435) (lf 68725987057741) (lf 139654890193120))) (node (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 1679437) (lf 8302034753247350751392)) (node (node (lf 101715631349897) (lf 92369177608216) (lf 101715631349897) (lf 101715631349897)) (lf 11437260579116744491030) (lf 14295916691) (lf 1126030764565946538)) (node (node (lf 14966595743) (lf 126456320278586) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 136903762026649) (lf 16711876792)) (node (node (lf 127005875364007) (lf 139653412798566) (lf 127005875364007) (lf 127005875364007)) (lf 125908377247941) (lf 139103322218701) (lf 3178761)))) (node (node (node (node (lf 1597587) (lf 3326231) (lf 1597587) (lf 1597587)) (lf 828759099802173576) (lf 127007486173379) (lf 69825364451415)) (node (node (lf 954862087250813074) (lf 3318163) (lf 954862087250813074) (lf 954862087250813074)) (lf 3959857203) (lf 5436465223) (lf 1892455)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 121510599237781) (lf 1135037413930598604)) (node (node (lf 2885984291) (lf 125357748158536) (lf 2885984291) (lf 2885984291)) (lf 69823216672815) (lf 122610379350219) (lf 16980599021))) (node (node (node (lf 385055) (lf 3244331) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 119310502109321) (lf 122610245099727)) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 14966972615) (lf 8121016361)) (node (node (lf 4093878293) (lf 119858847760436) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 119311441748167) (lf 69826438324271)) (node (node (lf 95119098552483) (lf 123159664394326) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 53332555817045) (lf 17114816735))) (node (node (node (lf 5570256915) (lf 3522875) (lf 5570256915) (lf 5570256915)) (lf 11879686309) (lf 129206509478091) (lf 12986944728738600452128)) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101716973625493) (lf 5839167571) (lf 13355938164705535475786)) (node (node (lf 2214846491) (lf 126456051843126) (lf 2214846491) (lf 2214846491)) (lf 9224227824150620029098) (lf 136903762043093) (lf 1657385143260282928)) (node (node (lf 56628540153895) (lf 128657893703776) (lf 56628540153895) (lf 56628540153895)) (lf 55531042054213) (lf 105180088500219139439820828) (lf 3162371))) (node (node (node (lf 46732801155093) (lf 3178833) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 6241755205) (lf 6778806307)) (node (node (lf 7969822190145161576596) (lf 1245208) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 14698569923) (lf 1941613)) (node (node (lf 12819095703) (lf 139650460008506) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 136903761928345) (lf 16980598971)) (node (node (lf 1035927981531660455) (lf 138555109113976) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1026937276964839618) (lf 9298167940976811344076) (lf 3244301)))) (node (node (node (node (lf 110512261243017) (lf 3195163) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 1035941177416278210) (lf 69825364418639)) (node (node (lf 30238247673875) (lf 3440993) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 7449731147) (lf 15973802182)) (node (node (lf 837756402579759250) (lf 125355600674856) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 990910679573217428) (lf 9298226494919463764140)) (node (node (lf 11476967587) (lf 138551887888456) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 121510733439131) (lf 16980484317))) (node (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 972888033719779464) (lf 140202699612319)) (node (node (lf 118208171532435) (lf 3506547) (lf 118208171532435) (lf 118208171532435)) (lf 11363464596172608782356) (lf 1712209) (lf 827433)) (node (node (lf 10805813403) (lf 128654940913716) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 119311441649815) (lf 131407411994799)) (node (node (lf 125905692565667) (lf 136353804124246) (lf 125905692565667) (lf 125905692565667)) (lf 6644359235) (lf 51133398294605) (lf 17114587327))) (node (node (node (lf 14161191059) (lf 3547567) (lf 14161191059) (lf 14161191059)) (lf 15906218149) (lf 120410416439491) (lf 15101321433)) (node (node (lf 101715094462601) (lf 3539325) (lf 101715094462601) (lf 101715094462601)) (lf 828761849185206420) (lf 6107619411) (lf 138004750246123)) (node (node (lf 2080595991) (lf 139650191573046) (lf 2080595991) (lf 2080595991)) (lf 9224227823600260169882) (lf 136903762043081) (lf 203416228479026)) (node (node (lf 100616656707747) (lf 126459138850916) (lf 100616656707747) (lf 100616656707747)) (lf 117111478853827) (lf 123709890977949) (lf 3227907))) (node (node (node (lf 86321931657363) (lf 3490133) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 13758980293) (lf 7181459523)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 51132995624981) (lf 68726792478797)) (node (node (lf 1318945) (lf 1785946) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 9150593986187843141784) (lf 16846250203)) (node (lf 3825541157) (lf 47834058006599) (lf 9298154428528259072156) (lf 3211535)))) (node (node (node (node (lf 368669) (lf 3178785) (lf 368669) (lf 368669)) (lf 102816082665643) (lf 1646665) (lf 123710025195727)) (node (node (lf 47832446984211) (lf 3228003) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 100949364644900102929465414) (lf 130857387475110)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 1761367) (lf 8523735147)) (node (node (lf 12013887651) (lf 123159530176596) (lf 12013887651) (lf 12013887651)) (lf 140200551833775) (lf 120410684874907) (lf 2089087))) (node (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (lf 4094009381) (lf 50032947060803) (lf 8265145767599913156766)) (node (node (lf 963857191877664914) (lf 3408249) (lf 963857191877664914) (lf 963857191877664914)) (lf 103916265447603) (lf 12396644407632502292552) (lf 991273)) (node (node (lf 10805813397) (lf 102266795671606) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 122609976533143) (lf 140203773452463)) (node (node (lf 125906229469349) (lf 125358956118106) (lf 125906229469349) (lf 125906229469349)) (lf 14161584323) (lf 68725718605853) (lf 17114800353))) (node (node (node (lf 12013756563) (lf 3162439) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 981897982156300482) (lf 15101305041)) (node (node (lf 101715631349909) (lf 3441023) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579666835947558) (lf 6107586579) (lf 138004616011947)) (node (node (lf 6375596055) (lf 117660227125306) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 136904298930389) (lf 16778936498)) (node (node (lf 127005875314855) (lf 139653278580836) (lf 127005875314855) (lf 127005875314855)) (lf 125908377182403) (lf 139103053766861) (lf 3449251))) (node (node (node (lf 117108525670547) (lf 3424599) (lf 117108525670547) (lf 117108525670547)) (lf 26941189365801) (lf 14832771277) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 128653061865496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 12544200348022960848916) (lf 8389500973)) (node (node (lf 123705863954589) (lf 1917034) (lf 123705863954589) (lf 123705863954589)) (lf 1135011022429847708) (lf 52233044189211) (lf 2072701)) (node (lf 92919941079177) (lf 12027736546106405347394) (lf 53332690034767) (lf 3326223))))) (node (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (lf 828759099802173604) (lf 127007486189767) (lf 53332690001951)) (node (node (lf 117110136348821) (lf 3490139) (lf 117110136348821) (lf 117110136348821)) (lf 11879678120) (lf 8707854109071898132676) (lf 15369535652)) (node (node (lf 102814874558611) (lf 100066832859176) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 121510330785941) (lf 139104127639725)) (node (node (lf 123156108132504) (lf 117661166649416) (lf 123156108132504) (lf 123156108132504)) (lf 69823216705591) (lf 12765570287955624935450) (lf 1711436585126035516))) (node (node (node (lf 1679517) (lf 3309861) (lf 1679517) (lf 1679517)) (lf 129204361715875) (lf 119311039013063) (lf 123710025162911)) (node (node (lf 87421443301523) (lf 3457387) (lf 87421443301523) (lf 87421443301523)) (lf 12282388643) (lf 13893198023) (lf 991335)) (node (node (lf 2214830101) (lf 109963242962996) (lf 2214830101) (lf 2214830101)) (lf 1116994424628641944) (lf 1540278906820018198) (lf 8523735087)) (node (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 9224362949183415074970) (lf 1720444884026638398))) (node (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (lf 11611234469) (lf 12175328513094859710530) (lf 1843297)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (lf 99517816152213) (lf 123159329751244) (lf 59930565173291)) (node (node (lf 14832607389) (lf 119858981978166) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 999917328870719638) (lf 1144045712428351662)) (node (node (lf 1026919682631049378) (lf 139652607492186) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1613893) (lf 68725987057693) (lf 17047716064))) (node (node (node (lf 46730922074131) (lf 3195211) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 5436448843) (lf 6913040483)) (node (node (lf 119307817394313) (lf 98966247473176) (lf 119307817394313) (lf 119307817394313)) (lf 101717107957927) (lf 14698602707) (lf 1071986469458493610)) (node (node (lf 10671579287) (lf 128655343566906) (lf 10671579287) (lf 10671579287)) (lf 11658617006051033448476) (lf 136904298930377) (lf 17114833147)) (node (node (lf 819750800968704162) (lf 136355146301546) (lf 819750800968704162) (lf 819750800968704162)) (lf 954875284611965122) (lf 139103322218653) (lf 3227913)))) (node (node (node (node (lf 1597603) (lf 3424537) (lf 1597603) (lf 1597603)) (lf 828759099802157192) (lf 127008023044291) (lf 52232909938719)) (node (node (lf 954862087519248530) (lf 3342687) (lf 954862087519248530) (lf 954862087519248530)) (lf 3557187619) (lf 6376005711) (lf 56631493189671)) (node (node (lf 120407194820755) (lf 117659019165736) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974313) (lf 119311307415701) (lf 1135037413930598572)) (node (node (lf 6644080675) (lf 126457259802696) (lf 6644080675) (lf 6644080675)) (lf 69823216672799) (lf 138003676373211) (lf 16980599005))) (node (node (node (lf 647199) (lf 3309867) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 119311039013001) (lf 140202699612375)) (node (node (lf 118208171548823) (lf 3359091) (lf 118208171548823) (lf 118208171548823)) (lf 6863008549520194945170) (lf 16040714439) (lf 6912811049)) (node (node (lf 6241361941) (lf 123157382692916) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051498) (lf 119311441748119) (lf 69826438291535)) (node (node (lf 99517145063587) (lf 125358687682646) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 53332555817037) (lf 17114816703))) (node (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 120410282221763) (lf 1585320401457250336)) (node (node (lf 10330428900450345598984) (lf 3441021) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996881045) (lf 6107603027) (lf 13355938164705535475754)) (node (node (lf 2214846487) (lf 128655075131446) (lf 2214846487) (lf 2214846487)) (lf 9224227824150620029082) (lf 119311441764505) (lf 811091)) (node (node (lf 56628540137507) (lf 136354475212896) (lf 56628540137507) (lf 56628540137507)) (lf 55531042086981) (lf 123709890978005) (lf 3187075))) (node (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 7315497029) (lf 7181492323)) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552530086) (lf 14698569875) (lf 7315742821)) (node (node (lf 14966579351) (lf 1638472) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 9150593986187843240136) (lf 17114816747)) (node (node (lf 1035927981531652258) (lf 139654620758136) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1026937276964864197) (lf 8265136760400524181660) (lf 3260685)))) (node (node (node (node (lf 11275534473) (lf 3244315) (lf 11275534473) (lf 11275534473)) (lf 32438747488291) (lf 1035945575462789314) (lf 69825364418591)) (node (node (lf 47830433718291) (lf 3490145) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 6375989319) (lf 15973802150)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 972894631594852500) (lf 1135037413527748780)) (node (node (lf 12013838499) (lf 139651399532616) (lf 12013838499) (lf 12013838499)) (lf 140200551866551) (lf 121510733373595) (lf 16980484285))) (node (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 972891882211819656) (lf 140202699579599)) (node (node (lf 118209782145171) (lf 3539315) (lf 118209782145171) (lf 118209782145171)) (lf 11363446580124630417428) (lf 6510223439) (lf 8120999977)) (node (node (lf 10537361557) (lf 136351522422836) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 122609976631495) (lf 140203773485263)) (node (node (lf 125906229436579) (lf 138552827412566) (lf 125906229436579) (lf 125906229436579)) (lf 6644392003) (lf 68725718605909) (lf 1148555359906676926))) (node (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 129206509461699) (lf 15101321425)) (node (node (lf 119307280507017) (lf 3359103) (lf 119307280507017) (lf 119307280507017)) (lf 846776247694688404) (lf 5839151171) (lf 131407546245323)) (node (node (lf 4228112411) (lf 1523770) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 119311441666201) (lf 2056403)) (node (node (lf 127004935774371) (lf 128658162139236) (lf 127004935774371) (lf 127004935774371)) (lf 125907571876035) (lf 121510733455565) (lf 3326211))) (node (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 14832738507) (lf 7181459491)) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (lf 855784546461073558) (lf 1531274456545771588) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 1835104) (lf 53328528777241) (lf 53328528777241)) (lf 851282596235411612) (lf 9150593986187708924056) (lf 16846250171)) (node (lf 2751766537) (lf 56630687899719) (lf 9298167940976408625308) (lf 3244303)))) (node (node (node (node (lf 630813) (lf 3211553) (lf 630813) (lf 630813)) (lf 102815948431523) (lf 44535120453701) (lf 140202833862875)) (node (node (lf 47832447049751) (lf 3424615) (lf 47832447049751) (lf 47832447049751)) (lf 12550840499) (lf 14027448523) (lf 130857387475110)) (node (node (lf 2214830107) (lf 139649252048936) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 52232641470487) (lf 7449960527)) (node (node (lf 801734203301724323) (lf 125358553464916) (lf 801734203301724323) (lf 801734203301724323)) (lf 140200551833759) (lf 9224371956933029675210) (lf 69826438225983))) (node (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 58829979623499) (lf 9371954918371161194654)) (node (node (lf 963870386017198226) (lf 3424633) (lf 963870386017198226) (lf 963870386017198226)) (lf 101716973740197) (lf 114912858317001) (lf 598057)) (node (node (lf 12684894365) (lf 1490998) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 999917878962176198) (lf 1144045712696983758)) (node (node (lf 125906229502117) (lf 126458467762266) (lf 125906229502117) (lf 125906229502117)) (lf 13624729795) (lf 53332555767885) (lf 16980582625))) (node (node (node (lf 14161240211) (lf 3211591) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 1053955576194228418) (lf 15101304993)) (node (node (lf 119307817394325) (lf 3473791) (lf 119307817394325) (lf 119307817394325)) (lf 11437260579666835947542) (lf 14430150867) (lf 130307900137643)) (node (node (lf 10805829787) (lf 119859250413626) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 123709622493337) (lf 2039929)) (node (node (lf 100617059360931) (lf 128658296356966) (lf 100617059360931) (lf 100617059360931)) (lf 117111747322053) (lf 139103053766813) (lf 3514795))) (node (node (node (lf 117110136283283) (lf 3490135) (lf 117110136283283) (lf 117110136283283)) (lf 3288703017) (lf 15906513101) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 136349643374616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 1531274456545656852) (lf 139104127639781)) (node (node (lf 123705863954585) (lf 2031736) (lf 123705863954585) (lf 123705863954585)) (lf 1135011022027194524) (lf 51133398278219) (lf 68726792364093)) (node (lf 101716168335497) (lf 113812943986883) (lf 69825498701915) (lf 3178773))))) (node (node (node (node (node (lf 141841429446674) (lf 3227927) (lf 141841429446674) (lf 141841429446674)) (lf 792726454291169416) (lf 127008023060679) (lf 69825498701903)) (node (node (lf 810733705035423890) (lf 3539291) (lf 810733705035423890) (lf 810733705035423890)) (lf 1466419) (lf 1695823) (lf 129757741613220)) (node (node (lf 120407060603027) (lf 1376296) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 117112149942421) (lf 139104127590605)) (node (node (lf 123156108116120) (lf 119860189937736) (lf 123156108116120) (lf 123156108116120)) (lf 69823216705583) (lf 12765561280206010400794) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (lf 129205167055019) (lf 114912455614601) (lf 140202833862863)) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 14966972619) (lf 843849)) (node (node (lf 4093911069) (lf 116560312827956) (lf 4093911069) (lf 4093911069)) (lf 1116994424494424216) (lf 1540282755446259734) (lf 69826438324327)) (node (node (lf 55528894308389) (lf 139652204838996) (lf 55528894308389) (lf 55528894308389)) (lf 1144019320927797406) (lf 9224371956382669815962) (lf 1720444884026638398))) (node (node (node (lf 5570224147) (lf 3391803) (lf 5570224147) (lf 5570224147)) (lf 12684992683) (lf 113813212455107) (lf 1585320401457348688)) (node (node (lf 31337759301653) (lf 3375485) (lf 31337759301653) (lf 31337759301653)) (lf 103916265447589) (lf 123159329734856) (lf 61030076801099)) (node (node (lf 8117414157133615939732) (lf 123157516910646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 123709622509781) (lf 909421)) (node (node (lf 1026919682631073957) (lf 125359358771296) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 46734412128323) (lf 68725718556749) (lf 17047683296))) (node (node (node (lf 46732801122323) (lf 3342667) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 5167996997) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 100065759117336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957911) (lf 14430134467) (lf 1126029664986939562)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 123709622395033) (lf 16980599019)) (node (node (lf 1035923583082487970) (lf 138554169589866) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1026932878649893058) (lf 139103053717709) (lf 3178765)))) (node (node (node (node (lf 13020446866) (lf 3490073) (lf 13020446866) (lf 13020446866)) (lf 1400875) (lf 127008023109831) (lf 69825364451407)) (node (node (lf 954862087519273109) (lf 3375457) (lf 954862087519273109) (lf 954862087519273109)) (lf 3557187603) (lf 7449747535) (lf 13208364209366475784230)) (node (node (lf 120409073901723) (lf 119858042454056) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974297) (lf 121510330671253) (lf 1067481769849749676)) (node (node (lf 6644129827) (lf 128656283091016) (lf 6644129827) (lf 6644129827)) (lf 11732412989545260630046) (lf 122610379350171) (lf 16980598973))) (node (node (node (lf 647215) (lf 3522861) (lf 647215) (lf 647215)) (lf 1053944579064430763) (lf 972891882211819716) (lf 122610245099679)) (node (node (lf 118209782161559) (lf 3391859) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 16040845519) (lf 991333)) (node (node (lf 6241624093) (lf 125356405981236) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051482) (lf 122610110881991) (lf 140203773485287)) (node (node (lf 125905424130211) (lf 126458199326806) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 68725987057755) (lf 17114718431))) (node (node (node (lf 10403094675) (lf 3277119) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 129206375243971) (lf 1585320401323032608)) (node (node (lf 101715094462613) (lf 3473789) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571364) (lf 5704933443) (lf 13355938164705535279146)) (node (node (lf 4228128799) (lf 136351656640566) (lf 4228128799) (lf 4228128799)) (lf 9224227824150619963546) (lf 123709622509769) (lf 811059)) (node (node (lf 56628540203047) (lf 138553498501216) (lf 56628540203047) (lf 56628540203047)) (lf 11953940561512800755778) (lf 123709890977997) (lf 3195139))) (node (node (node (lf 10182836931263069331474) (lf 3391829) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819226795) (lf 7315628109) (lf 6913024067)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530070) (lf 8043744303020015894674) (lf 8389501035)) (node (node (lf 14966841503) (lf 1736788) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 8265118743802991411352) (lf 17114816731)) (node (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 9298167940976811344028) (lf 3293453)))) (node (node (node (node (lf 13423018121) (lf 3277083) (lf 13423018121) (lf 13423018121)) (lf 58827831861283) (lf 1035945575865450695) (lf 105784551419033653416149022)) (node (node (lf 47830836387863) (lf 3514795) (lf 47830836387863) (lf 47830836387863)) (lf 3959840803) (lf 7449731143) (lf 130857387475110)) (node (node (lf 981886983818403986) (lf 128654135607336) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297241) (lf 990909030104334484) (lf 1957999)) (node (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 122610245066955) (lf 16980353213))) (node (node (node (lf 1695919) (lf 3506485) (lf 1695919) (lf 1695919)) (lf 3020251173) (lf 972891882211803272) (lf 140202699579551)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (lf 11363464594523139899412) (lf 6510223437) (lf 6778593321)) (node (node (lf 12684861595) (lf 138550545711156) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 122609976631447) (lf 140203773485231)) (node (node (lf 99517413531813) (lf 139652339056726) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 51133398294557) (lf 17114833145))) (node (node (node (lf 12013723795) (lf 3227973) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486564) (lf 129207314800843) (lf 15101321377)) (node (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163456660) (lf 5839151123) (lf 131407546245291)) (node (node (lf 6375596059) (lf 109963645616186) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 136903762043033) (lf 2056371)) (node (node (lf 100617059377319) (lf 136354743648356) (lf 100617059377319) (lf 100617059377319)) (lf 117111747289283) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 117108257235091) (lf 3359063) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 15906480331) (lf 106993846205060452603936802)) (node (node (lf 50031738740763) (lf 125354526933016) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 1531274456545771540) (lf 8389501029)) (node (node (lf 1297054836638056472) (lf 1867876) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1135011022429913260) (lf 1794139) (lf 16846119099)) (node (lf 3825606697) (lf 56630687883331) (lf 1826911) (lf 3260687)))) (node (node (node (node (lf 630829) (lf 3277089) (lf 630829) (lf 630829)) (lf 129204227498147) (lf 114912455614661) (lf 123710025195679)) (node (node (lf 10256632915856673923090) (lf 3359083) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12148170915) (lf 14027448519) (lf 843877)) (node (node (lf 1946378261) (lf 100067638165556) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 1540282755446358086) (lf 7449960495)) (node (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (lf 860289795624386718) (lf 8191345281055680184474) (lf 210015244632158))) (node (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 50033081278531) (lf 9371954918371161129118)) (node (node (lf 963870386419859607) (lf 3449251) (lf 963870386419859607) (lf 963870386419859607)) (lf 101716973740181) (lf 123709085573321) (lf 8120770601)) (node (node (lf 14832378013) (lf 109963377180726) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 999917878962176150) (lf 1144045712696983726)) (node (node (lf 810742502202319010) (lf 128657491050586) (lf 810742502202319010) (lf 810742502202319010)) (lf 14161600707) (lf 68725987057749) (lf 139654890193120))) (node (node (node (lf 7748434236364146507923) (lf 3227975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 1053962173398221003) (lf 15101272225)) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (lf 11437233557518980268054) (lf 14698586323) (lf 131407411765419)) (node (node (lf 10805829783) (lf 123157785346106) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 136903762026697) (lf 25233924152)) (node (node (lf 127005338427555) (lf 136354877866086) (lf 127005338427555) (lf 127005338427555)) (lf 125907840344261) (lf 123709890928845) (lf 3547567))) (node (node (node (lf 99516339658901) (lf 3359067) (lf 99516339658901) (lf 99516339658901)) (lf 97318457409704) (lf 14832738501) (lf 130307497435301)) (node (node (lf 87421711769747) (lf 138548666662936) (lf 87421711769747) (lf 87421711769747)) (lf 31339772715033) (lf 119311307530437) (lf 130307900350669)) (node (node (lf 123705863938201) (lf 2064508) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 51133398278171) (lf 208915598770268)) (node (lf 101716168319113) (lf 118210990497987) (lf 53332690034719) (lf 3195157))))) (node (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (lf 828755251310133384) (lf 118211393151171) (lf 69825498701855)) (node (node (lf 954848893111279762) (lf 3277149) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691421747) (lf 5436465227) (lf 129757741613220)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119897) (lf 121510599237829) (lf 139104127590573)) (node (node (lf 1335331) (lf 123158724870216) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 12765570287405265141786) (lf 1711436585126035516))) (node (node (node (lf 13691617436) (lf 3195179) (lf 13691617436) (lf 13691617436)) (lf 129205167022243) (lf 119310502125705) (lf 140202833862815)) (node (node (lf 118207768879251) (lf 3457393) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 16040714443) (lf 843817)) (node (node (lf 6241394717) (lf 117659824472116) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 12617996332616565440534) (lf 69826438324303)) (node (node (lf 10773348923201055662114) (lf 119861129461846) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1597507) (lf 1810525) (lf 17114816751))) (node (node (node (lf 3422773267) (lf 3440955) (lf 3422773267) (lf 3422773267)) (lf 15906218155) (lf 120410416455883) (lf 1585320401457348640)) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916265447573) (lf 1728595) (lf 61030076801067)) (node (node (lf 1302559) (lf 125356540198966) (lf 1302559) (lf 1302559)) (lf 7010609527555859234970) (lf 119311441764553) (lf 893009)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 68725718556701) (lf 16913465568))) (node (node (node (lf 29139004497941) (lf 3457359) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 5436448837) (lf 6778806339)) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091751) (lf 14430134419) (lf 1126030764498567338)) (node (node (lf 14966579355) (lf 138550948364346) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 136904298930329) (lf 16980599003)) (node (node (lf 1035927981128999074) (lf 139653681234026) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1026937276696404162) (lf 139103053717661) (lf 3195149)))) (node (node (node (node (lf 145140367032329) (lf 3162395) (lf 145140367032329) (lf 145140367032329)) (lf 32438747504683) (lf 963883583378350274) (lf 69825364451359)) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 5302214727) (lf 131407143297191)) (node (node (lf 120409073868947) (lf 123156577386536) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297269) (lf 990910679573217476) (lf 1135037413930401964)) (node (node (lf 11208532131) (lf 136352864600136) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 121510733439179) (lf 139105067049149))) (node (node (node (lf 148439304618014) (lf 3375413) (lf 148439304618014) (lf 148439304618014)) (lf 1053944578930204834) (lf 936859236700815496) (lf 140202699612367)) (node (node (lf 100615985488019) (lf 3424627) (lf 100615985488019) (lf 100615985488019)) (lf 11363464596172608782372) (lf 8781650092566125297862) (lf 827465)) (node (node (lf 85837127663781805736280084) (lf 126455917625396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584825526706189451290) (lf 122610110881943) (lf 131407411994831)) (node (node (lf 99517413499043) (lf 128657222615126) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 53332555816989) (lf 17114718399))) (node (node (node (lf 12013707411) (lf 3350935) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 129207314784459) (lf 15101321437)) (node (node (lf 101715631349911) (lf 3506557) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571348) (lf 5704933395) (lf 13355929156955920744490)) (node (node (lf 6375612447) (lf 138550679928886) (lf 6375612447) (lf 6375612447)) (lf 9224218816401005428890) (lf 136904298930391) (lf 679987)) (node (node (lf 96218610196643) (lf 139653010145376) (lf 96218610196643) (lf 96218610196643)) (lf 112713432342723) (lf 139103322218715) (lf 3219847))) (node (node (node (lf 10182981046451145187346) (lf 3424597) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452267) (lf 14027432139) (lf 6913024035)) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828762948696850582) (lf 1744981) (lf 68726792478821)) (node (node (lf 8191210140627843104918) (lf 1753174) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 9150593986187843240088) (lf 17114816699)) (node (lf 3288670245) (lf 47833655337027) (lf 9298167940976811278492) (lf 3162383)))) (node (node (node (node (lf 13423149193) (lf 3490077) (lf 13423149193) (lf 13423149193)) (lf 10994736874783114616866) (lf 1035945575865442498) (lf 123710025195735)) (node (node (lf 47832447000599) (lf 3195235) (lf 47832447000599) (lf 47832447000599)) (lf 3959840787) (lf 7449862223) (lf 15503769766)) (node (node (lf 981886983952621714) (lf 136350717116456) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973658265) (lf 990910679573102740) (lf 7449960551)) (node (node (lf 12013854883) (lf 119860995244116) (lf 12013854883) (lf 12013854883)) (lf 140200551866527) (lf 122610245066907) (lf 1139548160517701820))) (node (node (node (lf 13825851550) (lf 3522869) (lf 13825851550) (lf 13825851550)) (lf 7315234859) (lf 1663051) (lf 9371954918371161194702)) (node (node (lf 819742003801809042) (lf 3375481) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363464596172608667668) (lf 6510223433) (lf 991305)) (node (node (lf 14832345243) (lf 139650057355316) (lf 14832345243) (lf 14832345243)) (lf 138001528627387) (lf 118211661586583) (lf 140203773452495)) (node (node (lf 125905692598437) (lf 123159932829786) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 68725718605901) (lf 17114833121))) (node (node (node (lf 14161207443) (lf 3342661) (lf 14161207443) (lf 14161207443)) (lf 1433647) (lf 129207314768067) (lf 15101305049)) (node (node (lf 88520954912905) (lf 3408255) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 6107586627) (lf 138004616011979)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 123709622493385) (lf 1728691)) (node (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 125907840311491) (lf 121510733455517) (lf 3416479))) (node (node (node (lf 99516339626131) (lf 3408215) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 14027432133) (lf 1876069)) (node (node (lf 50031738707987) (lf 126454038577176) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813353) (lf 1531270608053633044) (lf 8389501005)) (node (node (lf 1297089471455674396) (lf 1884262) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 1135011022429913244) (lf 52233044189259) (lf 9372081034554964132026)) (node (lf 101716168335525) (lf 56630687948871) (lf 53332690034775) (lf 3293455)))) (node (node (node (node (lf 147339658756124) (lf 3178789) (lf 147339658756124) (lf 147339658756124)) (lf 129205167038635) (lf 119310502125765) (lf 123710025162959)) (node (node (lf 10256777031044749778962) (lf 3391851) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12148170899) (lf 14966989007) (lf 6913040457)) (node (node (lf 4093878299) (lf 102266661453876) (lf 4093878299) (lf 4093878299)) (lf 833265998702641304) (lf 12617996332616565440534) (lf 8523735143)) (node (node (lf 29139809902627) (lf 128657088397396) (lf 29139809902627) (lf 29139809902627)) (lf 1144019321196298414) (lf 9224371956933029675162) (lf 210015244632126))) (node (node (node (lf 3422724115) (lf 3506487) (lf 3422724115) (lf 3422724115)) (lf 90673421238059478307651620) (lf 58829979639883) (lf 9371954918370892693662)) (node (node (lf 963870386419851410) (lf 3506553) (lf 963870386419851410) (lf 963870386419851410)) (lf 103915996995749) (lf 123709085556937) (lf 1925227)) (node (node (lf 12684861589) (lf 116560447045686) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 972895731106496662) (lf 1076488969238724782)) (node (node (lf 1026915284316102818) (lf 136354072559706) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14161633475) (lf 53332555767837) (lf 17047716088))) (node (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 1053962173263995074) (lf 15101206689)) (node (node (lf 119307280490633) (lf 3539327) (lf 119307280490633) (lf 119307280490633)) (lf 11437260579666835849238) (lf 14295916739) (lf 1126030764565946570)) (node (node (lf 12819112095) (lf 125356808634426) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 119311307448473) (lf 16711884985)) (node (node (lf 127005875298467) (lf 138553901154406) (lf 127005875298467) (lf 127005875298467)) (lf 125908377215173) (lf 123709890928797) (lf 3383707))) (node (node (node (lf 117108525703317) (lf 3391835) (lf 117108525703317) (lf 117108525703317)) (lf 11879694508) (lf 15906480325) (lf 15839568068)) (node (node (lf 102815008792731) (lf 139648178307096) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 119311307530389) (lf 130307900350637)) (node (node (lf 88521290514584) (lf 2080894) (lf 88521290514584) (lf 88521290514584)) (lf 34638576148527) (lf 12765570287955625001034) (lf 208915598770236)) (node (lf 101716705222793) (lf 127007083520195) (lf 53332690001999) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc3be4bc185921a0a5dec6f517792efe56884f290df22f44374bbd87922eee2798a0b941621ba405c8bd10152ee618f87609727151c5c94125824a191a420c85110812ede02c8110976b002420580b70a852ece150875897630f2427d4baf834a0aca5d6c2ab0eb12e9e5d388ca9757074c3494ba98ee61d625d3c8bd10f21472453c8a9114d2e961f98ba396ca2e0c28e4ba1853e1d625cfc4db0a752e7638f83f317372bac3ce4b99800e002c27647f38fe600ba5cbc02f0fea229440e8174972b2b1c3234893912a224a5c9c4db14312e46376877c968f00240878b46949b29343654b8f8eae115c51183450b492e3626e875895af2b5c1574b8b8dd21a025c4c3390dc92e1e1ac8780970b0d4c3c04b83909a22325c0c7430dbd2dfe14d834a96fb0a643ac4b7b95e21e025bccaf10f392dde323878116eb2a744474b73862a03b25b8c2a30eb12dbe03d82d296db1c7c3ce485d90ba00ba5b5c4050aa210ca5b4c5510ec12d9e03482b296cb12dc3224b6391b220f645e883c913722f444d487b90f6225441f4b6190ee23244564b5f95ca2d325aec7b70bd52d6e42688b690eb025c29047df90d6025c3ef88750a412d565aa82b096b313242794b5786262c6a5aac84d105d2d4e38c879c96a313ac0884b4f87da10ba5a6c4c909e92d2e0ef869a9693077c34b4b4788b61692544ca89056d2d1638c8b438c021e725a0c30f05320b323c2c6ef0f092cfe377877e967b13342678a2096770a3c3a84b398f261da41a44b378e2a1a423e6c8c30f992896512802e966b0fb42914b33812e148a598c09705b92cbe14382da965b019c1584aa980d22aa23f2c7e5003d2a7e54f875c96571324594c06909e91f2e183875c8f931f2c3e44b2787e61472591cb23117d2c964678b238fb613d2590c06905612a963b884e31549110610882150b0215fc07980f7088210ec5104861918221821bbc3b708e20fa21bac37700420dd258fc4dd0b3d234e3c088c50fbe234c50d4b1d80aa02da58dc1d904112c6623d84770cfd2c5e0ee8696962b07743494b1388fa0f8a588cb11130e153c4c14b118aa2158c4d44b0f88fa0fa2586cb0d120e1ac44c44b0d8d761abc4884b0b93561a744d64b099612262c35a891296131a7c3508906960f138c2d2859b0a86014c2ed8110945b176c5164b0588061a4254bc54b152d2c0e0e882ee9603187c200854095ff1ba433f4afd83be0bba57dc38315992be63b6875895ef071c3494af58f261a02579c77d15e329e44624aef8cfe1e442874aed959a2bae538851c95d322f443c4ae78372081a572ca310a39213646a887490030c6c3fcc5550ec10e36017838d0fea2294426448d9002230440c448b891612323eac02f0faa1fe2571c35906592b8626885f70b012b062718ac090db21b4464888e95bf0bd43b04add876a104256dc7750eb11cae395879c95b3043c1a84ad794121e0256ac6e90efd2b4e1ef867e941328244194ad1941221ba567c1d90d252aee150839315752b3630087a0959710143484ac98f3a2b1e53c888c958b09c401b4a2f945e234a561c5ad0c8d1236246879c906323244184ac18c2e14f2406c89510192afe1ef86828fb31f6445d480f9182203a55ec16d0749125e3d084970f3d2aee3b7834a9023230c4084ab98aba1d8255bc4570b452ad628e84950f392ace3ef88d30f412ac61b4834a955f0b2c3424aad83721a02555c3e1004d2aa626484f6954f0a6418782ec954b18a422a85a495471c1c0134aa1905e1f7c469879c953f22e454ec8c9118d2a6e2a4876095330c3c3b04a9789b614fa54ac839105d2a4e3b3859e952317d429e4a8f89b61514310853c951b18b42a14a8b8e2a1a4a41bc4dd0b96167a3eec7dd106d1f5e3eb886c951320c43ebc7d7150f22e43ae4a7b94f61d72542c8b9119220c4159487185320c2c17747db8fb621c2541c2b3150321c444a883494ff23244364a7d86321d8253dc8b714f323544694a778c56150a53ac32b10871f7c4214a73880a29a2538c879117a236242ec7f3116a2172537c3df0d0929b628e83ed0d2d29ae26584f694d3136c2a3853e948329044184a6785320c3c1774a65880a1a5a531c28906b20aba530c1430bde11cc24086e494bf01ec2884a5d89b6152429e4a5b8d061a0423f83e294b312ac5254a578e722956255803694a7089c3734a518cca1bac3654a4f8cca1bbc3644a4d918a227646a889c949709d401b4a4984420d42523c717138d29163ab833b0b3d290e10c834c9483232445c4a3f813602645084a3d91e601a44954a3b80be13d251cc3970c6a1eca51bc10f0b3d28d604b82da94670f242794a3190ea28be3ef886a945b17640134a2b86da287a514c6e10dce094c513c475004d28963f887cf803e1f3c3f347c98f920012511c4570dc92886002801f0f9223043f2483991aa20e250fc7030e02009a50ec4550c5e166a50dc3830f3d2866202853a942f0f244c34a1587f6284e22883c09423072c0e68a0f800a00bc3e688c30fe128363f8802e94171df4504c7d91195281e1db86de940b074c34b4a03815a14fa500c40513ff076434b49fd87b2144a4fdc1ab05a127e6040851293ef1a8c4bb49f583721a0a4f9c9f1127627cc17f81b9120927ce17a82cd13e324ec17d892093df27bc4ea869d13b927be35686a313a1) (ReplayFast.packedGroup 6 0x2e0c5b24ce989922e72673ca710f393396641838305ee0724671cb63195933861c182da99bf19ac392887d19bb235c3ce4cdb8956103a66cc4df07b20f02512c387070a289266bc66510f9217607b8a20892b0e143ce849510ba0fe2668c8670b0233442bf4cd591261474664864490af0f34002885699930ec424484f509e6019420d84671991334e144887c913b214444e84410d95334628e85211996054443e80f9199f0a2c3e88812999b052c021811b01f1332e3318669197933261e6885310b21f2433783f8998f0e145e44cc59906330e43e88d6891b052c07980f702ea123404e4cbb8cd2199c33184f3169a0f240328cba998305d465fc7d3103932f62478cbb87f2001442f43cb851229fc418887d05662f1c333866900d601941aa87c90fca16ec1e584f2997324a42fb8926996f26644cb85f7132932d626585a90c8a191c24587e9103a05d408d81230b0213d44378880996713442904cb1920a0c14490490192020bfc182891c9203240417d8902995f32bc65889b70c1226a2658c5fb0c02269a657c9cf136a17dc4e14cad851e0b62655c9cb0b5a26fa654c6330c6a00da653c49f095210ca652c6b11209328e1138bf8994312d42598a24993f025c2924c9d87c21a1264dc26f04e6066a64cc1dd0d35325e01a84a5192b1b9c44b822899271a944754c9182d602f2647c4a9082d3236644895299170e0c49d4c89990624ea4a5cc8316a6252a643c7170d9132160b3811099070e0c3d0463b806218fa31bc63b006618da640c4df0eb131fe0b580b898fb21ec16e4c7982d602fa523ca4713912ed614e8758968f0b3c16a829d037d2ac637686f513a523564e285ad137123264788097128522ce005819908b21b9a444c88911661df2461c8c10bde143a460c5130282143a45ec29f09c21d62454c5d3115122d605982ec91671dfc1ac892b0b5a24a2458c3b707aa22b2455c3590dea22ac457ca090efd22b636f88970e2522560c888949157069453148a98b12175c44b8026914b0b44167824f037d226626e8457089e16241f2850e911322243be48978dbe091c3734895848606f2444c95d0b5a256a441c4e5176921fe3ba8b46909f1da4558426384c631e2002c84f000920264278808805f222401747e9914a1fa23e9c8a50fa51fae45a87ea8fa322d43e84821916a2082402c8b510091f8e45a87e28ceb230c33a48639186218a413c8c3104d1ff646187fc904b230441247f7917a1fda43ec8c91159219e464887e908b232442247f591aa1fd2428c8d510f908fe428823e90932144424412f912a04ba416c8951105126645484988ea322cc3a8481791621d423fbc8af0ea11fd645587508ceb225c33a47eb913219d224cc867093108fe416823e825f205c097402f8fee00ba3f4c7f5005d007e3f4801e8fa71fac00f40058fa600123e8c7d10009294e3b98a5297f31dcc5fc4b078ece2c1a5a3c4eb168d31ee3b986e0971f1dc45c74bef85462fba611c31d18452ac614d8ab0943b1dc450e4a458eaa2912615c76b0eb12f361218c2a94731dbc51c4a238ee2288a59ac47117991a6616f82db038e1d3c59a869898f3090413f4c7785422fd263ac1430be631ce012837a98e300440764c6f91b22b32636c40d0d3531ae22a86de98d31a5c0e38c6785b22d8c3cf4c6588aa1cbc36f4c638d5e2602630c0110865317e1da8696914722a44514c5d953e2cfa62dc3890f3d316600880ee98af1b6c2d14833917a20ca62ac4d115d5311e3048996917706dc340489f9192227a3f8c8bd11761d723f3cc490e4e00bc3f888c30fce311c37986f1003d314e1ee868698a31bf436f84710cfd231e3ae88c71171313e0b3834a989b087c1a447ef8fde00ba625c247045531262e183610f01311e3bf877d06c20d7c2e0801e84bf098412f82d8988b0e2c30387a080cf019c1b082b0988704ac15847ed803e22243f64c418c12134428e4c3f8dda1dfa61ec5ad132d30ee143809705f20b7443d852498732a7443b4c3796a630d65788b908f9b1f340024c338b4e166a618c5ad1721215645a8854985f08941a44879917a21e42904c2d809a04cc0454c2b8322070a614c197032a0d22613c715184b0fb43484c23802215a40764c218b5a1df260fca7110e93076578877e98370ffc34848c79192231c3bf4c198ad21d8260bc4bf0cc130563a9853c982711d43874c118bf6303e392879c981b089c1a44c0b87fa14fa604c3d30cfd301e1fe853a980b18ac3d94c0389c61d62600c6f50efd2ffe352898097fb13444cb4bfb87ba19fa5fcc351069204d4514470b8df61b82384c709004a1c2a42cc8c110b12fde3b886e097eb07641754bf3851e0e0c1964bf1943624ea5f7c1df05e52fb601180210e192fae2018696874305a40b68a5c873f0e84018839e824b232c44885c3024a1e025f4c39114b12f9e137822a8bc7179c2f280268bc317842f1802697cb07f421a4be38bfe192c244851c97c3008c012837297bf05b41d14bdd85a20b3409f8086915b22b43a84bdb835a1a02519c4cb14652f66144828712712f5e26d85490a212f560b4854297a700245e8c00b17592f3e2cf85a1077e116a5b0c6630cca276a59dcb3b16c221d23f7c8c10fdd2f361db845a97971d445b0851c979300bc04e87f5114a201a5e3c289055d2f161438a349787)) (q (ReplayFast.packedGroup 6 0x13241e5881a94db02b42aa8b72907f23a4645831511d230646c7480587620fe2360c8e90c0f0c5460c4045808a17d430386050c020a244b688e912de138c69b855519162fc449d853d0e460bdc04787ef141a2a4416d8819106220fc3248d1111261b046ac404585120c9c64187a10f3a32345a9837d070e0e1453687210e3e25b4474896b12ee1fbc3f983151a522064402896f09922b34448886f15d21fdc6898045013a0ec40008d230fd52b3625b864b019605d2243c76705120c0c56688d910662cb44b68069060620cc43782b3090e0f0c0d28cef12e92b365668d8e9b2f0a94151800c9b2b1e442cd4acd94da1e84566879f0bea1c7c4b7897709c636262a88a1894db322c53685f50c0225bc27185510a761014650c6a712ed29b63ce87150e3e25dc349869103be0ffc65044419b1211044be449590a22232220c7fd1b2a110446c883d051225c447485fb1b1a322c49d82f705b60b64672808f038e25dc6c785fb11b22ba4539896f09a229b2220c7fd1b2a13bc193897111d217ec3d0879d191a2d4c1be8715062a25e4220849512dd36563fe80c10026363c2ae86b112ea0f7c21a867f086211ec6c9c49d098536462fd89709b1f1aec4b54d5385120d546a94d898ffa36244be4d8d8ac2362e18a87609b1313742ea86bb0d6225ac4ba8d878aba352a6b3c8e91ace2fc26c2c54909ba2f5c2878d6f010a0ed458f859d00461dc4251845a9afb35f42cd4cbf912a1b92442c7650df63534372481b91b22ba446b84c90a3a335443e86c10762206c42d888507f1121e27d84f70b76121a650c00d17c713ac1528758903b16bc40e488591ba224c46c8ae900562f8a431c6470c8a052c0ba84b5197d032e25b8b65024e192a050c0cb00c2028240ec0f30b011ff66bf897a892b134444287a1070e0e143ce87210fd220740ba84d11aaa218c3fe8b5319060a246508495003a0d540d182b500de000c07b84d5088621dc6c1c8670b0d22163b28289023216bc1ab80f3143e16043708885041a21241974ca189a20e1c1c287e9103a355465087cf1122223c2d58ae910ce160429080f7198d36066b785a29aff1ae44824d7d82ce168a6bdc40b0d2135e60f086928883152c2204d77854a0a8c6bac457001935ce0f0869a8193023c0644d7183b60baa6b7c133009a02126b6c1330a2935ae35e89909ad3287c3cb4c438512310a6b3cd0912dd32d643184cb196a2244447886f0fee219c279857f075a11942214d658df61e5a621c357188532860ba8ca10c9512563ce871f0f420e1c4178835109a1fd4449851d0c960ec425b84949ac732c43ae4d61904e085a596c28906ae2cb26afc273094e00da694c4e3015a0bb41788bef054a07840068d2908162a326aec4e31a0d356e1dd800c9ab305d4650864c9aaf0d6c3bf8237065535561c38385141933861478ce0987b030c3234439887215fa220c4db015a0bc417682a3054a11040064a758b7a30f2020c8450081221e09e80ee8087054402180fa908f054c6a04041807a0104197887d04b21b0a292c28906b22e1c3bf846d0a4a1724090812b065a0ac441988468b9317243e988868a4b0a2453a40458a4a1474022809c89ab00ec26a85209aa7068c15a46c38d86085a6a8c9a109ba14426a7c835101a03226a6c8950d01352e1ef850e9a932f1c3248d47833e28826a2c4d5008614826a1c3d90a1d3506144864905621f4c01e881501f52f8e0ba8be29a7f0a2446588c510661fdc421832d0656063436382170032068c07d8065056934d614483591a76125c46c88d710662a744228d110c922e1c19685c51a6a34f640787e49a770a241ac87e90fde205469d8b870efe17142e387e514eb192411b8a75105d34ee14488cb118a20cc4218d35065934e603582b49a6f138c2aa8d069a6b0a2468882b100ca03ea699c4cf00ca13d255ac61115691cae3088aeb0e550f163f78a0d0fca0f143e646678cd2199c3e64d318c02344a266c4cd099e1f32697c6910816296a671c1c919c61e7a696c1950451331e1c38cc6952320ec46b82db0f42023c54843cb959a0f2c46b4d2b899226d2694c4e31a4a150c31480369a4f154c202853e9a4b103401b4d238faa1fcc42f8805013a01941fc83c909ed3486267806516450f1626683c509e5347e38f89769a3b1c644e94d1b8e3225e268cc665135d07be0f787489a2f154421a4d15899a19c43fb4d1389921482470c09711c13446144835700d60ac2687c811104e085c197803d01f534362528b3499f32a0c1964b2396461d7259ec71914352a0e42488de90e721bc1e184f6879706941e546c18b7e16ec3e74649851233e2243c19f03462cf2220c53f0a7a102c203863d00620792194c5a909960a241818069165221ac43988510fba160419482b0887f01a45418b2884f30644342423f8766235c43388df088219cc21d843f0d821f343e487e5141a0d540d18279047d00161d986650cd21f34002881b10ca05d43248463090e110a685c4cd099e1f22684c4db0a96341e056853c9a0b19c4681c4d710f934060ce868099ff0c143ae4cfd8d0619fc12881bc99f702b41764cf986aa068c1574cf790b2214a67ac4d909ae03d45074cd58992236446e886f15d233543fb4cf391261912564c71f15922d92678c3c319df06743414ced83c6002c0c78a5a99d7) (q (ReplayFast.packedGroup 6 0x1dfc374825a805b2ba4291402b805600b43068d3480cf06745c5401d86b20a24321801d00ce028646588c51066210c53c8a630c920cac1968d9d0f3e067c0aa84cc80cf15e4292401d8c1a125c57885248033010432180190ace15642b1801d06061aec475401d8872006c00e87dd11a219d200ec385070e0d641448d1114c60ac4324819f00ca36b433a8ad10789006e30886bb16210066020806706b2049c4658833118a29e442188cd114e233c0c383850c86006c37b86f90dda0074050860d1aaa2894413806b003203cc09740a18c86061c09388cb119a229c462884314f2006c37c86f710660c0c2fa80a10c2207c2050c8e9191625c46ae896e803b1e6c2fa86430b4e16cc050827a803721bc3cd8385070e07d4245827b0fde21a400d84cb003a119c279401b870e0e143ea888b0fe60a241ac879b04f63554437861509921fdc0d28467003613e468a867300ca1f420d2c385070e1fbc434801d8d7612e200dc01d0035061e3cd838506b20a2409388cb119a231441988a7108629e46888a63056219240cf8065030e06940f786f70dda2894306823e834b21bc1c2838709160f120c3c28906b220cc15880650c9234442d985c5047e34546a441278bea0d645c3877f0cea169c2d986ed01431844645897912e225bc3b884e30eb235dc2cd406795be01043cd838507060e1c2fa83590512190c455896d024e232c462883314f2298c158805f1b4a25c430686090fde1fa440c88071ace019c0bb81f310160282093c96d070a17d41ac82890c862e1c3bf8d590b4e1bdc37681a50232310c0958127024220bc41a8843101a0cbc1f786111aaa209c10b8187031a1fd4263851b0a22143c06388e900ea25d421ec3d900190fbe4b78bd714ba012c0428d09191506962e4860d144901061ac82890082159c2ac854f0ac606943d088d911ae20cc5748a9d108a2e1c3bf8d5906560cb437b86ed02421f4c40a83ef060623b447785b3198d0fbe144835902421fb4415801f14c60ac40cf803d042e00a46a087d10b6615f44ca83ef130106960d2830311da23bc43c88ea834b0a241ac843d119623144198a7912da211c0d288ee887b10e45c385b3099d10e635d898080830d6402087a111b2235c54e877f0dd21bd456f883304b7298c0ce868112e9010656f8385070e0d64144804111962314419884310a229e453182b10c921e745a9819f0e4228344138217065e047401e87cf1a1e1f342db8cf5087101061ac877f0dda1bdc5c38d59070a0a2412d8a25003e1fb4390882b0f3a236446b88db1066211453182b1047e067c02087d109ae10f43fb83b10e8e1262267c359170e1dfc6ac86ed04b61bdc1c28dad099e1c8411f8a830f39096e621882f14f21d143ce400384b613241ac8289170e1dfc6ac85c70b8a1bd437687d3003e1f3c40a8a0d1b3a236446b8ae90fee2114195832d042603ec02180030a460fcc3f545798c1e18341ac8289170e35642bc85b70b720cb43e78849141a237c6ce474986b20a2469a8d4119f236721abc3590512210c53c832d1b3a125c0aa8d3a83e328940f8835680372044144801b08ce13e40328d0f01f6063419741f583ea1d22663c0431a2521e626481a511b2235c5748a9d0a3a0fc433a41a5899e13241c1879d16a61c7c39081a50cea01944658cc710f119d65c38d591b5906966aa83590512354c15a819f034a36b45c388cb10de1fdc27c83ad0ce936b62e385c5144936ae2db85b9144936a646288510afd205e42488d08fb71f6c40b4da7876a0f926d2c4dd0b9614423fec7fd000a368e3dd897c9b430eec251840e9b3f188c30f80369b3b0e14391879e95471c145514d9b89b6144269cc66b10f90d5e14483571a7136664bb8b9312dd36162ab85cb09ba352a50cc54d143135c635c897a8b8735642e187e50b821bdc3be45c38b860d743c04d65854635c26b0c855003d35661ad8d3f8df21dfa694cae910de344c0618b4c9a4721bc5748893169a30f46894cef8de61dfa002c005124133960e48cac996b0edc23883e4981f35bc28a4b7383621a021f7c3ef0a390016002897e8fc71f8c00f4b2d8ce21f42590c4dd0baa1442566c7651ac9001600289728d870634361427b870e0e143f788690b8a171c51286f904f61aec25c8748847f1fb44158359051208fa267c359105e1f7453c88d10f3a2e1c3bf87210b8a171c37c8a24899b283438c8d6084b7231453c879f005f0a2446288430656096c19688cb106600bc3f48a0d1056205469f84cf099a03ec0cf8d38910b28245c3484786062c8241fca09056108fe5318847047d0016002881b8ef21f0a360c4db09ba32ba243c3df0a251106269851c879725dc6078978865329745eb804b1b09048e5c38b750c89006600c82890246046c15a823f865e067c10b40f78ac21d82002c9050ffa1104002897c81eb132428e40458d3a277a002c045051225b44b885fb099616a419488d911ae237443787f710ce224c594881d0afe160421b80f701ea08fc0028979110a25d2194c5a90bf60a243d0879d16a60e1c1c283290e4232d450640458ece121c02288d9107a0a244b688e9079617d4300896f09c634dc2aa853d191624ec04782f705b50f2e474883f0796363c17a8c188797363c46c88331a22192441e828908321b0449d8ce505b225dc0e38a6512de) (ReplayFast.packedGroup 6 0x390e2518e4290f3066443c4dc5832237120f9c05303e52c1658280369b77014c6dd4e9987be14523ebc7d709e53a5e1478d389d2b1d9c6014e93800e06cc5ee4e91854e1d62747c4db0eb13a3653f8b589d17103c34b4e89877e1162743c2a107260baa742c299015a0c341774e83800e0212740c18f0d05348e4658d23119d39fe5cc87589cfb0d644084e7b80d20be41584e79810239de18b82d09ceb0d643bf4e7397ae012c52e4e718ac239be18e87609cdb1dbc3ac4e6b85422ea2734c19703c5399e0e38a8a9ccb06440df4e6386d21e5a730c2270dc129de2718a769cbf07441754e5d800e022a62cc3170abe020462c4e5b877a105a72cc007031e2f7272bc28705b93956005840e9ca721f443b4e5180120212727cb7b0f3d30e661c877c9c9b0a6411f4e4b8ed22eca724c4e31765391e0c781be9c8b082c104818f0385390e1dd84109c83139c3ac4e3f8b7216dc3e748b187b222c20abc7a102ae148271ec5c70f0138ee0ca83509c7313a43ac47238e46316a55ac84d14f22ad271bc4eb021e1dd42cf4e3583660b4a719c8d911ae21bc54e8e0d09e52bfe1e18afe9c632b4469a4e2f88ae166a716c2290dcd0ae616282b90d06296c715c3b90eb138a6168804b17b9389e087834e9c4b16f45ddc6ed1775388e2d9877c9c431d7c1044e1f8b7a2e4270ec10f0b45386e4498b649c3330a40f14e1780ae01543ac4e1589be350a709c3c30cfd38460e386969c1f03bc076804b017d38361e18aff0ef9382e04085109c1310cc21c84349c0f1bf41eb86df09560f02702c36905360d22701c6eb0d91351e1778d4705d9380600480869bff1dcc11386e49bef0b44166813f1bed37f614d82cd1bf70d941b380269bf30a7416882cd0d021a0c09f847f1bef094c0134df5854e37ce154800c9be31df43c086f706ba1f926f7c3190636004a6f6c107028937ae41688dc9bcf136c6f34de989d618b4085859e9bcf15242874de58902050c0134de38536133a3f4c8670afe04bc3d0849102a600f408e82610fd21fcc50688150fa2199c07c829510f937860eb86929bbf2e4c539816b016d37761dd86909bb71a4c34883ff03be003233ac4dd0cea2c7a6ecc05718fd36f625a85bb1b79375e3ab82eb05de05a405c44cd886a13342184dd580a20222672cce505b20b6c0e4809711ed33964d68ce512b11106168805117b90ea61d484409ba7050c09b834c9ba311fc1f24dcf8c121e726e6c55f0109372e2af80e69b9311c422c4879848a21e2125c24b04fd371e09a81109b8b090c1144dc38eaa0b3a6e0c137022536fe16782d3063206fa6dec6010c89124e29184930a4106860d0828b0565031e04b80c6910b221453148478ee61cc44234dbb82c602e26dcc60916a536de1f98db589a2182e2fb851c812b02543058d129b6702d41794c9583ca09cc64a4daf89a236ba6d8c7250f3d36be30485209b5b023c1be82ec9b3718243d04d7789a217dc2904d718b7a2d626b3c56308613576336866f0fa1354e2cd84ad0dbd05de399862f0f65053e0bb814d029e1e826a7c2e90a853526133827e9a8f09c40f2427d84fa0b4a6a0c0971a251a6641e8ae90d3134fe1b482d29a7716cc3c04d35899616cc27a4d0f8ebe039267cc7b506f533d61128350998f20840d34c9584d61b8263cc2250dcd2e9613a83a4973708941ca835096b7026c16d41a38346351a5aac7190f3d2c462fb88748fbf132c59586090fbd2b1e38c8a508e4f1c9c3f7415987160b6c0ac87a0952b00f407c4a8386be34fa540c75d16b6148a518c5d5144b137428a48df8bf61e842c0837d01e20d2a457c5c50ef9229e54a82b09097026c29043638fa6212c1b148998fea22da13ec353118d04b6134827c825304b40948b4c9117154c29e4879867208a2015c611005521a62fb8b6484bf0e2412f879e908f08943704679953a1df453f887d0cf213ca420c16d02ce0d3241ac2070416099413f4827963a00cc2084811915e0ac2405c8cb0efd201e6a782b28ffb13240348b5510e91fae07780eb02ba06023eec4c917491f565638b648f3710c46c984348ea31d7c10347498fea23123a3c4c910ea28c459446f98e5e067a33ac4a50b4519260b2839c8c2b31e407285ff82c206022bcc5451b35149637f86fd004d146e18d84cf81020b3a266c3bd093a105a25cc36f06e2009a24cc8410ea1122e08385a288730ed420b43f18bfe327a1f7c34b048a0d421e2cb7f069e09b462543578ee213746d285cb1ade167c44c85a284f71dbc1c9834884bb04fc013425b8cd20a2c43e423f861e0baa11ac3590b660ac454084f483eb18cc39b87b283e7058c05b41f185b6097416e41ef83b20c4c10341a58a22144c0a18aaa833f1d5464a406780ce298a0c5c53f09522b720c3c60d0f3904be2658580824f012c04240a180062412020c0690f962904158402f831208d410b402b8e420fc45cd401d8316069a00dcd0105690066264852116b61d72001c7fd000a190c6b88041003200742b385590a9e158c1ac802b060623b447788eb0036184c304800280570a241ac8439003600ac46588c51066210c53c8847065a1e7c47781550c1200ba015c35905122e1c09785b30b8a171c417884711de184c3a4401d95be00741ac82890056028400e812f105e049a097cb870b660d5a093c8ab06b2)))) (q (q (ReplayFast.packedGroup 6 0x1eca7e0c16705420d44627824504553dfe7bf8fbf8c6a18cc3d887ad006e18d43198fdf03c23f041518fbe9f8307841798fc10a7232627efc2a5006e07847734f7f9efe3ecc7ef8399073634927efcfb3054a1ecc3478ee69eff3f7c3d98ee11f862fbc7e28f7f00193f7e1cc839b0f5e3eac692800d1f923f76174869a902f0d6473a881706593f6e2d48b289fb30d6461f4fd783aa0bca7eac3991fa70e6c01b4fd18a2623040424fcd8ca23f327e7c3ff13fd3f36327850e9f971d8c3ac4f1f9f6618d478f4fc9806e101c7bf4f338e6e3cca7e3c39b01520bc211ac06912a608d44be4fc5881600327e1c0b51f0d3c7e78f8fb29f8336cc7738f871f7f3edc0064db3873636ca7dec40d1f770e3c1c880369f73380c34b4fb788161a6a7dac4370781292e256816d14953ece05984e70a852086410801e9f6318d405a839b00622fbc3478f7f0a86139c0064faf88ae3bda7d6c29906162fd27d5c1df006e1cdc6364fa9827605fa7d3c29906163dca7d2c1e11a4a150a7d1c6b9122530163b68c049f4305040434f9f806e0e640598e0303b61ecc0068753180d3e761048207049209fa7cdc76b0e661eca7ccc29906163a927cbc02707c2143a7cac13b028613043304f9397ba021c0dfc021037d3e4654e8c209f1f12742074f8d8ab63be42884f8b83660b427c4c1e107320baa7c3c7371f0b1ce401b4f83802e15ac0754f81837637dc3424f7f995213942a14f7d87261dbc3d94ee98c3a3ba27bdc197032608127bcc29f1eef0a7400647278e521c9a7bac07d059d3dce0ec82ee9ee3132c2d48b229edf2f5c6f3813f08fe009a7b5cf6b0b3d3db626e8b1f1ed7166c083844f004d3da63a986e7112e34b27b3c3150626004a7b2c549173d31363b9836b18993d8e2ae8f6186261d827afc8e9060224ea7aecdd703a200327adc7690eb13d66122822c9eaf0e640f08ee10eaa0baa7aac1ad0d053d4e26d896e9ea31bf434886931dda06543734e3f83560b3266dc69319b61a5a6d5c1b30d09125e45c88b7153a29e46ce84971b561c840c34dab870e35646d587ef1be1125e45b8a791b3a22e454e8d590f42125c30787ef141a38fc6f84f4f8a0a0b4a55fc4db09c2137c00686ad0d7226ac48581ad157d088e11180369e9b18e43d94f4b8eae06bc1b782d2993b326c34945038a060dbc1b88c9c8a071d5c3a982d31e92140c55187969e931d5c04182d29e8f1d4c34283e10a023d163cb8f4386da3d061b580269e7f0db4551470b8ea61c2a55fc4db0d6e2afa64ec0271546327259fc75314a61b84515825308ea1c4a377c665167e1bbc5264abf957e260a79ec1ad157d3cee3a987370f6612a434d4f398226009c0b2836b04360d2279bc3431de93cd611e83629b830d3c1a481651b81226626488990eb93cce20186949e6327046cd89ec9e5f193c2f44f2d8bae174c0134f2b89b6152c2894f298eae137c27082d103560032267c081027604f426787570a213c9e12781c2951f136c150876f151e18842a280b3016a1ecc29d84ab006e3bf41378351026a044a792c25105a53c8e3b886de9e4318bc31880369e3f18cc01b4f1d8bc61c3a78dc1b9155a1a0c23f8df69e3325140e489c69e2f139c05b4f1582860de2789c25304a20b52788c76518a13c3e2de8bc29e1b10bc216856900253c2e50f86e09e131da41b6836b066a009c516844f0b413a6e17786971d361a4a783c4a71e0b138c2d28a770b363c0e09b8eb29e033bfc29e84db09ce021a77fc04b016d3bf63b78395069209bc3d94c4f82da313a77dc6970d2209cc0f14ef98bba177c0134ef78dca1b7c13782289deb09b41144ef387be352c33f868311821204778c251004d3bbe3008b9c9ddb128c1dd84589dd7002c229822a9dd3113c01385d10202167a773c0b305e53b960d68c9a9dc7002405c4ee18e721eca759c1631d653b7e09c817e9dbb1bb44984edb82da05945494ed9820e0d3a76bc72512612bb634e892c952b0c0448e458589922bb22b7c0110add05562c2857f02aa2a5276ac0b1001907fe0ff801285c30e0c14782e08147028c0064ed382162fbc0064b7996f21df2768c5511c853b3e0e982069d9b153c29d4ecb90fa235c3d24ec9849e0d22763c91f051e2472762c47308b53b0e2fb86449d83198c2de86f51d7f132475ec7490ef93aee0b4839c9d7316942cd813702213ade01085f29d6b01a473e4eb380a60442758c77d1d5f1bd44ba4a7594ea26642d989b69d5b3aac2d2859b026e11e42f94eab893611bc2614ea986ee16942cd813708fa17ca753c0ab0a793a960ea82ea9d4706040c18139002203aa750c13f06f53a7e1898351032a0792453c8a714690fa6218843308ee0fa274ec26704113a6e0b48a589c0f00441044e0384e600da697c0b50a79332653a877c99771d2c6644bc5899232ea001c1ed000508d6265823480830c1c02040a18f3202823fec2870ff922ce3aa88b2916b0be45e2473d854a22d239dc133004d17b639d80350e7917a62f480230bd933462688cd080071e640014235851208d2050c2ad014111162228e068ffb0be43fe4ccb959634ba65ec6651c050ebe1d78cbc87670ecc6654c97895a325a454c58b115105de3b8817697371dcc5cd4e058ed23812632c77118c91b0e396869a84f70a8413d4237846e1b0a696c26b1a59) (ReplayFast.packedGroup 6 0xf547a0516d95a235c28b5cdfb069145a65a989789a833504474516789922c9a8b2c93b05ff0bfc4825153a2a625f26a9c4e91afa354c87a8036981b0a9c6065163867a1b928aac2a722a945860868350a2bf12a4256869aa2bb0a9c81d915b83ba00da8acc21b03353bbe4c68eef139129363768a4d187d2cb659687f2a2af26bc55488f89c4b38944d9514f8eae453a8aac22706a1454e55888c6a2a30a6c0d581d32075453e01b81cf207545362de899ea297043430e859ca07740ec01b51499bfe0032791cf23228f43d43a15143a28625ca8a2d1190171450e300896e8c7700d431d51358eaa44d28a0c1e105d544fe0e48904a27b235c89dca9d225d44e626e90c51fee2cd40199028a0b31304019849f20b12e063b890f51aa62e0287bd0f71339402e805897ca1ef43dc4ef513785a60b3418d8086a26b1d5c2d18d7d176d42561b79094a26744243c05131815200da897d0b50ef942563b6829916fa13ac84a512d97e2254a895cd1f0f3944a64a9912781422482892c09719c1448e17580cd05e5448625484109297252c5a98962a23f13ac882511d80a60032546c4e3151944660b59118a237058c2a1511982c61672695cd2b134943c6878879c9aa71dc422a8d52a22f0a6418582cca22b04d45db51139f1a0c8a269c77108aa18642cd4215842a134c4b751118eda167c2d1862f1669443e195815301f544364d6887511ed441601b91050019442e4cc89a912562aa44794217865e0cb412c8216a213423c4a94a0f8f5a43ea1bfc32101c90856196832f06fe0e0410a8a0ea20f24f45938948a20b1d5c0ed82f2a2070fcc335828f1795440604b88f2a1ff26744ca8b27130143f63ab8c9b209143ee01b8c99001943e6147893aa1cf187487350f78b7a271a87ac6df04de1b92879c2fb060e2392878c71f12c2320c4a450d3a1a60032877c9b3134624d455488fca1db06a40cd50eb80621d0a874c6f51ce9439e2d0866102b6044282ac1d505d60bcc1889054a1cb1ce4871c1d70d3543860da82cca1bf185c5cf50dd92ee1a744ba50db894e2cd286cc359065d435e29f90d580960032869c22317ed434610e86e4a18b166c86285a2a19f40a41694ec79366277c593899097b32f6476350cd8eae0bcc175830d1bb1432e175800d03b600da864c383127d431e3b38ff7164243160b39028a187078417950c18b3a19840ad9058a17f151456050bd996a0f9423e859aa17700cc59a4bc392ea2f0c4bc49db8e3e1c644ed50b996ca25aa84fc3950502427c3ac50b784da099c12a50b58dda25e2859c21f0dc942c64d78601139142be1d2908d82da4232856cdf50eb1346668c89aaa15726cc49a894f116a23f2854c2a7001940863159020a10f0a6c84350a78eea40c410f90a597ee1b94851c4550e8542860b48036a13f0cfc1988254a13b162479184ad0e8542262749088a1372ed47f750898ee2002422b9088a13326045b28998a12f1744013509585a60b341868086a12705040a182d2a0bb0c2c82e509192b2025c473508f86b22482844d0890b4942360198165166a1692845cd970eb12eb625c8baca0cb41944625089826e05940884333959a0dac1b68333004e11c437250879bf60b4a842c165001a13ac2cf50838eea28dc82f859a9c3b1dd42758e1c9c931dd47244fd992ca278c4f48fd912652dbe14f8b6ea1031e042de8c3f133d41fe2a1853b0aaa07ca83bc96920ee27b283ec4c5095d41ee23883b707c541e64b289eb014224ca83bc9e71fb224da83ac7db16b141ce03d807906ea0954013507192ce27b40508934a0df263c836c6a513b941ae37689e6a0d325ac3528976a0cf00144b4506594f2418e4bc8db112ed418601a839ca0bf0edc006505d85320b4282cc4dd20b2167276bced7125d416e4a882fb126d41668148510a07f00cc81f5057876a103a82ac0530171414e0e08254a0a327c44bd504f8c5e4136824859aa09727643578992a0530134814504989d213ac006504795621dfa822c00512a5410e4ec89930d3e27821bcc023004a0de2820c52d081d40fe0b68165163e16743b88b34a06b2ac481a89d6a07b0a9c138903b8442066a81cc395206f0e5c01b50358dd62792819c7a10f3e1c7c80b503184ea09b4370502f82da05942cec59d0ea61682816c755033540ae1cc8036a05304cc088432986523d92571c28915c5409e34d81970eb1409607580ed0272022a811c99f0cd6267278ccf19121d4086271853aa03f25642648956a03b19ac4bc500da01a266a80dc76d0c5e168271fc3191c7d405680a8990a0330c64166500fa01e26aa80bc9c70c0226b280ac6a513bd404e1f9896a96c32d844e9866b13a1404635689d6a01f18044e2500d8b7a2712712c9a9132a38944d7500b92da40262de8972a00f0db4013500588ee0f8a801c29b1add4006083813f069d3b666fd8ed89fff05a40b183509ffb058c02980be9ff7277c2d989ba9ff31da415483509c5f1dc42748e2e946f13ac51b4d3f853634fa7fbc4dd0cea2cd42d14ff596b213cc26589a6879f0f3c217846f07813b3e0d58ece9fe7155c779485d8e5a21727f8cf790eb13fbe14f800c9fdb06b452d4feb836a0b527f4c53b0a7a1034055803690bb1dac3d940f381e621727f3c4050d293f9613881e29fc70ddc2174fe199522e4a7efc39b0c4e)) (q (ReplayFast.packedGroup 6 0x25aa953cebf12dd1e164a9897512f2423c3c252a5938a1a744e352a38aa207cc29e4cd399a6235a94ed29d12e9495e94f82cf05a20de492b52a1853213ac2748dd724ee2f7294fc04d0266021a51dc2850e9e28ec167529d8d3e25aa5d8c96b11d201a45d8529ba266232c3fb84c912dd4a6633183c921814a5e3558910a52b002427592650b494a4e0598d46a5231eec82250c18fb613ca11fc76705322df427584e9047e00343808a1f0f2637dc167818f00fa375a82cd05921814a3e17b830311c94a36893897e8d4325d43508904a517138c2cf859b1c8641fa944c2f711554a1e3528988a50b09c40f552838ace196c07450eb806643aa91cd23911f94a062408712a4ff49343d9527d93b61c5c4f34af985322be293dc4dd0b9615642875279826e2eda852c29d1d2508fe14c8771214a299c11f8169201b40c41d14c3593a6271480689ab186a2d1293bc18f001949c627192710a7949d600480b6a19343244ab52738a9e138c56092718a76390c7814ed79dae24da937c2f712653c0e2cd8f030b494346516858f0e06434275fc5bd1d7d49b638381b10d0949ae516879103761a128fcd1f9124149a63358976a4cf25b44908b6711d14996253845a955f28948d18aa3155e1e5a931caa30f2e1a141278372a4c326bc51a88f8a0bb06e482e525f8baa489292ec8b9113e25e465e8974a0c300cc830525b8066002422881110b490abe1578920a4b32b345499257849e04d4013525592ea198c4bb525385b624ea928ca2d0f2a06d488b524f8956129c1e0800ca49b00cc018873ea48b149436985d1248931ae3b6873318d54916080859ca29b1cd401b4f078eda12ac78350f78b4e43dc8a6859b0dda4912925c7591fe2064c00681bd02163adc2cf52499c5e3adc8e652478486288a8e6c4571c5e47347d75245886e321e3358c86a487115444b52418a4a48b291fc455115903b60af816901d948f62cf86611d6605f40f9523b804612045a85239934626cc5958934a46f1db41cb800d236713ac8d9523582b600da919c2b3124148c60dd8f2d235948be23985a4a0532c7c5128165205148969128b1ea45b40c43708dc50d09481622a9204a45748ac4c451a98b1a46a28a6d14d13c948ae4e8899b22ce26aa787cbc3201a45344b68f0f12e5461e2d39186a4530e54913cca3001948968148a249aa7115c6a9522394c62482910d13312f9468e01091a2a43f1db43189084a43b25ac1e48974a437029c0064f378eda1ec479b85a490c7218c6895219a18a289290bc4c919b9485628891ef1ade3fda909ceab0986128436f5211843e389a907c26b032a07aa66eccd319b94836087800ca417157c287520980fe36927aec4e31eb9315e0838c571db1481e223844b082d481644b8f6ca40721d44a84f5d89d213ac7ae4b2f85f62cba900c227033547fe09c813b059d301e6038f789c17157c7055159854e45628fec2a7069d47ee136834aa3f30a243fa4b518b362d442d051f780be2d328fac007010d47ce3b38a2d0b1242ca8f8c9830c02261a72fc2a31cbd327e1f98c9ea3df1374287481786fa1ba440b4faf8ee2002c7d751ed8352087412a51eb88ae225a8f4c44f1bfd3db63b88f6ca3cf1dc476c844f0dc93b6614d8ed9004d328e1538ca2a3670aa48d94f6d9e5a3db28f1c29b1bf6478a803d1e3189a401a8f2c4b90f2d478e3b8834b0692041c10f8026a3c3173424151df8ee228b47b5446b88d61df271ec3611c7946c626e8557236139961218e648253171c0948780a3bb056c098817ea3b702cc1fe800c9f0300947c051d9924239d44be51d780f628928ead1d5037628b456651d5849e1bec0d984b9089e3bda8e9ca2d0f2d4746019861d179d236e45188daa287450c1e551cf8b8e17143f251cd8b4a04dc29249f98abe27e2851d0a317ed472e052800ca38b01f416a49f989ba27e2852cc95238a076c85251c99cea2482607d1bd1e5a303a8e3c4eb1741468e26e8083234547160ca8c94a3870d64144832aa3831dfc4be51bf9ed616743ab86db069d46f67968b1ea377116c70e5185a34e413a858c34108a216926d8c24f214e46145664ab394f22acc80b8db12161389e1548e26a373398c0dd8a2ca36f2bcc3cf51a39e5a145251bc29b021e468c51b51b589d2167c2cd81070896009a8d9c10f146e0fbc1a585a51e5a425c0a184730be5285650a800ca33b22548ce81bc985f40c461750978b9a425a764cec9037946c62e5850e99df0d7c67751af86be1e028d6c50f0a2a02042b851ab8376421a8d4c3ef1e59469e228800ca34b114401b4eb7804a3ada8d1c5a508e637ec8d0cb7f069e09b4115519f849e0dea8cec24f0699466e2748037021a16928ccd13b117141d64b6896f099241d28cbcc8b12fd0dfe00b837ea32b1dd43ab859107dd464e4cc84b71301464646c9168a31f37ec14d9136a31b24240e4893ea2d7421c14d824322d546163ba90b30b2646146f983eea31716948c283ef0552417a8c4c26f04d61a6a521c36b1485461e5e1897ca30b0a9c10d8350a30715847055181a10230fc4e4517f8c5218b401b517d895a1d028bdc61922f3187401b517785361d628bac99112321ad44eb5173928a16f449f517193221abc4eb514da29a2722867c7711aa5371e6e390cea2df1ab44ba4b31927e2cc44764f418f2e) (q (ReplayFast.packedGroup 6 0x25b4490901f92e625bc3009216902f1d9c37d91d50d01073669b80430f76073440b87f9203b0c7418d9044902f073440b8d8b862a1d842b49068902f25dc0e68817063630646c58043102e494c80e81b9257d40763b38ed10b3641ec3414ed189d2296a6c5c1cd102e0c6c60c929c902f010c3dd8d3717b225fc6c5897712de34dc4bf89db17e223645ec896d099223420e6d25300861d9c0e684e31526166c80f88171d2a0b9495d48178a7a3b442a141cd8086073440b901d12a5205e3b3830f102d40764b780430f76258c4b69143203a25da8a1c4c92286334c49049639a6e25fa0e6c0430f7634dc0e6896312d107364b78d3700861eec8cb897f20662364574896d099224ec14792cb039a23da965c0971a6225ca629c79318a612e2951c92b11c6247404b8d30a03f138c951928a92c725744ac901f11ce24e44b18601183e2d12964d10d1291362e4b0895d12b2407c6c552c7a58e1e5c09a8372a58f11d43865253a4a6010c3c88a2d21ba4b160dd8680a57b23dc939c69d11e9494e86e80430f2228b43dd8d3724a5476e2a8853d23b614ea938c99d0d3a266a929c681036e411291eccbd12f134de3da80438086138c929854f0f721d8429e82f5011e34dc18792c50ee24b24939506b93b6254c5f88eb591b220f4670893a9a6f010c929854f0ec20bd4271853d0f7241ac69b831305ca1d643b89071225224dc4b482891d6941ae02184e324a6153c29e808f21ba1d843dc8ecd258e1dc4939875900aa0aac0c986830d02107437f909724793ad64d2893712d223fc8358eb4a4a74af402184e324a61d7c3e1876d24e24b266038758a58f0bd4962c95312fe4b0e645893b20c64b065b18ce0a4a74af402192530ebe1f0c3b69270a4a74af417a804309c643742a8853d0a76023c20083fd0f861db478192c10eb20a141728055001a064c34086e90da61ecc1be897d12a64724465883d24a54b0659a92b508b5304e33f8c1307814afe4b586ab12094af602192bb96d241a295ac4750cfd4ace4ce89810d5624225c2c6a7123128ee5c28a3aa5371dc45be4df9836637e2947c6a71211170e2de8a7f153a21f45a685c30cda19bc03187c8a4ff06e478d924b8d060f4c7bc524988fa19fa7c0cb8715a22caa0e6c8f3039a23e2453c06905f2229a6c5c963039b180466f404392fa073486e80431b160c3c14c88d325421d8492b85630cae16742cf907b0ee23e04609867e9b17254c86e81cd00861ee44bb896d12de24ec4bf8d1f09920a3c50d88d71a7225e46c58ebf8d4e24126c5c77106323afc2b18a7c8087010c4a942b780d221bc4198aa919e20ada021d249039a010c4bb892112fe028418987610ac64602469c5671b15010e92489530aea423c4bb896d12de24ec490897f1a3e13246458bf111a6236446b85c70b8a2a744228a831cea1f944078825008549263dc81cca39b41ec65f41cd92fa25dc0e69068a3031a944b550f78366296a75fc1b91e362ab452d87570dfe4732712d07b177f43d46e286e4839b07343e14849863630620e6c9530eda43740e68849211e25b43038ebf098e13ac2748e25177e49dc6eb8f670ebe13341ee867d242631ac20b8432977f1a0c34083c30dd22efc3bf85bd119621bc8854e258eda4604465886f1c4a0f0c341867f04a21c3c23a8481247640bc93f4e259c4a35c48854ebf9d7e49248454ebfa11e460446588cd10de228c87b892105124ad447c866b253521263b6830f1832205e9508b7c839b1db486e896d10921d8417a92b3251e37bc0e6831d01ba03844908817098e40244428cf1177f2efc899481792424acc75f876d0eb249245ec908f06ea492c95d80f1176e041409b82ab143a00dc0c987350d02205c3d952bb8b3e16942d384552266105c465842d10de0f0c95c524ba492492c34086830dd214941e1877f0202051446585a710de4ae65ac896e9d7f2f644bc896f12e619ac3768ebea5671db458c84c309423a4a947c433086a10e42558e93a0c21eca424d0dd12da15a43af81cd10921d5c27584e91d260032424c76d176a21249248fef0eb121263b68bb50b424a3c92b829f176e008c01081370e1e21242cd528f8b3e169475b84730be63c543878141059e0a7c424d05f0cfd16863b6924d0f660594846859f0b4a3adc239870f0cfd07363b6908f039a131c27584e901764acc2d0837d11d21ecc0bb8735006e003442486810a4a1b4c080859d027a05ba424cbd9033a06b449089730b7a10fc94789048b43423c0e684c725663754275884917b20dd43b6832b065a083407892b90f6605dc39a803717b22124847832d01e202ec0b78185027a1684369867f078625cc4b785bd1ae22b4489952b98eda1ebc3738bf70b1e149495bc14502be060a959cbd92302232c468d01d0fed0736847876d11a20df43d981cd256623a495b817722994ade8c088cb119a21bc451892121ee4ad6595896ea5674934080810b249214940068759255f064c34041cd8eda0df43d9859f0b4a11cc2f984a7027a073439a8759006e05bc02a80ba91a321245ec908f065a03c4957484990922344958d00922654abe2cf85a72266232c437892112de4a5659588e897a30c7460c41cd8b3e1694239845b252a2f42021c83d051e2fcc3fb832b008608dc0e682e0a55b0fb4258842ca5570be447452a98d5e) (ReplayFast.packedGroup 6 0x191a669c3971d3d2e6e66982a9021e2e6a74fc10d1f1638360188631246e355e22b919a99a71dd439a822522aa331622b86e697ff3adc94049af85420bb474f82f28e9b1e843ce837d0e2a328a3a5c457044e0032345c95312421eec4bb80430bea33145ff866b22562364574868b061e375c3a5896b22ce38344d7474b861e375c3a58995173a2602345cbff008633144b6896f0c3625f48cb85f52256235c4228a9d11b22ba441e874d1aae19bc336893b0d1602643e487d11be217142e3801e8d171d2c293868b05c12ffe66280430bea44ac46c8ae919a60c3c6eb8bff12d6459c4b74cd3808617d4662896d12de13246694e0da536234c9184dd78ac61d82662c0430c3625fa63ec28f19892f7e2de8a7f153a38346b845c38392132417e80970b8620ec16e4bcb87a63fba21cc43912f528ee0dc8df90416081c13281ea91a3072417e809718f910e64bb8953147619ac331874d0e96010c2fa8439179624843e18975102e279c1e588d111b12f2e49087b5008618c431785f512de1d343a5896d179625cc4be893b0b7a1f744b5884911d221d42e1887697971db4187829916fa2f8c274902b219528ee4bb8953087225b45e5896f1476010c31d8bdf12422a9c04784c90bea148457488d9225625fa5e5cebf0872010c4b68a3b230249446eb897e94771ed402186310c5e17d45e58a3b126a00dc1cc8f99170928ee02185f5179625bc02186310c5e17d44908973061e13242de803707322a9c047852110ee29fc54e8a3b10f92f2e4be90f9179625ba5bacb7516c92f2e2648bcb051e25148b987dd12792f2e8098bcaa1f324844b788491276132459d88e8a013384c4ec4cd39912236487c87f68fd340243be443992f607fe0ff84390fd2254c3dd8cd29ddf276437d89e699a725dc2fa861b12da1d2c30c86630cd6334c4bf912b12ea23645748eef1366459c4c84eefa256235c54e82ad23921ba433f907b1e4626bc5ce898c99a717d430d82ad06ea1d344bf912b0142236446b8833153a19543278cd312fa0ab41ac91c90dd219fc34083dd07a606740db81ad056a009c006805f020a0512669c66312e91fa64a981ff0872186c2fa896d12de1324669443983fe1fa44bb8953087225ba674c6fb042e37145fb4439a4060ab4002874b0cd6198c2fa87c30ece10e49288ce912c63bbc4f34ce999d2276221cc2ad12fe25d45ce896b087225e2901c7b512da17d44a9896f12fa198c4b9874b055a16f48998123119621bc5748cbb0a393e067c088e88fd31fa44bb501fa40623fa3f4c95312da1fa480f4cd399a625fa928c5690022329c31f816b02c2308a669ccd32255407e4bf871f203d1fa63f492458f6a25f2921c00900160aaa5d6c47b09851fa64a9896d12de132432689728b7f01ac2df84f48fcf132c3f447298e521f9a3c7c78f175937c66ac8df098af1dc462b4f9f816a3e7a199c6fb06651cae003872a914f0a1c453523189c64a82908c00724212abe9358aaea18f17548634fc182da3f028dac775236948a63ba91b2a4271ce46bc4f058eda3c12867c457219d3dbe3a48f6e9dcf0a9477342158e9e085284fc76f213d2eb67a18baca12b008484a4c5798ae009a8dfc4dd2461439e8a590e6a3171dd48c54f398ee646fa199c77306653c8e3b88f228e573ce408a43f787ee1caa908c2a525252abe3b38aae9e831da47a051a18536468282ac03120a9431e863900e967f089c59f4fc180623f021e2c29b0789000e1568002a3531874922458b8b1646a28eac77123a928568248a14985f1dcc617519b8eea466a8b5c02522d544e62869138a10b05b4842511f89d2447a81dc2a7207548260058fec9ed71dcc7b54ee98ee23ba28f7c00b1df53b0e2d48ec29e0b18ac7824a8f87262a3a73ec2891cf9301e3ab8c06a3db156c90451858ee2490a8aac7352451450e3b99210a1a31d9486851158d1249f2859c77321653b663ba8ed8a1bf1db48c24a438ed2290a827c76d209d436614490d88a8b151486f5089a11238ba71fc29d1c7d3dbe1298f6ea083132c7ed50018eea400278ec4811e393c2e3b28f0aa02f0784692500f8baa47ba713c7751c4d30363b98c0c9f171dcc8aa4eeb855a4142731c4a92081389614e8f8a9bcb00d47754dd98ed2398a6e4c33b222934de29a8dd8970f0edc6e4474984a63792326c2890b7a1d245c342e589922ca4322864d0c0605d210bc6fb0d0107fe021897a839b00f410b4043808607340ff881721b908fe954897483ff010c0e687bb047e1d9c0ff896321b907fe27187bb0ece154429e853b0ec23c0c1fe8eab05ca0ddc68b8f6701a20c7c0f981ff0b3e28b43ca879123da003402a8e9485cb1bec3408e9500aa0b940c982aa847f25dc11f918099d32c2c34e899b201e33a44c449638df61c2e33f8e250d0108fe38588490e16258c69b823f12a6465c6eb9033133a26b480b894911b21324574910c847f010c0e68d370ece0c3c14c92a1047e4944549859b253e113c25c82ce9baf25b44b7871f17e2236457488e9259624ea385c9631a6e010c0e69143242e10e63b386fb0cfe0f7490989531a3e1bec3b3867f0d020f4c1e1925317c649dc6cb87591bae3d9c189875f112a10cc38584ab0871494e4b68bf111b225bc4378ae925462aa4474521797a241128a1c96312ee25d44a9871f0cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x39ea94ece2f1c6e452494e859ca51706ec8c75145a12e3daa810c8c514f2347c3cf4f378d06094433f4b43821a1dd45a1914a9d3f0aa45d44e219c1a04349148f8b0019383601880331aad2d0e330846f23a12a9608680310eea0a841c889af06a20fbc914834b0152425c8da9145001a1d2c0ca91d11c9a008c1bd45a19686138c0e5862b0eda010c2d08551204210041fe87b5154a00dc1ca922925d52a960198a39072e3a7c92645a1a4a62d0c0e5862b00861db427187b51d224bec9458eb70b4238847068aa51e6d38365a181cb0c56010c3da876d25163adc7064aa589c62ea40bb8341154938863da8b9b1c1b4bcc97a45a19686072c315804325f6138c3b68e910f6a4afc96180150b42383401a81eb25ad383601b8395180a380c1348e208b431db474880331c1a168297dc4e30eda2eca576caed125d300e3b88c02a5f3008c0108712a5ef09cc37352f589c61dd47488759053606f434052f389021c3a793cf2706914bc6240867ea3e702b418a91f319f54bbe5b18c8c8d431a844bb51fba3f60d3a976c53d0a76029c1fe92eb9d22003296fc0b5006d302e00680b718154b46271907f0b494b3e271853b0a7a4b4420092dea587138c29d853d1c864b3a297c433086211dc26141cb92ee072c75f448b86361d820e5d0dd091614bc5a190690aa229f495f897f008617d45b482f503961f0a40fcce112a5072e64688d90cee07b497589db12da25dc4198bd911d2254c49d897912424b0c9338c8b18ce345473d809103961f241aa881f034d4bae10b819d17b24ba63c788d8a5cf29e464652e5863228ea971c6af12e93a7618a87f88a5f3a745a1848b008618b431492e50a5e41149718a66a5cb3a742458a9920893a765a18e9d0aa23d8274ec3131686122c021862d0c523d842aa852f002a3a72971cac5154d3a7601b81d51d3a0bc2245c48b0f854b86115834ca5bf07cc762c5a51d8a167a96ec59b095e1764262448b89164372752c2a1071e3a92969cca512e94afe18e87f8a15f1e5c2418f429e33176c5168b13154637b60db8686948f0a1c471408d827e02323d1c28712411e3e419926689172d0c2718f5b05520a9c72590af09161dd46f6878f0aaa15440448a470c5a060c6fa917f25a617d496f85a7145a1634521837d0f464afc4f047a38f46237495f8893138e2d944c54a478aa2138c94585d919fa417c1f185a5076a41fa3c7cded1686138c72590af17722d0c2458ded215e138c7ad82a705524b743148a470bb62a8c0068c090f1d291e2718f5b05520a9c00690af0eea4b7c55181070b462cd467e478f9bda005c5a184e31eb60aa41538775215e392c96e917f0bea0a1424585a70bb2176c516878f0b1a022c2ff8219069a1d84073837d05ea023c97089cf148e251478c8c66a5c34b843d1897ea5c3236446e883d11260b6c5b2893ca5bf1dd496d52dd89c6003429d92d5876a33f26f6cb4309c63d6c1548e4b215e1dd496a85550aa202246fa92d9251618b40c192db15460db46f652db8cfe1e5c1eb8f42a5b3176c5168aa311754b5e3af8f9ca5ab138c7ad82a9054e392c3ba8761001a0c7404492d10c5a060c05b853f076a19fc969caa30f261e446f652d189c614ec29e83bb259f07cc2d252cd849e0712965c4e30a76390c2cd448b9036122a95dc26904114aa6129837a960702b458152a388fe0faa245cb4312fa1dd42718f5b091637d28f9cac505dd122e22b91f3143e1e4424551f3a19e47cc5c752a19eba42ca947c3d70cfd20fe41f87808fb71f6c5945287a50e242a8f4d28f13392e165c289de888b47a4222529d820e1492222d049088947a637e91e8a52706e480c52878d4e26b293ecebf12ed2d0e5a190dca4a7494c357926b8d3a262a929d28713a11e8e4ed87a296bf13245af4f379c1a00da669cb9b19a600da62bc36918ae450c0064c57945a37643808c56808b01144eb4f238c6248da5a1c75b08722d0c7918f37215e0a6c3ba875909d6494682481b32405474e01191d2a4071a04341847f231e474e010870e9e6f42bc79b51b9853606cc9004a3785361dd451b810f19224684163805ca2e737ec3ba8027020e468284ed2bf12ed3c8e5a1875b087242bc3e14b818636432a222c7750dfa113c87a8f231702427422285a5021e452288ac3191e35432e14d8dfb1bfa0b3c0dd807d004d42be14d877506d21ed481590cb21f21e442ed8a2d237244dc275810f1c4e213c10c90af0d0d43e61b487751bb22a8c3828707020e3b6442783c504420e940b68033179d432e815836905361dd41878df9059a46e45518107078940ae3ba86fb23721a025a1cb4312dd3d762c9834c96872d0c4bb4eef875236c6145885696871d6c21c90dd168636c47778f370e2e25e2777cd1f12fd36c63da87150cee1dd438b871f222a3bbc6d886df20f619fa5a1c96d0eb610e47ae88cb11b225cc815897d0b7a2d0c4bf912f1e6f1dd486590390e66461422a8a530dce412479b50cb973605dc74f8036a05725cc3da8b4312fd36c637d87b50eea085c33f83d307ba36c47a191d2a0270fbc1154f5d92da43743ad843910de2ba475f86a5124225ac5e88973099219dc4748b2b155216f44be87b512fe180469888750752404c49d828b05420c4c7ae8cdf175225e2809cb2b1552024c2dd88569fdf041c1a8417382e6) (ReplayFast.packedGroup 6 0x103c5a18a5a946f010c3ba8a37006600d474f8ed91d4a100c58284a11e7238647868e3707ba47447a18c289e734b640e9904c9d4b00d44538e191d493b6625384a30d2138663ba85d9145a3d0c8ca8bb31c313a963ba8e370b3613a493b8ed09d3f1a4c25586969c874c2c79f867e946f28dc74f8ea52056390a752cb85145a3cdc8ca83d31bea3d6a5c2c77515b2041c551867f170a1e5a721c7750df6085c7218795112a3d743724e9f8eea4b647218ad9021a041c01b8aa31fde19fc74890829c871bec703cacd1b1719fc5c2c3dd1e8528de0218775114e362c5c2902b146d362e02187750bb228b48ca8bb31e6e0f8c82b91ee970b1dd471b8ad9020e2a8c340867f25b6415c5a1d2770d2d2b662ce8bcf08e24ad251bc6fb042e473433f48a78eea482496c8e37001a46d438392da8087010c3dc85a08e9716941a087588cb70c747034445839e00da0ffcdbb05d9073e1898ea4811b00942e68f6a808716840468617008643743ba84e30c2e3b342a78e91039e4bb41fe91db259e3a7c00641cf89c61dd474886171d9a153c9658e43212e1694087800d076a3cda046c5a10eb602340ff40ed8eea2b62046d0dd011a073c32d80ed20d216843dd8b4323a611146fd870f2516091c71344458b4241a404681cf0cb603b45a185cd08ea387445340ed8b421eec22280ed0e9637ec38980212286463a3a5c7750b9a113c8a58ba5074a09b43734445888a03b437f90971db2089436d914b074903b63ba9031214e03b48f383a5212e13ac3a5914a8cb743740e7808d20d2196c51b4b438d0219fc0d981bb07ba45ca552c9790d9719ac3654a3785361dd42d088491bae229c00384eb021e0fbc51b48a78b421eec14d877524a21d6232dc44523c5073e04685a120d2158c54c40ed8eea40c485383a5212e18747b5408da1ba2e1432d837d0b4241a42b187bb011a25f44bf80ed20be418c2d388d716862a741d2803504da42d43bf83531c4e4c84005903d082e40840d88107004e12fc1ee842c81db0df43ba81cf04ea09b481886e70dd2149422b810701da40820e7c44506fa0e94019861d021a1d0c55286e90dfe425c79c80ed86a6362a046c5a10f7641a45c2865b06fa158c076897d114e25fc82f85a716860e9405e826d1fde073c154810f1c4e023402e4b438c3a057c5a1505fa27a418a453c5a10cb60df45c287bb20d203b44be8775114e09d413690310dce1ba437f852508ae425c0838fef0b3e17d48108353183a4bd2810c77523f6389c8544fef806200d482481ad229d229e22285a10cb60df45c287bb20d203b44be83a5006618740868743154a1ba437f90971e720d4c4538d8ba0421dfa552c61d214e425c98340ed8ac6004418e80ed074a00d45524b85a1ba16848348d8b0f76158c7b0865b071e0e441be8fef170a25fc009906311ae2a7482f877d0b4e00dc30c84bd0866198425191dd0b39417e46c886f1dba00dc25e843507861bb48ab899e9fdf0a843ba8e3917c63fbc37f9097006e186422a929c9fdf1a048a488952145196e32d90dc954b158c008831d1c12197c707465b8b4241a42b187bb20be4c4c009865b006a382432c86531c6e3fba32dd31320be16843dd9069261e2a940f4865b006e18649149316954b1eec3ba8aa5223e46cc30c8036a23f1eec55287750ac62ecc05c89af223e47742c88597097a1982552c61d15494c3e2d087bb261d4c4e82f85a120d21dd42b18f61262600c405e81cf09d60aa4087805d011a47ea0e7c031006a4c8c00681cf035a40ea991c3d31e6e425c8da85f512fe4c7e895931d91b24c6e574931992da35064b78d4112754c4e83485a10ac63d8482f87bb0eea4c3c32d80370c3248a48e89313035a474c903868318520f748ac8026a6272f6c8e85207a3a64aa28e8d31f1429196e3dd87750ac618740869229017605bc32d865f23a2452c1ee920708594c3e3ba918b006e186498c518b8c3a388282fc5a10f7641a43ba85632626462c98d803520be3fbc00482a9021e47ec1f7835106f6008c84b845b261d3fbe3ba9321054e08841a483511fde041c9548680a0bf00d43ba822520be09cc98e932115b30aa456c531da63a3032990ccfd263f0f4c006505f844a2fe4154905ea63b0a9c7f7903aa0bf089465186e720be33f298dc60703d21dd42b187bb231600dc30c9229262e4c6622a929d0ba24bac84b53178eea4c6498d930b07a60f7433e931700194c2e3418cfd112a4c2a98dc67f0d020f4c44a8df506914c6698c86830cfe474c8cf531987a60f746fa800d1fde1a0498bd1590e1d3fbe3ba88951fde467a98ac71f18cd462e30e810d1c4205ec5a19097232a462c79b53138c0e1dd42d0856300220c743dd93110062383c32a9229017e4092988cf9d03d606b461492978496082a584cb09252d4c3e3ba8221067a4c3682485a2a52f4a5c4c4530b854e0d22984c29b0eea2dfc1a48107021e399489b5297a52e274260ecc1d0f41463e128918ea60f04343ba8e37229647443a586e0a60b09440e15303a12e46d2980c09711d14bfe01880350eea09bc701835106920814083919e914f26944da8951114e24da97ec00b19f94bd64d289b512a224dc3fe88fe8d1738dc1108219236a00320ffc1ff0d154bae10f85250dc9229e45388fea5af19443b04a279e6e289c33f4e7b850e)) (q (ReplayFast.packedGroup 6 0x1a4c46d8348961f2c3c021865b09c61e3c005808d2146103c2b18761000e1eec3ba8d1d193637ec1b382c51bde173425f915d21ce2cd421a4c9b86a60a9c64d92cd22ba00c43a08a4306fa25f48a88e219a3625fa64dc2a703a61a4c3a082691936236c0fe92fe9a3b196c2b1800b000e1eec79c92070d0219fc0d8919f083a425c09d8660961f1e3c32d808d00861dd40058ec5021a00dc11082a722ee1eec50a834900161dd4639845b0b3616942e8810d161d2cfe7e28ecc949f25d452789788f1f023432d87bb0eea010c82490a322ee21fc7e2800d1ab60ed41dd83ff0ba2425c8cd85a5011600c450a8d1d1e6e196c3dd8709206a010c3498269212e08642d38775209245dc59f834904aa0a14150819d03823ff46e4801504120bd44be877d0f1e232a6e4c31d25052cfe0188775167d080e13492ff04060c7400a4d1d843200c48bb826503ae33f438481c104aa2cfe6e4875893b334744ec408d8086196c3dd808d1c42089c15387751c9e2854086834f06a62cfc38a90a706fa25f48a8c97512fe1e7c46b8a9d1801429e02187bb1c4228540af84e30016001c75291a90ac637fc340867f0b1e063c330841d0d2d2cfe11382a70eea1eec7108a15021a0d3c0af84e30016294c3488693167e163c207818f0d06158c7f7c41d0cc138867108fee9c9f023411382a70cb61eec3ba8043228a0084853837d142a04342cf8e4f069d429e71090a704a245728a1c00d08ae22b2046c65b0f76010c824808d228a450c3ba8a152452429c00686ff08ae00dc39888aca287196c3dd90490eea4514010821f1c1a462c006908506fa450c727c5a706a628a438a897d1c9e25fa43fc775021e21fc71b514b98ea2f3c639c02318e530d675b85f30456050c713471988aa1cbc529465b8cb630d40218719006a00cc1d290fd83be3a7a858d0b10b39434625384a3169542c615387750bb228b47a18f0984360d3a61ac71900863b6432d87192092010c78487750b36169475b8107021e009c0068c3507ae10241e04f09a0921dd45c78f5b2162003243fd22f10fd1c6638c87c2942b3cfc5628a590d251c6632d8043142a1dd415387591e12236c3498ac5021a1c6246dc2750e811c66021865b142a0a9c3ba87591e120df40ca834f1e86176456c859d086e25fc4ba8f8f12f2199438c88daa153199446dc6c911b61e7a784c2a70eea3c2486882270f2e0d3c0838a1e942b28545c7c4eb05523d6a50ac775001a13a47ad8d5b0682176c2d28b8f142941d605d8f6b830a05ba6adc7750b36167c0868d5b1e7d386663a834c93a73dac4e94c35808641240068ea9142710245094a3793ae1ac448c4a158776428a32dc775008628dc32d84e3142a30d49148bff1d5241d46328e18a0eb010c32d84e3186a48a451b87751d5228545ff90a71c333a4475b800d1f8a0f0423985f31ba646241154c358086196c50a84e3146e30d4206853b0aa243f261ac5d920423a5443f82a71f8a428a50ac77509c638dc50a859e961f467c8ae4a158eb22ecc1538fc520fd196e32d8035006628dc3ba8043186a100c58284a1215238649148a15001628145878f0c942b41247548a149c3342a42d380430cb600d40198c35160a1cbc74f8403146e1dd45168e19232a28143ac8285055228541e1897912ea199483a50a98cb6010c61a8403146e1dd471b911f001a28149694f8f92ea1bac4bc4c358cb628dc3ba80431f1e169c85490fd206a412c8b8877d186a233446288a314f2452c2048df50eb2131c2c88351041a45a48f88bbd158e267a8a5ca3721fa010c914803500661dd48a584e9234a3aa41e0514ba29e003287ec043006a00cc3ba85d9145a0fac8ca8759054e0aa46fa924f0812469496e50a998ca40845ff4f8f8cb628dc3ba80431c6e42a488f800d07ce43f4384915722a23e3c25184831bf6452a8abca370086196c85487090eea447c1f38e37001a37d48a88f8f0946120c2ce8107004e086c1a4919f22b2074c58651518086453e5028b0ca23f00d401984e9234a166a87ec0430cb638dc51b8775001a0f9c87e8f8f0946447c857514b9c7e4c228a4c6af124544f64968287128d447e74f8793185143f60218e370cb6003451b83e70eea3a7c76c8691185212843c990aea15338dc3978e2f244d429e7108847006d196e32d87c2a1471a5c34882730e81417e0eb86969fdf328c345c731006d196e32d877500861a2c516919517661d646fa8fef1ebb0ffc8f7468b8cb628dc3ba80431c6e29147ae875709d2003452187410d1643f41a4836b1c0a0712521c7750d2607740ca9161006d196e7f780430eea196c51691950eb240846fa83ff14861a5c0eb919aa04317647a18a2d0bb61dd450f821f2541196e0218c771fde1dd471b8a451eba1d5c274800d03a61a4c3a080310d1609a48a883490cb60d4c3fec96d12de25cc4bf8921127623a430087fca00f1d8421382089ebb1dd43ac859b15263d746fa4a458eea29143ab90070e02113c3cb91630b3929163ba875923be2914381879698ef0c4c63b4fef946e08fa521ca2d0776164c3488a430e813dae357898c971f287c5c74f5d8776043479fc6971c061a42724c40f140a003251bc775008628dc2718e491d221d64154800d1f8a1a5c34892d123de075c25384570e8128de51b87c29e73480c0d9800c9d4b) (q (ReplayFast.packedGroup 6 0x1ed47ce81d30a12003463f8ba30bae356a284c4dd00120aa40879237017a38dc284805c98ff1db4793839715f3043483a4231a2e213743b68b7104621cb45f18bb3001a115c44b8f2d0f6a22c490c42318eda13745b88af906260c3c1188be3214e0032118caf922e213741188c7f0c5e415c79087391ae531fe3b6918f0eb20b8c34b4231861e0c4c18a8c7f0ebe1db426e917116e20704807850f0a263f442e98d6f054a012c118862f0c6200dc1cc90c28463002426e876d1d8a00d411882810e1241ca63fc30f062a0e4c150875f09ba403c2878fd10b1648a257cc76d09ba2dc407b801515f22df45f1800d07b233f463f91b295f31db426e917116e22be465a87610a0e35f482791e3a0ae3cfa57cc76d09ba45c407b8bb3002a2be431786310f5a47866bc803695f31db426e917116e23d5c3da870923b60a0457c8375181e414e1189052a34b469475c51db83b23e728d2d1a521a200328e8c8ab120947366dd82f2a3770e643d951b3981e06dc105824d0d0d303e26e8c0e98ff18bc31887b1006e075417882eb054a31fa8c7c3b52179462e3b6862f0e6648128c2c181027204f428851798202042c29292af055545ce01b8e032575122e2b0848aa2e3437483484dd22c71574779516192f21c5c4bb51578aba29f28a8c9531cfa24828a5ccb50dcd42a64658784a14f0f6467e4ffd8e6237827c9c7710e5e48fa79cc40f1e7d3c8e52d8cfd037a00941f14e8b83b20c4c74d8bf48f1f3a7c20184bd0f1d326676c83bb1e7d30d67c988a4971f25e44ba8d1b21512dee374867f206917fe39886e681db010c3ba820301da00cc3188397021a21743dc87b5236617fc00582a70eb20d2c1a884e3229606541b38e4d20ea212474545ff821a0e5c318803100661dd47918c9b09d20a6c2cf914b1d6e4b82076c2030eea010c5c780ed05420e4c64c85ff0012043c61a834b0c5e00dc3da8f8917360c3c5bd4c9983be3e1c34945ff81da080c0218f390c5e484c01b4335801600dc2078739193103b610183350c5e010c52185ff006e0e540764e198632401a521c2a7006e40e439c8a429a1f075c67e45ff84061ed45c78203066a18ac8a880bf0c5e1dd402180370e720e54824800d0d220eec3498d1d22ee075c00b8d0f0bfe3ff2687c7751c32168a2ffc107185a429c2ff8d0ea2a3080c19a862f008600dc60dc7391836003219acb8f04061dd40218c75186a0cd2873d1ff030130d60218775040631d400384eb021e38dc01b85a508aa111c3da8c3498eb0e54770433580863ce41018775006e1cdc74f8ed90f662c140c783351da21d2a19acf39006e010c1018737160a1dd43d98e9f031e1ed476c82a718ea1d6426383350b3a169c4be896d12ea2ef44b54335820e0cd489b4c759e7200dc02182030e6e1a4420680bf1d3e074c5828017032a1ed476c82a7171e3ff463a8107185a429c0c08d0e98eb1dd42ce8c75069d429e0838c2d0302039a7fec56d17713ce6101877500863c9e0068ba3142a3b8401b4ba38e6e10243484b8f8f72080a163c2c70ec12dee6398c7523752c3e018800d0552326a563cb7b0f392ade23e83ea93a71df44be40ed9a3a03b2101c08d0eea010c5878203054e1d642cb8ffd006205b47c587411485080e1018b8f1e4e080c5c78b0f011a3ce4086816d001a274c3ba9021156d274e3ba8203176602345878f390c5a18740218b8f001a00c42fa874121461a4c1f683ff0776078c6be92d90b4e17647a18841041a274c4da8d2b139e2e8c4c949d3a2d225d446b889f158e274a79cc043171e02343dd8dc884072c3c04687750086080c3ab85971e723ff4018816d06a23e2c0ca90138e821a4a7fec037044228541a84f39a092080a793c4e90019080e3ba8e9104061f0a6e4c63f1f8a3cfa64dd01306a1080e021877522ee2c3c046861d1e7e28548bc8dc91a3a080c076800d0eb20ed41428cfd0d06067464d4e4f8ace39ba64dc5f50ca21d8473782f5193537263ba8731044a1b9c0768d748407010c587808d0c3a285479f877522ee00dc68e80ed001a0ed41ff83bb04ca080c0e08709206a02342fa87751b9225f43be90470b4e0d4c2d18255020e009c329848284cb09a413286929b93231453c916920953476135826f0d25080e0468709008618745878037142a3cfc3ba917703ae1a4c134826f01da00341da83ff0776080c142864f0b46041c19d85f50ca2194c3b091e105ea0c740138255033a326e4bf92e922d1080e13787751e4e080a587c08d00861c6625484ad0d21196e49689ab128e22d447a4591936a24dc4a888b511fd03868ca9096811b326c58782a70016001c021865b011a1c6401a80330f761dd474f81d303be063c0ca83a506a230a42c880e11e72481c34040e1961a158c20184bd0ec20fa433080e10025326e3ba8e91161d2cfe2068ecc966325f43be88c514f21e7c4bf4b0f8cb61eec0218775011a41248bb803500663a7c76c859b0b4a173484b810f185a003459f840907821a442508b0f1766078a587c3c30b4e071c0ec80bf0eb23724142897d0f1e00541f581b70d021ba4126877d0416232c17a886f107a4ae459889948f1f158c21981fb0ec11c663ba871908aa1cbc8c29049212e166a046c78f054e02343ba8043161e326c8ae8031021a1d041a781950d25326e153818f0322) (ReplayFast.packedGroup 6 0x167c75781650b15151611885448d3318ac3b68035081a14247d991a48ba7174c2ea8061042a08c43e345d38d32174c10a862b09ba1db42cd859f196a48946f48163151a14f4205800d0a96499401284dd0eb20a7460746998ba60854118862b09ba1db463f8699174642f492f82e28d3313743158c7f046201843b680370f8e175475745d3842a08c4315806109ba151439b887f0d321db42cf8d5b021a290a2a2c62b0eda31d403084dd14721f1c01b85d50ba508c631584dd0eda42fc41b854502c610342058a571aae40e4602421589ba1db452782150b96186c41b8a1d1c5e21740b2840f158a1b0a10aca1322e2293c10a823110ba422439684dd143a1e1a509ca4f042a13743b68a1310ba422485e885d0eda45c48144a138c5e18c419a8a4f0e5a22a410a84dd0eda3cfc2078a130012115c8a185a300463212509c40f076a284c8074a4f89ba1db47318a4f1c92172c3db90a70b35392672482e2a14f3b6459a867f23a6289a724ca4f1cc6085403084dd0eda17542cd90a71db22cd2527ce63042a018426e876d216e172c41b87b70b3610dc65a90291dc21ecc38a8737149e489491a88b902162c342e58e490776112c34b84c103b219842ad919b92f6463e7af875ca3171adc4c450b7a16e45c62ea82e2a1bf1ecc2848a1498ff00cc63f50c38f66430c1cc81d9006e128c34a50c39be60e7285bc2151cc6018426e876d0b3632d48d687c70eda13742cd8cb50b3e28c492f92c7009a00cc012845b00160eec3ac82ab13fe2c32854c00b0326499423a8684a14f13742cf91ad244a04049314eaf89ba166c01a8031166a4892527c89f149e279465e89d69cc708c45868f211be71ce46f042318c5e18c419a823107b241ca509c4dd1cc60ed41dd90c514611e1650980368d3317543e3421589ba1db410a8dcb0d321e126e5c3d921591e163b68c75217a32d45d1919a8d330854317863123c5174e3b68ed90b35085610a86990eda31d426e85cb0ba620da359c4dd1d2219fc79b87591e3a46d46f946998eda085463a84dd05c6175454985d38b3604342c5ced9006d0fc64c786af13a90b8e03087c6842b18bc3188a43042a08c630d86310c5e018479b86831e7e46fc0de8f2114ae378210ac62f0c6201843d680370d26075c0e0c97b12ea1acc4824061a2e20704030862b172501860e0855d22e21ed426e8ef315720bd43b6823100c21cb461586910d260ffc20182e3032e003402788bd00aa144c2888421115221741be8ac502be039c4be8eaf12a625bc49d88e92392025c34c88ca80c308c48b881c115721db46e580610e6e142479982e70f6501866e581c122e213742ae8ef30f6a40d411887b915720bd43b685d307a244e476285110b4e3cb4030810b006e3b8410a915725a50856384837512fa42dc854819d1066488c4a940618aba137455c8ef3206a174c89c85110b4e0f4476280f11aae2cd417a858b1d721d645b8819702b60a1414e869707da1084073895312e625bc4be893b12ea25e447489210f0a423c8a890a90cca01844628ebd15d2210c1f882149b9707048b884dd0aba3bcc3da903504621ee455c876d0c5e18c43d685d307a2372c0068759213f065c3494dcb8aba137455c8ef3206a174c89c91851b963d8c9694dcb957200dc3ac8f3f0d2622f402a842103ae372c18f45d385ea157426e850f0a26174c02f84c3086a37bc67cd15112f908c60e0855d22e21ee426e876d1d2233e41188c75213e00cc39b8b04a13f137443f858b8b163c9e1e8800c8b17137428785d3001a130c1ff842c846333e43b684dd22e23a440e0855d0c5e18c43d8803718360aa4087858b1fee143a0e0d17109ba1db40e0862b14ba3d94206840b0462355c42e8eb3874228526bac905251224826abcf0308b63b140118eb2846345c43158f650816103426e876d1d2233e443f800c838345c411881c10e5a33e46ba862f1aae415c3484d758e5a1db442e850921121e1a6abc1c119f245c426e8c2b0e5a1db4317863111520cd428a90c5009e35d267cc4dd18561db47488b9b0552462c0068f211aad0706118917109ba1db40e0823f0eb233e479383d920e6142476290571e72016434b80311c9239a2839c62f0c623ce2793c4dd1e6e1a0c79682bb0326145470dc04f055533e63b684dd0eb23a443da9177055200341ec8f370cfe33f47968e710a2a474c0424c918536421c1b28243069d07068b884dd0eda0704648876107b21d642838ff700b200340cb8e9f20ae1a5a648c1c122e213743b68cb50ec2141c6be859b0c5e478a0e0c4dd0eda070411f8f370cfe3cb43da85150e1e11d48624c7f8eda1ecc0b28ec51bba16923c3c40f0d21142639b8e9284ab386c4b541c1a2e213743b68e9103821d843ac91771e6e15841548cfd1e5a303c3d6869321be18c40eb8036838303dc28491710c5e18c463f876d09ba1ee48bb8231192218c431784dd0eda0704154810f006e01748fd839500f20fbc67c41c18eda13748b88e91038218c42fa8f21001a1ed464c8d1d04ca09546c0851484ab1c2481a85a71e5a09541a9897d0f0e233c4498d73a17225ca63fc7ad1bc200da284c23101ee00543b08c7f0eda13743dc91770eda13748b88e910462303c3da85090f6a1c2401081c1213e1db463a87b30e6e2be401b4c7fa2e21db463a87b909ba)))) (q (q (ReplayFast.packedGroup 6 0x15ac038897a8ad701843b6917709d243dc82440719ac622dc41c807086431adc35c890680e30c8400b856b12de24ec49088b5165e23a40478f831c1e4094038818095f308c41cb862f1e4208c41cb83f10c5e2c12318c757054e18c4006487f83a63a7a318c0610eda447c55b878484630cd43b687b30e6e18c443f8231170a4654516423190fe18c427584e90eae1db419a87b30c5e3c840868b0f21520d441a5827f032206541b68af904620702375c6cd0dd625d243fc76d066a1ecc39b863109d2103c3ab862f006e04345878351032a1a5a318c76d066a1ecc39b887f1d563ccc74891770c6200341e98e429e673aac3b683350f661cdc030862f1e4204342d28ec520da15bc8f7425b84b60f32790c737006d3aae3b683350f661cdc31783f11d2200dc0868b0f0b3e16945cd83b70f221e54342824306990fc679083f0942f266450b89c48c5f01843178043066a1db40768eaa9e4b25f449d828f254d3aae01887391dc20e6486f456f86ee3aac33c856f08593c86356918a92ab2554357895e973728b48da484b802228ea301c603109518be31789770d4625ea33cceab1fc518c696c8b848c5f0cd4315c76d1dc21ce42cbc2710d250cd67908597066a18ac03080430e6a35e2315c62b12de3ccc03085f50c5e18c42cb8b9b066a010c7928953099225cc49d85bd051e3cfc1f680f510ee19e45ef89749e67491419a4f2580c225b26f9c5bd117222dc45f87d914fe21344498125169a03d468986450c8e12240a580c3172d31768fc8952983726844cf899b18ba268a2cbc061066a165c0218df325a5165e03080430e7218bc315876d0d22165c34981e103ae07743da8cfd2092415c210841f0eb2306c1ee876100aa0164027831f2222039c09e85f29cc7199459d4d0f8d6225d22cbc06100861ce407686310c5e18ac3b68e630d2241cc82b84e9193219fc79b87b50eb2474c979913488730c3c14c8f88866b18ac030876d066a3c947998439072a165c6874f3393ee3c964bd83350e7218c4317876d0d6e1ae47318df3120d398e34981dd1e7e41241ff8ff0866b25ec4fb833512f51c36047851e866b1ce419a80610c5618c431785f50eda45bc34981e103ae077479f83211ac6412460d88b7109a1c343ac8421083e013c02a80eb263129268b7897a866b41a439c862f0c5618c419a8df314921a4482b8cfc949337cc58645978eae165c52490489ab7213498c4bb7938e26644c3916713512a564c186af1355293e4cc8b4d135128760188035142a2172454d18501cd20de0ec8f328d9341b42d242e3845609ea118c0110409085645c919a82ff0e640ed82a305e5044688488c680c31db4118861b042a20dc2ab8061009a3692030c17f0eda08c430d8837042a36143db84dd0b96287408882e3006e40fc42e8231042a01846c289ee85c70b8c11841118eda00c439a86c9022108c60308231042a0f7c54a817f149e085411883df00c227bc3178631006e1cd410a84dd185622a40278511083e1a42527c061042a08c41ef8a4f152b27bc0bf84dd22e2217450e903f1429293e030821504620f7c0bf83d113de1cb47908b15001915163b68be2846345c4118817f09ba1db4717854523ae3c92088c03117360442118cf7704611b260118021115a1c4c22b90d288d339f44a9423182fe1db423484dd144a431422b82310eb2013c00681930d0508c6364823094870e647eb49f9a1e62a5447146c988d205fc39684dd0eda289461590c5009e115c84f800c88d3293c0bf42c1809e00320bfc21509ba1db416085cb0c36155c41b859b08d22cd401984bd09461984219813102fe035c6d2446985820b8e8d882148583290c1608bb71ab6398c3b68061042a0f7c1ed87c7227213742ea8a930b3642ec23442c185c6398c6ad8bb70eda13742ea859b086e28c410a902913f21ecc5578fcb0e2a0a641608f5f0f2e1ba43ae88b9113e25d44bc86650d91398e030897b042a398c1ef916ea0db128c1dd8ec49cc745c42a2cbb7042a1db42a24e49a49a05943d9454589ba482c2a24d5b9c9208545db8e630eda0f7c83684dd0b3e38dc0838d5aa1531db41cb810d07dd398e8b884dd0eda2edc2cf81070b3638dc10a80611ab6420c59a90db0946398a836cf371e592ede5218bb71eef3ddc796821507be3cda5dbc2151eee0f7c26e876d144a2edc8d1906d144e4312836c4dd176e343e3b69176976f3ddc10a83df0c621eb44fb870d8d061a4c0c786931a1e2c12234d1e517da1c345db84689eef01848b789d51e421ac448b89ef0e7237847904f259eee1d62234d1e509723c92233c46908ce1912813c3ff07813abe5f087969cc7409c4f74e4989ba37a614d8e6c9b9b24c461f89349ab713742878dcd144932163748aac8a8b13742cf8d6f144908560308545131e085483645458d4608542a24c0f861a0bb2527cb9b1e41290e030897a9427005c072406780ce4722359caa3004e1e5c12786808ba70c5c78d458b8d46151635b898a846301844f74215842a08c431585450b9645c22a2c85d09ba1db450e859f02ca2852118c5d3042a18ac26e876d046215142c58f2d0baa429c79b8f030a0e14f22c5c4dd0eb2166c2cf90db215201649128fc5223515163b684dd0eb218ac74882a9001a0f643594231842a08c42a29171180a1db426e862b0b36) (q (ReplayFast.packedGroup 6 0x138c3ac859b0b4a0a0493c421180c201c4021856b005a429c3178573042215146ed87370be60a041cd84c720922fbc88c85a71d6e4bcc172867e842301842b5900b00c201c4021856b066a15cc31782310be60a04263821116f60b961e1896d12fa2eec4bc42118eda0cd40388061008618bc0168573046217cc14084c7028e03b42b5857512da25bc4b9897d12f2254c49d8f250fd20a3c5dd8bdf119623141e1888f10860b9410889208be73e145824573805a0cd403885730b2701840218ba31d3e08c452d854524ed15ce0308071008600b43178037050213a42758ea48503018403880430ad600b485383350eda166c2d28eb725e6040492480268463018407680430eda1422016c06100e2010c19a802d09c6362411f402d80e215ac030804304621ebc14084c7209215cc5a48bef07da023c4b7897d1e1e00b446545738ad601c481a806101da15ca140c2310f5e08fc2b58071206a0a0403080ed00860cd43b68ea91d5a15cc01985930be6355c7698ec48be70ffc7458f0c8b27365c7e783ff1e1915ce2b9896c846301c4030804305020cd411892d28ae725cc4bc895312ea19947924451a12644da140c06100e203b4021862f0502114401b42818ae601c403080430c5e1ebc582806100e203b43178573073a010c14084e909d600dc87e800c8503018403880430c5e1db42b583351d521e1475680ed0ae60e743d7863116960a0401b8d97095e003422385930be605047ee805c85031c2403080ed0eda167c2cd8037001a111c08280270d322df41ba82808d3301840768af900850a0614090528c63018403880ed0ad6010c317876d066a3aa43c28573073a103c25185451d7115ce0388061008618bc19a876d1e421eca2b5c7b500e112d6631899a86ff25bc4bc8a350cca1262053cfb11b6501c64bd87c7066a01c41bf80a725f61db42718b71006618bc25a8b071e3e469a25ac33500e20dfc25a80a725f611443b684e300c2100425184070b363c6484e44518066138c34c40a786fe01c419a80a71e0e418460240a786fe01c419a803309c618c453b853b014e154c58e8e94814f01c419a84e306fe12d4318853b14ee18bc3b68e910ae615ac06980d5014e0034228874b26224272318c4e30eda12ac251874b180915ce20687370d2112d625a89ee8ad701843b68573258512d61bf80710eda07d4206873714ee3f74038833509c60dfc2068a770eda00cc3178509096a2c743ac44b589c6103429d8a770066029c2a986311cd90dfe3e3837f066a18bc03884e3006e1bac25a856b211205a476d8a770a7a28b4208841f1e6e222a2b5c3350c5e01c41bf86eb09c600dc030876d180a15ac4458217102e258c33f8e950e060f4c1ee81931b2e496400691790bb602c47b5488b896a27ba381c0ab111515ae3698d94896b0cd4317807106fe1bac271803700c21db442e872d211205a476d8a770bb21e4420283e3245a08fa1bfc33500e218bc01b84b506fe1f1a25ac4e30eda05a40b286c914ed0dfe3178071006e301439f837f1f863ec453b8bef1dce3f121bfc62f00e2301419a873f0eda12d4271803700c21c0c6ab8ec514ee14f491a810b020210147e28573114e022c1bf856b047d229e14e8e948e0718bc0388c05066a1cfc3b68715096a00dc2058f05151a10dc86d844b0156058c5e7918f145a3cdc92e46eb89c6477c381821f06d6389c5119037181a003225ac62f206e1f1c03884e30c5e0cd43b68037021a16948368a8d016a0cd43178071180a00dc086876d09c6167c3c885a521b63b145cd8795069a090c342820d20da2a3405584370e2a463c45c889f0dd625e2038c07112f50e066ac91cf1be101c603887c6855f06540f1407180e20abc1c086fb18d5124e6e3901a855f25bc03883350c5e0abc4fb835d9fa62172157c07106ba01841c086fb102e085c33f8bd913e206741e1875d117229fc418896d16b2169c5668353055d0e0603883810e5a27ba1c0c35d00e218bc674916e86bb1f1c19a807106ba1ebc8108a4486bb0cd4453807107021154529904906b90e06317803686bb413c8ef8791043e1b8a172c67f214e1a0c79b92f303664132108c86f099216fc4378d331a2a19cc10887c9096a2064172435b8dda0a3c264875d1132231c45c88b70ce219cc1ae835b153a20e44268b910b8a124c1c08b5a98a748c45be4493803e1f943e88493013207c2108c7c90fa21f94409821106aa0cbe07d832e981f1ae44844b8580e64172597c29906163c6a57cc76d0f660e6c43f90c3209d295e0d9904880e301c43e349078372314c88b48b5848608aa038c97b00e227da453c76d0adf0e5c3d9407180e225ea1f8c2990add01c61f88071066a45bc4538d7f0eda27fc56784ab0ad6295a453c3f10a8a01c4317876d16fa13a4006829900c2077c0d9819b212a08b22b7c0a9181d0fc64bd876d066a18bc0388509149200dc2b783f11afd124e3f787c90132124a2b7c56b1afd0fc696c8aad07e22b622b5d2d915b204045518eaf0d650fc60808aa2846331fc5d5904880e30cd4030862f0eda01c47be839305421cdc01b810d2152213c55d8351193628b47a18793032206545f790b10b3e11c4743808f0152131c34282f5064a0fc42b783ed12f61d7445b884d0a4625ba038c3350c5e0184118837d072e2be43d78b05114e) (ReplayFast.packedGroup 6 0x23d2635d2e711893196746887698c736bc4b847879bba3b643c34c618b5a25f262fc2991d1530d6274904903be336a025c8a5009630d2619c4e909d600340e98cda95b70a6c56d4c058016336a2c2c6010b092ffe30480f497fb34ac016870897f70d3c1a4816517492d6e1be8349179d1c265ad870913292f3e8cb8952973720f446c912c85bf32b484882de96db23244d34b5b8e122ff2588c97d160f16cc4b64adda32e32b2546d12d11b220f4170895294e7188c2a7853c89f71e7c46c886f09f625b245dc18b15ba00cc77f478b87de3a841a543838eea2c7a058c7c300ab15243da87bb0ec24afc53e8313160e02c445d83830bca17543c5854909b61d6402a87190c7a05ac29f840b07ca144c0278fd080ab152426d8f6514ba102c02a83e51fa10e0e45d92bf0f6a15243b083130f762c1c058801505ea29f426d8de717ae32d45468b1114e60ed420683e5004600940428e73009e17d431e803104fe08140e387591eb61d944bf8bd922d2236441e893b05b20e0c4a94a7389b614fc29d816b14e52c460fb8af918be0f9257cc023004a021400381c291774afc3da85490ec20c4c3dd8b070162005453e84db15f20f841ec88bb17ae2c4452e853f09522d6c0db81ad004e01e603c800c96b70f6426d82170d02343455187070f122a3403c87590c7a00347bd803104fd2c4686a8eff035a21fc0e98031042e404a583c5490ec20c4c95f90dd15f20f7c0c588bb17ae29dc77f48bb8bc61e4445d4af99bce178c3c88dec95ef47ec1d24ae79b2225ca568c2a71e112a3659085d50ece36020c5c54909b6062c52e4a77806605ac53acadd1ec929ce77f80b70a2200242f283e49493136c2898fd100960024522ca5d224214fa058cddf14e62e4c02580b1164218f465384ad03f63f9a4cdc6b11235264e056902492cb06ec013494b801616be0c78cda82e716bc0b948b3938e2db44e748af933626e42d489c4914f29d44e089cd0b52268a28dc67310f90f6e28d80810f2a12e41ed851691171d840ec8f7301a63e72421c3bb0fe33b6422d47e99a5a4bda3c2c3ff07a610ba3b6c02715462fea3a5c75707811cfe14c8f1a8c7318e4016863e8dd71c2437584f48e13132c26489a68e07100c25d842e8dd729d42d489c0817f002405f43cf87fe0f3a356c75517ea076474d4699836618c626f84e10019133e041831b0ac2133c077462f8996270a315c31924fd18a614d82cf1bfa020c778461b8eae350a2f9c1970eaa1d5c74f86930e621b4c6be80368b271344588457392ca39f4499456f8f5a1ebc0b7456b8ed600b43738199033e3bd401a80311e99151629d853f0c6618d402a800d006e1cd4459452d8ece44e2284d2471f5d124e01686290a5a428a1cecc250a390dfe016839c86b734ac30189b4829b05340a582da86030c043ae406192f627dc4be8a4906fe25ec1ad86b90d6e018430b86190c3a17d40bb894b11b21f645748037263224144b5875d03ae004417a8ae713e10e76314840521450dfe524835b005a1f1432886530c9e185c87c897b0bea27c435c86b706fe46444f887f086ff17d40168d2b136a246c4c9875d116e213428e901f07da31821adc767005a13742ea87c50ca23f3486383e11fee041c3594177805a25fa030c7c5005b00b43dc806081c324ec4ba88e9051e0dfa030c97b00c203844fb803506b600cc3998177073a2b3c1aecb0506410d6e22a8733005a186c3b68a53209245142d291eb2419038603080e1005a186c11889f6866b1cd48dd423190ba0e641ae40e193ee24ec01680610f6e334c30d885d06fa1cb44a980e105ea3d7c17f885d0d6e287450a896b1d76057c2b28c7081c31d7445b883915ee32b2038d1d30d0101864bd806113ee138c016861b14320a02030c97912de27dc038823100c2038419a896d09920d6c24980370e6e1ae4567890489270bd41cd8493124232c418381d91f8e23a2249cfad07e20c26482830911d10d6e17a802d00c225b43bc861b0eda27c449d82ff22de27d48538df9078641246198bba866b01844b686ed12a61d74463835b1172423c49d8a9d225e169c8b789f709260cd401b449387363eb46bf4335806600b430d876d0a122df414c8545209206cc868849285cb1bdc45740e193ee038403880330e6e2c14140c6b712d5038601680710c361db4070873f0ade00da070c071006e0e5c08686ad12ea00b430d87b70eda2b6485380e10b4901c64bd807113ed08c601682118f6e25f2038c02d0c3618aa016c0610eda0cd43178071008603b42b5802d10ba1cb484482110d220a041ae86491d7608c42718ccb1fe2167c29e819d0b4e15544be89531276248495588848503018402184030b2508c60308071008600b439682110d261db42b5862f0462078c0ca818f0dc21a0c37483c312da25bc4b9897d1ae22b443f4423180c201c4021802d0e5a1a44076833510ba4224118840f0c5e1db41ce86930ad62f440e9896d001a42148248ba10b4e25bc4be89531f022482108c06100e203b43178335008600b442e876d0e5a15ac108839d0c9242243498281205e167c90f844f0eae13ac0e98195031e1b84389802104a644dc076897d12a624ec6ba897485033adc5ff8d2d17ed084642e876d06ba0e6c22a8c6524763e4a016c76d066a01c403080430ad603b401690a70422))) (q (ReplayFast.packedGroup 6 0x26842d989be9d4f10148728fe099f718cc31a840521c600da645d0c52006168a575c7531d4d125e1868cfa85ff1d4c35b896b05fe254c3b987690eea25e44b88aeb092e45ba575c2ff12a61dd44b8877312f21dbc4bf86b712d61d4c4628a790d4645a46dc89770bea17ec575896e892f25f43768b911842169c58889730aae352a17fc2ff191625f43b1897f092e1d72645c2ff0eba1de435b896b0ea622e424b8a9d12fe00b43b58971225e169c58885ad12e6155c6a5916e892f322c45b8a7916aa25e43b2877112fa125c4b84c699596101438a8c688d7b1af44824f0f831e078a575ca1912e529c66cd8a711b5d27c63048aeb1b350bfe49d82ff13e23d7c3aa85d322dd3c1e69a896c9ccb25fc71fc02d12e120de1cc839b106e00da70ecd2d0dcd2f2e18b81b90ba637e45e586829b932b3c63781d913fe29640b482ef19d3102c6cb4c558ed600b462a86e10dbe3bd40128eec98ab1dac01686fd0dfe3bb477a86e697373d84189879903b21ab44ff8acf1d163a7c1f687150eae0a8415282a31b2e2e6c7e283b5077625bc79b8ce912e2373c3048c5499d333743c890970f8533762cd8d7d0ca237225cdc7570eaa2df44908d970546254c14286810cfe06dc1e183b507b20edc77b89ff12da010c4bc897712e21c9433584cb19ba43042fd8b1116cf1eec4b940678ec20c6449082f51ec224ec73782850eae1ee43dd8b9b12fe25f4674896f16ce254c5e7806715212d9e3dd897d12421ee4474828505520a9c70e800d12e238fc1da896d0cfe1a0c374819d1c4628245b34ce98ec20c643dc897f0f7625f47b08b9b1cde23a417a893b012e33a415482a71e0e003468f8a8b076a07dc3414ce99242254c40f883b00cf2a74418806697371d8418c89210f7225fc3dd897d127639bc47482f519d2399468f896f012e3c1c5cd881e9e0f25fc70e8ce712e139963ab8ecd0a7e188c58e4e3f8eae0f647e84e1d854e0aa400682030b96186a674c93b0ef21e6415687570ec2281418e86970d2223a43e181c70e2a33a472b8a8d107a0aa446c800d0f3a17d429d896f1b9e25c410193031b4a00840424ce9811e14fc04b896e84c31e7413087a098af18246dc8ce8983f2ae41ef8def086a19645e08516822f045c5b7c18302892b6e23f850e954b00d41d248b3879223aa121c243053622cc2738f5a916722cc4b748df861e0b3a459c7bb0f6a18a4657824315b60a6c1b4876911be25fc45989711742016c0288b7f059e0df4187931d1b3522ce121829b06d2138403d8b6f059e06ec3af85e30a2118a61218009000e1ed410184dd1cca38dc70e91d718ae3432121c24311bd13b64798945183e22ca121c29b06d2090c167875f1c7d090e1218dd90e0e1bec1b4829b0c5203b437487b50f762b6c3b4805f253e0d3c5bf91a1041a0df400581b3032a1a0c52d8759078613b453284fb12fe276c3cf88d7113e2a9227dc9e1137626744e389db0b5213ea71fcadb06d20a6c9498013048637643b482cf1a7e0c3c0d9867d001a1d641de8efb08624272314c2431bb20da446f8aa30e0a020c3148d3f0ebe370633e85168bd7143c288847f0e75090e3da87bb15b60a6c1b487690f2239946e08e3f0bc6090c2f5868711bd38fe2288191048600347838e3f1c5738ac33f4f07810e009c9248dbe9ccb17541014e3f804205046df4de38f6a25fa56dc31b06d20a6c16682cf00e601f446f90cb03662a8c947800c91bf1ed43dd83690ed225cc4bf88df0636378c076896d12e216a42fd84cb1e0e2d94424896a91bf1ed44bf87bb12e60da43b488df15b625c473285a71bb24b4c14d83690ed20c6471f90e1059e18a403d80830e020f14089803102ca08ac7024adb8ed20da43dd89730f6a25fc46f84dd15b539963b483690f7625cc3da897f11d2237c14d85fb1e1e3c1c5b2896b1e4a235c43385811e3e03c44b7834f23f62dfc02a8e6507420b3418783a49e4b1ed44bf829b0ed22d4c3d0897906fa1d643a6884f00b63c8626f800c9e3f2364574859312763c661878ab89e1f1ed44bf87bb12e61da41b488df09a225bc02a92d29e1315242028b931e0b329c29748df92ea0a6c076896d12e216a42fd84cb1e0a25ac784864509623c3c4358a7910a2237a787c4f309ea0f0c02f82cf1bde1d7c21a4f09899616a4783c29b111e22344338a7911bd3c162d4886d96ca21b45194ef199b60ef434b4ee58dea3082769c6f10ef93b1623384f29d77093413f42418482081221fc5a9099610fa673cdaf0c12339a5cec4d10c122e7275bc65308653ab6010821f1e15156e2ad8da49d57144c23e8bd694bf05ac05c8d3714bd3aa62a68e8d880a15022f8c1430be10d361a68755068d305e2ee8c169ce710141f483b91c871a4434b8a1904e6367a713c9a50b7a27b2707c53902d63cfa6f8c1df00951f9e3f3879c9bdb0c6c14c8a6d19f6057c8734ddf880a2dac56584a12145371e0dc867d002610d2637c9ff0816076474f8acf1dce00341518bef1dca4b7a2f5c47d05a6424c28685ea85bf256416f883d18dd365626f83d90a2a1d243424d818c0217dc4a8802d128535d626d8bd70a260f842f74d598d22102c5658ccb031e07dc7914d578ab23692695c76b0dbd345601085ee99d31e843ce8c8d12f20df438a829b0ee6328c669cc8118ff22f40064c718b26) (q (ReplayFast.packedGroup 6 0x15442aa801509261d4641a823e892700b44bf82030eae15442aa80150ea246fc96c8b9b226e0aac2498059152546fe2a8823e8ea3074c0c98750a37725f4958896ca36b26ec265899c921324342658908a36713444c2890d0d5626ea864d0c9134946c602e800c97a7168c2cf84a517a6116a070c0e112a5066609b8dd30696066411540af815e0032317c62f1349284e509856ca047255c4ca893f20462cea8d6c551080a36242568e0ea34f154420287c30f5a1d842a08fc31f0e02ac18f51a5801a00dc58283d3249d468e54e88670f0216041a980f1069946862548690a3370f6434248b3916623b28cbc7651ad1465618b91c4866b2df419a8fa7219932e678890de90f7249c65c8601005a24da43ac09705fa21d443d8ce0a323065c73f518b812e339a3eec5f70fb945e60f990a7212e167241ac31903722ab4105824d106943b68768760910f01f44434835837220d28bac7650eb13c5e782852f0a7615040198f16a2e315445b584051596128429750f7801643da8b3c3d70d0938ae2fd8ac8814b0294715800ca2bf2efc76c8b86a28b06e45568aa30f2647128a1cb99176944e61b88aa2a26f1d944b151219f4e2eca88dc07d2235447e039911b861a0b3a5aec02d16b9446614f807705a5445e03b800ca00b1c1c9624627883a4012312c6250c4d44465cc8e90a1fb0c6c87cc5670ec143ce3cc87c2a1db153c3e1496592ca0b32873cfa722ed43963c283ff098612843484f759eea01dc08192b716fd3dd618d8f74947728ec3b0868308520052870c7650dca2efc44a8f4304b62b3286fc76512c6085c37d82431e8619fc3cb907b04b632fa77bc00b077e3bda313c627006d434e2878b350b39432e254816b006d3dde0ec830b1eed431e33f8681177e2254861cb87094e1b82860c2270cfe41b45c38dfea17f04d47c5443d8ee63a445d48cfd055210f285ecdcb19f942ee74f869719b6415c97e50b78016001c93b86809bb7001c5a48ddb09561d02858cfa70eb136a66d4877ca1530c4c84fc761212b158c3e14aa580662a92848c5511f4e14f2656c29b069d12661478499195942163cf8af1239141ce46588c5107a29e43d28590a0db1d4c37084a70dc931b63978c6ca0cb1394271903f8dc21b9c23a84588c671dcc1a4834f111605940f980370c661ccc3af854109461b9a7d3c4e709ca0032464c51d0a4617dc4644cf58ee60e3c67a4ea380fe050c2884e19881a1c647b24c53861e314a6dbc033006a0e8a675cceb1b6d308e2b48011204a308c0048ea30066105c297429790920a647d38fad03b238a40b481b50746352413a8e190d290a3614682971256090c4ae5009899640fa720c2a91c81096e07685e90486096c4904d9196d2005212dc97301da25c407685a70bd2096c4b690090f6a25fc6c884cb209e414e59488e8a09f21ac53f8a79111e2d944b5879d22561c545655009a57e096a63bc9812255262e4c5886d13a1260646e889316ca1f56935898884b703b42f487b50486169c12d897f124225b4657897112de1f5446c886f25291f566e78d9b06fa1f5416b87468fab24ec63b8d1e84b703b42f4824312420c7407685e90f6a32bc2d3825b183240244cc8995134a26043ea8b44a01303b42f487b5195e1e442d38973201225ba81fc9850d5e26e2804c96b16ca2244446886f14f21abc5ac8b532011222e1a7834902ca0e9212dc0ed0bd21ed465785a704b60a840e78bd1207e222c826c96f12e6410e4b587dd12ed222e18e888aa07f40fc745899c84b725b449d80ed12e203b42d385e90f6a1c244b98caf04b621dc447896f0a42191c0478171184642e212dc96f10ce29fc143832701da169c2f487b50e1225cc65787910ed22d6469985bf078625fc4bc857f086e119436f87150cfe339c4ba809b0792096a3a3c96f124224ec3a388e890ab2ca453f8813911e42e212dc86710fa04bc1d680f91026215412d87d0a07f26044cb8999132a1c244348b83164d350e33582870fb5304e2fd8b788e2304dc01346eb8ab23e5c2888d4300f11b5e574886f0e122edc37590fe83971e240e5802d00861f020e5c78908ea1d543a986e9114e1174776845f006600d4252800900160edc0f28d4705d602e41be87ab0a761f042a881cb19fa410c8ba90650ef9072e23a87551bee094401387110cfa14c4004845f2346072a298c67f061e37e40dc90370532351c0dd8a9901720034295853116fa0f043c486d7182538c67188e22a06f0a641878d47006205a40f28e4ca05f0f6434150298ee6089c8fe50218b5a36a46104d0397ee3bb4371466d8cda340a80fcf9d006245ca120c4e109be3cf400641a983520904876501b806e0774111873104ed32760ee8c9ca017102c801c53b0c3e383a1a3c025043637ec1a34e0f8a7e383c29d4f979df23e5a7f3c0371fc7188c60a8fd782ba1982555c6810cfe06ec5554fd18106177c2884fc7806e078c8af4faf8e323cfa220c757088138763968e1d0d8538b601a872f1c593cce23a8eed1e653e4e3be89ec9f131b443ac4f8583a6066a7c1c5b3134d3e06348924f21453dee7e2869b17aa2b127bbce9b1f593dae3498e9f0e812f560b68bd48df300dc64c86f893e313444f84f4d909a29e46cd88c90a453cc645c88b7153a29e43be8f3113653cce36986909e4b1dc408085a29e3f) (ReplayFast.packedGroup 6 0x1d642cc8595004610dc629839f20ea00dc68e81dd168625fc38a912d12ea235c44f923c8c7f0214021802d08ea0dca314c085005a14b6101904486e70dcc6ee87f086e7129c3a0926500623262087c13f049e0b2c1b94085810a17543b3810f0a5a3fdc5908bd70aba25ac83492e30baa13743b383d907c2336c3598759032e0aa6082800c821f0214016897f1a361eec4b989790baa13743b3900f1bce28c42ae896f218a25ac5a2843711ae227c8348cbd12ea1a0c5578759238a013c0c98b9b055502162ea84dd0ece00b431487bb0c7e043c154900f146215842ae8d6f010a41a42d180231d22210c7c042a98baa1d9c3dd863f021e13747fb8107055225d4357896b1d223c9a31fc5d50c521d9c02a85491bce2f5c482863f00fe0aa4687463f8baa13743b39214821f17543b38007021d0aa61f08aa31e89043e26e802d021e0aa471b86750c7618fc76d8c9a92c30d3c8fd822a916709c40f442bb83523e9c3ab831505762c0c00b463383524afc294cd8f12090aee2aa84db09ce0c544c941a99242136c29481a909c6131c4bf896d11d225c42d482ba835306a44b94537965213cc45988f48a6702844b041a98a9e136c27184e709ca06a42998d370c46187c3dd8faf0ec218cc29b8d648c67136c27286331f4d14de18f8fbb220906a629b81a90a9e136c2728fa70ec20c7c319cfed21b906a629b854f0a52136c27184e71f4e1d5c3a98b390f761d8417a831f03a61a4c0d488db0e82347464e8e2b069208d20d4cfa70a6e153c3b0831f03a6136c3ab801503520bd43dd84e71672138c7fe827f040a06447158633046938ae6398f95233d2ce60198b388a6f38ac72083031f4e136c27187bb169214dc5f78fbd046939063ab8e8a9c57153c7b0909c9acb08d4181c8e912420c0c4824d439196488265fc4f509e601a41e188b3248223d265cc8fd1652268a605c8a716cf21bc829896c92c7258c4e4423592da23a4490823512e12d0e13b819b04920a0a57acfa70ea6088c8324a0f8e664532294d0691f4e1d5c3a98af503ea283c77080370a52077c6d9452996ce136c27384e5063e2c343b08a5b0a522d0a507c4e709ca14cc31a8a0e96cf136c7d39209047d2bd67d387af16962eac57a4b4b9faa10345a54af58f5e2bd45dc4b39881a02dc2a04af58a521a424edd1491259258e715899e857717ec42a42678df61d940f587bb042e099c317854909b61d848ba82bb03260b046fa8b21218d18be37d867f042e1d944b1907b048632fa133c6fb0cfe085c3b283d907ae0edc4b1824321c107ae95f81eb04ce124e272800b00122da42a883fd062614ec29f816b1815099e02a896d257e01544418043002a099c2498b6720be2482249c7bb12e601544418fda84cf4b940fec3190e7d07ae02a888300864afc3dd8b67092636440fe81eb137626748da8e41123d07f61338055042e07dc93b8b69197244da0f5c49304ce220c317879913b62da40fb81eb073e09c49428769054e065457a888a83d7099c5b481f7092607ac0ca819720d62ce434041eb84ce2da40fd87bb09264afc2a88f170802015444180431f4e07ac00681fd006209ac7fc863d03e642424edc49304ce220c02a8fed250a1e644ed87611106124c133805500861eec7d381eb001a00d4018826b082218f483f8ff92391276e133805503ee296a317c883092636445b3805500864afc3da8951134a270c47f862f13ce24dc2d48d4289271ed44bf831304ce0744006873d06fa3e9c15291751ec2015444189db0f3e124c46b42678f76099c827897284cf4afc1898b69002a08247ce82671aca3b9c006504fa09e41ac00691cf127541ae4418d9121be2f6402a8043257e1eec0d6821714b625e46f1906b13b644b426388d910de1fdc335891ea39f4afc4418d9123ae413c86f80550086139c0fe91cf033a296a8ebd2ab1241473e5ec88e9124210fc4b851c98f32475a0fec8831b22437c02a8043257e1eec5b4855120d61d9437d82170cfe07f45df83dd1dda3c5a835c0551bc6010c5b482f50aa22f648358979011e14f42fa897719be132c4b84d91a57e4b9418c8d90a1bf01544b6504f80aa220c95f8b6712da015402182431242413c82fc971208223a2827c0551fb7010c4b88e418b52378c2fd904e9c5723e44de90411261247e47b89bb138e3f6c49746cb933a1b2c4cf488380aa247c65c8883001a4824532c1d314c9220e48f87b50ed201543dd825b257e13942058691235a2ecc82f888321be1bec1eb8b19256a120a441d1c90e8200cc441491f80aa247c348905f13fe28147d391ad226e473a65cc7691c81247e3dd897300aa4afc202840b14b606740dc891f081a1a4c00a901f05ea0c4c5ec913724ce20bc53c896d17b21c54474892112f210fc71f8e2a923f101402a840b14b6482400687bb03b21a3c0fb87610f6a32e448f876923ad247e3da8e4123ad239e4ad895711ce410448f51d79276124c4bf895311ae346c50d51cf8e2a25e48e4853b0f7625cc02a849311ae1ed471551c9995245f2715c97f16a644b42fd820312e1124e2a7855112d625b4249804312ee25c43da89730b5238ac4bf44938aa225ac24991c58d7624128dfc299053e3f1477d44938aa229fc2a789730aaa0054474896b146625c42498e94946725b482085a9124228cc41a89748927)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436c2d1859d0eea17d438c917d0c3a185c7d78bcf17b2075c1349057084241cc1029077033a45a446c88332465042e070876100a6137401682031bc207ec01b86930d22074c1ff800d021602142e5861d21a507ee201869503f610cc25e87c284073784070805314fa39c401687c31aae49ec2e58d6f196a45ec2ce40e181c20c7487c808483df46b456541c386261ab45b48b71002a06be0f78b1b0492070a070c0e1005a080c029823f215225fc81a897d1a362f3c842895281c30384029802d0f860c640218a7d005a080c02986510ac6195c2a7801518663b3c00681af0b3a166c3aa9256835f00b4225837281c30c640218a7d005a080c0298009053e021432885630cae153c92b859d1db2103c851408580a6016601687c280a702140298a2d01c20164155836f035e06d418c901905aa0a7c7d041af810a014c516805905560dbc0d780430ece1d6414e8f7905323bec1ff8b0c86ff0a748df405981c2014c2ec85cf0bb628b40428043005a080c3b387070cfe2dcc96c904900261d6402c871906fe428c8b883b516250166824802d00b20ed492d90a280b341243f8800d00b216921bfc63b0e3245f48518693076a365c0f142ab810a010c016820305560dfc1428e8b17b10dfe042804300a603844ba85a712f225b447489210cca08fc1bf896f09921f6a155c0530b9e18a2070c053145a0aac1b7808500861d9c0d78bb50b9e12643ac8ba11ef2401455b80e10aaa3f1429d85890e9503860298a2d055640142e78499161a1d9c0428053145a0aac1b781af005a080c2ed80430eb23de42d385cf093203841f3842305aa114492d8285179e4514851904b07da25b454a84c90b0a25e431f89c488a3017c2fa863b22fa11448a2869107da25b45af8a9488a318ec8be8e690d25108e04287670556014c516836f035e2e843ac83e701c2173c24c85db036a0b0c00b87eb0aaa185407080530b9e12642ec8085008600b4101876706e63ae478185a502b6284a0d7c75709d213ac22881af00190f9e14c8b41223e06bc1f342ab80a6173c24c8085005a080c82292d9047d038602985cf005a0214101901c80a71eec155808500a612640708e9d062a010c01682030eae13a4275800d03be0bbc17580a91b6e103c46d90fa855703843b38759053203843b3808500862dc40298315005a080c5f187610556166c38c8cdc8557108c1b940e180a61264042802d04061d9c07084e3257e0aac3ac88012486296c0c98f228557014c07092bf09322c32070c0530932021407082ab096a132454a42ab810a014c24c80e1005a080c8258979055625d431fcbcf0cca330c04342ab85560a3c4aa42ab928e1abc49e40e180a60214021863f093230cc18e802d04061d9c8a280e10eb20aac02c85a308462f4a31fc02d00a61264042804304061d9c11f8953000a0c6c87b876120923bec5d08ff10776102466e4499810a00b41018849242d0dfe271837f1b11021e5aa897880a71d9c04391c700a50b7e98e916880a7021c275876700a6168c02c875880a71eec016808504060b7c04384eb0012010c3b384370846499422d84a509462a4c0298543208a1a540ec8bcf09320d4c3cb86e9171e25fa24cc085005a1ff2211c4751d5d0b7e04384eb010a00b4101876717c62e843ac80590b462a4c5e98d0d2569021e042863f005a080c3b3808705be2a8c89a86b30f2e1a043ac8a5717c10b7e0428043010e18fc01682030ece1264211800b0e061c6474f87bb0b3616740e3819703be49dc2718133026a2f3c1699067000a0c0c4b982df12711c0e04280430c7e021c211800b0932004c01187bb09861c0c74a8b6b0326296a381c02d010a18fc043804308461eec24c82030ece1c0c2cd8ad90eae040401b8c9d03664112381c63f010a010c043842300161eec7528703005a080c3b385f50c7218ec6be8161020245f46ed84c7028a1a4c5e7897f12da017c93b87a10d0621cc46c4703810a010c01681350f261674340863b031e45f434944238ece00348248d7d0b363ebc38c840b0845126604280430ece00b444180e1209235f42cd871908471eec31c40e180163fb40d6887f03a628147aa869308421d041328204810f0214021863f005a080c3b380870f7603845f68797026a16742d184e309d218ec006917d17564112070c02d010a080c04387bb0c7e41140428043005a080c89a87671d2a1d6424c904910fe074c80940878c7e021401682030ece108c043913501c2264c1f3442380462fb48f240e18c7e021401682030ece44d407083e79c720032070c63f005a02141019135010e004c02187670eb23a547a5802701c21e5c16782d308fe11ec3af818f086a3012070c085010e18fc0428767005a080c89a87591e96009c3b38085008600b410191350eb2131c74a800b01c20f9c3dd8c53179e25b44b9897f0932108c019871916a1108e851874107da107c34985850ec2071c17a8422893300b4018863b16a103863c980e08847250468c849881c31d9c0428043005a080c89a8759098e3a5400987bb0906314c5e784230ec20bd4070449989322562211c56d08461c0c851463f810a010c01682030ece18fc3cb83730046112c5f08087001a3de44c98471144e210a4c9c31913f5210e016808500860dcc223844b001a1d9c31f87bb0f2e080c5f08f791d2a) (ReplayFast.packedGroup 6 0x273e4d989a7132a2c9461048c9939a282c527480b8bee25c23f4c9730c8a4c6c44844c3836646e4651903d03d10e5619a80770dfa37ec1f987b90ed61d64263808d0df61ba41ca8c0d0f663e9c66985f5114e25f44b5897712de30e459343958dfa01dc19a87b9098a37ec1f981050ed61d6488a808d0a4a1bec4598397072a1ec48dc803719a617a47ba800d077a0efc25743f38ed61cd439986d5006e0e5c1a443358452041403b876b0eb2131c04685250df61ba419a84c30fd206cc87b8f4909b60d4c4be83f310151fa63ac84c71f4e334c453897d0be71df446583f395d225cc4b5896f12ee0fcc46444ed8366066a261c7b900ed0cd603b87b9222a08a4009810500ee1dac3ac84c7011a149437e86fb0dd2127c19a9061098615442ae914312da229c276867d1cb610ba261c0130dd2382421a8e8f0786229c261853189e625b2261c8a7082f21bc46589d2866b1bf403b8105066a127c88a822900261dac3ac84170ebe329c26144ed8d060f0c1e98ff5001a21bc88c88cb06a64702261c75f0f5a382431a8af4882f44541148013020a01dc3b587591f361ecc3af87350daa38246e381e903363e9a19ad1150452004c08280770ed61d6437e8df70ec237e433e8fa70f72334c2b6849f085e0ef420b8c8f0669127e261849f066b41847cd4229a22a212484e410580ee1dac3ac91150dfe1bf41878df71bf219f481b8d4700ae14c40068b81077e04141cc87e9066904163b58229006e1ccc37340778a4a1bf4082829b1bf62e04276830f16820b3c33e80770a6113b608286fd170237ec3b9808d0a4a251487384ed0be625fc4b8931f136b18244b749598ebe19824abce2312d922f6098817915ed17ce04185df0ab2370484344ed820a1dcc37e8dfb128a439c5c0808d0a4a1bec374895709da0df42f988bd1e4117ce2f9897c89db131c4be8caf0c6e0a6c3b986e916fe0d2408180ff044a1b6c36a800d006e32041de88a7095e1df44b784b1119e33cc27649578c5204122f9c5f312fd251614d8773044e06cc606903d11150416082808d0a4a1bec4a28a990ab21f0a4a2c7c3179e25fc04186e90bbe156428b85791fa225f433e8f4906a61dfc4628a7912e21e1e6cd896e820b1bec04686e9020a0a645e7897f12fa1e1c583897090e7243c2fd890c820b1bec04685250dfa1ba488a81051bee19f488a810521da1f0c6eb8873127327b44d989df13822e744c84873a22a04143e18dd70ec2159c8768df910e614c46a38077011e0b3c1a9877f11962ba44b8897f1b5e25ba439cbcf12fe4acc49c8786820b0bd41878bcf12fe25f43c38873020a24e62d98970820b463408248739ff626723c3cd1f236d17fe4f68967129e26cc48c887511f917ce81988a715e5156e71389ce89d746242ff44e98ee2426c60142238ee22f8c111408d8df600b404687c289a73ff4421422396e20032088c6a313d104164ab89a5219224fc4ce828f262904066588110811b013c01686fb0f7d013e37f909700ba1dc429286fb011a13ac082859f17421d64027865506ea0512046c6ff212e1dc4046800d09d238bc22b917b0dd6010c68e85fe811b017401685250dfa0404046829d036637dc18d830f073e088c02180831aad088e0d9829d0ee21d6464e8c0309ba134c76880bb108605e40b741018dfe425c02e87710a4a1bf439d81011aae010c2f987590b32088c3978f691d3d023637f90970a4a023426e84e30086134c2ce84550da61e1c3498691162a158c0c780370d0605e47f744d38ee2187430c8595044700dc11185fe811b1bfc84b87710a4a168c2cf84d31dd21b4c2fa8617006e2dc458a804323da355c02f86ff212e134c02e802d0df61ba40448d8724f6415c348897f124243c45e7820311b211a441e90aa80bb017449c80ec80bb02342fa88730a4a041c01686ff12b2185c84b861d0c3200dc11289fb0b2a115c3698df517f233d48008ac5128a27ac4da905b1406003402e808f017a00642ad89a4940740ec0d686b91235251604689590a4a041c37f909713f61bec2fa894512f927ee3b889552619256601686fb0f7925567c58a4b14a525163b886e908ae1b6c6fa8351069e0df41a98c1c9273149408387710dfe137479688838b46115c43fcdf51751023629281070ee200b437d86ff237a02343df48738a4a041c37e8dfb20520a6c8248ba890b3132455a47d789921f5a421c0370e5e2c123fec54d16011fc644b8e1c8fd70acc27b83a903451c0e07a8b590c8e19141d481750912206442c83f88d5f22dc6f98a7904c118fe0568315002e48446f690248c530a6c5d4461580fe175c28845d9996a17622edc5ad182517664588dd10dbd16160c781e6896b0dc45a34499801611462058efa87cf2b2c3dc87b5234d0a9618a80ad054a1d5c57e8fa6854b0c542aa8d0714060a9439e83e6854b1554501840d1a0e05b48f98a5905460a947bd4423942a3a7c38c82e91f490f9e7e2853917dd0dce0b68a14855710145a48fa703dd038604087ea808b014c070903504d20aac17a831d06322bb40428d5724f6172c02f8d6f1fee01143ba84688557038413487610aba494a134c0e10216156404241af862606ba101d1d7127507ee4a28d811281042e029802d0f86042c38a80e10ec20c4c17a805314fa39c426e802d1aae49ec2e5805f1ade)) (q (ReplayFast.packedGroup 6 0x188c0558ea888d71d7445c8a9d0b8a11ac3eb49d38a4a2aaa4c9c7530d022aac0dd80830a22179c796877692b7232c462883d14f2286c73382e08e371d540d68f848d9f151c77946cd8d9a1b3c38e871b165925263a984051c8524e605788c981fa46c22bbcc870aee1df220dc41b09e522ee31887588c7f0a9431f42979ec60a5a43dc2d71519202e318880a81c7146407146f980161be2375c6310dd5219616b8adc904f059c72447e989ca1fa2082c63102091fc639687f08f071d5c645473d89c630d235fc0b3161d1a967d390d68c2b412484144ed853a13b22b5c4dd0c29151614e8992868f0a9c1a345058532446a280c4e5201513f626e9230872b00b454741cb854233d2084c72d1a5501ee7e78d96801b01ec00641038206003207ec0fd001902ce084800c811302cc006407580ea0032039c0730019016e02d800c80a30144006404d809a003202bc057001900e601c800c80130024044411580120452089c009022502ee00480ba800f001c08a40b9800e044a05bc007016d02b600380b88117022c05687a916f902b60568299072a13f428082ed016a00dc7ab909d072a140414c82ed016a022c39e8b7d0ed600dc7ab80ad214a003427e83fd1f3e0f4c2a683c1039619fa280c39b158913f614c81b903aa38a47e982ec872b02b48528299011600cc01a839508023ecc8d28bdd037207921cac035015a429414c8395016638a400681b917460792273c8ed11e234ec47e44d59ad6246224bcb1112e10e560568015006a00cc852829901163e946a381b9252e0b32056c2990116125c0568e8507360e647e48ca91f4a37e40f28b850019022e7d38df90115060620085530a81022e7d38757072a0bbc0ca82ed1faa13f4280839b09ce0e4c0e881df09b6131c26a808b0a8a060428280e501d2154c00b454589ce139493b84db0ffa296a282c97912f60c0c4bb875d0cd6317445b45018a4a41b227ec757072a139c1778fa709ca49dc0ef8501059a13f2280c757072a0bbc7d384e709ca49dc0ef813f05a213f64fb897b09ab2da415d4395872a02d40568d370ea613543d98f8713ed13567d383991f5627da1cac52b0ec225ea088c6fb13be019c37d811080cf023437d86e9022e019c0a8897d12fe25dc38f897112de2c443048b7882a31ba437d808d00ee49f408b86bf00ce1ee44b688a702a20fcc3be88cb10de13545e8839489ab1c2427a8a3d10f62ca4477887b165217dc47843f3938227342fb89b282a3229c4e988a70e12232c4378151126a1e0c5e88cb882a3232c574886f114e1c241f984f502a224ac5db806917a223ca0a8c70905ae233c44986450966232c43784f3119e224c233864709ea23144288ae912e225bc6d485811aee13541d48d290886054404e880910c90fce4658ae907e62f4498c40678df625f493e92bf0dd21bec0468077022e019c4b6892112e225cc2658c211816232a261c5db1255019e93e8117011a149437d86e90f72153c7b0897f00ce1d5c7d3897d0986089c5058a3089872f3c5184067a4fa153c08b87b90df643b417a808d257e01dc0338ba90469045e93e8077011a149437e8a59022e130c95f854914923d841ec818b09fa02c42ef857911763bfc3118f6489fb1dac74788270a89130e93e8e71022e49f452c8077011a1bfc29286fb0dd2130c2ef8559020a14442f58f610f72017c09f9029040624e44bf84690ad62a4c2688926898749f428081171cd6296403b808d0df61ba44b9896f12e213442fb84fd1122223c5748a9d1d8e16b42614501a4fa296404686fb12e625bc4b884d10bee038c574889109fb25ac270cc6110d1045e93e8a5900ee023437f85250df61ba426d84e109be39c400681ad0d0613f428285011ec21d8417a8aaf0f7240544908015098e23241ba9109022e1dfc01888cb04fe20f45748205038e25cc3528e5716da24f6474859312dd1a964a486a512792326464873314a610dc4b889730b5a256a557d27d09c2137c00681ad0d0613f47b08e7109b6131c52c808d12fe2a4e4b78a93152b18244b84a93a256236457480e294b309048b14131827604c48144a5799e213e2527c91f133928c668f8971162246da505c77306fa42fc5ad4a0382be05124fdc971099625b24e7c97d12de45b4610495b92fa25bc2fb8da89193001c0059155006e40e42e1480b9e460ee467e47e9995214ea3c1c9df138227344d987dd13210e561ca896e8be72c9c4c245c381fe3e2a2b5c9291cfa256a261d1090f05127e70b80ba845301fc2b080e681c74b248838521164e025c475407780ee1ee407141058bbe1baa071c10505360a6403b86ff0a4a08a418c92e5037228ec3b08bd11b22038c06980df05aa39c4341813520f615ac14fc7350e6615bc01b4229820a0a7414f800d05321d5c04685250df61ba4114808307b2144c28a85610aba15242d3897d12de46cc2f94229811a1bec114884910020fce4b788a7072b25b44b889730bee4132114c6fb020a0a7414f800d05360a6414280770dfa004c114849f213a0f4c68b433591d2241417e893a845325b44b78973120a24ec4a9897712fa170c474410580ee1dac04685250dfa1bec37491150eb2131c082822900260cd46fd87b907e60e542618fa719a617a44538f75001a0ee41de84cd085e1d7c25882cf00be23244e7880b0fd1) (q (ReplayFast.packedGroup 6 0x33f220bcd1b1bc625f48b08715082e1d842a787c3153600b445387f9159644bc465886f0f8600b400a897112e625ac4748a330a5118d6348840d0a7a1ecc0b48a14882f458438a8635082e3e9c3498acb03a6063c29bcccb1619105e31a91610e2a321c5948c871c421ee4630802d0c6a229c45491610e2a40d46458c8f13b6105c4b690090a6d323e67d8d88991722a471087b922c2004c11f84050aa23c146c44c87a2c21c5456583190a5118d671088a922c21c546bd86910d26321c52e87a90c6a32a4747901703ae3de418f4c87a2c21c546bd86931596321c86a81d30a51321e2a48e2109b6458438a8d7b15961a4c63087b9005a2f5c289847d0bde0f948e9868103ee14a2630c7b51c4122a668d897f0e2a4584565831d002e0c6c6bd823f0d221a4c2068d5909b622a4055915b2435317e435884d1b5d31763dc8e20899f31844b840e18636158426780e0987b13743ba8bb29873153c2728ecd0a7e188c93a4b3980be2ce235dc6bb121d2ce61a988de83872ce40e14c358eae143a5adcd6f0f1525863b789609667159c0dd81a50a260b3c308c3d91ef1159e1688b5b05a907362fb86011cc901be0378001039912761ef855d086a10c424e8a8c85c329f446c896f12fe0b844b886091b9e366c646871506fa0a6c8b48a8b19462fe468e81e285c325fc15e88d9191230d44a942bd92de25fc30086110c2625cc3dd897d186a254c17088cb11b236743f7838112da355c2ac84dd15321d8489682bd1a361dc45da8cd285c317d43008973186a1eec170829915320c3c46985590ac6195c27e92570eb216743b890a7047d0b86574883d0c0225cc61a8953127630e44b684c9187a1d842b388e91666025c1f68e1105c130f617a831b224a23a261cc93b0c0225cc61a89530ab2122c53e88e9066a449261ac29b171b03b43ba8b8c97c737d473648df8532237a5adcd951ef11af635e8b178bc60dbc58b46bd8a061af4551808306e2145433e83d913bd1af633f86bd01060f8480280268d7b140c288851507c20f7c1ec91e5097225ac7bc8dc305a61d7c0dc86bd12f52c5e2f385e3154606ec58b82d323363de258bc5e30376179c551850d0d09256e14d85031f961f1249bc5f7187a35da473c5ad235d08562028921159646b434b8efb038e06540cb8937042a28645c98543011e07cc05b816911ce00b457c87590ec625f44539133153a256a57cc76f06a1239e002895b11ce254c4f6c77506a1256e775883b1172395c8c7894c842b24dc34b8efb032e065458b8acb235a32a438c8faf22fe0dcc707862302ce151c002821511cf29fc4ad88e712b9256e54e8351069a1da41a9897d114e1e0249bcd270aa62d6a454c1ef0a7215543b0853d0c6a32a43d687a90d261d646ac81dd058222a22eec1b704090d1e26d8aeb0a9e0d1c49b864f0bba177c52e8f65024e369c2894937868e1eec26d8aeb002a153c3dc8de70af2017c6b7895b076a0f94011802515f231cc74190d514ba062c53985f51a4a2c347b08ffd03ae080c81a82051a92098c1a68953126e45a446b8a9d23b124de4f68e7d126d256e26d854f1d9a187c70790dc8d4b394474186a488ef3bfc93a83e50a250d1e2a784db15d60d1c766853f0c46193c2bc8a991dfd0d1e86e854f0ec2136c280840d1ef20d1c6f3857907ca0b240068477193a3f9c3ac43478a9e140454c87bb09b63f4457587b90b4e172c32785dd1df229741f2808f168e144c0068f0107420d1c4a9897f127625f44ad8eb095d720045754b3182662d1a575c539257e2c3232ac7730a0242b229cc6330a9e1ee473787bb11a642748018501081a2f8c29c86550b4e193c77c853d0156486c01b8b7303620774374915d0d262f3c38a8b308cab1eec2a787610a0218cc801840d05ea2f5c61c805f00fe01d43118f9716e606c4374915d19f114e62a787611cde42742808633200610345f18c350f76005c3dc8f2314b622540d8818f03260a0c349875915d63f8c50a901b0eee30e432a853901ce39746168c53827e0d3261cc54f0a7a033c4ac4aeb94b6064c3ac81b11e5e2c4c29e8aeb0cfe2fb480d92f2986b153c30b8ac1019e03344ac8da5212e2c4c79b4c33848e0d32609d28d12a515ee44f857b190d302e02d875897db09d485041bf8eb222942208051037e38025f1cb1909812f7661f898c97a742ec5d080350062077479c92d51e7d2e8667690ba932f23c40348996971f16b426890210d8a3af25c2c31701c12e0e3118d2e97032d8c57d451b8522146a5b6cb510a7d2d7e5a8853f16b714ec0558fae96a328147d341578c26055a5a3cb4702c602e25a3d11d02c6044a4a1c93f1c46250a5a2ce9b05d52d0e54e8e3c82b30bec14381588387317c0e14b3986263722596c08d044614243404b299ab21a4a593c2411de52c965c18592961f156416481bb0cfa3be428b4b038d022aac0dd81b30209299e187829903be0bac5338afd82d202b257bd01705e52bce71784dd1b4a1dc456ecbb500192b662b08e50956b099c85d4aaf831e06f2549c07b1d152a3e20284e30c2e14ea31fc5550c7d1f762d487dc951b2eb45694a598316144a529c5f70b66348c7724a318916010a505c1d900f60bca4efcf7905a51f5e2a88a7d00262dac2028a9908623c5c739865309b63b3234cc1b70bc1140e34c85028b8b) (ReplayFast.packedGroup 6 0xcd4009897f0ac612f405e81b30d0232742928843212600cc0bc804f0d2e1a4410a8eb70a82071c38a808f10f624ea027c1b30d02013c37486830016254c6eb84050c4e450c4ac86d10bea1a4c64481c711b2235c41e8a9d12fa21944a140bd810e10bc25e8bcf12a60604009856309f649f46eb8b1512fe2ce477d83ed07fe10142018eed0e1216d42ad82d3017a06ec01380fd006e1cc468e8d030dd225bc4be8497179e1df47a688c48ab70b2488b85250d0102f600984fb162a0cd42ad87532362023c05e803103c61a4c38a8eb5225916d6384897f06a60b142f886830d02189c3748525027625642fa8c1d0bfd156e16981bb177e009c6e386590cbe051225ec1810026158c27d8087085e49f44bf80ed0ee645dc2638dfb128a3bec87383ed07fe014402d84bc89f712fc1ee8434897b1dcc58a8dfb1922165c8fd834b004e078c1be88bd0d26051438a86d50b4e19fc1e1879f11b22ba443784bd1fea311c4ca44bd9fea2654476893f012e149a217d095153110865e783af920a24ec4bb8d1f19c508be8a386de83032124043855b24fa1f0c0c084bd0e323b64201872f095d060693e8607010e06043e1855b12fe08541ff822f0d2622a41d7887f22510ebe4bf8753225203b48888b8718f2078a117d27d0c0e021c2ad81810f8608541ff85690e6200dc0bd8c1301da21fc5cc805119fa028c21080e6842b3bec34b86911e7e065c85b86d1235239fa0c0c55b0f862b2c20285c50e5e3ee2049c89507ba0f4c47f408792fe021c11787bb09f61da42c28093042a181c0c08921075e244c439890312121b1448a43af88320ebc4b6418183022da210ac7bb002645c48f489050f761da42c28d1b002645c44b9821510de1a9c8da891e842b23644bb879d0bf626f446c8c1112e1024e4bf8087045e13ec3b485851a361eec33b84190e1232bc10a8303085e23244db890f133223cc4d4892b147a373c67385b10b6a2364049886f10662ba43f58eef155123264b685a912e1085611787bb010e13ec3b4858508320854464896d0b5224341d78928842b1eec043822f09f61da42c28419042a23264b6890f075e24aa2c2c2170df6225433f90c30dc908563038569045e1eec657808712fe45a446c88dd10de2ba4449896d0a62249c4d3890b042a4a1a298cb590786191495680f48a5b237444988d915d221bc5ac8dbd075234cc6d88cd4885f32bc3848013085e26dc4cc88f3135224ac6e78a2f165510be3ce8a2f0f3a236446e8ae9112625bc322851d09620fb421783c30a6113ee0439290845f021c3dd852c810f090c043881700a5021e04386810f1240143b68371010e2d04121868307a63de45e782d3222e017c1e18bbd1092004c3dd914322e23afc27d4087a00a1db40118849002606cc04387bb21ca08bc14c8a99061e40dc6a385511dc508be3dd8243177a2124009822f18ba25fa117c55107fa3c5a043c243200a2ef40d9822f0eda0dc44248f79222e237c1418c610ea61eec1cf8bcf12fe021c00985511e2e45c420085850bda09dc01b8ed5119131860d9897f04861eec8588c5d979e021e657931d010d2ef63b282170df62e3e5df867f170e0f741e980351b8a23fa59cc77120921d62599c4db03dd2c5614c8f5d1ef128a61ec887e93cf137c288850f00fe287c7a0470b81da1dc4046870a93b3020459949cf9a762ce469a499b80be237a23bc4db0a923d9429f816b08ed01d603a8510837f0c3c14c8a67037d25460b280b892830a6c6698227145240a247fc6e10dca129c22c46cd8d2e065477d459786922fec2cb888a8d8f3eec1a44641806a00c4320455b92fe1b1c277855b17a221244b880ed22511b1e3e1896d15720c742b4860707be307c4bf86c70142254c7798ad319fa1a0c3a98757240e064475f888b17f62c544bb46c7983e2482362c28719bd156e4bf897912fa16cc5c888c514f236e42ad85691cde49f22adc5690ec206044b743af80a625c41d784178c0e25aa1d7c973194225ac10ac5690b5225fc2fd84cb055a07b4277805305261d8417a818101421e744a988d911ae1da4888886f10ce33f42c083c316b208544a04181880a377c85180d10e32060210ac0f1055a07b4143896f042a101463487571f4e1a5c1be8e3a86b70f7c54d80dd1e550a4e62e806380c6105c4b7406394661de43e191610526018c148802d146625cc20c8689216a25c44bc8bbd12750a4641b831300f62fd2031ca33216a25cc68d9161082e0a4c519890500c61c54148897f17fa1de40168971099e332430381cd12da232c46788e9139e21bc574889307862d3476186470962030c5c78f0c85230ebc687406394661de4149841722c2346c38a8291005a279c4a88063075e266c4ec4063805a2ff42ad80ed1f2626944a9906711962334147884910de2ba445187f711fe2d341ad86730d8a1b1c03186cc852328cc149916112e224ec4bc84d108321a241484bbd89a20a421d7c3af0d252e3e1f68526964b1dbc01a80310c7231d2519cc6112f9276e63280f4875f157477983df1d0218c21cec983136626545de89aa8527105c4b789db0e2a458471087b5005a0e72148c5f718422e3c81088cb05260a4457483af0a390e764b8897312d6133c0e6886911222ba41ce44e191d22c9427049db882e3884016896f09a225c2454c683031e)))) (q (q (ReplayFast.packedGroup 6 0xe1e1508e8a870b1f8c0074359a16e3e9a197cb170a2a0f841ec84b913bd0cb60dc924b05990c16081802685f316cc26582b79c462bfc27942b585d61424179425984b239e40d5863084b3020473c81b51f19038600b80e082c3136c2b08d0914da05848c2423787a2143a111c40b1871069e10b81a7200a1bec33f8765177e2ef4238907b0bc647920d3d02b23a9062637d82170eca1eec3da81a70b0a22540c48a23056e013c31741a78df619fc10b87650486205c8af41898df6085c3b28585112a1b8451187310312063c78790490445062637d867f0d2e107c55a412b87a2144a090c7591f4e0ef420784a3112e38b2082d2d523dd03ee30e859e818b0644340406f8d522782024c457219e42cc84b402f811a2b4a014c67f0d020f840d681b7020a009a00ec1ad036e1baa00dc4571afa1be2001c54d151d000631d81cb108a20c454e8359051239d43c08c3f15061ba423686f5000213bc00185750b72006c5e382b500be1f3c3e987ed0ffe20ac0378307018a27ac4ea8cab15a6189c4c789b109a200ac6aa8a708037000c4228a9d06b2072c31d8c3f15061e0473a846d0b721fb4415802f0afa208c14482ad064e21f400e81ed0d7241e2001c00109de2a741ac863b0f0239d42368a8310620ab4001801b03da0c140028c430c86172200dc00304b22a7473a86f506b21e045418c3f108a03ea001c327055a1de454e81cb1cea1ba437a83590f02169c00084ef08da2a0c61f884510620a244df8fd913aa433c5698681003606746a88bc7056a04ac3e987ed0b921ffc415864300de030417c8571129a365c6014001953a072c000863b13420e04412880f1c7a27ac2cc83590f0239d442288310512000c02482b509e20194014887d046e0cb2000c599153a18ec73a86f515060d6461f8781108a096400089a5000603ee024812121b200bc0c48cc71051012654e8e750dea0d643c0846d150630fc42282890fa61fb411d8815104620ac43e81a7005e012407d400184b22a7473a86f506b21e042368a83187e211441882891c7a0e043f6880f104a208c017802905620c140d3800101f706248874029953a38f41ac87811cea211414484f100ca21f407d81530051096654e83590c761de43c085a71cea11b43748a83187e21144188289055a0c9c5e382b505ea0c1c0958cb10fa61fb400f88150ffe20ac03784f100ca21f4014837d046e41dc4e1905b219e365c5fa8d5d13c108de1c28387046e0cba014d1c315c600a411b402f86b20a2419690d904b200ba31dca9d005a18ec1ac87811cea1ba43bc84970dea25d456982808c77072c4bd46278b4e15e478f45ff8cc626aa2fcc4d112dd16d672a81e2847708ec410801c8b2b023434043738e320dca0e5c5b5039615644188a9d1cea1bd4374897515be16522f8c2f92582320a0e5ca9d21d2072a014c02901f5072e54e87791cea1ba41ac87810b6a0c9c4b98975099e30fc0e589788b6b16d454e8779055a0c9c8dd90e910622a741ac832712ea39d461f86e912f219fc3408771033a2efc5e3907b05ea375a2dac9710b3325b454e83591a75006e02f801a8b2b3404531401d8cf60072247c3ad0afe03d423283b3091e163e1e68cf707f114261888dba89f341243ba86151a1a168a259c4b30bf21912273c7571c6a3e9a25ecd7d0c72166a217c67f1e6e1c3a1bbd049028604fc792845723610b868a0913105d90b7e3ba85cb021a187458f42bd801623fa12ec24f04b9072e3b88681005a072c3e185d51642043c3cb42b789ba00b43ac819305822c843e141cb8a922b4c2b080150ee21a045df844f08aa142426e802d0f861d7c2ea91d524b21d6435987970c760a146cb819310f200845fb81bd0e2a407c0e3897f04062f3c633893a81fb03f43e1414798d63ac207ec0fd009e21243eb8013085e2c542b1897f028e1c5468d8693039603b43b88b39073e1d6424f81dd1ed2210c1bb85990b2a10d432f816e839725fc07e804f10921f5c217856303960b820a3c0fd009e21243eb842f12fe051c0bc88d903972ba40c0c96f152a4c620bcc2150f39051e4bf80ed057903f686e804f8302013c07e8b69063e0aac93e40fd8302013c009808712fe03f460980ed02f2051c492892712523b744988db915e2388a0bcc9c1136627946dc88d910de2ba491c90ef1882229c1e183ed1acd051e4b7849712e225b44748979165628bc6dc40fd81fa013c0c08087028e010c0768771011a2cb41ba86810cfe3754824889503622efc1ee8bf7004e16642c78731028a1f0c0bc8842828f013c4bf9129010e03f416b8181009e25fc73582a10ee62e640498cfd0dd2019c29283c307a6040c01c80570396210c0a3839106a20d2c36a835302761a440b783ed0bea1c2418184bd056e24d449389290b66276a15bc70905be1e7413082b6897b268c4ca8ba70efd0ade25e877f11962ba415b88ef0a4e1c845e442b790de01a415b8f8309f112f64d988fd15ca2aa216fc8d911ae2a743bf84e713460adc4d940938d02024c33f40fd810e013c0c0831f213d013e0c08013010e25fc217804f1a3603f402180ed1bbe0af64a98bf111b22ba402182bd263103f60278181002603f46ef927c81fb25fc07e8215936a25c207ec04f12fe021c0c0842f05bd02f64de85b3133d013e04387c3010e10bc93e8b150302) (q (ReplayFast.packedGroup 6 0x32ba0bdc3bb045d037e79b867f086a037c58c870e81bf19fc21a84310dfa364a03bc319037229f441a801501be05ec73b82d51ef22ab4341825307ae01dc38748bd86ea045c340867f035a0f646fa88ba82c3181c2aa8f61002e058431f4659809e15741ef84cd086a19646f348ad912a3b22453c1eb06b6013a203ce8b159e27fc0ec82a109560bc489b88da845f101c117487b8e9637d243cc035006218e2439c7390d2516be2d78680892b3a0c28a42fd85fa44945b18b3c82e7207424a8172908715743a98ef2908323c42fb88f28d4b0c4c356467b812e2ba463141d79c32074c0eb8d9f006e3b5452e438f806e0e3c6b7867b00f204fc110834c8cf71d54352812715ee1042151c2a30cf513361ef84cd1de51ffe53b818a87b70a6c11388ba8747158418d87fe825743ac1d140e181c2157409583da8bbb0f7c55c8d87099a145c12085dc9057210431e449d8c7a29d21adc0550f7612741ad8012905302042f187951041209631885149047009468a4821862e3faa40bc393239a2aea40ac00d0a211ffe04089d91c4a18c23f6cb7d14ce18c23f5c72f0dcd1f8e01a80311e711f4e18f8a9a8f8300d43ac8e691d3d1c6e0d78f6300291bce4dc8c71128d1bc6364908a84cb2d5c13291da8dd7145c28985e324da18c21adc35b09391b6604083171e52382a364c63109b6077c778456781020c5c0dc85668d7713e431845dd81ba004a2c4c6bb130d11e61ef848108f22f94537424d849a177227cc1d3180911d60dc8a7d063227d4285856688b7486c07343838e9214521bbc07f02890b7e0b58b1c82d3172c0b4845b093600cc76f866082d3172c82c410ba41a13e2062c2411d3101861508377006d017626e877522ee11d4062800b021a1dd402e87790baa014c1c18fc100c1017623a80c500160174086803109ba1dd4375810b0bea3f040b482df11ae2a748c384f90a1d0b7e016897f05be0f2a0b4c775018a002c23a810d0062042c01686eb0de23f042fa897f00ba00cc26e855d0ac225f40b48d7d0b4e141c5e183c1118a105453c82df84d21e740f18a8a82d311d4062803309ba162459a85150db20084728410b8eea00c408684750dd61bc4016897f05be0174062800b006613741c185a50d92169c2eb8b35176605a44be8ab1178623140858561030a05bc1be91b7166e2aca085cbc3118a29e4353802d12fe0f2c0858efa82d302ec0b480f68de313748bf86c91ec91bae01682df0f8111d606284dd0eea383422b8d7d1e5a087c859825310810dde1c88c9a82d303540668512818b13743ba90ac80bb043401984dd0eea05a402e8df507de27b479691bd1afa05ac1bb845b0d7e11d406243778eea04341a583ef089e3e2c1bb802680bb1dd4375805d1446354c10f8f2c8dd70f640058169021a00c43ba8c9b05363cdc8de86d9801600c426e87751e5a08ac6be85151082112c7a18ea08da33a4443f86be8d8b13743ba83d910fe3fda0b4c775021a05b48de86c51e6e1dd4086816d237a05a426e908d07b201746fa8b7323611b16086816d07061dd48de850d1e6d168e3ba9049241a168a2a5c6f30de21f9219bc901122e49bc4a6422d881a102c116800d0da209b60d98682845b1034205822d142a1d543a98ed502ca46c2116c40d0eaa1d4c0d98e2504da0b4c197803102d205b41d0833706f23054362854b045a1c6c27681df064508b6010822d0db21a02368c00d0a1609b40b4816d182909b601b8ac504da13b2362c02703761d541698253155514f690d853c8127019c04945f392fe32bc89588d915d21c244b78521011e1fdc46e88930d8a43fc5db851d0be616a443484b3124623644378bc519a917ce2f989ba8d8b1b1402792548d8b0c7461145ff8bfe26b2354c9ad1376462c47b46a792e607344b7469f91b22ba464f869f11e91a2e3b98dff08e60af233dc2ef15fa0baa2bccef90af1192637384a5207d174e636868a8aa72d1c29f442d8d72242a095cf790eae157c040812a84b310145a88a1883fb10142a98b5e82f70c6c3b090fd0ba620d44fa8aad037245143aa829b01be41ec23f8f1309e21f0c70e870e81d707f46c840bf8102316412c8011062e05ec7bc8299017e03aa0dfc40515961a5c2168683031e12847d38e0e80970c3c3ab8753037e012c6a34643932a16a44d4463b85323dda31ac773072e0d2410f834b01fe009c627885d143e1ed431a847d0c4d18d63b980ff1ad1189e33f89ee8b93089c10f80b301fe113401345999a66026462f45099dda22b21cec509073907ee50d81fb0f3915f60bc80ed225915c65e693050dc10dd63da802d12fa0dd44b844f18d060ed452d4375805a1ee43968acf1ffa1a4c0e9837509e239c43da88a7063a306411f876b18a21a4477681090dd225bc3cc8bfd07da1df44658ae90c1625ca284c51d13b621dc5748a17153a22445b289851dca2622278c7b512fa00b44b8872d159e24ec474872d0f6a3ff4567869303a60dd40e3869107da1ee4016897312de133c2fb859309e221dc5748921153a224453e8b651dca25ac4ba8427106913c62fb8c3a88db009469643758e5a1a443b587b9005a1ed46bd8acb1f4e32a4692885d0c6a28e4324815f074215544a981211fe217a4453820312fa0a14160908f1242350c1ba8145107e25b44378cbf0996265a20fcca91fd1) (ReplayFast.packedGroup 6 0x39c2788b0c81cf067444a8af912a62214490401790361ce439b8037002e13bc0778555100202ac0738c2d0add03be40d87390e6e005c4b98047005a25c426585bd09de1de4353823f17420c6c6fc8efb03c60fb482b84f11de22dec3ac877d0586232c072896f15d21c32045c047103600b427787ab0f5e022c5658bd101271a4c8c88fe48117206c3d7802d12e2132c4b985bd01164afc353869107da024c4b78bdf10ee182a04acbdf10ee03d2049c4ef0ef20e72045c81b0f5e1a4c40d84ef008e1eac3d7802d1fca09c478781970eb214dc5cc40479036024c3d8881b008e024c3d68acf008e022c40d80930f5a0c5404a82a123420b8204ac08b008e181c049881b0f520a943538315005a25c44b985bd09de0254077877d1d6244cc37491430532029455340ef802e13bc3d488790996232c46288cf10de214444984f50afe191c02f843702e203bc3f890cb142502564a9804701160a9440d86a70d1200b44b884cb12e616f4149912f11962314467886f15d2214444984f509e616045b2803d13062634376848f1139024e023808b054a1a9c18a881b01261cdc7ea82e105320a8430391090a6225aa049c81b0126011c04583151eae25cc2de8887012a233c449808b103625cc02382a50d4e16f45b2839b160a25aa049c81b008e022c15286a7062a00b44b884cb12e616f43d987530eaa1a9404a82e105da0bac46588c503be21bc42884f3239615fc1e184091f69022e023881b01263efc277881b008e024c04581c3005a07fc7be816083ff1cdc39c8fc31faa00dc5f78fb11f4e36cc6748542811710e4654808b1faa1cdc0ff408b861e0a640e18aa71c9a022c6f841ff9faa04765a5840d1f4e3f742a140f98e5a30ac42e8b4b1f4d0256016912f112e3ac2049c047103600b44b889730b7a024c69d877d06a61ba404a8439168223c46e2912f0ed61cb4370409592e616f440d8093005a25c43be86e91a760d4c07c91331dca0c4c13d8d4d12e9024e4b985bd119e224c353896f0c8a12c4323881b1196011c25b802d12e2132c43784f307862ba469480f511d60fb41488f0c808f25cc2de80930d4e084c02380951196233c449864712de34a495e4095808e25cc2de8eb0808f011c3af82130126206c016897109de025414c90a5023a34ec1a982cf2526351c81b85e4823b19dc023881b0126084c277856d08321a9c0168971099625cc2de88cb118a233c4378851112613d4279857f0b02191c4b78417007a11941d58d290292215c33788f6812b19dc023875f1036024c10984ef0ada1064353802d12e2132c4b985bd01f2232c04a886f071903e669d913306a60a841c981ff1575025626585bd09de232c462886f15d2214427a84f312ee258c2bf8581007a11941d583cd0cd6047442b88530fee203c145829511c6249c04a80f88427011c2b4896b01261a9c40d802d12e225cc10984428a63206c016897112e6110e2de8b751a75084e023856901261a9c40d802d12e2132c4b985bd09de1de41a98b651122223c36b886700be160446f80f1157644220a4c4cb0b7a34ec5bb88cb118a233c4378851112613d4279857f0b0212cc2338b65007a0eac0a483cd10ae214c40788610fde263c221871d04262932023c04701260d4c40d86a7005a25c426589730b7a266c447841710d62144298499b86a600b44b888670a6316040788abb1532442220bc3530d4e206c0168971099625cc2de8b650a62410420b88e88a6313d44cd8920808f206c04986a7005a25c426589730b7a34ec46588c5119e21bc5748851112616045b290dd134e1fd402389a5153214c24d2c6770d4e206c016897112e6410414589a51ae20ea42338856934f437433b881b012600b44b88d3b119e224c4b986a70b7a2d944658ae910de2a642989041133e269647786071305267e07a8cbb1d8514c649385311245024e04990dc82c30c0c130409382c2206c016897112e641a45b4830f062623a44908093208212464bc886f1196387a1c6c4f302a2384a130c4ef0ef208d20e1ce41054a070a0a9ca7910a21e843ce82610afe16040a984910719265e46e889316ca260c2968922931f00f408e80f8930b065481f4093805a1dac049495986ea24a24a2c987173a26a24a1c5fb172a320a0d7ce410d4a06ba3f3c13903090f1e43b8ae914fe23645ac84f5078e1f9a329cf091726194c5b5493f97023382498caa5207d091e0d88b73048e40b2001c003008519667b386588bbb15742ee4929805a1cb43b586930d22100c1ff903f055f09ac157492596d237bc8b8491f880a1ee47b28fe11e121eb48718012922f063c0f249158726328a489c76f1d211c5e4f489e313ba19ac38b8a4c921721e43d944e589ca37a2484c3b70cfd0a7614e8e34920734443f248a19d2242f244bc76b0e5a217450e86910d26314477686df112e1b9c7a88ef51efa078a2bbc6ed1142232c2bb4901826a2d1a479c1510d0123c646f839315762cc455348c9837229f441a868308ea10a403b48878626484c0ec8f610522476c00a80d3159e1ebc178472b8086137494d45e59dc64352124c5e50bc617543b48f430e562b42104c011062e221c5c24207840e0924104471b843e36fa356c7730542320426d908a835f2dc40d74431862639043568b710e350f5e26d85491bce23042f7422f8f6a))) (q (ReplayFast.packedGroup 6 0x24c3b0804f1ec201940778971008603b40018953011a15f446b812583962482046c7151a361a4c04681f70d0103be3bc80170ac61ee404984ef00ca013c7b0897f17a215d42d980eb09260494899877d17221ba44bc80ef10fd049600b87b90ef213bc0498563009e01942d98bd11242132c3b082f5119621bc4198125050e23a4933806914ad049600b87b90ac6024c277804f1ec224ea075c92111d216cc4b787df1275024e3bc84ef002e1ee42b1806512421de427780170f72158c03280932212254c6098e6f11d20a2403489751ec21bd41018810812713bc00b8563012603b44b885b325a63ac44658ae91cde03aa07ec5710dbe3aec10540eb802e1ee44bf84ef1ec20602049c017012643742b184050a0225245a890ac81a3079c0f488b304e6328a049c77909de005c04980eb21ba158c3dc840505562da428090a3063e0fa40688b0081d71de427780170126437420282ab16d22b2c34b831f0e5e171470140938ac61ee4032ca7d01f9011e075823e802f011c049855100ca29f400b927c81df43047d340a392a20d3a023c96f02ea25cc40d802d12e2011c00b80ef12a6028c092897502c2294c1478ec111ed0496032831902ea011c00b81b91475028e0ba812512e6206c0168971008e005c35380ef12a6132c0ae80a30ed605445c788f282eb05d4092415d82c2057447b8a5313a105864a38a5311c905761478ec111ea244446886f281df03bc092c6a7002e25cc2de904312dd03be032881b064e1a9c1568047005a25c426589730b7a13bc0ae884901de13cc6a0887715d22a74448812521021df42338f3482bb0574032881b05361dbc02386a7005a25c426589730b7a13bc8a1819702ea05840ee84f500be0b3c6df82d31bde009410f82510dc63bb433c41dd808e206c016897112e621ac437884d11963b94045419789de206c01680650ede450c0ae87790536011c00b86a70bd225cc4248151175231440b092c50dbe009c4848e8900a2040c0198b6e82bb019440d829b0ede011c00b86a7005a25cc277815d22861cd43998037072e065c42481511752058433f8b7f077202ca0cbc81b02ba1cd43998037072e13bc01680650ede450c14d80470d4e25cc0ba8161189e0d240cb871a82c313bc2de835302c21e020cbc7e7253e05bc05d90d482eb2124032415d80ca2124032881b0536005c0168971099625cc2de80ef09ea017c0ae831905a206e486e415d903600b44b884cb09de25cc2de806501de13d402f84f307861dbc35380130f5e45ac8888be7234621dc44781498c8a25bc2588b4f01e903be27786a7008e07ba051c96f127623a44bc9269167501960328920812b0bdc482406580ca024e8c0809280cb024c0328047103600b44b884cb12e616f45b482f5012a0c7c0f6893b050e028c4658c490efa23a43ed843f0dee08ea051c81b005a25c426589730b7a13bc5b3409597a23afa049c01712ed019600b881b005a25c44b986a7014603040498b0b15da132c2de806511962314467886f15d2214444984f51ae234cc6bb857f0b022d9432383a9012a052c3fb864d199e263a04ac0f51a660ecc4cf40659dca27443ee8064812725bc00b8977124225cc05186a7103600b44b887dd0cee030440d802d12e225cc032c4cb0b7a019453f8a9d10ce2d0c2798a8305ca15fc1d58d610799019626585bd10ee223c03284f510de232c0928a8310c501962de888f0c8e21dc6bb814b01ea0fd4035806510c605d41af8819029219bc3e4408b8de626aa00bc09503ba005c277808b0d4e011c40d89730b7a065c016876b0e5a024c0774095903605740ee801709de022c3538047005a25c426589730b7a02541e184f303df356c43540958d0606cc77d83ed012a25ba0eec01701161a9c02389730b7a1de40ee88c90e8d077640d8375002e13bc04586a7008e25cc2de81979786058698d88ca82bb005c04580a38d4e011c4b985bd0e8d022e045881b01ce028c11f40e78aa210145a8853b0f5a33ea051c08b014610145a881ee8147022c40d8375002e00b44b884cb12e616f42778779002a482441a90a71f4e028c5f1840b07820f0c24884f28147011c101881b005a0982045c047002e004c2948551080a3c5a00bc81b002e212404581fd07cd022e00b8bd1002e039c35389731036011c4ac8849011600b44b884cb0b7a13bc07787370e7200dc0b08efb07fe1afc0519109226623144288b770b0205c40ae4161903613bc023808b002e039c07787370e7200dc3538973109200b44b884cb0b7a2e647488759221244cc734896f1196231434b8ae910a20fb45bb851f0b0205c4047815d81e215ba077c02d12161a4c0f18e691cfd039e35389731036005c42485bd0ede1e9c348913307da25bc4658ae901e9005e40d801701ce1d4c2aa841f0e721a4c6bd87a903ba14f2073c81b002e1dac4b9802d12e2132c2de912f12de232c57487a7184a182a00bc81b0116011c016801706ea1cb442e86910d261c640738d7b1952347432440e7921616d200bc9730b7a005c95f86a7047e25bc5ef8812802f022c277801701ce20043fc8b291619039e023881b09de242c11f86910d263c3c2784017903625cc2de87370e721eb401b801702e205740ad80e70d4e191c89d888e81cf25cc045881b0b7a13bc2aa8801083e1fe42a0875705ea) (q (ReplayFast.packedGroup 6 0xf7c79b868304da2abc3498beb0eae2b4c06680d900fe448c2928fd511b503663ab8ad304820f7c79b868304da2abc27f80cd05c2017c5f588950c621d4c0098e831ade10d409f834f151a03643dd832481b30bd43748cf881af023c54040cd89fe09041ef868304da22543ab8753033a2b4c06681e70e0a09cc0098d6f0f360cdc08083510f6e2f64490805f20f20acc5208d62819b13fc02f824107be1a0c136889509ba1d5c3a9819d15a61ba406680df0026037460c807f0202149418040cd84da0904569812d0f722ae406b831f01ba036406682290a4904b61ef8f3704821a0c1368aaf0d2604b427f805f17d6137431887570ea62b4c374833702020d7c06b85252036170c8a8907081af13fc12083df1e6e1a0c1368aaf0d262fac26d84dd0c622b4c3a091d3085e190474184fb01ae305a1afc05f07be1a0c44a8f37155e067456986e9125221cc8e9842f1d062c6421a80d70602189460b4301866e0c041af894d137e272c4f1893318620a1c50482b286bf1d7446388b906a62a741a4888886030cdc4a789e9126a24641438a8519fd040627f805f04820f7c79b868304da2abc3498beb066e1d4c56986e9142a09d418084350026079c03f85250e820e5c4be81010ae50c060af816517da225458c825d069e15bc1cf42e1968a0f7c79b868315a607640ef8aaf0c622df4779855f00260b84041800d079e009a170c3831b8509b61ef826d0c610b2637286e121d6357a15bc16b1fad0a963188814852b1dcc02e8d531bea48344f68675044a00da148ca9b09b615245248bc10a2509ce18f8ab884c31e0c130427193d2253c18088fc84c3115c3b88e2f144a325c1da84eb006d01de55689f508fe09845e5856700ee25ea130c1b9154612e48ca425185ea3d7c39f830884772434016891a8427000417d8a8683ff15340ff420b9f0626520ffc405169214047d380890a7d07c639a8ca883df06f453741e9850e07c20f3caa300fe1baa0eecf43159a1a6410b41c9887616c42bf41b7836e29ba0cbc5c11da505ee86e80ef12ee1de40bd897f005a25c44b984cf032e000c4b689730aba15244b586a719d625ba0cbc77901de25cc0bd897f005a133c4b88977000625b40cb86a712de33ac4b585dd07be2b4c79b811725e5065e0bd897f01de065c4bb800312da0f7c8c04197800625b426d802d0ef2143c97883d682f71de407790f282a715647b087b90cb22ae2077c977007615640778f611d7d03be49d80ef120a0bdc4bb81c9050e1ee44bf803b0ab20ab43bc90dd1a3e0284633895306fa03ac4b88153022e1dcc0ba8631117621fc30d83d90bbe3be4342821f233a1b84875811282eb1dcc1138c0d18e60af20aec9fd10fd03be49d8287007615643dc897f055a437473880ef040625e4376815312e23694075805f08d1054e4bc8d1f12ee0574304815312dd057637683cb19be2de42bd88d682a719ac2fa860f0c1a15dc5cf889b0fee0fb434684d709b22842077c117005103ae2ac85cb24f61dd426e86c51c2a3a4490640658ee64baa01dc00312d9005e01d82da8007000c11f8065000603bc0a984ef0ef201dc87b8efb09e206ec00b90fd066a1ee44bf80eb0a9e43b41bf84991f4e023416482c50eb205744b884cb0b6605d432a8953179e24ec1478a9114fe2a7415b41759f4e1de43bb8175182a46c42fa80f10b0220b4467912e82eb07cc76a8d2502c3285468e834c82bb153c3858ac10c2e45e2075c96f002e1ee4077800300ca43f4277877900ee0cd44bf84c901d625c4076870b12a62f3c68d8bf11276236446b828f107a2a743fb881f24c20e04339867101321f22075c4c9002e1ee4077806502a625fc2d980eb0c1238cc14d8c8c81df019400b90fd00ca0c3c3bc84ef002e1ee40a9876125ae43b432b815d12e21c24077896e82bb0c3c852829901da2ce492b90a70b3903be032830f0532005c3dc897f0b6603bc3048e3310ee1e846d68dae82a713bc0328779000601dc84e40ef80ca29fc54e89ce81d7005c3dc84ef00ca000c87b877900ee25fc26585b31c6615f438a82930d26078c138826b17f22f3c3c3408d8c3e2cfa032c065000608fa032c003002e01944b880eb15d6023407789771242054c64940ef811a03bc00180eb002e153c57582030c6601944b885b30f7225fc033815d0d02254c8998bd9179e06744428a9d15222472046c01701d6153c07784ef02c21d84001920915d618cc03289710a02400c04684f10d1e06740ba85d31daa29ca0bac5b309de44bc0ba891d02a623920bac8cb1066080c490828724cd058600180eb002e153c57580ef177105763dc80670ee621fc0bd8c3881d703bc032897101d605744b740eb802e1ee44bf8e4f01d505760778065000613bc5e9800312e2005c3dc897f12ee2e744b540ef80ca25c400180ef0c66248400b87b90a9e3d84469897f0142254c1508ba911d2054e03489790dda38c2077c01711a60b5c032897100061ee44bf80ef173625ac4b78b9d12ed03be0328303124225c42d984cb002e1ee44bf80ef11d225bc3048b2b02a621aa077c4ef0ef20c9c11a4065802e13bc03280ed0127254c3dc928c811b1a4c34881f709e1019627780ed002e44244a980030e16010c3dc897f0526019446b8b9b225901963bc8a9d03963732001c77909de005c3dc897f0ac6) (ReplayFast.packedGroup 6 0x243c35a8986872322444468ae914f23104613879c870f26a44d589950c8621b44c1433381da04444b8837d07220e4c50a897f0e5e1a441f689f112dd0ba62d48972839f1da4121806101da1612088c7b5039e090c45381108577132c2fd8ac91246215447541cf80c2073c15586a0849716a44b641cf8486044615d8e4a80c303b418981cf02921de412187691b46096c1c387b500c204440f58b69257e005412591970f2e008475d8e4484970dac1258e44822305243bc838701da1ed4030876905420ba419983cf22ea44440888c0900ad0f3e0a482e917a20ccc6dd808f0ef2368c12d838701da1ed40308f6112da1da412181cf062625c415083d706fa397c626834b04fe39147a18a2b085210ac1e790af006e113405743d792fe40cc53888d911ba26a44d683b391260eca199c14905d22f443bc8da304b60e1c3da80ed195e01847b0897112da132c4bf8243039e0c4c15082ed06fa0e4481984450306236446b886f10ce293c19983cf143e28ac1eb84f50b02017c078814487af1a7445743cf8ed21e5c1b58f430496391425d8449085242ba199c77906650ba60a487791b46096c1c387b501da32bc0308f6112da25fc12181cf06260a842b682e905da0f3c199c111066619fa174c7690ef20a840698f9d03a20ba4626827f1c8a044405243cf92e20c4c176837d20662364574922b176e0a362d4869d13150a2e38490fe829300ec4be406192e225fc3bc82430ed2368c2f683cf0cee3d840f59111195e18dc38483cb051625b446e889311ae219c46c8ae910de073c4b885a90b0215fc2798645132e03c421b83c3096201840a48427095d0a2e1e588d710ce2364574886f0ef2368c49589c7139226644a289a91a72072420c8bd101ea0a34145910b07ea215a1e7c7791b4625cc4b6897f12e217ec3bc8a3312ee16a43ce88d911ba224c5b283b30d3a26221d9c97f0b5217ec1898bd116d2191c4b78d2924e50e760018a330542368c4b8839d0c0e0aac65783b306263dcc1e6c08f19ce25ba1d9c0031466368c0098973075725bc2d48dcf11b223744378ae911262d641e18148873b13bc001897d047e0a843b482430eb23a2c04382bb2222202a051c0a306910e362878ad90a290e164ba8a5112f10e0e6e7896e8703248435e896c865f30bc37286e11116129c36342ef85320bbc72c8d46807f145419783e10cfa479200bc03f002d0d7e1868299097214144b2434f8a8e121a15fcf79057e459a19bc4e522390c1614d830d0726141455d8b4705d90b863c882e086031e5c170cc7b043e178a160cfa7044e41b2124c5e704910a9e6068f8b02ce09ce09a80b884e3087c2f0426d9bf60f8434281b30596209212fc2d3059e0a740dc8631222508de318823705490906186884f253e34fa11ac2a10d8e08a64808350841318c401183e10a2a39446b782c10695079e143825e833f089410f85c9006e11246f283048327157c10486d882e718943e34127862e212a080c9010691037e1539200819b29942028fa70a8503161018234805f2b4c1ef86e9019a1b3c7f98ef30aba157c06c89f51e7a040437d8525024e037c03c80c5005e0df40c9872d17c63154348402f95a6040437d80cd1de615747f987bd15a60404066802f01b23cf4615876b0e5a3ccc6f08b0504821b440cf4127820203640668ad300f63e2456740dd81ba0d32080c0cd1de6157408080df17c63fcc1ef8f3701b22b4c78e80c51e7a01e43b687bc81bf0f7c06c868307fe037c0fc86968203036456983df1e6e3c740628f3d019a05cc080812702e60dcc0668ef30abe0f7c06c89f515a63cdc78e80c51ade017c2ae8ff30d9e1ba4513876d0b3a1ddc41b893b045225f20b9c0d907be27d479e8ad31e6e3c74062817303cd090606c83df0d060ffc06f81f90d29049e06c83df13ea3cf45698f371e3a03140b9812703cd05ce03d8e1a824f036456983df1e6e3c740628f3d019a049c080c02323a601e43b38101204d049e0668ef30abe0f7c06c89f515a63cdc78e80c500be07b42ae8ff30d9e1a0c0ce86e90832009c3b6812708c2282c5ec87bd005a24ec11489e9126a26cc47e89cd12ce27041f989f91512134404b880702e60d541c242298452232c444422995d21f6411489f9136226fc4e5859311f508a63ae857283cf03343ac41938b4e175c6578f3104e21df4096c8cb118a20f453c87a10b21040676c845c81bb347411540d9819a3bcc2af801307be3cdc3418ad301be036455185e30a2a01e40c98fcb019a3bcc2ae8ff30f8903660668ef30aba3fcc06c8b1501ba30ac3de40df819a3fcc1ef8ad30f0a409c24d8bac81bb0f7c34181b3019a3cdc5698f1d23a614545139027001903660668ef30abe0f7c79b868315a62abc67e819301b23c748e9849481b303345698f890d2503361ef8f370d062b4c120826d09ba2abc44a86930e2a033406c86eb0a2e3be478e84810bde1cb406e40d981b209041ef8f370d0609b455786970aba0cdc2af855707da24ec4bd84dd098e2afc3ae88b7109a14742918097108103763ab87530dd2169c77c8749026e1b04002834f12d22de44b340d98eae0b84066824104da036400980dd0aba0c9206ec3df1e6e1bac28b8ef901bd0366066824107be3cdc341826d155e1a4c5698d8d0abe1bac28b8ef91e3a1cb43de40cd8482))))) (q (q (q (ReplayFast.packedGroup 6 0xed420480150a1e483c3af82010d41019e03186db025a37d43b988b110f6102403390dc8263143c461848108e61b7a096c01f19461dcc45d409589a2394c290405d844a087c3b9805d1eda3cb401b84a50cea168c1a28e3880c7007c651877300c602546628df4812b1dcc640920d13d9018e00f8ca30ee6018c04a811b990201341a84095812a018c00f8ca30c621dcc14d8df50dce0edc28785611ca235bc629409580c625c400f87730b4e374c286811b004e31ec1298a1f0a4a0d241a6897d0bde0a6c5a38d6f0f721b9c2848a97079a25fa031c09500c6046e24084730dc5018e00f8773012a374c0314095803e328c31887730a2214542ae8a292295018e00f8ca30c621dcc43f8f0b1162145428985590bdd007e3b9801f068222ec00f83430ee63a4426e83411902254401188ff02ca0184124903f0c922a943da8130803f0df43b980611276018c171801f1d22089c81484db0122046c15e8dff1cc240c4836802508e211bc38a8a4b006e40e40af8c7312fe0ccc6578d490e861e9433f88d9107a04b40c781c712420a1c04a82d8825b1dcc74884db001628140e9840f200e037c2ae8be48237007c8148a2b0dd20d4c3b98e9109b6089c00582e300c60df4954811b025a40e4399864902634be40a888bd112d04b64be86a7183a25fa08dc01f205228ac17192a9027e04c463980630122089c005877300c21ee42ac8aa50a2e116481f895504920ccc87592f90982107450280d88123089c3a4868a803f018c3b98061070a320419f801f0742092437383b70776114c6f38f652072193c31e401f8ee60e14640833f066218c4171806312e20df409687bb0f6a32bc4bf87a111ae219c048801f0b4e1e440b686e4803f1eec3da897f00c21e8446b886711b220f4419877319020a141d3893b064e465c566814506ee017c1018973003e248415882b3047205b43738715023625ba0b6c4370bf215fa048c15f230a15840c1401f823205141bb805f040625cc32d82db124216ac15881a1056608e400f87d101320244477412d8ee60e14640833f0c620b8c031897106fa01844be83cf0dce1b9438a82490dd200cc0af816d072e25fc096817911ae2a748db85a70a1e0f441ea84c1066602ca1e7c97d0ee60e14640833f0c620b8c031897106fa0edc229903912fe04b461a88c10b4e25c41e6c437144e25d44b786f509a218246d4412d80c225fc4be8773064e15642b086a7025a02cc37489730dc216b4490871512de239c08d439d8f6a0e3e0e7897c870b18c443f436d8a923aaa171c06312e2090c4be877306fa018431484c70c62136c1ed902906a637ec1b389410e2a292c124815f072e25fc3cf88d7153a219c171868b1bfe09b421b846f06661a9c2bf8c0111a90cce2ac866085c72b544be4249941e2e92031c77309ba01740168061174a220c3b984dd1e5a47ac43f406180c230f4031408d804204d4171406380c20db4199808d0ede0e4c3dc806105420924411838500c60e3c1c88abb104e04dc05c439182860dea1c7c08d07260a84726824b154d0e16606822714c10cce04683930ede0a843da8333070a24546068f8b044e283c09a8fff154e05d69548174870b01841b6c08d0ede0a8445d4333811a1dbc03082a1117602343da876f07260a84031833305e605fc61489af026a209c05c4333811a1ed43b7839300c20a841258e871c9a0c545ad833317ae02b2199d24d02d63df2125c76f032a30a44808af880c702343b787b900c625f41c9806105422fbc0ef8e911d1e3a1c7268f3b062a08d440b820d03220d4c9038681208e23344518384822f29444ba408d80c20a84046897d0ed2045c45d40758c62158403a41c59ce210c208dc5fb09a2373c46e882d0afe16044498ce70c8e191408d8ccd08c634f208bc08d12fa1da403082a10016092408b875909b607142ee9068838b00bc3784117822e0184046897d25a601541898d8d0545063e06f92cd038a00848cb411783be0744350808d1b460184150897d1eb6136c31b8195031e077c124800b0ed2045c2ee8f470bda104c3c987050d8e131422f84ae848f04cc09b8bd6822f01841508773022e22ec11382c8839f05ec490411191b22ba46bb896e816730844b9408d8ef21f0c4b880b3022225d403087790ab23d844bf802f0ec2363454c86c9087a023485d81e103be0b9c45483d9039e14442d38152839f35bc1238079039e1a02123cc4b240e0d320e7c895233e0d320a9c97912de182461b408d80c2156454c8f61005e1b244508d8d05422e0c04685012006108c1c790170af20bcc12380888223044403085591ec2054c84e411192ea02ce03085591ec23292030c1490ef2368c4b9896d022202cc3bc8da300c6090c03080ed12e216a40e787b512fe32bc3ce8977159225bc34e852d132e013c49641cf816603b43da839d12fd02ce07681110ef2368c0308971039e02cc12586070f6a25fc657801312e625b468f83aa8497018458640b3839e03b408887791b461da44b882a10eb22e6419987b512fe18dc125860701661c541e687791b460a843b4875901da04445cc83330f6a18dc0e7897f0496181c059872f00c2004c17682f30d1e1d7c29740b38ed20a846bc8691160a0ffc0598057069605bc1b6818484971de46d180ed00c225c43cc8caf070e0e446b988af0496) (ReplayFast.packedGroup 6 0x131c26e89710c6230347c5813501e202ac02e87b5143e25fc3608dff02f210dc6c188d680bb007c024863109ba017400f80490c6230346fd80ab09ba3e2c048813500c6018405d852508fe1f0c39680e30a2e0b2c06f8a7d01a1038e318855d09fe151458640bb803e01243188c0d06ca02ac03386a709ba25c47c58135017200cc078809109be1d5c26380611bfe09b421b858711022ba405d855d0ac213fc3af840f0a8a0b44723869701c625ba05dc01f009218c47c584dd1bfe303409a80b900662e1c04882c70a2d02ae00f80490c623e2c26e8c0d026a02e40ad8091054e15643dd866100ba37ec23d846f1bfd01767c58c0d026a05d2024c87f0156007c3b98c81068a02ec37283b70092374c6b6404981561dcc640834501761b941db844d086e3a4402e829b01e201241c6897100ce018c38a85a70bde1ed44bf8caf0b0637ac3ce404981561dcc640834501761b941db829b0ab2144c02f80491ca102ee055877319020d1403380630e2a007c37480fd1ba6120450f80bb12fa169c08d87b91aae25fc10a8b788177007c055877319020d1407e8dd30536287c24086e900ce018c38a805f1ca2143408d927b0175046e4be85a70d4e17bc5bc817681fb1dcc640829b015603f428a850f02662b6207ec3d107b208fa055c77300c6007c43f8c81053602ac36a834d04a61d2451580fd07aa0f6438940fd8a2a143c09f8ad881571dcc00f887f19023a44055811b023e144c28a81390ab2158407e411f87aa04b401340fd8aba01744b880670d4e01843b9849f1902018c38a801f0b4e141c2f7867f089a43d443d83ed09561054396897f01fa05c43ce88d911ba2ba44498c410c8e26a208dc7731d22007c031887f00ba25c40558c8105360a141d3806700c2017c7288561009205744be86a70236059410f86dd004e11841ea887b0a1e19fc2d3811f0e5a04c208fc3ed0e2a25fc49d84d112fa1e7446c88d716f22b1c57487f710ce08f44ba85270b0219a404c811f144105963b9834d0dca29841db850e80bb0174511415d93ce04e63ca85e3043e0d3208dc06712dd01263b98c8100ce018c38a8049017725bc4b887b912fe1824550829b050a018449d89211ce22284482897505ee2eba055c773003e018c43f8e9100ce1c54030893b015604fc0a0807f02720d3414a849f044a1b7405d83d107b2142c08d87b912fe04f401b816f0bea1e7446c896f0cf623a20a8c2dd260225ba09ec4ad0942198208dc29f01fb1a9c38a893b12fe18dc0b780370e5e1e743548b0b0d3e1f5205dc773003e018c43f8c8100ce21ec46084ab0ab2157420a80370e5a05b2055c01f00c621fc3b980ab076e1b746e9851481571dcc43f8c81053602ac3da8109071d02ae0338061003e018c43f87730156158424f85591d221b9402e897119020ce487a871512fe18dc65780bb0f2e05144be81710f3a059446e40bb8a0e04f443d816f14a902ae3b98e91003e018c43f86e500ba43d401080670e2a2304288815d07a2169c77c813d0d4e02ac14f897f0c6e05bc01b872f0f3a260495240ab80ce018405d8e711619019e031877300c2136c03380fd10fe136c2a488c10042008c1e883d9076e0ed423b90f50a7e14ec2b5807f1f1a1fa405584ad0c7903f626d887f0ee6136c03380fd004e0db464083d5089a0a6c43d867f1ca20ff420592bf161103f6033877309b63a442a4801f043e03f42878bd7023604b66fa83b7216503f600f84db0a92019c07e836b043e00943b9812d07de37d48598a23077617bc327853a825b007c26d854900ce03f419d8ba881fb087c3b98349069a37d48598a230776154a033c77309b63a442a48063003e041436a86d31ede22ec314887f069a019c0138a1f0a4a25f407e812d10f6102c098c17b15d904b62a484db07a20ed41a3853b0b1a208a07ec54909b6143c1e883b5068e14ec0f887c280cf00846e985ea80c7007c3b98061194618c4031821f044a04b46fa80670a9203f4082802711820f441ec83b50a7e14ec23b816b257e3f1c584410589022b6a07ec6df140e1134460802680cf018c09683391bea0a6c3b980670dbe0eec07e897d0d22073a07ec7730601019e031812d068a37d400f8ca300ba0894318877300c2019c01b80fd076a04143dd87b505c2287c31b851502a204e424f816e820b04b46fa80fd076a018c1128067006e0d1414d801f1946017410f86310ee6018409885150a1e15642ae8561082a127c72887e702de008c31b8375020a1c4a098c12d1bea03f41da8063044a019c01b83450536007c651805d043e18c43b980611df2120409880270aba158409e8415093e05bc31b8375020a4a0207ec0630db604b46fa877319b21d2c1e880fd0bb105b631b816e82cb224c561897281fb04b46fa80630db6336410f874b07aa009c1e8822500ce00dc1a2829b003e328c02e86310ee601843dd87b505c218dc0a8849f002a05bc09c85110ebe03f48f786a082a315844f3406780ce04b46fa829b00c6087c00f8ca30c6205441da84090a2a178c1c7415180c61b6c0968df5003e328c02e877319b21d2c1e883d502a21de42ec415192fa368c3da863720f9019e03186db025a37d414d801f19460174112821f0c621dcc03080670f761ed417086fb143e1c0413f86370ae201fc0a8874b095e0f44262415187f6)) (q (ReplayFast.packedGroup 6 0x22a446c85a70b6e16e41ec8833107a37d403a87e30b5e481c44587530a22017c4b784d112420a1c72b82b30fee24144bc80990ce2068a048c01f0f7200243ba84dd0b9649ec7488615021618641da90a280cf007c0048243053625f403380bb01222e344b840bb8dd22c0c558409180ce1ee44bf801f04860024149855912fa0ab4193809122d2235c54e8b790b6e16e4055876116062c3c34183e10e1e1dfc119836281570124969409180ce1ee44bf801f0d1217d43048d9912de007c033855900c2122c26d822314ba3d941a38fd103e63fc47cb822d16060d94619408b8bb61622033c2430f860124294897304860024016897112fa018400f848b127600bc3eb8ab11f2221dc49e405d8b2623a2024c01f009211d48ab823e8093007c02e804900ce2ccc00f854909b639c40048061002a1f0c1a3822303ae00a40828087849a1c3a033c01f0092136c738876f0f72247c7488067047d012602e801f1ce201841018009127601243dc855912fe0a4c043817911b220f4048802f0052005435d91d31f2e09340e3808a8123018402487b912fe002400f8293010e05e446b8a9d00ba25f4558877f06a602443a987570c62165c0e982211ed5024603080490f7225fc004801f0526021c0bc88d7153a01744be8ab10efe0d4c5e185a711b22ba441e89710ab239c4101893b0a22143c6b7896f09a218240558edf01220ed4348813d1e7d02ae019803121463dac1f681c70a4e054404b8a468123024401a816081231ee400480611ed600dc1d281d30f1e037401283e4810f007c00480eb04d1012602e8059003e39c4030893b00ba25f40048971010e2ac405988cb15d2012449589270b26238a024c0611276007c738805d12fa00244b88ab1016602440e388cb15d21a9c4b784d10d2e0fb4024852681230024030893b12fa25c455880b31196080c490883d1cae012602491011351022e3d18150810f007c01784f90d76019e02e801f1ce200243e1876f17c6372c5d1867f085e40e424092070411017600f8e7100c2080c004893b00a61eec02a82930f6a25fc0bc88d9107a24841438151038e017401786930d2e3a7c00a86bb20ae407c3af8aee80bb018449d87b512fe0024149805302f223644b9892100930a1c5748971011625bc26885930fee199447c401f92da000c4be87b5003e25fc4b6800312fa368c0768971001225cc48280630bf61ac48b4897511ba021c12a401f80c225fc004896d000625f414982431b4603b44b8801f03d615f465780630121007e4b6800312fa018449d80090486368c0768971099624844bc8063047e25d41438bd10cca1f6c47440098012007c6d14009801225f400fc003003e25b2004c01f00ba1ed44bf806100ce01247d380090ee602ac068879704b602ec46c88dd11263d6c43f828508a203b44fd897312ee2d943fb896b0cc6038e453897481a301740248fa7001221fc7a18773089a2e247ad40bb9f4e44ac3ce88470e2a21fc0f18fb68157378c00f80ed15cd019e00f80ed00c625c202ec01f01da25c402e806385d225b202ec063003e03b43848009048625c43b9806100ba096c3cb8f430f6a25fc048857d22561c5403386de8123018446e889312da25cc3a38b6517a225aa033c437089a11242bf886711ae15f459b896d0e8e2f44207405d8f6a007c076897112fe018449d8067050e0174031870900120c9c4b6896f12e625dc4828599012221dc46b8bff184e15f2048ca7f10fa2d642df83c3075a19fc4ba86b5078e3342033c24312410176031801f01da090c030892112760a1c3da805c80c7007c076822e80bb1a244b8897f012219b446b912a8013012437d801f00ce37d405d80671bea0e9c142801f01da1ed403086fb1456090c3b986d30daa018c415800900ba1d5c2058d8925461d2a004c061003e03b412187b500ce37d41d380630daa1b4c38a828512e225fc3c880491456287c37d8caf012215f439888d9006e2ba407f834d02be051400480ab07da0ffc620838681571d2c9518bd11df5018e1428757006612b4255872f00c60242033c7b514561dcc03080670daa2fea033c0491456287c3b987591f4e1ed437d8243003e03b40308067154a02ac081834a80cf1e4450f86fb1456012400f877300ce089401b80ff017637d443f834b00a2280a05dc7b5048603b403080ab1f4e3d6c1428d7b00bb25c44bf805d225623644b68971099649543fb40ab874e24ec0558091050e44f434e892e81571a441ff823e812332bc384897f127617cc895820311b221bc41e8ae9149e25bc0a8852107ee28fa033c01f01da25c43da897f00c224ec3c886fb143e28ac1218773207e20ac3738437077e0eec7ad828500ce0d3407880ff20fe00dc3848caf04ae161c440886715d21fdc46b857d0f4225d4390838b12da25bc4b98a0d1a6202643334067850a03b4030834100ce057c5ea814500121a442f94067850a2b1434d80630be6060c004814480c714ec2a185551639012600f80ed0ee601840058227009228ac50f8c0d205203fc3da82491261012600f80ed12e21ed44bf804900bb17ec4b94049803e03b44b882270ee61ed44bf8dff086e3a448368e611732131c121874d11ae219c2c380f11f1640c45258bed0e8601240d485511d1901262aa92bf0a821014294401f803e018c38a80670092) (q (ReplayFast.packedGroup 6 0x1f406d811502dd01863da8299010a45d44bf8009003601844b840858f6a25fc02385190012006c4b88b99010a01861498dcf19ce23640478ae9154e31046db8060810b39043a9829910920c6c004862f114a01f40398a1f077e3bdc5df836f1681006e01680851092006c03a873d010d006e016801d0f8601140e6802d12fe00244a9801d1912237444988d915d221bc02380851092014c89b801b098e412428e83ed229d006e029876710922ed43ac8f7908ae022c7fe801b0b4e28b43ca909923ee2082045c5191df61f041f684bd01ea169c84c4085805a01244bf8045039a00244a9807501160214644408b89fa021e3b38b7c810b23645748519008e01140e69318809325fc022800912a60bd418d830f12764c0449f4047808e00b400e84dd0012122c0248771176a1d647bc80850baa1f0a042c4570ee213746be8260809300740424047891601144b88047009224ec043847501b20624270896a810f012449d89710012122c0228953010e1ed44bf8afb00ba2362043c049127625c4245804512fa16b475888cb00bb2ba402e4075803a1f0a024c0470916146400e829914ce18c46698c2b0eca1f0a023c48b0092011c352830f157214a2023c00900ea01140e68975127625c44a988e9008e25e203ac47501b214a2030c3ed2145012628c87ed00924c0449d403f8a062c5c3ac803f1ef20b0c817404992e201146bb887715d22a7446c829312f2373c4bf87b5186225f2023c4d11cc5006e004801a808b25cc00ecda3000600744b640298012254c49d828f19ca3384470896e803b156400489531b461ee44bf8047003a00a47b08e7112762f3c5ec820312de3d4c0928a908053156453e401d8ab2011c53e80470ab21ee44bf8da30012254c00e8075038a1d84738893b179e2f6417a80291ce2156426e8da50b9601146b783570ee203ec269401d808e15643dc897f1b4600244a98f611ce224ec5e78bd904060074014c9711b36236446b883d039628d4471401d8ab23d8449d8e711b461de43dc897f0b9649ec6c2801d07c200542ca829318ce071c0438028808f011c0248970808f241403080470ab21ee44bf800912a61374045896f014224841d18fd1153223a44e9893b05fa25e2045c55924f60f842e58e151b4a13740048aeb0c2e0ca427481688093011c03085590012254c6d187790f7225fc2ba808b12de136c5758091179e0cd41d780a10092088c49087771fe1024626d85591b461de43dc800917060244490817b2006140484590170eee174c34940918ab22a62045c9050012254c30484d1224e0e8c4748875153224ea030cb0d008f011c17a8ab8808f2ae402380610ab200244a98da30f7225fc187831b1276022c4b7890511d20bf48928979107620f454e88d91d62315c64485a712e217d4579408b808e37bc030865321b901d66d180ef15d901862ac8da3183e00bc03a404989b6153c1a380471fa2274a023c0090125007e00f896f0f6a25f40bd8905008e248200fc6ab12d50026055897d0012014c4b8804912de134400f897712f2024435380611276022c14387b519be25fa055c08b003e05ea048c08b003e03bc6d1408b803e25dc490824312fa000c4b6906922ae3afa027c55d009d01fe0c888b480f31574266405980064912024c01f21ba012402c801f21390126024806680b3012402c806783d6052202ccb6900b20124030831f0486052202cc5551cde007c93e40498092002c1ec8059074639c467e405980920f6400f84db0a9223042898e5122ee210c148404989b6007c03080591d22210c024848b00ce02dc019816b08223d92033c54909b62912024c4db00b23a444218549003e01840248a4903161ffc05b404980b2019c0d891590436012400f80611ce222cc1a682530d01019e03384db0a92009c1f081050cfd019e26d80591d221dd44b88df51eb625f400f80611226210c0248549004223040c587ff016e3a8c03f8579093a2a941a681911716007c4bf800902f63b5c2614059809237d42a484db003e0024030805921aa3b541a785130a22019c01085d70286177c4b0849d006a08ac1d2834c80cf136c02c90d506da009c8d5805921aa019c90d80610fa6152400f805512fa35d403ac0ef1241019e6fa8775117501660248df50a92136c00f8a5d0a7e46c4254800d00f2104455c83df06b63f3402c8d4b104617bc23c810503dd01262a484db003e0124026911d069e2962024c24709b63a443ba8b470172059c52e401f80c2007c024806700ea1ba404580ab005e19fc34083e107b2225405184db0a9203441a6809116e61cec38885108123022c024806700ea1ba4055801f0d022254030802f0cfe0f6405180d1069a37d426d8f5b0122040c05d40d19c323aca05dc54909b62d1c0268a5d1aea193c28840a38b5e42ec3f181e2811702ac03a86e900ce012400f802f0cfe1a041f083d904ba093c0de8f430b5e0e445eb40758092007c0048075015600bc04889710526028c3b4876f12fa022c4bf40a38156007c0338049114200bc26d8ef111520f8403082af09be18c42d78757012201d400480bb0f6a474c90380a28177165c7a187c28123019c024801f0eea13744504075812225c4030893b0f7225fc004801f05261eec6d1855900ce0124055802f0ec20bd418f8539217605e40a981c7055e) (ReplayFast.packedGroup 6 0x12400b801d000625dc31f82bb073a25fa001c029000625f402481eb0626012c3da801a809701240e182ab0a5100a64b6804b005225b2024c04f003a00244a98049008625c4384805d0512011402c897f195e25b489589770b5223643fb866319aa25ba02cc04f008d0126027896d009e007403080170012000c4be8049062a01644bf803f03b23d845678073035e034c4ff82f107da12ac207837d06e6236c8448971195e27c41c340739ec2076418a84071d3e034c054917280930184027801d0ada3d84001804880c3013c01d897d0f6a25fc0048953002e2a4c893405d802e2482027c04b005300a47b19180809700a47b18e71002a25dc1898264805300a493e404992fa1ed401f4029805200fe0048953003a005c0024029802e00244a985290c0e036418187b512fa25d48e88920802f005c424804880372a6c02940178052005c00a8750802f00a4315801b12ee006c0258971007e005c350830f000625f44b88045003600745b487b5195e25fc89588d90766237200bc017009625c401f800312fa0a4c265801b16c20074004895312760a3c3fb88d9009e0c645b487b503f625fa027c01b0d41012e00b801b003a00244a9802d0b4225fc8ab8ab905ea0c3c49d8bcf051e25e4392913f18cd00fe01f8f1912d900fe2ba80170036007400480290632455c5b488ed0e1232dc8114029803649f200bc04f12da006c027804312e200a401f804b0292132c02285a90012254c49d828f0f6a25fc5e785fb18fa250c3d088d911ba21bc41e889309ea13cc4328ce1029a12cc00b80c3075a284447b40298036013c0218029007e012c0a4805d127625c4022801d0012254c17a896d0b52132c5b487b512fe32bc63e89750bfe0f1c331910c805300244a9804b12760a3c00d804f008625c402280610b52132c039803f002a013c00d80430096052400e826725ca1ed4657802880e725dc4b5929912e90186027896c8097012c00d804f00c2011c029c04312e20074031805280c3012c14c830f0036013c01f90a5222a0bbc81b814904ce45d4771805680a70114021897112fe17ec63b404b85320c3c004801b009e010c4b8803f008a00740a4876500a6017402587b512fe32bc8958111011e21c455381d51b6e04ac3ac8765088206d469682c90e023a24373404b8086450c0258b7c80bb00245de4053861e2da2027c0490aba2a6400d8049007e455c009804f00f2014c022897d00c200b44b885ad12de01744658eb080bb24ec02e804480c300743538028809f012426d9163009e3c64024404f807e01242ae807300c21dac3b28771009e25f2039cf79180e0ff416f8a6880c301242ae84db176a08dc00e8c8115ba014c0308823005a01d2030c0091e2a36fa029c00912a600fc0249157066a006c3da842112fd012600d9068805325fc0048bcf066a4bbc014403f863603dc01f80478f6a052201fc03f074625b4022801b12fe00fc42483a30e1625c42fd912b11ba224c024403f801225fc00d8045007e28c45e889710bf6014c64688d915d201840398801008d01ce0408545105218c48c14047808e25c2030c04512fe006c51889710bf62f4418d897d0ec2000c2aa85610515014e00d8a3112e22f444008d8d008f1c24022897f0bf644ac46c8ae921fe0a34915403f8636006c00e8009100200fc39580470eca03840309143143e325481b900d1c99011e4be8d8d007500fe01f897d0006122c4b6403f80122f3c49d801b1002254c4bf801d0636011407090330086236446e89710e1232bc437889318fa49c42ff85a916ca29c45a6864712d6023c02f81710ad203a200dc01b008e014c01f4061804201f425a40538e2a0a4c565876500122cdc6bd8693081a3de474a8985024100fe023801b003a002403081eb034e0dfc4928053007e43dc858876312fe01144b885fb0f3a2374449804912d900fe0f5837f0012069c2a484db007e3f2c3c4899280c3011c40080470fae08fa024c5a92171006e00d804912dd013e4bf8009008a25c42d685fb028d01264be800300920c6454d896c809314a400e8925008f25bc00dc04702921464023801d00c2006c80280770ada1db41b887b500920cb4027401b808e25b402380730a320184004801b12e21c2402281cd0b5225d40428def00261ed44bf8297078e0602042c01b12e2146402387091bc601142d481cd0a320f1c1d58c270a3901de3b087b5009101ce28c8047003625c402281cd12da16a485c889110de48747fa4061808e1464424801b12e201140e6800912a61d6c3da897f00c22f3c64489f111b2235c1f6886f108a021485184851db201cc5cc8efb00ee08fa039c0470a32212400d89710f6a25fc0048061179e27c41f6870912a601140e6893b18fa29c404d809907620c6c04387590f1a0b34167894b00be01cc1e083c309ee25b2043c00912a624ec1478849003625c4023875b0eaa3de48f783c100ee0fac55b92a308c21e5c1a98bf3065606343e880f3041e1fca042c849003625c43da897f008e007428c800900c22f3c538808f008a07344a98c8911ba224c043817111ae219c4f883ed0e120e7c31b87650116450c0428758811705c400e8ef10d221cbc701816f01e2018c2c04085863600247bc8efb14fa3ff434b86f9010a03940b781f9022a0dc416a40878c96191c2d49192810b)))) (q (q (ReplayFast.packedGroup 6 0x162030c59d12e101762d2897080b3076403d8b1b040e35245fa40018002097a02ac00120a1014e0008626809f00044ad404d80020c8a025c0010f89011e00089e2808700044f4403f800226c2014cca91f4e353c3d9401f80023d7c4bd401b87260a843b7802d005200c400d82f302fe09ac1a48351181604d4089401b805200d41c9876f005a08d41109121000225ec000801b005200b43b78035072608d41378f7d10f240d4328864f0bea09ac74382f5011e0a8400f830d14be205c1a98042803f0004014803f003600b43b78035072608d41378f7d10f240d4328864f0bea09ac74382f5011e0a8400f905506961e2c1a985110087306c4638019136500fe00d802d0ede00d41c9823504de3df41358e871a6e0c449694029854200b41c980290ede010c3ac801f005a00fc55d8047168d00fe1c98e5f062234dc7be871505ea0a84016876f007e083400d835322a600044f489e30dde2752023c0010726397c1888d371efa0a84016824b0ede00fc0c88163056a477409b903b0a5604f43e340439936010c080402987260a843b7802d05e6007c0ec81d11936209c605808d0225007e00081c100370e4c150876f003e0bcc00d8c2904f62aec1358c4b00fe39b434283b900b5006e1508393003e0bcc3b7801b032a09ac19e8c9a80370a841c9801f05da0bcc3b7801b04a61c3c23f802917de0764023868280530004016876f05420e4c1a88827005204d4089804d00b6006c129870f08fe4bcc1a9801f05da0bd44be85150095006e15083930ede0d4409a8353003e0bb417a82f312fa00b40278a4303b20c2c0e881f7104e0dec00d8687022600dc25684ab0786016c2a18049036e0004837875d11722a7435b8bdc809300b43cc8bfd00921d7445c8a9d0f0230fc05e404980020122027c2a107261dbc1a8801f05da00b402988270052013a029c2a10726007c3b782ed17de013e02386808093278c78f8bbb1341011e16288ac803f0e4c150876f005a007c1148348803f0004150802d0ede0e4c00f804304de09ac023834b06a63a1c17a8f7d0bea0864106808f12fa1e643e3864f0ca218840248f991bc20c443c587171a6e06945fe875d117222dc54e884d0f021484105404980020bd4016804923963854025c97b0eba22e454e84970f01012600082f50062023c01689711dc60c9443982a50e2e1d7445c88b7153a21343c08cb30415011e016876f05420e4c00f804304de3df402388790a6a1d62023c01f005a2d1c09b911d01e21dbc1508393008609ac74382f504de3df42fa89710f3219443108e1517fa00143ae88b910ce125c2c0404587721a12021cc9b045600845a3401f87260a843b7802d007e088400f403f9ffe00a200fc001054200b41c9824b1d0e0bd44be876f043600ac00f803f02c602d41a5914306a63be413686e9118e25ea01fc2a1005a0e4c1258e87003e0c343b78bb5005618947be8191043600dc05683950a5600ec7d48dfb027a11f4979868480772aec94f829c803f1dbc01586251efa086c150802d0726092c743803b0152033c06a801f006d00ee106802b0c4a098c7be819104360a84016839304963a1c17a897d007e493401d8395015900fe00082a1005a0e4c1258e87064a002c7c38737014e1a5c40b840f040a0e442128427056d00ee000871512f61d7445c8979113e2a740168971172216cc37686ca805700043e34029869209cc1a8401f827a0e440cc80b915750076370819f0dbd006e00081730f65005e000817310b900260ec807b16890016000897a80071efc000c00912a600740228017000624ec002892112de1a9c00d88e9012e17c44bf802d12e21ed46bb897d000221da00dc01b003e39c44b6401f800624ec022800512de00244a9801d003e25fc57d88dd1126006c00b892111ae2f444b584b70d4e192c065884511b22ba45e780c117b213246de8603005633045cb8355041e0caa00fc01b063a007c4b58ab9008d007e01687b5008a001425b801d0d4e005c490800912a625f42678122803700fc00d80050006005c022802d12e2007c014802f21761ed4454897d07b216b405186e91f22223c4b5886912dd00a60048953002e000c49d8921120a25d417b88ab2489007e4bb80170d120e7200dc047007d001600b801d0012254c00d80430009006e00d801f00cd006e021801f00521a2400d8052805325dc014801f0036005c0048003127601144a98043007625f40f592bf040625d44b6892112d623a41e48069009221ac4178bb109ee39ec0d085bb1a160d544814049800624ec4bf800912a629e441c8bf11cce219201dc01f0075010e023801f8036005c004800317b2011400e85491242007c4bb802900aa4afc4be80b1040644240168375099e20fc56b805f033a08fc0388d748053006c294401f8036005c4908519003a00244a98689003e05ec4be80550009006e00d8b33005249f200dc047003500a600d87991bc6005c4be80e7039d006e00b801d0012254c002801b003a02c200dc0030012007400b8953000a4afc01480430036038c06240298006005c00e800912a624ec4bf8005257e080c5e78bd918d1006e0048017000625fc5e78bd9008a010c4b885fb12ee25b438f866309963b2a001c017003a00244a98049000615447b080590009000e014804509de012c02189710b52) (q (ReplayFast.packedGroup 6 0x1d7445b88bf14f2213442c880d1b72055c5aa8d9d06fa1fbc3f089f7001e449c14c81070366015e64e8dda80ab00d4043810512f225bc3ae88b714f236e402b80550bd9015e02a80c30ed20f2c83185f506fa015c054836b1e8612fc1ee848301aa02ec04e8279015d015603080e4806b021c082803500aa007c5e580ee806b00d40024097897e0f74070403592fe29ec04b808701f61bec3b2912d191a1c542fa86df0dc2026c10b8f111212371401a80e681371d9437d86e1018602a4122809b0322085a06ec6fb1d5a1784703409781f6021c37d80dd020a19fc10b83dd07a63d0c0ee8df5112a025a07dc087020a25fc68d897912de1d7445b8a791b7244b45aa8b5301860df42fa805701cb362c05440698156032c29d400f883207b402c8fad1416003c4748069124103860588482819302ac50c4089880a153412c8a650c46367c2808b6d21c637d488e808904de2e941a8406980d2032206ec29b06d23764138809681a31d9405580e5017203ea062c0d1006d026e37d876501c2031405680dd01c50066309809b003103163b28a1f0189042e37d8065018602a405a80b11e8502a605480c30f2d041e054810680872b3c63782750085041e0568b7c820b0a0400240e58196030c05580e4820742c4904829d036601f402682cc820303f44b640578ed22a8c3c980db00ad01863b48bb3015a0a840618aa30f26036c1a58fbb019e434403040ffa3ea4a7c1e2409d815a027207ec005010e0a0401789f681f7365c8ba40f9833a085a02cc31100b103de14d8635141e3ab207ac0e70dcd03ce86887ea81d338fc07484a5094e3a4a043d16f0009005e11f8b2f0641001e3b28299010e005c00340efa2ca0012076c1df054500360418aad13ea0f841ec8027001a074c12640e1814202e436f40d98ede089439a86e0817b06b40e980de816b1dcc87a8dff006e02b406880e480cb1dcc05e80651bfe02d2062c6df0162009a05ac085015a02f406780e480df01bc48d40af85420d4406c80e1006e3d540ed828304ed029e2a68bdb1f4e14fc6048088813b028c07080e2811b002c2058fa70781021605f80c5004d015e1a5875701c5013e1c487ee80930b3c16981b90099006e00d8048808707647b54031809e0da416782cd253e0072014c0ab0eb1007665691fb00fd005e018803505321cd457a8758800f001c26d8b7c800f1edc14c8e3f002e1ccc50787af1b660fc405a82ed0616245c0f282410016065437280e700460614003829e802f32a414c87b31efa3f545be906d1f4e1b7c6e2821d0892009c84991e48027248400b80130ec600743d38acb00363eb402b401d80261d8c00b892100523eb400e8043006600d439b835c8087248400b80130ec600a47d68043156228da021c0430f4e004a02bd0b50119010e4908013002e1d4c3b1869123c21ba4021905716f5010e33f869307fe0f7434081df0376015a00ec01d0085015e0139117010900a63d5801280373f5439b8fbf0239004e0098fd50e6e2b3c00980051faa1cdc1cc839b06b9004e00b8f8f00262484374829900922df42818e3f01d6131c00d867f07ba0f0c1dc91e5097201442d382cf05ea00143ae88b914fe13cc1c0401b92421ba40098b7d0532012471f850301d6140c14c867f07722c4c02b879705720bb2009c0171242004c3d7802907360e6400d8b7d160a1a441de8cdb077a0a6417381df0c6201445bd83e306f20b3a014c3991faa10345a580290d35004e4908299002601267df81f50f663b8405380368027248400b809d03c2004c312802a802702740ef8b7d0c623eb414c87b30e6e1a3c7018b7b07e20f0c1dc8013015e016c176816f00560bd432e865f0866023400e80490eba1dec8cc409d80361ba414c809d0eb243343188ee1206a13b40d986871eb23d3a04ec97d05320bac17a8e3f003a011e3ae88b9153a2c1c897401d8dda011a00bc9210e5a35e4374872d002e00841c9801d109e00aa010c76b0e5a1b8408482991c7e00ac3ac8087077e00847ea823101ce11b486640218ed61cb43708109053212947cd844921a23bd48f28cd300422d7200bc6e90ed61cb4370810905321edc7ef8625002e00dc7be84a321a23bd46e2869b048a0b9c16640999ffa005a045c48909a20fe442f8809013a35142c0403d8b5219c4339803d10ee03b46bb885b01321f3201ec6730ce229fc4338b4d16b2022c097803d10ad03b643b888f1b6a12cc4024095851e16a443e87f5012a1fdc43b888f10d6026c440881d0e0501de30086ae803b01dc00e40818102064a032c02100c9001e2ba800681d715d45cc40e98aea1172073c57508b103962cd897081c7167c4b840e1a41a25c206ec2a912e1036e083897081b304344b840d5889625c2069c62d12e1034630e8970819f18644b840cb8c2e25c2062c5d112e1030e2e78970817f17344b840bd88aa25c205dc44712e102e622b89708163113c4b840ada09225c2055c4e312e102a63b3897081471dd44b840a18ee225c204bc773065d024e17d81e681230a8440b408d89aa010a00ec773003900b601683048117132c0e440879f7e03e2042cd97127102062b280be80f70c5c8a2407985421b1a03bc7731cc100fe216803e80eb1bfc9624073a022010a038c2ff0009019e658805505ea248418388e90d4625dc14080598022) (ReplayFast.packedGroup 6 0x19c043805d0d721adc482896b005e25b4020893b001e001c109875d12a622e402a8a9d12fe2e4401a8978801f01040308067010e017435b896b005e25b40168e3f12fe003c4b7875d117222dc54e8a830045003e71f897f008201c449d805d0d6e25ac35c890503fa008400788e912e625e402287ca8083019c043805d0d6e25ac017896d0d7224140308acf13fe280402c83ed12de23a42648a810082023c8848be91415018602e8067050a1d3c144828712a624ec35c86b7120a25ac56781d913fe28045f482f307da035c4b7405d93ee001202dc0bf0dfa02c403280b480ab22e445b8a9d14f220e402a8e230e4605643a281871419015654182e51c7a1f3a029c557164d01464af8ee512b9013e03b896e808b22e445b8a9d14f231246778197008a1f92025c72718b61fba022cc450e521e743cf8605009d001e0038b108087001c8e94003800e000a015c007005500f600389a28077001c4c84039800e246201bc00713ae30844e24035800e134c1cb80988067134466b4031800e01ca016c3610b8e01ac41f4023909a20e453c84c908d621640ab87cf141a024c49d40218196032200ec00712f9003e007840501a63eba00dc6a31f4500460178320801f02ac53280cd09a607cc76a80b900b9002623880e6800f00144fb80330d12001c0078067010e19dc3b18e3f0eba22e445b88bf14fe21344498101099600447bf8973001225ba008c0fd001e38fc003892100ce00cc3ae88b914fe040426588bf112622dc42688390d12021c33b897300c624ec8208d2109e60a1c00484b3078600444bc851b1a0a1f3400d85fd029a191a00dc803141a027c0f44011810e1bec33f40098b5212cc27985f71b6a21a41d480230b1d001e002800f0ec638fc07e916f0f6e004414c80090df630ac00380eb0036007464a81a706d200b4048401da0ba06e402280508037001c14c87630e5a00840848f7d06d2129462786388013002400e800f22de004400d87b70ec638fc45c8a7f0202132c4b985a909ea13cc02f83c3007a3e9c5be401b8012006c00ec0110532003c8b787630eba0bd46fc801d0612351c1af870501490076483858a803722fc44988b7109a22e44338a7f020203f4007879917fa45bc008801b05ae1edc71f80430b5213d44a986a712de012c689401b8532003c3db876301fa0da41c9802d04f62aec01d8031048201fc77e826b10f20cdc179400980220a6416b800f22de1edc3b18e3f0f3203f4344801b17fa0404597801d0eba0024190401d917222dc45f8a7f10ce213444989730b521a9c4b78cb30c8e052c2d484f309ea17dc6da8d771d8624dc1d4841b011500468b78011034e003c71f810109961d8c8b780110df60ab419383690536376406c80f70c6a27cc10b85a7141e00dc3ae81b316461b7c2298449117200e402f8437004e219c0248119018201b43fd880f02a90046008916f003a1d748c780ef1796162a00ec01d0022003c71f8101117225e4265893b12a63a5c4bb401d8022003c71f8101099600d48b78369053627cc591805f1a7e06e493e4011803a040401a916f00a629fc45c916f0eba00448c7405380a6003c71f84cb0ec613cc27a83c300be00f48588f79011a03a43828473057e1e5a01ec29d227236aa00ec03d001e38fc08084cb22de1edc00e89791276254c353896f12ee19ac1478b3b22062264474896b024e03ba00ec043007a040401a916f001e1d8c71f8369053627cc7b8875d00be22e469f8867037200740788ae1250d00f60078e3f0202132c8b787b70cee1a24021805512f224ec4a986a712de1adc01e8b3b012901560078e3f06d20a6c02a89f300be3dc202ac7b70ec60da414d8b251cda34fc14e801d00fe016c02a8e0480a7003c3b180fd06d20a6c73680532162139c3c881411b5611f45ae4055974640e2029c00f0ec603f41b4829b1bb239b48588aa30e0a139c0d981031bfa01f4532804c8097191c09789370919010e0198972806b003c0198e3f01fa018a019c7b7001d008e2dd8ec4802301ec077400f80960014082800f002207fc019802300d2003c0088105053227dc4a4805280670044011800f010e041448380330eca1bec0688217014e00d45df83fd08022f840734033808627da008c023001e021c082803300aa0184008806980de24843518532802301840118bd9020a021c007803300aa1bec3b2854d01fa2f6c01a82170cfe0d4c5f08795021e0f4c359813b00221a8c4ce892f008223da008c01108b501860438023034e00ca02ac6fb0eca15345658405037e1cbc10b850100d20f740738bbe8067003c043810513ee153456584050d2e400c8518fa706b200cc3fe80b70e0e2a8c2f0817d0279008e00781050ed2008c15089f700a710145a490b08047008c4fb40358f2e1a6434040238ed20414007854d010e06fc28083dd1bea3d0c20280890d9a165a007c105010e00d4007800500ce0024483830906be1c141ee805280130bd40048cb1061240141af80230ed9003e002897f010e0414007805500c2025c3ae88b714f226d489540978df61d9433f821707ba0f4c5df8ed901cd018602a8087001e1bec08280c30152025c1a984b90eba22e4418892112a603e45e34055810e003c082810b01ba1c543ae88b714f20e0a007c035010e041407e805512da25e44b789530992))) (q (ReplayFast.packedGroup 5 0x10423f805500be003c016918f117229fc02883d30026010c0038f070145004e000801713ee0114020847f00aa00cc01a80bd00c10036000801713ee0114020847f00aa003c01780150019002e051803323f6011c55e80e28013003c53c8001006625b449d897911d225bc42c81290032012c2a588190efe053c1a9801d018d000e004800f0002007c0118025009a014c00580ad0026016c0428051004e036c0014013802625b2012c0bd015a018a011c773004202b40ef8058803f00040078033003e01740158037009100260008773001e00cc8588e8f001202f402680528013003c00080330d5a00245d486fd1f4e0144029805905ce303200ec05f0091002e012801d009d00263b9802317663e9c160800b0cfe00246ff4003814600cc8fd800301c5007e00080330ee63a3c00788bb044e077c07680f301be007c03c400781fe001a006c00d000d0126024800680cb094400340638c52001a030c55b000d01764e9800680b346e40034055a10e001a029d0a5000d01466fd8006809f37f4003404796fe001a020c9f5000d00de041800680670a6c003402b86ce001a00fc2c5000d00760dd8006803706cc00340178372001a009c04f12e50006000800f0612007c016916e801f35fc003916f17960a02001c0cf0189000600e80370056000c71f80010eba22e454e804112ad000654f80370056006c0008051064100060038013001e000c71f801b006e00ac3b580470066149437f80830001004e003802b002d003e00780070036000c01b802b0dd2004c5568033216901460038b2f155a27d42b3804308fe0f6400a80271ef200341298048808f001c4fa81b913a60f6404180468003001c059877f1df20d4c14e863116fa14543088000808f3de413e4041800e1ba4556832080670424396876b0dc200cc1578da10d8500de015823e8067001c26d8bb516fa1b8463f82af1f6d00ae00d802b005e000c71f8047000e38fc396876b00ea314434986911a5a100c1ff80f48057000c71f804125a6001c028802b006e006c00180810066463c2ab88b9153a227c75885a712f208dc00581d303562eac7bc819b0e2a083408b40518006006c75392d2806f000c71f8037008301043ae40378006006c02992d28067006c0298ab11d4e38fc3ae88b9153a24ec6108051006e0a3c4e480331351014e003872d0ed61a445d583ff18fd00ae00d92d30c76001a00dc003005608440018e3f00a6437400d896d0b662a7c0038c850ef9014e2c590dd0056014c00d4045955a001a020c8b9153a2c1c75840359e36001a016cb2f000d008e05580a100432df4003400f855a001e0028921003a) (q (ReplayFast.packedGroup 3 0xf4028805f00261d7402188b9000e29fc53580a28007003c005801500320c243ae88b914fe2a7417c8e3f001e002c18489f7002a1d7445f880d116e22e454e8a7f003200440008033014600a400e803f00062f7c00480150016003c18489f70eba0074001800101460c840198021015a006c02b401d80161ae411d40198022002c6074011802a002c00889f6802b4b4c005c00f000200cc005876f22de005c0228041001a39b423f83b900a201540098043000d002e007800122de00b400b80450082463c374847f1172014402a8a7f153a017c3be85a7001a4a7c00a8a5b07723c1c0054015a2de00340008017008a) (ReplayFast.packedGroup 1 0x50002003c00180310d721adc01c803b008a005c020800d08fe019402a83c307a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h96 h113 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u56 := (R (R (R Z4098 u32 32) u96 96) u120 120)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R u1 Z15 1),(R u1 Z15 1)⟩,Z998,Z1777,Z2388⟩,⟨⟨Z463,Z3737,Z463,Z463⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),(R u70 Z1951 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z610,Z4032,Z610,Z610⟩,Z1385,Z2148,Z2787⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4102,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1546,(R Z2299 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3491,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1041,Z1829,Z2414⟩,⟨⟨(R Z500 u3 3),Z3805,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u121 Z1255 121),(R u71 Z1994 71),(R u52 Z2651 52)⟩,⟨⟨(R u6 Z642 6),(R (R Z4050 u32 32) u96 96),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1423 u96 96),(R (R Z2193 u44 44) u59 59),(R u56 Z2814 56)⟩,⟨⟨Z854,Z4120,Z854,Z854⟩,(R Z1583 u96 96),Z2326,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3579,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1086 70),Z1869,Z2434⟩,⟨⟨Z527,Z3866,Z527,Z527⟩,Z1301,(R (R Z2060 u72 72) u120 120),Z2706⟩,⟨⟨(R u70 Z677 70),Z4067,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,(R Z2221 u123 123),(R Z2856 u120 120)⟩,⟨⟨(R Z895 u66 66),Z4138,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1687 u113 113),Z2343,(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨⟨Z424,Z3661,Z424,Z424⟩,(R u7 Z1130 7),Z1905,Z2483⟩,⟨⟨Z570,Z4015,Z570,Z570⟩,(R Z1348 u59 59),(R u121 Z2100 121),(R Z2748 u113 113)⟩,⟨⟨(R u71 Z721 71),Z4084,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,Z2265,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z942,Z4157,Z942,Z942⟩,Z1736,Z2369,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3430,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1002 u116 116),Z1784,Z2394⟩,⟨⟨(R Z471 u66 66),Z3756,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1223 57),(R u7 Z1965 7),Z2594⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,Z1395,Z2156,(R Z2800 u120 120)⟩,⟨⟨(R u1 Z798 1),Z4106,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1552,Z2304,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3521,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1051 u69 69),Z1840,Z2419⟩,⟨⟨Z506,Z3830,Z506,Z506⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R u52 Z2656 52)⟩,⟨⟨(R u6 Z650 6),Z4054,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,Z2198,Z2821⟩,⟨⟨Z872,Z4124,Z872,Z872⟩,(R u1 Z1644 1),Z2330,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3596,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1095 70),Z1881,(R Z2459 u64 64)⟩,⟨⟨(R Z551 u44 44),Z3875,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1309,(R u57 Z2067 57),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z688 7),Z4071,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1476,Z2252,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z907,Z4142,Z907,Z907⟩,Z1707,Z2351,Z3317⟩⟩,⟨⟨⟨Z437,Z3689,Z437,Z437⟩,(R u71 Z1146 71),(R u6 Z1923 6),(R u57 Z2497 57)⟩,⟨⟨Z576,(R (R Z4019 u32 32) u96 96),Z576,Z576⟩,Z1365,(R u121 Z2107 121),Z2753⟩,⟨⟨(R u71 Z729 71),Z4089,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,Z2269,(R u121 Z3138 121)⟩,⟨⟨(R Z949 u67 67),Z4165,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1744 u66 66),Z2376,Z3375⟩⟩⟩,⟨⟨⟨⟨Z187,Z3443,Z187,Z187⟩,Z1013,(R Z1795 u67 67),Z2399⟩,⟨⟨Z477,Z3760,Z477,Z477⟩,(R u57 Z1231 57),(R u7 Z1974 7),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z627 u69 69),Z4041,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R Z2166 u122 122),Z2804⟩,⟨⟨(R u65 Z824 65),Z4111,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1572,Z2309,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1056 u69 69),(R Z1849 u116 116),Z2424⟩,⟨⟨Z513,Z3840,Z513,Z513⟩,(R Z1292 u58 58),Z2011,(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨(R u70 Z661 70),Z4058,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,Z2205,Z2845⟩,⟨⟨Z878,Z4129,Z878,Z878⟩,(R u1 Z1656 1),Z2334,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3620,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1102 70),Z1889,(R u128 Z2467 128)⟩,⟨⟨Z561,Z3879,Z561,Z561⟩,(R Z1319 u122 122),(R u57 Z2076 57),Z2728⟩,⟨⟨(R u7 Z697 7),Z4076,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1480,Z2257,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z926,Z4147,Z926,Z926⟩,Z1721,Z2359,Z3321⟩⟩,⟨⟨⟨Z448,Z3713,Z448,Z448⟩,(R u71 Z1153 71),(R u70 Z1938 70),(R u57 Z2505 57)⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,(R Z1373 u123 123),Z2124,Z2761⟩,⟨⟨Z739,(R (R Z4093 u32 32) u96 96),Z739,Z739⟩,Z1526,Z2274,(R u121 Z3148 121)⟩,⟨(R u52 Z966 52),Z1751,Z2380,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3469,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1032,Z1799,Z2410⟩,⟨⟨Z490,Z3769,Z490,Z490⟩,(R u121 Z1246 121),Z1979,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z633,Z4046,Z633,Z633⟩,Z1416,Z2170,(R u56 Z2808 56)⟩,⟨⟨(R u65 Z835 65),Z4115,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1578,Z2320,Z3211⟩⟩,⟨⟨⟨Z368,Z3572,Z368,Z368⟩,(R u6 Z1074 6),Z1857,Z2430⟩,⟨⟨(R Z522 u67 67),Z3859,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1296,(R Z2033 u8 8),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u70 Z670 70),Z4063,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,Z2214,Z2850⟩,⟨⟨Z886,Z4133,Z886,Z886⟩,(R u65 Z1675 65),Z2339,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3642,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),(R Z1900 u69 69),(R u128 Z2475 128)⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,(R Z1344 u59 59),(R u57 Z2083 57),Z2735⟩,⟨⟨(R u7 Z704 7),Z4080,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,Z2261,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z933,Z4152,Z933,Z933⟩,Z1727,Z2363,Z3333⟩⟩,⟨⟨⟨Z454,Z3719,Z454,Z454⟩,Z1164,(R u70 Z1946 70),Z2547⟩,⟨⟨(R Z601 u5 5),Z4027,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1378,(R Z2142 u58 58),(R u56 Z2768 56)⟩,⟨⟨Z769,(R (R Z4097 u32 32) u96 96),Z769,Z769⟩,(R Z1531 u96 96),Z2280,Z3158⟩,⟨Z980,(R Z1769 u3 3),Z2384,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z999 u116 116),Z1778,Z2389⟩,⟨⟨Z466,Z3739,Z466,Z466⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),Z1952,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z612,Z4033,Z612,Z612⟩,Z1389,Z2150,Z2788⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4103,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1547,(R Z2300 u61 61),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3495,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1043,Z1830,Z2415⟩,⟨⟨Z501,Z3806,Z501,Z501⟩,(R u121 Z1257 121),(R u71 Z1997 71),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨(R u6 Z644 6),Z4051,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1426 u96 96),(R (R Z2194 u44 44) u59 59),(R u56 Z2815 56)⟩,⟨⟨Z856,Z4121,Z856,Z856⟩,(R Z1584 u96 96),Z2327,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3589,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1089 70),(R Z1875 u5 5),Z2435⟩,⟨⟨Z528,Z3868,Z528,Z528⟩,Z1303,(R (R Z2061 u72 72) u120 120),Z2707⟩,⟨⟨(R u70 Z679 70),Z4068,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,(R Z2222 u123 123),(R Z2857 u120 120)⟩,⟨⟨(R Z896 u66 66),Z4139,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1693,Z2345,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨Z425,Z3663,Z425,Z425⟩,(R u71 Z1139 71),(R u6 Z1909 6),(R u57 Z2490 57)⟩,⟨⟨Z571,Z4016,Z571,Z571⟩,Z1350,(R u121 Z2102 121),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z723 71),Z4085,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1502 u32 32),Z2266,(R u121 Z3132 121)⟩,⟨⟨(R Z945 u67 67),Z4159,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1741 u66 66),Z2371,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3434,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1003 u116 116),Z1786,Z2395⟩,⟨⟨(R Z472 u66 66),Z3757,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1225 57),(R u7 Z1967 7),Z2610⟩,⟨⟨Z619,Z4038,Z619,Z619⟩,Z1403,Z2158,(R Z2801 u120 120)⟩,⟨⟨(R u1 Z802 1),Z4107,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1553,Z2305,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3524,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1053 u69 69),Z1843,Z2420⟩,⟨⟨Z507,Z3833,Z507,Z507⟩,Z1263,(R u71 Z2003 71),(R u52 Z2657 52)⟩,⟨⟨(R u6 Z651 6),Z4055,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1450 u61 61),Z2200,Z2823⟩,⟨⟨Z873,Z4125,Z873,Z873⟩,(R u1 Z1647 1),Z2331,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3602,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1097 70),Z1883,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3876,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1312,(R u57 Z2070 57),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z691 7),Z4072,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1477,Z2253,(R u57 Z2926 57)⟩,⟨⟨Z913,Z4144,Z913,Z913⟩,Z1710,Z2356,Z3318⟩⟩,⟨⟨⟨Z440,Z3707,Z440,Z440⟩,(R u71 Z1148 71),(R u6 Z1924 6),(R u57 Z2499 57)⟩,⟨⟨Z577,Z4020,Z577,Z577⟩,(R Z1370 u123 123),(R u121 Z2109 121),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z730 71),(R (R Z4090 u32 32) u96 96),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2270,(R u121 Z3142 121)⟩,⟨⟨(R Z950 u67 67),Z4166,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1745 u66 66),Z2377,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3445,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1015,(R Z1796 u67 67),Z2401⟩,⟨⟨Z478,Z3762,Z478,Z478⟩,(R u57 Z1232 57),(R u7 Z1976 7),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z628 u69 69),Z4042,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,(R Z2167 u122 122),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z826 65),Z4112,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1573,Z2311,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,(R Z1850 u116 116),Z2425⟩,⟨⟨Z516,Z3841,Z516,Z516⟩,(R Z1293 u58 58),(R u56 Z2019 56),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z664 70),Z4060,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2207,Z2846⟩,⟨⟨Z880,Z4130,Z880,Z880⟩,(R u1 Z1659 1),Z2335,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3632,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1890,(R u128 Z2469 128)⟩,⟨⟨Z562,Z3880,Z562,Z562⟩,(R Z1320 u122 122),(R u57 Z2078 57),Z2729⟩,⟨⟨(R u7 Z700 7),(R (R Z4077 u32 32) u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,Z2258,(R u121 Z2940 121)⟩,⟨⟨Z928,Z4148,Z928,Z928⟩,Z1722,Z2360,Z3327⟩⟩,⟨⟨⟨Z450,Z3715,Z450,Z450⟩,(R u71 Z1155 71),(R u70 Z1940 70),(R u57 Z2506 57)⟩,⟨⟨Z590,Z4024,Z590,Z590⟩,(R Z1374 u123 123),(R (R Z2138 u44 44) u58 58),Z2762⟩,⟨⟨Z752,(R (R Z4094 u32 32) u96 96),Z752,Z752⟩,(R Z1528 u96 96),Z2275,(R u121 Z3149 121)⟩,⟨(R u52 Z967 52),Z1754,Z2381,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3470,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1035,Z1800,Z2411⟩,⟨⟨Z493,Z3787,Z493,Z493⟩,(R u121 Z1249 121),(R u71 Z1988 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z635 6),Z4047,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,Z2183,(R u56 Z2809 56)⟩,⟨⟨(R Z840 u113 113),Z4116,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1579,Z2323,Z3231⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3574,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1076 6),Z1860,Z2431⟩,⟨⟨(R Z524 u67 67),Z3860,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1297,Z2038,(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u70 Z673 70),(R (R Z4064 u32 32) u96 96),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R Z2217 u123 123),(R Z2853 u120 120)⟩,⟨⟨Z889,Z4134,Z889,Z889⟩,(R u65 Z1679 65),Z2340,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3644,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1126 7),(R Z1901 u69 69),(R u128 Z2477 128)⟩,⟨⟨Z566,Z3884,Z566,Z566⟩,(R Z1345 u59 59),(R u121 Z2093 121),Z2736⟩,⟨⟨(R u71 Z714 71),Z4081,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2262,Z3052⟩,⟨⟨Z935,Z4153,Z935,Z935⟩,Z1730,Z2365,Z3337⟩⟩,⟨⟨⟨Z457,Z3722,Z457,Z457⟩,(R u56 Z1176 56),(R u70 Z1947 70),Z2548⟩,⟨⟨(R Z602 u5 5),Z4029,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R (R Z2143 u44 44) u58 58),Z2784⟩,⟨⟨Z772,(R (R Z4099 u32 32) u96 96),Z772,Z772⟩,(R Z1533 u96 96),Z2281,Z3178⟩,⟨Z985,Z1773,Z2385,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3425,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1000 u116 116),Z1780,Z2390⟩,⟨⟨(R Z468 u66 66),Z3741,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1216,Z1958,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z613,(R (R Z4035 u32 32) u96 96),Z613,Z613⟩,Z1390,Z2152,Z2796⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4104,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1549,(R Z2301 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1045,Z1832,Z2416⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨(R u6 Z647 6),Z4052,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1427 u96 96),(R (R Z2195 u44 44) u59 59),Z2817⟩,⟨⟨Z860,Z4122,Z860,Z860⟩,(R Z1585 u96 96),Z2328,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3591,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1091 70),Z1879,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z530,Z3873,Z530,Z530⟩,Z1306,(R (R Z2063 u72 72) u120 120),Z2712⟩,⟨⟨Z682,Z4069,Z682,Z682⟩,Z1471,Z2250,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R Z897 u66 66),Z4140,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1698,Z2346,(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨Z431,Z3670,Z431,Z431⟩,(R u71 Z1142 71),(R u6 Z1912 6),(R u57 Z2493 57)⟩,⟨⟨Z574,Z4017,Z574,Z574⟩,Z1351,(R u121 Z2104 121),(R Z2751 u113 113)⟩,⟨⟨(R u71 Z726 71),Z4087,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2267,(R u121 Z3136 121)⟩,⟨⟨(R Z947 u67 67),Z4160,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1742 u66 66),Z2372,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3437,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1004,Z1789,Z2396⟩,⟨⟨(R Z473 u66 66),Z3758,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1226 57),(R u7 Z1968 7),(R Z2620 u59 59)⟩,⟨⟨Z622,Z4039,Z622,Z622⟩,Z1404,Z2161,(R Z2802 u120 120)⟩,⟨⟨(R u1 Z811 1),Z4108,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1555 u32 32),Z2306,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3534,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1054 u69 69),(R Z1846 u116 116),Z2421⟩,⟨⟨Z510,Z3835,Z510,Z510⟩,Z1269,(R u71 Z2004 71),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨(R u6 Z653 6),Z4056,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1451 u61 61),Z2201,Z2843⟩,⟨⟨Z875,Z4126,Z875,Z875⟩,(R u1 Z1650 1),Z2332,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3610,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1099 70),Z1884,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z556,Z3877,Z556,Z556⟩,(R Z1317 u122 122),(R u57 Z2072 57),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z694 7),Z4074,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1478,Z2254,(R u57 Z2927 57)⟩,⟨⟨Z916,Z4145,Z916,Z916⟩,(R Z1716 u2 2),Z2357,Z3319⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3708,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1150 71),(R u6 Z1925 6),(R u57 Z2502 57)⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,(R Z1371 u123 123),Z2112,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z732 71),(R (R Z4091 u32 32) u96 96),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2271,(R u121 Z3143 121)⟩,⟨⟨Z951,Z4167,Z951,Z951⟩,Z1746,Z2378,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3446,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1022,(R Z1797 u67 67),Z2404⟩,⟨⟨Z481,Z3763,Z481,Z481⟩,(R u57 Z1234 57),(R u7 Z1977 7),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R Z631 u69 69),Z4043,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1411,(R Z2168 u122 122),Z2806⟩,⟨⟨(R u65 Z830 65),Z4113,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,Z2313,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3569,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1063 6),(R Z1851 u116 116),Z2427⟩,⟨⟨Z519,Z3854,Z519,Z519⟩,(R Z1294 u58 58),(R u56 Z2025 56),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z667 70),Z4061,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2209,Z2847⟩,⟨⟨Z882,Z4131,Z882,Z882⟩,(R u65 Z1670 65),Z2336,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3635,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1105,Z1892,(R u128 Z2471 128)⟩,⟨⟨Z563,Z3881,Z563,Z563⟩,(R Z1321 u122 122),(R u57 Z2080 57),Z2730⟩,⟨⟨(R u7 Z701 7),Z4078,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2259,(R u121 Z2941 121)⟩,⟨⟨Z929,Z4150,Z929,Z929⟩,Z1724,Z2361,Z3328⟩⟩,⟨⟨⟨Z451,Z3716,Z451,Z451⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2511⟩,⟨⟨Z596,Z4025,Z596,Z596⟩,Z1375,(R (R Z2140 u44 44) u58 58),(R u56 Z2764 56)⟩,⟨⟨(R (R Z760 u8 8) u32 32),(R (R Z4095 u32 32) u96 96),(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1529 u96 96),Z2276,(R u121 Z3150 121)⟩,⟨(R u52 Z969 52),Z1760,Z2382,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3472,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1037,Z1826,Z2412⟩,⟨⟨(R Z495 u3 3),Z3801,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u121 Z1251 121),(R u71 Z1991 71),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u6 Z638 6),Z4048,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,(R (R Z2191 u44 44) u59 59),(R u56 Z2810 56)⟩,⟨⟨Z845,Z4117,Z845,Z845⟩,(R Z1581 u96 96),Z2324,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1077 6),Z1863,Z2432⟩,⟨⟨(R Z525 u67 67),Z3861,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1298,Z2042,(R u52 Z2667 52)⟩,⟨⟨(R u70 Z674 70),Z4065,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,(R Z2219 u123 123),(R Z2854 u120 120)⟩,⟨⟨(R Z892 u66 66),Z4135,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1681 65),Z2341,(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨⟨Z417,Z3645,Z417,Z417⟩,(R u7 Z1127 7),(R Z1902 u69 69),(R u128 Z2480 128)⟩,⟨⟨Z567,Z3885,Z567,Z567⟩,(R Z1346 u59 59),(R u121 Z2096 121),Z2742⟩,⟨⟨(R u71 Z717 71),Z4082,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,Z2263,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z937,Z4155,Z937,Z937⟩,Z1731,Z2366,Z3339⟩⟩,⟨⟨⟨Z459,Z3733,Z459,Z459⟩,(R (R Z1212 u72 72) u120 120),(R u70 Z1949 70),Z2586⟩,⟨⟨Z607,Z4030,Z607,Z607⟩,Z1383,Z2145,Z2785⟩,⟨⟨Z778,(R (R Z4100 u32 32) u96 96),Z778,Z778⟩,Z1534,Z2283,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z991,Z1774,Z2386,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1001 u116 116),Z1783,Z2392⟩,⟨⟨(R Z469 u66 66),Z3746,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1220 57),(R u7 Z1962 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,Z1391,Z2154,Z2797⟩,⟨⟨Z792,Z4105,Z792,Z792⟩,Z1550,(R Z2302 u61 61),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3519,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1048,Z1834,Z2418⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R u6 Z648 6),Z4053,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R Z2196 u59 59),Z2820⟩,⟨⟨(R Z868 u2 2),Z4123,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1640,Z2329,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3593,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1093 70),Z1880,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3874,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1307,Z2064,Z2713⟩,⟨⟨Z686,Z4070,Z686,Z686⟩,Z1475,Z2251,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,Z1701,Z2348,(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨Z433,Z3684,Z433,Z433⟩,(R u71 Z1144 71),(R u6 Z1918 6),(R u57 Z2496 57)⟩,⟨⟨Z575,Z4018,Z575,Z575⟩,Z1353,(R u121 Z2106 121),(R Z2752 u113 113)⟩,⟨⟨(R u71 Z727 71),Z4088,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2268,(R u121 Z3137 121)⟩,⟨⟨(R Z948 u67 67),Z4161,(R Z948 u67 67),(R Z948 u67 67)⟩,(R Z1743 u66 66),Z2374,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3441,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1006,(R Z1794 u67 67),Z2398⟩,⟨⟨Z474,Z3759,Z474,Z474⟩,(R u57 Z1229 57),(R u7 Z1971 7),Z2639⟩,⟨⟨Z625,Z4040,Z625,Z625⟩,Z1405,(R Z2164 u122 122),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z821 65),Z4110,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1571,Z2307,Z3194⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3563,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1055 u69 69),(R Z1848 u116 116),Z2422⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,(R Z1291 u58 58),Z2005,(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z656,Z4057,Z656,Z656⟩,(R Z1453 u61 61),Z2203,Z2844⟩,⟨⟨Z876,Z4127,Z876,Z876⟩,(R u1 Z1653 1),Z2333,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3613,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1100 70),Z1886,(R u128 Z2464 128)⟩,⟨⟨Z559,Z3878,Z559,Z559⟩,(R Z1318 u122 122),(R u57 Z2074 57),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z695 7),Z4075,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1479,Z2255,(R u57 Z2928 57)⟩,⟨⟨Z925,Z4146,Z925,Z925⟩,Z1720,Z2358,Z3320⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3710,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1152 71),(R u70 Z1935 70),(R u57 Z2503 57)⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,(R Z1372 u123 123),Z2117,Z2758⟩,⟨⟨Z735,(R (R Z4092 u32 32) u96 96),Z735,Z735⟩,Z1525,Z2272,(R u121 Z3144 121)⟩,⟨(R u52 Z964 52),Z1748,Z2379,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3456,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1027 u5 5),(R Z1798 u67 67),Z2409⟩,⟨⟨Z484,Z3767,Z484,Z484⟩,(R u57 Z1235 57),(R u7 Z1978 7),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z632 u69 69),Z4045,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1415,(R Z2169 u122 122),(R u56 Z2807 56)⟩,⟨⟨(R u65 Z832 65),Z4114,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1576,Z2315,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3570,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1067 6),Z1852,Z2429⟩,⟨⟨(R Z521 u67 67),Z3858,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1295 u58 58),(R u56 Z2028 56),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨(R u70 Z668 70),Z4062,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1458,Z2211,Z2849⟩,⟨⟨Z884,Z4132,Z884,Z884⟩,(R u65 Z1673 65),Z2337,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3641,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1110,Z1895,(R u128 Z2473 128)⟩,⟨⟨Z564,Z3882,Z564,Z564⟩,Z1322,(R u57 Z2081 57),Z2734⟩,⟨⟨(R u7 Z703 7),Z4079,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2260,(R u121 Z2944 121)⟩,⟨⟨Z931,Z4151,Z931,Z931⟩,Z1725,Z2362,Z3331⟩⟩,⟨⟨⟨Z453,Z3718,Z453,Z453⟩,Z1158,(R u70 Z1944 70),Z2541⟩,⟨⟨Z599,Z4026,Z599,Z599⟩,Z1377,(R (R Z2141 u44 44) u58 58),(R u56 Z2767 56)⟩,⟨⟨(R (R Z763 u8 8) u32 32),(R (R Z4096 u32 32) u96 96),(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R Z1530 u96 96),Z2278,Z3155⟩,⟨Z979,Z1763,Z2383,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3488,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1039,Z1827,Z2413⟩,⟨⟨(R Z496 u3 3),Z3803,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u121 Z1252 121),(R u71 Z1993 71),(R u52 Z2650 52)⟩,⟨⟨(R u6 Z641 6),Z4049,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1422 u96 96),(R Z2192 u44 44),(R u56 Z2811 56)⟩,⟨⟨Z847,Z4118,Z847,Z847⟩,(R Z1582 u96 96),Z2325,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3578,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1079,Z1866,Z2433⟩,⟨⟨(R Z526 u67 67),Z3863,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1300,Z2048,Z2700⟩,⟨⟨(R u70 Z676 70),Z4066,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,(R Z2220 u123 123),(R Z2855 u120 120)⟩,⟨⟨(R Z894 u66 66),Z4137,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1684 65),Z2342,(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨Z421,Z3651,Z421,Z421⟩,(R u7 Z1129 7),(R Z1903 u69 69),(R u128 Z2481 128)⟩,⟨⟨Z568,Z3886,Z568,Z568⟩,(R Z1347 u59 59),(R u121 Z2098 121),(R Z2747 u113 113)⟩,⟨⟨(R u71 Z720 71),Z4083,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,Z2264,(R u128 Z3097 128)⟩,⟨⟨Z939,Z4156,Z939,Z939⟩,Z1733,Z2368,Z3341⟩⟩,⟨⟨⟨Z460,Z3735,Z460,Z460⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u70 Z1950 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z609,Z4031,Z609,Z609⟩,Z1384,Z2147,Z2786⟩,⟨⟨(R (R Z786 u72 72) u96 96),(R (R Z4101 u32 32) u96 96),(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1545,(R Z2297 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z994,Z1775,Z2387,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
