import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2477936 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 140754603065566) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 139652204838996) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808193998979228) (lf 8389369941)) (node (node (lf 1695903) (lf 3342663) (lf 1695903) (lf 1695903)) (lf 4094009387) (lf 1597507) (lf 15839297700)) (node (node (lf 6715326495144419672198) (lf 14228185172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 522450545882341412) (lf 1053962173398212802) (lf 16980484331)) (node (node (lf 4228112411) (lf 116559507521576) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 1761367) (lf 8121147447))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 136355146301546) (lf 22542605918217) (lf 22542605918217)) (lf 69823216672799) (lf 1135028616763637916)) (node (node (lf 5570224147) (lf 1187973) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 13758931139) (lf 130857454854310)) (node (node (lf 119309428007063) (lf 10201735192) (lf 119309428007063) (lf 119309428007063)) (lf 531458844648726550) (lf 1695823) (lf 8523735119)) (node (node (lf 4362346527) (lf 128654940913716) (lf 4362346527) (lf 4362346527)) (lf 549473243359428634) (lf 1777753) (lf 141303956054201))) (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (lf 128104447402121) (lf 7084410014100092207262) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 14228168788) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 127007486173379) (lf 16712016103)) (node (node (lf 50031738707987) (lf 14362484822) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813353) (lf 8781650092566125297862) (lf 1076488969238724782)) (node (node (lf 2886000675) (lf 12482838586) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 66526426865689) (lf 114248139091603012690067514))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (lf 58827831894059) (lf 141300197744829) (lf 51683221176352)) (node (node (lf 47830433718291) (lf 1187975) (lf 47830433718291) (lf 47830433718291)) (lf 864788446912544912) (lf 58829979623499) (lf 130307900137643)) (node (node (lf 6241394717) (lf 102264782405656) (lf 6241394717) (lf 6241394717)) (lf 66524816023593) (lf 1744981) (lf 1007735)) (node (node (lf 11611185315) (lf 138551351017536) (lf 11611185315) (lf 11611185315)) (lf 103916399665325) (lf 122610379350171) (lf 139104060407996)))) (node (node (node (node (lf 548899) (lf 140203706269886) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 136353804124246) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244511) (lf 68725718556749)) (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (lf 11879686315) (lf 6644359235) (lf 61029808365639)) (node (node (lf 1253401) (lf 14630838362) (lf 1253401) (lf 1253401)) (lf 12685090997) (lf 5436448837) (lf 139104127639725)) (node (node (lf 10805829783) (lf 128654135607336) (lf 10805829783) (lf 10805829783)) (lf 136902151184553) (lf 4353854988144777773078) (lf 7986798679))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 139654620758136) (lf 57727112224777) (lf 57727112224777)) (lf 140200686117051) (lf 6376087631)) (node (node (lf 1220755) (lf 11275378728) (lf 1220755) (lf 1220755)) (lf 4228243495) (lf 1630279) (lf 1908841)) (node (node (lf 119309428007061) (lf 12080783412) (lf 119309428007061) (lf 119309428007061)) (lf 12819308727) (lf 5302214727) (lf 69826438324303)) (node (node (lf 4362346521) (lf 102266795671606) (lf 4362346521) (lf 4362346521)) (lf 12685107371) (lf 48934106603545) (lf 140754200232120))) (node (node (node (lf 756683911430455428) (lf 3326223) (lf 756683911430455428) (lf 756683911430455428)) (lf 128105521225897) (lf 9371810785588483047582) (lf 1144036915530088654)) (node (node (lf 117110136283283) (lf 14630821978) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 1035941177349128326) (lf 136355080093864)) (node (node (lf 120407060603027) (lf 15436226662) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558553) (lf 5436448841) (lf 7449976913)) (node (node (lf 1351843) (lf 126456320278586) (lf 1351843) (lf 1351843)) (lf 68723570860061) (lf 66526426767385) (lf 563017031416119356))) (node (node (node (lf 253969) (lf 3162411) (lf 253969) (lf 253969)) (lf 129204361732267) (lf 141300197744801) (lf 6913024067)) (node (node (lf 47832446984211) (lf 11275395112) (lf 47832446984211) (lf 47832446984211)) (lf 1532085) (lf 113813212455107) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 117657945423896) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 3394597273064513765396) (lf 1007699)) (node (node (lf 12148088997) (lf 14630469704) (lf 12148088997) (lf 12148088997)) (lf 139100906021021) (lf 122060556427418) (lf 69826975227999)))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 128657491050586) (lf 127005875298467) (lf 127005875298467)) (lf 69823350956087) (lf 121510733455517)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (lf 11879686309) (lf 111063963566275) (lf 4353927054535982596134)) (node (node (lf 3246879172297385738248) (lf 15704580202) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12685058197) (lf 14832738507) (lf 1957999)) (node (node (lf 12819095707) (lf 100067638165556) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 122610110881991) (lf 545000433883349080))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (lf 3837174995301750308872) (lf 140200686117039) (lf 8523604055)) (node (node (lf 1220629) (lf 12214902838) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 7969714099905612644488) (lf 12483436602) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 14027448519) (lf 131407411994831)) (node (node (lf 106113677910169) (lf 117659958689846) (lf 106113677910169) (lf 106113677910169)) (lf 12819325083) (lf 66526426882121) (lf 8389615707))) (node (node (node (lf 630813) (lf 3162391) (lf 630813) (lf 630813)) (lf 8560118009301034123428) (lf 35738221944865) (lf 1144036915261587614)) (node (node (lf 117110136348821) (lf 15704563818) (lf 117110136348821) (lf 117110136348821)) (lf 4362477613) (lf 48933703852103) (lf 59930565173291)) (node (node (lf 120409073901723) (lf 16644186232) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 14027423888) (lf 495455339618631728)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 136903762026649) (lf 563013732344234044))) (node (node (node (lf 9961593105864873607174) (lf 3277117) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167055019) (lf 141300197695665) (lf 13060772241828601151522)) (node (node (lf 100615582834835) (lf 12214919222) (lf 100615582834835) (lf 100615582834835)) (lf 1499299) (lf 129207314784459) (lf 8389501035)) (node (node (lf 14832378013) (lf 136349643374616) (lf 14832378013) (lf 14832378013)) (lf 106115288719513) (lf 121510599237829) (lf 8121131093)) (node (node (lf 30239321546787) (lf 16912449608) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472877) (lf 1810525) (lf 572024230804963390)))) (node (node (node (node (lf 1335443) (lf 141304291852480) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 128658296356966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705591) (lf 139103053717661)) (node (node (lf 1204243) (lf 3342715) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 46734412161093) (lf 131407277777095)) (node (node (lf 101715094462613) (lf 16912539772) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 14832738501) (lf 7449960495)) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 122060287959190) (lf 545000433077911608))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 140200551866543) (lf 69825364451415)) (node (node (lf 46732801122323) (lf 12885991488) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 56630687948871) (lf 8121032745)) (node (node (lf 7969822190145161560200) (lf 1187912) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 16040714443) (lf 140203773452495)) (node (node (lf 864779649745617040) (lf 136351656640566) (lf 864779649745617040) (lf 864779649745617040)) (lf 1548349) (lf 8120901717) (lf 8523833403))) (node (node (node (lf 1679505) (lf 3195163) (lf 1679505) (lf 1679505)) (lf 8560118009301034107016) (lf 292768064666468384) (lf 6241853473)) (node (node (lf 7822230220957683957892) (lf 16912523388) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783085) (lf 3837319124235667931144) (lf 4501492001575335968810)) (node (node (lf 981886983818403986) (lf 17046839422) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339638497305) (lf 5704933395) (lf 974965)) (node (node (lf 10773096719422698307588) (lf 119859653066816) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115557187765) (lf 136354006204568) (lf 139104127525053))) (node (node (node (lf 1302663) (lf 3342661) (lf 1302663) (lf 1302663)) (lf 1053944578930204834) (lf 9445602264933595545760) (lf 15906414757)) (node (node (lf 118209782161559) (lf 12886007872) (lf 118209782161559) (lf 118209782161559)) (lf 837769598329962642) (lf 129207314768067) (lf 68726792478765)) (node (node (lf 8117414157133615939732) (lf 100066832859176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 120960776315076) (lf 7852433461)) (node (node (lf 56628540153895) (lf 126458065109076) (lf 56628540153895) (lf 56628540153895)) (lf 7084401006900703232156) (lf 6241869853) (lf 141304358887647))))) (node (node (node (node (node (lf 155655) (lf 140754603065534) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 119861129461846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 6241820701)) (node (node (lf 1695919) (lf 3162443) (lf 1695919) (lf 1695919)) (lf 3288703013) (lf 4765294659) (lf 129757942939812)) (node (node (lf 7895918115861830975622) (lf 14362001415) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 522450545882341396) (lf 1679437) (lf 15906726093)) (node (node (lf 6375596055) (lf 117659019165736) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 52232641372183) (lf 8523800679))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 26940786663433) (lf 138554169589866) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405495) (lf 1135028616360984732)) (node (node (lf 369309464572100627) (lf 10200743941) (lf 369309464572100627) (lf 369309464572100627)) (lf 4228259887) (lf 14295802051) (lf 127558852591782)) (node (node (lf 88520954912905) (lf 11274616849) (lf 88520954912905) (lf 88520954912905)) (lf 531455546046595094) (lf 5436465223) (lf 8523735087)) (node (node (lf 35736342732825) (lf 136351522422836) (lf 35736342732825) (lf 35736342732825)) (lf 12819341499) (lf 5973401685) (lf 136904835801273))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 9371810785588751548590) (lf 140202699612319)) (node (node (lf 83418980732527781374738436) (lf 14362001413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 127008023044291) (lf 15638257833)) (node (node (lf 10404368998033204142098) (lf 14630469649) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 5436465225) (lf 1144045712696787118)) (node (node (lf 441375855776923683) (lf 116560715481146) (lf 441375855776923683) (lf 441375855776923683)) (lf 33539064504349) (lf 8120901705) (lf 2072701))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (lf 58827831861283) (lf 106115691389105) (lf 51682952740896)) (node (node (lf 30238650343447) (lf 10200743943) (lf 30238650343447) (lf 30238650343447)) (lf 864788446912512144) (lf 58829979639883) (lf 131407411765419)) (node (node (lf 6241624093) (lf 105563317338136) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 46734814781461) (lf 974947)) (node (node (lf 12148056227) (lf 139650862661696) (lf 12148056227) (lf 12148056227)) (lf 103916399665309) (lf 121510733373595) (lf 1153060608667254972)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002361) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 138552827412566) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956091) (lf 68725718556701)) (node (node (lf 270353) (lf 3309923) (lf 270353) (lf 270353)) (lf 11611234469) (lf 13356277955) (lf 56631493189671)) (node (node (lf 18143619768329) (lf 15435874311) (lf 18143619768329) (lf 18143619768329)) (lf 12416622757) (lf 7315529805) (lf 16980484301)) (node (node (lf 12819112095) (lf 136350717116456) (lf 12819112095) (lf 12819112095)) (lf 136902151184537) (lf 4353827965996922093590) (lf 7986798647))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 3837174995301750325284) (lf 139654889193596) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691372719) (lf 8523604059)) (node (node (lf 10403111059) (lf 12080021509) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 43435608825923) (lf 8121032807)) (node (node (lf 119307817394313) (lf 12214255633) (lf 119307817394313) (lf 119307817394313)) (lf 12416639143) (lf 6375989319) (lf 69826438324271)) (node (node (lf 87045020344130017658339344) (lf 105565330604086) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12685107355) (lf 5973401673) (lf 136904768684216))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (lf 128104984289417) (lf 9371806279240076607646) (lf 1004422578034032798)) (node (node (lf 99516339658901) (lf 15435874309) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 1035945575395639430) (lf 1925227)) (node (node (lf 120409073885339) (lf 15704342545) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023607) (lf 663629) (lf 7449944145)) (node (node (lf 11476983971) (lf 128655343566906) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 136903762043093) (lf 563017031415988284))) (node (node (node (lf 385041) (lf 3195179) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 141300197728441) (lf 6913024035)) (node (node (lf 47832447049751) (lf 12080021511) (lf 47832447049751) (lf 47832447049751)) (lf 1482915) (lf 120410416455883) (lf 129758144315562)) (node (node (lf 14832345243) (lf 119856968712216) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 4280059004650550607892) (lf 811091)) (node (node (lf 12148121765) (lf 15435874376) (lf 12148121765) (lf 12148121765)) (lf 106115557138605) (lf 999920078253801626) (lf 69826438225983)))) (node (node (node (node (lf 1204359) (lf 141304291885304) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 136354072559706) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956063) (lf 139103053766861)) (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (lf 12685025453) (lf 1613893) (lf 4353900032388126785574)) (node (node (lf 3246879176145877778440) (lf 16643981319) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 12148056213) (lf 15906480331) (lf 7449960551)) (node (node (lf 14966579355) (lf 102266661453876) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594008) (lf 122610110881943) (lf 545000433883349048))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (lf 97318121824421) (lf 140200686117023) (lf 6376054815)) (node (node (lf 29138736029715) (lf 12482723845) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 56630151028807) (lf 66527500754985)) (node (node (lf 7969822190145161576596) (lf 12885426193) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 14966989007) (lf 131407411994799)) (node (node (lf 106113677893785) (lf 119858981978166) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 48934106505241) (lf 8389615675))) (node (node (node (lf 9887797121271134814212) (lf 3211543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560081976655523119240) (lf 35737953509409) (lf 6376104025)) (node (node (lf 6641530511650192507012) (lf 16643981317) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477609) (lf 57729796874311) (lf 61030076604459)) (node (node (lf 120409073868947) (lf 16912449553) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 5839167571) (lf 60480387940400)) (node (node (lf 29139809902627) (lf 12885491776) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 136354006221012) (lf 141304224653533))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 141300197630113) (lf 15906709701)) (node (node (lf 118207768879251) (lf 12482723847) (lf 118207768879251) (lf 118207768879251)) (lf 1499283) (lf 120410416439491) (lf 7315742797)) (node (node (lf 12684861589) (lf 138548666662936) (lf 12684861589) (lf 12684861589)) (lf 136902151184567) (lf 121510599237781) (lf 8121131061)) (node (node (lf 56627600613411) (lf 17046683720) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472861) (lf 6241869909) (lf 572024230268092478)))) (node (node (node (node (lf 1597587) (lf 141304157634752) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 136354877866086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705583) (lf 1135028616763703500)) (node (node (lf 1543675923) (lf 1089543) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 11953832472922519257092) (lf 131407277777063)) (node (node (lf 119307280507029) (lf 17046683655) (lf 119307280507029) (lf 119307280507029)) (lf 65425170161703) (lf 15906480325) (lf 8523735143)) (node (node (lf 8191210140627843104918) (lf 117659824472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 549473243426676778) (lf 118761685827734) (lf 544999333566283832))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (lf 97318121824393) (lf 140200551866527) (lf 122610245099727)) (node (node (lf 29139004497941) (lf 589829) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 98531217785703672605851654) (lf 7047028777)) (node (node (lf 1269787) (lf 14227767313) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 14966972615) (lf 140203773452463)) (node (node (lf 864779649611399312) (lf 138550679928886) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738222026805) (lf 5973385241) (lf 8255266907))) (node (node (node (lf 1286277) (lf 3277083) (lf 1286277) (lf 1286277)) (lf 1400875) (lf 292768064398032928) (lf 51683221241936)) (node (node (lf 1237015) (lf 17046683653) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 3837319128084159971336) (lf 4501501008774590709802)) (node (node (lf 981886983952621714) (lf 92369177608216) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119913) (lf 6107619411) (lf 1007733)) (node (node (lf 95119098552483) (lf 126456722931776) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 1794139) (lf 140754468831452))) (node (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (lf 1053944579064422562) (lf 9445602264933595480224) (lf 15839592644)) (node (node (lf 118208171532435) (lf 589831) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 981897982156300482) (lf 8389501005)) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 120960776315028) (lf 8523817079)) (node (node (lf 30239724199971) (lf 128657088397396) (lf 30239724199971) (lf 30239724199971)) (lf 9298023808194401697964) (lf 68725718605909) (lf 141304358887615))))) (node (node (node (node (node (lf 286739) (lf 140754602934462) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 126458199326806) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244535) (lf 8389369933)) (node (node (lf 927837191354318982) (lf 3195211) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 6644342851) (lf 1892455)) (node (node (lf 7896026202252887867526) (lf 14362402902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 522448346657619988) (lf 6241755211) (lf 15906726061)) (node (node (lf 6375858207) (lf 119858042454056) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 4353854988144777773126) (lf 8523800663))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 31338833158153) (lf 139653681234026) (lf 31338833158153) (lf 31338833158153)) (lf 106115691405487) (lf 1826911)) (node (node (lf 10134659219) (lf 10201636888) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 14295867589) (lf 1071984270166769830)) (node (node (lf 119307817394325) (lf 11275477032) (lf 119307817394325) (lf 119307817394325)) (lf 4353710855362368028694) (lf 6376005711) (lf 69826438324327)) (node (node (lf 2214830105) (lf 138550545711156) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 48934106603593) (lf 140754200363224))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160357) (lf 9371810785588751548574) (lf 140202699579599)) (node (node (lf 117108257235091) (lf 14362386518) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 127008023109831) (lf 136904835915945)) (node (node (lf 102815008792731) (lf 14630920282) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 663631) (lf 1144045712428351662)) (node (node (lf 11208532131) (lf 117660227125306) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 5973286937) (lf 68726792364093))) (node (node (node (lf 1679533) (lf 3162407) (lf 1679533) (lf 1679533)) (lf 10994736874783114616866) (lf 141300197744825) (lf 50583441113120)) (node (node (lf 47830836387863) (lf 10201653272) (lf 47830836387863) (lf 47830836387863)) (lf 864788446778294416) (lf 58829979607107) (lf 130857723322570)) (node (node (lf 10805813403) (lf 10201137176) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 51132995510293) (lf 974931)) (node (node (lf 99517413531813) (lf 14227767368) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 122610245001371) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 139652339056726) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211759) (lf 121510733455565)) (node (node (lf 401425) (lf 3211625) (lf 401425) (lf 401425)) (lf 12684992683) (lf 13624713411) (lf 61029808136231)) (node (node (lf 31337759301641) (lf 15436144742) (lf 31337759301641) (lf 31337759301641)) (lf 12416622741) (lf 7315497029) (lf 16980484269)) (node (node (lf 14966595743) (lf 138549740404776) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 4353854988144777674774) (lf 7986667575))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (lf 3837174991453258285064) (lf 106115691372703) (lf 6376087583)) (node (node (lf 1237139) (lf 12080685108) (lf 1237139) (lf 1237139)) (lf 7449600047) (lf 47833655337027) (lf 7047274569)) (node (node (lf 119309428007049) (lf 12215001142) (lf 119309428007049) (lf 119309428007049)) (lf 12416639127) (lf 7449731143) (lf 69826438291535)) (node (node (lf 88521357631641) (lf 12214403126) (lf 88521357631641) (lf 88521357631641)) (lf 103916399583387) (lf 8120901719) (lf 8523849851))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (lf 128105521160329) (lf 1581121) (lf 1144036915530088606)) (node (node (lf 117108525703317) (lf 15436128358) (lf 117108525703317) (lf 117108525703317)) (lf 4362477615) (lf 1035945575865442438) (lf 61030211084363)) (node (node (lf 102815008776339) (lf 15704662122) (lf 102815008776339) (lf 102815008776339)) (lf 31339772715033) (lf 663625) (lf 60480388137040)) (node (node (lf 1368227) (lf 136351925076026) (lf 1368227) (lf 1368227)) (lf 35738221977629) (lf 119311441764505) (lf 563017030879117372))) (node (node (node (lf 647185) (lf 3309867) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 141300197728433) (lf 7181459523)) (node (node (lf 84022336846697872777953286) (lf 12080701492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482899) (lf 120410282221763) (lf 130857655943338)) (node (node (lf 10805813397) (lf 126454038577176) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 4280040988602572242964) (lf 549504033510670418)) (node (node (lf 6641602578041397330052) (lf 15704342600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138589) (lf 120960977551514) (lf 572024230805094494)))) (node (node (node (node (lf 1335431) (lf 1157564759124410560) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 138553095848026) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 34638576148527) (lf 139103053766813)) (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (lf 15906250925) (lf 46734143692867) (lf 4353927054535982366758)) (node (node (lf 3246879176145877762056) (lf 16644104312) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 103915996881045) (lf 14027432133) (lf 8523735147)) (node (node (lf 12819095703) (lf 105565196386356) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 122609976533143) (lf 545000433883217976))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (lf 101716168335525) (lf 105015911309471) (lf 8523604047)) (node (node (lf 46730922074131) (lf 12483338298) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 7969822186296669536392) (lf 12886089792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819292311) (lf 13893198023) (lf 140203773485263)) (node (node (lf 725166411895472272) (lf 126456051843126) (lf 725166411895472272) (lf 725166411895472272)) (lf 12550758555) (lf 66526426882073) (lf 8523833451))) (node (node (node (lf 1286289) (lf 3227927) (lf 1286289) (lf 1286289)) (lf 8560118005452542083208) (lf 292768064666533936) (lf 6376103969)) (node (node (lf 7822122132367603810436) (lf 16644087928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91880723694654925561987088) (lf 3837319128084159971396) (lf 4501501009324950700106)) (node (node (lf 837756402579759250) (lf 16912621692) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 6107603027) (lf 60480119504944)) (node (node (lf 29140078338083) (lf 116561118134336) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810909) (lf 119311374647448) (lf 141304224653501))) (node (node (node (lf 1433745) (lf 3178821) (lf 1433745) (lf 1433745)) (lf 837765199746654370) (lf 7121298999747529801888) (lf 15906709669)) (node (node (lf 100615985504407) (lf 12483354682) (lf 100615985504407) (lf 100615985504407)) (lf 1532067) (lf 129206509461699) (lf 7315742765)) (node (node (lf 14832345237) (lf 139648178307096) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 119311307415701) (lf 8389566549)) (node (node (lf 30239724216359) (lf 117661971955796) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 6241869901) (lf 572022031244836926)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 138553901154406) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 995415378645057692)) (node (node (lf 1812111379) (lf 1106053) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 11953868503918561476612) (lf 131407143297191)) (node (node (lf 119307817394327) (lf 17046757502) (lf 119307817394327) (lf 119307817394327)) (lf 279253966913847318) (lf 15906611405) (lf 7449927759)) (node (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (lf 549473243426676762) (lf 999917878962077846) (lf 141303956185305))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (lf 128104984289447) (lf 140200551833775) (lf 140202699612375)) (node (node (lf 46731190542357) (lf 1089608) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 98531217821735768159698950) (lf 66527500509225)) (node (node (lf 50031738724379) (lf 14228267092) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 16040714439) (lf 1144045712696983758)) (node (node (lf 1335331) (lf 139650191573046) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 66526426865737) (lf 8255266875))) (node (node (node (lf 1417349) (lf 3178785) (lf 1417349) (lf 1417349)) (lf 58826892337187) (lf 292766964886405152) (lf 423388948413939744)) (node (node (lf 17044108140563) (lf 17046741118) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766697) (lf 3837319128084159954952) (lf 131407546245323)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 5839151171) (lf 958563)) (node (node (lf 99517145063587) (lf 128655746220096) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187741) (lf 52233044189259) (lf 140754468831420))) (node (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (lf 1417261) (lf 9445602264933327044768) (lf 15839592612)) (node (node (lf 118209782145171) (lf 1105992) (lf 118209782145171) (lf 118209782145171)) (lf 33538661720085) (lf 1053955576194228418) (lf 8389500973)) (node (node (lf 2214846487) (lf 105564391079976) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 118761551593620) (lf 8121147495)) (node (node (lf 56628003266595) (lf 136353669906516) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401697948) (lf 51133398294557) (lf 141304358756543))))) (node (node (node (node (node (lf 548883) (lf 1153061708313116862) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 128657222615126) (lf 127004935774371) (lf 127004935774371)) (lf 35738356244527) (lf 8389369885)) (node (node (lf 1187857) (lf 3342667) (lf 1187857) (lf 1187857)) (lf 7315365933) (lf 5033746499) (lf 57731273252903)) (node (node (lf 7896026205551422750854) (lf 14630469639) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 522450545680875540) (lf 7315497035) (lf 139104127639757)) (node (node (lf 10805829787) (lf 126455112319016) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 3468384250458863616022) (lf 8523800631))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 57728185999397) (lf 138555109113976) (lf 57728185999397) (lf 57728185999397)) (lf 106115691405471) (lf 6376087639)) (node (node (lf 10403094675) (lf 11274616837) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 954875284410613892) (lf 130857387475110)) (node (node (lf 119307280490633) (lf 12080021521) (lf 119307280490633) (lf 119307280490633)) (lf 531458844581478422) (lf 7449747535) (lf 61030076833839)) (node (node (lf 4362346525) (lf 139650057355316) (lf 4362346525) (lf 4362346525)) (lf 105016045559963) (lf 66526426882133) (lf 140754200363192))) (node (node (node (lf 684626317392527492) (lf 3293455) (lf 684626317392527492) (lf 684626317392527492)) (lf 128104447385737) (lf 9371810785588751483038) (lf 140202699579551)) (node (node (lf 117108525670547) (lf 14630469637) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 963883583311200390) (lf 16712016041)) (node (node (lf 120407194837147) (lf 15435874321) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 5436448841) (lf 7449976937)) (node (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 8120901657) (lf 563017031416119388))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082665643) (lf 141300197744817) (lf 7181492323)) (node (node (lf 47832447000599) (lf 11274616839) (lf 47832447000599) (lf 47832447000599)) (lf 1499317) (lf 12175256455500821782594) (lf 130857723322538)) (node (node (lf 10537361557) (lf 116558433779736) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 4280059004650550607940) (lf 1007715)) (node (node (lf 11611218085) (lf 14362001480) (lf 11611218085) (lf 11611218085)) (lf 139100906021037) (lf 122060556427466) (lf 69827243532351)))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 126458467762266) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211743) (lf 139103053766869)) (node (node (lf 663569) (lf 3309933) (lf 663569) (lf 663569)) (lf 15906218155) (lf 13624729795) (lf 4353927054535982596166)) (node (node (lf 3246879176145877778452) (lf 15704342535) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12685058213) (lf 13758980293) (lf 1135037413930401964)) (node (node (lf 10671579287) (lf 139649252048936) (lf 10671579287) (lf 10671579287)) (lf 7084382990303170461848) (lf 4353854987594686316566) (lf 2039929))) (node (node (node (lf 1613957) (lf 3211529) (lf 1613957) (lf 1613957)) (lf 3837174995301750325256) (lf 140200686117047) (lf 6376054863)) (node (node (lf 1269907) (lf 12214255621) (lf 1269907) (lf 1269907)) (lf 4058562945784431853606) (lf 56629748359235) (lf 7047274537)) (node (node (lf 6789122479188201341064) (lf 12482723857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091751) (lf 7449862223) (lf 140203773485287)) (node (node (lf 106113677910173) (lf 116560447045686) (lf 106113677910173) (lf 106113677910173)) (lf 12819325099) (lf 5973401625) (lf 8389615723))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (lf 6789194545579406164104) (lf 35738356260897) (lf 1144036915530023070)) (node (node (lf 117110136316053) (lf 15704342533) (lf 117110136316053) (lf 117110136316053)) (lf 3288703017) (lf 44535120453701) (lf 61030211084331)) (node (node (lf 120407194820755) (lf 16643981329) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136297) (lf 14027440272) (lf 60480388137008)) (node (node (lf 1400995) (lf 138550948364346) (lf 1400995) (lf 1400995)) (lf 68723839311925) (lf 136903762043033) (lf 4612235521360850026556))) (node (node (node (lf 385055) (lf 3309873) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 141300197728417) (lf 7181459491)) (node (node (lf 84023517438318590189256710) (lf 12214255623) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1532087) (lf 129206375243971) (lf 1941613)) (node (node (lf 12684894365) (lf 128653061865496) (lf 12684894365) (lf 12684894365)) (lf 106115288719529) (lf 4280059004650550493204) (lf 8389599349)) (node (node (lf 1368103) (lf 16643981384) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 122060489179290) (lf 572024230805094462)))) (node (node (node (node (lf 1597575) (lf 141304291885248) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 139652607492186) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34638576148511) (lf 139103053717709)) (node (node (lf 1712273) (lf 3219847) (lf 1712273) (lf 1712273)) (lf 12684992677) (lf 46734412128323) (lf 4353927053985891008550)) (node (node (lf 88520954929301) (lf 16912449543) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 15906513101) (lf 7449960527)) (node (node (lf 14966579351) (lf 12080185396) (lf 14966579351) (lf 14966579351)) (lf 9150449853405299277976) (lf 122060287959238) (lf 4464643554372395663416))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (lf 92919941079177) (lf 140200551866551) (lf 8523603999)) (node (node (lf 46731190509587) (lf 12885426181) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 56630687883331) (lf 8121032777)) (node (node (lf 7969822190145161576584) (lf 589841) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282290327) (lf 14966972619) (lf 140203773485231)) (node (node (lf 864779649745649808) (lf 128655075131446) (lf 864779649745649808) (lf 864779649745649808)) (lf 855787295844155546) (lf 5973385289) (lf 8523833435))) (node (node (node (lf 1417361) (lf 3277079) (lf 1417361) (lf 1417361)) (lf 8560118009301034123400) (lf 292768064666533920) (lf 6376071201)) (node (node (lf 7822230218758660702340) (lf 16912449541) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318524526761) (lf 3246987285079943315464) (lf 4501501009324950700074)) (node (node (lf 981871590655615122) (lf 17046683665) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023605) (lf 5704933443) (lf 59380607877168)) (node (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (lf 95509714816837451367415836) (lf 136354006220952) (lf 141304224522429))) (node (node (node (lf 1695889) (lf 3227973) (lf 1695889) (lf 1695889)) (lf 1053937981860438178) (lf 9445602264933595545776) (lf 15637979301)) (node (node (lf 118208171548823) (lf 12885426183) (lf 118208171548823) (lf 118208171548823)) (lf 1532051) (lf 129207314800843) (lf 68726792478797)) (node (node (lf 14832607389) (lf 98967321215016) (lf 14832607389) (lf 14832607389)) (lf 136901614297257) (lf 121510330671253) (lf 8389566517)) (node (node (lf 56628003282983) (lf 119860995244116) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 8389369947) (lf 4686022498755334094910)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 139653412798566) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672815) (lf 1135028616763703452)) (node (node (lf 5570207763) (lf 1187845) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 117111747289283) (lf 130857454854342)) (node (node (lf 119307280507017) (lf 10200743953) (lf 119307280507017) (lf 119307280507017)) (lf 531458844648726566) (lf 8707854109071898132676) (lf 7449927727)) (node (node (lf 2214846489) (lf 126455917625396) (lf 2214846489) (lf 2214846489)) (lf 549472143847800858) (lf 122060220711062) (lf 141303956185273))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (lf 128105521160359) (lf 140200551833759) (lf 122610245099679)) (node (node (lf 46732801155093) (lf 14227767301) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 118211393151171) (lf 13282196222757367775272)) (node (node (lf 50031738740763) (lf 14362001425) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 16040845519) (lf 1144045712696983726)) (node (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (lf 68723839311931) (lf 48933972287513) (lf 8255135803))) (node (node (node (lf 1679493) (lf 3211553) (lf 1679493) (lf 1679493)) (lf 58827831877675) (lf 106115691421881) (lf 51683221241888)) (node (node (lf 30238247673875) (lf 1187847) (lf 30238247673875) (lf 30238247673875)) (lf 797232803100295312) (lf 1663051) (lf 131407546245291)) (node (node (lf 2214830101) (lf 100065759117336) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 5839151123) (lf 958547)) (node (node (lf 11342749859) (lf 136352327729216) (lf 11342749859) (lf 11342749859)) (lf 139101174472891) (lf 122610379350219) (lf 140754468700348))) (node (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (lf 3020251173) (lf 9445602263833815416992) (lf 15570862244)) (node (node (lf 118209782210711) (lf 14227767303) (lf 118209782210711) (lf 118209782210711)) (lf 270246767524872212) (lf 1053962173398221003) (lf 13429788191944845393964)) (node (node (lf 6375612447) (lf 11274879016) (lf 6375612447) (lf 6375612447)) (lf 136902151184565) (lf 120960574849172) (lf 8121147479)) (node (node (lf 56628540137507) (lf 138552693194836) (lf 56628540137507) (lf 56628540137507)) (lf 9298010295745849426076) (lf 6241820749) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2477936 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a3261cc6a90d8225240fc8c3785a608ba1b5c093012201cc4708103020e0dac09c4c358b4e154c3bf8588986716a43bc8bc4986301d402b88030fba1b9c1d28c2f839e09d2616c7a908be01d403983e516461102615c2d30e9d30a62a98566984f02540488c2586ee2baa611c7150fd9308630785e6983f0eac0aa4c1d86e624b260dc6010f8d30661c187a6982f154c2b54c158aa61db2609c2110d4d303602c8055181930460d48b42981f13f42f74c0d8ae61872605c40b1625302627e85ec980f1c943474c058c621fb2601c5530c0215aa600c04315cd2ffe3a68bfd8a9a24e25fdc7130db52fe61698bf78a9a1d5a5fac781125a1df44a4833d06c224945f9c095012208341274bf18806106423d83df12612fbe392869097db0d943cc4beb8c4a179a5f4c40506412f9e049809100e62384067812f05da0b9c0834be58aae156453b4be385d60bb400f4be18f7a1db25efc80b0fb52f7607381128347068c05d810e9043225c4104a7d94fa01c25edc0e706451b6e2a6874c8a0f1b6c36b850709cd2f663da872508222aa25ebc1a1081e116a5eac38304b12efe04a809306ae0d145df893497a702ec1814bd18352198a5e7c3bb08ad2f362aa85f30acd20ce419805297970d144244bc9878a1f2a5e3c42908f52f162a98bc3817e15aa40fc35d0f29207640f881c978312d42c24bbf925a2ef6217847c977702fc1814bb98de21f1a441c40b0fe50ff644a888287f70ff403083fa976f1eb43e54bb5815a04025d9c36f15d7083412b451787e62baa28ac5170a2a19ea5d8caa309f52ebe400880508662a9a5d6c519094d2eae5d3870b0e1a2a1c0338ba987e61f7a5d3c7db0fba0fc45434ba586b2010c08a4ba3941a172c5004ba18bde179c2cf80ab0c2a05525cfc189032a11ea543c615150d2e76217880497371af45ccc3610f312e5e2e6859a972b1edc3f84b938ee60d5c5854b918b5a1e525c7c7b716b12e363be86b10f212e2e3dc87f097131aa43c84b878ee621225c2c6ef0cf52e0e3b9879297031aa43c94b7f8e221fb25bec6b10f252dee2d0879896f31e043c94b778d7a1e625bac1ef063d2dce20c8b1296e30a5c0334b6f8b421e525b6c4110fdd2dae35c879296d30e143d34b678b9e1eaa5b2c411063d2d8e33d87d30af12d663c38b5896c310445894b5f8b421ea25aec3850f552d6e1c287a896b310443f84b5788161fc25aac3f50fb92d4e3bf86670d562d4625a868e969f0d7458a4b4d8ef61e42293c5250a4d2d2e3558798963f009c0118b1e96931adc3cc4b4786a221263c08794905701c44158848968b0f141ce4b438a9a198a55ec77715792d0635684dc967f122c264472d8f061cb259ec36d0f552cee1f287e096730fbc3ef472d8e5a1fb259bc783166b1c6c3f64b33879e115a598c2d308b52c963138b24965f08343504b2d85a608c2595c64516531ce44004b27857e0212592c5f70cbd2c8e1b687a88a4f149c3f64b2186fe1ea258fc6010ad12c7638d87ee963718943f84b198046008408a4b178f022c3a2b7c7f10a5e1fba2b4c5690ebe15ba42cc89710b12c563b98794962718c43c287f0962313e42f64b0f8ede1e52586c7210fd92c2e3bf879496130c543404b078c721fc2582c0270046154c2b64b03877e1f2a580c63b15ff13dc2f74afd8e1a019a57dc6c515f30e243d34af78b961eaa57ac5cb0f512b16013802315892bce1bf87a695e318942cc4aef8c7e167a576c4f90bdd2bae1f8806695d320443d44ae78a9a1372572c02500460c12571c3830f552b861bd81e904a12b7e31e859e95bb17dc3e54adb85e60bc400f48679126219a56cc81115af0dcc3d34ad5901a1f6a569c5cb15a32044567c3730f512b3636087a495971c043ee4ac989721614297868e958f12a42c2487f912621fa562c5550ad92b0e1f7847e958320341f787dc957f1dcc3cb4abd878a0c0255dc51900cd2ae60bb86210a2214743754ab78aaa1db2551c51115452ad62e58598956719fc33e851b094d2a9e29e8aa695631cec29e8084955f09cc3764aad8ee21e42555c2070d8a1a8a554c77b0fdd2a9e161808494d31ddc5344aa583f21a42551c5130fb52a861d585e8953f099c1db4a9d81d603a454dc1ff0402298e531800a953307443404a978876191c4044a9581620c12549c1530bd12a460738320951f07e418f4a8d81ce1622545c51d0dc92a26340867b0d8e07b2543c61300cd2a161f48a7095070bd417b801e95031b9c376829b0a26019a53fc80b100929f6420882380a6208c41a4a7b8e261a4240ec81d001529e627c86ea94ef002c029881d112a20ca53ac80b100129ce2d0879094e31c24383806694df13dc536c6410bcd29ae3c384190fdd29a61e787c894cf1e243474a6589e61242531c0711042225c4204a61908201c252fc34b0f25297624686e494b71e043cdc6ab0f211e663cd87590f31296610386a294af03e42cd4a558d561df43c94a53841a1a8a528c1e305da0c4c00f8a4f894615f2526c0cf0af9292e3558a498d6e27aa523c1e90cfd2916355899e94870d5c4d54a41935628fe1b08978947b1aac4fc4a3b8b5a170c4f34a39935a16c44d84a37946a26ac1ab8990946b0d141a58994946328c4519c5b90b5a27d2518c9fd0b462822517c155001a019a516c02b014e059c0aa807300cd) (ReplayFast.packedGroup 6 0x25446798cf7185a1d14360867b0cfa33ac30e84a309f61bac67cca8304e930b602b805510161f743d4880508be30b41d183f899ef01d403b87430e8233d64058acc99e701d403b87d30e022b343a04c6b8e2231ac377893919e31adc36d4c6b8e2225146358ced12b133be35b85bd155933b63bd8cc98f6e3392635cbfd18d624d44068cd3199e1f7449683ef177e24a43b98cc898d7303402c805517fa18746358ced129233bc33d86991272165c1b54cef981a016402a8bfd0c3a31ac676894911422384251893906d6165c2cc8699015a19f40e4801e86d71adc4a0879917260dac4944ced80ee1a143be86ab181a25145fe88e10be224e46768b3f0b2e25043138c7699db31ac3c7867b0d021b240f489290ee61e42675c07700b200740e384fb0dd533a63db87ec99cf1dec672c62b0fd9338e0f486c30cfd338620587ee95870254049837f1585337e361867a989f0c8454e831e977f0cf45df8c4f1251210e421807099bb1adc3c84c8988061fda643c92106c624d2606c5a1128a024c048805500b218743108c0d1912321c09785d1067a24e45a48950990f16842f88c8712a2172c49c8cd91281336e3d1847c99b3189c6294cd38f02333c4964c87990e25645fe878f0b4224e466985d6990f17c43158c8699a3156c2c44c8999a2256431580db0b4232244a0855b0f0a1622644c5f10b96322266bc7250fd9335620c87f099a316845fe8cd10b9624e44a88cd396923284637892d199e24d2668c07311c225042ad862719a21dfc4a885d1015a040a668c94101b616842c44ccf901a2e72659ccb3100933363c68ccb8ab6189c2c44cb180b201546588620999332a43c94cb192aa32cc214893517fa17c447088a115060ba41d889290bde0f3c3bb84f91961331e1dc87d0998b006c0a98c0e9967016402a8cb31016203c4aa89350c4233144a686f10be20ba46608928998b25545fe85f111c2228454182e9197624a4661c6ef19830f3c3bb87d0997f238445086df19762a0a65cc76f196f1ebc5dc4cb392a20ba4494877305de24b41a282f705ea2ff44048cb300ea01cc02b8055196e32fc0ab83b7197209da65fc2e912521dcc177892d068a1e04307893d197b16e43ca4cbb89f229e41da85ee996f0ba4494877305de24b41a2805900aa188c3108cb719731cbc52a8948996f0bd447088a1150601dc03a805900ae1d043878277076e178c2518cb58cf61a642484cb397fa01dc03a88e100b2015c02a88a10fae2a0c17a82e90756202431085ef09f212343a0870f0d0219ec36181ec99632534657c7af0f9530c60498091070a174464f4bfd986218942f88bfd0cb530c661889410b5624e2656c7b10f9532963d887c699470ea43754c99901e0254049842f06e611f25e4c7b3179130ee64c8b0a86d70d2c1b18c3b125a248407880cf06d5326e1a58b1696071ecc5814c998b6224e2649c7b3078a1f3a645c07700e6194262dc043045930c662d8c991862329457a8950986332646498c31191625544ac8c5b0c4a0cf464d8ca312a132a635b893899371eb42e58c9b0f49329e03988e1023202940804c99993224b46188959191625543d68c9318b618942f8807700e6193c2ef8ca512a2172c6548777125232b465387aa995b25643d68c9b8d82326a653c37f194d32a64ac89550f5a32a4656879f071224b403a88e10fda1fc463087110e3610644a6894912621a845578214995b25644aa87ad0f561f1c03b80750dde1bc44a686c119571d143724ca9925a25643d68ca796b224d2652cc5b193224b46508c31191625546498ca398d62c3a650c09301220cf41a28351125224842e68c9f819e04e264ec6ef0f8d326664c89510c4a17c46434c9b966a252264ccc3112b2322c6498c5b0c4a01dc03985cb19321ea432785df102e0b9c4aa87ad012a024c02b80550fda1fc463087110806253423a86ed07520ffa64ccc3112b2322c4aa87ad0be20dcc1b689351252325e1e78c958eee1f2a649cc3112b2316c31285f10ef61e1c4a8892d0b9624e46478921192317146294c8f8126024407c8c8d86f204da645cc5b00ee01cc307864e9863015402c863d0c42316c31285f1186232264a88c8798ee24e25dec095012620345de4c858e2631ee333868e98ef15342e1865a9863202c2e587a518621b1c4924c319016172c3d286a90f52189402a88a118fe252463b89390a9a30c449a838b124217140218c7a986324e42a686a91861320e1dd8300990307e41154c7f901631f62e58acc98f7137426d8493095215f42cd80a501a531e62e2866498630b4c40587570eaa1bbc38887131862253263bc93916b62c84490893518eb06a42e2865e98e7130c2484c7183d21b22637c09301220cf41a58363125a248407c85cd026d31b607c8b9698d7170c49c4c698b861e52633c5cf16b531962dc8aac98b724f431285f118b5318e4a68c618f6a308a62fc71b0f061ed43f64c5d8d821d1262dcc5512711e6e3b885b90f3531662dd8c3e98af02fc1824c558b6e314e2a6865a98a30b4c22a4c4d8126024419e835d1899313e04a8093067a0d2c5618934989b248407c81369897016402a862298931e245e04c4780ae22840e481ec988b2f0449c4c438926159a620cc3d127130fe0d4865e987b1e242a98bc09877024c048833d06c604dc4904a8d8f1a)) (q (ReplayFast.packedGroup 6 0x168c643894912b218c46204d458f5a30126a1c7ad0f8d33e63778c4b85a61d5a085c95517fa321c4a4810b197e1c6c4ac8cb112621ecc03a880f00e61c444048441126a17c464b82e71251042e6438949196624e425a85f11896042c4a486ad1271042e3c488df01260244043889f0d2a1a3c3b58669127216ac2a68c530216162c317892101b62a7467c81369a2b12d449c4c4b92aa312c6598c8712921e245fe85f10ae224e425a86ad1a2a1da43af876b1a8632fc3474d438f3a34d65c287c69a2b321c4a48c4b12721ab465984b50a9a174449085a10f1217c4085c4db0b16042c3324cbf8e221c6c4008958990f1b0468a836b17fa34d464389550eee24a45f182e909f234942f74c8786d62ff403a80571142238402c860f0e0219ec2538c87003a29e465f82749a6b3454360836b196617c469a89550c1e1c0449e8d398cf6154c2d18c429a6b3454360836b19662ff403a80730be21f0c49c8d3912b21cbc40088090d3e32c44078d35088134e63188c529a2b1b0468a8d390f4935062d78c3e9a73253468a8d3912aa1bc43d78cb30be234b4658880f126224d469fc3bf0f9934f63188c609a771dd43e34d39996634e43d24d158d82016402b8d150e1e015431185710cf53456659894d1a2a34e64058d2d92b2346631887150f6a1e143f64d1599660dac307893d0d8216043d38d150ef224a41c285d49a2b32cc1b5860f0d821e9c2d085811a2a1f7437785d507160e3449c8d17926a249435d8bf89a2b32cc1b5860f127a154c2f887d9188619ea67cc379125932ce1b58bfd00e62284470894119f2254468c8d2d0b9e32cc2cf8bb5066e345c69c89490d461e7468a4d3991c222840398bfd06d6250468c8cf912a232cc2cf8d2d0b9e2ed468b894d0cce2b6c1778ba1091a137c49887bd05e20b9c02b8a890dde34de38986d499ff06a422b4cb389520dac4a08bfd00ea228447080771a6a24b469b85ef1a4a0ec41da8a831966130c4a48cff0e8a1bb267fc9590f0e24e44a689590e4a199c67f4d3797fa0dac68c8d35125a01d402b88a111c201dc02c848f09fa2a0c4988d370e02321a69bc8e100ee123c264805909fa1c4439789591a5f1ee45354d2d99f2254468c836b12822ff403a8073114223842cc85971a5a202c40287a91a5e0cc422083b11a6e2a0a696c36b12822ff42cb8d2d1a6b347469b8ada9a5b25645fe836b128233e44a88d190b2e16643078093012201cc02b80551142238402c892d1a5a24d42088d35015a2ed409c80d905d20bac516801f1a6f123c2f74d3592b20cf449687871a67036c1904d2d80e623844088d2d0f5134be1988d2d87162ed268ccd1919f225444a0805500b2172c3114d199a3225542f88c4b1a5a24a43bb8d2f179224c2698c80f0f5134be2f8836b17fa25042cc8597012a024c45088e11506123c24585ef0afa0eac1d88ca7196611d44ac8d1f126934b66258cf912a22ff44a085991a3201cc4708c311769347e3d68c969a33250467c895117fa015402c86230b962ad42cb80fd0b96323c02a88a111c201dc68f8b3f0afa0b9c0694d138b422c5a688cd050f25340e6508b1699f307744a04c878dca1b9c27c81cf19f107761b585f11a32183c4aa876f1a060dac68c81dd12721adc30789550ede16846898c8712920dac0ee8d1912721adc30789550ede16843c78bfd0e5e32a4404881b085e3442643c36b1a32077449c86b70c1e25543b78c869a5707a43404d298f6a1fba659cbfd1965349e0f4824e9a3334644968781127a33bc49c4d2580e60154691c0af02a934863808cba9a3324f468c89490f371df43cd4d1997fa346407c859f1a3f130c56dc8a111c22b6a68ec07300aa0bbc68dc2f302a934660ee878f0bb1345e2cf80fd05de0bc45d084f9003d345603a8077066e0cd435388050e85344e5a689589a2324b43c087909a1f006c26181010b3d32a63978800990f1684626c77d0f2107765fe8ca9190e2554687859901f224840ee89490efa1dbc2e3879083bb343c5fe859901f2248407e85971952228447084c31272007c2e481dd0f312fce021892483bb0cf46268365125224940ee8bf297c722844708be29a1f24b43c08c8712aa1dbc654879300aa0164650862299a70e1c23a4c8799520dac5fe860f127a16e463287990ef61e042cc8959125a334c07c8c869a1b170c3cc4c1d8b861e425f8c0950126100c5f88c1d08f92fc604a809317e1342e169845c98a716ac6294d098c562e52683c2070d410dae02a805906d61882682c6b11271340e65b894c9a031c443f74cff8d5a1a3a67ec6c10d4133ee2e4879898d71c6c554436b86d624e2616c55b0c4e16b42c24c0d83921a02528c3350b310dae52889510d6e30b4606805500b231ac406861d126a170c1b58c6f0f3131ae52889450be225646358950985b29444a88c2d128a2ff42f8893910022564635c62b18ed2946616894517fa31ac4a687bb14a21b044a4871319fa200467d4cfd901633ee4ac878319c929466168c6b129a30344a2805700aa228447080590f561e9440587d312b218743158cfb0d4219f411a81cd14a207b267dcc5f129133662d58cd899ef16ac679c4b519d7153426a4c6b80ea015c450807700b21c0437386e509f60074246827505d22a22616cc0d17fa01d402b80551142238403b805918d6) (q (ReplayFast.packedGroup 6 0x20444ff87ad0fde0f64480893d084a109c0428af90d8a23046e184c115052df658989f495f30f6421189af085228043c389f915f227f46d18da116fa27926f9c787147a1e4a6f2c9f709ee2c041d986ec9b9b13dc2a04db988061eb45544af993f20f6421189af085228043c38403102227fc420c71b08db1eb43f743d995f21aa417789af120224f446083d91be6279470e89f91b720b6c35b89fd071236bc3d5846d1022203c4ff8a010f0e37344204de189161a8a6e6c5cf1b9a02043a18e130cfa08cc6f086a29b9b021429f8d0f150536e64f28af91c3e36e44f28e1d1bc936e64f28af91c3e2be41ec86a905de26bc1c48811101e0ba44ff8a0113321ddc3c38db9077221043d58901127a23042e78dcc9b7320444ff880f14022be44f2838905de26bc3c386a90f5638744fc83d9120224f446088410712173c0238db89c271c1436f87030e62384c1db4e2583de12a43514e2383ce0962710c6df0cf937ce57c8df313ca38744fc8afb1c3f1adc4fe4e1d8d5a2be270dc6390fd938660f78df49c2f1bbc3e44e13810a05140334df395f237cc7098af913f2383e35689e49be72be46f98e0e9b430d146d04e118b8e2d3a6fbc1e70cf937ce57c86a9127a23044078811140227fc6f987ad13ca1ab44fc8df707720f741ed80671c2a379e6fd89fa908335144fa43d995f20f646f38e0e906b08cc350472982ca11e2156c7ad1c0e1ca40388841112e20d415686f90dee014a1ecc71115f20f647088a010e3627e4709c6a912022304350869f04662a0c245867e87b32be43a38e1307720f641ef899913fe1ddc7088ddf1401385638186e50a1e19ea709c7111c22280438d89f915f2383c6fbcaf90d52240449e88c1071211d4350869f04161eac54184c3098237da708caf9101e383e4fe86b713c93836377874e907f20fc0384dff896a31ea57ccaf913fa368c6ff4e0b833a1992704c4db09ba120c24e4e078c0e0f543e542ad8f921f1c1ea83d30c0a014a155c2ad05560c7a702c4211c0718dc3f840bb81760f54181483b80a6222441d4e018ab616126ffc2ef135e1e0460e89e49bfb1ebc6fdc6f10f9137e62fb89f69b9b259c02383431b9937de04281b10ba937ce3bb8da09bdf124c26a4de3858e096257cc6c715f20bbc4d78de313ea1e344078811140227fc6a2880f1402378c4fa89e505de26bc1c487110e361c544fc89fb0d8a1a7c35081ef04160ba44cc8df512ce37cc6f74df58f1a039c6e94df3927a23041ee83a9150137be2a68901127a23046f78a829be306743314def8982123c04286e503621bbc23a82c70ead378e6f18deb871236ba6f4c5cf0f51378e6f1838905de26bc40889ff05d226643bb8dad0b9e1e744b383431bd237ac4fc4ded8c5631826f5c901127a230402389991bd60ee42368dcc9bd7240449e88c1008e27942a682ef1b7236ee16387549b73095c23a820b150636e4261869f0b3e06346dd4de993ca1534480893d11821a146d685cf0f3a011c3aa874d1b0a0b1c37789fb04ae09640e281e71512086c54182c114b9378e6f18de78e22200c500871b1bcb2bec4fc4de38e222404460880f14021c6c4fc86c50d3e37862618a829bbf1eb43e448219042002a6eec5f7196d21de44988769bb70a8c150831e9bb302c41814dd787be1f726eac0a702ce03626e9c343064537463d88dcf8bee1f1a6e6c2591b9707441804dc981ce259a6e3cc6113f5371638888089b871c4434f4dc1876e0bd413b4dbf8f1607fc33586909b7b144c3874dbb8a7e02126dcc189176936de31e88089b6b0d143c94db3830e05940da4da79b4e1a3a6d8ca310f2136be36387a69b5b1b1c3d5423d847a11f26d5c4f5092136a62ad89f69b4f1dac2c54da593f231363558c4c9b471dcc6d0c2e91331367e06d833a90f7225443d4d9d88320e726cdca6b0fde366620589aa9b2f365c3c3878d1419365e4d88785137936563bf87811361364e50f87851409364630787df1b1f17a42f3829b02d22a8c0334445832a066455a4443888a01fc2214d8d81ce16cc2c54d8b85a6102c22a4d898c32185c0334d8780c601941fc4d858a9a1c4c3568d838de21d326c0c5a3185135fe3c58d7d8cce1db26bdc9cb077e2772559cab31af300bc33f4d778cce1a426bac405063d35ce0e8822c9ae3077c33e4d6f8f162a3a6b6c04309b12c9e01e8b269ad700ac017857c9ad302fc08a4d678b9615ea6b2c43f0c8e20126b1c915010935864028d5f832a167a6aec01b1ab7007417c4d598ab61db26abc78d17c120fe44a883e9aab123427e4d53896a35463138c409a9f02c40884d4d805600bc2bf4d4b8b4e2ab265fc809100210a440d4c87927a31163bf8c64977f01c407688451122215a5dec80d067a2efc5de892c98831e242c2410b99660dac085860f127a168c64389490f122ff42f88c41101632fc622893515863264494892d0ef22f14490838b12721e9c25a86ad0d8e24946a3c1f90d2931161b5810b190e2524659860f127a154c2d18789188a0dac0858cb30c5e11345fe8c87129231044058cbf0c1e24f46a38939101620142a985a30f12237c043805700aa227c2a684b50d5a13542c58695092a2a74380892d0fba10dc17383f89a931d6c3f64d4792921e2403a8077129a1d043898a7512b21ed46024c4186d6042c307893d1966) (ReplayFast.packedGroup 6 0x1ba275ec57d0916166a75dc5f714253ae63228647002d3ade20283bf08a93ad64698913129e25c432f865b034a067c759c54b0a8a29f2758c0e70b193a4674889749d5f3abc4bc836512bd3abe1a8834f12b53ab62e1897e9d571e443bd878113793aa62fb8a169d4f06340da4ea5841e1a9a751c9b9139a39dc5144ea1810614dc74fc6ed122a09d274ec7b30f5e272a74dcd950f213a6629d853709213a5e03c807d0c953a5601f803b0b353a4e4b68d8512c93a464b08e8f9cee257a746c533012d3a2e2d98a8c9d131ec43d78a1097df199c3c18bee9d0f17dc5084e859cf6366473b878313693a0e2058419135536663f88e771b313a0673b8e7f98c226da73ec19302a939ee4df8b59135135e60168d789cf300447188e569cef1e1c66a4e758b8a39ce2a68e718086136a737c6490a7e193c03f81970e8a1a642cd4e6d8a7e1d14326c07f0ca1192632680810c9139ae03e80790ca139a63d987ad13a1399e0cb81029ccb1da42c44e459c8a398e2e185c712c939164b885c513dd39067228e409cc3065c08340498122012272fc57d0af6146431081711cbb012409c4e5b9cb625e41a4895a9cb70d7c1a3895e9cb303342bd4e57894613e42bf86e5122a17b43818a2c9cab003400782f89ca7006415c827500ae004a728c96b01ce26ca725c01d039e13ec37648fd9c92392c47e49018dca14dc4804e4b9c961f1a727ce4d0c4215e2726c57d02ea15e2718cbfd0c1a38c2725c7c9078a17dc4ce4e498f621ecc4e34e4785be0a5414486e69c8b16b42e389689c8716b400f4e41941216bc4b84e3f933616b44d14e3d85f200ec01e833a9c7700b401583169c7300fc01e86a6920324043738e3792121a0271ac95d06f22642719c6e70cfa24260e789089c63177c308891500cd23f647e8ca5138d38be202834708a9300e4d682f105e6224a48ec4a3123313e424849158dca0a3c37649118f162412486c1a906be1172484c28b03d924162028347151d240652e84a509f61b9247ec5f7138d23e62d78a8c91eb168c60148f18b4a30f2476c76f1c51007e462801e91d3230447648e5917223a2470c8b111c9227646c88e09133235444c489791ba225a44ac8d11129224e45e8892912322b4448488b914a222a444c8cd11112216454888490e722d4439486b919221aa042c8a1010921a64508868807300a401c404980520122023c029008d011604480310089021644e8084802f005c0424015802a0212009c0130109007e482801e91db240400f48e991f2007a472c8f1003d238648c801e9133245400f4897923a007a44ac911003d224e47e801e912323b400f488b91ca007a444c90d003d2216474801e90e723d400f486b9212007a434c8e1003d01ee03d801e80f301e400f403f807e007a01ec03d003d00e601c801e80fb01f400f403b8076007a029c87300a5002e439800a80e322240384839912220e2414c8911051209e4488826904b224c412485591262152426c893109920c6449883090cb225c4424851912e21aa425c8971095211e44a8868908b2254432483d912a21423e0c8990f8119c6445867080e3211c0384839908a01c2029c83d00a520de41b8052905320e4029400b9052002a413c82700152096412800a989f1e2c6274e2d8f161a526d3c7891b4d30e61a38c3898071dd46014ac98f122b2254ec03315392a6e01a8a9a9a1f005c6874baf807e2eba05dc777017538163c38e049c571ddc7034d8d8f1a36326a2c7851a89068e1aa81a291071ee44414b738f722dca5a9c71316a538a63bd879297931ddc5e44b87868a2e1a5c9c5ad17252ac601f8ab081df00cc07741ab811606aa061c02301850b5604682d483b300940ec40ed806603b2101c035040512f601b84bc897700dc25d449b804e126a24ec0270939011601080449c4f1eb45344c8f9022375a561c8111585309e2e78c8e967f00fc59f4bad805e2eb25dac6c5184d153e01d8bb4812f025c2a744c7807e131a265c03f0995133601f84cc899300fc2644049807201222a8c0970aa1034e01580d281af00ac06b40d58056035206cc02b01b10b7e04a82de85c7025417142e5812a0b920dcc093037106ee04981ba808f00e402341b5812606d2553c03f154d040601d8100820700ec08141058076041210ac03d0429041e01d8106894f00bc25342e1812a0b820dbc093036d086601e8218843700f410d4217807a085a0f6c02d03d936ce0498db29bab00ac6ea4d558a1e355270fc1a906aa115a70ec1770c4601942004df389ee179a6f2c4f70dd5368620187ee9507131435343d9950636841ec8423135e10a45008787120224f42128427010a37cc4ff8de5080624f446087ef1a521edc4fd89f70e6238726f2c787127a2304388871513f638744fb87b71bc9387627b86e50dda29c41d986150bd937ce4fe83d90852280420187ad15520f642148a010f5a108c4d78787120224f42128427010a1c4438a8df29c2713dc3724df393f637962018b130fe227d43158de49b47171c3cc4da1950627f46d183d90852280421189af1b4237ca541ca831bd52be6201846c95070f6454189fd1b462be42148901127a10942138085084626bc20186c31b4227f450087871c2613144f28a3119b9384e3c38b750d45370e27b87310dc92a0e1ec8423135e10a450087870806)))) (q (q (ReplayFast.packedGroup 6 0x3cc648388c71042074c7b1472b88361fbc388872b1e612f960e981d717c93d9e06d810e9ec70d6462b4e8f9dd21fb43888e8f18c23cc67988a109d1f3ba43f8840b0836107420183991d1e27f446a8913129e3a8c4ef8f6512e203e41b8833b05e20bcc01e8ed30b423b42769c59b0b32130c25f864f00fe085a747cee90fe2102c20d841d1ec63d9474785a10b9e3b4a7b2c5f30aaa2f0a7b1c7ed0e22318479889fa9ec3155c2ac881c9dbf173c76f4e8f8f523c147b0838b1d1d3d8673b89aa9ebf1b044ed4f5d8b6e274a78cc98d130a18ac3f687111e623c625e1c5bb17853d6e31280db15693d665ab89949eaf170c4cb4f55890612f27a9cb5712f93d4676587929e9f153438a874c9e9b172c3d24f4b928e242c53e4f498352044a7a3c90d1c5e25d41bc89bc9e870d6c3c94c698b9a308e07c85988963308c2588f430c5626144ce8a1306b631a44f44f4389623d0a7a2c1ab0cc907de0fb81f314c5308e2588c231e8728a44d3898f1e830d6c4f986bd0f253c962e68578984712c4611898d144e27c42e186bd0f213c4e2fa8f0d8a8e196a611cee916ae3c347898c2319ba3c9279fc67f0cf60a640f64c239dd2308a786cc611e4a170c7864f3d831a193a786cf0d13bd12c60708ee90b961e9436084b1142a28ac50e8c7b8c562cd2464c2d3121912c62e587a50d821aa46b584b10c4a165c25488c912b2287c3f18c85144923263158945141e1c6c3f18c7b14211f8e38088c91b121f6a258c5cb0f4a1b0477487e30962269a79cc1f917dd1f8e3f185cb0f4a1b043d48f39131e287c4f985c512ea0de41c58f3b937a24444f147e39e7227cc2a687e30be2196a79cc5cb0f4a1b0477484b09e6f1534790c9d306e626b25d8c54d13d9232638687dd052e0a3434086e70dd6128c29c8bb08fc7172c3d4833d0f4a359c2bc80b10ce60c0c1dc87e289631fc43f6840b18c23c82070cee91cf6038446489ff142a2694505898d1456168c3f88e77081626ec4f084b11d92289a258c4b115ad3cce3f88e77081626ec56b89e0919323245188f331452263c76489a69e6723245188e7b1dd23ccc7978eff1dd239ec4648a311e663cbc63089891d92288279ac9a10e223cc2799cf330d521e445094f338fda1c447988dc70be61c5462a89ec9e631c043728bc58fb61f745518f28919339ec4648a0d1402285c4d385a30aa62f045068a010aa617cc2d187a71e622f144ba4f31867a0e2c4f183bb1e0f159c7858300919339ec46489f5140617cc66bcc5513cd232673d8ee911922e447978e7b19ae3c1a785c49303a219fa66bcf2f1cf63ba47858cd71cee26dc56b8c0b13b93cbe38087db0fba19ec28c8f2982ee1872785ce7b1dd23ca47854827904e215a793c215003a07145594f0b8fe239dc20589b515ae276a748c5530b092e462d185ab13c9232636084b1166a283a258cb350d8227e478482c98be63152070ce7b1dd22e440708a0b14560abc7638ad718162782157c6c101cb2cd450e40e19cf63ba4464898f141a285c4d380e10b5627ca070c55b12b223745e080e1143e03946be8a2481cb1c0433e87db0fba0a5c6c440e18ab62f0474889e306a6255c48d88db0f4a17444ba89f30352010c7858a250eda044c2c2866d0cde039407084a90962208478a86a314c21c440f78407059209841574f0b8e023c9c33d4e9195ae26f42ad8ef9151a25d25e0c6c1143e2f044f948c99cf63ba44648f0b0b4216bc7748c0b1d213c76169835308a93c2636089ea919339ec7748f0b1dd23c744648c0b13b123264a288c91e113cb620c83209e3b302c6308f1c9e5714f42634f298ab616142548b7f1e293c9e2b887da9e3b156c78e4f2593a63c8e4f688bd12723bca78ec7ed0e221c6c78e8ac7958e3c52790c71b1e3b23344a489db1de6286278ac6c10d3d2e4678a89a5144e282c5c8898c9e2b3c544d38977134638fc78e4f1f9d9a1e5278ec6b916993c5678a8a29131e2e445064f159cf63ba478a8f0b928223143f8840b1e153c5673d8ee91e2a22a44928f1b8fe2102c4be8ef31e3331844c44f159cf63c5278bc4a309213c5677487f108163c4c5c8c35b17213c4e4ef8c611e193c4616587549e1f107420d8a7c9e1b23544a88ef314413c2e4eb8ef318c2281a784cef31e0f31845084ec79cee26ea748cf051dd20e647638ef91d213c163d4837306f2258a781c5d11e030de43d44eff98c226820a0c14114ed3bf65898a2a9df7208442980ec9df3174476f4ef78a9a136a77ac08f0116198a779c87b0c32185c778ca710a2e1f72777c9d9122226ca43ac945002e004c00a886a8a133b244fe400b8936002c43c44cf8912148c2b585670172133c28488749ddb28043c289f49dd70de43d34ee98f721efc50b487b8fb61f7c1f98a7090eb126c43a887b103a19ac25d4ee788362efa772c85510853b8e2ea87a89dc30bc410b4edf87161ea276ecaa30922146c28c87da9db706ac76cc82910c13b5e4ce862713353b564fb862713e93b4e471891f12d63b462aa85f30cb6197c293883910c206ac0afc15f0ad53b3e1dc83009d9b3b341b0835712ed3b364be835b13293b2e765834f06b62642765c977068a25e2764c35b0f293b1e6cc8ec58f721edc4e34ec38f72366273dce7b1d8318ac3188a029cf728343138a169b33366473d4ebf84d2) (ReplayFast.packedGroup 6 0x27cc64181d303ae2f04360862f143e15344218a61096a3dac1108669104a02e460b422189b608843494fa997e2278c1dd8405137a3e845dd89749f43173c7804bf192b223745d548d185e20bcc44b422997e208a4468898b1f423b327d3c6311f093e8649288a9175523461148bf106b60d4c46889de9f3b3e6c108859f0c763dea7cdc211098a3dea7cccf8514113b3e38a8a2084532fc476782289f1f022404682309eff16dc4f74ecf997a234646a8951175508a65f882291efd125e2ab84970acd08a65f88f8f0c62189420587ef04520e64468805500ae32cc7d6422987760c045f88ecf1f1e18dc31a863108161fbc7cc81d10c4a1f6c2f882289f330eec70f8cbd0ac70c0c05c8913129e151e19082ab1dca03ba114c40b0776387c2b082290b4228c42dc8971184626e2114c40b0776387c2a382290f2a26e22a3c79512e108a61dd8b6f06061e54489894f141203e42cf84a913de08a42b384930d0108a60128be50ac6151c26b822909a93e3e3f8840b1eff32f44ef4f538a4e196a767ccbd13152fc67a98ecf067a0d041a983591efe3e3c5f88f531f320d047d387dd0fb60fc454388b11f562b5a7ccc35906a60d043f68f8f8c623e3c613c92d1242309c4a04f8f9f1e3e847824f91940e3b7c4b74f7f93563e4c78287a713ae16844e986310aa6161425a8f5e9d9f3d4c1cc8f9d1f523dfc7c886250c623e64767810b1a4a17a2767c3991d9e3e6c4628edf18ae22927cdcf9b18ae29c43888715140e184c5438a711f1625ba7c8cf9117e32fc43f84f919f223b3e76787de9f233ecc3f884031cee17c43ec8f910b46154c5e18fa308f23ec60ce865e9f231fc42018e77089a3e427bfcf9d07323ec47a98fa91f660c041dc83bb1efe1f7a7d9cecf0fb93ea60e88fa91f4e1f743ed83f102162a1c01786831f571b0438d88cc9f530e647d586251f6223447d44fb180aa015c0858fad87f21f7a468c8d10e1a2a1c6c74fa983a23eb47d4867c9f5f1c6c4ed4fad8fd61f741dc8c509f570e646cc87f108163ea43d3837912c63eac3808c6113b93eae3ee83b917753ea638d8f5e9f4f23445d587010e2a2532468c7010e2a23427d2c71513b93e461808305077202fc3ef8fa308ee0a5454388c511623e444524fa387160dcc4af4f9d8fda18c431287ef1a5e100c7ce8bf11f1e0dcc3d48f991f3e1f7c1dc8bbb1f432eac46285cf11493e7e7cd87d908f211dc14a82df150e01fc46285cf03693e763f7840b1b3622e449a89d71b1e2a1c38687dd07722eec7c94f9b8c2a2ea27ccc7dd0fb60ee41f8810b06062a1c05f88c51dbe22927cbc3c11f2b075c1804f9392c63e462e78f049f1f22c45d54f8d8e9e1d341658eb29eff22e47bcc70d150d3d4e49288a91ea6189431889831b1e2a1c30a861307323de438887eb1efe25f41dd8f8b1c3e256a7c5c5cf0b32165c07b80f302aa17bc29a848f09fa3a547c4ca711f0f09ac3734f79924a22a47a986251b1e2a1c3098ce112fa145c3ee82950fde34bc2018f7912f13d4e3f68f531eff22a449287151efd3e162a985889f070eec0d084569f03039c4ad4f7f9de226225b7c3c310b3030418144b181c212c43dc87bd14562804512860f0e021f6a258c0e109622dbc42c4f7d831a11ea7bdc017002600f2631c043045d21664c68a2706b6318a428c85910a209941cf809d02853dde38286809ee7010c26e4f1b8986175a631c7930d7a27c25b7c39916de23744ac8a010c1e1f7c3ed8d8f05362eac3808f7307f12dbe5b78c6313f936462a5874c98c73a3c4c04b6f8c1e353478d8b6f06b60d4c4a88bab13bd2dbe30787df0fb60a6c6a6839916de18946c885e90bce016403b8a2d0afe1c046aa4b6f8c1e1f6c6a683990fe2102c5b78bab0e02318a5b7c60f0fbe1f6c14d89df07f205cc5b7857a9dd30fcc28b8aa30a3617b4774857e9e37183c6a689251b1e189478d4f3386061e5405885a10af512c607084b113fe28ac79986311416172c7a687a90d82287438d87ef1a5e102c4dd837313c13cce3f68f330d82362e38d8a1c896312c44ac8f75140112c6258893d118226047bb86250c6227d46c78613150e3dec3868d8a9ef70cf41ac87a90b9e259a7bcc37308ed362e460893d0fba0ee428b8d8b13a9363e3ef8d8f0fb53dde460893d17562d5c4ea4ef190f6184c30a8ef09e3329c43ee44b18c1e1f7c7ba84b11e313dd630787df0fb60a6c6a68d910e021c2c0338f7382d205cc2f6857f1ee314dc6aa4f198c1e1f7c3ed829b073201544a083f917e22c4a774c0a71cf912c61dc85cb1ace1ea4058833d0605038677484b101c2269c78c89a49edf319479ac6bd132d3c664ce862b18c23cd43f6472b8e2a34ba070c4b101c21cac4c78a01142e3c647b48a289e3328042f98555131e3c645e189749e63122c2cf4f198b9e1e943d486c106f20e2c79d8a1e8e5712c40708ee91e323cc43954f6b8c0617fc4114f319e320d6c65e8f309ed30d6c65e4f319e323a3e1ad87931bd31af44f2472b9dd21cac4ff8a15144e18ac3f88e7708163d944dd89e112e60dcc6f4472b9dd23a3c31586370c6a27dc46389071286284c3958a61107e3da44b58f311ed62f0a7b6c71b1a5d3dae05f83590c0617fc41983c103ae0bfa798c62b0aae15647984f698b9e1e943d486c106f20e2c507871b1b35)) (q (ReplayFast.packedGroup 6 0x24fc2e58af0828738ac7e18033064223ba001cbc90caa194c31886251fd6000c044893f18d22ad448f80db0225000e5e48637078a3e5c3028e2b1f8620a4001885b02860e727e5cfed1f961fc45e48fe90ca6234c5c388ae9fdb3f2c3f88bc90c4a18c432986551fd23fae58c88c318d2228a7f4cbc90ca63f0c3ca891296fb3a3c7f1835306b227544b38edf16f93f8e47f893b117e3f7671587f11f8718d431b8bc90c0a3e5c4118fc314c13a3e74789fc8a873de41cc80e11cd2107420c841b0816150c4c0897912fa3f744c583730f52172c4c18e2b11ce248c7f48fe314c13c363028f0c9fc7229c49183c517921f243028fe29fd318c45864fdd96be0cf41ae8ead0832106c20e8403055b26044bc895b1fa60f145e487c90c0a0ab43f64fdb8b9a3f72156c6ef1c5625e44ad8fd311ce22a4453892512461c4415689891fb6260c2968fe38dfa208a296c85314c214b4050c58d0b0a02840764fd38c4a18c463489829fa3171c5874b5f9d5a2c3a423c2f105e638f22a1cf79073203847348847067a3f447f18b5f08320d642a18e831df2257a2a1c40b1fa63c142e88edb0a8625927f3c3071fce030a2a1c6311146247c205841b083a0f145e48e2b0f92181437e88230a853f8e4238359081627544b38edf1fc627d27f3c09b0abe1622293c8230a4e29827f1c631081624ec45f8fd3083610741e28bc91c561f2430286fd10462c345304fd181c20e647348f79108e0d641ad833d1fc63f427f2c72514353f8e2d089fd083226e44b888d508062f242f88fdd1fc328247efc5ab13dd3f4607083991cd23de44238fcd873239a41ad835913fa10644dc89711faa102c20d841d078a2f2471585f10c0a0d641ad894f1226234c7e889ef0a86212c4118fcd10bf075c183454390be29840d585430cc53f461ad89fd129e244c4698fd1016215e44f783070926089c0eb8225104613742a18a609fbb03e45cb833b05e20bcc2bc848b00793f6e63480f90c7e18ec19d82f10dce0ae47bd4fd58c4a18c46348a08908f102c20c84ab108e16847ea8933159e24aa7eac4ab108e16841e2830301623f542e289e51fb315ec7ebc5f117913f3e0588d66908f102c20c8847126624ec49583730f52172c49f86311de9211e20584190806176c7ea8265006600c401a88f711de044c1b9819d08fa1e9c16386a9045d09961e280bb1f2e0c04572841b083a2f24302809d073e2b9405d8605106620fc31a884703a63f3c1324fd58bb63f5276dc5cb0ba225a2293c6350962149c3028edb0cc53f561e2830103a60c0c7cb8ae5083610745e48e2b0f92181404e88331052211c42780c3013e1db41cf86d18da209927e9c8f711fe3be44714f53935e259c7cf89f48ce30dc47a944ab883610741e28bc91c5617c43028fcb15ca0c047cb830303a620ec41480b1109e12ac2d086531fa2171c0618007013e1db400186709fa315ec4fe467191da1acc3388fcf855a1fb2255cfcb15ca3e5c414884f078a0c0c05888230836107458789fd1226298431a857b0afe124c4f785431f9a02cc0218fc70956135a7e6c9fd018625c404f809b0b9a16245044fcb929e2c3c7e4c5c3126d3f1e1808f9703a629da7e2c4a30af102767cb83031052027442d81429f871fbc1e282a707353e7e2e78c229ec7074c7b14f8b8ab202e42b54f799dd203827acc6250c62260c07c859f05e20bcc442897f09861ac44c34f5391aa100c31286310fd6282407c833b0b3e0bc41798e3d03de12a44f784c314361ad434a4ee98c022f22258c6351ea50abe41f82af14c108862dc8b0e81c30e640708221134e22b449489a50f7212c44cc860f1b1e18947ac8d8b8c1e1f6c3ef8ee91b1d12c64d287b912ee12c44d18d8b1f163e7c7bc89949f171ee43f887b90c4a18c44cd8f9f132a3e2c4ae81a916613f0638d899e9f7b1c544d04f8b925222b46c78a870c2a184c1cc8fa11f1626447ddc7111a5d3e7e49488ad1de2268438a87ee9ef30d7c1a3895d13223e84589899a9e3f1f7c7bc87dc9b171ee449488ad080610642058991132a0dcc77887a913421c543f688ad12522e9c31286311f3e363a258c9a50b7224a44568bab1e3d0abe4198497104108862588221131a28ac15789731b1627847dbc40b1f55362e7da8a27017e0d646c583029ec7155c2ac88209b1702fc2dd87b907723d8c7dd8fb71f7a07443dc85610fde1c446c58fbf9e2a130c5594fbd8f721b0458e8a1c9f77100c20c89bb06e611e40ce8ba513e13ee641f8a61108620944198f6b092d3ed62dd8b4e9dcf072c13a4ec7883a3b9a157c98d1d8e0d6c513834113760d4c4f087b91dbe2b5c5058631055d3b1e3dc898d197a289c76389e108163ed47dbcb1314153ed62e78fa10f4a26ec360891114393b1e65e8a270f723b7c5058631055e2b5c7634fb393762bc619087f101b62bc25f8c7b91625088625880e104421ee43de8a25073223744ac8ef10ac22b2c3808d870fb62a1c146829714f208a62538680844308a44c7822106a62fc44f14fad93c63eae1dd8e1e844308844c78bf113c63ea61dd8c509907154c5064221931e3da451482210b4616ec506897517e23e845e0c9e3080a26f2110c22112ea02fc5f889e307760c0a110c98f1ed228a47d48a0d0aa6255c48d88db17e2278c2028407081226f41bc87a70d52) (q (ReplayFast.packedGroup 6 0x158e38087e08a130d643dc87f1083610743f68fb511a6244c4a787211e89050e0a18e3e854f06ac759866282871ee43f687f10836107473b8f6911a6244c4a789b912e2050c390871b14c2286c7b58f350782075c5048553060e02e476342278be218943298509131626042f4813b044e2d3c4ad422791ce229c49186350c6e1ee411387ef07420e7414082a71ed62982113c419044e25e2284c6530ac614241ac86530caa02fc7ce808902293e761ac86350c6e1ee47da88d312263e743f787231e8b3d145304f9d9f6a244c46983590c6a12c47a2cf971ed5158e32985090ca63d142b18ec9129d3e6625484da8ac718c431a86371f32234c48989b908320d04697856307823dac3918a609f33194c7644f458ca618c431285f11d921ee41cc88d512a225c450480f90bce17a42cf813b1baa123c29a804909923cd47a289df1edf0eec1ce4f4581f20dc4097846903013cd64a888d50732100c205818106e2277a070c7b90732038479a8e771d4625e47b489ae9e6b3cd44c589810b723fb279acf451eb20d6431a86370b7602fc3388fb511a6244c4dc8d2f0e463cd45304f459d1e3d14047808b129e16e43324f458c6218d431b8f6911a6244c4dc8419068234bc2b183bb07860f04391883f1d6621740d58f7f0cc903860708f451ede3d641ac87b90fe2106c7da8f970b76042475a4f459e8a3dbe4c58fb513013d8e38086809e8b3d147acce1113f92f4e1e18bd29e8b0d6431a86370f7216ec05f86711e8a1fbc7da88d312261c8c7c58f9716de0c140e982ae9e8b02fc1ac86351f6a234c48984b11e6b2f0c7b183048447088c34a40e181c2262c79a89809d8f3b1c2c44f3599de25fa113cf5918c9038607082271c7f27f41ad86b91c51089e0a18ef50f721fb43f8840b08060c641cc8ec911aa2544489897113be0dc4390871b14363e2c7638f99030303e419d82f105e6084c71e8f9d09862bba070ce8f0c4a1ee4037822703021fbc0708671811e022c33242278b4216e45188c2312e1038631886251d9225c450480f90b3e12a44f780e1078603045b78307044e089477b40e181c2113440c40e18c6a18dc764891313de1c8c2a6883f01c106061cc840b02863b244ef867112e1050e2dc8f7e81c321747a2406f87320384734806f134e050c7b78977133a18ac3f8840b083610744d185f7073223f43e5828707923cd40c0836511d9060649388eb115614b40c045278e463c42258c41d083629820a1c06f01c20e6473489a7096226640a18e3f0a4e17c431286310caa194c4cd85cb156a359c3d480db01620cf408c810f12b93b4e2058f789c7f12c44cc8b03132a38fc73b87ed1fba264271fcb03132a18c4769899b1a5e172c5678990828701bc4d180e1073239a44d3897702860d947e8452d9eae268a0a1c95d134612c44cc892711d622ac45681430be218143038ff11cee1fc43f689910806107420d840b132a0dc47ed8e3f133614b441183c7878e3fce37e87c89fe318943188653133631a47f6cecb0f29050e4ae89a30962266449388eb125222ac45687cb0f8e2c0c1dc83c7079226547f68e770fe22644201841d0836060471f82f102853fb64ae86250c62266c6348ecb1eae1e527b7c99d0c56149e73b87f10fda26442058fdd132912c67b789a30962149c3f84ed38f961f1c1e383c91da53dbe7b789769fbb2b5c3608fc09ef30efc67f4f339252004c00b801511213b4e31a8637124e23ac455872314c21bec41145278c6a18dc30087c70f960f241e3892711d622ac37d882314c2142e39187ee8963102c4ca841913220dcc20d841d0806180449388eb11561f2c3e383b9078e0f2423c819d096216ec37d882314c218d432f44b188162654300895d1dbe266c31885a30cbd0606258883f0a4e21742858f44828703e41b8847908ee0cec0d882b31f3a085a037c0e100de050c7548bc8828701bc070886d03020d641a0806f01c2050c769809d13663c0c4b54ed383020d6c070806f16f93aee07c833b05e20bcc7698e3c9bf318046fc4b7d9d762f220c0c06f01c20604436c09d13090606037839901c239a40c0809d1286241c4638fdc84cb170c4f441818286060404e8419120e250c4d98f0304ca25aa0c0c143013a0602368c171027106065098bc90be20f1479941439dd227dc04ec5f7179101be7bc8143131e2804037834106b60d644de8a291e0625d2037cf790286263c2ed80e1030228042a18a29078a0c0c05883991cd238ac4ab891b11b62f243e485f10c0a359c2bd8a0d0ba225d40598fc70aba3e5c41d886d0602074c1ce839b013a01bc36841819ef2050c0708a01131e150c51485db078a0e647348bc91c561f243028180854b06143178a60830317c44ab891b11b60c047cb830303a620ec058886d1ace15ec50685d112ea02cc7e3855d054a0e7c0c0809c854b0a94368c6d10ed9150e5e485f1078a3ccc50041439ef203841cc8e690a86050c4c08b7d1fda1fc27f7c01511093fb619e863113063f5457a898a9fab3b2c1ae8fd312b52df63f8863113060f145e485f10ca61e544c58dd91acd050e1cc8e6916fa050c19e834106b60d647ea87f09fd7254446a8c691fb618fc31d842b1ac53fa600a88989fab18c442d8edb0f51216e4dc8fd512e1050e5be85db1c563f2c3f880038c62000c57281431256) (ReplayFast.packedGroup 6 0x3232244c4890975217642e86250c623c743dc896313ae3e7c2e78e8313560d04578485d8f720e643f887ed1b32100c20e841b08161c8438d89d5117224d449988f712c6274c4ed883f06f216dc0c0885d13ae0a9e2a68663054e06aa0ebc3590f722d5c3f887ef0ade18dc3918f9717a62b947d589d5126623dc4e985bb107e20cc75986bb03ad12f67b984db092a12f27acc2f305e223927aac6e50fa6179a5abc40b13aa22dc49988f713a616ec2a686bb1e2618d45ab4f138d7615342dd87b90fda1c845abc4b107873d140ebc4991ee5050e3dc81430786285431581d716ae27820ebc0e102860f0c50a8f1312e60e2c31588d711b2254c48b85610f720e6473b87f11376100c75d8a0b13e216ac15381d69e2718ac46b8953122e1ee43f887ed0e4212c44f88f131e8b0d645e98f9710453c4e2e28f1287870f0c78ec40b145b0eec78e43c380de03844088a2d0ac21ee41cc89d9116e22e449a893311ee258c31587f10fda366463084030e220de44ee8ebb13ae274c2d583c303ad28b60378a2d01c13b660cf8a7c945b204451687b90fe218ac7db89d8945b20443dc840b13b224cc47b862b0fda1c8425889d30b8a18ac49988b706b22f4c7cb8f131045050e0708143145a1ee43f88b130c4a282c55a80db1db225cc63489bb06820c8276cc7b91626282c2e587f10c4a165c25489f11d6b17145afc0430a9a1aec26d4a2d82861ee43f780e10f720e643888b5f0c1e35343f88b130c4a3b6c2f385e90af615e4287848d0a1203340628a2d02aa015c04080791f1235525afc60f00de038440887b902123eac3f88b130c4a3a3c4eb414381c2050c037485f8c4a18c45af4815809204e21e0c3c110bd050e205841908061ee41cc8ed9102a189431887eb028620444dd897316bf3e7c50541438f72258c0a18d9a902b1fb45af87110ba235ac75a895513c226ec1c588150c1a184463080671446245417982f109f238f275ac5d11ad61fb438888111b3224d41bc8c610e36277475a89da9db3102c20c87b9073204245af86250c623b644f089d70c1e3a3a76cc811055a282c2e585970f5612a43548e7513e13a3e6b385090bd12df629a84fc96bf1fb43888b5f0c1a042c308860f11b226ec0338c611446245417982f109f222725afc7ed0e22353440a89e11b32318438d89dd13b63dfc17982f111ca3a8427c85ed032614246b38650902b1c4440889bb18c2288c17982f11cae2272255cf550bcd0ab61b988111375038607082ad16be0ab40708b7d01c22f24156898b01c201bc3e1881509560d041ac89b912e20cf42f88feb14123f7c15680e1131612ac1a083590f72216c3f885611f9912ae2558b5f9dd227f2255c4ab13150ab60708b5f06b60ab4436cee913010ab65af835b01c221b41ad8fd506ba0d14765833d17921ee43f8841b083a100c2b0895b115217c47ed89830b5a0ab25afc0e11d1e2d7a751c65317913a3e07082211d1e0384255c7b91c5615843dc84ab1f952d3e340890192121baa46ac6030182305a425c4c3113115262a5865a82fb197c32d817d0356152c76c42a78a9a314c0b08662844f1524379874c81c303842b087b90732089c3f887ed0806102c3888b4f1316289c46988d512a2244c4a78ea313be318438d8a21143624044b883711d6a284c75d8a0907863f7c0ebc7b90fe21fb439084b110960a9c1e081d71fcd0f0e0ae83c3027a29c4373825b073d0a9e20e841b1072218420582a69d6b183c0c08f7f05e60bc47ac8e3892030e643dc8ea30fda01bc3f8840b13be1c6c50d8c61144223544c58711080624047bf8a131d6a0bcc1788f451c713ad61ac8bd31f2e042472087b90fe2244c4a787ed0e4212c4469841b104617d475a4f7f8c1e179c17982f109f238e2480cf7f0c920bcc17889011c713dfe17982f11cf238e25a7c06f169e204a7b4c5090bd92d3e3dc82270fda1c443f8840b080639dc0708399169e25e44be8c610e3626244c38e1112b60dc47b48c69130616b43c886b712fd3da64548f691d7619227b4c8a9124a183c0c082f305e222147accea109f219447aac1930bd93d16261859f066e1a9a480cea10986193c353807f031a0cac72384750faa240275dc5cd1d753cd60d5883910c13b1e10986a6969f0d6c5b5450982ce029c069422781c21ee41cc86250c56089c4c58a27142623544a8860f0bce2d3c3f785091f56277c38a8a2109e2145c2b14e3f82ce15fa284c62b142618c4504862510b625c41a085cd0a112d3e3158a13129e244c31a86370832102c3f584b110b6277c1ac8f9706b2183c4a7891312a223544698bd31046140c4f785170d761f843778f8c903f010c26d8f5509b91d2e01b80311dee23ea113c0e1044e170c4f885c30b4218ac31283990e9626147ea85088e9718941ad89e9073214263078d4d0af215ec2f485e70162059c0538155091a143c181808100e60ee427e8a710fc1089e0708ec91faa1e520a1cc6913ad03863dc80e102861fc420e841b0816089c49188e7130a262c4c085b9103e3b42113c2271eb23d947da8a12844f38fc3dc87f10816106c20e8f691426244c4a78f7f1da1050e315898513ee3da450940e180de03841138143131626042dc8603169e1ee43f689230fe2106c20e88e70e4220e443085b9081606ac556874b0cc5050e0a185091eb1))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac0f986908a5b3b343c943c182fe268c296817f12ee1ae43c842a78a1215fa112c40b19fd05fe037800302fe263c2a18a29054e01247748a0106a6278c1ac8975068226f419e89f311ba08942d58a0d16ae11a47eb8fda844b0d644ba85d113e62f242b086bb0a9a0f144ab88db0c0a181c40a80b107820c1c41b822510ee3822153c2a71dd22802153c8471d46263c2a18a29078a0c0c0588fd90ba225d45e483c5060602c44f986bb0be20a9c2bf4847878a0c0c0588847131e150c51483c5060627cc2b089571236236c43385d1174625d405d80b31792181442e8fc690cf02c47ec48478b423f6240ac5f10af5150e1ad82210a8505fe001806f1456219c4c7881113c60b4c1a983bb060602c4423898f1022278c1a983bb0602074c18180b11f2e20544a28a0116de20e405c817f12e92a5625a84d482ff263c16989571236236c22e8455152a05fc32a84070b9e283431782ae928b263c16989450c1e39ec2e58a94961b20c441b4815931e20444f182d306a60eec18180b1102a211e2d08a94902b20444f188151402263c169884718aa27ca423c98f06a60eec18081d3060602e4058883912ea2dbc7cb89571236236c2ff88331c5e117454a81a10b9e27cc4238a0c952b263c4ac890d08ba3d1c4ba819d1cb9205640889e30776263c1a9830301620b4c486845d1e8e25d40ce85d110292516169857b0ba224344ba48fd8cb605fc332489b8a9614343a648818aaa159a433c003131e3d04514485f8b8627ca42ec4ad03ad211e41e881d095a02822b7c09b01dd0a9e2498c0113e506f60e88a94828717342bd40e18c1e15ea001c143000621b400180e1054e1ee447389230fe22c4c2b787ef0c4a18dc4c187230e36172c2cb8ab51086261c26180db10ce02b444281bd05e2080c1938978854f038400181430832102c4bc897d06e6211c4ad8fd3054d211e00180e10286042442386250c5618c44c2885d1305215e2a6897e908f102c4be841912f20dcc153cbc9083225e420187b9073217c42fb898511521fb4630871113120bcc1788e571c79000e0a180e100060a9c7748847171618c431287b91ea60d047f148478f720f143f8883906b2211c3dc8e2b117e23fc7e1483986b22eea153c419054e18943188839179218047a94839908e20e477488fe908f24ec30085bb0ce120e65e486350c0a180445f8880854f1ee471583c517921f243028601117e24ec47f86fd161a3c3a001c1430f8601bc001881683af15742c2400381c2050c1e287c303ae189431580031cf625142e582a7107225ac6348e5f136602c4329c34106050a9e3158943120e231c31a87b906b238ac42b8fc2800718ac3dc8653108e0a9c1a08002854f3e8c5e486311db6189444d885f0c6a18dc3dc86050c0e1fbc1e287b90e461c6c53087ab0f921bf41538822908f18c476d862508323e8c44d88471791236635487aa9137238c4778c691205211e20c84030c62181c312885f0c6a211c258485f923e24ac634893e8ca718ac3dc835900062f241ac81090c6218d431285f10c0a194c32a8b1910be2204747890291033d14258485f9d1e24fa42ecfd71d1d075e0a181d710ba0274483485d8f721fb439087f10286075c42bc7b907322f2471588fd0c0a17dc37e88c712863c3a41cc38b013a25aa0ebc0e100de050c0eb883890a3023c75948398f720e643f88e770fda100c7d18839006e226c46f803111c623bc2e8871b0f56242c354818111f6240c2a685ab09b520e63dc8e771f461fc420d841d08061fb4390871b10722142423cd6b0be218142bd884701620f0441148519db61eac6b583c5179238ac3e485f10c0a1bf442386c11e95211e45788c31fb6228a41cc7b91cee3e8c3f88c610fda1c8438d87110836107442385a10ba21e7448f896d1072215c34f84a90141211e42389370b563bd2423c7ab0836107420183991072215c42385ab1e11211e05084a90f56211c36089b4908f1eac6b586c11432247442342a78d82232a0ebc5db01c2050c3dc8e770fda0a9c0eb88ef12061c6c1b985cb0786242a0ebc0e10286176c15387b90fda1c4473b83c50e36075c74089b50d82385c71941d78f721fb438d872118c21fc41b981d7128e24fc25ec5cb07871b043d542a78b5e0a9c01b80330b190a9e3dc87f10fda16bc3888c610e421c6c0eb808f0112251c49b8f150d763e620ebc359157a074c7cb83c50606106c20e87b91c562144258414381c21ee40378143131a20444be840b03ae189431889831f56256c2e78f9f12f20cfc57841d790220ab44be414381c21ee4037814303ae27fc15389e108160d4c7d58973055a18c4505885f0b9e3eca156c40b17150a9e1538a150c5611344a989170f721fc420e841b1eca0f0c76842a7889a235c4a98917054e18dc31a82ad12e6217c4dd83411a5e1c8c7cb8b6f14c23acc7b58f350cca0f0e2db89f0855b18c431a863712a6245c3dc85bb055a1fbc391871b105622044f8854d0d76010c25e42ad8b7618d446b8953122e12c44f8854d0d760f0a153c44d12aa235c46c8953122e1ee41cc87f11cee1fb4201841d083626ec15687210e3620e450e886113e216dc789897303020a9c50541d79022075c78e89d513b218ac47b89330f721fc420e841b1eca3d7476841d783ae21725abc0f90b9e04da25dc0f90b9e) (ReplayFast.packedGroup 6 0x17c0148fe704521bbc354854d20021d3404288e50e36203c46e4085802200b402f80291fce08a4377800f001a40043a688e50e221c6c46e88011006191c322843101093f561e783029ad70b4c7174c758ef20c0a462c4b50cce3f5245ec5a91519016e09c8135031206da014c8c5001a003c0088d6b113a00a402d85f118a622f2517c8e105ce22b2450c55b1891017626386a680b70044007800d0c4a18c431388dd10d6202c53a8805200e0b0c02d843b07623f64042405b94ea202c40282c31142017402d805f18ea10fc0428a2f1fb314e42f74c75901620147ec8a750586110463a808103221f743a086dd0bdd3f66214842f1caa31d47fc4d6b8052231402d8011001e017c00687c30c4635ac2e888bd1fb2222a807c80f11c940360d48664a01710a4407880494cf12d453350098e223512803c01100be189431888dd1002201439787390e7613f404281910bdd3f662d0802f0022003c006802d0cfe1b0436386a91112221445ac4b51ce500a6008800f001a35344608fd9113a180401482e705de22445e488b4a00b18043e550038eea3ffe3008b0291730f3c3e84029801a003c0088fd9113a00a445c8d4d11821dd43008ffea00300bc008800f00be003401682290cfe1bbc35486c7117a2fdc16988849fff00bc008800f001a00b4581887305d222441e78fb10fa100a66a688c1001a003c0088fd9113a1dd4300802f005a00a440788dd0f5a3ff63e38fb18dde1a02014cd4d1182003400780111fb222747d883b9005222b4300877505d222d43d987ca80533534460800d001e00447ec889d1f620ee445888c505f60be41d583a31ffa237440280290c4a0e2c7fb888a9ffb1dd43008bb6805322c46a688c1118a00ac014801100be003440288030c4a398429f8ff7114a04bc0d880850c961cdc6044fb19162231401580290022003c0068ff911220be47d888dd0852201440186251cc214fc7fb88a5071604bc23b81b1056e02127fcc37f1c753ec646286311162003c00682fb05f23fdc452838b1f62041c0c4842708f13fde2d18fed8aa62a327d8c6310c02168c015802907163ec40974fd99fee3f644088feb0fbd3f667f688dd118a353446085a31fee22c42a9863111722a34452805b0022003c0068ff910d63fec7ec8e61020e063c2f44ffb836e061c7ee85e89ff31edc5b04ff7918a3fb446e82ef116a1ee47fb8c0b11713fde4088ad71fda23746a688c1118a18c42d18553117a0044007800d0d8231244444ff58e623a7a7f8c5370bd93fb66a6805d00b6202c3ef8fed05ce0bbc1fc8ccf06e610bc56788030a7e17547f880f5023a021415b847c9fe300ac014833b025e0b040d880849fdb202c3ef88c51a9a23042d1855300b60044007800d11623fac7f68c75074620147308fdd1fb22a344454fd9805600a4098812f0f4635e263acfeb00b60044007800d1caa0c247ec8c7511153fb640587df1fd60044007800d0c4a189c53a880510d60e8c16185e9032211027f5c00f001a0fbc1ef82f89fcf172c6b54c759016395445a88b10022003c0068e3b0f520fbc45c840506923f9c7ef801f0c4a0044007800d0c7a172c43588c1117a17cc63a4fe79162395471d83ef117222d4202880b0f4e0044007800d14ea20141618441010206547f1801f0b3e1a642644fe386923f7e3c68a909fb3202c3d4802b005200347ec85cf1cc204bc7eec18d036d3f6653a8805058611040ca818b025d3f563898a669fa71c1438180669fa307e4334832301d220927e6c7890b153f1e3c48fc69f9712d46c644b9896e12e453143f587ea0fdc0334abb8fba1f6c1fa83f715752dc63ee87db0cfa05dc5b84fc7896a3f0e35a86929f670f9c1f48d8900ce146c3ed4fa3829617b2433c5530b52219a7cec1e90cf93e5e3bc83c506053e36322873910113e264078ede9eff063c0804f6b86420aa419144ad8aba12b42c54f5d841a0ddc12a4a7b8cce29ea7a9c015002e00ea7a3c59b0a762cfa7a2c53d167d3d062df8ba49e27036c7c24f0f811e022426e89369db302940694ed18e3633fa75dc0bf02213ace1ad86bd11d93a8e16684549cbf0d545dd4e5d891e14d426343c98b660f2272bc6c115ad385e3f68c610e36286267fc08f011a1d5257ec70b15f932366308a20980f199c6034bd3806e00cc2c54b5786b60d4c4ef4867817e15b2423c5ab079312d4347876b0b0901be423817f134e1ee449388eb115601bc31b863510ce142c1e4481f8b8a207a433c6350c6e1ee449388eb1156106c1e4c83f07830f1c0c088330c0a1bec3e341818c0e0f243e5406f82fe269c3dc806f0fe102862a685c519223c3433186071db101be0bf89a70f721fb40bf89a7083226442018977108e0f0403787c3102e265c0248929115a0e6438d899f0142266c0c0886712b906061b985cf01f206045ab81351d7606cc17980d890cf17145e9441d859e1d5a050c5ab0836107447589270e42210c42a871b133e1c4420c8bd310ce02825e9c71b133e1c442a68b6f8d762c66021894589b6219e2548f14908f05fc4d387b900de0e644d283c11022265420588150c4a18ac318899d0fde25dc4cd8811132a0b4c4d387110e2a26847aa84f709f2150c4ae8f9f0b9e110c2cc80ad01ee224479981cf039a0b14373829505c9205615689948a870d7c0d4845a83e7)) (q (ReplayFast.packedGroup 6 0x346c44bab801a2eaa28bc00d0a2d2a1e0068a86951300345444067801a019a540c00d150129c60068a70950b003454250258bda2ff42f74e9782ee05ac1db4da3801a40946d1803d007e01f4434870115fa1c2c27e9093113242ac00f8893215a15ec2bc8e97019a19cc2f3888b0d4621ac2d788891aa7156c6a950ad801a40948498899112642ac00f8da30e0222544348afd0e1a00f401f807b007242b42bf86730d4642d644490af8d5a2312856c57501a205cc3ef88110f421e7417082571e7d424e84990b51d2f003403e8da30e021c2c27e886915fa409474a857b02ce17b474b5093801a42a401d803f0b3e007c44985b12125386e3db8e1aa04b224c307886b0be2409466c801ea04b003401d803f0b3e42ac3128c771131368e81288992152368c8495025a156409400f50ab801a42b2812c893204a183c4358627214f17c462950258fb61f8485588e5214e21ac857880b112e425481287b70c561fca857c7e10fb642ac4728899215e42d62d090a9212542ce28784fa91630a3445850b185260b82854c00d007a00fc35486ab215142be858857aa14f003403c87e1214e1f6c85590af10161fe444c8e391b4622243559092a1630ee4058831111221dcc1ab8302a15f003403c807d10321944856c5cb1d2942ae00683ef08c211ac1ef8e3ca14f17a455090a382d20552812c4112049426e13d829ca1271e6419e90930f221dbc3b9889d11220d9c17388e506962382849c00d007a00ec01f87810ef61df43bf88e1112e222400f833b0d4e1ffc2cf4da3801a424a1b3c2e7001a0d9c406889700f6238417488732136368c85290a3112e3eec37350a5851609d284ac00d2129368e1b3880d10222264470889705d221cc1f7909b0fc2368c3bd8317214a003401e803f214e23a4632879b0d5242a63518888a14f00344348d890aee3dda852c89721471cac44a509b86ce203444b8811213622626d1c3671022226419e837b06fa221444586b91b450d9e00683ef00f60d9c851837b05be0a543ee50a3801a0d9c1f7807b10d22ce43ee82950a3a0b7c033817503d20c5a1b3c00d07de21a41b38afd0fb90d9e00683ef10d20184851847f06fe0dec1b38899110a23843c086b91672362463288e8a1470fbc0b887dea14305b423d509f82e206d284ec34516f1349e1bd8d26a1370ba443982e711c210643bd8701206e225284cc72f0d4d425e19e8798a12b1c4438d8e391111424e2d08e951c854246318865a8a57162c2958588a11f10bc846c36f067540863999020a1171cbc40150898c723182843c63f0b3142163138584a07f17c464b4217842e0b0481f5083902611e283fc55b20fd42060f78254a0ff18e42c44b078f6e2c1a6a8c55b1aa141f640787a6a0f71804614507990221e9a83bc62510093e9e3c28fa6a0eb180468f4f5d8d8a3d72839c5e720e314fc372506f8e6a1904404506d8d3a167a835c3c50f9141a61ab8792a0cf169c585506585a61d52831c78300dd418616986af0e9d417e08e81b4a0bb1ecc3e4505b86ae2952154c2a920b506fe0df8300a0b70a8422a4a77892a29da82cc775195b17ec65650578aaa17ec2b55055867e2dd2829c2d320a315343aa4f9587963e52827c3cb06020a0c22a504d820e39840ca8804a09704c47ee8598a0931edc3158b58a08f17342be5045867e2fa2821c7bb0ed92c365868044a083180464b503f85721b9a81ec2710dd940ee1618448a0730f3c22a48598f1a0cfc20780eb06410f363bc83cd10b12f3e19f8405179d40de38a8d28a06b1b143d550338f62325a818c3cf0eee2eea817c33f08ad40b63d487a50d8e0e3a815c1f91be940a63008c54a04f18c47fb50238eee1f2280fc2150d4d15962b284d49fe70f4c7f94feb8b422c3a7d8c60f0afd21c641488709f071de47b24e558c121f1a71dc345044135e65e488909a9b03ac2c44a2f8c86179a46ec0bf1f2d23363c5834f16d522962148804805f1c3c340402b8b9a0402006d023001900a615b82de8023100c3128808801f10247c1400d8022003c0068029113200ac47082e711221dcc6bc8799005e1e42015c011001e003401488990f02229401548c1901a2eba458c3a904e922b640687dc914b0c644528011001e00340148899067a28bc1a288e5115a3fac71d48a58022003c006802911322274452887305d20bbc44888b10f020d1401548a985b60b12452c7b31f620044007800d005222643b78d4d0f8d00be007800d00220b9c448802911320d6c454835d114a28bc472833d0ef61df43bf88dd119a007c72a820d01f20cea016c20908560cea015c011001e00340148899005e00ac016901f0b4219fc2be86a911821dc43c94fb1805e00b47d8502591c2102c1778872945f0044007800d005222641ab834b145d408e008800f001a00a444c802f005616842dc857d11d1408613886e69a9b0044007800d0be218046a688e899c31ee4670501f8022003c0068029113235e43cc4e55885210bc72a501d8c46179a80dc19903260eda424c34b10914066264859e95e31e1c578501785a6150a80ac0f7036d404e12a825905660b826bcc6a91af14046377874ca00f07e43c58690a003173c7fcc38d0f5100a6008800f001a00a44494fe78a9e3f6604084c8810b0b4c02fc71b0e9d00a6008800f001a35e43608889005a) (q (ReplayFast.packedGroup 6 0x7442bc857f0bae02c4881892d068a0c120eec05503ba15e42bf85cd01a5347608590e322e5340e6458939005e1b0c3e1807500e6015c03b80591a06131c34f872f129a1c3c3d78f9d1e66120c4a890cd14d224d2681c02f21f621a42c08cb31a3a340c4a844838d6e120a68ec0a91acd340e0178c8b1a3a083449689390b86340a68ed0fb10d224e43618095012201dc12b86a10d460cf42638581196634744a8917f8b862d2268ecd1d0ff23d3287dc6c3012a02440ef90fa94b3131c52c4c8b92b21eb4017807500e601dc8bf8f33191641ac4984c8b92b201dc03a8073005e45fc79991830946006c64583ab076201dc03a80731e661ddc0178095012601547138d43126a17c423a857f070e034a645c95900ee01d4039802f22fe3ccc8c184a300361ddc02a8d430be217dc2bc857f10ea034c2f485cd1915460e8c1893122630bdc89851838f5a41aa8bfcbe322ef128c6714bd583d22f52835c77720d545ce03b810b22e615fc2518869098e2aaa8b9c05522e617442ba8ce301a545ce361805507862b8c1c680d29a3b359c0528ab497ff17441c687aa805f249401786bb12710b2e08586250c6225046b385cb0f56329c55a402f859625443e1805700b22ffc8bb917315b60bc468e82e7094640940f684f9005d45ce3b7807500e601dc8b951778f663456177893097ff0b2c4a8876f124a24b43c0834f0f25120e3888bfe8597249403a82cb0b96250424189490d82345425486a3220a1b0434f8711127245dc6a28958a2ef32645fc89349a2b249449c917f1cea2482241c5cb128224e48bf89210b8a22d2165c92505960f0c4a4893922fe24842e28043021615347b984db092634548718940859724948bf8921127201d40398077067a45dc360894917f224d41bf83731e6624b4071c78b03f215342e28043045e08b41918f7309b60b2c0e984830966038a8bbc939124a15348bb9183101e1e928c1c07506e625645ff87110e36252488286a0a3031c6c6a2517f8ba224e42a68c4b126a45f41c589590f561b044a4871b0e9945f64078ef8a2f722e449a48718b9e041a1ebc87107ad45e613986e6a20f0254049805700aa441c23f5177989624d28bac429100545ce6e78874a2e3203459c516f808630da071c8df010e227c07180df14c53bde2548ef6a2db112c23a516ba1c645a62498f72a2cf3be459080d2a2cb006c069516386b2309a8b0c7b90fdd457e789812ea2af01d403980770c4a18ac43a91570bd10a1e142828708b945760588114a2af13e48ab503186aa40c28adc62b0b7617cc32f4fa78b463e9a8acc6250bd1455e039805522ae00641398154a2af01d402b886902a609d28aac48f0991454e3c38a90a2a3128c56d514f8ede1e428a6c7771fa9452e3788c2a9b4f12d46d3514984ea451e3a286e696170d8c58551458ef6450e04a809100ea01cc03b8791161e1aa435886bd067a25244928bb304b224b40f483451e65182e30587ca8c131dd430491418932159a89fc7ad0fe144f6049809100aa04e409b80a501b12aee1668aba9dc33b8419d513b8eea30a289cc67b0d0209143645137816204ba89ac6c10f4d2cb635d804306be2cb2899c493170934962f482e91a4944c617a8868a25f1ecc1df87c88a4b1494297874ca25b1c54670512b89f2179a894c77b19b9449e13a86eca24b1b0c52951238d6e33ea890c19f0cbd0dae307836aa23f34143c8511d812a024c0488075067a04bc078892d04360d3c1a58345124a24d46938928a23729cc2bc4d3b8de234ea88cc5fb0f8d445e3ba8c1aa22b1e8412b51138f063382888c4110fe9443e35686daa21b18046a1510b82a617b2884c601196d2f1e04a8093178d1e5e3588796a20f11f421483fea20b073410a4c3b8b020c6461d8093012201cc8804c3b80ea01cc03b833d07023ccc3b98c3aa2070254048820d06ea095a880c139026e029408350ff8c6231da87ec0cf0af543ee1038252a1f31c0c25086e50a7a124287bc9a913a23ce44e550f58f0634a2879c175175a43c600d80d487c709cc37543e187c20f8c03350ef85ea0bdc47042a38546142a876c6c515c543ae0a58178a1d30b0c22580810e85439e2d98c48a1cb18fc0a785e8a1c7172c2bc50e18c7a13ea86fc51d02ee019a86ec3e70fb9436e53883f70fbd436610586a0a1af203459590d12196435632390d388662012868c80d219f1cec2188802a19b203c57d50cb925a0054009801711c119560cb810088af1dbc3e5865508ad432617582ed2155431e17682eb1c720b9c1748e9f091a123c3538ce304293fc67f885e8a18b168c85f50c39242005400b80131115430619f831ea17f069c301865ea17b05cc06950bb932e31244cd50b98e26268285bd0930f1a0c7c19081f901ce25b2856c977133e26444ca89111325424e6b78a0495770b4453e41d78906075a006c00d15753ece0068fb287eb00341fa4f53801a3d4a57ec00d15f93f4e0068fd29e33003478c4ef3801a3bca5b8c00d16e1363e0068d8e9e3f003478f4fdb801a3f6a778c00d1de12e9e0068ba69f3700347cd4f7b801a3dea6c5c00d1b1521ee006887a8fc700343f1407b801a01ea735c00d1cd538c60068e3080f3003403c403b801a00ea71ec00d1c7901f6006807c807b003401e4e95801a3a5201fc00d007d38e60068e389b13) (ReplayFast.packedGroup 6 0x1adc5de879899171bbc36d430592a20c1401786ef0ee6170c0488c878de225348a1807700b21e043be877f125a25244a0842f0e5e20243728a5d21c10c164a887730b8645144ac410d80ea01dc4ac87450dce455c3724091821a250418289510d6e322c0868941012219ec182895100ae01645f3870f00ea01cc03b8f330ee631be35b85c317ea1e648948935177a25625dac7731e650c16048867b0a9a2f9c4a686ef060a2b0e4a486ad11731c4c3a64305821a250465990e3127a015c02c80910cf62f9c387867f03a201d4039807711723ccc5618bb521f6340c49684c310d231bc3a186a1046a1eac3bc85cf124202fc1a1830498df015c02a880b219a1f7c17b83f89587311c33f48b980ae0164048867b17ce1c3c3778ce31586345a118c04306be08c2086c09100ae01642c0867b17ce25343878c6f021a34b44058c870f4a2da42ea410d8122160408689490cfe31bc649805700b219ec5f3870f00ee3cfc5da892d1a0612a4263801b22e624f445c85531b1a2482681c07500ee1a8c78a82350e8632864058dae992701dc00e81c5098e1a8a643c05700b219ec5f3870f0216202c3ef867f0af215fc2e880a9062642f2637c091021a25242c089510d6e088c02b80590cf62f9c387836b12a219fc03a807300ee15fc18981c91e663cfc3b991828447321c4a8410d812219ec5f390af129902463548091128216ac086895102161b044a48789096a088c6378681192616142a9893d062615fa649c07500e601dc31286271a4a21d2111c10d12a21aa404889410d822524111868118df2f9c462894c84471b044a486a90d8e249433a89090b5612d42a684db0f1223144a686e70e22088c3aa410d81221aa408686c3124a25043bf85ab00ea01cc03b8c6f18ae3cca637c9410b561e641a78c6e98af1dcc764410d81221aa4086894897cf1bbc3808c92821b15344a084b50efe16ac3cc879b0f22136c19e893d0ebe1dcc4948be71f9a04344904c39869e1e62498cbf51269038e3bc8c56812316046598ca112a2438c49e85b70d82252436389250d52024c04880e312620cf4637878b03f20d1c1a6893512422b0c7c485cf12aa256409c86010eea1c6c05886910ed615aa498c6a91942254436386c10b0232cc87180e318de1b044a486c7124a1aa40fc89311242010c61c822d126a0744561868112aa1bbc01749318d8e2494360894903f21e2c0498091070a173c09b817f81b60c8a071c93d129224942c08093012201d4039805500ee3ccc681817f0f1607e407183231242036c2e7813101b2166c00d84c882ff249403b807500e63ccc3bc85b7125a309c05f8ba5035224d464c82ef12b224c43c1817e9a070d048b14ca18d5201d403980770b861e646458f330ee60d6c3c889250efa1b0c4a44c8b8b861e64645893d194231ba649c02f12a9322e2e18aad0f0231be173892c97eb1e64637835706c224f44948925155a07a45fa4bd58b0232cc56a895900ea01cc02a807700b22534630862b0c4a21d42f485e70fc213f41ef8b178036055246fc80d07be2f1a44fc7752219120e35d8f4e810f1eb45b0402f805e24f403a807300ee021c4a885b909063ccc44f893105de2c5c496489f80ee01d4039848310e23cca241c02f127a1dd4300848290e31ecc8354087805e24f43ba860100ea01cc03b808705ee0bb44988c931e65021e017893d0eea1804043848385d224c43d987c681770efc6b5408789062494017893d00ea01cc03b8f3310e224841ac80bf0b761dd430088df010e227c5e1856917aa02ec5f28499127121c603b807500e63ccc017893d0eea18043e1917b00aa036404a80930122015c1c5812f10e20cd417783ff08e921c602a80d9012602440398870890700bc49e87750c02016402a87c30c461b1c645886909061f1a5eac775017e315c1838343078a345449648b980aa22e406c8093012201cc1c68871a27a21c4097448380ee01d403987ad0f5e1ec43d98959129a21d449884f905de40942f3892d076a189431e86ed12821fe47fb8daf071a24820eec4a30afd00be241895102162f5401781dd0afe128c5c4892100ee01d403988b91e661b1c04a809122a224b41a18c8b10d2086c17b8253126232c60e88abc991702540488c3b83be07341294bd5890625440178b891172015405480d297131b1c5ff42cb925a0b2c5ac48b98d8e02540488bd4890707744a4807500e601dc3be8c3b1e66120c70889208e5b18d43964483890607740178b8903be21a4062911d1172120c0178b8903be21a40ee80c5223a25243be809301223fac09c4b8980ee01d40398c3b1e66120c0ee8949005e02540488b89018a21a4645824f040a24e449685c3162f0d1458b4c8b8efa1dbc19e8d10971300bc5c4833d11730dd4496807700ea01cc61d8f331172344c2bd4b8983ba25243be876f005e02540498091027209642d08b8898772f8c241c1dd12921df43b784a3090616046828cb322352ff606785d6917317c43b787c31a8622e45e487d112b224d449883b919622f1a241c9410b5a07744a4877d0ede447a0eec02f0f8601d403980770d8624e464590fb1a06006c2518ce31e661ddc68e895103ba25048c18bfd187615f42eb910305f2120c658880098771b0c02a80d30ae6440c61d892ca307254403b807500e6338c79986c30cfe)))) (q (q (ReplayFast.packedGroup 6 0x1cdc4014ca785861d0264cc33f1fbd321e0178015002e004c44e4c7d856a095a637c195154d311e2f9895498630b040854c27935640c44af410b805e042a60fcdf90f8d301e4b6903113b5133e3b584ce87831ecc1e04be7843a2f9a001c2fb00052fd63608fbe97e70d0c7ef473f8f06301a39ec02f02ce019a30fc73d01061cfa30dc61b00c6187a0becef502f9133e3ae84ce97cf1f940374be58f5e34ea423c789108d12e601b84b8804b00945f240038fca000a5f1c5c7187d07de01a81f697bf1ee474044e989d243e21e4c7890791219e3bc886697ab022c79a4bc78f1a39925e1c8cb1e952ef61cc8ec297331ee46cd4b658ef61fb2593c78716c92c1e3c08e3a95b71ddc7f94ac38ee642724acc3531f2906063d98180878f1ecc1e349558ef22f0a41cc7791071254629f8ea0929b1e3475849498e4a43d24a0c785160d24f63ba905692731e1483f49358ee2419a498c7791f1524b63dc8e76924b1ee46ce402d86de00b2490c2b91dcd237e29a91549163073c4584869838e42921b5c0ab1efd0c2601780150026005c4444305805e0054009801711c9088e0178013002e005471c410d805e2c9a085c0151ef5024e0f6868081230f7c3ef407788320c7a017c02f127101d619f830080b337842534057882201560fc90c0805f024402c84a30446024c017805700aa01d41b587e10fb6206403b86c10cfa2f8c0e483f905ee21a203bc22312921ab403b8091167e00bc049807500b20dac3ed88190fc2128c2a68493021a2a544a085cb1ace015c02a859b17c60294085410d8122128c017805700aa16842e2857b12420314618810b90d20bd41fc407584462564049802f126a255440b87ad17aa253403a85a10b8617142d58951184e32cc5668787082204343f8407592aa00bc111881701220164251895902161c4438d8949060a01d44a8430580ee1b0478a8f4d098d042e111895900b20244251830912aa2f544a687ad005e205c049830512a2042c3f643098f0e2b6c496410b82162564318810d18fa2502182c22312b201d63b7912880e7189463b405981220164253848d003624f42db822312b2024c017854d00ea01cc03b830510ea0c244a68bd512aa237c0398055183e409246fc7e10fba042c40c430980e601d403b80910a9a088c4ac893d0b6e024c02c84a7091a0c1443a801d00ae1bac13a83b520490c1631585f30cb5088e049802f126a024403a807300ae01dc02c8223129a237c4a8810b060a2554184893d094e1dd400e848d0dd609d41da82e90bda3ccc43a83cf19590c2604884a30126237c4a88223129a0c244a486ad00ee2cfc2a68493124a2504494c5ab1529249656d810b00ee01642e58d670b36165c0548ca70c7a21a43d487f91c95237e46f80930446253418489490f3624f246fc0910946024c111894d061225242e1807700ea01cc5f18adb1e6624b43b98a5a8613024403a80570e5e29745de422381262f544aa830512a21adc2e1802f126a01d40398077044625244988941173224943618f9d17263cca111c6b70b8600bc49a8b5304450c160858bde84472fd44a04093805e24d402b805917ce1c3c04989510b861adc1118bf512820b2c3b989290122128c5f142cb8efe1adc60e422392a21adc165822312810b2e49e877118dd024e5f3894d00ae016438786ef0a9a024403a80770126202c3a1830500ae01645f3870f0126202c4ac809109462f9c4a687b50ce600bc49a8adb0595024e085805700b22f9c38780910ce600bc02a80930f4e1f7c18484a317c644c41fc4309812201dc5f38d55005e01d4039805700aa24f418483f907560e8c2f6880510ea1894164409397ce253402c86ef0a9a024403a80770e86024c182c4a709162b0a049cbe7129a02443398bc6805f024402b8059060a237c01784a701262f9c339870f129a20445e3cf4d1a5a2502049c3050216024c4a68bd5012a2552049c02f11be01d402b807701261d145dec6e7039e21a417b8274812700bc46f83050d8219f40858093012b20443ed4093812a024c03a807300ae01545f18adb039207b4434838905ee0ffc8b6402f91be0c140488095012601d402b8077003a12345e38bbd1022255401786f1129a2974375874504ea22c436082e9075e19f40f6838908e92f1e048848b11be0c1403a80770dde2f9c4a687430a9a2b0e78a8ac2977b007446f8305012201d402b8077177a29743a286c10f4e19f41bf8afb03d92ef6182854d0122128c49e85b70916237c249807500ee1d0c78a89490d5a135426e84b512823b7c6f58bf31241237e1828091177a006c00e848d101e3264085805700b22f1c6238be70e1e45c446f82f8988f042c56a86eb12aa25345eac6f1005d2f1e03a805704ea22c45e34bbd860a203c6f58925193224b4085809100ea015402c84a717c644146238bbd0ce62b5488387a30af602a48b34bbd8122016425380771e9a19f44a084c717ce1a8c4a6894903f2199c7e34305812225442e18305177a2554017876f0dde321a5dec305177a2542182c95112b20c145f3894d0d6e1c54645430592a225643bd83051252340c3b7877112aa24f41b58bd49a07340c4ac4d118c5634162fb865a9a072544649c5c322512f561f7856317a90c164a885c30ee60c144aa8bbd225225625eac94d17aa34f44a04bbd8b86) (q (ReplayFast.packedGroup 6 0xb9c3be877f140a276c4b6842f01f20bbc179833b005a0bc471e925723fe122c75c81b1033637540978237048219fa918d22b0c8e48c2927c77d24a2493c4f55257802e12fc8ff52559f5625b2929c7610de229a2928d2450efe279c927c5bd1691493621f924b81ea0cea924c6f110e1491e36186a0a48b0bc49224f97817e26fc7cb89e0a48b0bcc8929243898600fa91ec0ff240548c691586450025448e2de896494a71dec4f992310ef61dfc50680f912ea0b9c4d38a5313c60d5c89152318efe1dec50692310efa287c91e859aa4831af468652318ef61df450f877f141a48f4920522da45a48c2920c77b0b420b9c4d38a5313c60d5c3be8a1f224a490291dcc310d4548e636186a2a4531314216842b2451294e173877b134e1dfc506877d143e294c91c897506ba448c4f9523981f248f45cb4a538ef60b9c4d3877d143e1dfc50688d10986294c4ba80f90b36167c4f985a124721adc91d4a538ef6280417389a706ba17045299241a42a263a529c2e70ef6269c1ae877f141a1df450f88d10986294c4f986a919f548fe1ad9214a47b130c468523b931e0d6c3cc523981f2083484682f111a248c491bc4c30d4d48d6361923383be2aca918c1990a7e0b0c917c013002e225a916c53f03320b0c00a522b81fa167a914c0152439489e39987311a59489632380ff20d9488e35e8cfaa44313e48a8521f887e202290ec4c3098a004c01f521b8422005439c8a82a433005c0098015003d2f8e2fb8be2a42f084c7cd859ea42b1ae43cc521390362012908c17501a9483e2fd8cb6a41b37ec50c520b84ae095414882e0a4131cd440452079c8a1e62902cb031389480e39c873b1a59480640d8800a3ff3ae42cf51fd8092174c09a439d877e0e728fdc12f02ca06da8fcc6450b3d47de50f898f19c6269a8fac437101147ce17682eb112d47c62a987850ed947be15982dea3db147440891ed08f611dc0b8838b00ce0a3c6d983b6a3db147414a80671d2e0ac416f51eb871211dc23c82dd02e2019a827c433100521161f683eb00cd087e6b390e302e6146c03342038bd2179c0a584f100cd07661e782a908aa1ddc180904f043e080c42281d8a3d31db43348c4ea3cf172c2cb51e58efa1e044da51e3a3c6258c1a5895ea3c70d8c1a889aaa3c3189c47c51df8f7a1eec4e351dd8fba1f6c30b83f49d4317cc75051db8d721d328eccb7f0dcd475e4088ef2a3ab1c0c3608f150d4243e40e586ec844b0ee411251d39a5e2712137c26f002947463258808a39f1cec40151cd8f06000a8e5ca3b0f3147261ee83db00cd471e3f091c587d2470e1f38066a3831f7c3ed83e915f946fe2708a7c9e571a8479586a2a37b0f3c6fd51bb896a18e44f451b98f0a33828dbc33d0f2546d61d9911ca367176c7248adca1bf17cc509402f805e437a460c02f11810036017800c9f6700bc7d943f5805e0fd257ec02f15f93f4e0178fd29e3300bc78c4ef3805e3bca5b8c02f16e1363e0178d8e9e3f00bc78f4f75805e3dd2778c02f1de12e9e0178ba69f3700bc7cd4d8b805e362a43dc02f10f51f8e01787e2802b00bc00a4013805e004a00bc02f002d3ae60178eb89b1300bc6c44bab805e2eaa5d7c02f175d145e0178516950f00bc5434ab1805e2ac2023c02f008d2a9e0178aa680cf00bc0334a81805e2a02538c02f14e12a160178a849baf20346eb51b18f16365c2618a1ea35f00bc308860d00cd46b606791ab82e215ea8d4c3630b6a1e6282dc77320b5447e017911e9fd300bc00b8fe89ac700bc32086431ac5469601791a50c8e191400951a792b2208a8d2c02f0c8e191400a8eb91131468e0178d890e1d33762de8cdca3431d643ad8b1ca33f1ddc0014b7986961dbc5bc519d8f1632121f0c02f07c1466e14d8299062d46662018808a32f00bc53886e6a32b00bc0338a8709da179a1d3c02f07d20f9c1d38067150e13c42f54fef805e005c7f7519386c61e628c8c6f1225d463e65b8a18a31b14e48c5c5ef15be179c8c4c16b1b35461e4da879b137146160528100a3071a8c34f917b85820852115c1d1045545ce2d58c48a2db1e0c3fa51678c1a17b28b1c7690c622a328abd15714561ec450b51578f5a1edc50a515594261edc51451518dd61b9415e8274a28b00bc00a8013002e21ca8a1c4050696313a89ec02f21b62b2c3ec83f50a2244c637586e5057a22c288fc047049d447615d8274a23700bc309861507ea3c6286dc02f21b61f6a883c02f10223bc2881c3891b5943ee3188b349f8707e47e150f98a6a123c27d50f585ee0bd444850e18e7620226cdc18f1b3542e637889a0a14b06640c885e8a0ff0d444c848638dde44ba422c84510c5297e3c08a5ea0cf10fc21e8f3287a30f441688454a0af10cc2188f32a04b03ec03c4ff38dde350a7f5c5f11a853f3669789909f7f10641934f958c863cca7c5c5b70acd3dfe58189949ef717ec6a14f538f5a1fb27a5c78d0b093cd627c84c69dcf267c6bf89a09d9332dc4d04ec38a2213f2758cdd113393a862d186270cb53a0619f835312f139de0ca84409ccb17bc2f3816b02a938ee03086229b3b21c44df4d9b81560552637c02f100a31bc4004d3d869210147bc4d2d805e004c7a94d2585761bb268ed0b9133d345e6428a229a2b05ac28c86229a2710f46564d038c8a32ce39a8800995b) (ReplayFast.packedGroup 6 0x20400c864114de179c7f885350a7205540b381690fc215ec2d09303260a4c343ce8800a61b1aa417892a7a54e4bdc985ca1b13de28848578a08a613267c983c99b134242bc4cb5305839a1a9a981cadf0b9a0bc42a752e9803a4ba427584a6a60327ec4fc898113fe275497fc2d30e264bf6378874ea5f704d409b816d01b149564e489db24aa267a976c07325da282297cc9fb0cce27e297bc76f1d354bd62179200a5d30bd4041808125d24bce178844aa58f4b1c50652f18a2e1f82977c9c50aa6270a974c2f50102007400c92e902aa018c25352ed80e61e2450d52eb8fc211843ed52e98c8217aa973c4b50e7d4ade95b92c314194b963d687b514454b8e7578798a5c328844a48a1aa5bf01cc8a74fe59fca288296ececd0f314b6e5148aad14014b667668934a5af286c55689f8a5ab4b0c70b52d3945618c450552d18c622812967c4b5140d4b3650f8a052597346450c52c993e2282c51190af14394b1e4f98a01258b30f450f4e939d2625ba961c7831b254b0650092bf8b46283295eca2b14462fbc50e52bb8f5a1ebc51252b994424aac4fe52b78f12364a95ac63114114ace16e829ca5631c546a252af8fc21f6c1ef8818a55b4ab42d185af12cd4ab64fa85bb12d14aae3008be4a5534aa43c6878b14094aa64d8878913694a9e51392a5941627c450e8b5314454a8e50484b519094a864d689b71b0a26d294fc9a5134626844cc929d8c0232e294dce9b137225c45f98a08a53329a43e3860113a94a5e03989b90f1a282294ac2e90a114a4e54d831ea523063c05581069f7f1e1c7df52878c22359a941ca1d0bf6283a93fcd67134e365c93dc77700dd32f609c8dad0091105e0398cbc882b105420b8a60a45f07a41bd83168f2f01cc1ae8796a42b01cc11051e5802a48ba6cac2db085611f23c0cff11aaa17b211bc7731bb215fa039c2370f0201ca3bdcc290ace1554501407380e61dec8f28d95137a4a0c90a927f137649ec219928d136e1bc4943528d8e5e2022943d2150ef626f46ca8073250626b435b927b0a9a10cc6e2874ca42b36543bd89bd23ca01cc9419215135e432c262859f0b2e173494352838c8a191c86552158ef626f46ca91e500e6485426290cb250610cc93d528b85d60bb401f5283a3ca1dec4de875924fe26ec9458808a4ff1dec4de8d9523ca435c93d52159b2a165c2d091e524f649fc941928d242a4a3e1039238a51b01cc8f2877b137a365486b89bb0eb24a14945c72f251344244db521592f23abc90a52878202480c00c92858d3e1a9c3618214a50747943bd89bd1b2a01cc07b920324f14a067658798a4ff167c6ca527b8f0208dc93d89ac81f703ec2cf527b846e1e042e186b700e61dec4de8d9523ca49ec26284c32196191c3cc91e324ea26ac1ab836123c626444bc85cd03d21b0c55951338e9a44cc26a527b8b861adc93d90cb0c8e167c07b927da3c61e6293dc73924f31a9c34f86c3220949de2e690fc83cb079418b52758b2e166426280f71a592c360d381a9161901ce3c082370ef626f48f2873b00e649ae105924680e71dec3c08237137a47946ca926b1356435c4dd8073135949ae3c0823724d501ce11b87810ef626f46ca91e50e7649d46db89b30bee01cc40452758ef61e0411b89bd086226ac93a926b92f20d8435c926aa4eb08dc3c0877b137a479439d82bf248d050609e8140a4e726bc938c0cf208d49be15f8214a4db191c322810aa4d734344d651cb8dde29a2529c5f7192d1dfe3ea81788efb0bcc1788da2846f1df43bf823713061ae41738a5313353ea6179807894a70d6c8e5477d8efa08dc52982e716f539ce739897296f73ea4323864516f61fe4111921b85e6084c17892430d4d2dee1798fa90c8a191c5bd8803087a088a5bdcfa90c8a191c39d8eb924363ccc7f790a906b62dec74a4fa985e63ea49358809247a0bc4921859ea4d710f421f87fb24364874111807d24ae49a619c86a69f532cac5ce880524c23b342018437087a10fc83391452436004c1828fa91109499e43889c8a4cb325c4ed525f95aa1f7c920c3f315f921ae07c837106751df63be82e7133e08dc4c3835b248227aa11bc77d10d608dc17982f1111108de3be823710d627e43bf8a0505ce267c529925f080610dc21e842f13923ae44ed8c6924a9498e0da847ca4c310f421f8016a4bf1df4435877f140a08dc4fc82e714a6496c4cf925192da49444f5525d8afa3934069525b81f231a41ba92599d72493e104833a90d708dc529877f041a493c43589f505e60bc4177801f138a279c92d84c10916496490c843d21c249444b483750676192c08d85f10c1e2f24505411b8afe046c2bc52518d6e494292cca53046e493c435877f041a279c35b9258a4b7294c11b924f10d61dfc10689e70d6e1a9c39c873b243249665f1896924a30d7467d4be386ea4932435c20d05e60bc492186a70e760bc4179820d0d4e1ce491e908f15be47fc2cf859b11ca21ac03c88e90c4a17348618da317c6321a927c20d14a60b9c3bf899b05e60bc444884c30d4e1cec91e91fe846f0b9c11b877f13361df44cf82f305e222442619124846f294c173877f249e0cf41ab835d046e083492889d712d2423c9269203248d4946928912509863d62928c2ef085e0bcc1789125098638f211bd24f06ba0d5c19e856114a6))) (q (ReplayFast.packedGroup 6 0x2864503939712dd0e5e68d92e926f20e5c36093770c4a4d0c20193190fe24f1a9e4ca231376287479c898c9bcf1f2c3008de6a78f289451593c593e6361450f53c3a78627fc3bc89a4a7871ddc3ba8998a783167c2cb85cf06d54efe9c0932aa77b274451589a7073a21c29ddd38126864ee63f893b2a4a728849298a26a7674ecc51553b7a7021aa4361932a872f4ba468d9379072e4dda9dac31725e617b21cbc6252686100c354839727021fc49d9ca2514024a7451453b18cee1b2459f859f0b2e0dac090811f049d4ebe54a8a08a1ef272487b897aa70301cc9978a28a6f3088468d931725d24de436086c726ee4e049d4c2e726214e06215863b23ca321c17383090f064e029bcc2211a364c5c97486a926f24e949d453ad8e86088a9d5c9cd14522f9c4c553a9a68a28c495c93a7a29e2ab44ff53a588561aa431d93670026321c7f485a125bd44ee99b913b2747273c515800313493ef67de89a6a743143c24684a6a73f287451389a512e60d745a5539ba6921e449afc9cd1442492692489a2a6b31c6c4e453479a5a2cfc2cf52c5939e28ac513898d00e62f9a89dd13b0f222734514919f134544ee03993590de2288268dc22125d2346c2528781262e4bcc1108431085e19dc97493770c821ffc057822305f2211418b922f06fe1b2268dc4311a35424e4d890931305346e98b849326ee190431e80170026321c90c88e90663168c300913a84434c5c1108443088e020c6aa83310fc217b40b48d1a86634c5c110844725d2110c19884a323230bcc03d4331a6be1894110840306621b04363934723214afe4e2919f1335464695b934b232203960728a2aa3234adc9a59191258a1fc495f519193f6270c4ea8a0113f246848c852c5a56e1fc44f992c514194d1e2218403102e3e841739346a71326947d5897286634d7c31282212696100c9cd8331268a1fc49c44331a736088497486a906620e5e9998a2686634cdc98b84470106355415a82bf0586110c33b86a906620e5c07c82f30bda055403d92f302ca122c09986a70b424c0c510925393de361450d4397a66e011c127938d00de4a7c4df89cd06ae4e7a198d33708861aa419e8331072e0dd49cf89cd1442277c4d1925300dd4e7e99b939d80e61e4a1cbc3970bb21b0c59f859aa73708849ca53998ee21dbc4ff5397896a35b29cac2e708854d7e98b822126be111a977c6f113950e763788a2484434ba4201822109461e0409d93770ffa3dd49a180af11ca22741ce887284434c5c33b92e908064de43fe86410ffe18f43ed8d55021a4d6c9a186a7044217b4057813b25e639f403181690452498417c8317070a4b249c892ef138a26a44e089c91f9625829c9c9fb13ea279485789f8a7230e7484bc9d313ba36144ed4221a6f21ffc98b8641021a18f49ad86a71aaa1ff43ed92e925da17b405792f31cfa05a484b82f920ce10f49308c87060a358c47483570441425e51886770d520c5c84b92b8a71f275c4e990af13b54c5e0408d55262d4e3603992b8a7174adc99353899402278c50689a714520d5c49a5347a68e4e1e9c089cf13fe26949c2c77900dd4e069c09383233e272c4e08d8513914e0e4cf89971b0a26829c0ca0113a21dd40375347a68e4dfe515878314394d1e9a38a01255628929bed3490f214dee0418440a6f34ba49bbc5e90bce02bc9ba4fc783f23f1a9bacd55091a01f29b9d2430b354dc699b806ea6df4d842f5536d937a0d144d3536b9fbe282a9b4c073161d4d9e31d9365802e004c74a53638b32165c69680fd097e00fa9b0d2f30af54d7e041935d9aaa179a9adc48b098d040e0558102a6b301cc4e6887113454b5e3c892d726af27f44f78c3d14114d5674a8e6aa6a71b1480f535183f229ea521ca4313720cfc4ef4a43946a290a9a7c9d5069626ba9a6d0a30fc14d2e9a587b90f6a272a9a5c9d10f7a28929a2c073268a28a29a4c07314361e0c51452f3814e4bca9a3c78324a94d163c28a08a6873a744e787bd14454ae695c8a26a68328044f98a1f11e22832999c07318ca27fa98fc0730a594ba617a92e8a6334c744de878b143d4c563f88a28a5d34ba498c90a5002a0ad415d82c3003a100c35486e72666355417582f10f02179c98a816902ca1f8499d8ea5263e1b1c2e8879d0f46172c23f92c9267f42b492a92ff267e272c4c4891113b94cfe38986f110e24ce64df8c2b12f54bfe4d589b725fe25e298fc01505760b0c00e933b1d4a168417882eb0dce1aa499c9337263e16843549303143627345148a2113721c945355337a66e4cf63b7877713454cee2c884c6a6730b0c00e863d098e3a949535337944e1dcc4d25335902e1ea2999c0190af64bcc3c053318e2a29aa997c0730f0e26e298cc2f526314cb621c843b00294b967fb8970a5774aec972532b80de3d444e653299cd21ee44e753278fe21fbc38d92d0a64b27344e18fb512c14c8e16182bb0dcd4c863b7877513f94c7e73492e5a5ca28aa98ec7830f0e26d298dc5b914014b869708a28a633007425380630a1e4c5698a9317833206442f55315803205542f65313887e10f400a52f382ce0552974c2f525d24bca988d2b70d521b1c96493090eee01bc4e089d1138a272497389ca9fc328ec7f052f38102020c979530f944e273c4d28073261b1dcc037530380e61e42974d2e905ea) (q (ReplayFast.packedGroup 6 0x4f0c92493bb14e64caa9cac22108c6128c28c862302ee05d49db939f0cee0c5c9ca837b0d914ede9cf84630946122c2e086a90d864edc9a293ff03320b9c9f68650a76f066431d810d002e0b0c353539f88c6128c245801d003617040cc82210cee14642f884930c7a1ff43ff864124c2043417c86a7001a188c0ba8177062e4e7c1c29393255a4b243ba8c29274b279c5038d8514094e7e19e86a914621e6495c44638b82066411094050aee15c43078463273e1b049d28651276e4c429d2c1990c7613242cd83350a9e110c1c58edf08d232f29cfc4630442501430785c10332100c35493a526924e7c3288fe125c24fb417393370f214e7e23193a526920884a02860f268615c42bb85c10c4a146420186a90c761324364932b0886503c99b939ea6570b9c52b932aa74b118c11094050c1e17040cc86a90d864e9432893cd276f0b9c9f653a588c60884a02860f235e17040cc86770c7604349d682c305760ad4353829d25160fec99b93a5276d118e1109405235e183c2b885770c2217040cc86770a3217c431e87fd0ffe19049ad810d0d4e502c36387a900924fa4218845f08c6005484d53e9865206647ee93e90881502e0cc86a91fc21b24a059419266e3a6c924541b94a24bbe97787c6a833503c17682eb282f01ec220540b8332189418c843d05e6300c63b8fe8a7ef110c2258bab0a2e119c15d829ca74b4e94215863b00294f9e17582ed1d29170611093e70b814f864e18a0100062662528cbc91d91170611085f10d5250142b8860f27c2294436086c727ee4fb42e084c90b2e4c429fbc6c108060b9c9fb940b282b28748d08a2aa8174f4c3bb9407a342267a9fbc6c727ee01bc4e58cb7139d4fde360937f0d824f4c3c1918ea7a727445e489a694a3183c9a185710aee146420186a914a21b249fb8443281e49249f684c90b2e4f4a9f6c08127d94fde9a182e724924cac61193d2a657492499b8e4526f9294630786a90d862944874938127ee4cdc99553f785da0bac71c4a518d86183c2b886a914a20b9c9e653e1844250142b8861127ba4fdc9f094070b2e502c69185ef1aaa14e40418801101e1102a05d3e12552088430785770a321aa43648fe12816503c99b87912491504e65b89caa82327140738960a81f2114917540ba7ba502aa06c4b523394f869ee8221235e183c33b86c1281610c49f08b2908ce118414e81cf04f5502e40d844128130b0c40053f7887a4fdaa03c8df1a4617baa02cbad04414ffe51893ff280727f49fe93aaa7ff4ffc03794018ee61dc44cc53ff955a270a2e0c2ed05d64e5a2d3c5c10b4e25a29fec77913454fee4068baaa7f31dc461453f7a7ca4f829fac53f002d37961358de500293ea61788fa8a7e739049f98a0b13c2289c5858972a7e739049f989c5137e258458589cca7e71ecc3e593f1878a0efc4ca53ef908a0c5a9f6c08308954fae4e789bb13c22874488898ca7d34fac17680ad27d14fae03d810705d64fa6098838ea7cf006c24683a4a7cb0bc4179807ca7c716b450553e1a7ba355400983a4a7bb02040c88d550bdd4f6e2cd83350a9e110c974c8111dbd48b619a859aa39b0fd417c43a5874a17ba6f9c9ff1416352c51343a582d606440aa422188064ba41108df326460e948e684a3214a4f749168d1b00fa227444b87ad27be1b043a293daa7bb4f74916c3b10bd10e962b183e707d20e94033850f0dd547369ec81991be6088499193e125d2100c9d091cd0a7e48b400b8c870f5a31749ef53e19be608849ec93dd8ffe4f6e1d786e6a7b34e842f351cd8dd20ecc2f64df384424ba4249932327b6128c85284a51be64f649ed84a325d242941109323092637cc4a88013228a100c44e87b327ba112c44b82e71e661ddc9ef86c10d8e473418453df80263fa403993b0a7bb4f6c852822126464ba424984a31be625440098893007e0434354863d2132007c67b83089be74c8c20186a90bd2179c6f9813b25e6055427b88730af605a42d087e1113a1ecc9ee844b05ce2d1479953dd9be6224c01d803d007e179c27b8adf2132007c6798308a7b7088499192e927b606644a8801727ad4f663ed92f127b14f6e11092e922564f5a6f9cdf300254f5e9d093d7094d4f663fe84469c87390c3c853d780ca4542110c22107621e029d8cb1b112d4e5e98c88e1112a22149a88888a62f1c948a552eb8f164d4289dcd4b003d346e009853722150e5e54993750bcd076690c8d4b11d106fe0df81d8844308849758221262e4ba468d8397094644ec36093970896020c03d84c905da4ec43288d670b9602942cd53b18d82479c98853978d8210ac17393110b964d9c9b1513b872e128c68d934304424c5c97484030d524e5c225938100f60bb499b913b0c4a4e7e3f8936ea49327345109249144d4e6e75585a11cc603142bd536fa70228a49b68792a27708841cb92e90946346c98b9397089601ec17693370106355415a82bf27021aa49b785eb0b4244ec36193b127364b229cbd343262e100c17393970c4a4e7c9a493a525c21fc49e7539f8d521b0c9d293cca72f0b9c9a184030d524e5c9cf93d5a5c24f4e9e793d1a6924c9a9e7ca2513e6287c5a98a0ca73f4cdc6348e4527364e7a9cbc2e70856128c98b86a90d864eb403e9397279b4d1499b93ab27973f843c85397a43a48aa9bcc9ed1312) (ReplayFast.packedGroup 6 0x5092a27c9bf082226a2a26c9cd137224b4514544b8b36029474a544984de1b9aa23c26b0dd551060a3814f2882019aa22c9e313ae4ca460254438bce50dc2f654419f0e01e2a1fca0b143a50f662489f0a87710644d754398f020384a1bc19325e550ce25b8584a84b273449689b8a8470bcc1788e94a84325c42dd89fc946b28d45218990a7eb170c4e053d1939e10644dd5395939e287451189bb0e4a34ba970c9cf0816278258dc9cd13be102c97044499396102c4ee43b3939a26e420c92e0849b004c0aa42218442146412683b3272a12349fa93dd0cee128c36082ef28662c6c03094210892323c31153b98fde4e5e38d871514312c6e98c8403150e019c95d814b0bde2c6c9e35395876609341108519272a19dc36086c7045246bca119414a72b088428c83b3049a1aa433b86c10d8e08a48d7942305de0bdc17a93969617479ca12859a8767093411085190be2100c24986a91616006c246848b27ea4f7433b84a327722a1c30a83e71e3e50dc00b855127a20ba440c80d90846119c234846527020a741d985ef0c4a18ec7f081070ba64e54099943914521ed45105439955a169c3da89faa7a34f443fd8540a7732c2c251824d27ea4f7424682210a324ee2a1bc2bb056a0a72a1ac9f916a627d2a19d3d11bc94ee62018623029617bc177862527a24aec9c093b8a85f17bca02c16b0c454fd624686eb264629741d985ef03324fd29fcca1d163a28aa9e8c4390c82005a7ecc26d0dd537961d885ee8b4f280450685a727f12c2e12682210be2100c2e094050c1e46bc5858de50cee1b0ca0a93d1285e3f6416e83a2a85f19dc1269421856a0e8a9e8d2bb27a250b26f2c221280a183c58591af0b8209342f886a928421094213842327020ba4364933726ce3f84a178dc31bca004ca18c791113150be99b9381285a3d44958ca2114124ac4513542d944a28a4a15ccb91455509631d8d2ca8432c2c1109405235e1704126851905de19dc3649367284a4084a105425a84a11249eec19927b95096041807f05ea1944662807aa6cf0bdc17a8e949fb30bbc9b38fd908914d9e9b38449032a06642ce5367886a165c31d8dcd802a4d9a585c221280a46bc30785770c22170412685190be210e421b8429087606dc1749337284a1b0c2a8881b284e3f84265942b1bca37340099219060a34b444c8039161550ae94b8fe1266e1aa4a14c791144232dc51354278c7a507c5538800a84b093421b82210b82501421d8049085218440db857705d20e4409c9425252e3914307933708061aa4a13929b1345509e12684370d523d42a12c63d0a9e16626e6c6410e6a3732585c1311615508e214843928430b8c1d1541f8c7a165aa0ad32304da1b9c37584f70e89501e37889b688c72a1c1f38f1e88871c4c61543a3875e0e8c14e424d84421464201867708c64c8c126941f0b82110c36086c7045201242bb860f235e50842259319032a062c2228a73026240ac03794070eee5052a03d407134d40ae4d4897b132627244e2902b12c1508636386c126463ea41738de511a24f9417990ab10e6227479992c3233d507e00e83a512a2066400b4443844217041268463264650148d78443033238c46f2853f26ce19429dfd2bf14193ace2ef86e50a7e1d122e0c5711759110e12684632646088420184930d522eb42b8860f235e170422193ed089606540c58a73266e4d8c36182dd09921d14409859d0dce3f84759828d08fe0e1c94d5363a66e4efa2e0d3230d520b9c99b85c10d864d247d48de526c63f843c893fd93de286c6798a08a7ef35144e24eb3934e4ca49e845c1a66e17049a4806f139e27344bd89d113263acc4e045c19b863ea400991451fd201cc037424d88c64c8c33b82210a3217c49ed85c1074a093436086c70452012430885770ae2183c8d793fd28324fdc20184411cee062c09890ad283a2f249f5541d935225ec1a090b6a83329cc220940b901e2c829fec403087e10bc17393e505e20bcc7ac9145112228b444253db8bbe1ffc372539f939a2f244d1424d8442118c1d285c1264617c4a0286110aee15c430791af1fc24e7c99b93db27d21b2412693f7886637949f9c2f91a462bfc009424da66e110473b93f3031604c41268132a7d3370c361872f26b6441435353dba64610fc21781b71bca4f9417983291eb248647f4803902722c2e58590c2a73f088423183a5280a15dc991851905ce4e7c364940f14e611029cfc2e70d861cbc175928b203d48b69fe89fc94e70bac17680788b83118c9918221074a2eb42b891af0b3206540568de500750e9600d84f90749118e33b82210a321704231848b09464e7c539922d0d820664328808327da111c173931127ab20445d5522d8d8e1b049a5801d0036066431285f1080648b454393db27ee173c17393bb0fe24e129e6cc9112cd4e164e88a01270a269a9ddc76527761e0c4fc896d12aa267a9ddca01134e4ede4aa8974a45b1b1c02486c10be24f1c311817502e205dc916938705f21d949bf878309764e0c4fc895512d948b6173831706fe110a539d39f276e29cc9a5840327a929ce9cf93b726924d2c23184a3091617040cc82210c4a19dc28c84030d5218ec00b82bb056a29cc54393f7053a48b41fa85a1272b4c54995d4010f2129ce2e0939f276e4d2423184a30916189420186a9272a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272c00189a0a96f02ac01d5191a3224f949d6519185e246425e0cbc113a151164e7860113854f3e4e4840b13b54bde492944487674f3c1d992f7259151c69cb9148a5631aa47f094b7268e51c495854b79fc252dc74d92b0a96f3f8474d8a28a9634ad451454718ede1e644c6834f137551860c7859ea79f4f3c5145445810235542554c83990628029ebd46b0fd94d1e514876f14554526a228ce127ee273a492c1db229224949a386a90d86370c9b182ed05d647cc945947b10e63eec470539b82f2019a9a3c6a903b6452449286c314e64d8a7e6d19f1f99115e7348ecd00de264c4e889a9137e52dc1e7841108ad394ea3889cc924b076c8a489250cee088424986a90d924f5c25290731ca651844098249294217a49a382ed266e4e6ca4fc9cd143628a47b689b8a68f204c9c0934705f24cdca2480150e220adca4f8476a94305946915083a5e6050c6d94249a106092423d549f867a1e4ca4f5347a7020bac9a391f2a93f273451494719a5e26e2a30d07300fe51843a288130bd21b9c0c681cf04ea0b7423d4e53a93e1324a5086512962394c05480ad002651c45cb81b89ca70be472981cf039a512415b829d2936019c2e68e58a9431324a4f85e925e615eca5085cd06d6167aa50d4b12941527ea578fe114e6527a839c4f720e54df616c829ca68f4ca443988e108324ec28a4c92503b608849be86c927ae4d1c1b784a51026420c23b82db05ba019c39481af1fe24522a56c03b007a42329bec1db29594d1e49281db0cee088424986a926921b249eb82e7094a4df42ba93471f5252e4838c4f720e152e63128651289a17340dc9470a68f17a42f384f711be51849a385d706ea52e48a48061049952e6104833b01560bc401d5347a68e48aca5ac2f100f5508e31889c4a6fb508c7f093fd1fc24cdc9be54a3934e0d5c4f15485a8c24bcaa38d46f0bca05e4033826905ae0a72a26c305228a0ab48f2492583b61aa4a5194b5124a1b0c6e1944d274212aca42544d894a21149b14925a96a528c0ed82210d521b249eb84a5108a204c492944d0b423f84722857b0c760e1c0b984c907fe0a4c2cd811708f951364928625108a4cdca264925908a4cdc1dc85e70bd213dc09d946121464e6c4e68a29124a26e2a26ceab28994f5e9d084a727ae1b94375946f00c60064a3880810e8952de7348d99296552c617582ed14e652c2a5ac3fb29461aa417582ed14e601f4a5854b393c62de44de54b180f6394aa57c08128c218fc2f454a383b6528ca56c6c305ce4cdc96282f105e652ac0398898a947528c11086c905e2524aa55c8d105e20bcc43994a9a33e2242a51c2e707f54d76618833a83b7076c3f094a326ba5294a53c1691a454b3e50c89ed17624b3c26a54a58bd217b43208d54a947076c3f087db27f6088424986a914de528c321863d0ff24d6ca2486e50dce516428788b107ea01ec17994a0a93f527c9fe54a394de076c3f093fb0442124c35485e9251a179c0b4850f1b36019c1fa945d049a3ea42648adf2943527c7f093fca93f3f84a4eca350f31526e0238393049d52665028a8d12d9525e546896e850b1d54142874ca92b259c4c088c913a92b9e4ed8d0b130d28be4e294871791092e4f78a1b141212d434a41db8496190c2f4814f00f2051c517850f00ce08849ae818f251a020424986a9100a29cc7d486c909922b7c97693371fc2206c0ed804129323f8457392f79fc24bda9aec64301024d72a48c01302925174033547f879e26faa2bc9ad136a26dc5a989b09ca73fa4643830516f2432a125d47f049629bc25286770442124c35494571036524431e87f926b6512437394590d92524ca4a80a905da004c729857b266e0ac42eb8387049e0104a4b54998f22289aa4bd2ed1fc21e44573cae713dd2a564d689b10a9a2a52a4ac03d00f600e417c827505ba349aa49c2e705e60dbc71e549194de17a4404928d25e602bc61887370d920054696940f211a0be2a2bd08b100a200c31e87371fc24bb46b1914f190d4a9e8d38a60849751fc110878125e6092c2bd472982d21ca2125c5a125e6515c69180af0c7a1904030816902ca175c9ad92a729224a44a4986c9070e04bc1258474a9271b0ca3d80290ff211eaa48c2e705e20dc471e52a78c7a1aa440d880329224a9c320873b1ac6321c1828c9b2195524617382f11eb222644488357162b01cc58a548f872204ba849c9c51362275c2029092a91b26b462489b4952b26b454a89b4a91727e44fa917313c9522651893210d524ae49c68790a14305cc8505321a6424e6451354878c0227d2a42d3a127ae51bc00a53a7a5724e349d3439582620e52a41c47708f60e1c6d954819aaa514c3208806a8ff4e8425385ed00c6348aa3ec9cd1316286c4ef891113714c969928992a8e751cc4d7547b84463a9471c5479840203a425c5477814a00eaa3ad2e5137151ce20289d4a8e30554137853f0bd551be37282bd0dd551b61a2835d12bd51ae38d9469939224b44da5467946a1e4a8a4c01522913afe39b8ebea8cb273c5058a1d1456518e3dc90faa8c301fc3a29440a8bf01fc3a2545d8e6e09a4373446b829e01e20edc2dd039e076c0e6829d08d6093aa2cd4592519516e7c38066a8b3370c84586430ff2426437382b90445515e40494530bcd515616d8476a8a714e46aa5451a56a) (ReplayFast.packedGroup 6 0x189405880490ca206340cb80e5071604da072d319205601bc3ad931701c9538659a8a2aa62f4c64815806f0eb64efc3bb9317166a267a98bc98f13e6269c4de897500860d0407385b30221366686494d7094a076c36386c102061aa46cc94e1262e53be9e48a2aa62f4c6479d9317233e267c4bb899512222642a76d4430f023554a75c08125e553a636085cb262153860ed81030d821b1ca6b90c929554c5e4bd89c913a226fc98b89ca9b3341cc26494ab1b32172c6b394af0b36205c2a781190f513666a5593191b32174481590ad24f64faa6ccd4ab20e615eca4285e90c4a366451589e113764ca45ac4d99a63239a46cc8f3aa95321cca54889ca9570bc4179889d21564adca5550c9a9ae12940ed86c70cee040ca70837f05da0b9c4228317019e47cc86482eb10e6221400f88e11116539e20c834d22a553964ee89b7143224444c44caba8de41cc65554e183b61b0417386c729b551c698c94711e77274450f8f3b131d532e1e28838a60f1b049884d799c2e4f1a081c1db1af21b040814d7983b6202c7ba87db0fba1464543829704510c0e48890ca8207076ca6b82210cee1294081880f100a200c321863d0c820c0ca708acf1af246bc2ef94cb25924c1ca7154e1901e17043d194e104921ca42f653078cee129440783030442200c40286410c7a190c5678d790be246bc2ef94cb260e53765e4899ea99751bca23801305f14c1e5e49306a67f27b49a8897e9af315eca2180a929020be439b801486072c841bf88450aea0c5a081c1db0d8e088424986a929ba040c2f885c1298e0c0c4e089c919ee2712181c30329964faa181c303179242b2181c2f105e635e2081c1db29ae1b1c11094dd0d520c0c3ce85d10b961e8ca708805100609242f684ab0c8205240818c311c7a0cec0e786eb25924cfc329c65329c727044e489c5215e272a329c65325ff276c20289b48ca74bfc20289d313ae42bc4ee43038af602c4329897b139e264c4df83cf0605194e0548653113a0bc49f5430386a61ddc18154e18f3a1e8c40288032902190c3208737172e537e009801505f1194e9f880a90ca61ddc85682f11121194e05894e1215a194c4be8e819d020c0a329d4df0ca626aaa70c0a901623d6417888851122537e1a98302a9bb0b9ca6dc2ed05d6221443988e111ca244444454d98f665322a6bc67704522eb49d08063049141eea6a89cf138641ec4e254d59722279c2db89f4a9a7315c4fc54d1a90e282a87fc98113aa24444d74c578c022872124c5ed0956348a0edc1db0492183c5d6424983b6170462b824913de15345148a270be22e7c9f3939e973f3f848488a088493315c12481db0d8617042f8807321fe4cdc5cf50ffa7ce0bb48f982eb003e43fc4494c578492076c5d6822129a6534462b9248a9a308840ed85c10492535c35485f129a25352a6bd41f0d3236daa6ad3372985534e946872f1c615346176928b05d6516444e93af99722252675c9051371315e17682eb11312e7e0378c56849333ac9a481db0b82146411084930d522e7c4e68a1b14521c6c5d686c913de18442bb91af0a9a4ebc1249337281e0b9c5cc424990261b245148a27139a17c458189df05ba09241dc8bb6a75f27bc7f093ae973f33ac9a481db0b8214642f882210d522eb436486110aee46bc40994d129a60b74a07933704920ee45cf8c1d13e12e7e73487ca8493092423b8387036a3a9c0408b9f09921672a69d4d3266e1dbc1738a1d13c227c44dd85c306962d2aa69d34927ce1e443c98e45067a28d407c8c231fba04caa68d3491fc21e4499b934705ce52caa67ce690f964fc44e889931a3e26faa62c9d51a96275a675c22103b61704a638fe1092653146758a08a99b1c4434a4ceb943627bc25a86a919d5532e17882f3113953263e593f11326325c4df54c58442076c2e094c709261aa4a6254c7a83e36dc29e84c8a98b3f84a61876f19e5530e7f0930299e728745058cf313e151fe9f8947f132553064e693210be252fe58189dea97b1f2c3e386f11af54f6603992e3a80246460379190876733844ef41db83b60ecc3ed87e127b21294971530d93a24c344d353d9a74217b425594a6a6c7073c3755331a69e1e6297bc71b19c14b9e3ed87e125c7145c40c52d7a692519a958c7b9055a3ebc3f651b799c2265262bc9c112f6264c2e18c56a32325ec7a18992a25b288450d8a0925ce27ba755cfe126424b5a492c7f1124a11225cbc10b1a5a0cea492c725279d0ece97b892503b60884354919127020ecc8db84a5225a204c755933726c61b0c92487930f220cf42d08e450af6033403382dd08fa045c5cb92078b32420e29d84c89d57204c89684a5108a3aac12490830f013aae9a186a91d56481c4e693311441481e93b8e4525c53aae51489f3268e170c755512da7021aa489686c32562481c99b94672491481e9cb9343240e273453589b8a5634ec4514512d8d5244b49b19207a4ee478c90351b7a7024ecca5d93d888af4e849909381225a46dc22b92c4a36f46dc9da43b38d524ac436183b2a6634cc44dc54bb8c4a2f7e5ef8c61139552ce3b78a1d27a24682896d381139a2884514912d13bd4ec6a598a2aa6ef28a450f898f119a26f28c8d2f7124a076c11091910d9252b49a4934311a20bc41798f5926ee21cc20593b0a95b0bcc17894aca973)) (q (ReplayFast.packedGroup 6 0x2c2e2e58b0aaa7314fc3a15299970212342f6814b09563e1c22b82212a723f74a9f86410c7a005c25184930d5219dc36086c709420bbca6a804900ce0ba41d583b519e64f0c14e9383056e200c3ce879f22024de43d786f1253155069c789dcaa7f54e45c0848d0c4a3e1c22b92bb0d820bbc9e3953da63254c2a9ccb81091a17b40a584ab2a721904a928016aa732e0424685ed029612ac7c384572a4a54e2a9dc601135d54e631280170a7e18eca9bc2ef2a47122c00e93532a45549633b84a1269b4724a928066961f273c9bf806e88af2e0424685e71702123400d8b0f08ae17b4255934ca7b3170c4f253a7a6421e4222bcb81091a1aa47c384570c7a4d7e25191ef9fc24e9a755c9af17b6259a22bcb81091a2c3c7c38221003a006c24685ed1cfa018413c81650956428c24586a90cee128c9908eab0d8647bc22b82e727b24d7c96251ef8bda0594030881308f600a48f786a6aa6b0b9c5ef4eaba686189435493490c3e1b247558017047e24949e3423f85b611d411f82c4924b24943f64b0f961e2e0424685ed07561f828e1c7e1093e470aa44d40125ad4d5e9ab8a1a961f2e042468f87161e18f42519488aa1f0acc14e4b0f970212347c38b0f2a1d520e4099482961f1aa425186c305de0ba49c09535145228ac98d936d161d54d69c08625191a4e049908f50aa670f6ca92553198c241caa92c26726f9543e9a48b81091a3e1c30f85ed029612ac11086a90946128436493211d56019c00b82d72a1e099c16283b907c247241049524aa5f0ae4353552d937210444ef550f84ce543c14e4a41948254ae1a5834f12f941ce4ee900f96b226da7c3c4ab20e651bc00b4b81812a2e047c38aa09ff74c6470b4f87812a2e047c38f71075617b25c0cf871702025411087e11ff60bd41cb4ffb9ee2442c7fd864105ea227444a86f100f61aa436086c711121d044428713100630ac8074ffb85ea3feaa91d2b728b34aec6bc4ffb9ee2442c44a910b112e1aa436086c7111222141778f3911c13e1e04a8ffb1f0e2a827fdcb81012a515c11082f50fc23e1c54985e90406224401d807b00f200e403e803f113a052c13686e705de167c62e900b100a23947fd879d0f3e4404069888b0af650c681888e89f0f025417a8f8728b218f49f4c2f71112007c24986a919ee224a8a3c3b50dd53e1e04a82f517021b048398cab27420bdc85580790ca12e067c38b8127d2515c04a82210d52548c1d6850f238a0bd499b943105ea41cc1d4c2f7075201ec8a355238ac60bd499b951b286318f417b9430aa374cdc9a482f721ea548c44c5431a5da3f84a185517a66e0bdc1779516875b17b41d686ea9f0f515c5c0951b266e0254101826d15264fa433b8f8715420a7417a82ef05ba22644448a3514a93e1e04a8b8128ae546c99b8a9327d20bd41778f86aa47548c3c94b81812a0bd45c04eab8c4a18ec75555298bce17a4287814b00cd519e99b9466aa4f26dc20889dcaa4b519c5108dfd144d2e0604a83971ee2442c44c80730442515c44895230ee62e02a91c03b007a0cf41a2833b11c138a63b9835b1c51546e04a951d04053d0e0398f42a8b3370c11094590e5e36dc26353e9812a0bd4a8d809520420bbc9f492af2a36025481082ef27d21b0ca2b86a9266e4e0417b9516a7d308843978db727d1548629d853f0d4d547e1078014aa370254361951b0f0154761f387e0aa37054c1d582f50fc222644498e39110a225444e87110de215348ed551985ea4eb2a8bcf511131545623792ccaa27287c4f98a0d137a3f2c4ba55119afe26f29bcd4d526f1543e11c82c4a75b01ec03e80792759543638a8a2aaa17276c20889b4aa131ebc8de89da9a1727746858988aa0f171425a894caa0b15343898d82aa072264a80c8931112007ca7fcb53112953f630089fa98cb01cc63254fba72e3512a7bc9f91432315c5f254d7935e1dd44dd54ab94561dd45005485896a38b2a2bc2e901294fbe1f1807d21ed4b3e9cb92bb0fd943de372946f0e894326a2b89b89f0f22644428889119a2382326c0830c99076e08b847481cb510c2bd40958206076c36086c701ca535c3078f750fc2129404a879d0af653b40b980a920e6019c6d1948505e23e1c2f493191e761c443128b99137e44444d4447383f241144be446fa59e1cfc5f78a95267e07e425a898281cb076c36380490d8219dc08184930d52535c25280e50b8215dc8d790c929564fbc98c927f234253e4a7b838b1dbe04e409a846f08e603cc14e8e9504d653a403790f6a9f3273c50e8f6d137553dea5789c112f625842a694f58b8a3dcaa57d19f133e3db44c851a1a63249fca5789cf143a4f448d0806ea95f4c649df94af138225ec4e489a929e712d40fc871b0d2953a63bb9382a9571b1c36093ef263242b493f9329295627244df89a929b71c6c5b654aba33e4faa9f7c6c70d8252aa864d0c906fe4fba864c8171646536a6ccd39717310396a6b84a503b61b1c36081032192366407294e929da15ea93fd31714550396a55931901ca15d42e885cb205601bc3ad927f295e287487d8a0aa95f01bc3ad93bf233e43ec4cf527fa4fe28aa072d4ab0af641cca4285e90c4a4c6426480e5295e512ca24871129e628ac99487eca9e74c6473487ed262d53c64bb8aa513214c5e4e8927b134d039683994850bd2) (q (ReplayFast.packedGroup 6 0x27320ecc3a90206115c28c822103b248b440293a1101650ba916d50f08ae2a1c0ec86770752040c11086a9274217bc1f382ef10120ba41da8711053a0b1ca0292cd280248b2a02c07314361e2c4dc52cda5b6187e82889ee88df15344f241d98cee0ea408184570a32124c35481d90d8e08a402493a109160bbc2f7816b02a2019c7ec9405174e0f9c0db8f1f0f3a1e7c9e09101259a187ca6a846e8c3f320ca89446fa63211ba0ecc6770752040c22b851903b22a1c30a83e71e3e20649a693a1094e15447ec848b0c3e17bc2a08151002d07669a483a90206115c28c82210d5254bc033814b1d2e0bd417b85ef26ea13e427b82710b823a5403c8fe9002a0762a97c3a908ae146471d5517944e27fc4f88a1d146a16f45a5550f875250a622b85192742040ca175379930207e44d74d479aee1a5425a89ec8753040c1d482212852202438884570ae21aa436384a3298e025417a82ef05ee43bc954801f1126222444284cb896a351a1d4c457235e15c4081851904421aa42518551012a0ea417793792632054c2f181512a1e132ca8ac2f500f5543e17a93ba8997187c265854123ca00541849219272e5452a14d50f08ae183c2b881030a3217c411086a90946531c04a945725da3f8499b94290c1e46bc1368fd90bc650d49095515912637fc44a550f88ae183c8d78571020617c411084930d52128c04a9457266e0ea417a937902a622549dd8fe1196e33ca1d4cfd904da178c27b82f507520edaa5cc5c313d94eee01f803b0b394de62f782f505ee4dd29a8c60f05ea545a7fdc28d0dd52e0698c935082074de4081863f0c7618f45c084570bc2177c31285190be2088435484a70d821b1c00b90f700923fec5438615174e2a7c7ee934b29720b9c25d93bb1c2e4e129e6d3cd13c952e698c94b926a3287c4c78a2526a226f2a5cd34b2a793fee360954725764f1c1778ffaa6f34de40815435a3920eda9bcc63b17021b042518b3f012a54fc896c2f51be70bdc03d41039702115c31285f10442124c6f99379150e183c405800d0fba200c1f3828d0e22040c53c912d18535354614875f29161de4a01d0bb133d30a63549403286a1e2461454359e1231544fc540399ae27d2614d4d5275230a44f28dff13f14ea64f68a19187a27ea9c9c9c1138630f44e4537988ae14641108b811be64ea4311817702e2018432186410bbe17c424986a90cee1b0436382292a9a006c00b946f26f24d0ca6a8cf327264fa63ba94bca6f31aa4a6a8cf3009205c40ba85f11d2e0bbc15e8e6110061e74098937917ca4e4a9d9c9e1227625ca9d4cb810d82128c04a82f527d12e9e4088ba69be7115c6f9864d0c1e2e0431286c1256e3acc9a0939727524d2c3f653a988ae37cc3078b810d821894354864d1d664d04a6a86c7256e124c1779514a6fb25d489dc5ab1821390e23d879f08e937ce5c084570bbe189428c86c11cda19343728df3094e54dc9d44df38946025417a82f71cd5349e4e0897f13d626b448289d2970337cc31e822108ae178489d8a871702548c54f86151c86189428c85f10916006c33b8d270d864f649be93b300e64e329d9d3b328054df600683f526fa20629ecc2bd2a5d4ecea00806f18ee2702693c6770d524d243648d27262a4e364fe935798aa27ba98ad40125b5349e69388190019349e16b8517053a0ae4917837b1a4e03540918474a5b71e44962c5b927b144b63208643239e005a6f9c45722762a1c7218df31702122c31285f104421aa433b912d0c82190c00b92c525da47ba962c73b239e1a9c3eb82b92a1d47be518935723de352c94ccc7713cd47be4fd943513c944b65c084572276390c5188df30916007431282210d524d1489691ef103200349ff86c326824cac58d51ef9be6115c89d864d2a72088428c8b81003a122c721912d04f64d1433b8a870d52145c14e82dd0d924ffc1739284a25b4d145188a870bc2189435483e7153e3c7c177953910324a149a086c907b22ab48964a9f87ce2a7a89dce431be62e0422b85e10c4a14642f882210d52188c0b8817723de18f4a9188130d524c84245938d276644ec94c86c32a6a4eac9628cb929714a6696793b2a2774c841db82e905de0ae415882bd253e1a9c23d8a430f26494a6f9cb81003a115c2ef86250a3217c411086a914ba29e4838946f0e22548c00b8643031a390c6f9915100c20a34144862321ee169e9a284930d522b2c361881927fe0b9c23a833d06fa169c6a4913a8b4f169c514513ba68a1e4c4e689b90f72106498a4df39462190c9a2862504da2a1c96d8f531be5390e2518b8188ae1aa404a94570b822e0430782f505ee0bbc47488991d2a4a5c89d4b81a66e170417b86a905ea0bbc44c8e95252e390a22bcb810036123432984570bcd428e2e890fc8ca71f842f684ab0756428a22bcb81091a3e1c22b92990ca65522aa6c80f2a9711ec9dac0291005194e32194a5003639f4031813b091a18f49a1801d09261aa433b84a30d821b1ca6a8cf30ca60b9c35486c1278641eca6a8cf327060f149c8d3431bcd194e35482f9276a538c3299390aa934a643128b81091a3e1c22b84a30d82551eaa382e7278e4c645ef53b586fe21149da55478d824f1c3639545a70e4f0c587878329ed548e31d863f002d4ea636093a92a45550e4e78a2b14161e14037553f8c7e) (ReplayFast.packedGroup 6 0x100c31294932a9f13e49e5912b2a9b17bc0b58fd2aa9352cc51c8a27269213444e6919f2a8f0b9c4d15537a96628e426882e7249152ce51c8a1b0e36134472950ef8a261a0251cd0ef05ce1344a598a38a75f19d43818fd3108a49ce065831699bb19a43474a39a1de134499481d926921aa436481e919ba3ddc3408fd31b4254dc0f48f770d021c0c3c8879314724ebc1a5954728d649cc7d755478fda2e64939c62524e6503aa9bd547138133769a48cdd272e1e446978a39935a28e42e4895e99bb27044e489cb16a627143c88cdd0b92270c9388960a1df54dc877933703b24d24354879114761684a9f82f105e64d5496293cb1c9a3f4aa49c2f129263d62aa3ccdd138554de99b93490d5254da877d3490d524cdc96b934909a24ca435493372a6e1e44877953f8b42308c722553da8ae46bc15355378f221e4ca9ac5c32a5f265c1a289acaa5b26641a289aeaa4b0d34191551b85da2222a8bc2ed11c136860688da0aa2705242f453df816607da96bca3b0f210d961ad836512b949ce39e85e8947326b451c85bd24e5076633981d89bff37fc5044feb878a2eda268c2e905de16c42688fd30e0a1c0c99b814b0dde4b5c5148a2713463fac9ef91c9040617b437084f7286a406c2128f30a7bf28a471389dea5af052c35492d72392544c10185ed0dc213dc27c94352036100c21282f5190e4f7c3d691e4aa274cdc9a486a9275e1e42a3ad42d0f5a28744dd89e10e364442a16c7f10fda1c6ca8544d185d213429a8d397155136e66bf89b889a30bbc6dc84d10c4a4d24646cc8d1451134699b93490d5213444d28db51375134699b934926a213426dcc5b11b721c3c28991ef8a3a179a6dcd3370b621bbc6dc8a21144e4aec65b85f11436199c38985e709be1b526dcd47507b616c417b829500c21b2499b92bb0ce61bbc3548db923de17c4a1693972136520e36d89f0a3df15fc2bc80d3070e0494409847e9b731b24a3a933726920f648f785b1052a51d499b86ef2692134436483db266e4aec84d93970bd236e4a41547585de1aa4a3a550f88064ee2a3ad33725764b5c5138a21049637ea96bd33725ad519ea968a28a8af46bc2f4542993e24ffe30089e49a37346c54943a9875229b29fec9f1096a282a9ddc3b109e617ba7a8c9090dcd118e23187da967733bc50045b18b62003434086c903ce2a1c95748ed967607ac54345b1801a23b417a8f510b624f2c17b88969ea34f2c17b88988b630ba447686a90b6241c487b84f91ea2100c9918199002a321c3d693de9ea341c487b84f905ea546a2d8d33726921aa43c888ed001a4f2c17b93ef09ee1a042d881df05de3d422d8c5a100f201ec9dd85b0a79713e424886e518e314f487b48ed91da28ac9a39349145213465128a1f0e26199c1ce86a90d1e1d343c884d113e523b6476800d18e21a0284dc5f10f8d36868d7857e91db4e5c95d93492136368447653afa35e4b129afc1e7235d4d4695d90ee91db1b2400686a922721a040f3824324a60bbc9a885e90bde46bc288881300ce05dc23b88ed2a2d4d4617783ab2692520ca33532b8bd2179c0a584ed00cd47be66e89f0946b079c34048ed946a23b2877c6251c2d426e3129349259d3fa60068680812b242404a81ec9e63004c7f445b1802a005c00992190b62224a71dce970c4530a617790ee97fb167c53fc0f70bb1219e46f859e8c3f005c69690188b4f1e443cc876f131a0d944b9447187a61f2a22bc57917fa15fa1d4c4f300f90b8e279801684434c8496d410380ca38ea04ac297076d00360ec86c1001a040c11081d9100a025440684570fae183c543928d1012514c39c90e10cee1b0c5d682e3003a0a2484d409584420764081800d251a2024a2987390d32438422b86a9075202548c5935e875314642f88cc5051217bc0a882f5190e4ebc7f44289802e05442f7400d88ae0ea430781d908e202542458615020612342f78d9b003605545778a31268a061c03f8081003a2a1c28c85f104421aa436193ff05ce00341fa8819250a1c443a18a79051211d42d3833d0f3252c2238c45707522a1c1f3860f0c2a076408185190d5219dc3618f1f05de15449d084a7103217bc00d848b2a4a0ba40a8801701b2150438883b5053a0b1c238861f14624a448fe928113fa2824a5894748c3f165c2d092810c3d0ea60ec84570d521b0ca14857109460254a2b9367268a4d4213dc89d275e2262125c9df079e268a0ecc1030442092ca878a7f08ae543c1d481d9012a040c245824b0c2a12342f78d9b0b3e14645d386c70036055403f82e3003a020454386770be2088424990f704f60a741fa92b726124e149cb91cd1dc230a41bc88670ef218c44fa486780de4f844e2886712c1092e0ec80950916123424083a90206088424986a91e62462c9768a3110121c448f782e72656234c4a78a1b13fa27bc50489b9049612d42a98c3d0b1618bc54e532ba5b61d743b889f913ea2d444f251ef94624bb499593fc9e63076404a801b08ae543c30a848d020617bc0aa807f01022a1c00e8677075214642f886a92692544c79890f7103247bc00694b128024f2a798c45703b20254246950f0c2a040c2f78d9b1e61544e28b86c921ee0b7484d548f9d062f025ecc9cb13a227244df8bd9135150be024948ea59b260c5028a07136207e46bb522da97e)))) (q (q (ReplayFast.packedGroup 6 0x2874964871303b203c43548db72b2a46bc0f38b3a897319a4335882109720a942c252db9ffa07643548c2f012e56bc26693332b3217a4ad8957e9ffb3ff43b7807325b544e6a24949100f508fe36482db03b22a2c311817102d605dc11f84750bde1b8489c55af81e22004ad7881a985f020c27b95ad185e1bb27fec0f11ffa480269bc6671a6d566630891af1fa63ddc14586e69ffb03c47fe95af2b3156c60a38fd3123a16c4a2055af9b6e561c218861ea8272944a0955ad89ee2452ad5d2f5101156663b795989ffb0764040957f235e17c43b786c903ce3ddc9a18ffcab1320141619588ab53062c0ca8136951713c454555a788662022ad2c4310866321aad1c2dd08e9499e933899e99d7286ca028ceaab4339342bf80cd0bad567e17b8078ab3b27e462b93b0ab3707ac8d78456ab3301cc35492d6ab2f14442f7514f80e61aa48a755958bd215fc0c892f2ab274c8cac8c6e72b1f21a4340556189ee5582ac6c9472aa224da607d4fd144509361268017181d562e21e8802ab1310fc64355878c7a56160ca819110ce17baac1c38708f941769f8905caaff17a4979857eaaf7004c00b957a9f0f13e47c344d180e613426d0c0611b4155eeabd889ca8530e04abf8134a5c727c4a1492e2ab030e0409c957f848e0c5aabec63d1001481650594d1240a275aabdc873160623928dac0f3007523f63fe91b50bdd05f60be8f848e931c7c3a488fd14c155e6a21857eaaef2a143ef55758af615e42848780aae7171c4ae5571950e1f4c16e8476aadf0ae40e5821aaadb1ee43f6556b8c261f6aab4c4f900f5531614b8293049d352e6a5905b2989352e4cc8d4b1335559e53887e0aacb276c1ab899eaac7276c67089c8a237446c86d5561922a080aaafd19b235d55762e38972a5ef278497b89ceaab7258497b8962aab325844b18b0312e53df60cc8f7caaaf137c2f55555a392109423d55538c62279a40ac815132555460478089127e12d426d55498dde21c2a9fc9d30b7a2752a59c07d09f9524e3e3887128894b6e35492daa4430074910548989f224529d8c9c9264b2c0c4ed52e393822c0c4e9515989e20f8a834c60111d1394e1fa87de9b6b09b45434c1d96062732101d1af04052d2e17789929637004c7f74aa587ea1f823c9c037006a1a4a305ca87040516c6278851e8a5b0f5430544d18d5214b2078c0f1145213440ec93490f262a9438085b10d0208e498681e703be2a1c8a884f125e12a960788a1f03b21aa4512871316362a940f489f30a9a2cee8088680954b03c458d82e7137a287c51286670e264d243548aa5131d2c6e0788a2926921aa44d38773183a27ca3c9c0f1145213440ec934913e61e4c7298afd0e1a368459d479381e2278c5148a1f20b6269a11cc79325c503c626881d9269236d411c87010d0203c450d89cd0e362c6c0ef81e722a22a1c27892f107652c6e4e6870116364ec403789a312121de437589fd09e2183c9784b1b87662732078c1d909a208e43808681279636d49a486a9163607a40ef81e7048e09148a88a8709e2158c978806702e605bc0b48b4b0afe500483491590f7221cc99280f1025d41a67e090691f5d45668ac87ec969713c40338173150e15fca444b1b83b2134411c87010d0236d49a486a916362d2c9d8c3ef25c707ac543856296971c0448486eb09e24bc430792e296371c049d88297150e2d2a3c9c2970e02078c1fa84f122a108e66da84d103b21aa43c9823916361b244f7854d089a4e5c9a593491c2e1fbc31284032926404434081e7150e465403192f0963708e46da8b1aa6a32a1c3f042398f260b9c11c4e53a7620fd43098b4b90321f6a3c8c9c319c2275211cc7931b6a4d2c26893490d92394c5d581d90d524d4470b84030c4a08e457e87d329662d2c3c854b3aa7e3f8211cc1d929661f841f9954904721a02aa4d08d1b3617a2a59ca35150d394e26886a92692394c3c89401236f20647ba4e5390323dd49624bd9a36e264a5a5d4010afe059c2f44793a72e36d47298db509a207649a48b4b0f2634ac57e870b0c2a2f64a078167297617a29d8c8191e3d1e4e5a58db509a207649a486a927622bf433a870d07ee3684a9b87930ee252cc4e15537867a49cc75754b3a72e34bc8c389ae97b34e5c5ec53b1a72e4d249d887e107de2f629d8ca871d3707ac3404b4ba72e36d49a584d103b21aa45a58afd0e1a185474d8773132629ac4c84e9ba6922f7c31292db0afe059ca2b4b4b89a236d49cb81d926921aa49d887e129660fcc74d94010ee615e44cf8991261216842e68b4b06a2257274dd4bb0bd207643548d9b2a6e15e42bf85a10a12173474d55378d524b1474d88670bcd52ce9a48bd997322f629d8c60f262936d617484d10b622bf430a814b0e021bbc35482ef272e4d246da93778db627ba6dacdb50eb64dda6dad3770f6a26846da89b6a6ef456470b4dfb924a338431889d6947326244db890513b913466fd82e709a228e49de89a71bf628ac4e881d910e21bbc9e588d09bf728e49a384d11452076435493b126ee37ec9b781e90d021c0c7e991f3281e13e40ba94429bf71aa49d88a2b13a21ecc50f8a25073a1c4c33393bd03d20dec36a84df1bf632dc1dc85f128860c5a9bbca39268e4dda51cd4b32a9254dc51c8a1b0e3613444e6932903b24d243f78ce10fda) (ReplayFast.packedGroup 6 0x4cfcadcd0af131155ee4fd95f913c9132e17393f70056132caea95b50b9e4a2c539854f15bd132e9fb82e728321cd439b87110056076436392a90d523fbcafe957b138a25ec4d484cb138155ee26689190f661dd430087c70dde1a040f195b92af5506601581d910022024617879d099a246417682eb00f65062afed0ff13853fbe4078baf100a200448c843308621c4439a8015002648648658fef0996224a6bdcd7b0e261bc46c2897f2bf730ac4e955f9a15e27d26bdd34313f635ec3ba8de6a7ef00ac36386a927ee57e451582e7279157e69fb802b0d8e1aa417395f5abea2e02afbd4e5139557d6afa93971b0a272c69789b6abeb27944f693ff17c953ce95b90fb140d4fde01586c703b21aa417393192a9e4fdc50589f1131a28aca7989baaa9f5754aa78a730b9e4a2c2a7859ea7ef00ac0ec95f30cea3f4c38182e70d8e4fdc6418a0d13e626f479d837f108a3f2c18b80cb12e94fde734871b27ee1c6c17381d92a9e0bac5359516abe71a049e581eb03c6454427b95f305da01eaaf9c7452b2157c64fa8631108d57be01595d50f3a561e402941f1002561c68182c30c3d57b6407880510021cd4ad255eb901e20144008431086657a639a9144abcf203c5ce55e58f721db2af1c5cb2ba957861ac8300abbf071401e55d5abaa1662a1dd43b138557562cb88df2311573e4fd87251401571e5a88d26920b27544d789051301569e3078d8ea83f2004a0f8804aad71c2cab54dff80e61db211fc341134500ae015823f1bfe494aa0fcb3b194d46262f391890bdd4b6e0739524a54727f460d8a269bff00ac11f8a2103b203c435486c913de37fc8a795cd17fa2cec3a08ca718620af415b8805283e2a1c3eb87d3245b079c14e4bfd97fa286a6ffc02b047e27bc50d8a210e261aa4ae392ed1bfd2ff697692a2847f076411f86c90e021a047fe81df150e454427895c4847f00ac0ec80f1047e44ac53785e90bce13c45fe87371e62053c0a395d497fb03c411f85e709e217a4537912b245a00acae78fd3028e569c798423fa45a00ac0ec80f1047e2ff44e68a270e6a1cdc79884331316577c2f895b525b5577e8d78f7703a20a5c14881eb13462af419e835908ea06c44b84bfd81e200ac11f87350e6e3cc42f88a2703b22ff4266891925b729cc9cf4bfd83b24b6c5fe55a788622022a60d39f144d08fe015922d01e230bc11f95a71e6108fe0ec959901e210c411f522d83b200ac078922d0e6a1cdc79894c1225617a42f3814f028e13c4aeac89900ce07847bb54c181e200ac0ec8a27245a1cd439b8f3129824b6cad88fa928f948b601589df144e07644e680f12baa4b6c990922d225629bc2f485e709e244bc37795cea45b0764aea92db264200ac9168a26abab00ac07895ab28f948b62f8922caba344ac235c46b0bd1573ea2091391e61560621884331e6152769768c15141149f638681e10d01487e54387d31d3500ae01586c889a327544ca80e312c500ae078802b09a2076490f914f2b9a4fec35492c52b9e17a42f392f30a721d0461882b7283e174caea949d294e5284ac0927ca83f03c42f388df0bd2219ca0f8d9b0bb2048408f8169049e19d43f055cfab9e00aaa14c53909f9487e01580f109a2571cae89429243e577caee4b098afe368457e8b090fc1577e2f48a3b0d52202485294a71a461f8433a95370f3128e651c8a18abbb28ecae955d795fa1f84340829707f1487eae885e901e213442f3921f2b920b8c69193e500c613f2a14c0f12ba200ac2f484d12b8e076435495d71012076435480f127f628eca4e84570ba64a4485292f3294e50a493e55db940e3f7c4b755d9835225baaebd21f2b9a5756173931580e64c52ae8c02b03b22a1c3868e9b01e200ac26895c72b9e57443078a312ba71aa494055d18c2a184c90f95c9049a57049f255cf950e1c34ae755c781e24fec6db95c72ba217a42f392f310ce574c6cd80ab26f60dac031816909fa1f8446f801d0cea507c17c8121062d574607895d10d91574e19a8db6aba320043e98a872b9f076451a55cd8c1e55faae5c71314094dee040937aab9310f440455c7ab0e36daae0c081003613cc0aa85ee89a300acae0870103b21a0411c89090dd613c4ae2860f28021342ae2c5630bd20a5cae1c16900cd134601595c101e24fec38081d90d0208e426855c1805601cc35481d90e024b6c34081e9262956fe354939cab7b26bc4c8895512bd3bc64068ef0aa9b2a94a62c4f10dc94e9e38986f1185626fa8c6c53d0a72124403e514f810201fc3a04b53939227044e28b531395384e39a8e129b631aa49814b3b8a7a4632110c0731b6100ae36480730d52088459d954d274e1d0415b82c100fe329c0158a3b229e4b22015c0f103b255fc30691af0c22201440d94c51a4617bc46f84fd10ce507c00d802aa98b31a41b78047036a531423a53a7967601cc07886a90a7a14e48c58a3b274e2cec29c808103b255fc2f795bb8c22348aadcca73039201e40f6814f020617a2adbcfa92b6b44acad9c103292156c6a4887051eee56be1458a78aa9b076403986a90d924b6c1104bfd97fa187c08185e70bd2063c4334bfd81e2187cac3949109922ff4a63549189f244acaa69220a5b73ff48d794570afe179c278873c9ffb079c7bb4b3b9ffa1aa49998ffd13e2153436492db1446)) (q (ReplayFast.packedGroup 6 0xae01584cb28323dd4307879d0af617a42bc8167001a29c4a765419899600aca0e94191016363aa0cc02b283a132c4058f1f03b25062ac4c9c513ae3eac4b4551b901629d43ed86dd0bd530be402843f0586100c617873520ce0c14a79cfab2185518e00d94290bdd5076265802b03b2487caea879d1e3e363ca0cca870fb24e9e14b8680a43f4f5436386a9256e487c99f89f9133e1de48b6533fa70a1c6c99c897b1382414c4df533980de518c4cd877913e94c9e4f28779132d487e95b93d50d8e076435482e7243e4d2c5c093272a164ee2993d39726964adca7986672291487e38095f2a41b487c8dccf1f2ad60fd28d3c99f12da276c8c7d3cf1f5545b603789c89fdf1ee459a4e838b622a926c9d39719c12a6638d91b890db278c4eb8faf1d0618c48b644cb8056132c4e48a1d0f662a6443681d90d8e364c4cf8777078a48344c3899f13920f147f789b5274e35ac4ed4fefabce4c4a6c9c02b09962a640ec8a1d0d8e261c43689c905ce26d46c980bb13b5364e407837f100a565430691af03d657e2436c02b1532132c50e89c9143e0764363886d133e1ddc0018d9326323e7c2e58ab501fa4972436c4cb143a287c4e487b310da4e5c53582e713692a662658a99133e3f5e50e8fd713912a662658a1d13f21dd4a69918f09962874a698a992bde07644fc877513921ecc17394190e6a1f1c26686ef12321a040f1951a9533132c4e48a1d1532267c7ebd4d317912a662658a1f10da286450e86f1113e27e2436c4cb1392287c17389b508324c6450e87b300560764aa79326899700ac35486c7153257bc436933f099627c44c68a0b096a16ac9f5917d1ce5132e265933f005607644368a992bde1b1c3548fd726864c248d395f71fde1bc43899338a34f00acaf786a9101e20144008403194e14e42f7813b168a27144d489c1096a57aa7ebc02b153257bc99f84cb03b221b436391a727e61e742e8880508063f5ca0e53f38af215f48d780a91eee078417c4fd79fae56529d3c80f100a2004aca843108661cd4308801527e5469e856880f100a200439a91a6a67f00ac0ec886d153257bc36386a9267e27c44c68a0b096a16ac73985d10af215f48d780c5259256c47bb81e111394cfe01581d910da2a64af386c709961aa498993431fde25ec9d389ca9fdf1aa4af78fef267e50c64bf95b913054cfe3bb802b2bde50c4201933f100950c65169540a67f1e74b054fef9a3a3fba989d5b105e20bcc7d48f59110a21cc448957f06a646bc55e81d11eed4b3695492cca34f264c4bb899120ae24444ca51a1a296281a7f7c9771342452c4ca486d80562a64af786c70d5221b49548fef13e2282c25a93eb2bda345a7f7c02b153257bc43692a9099653549e186c703b21aa499f91a11fde4c4cafe88b3125e2714479897b1352270483d9445137e4e4c0fc8499182e0304860840d234e0a92989d5ef255200ac3548fef1dd257f28d0d5ef255200ac3548fef215921b654c95ef0d5221b44f88a0b096a1e2468b86a900562a64af794d510da27c4363898d141612d42658e732c26200439a958890db00ac54c95e709964f0c8d0886d138627044df8d85139630bcb098d7ba0622582617c8051002344c21f95e890db132c01586c71532579c9e191a10d5235ec436802b09962a649e195e723425844b09879f185e1cdc3fd87352b6e2e5a617c02b2bce2024617843d087e498498990c3060a004ca18561380561e7436383792c261cdc3fd87351dc203d45cb561380560de43638049101230bc21e843f1a5a004c97d5611abce20144008d13080610fc39a8a2d060946864c989991fff3ffc4ca4a9980564684af1802b0d8e132c9e18b0f2c224c642658e69278600ac8d086c703b201bc98893e112f626a4a2295d50682173c3e389610dde2a640715611899600ac36394a9a7864c44468878300064e1cada82f105e621ca468d3c72b6a2342988c99320c6269a8d0c02b0d8e076426586a9256e4c448d0927f2b620bc417994a8a90b07e4a4253bfa7864adca6a931700de4efcb07c631272558368c4833aabd757ac8ced19d1395582e2bc96098be25322b02c871134d580e1a98abcac0317a42f388df2781571e15f821aa8e31c6c515545f8102517a970c9cf145636ce4b989e1134a4b847d54c33934e28045068c3312e9132e01584cb03b236ccb018db303b20b9c265802b235e07ac7bb94710f3e0dfc9fb5471899646bc0ec802b03d63ddc9a1860d1b66578c1758da10d8e0b9cb0395f901925804ae08681099a1bbc78b84df1a6e57da8a4d5c7259936ce01584cb03b2368436382e72bc658146d9837f28e136ce26581d91b4200acaf1960505ce1b1c9d293192c1215e42bf85e92b2a1e742e88db3062211e48a48f3aac1300ac26582eb03b23684af196050d520b9c3639343274a53bc30691af03d6581c06496012b821a0426686ef1e2e137c69b8a251a8a281ab03c1eb23361a02b02c1d91fa657cab01c5792b2a1e74402560180f201f403d824cabf334c44228573062d4fde402880126f6329a9d2d3970e262892265c02b27ee132c4e795f9274a4b22affc16b1a4557e6363898d2bda278417389111375132e9fb82e709964cfc9d2c02b2baa1e74a0f533f80561b1c354933f101e35ea99fc02b0d521b1c95488010e224e946a392a103f2) (q (ReplayFast.packedGroup 6 0xac3d285cf066a0cf468b95b5156640640e881c910e62af44484c2f860e00ac3d285cf1002507c61794649a2f132cb0d94fb1386345c4ea4de3a0ba26fc4d4897b0f160152265d4d914010cd6183802b0f56173c02383350996378caa794a9143a27c435682e729ed36f633d8dbd092153de9c894eea953553ca7b94a92a9f0c1c265833505ce5496ada9601175a553aa54c4cb060e00ac6f1833505ce1eac2e780472722506eafa93958d5a1abc4bf539185d607a412c825505b6086a6f1c4cb2b6d36ce40b87a691a307a46f144cb866a0c1c01587ab0b9e58dc173962b2b6a153c9458ade866b0c1c01593c311a241f49c893c7272e132c50e89f126fe2c3c51186ad272a1eac2e78047190a35dc25481ef2456167c12a8257066a462407f81df05b60b8c71e44cb8056234483e93911b66132a9c8c30700561e9c468907d0f56173c02395b51566072480c82f92bbe38f4233888904ae52a280cc0af015a2c0480c4db38c0239a49e1941a899700ac468907d1cd20c1c9e189c313320f146f395b51566072447482f32c0217c426548d1860e00ac3d585cf11a24e44a6c94fb1b66273aa7dd3c32c8553664f189a72c1628aa9c8c8d127860c1c01587ab0b9e4e444e789e1134a57f44b95391860e00ac3d585cf2c365364a7d9391139636144e054fb860e56d417982f11c7a4f9403d9584a9b30c1c01588d127861eac2e796010be25194a6c961f2705519601595b51566072417c80af015a2c048e9c4c915bd345e205894913f523464ff89c3060e00ac3d585cf12ce58fcaf543078056345c183837f20fa4adca32802b060e345c1bf907d11a2281450691d305ce26c2960ccb7140d474e38d91d291a3345c173946b00560c1c68b837f20fa234496052c78e361ab4af852c180560c1c68b837f20fa39a4a5589bd1402180496089571236236c50f92b7258e27cc31786330d5a12d4b2a53bf83f254926c0c5190cf5345e183802b1a2e2b5c40792b728ca3604517899a9b030c1c0158d1715ae203c73492b71b02267c87d89a69b030c1c0158d1715ae203c9df83730f5616846c0960f005653ec1798bc90be244ac55981df20d136066c089d0abdb119c12b4d17a5524f0c1838d17139e28744ff8a0b1376154caf694712c2d57b6af693431afe288a68bd63d1a2e2714a3589d09a2f58f49e18d172c7a3604a35c63128d635126c0ca011dd2269a60dcd8113950e761ce8c1aac7b0c1c015941d901e50729f4c7a7259b0e2c2ea4efb940a260c35792cc9dcb25bc6bf896c9b0318c462f4d17a9a2266c7f58a0c99874e844804b51921229e22b2d62506922572183c30705ce330c50e83070056282c3c489f10d5a12d468b964527d50c1e66189e1139e26941dd93c313fe282c50e87890b46254c48b88d700564fa418c89f1096a15343568d1716a217c48958ab303a215941834b51abfa168c0158c3d0c5e18cc6c087670d5a12d42a987891262162c5a880ed0e3e3b926c0d5fd0776168c77d8f0b1b0157f61dd8e5ea7d300ac9e18cc313fe269450e89e1139e282c4a9891711ae26ec4f895fd14161e249e189cf134a27c425a86ad1a2e17c489589bb07764fa2afec405067e168c61e862f189f360424a8c4ea7d3593c5594cc3998627e483dd4d30eea4ec2661d3e905ce00acafe87752c7a51144df899320f6124c661867a9df712d42a987890eda0c1c61e858b0cd219ac05c81831df5209e076866b104d4fa6afe87750056594c9f489bf13821534356907b092619fc33d81e90dde312c4bd53e9aca657f4a6a802b27d2595c4d889d7122259144c156578c021ecc9548775200622dc49988f713a626ac25a8c3d0d5a18bc31996558aa61db460b858b0cd219ac04d8a9d10421a5438f8a60a7d318043d993e8aca757f43ba802b2c7a26fc4c989a9079e41ec24996518cfe593e0e88074ac7b57f43d987752c2557f6b1e82e72bf959360f18ab2abfb00acabd95fd2c8b07a47ce8ab30e0a5242b1ec02b27865914abd899913aa270ca6c85f1225658f4559564b8cf659269d09647a8de21a4375563d83a22af41a9898103be58f2b22c99913aa270c01589af067e55eca6c85f1225632c66588ab29817270c4fa89d518162802b21c601299d59060fc822ea7234fc49e19390ac7f58ecada82f12c7b0bcc474563b93aa4f0c1df9390ac734dec404563785d600acb1a963905da348c031806102d61c3cb1b85e6ac7317a42f781030a221c3c1769637a6ea19eab1ad14f101206449ee85e90bde040c288870f0cf558ce0b8819aac63258c202895eac5f072433e562da8e626bc4ea8967069258a2b15d5b514e558263d996090bd1356e2f485ef0a2213f4a318d5aac5327547bc8966ac4f0db43d3508183a242027f1c4051fc5589619f834312c5588e4ea896728e626bc7f189f4977727844e78bbb12e60e341bc93ea97770eec19e8bbaa6d70d24202936aac4357f44fc55eb93aa51ccaf589aeac3f35ec4df561d8f66306ab0dc9f92c33276c4cf903112d95616ac2861eab6f205cadb561794564b4cab6561593c6582c4d356138c025322aced59d14395846053816701a93dfe7bf89a4ac1740c44ba55f9a5a623c44f855eb86923de2af4cb7313ad56e658189d4a64b27249928a1cab6f00ac3d3541d8f4e0e2c5dbc5d50f49132e4ff8bb71401) (ReplayFast.packedGroup 6 0x1026a32890510c61894320864308123b8c50589d72432202cb1d89e713064e542a682d3122226c4b1fc43d10061c443aa4ee39dc6431647889d29dc7154c862837929aa58fc40588f112b210f44018c311dc558fea6a943ea18b154c789880b2c765354624902d935a24444bf4f138aa6168ca1f4ee39e260cea4acc013002e00544494409a8ca218c3218641120a1894b10880b1e3e0ee420489d71073397c4b44409901610244b18ff713563b8c41c897c8813202c8168ee31cbe1de447188a32186256cb1f90c5053e1abc1698713145a10243aa895910a140b617d85d5205958fe8618d1312dd58f61aa895eac432784ada8972920b189448292b11401241643189ff13aa202cb10846f13ca1ab4b1d8981120a0b4c77581d90eaa1c44389880313f610f43809590ac770e346d75637802a23a2b10c80b13aa0eec17d8c2f1dc65252b0fc71313f53b8e1bb8ee2a3e31ee48f85393a6961db2617d473185d218e43192e3938a32c64e185a30c4a4e4a431c62510c628bc3bb87c311e24b8a431c77713aa587c5e485f119620bcc17888e910c63e1a658c9d505f626bc87f833f0d8e3574658561f85f61f0cb1d561791e22702b07c7c329a22c0c4eb560b8f661ddc60a455d8aba1db2afed581100957d63bc80c10c0615aaaf8c0c10ad5519611889fd139a3ba411889cd05f65064a3295b7a672289a25cc76b097156d63bc95fc9fa319ac7e8538b8fca4e2aac4c5c518212c269068b08ab0f0bdca8c530d8c1e4c32010c08b00411f663ec8c8eab0b1abc97545c98ee61722684c0731a11087e017821ea3630c648d847e39eea1f8aab8c72f2afa422c59588010c8e0434353822305761bb4991851321f14a4e3c4832101d603a4949417d8b4605f225cc763097147a63c691e8aac74b0c9dc51fba5e647ea7e8c78d1fa147368e291cca95f4c74a5744738f1611caaadc7851669133e01b84ceaa131de460b52f78f064bda96ac7e525a952f63bb95089d3b3a74a5e554f868e30daa9bc35901c523562d188d4a87300bcab84d478f12351a2d3c0730b4d46f63d791bc98bb14e462e530da872529a5c1c07317052c36039930c80430084586521b8e76486a8f6c6b717ed1f663ec91ec97cf0bec5f34cef80e633ba72fc7791cbd14b63bb852ca9db54dc76552358aee53b23cbc01d246917262e48796aa4b1e2c7e14f7b8eea3deaa8dc01d2305462e31e918aa2231e1c88851638b5e458a5b5c07316d53cbe3f18f2ea74b1a149d243a5874a44aa5a2c7b3168930b60398c2c843f0a6c10f54fb8ee2105a7dac0731f6936561b78d94a34714748d14d538b56354a8d8c78723613cb63c38f2c9c2301cc7084f9b84263e6a55fc073157d1e560398794955b01cc556548f8732523a2b2c44d0ac9529e307857894870bec521533b8a764cea879c57721e50eae1d594a6a6531f9499454a1830e5282961c7e5258543d617490f4a1671234859402f853600baa7bc08b011a1172a6cc7010cf923563bc88d4a95318cca4cc1a10cbd07f60fe8690a8cb08c44fe89a30ef2286c51086670f7a5272a0dc9f513aa2e4c4cc538793aa259c237900ca2c31c6c3c19160860f072417c4231860e08c499fc02b26731c048d3c67b231f592433e4dfb8c6244426c7c3bb00e92eee38082390cf908c61188bbb0b9e57525ddcbbb1b1e0c1c4088dfb272e4adcab183071b1e2eec4088dfb272e4adcaa08ce1138a272c85789c09bf72834224ca1f089228926ccca1f17021abc4c74449a15e27ca118c231060e363c4088bbb269636642f485e72c02137c4338d9b02d21f8417386ef1bf64e5c8c789c90f0611228c7d1a7272e4ce422489db231e267a224c7ef1a6e112299cd55b12d937ee50f8d37144936666cc8dfb26714b362058d169bf7363c18388111b322eec95b9397269637ea6cccd9917760c1c6c7881105ce4b326ccc3071b1e2eec95b88111b324e5c5cc9339938a34644e54f9fa93226d26ccca0d13a225d44f18fe31379306e4e48c1b138908c61188d8f060e1f4c543802b17b307ac33e47919a3227ea118cd8f060e1f4c5438811177600ac6cc82311f3e37dc95b9309270a1e444e49395267d1e4695b806f26721de44fc42319b1e0c1c3e98a870be220445dd802b0cfa07440f39387272e1e444e489bf12c225ec16986af046227023c8d1a70f2201bc3bc8bd8a70f28044ba89a7270a1d944aa52cd940227444d387792599469e3c191a6a59b25d44d395fd13c541ee3578f389b332eec98c8d8f060e1f4c5438811005619f40f393851b3227244d4897b13964e5479c4d99a63236649c24d8f860e41ec6c74fad92ea3eb44d3507b860e00ac309861515fa2dc25ddc30710162eec0158eeb0f4a561c2ea5019945a256a6e4c403185d2eee183802b101629d440282c31776441c22081912a36184c30a8a7116e1345eac4899a985f27544cc8fab12cd2eee183802b10161e94ac387a7259a4fda448cdc913e90cd63578694860f0cd44488373060e2eec98c838906fe00ac9c395b52c022acc08181c903d92eee407958691230cd41838c2f066a22441c1836d060e561c68b8bbb11220c1cac38d17066a0e0c1b69621283641ea68bc33506da54941834bbb943a27c4a7786b51319224619a830717762244617c7a12ba92eee9e189ff17762692448cc2f060e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2617389b88e9327f44e693fb144e18043d993210aa6286c489894f11a6159c249856b0162445c3e583c703021bbc37d83b90cf6208c91786a913162b243a49006995b07a41758bf0982b1c0411c8bbb03b21a02436c7cf0812268c4368c15144d315e54385e8982b3054354802b03b227bc746920d17fa28843808e82982b2eec9854bf184b20954159821a924b177c54387d31d7d21b63e789fd139a400c4ef47cf881221b411886250f9e27e44e4899f27aa28744928a1f05ce51a2492c7b30c82190c40783090862200c39b91170de228623e7c92527aa2fc43e791f113891f3e17393d517e24adc11886250f9e28aca38956c8f9f2fc411886250f9e2fc4118862528d64d023e7c7cf14192fc69ea82310c4a1904321880f17e2305482f89cf0d961dd46ab4c1585ce203ca058bf1182a3b8c50594d10f7a34ea60ac5a1101e154ca1f87750aa61ecc47889ad12b235fc2188cad27512fc640788390862200c39b957a924b08c44cd90bb133121b61188625081221b43b1892513f227244ed8efd133e1d749278c57264924965f8886d0cce1d8c3b382310c4a10247898f7f182a487c5dd8925144930563ae92e3182a0b9c65889e328d62782658ccb125ee28aa7bfc9991efe268490f93389e2708c432086431e26493c118875d0c4a481487f90c50ed6168c658943e9e27199c4cc899513423ccc65889a510163fba658c75d0ece0efc8024c15ac1e282a5f0d497136d21b61188625081221b44e489db17c227e44ed89c9133e400c9278a1c90db21b45f8c9c5196208c2436c409272621b460a8231256e0b9c789486d88124e4c60a92b704621894436946514192a664be9585135521b65f88409272630544368a991e752fc6204823127263054a1e8bf1070608c4326921f03d20bac10d825105c20a547ce54658f7250b2a1ed2b71e2718949ed4bf1982a4adc5f84c158462189460a880b1e2542ee2a986250b4642ea789cf132372266a789d1b911e2265a60ac2310c4a30547898fff85ce2692789c2310c4a305417387751ffd305660a8f1314154dae9b58972982b4aa43ba92050eea1ecc60a53db902a269a5f8d48f27b6282c5f88a2aa7b71ecc3ba8c152c1d3dfe4d293c30c023dfa9c9c40921fe2662971c9d5140208c431289f50f120ab2927c80b237143fe17389f521fe1b1c0f494d513ca11bc33f84b50d5a37ba87dc375249d102620489fd1412519450d86251faf23c44f74e5f8e022892517c6ad14cd1f3e49689b08813519431284090ec61f3c50289c9145e4f544ed8e5f1dfb0ab450f4e5f93924f544ed89f90c4a202cada896d2c76261c4f582d30d76153462985f10fb6302e3778756945f3f5c3e7c7630ece18943e78c0b27aa397c51787670ec61f3c77e86251dd241963b3955b14553bf63128b351401302e3e787630ece18946058e5f966a2742605c7cf0c9a199c3b1875d05f639b40378c0b2c1e281c50586c718371c04a6c88690dcd302e3e782fb0eba1d8c03787670cce302c363933921f62892605c2fb0eba1d8c03787671816205c72f86c71dd6523c3b38c1b1df9397e60d96208f9f199c32086430f9e203c82f93d51cbd417e4e58d9f22893b8e5038d9f2431397e40786671cbe10c440187371446303c5e44e5f8026005c00a8c8720d22f223e7c6430c82199c31287cf1cbe202c82f8ee313963fbc8a2505f940e3fbc90c4ee39dc6202c333943d20ca58ec7f78bb113124e54169963f29c93b8e40586671dc6417c832cfef13b9417e3338fef2b6a25ba7f7c7010e6e4c8c4014ee3860a56d48614e5f8f9e18943ae92051e26306e3ae876705f6584a3e7c76b0c4a522a204d465081227e450289c90ef2154c3e78a1f256e57923e7c7cf0c82190c40783090862200c61882b718364aa41b98acf067611dc23e816f20bd306e3e78a0513f22724b0593d514391f3e4e4862513b61f3c5f0ca1f256e0ab23e7c9db139228144fc86410c860c243e792a9087a2f8460d880b1dd6200c354871113d61534b1d9065130d306e3bc8c57160628725f0c9c913b60eec4fc8e5f12d91f3e3218641061227244fc8ee9143a202c3e78a190e6e1c0440193db0fb51f3e2a9877917c11026a32862508121f3c95b8c1b138a3fbc5064c1b8f9e3b8c4e891f1220e306a8f8c9d10e3635144e74ee3a3e2154c3bc87cf256e4b8c3bc8ee2a5c7441c9c951f18f9e4adc31289c31fde28023e7c6410c86203c3e792a90f120dcc2178acf2432200c61882b7067611f4179811d1ccd1f3e32186410c4a47c43e796171389355e4e59343139e51145dc47cf8c82190c8f8880f0c4a355c1c592e3243210c440182b70e6e11dc1dc93d5140e1ef43bc8a0b29a21bc43e752e3a7aa4b8aa1ec8f112b14b8e2a985a32c1650f26cfc4311959355e32186410c4a4f549568d57141653445e44d578ef2203c2a98ee9190e56944018c310e6e288c6ab89bb1f0a0dcc6cf51f1901e270c41c843110061cdc9ea89fb05f64f0c4ff83c51bf93b8eb0591f1145528be5178a0a920b25d454689bc9073004c00b9636881351942048759256e4aa43c486410c8627144eb9219077610f441c92051016200c775963b0e22279c3549053130520e64eb883913e91026a32840925c5218e38d911113511026a3289050c4a102443192b11419218e95888f113e5) (ReplayFast.packedGroup 6 0x301602093d519ba0e74407878f064e10a440286250b46301495585a32751301661e89f0873b3374020878f064e30141ce83d913f6260450086af17de0bbc9bc4c05a596287a1cec04127aa337495b92bb278630141ce8a2a99bb01043c7832720be203c2148d570e8e2534837880519ba20e400b80130c4a23c4449505f80824f5482f89f913fe4604500505f80824f5482f8a1f29a64b448f4cc5513d5417e3c7832705ea0bdc82f91e8a3e3052c7e9505fa302417a8f4c89709f23e547e9814b0bde18949a0505f80824f54afc4f9589f232ec73686e49d67189462f4eab94322874a698cb69a172774aec8d0a9c1f1abc2214c05a72e301268fd3970fe933766ab8f13002932be4fc89fb135e313eac28980982f018c030870e808301045dfc78f160b0ba419348ed8e0613c4a3790f719563acc27485ef02a64fba3e7c70111da09ce340800d0cf901063c78327008227d44eb899b0ef209cc87f94d114160f3c3e787499aae1d2421d8b0524311f3e6578a068e93355c8378f13243109ce020899b13ae283413994d10e9109ce0208a0d13ae28143c7832704e610443e78949140d1f3e38087cf08c61f5c54eca8704da3f64a0a88db8bc60eda3e7c7010ac63e1c82f91c484e7010413947c18d5a4142139c9b10f1e060e177832680831e3c19380410306276c4cf877904e643fc50e94d3079e1d1c6578a188e8f355c25c843b160a0c2225ccd5720de0abe789830884e7276c3c78327256e287c13982af143a534c68f42af8e224e5c38086e50dce13c413687ce84e7287c6fd82ef1369060e3c78327030609cc1578b1f0e262772157cfaf13c509ce3c78327030609cc02088db055e12e21e8c01718510abe3c7832704e64f0c38887130e8e0abc4d08d5707a219047ca43d19aae2024400843b1e6656b427b8a9c855f1c7438f8711079e0cfca7b85530f12168c5e988590662180419f95090172008c46a884310ee1f043128809080643040ff83d1055d1f062d1878911e2075c927849a8e8f1e3c193874705de26423a3c6010b46154c81889310f8233043a3958c8f831e245e9871d0e3e1c443e085890b16189425a91f513591f06a548bbe8973245c4a988d7134a1f942d193c30f12154c1cc85db0e261c7c38e82ef13760cfc42c882b0f8247a43b68689097203a42c548db80821e3c193818304e64f0c38f871d0e36205ca3889a7206225d42d185532bea255c48d88db13e623c4304963b0c664a9c4c74273a1fe1c44389871b274a397c37286e7274209b41398a88963f209c75f8b058c821cd4ad684f710022a7655788fd91fa1bb2413cd5720de3c4c18247cfa38a4d4234bc3cf11911a1e20682cd08b5121633d8493066107de2a68abb0ea9060e020878f064e060c0fb86ad13a507de24285a3126622dc3c489d3096a23c46d386950c5e2a7417789aa830701042a9818303ee269c31884b7a2e6265a0fbc04103ee1ab40c1878f064e1a5c2d18553067e27cc3c48631164e1a1c2c244858f1212dc66e41f780821de42d18b0503061e243c7832703ee12d44788a671b4e554434a862f0c6219a454e82ef137907de3c7832705de01040c189ad0aa61e242d18779160a36fcac689f30c6210443e7418380821e3c19390ff2786060c0fb86ad132d07de87f89a50662168c3008c171156249c3c48485104e25dc4cb84b511e2369c34a862f0c66026c0fb4827a1fe269419884930c021b1c4cb8a670ece34d20c1c78f064e43fc0208183104e21b635689f0904f168c4a988d70f12154c4f8943f19e612d46d3862f090a1a5454e81f385de26ea0c1c0410f1e0c9c198849303061aa435690ff278607cc34bc2ef135907ce1e796508307168c30089310aa61e245e9833120622c7c1e7878f064e43fc9e188271b2212140f984b52aa2060c34b41f3801607cc4bf44858f1212dc242868e904f124c2d189310f1e0c9c87f93c30d8e594434bc2ef0aa61e242d18bd3291a26b43198a671b4e125441341838f12154c2c2862f0b16060c4988bd3160a0cfc54d8c4f10da1a5a4a6c6430d1b10ec402404193f2266490f8e0f0f1e0c9c4fc871b140243fc8f8804113aa26041698bf713c901063c7832717221b1c4fc871b14021c4c4fd8d5713aa1a341c689e508de12d426d84d50082124c905867f038a0bbc10d468d8e22259c1aa82ef135e1a340088fde8d1b259c3c489af129a1a34755521f8f1e0c9c4fc921f14024b1c4f2521f93aa43fc8f88e0f243d4b6e1e7845ca43f487c36394d513ca11bc25a9132a49f152c302865aa43f30ac4c051f193fe1bbc37889fb1aae384c7898838a1ff202c862cf1f217755ac8e24d918df6364282fc4f122b2442c00f4fef8342198a7ebcc4b0e9a1c4c4c44f7f9e26321a6abc2f71aad3c4e17a8efd80fe190c741959e9d7f10e421d83049d0713e41444d578e6e09c4a8a8cb189f21bb2436c40d09711f3e19f885921820c84a3c85848e93347c50545838d8e3e72204c7b30f7228aa193c7cf064e2824a5889fd1fae286a193c86d0f9e28c420489a325da282456489cd27f6286c3a486671442289c99089fd1226253c4698cb10c4a5064b22898b0d5e07e42c183270806482440487372c563cc22c1c6330c5e18043d985832ca934ee0fc92da9963244c4a788d30cd619a42a9858901d220741e047498e92)) (q (ReplayFast.packedGroup 6 0xbd479f9069274209c487b8a9d27533a5c7e9532580824c94b005351a7aa03627cac2e9008203647ca93c305de4c649a8862527525162a0ac9a5137625cc9f7c34301c54ea602082f501b20e247ca82ef1b5a1b1c17b85cf11da011c8e48bf103ce019c0a59069084a09c41db50698c7e18eca9191e5190e41a425387ad1a694d4606c82ef26a201041c496011f2a37ac6d686c705ea173c02393a9084a119c10d8256a753010417a810305ee4e4c08088670b3e17bc01f814b0916188c28e867aa727020403f815100f20a2413b851128694d4602082f501b23e5417782f72c0223b4992c623029617bc43384f900753e561c48811174e0f7c0488edf150e50e416e8f948fb320443ec8090a623111c5cb4057943a26944f0898d00ae26ea97bc1f9164d379e9e085ee8997132c4f285bb12c9132e2db85c512cd118e2cb859911be327206ccde708c603642658f3aa5c70e145b344cb88c64c6406c82310c4a132a965c38d16cd4b064ea8967069226ba953c6c7070632b28f8cf3913b9379e06c8de70462118c98c8625099628044f1897513e606a42dd8b42a2c3102c8b04de78082218e2e78841871a36b2265c4cb177a26fa265d469177a218a010c0210cc5118e02088410b9e4a9c23180d905ce132a420d2a70092118c40b80d900822c8c96084cba786132c6f38b0f2c361e0c98893e100de35ea231d2a708c6010406c82310c4a47c42e78840a3e34a9c024846301b208c431280412582210617391eb1082287c4f1898f13e64e948294841908227544ca87791bcd21069a591f110814b1e4e0905312f54b0617380f906f20bcc97d52a786ee010406c82310c7e18ec90f85cf0b26011c363924f041231f419d524f8216482a90fc3771b5947c63c18e169bcf26fc83189da88c70364231804099571ee459b4841a79e25b44cf8fab1391118e118863b05ce1c0499c90f703b20bc42ef868115120a5c2b140d98082210406c88172576118c2e793c705de32ac1748de6a3d74e544c386bb13d5379e1c787a70d52379c4ed89e1239b274c6c289dc9bcf379c9e44cab908203641779319278e32ac06c8817008221042318daf07060bbc2e796010206387417b96010d8e473443385ef0296019c28e8d80a39b0dac080807f032a3702875c277076d41ee1bb8dae9d8717bc76185e888c70bbc98c884101b2205c9e3846320f5379e9e19383079e379a83dc0410f4a07642cb8599180e237c08185ef02960dac0338b5b0a3a0bd45444f39abb22ec43314ee393da56244b74dcd8c7618fc6e64d1f867e0d1c4bb4cdd8fc2147c8e24897867e0c82231c62508c5222630a8a87175a2bf4329c1e70d05118e68f950b1a3e317ca9343a38a6a17ba06cc84105de4c6406c89f913aa28044fd95cf135e104469440d980820bdc17a82ef05d2210477180d90b9e035c1d1863f03722224a91846315fa185487544638c4a4c6423186530f3a2a1c2f0867d153e074420191ea91130bdc17a88951852221444b907b11110e8eb008613239a3c7c3ce8f3f26ea129c2f7848b27810366771804105de4c6417b82f505d2210474a8cdd0c4a18eca918f390c2a2a1c2f08afd153e036420182b5074607448f5cd1f134e263ca9b897481b301044208ee305d20bbc17a82f719ba189431d80d91e730bdc17a8e9505de4c64174865315fa052c2f68d551e7e1aa479c8a1f137a263cac28e5e9e734e5c73f911113b625f479c89dc81b33b8c024804105ee0bd474a82e905de3374a9186251082184c30a8a87239a178406c8fdd04ce0edc65e813108060cf406d93191a3e0c844de46538ca61f847f9c4ed2389337674a85970b323374245848f01ee3cfc2f385ef0c2618548e68dd5036e3c7c3cf8cbc9dc7010417b82ef05d21b1c77185cf01ae3fcc82f96010c7e06e487a8afd21d70fa487550f58cf61f8425091c4a0bf18545438afd1bed3fce02386c705ee0bd455990f5185200f444b88e500f6222c0f384112416387c54387a107721f7a771c6c705ee0bd41778dad0f4a3a541c680d719ba18fc0dc81010b36122c33d8afd0faa1f4c8754cdd8b2e16642478c9d86d617ba420c2e91081301e2cb88df0bcd236e15b825690830bbc98c88db108227e44ea89ff140226bc38d841108d9210666e88db2786205c02082f705ea0bbc4208ee3071e1e9c0ec96150c024c64603899f193a2642603c6012632309c6038c9d8f5a1c6c3f7841111ca32749e54ee385ee0bd42e780490f4a3a540ec84f909224f2c54e8fd302e2052c0ba85ef0b2a04c2420ccdd11b6205c02082f705ea58ecb0a961905de4c643d68841132a3f045b6899090831eb430088db27860bbc98c88ed184e210420888e509f22a743e386230dde052c58090f699bb236c177931905ee0bd4476889d145613e454e8623029617bc655c62528e92a7665591f10bd9236e4768701238a2a743f0439d91b63f62020c78f064e01041ce89f519ba203c2148805195e253432094d114162f9477141b582de06d27cac47f084e427a66ec39d00824f544fa94d10f1e0c9c9ea8a0b0eea4b049ea8a0b0eea283417a82f7003e3fcc7ca4caf8852203c1ef80910c262efe8f587d8873b2efc1ce4c0589ee17b21cec0410f1e0c9c66e839d101e37ac1778c05195d30f64fc8c4f13f530160208cdd27aa301450c92ab1439) (q (ReplayFast.packedGroup 6 0x188c2ea847502ea08ec09755f3941a314c4f9558780821b046f3961700820664ac394792bda0204a9b848f2be612aab0bcde700821b04a54946b2c2e1942b0cc9e1082226eaa54c53b0a7e1a7aa3cc2f5008251e417b94a91bce58640a8819900f25884360961aac430e74588561ba8f20bbca54961900820bdc03c807f0e8654dc350848f042a417c25556198082379c17b960f2c2951e617a80410d8251e2b0bc59109864d9aa3cd4a91bce010440b82f72c2a18fca3c56158ca2490ca355613856e0acc350560185720af435054a99bce010404195210a7614fc34f86c52951565e38a89ec998b054c6628a929c3b38742f44aaf89ee1cc45574de785ea379a9ddc5390a6a304a6f3cde72c020bdc9dd807c998b565c662560185ea5804b07c6c1008158066f380412c165804a9b8151008217bc2479586ac030544b00560ba8d6043455386a0ac0301042f784f92bf30bdc71d551985861d0a91dc7b50da938ee01e803f0d45379e0208de72bda0bdca8c8e3b247529962608a649c77020c08186c1292e57e4992867d0cf6071428c82771c7557e639882f51e2a130471c523ba47601046f395ed2a3257ce08193250d8219eca9b848b2b0d48eea8c80410d8248ec7e9814b1d2e1b842f755ed8fb2573e4088afaaa33573ca8c55e593ce34644f655cf80821b04a5e85e6aa332a4c02085e72b9e546424786c12a6d573e549804122560bd401e803f0d821a8aad2c811012155ee00b8015153955169558a2aa4770bdc1189021002e005401f923aaa6f1a8c34f82c10e855456362820b0d4548ee91d947aaa231c544fd439d8c264714543861514e209b41ce55098c162a8438487e09bf737ec500546b8d4630c434f50f58d8a131c555946a9bcf010436090f505de0bd417b8a9d24861a8c34f8de72a36082c29c84f90e8543d602086c121ea205ca848083292e01043608acd0baa58ec7759104aa1343d440b82f728f3010436087a7159a17541c2963b1dd651e400e8f3f0942522aa69c01d22560e5aa3cc4c728f22aca87ac0410d8243d4a4b808328ea52a2a5ec5390a6a1a7aa54c2ef2209525e350853d0d4551d63cb905f152617a42f3814b09ee4dd483450f580821b04a3a90f500821b043098a8705de0a64a45c4a726b6546a87aca930bd2052c57e867d0cf643d49ad9479abbe1a8a661c70129b2330c33d547580821b043cb905f152651ac995870d21e951ae263803d0d4551a62b2963c80ab10ec21c84031e663afc1e8830900aa2c6aa32c6670dad5166276851ea8ab287c4f189bd134e01544c7405780ae28aaa1ecc2b130d50e64cf94bd1431506617a8f3ea75f482c0e6821aa20f28344de9107134d4d5600e8f3e87d721141f584f10e0645429a8c38928a9445690c8959061242bc44a510d84da3f4c375510797e625d2834c2990cf6144c0335063aa2228927cad0af136d391e032851315110a6633f82990cf508c611888ed85ee0bd403c423180fe020474140418082112c31e8231201623b26bcc081152e3c4c8a748ed8082112c31e823121fe0bd41779601020623b46bc8f951c8e3bf430f4f958082112c31e823121fe580408193549c8f41bc1d88b009af343fc6ab935491db0104225863d04620bbc17a90ff0d8e4b2c231804711da35e4041821b24161e84abe85390a7a379a6bcc63d0c3e10e46db880518620adc88a48ed85ea020477e9634889723b422582310c4a03649ea8d7901b24f54225804111da08c431f863b1c8e0b9caa293c69c8f0dcc6d68deb0d8e173c2c98047005a2e5c08595ec889701047ca80d9220e23b4118863f0c761894831910d06fe0bac176906903b257cc7e9867507da0c5c0ba944309f201ec2258e46a0d3010406c88ed046218948838f9520c644349a882ed05d60dfc31d87ab0b2241a403d84f9123243dc2508679108a0c5c8799442a0d318fc31d8745190e20e470a877520d14d461bf8b6703b24ebcaf9510da63249fc99493d6a0c7036488388ed046201041c48dad0d8e173c02392a72786418c16d825705720b0437386ef26a25064a1c83c5133244344d3543993a251146a154199cd21f229a8d319143a28aca38932927a21fba831c63f0c76112ca918015002638f27cac0d906e6441c02088ed046218fc31d82e727860bcc1788f9528320764831807b085613e448c859526a1418e8a291e520c60c22a0ccf9500820bc417980d9220e0b9c9e1837311da08c431d87ab1e7e164c9d090f70e0641a4215935186760ae416086ec9f2b010417882f301b2441c17393c306e623b4118863b1b5a1b1c2c9802d0e8a385483448ed85de4d444768f950c4a35e695d93191af129f6467890f129629f27cad35100820bbcb00810311da3e549aad32505ea0ba40f6867d03b22a22992c51d0e1d2a7601f803b0b3d23b69a882ef01b2010417a88ed05ee0ba49e193250c7618fca1c8a9d084a41a400b87a326a92a7602082ef26a20bd447682f7264a18fc06c94390716153c7ca941903b21e8c2cd8e9511be548c9e58a9d04e24ea2a1cc04105de4d4417a88ed05ee4c9431f863b26320364a1c8403084a321c8f280170f5a42543f7543980820bbc9a882f511da0bdc992863f0c7603648e48f952832391c138807b076e13e42f08a9c9c8f1d1400b8e4726aa1e7423b54198c760ba49e182f711da) (ReplayFast.packedGroup 6 0x2704a838960a0bb34f40d489ad136215342d98662952318f409d880b15fe4b24aa0813b0c7a2bfc40590a12552538c984877728d24174a0386f1080a25bc5488a06a6bb273c4dd840526b942868509417808e4a9a850d4e325924284a7287131616276a9fbca9913b92c2e4c389c9065302ec4da413b865204ec83d8b0a82770ca45a2813b129a355c9fb8805100641bc25c86250c7a1c44861895924320f2635683c8a7ef04ec17a8d57129a0ca45a2840327ee200439a82e907a2004c86180170c3e3ccc5f9801ea7ef189431e864107a20c2486192192a0e2562585c13b15fe2c2c402880100561cdc3d2844103224dae2f785e90c2215c48344b0b9eea0ca45a2813b15fe19043218b0b10061cdc8a28c8721960c1469e90c296172bfc1948b450c8606e47ba8b0b07f6011c09d87ff08820aec15a8e310dce1bb4a1e8fd30bca02a40bc535d939e4e244f0535193b6258c4eb89d32a0e26aa931c9cf13c236769b589ba96170ca4413c3831b5d0ca609d88270632344c194894d086e41bc1e843298276209c1738d131e062bfc7ba8329100a41bc3219145190e0c1458d90c327e22322194c2e71a262c2c01583290f4d2c2e21f84030c82451418294f31e65209e09d8aff1b3a25346ab926326a21aa4585880320de209c3888b1b05a641444ac4b0ba4c604ec6ce8d57129a2bfc9ae88010e6a2a9c02a830916161e243a4535d8c7a19049548054a4c70ba46cec13b15fe4d7457f926326a200ac9fb813b0ffe36729a8c7a50f4e17441c74d9d9b3a17443d281d92b3215e26cecf75215a4fac1c787a703b2564c3778d9d079e4d4443890230ece36f2931caff27ee04ec931935ca7ef18f4af1535d900a200c83786430e6e0c14184830396360c0c8a2526395fe4dec09d82eb099a2474176911594e6505a6dec9c524c626a209dcdbd0c82201440085391bca04ea5a2c5d11ff104ee6de86412b4e2bfc40085390bde04ec0408083100a2a9c585871108064fdc01596270f4e0ddc8f5962125922d149844dbd9b7a1d04400957d0c86005c009801522294d464b68a0513923f8c4da526392f63f1c4e050d393b6275c4e9897d1f8e26aa6decaff1b7a200cabe8439087a3dd49a193510ba23fe45ad90d3215a48d49f585790be2498a9a8c2b5087a10e4201935115fe3dd4964946329c64d74850538f92da56244f553519eea2bfc9a8535da9ca1c4c9c7896d1cb63de26decaff0e220b0c402863d1b7a3dd42e890d3018a3c0c5ad87a51ff24d72663ccc7076d4d7635484cd03b215e42ef8f1700f60bd40e490ad0d025884aa493ea9b7b01fc38882c318620adc15e935d100a18f473384cd1b7a0bc4173833b00f60ddc9dfc4a31e7e1e8c92e4dbd9eea201431e8aff277e518c17a807b0d8e128c14c8dbca8c7011ca1ec6c7254e30ec17c53bfa1420ba417a807b1e2e128c2f285df0afe42f41db50a1a3d64b24a7190a129ca1bc49c786672879417631e94e325922bfc82e535d900a18f457f82f71eea4d4617680a9015e45242f8934325924c24931c77729914526a52857ea1a71e940ec857ca143538c9648cafa3d653943788caf130e30ac4ed4cafa55247ac8a44aff901e434c57f90cf1b16005c009810b002a32bc01f90989b1719045944caf901e2bfc86790cd195e434c8be8017002600548618b1b007e4d7458590cb24321e34073834d1b16200c20183209b17004c00a8017190e225437887111c761aa436d895899b728644f58cb38de21b6a657c80f195e362a57fd0d3101e2bfc00c82f51966005432088010a723992659c80f21a62bfc65982f51eea0724175801922fa10c440182b72142336c3d2867d0cfe305ca4085710491428685080d29967367c00a864119652bfe869880f24c602bc57f93510c823fc4400860d28c54d4640790d324c602bc57f80a905da45f4009843110064d4415b8cdb0f4a3cfc2b8878099b707642bf857d213e336a57fcd9f0026190457f5263a1a6498c320807d09e6402c7325263a1a645f4407935d24c6367c00b8309277e37ac44253bfa19645f486180172156007c073878b277d58fe7e395e7896a1dac6c648b58b5e1abc45a535da1a6203caf3842f06e618f44018e6726b9498e869917d24c60e2469885cb26a2005c88a53518712203c218935105b6201423e816f1d4d498e869917d101e58fc218807b100a200c31e82b7099a498c579964389463cfa931cf1703b2177c2bf857921421e8c931563f9636005c18490cb2b0a2252b1ec42f06e63b82869c80f0c86434ab1bc73321b158d6263946aac572acc79f81ed00ca129ab10c9bf12f6272c8a589ceac37270435d897aa1d752f4247946a9cd71ccc376416b8bde179c0b595c09c3b010441a8e6b0c8610ec4a6900b251a202c17a81510876190c03f82e90bd2387408190ea9cd701043608e6a9d4b007400a84c70e763a92b0bc9d513ca56244b34e6b85ea0bdc41a8e6b0c82010471d946b05d2005c558848b0d42082c79f4e6b85ee583c735558788724382735c2f51cd551e64c68e7313e139ae41a80411c76379cb0590e1002d379e39c84c10d3d20d602086c11bce51e4b0b82ef0332561c17a82e9031a065c31f804105ee39ac27c84ab2c36122c33f867b1e7e3f4c01783891d2e11d436f8834ac3757b4351951b09220e242508dad2392)))) (q (q (ReplayFast.packedGroup 6 0x300e32086432c692fe614c867f235e0c2c0e4857f172f02a417c4b1f80221b0417a90ff05d20bdc71d84a3053219ec79f91af171215fc60b80d29617082c3524a9193c222e64f88bf91319118e00884630d820f0c25185710f0202bc71d81cd292e4d6c35144638022118c36082990cf61e9c8d7880b0afe1c3c28994429117123c34f47af8db6274a3a3c4c70d3d18be39c963888c7004457f82f50d820f0c17482990f4e174417b8f3f235e54f43fc8047248e0ea4321820b249d0ca68d784a32af1096e00882f104b60de41bb836d0d820bcc9df8e3a84b700441788329008e1b0417382f31c761e9c2518f3f04b618ba221c43d239d0ca600885d1078500f601e8e6483470834905403d85c64eeca594011807a18f400882ef2bc504ee1dd8454807b004409d880b007a287450589f1096a16ac356844303460bc419482f3113a51e425195b106ee096a221c13b10164b2401ec011063204ec17882e706520bcc01e83770f3e47ac9df8f3f18062214445801f092616ac600403d8652011c008844305e60b9c178813b08c600f43a387fd0ff239e471e4747a3d6004417982e705e2118c18c8aff00564c4c3d584930946168460188851802222a01ec01102762bfc363825b0c5e128c03d803d2415118e18c84371aae0bd483787ae88870044173801105e204ec22183290e8e190432187fd08c61e743d0825b172e0bcc79f84a300f51d261a9895a8e8f110c194802b0e8e0a64a9e474795fe04ec221880b2686118c2d084932612550453486f11432281c4f68bb1096a1ab426a462faa7a079c12c82950d05118e98487770c5e48d4231857a8c5f1ddc2bc84638be2504a221c2ef00210ca6008813b0ba20de43d581d90af215f406282ef0056190432187fd0bbe13345cb8f172969096e32086430ffa2e5c104833b05e6399a01cc6410c86005a008c13b1016096c00881a3007218f48f384a9143a288c4dd878b13e20c0e3568c84807304ec405825b002200e40d1cd5705ea22e44948c86807304ec40592c90023096c008863d156a35e401c85cb15fe118c6038a4d05ee17c417a88411d2a128c82380b129d2068c65b89dc83473b241e78e808073355c4948d2c8023096c17a813b15fe00446ab8b1f0e8e1d2445c892904360bdc174895900722a4425a85ab0eee0f3c356854d03461b1c5c4920b0f4237bc92e41a385ea22e46ab892905ee005c3568aff163e0ba454883d1067e00e40838b1b05a60c0c44585d1123a3764098401195fe2c2ca1c8b0b26122bfcaa092a906520cfc2218b8900221bc437e86fb140e27b44b785ab01ce3ce4190862f0c6610340d18a7c80230cfc0084c638eee46f2221cb0b26120ca457f9541067e4aa48f584430de2233c487894b140e27b44c484b503f24304206840f2a4a351c38e8fd11085110ea1882d308862fdc4f64b0b85d2096a54ac40321812a4645c8d571e6624a632087352ac100e60098017007124760db816d235522e60408efc8f5f3bf41e84011879e00444f687af20450046356854d117225bc50385c50d5a42bc36d80e71e721c440088320865326b47ca89b0860707e4631425b84b6578c181825b005617443d5838d15fe29348f5832913b6275c4e984b50b561534aa08def27e50ca6181825b005617443d5838d15fe293485692a923d60ca44e289c9135227044bd84b503f2430420194cd10110ca6181825b005617443d5838d02762bfc4058a4d215a4fac8f5891d27e6124c4948329130d24a6816854d152224444948982952326c42d58a94923b1ddc548430384b6578c09d880b15fe0c0c93148e5a6f641ba181c25b005604ec57f80470606276c4df89d30d5a153448e92a711ca265440487770e221d3437889dd20de1cdcb048dbd060924764e989ab13ae258c4ed95e721a50f0641f83c08607011c12d802b02762bfc48e830311ca2024585914f1b7a17bca2b86dd1bed2c2e12d8aff027600ac023830311ca202448e880b161641bc39b94de9617011c9a19309161614e481f85e6961700ac46d8c310e82356c3d082b725e6094c9af857a91cb23940c8945703ce2c2c63ec7050cf92c2e9ee829891cb4dec220810d11ca0ad43d0825303ce515c8d793608607247412d802b15fe2c2c8568c7d071e1eac65787370e6a0c0c6de936a9bc715c414c4dbd828e053c7e9962f05f132be57f8809080638cc3bb86ef1bc524760238aff254e0bac5858c7d05da32bc83784cd123a545c442891110e532be17682eb26f6133448e911498fb2c2cafb86670e2632bc6de48dba49e30c446d48e5a6f611040868c7c84b704ec4058aff0c7a190432187f904b61744526935120ba26544df8bc90be215e42bd80e5091a03140669235214223929a8c5d110824faa82eca4d0ba24174718857b018a033417c90a19fa6512282eca4d0ba24c243bb8841152346f4afb4a4d8ba243f406783852abe17441c28a4d001a1eaa12dc63d0c4a2bfc9a8813b101618f46ce863d0c4a428409d863d15fe202c31286410c861fe45488e311cf206e43d983bf20ba1bbca2486e70dca096c27885e5273650f6202839aa737190c32090cb2a2e2384a2e83fb01524e6a82ec047255241744b6895f12d2247c45189652c6224442d586ad0a9a12d44ad92a70aca1d3438e929303ae13526cecd9d139d42864e289c91352) (q (ReplayFast.packedGroup 6 0x3c5c98585e5003e3a0a449cdb10531007e985889305d60bb400f48938ede504a2f2c2f5049a18f432084cd04ce177c78b8643003e37cc00943a3a66e224a13dc9db19362872133c63d04ce09ec3c084a3049a07641d180af0bc9224e8648c4d170e267a2f2ce7d003e305cb17427b84ce15fca21864104f6007427e8513181909ee2bf863d002215e42eb80c5019a046c1339443049a4c2c00f827b20d22c7c3648463887a43ea1d1c0110c7a093498580110c7a099c9fd930d0bae0e8c3c084a50946093423182eb154a54040a48afc88c7004431e93fb1fc2189412684630ebe1dcca0144639fc24c24aa083570f290e8e22b857f019a575a133c63d049a099c7b884a322160b5e17a801f912a007c85a889284cf15fc31e80110af2175c06283a3049a0bd4133827b1ac5099e17a857f0c7a00442bc85d7018a049c0668129049a19042668643087201ec133849109da41a440d80670d92200c0f382d71862093a13dc6430c8218f401c830904f64862133c57f0af2175c062826700f50e8e746863d049a004417a83a31ee2128c8859502874715fc2bc85d7019a03147338e8085133ecc3ef427ba9fe2562133c4910bca13b4a1a82672b42019a126c24d04f60a2431e8caf251a29bc2f495950322408cb0542898e5e18f4ac39561152e088a13dc24d0c7a0e8c39c873b04f60a248d7860f08c6428414c91890ae21662231c24d07461ce439d827b0c7a0a243079343002246bc2f887110d52408c34c918b0b3e165c26f85e3247a16842b98d5b03d6581c340833d0dde43643ae87990daa2882144c5e70bd2514c81680af2afe490ca30427b8c7a0bd417b82e924862a742cf84a3051213b400b80f71a8e54f4361827b0c1e25321d1c24d0c7a00446db957d08c639e4308860d0c1e0e8c7ca881b0d86491c1038433243a1a7a73ccdb70c7a179c2f48ff32b2a064411190232979118e31e8011197e183c13d403d8c7a020c262862f245600f213dc63d0bd2179c0089587152605441718a9d1d02005439c8cbe849b09342318caf049a09ec231928d074a1cbc5379595098e408c34f4463849a1cbc13d86410c8638c42318e79098e51ec81180a90afd32be3978801251a00448d7860f2b5a3e5440d8a598866088a126d01f049a32bc13d80111f2a42842f385ef0c2246bc0578d2305320204251935b1f52296488286a2a14352f46aa867b182e41a280fc24d195e09ec008860f27f6179c80f94bd1aa941768f18794a07f3b343ca4a5994b201e2126ccaf04f6004435486c3204640fc2f886110c1a183c9a18f951fc241741d18739049a10cc85082e7266e43649818a210de2289a86cd3030f8e289a850d1af21421bbc340959b03c2356c05782f8a1431c449bb8fe10c1e18348d792812b36211434082950f32169c19e81b108e90e8e0088f9510124bd47e89105049a348c1d186a6a0bb004481f8fe10c1e32bc7ca860d0c22408c36180490d5209ec40d8d8b100220141268711032210fc0ca818b1ab6566c34086ef20ba262c61589dea0bb1e642d3833d019e04ba81fd023195e09ec00885e70bd202bcaca957f0afe15e4404869b205a01e42eb8b1f02524932816c01d039243bca1450238ce6003280fc5e908ae55fc0a395d69fe7179c041807f1aaa55fa7e8c081032210fc76185ef003a123c80f4f958e76438479cc8010862206a657ccaf08c53bf639d90d888c719043218ea508c6128c6014e3393a626b46b5897e995f004431286a9195e17c43078e329d934a04a604e339c663f8496f8e8398ee27c2719c9ef18a62822657c6a900223f847198caf0022358c32086430ff23dd496f8c869c671cec32086431d4a09ec0088e83098e38cca3d4e8389462c7c2bf8ec7091e510a719c0a9015e452258fc01b0946115c17c427b963e09ea657c6410c86088a1d4ca65002d09ee65780111c66561c17a86c305ee0ea42f891af0c1a183c65f873904f6253617482f50022128c00b894d0876054440d8095286a0a3c34043a985d20bdcac38011072e179c2f4857f0af20ea4550815102960ec4069801709fa088c4028129024a3a04032881b005211d2740c2f51b4538ce65780110c82190c75286c305ee38cc6b1803912b2088c58d8da3112a15343888c870de2476a719c2e905ee00441778caf0d863f8432186411d4a3a343548439239e01ec71984a30afe15e42eb8129019a0494733881b1d06019c0f684ed22ce1a041d586ef1d0211d44f782c717ed3a0e1ed82d908e93a0617495d29ccf2bf43f08ff319b938e65fb89968043008426d4e33a35e183430785e104ce50d440d4caf995e36f625182f52bf132be6578d4785ea19ec14c91a3265657e2669c1b119a532be17a846297f328dc3ca44638c86190400882990cfe300ca35959b03da00e4558926a84b74d744f040118022096c31e8ab523ce1314261846315fe4a3422286c12c152bfe8c484fd1d86018c6cd4463802218f48f384c3098a172c17a8bf9198a3a5212dc01115fe096c231872f17f2351c3208caf26b63c526a3c72f251a18bc1d284c721321a7c98282bf26a532be2318bf900221cbc32086431c623a94111857f288602a4ab44bf980222c7e39782f51aae0bdc4948e3900723a0a231c25b00222bfc23186c1163e2fe42518c030c5e3b0c9ad9635015e1a8c03f90f52209) (ReplayFast.packedGroup 6 0x33ce21c801f05ea3a34679800d238e51646f948c593ea279446289f899e70bdc21c88030faa01ec57e86a90872004431e8a31029617b41db848f05721a9c9858cafa8024c0a64ec07f0106582c9464c07923a04c25c9c5c90bdd2e1e21d880896a74cdc9814b1f810213dc7324ac39e722022494ca43146e268a48ccb15133d224ea36907f12b921de4d189cd10e2289a30fc0a91b45172629a848f1d8515768a785c8893b561450d42af946e1e62126cecb0f2904966c387e0803f206c401401180220abc24e89cd049a0494015801f0aba187c30891af0c1e3f4c0948299144e19f425181d103d6079c44c89a313160bcc55e83411371187e89585e70bd213c40a3814f00ce3f4c09488988b930644404455d803e157453787352b5a46ba2aec01f00220abc4f7854d049a286c3568f310aba28247f084b50b9218448d78fd328b91726092849d00220abc4f78def2afd1276157801f0022355c49484579e263cc2157c125003e0934157876f08ae12742e495d50aba187c0408693235e15c42f2c1eb1eed172624e824d024a0abc3b784570056007c0088fe1177621dc50e86ab19e51276157876f08ae004424e933688af049400f82031aae24a42f28f7e855f049412685c9055e115caea85a1189a224a30fc01f024a093430f8a6f2b762c02449c01f024a093401595d5112602043498de3235d224e00f8125049a57541848a6f0e6a15c4acc48778926566c33f4693a25617a4264818f15bd19a615385e8893b0934092802b003e183c2f485e7093a13c40a395d100ce29c409442af803e17241268011055e1aac33487351e2634b400b91d329850abe00f824d0cd21cd41574669803e049410185e5002232fa2f2c60f0e1254722e4c4570abb0934092801f1aae00ac39b807f002255f46db8431093a206a22bc0111fc2313422b449d8c1e573425295c529b1115e00885c8824b00442f289ef049a286c31e8a091fc2189413d80110bca27bc2a6824d14361ab400f8d631aae273431e8a09096a049438e8a27129e234c7f092ed0c4a158426a849d0926268c8538456893b1ecc2ae854d1792181c30286ad096a13541e3883710ee12722aec6690ab9179600f81250e3a004431e8fe10c4a09342f286928e3b20347794693802218f47f08c4d002218f42e4cfe1049a11044f5427b8ebe3122092c0110c7a3f841268641099a4bb400f812513de358c50d8a091aae1cdc25a86ad0a9a273426d84d5092609ec40d8d1328fa08742e48e3108ad17264dc89df080a289c4a788d313464cdc5e48a430c0a181c1e38823105e0c84073804484f7183c7d894a71232510c2eb84f1018a033403d8a7128b5049612680110c7a3f8409286250bca18f4008824d003e19043218fe1024a206c13d455f8ede313213dc1db171a27c44e989591936344c4d641db861209ec68989b4824b3dd430780110c7a007c09281db08ae408c5dd44418d6e4c0a133c1731299076e00f8011049a18f432086430ff2099c27c8fe103b61c04a248da305e628dc22084ad8d621e62220c9ad132e0e8e3558ac284cf1c0437241db93b628145c9899e824b183c3218d571a360bd401c8da2815712d40738d8d095a369c3b5855f0e3a1a4c7ef840f1535007e1268011024a27bc5108a1b003e3614513401f824a007c12680110c1e17a42f388df2616301c2cf85cd06d6063c05581db2b9a0bc49ba41db8c1e179c2f491f505d2514c2848fb0824b007c1268125235e099c0ed95d50056378a0edc2e904ce049430785f1003e0934008933703b657542e6941305c50b5e16e8e2283b70b5c00881250c1e4cdc13391af003e093421483db1b6e0bdc6bc83a30b4239142cb8599298e14f4245861f05b215f408c81da87470bd454e84a311250b5e00881250c1e4cdc13385f1003e093416b95d526861734a6482e3943a27c44d285c912e50b5e092860f04ce007c1268011103632fc6bc8805086e329c55394270a72167c2e68c9c84cf0494307824d170e0b5c092860f04ce4d0c126801f005646bc2f892a50f8e1bbc5ec42d7802204943079337049a099c2f88b5314a24a92133c2e900220934092860f05de0e8a0f0c049025d04a60f0867c824b0494126801f0bce237c2f48129180e167c2e6818f1a5a0dac17193e48253049400f85e90bce09340088129163e0b5c133923528a6143cad5857b2522175c1d1940f06fa0124a50812e87473f841d14129824a007c2f380110252206c657826728a652049ee95ab0881099e126801f195e00ac0088266995f0934092801f0bce17a416bca9302a20b8c16b4b878ede4b22094c011024a007c2f3824d025200ac13394531aaa1234040880927ca1102550ca4b2605253657e80670fc20a5c33e4129803e04942f485e7152605441718e80824b093400f85e711be17a4041807f1aaa0494603859f0b9a0dac177957e824b007c2f380831aaa01fcabf801f0bce020c6aa801108ae253421885e9049a052c2bf857920d214243648129024a0b6c5508474963f2034ad3494d8022253440d801f0bce020c6aa807f2afe10e4402494d8106025c00f85e71aaa01fc2f4824d00223ec4abf8167014e399c57e807b0d0219ec0ef86c8912b033c18b45e58ebe1dbca1f42678afe15e4a2185d7019a41a200fc0110c7a093432084cd0c4a099c2f8860f0bbe))) (q (ReplayFast.packedGroup 6 0x28845fe89ee844f178452586410b02004462041f7844e07da320c01113fa16042f08a310c8237c44ea46418bc200444fe85811462113451e863d85ce506a2f0c58100fe020c01c90e12b0e1cec15f805d01d7006c07586a68a470d2ca7d42218dce465c3e9951281d7123c73240398022190432180eb0072004c00a803f04420fae02083bd8d8251aa16cc2e71e650a7e3cd8838844303ac6b180390c8619040098015002220e431e92190b4642a45564213869624d20afc0150026004441c83671e6605561a2893481d718f4008815501d6084ca6a815e8427004402087370425057e110815501d60044020815f2116202c4078d570c7a0a7c3ba9205053e0044312863d02aa355c39b80eb0082057c845880f1016088416c900313561e346f98f1485b32714a228c5313810a7e110815501d60044020815f2116202c31e8625141626ec3c68df30022010432186412c1e51aa110c15501d6004402087370442084e1098cfc84430044075804102aa057c845880f13aa076c4c08d571386202c4ff83bf1ad626ba0edc6c52c6d057e00880410e6e190431e85e081d7055407582211aae18f4008815f064e28c40ed8601155a0b9c5228bc91249076e0aa80110c7a076c778815f1aae0c9c1de822081d708840aa8d570c7a00440af8327195e08840aa8d570c7a00440af832703b63bc4990843114621cdc312855325da113414f83bd0c022ab43ca91870d520cf41a28351148a0bac70a83eb1d2230d45e9865b0cbe03ac291819d17aa11d40ae82d900cd24963cd89c8877b1e6c50e422182aa355c31e801102be0c9c0ed8ef1264228c46d2415f802205540ed8ef12642113431e8a311aae08844fe8a270c02057c173939e82bf00444fe86010c7a28242a98913053e189494b89b91f0a2a3432d865f01d615140af8bd48443076c00881551de218f4312822129a24a62110c22100e60554008863d14621cdc31283bd1be63b1a1dec22102aa076c0088ef1264218f451887370c86190455687950d5251acb1b96011d961bb427c928a844305540ed80111de24c8411041db802218f40aa8d570c8619041de8327124a28c440d8d1303b628f43558aac947b28f4998492582aa355c31e8011077a0c9c49287710e6e190c3208c450d521c045dd94d9289251749108a4503a22a1c03d856305e60ee451b8300988b24940aa8d570c7a00441de8327188328c45564bd78e023fa4a6c492582aa355c31e8011077a0c9c9768a3113f228f4008863d26620b9c6a543bd82aa18f439b8641077a206c84585e1857e0aec84c8f350dd90ef60aa8737077a1aa4b0087010dcd0ef60088c410c7a05544ef8a310e6e19041de8d1304261a9c49285e0877b00444fe87370c4a26e485f83bd24d6262a1decd57139a101439b829f145a0ef44d1892522350ef6202891311a60b4c5168d6b068e2f5c4d183bd2a9a214467c4c4182aa004431e8a310e6e31043b8879526061aa4b1b96010d4240fca9586ed0426083c27c95169883004431e8a3102aa31046228d5b28013116008815504430884620c6a90d7258dc4c045e18e023e1c2634155802205542f08041101e433a2f0c1550c7a00446228c41064e178495c4c41802218f462089f5188a32ba73ec47708fa4724422829b02de0ffa2f0c80d08620f7c2f087de9be300444fc93fb26423132620cc45002218f451886251882369e3b88c4d19de27aa620c9f913ca12d46204c45802218f40aa90d1264231146f88a06988b00440aa90d1257239f46d38c449cfb05548688011264218f451889fd088311044f24e79938658b44ff4b05a5b2275a0aacb0502a9399e4ad8a8d12f135e64c0880b1831351e3c6876c980710145164b058022010439d8e1d0c86190431e86c11e2a582c601935b239e43ac33d82991016305c992824882ab18f400881551af22c1431e8d790022351c711ca050f3627d26f8d4d1196e282a6a3c63d1af205540088a311a8e28f43b886ab13b60b9c42489b49a8f311431e8155002228c46a34c4198821d7c6264d7982aa35e400889fd0c7a28242a98a310c8618942e989ef0a9a0b9c4dc8a8d12e238c40248df11c4538c63618efc9c470bb40838131061a44026bccda71af137ce2548e909b4f1aa435b86b91dfa25fa6bcc155002218f451893031ab700443b88d4793aa0b9c4d78cf386961e62657c79b140930264dc8443880a4302110c63d04410556008863d146233cc0aa8caf064d055667980110c7a28c432186410e7605542f88c091036200c22182bf2c16491c3548ec8981317c4320863d0c863a9431280110c26351c604938c9a8f1cec77e86a11e7e084ca454c098022500431e8a311b610556320863d0c861cec679801114623024990881b1006110c20182bf253e491c35086a70d52131c247801b0bda510c083815502ca50bc94d4c098c8218f4321873b1a8e30243fe82bf1e3e1a9c1d584c7091e17b26a3c73b0c8218f43218ea51dfa1a7c9ad8f3e9813190431e86431d4a1cec67990230d86575c031806104f20b94162821305f2006c0578c0899e718f4008843919e61fe439d8d5b0bc2351a6adca31253e4c2caa092a506ae4da26a3d0bb0fbd33ce21c80110c7a28c4401881b0bc233cc9858caf949632ba2f0ca870bc22a7a68dd40117f133ce320863d19e63bf434f935b2831) (q (ReplayFast.packedGroup 6 0x88a1d3c15f0462004451883a70e5e4fec60a8d1a874f08c40af80eb0e02306c8119590873b1c04ac99023183508c60af80eb00720044118829f08ae1cd427b8a6d0bde040c0a58a8b00cd0a7e2208f3108760e72118c15f01d600e414f8319086e41bc11883d0853f0e9c0af8039053e12e639a8cbe853f0a7c21d842900220e9c0758a31190e432c64d8ebe85772a2c311429f8072057c118801101d60aec25c906f053d110639a844110010e9e01c815f074e43143fd839d873a54221d3c03902be202438083a70dce36d42b1444189ee29b430587d304da1ba215dd28d0e5e10ec400822309ee2abcad688fc82bf0aec0af801125710aee220815f00224c8451882ba90731e549818a45230d11060af8a4905de20e42208011264218041739412949300440af9321088220e45248ac3057e4a2401c8011069e44244c486c319c63e748508c170a364072561c6012825292641c84410022057c9908a3105d24aac4db8bcb134120e60af879b088114ae41b8833104a14ac0748f6a8f3733bc4f844418022057c51880112642110231ec01113fe27ec01c86f101d620e421988090e2232dc2f8863d214212aa31ec6c3130211bc8ed42139442289c990910882bf4fec0af4183901a22920afc63d0022084c0af81828c7b057c0088a3114921e6c008863d042529265248011155a27e251ec28b04ed084e0af8213261523563a08b871e61084e0af80111462388c51e8aad0d56084c4ed422185a21bd43a741b782962bf20afc0eb007206dc4068ccf100a2ca421992192b02432c00b815e836f08840db8039002203ac58289fd1412277c4e68c1d13462b0c4c588d51a9a2ff47988739233228b25fec9a313162d5c17989df087e20243888c3517f935362038a2c97fb0eec0bd82d31226234c22e890d033a25c407a82f1033622640a3919504fa21443aa4b05844206dc01c801117fa275460e8ac31609352e38c8f10958744942e98ac315612ff61108c1d17fa0d8c1ab8ecd0bd6257260ec2e704412ff60088a3128021e522f5d125041a174c5f18ab08ba708349234221802200e407581b70c5e08842f589df1372174c521834713462ff44c545d38bd606dc4e689df1372004401c80eb0c5e088460e8bfd0ba632be4c582d3195e15344f74caf8eaa30d635d89ee96eb10145ba45d3880a00440758221252e1c445ba85d2983b27344ef840513462b0c516898a8bd7004401c80eb036e18bc11085eb146e2ff452045eb8bd61dc400882be8a5720fc40e80e90a552ff6361905f1f3a2ff42f44ac38d86417c2f4814715fa04944a645eb836e00e43178011146203ac41c89d5135e0d2c56194010f321aa435c898119c6417c7ce8d550bd62ff60a38afc958700444ea89af06960afa320c6c31bc2338a2e9c0eb007220249238fd0857f28c43ca4227939610144db41b785de00e40758011044e100c21d90c50ff6088c32082e9072206dc56182be836f01242e99101036e18540b68a93020e47f2561ca31280240fa3dec6b70d7225fa321c1a912c9190636194748bc3081ca4b42bf9412277c4dc89a3193225c2113c03910121ce440280eb00220bd411081512b3e17a42f78c35091a1f4c3eb868105160eda110cf31107233bc4ac40eb80720044110804101d61b0464e40eb844200e41138011008201fc39d8e1d21c20afc075880101062bfc2cc879d2c15089e008822100821cec01c90e1057e01fc70e80eb044d0af6a2287c6844f020c39d90e1057e0172110c039002208844fe82272642289c15e843110121cdc8848a20857b08844ef8011044e4c844fe8a270c0200e490984391839089e01c822708621902113c221057a00e41138a09002201fc2f082f31cca52d42478adf0b2e03e42ec45e1844e088450485e10e6e36dc38093228bc3088415e8039044e28242f08a1b0056273451087bd0106190c57f91d28c8701fc041801b1cca137c6aa867b0dde34da2f0c07f01060044870873b057e1a9c075924715fe3b0c9458391009216648fd85d8857b0bbc01c9587044226e421c8809056e0af450d8d571442020c662958513160bd444c8c3507ce1c3491642218072178439b8221158517860088221264200e47ca8cf9057736946268bd2844300e43218bfd044200ac2f0422180722ff439b86430022438464e880105760e94354822100f60bac98a4bfd8072190c5fe8d4b19f232bca0f880d1a9a1dc4626879505ce55926a6c01113f2313417394009a9700e43218bfd19f232bca0f880d1a961dc48c38c4d0f2a0d2c4ed4d4b802228f267cc011258932be5fe864300fe020c01c801121c21cec868843d057e03ac57f8ec315be166497985d9248e4a2ca50942e98af2754622c9af13ca0d2c5a44bfd844e00e40088a3113ea32bc00889f50ee24384868843d13ae21244d8464385de190c01c843900222ff4402881b26421e6c4d783d9188323344c04bfd8072190c00893212b0e355c7554a45868a2912321c2ef17fa004401c82e92802190c51b8416986b2a1c9954bfd802200e417495870c8627e44cc905b13a92f4e50e9109143118ce3198d4c947f0d2c51f46438872190640688048bc301fc04187370e023854a2e92212272315a113c0110b0228c42f08641044e369c1934213842626d2113c5e1044e286c32189258d5a27ba321cd570b02) (ReplayFast.packedGroup 6 0x2af44cc439da712273a126c011007a010414f872f1e2a387401c928d074a0934263429f807200f4008804101e6387436090a10bce17bc14f95fe860f27fc4e189af0176260215dc01100821b046f39497049a2acc17995de853f004401e804101e61b0485080390bce17bc0819325028e3604033424d802238740208d8b101e18ba109c6c51831064624784c682bf101419f831c829f1f1c4ff40f3802200f402080391016201407981910d823c7cab585e9005e2dc207dc78d135903ce0798011007a010401c880b16520ef2079c011007a010401c8a750e5e202c4028ab103222e4a02ed623138500f607580390022017407989fd02be273401e8a270f6618040a7829f1e62084c8c580fb09f22264175824c853f004439a82ba842703cc0af80eb1e62084c0a7803d00ba00e4349424d934608c61e28c948427053c079801113fa00f4513860102be2734990805d00724a342629581297d053e079801113fa084c01ec03d02be03ac01c814f0c79060e7d58970829f4a34397839c807b03cc0af805d0072053c59d8801101a291401e846514422cec400880d007a286c389802b13be004429a84bf13de179c356888920a6262a0a7c0f300ba03ac01c8f31088236dc3a0814f01fe2b7c17882f31095053e079803900ba03ac79884411b6e1d040af8011046211046db80110d32130c7618ab32516053c183415f85de03cc07580390306057c25c845682bf060c0798039197e057c39c925282bf00e465f80eb02bd060e079805d01d600e414f818314420bd4234824d1436199c389846109d613cc17b94b288c30bd41268a1b08c2165c56f89b90bde37940a9836b1b6e047c090918d13de408c35693af200e262a234c05d05ea00e407580f3053e00447988cc511aa490c118c5c915bd03ce02e80390462290c5248b3b2b5603ca232cadf01f21c22079c039046201745248b3b1486004407982bb960229bc58f8149057503ce01c805d0462292459d8801148a20e40158469231613cc27585970b422b7c6db846708ca1c2408f80f329660bac52c81df04b129668f592809073017401c84690b2e16845248231167603ac942869f05d64a3cae944699492290c01c805d04622cec4008a451b6e119c234846500224c8404080eb0a6a131496295ef0e1239942f385ef231200642f892f30436296c097804915c220e2524c2ef148608c401c84b90022290c990823100ba00e452c85970b4229242148db71f1a14e42f382e90be220e452dc9ff197227ea524c039148608c490980391bca0bd42798a4894b3290c11880390a7a32fa524c2f700f9290e118805d0072290c1778b3b1002292427b8f54949300e402e823114860bbc178808101d629245d0923109d613cca594a4980ba08c452184bf27c900f604084c5007a13ac5d04a43a7f608c402e80391486291659d937b1b6d290e02e8039046211842cb85a127f600441748d1a91fb276c4f59053130d118629e85351bca36da126c4c50e724a12118c05d007203ac1938231049a3c4c23086938d261c22472d4dd14391a4e789801101ee2b7c34995b309911e6e2e3912312cd1c2600885d92ba91186118803901d60174193824d1e260044990928d04460e9421992c514e62fe2126c03900ba08c412684610c7b00ac00893388c174b149814461807203ac02e8231049a0c9c008928d04460e9421981950b3216845398d1a846300e4075805d064e11046db8741007201740758327088208c46db921308c248f491282e7211e2dea230c05d00720044075832708c22bbc2e4ca7f0b2d118601c805d01d60c9c220823100224c84909863d09864a2c94f8461136e2c1c5114461a53a1e6a220c19503222e4c56f423181d601746db8741046248f456f83a785e20bcc921423181d601746db80390e822014406823119f20c9c1d3877108822bfc7618adf029e490c1758bf888830e9c3b880eb00ba36dc01c8741100a203467c832709862bbc07b905c874f00e4402880d19f2004462b4327802655ea126c60b0e1209b417b8a7905ea2a72118c05d01d600e4662824d1b6e08c40afc74100ba00e40758cc5049a36dc008921302be054476185e9003a040c9c9424d88764cb400b8a9c8463017407580391b6e1d040af81510bde172457780ff007203ac02e8db70e82057c0a885ef0b92165c2d08aef01ee00441749401030641720afcd2d15622b7a02ec0eb007200440af8231049a27f419389cd251a1cbc02e8dc30dde0e74990961d144d01760af823100720044126832701d623f4111928d1e620e9439789cd14e6268c4dc89df252e290c6ba81ef00b909360af8039074e110439a906f10020934217881a849b00e40af8231074e1104472873501d62004837846708ca118401584f700224c8451895ad0dda21a4490911d04a20bac12644618072057c11883a70882239427b873500224c8451880eb251a370c6c595ad0dda47bc23088691242019c92394ed0f29110600883a702be03ac01c8441044628c49908aa088830044518815f074e4c84220803901d62a8447ed28d0e5e2962220c15f00220e9c9908231146200e4220959d24260e9447e8a5b135523f63ca8a3706960baca8b444182be0e9c01c872f24010f460e58214874f057c1d387011c250e9e0af80390462004407583a7267e088e946872f087e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3da409a81391022405284ecf1522f61a8a847c9f30b8a15343548f73131d41fe2e28fb29ff700bc0bb86810a3212347fd8066a0e7128c2bf802f0d0141be4a1801112ad40b63d8902ca07f18c4313902d937a00444d9501f9ace15f480ec4a50c41403617682eb05d23a54251863d1f8937ce2e590e30af6355c6f991850c7e165a7f9c9ad0d5a257c2e2854d12f23ecc7b985f10be6124c87189ae9fd326d44de93191fa31c6c6644fb38a9a40327cac6392ab53e162ad90e69eff501c3e34f698ba22abc526927121fa14643104f559e2a130c3608bf5038a08d4b154f4780c2188279cc69f1e6b1c447a94f1f945618ac50a4f13abb22772788d0f90dc93aae75589729dfb1e142c64ef1951a26aa755c9e11d5626ea764cbc113c626f450689751cb63f7a3a3c88b297a1d1a763cea914553afe50585f714053aae51592d322c62d62752d2d315192f7602181a917b93a364b98e819376285468d8a0a9b5318e47484c83990600445c3cda9170e27d25e0cbc1291e513a73fce51140539de4d9841113b136a65c38da89cab39ec3f6432588220c92711c7870fdd384e28c80669be7355c59f8081230937c68ab94e09bcf18ac4d94de5820237860cb85969b6f358c6dac5cb0f560e2440b8f4c910754c48398787135626a438a88829ac71b1c9658d5b1016172c3d583771bc2011c57188111b6a12942518db71ace379455a859b0a76358c0f381df00ce031c74a4d638946536433e8f7115fa1c346b180c70c9e3a5461d807f05c13796a3b918503be1784103807f29b21d0c9234de18b961b1c3d583772596356c6da8d571b6e359c6e3cd4d230936de6c487d31bed36d63638d5b21c636243e986529b4b3b149cb8b999732513c3f74d8b9322257c4d58fb71351360600694a69af71ed43db8a109ac703843078f689aaf172c6ab4d5b8d8e3d326abcf47156935360408197167e479a052c57d24ba029400d8d47956a420c2cd4d1b81ce1e342d78cca99f7374450b40ab8f1616cc0554cf99aa6285a662c7770f8d32e60e28f2a961b2c345144c9b85ee3a02646c4af0966298a640d0df13f930ae6fc8a150be627fa3fec7fd24b1307601791dc98371b143d34c15938a26a44c98df512c12ff6a5e84fc97f3065c3254ba18a3218725c9c4332c152a9e5979125085a2a9a325c64b00221942078c01101e12e1e2aa855314052de610582db04ad2cee3d89116963f00443258806961329a44f14b0793e642bc50f4b059402285c2f98e7b2be52c064f980d10ac247cc2518da10afe39342f885cb174639ec6294adf97120124557c0d1070a17448d6813894ff1dac7e340d9943e124c06c867f0d021aa43778701274a30aa06cc493143e036433d86ef0e024e9483040d983a2113406c8a1f0d5219d44f9854d05a62b7c5008a7f155e2b8432d86650c4a06a44ba85cf184626f457fc34719012b865068e7b11e12b7e4f9844d03d6036450b8a1f1b12438c6a98a0c81b32c2406c4ac38dde2fda532c0d90d8219fc90681e305da0b9c8f9951b091e2994558c5e709565852557ca010be217cc50b91b90fc2206406c86c1061e19f254ec555142d2a2e1f788110fb929fe4f985b7140129be5379035008129be1c48a6f106a278c1c189a714020e344ba95b513a129be1c1838d14db285c4d389751f06280252dcea1142d02ae35680aa83b328045068ba321c61eac1e181d894b326f44e88581080a441a524c9bd13c625d41748fe313a129163809339148a14f434c874511be51ba522c6e50dce123c46f93a10d861a04945890894870f3c62848d5879e11343bb82fb2366533c00889c69133271c438899c911326a4438899090970734a4b86a10e661b74255801490931fe43fd819a9073486418488751aa62562384c0110dda073c74f911d010601fc8e8403b8b2e166c3228647015a00ec69687371c951a4e39a872f099118f67e9868103d6078c8a8851100cd18be30785c98c56271a275d5af244112e600880f12046438c020446186a233ea22bc62500224e04646862500224e0422b84b900221184275877114024e043128dc689d7182c27583ef0d6e1aac35487bd13d6338c174922f1ee2417ca2144eb8c161adc962863c89731894008938108ae11840089381097213ac3b986250b923bfa275c62500224e04275862f0d56318450c462f8c1e324c981939d1476171c4b292772a5d13ae31285c909d61aa435b862f0c7b54bc3ca462f8b42529c6de930c89d700449c084eb1cfd172658484a305da0bac1b344eb80224e04630909d134112e600884b90d6e27ca25cc0110972269c3b9936e8973004458484a323e511966328a0088c31894008938108c228ac95d953088c31894008938109d6118400884b90c4a4e04232877117be2802232c62508c913ae0088819218912e600891b688d324b44e6446597be00444de89e326362122230cbdf1451115e5158c61144511061a48970874b1cdcae4439d8d6e2de215dc6c31f390a7e21b8804849b1bec72a4223a82a27fa079c73b100103ae0d89582807b199c6a3403992aa258a008c011007203ac01e80411c3a03cc14f928d0e5e100c1d28801101e1b0478a8e150576088c73b824d17ea4a2c2cc84a703a2173c33d86ef073a27844df89ab132a589455e439da7860e74220912f1af6264a220c9c32582) (ReplayFast.packedGroup 6 0x285c4d39001253f3e0c4ba529da0fe278a94cce1d252a17c43159298a53716847fc84caa53327a44ec854d1b5e0e3400b896aa52b387430d9289902237aa5dfd1c910222efa918c0c700f10f0631b83c0952744ac54980789be30f3c82c4a779be22872304ca01246227da05ec4a30cfd02d63ba85550b7e24f42b38609017a02d453b5281a41601fc46d52638026083c1378733058943262cd90c90b2d37966f2859aa4bb19f433d81eb094a019a6f0c2ed1bc149664ba871512dd1e6e3cd9420a3a752a4a354de19bc2474a929c72f22464262893c0830e62449a8dbc51321f246da927c703240a0bac91586c515e6203c71d807d06f6503c91fc0b118561b143d585a119c6124c2ea85810ad216844fb89ff174648c62378d10a4571b14579880f03b601f441a82ed00f23fd427c84ab0a3a4844a0752258c5627ca90cce490f9148161f68fd2a403109c00951fd940233bc4f943ed87da032c9174e3b87de38ec91751fba48647be34f918d2a6d38ee71d80cb15f9357e92186a71abe04328f2c175245d38ee1768e3aa3b71a84a4b87429c770fbc9178e3b00fa484459c51d385d64dca71dc6c31c7547462f989b29c77203471d870105d60b9c1769177248654dc04094a91a1d46f676287ec9abf06646af4e3b8e0238ea7fac01321d63fd271dc80d1c7601f467182e905ce0bb48de935b2a6d46f69a28081297a52a47328e7b237a2f7c4ba89bd141a28041a88934a2ef0bac17693ac9c771b1403dc81115e501e603c807a80fb1b0c17682eb22ee38ea03dc07d00f6004a8deca29142626e44e68a090c7224b28dbc6dd0d3d46b60a385ec9fc727244ed89b51fc625b28ccc80f15ad40ce5058a031d7e40cc4cd51958bee40ca8c5d443252a17b28c4c76f2739461e0e28214a2f71ee43df914993c600444ec512392421bb2880c01122021b9c372911d00ca43e2880c0110e061c1487c911d0dd90b66323864505b13d6683d87e50d8e083489285d3292e1c4417782f305e23d648809243091e275c3c291231c362762891cab10fa6205a88bd1af2af144067ac82f1137e1b1c33e867b03ce122c251848d22a2449402089dd13b6276439287830c5655b287fcbc115e14356251925ca19700cc01a832311dd430e3628002a1531b1c83e509588521f62712c30515e5136635d8c371c4a136202cc67d0cf608d42b8851900b141de3808f958fb619ec799c51916e13cc64c48377136d3a9e21f80129d2b4dec401853f100906e60ad81b902f131e61bf8ae8985341245064bb58a3615e25a7c96d182227aa58dc5790af6146c39e49598c1e20d23fac54d1d411fce3fa87610fe523a62f98c90917b279c4b289e5117a26b2182c80b06fe2a2c1f79171060a0fbc545837f113b2bf41b3c67524e50c161828479100a05c47534305886610c484f847f052a0b7a01fc80f1b3e340c86a83ea802f06a463c40158c560ab2009c3eb1e623a54474803f16360fac7988e95002e0054009889d060a0d9c91f8f32913b00fc58d83eb1e620d8401f8b1b07d63cc474a8b7712b10c263808b4e807f042c00a8017002600fc91c830905b30b641f58f311d2a12b44ac42d9913a0c141f58f31002e0054009834b05b1238614a82e086d31c1ca62432787d63cc444e83051d2a005400b8013007e042c193871106d20d2c3cc86a90d4a44041844327913a0c9c7ca4369913a1f9400b8015002623841b48c2926210da61f58f311d2a0cf41b48bb50f293e561f58f31060a1f940398017289a1fd42088c28864f18943188327243122761f58f31113a3a548544d2d8aaa255244ec3eb1e62005c00a80130ede1dcc44e83671e65321e1f58f311d2a43fa474d0ff190d22163c486948f471edc7ca43eb92b20fac90c8d2d06121ab43d191e50c6221d638d8a670ece556a3d1cd2d06120fac90c80111aa621d21f5c0150026005c01f83bd0f460054009801707d61b1c44243eba246005400b8013215623a402088750be6173c86189591d2a3ecc18283eb113a0d9c88b43eba246173c8618959002a005c00990ab11d2010443a85f31922005c8918015002642ac1848e9512b215341f590cb0f16010443a8d1123ca173c861834d03f21e8c3ce907708060c7a3d1c7a307d6432c89185cf2186256400a8017002642ac4748e951a5a0c24020878b10ea17cc7d9830520f2321c3d8907d23ca425467247a3a2460054009801712b215342e790c3215623a474a87a3060a06a4696804110ea44e62f986649a5b004c00a8017007e0ef23d1d1230f46004c00a801721560e241bf962a974b0dcc439c42f06750fae696810b05ce3ccc89185cf2186005400b8013215600fc5d2833b05de100c19388731f560c1421783eb0c9d2e9689185cf2186005400b8013215623a41738f33017e256474a837306ee0c1458d81a91749448e00a9364a23705cc3ef51179f063cca88ac6271519442e3889006a20f189c4784fd58eee0cfc7ea4e9592b2168400b801500263a542d59218a2031ac44ac50ff8ede42a69818017002a004c85442d986ae0b6447050f580c209b48cb50ef8b864c0a870c8171599437e2be85191acd3aae7558a0aa1b328043008a2aa19316540cb946aa17752a4a3581970b3542d64aa8964883b1bd420e50158c5631526f0c2e705d6153c9218de0955f172c1c28aaf019e)) (q (ReplayFast.packedGroup 6 0x27540d488bf127623fc83f86630be217e42fa862d0c521f6c55d8e0c9bf718ac3314daf9eee4f0c4d789f90d8e0e345b389f501aa1d646d7907910162754b0f8dfa9eef1b1c1c18cad0d8e011c9718ca193ea27941f0c04113ee354c4fc40d599423fec9e180d507c22114a1883830b0607a436382e71b5a3064017829b1fa619fc55981692742122c2f6944d27e6173c7bb544da4a6205aa18cffb278650c4a1cc2e729ad50c67fd93c31942035442289ff130227541f080bb13853dde615929a860f39ec156415b870636b206acffb278603540f182ed00f20c4c18582e705d232840f5806703d201240ad86c1078642743d385a10952490c24789f50baa0c1c40b872f0e110c1e83e81b3140204bc31880db1df9056e7fd93c301aa07a4024831305da0c2c17382e9130232840f5806703a201044fc861b26f20c1c4ea815b13ca1aec7bb89aea47f0ba41769151091a01e20adc1b302f204bc0c7815a9eef259c1a68c5a81ab3fec9e18ca12872270ca1880d5062e02a417382eb00f226bc91f944d0196019c7e98f770b0619f452e83070f3a1c444ea940b1a5e2802a26c9f91ff64f0c3ac875b27e60c1c4ea880f14021c6ca1d87eea7e71b1c0238caca47f3fec9e19439138650c41758317015201e417386c10cfa19fc3828fd3091612349f980cb213a494ca21923ea8733fec17493c281ab3fec9e18ca10eba50c418b87a701520baca1c86a90d8201e40338fd301aa27944fc8f7718ce29744fa871114cd50c61b6837f286150e603093c328720dfc6f58317287f05b415ac47908fe0ad416f5439a7860b9c1cc89d5286236bc183543193aa0e641c18306a7e74f0c0ba831705ce0dfc1c1830713a93fee65093f304531c0456587db02ee019c14b8ffb0451509e37596471212471462c8562a7e732849f994218d824ce4a6c870105d2471433d87e1274231644804cc3a5c6330aa0cc6c525954fce4058a010eb21d6c02089f9284e27da650d41927e601044fb89f919425084a19880b28622802a19c7070fb62a8c28c8308a8631d643ad9427a0022cd2a10c7070d8e19ec33e93390942077c9e64ca1a8321c1c9f9804113ee1d6c1748a8b05ce50844c08ca1140218ac7424ca187063282a10c2e7135e50643838a8b13aa0ba44e193f3122227e2a0cd3c30e064fcc02089f713f21d643ad94190d02143c250942118f62802a10d46f0dca1cd45398012a83f1d745335419a786078c381941909de506e1768078a8330ba4b2353fb8c5646f29f9d3f327861c0c360867b0cfa143c25081e300f20bdcb2353f38e0e1b0470a867b0e66143c28c86eb27d322c43f053e58d8241a29eec75d24754f3617b8078a4970dd4925535d803a3caa67dccfb1455099e4e886cb27ba4d7417d867b094a4f3451593c10c1e03841338562a79b19f40e8935d131e27442b093cd12ea4d84b0189e2a79b27441e287770cfa07449ae95e1131d4d764e88561243e26f49f2867b0cfa129425181d103ce077c0338079018e15ec2f886191456102455e935d27994f964e886cb27bb1bbc72f887114554f361a18974a78319ec33e964712124efe85985390dcd435617d90d5275d4eee7638cc4a1ab0bec2b08b8906ee25d44de82f505ee01e425190d50cf62e8c7e992950c2213e47d153af85ea3cfc17b93ad894601e29cdcdbd1e7d4d56a4b86a31e564d6c9aa5393a7aa285c2c08561102227cc9c68d53143d4e3636093e915994e26b0289d0a6ef30ac3e347f78c561fda728c6e70a721baa541c7311505162e2c2858b0c4e39429b9c0cd02ee15ea9b5c5d1070a033c09a5365898a52a48f3536194024d7e2e8935ea6bb28042e8935d26bf0e2c3d5535d9602269c9a1cc9713c53aa62f881d91d512c2e2f98a17134e17c49a186c507062b8c1738047161617a49e0935189864a2a585c63b0c7e164446d8b0b00254d0e1738a499492283299fc7f514194cc60208ae0a62b17cc50b52959a36285a800c80b0c56280262cce1d0be2186c1749001101631644cc899d134e18ac62a899698b34cc470e861b2002202c94a85f1267e4a7c98a934313b231644b553439c3a17c430d929520024cc499f880b253e4c542aa895526254a7e94f8a16a62b18ac4b5862b26294cfe4318c28a66330a470e861b2002202c4fb8a010f6e18ac998838d0b9e40d459b89f8a66338744fb861b2002202c50085f10c564f32996d2ad12ba4cae61f899498530bbc70e861b2002202c73d92950be24cb49958c2914054cae629932b13a54cb64d88c5313594cae4f489ad209227ca992c9d713a623c44ed4c299852275a98dc99513b23e0c4b152999f06285a800d63b20024a6494a8e1d05d217c498992b912aa155498ac9d920fe27a2989cc5512c94c464788964a52750cc949530d9656473c985c43b0872004a8e7cb2b100a473c96cc6470025400670e85f120024a6e4f289f719b227d2800d2990be240049e65299a52a38742f8929913aa27dc31389f52002279483f8966a533189494a8e1d05d217c494c8801053e201438882c30876004c29087390e6a4a6c5c38ed712aa58ec4b5862712d14a6e94d900125b215544ec89e9260b41fc4b552d9ab7a2b9495cc95d254b265483f899695cb1de4b1289552bea2b944b1896b12ca25b44b7891f11c618b435681f6a53338741748e7b2532) (q (ReplayFast.packedGroup 6 0xfc5114f2980ba1dd406c86c7131a1b0450e86a913c2379602e877512e60d7c0218c3703f250e26a8c04100ba1dd43684a4980ba03643ba89f10d8e26343608a1d0eba282c7e3943886cf01743ba80d90d8228744f883671416169425a805d0eea010450a8d5114390d9e360804101b201743ba89f105ce535c1b38f890da330ac78f8c5486cf1b1c4c686c1143a278448882e9139d0c461b38fd281b30ba45248de50d821b1c06c804100920e1463385cf1022202c17383111e52158c3688ba10c791b4606586d09e531c041fa8f3b1e5213bc9f34f298eb21d6c3728711173137961738a4900f62a3c97180471bca4fdc06a8f29202707a480953f794924b8c03d8de50f4e202c02382e926724a9c1884de59492036454782e92672379440583831e520c429cccb4f13b537961858de4970318aca984311a3d60c445c04de5949203643d28a8f0b4244f48dc8383067a0ba433e8ab30cfe1c2c24583f5213a1f7c2f8805d1fe64e646f292ff13913fce4da89b31fe626aa9ccc7591a4e0c842a680db0b3e189432d4a8f803a593206cc2eb14920ba406c833d0f3e0dfc1b6913d00ba132c36080410d8e414c6f28a8f12fa256c4c2933f92fe48462f9907e9bcb4fdc9088405138e17cc5324a8f9bca1d6454792119fe626ca829c6c70d8227244b689db130e4bfc80b4de593ba2a647af4a65937e25847d989c086231f945e0905281b3292436082e905ce0bb403c8a650622202c3ce80d91782414c5228de4a0a71d643ad93b886230bb48479053062248443ef5053862e414c1fb8afd0fb5423e33a830f0fb9414e18b83f5005e2ce6250868094cb0fbc4088b391516484433a831681b31b1c3608975131e278c06c908e8c87190c4e94a4985ce292244ec3ef102201ec44e87dc949329243f282e90eb629948298bc11625414e52482e910224f5489e87e51cf61d645ef4a6593620ba44e28a4908321d6c9c582e9138a10643608a65140e1c04a6c8bbb0cf62cc6b2394bd216529963ac903694930ba45248a0d138a202c89e8827130629944d8905316d22bcc3d3896913ae0cf40d484051661414e4058827140e1b0477dd5cb1df529965248a0d1016209c4c1913d140e589c35486c1060a572c4f3905313ad292617393990d820174a008811101629241c282eb13e6516484e933f142e2994245928aa8b307a415d8afd0faa49caa00d3990d822da410994d523720bac84e84a90eb21d7c2c54e67930a189c733539985d201741739399227a5004a2788271c4a3a54653cca714ea506e0cc864aa8034e4c6cc963b14914e66020880b143e2b844f953419cf64d02917c80b18cd3ca617692432139383668d89729b933b5c5464daf8fb63ca43ee4bed80ba1dc48248a1282270baca0d405d80ba500417389af022627e43558daf13aa0d2c5f64daf80ba50049cc8daf1402044c4fc82e7135e0fbc4069171227a1f744fd8afd02ea48bc6274daf80ba500417382e9022627e43ad943b18d535e63ac875b166930e63ae875b0dea097c36b4a3188063422320d0071301044e02e9399280219044ea83ef187238ec57e89810d7226043c7811306fa032c17582e705da0c5c4d780790cea0d3ca8d8799248628c261cc05d187250026bac4a100f1044e3c7811298730aec4c086b9258a0b9c61c89ae8c83017432089810d720d845f6d2c50f3124e62458ab28c830174a008daf00ba500432081ef05ce26bc1a588bf8eb235d2320c1e90d86190455941138f362fb44b340d58e1a2f6202ec0d5140222fc4fe8113127235e49e1880b0f4a017498691cf0b9e37244e1405d9af227f4089893900ba38349efc2f505de4de679f909d2c5613049ad4e0d9af24f0c06a8a0113fa202c4fa89390f4a168400889f72c7641ec4b38e0d135d01764fe80d5140235e49e1880b117e270c9bc89812c7641ec02e5379917e27546bc89990776035450089fd2786202c49c821d26f23baca4a537993aa26640898759135e51cc8608ffb83de4d526bccd791b5f0ba44e14d799272035450088bf13fa36bc4b382e713aa57aca3989ff202e35e26d7c93901aa280400889f713fa4b8c5b489f5101627945c9cc2b19b124e608986c113f9234635d905281ab22fc4ea89fd01aa27ec38a875919c231844e18e1d118b18ac4fb48bf917e27d44fe80d513f6231468c8a00917f27f406a89fb118a280408986c1117e4f0c4ff837f25c61bc402389e508de1c54241875311a2260245fc8c5140227f406a89fb0eb24f5445f48c593fa044c40786c1118a473c5958b92918b044c4fe880f271922fe6f689f6833f036c49c411393fa516406a89e5022627e44fd88111b0a27fa089c9fd13f236bc06a945928b627944c086af13f622fc49d87590f5216846428a7b118a12cc25781ef26f23b7c17389671332010c08980db174a3fea089c359022604440cf93dea8b7260406a89fb06e656144d7545993fa27544fc8daf1302035416986af2c3e11bc3aa544f901651364028803229e50c629f864a9ff7280406a8ffaa00341fc0d485dd0cc53fee02089f713f61d646f64daf81aa36bc83d804113ee27ec3ac8ffb101640046308a009ff736bc17393c29eef18ac62f4e0d8ebe44526d7cf77278627e406a8daf2c3e132c9448dfb93aa27944fc86ad12ce01044fb846f035237ec500880b12ce) (ReplayFast.packedGroup 6 0x11c1d9449d937208748c1849c87670dec1738cad1c7619f213cc05d0ee21de406c89a305ce0364990805d0ee21de44d1827903e20ecc5648ba195fa1a045d087e09593036499083b315fa07c402e87710ef2268c1fa82eb05da35d434046cd9ad6262a20ec0610e023d8c1fbc2eb247d0ece02e87710ef203644d181f126420fdc1d984d512e2036402e8771083a27ba26ac38124e5107602e877101b24c843bc89a304f2320483f89de8767036402e877113724c843bc89a304f2277c1d98bed14510ece06c932107661c4402e87710ef2268c0f882ed04f2320450982e905d627bc4ef898b05a61aec66c8c5517ee282431286ef101219f49bd8d5f0d910ece06c805d0ee232bc4ef4279802220648dc41f180ba1dc406c83b30022284c0f88a09190233644f741f181b201743b88779134609e4173805d0ee203643bc89a303d2262c50d86af03e21d7480389b884f3036402e87710ef2268c0f181f126420ecc0f4898b05ce0bb403c92432a36423c4f7880d11a2277a0f8c0d900ba1dc43bc89a303c61c446758a210e26286c0f88279250a10749a88a08883b017406c87710e220ecc6758a210e26286c0f88779134609e44f785b703c64a14254801114261d7c3ac908487431b345fb427981b201743b887792a8d07c606c805d0ee21de44d18ac900ba1dc406c8779134607a44c593210e2233ac510871314360ecc86889df00fe020c6b289cd0eb210141a382792c16043435486a713de12a418f81f100ba03643b885b70a9a1de44d181e91316277c169871119d628841d98011142635944e6891311a6253c3ad8bf7083a135437986cf092a05041d0427980ba1dc406c8779134607a44c593210e2233ac510871314360ecc86889df068e07ac17281e31aca09e44e6875916ea0b12675c0d926420ecc008805d0ee235944e68779134607a44c581eb0e0244f4b2386e7101a24844ef82d305ce26e471783b90ac6144487c909919d50ece6b280d900ba1dc43bc89a3264228a41d98715144208e45098c810c564d5a1d9c0d900ba1dc45148d650ef2268c99087590766288411c93fb14250ece36580d900ba1dc45148d65139a1de44d181eb26421dd43ae83b307de36cc1738a1308ae2a1c2f387e109be1bbc91d43b380ba1dc406c8a290eb20eca6d9c7590bb64fea6b2c0d900ba1dc43bc82e91345330e7ec90f50a7242ca2d4cd031a26359400940d980ba1de406c93c30b52330c4058db31bd625dc1148e351b9226445ce8acf06e610bc32386450b260cec61888029c6b473c59590569b9301743bc89a12b0a267a6d9c0d900ba1de44ca8cc3002226742f98db312ba37247d993269b6703649e18cc3101616a402e87790b9e4ba4b1d8acd132a4c9c4bb82291a3a2342661ccc30b5201743bc80d91b6625742e789a70eb21d6c77f87ef07860e2c71a84111329330e2d4805d0ef203646d9895d0b9e21044d393c31f7a3f043608cc2a04f3854a104eff80ba1de43ac875b00823f04672899c9b67372402e877901b2269c2d493c31b661894315899d106a01049f386c112ee4ce43cb905f0bce17a4a5e8d55015e47ea6e4c5bb00b936ce02e877901b2269c9e187591b66267441a93d5102936ce02e85f300ba1de406c89a727861d646d988111bd608a477f4db381b201743bc932a8b5303649e1805d0ef236cc4ae8dc912ee48ac2d482291022202c9f3899d0be64cb22d4c05d0ef203649fb8011133a17cc9159027133636cc4ae85a91a3626448cc932aa7ef01743bc80d91342266c68c89a6a7cf269c41a93d5132626549bcc2d30816150a915c99b1dae18c400889a6a04f01743bc80d9133636cc4ae85a90ebe48aa6e4c05d0ef203644cd8db312ba409c83d899127861b1c83b89a10b521d7c68c89a700223722813c05d0ef203644cd8db312ba4f0c408880b134e409c3189379132136ce06c93c300ba1de46d9897727ee202c9f353f78d8e0e3460d907726114f9e02e877901b2269c6d98977071a1b1c4cd93c30eb641e44ca863126f22d844c853798eb20bbc40a4db380ba1de406c899b0eb21d6c10e8db313224de44d386312ab6267c3609355042258ac79f848b16fe1a7a9bcc05d0ef203646d98991278653543af801110163b5c775922b8d82500a114d433045136ce10e805d0ef2036418c93271b66267c794c6c11bcb4d540e693789b671de44cd8a498eba3f1a2dfc38b20f10d9e7e094f081b3036402e877506ce16fc00894ab106a273c96982e7125a535a2dfc05d01b21dd44f8836714162e4c50a436786ce036402e877513e24b8c0238a4913c216fc6d9898d07060b9c6564db380ba1dd450e86ad25c637922dfca4900ba03643ba89f106ce4b8c4b985bf008e2a3c809898d0d7648ac0088db306da3ca2809c38303d20aec12c8295202548ae02e877501b229244f089f106ce4b8c4b98bf5985641fa524c05d01b21dd44f8836725c625cc1bf907d149230ac78f8c909493036402e877513e20d9c1bf907d149228740b5898d0d764f9a0b5c37f20fa20d49718047151e07a415d8ce316f248ac5598bf5274254e40b58742a7cf0d9c1bf907d01b201743ba89f11492287497189730b7e2a3c1738f29843a4b8c84e8d51895239ca524c6851aa10d9e06c805d0eea27c436086c7143a26341b38a491aa23ca417394d72b0a)))) (q (q (ReplayFast.packedGroup 6 0x104422a51b99f0625928c6c1d1156541863639232a04f291494e48e98c5623a280cc8d1130940466fc8c969f5b325c74c47499f5a258c3a4895c9f5b3eb41ac835512f93eb64ca835f12ed3e5e02e8a0113f21e0c9f04857a0c2215c7eb4f619f5640627a2cc2b25713b0e3dd8a149d3300e44ea4e6f93aa258c7cb89949b9f1bc46e74e399b0a25ba6fdc7350e6e004a6d2c9e112e6317683f89f095cb3924a644aab8cce29ee3c5900729e2256c7c18984948b4c5450049018a2a27e232ac96712d625d41fec5f3202904060e08701040a1b04080804107fa08a4405879d0c7b180c30fc70111be0c247a286e48c07165c2cd81971cde193c29b86e487fb040410282e9227a202c3ce8a4505ce165c2cd82ed0ca9040610286c10e02172c3f1880b0202438c0528e4d05d218f2080c6c10946355c05690ab05e2073c08086eb0dce01fc62e42058e020704a6c82050442172c3d5830b0392187c64d80e127810886380867b29b24ce49d082e912010816380867b29b2128c250848d26720ba4a1341c19ac61b1c96584d1040a011c0e082530e02536433d84a1091a509a0e0cd6309a2010494486c72596011c1298c2f1bf6358c36392cb251213440208205008e094c61784811556132c5728e390aaa39944638907128627642a6907f0bfe180c38986ad0aaa1d943b486672266088453d84b310660ff47b081c10a0d2b9636392cb1ac6132c94484d10082011c1298aab185e01747618da512d61c4c2f98fad20f64c4cade862915c9391e2f992b89b4b3e0c05f89e90ada1c4c2a686ad0926404433d425385ce4a9a102c253040930be4fc8e990a29094e12986c71ac65364aef82f72671081661786c71ac648cc94484d1040a358c03c82f71b4930be26882052272094c6b180410d8e4b2c536880b0f4e08d4559420584a60814617425384a6363e1788c2f85e601e2129ce471ac6134402086c7259644e461782531366257c7c1899084a71b1c965928909a244e42b28e47185e358c02080472672363c0e88253058e4c6c813899f1a3a1f044cb5027a04e2584b18813aa04f06a47c18bcf138d15962b296251329363e98d84cb00ba363c0719027132d369698e80411b4944e636392cb282d30be36392cb1ac64a246174dfbac3e132c6fd4fad9ac601042f98f831f5a18ac9894fad90164a7a723cd630d8e0bdc9198078955725bc5088f83134114564b68a0f188e267a268cd6309a20bdc28a879700f114562688d0f05d2358c3638c5925960074261869f05de1a8ca8a85151555343e405930c8a2b508438084a10a2a391c28f4aaba2ea1d0c0408d0e89a34a2436392cb1ac613443518f152a2a449455580472672404c8ba859f1aba2c9e056807889a3358c36392cb09862acc0e881e9164e131467e804725020cf41bb8c2f0e22017426584d11b1e038c4c98991132e101481380111a5e3eb26c7c95f12ba363c4b050278a9a06a4071913913393b0e95c85f3133930be61789c2964f358c36384c3156607a43cb8079098a4b2c0f7820d0d3a08d460d90791b5a1644813880b05ee02bc7618b27231932be65789c6964f2fb42b28b2714d946364d589e3137e3e946975175a4da54e2847c2e705da490c8c1508589c646fa82bc9e30f0a275a609d08b0e5e32a40cc864b1d2a254429d8c129f8f17144b04f339cf6439a77fcfc713353b5e3ee8d871b5d3a66507855513f139964f4855513c938e64b3855512d538d64eb8e2f9362260c5028911138937263b5855b13d226144d98fc7141d36ce4d8855b1365362e506855b142d35d6a1d8a009acb0d0497b4d5f80ba4f82675c62b125932be4c989c31f062582640c9d90816271a27ec5ed0bd214dc6ae84fc97db362c4de4ba193363b5c5bdca8d12b92b2694f8a00953b200c0cc8800915b477c4e587bf14211de654e8a008ee326dc4ee9049142107860f085d4893b3ccc3ed441d85a6265c35d8e3884f3203c8ba41f1900a10cc00940d992ee0d744ad87731d9a3b2c19e807301b2004403781f081b301cc4bb877301b2261413c80f910d60bbc4bd806f16f63b8416095c910061894406841c84f3261403989770ee6260c31382ef12f601bc13c841d931a17dc63b897e84f301cc3b980d9101a333c401853f0c9606c413c43b3a862200a13cc47d08f201cc3b980d9052600a413c8803131d09e60398773000607c6177897a81b310bc211898f000625ea02ec05d0ef21dc406c89a305ce036499081f1083a1c2c34080d92642107403183b300ba1dc43bc89a304f20fbc0f890231741107606c932100ba1dc43bc89a304f20fbc0f8849d0ac62f5c20e861c893b01743b880d90ef2268c17482ed05d64c8413c87750eba288445686ef15fa2fb48b8849d14521c54564923b1426137c22b81471cc92fb61d980d9115a19cc990870d15fa01743b88779134609e41f787d3150e05c40ba8a13281e2b245148bed2b02552a5f6c0791d3246344004ac98e2a36ca456c0d9264201743b88779134609e41f788ad076609e402e87710ef203644d1932114521c546d98a1325e2003490643b381b24c8402e87710ef2268c13c81f10765127606c805d0ee228843bc89a3264209e48b88a290e2a1dd43ae8db3142648ec22b9556876753645108a8f0cfa2bf417680790cfe122c17383b3093a262a1d9c3ef09aa) (ReplayFast.packedGroup 6 0x34bc31285e91d1e05246bd82f100f136663778876990f0ca40894b11829201e2204c4091cd2273a51bc95d233e2582194c4f906511f4602e8db0857f289c51489cd1b3226e2133c267134d07ce0f9932b1c3907ce00886ef03e64cac15f8a29113e27f215fd32b03e6004438082e9266e4c6c7e986ef146e1f4403993370022189415f82ef227e4db215fc14b265a066415f8c05190e2c4489642bf8bbe4c541d782bf0dda0b0ca91532d87720edc13893152a460afa51bcfd305d24c6c3808011266e204c995814b08064cb41dc83b70dc20bbc98a85ed146e0afc1389522946f0cf497d8a36a65b0ba43808011266e07cc99586ef0fa3377c86c87d0a6573f4c0a58705265507ce1748701266e3f4c0a58705144e07cc4ff932ba35e4c9e2f6932189f24c520f9c1f313492f2e5e589ba83e707cc2dc8bcaa6373f4c0a58aed262b0bd49e653078fba4bee28e847908ee05c414a8066a51f4a3c94252bd87de38ec3ee5273a2e214743ee526d819e45c41be91dd2336362291ac6c31c763e72914c70b094a185c28f521781f20de402482f305ce4bea64fc0cd0c2215ea442c711110906261c285d10092327c9b5818922ee0bb40835177955e319a875c0f91aad42f62e887aaa14b17dc6a14c718c42144428e86e518e2180a84fc3c91c2d2a1684783e7150a36243ed508f8fbe186478c50878ba2034c30780e1019a559a81fc6c11dd63796566963b0d8217445b48de4a057202c3d24fd5840a034a7e7cc971faa17c47e74f49803a130c84e4dc18b9e0e9c52b4339a45210b435191d30672485a430c35f1e9110860cc960a835701043d580d300220f248118dc10af217c40d58a25145633144d341ab80821eac81185790be2034c00887a9102e36b46e086a903560bbc01593071b9a0294215886b03de4af4a7494128357004498c93970082408c2bc91af04fa17c422680d3079240ac4a588cf144628645d889b7134246043bb8a07192a1fbc3e380a507aa108420f86fb021229f4414863510c206ac330502b8be21aa406983c9205628744cf8cc58de23312815c66700224c649cb80d3279253c43bb86f11a8537063d580111b820b9c1749319297600aa6e0c0d300224f1a02dc0cf00b5368e1c488169b33106489f45658aca257c4c883551355364e4ca8411134d35ee81f89b097fb004440b4ba78ba20e3481a4b078b9e03dc8434a9580ba1f1a47aca01141a23d45154a5985d6423a41ac96f1f56268212ac47f08ee062c84f40d384aa185454380d30082004441a86c10e1a19ec5d6848b2a6e52a4ae0495980ba01bc9c290371395222e1bb903489fb29644f1425584aa034c0208011106a0bcc17680af0bda17a427e8f7100c64f9212ac0d300820954445801d0d820724559488b8d8201e425585e723a652a4261864a84ab0044069804112b20954276888b0fc220d45d391771b0d2566069960e9117034c02080110a261b0412ac25511162ff21fcc4c30d3d095629c8743285201fc87540d380220f242b0860f01a63dd412a94a721c63ec42e8879d28860fe43f08afd0e1a0344a9e86250c9a54e43a392d5160e28921fcc255294e034c7d88f750f3a20443ea8683062b05cc14b831507f109564ac80d31eea183c91a878101c2359c2e8879d0f42129412a816912990956008860f0f0235ec95b84a3008e48d43f08afd0cf2052418b8da305e2073412a8d991b2640aa4acc0d31eea2044307801113ba278c54a92351ace25626bdc60f09461294795894d039a05246d14a959eea204400889e313ba183c87189599a32275a334c6310cc5034e174860f002225642e585d1152a3ec433485090c9a3fc432890a505ee034c85e80611b812a56307926c92b3183c93943c9952a00449a58e1d0ac225642e585d11af60f243da8b07960e2e8a1e4ca2512de281c50c89ed272e18c41e44959952a004495d934b12b23874939c57924db1e040a584a515fa471a8f7c9dd0f6a278a771c9a10f6a269a6bdca9500224d2c70e92bb12b20ba4aba8a9500224d2c70e92bb05ea35ec4ac879d05ee01e4771848b26ea534c25591d29dc701e40088fb123de123c8c54d7b9eea387254ac8ad1af63a244058091152a03cc3128ee313b23b0c36292f70f4a25ac2d081a90cc615344f44ee3915a3a243dd8d7b01222774936880b152a03cc3128ee2a4db22b46bd8e8910162a5493980910f762774401871124da4bde1c68c1aa4e722b46bd8e8910162a54079843b08721ffc009853b1e2903ce4028b2901e610ec0094ec39a1e202c17486c121ba4f7a744ce891d86288a54acd7b115a1d84174880b01220bbc9398a19136e277497b8c2915294c4e8838a06a5ef22b46bd929f90164372939d29f115a1eec6bd82ef0122276450792731366283c40592f6a53f22b46bd87bb10160bbc4d98a0f18524a7a048c80b0122323c214851d177d43768e08d890e1a437297bcd5b140627a4356940c9853070461491c0a53f1eecac289849af735ec51287bb142d2a5634291eb008235ec3b3929f1312268451281f910162a54803529f8d0a01049394a958e222a5440152738f761c4c80cd01913d149b64f688d1131148fe6f38c54a47701740378685270a3e5c4e09233a02a271a8fdcd7f13b9477e3c594da96db1e2c3428995134e3f045b6503988220b4c1a09038a37f)) (q (ReplayFast.packedGroup 6 0x1cd44008537075e1bb20b7cfd30ba21e6c3d2412b85d20b9c19c81490e0a3f4c0b78383254e07a49f98dad104e1b1c89c812b023e049c18b8b890cfe05a49d087090e6e1cd4424883882df0bac176807905d20b9c19c81490e0a3f4c0b780d1094615f42bf85d10b9600bc0b88cf31a7638d46e48bca99e70dfc40782b482df0bb4173833902921c043778cf3070a01240b7907d05ce0ba45584d9d8c4e4c92188c179252204ba0b7cd9d070a3f4c065831102de32f4097879d209936761c28fd30196173c5b3813902de0c42679c70102920ba417383390dde33cc01f8ab0844734ec6158ff30446132c6ce8a65131a10147bc895a9b3b30ac265905312222992111c05d137e088c4f04d3b9cb6258c4be834d135533ce3f28c8319e61754a054cf3a55a39e471a8cf31cce34ec4d489bb200626aa69dcd3b1fda258269dd2a91b3a276c69d89629b3b367472d82d31d6d33ce9548d7b19e628144e289831b4724444eb4cf38c4e399c5078d3b12d5321e6e88a0298d738cc4e04bcba552349c8498fe30b5612d42c54bb793fe58a44e14b07a6f64822558c05d18564fac54ace490f8d18e631c89b10822275a48cc6af18950ce617487010292455c7e9870306720344580891906fe21141738317263219e472685cb1cf64f5a48cc33902923f4c38082e71602455c5e08817271623d62e58f4d0f3719cc726465180ba455c9bb444b8c5626121dec62b12d50ce602e87010292455c3778c2b05ce1f1c98c8a2b143a4f44a3887ee85f328ac5058a1d0f46285215fd28313f106b638d8b9882931c1400881f300be05240d68c87089506b60a4805f03e600443828fd3035a1b0464382ed0f360afc927837f07860bac03c82e709f2524455885d500923984328818d02ea04ba15fc70503e6017c0a48c870d8206b40088701102e40fc5db414980be0b9c0a44223a25e58744ea414980be07cc3828223057e052464392c4857f0044a4f41498446052402f81f30e0a321c17682eb00ba01e4a488625154227f481489ee84470524008805f03e61c140d68fe10446514451442238ede004438081f308121bbc11187c70022017c0f987050e02436419491f284471dbc02f912905d6017c0f987050dde227c1768079065227920a4c01100be1c040f987051456289c4e789bb029201744ff85b9189a287449692d3035b044c27c94910986548c9ec8e6a829307cc02f8705190d031e67989e080bf088c02f81ad0e0a07cc1948d8f235e00447e986c10f36212c17c8149018e515c2bd92871c221942111c701266e06b438281f30652363c0088fd30446327c2d085cd057e1e549b691292a5d0afe9c08a29256a0afa15ed1291381088e00881ad0e0a07cc1948d8f27021c0499b822327564dc47578b6b12f5088e38281ad235e017c361884b0e0a07cc0d68329235e017c7e98dcd00f2052406394570af6175c99d90e528d506b6008870103e610243778919035a289c4e6906b134506b60d6805d00be004438081f30e0a1bbc360879b044623d417982bd2a864b8419c837305e238f492194910c7e0ef215ec6ef0e0200440f9805d08120af4377801103e64e244388bca91eb017447a9389111201743c3889f27c115a62b48f0b27dd23d651593a30f0e26ea111c6ef0e0207cc008805f035a1c14360879b08123f4c0ed83eb028e11942ea863f292217a45598fa90be2074454a822288cb40d46d18acc835b246402e80110e0207cc20486ef2546119402f870103e61c147e986ef0d8206b43cd960b07d65804b098e6b24c613e4b15479b89ee1cc48919496835b012400881ad160e1e6c9c28d9706f203d489b88f48f370174aa184090f3653443e3479b80ba1e14318806f27c2511462a89c088cb246402f80110e0207cc20487050dde31ac2328a2b144e218c3cb92d31416076c3c28dcd07d61e6c9e887f09c233f4c0a391ad0bd21b7499d8f149b9b13dc8934c6b802231aa48cc0110e021bbc48c8c6b934e26945e5c89f1331246600887010f1e017402f81f30812119451589ff261e16e43618bcb224a2cbcb1b853d064e1e6c7da89728f3708349228a0b1626100c925446580221c0402e81f308121bbca4942e3a92e4a0202fc0110e0207cc7e987030dde21dc171878f266e017c3cd8c4d12da267c1ae891880bf1bbc02f89f9143a227c50f405f8d5611946cc86ab0f1e4cdc40984090dde3734635840300be0e1c44f8f969b9b51fc3e4405f8dde39f4163805e9b331aac99942e38f1e4cdc0088d99145628741718c9f0b9a37ca6cccd991392264c6e68e1112c137360088c9f0b9a44b26ccc871133e31342d08c9f2ae521de008870103e63f4c43b8d9900ba01044fe8a27145227344d186011fd536660088c9f0ba217345138a291436460450448779b3221da6d8cfc7138121de38081f30dde010443b4d998e0207cc3828fd30dde46bc1948d9910ee36c42e58dcd1d1d36c600892b71b62272450e8a1f25a244fc20c8d8f136936c60088db113a258145154db1802210246f98db1225937ce38d92d320c9366638281f3065246bc00887011fa6020c6cc84c91be6499c98dd2d3143a51c4832ca0b13e24194517526783e61bbc933870503e60ca47e991af00221c0420486ef225a36c4b02512d93a246044e24df38b964a1c6f982f1289536c63c1871b0fda) (q (ReplayFast.packedGroup 6 0x99e356884683c3435413340ad8fda4ac49ac405583c21c047e98055010a0bb4111812b102e0bbc05641e18e023f4c02a808505da088c09586ef06e647ac177831103c22874a388b0f13e2507c50541e1a3d6078417b43118b96393433987aa83c31ddc0f040ad9e0623d495b80ad257e0bdc3bb858885ef4adc037912d22d90bb602e80850e02015409582ed05de2c3a176c6ef0e02052402a8650856325941de8c548447015409589a70e0228ac3bb81b982921bbc67d4165963a283a06bca1722322802042c0d700aa4c64380814922ae4fe402a91eb263204ac042875d0eee269c1b3899e810b015438080d7263205248ab812b0dde01bc04293770fe205247e98e7b0b96393433993af0b91035e02b805526321c040a4812b0e0a3f4c38186ef080606e402e822305da186c61582f723920bd419c8f3f2c564e8400d848b01ae02140b282b108ea05e43d0836b0b360c420b2c551185601743778165035e50d413886df07d615043128d4313fe31544f84085810a28aa158c7050e06472417a847b1e7e0b7c01482b127421bb2176c2230372100c02b8055025605243828fd30e061c0433982ed239201748ab86ef18560ce47218165035e50d498a82710dc20fac24884bf0f8e02b219ccc2b00ba0b7c01482b1010601fc376864f0a9e219c61983119a8602b60568a0a85db4c6417b42238372100c02b8055263204ac0a487051fa61c0c38081b304460bb417bc05d185648ec8b642ed8716472423a82b505be0ac43ce83b70e7a32f2111c05707163f4c0d980490372100c380814900aa455c09587050e062d9c30d8e7b0446472418884751baa0b7c158943484474c649eb927e8373015498c8701029204ac37781b924fe53e444488991ba210643bb89928373015409581490e021bbc17a91eb03722874a389482837347ac8ab8085037207867e086db132d06e63bb87c70be217dc507918114060bdc2e58fc5215502168ab93bb134d015e380814900aa455c09586ef23d6015c08381b916121c0402a86ef029204ac8f580570372041c3bb90a51ced015e98c915700ae088c0f0822305da25e404289b485db389c5b6899e84474c64a2a41e19f5e1fba0dcd6191455041e6c9899080ab04ac0a487010dde015461581b9020e088c17687a5101e0782196cd5d15650bb6111810703721c040a480550fca04ac38286ef0d520cb44078d9f1a620fec01f82df071618941768c8329aa117c4018711067205bc5e5432d98560782111c7010292015409586ef04460cb401f8708917327642aa89d48e131aa4615868d15211b764cf8cc113b51a3602e87091ba22762196c0550256052438287030e021bbc19642e599823ac2111c12b020e1e94407870102920154615805d0dde47ac11182c5933a285466089d88447088c6e889e08447374445c42199d72165a083c1b90e02052402a812b0dde041c2e7803f04321e741118ab1262a0b142a79256858b00fc3808149185601747e986ef152e10ec0a286df198e3692111c1490e06020c39b8e4b2c563cfc6ae848d207908660a480550256041c2e7803f185e06e41c7870505ca1c043778d030f4e088c17a821905b210e439b827105890b6616c868d07d5041e0dc8055025605243828fd30e061c043778107065b1b744078d9f05be0cb2643cc871439041e615810703c338449f541078baa203c6cf81b307160fec16f82b508fa05cc21981e10026041c00c895087f7203c6cf8801100a1cd421983ea85db367c7be801328620bb2196c80f201609e48e48f7d286106e619687010292015430d812b1fa636742d485cf101e1e8417782f307f606e26cec32d00aa04ac0a487050e061c0437785d506f21b744078d9f085e0b7c73e432d8e02052402a812b0dde349c19686dd8dba28744ff8c87942a282c88389f08dbb017464386dd18561c263848cc113391c2602e8dd08dbb27646ce89d4887f27840d48972865b16a469387010292015430d812b1fa60bbc17883fb05e601e41968f3f0f3e485c0dcc0d7037201fc21f80ff1dc10cb6339848b0f560cb42cd40559fa6015436e85cb05e20bcc72684a321551b766e4805502561c1417782f105e601e42518f3f0f3a1c2439a86dd1c7b133478b47098e12200c27a92609b9301547e982f11c9a0bcc9d64d27901e2b3a679c6db2bf516264cf897712ba22d44cb40ad943a26344f888b512e501560a48fd30e0601542e58e4d1aae128c05690ab0076073c87c86930dd9015602a880f0dde1624502898313ce275c2a689188b131c047e98149025601544078cf30ba2033495480491b92162409c80db0f3e4ebc6934e119c9251fc3e64d279a4e16ac6658985141e3bbc4e34dc98e023f4c0a4812b00aa203c67985d1019a46aa679ccf31b91373605681049b9340cc4eb4cf399e635ec6e488390c4e283c7e5896a99e7372441c85ab02dd20e64f4896523c226b202ac12b02923f4c38086ef11ea47ac02a88030e221cd436e84cd1e2e0ce498a88389797280c3cd899a90731b6c4cb89c10eee0f1490c479b8eee37422c4c0cd0ba204c219cca1d13762634505948513e101567e988f50e0a01542148d9f0866004c39a880105db14dc384416fa5523e7ca4685891892039c4b2405582de3f4c47a92a90256052438086ef1d1a0154856947f0eee486202ac12b00aa) (ReplayFast.packedGroup 6 0x264a77ec19d097539f64df81ad12f627244e086b513a21c6c9634cc7938217244e489c51cfa27448968cc7139d03f607e8d568b9306b44e485c91dfa26fc4bd89a9068e1abc0fc89c1031245bc4b04efd9382389c4b081ad12f6272477e85cb1e9f22d44e24efd8b920dfc4e0854d1c4e36c44e4940b13a2390c57b8ae91cb7396c4e78d11138d17264e481ad12f626a44c985c913a235944df8e2712c21abc4e08e431b6215342e59169014917264c98011138e1724405880f139e364e3bb947f236517260d6897b1352272435789c10b92271425a919d138200444e387e30672273a2e4c5c90ba21f944d481ad1dde088c6818d5d0992165c2cd8d930c8e46d439b94489ddf27244bd86af25d6272a2e4c9c1035a25ec4d48993068227240fc878b12c258fc4e285cb02ff02940bf8d56835b3bf41c189930b9227146b189cf0eee0e24a3f8d9d1dde27240d680112366271a0d6c9a90f1606b278fc0111a36271a77ec6c715ee17244e241ad835a27422e4c9c11dde26a42c085ab1dfa00444e38b890b913bf62c089c913a2390c4df8e1116c22582777c6c71392487c5c485cb1382271477789d10c62363c251867b029e317c4e54eefa0f6487c2d08377002242a44058589138d3ac683f89c09d1f346c4e24e8398de479a60ed08f183a436a73ec0111aa6271a73cc4930149399e1bb93349cc325844e28b61a2c62d82713c9c91cc2270c02089c71c4e27447c489c5220e2702713c9c70f06389a730c38b139245f42e889d11c861e0c38d92e916ce367472d8ce5138d396e0d5802b09720d9c2ef8e4bac8e09ca721c9d1138a44b44e787a327aa271a713c62b1c371c6c8de4e119c22271c4e486c7259627046a989c49c232e240204df38ba2327c0699087294e03845388315001a53626e4ca4d0081331e43b89c71392113466348778f1e034c43b860f1f0e363a663cec50c561e0c05648ad998e22b26cec9cf0812004472442bd9d8a4ca43dc87e52696367415e4da98c1e4b9a15ec75b05793676307878f0b42171c07280e112c213c40668a7125cd366627791509b27191432391449a7f10bc1b784769a4318dc8904cc780224d2a65fcfd324b932ee28d870e990f065c9134c338de23d3a617c80b100514ae3c6852a983f1e2c9494a659b62299201dc011007505be2c0816e97971ddc1804bbf8b5e198a5a9c33f237d2c3e00e8ff496131f949674ab18c623bf2548d31d27ad29de00893ca94df021c94a4a4386a6290a2aec1930ab923d602e8c1e9133007483048898f0a4222423c01114dd1cf63d98d3e8e131e146d4424d8eea0932319c78d0c651a4e69093148d1b2efcad2456d8f0a386a0acccbb2629032639786e480f3032403c414d829a01e207ec0fd00f10316062807882a7054c03c40af815e01e2054c0a900f1029e05380788133026403c401b803605620abc01b02ad041600d8104803300640ab45538046154c2b0805d004e15b2328c05d0f2916d64b1895b145a2582172c1df223d031e0a78701144e287435582e513c2031c02e939d08bf0d2c1ab8fff13750be62f99498818f1c0417289e1029e289c0638a1d0d560be42d085cd232625ca17cc0c702923f4c38187011c9a128c22f803b262a1324349865085cb031c17c8701029e28747e987030dde1a3438894710b6a17c417281490e063f1401d931509921946328864524111a3651386ab290516d6380871128e216d43128dc525ea32fc21986510b2e167c2e6854e8ca3052438190f92202073c37645b59d06289a172c5a10b9a0b9217cc701029e0be451340c78e02282c0a78a27018e25cc50e86ab0b6a46a44f045b58e02053c5058a27018e25cc2da8a1d1fa61c0c172ca270d564ccc62685a7266e0344a0740c78e02053c5138a1d0d563f4c9f18651018e31343cc9337069e0b92063c6510e02053c51393e3143a1aac06346518e0226ec0a78701144e4f8c5138a1d0d560b9c5a945519be628aa1d2c08300fe192c1d242f99b322872172c3ed1319053e3778701029204ac02a80ab06ce30ac02e82f9029e15443288a1505ca2762328c7b1190d15464ff87b113ed053e615805d0aa2053a30dca150c4e282a2a8cc2b00ba1f1c64342f9985601741c490a922ae1f1c17c436781560154363812b02921c0496583670aa10ac615889748aa3269450a89ff1f0625ca22fd37f1e3e29da1b3c701029202ac615812b0dde194401f868c85e72764818896a81570154363812b02921c0c05592cb0b96029490f84a31aae36dc7f3803a815701545c480550d8e04ac0a487010dde02ac179919908be0be2179c0550156487c2d082ef0d8e04ac0a487010dde0bc41798079094619fc0e8861b06ce16244f8899712ca274c4e0835515790d9e44c8a14815704ac0a487010dde0d9c2d085510aca186c2e488c71286283c4d989e913b202ac4b5461b9416266c75f8cc113ad17262ad862702dd1626313854d19b2198c2fb843e8aa31c040a48055071242a417c812b0dde117e22f8541942e283c8c08a0288bf37443bb89a7133e1e8c4cd436780aa440c380814902563f4c72684a30dde4c5412d83671d7e279c4b4907f13ad0d9e1b3845f0622222222fc9d306722762188cd3d06210d9e4b2896b067317dc66c4311938e36c44b0855b22290bde4ce8991132e266c4ae85c52229))))) (q (q (q (ReplayFast.packedGroup 6 0x191496c497b868623724b0c53b0a6a179a4acc5ab1c01043608686a4921b18fc31d80128beb1ddc8d9442b8b36165c07b91d287af10ac216801280330f5c0c7801887af52dc0c78156865b1dcc98141ad8d8603c208ac1ad0d8224344e8832d13520f5c02e81150bea273c6ce8959121a27444e083d707fa270a486c011138e270419689a907ae270c08a81ad0592189c4e286c11b824664486896092b3271c97788d58292363c275867c8beb27040d686c107ae270c08a933901a648ca196c1ad0d820cb22dfc53728350cb62fa832d15e616fc46a9411138a17d41eb89c3101e3e9c4e848d58bea0c640d68959139e01ec9448f4911a925660d685f507ae01744ac838921522744196816b0576271c37790a4865b16fc4b0831907ae270c4c98a7b065925660d685bf138215341eb89c312c216ec18c897b1e92586c02188d5151e3e6484e48d587ae2acc0e885bf12c2270c9f789928beb2cb42dfc1150b7e264c9718b69070a27143d589c10b4215342fa88d51016272a46ac3d71386205c00887f5138d17d62a687ab0b42045440789ca8b7f17d44e785bf11aa17d44e781ad0b9e1e9440589d10f0e0c645e0941905f60f5c102895891ab0f5c4df85f5139e0c640d693391bca034c40589c7209227422fac3d71386045446a838b138241f45b385b70a9a17d2532cf5519f90b8e10685d306ee011c17148d5937e045446a43d787ae26fc5a98a6487af2d4c4b081ad07ae20449ea89c70d822b5c7a68e8f13510f5e08a81ad0d820f5c1c48dad219a2bdc2d089d1138227143e2c54d21210f5e0d686c116a604544e083d71b6215341b9919915ee17d62fa89d087af27040d686c1139e04541eb89d10022203c4e38f4d19b227121ebc9c10a9a2d4c6d8896112f6010cb0d81ad0d821f141eb8c378b964d947cc90c896a706b42e88b5306f20f0a5a9c1ad0ba219643e28993022a26fc5a989cf1b3a325a5a9c1ad0ba22d4c67a89d096a726fc4d481ad174e25ec16987c513262d4c1dc9087198d1f160d682e70f8a30565d381888f8b1f141bf8b2d937e29964b081151d611f164b08db10f8a0b9c4d487a90b96271478f89c10a9a04544e5d09113a11f166d889c112c204543e2880f121b41fc4df47c5835a27042a6811513a21b0457b85f5a1222712281c35f186d0bf62bf857902c317448b2411585fa27440b081150bea271c30289cf0a06052406945039cb6270c0d682fd13a2058408a8605139e17d44e380d327aa26fc28185f11f0e2a946c7899313522f043c387c5218207bc36088b3840a4d523e2c9d1035a1b145d38db71cc105862f8815d0c0e17e40b08163139e271c9ea80d3137e29c47c38d8f022626a45e0902f13250bf672d89c30be200444e385f7139e202c3ed87df043e271431389c105fa17444b0913b248226fa194c6bb18950bf60d68011138e17dc67a89ce822b04544df8e5b13860bf44e788111df225842f8887b13960ca44bd89c12c3636c42a68f730926438c68c89c485fb04544df8e5b138606b417e85d10cb30e2c1e142fd92c2396c4e1832912f604544df85f11382586c6d880430cb226a41a687c5138a50446a282fd1a9e15fa17ece5b138606b425181130d820bf23e2c54d0be245aa32cce5b138606b41b984bd0bee271c2f889c51a32272c6c782f1225613e44a886588cd3363c89584f929521966255864a865304544df87e51cb6270c0d683890d8a2e9c83c8047139e2de42fb89c70cb22ecc10682dd1b1e0ca48ed4659835a1b141c48ba720f2273c3f28db700fa0f5e4e28d4505fb06b438886a103de305208ac9c11cb6270c0d6854d1cfa04545d385d105fa196453242fd835a586c963854d12f6312c37787230e2222cc49788f314c2208c36083c319fa19f413e8385050f07140f641159cb6270c2a687e5035a25846d881a9022a1b146db8669138904562a688b3125e25ecb0d8c4b06be010c16981a9022a2cb4486828705fa1f141eb4659889a1f9472d89c3035a36c432c85ab174e27144bd80491b8245dc16989a91782347c22d4e7d8e4239f4b0d92c69cfb18d42a681ad174e25846d88bd09cb706b42b085f3288a271c708c5c901a5299631b8fee8b931b0499c44d986be010c26c8f0b165906b60d68041138e270c2f98a650b9226fc4e081ad0082271c4e189c9220e271473e8e11195f173c90b4a658b9226fc4d48a65138206b44e185b70082271c2f989c90aaa0174356854d195e159c708849312f63bbc16982ed0eaa1a043888f5094cb27040d689c30b6e01044e385f31392155402e854d14ca441c4e28e438b9e389e2b580b1070a364e7058cbc94cb17240d689c30082271c2f98a64998f41244e345c9835a27242e48e271c86175469389a9139227042e489c5096a06b44e18041138e15546c6896094f707449f745c99382272435681ad138601044e38e2707fa2744407803f1396199c6c28713139e17246f58e2506e629ec4d445c9939206b44e18d85139e01044e383fd13a2203c71390a91c4a32ba0d6c9c9035a25ec2e48cc706e6389c4e089611b6215346c98f4f0b96349c5748e5b13a13d3e7a789c09b271724663837313922bdc83e8e42998f364c6634e7d92c236c47d94d9385ce1722663c9bf0b92331c2e58e7d0022271c6c989cf10163c0c1788f7d814a128c07e4d939b26) (ReplayFast.packedGroup 6 0xb3c37e8bf690bb1c545d895970c664e5c3f2925910ba3e941bf87ab0b422516388894490bb1c543b887e50c66113440b885d13122b7c7de96272a4e405a56fc71510ba26243b88697144521763f28771089a205c38a8a23272e18cc10e82131f7a41d4a888f4d0f4e281c5b08f308ee3034c56f877110ba18ac38a87e524b2565c2e291f08ee3034c42e86330ee218ac56f8fa50e2a0f2485e8379201d1dc6069885d0e2a54442f98771140e3364acb477181a64e5c5f08adf0e2a1dc25f0c0d310ba544456f8fa50e2a1f9492c95d922b52b7e069885d0e2a1f94319907900f60e2c7de925915be3e0ca884adf8c66204456b87e50f4a168483c838b01a621747a68e7b140e156c5f048cb855a04523b8cdc10ee1217638a8a108c6718cc36093968c671a24388908f101629d46178a9d086e1b04896864b0c664dec86e8ade8c671b048969137140a1a2421b89b5211e1c444058a9d14ea192c29092a90c4a034c507855b14321c64485894711960f2468d896d1df243545c8805d199618cc42e80e914c22084337876ca277202c4138304a26f1a243608713225a281c0698a111aa64352896c6c1086e1a24388908f185e29d44058f1f0c8a045421891270382448436086890382423c3888c2f14ea1914218912710163c7c08a8403130e28b468e8c67202e25b2893c9dd0e26276a890c713131224444db511fa02e261a88cd61f13f1301e2e88c06a22b26844c489b70682576a872c99d12ba346c4c842559b1200bc14a8254886f1c448478689101629d4ac58645086e3c0c3608adf8d12034c86a854d15be390e389961f2626284256fca0f140a3a844fc44378e221a24405958b185e29d4322842f0c4a034c21b86c506ee1ea42d090d527321c4c50888a1140d10de3448711185e10dc08a8a751016562c322842f08060b9c3608d1d21aa23d43898989140e22d44b748f59ec2276a344c6c10d111b764ec85f713c11a261e493972156435436380491f2200443448adf1432283c4ed86f10bee41fc36e88f500b625b256fc54d00920f243898a1113ba3a1c83f896f192e268402d805d13f615542db91071c86281a02dc5d1070a2b7c02d4f91a74a287a344d0d521564e5c38883c90d12287c50c8a0f04f204542fb88f511ca502c2e58cd92b9523d637888f48d131b1c86a86a90e220f2438993a51312284413c880f1d0e04542a690e500ba27ec2aa85b7220e281c7c88f890086331c17389b70f161db434484daa1cb4e943888279022a1c4c4c490d522fa25bc45a8a070b96502c86dcbc91a3943564f5871313d942ae50e87131445423e9d286c1143d41cea388a1c9e931b047a4446b80220104922821108d600926c1c6c10cf511ae2e58e1d022a017423582e714a111ae2e58e1d08d50ef63788482804b0ef42e5802513ed0ef610885cb0b9e360c8398975077a31544b350738b42172c2e78d8320e6172c5008f8321130b9c4d350738a9a34426c1c9e512ca3e0c158c2e7132d069602e88810c11009610885cf056216844c289e90d7615347b982110b9e0ac42d089e90a9a19940d28907130a19c424c82e7133a0bbc4aa8359004a2af408a4d01a53a27ca235c46b11a908463e185cb21b20844a7e87151b0637e470e81150f864364697953a84231f0c2e5884b1bf2387408a804121b217c402e82112a761e1c835806e8423172c020846b04221ccc486912b1b1d11ae2e5960e84231a841fc869f042216442358f9a90971f0c6fc90731c3a045486c8041248a54ec20c8787109640dca7e484b9bf2387408a953b08321e1c02086c50f5a17c40ed890d0bd2179c6ae84f709e202bc009884b1a025102839c0410d8a084c0b58816a0d7583c52c4d838b9637e402092450c0226043e190d91bf2387402093ff0d822354a7e846f2a221aec6c1506586ee306c106881716f219a48ed50618b961b04052505392de413683f89eca07b3fb42be4fff9ffe0c5a819c6270c624522817c5c5021240bc2d389dea05f25f44f0881716321c4439789dd0de233ca58cc54d0b8a2c644be500b9782388a7ffd07302253fae7f18feb1feb2bf47f9c0d11fdf15fc7f6c4a302253fae7f58fe706261a027f5c57f1fcf12945524fe38c32362457e81eb1f8f044c7dac4a30d0111c62fb84709f5325e44d688d11355024e032870b01253e9e2e78acd0786166432386450ff233f47aa820f180f02a46034f1f9002200c21c86449c8f041c4ca895d1346264468f89772446265a083c38f1e3e266c7238107134d3e7e3c3806e9e9f387408a4e4792ba26544cb8011133a3d3c2e58e4713313d3e008899d0f52202c4d28f278bee41fa78fc99512ba265c78f8011133a189c89d4f1f92ba26444ca8b61134d041e4ae89950fca041c80b897696db1f945b64f0b879e01746fe83cf13f641645084eff9dfe26ac4bc89b5136e501c7074effa772542c2088a992a4d3bee0b983b6851f0a3c1db4b6d933e2db44c84eef92220452758cefb140d3a2e4f88e8b12e53a3e4c889971dfe25da73ec0bb022939863788e0e9cb717ec5814229a27a08a2701c48b1e7d380679393549b63265c4f288dd12c9331e4fd896f1342532c4c440b58bf602d2625c96b017e27da5a9c6c5165d2cb63f2899520ae000a53dd1b52095104e2098e029397172c1bc836d0149271600687a48c8b)) (q (ReplayFast.packedGroup 6 0xf544f9898f0d76089c50685ab0a9a251441a4e7186f242f25eec3d513e6252c4c7897b044e28342d588c113c620d43198711137a365c5ee89750ba21e9440b80d31b1639ec5634bdd868e089c1ea8a0d0b562f724a5c97b07aa230441a8633174e011c4ba894b2026269a582ca0d1cf62efa4bdc3d513e623041138835160a034c4bd4d21941a2fde50b8a4519b125ee4f190d9102e41fc81f89749183089c1ea863311820174a0e8a25140228349c9897a918320d41ea863326be2304866897512962d7e03e89a692970f541138a0d106a1c442e992471c3226f2460c633106a4d7c11383d50e221a840f78b5f067a0dcc5fb83730e221a8478a837f038a4d6c04191870cfa1bbc29d88c100224d7c4a5895d12d61e6c4b941c58cfe071479f494b86fe0dcc38886a103de11344a589e71e4237d44cb494b901e2b342d087111e2a12a42a68d211296260a721c53b14e9348638886a103de34844bc8df512ed34862a684a912952fde4ba8a0d137a365c5ed4b5f8c6620d4388935f1e2a12a41ea83c320fa16844f9897516be263a56fcf990d3d089e113863315be2d761c58b6695bf1c443198835044e3c5425483d515be3d3457b880f071227cc4ba8eb5131d2b7e3888633106a089c56f86a107aa01745ae907d144a25ee4bd8a2a96bb0dfc7aa4adf8d42204483c807b1e9a3d52113c83507aa18cc388822715ee2d9c56f80d3021a285c4f18a0113e648444ba4adf906a089c3198b67226a2bdc40b80111856369441a86330e220fe41139135102e4c5457b80111856017474e48e5a0a6277220ed07f12dd0cce34f84c50b3220240ca960a844f089c41a86330e220ccc7aa86a0866720d4319871107f24a2c78a42278c662b7c20e88350e220fe434f86a1044e2ad432386451f36082c089838e844f172c56f88350c661c441fc9367022a1a840f78f4d11ca004420e833d01b60ccc1139477040e2fdc5ae8c5d137626cc79389ac98bb101418e4bf792be58c418e42278b962b7c41a86330e220fe49b381150d423d344728011083a089c6b3857d0be214643108c170cfa08d45fb897312c6257c607c0bb12b52fde5ae8c5d17631bc439e4b5d93a625f435d902e95bf2394113863307aa28ac40b8f4d00ba25ee86c8cb691cb107441a83d50c661c44472810da056202c53a8c2f153a2cac2c8810c91cb25d40e08f15131e27cc2548eb4883b20d4319871107f237041c683850b9e1074069902b1e2a1a842628f5511ca01fc88248e58c9e004c55a820f236910762e7883521c21c4441a838d00920e1431983f91e2a1a842628fa701ee547c8da422787aa18cc51289dd0022284411383850b9e40ac20e8a22844f0f5451289dd106a1c441e4896f044e26844728a23185e343c2018fab022923960088e8712f5089e4b789dd06da0e0c4c482d30a860ba4113483587aa18cc3888f9111ca42ac4058a75185e1e9c2018adf0e262d745d88f1f0c8a0454218958b224e44841c1883497632d7456f871307aa3e4438888e5215630bc201863310161e9c5038bb100f62b641c4911497630f547c88adf0e262d74789896f0e2223948558a750c4a2ec45df4b5d95be0f547c888e50c6642ac40587a50022173c2e88e4321a92b7e1ea8f910e2223948558a750c4a18cc40587a50022283c56f85d122320b2486a4adf87aa3e4447286332156202c3888c2f08061e9c4b68adf224e2d741c1911e96bb25b41ea8f910022283c38888e52156202c5ae82ef1e3e26d468d8a0496bb0f547c887110c662394855880b0f4e2b7c617840324a92b7e19e8c2f080629d456c8431071226d432290b7130d23961ea8f91002218cc38887c315be2d745fb82790f8a239408a4b5d87aa3e440088adf0c661c4c5ae8c0f1a42017473887c5282539c65ae8713224e18cc1ea8f91181e34840088f0b1a3a4b8c7384d21a17a45f41c683792bed2d761ea8f9100222b7c38883c904f2449c5ae83d51f221c4c00886331a4225bc1c292e3217a39c672189ec9a431c441ea8f9104f2449c008871315be4132607c71312de0f547c8801115be303c8269126981f0f547c8801115be18cc38882790f8a436c08a4bf79432449c1ea8f9100221c4c3788adf0792325c68e873d05d227225f0c05d1bb92d7664b8d1c95bf3a1c2fb8713141d233e64b8c631d0d10761e48a53119e34744ae89952172506420e8976919f17dc08492b9079217dc467897b9342325c4ee48cf8eee32da3e2c37f20f91dc64bd811487ab1f94319877107aa1f14a8890bd0ba21e9442ec38b102d1f1638a8633119e281c3e287ab0e2a1dc4511885d119e281c1ea87c515be26241c583791f4a549c5214adf8fca18cc5ae8fbc919f1c5442e898907aa1dc451193970fca18cc97185cf1b823ef44db90390cb23e9242ec3d50c660e345b383d50e2a281c42087c58ac21c543b885a12b2e303c3e243d58e2a1dc451187e510ba3ef492c87210e460f244679511181e16ec6908c9515be0f541e986fb14f92b7e7bd88711e9e2842467c7e524b2233c38a8989272e1c4478a84a92b2e2ec42e2894b8d7639c2467c7e510ba3ef492c87150ee2288c4a588cf121e1c843918633079236dc50395970c622b6c050485d8e2a4e5c319871110ba26246718f1503d2122c03e8ab290bb1f9492c95970d76010c42e42cf8d76) (q (ReplayFast.packedGroup 6 0x1f0c40b9134927b07149aa4877941a1dc650f804119f118f6024863d00b63c0c4f98085141a205c3b88a1f10ee33e23b8c63d065e012402d86598ba2078231ece710d82021495b85d115a228ac1779317034b033c81e4085809202142e7863d140206946e090eb18da12ec6118e4d11be063429d8fdd09920f5c32782ef003a21ac88b832f0e0a085a0d2c049010a18f450091770b9e1964515832f0d96397c1028d81034904ee5e0813a8cb302142e78771127a19644f1493d8ee2021422687c30b9e43823b8d3190f860124042863d140245dc93f89a70b021dc449e89e3192e17c475490e31ace2d4608c8d56927b1f0c50085cf26c20cbc055931509463f147268a7718e11dc61e4915701564c545a882728c7b02142b0863d145643643b889e3127a38748ab8c97134e205c633493d8ee2278c2b0863d21b228ac02e8779960604523b8c085071615844f9854d0c7a436451585b70ac2173c1e18041142e24f40588d928c7b1584197863d148a38742e480408c7b02142b089f30a9a0cbc02e85b70b9e081436080410ef2389c0d2c2050d821c0431e408598023b1c042881104520cba042cc01140225d45158f0b137a02143b88e1d1591021660089a71dee285c78590d9145627cc4ba85c5034a124c0428f118d822962042c32f131e1aec4de834d0086287c04281f91ae61a02785cc0121b2422451582ef0463045420482309def41ac0204ec7980225d44f189f3065e0404690d0d920fd30064c789f312ea010c2e285cb180234842cd80db1d8e21844f14ec7a3ce172c2b08acf06e6204451589f30a9a18942e285811d52196a690cc01074e25d44f9898f143e1ad46904c0192ea27cc60084a91d8e263c50f86b51ce93b1e2e58acd07860cbc08081e11d0f0dfc40b4c018b9627cc4ba85c5131e479c2cd8197230a15f424986bb1801348602185c51ded07864d386c103c20f0a631c4a3262929fe4de8a0d14fe28347e589bc98233adc08a4be5a33e53e258cc6e70dd614e427d4ae193b622e645c91fa87ab1c441ea8f110d3d29b670e9156920b2c4c50148c193a641244d646559b2e1fb2224c4111c450cbe1978a010caa230422489f3131e1aec1138a25196628aa224c6c71b6e283403e844891830cbc5008655118227cc5128a2b0de2089c1e489a7277a1ddc3e385f11d8e24144c786c71b6e283422490a11b7a462c2bf48c1944a0cbc32a8a2b0de2089c460898f13e6241635d86da91830cbc32a8a2b140228945d393c48cab28040698655143e2304482898f1ac629b2482ca25143e034c113890514db28346c58e7b22e627ca482ca1f0cce4ba450f86af043a17440249007137a43ac63484bb1c9a3f72460ca250caa287c0698a01044e25d4536898f120a27cc4608ac6920b034c4ba8a6d120a263a536cd6313e628346c58f32920b22d44f948c1943e2e8c56895851379195650086c101a6089c32a89e3118236dc5d389f3141a39ec9be42b796a62bac15b81a29183263c56389f28cab034c4088ad726be3d343d28a0d1b1639ec2d08904865f2894460832f2a8a28945368a1f0cce15843bc805d044e27cc57086ad0382263c58c8655200e26f258cc3c915b2418a536c561148a089c4f98be5163225d483f89e310222bcc5364be58ac2348258cc9f328324ba44c78ac791a2278a4a2c4931b050cbe51292ab065d23062b0805d07921b043638a1f278e01043bc8a45268223044d390630caa204476f93b68cab29144f989e3195e1952460c6c100821de450f805d144a0f246bf82e71379195683f8654906b37e465b432f8022034c515431192ea16bc48242f794ea1084617422791821c443198835044e25145f2801105ee279c75f89d70622266c58c907f12d10c464eb8a0b0792233a17bc3110e2218cc41a8227128a0cbc5f2801105ee27c44dd861b0b561e345634b19870a42f458c42f785ee20d44a2832f002230444f689e90de2374402e8777174e06244cb4c118e2220d44608945002218cc1138be518220bdc19c8e87163130464ec89d30dba336217bc31111821c443198835044e25141978be5002220e417b858913b10bde46089450022089c3888633106a2f9417b897b93e2186c9d942f7808e0c444608633106a089c4a2832f00220f2441c88cf05ee30444b5897b20262612608c7110c6620d411388c1128a0cbc5f283110022162441c431191821c443198835044e25141978be500220f543af8c831b6630442ad89d9142a2844743896b0622318c75ac2e913393a1e50886f113d215345d38329130930465038a0b1d7e32da5f2ca75185e0664a54864a97bb16844f4896b182227625b7c9e712d230444eb4b2593561a9660889ac865f251441a86330e220cbc11386a5128a004458ccc2b16322c945088cd9140d2c96615805d196e282c66c8a14963327b44f28be513e11a964a280111182089c41a86330e2239c419786a513a625944f389e913e216bc0d48b248d4b23043888633106a25141978e7116a6004411386a516de25a44b585898b561622352c8c112c623044be86bb106a1c4458c432f94ea30bc405843d03321e9c009832f0a761a925b7c5c50a9a1c4441a8b530022089c0d4897b1306261456fc6270cc525ee2e2854d106a1c445b7494b8d762b7a4a2c3d50c6627cc4bd894b131e2f7473889750086) (ReplayFast.packedGroup 6 0x1b1402385611746172c0d1920b137a365c0f78bda80b306e402b87710d8a19642e880470b960e0c19781db05d2068c042811300b229ba0dcc0570ee219645af877100ae0e24362907914561ddc12b87710cb20cbc02b83890d8a41e42e581b91b0619f425182331e55095e3b8865900ae0e2436285d1008e25d42b08ba30b962bac12c8257137a365c0f780e7128a374c4d3494583d2015a3b8c659065e287c4f986ad0a9a15845d184b50b42015c36380ab1bde19ea32cc6590ee2173c52d47718cb2015c944804700ae19641c48a2b0d8e28944d3832f05ce32b49278f9c8cb329b44e885cf141a27cc500805d0b42015c3b88a25145619641978e1d0e0229144a2877a93a327442ea4a6d934e27cc53685cf141a2fdc02b805900823874362832f2c6e044c537c4f909562c3a536c9f31402015c4ba902700822c2c68049d192ea27cc02b89d1137a4914020902693a325d44f181a9179e274470e8a451a01298e51285d112ea26f41a1856117461ddc4f183cf14de0cbc0a48dcb04e528963e18a6d21b2289452d9342944b1f0c86c86c7259639dc564498f9226234c53148cda46215fa210d4a90841217e2518d8e882f200cb1e873517f10b7e3c489da82d711ec16f8029010601fc58f40598be2004402c8417145605ac42f8057243e0cbc0a48f9d0cf615c4754485f882e00445148a2b144a1a0e42f936882d7004420b8a251c4e1b04361816a882f016400886151c222bf420b8e2705ce360c36182ef1619016600889bd00b2287c7138b471456183c54386150d06017402081e7145223344c74e27802203c47298056968f004402c8a1f168e389c020832f235e05240f382729c4f00443e18a2514524d1c52a4b4780221f0c512805702d7263c514934716d50166008816b158e004402b86c720be205c1978465226a052402c416b80222d1c7348e2700ae1b1c03e816b14b539a6708920c968f00447348b470c1e46bc69580570d8e0e2402382d6968f00444d38e6912ea17c450085bb1cee4f545a34e77802228ac6958e1d046139a600889a71cd2015c5148773131e1ae49b74e69802239a43078ba71a5539a673480110d86417c5158a291402289490a4e698d8600449658a5a9ca71b1c07846839c222bf43414a258022394c0a48e771ca6004451289a71cd21e3c0d681490dde417c95d8a2b0ee6426a729c011144a269c73485f104e6079c54391af14563aa47298a289d53004470e93d29cef0cbc5144e6980ae263c1ad8a28944b0cf40088a251cd207ac0f48a8700ae34aa734ce69062d289619e8011144a28a402b86c70f4e056c2b980410576417c197924f102d2896008878f144a07ac5438d2a944b05d42f8801104e6052457e942b144939a601782729cbf15dc2b8903c9ca71e3c713c0111a5538468118417950e00443078a0100ba417c06a8057131e269c514835b082d0e5e1cb8f710bd9364e2a286290cb52d1e514805d168e26f26c5c4ab0c96179a6c0c67b05321c3a695d3471a4328a467dcb9b13e52b1e4f98ac7268e28a45cdc6b721dd2b1e40c8a2919f627cc4f1913d1a422e6c9d28cef14023f8c2bf80d1158e2bf4695898e9737170c17d8b9b23ed34866778a011fc6129472942f98c5a0be267dca29134e528c3b9885f0f2933e6abb87da875b13c4383861307592f9e4c2899d17ce271a4e2c01d16311d1630787e089fb4c243bb92c8898f52bca7c4235852e05cc03341d984e613ac6c781d90022072405480e10afa205c4e241d98b9607647ba82732c8e13dc27584c70ba2045427880111d56365c11a864d1d92467c72381eb03c613f2326c1df03ce13f60338b1128ad08d6139964709ee13ac008864d0c9621a437387450d8244d43518a73046a0e3a0ecc5d104e6591c27884eb0ac2004440b87a10c1e08e4ae287e10c4a19346c788b10dce1c4467c84fd03b133e65e087f298032c4491887811f6118e631c87ec960338745cc4a7fa2ae387420446398fde18e473b487793563ebc71143119a3228420ded4d90e02242433d93bf0dd502165068e7b1b160c4202bc1bd134e263c042805710ee0dfc4ba89f314fe1b041e1832f1602175253fca0d116a287a43bc1bd134e015c4ba89f3010a263c4f188771802287c1738a7e98031b041978d2116032c0465f4877865e06f44d382e9010a1c0432c8b0124ba1b041738f3a8cb30cbc4f985c910ed18f670e8e11008106f619781bd14561c0431e41bd837a1bbc31ec05712ea27cc0428a0d0b56263c35d854d116a3dcc4a28a1e837b1ddc3e182fb13e6263c35d8cfb0db605243888f5104e5015e31e89bd180206244d3898f068202144f98a0d0b560cbc35d854d037a196450f81f9096a015c67c8def0d0133e64c789e305a61aec1154659865e18f460081890cb1088e2bd8579019a29c48e141bd8c7a30040c4832f23ae28ac4de89a7131e0d040428d9724fe1ddc1c585d10786088c98a84a30afa06f43404c01810a18f44f98c01065e21dc11089f310ee205c6f24c01810a296e5008a0d13e60cbc2a68a5b21b221dc3608c551cf638740a4918f1b0518f604289f30c7a28046008cf9140228344f9832f0a9a296c86c86c118aa39ec70e88d494db29b47344a5ba7aa296a600c63d140202144f98c0119f34cc450f4c018c7a0cbc1bc8c011456088636082209803)))) (q (q (ReplayFast.packedGroup 6 0x251c1068a250d4d035635b8936810b03544a78a450312249c034806b009a01b4025804f010a2f0c046808901aa253c359822f03f208ca0c4c0d50c66253a08cc2e7124d0356042893701aa24ec02089430b6e17cc33840d5926e01a4035804d00da012c02780851786072c4a986af043a023404781190312247c45a8257127e172c63c893320fe17c46b3875501aa0344ab38226831301242e8805b031220445914257926e072c4a9806900d60134036804b009e02145e188b5069a0d7c49f892b15a624ca08cc9270b4a0874024893700d201ac026806d0096013c0428bc30396254c35781190b5624fc97484bb04ae24aa25dc5d118d212ec26dc18d12390466034806b009a01b4025804f010a2f0c357958d0ba224dc034806b009a01b4025804f010a2f0c0e589530d5e022404792e912663c3c26d84930952411c2cd8c6d023224ac3d48d651016255a2d2c93700d201ac026806d0096013c0428bc30d5e247c2e288b5127e172c32c432f80ba3d9449d41cb80d201ac026806d0096013c0428bc30d5e072c76889568397072c49387c3043a1f9483785f70ce224dc024832e8397087449b806900d60134036804b009e02145e186af04ae24ac2e385a5127632bc0e545a580d201ac026806d0096013c0428bc30d5e24dc2d2893f0b5655422d2c06900d60134036804b009e02145e186af04ae24ac2e385a50116023c8758c230af218942f886608b8f01a4035804d00da012c027808517861abc2d2893705f6022c48f85c71276171432ccf0f1cf256322e3c0bf1e811696042808901161684ac685cf0b96247c49d83591ad1095e034806b009a01b4025804f010a2f0c0468089068259020e5c93f0b4a5542042c0850396253c2e3821d0116023c12b81c90d823cfc0f6867900ca0184536895301a6253435c89430be219644ab46b99016127212bc2570397072c2e38927043a1dcc35c931e8397072c4a789750b8e249c0e5894f0ee6296a0e5c1cb125e247c42386c1126e17147c781d10cfe124c787492f871624dc35d85c703960874046808907861b042e78ffb045d171e04285c7129e287c49b45c785ce24ac174892f0396023404585c7150e24ca2e3c5c706fa25d4173892b05d224bc026806d009e01ac0258069010a29f4531895307de29bc201841912ae45c4406930694df01cc046808f07de29bc60587dc94df203481b89568b8f0b9c49582e9125e0134036804f00d6012c034808514fa171c536895314de253c0398abf126620344ab8419206d2afe174892f05ce24ac0e5808d01162a1e202845a94df034c408880b128624cc4ab8787002929b6026806d009e01ac0258069010a29f4046808f14da089c3a8c6f10ea5171e3a8894f0b8e25d40e587988b8f253c2e3891e94db253c531c76f12ea296e0e5939c8ea30134036804f00d6012c034808514fa0234047822714b6211c3a84a5b8dde1bc44a986c11f29072e0e5892705ce24ac52d834d123d296e0e5892705ce24ac1a38933148a253c19e8085009a01b4027806b009601a453e821d0312017449d9135102244244a941cb948a253c1a9893314b620440e5895294b729144a7833d226929161ad834f0466249a512c4a909b624da50fc2270d7633fa506c93313a30f3ca7b49458bee1992319c77313a1072e042894512660d041ac892b123e370449f81cb12764d7c8be86331a8a255a0e5c5a3039525161e7835329ed095e4a78085044e0234047875319fe1bbc354867c81ab0ee41f794f71265021606a895304ae02144a28847141a253c3b78fc9260528361bf87c50f5608462d089571dea19c43188211127d251606a8953126625144a7876f06c227469ce89758d7a24da4a2c0d512a60214499821d0092251449d805b123e0d7ca7b83bf05d224ba4a2c21d01aa254c0428049126e0cbc0e548478d7624da0e5c6010ce102160e5808504ae023404788470cfa1c44459c6ef0ea5211e04282570cfa05248db86ec8397095c42381cb0d41211e04282571c41072e12b9601010a08740e5821505de072c63e8274810b249c10e8909010a03544a98257011a023c423894f1b06071437786a10e221d4a042c67901aa254c10e88b30022021453c8d8f262a24ac4978787233d22ce37386eb0e6242ca423c77706b62daa06ac25720ee03544998811101a253c4ab86b9108e38a4493484787de158c7f18c651275035612b87010cf6113442380d507ed1f3ea6c80d50e0219ecb23850f2742362455242398f9e08e2423c21d04ae1dc483b81bd002220623b8c7710e0219eca6c82e917762cc23b8c70129b206f448486e714f21ccc4598d8f230d19663158660865f16dc2e285ab1276247c7b4893e85ab130c3538597190e166a12bc6c1129e1aa412b892706b62afc49b85c3129d095e360894f126e095c2e18b77129d095e360894f069e08ce173892a83c3380ca8d41b985460b520d1c76f1e8502163e180599a56015e02b8059065e02140d190ed03c1068e042832f00ae287c0d18a0d0d8e02ac33d89f309261ab467b41a3810a015c3638db6810b016402b884112ea0214500805900ae211c94c408580b2015c0ad89a680b301644d386590ba225d40dc89e3035227cc2e580570a9a02143d08377160a3dd45318a2a810b1dc402b832f03b619642e889750372278c02c89a706aa) (q (ReplayFast.packedGroup 6 0x1ac43c942bf92262e6c47d4233857e08cc48988fb0b861d2a15fc23312261ac447d42578a761ff4264423384ae23ac119891b0022202c4078907122e465447b42338f0608cc4738035006e0b1212bc257122e202c40882e9123623dc8b088f284af095c17b891b0f0617c408c89030d0a17dc300890711fe12e415f42f7802217dc483425784ae1e0c48d880f05ee23dc471907f11f5095e11988e7006a00c412b891b101e23dc35782f70a06238a17bc23311ce1abc08c890311f6012455788ff0b6e1d2a162c71b0669095e08c89030d0a095c48380410b960afc25c879f204646bc2f281aa857f046448185cb006a00cc57b8b3d067a0dfc477832511ed095e3d68c7a849f412447b42338232240c0e089170466246c3c18685049e23fc02089070bf618ac62a88fa849f1b1c2e58af7243e0432119c1191206070448b86850022203c48388f70f6217dc0ed8211992e23aa0edc2e72271046608c89070ab61e2401980370c4e163a08cc011123618c43c48033006e16342d588fa821b0cf486540fb915a286c6bf8a2081d7017450e82bf2761038672487bf1429023e72a805680d704546978d7b0fd901a65808638809b0134362872f0d42081c0ed804e809b01a4362872f03b643345a986a1040e01343f28ba7190601ac0088c2b0d3e12a4a6a8e1505d243e406486ef01c2023c16240e19416186c7a589ba81ab24e433f408f8d8a00443978069174e01ac6158e150d3e43e406486ef00ba3292046c62719b203ec2c2408b8c4e27a2034c6c50e5e01ac0ed90cd16a61a84103804d002201a474080690d8a1cbc8668b530d4207bc0ed8207009a004404589d9140626cc69e81151bea3ad2045c0690d8a1cbc8668b530d42076c103804d011635ec4d589b10bee3502045c0690d8a1cbc0ed90cd16a61a84103804d0116346c4eb408b80d21b1439790cd16a61a840ed8207009a17dc68d8085a0fe279a036c5c513cd01a6362872f219a2d4c34f84a90d42076c103804d00d60044034896312d225ac4b985f700da325c4ae406d92be1e344b5855b095243b42d0858a80d301a44b587b112e501a60348a0b0c3626ec07385af178d01ae34f8e4305ed01a63b487610f62280c4b585af0b15013e39786a10d3e004474f91b721f21b9c0328920809b1cbc34f8011021a0fe4322921d251a0ccc54b84450b9e04545398c2b04b61ecc9f88c951e89012e3229274805b03ac49f806900d60134036804b009e02345e1802d1aa624da016d06f005a254c075893f00d201ac026806d0096013c0469181178500b6016894f023202144a193d501a6183c7ba808b123e421c2e88df3238a1f54070822322b20312042c0eb127e021448f85af01a9021608c802d129e0214491838d0ba208444ab88d9011d0846016894f02321744042892310163fe2047c06900d60134036804b009e02347688bc2811703ac49f808b011e08ca075c08d005a253c042892304220e0c1c68927123e03ac4a98d6300820cbc4a140eb810a248c016894f04220e0c493833d01d62832108c02d129e0214491811902471b1c57b4119811a00b44a7893b0082250c2f98257126d03ae016894f010a248c1c480eb2152255a075c0eb12a60214491802d129e0e243f2802d129e021449182111b5903ae0428923005a253c6b193d525d224ec4a1891f11d224da046c1230fca0214491802d129e1b14046895301d6249c1088ae281d700b44a78085124603ac495888b024602344a987e5042103ae046895302461f940428923005a253c07589330712084481a40eb824602344a9808b08220cfc599408d810a248c016894f011a40d42d0808b011e046449f80eb0cc504660428923005a07044a7408d82460214491802d129e0234045833d07120ddc49981191255048e0428923005a253c362808b011e255c837812312a6202c97b8c19123e249c1978f4d127e08ce0758bbe8247048c4998233005a253c0428923067a0e0c4e88926846724dc83789570bee08cc127893b04af022c04785b70cc9093e016894f20de021449186c5174e2bdc48f893f1a362d4c4954233811a01b40358069009e012c047804d0e221cbc3a88a7c8247255c016894f010a433449141198822116a016c08b011e00b4075811900ba1dbc3b98bbf12a6249c48f8089819e072a016c9370b8600b4044808b127e048c02e876f0ee6254c4938fe324ee247c8ae81cb9fc63fba08cc5ad0231062629d83d681d7189c318906e81ab022c0478ade805b00b44998357124e0d2c119402d867a0214491818912a600b440689571f920354495834506a2249c48f81cb0e3651644a340d581aa03aa0c4c76f02473f2408c402d805a0fbc493834504ae24aa016c085124600b416e87df1b12017449d85b902330354981402d867a0214491802d12560d141a88927123e0fbc23b847f02320c5c09182eb049e4af4ae34119810a07a4491402d805a247c1ae8118805b022c04785a5005a24fc2d6866281d7062467f402d810a248c2e38957005a31a402e8c93126d00b604289230b8e255c19e80eb010a248c07c802d121a28c44a140eb81f200b423b80eb0a2e0c9c6c7853b1db9171e2178ccf100603ac29f9431186221aa12bc2570b4b189466789570c562eac4a142579f923bd20e5c9370d6e33fa0c4c711010a248c044808f0e36) (ReplayFast.packedGroup 6 0x25722eec9a118c2269a157c7dd09be139c2ee805d094a145c2518b710d52363c15745dd80ba1f6c9d38d888a0b0c5434044e789ce0172243c4df00ba121c273cfe309ce12de02e8fe30a09121e26f81630c4e1dcc24384b7134e177438886e51f7917763ac8d48896f12dc299c05d0a53203456a87dd0a4b185c28b44b78ebe1d642c284a90ee614cc3b9875f096e267a243c4df00ba1d7c0b186270eb216142548f17090e14a43b98afd0e16177428b83e9132a264c29985248bbb1dcc38089a115fa1d7c0b186270eb2161425485dd1112269a2eec77300ba18642c087df101a4c24299c5330ae71adc4cb45338f1e4b743cc912512511496455899f1042363c4c8450595fa3fcc02e4463819a05e2140c1970a9d058e3b984df02c60a04231805d0c1e17b42f386250956139c28284a50a3e3ec4a5385330a12173432545058022269c02e860f0e8a1d6497891c51029139e02e8aa5094a139a231c28102c61dcc26f899d08c6139e02e8fe30afe034434081eb03c6019c03c851f1e2e14c404b446382c61dcc4ce828100ba3f8c7f3428182c61dcc02e8281133a0a867f18ff485031dbc3c784df00ba183c2f385ed15fa05240b384570afe0616251877c82c71dbc50a84df02c606143b7814914460044a86878f00224d1c3ad8aa8830b01743c79337030a46bc0f58272830b179c0b186250f1e00449a387590eb61fc20b1c78f00224d1c3b7933705d20b9c9e840018d5600043da871b0f0614943f640018f06318435582a11292061431988870d661dbc3da871b1a6e51946ef87c702c60a0428285dd0b1e000427342a18e361d3c1508bee886b089c76744278e22174c9cb4401944226841a289b6851f09b4a1a419591da06540f981ad94f23e1c13691ae832b128c00e8427032a054417481ad0802515a0d6c299035a0a3a200c01d00fe46bc13b84ab0afe406c27691c502e64724200442782a201fc17a8427235e515c2558c630afe23b427684f900ce09dc0b9901a884f318c17a8151084e0ba414c86c7051f0254340829b051d109e008805702a2100c0cc8435088a17a414c8d970d82517cacc83c9277106560a8819928ae318c14c80f103320544a2b846318c60a640d6857d086a109c1748195031615cca1785d68ae72bbc261931488c7054421a8427033217a4a2b82e90ae615dc14c8463035a01241c895a888c705442f4861122ca4c521d6c0f908c646921cbc3991085054e86287d50fae47141d6867b072e12840a94843939a43143ea87d700224aba37cc01100ba4cdc30792ae8def1be437b858c907f2824a5886270022284a11fcecb131608fc4dc42839336156c4ce422f9e5e1b1c114422d8c2e362428b870d0fb902d60fc8043069a08b41178dbf050602d23a5c74b0b1920ee4b389f51f96279241bc6590b1920ce4198a030f6e477a419c8330e3607e471691bb222120ce4a08984805b00b44c74031805a00c4842482b805a307a1e0c031005a0f02414c031005a323205ac031005a02d2295c031005a14aa412c031005a3ee20fbc031005a07da005c0310015208e018802d15752086016803122851056016803108290506018802d02810286018802d014112c6018802d096120760188bd48ffb00c44284547806200b42a342a5806200b41524793806220823a8c03110491d2e018881c8d6700c40168a608ce300c401688428cb300b4018883e8c6700c4016882a80e300c401680708b8f00b441445ad805a20ea029c02d00a5169601688368b1f00b4411458d805a20ca2c3c02d1535131e26381148a0740cc4eb445b925a045219acc5f00ad0cce9ea8df317d90cbe4c689bb1ade2872193c19328610c961e4913d01c10bde2f88c76852b26bc4e188c5125903860708d9c826706c407b8132849f00642cd410d87de0ad40868b54846701741198b6b130508ce02e8935273a37a44c042118f5a40b208cc6ef1ba1043623f8295056900de0f58e5f0d0100c6018891311f6170c35b874a80671c346c487de806323ec0188903006600dc2d5810d12360044483855b0c4e161a086c031120616ac0198037156100d61c283c30d822da48098ce31f3a07a4a2c82e9024e4e8428d919b01aa205c929870e806308cc01a837311ee04644858dc111c6491447388fb006200cc2e28860806b04644858035122e1344473810d159a23ec2d086bb0e95043601a8917021a241c477880b1022093c48d403591de08cc19e803512361e1c865403591de0434483803511d61ddc108803f1bba243a108c2f711de043448387b1042200d6119833d006a00cc1bf88f705d2317447942bf87062962086c8ef0022246c3c3810d0467046448586c1006a00cc57b8233120e004470e891b11e60afc7df88ee857f046448586c115ee08cc4838e1d0786235423580d3122d08ce08c890b07861b045b388e315ee23fc02e85a111f608cc2f985550232242c7c1856711d6124c67186bb11cd08ce08c890b078616843a54211842223da08cc119120608cc15f83250f1623bc7d088e320f623ec47385c50d6a1d2a192c11912060afc11983250d523d3447f803100661e9c3d288fb067a16842e786b511c6239c4138ebb11d50c9608c8903057e08cc3428035006e1e4c333890f06ce1a5438882c50e36246a162c80310024c8c32242bf922601cc15f875d11f6))) (q (ReplayFast.packedGroup 6 0x1741548a21060f137c3ac88ff18c103765108619090213946008a128147021c3c08afd02ba058c15488d30b4a1c04510826304c20e6402e86190e1a137c3af83070ea2445c2bf8a13016203340188141014603744b848a38f02021c57e805d0c32058c154870114421c3438582af11a61aa47ba91c11426273427284e11146128c33c89ef0d5a1aec50d898b1156240c18391c1139a01743ad87df0efa0ee428b89b9287a277a481d1c1139a017410387df0a2e240c42392470e7615ec3be90b10b9a526a481c9df0eb228a421a8ce09157017430c911a9147021c02e878115fa186488d8781010e2bf402e86190afd1f560ef88aa8f03058c154805d010e1e046c486a90cfa27bc0f387d48f03021c354805d0f021f848e284a50cf51e0604386a909be1e04b2394d88f0301740438163055228843f083b90d5219f433d89ef094a253428b829702d21e0450984e109ca058c15489df00ba128c4e688d3010e1d6c35d898b03be1df44dc840510430e6c183c25f04c62082157c2af010d0aa604384df09ce228c08a805d010e240c1548057120e358c26f875907560c1a451c05d010e1aa448182a900ae358c26f87590eb60eac73d84d30d4b089c3f644d380ba1c04221cc630cf50eae02e860f01a612ac2f683ab0ac50aa60438903120e4a2402e8b891ac61aa4008880b20561f8c3d3907b21ba0cf408a8e9509a62bf4329815d00fe05ec54e87411aba3cac0f7875f0b42242c3ac82a9088635ea329c64b0026502440244d380ba1f6c6c485710ca50aa63af85a11216134c15486a512bd0aa61dd8405179e387c22a82a91e26228c4b582d10061242e5d0899089a716843af8759117e257c4d881a90cc6134c4d64907a51201745c48d630ebe258c4eb850313a6171435689db120e015c405907b1de1241e02e8b8912c61d7c7ac8ef09207017404386a9120620447a687a523d64d540e284a50ae2145c3ef490380ba021c35487590eb6240c8f58771044e034c483913515ee023e405808e8b6b04542058fb70b69241e02e838f120e172c195c32b26a9241e02e87a510be2d8a481c05d120e240c471c8e312f9241e3548e7112f21aec4d6490380ba021c35485d12056015c3ad841123d61dc41138e2291ff18943158c21142523ee2618f1691ef033c1c081e91ffd1f5635d898a810f058c04387d5115730d44c547d58faa021c99e805d1156338c25180870faa044c99e48ab82c6021c436c9ef0d5a286a043c05d10da2e24455808691b30b9ca0b44d389a61612043c86d0faa137c46c877700ba1aa404389a71712265c3bb8011133a17dc4ae907f132923ce02e8b8912ba06a4915865e810f26543f28db5102e266c83d80871321236602e8b890eee1aa43af838922062bdc2d088eb132e2574356899f11de264446c899a91df01741c48af711d6266c85480571712011c88185a1184a08341778aa705ba217c88b908d033e2672475cb891157011c230825290db1f543bb86a909be017445585cb10da47ac42188ed11de23ac4c148ef8f8a351402b48ed80ba1c4411386a1197e0ba4030912291d71aec4f348e9933625744c888d9a4562a32436c05d115617443ea877711b2015c42188e910da25fa474c01100ba17442e5875f05ce1aec41c89e691b322ac46c87d491cf279c35a8a0491b31f9402e85d10b961ddc3548843102e589c46c897d12b625e45b0898291c71aec4e948d980ba1744354877710861f9440b96271a761aec4bf89ad13a60b4c1748c1113a522ae35487ab0f4a1f543bb8843167a0e141bf881710da25fc4d689d3110f0ba473e486d80221aec2a6897d12b626140d485c51289210e4bb86bb132d1f563ea886d14391f560b18a270d52210c3ea885180ba137c0b18a27134a21448818acd1712205c4f08163144e222c4dd805d002210fc4438a0b26ca43242619367179e273a443c58112f5214602e8b8912e616842e58a0b10a226ec4308011219a25ea430ca0b0ebe3a92428c05d1712172c50580470b420ddc5a9820d224a3d7429e82ef10be4a040f383d72332445c8468a2b033e2852423c20726b9210e02e84610fab263435d89f088c307a4876838319c615d47ff41638ede058c4f886b702c61dbc3ea8973108626ec23089f08fab1dbc0b1884313761e3c99b805d019e211c19e834f0faa3ffa423c1630ede34344f8484382c61e3c1739336887b10f47534821894a128c033809902ba1d2a3eac1e9131918ce4c690071375121e0688e9b00cd0bdeb238680855f137c27341638ee61e3c02e81630b863f8473189971fc649da0b1c2af0ee6121c26f816309ce266c02e89970c660bdc31587d5134d177602e946f0dca1bac06487351162073c2b18d8905163d8c2518b3f0ae22c9c2cd42f78ee6137c27389970c6617744d0946f0dd61dcc4d0899711620bdc2b145dd8ee6137c27387590d9617743b984df090e139c4cb8633055e266c02e87d58a662d2476689950f1e0cf41b18929248a257407c8c6d04ae31a2319c2af0ee6121c26f816309ce266c3c7805d0eb21bbc57e87010fa605744d084e309c21adc31985dd101a26543cc833d06c624a44ae8c6d1fb6419c29d8c688c6722ac315862d134e20344ca882323d90abe3b9848709be139c1578afd132e1dcc35b805d0c32266c3ef817307e615ec4ca85cd2326) (q (ReplayFast.packedGroup 6 0xaa42ed82e11442262c04382f5139a0e541c080a301024cdc0c292410a650e560b1808101460bd44e6801d00ba4cdc3be89b90bb60b8451484351a5d0e064ef82d307422342154c08102c6028c027805d266e1b0c154861915fa176c170898b13460e04514853313be1df498a89b918062732154c16309be01743af87591e2e23ec25482a914110e060b184df00ba1d643ad843511fe1fb2170c1630102013c05186c3131627bc4d1933709be017438083090dd60324372946f094a128c514869907020e542b185f10c060b821cac517238a277c78e89cc870317049f4430d80ba1f7429287da8147013c36084df00ba028c9a88f170225028e18685d701450c36051805d0ba2173418680cf1fdd0c360b189ef107e429c50441e587de38ec3f0417b87020792051c1630102013c4f786c31316028c4b880431c8a0b9c6f089b914120d340738d4f207a0172051c1a500b90206360804f8102028c26f805d08c2081c024825105d20bac08984a3053219fc88b83130afe468c0bd80570e5e013cb0086ec82f7137c3f28e7b11da05ea14ec05d02260c345274251a2ee08d62e58de081030204051808709be017411a84e300220a7402b8f4d0b9623ec9b2825101ca43246c791af09520a64249839519fa1c4408a805d08ca205c148935f0bc227c44b985c51ad917863ac8fcc872b017447d81cd0d3a2c9c48a8ab5044e18940bd429d8102017411a84e30022028c3af829d072a2e24106846510a216843bb88e889c728543bb899c853b02043519497046a137c02e935510a21ddc4ce8d8b235e4d6c14c4235853a08d49aa8235053a0e5602e81c509460abc6c7910487231cc437642af810601fcb1a423589be028c040829d0bb601742e588fb1b1e08d40e691050152580480f8e6b00c2305c143867c846b017426f808111f6028c6c793651e9a176c67e823500fe1cec3278817156a4d7c2a74235814633f438884df04a20a742ed8759046a4fec02b429d8102028c02e8b8909be21443bb85f712ba0a742e5910325490a764cd85af1a3623cc4c888ef13290a464c6877712ed094602e85cb11f64d9a11ac05d1e9a172c57b88fb0096203c6c7838e82f71d643ad87ed00ad05e67a68d6315ee20441c741358fa63964538412d8fc20a746c44085810a25a2047c083220a525a040c05d011e128c3be84a5014604b42e880811cb22532040c05d171201242e887a526be128c30c8d890aee1f4c0948b272306301c825808126b504b602e808f09461df426f84e7014604b430c8d890ae22bf43d287ab0cfa20440f3838e825b017404784a5014625340968811175104b602e808f09461df426f84e7014604b46b1838f15ed04b626f84e700ba023c251877d094a25340ae80a31b7a0eac79581ef039a04d43778701044e04543ad812d10163a54329817b010e1ebc2b28087117e22bc4db89b309c2138c411874e826b0174252894d00c20eac3ad91510d7204b602b8e7b1105023e26f80a3075601743ac875b0cf60a6433f870b0e02362411390e30afe08d404787de81470174128933701460a646c4867b15fa137c2bf8e4d02f2037606688fb0bad028e0b180a313be09444d1933700ba1294251877d137203742bb894d1b7a01840b99231139a158c3ef81c9077604b436640dd82c604d44f7808701ba07340e486a10cfa060e3888c8a81bb058c4dc80a313be094402e8dbd139a10144d183bb094a4cdc4a680610946234c26f875b015e17b4509818329b203720c1c1631372028c4ef89cd080a09444d183bb00ba129499b894d00c2234c26f875b0cf2454406eca2101ba1384410413582c6094402e84a30146277c4d193370c3236242b88afd1b7a1df433e8129139a26e40f38b27080a0e4402481350305028e0b18251266e137c02e80a311f61df498a89b9139a05e42528517030a183c30c8d890aee15c457e867d025214cc0f38291164e01242cc8421055e52a479e42af872a11d20c2c1630ac61f7c510880d0e5628a20bcc05d0cf60a6433f8afd1b12072446640a382c6094405193371412017426f81850cf60a6457e87011b120fcc51082ef0fbe445c4068a13111228a2051d33700ba26e40bc80a3094a128c2bb8f2b129a073491840a3907e017433d8afd019a028a0bcc9b9266e0abc0bc81cd1e550abe02e84a31aba19ec2bf87d321b905e602e80af0bc215fc25285170bc20abc3f08afd036605e22f0c05d0be2186457e853313de28a4170c54d173d0abe41f80a2855320fc7f0858484a3058c26f805d0ebe1d640898f170946130c50484a90cfe0c4c81e85a1107e1612103c05d1fda19ea051ca090ebe25c47208a8c810f058c354808705520abc3c08afd0e1a1c0445180a3124a286c3ea867913de1aec4c5812d840e007402e8619108e1784350877d05c21d0cb098c3b04a2011c0968e5885c3203439d82e1293621b62e6804a8fab058c15486a90cfe1f54051c0870f022bf402e861902c60aa426f80a3139a4c5478b84a31f8a15fc0668f1b10d9028e0b182a91146021c455880d13be1e043808a21055e268c354875901461c443898a1b0d4207bc604805d0ba6590c3be40a382c60aa404387810e022884377875d0eb61b5c0b182a9010e1e043808a211156004450984e100ba2bf406e825f014522ae0b182a91452058c04387810e02) (ReplayFast.packedGroup 6 0x81c4b6899f140a0ba406e8d1b141d081e3bb82e1043a0c64040804f09be1d743ac875b0b2a203c02b814f0dca3a3c3888e6d05d2081c3f6802b1cf5165602e875d1d1e2c841bf814f05d2591c7ff84d38aea1a02170c081044e021c3ae90070102089c00c804f010e336c50e4107803202040278087020e089c1708a1d22962862170c087020e020411382e0820f020400c84ab009e021c26f875d029e1b943888107200e2872083c44d043a0c643bb8887020d12ae00c8081009e021c26f805d0ba22104232829109560de41c584d30eee265485682d305ea16540a793151fb2128c54445959342347497e44d3810201742e88087009e0064232884109560de4148875d143a26ec2698533844e401a269c08109560de400c89bb009e287402e808708ca1744420829109be1d740a7910b0dc912ae040804f0032137c255805d009e020400c85d11f8a134c0628533108211946c782f5215a1ddc9f544d389a60202299c081009e006426f84ab09a6013c040801900ba174426f84ab1f8a119406680c50a66019c25290e309fa053c37583e328de563a299c04f0102006402e85d109be12ac7e280c522fa015c23290bd10821d642bc8d8f05ea408c339811509c6511c5f289a11eee267a269c05d0ba215ea255c05d0ba212ac0ba857709a6019428e8c0d0a4b119454444d38c42019c0d5910d01b912ae02e90bd0ba232f42be817120464072232c5d10349111e2d7816e8757517c223413d8b5a223c37f40198102013c26f875b075604f402b80191cf64b541d58e7b00ae1d643ad870108c90c364089241061911965bf86e4870351bc37594d909a621a200cc08100ba013c26f84e70702115c2e58d63027a015c1d587590eb6119418490e30afa39346c48afd24fa031478b84bf0d023574484829708e62ad407b80190026543c54f4473a036193a232c13d0102017402784df09ce0e0422b92e90b96358c02b87590eb6128c6ab91b505ea2f0423285970c4a02b2232c75b0eb2187c9dc44578b9602946ab8d4d0a9d0e0602e82f10b962b446b1804909763df207ec0fd0946272a09ec081101600cc02e87e321ba045409f84df09ce013c09e86ef043e513c201839f1d2a41ec7818081044e013c22b838113a627b4707897e87031d741c08a2f140d0e061c089d71c1e260a22bc8f5133d0e7e653944e827b0204405805d0fc6089c09f84df0756013c3ed85f1027a283c4f5839f083b3364502439f809e0204043805d1ac623f209ec04f0102137c405813f00ba1f8c86e80330fb6362414b822709ce04f46b1839f1aae1a021cfc05d0102058c57a833d022a013c26f80db0b2a3c5c07e90ad1f521d64239832281fb272c17880fc82c73a0c55a413d873e013c04084df0756202c09f805d0fc6437408a85f102c6362413e84e71336275ca2788c31406100c3ad813c873f013c04084df0756202c09f805d0fc6437408a85f102c6362413e822709ce1d6c2c0944f08060e044f489971176274c09ec13d1edd0e06043941e82c728444f68a1902c6281c31381fd8b5609ea0b1c9dd00ba358c2e594e51e02107209fc80d0281028e0d381a103ed02061c0816301464cdc0408a13009e286c469808709be01743ae81fd139a04fc1cf86191b122bf413e813d08ad0e7e0b181fd139a0204509813f009e286c469839f144204f43898c3883fb058c02e81fd1442013c50d84df010e1d6464284a907433c5c98a41fd81464cdc26f805d0e023f646c4839e827f0e040b180a313464cdc0278a1b010e137c3ae89cd03fa20344ef83a10fa604fc22bca210dca27bc38885dd14ce28221d0c1630702028c99b81fd101a277c4e689a3009e286c1cf813f14410e7e05193370e02158c26f913083fb058c4e683810146268c99b804f143601743f18a21028204fc4ef403380ba00cc3ee414180ba14cc57e8619175104fe0b1808709be01743ae87590eb60eec7b7839f080a1b4c4dc868f09523c5c6c7413d89c21394043875d0eb204fc0a0813d00621c9c0fe417b819e36243eb817a860f45c44068306872b1534800438182c6013c50d8a290e36020450987590eb63392183d26d04a90b863ae90068147058c4f7816305ce26e417081e91316013c50d80a303f20c1c4b8834d03a2021c62d430782c601743af90fd13de16842e68a09107e3122170c05d1fda058c26f84e7144e028c0278a1b00ba15fc06886811fa628846c289ee81470b9c0b189ef02c626e40278a1b00ba1d7c05184b51492262c47b8d8d12e10aa60328f468147058c4dc80a309be139c040804f1436021c02e8a0924e225c415482e113160d340fc80431ae61b2433f42e180ba07a41bd8fff01a21a0428e86208553058c50480a302c601749388e4512e2277c139c5f11f65028e72f805c8103013c02e80f101464cdc04091af0c1a07ac0c28fed1b0106160a4827281bb052472540a380ba183c040c4df02c6179c31280111452013c6bc8a1a809f058c26f805d009e028c0409337267a1b0c06e8a130c1e408c25585ed0bce0c242bf92f305de115a06ec1630102013c05186c3131627bc99b808709be176c1708a210552061418380dd0a660e0206ec05d15fa19cc2bc857f01ba48c2183c163014602042ed82e1145201745108307266d06160b18081009e028c4f786c3003a017499b877d1372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc34507814f004241ec2d489850222015438886af05a6058e82889e882230a7c11c4021861a053c507803313b208bc4d98021058a340c39b89e90c8a0b640b18115185641fc088430d8d820c346544021806627641178a15141e008440088050e6a194c21d81151a7a0446488896b2c762612010c14f141e280c01989d9045e285431280550e2227a42d586ad096a153482882d305a23c340104055900616fc37240339bd6261401989e90b26283c35a85b10222015401f8a03096a105c4d981f9110a413c37285370c95105e01f8d9f085e105a088c593141e27a40198a11022226cc23d83048b63164c50789e900660fec50881111366333c182cd851429044650889e91bd626142c98a0f0d6a00cc08881f90f1626743e283050d1235da234ca11044e1aec65943818d8246643e28deb219e0e02186c421211504464f480331bd62614507878b02220fec01f8625140616acb1f84b512d645f474889f6822328440888a0f142a36144f4411185f600cc6f5878f084611a2019c593141e37ac4c2878f13d2044477c896b00660dfc57a88b5140500ce3c781111df21e3c6f58057061a00cc50a898512d6164c50786af0a8227a40888f4d20c215341b4c5c522d1044608885b1141d04464f48a1300ae0c34342836902220b9c4d982e9022a3b140b2c41902c919e617389b286d337ac4c286b500ae3b7c5018e7b10e904464f48a131bd626144b58111140658fc4d985d5159d04465098deb00ba015c186811100de0452088ca131bd60da46158a1501b6009456740db93d227dc2db89850d6a26cc4ce83410d0a015c4b58c4b2c7e010c0888a0301b63154312859f10ce19e45088725155519e617693150bc312fc87b45b19426164e6f586c115e62b5c89a838b12d626cc4ce85931e9a280c70c93548b2737ac3608af315ae44d419e838b133a25ac4fb938d1e922acc071c1d101c50c363c18787141e395c4d9403394260da45f3830d006511a65078985142608bc508846908f710bc6678acf185e5134322859305822e92234d5851365108e36090d123320e0688286c126aa1a8c3228bae86d3284c0488c8f2b4a015c28e868d0806108c4d98787045e40dc50842e1942608bc1e442399a2620041708804845f1f8c117416b890a280a0a0c491262901fe041807f0c9503ee40687dd0fbe03ec8688141107e282411c8afd0e1a18640b889fd06d226e41c087ff25f605ac1c392e48703413c325853b24f10da621792fb06de05aa018c719006108e659495fc82832cac8d295fc81f720343ee87df04720da4214842f13720044509880d02822bf430c89fd0aaa03ea1b4c80d25f600445098a210f76050457e870d0c3205c44fe847b0aaa0da41b793b486d336e450d4239901a2b2a0a9c7e30e02054c7f18aa50ac612941f78d831031054e11c87e302a620441c0877306d2269c4ce862b0bc10e065148a130c5611a211cc7010c1e2f5c6e1823902a64bc404b84a50b61054e38086790d82360c1c094bd0ee2081485988470e8a054c0ec456d933a15b44cd4679a66e20643f143698ee60da44c8461f8a2e158a1b4c7730f1e4cdc4d387010eb60da44c992af0df236244ce90f50c561c445b24369883234bc6848711133a183c1b492f089cf32e433e446989ce11a22f0c2e70bc1139e27382e9266d139e3f2805d0eb21d6c2738d8916fe43d2273c701255d11a62348a2709ce50942f0c70100ba1d643ad877d094619ec34086c312124762273c70100ba139c7f18aa509de044a234d33d05ce26e417484688bbb145c959426184c2097c01845c1871242a22d6ccb3143116564d689651a7a274a223d2b1022905be223816f09fb16ac4b244df93761ddc4c844ab8b9612f47438acc8757371c6ab410790fe19c2043c92d1eb63cb2040c9f10eee265a027c05310f1006602e8087020e013c2558047010200644dd877713224a9c4bc89ad136a257c1ca8057075646044d843ab810e013c08389b501020174255895f003226ec4d687771322011c9538979072a137c2e5859525410e5600889b3116a17dc4d8907f0b96502c4d5410785e2041a170c3ab0e6a10f2103ca1d13e2282c30d8c48820f017402780810956041c00c84df1b1e3c5c17382ef099a020c29e8e9f09f9041e2e58d8f09460b9c0524087840e12ac027875f05c21ddc4cf895d132e021c7e5899a810f081c1708777132e12ac0408019020e0a44363804f010e137c02e85cb014a128c1ca822721721b6a170c05d01020b8418c804f040e12ac2e580a51aae16b48c28d670be200640838291220636922d6cd4d1aad0e560a793152c8e19f2170c01913e2013c50e84ab12e61d7c50593fd1b19081e083804f063202042558047254e25fc103897d12b6137c2a681a90b8a41fc1ca86630be22fac4c2429d9ace438c0588f671aad081e040805d020e0c64255804f09be011c95382070b96502c02b859505d226243958114840f25fc4c3895b0ebe3f2c4c14107820e12ac00c8081009e137c3ac82e1040e25cc4f08a1d069a07e414e8bdb14150a7618c85ad00b9081e1708107043a0c64040804f09be01743ae8777040e26540a790d305d2172c8069647053a03447ff420785c20c642558081009e137c02e82070b5b172c01f8595829e1b9487b945f0a9e14f42cd42078eee0b84255804f09be) (ReplayFast.packedGroup 6 0xcc00389d91022203c4f48a1500ae4d7c4b585c502c6172c5018541020a23ac17582e71cfe42742548ab0820b00cc00389d91022203c50a81630b96150402b8a031cf6049c0b58115020a0c420b5c033000e276440780570f0a20448ab87ed16e61c442e989b2820b00cc00389d91022203c50a81630b96150409387a126be011c5bc899d0c92280c4b5805705de4c544d9810509460d0c33d8fd3236e050426091530026100c0a281af0335049e019800713b22044271880f02c6172c02b8a030f0a049a0b1c033000e2764408880f00ae440c3d5837f06e6138c4d98787024f4ebc5f3400793d2001c4ce812708ca011c0b18253000e2674093846512d626140218163141e1ab417389b303f2553a0b1c007133a049c232896b0b8a011c22686c120260b12093c03302c6015c4058c2b260a00cc0b18057089a202c003899d013e26141698a151856017435d8cb71422049c3608a0f05da05ac9d086810bca07440f182bf0dce074c57f89b283a70b8c17783a504e905ae226803302c6015c4058007133a027c4c28a151856017465b8a11024e1b0417682bf0dc9049e019816300ae202c003899d142a30ac02e8cb7142227dc9718a031a7204ac38291b70e5e33f41749122813f1b1c44c838303d2056c1108047024e00d418b81130b0619fc14d84a102561c3a003c03302c6015c4058a15089a001c1e4809f13ee0bcc0e986c7009a4b2c0a7816a83a726140e9803302c6015c4058a15089a001c04f89f705e60f2407082fb04e6173c50182f52c560bbc0f082ed090909ce019816300ae202c50a8777079e001c04f89f7130a074c22682f307921eac1bc89b300ea074433e8ab301aa0bb400e909c83a70d4c019816300ae202c50a844d013e27dc1798c2b079e1ddc3ce879f13d215342db8665033a376465e409f8066058c02b880b000e03841e482fb04e64ebc0e9879d013d09ce363804d0156110a0e9c96b0066058c02b880b060a285204fc0070066058c02b880b01c21d9c3b08a1505f611345c4898506a64ebc35486c10f3e283c17789b3200e07e438890c10806027c26d8808813f32f4058914c800f00cc0b18057000e280c4058a15192e0cac6154007854a25ac13989b30066058c02b880b142a0f3c3bb88c70f962b6c7158605185618045c4898513d216ac2e3884f067e0f3c3bb914d00ea216406181d3000e027c29542a584e626cc019816300ae202c50a83cf0eee231c08481a907aa280c73f878d0b5e225c206840f0f962b6c71586050ffa163c152866287ab058c02b80331016285413989b320623f3c4fb432b8b960f3c3bb87cb119e29a42f886ef0af2359c7e284a51632073c054427382c6015c019880b142a11341398a0305c625ac195903113ed0cae226816300ae0b8c4b58033101628542e5921f060b1a5c4c242e38b9e487c02484bb195d09ce13989f710be00cc0b180571016285417191cb1b050b8e13989f70b02058c02b8a0f060a27a435682e2860b1c4411383a501560bbcac842e38a9a1d34377867b11a21b1c4c242bf8e222342139c03302c6015c4059041142908e63c390c082c7058c3f2844d102e00ca110c1e90d8e0e0c80982e717e1058e226816305d23b14640890502c607044c289e911a2089c110846502010886113871b0442283a0b1c1630382261411c82270e36283c36081bc82c7058c50786c104e61c441138e150e020f52139c163141e1b043f28e7b1406113413982bf071a21045d382e3165e449410682e10a7a047c94042e3a22226ca170c6c1165e449410682ef0a7a0cec99c9518857f1b04226896b16c20b8c4d9427382c6283c3608a030f0a1f9473d877107921fb20b1c71b14061f9473d826713d100ce3c7803313b2008402b82730f0e10440b18a0f057e0b8458e42bf8042015c01989d922ae058c50791df04e5058e0b1896b04e6008402b803313b20afc5b08a02857f2b342d086c102c625ac01989d913d20afc26882c589b2261215fc0330d823d344f4816312d62fd44ec4163857e058c50742bf93d258ec4c2803313b2008402b827308221e1c35a81f921822674633883284e709cc4d9907b057e283c36091352c4e0caa15fc02100ae26cc83d898513d200cc4ec871b11a109ce4d98021057e285402b803313b23e84080822704e60db41749135022a444c5074273933a26cc83d80211f42015c01989d9130a09cc78e811484e725ac15f8a1513d200cc4ec90dd2382132c13942bf936641ec01080570f860b140128acd1646283c2718783057d0b164d98021058a0db489a8540858b26cc83d80211406015c3c287c309c60afe1778be682c72b342e7903e8043058c01989d9100a100c15f8a0f004225ac21082c5060a26ca210c03313b200844b58163100a100c50184211366405c4c2882719322672210c02112d6058c402840300662764182d07b202e2612010c021044e00cc4ec963b20310afe0b18805159a2ca421e82bf0b9e379215fc163100a2ca421e89b301e6045489a833d0d82100c01989d912d63f7c5018fab057e26720b1c163159a1b0421086250066473c81f8bdc85b330ac3e5416382c6283c4d982c51406008450890af13d10b1601082271422199c4f486ad200e26140e08304847323444f44163a0f6261401989d905a6283c3578021044e058a010c03313b2)) (q (ReplayFast.packedGroup 6 0x17c14f801110690a661798625057e39ec21082e90226128c6d0829920d2445a210c6c105d200aa15fc2f3022200443e286c1000e017c14f86f1044e0f2413a8667057e3772179c11105e639ec407922b0c4a229408a83c50eee017c6fe829e85e70444179838900be1b1c5c4804705ae46bc6d682270022015c1e4862508424adca9e945709461294a94806700d60bc4588442180be1f0c31290a10bce18342b88d8087ab0bd4360939a85e700440acc20300ae017c14f83bd2aa5017e088862507f639ec02f8149030a05642759647022a363c27881131b2e1934179405f8c4a04441fd8e7b1c3a01041ea805f0d82469a1eac62502220fec73d87c302260104576912b02921b0468a867a861b040c91041118222001c313830c87831b04397928d193a3c5467e8e1521f21b9448a86ed23aa44748fa8214861b0bb418687110a06080c1d5c8d113cd0c360888e7b05da080c28186251012100c521922b0756044473d850305da080c3e18ebf061a18944048403148648ac169901708aa11644b483470cae11946bd805d13ea0bac8fa877b2202124c78a812b2b250eae1df82e902290c3608880070bee0a7c3788111044e001c3d882c5196e0a7a176c111000e189c18681110d8e001c3d885030f863afc1d5814f1f3a0bb21d5c111000e0c341d58ddd053d0eae363805d0eee2ffc46c922a874b053c33e432b85de0452186c7c3061a0c46230809e861b044473d804d000e1ec428188cf24550c1605c80c10e95044608887c317f90bce93d922a85db325c915427585162812101c28b1305006600c93dc822304443658227040604543d982750a0644bc162c75d057f006436a41118c4a0a7c15f8111195239ea088c2bf0516080c08a81110a06004402b840b077e1e9c19e8ed318a225a497b8982857f0a7c10182bf1cf6076402042bf8516140c101811504ea1f0c0088ebf0e7907660a481d8840704442818625057e38743d282c5053e080c17a8de315250b1615f801100ae38743d287a7067a0a2c76d81a9058a35ecb1383771336260c16992da858b1c543d68448857f189473d80f3100a200421d86530e6a0a7c1458a05054b36144f3429f8516281a13ac6ef0222140c31286f10516281c13a867d0cf60a7c73d88012c8e1cd4859429f822a076402e948716050a2e318862700ae004400342758c4a281c0ac8e7b100a200421d87350ca5044631281111cf6015c31882750dde1bc450386c102b200aa13ac0570c621b04502871b0d521b1c13941118a0609d408a8011000e17dc31386250e7a1bc4503830d0d8e1f9435489831c5e044421b91a084eb004400386270c4a03cc502880510020a7c21d87111362194c39a8a070cce1aa480386c7130509ce67986db12fd03c638080f107de3f8c3f0425986fa2252078c71d23ae4d2414580f107be09d412c9155057d09660788273054a096498142758c1e559c9908fa284e70f7c8eb82730e02158c37c8d8919863ff2078c28b054a1c748eb934904b203c4162827516990b167629349057f286c63d8a1281e3475c078825285171c748eb8a29134e1dcc14542a5a3ae39140728fe085171c748eb8d2084eb1dcc4ce8fc127f504ce87c84c90a7a1b9208bcd8f27010396779871d23ae173409a81171b12185c30787d704ea0394139828b270204cc6c7428b961a17c403793ab138218bc63b427584da3f6458c90f909ea11cc2cb42738e3a475c0a986c904a504ce9c093490986295a08bcef3026a1f842bc84a50a2d039607287e10af215ec28b849f0a1e4d8c06240e5870e039438e8ef31b12185c0c787d705ba04cc2bb80c504d609cc009864f264651bcad190f9022e1672139ccd3085a3572135c4bf1b5504ce1c39047026609ac2458a571ab909ae8da8b1904d2004c4a8859881cb183c64f80e52ace13c428b42598d52094e38e91d70e02536433d84a50946145c6d48b190ac60a2c6c441e3ab7e19ea0c7c6171b12183c13589c4830f061c0c7813682c71c843594127a1c60eac6b341058b96438c06dce4d0c4100ce3c282ac800f001c4ec812701b60ba44ce91030b421b1c0198811020a30ac4fb8163259625ac62582ef0ad226ca0b5c41f0a15036e09382e901b61b04082816303c62d9c4b5816b1e922acc0e889b313ee4fbc4ce41e3820a036c360800713b205ac0b18f49156607444d989f706fe0e2c4ce93ef12d5036e0b58033000e27644078105024e20446158a0f03c60dfc1c580da83c7049c0828033000e27644088a15101e27a45078d85142230ac02e91570f8e1bbc0b5816305d2036c98a81d30b9e180c5b341d3891e17820b5c2ef024f00cc00389d9024e058c0b581af86fe204436381e92596011c1738259195a0b746718f9d249e32ea0b5c033000e2764407805702d618d408289e90a9a0454408805d142a231c4c286bb0a4e0f020b5c10513ee00cc00389d913d220446158c5482c700cc00389d9101e39ec4088105185627dc62a89e8824f0454019800713b220440828c2b142a2f244ce41058066001c4ec8811142a203c02b81050d8e1b043ce8a0f0a821e0c0b18165022a049c8cf899c82cb1b0417493151f8a128c6388175208e41820b1c033000e27644088a15020a1b1c4c2846913d1049e019800713b2204440781050d82015c8ab81150cf2283c3c18164820b) (q (ReplayFast.packedGroup 6 0x84e70e814901ba4e846c141af835e084a197d2450baa222a192c56120210ae6360837323320f0c2358024816b15840088df9101e502c05a85d4853b17ec31591e90c561ec459b40b59dbe0dfc3d38b2105ce44d42b08041000e01742d0803f05d22b1411385610082001c35487c30ac2017454a8cb717a6501c4b789ed016a262212dd0f100c250fa042c5f306321584202825b010a0a74908901712fd0a7622683990ac201744b2895b0a9a0b4caac896512b61aec08082270ea9096e22685f30ac21554023825b0d8e2264110895d053a07045e4800c853b101422683990baa345c145878d17923a2c156902b00ad096e202844d0ac2011c1a48f79001a346c7d58899038208844cd41f7a092015a042c5f3010a17cc2aa828b18aa22f20ddc16d0375060e4af89ad21ce26d203cc2eb00f100360c1825b03ee00347558a0b25a62784515878505de232a12dc1f703060ae412d89bb102e3baa12dc1f703060ae400692d313c228ac12d898d17fe29fc5ac425b830600340fb825b143a205c81f425b830627841a3821d03ee28ac20883190d0a0cba0c1c00d03ee4c6c0068a0b13e2060c4dd86c103ee096c003829d26be38320c1c6c103ee096c003800d141628ac1b987ab0b42060c553820d033f067c19d418383ee1b043d589f10306174414e418393e2263435d86c10f5616842a681f71456003450589730baa010c0c1832506be0ea624984dc86bf1b046c1857f1fa6034449e43258d8215c4173893c84b7003450581f714560ae412d818305de235216bc37305ae46bc832425b84b607dc1928a1d05724d7c023800d25a628ac4dd835f07122de449689cf06cf065498a8dbd07510d7e4dd8325143a096c15c935f12e6003450581f7145626341a6835f05d24f448a9435f83ee0ae40068a0b13e216ac515878526aa21840e28c6327450c9600681f70aa10ae600681f70d824c6a12dce1d03ee29fc515800d1416096c9e88b1284b70104360800d1c3a282c0fb8a2b11aa060e68c8a22801b27c400682b90d82060c92292cb064a38741af831104b50d7e4f8800d0572060c92281f714560c9470e93d113761e1c36092cb008e27fc57d81af071225cc4dd89a506865054840831e864b27c400681f705390ae60fb89ff00821b420c1c1f70d82060c2e78b6710ba2b320c1c9f1131a1aec00689ff0b6e15344b980431ce6137425484931e2a060c6c1429d8da227fa006c9f10b960a74881800d15ee4d7c1b9837f05720f5498a84a301490ae64b985c503ee263435d85cb1456131c9b28d512191003636081f7053a172c19283670572128c252800d0266180a15cc6c1053a07dc15c832506ce172c51590e31c9a1a0463884eb1b1e53e2192c9f10b96440c4c686bb03ee28ac51193c909060dcc6c782f105ce1bbc0d5832485731b040fb89f10b960a74881898d0d760bbca778165a62a128c36085cb02ca052453b429d8b9627c40fb89e1102e1e9456686c720e60d7a128c2b907a1081e103820f882e0fea103c42f101e51320fbc25103ee2784407838b040e44d450e42078022001c0fb89e122fa27fc2aa89f10b6e203c3428edf040d07de2168711053a07dc50e89f10022001c10789ff220e282c356844d086e0b8c1b3898d13761b94169834703f24e84115c22b0d0110b64f8843706bf23444c6429d83ee28744f88011000e083c4ff910714161ab42268a23044e199c1af420f93e207dc50e8011000e083c0fb8a1d053a288c333822713e21ab4226835f886e0b8c319429d853a17440fb844d002210dc171846506ce4fac98a82f5064b128c7e282a915110a764f881f7143a0044003820f8c36282c2ad917283ef083c0fb40db8a22036a0fbc1f7086e26320fbc9f10a9a004461589ff0b6e196c3128665034e001c17c8d930d76087446b83c11446089c0fb4251886e26344f8801112e609444f0843f053a083c5fa429d86be27c42e28011143a3ecc45a85f118560a74505425192e610dc4c689f10022001c407842d134a0944174837f064a287445a8a0b007e2bd41738a2300ba27fc4dd85551afd10b640789f112e6171421b898d0d76153417d8443143a22d4505842d1e9a45a483044438022001c22c820f886e26344f886bb0a9a0944360820f14164d542d581c50926110c7b9897288871b04107843704a24d540e284a3055e27c44c686bb22fa39c44f0918705a62b0c33e420f84a21b0421b80491e9a172c9b2880f219212a426184431f4e012c8da820f0e7633f2221c98d13e21aec4b985c528f1094621b80490022110c23282e704a23a32221c6c10f8a27844f88011000e30ac83f897325c6336450544378b8210dc221809f1349110e3638443259625cc0088007086e11667c189fe8887282c0088007086e2e4c4f8443788861b1c5ff8436888727c43638bff12e617142e0843f15ee172c1bb83830a9a198c6d286250be22ad4871857b024e3b640268c170d8e2ffc25284a30b8219f40ef81e700ce48c421b8d670be2369221bc011141617044bd442d8022001c6158d2d13fd0bce00e84c125090afe5208232853301fc4044249891a19ea0acc0410d82428470e8f9d19c6305c08984a10c460922088c299057e39ec70e811500821b0402f87c32142015c14f81110c4a1cac6bd837302b20834553960c82b3056415fc29900ba) (ReplayFast.packedGroup 6 0x26e04d8320813f14342b340858f0a415c4cd8f1d1305009604f8025016a03ac31280f3010a05642b0814f05d2105c089817d0b3e165c2e7879d1ac2153a0bec8df09160bda05ac09f01e602140ac8227255627b450c9139131202d446891cc816b021404f80f302b244e40128f89016903ae07982e901e6009400880070eea045407585a10b6e502c0be40eb822a03ac3008c55004a027c7c48011000e1dd40bece5b13a503ae04f80250022001c3d886010eea03ac01f9029177227b2075c0250022001c300865b1b26152c08a809f01e602140ac80250022001c3ba85610f86396c0758181078e26ac45b858f2272105469d8d6f12f9027e0be87c302b202140798111045604542b0809f1c6a0a6481489ea853323c480189d282fb05f4079802505321f1435487750022001c3d88159010a15543638029044e0a7488385ac853b26b44f580559afe27b2014c80f07f6053c02a94310ffe06c4014429981e6009421f940a84570ba407942199ae619fa079c0850432267c0ac899101e6009400880070aaa18043ba82990b9e3e24420899512ee347c0fc82d30d5e265c9c1814f045616dc6214299843203cc04280250c024e0c01f92b8843303cc0128011000e0c4410c8f89007e3e0c195421986220a7407980250022001c19285cf10820a643d885550c021dd464b94c908e21f1c12689d3116e47344be86ef0b6e159c2b58493092a0c14340866b12123f0c373931509521cdc10c4325804a004400385610f6215543008fac862302140128011000e1ec43008310853b02140128011000e1ec4300829d062349940798085004a004400385551f12145214ec0f302b200943c58299007e26dc6c289ac853305640128011000e1ec430083d081e703cc0bec1110c02335a079c085022218048f4829901e6056404292a90222009400880071aa604240128011000e0a7445d85a30aaa18043ba856b0c0203040be83d320b10a763d88324853302140128011000e267c149cd53132d03ce0ac811101e60d24079802500223e0c00340f392d202144b68111262102363c6858a810b0094360808d0ac202149568011000e1ec42aa86010eea310c30087751a69021607980250b820134362808d0022001c2aa86010eea15843e184cb008e404c8508085262a130c6218490810b05642b280250022001c2b087c3022a39bc7a28085184d03ce360802501e6203c9868115007e158404687c52556331a079c6c101e6009400882930e5e0f042c8869e8527023430092ab11c904c66ee89dc81e7056404687ab14b20e3a046c6c1004a03cc4078011000e1ec430087c3011a4b2c088831118aa274c64b8996811b02342b0813105264b8c5328b6685270564012856105323c5467e918701a904c601286010ac21cec098819d05260444a6a865e852700942e7804a8263009439d87390026012407985610526173c97180f7026237544244293804a1cec39c8159002218043ba85611c020bac8c1935b170a0ba454a40f3811a056401291cf1bc900a61c5847d08f20a4c014408d804a03cc3fd880f02b2004400385550c0215843e186c1053a4b2ca6a869f09520c440468025101e275c4cd83cf08590a76360802501e61fec3508159039a49ba079c0250ac2121401292f7053a03cc300877508850a760128561053a12167c4938c853b0564012829d261a379214ec19926f6192c2e78acc82b30bbc0128159101e0044300877505ce2b920acc29d02b20de489a44379b820de43fc94311dd61a6c9264159853a009421b847308d60564234880f100d11ce90d864482b3009414e843705ce004423591f502b111ae91e83a70b3d11a621e8459898a49a42cf444380220f0474e443785ce18040128561086e1754693443f8ac2175221bc0110eea0bbc572429d804a0a74216843713a6203c95589ed0b82083a21bc2e7079e265a14ec29d022240a2216c0250022416400342df85be275a197c5a31d22154c2678ea0853b009414e8f8905c50a7614e80250ac21f0c19782ef085a00fc17387491cdd105e0a78416885b053c36382ef082f592c1d2432f853a009419785c1212d0cbe0128011000e1dd41978ddd14310cbe2b0832b05de0b9c08a8cc71b0a4e0c4bf83591b610a7617382ef05390cae71c8964853b1134012801102b318043ba8ae4804b05640128111053a0cbc2b0805725861f0c53f87ed1f823ba4195432f82b21584012829d02220cbc3ba841700de0caa197c7c306ee40d410686c51836205c216833b292e0cbc07a811f16f2004a216c6c5154d105e02b86010f0a335a012c025053b0b9c0ac4025853a105c0ac85610c0210b401287c305724382216c7750ac238741099412853b15840208007053a015a20bc1590ac2218c9228041000e105c8dc8996882f015c2b08041000e18ac81441598ac2105c00382130eea387408a860114a2015c2b08417000e084c11387c31c3a04540ac8d2f135a26dca03848312f1084e1098040882f015c31585550f86158453f86010eea105c98c87ed085a159c249805726321fb43888b091522053c33d86810dce1b1c1748908885b16dc38d89ea882f015c2aa85610c021dd43608b3b0dde360c24985670b6e53542658b5d11810c36020906b008238749278113061a3e1a1e8c991192e26aa1afc62b1ea50d264cd8ff71321)))) (q (q (ReplayFast.packedGroup 6 0x3f8c93b896a882b54845fc4197885e203443981970551103e0228793105d08e61d98a14837f0f3c0df823887a7018c252857f22ca02a2161c2c3033214fc00943d18d6e2e0a1e3c42524010da6003836914250ece0038a130ede0ea65cd89e8872b170c5c643698d7a27a21b3ca3b26d10cae20786b2864b001c1328a128643001c50986b713d10c460038a1306ae1dcc132879484ef00940064211ac0209da0deca3b0f29035e1bd80d68307260c4bb8785233d05967c393148277134c0e540eb932202ae3b98b9a80d712a461640379d2a0e7a010c0eb030606f401089b1137a26ec8c089b4804304ec0758211015601ac01081bd024e17c44d689bd12be00dc8d78164842303ac0c192a1137501ae0c180eb0276008403581bd0b9626f40528c63098d06f64d6818300d625e407589b5137600444d985f7042204ec010895f072a22d483f84df136226ac01f8f7e830704ec07589b5004201ac4bc895f135a22d44d881271fc6115a0b2cde7192104ee075832501d601ac4d78025137604ec4d58811004201048e889b30aaa3894ade413b935e00844af85bb01d601048e88fb3135904d6407838081d700844af80eb027626bc01289bb27aa47442dd813521ae26b44de854d064104ee4d6806b12f21aec010895f00861b042e2854d186e04d64d681350a9a00844af85c50d8201ac4bc86bb00864d541d481c4826b1534010895f0b8a01ac4bc86bb00861b041758f992305048e1bf84bc81d701ac010897912be1b044d680430b8a15344a587111f5101ae4d6802112be048c03589bb2b9e26ac0d48135136216bc6bd8b4280d726b401289af024611844c882110042257c09a89b11af61b14023813b137a365c0b2838916f232442f885f7000e03ac1b3806a81d71c4478a80eb12c2362a0b2c54d12be16bc5e889aa8277048c008804d219a26cca0389ab0bee330209ac123026a26f4008804d219a26cc4d581c113760094a0385f7135e33042e5815b132104d63f281230d8a36dc4d78025038226ea091c9b5027604d40918d7b1362060c4dd93d51b6605920c1c5f72302060c00341358042257c09a89b10b5e35ec5924135827617c409a8021024d04ee010895f027626b40918d7b1921060e00889bc82470e2409181348277060c4dd813b022244e40c189bb04220f4209dc02112be04ec2e289ac8277008409d895e830704d46b18d7b2552060c3b48db300224f54a1689bc830704d46b18d7b02cb04d46b189b10042060a09dcc3f135504d64d689af0082474409a89ab004241fc4af4135935e009494489ba804304d436381350d8204ec1888991037a26ac010917d137a04d43cf85d115d226ec4da9319233e04548c089b102ca008409a879f02760c444c881bd135645f42e88ae9135a26f44dd86a9186626da188c465027506f609a86c7089a008409a879f027617441e189b5037a202c18841bd889a26ec40b82110022294c4d941358276174409a87aa804304ec77c8b45004226ec3f181bc804304ec2e88b5b13222d144bc8ef913561e943e1832b136a39844db80210fca460478e89b102ca0452010c211135626f47138a5300410d2625a8958865704ec2e88acc864b01047f489b28643379c32d413b827626bc01289bb135a0c94405832b0d822d9c4d8863d06410cae4de89af0082474491f4325827626b44d787a9226a173c4da8d7b11e226c209dc9af004a26ec1c5838d0276202c11481bd844e3ea209dc9af02760e2c1c68385067a26f46f38325135904ee1c589ab071a25e4169838513220cf4008813a826b0e1409a89bb09be06f419585f1071626ac1c28991079e08443e541bd870a26441c589ab026a26ec10889b3079e137c56e41358ba21e940de860f026906f62e8902b137a0e2c1c683850f1e06f421a8fa8866715ec2bc80cd094a2532195c5d10f4a0e2c0088817026b17442bd8011070a034c09a8f87018a0bd41994325935625e416989910ac231548e8813b9c3a04ec4d443219366474466c4311937a26ac4bc871b05a61abc82889ac85530ecc5ce429980ba1f2212dc1e915fa0fd426a422b85ce478a0f2c201081a0c7a06bc2e903d23e74173867f0dde146c089940f094643c4246848b2c22011c87993910bda079434f80e1182e1c44397822b01ae35d44d78e23140108ae4dd89cf14d628aa06bc05d01ae3dec4d98a6b138d0646226846503220104507862b05d20ab44e44191a5860b8c98e41818e6e19120bec9db002206044fc8025143a202c117822702fa25b4b1d898711a227aa0bec011141e17cc0be418193b606044b6819113d641fc40589eb0b8a15340d485f10fb61f7c10f82750cc506460088a0f143a17dc0be418193b600445078465133e06045c4880b0fc647ac11388fc8303465450e417da0fe27aa038c07110dd05664eb89d31aa6276a082c9db02b2278c0088007020a00944ea85cb02f904160ac89e30022001c4ed810502fb275c6a989d2820b05644f18777020a0044003802513aa04c4099c4a50946004405581330075041601289d50022001c3d887c30dba0bec2bc8105055214745448c9505ea51fa0acc7c3004a27544ed87770fca1eb43c1881713a615348c086ad13ae3d34363800312fa04540ac81651dfd056657a85cb1e0a0da44e540f3949e4c52075d4bd032102d618b825b0225) (q (ReplayFast.packedGroup 6 0xa441d421f814e0034012805f05de06b4010878b1c3a001c3d881e1918a1fb20d6c0a7001a009402f816107b23874177802113f206b402b8787118a1b0479c8f3503bb1b0467e8e1504a243e437641ad8e5e09e20b6c271204246dc735416185d2017c053800d004a275470e80070f6230ac64b8998814f017c70e8007014e058402b87b705de00843c382f50e02323c0b681dd0fc231640d641dd8e024c548e284ef194506b6a1687ed20421c4498a8215246d05864058f1f02c20604402416d8f1e18940d6816d076506b602f8e1d0c56001a079c5f313a9029e3808c8f00be387407980a7101605f45e280c8814f06b402f8e1d000e0bbc0108057171e017c70e800700ae1edc1778d9701e61c0464782f513aa275c4ed85a320421c2403484a90e22029a079c05f1c3a1c0464782ef01e506b602f8e1d0c4a39ec0b6ca751016058440240f381e60596405822e81e71a1407941618e6a10e2079ce7b000e015c3db80210f0e50b2053d3530d3d017e98a805f07220ed40b086eb091a029c74b8e3e814f017c1da81610dd6123427781ad05d20bf400380a703c21c44177862109a203ca0b0c05f076a0e449d482e900be128c2bf857902ce05820a0c01109e903ce02b8d971cf633a202fc1e107224c54174805f0dbe0edc01784a30afe15e40b9816080bf0e4498a80f302da05042be857f00be05945424141893e0e84033405f835a001c00687b1014e017c17781e10e2215c431084ef028214f4266872f043d05d62bd857d093e18820b6c2f507224c540d680f305d245942e8816d02ea09b4033849f151105d61db86eb157212342bc416d950a088c0b2c7d71b1209b41db40f38722078498a80a705de03cc0b98175019a05b41db81651b9a09c437184a30722078405381410a7a1334009872f09c503ce1c881e1262a03cc24686e31d2e15fa079c1e1262a029c07980c90e6a38f2079c0a705de0e440f0931501e617446e686eb09a651bc32481dd0ae205c40a0819b0a7a0faa10fc65500ad029e05393150b961302053d31505ea087c1278067099e029c0f0871105de008424f84ef05d2438c0a0826b28de459c8b28d890026001c00680f70f622ad4312818100ae46c43f640a7814e13bc8a3424f843e172c127857907434c542468fd8849f0e442e5821f049e0f9c1368065262a29e4310424f84da0edc98a8fd914f2123c127421f8b9607841c886df043e0edc7e980611d2e2c6a0f0c4b704da4c540f085cb074210fc03384c18946393221fc51d17690e863728a5d09de393403341e1896e4c5417482f504da078452e8a8883c312dc1da93150722134c13882ef09820fac1d0848b03c230bc21f8a710c9215fc270816d1b9a066a0f0d3150742122c25b827109820fac26f83b505d20e4417a84d305de13642bf85790ba213346e681bb03c1136698a83a1091612dc13884c107d60ed4174839105ea134c13682ef0a3a136403385d102e213346e681e183361924401804d0f3a07821d0c4b70dc20e8227acdd1000d138e324819a89c3174411144c1896e1b8498a84a30981137e25b83b5262a0ba41c884d304e20bbc13c864909be17446e684e10aea45940b6819b002613d437284c189820502270c2ef072212dc13684d3262a137c2e88dcd04f219241da827118c615fc27086e509de13d4033963307d513861c88c630afe0bbc25b826d09a64c5426f85d11b9a09e432483b504e21b8428e814100ce05c40cd8013098313040a744dfa3ae136e25184d98af2393c28e85110dc9134e138826d032a46bc00983b51fe112de25b8cb1262912de26984b707220ba498a86ed091a15e42e891650a123bea269c3911d2e13643738a710c4112de26984b709b3147428886e8896f0e442698e97096d134e631857e896f4c548cb84a30c4215fa1c8c3b107210ebe4ca899711a225da1c8c4b705de0e4498a83af09a6111426486ed091e13d48f384390c9d134e25b800708060bbc26984d11cf6015c6cb8b9489a70ebc1c884b7000e0bbc00687b109a61bb438884c90876135602b8d970c71134e98a84b7000e100c27a843905de365c02b800d0f62017c3f84439887610e41f542938526266a268c80b15090e4698a83c709ea0ebc3758391029d133e2e590de899337ec81d44b7896e13161e38c0509ee46bc2f782c32b5912de0ca801105de40ec99391af29124c521d5c3ab130512d696a8056892b325c08244858f46015a22ece1d004a27ec5f08006872f15543158c55216a265a0dbc625238211741d9862b000e06dc34980d2836f18941cb87e1036e17a222ec3251016277a1fac823067e117434383cb106d0f9608a89cc8767015c514436989ca13843a5431189660996051866484730f941fa87071159001e0038a1304722764188899d04ca0d2c33c4265800e284c132800714261e541d98a15047227640038a13062226743cc84b70d520da47ce898488e3044c1878b3888af1f841dc8236887f2a143e9843e88871f8421fc6e704da36221d4c429251908e60038a13047226743b983a8885b43443224417901a434459481f081ff083454183d7211a363c07f9227246d08b6406822d064b203492f432180ba4c0a11cc3210cf208e450183b3142a0ba44e38b73000e284c51d8a17027e4c0a11cc3210cf208e4192800714262ab43cc89f706a2) (ReplayFast.packedGroup 6 0x414006880b01fa3e4c7c189d481fb03f457a420393aa01041fe800683ef01240fb821f0406267a10fc98713b6015408a83bb06a623245738efd12d9080e17381f78f1e07dc0be83b283ef261c4ed8055022a4bfc1698f1d0a86267c0c8896c83b7009402a811500ba27540208df91605061e87f805682ff015408a8021216e3cb47c0909282c3539c010414f88322bc2034c05f063201a404889830b82017c18c80690122260c0088055029e1b1c1d2867b2c8e42cc29b8b0680d3017c03485cb0022001c0b0940b1a620e241168989001a0a446ee41618f16015408a831902c2202c6b18af512fa0cf4202817f0c32362457e87dd052e3ed4699824e82ff172c2bd90e316a2049a0b0c011000e00340bf800d00aa04543df85f702c105fe082897d03b626520b0c00d00aa04540b0873d001a0c6489c8c97217105865d8898880d3017c50380110632015408a806913ae00dc0068ebf176100de02a880b006d01a62e0898280bf017c03486250632015408a83fb02c101a618c8055022a017c03481619b46024602a85cb029e04cc726857d0d0207248068b9680d3017c00891d722fa00fc4b489e71d7e324202fc05f001a087411682270f16015408a8319147208748f5806880bf07e43c58055022a017c0bf8109069a34f404886b502c105fe0bf95851d2645f44ee417f80aa3bba048c5cb03f21e2c02a811502120d3469e92eb012227720b0c5cb13a60246a05817e80d307e43c58d7680bf281c4f388e72a0901560c38091001a044402a806900be0f2410f409180aa05841778069030e4aa402f83c901a602443ec822700ae39ec644405582c20bbc02a806900be277454c89da82c30154034818700be55040b08c5907b2569413b416184f2015403482ef030e4aa40b0800d020a080c0fb805682c305842e88055030e01a402f80d3000e0a941c488112b4a095464742a593ae140c4ed89631f0a274a0b0c2ef0042015403481872552017c152800d01a6001c16c89d70a060cd41c6816112c50cd602f8055030e0b6403489db13ba140c3d4880b06690b661c48ae8854b09e402a80692206041213cc055030e01a402f954100be089c0c3820300ae09e406982e90ad909e6006805f0792061c0348111043f080c25a41c7838e28f2101c18700d2017c4078429289905862d7821e80ab1134034878f02c20ecc0be80550f1e05841d9818700be4a7c0068203054a281a101c78f02c20ecc008800700aa4a7c0068187022201a417782031712156c95483491071080e3c78161076600440038d5312fe1e3c0b083b300aa4a7c006805f1cc227b202ac78f02c20ecc226806902fa09e4012800d05d20bbc0c3801100be01a4a278403073e14844058227170e001c1e480211852347c02a82ef030e00841018983114e168c415427980d211343c78161076605f402f82ef004227ec13c880b1852313a13cc01100be27ec02e80070792373c00642239eee015a0c3c187044609e41ec81c104ed09e611181871c3a001c034805f07920bbc1138279004a003484a87d900ae4c6420187f684f3061c034805f05de30f4010422384f2088c0c38e1d000e01a402f83c905de008411382e91c8e47ac02e82fd0aaa311c77242af899600346158025270d09e60c38e1d00ba01a402f83c905de070489c800d004a26644ea83cf05b1088e1118279001a0e4425093148447088c03182af0723173c42081871c3a0174034805f07920bbc01092e907222b8403491eb00be089c70e800707920bbc01088fd00ab1abc02a855505f9015602e88d100a90e4602f822710823874003806905de00843c7897d130e41241d9880b205636bc354838f8dde215a111c223055d0bf64fc92f90c810abe00682798b9e2104012818713022794034802513f21ad402f92f905de14cc01042238b9e21040c382f515fa0ba470e8a8901260f9c30e87e0830f01a402f82ef0b964c5400e84a31f8a393413c846517123cfc02482af0446034c86e8afd10161e7c340805726320bf40c3844501290bf6034805f079200740ab950f01290abe032843f0a49088e23285f100d2017c00686210022015c0d5838b044509e62e59315094615f472682e922c9093e2e58d46844701a402f83c905de12545b640a789ce4d54157821480d301a417480a707a9087e0738cd0814f01a423080a683ef017c1e481f6814f01a405386c507122bdc17790cd1b2e015c02f83c92b9e07de00681110d49029e17a80a6835b196c32f854d0c85029e05386c500d22e9c02f8dbd1b06360428e83d2814f01a4177805f0792034c6b18227014e202c26a40a7a1ba01a60538025001a01a44058c2900d2029c0128ec3001901a60538025001a0bbc03481ad2bda0f1c360808e835b0bbc01080570f0e3874003805f07922e02034c2ef0042015c3c3805f014e009400682270792573c0e0806882c3017c1e4822705de112401040a79c3a001c1778021014e27540fb8161001a029c17482ef1a1e202c0d681e1a07e0e3c89a41ad85de00840b0800d1a1e27d43c6880b29aa387476a800725ee2244668416180be1172053c0a7035a058402b41ad8852203c8e7416180be089c70e83c905de00843c381e0814f0ba417783d91e51017e0d6805f00ae1c6c10f405f85de00840d68685014e0034012805f02c20f6470e803f170e))) (q (ReplayFast.packedGroup 6 0x2144fa828b13aa015408a80571dda0ab2042c05b00ba009400680d302b202145a9888b041a1b141bc82e1292e047c07a88da810b015c01a8055022a02140374159804a0f5400640d380b6175444585d5004a003467a805d006a015408a805700de2cb43c292cc815b0eec02e8f068067016c01a8999133600cc00880070be633644cb4033806a48ac4cd899500aa0454019805680b700d4056817502b2016c4cd922b132e01b402b8fc104cd01b601a899b24560044141917280b7015408a80ad02ea016c5a2806d00ae4adc40b8df31d824ac2036c0ad00b602745a2405b815a016c036907a80b702b40ba805500b608d4003809183b2034a036c06d0022001c405809082b302b40ba803502b2267a0bacba7008e05d20acc0ad02b2011c036817513b609d45a7417586ee1b1415b415980aa04545a28ba704ea064404ec055022a0044003880b013902b605681591e0605d40dd8011000e202c0be800d0bee015408a8b03001a00d43bb8292837702b40ac8f0302ea0154157811482eb00d402a811513b626544eb82df0a060414006880b03d5056605681750376056416f89db051600d402a811503d701bc0fe89d2837705d41458035015a09dc02a81150323015c95b92b082ff0154139811482eb00d402a8115133625a44eb8273130502b636080ac80db0c4c0368968815b00d4178885f1e7d02460bf800c80b7016c02b803500aa003473385cb02224f6c02a8115055a041202dc05726324b0c1bb82d8806b0244056803500b6010400381750be630ac4fc89fb0322319c4058222832327940bdd4d5170e27d476a8c4882eb00d402d8041015a05d49718b6925360094006880b050105d602d8091006a1aa43638175001a00949804175806a016c020805d01220f240ba8e6505ce0a720bac0350d8e1aa402d8041000e024411380ad02ea06440bd8c67195e202c0108057202a0bf20c8c0ad006a05f40c8805682f7016c01a8041253605d436380070122089c88383aa82eb00d40208007015a1e3c4ed89d50406441c1d9922f13ad016e056838500b642f42e880cf149a0124123817b062e044c9b98174815b02b402382eb044104ae1768ec101a60032080c011000d02b6080800d004a02441e4803500aa089c8f593010256015c40b80ad0b962c8c8058020815b02b4095c035025607dc13a81ba825704040068035004a02448f5930105ce0034008800700aa07ac08a410181220f2401a80d305ce008469d8101006e16040fb806900ba22e402a8115080a35bc069800713024cfc4ad410180aa0b9c0108091044e0f24805805681230a440238091006a0b9c1c18101254e08a4405812a870700341cf802525810db63158056835b1ea42d485d481b7017402a83d90229024614880910202024460e880b05ce015408a80570f7200d45e0938a815b00d4173812a8123024406d8291015a00340088007022200d402a8115037606b459181eb804216546a9806883774e3c4ed41ad8b4205fe2fb8111035902b600680910222015408a87b3006a015c95b80ac8123036c02a8115001a1ecc14880350b962bd459183830122015c5e083eb10ed036e06d88168257015c02a8bc11a7605fa06dc00d052200d402a81150022001c06d838306da02442ca85891c69036e01a81bb03d61eac0088055025619dcb2380db0af107ae01a879d025607ac1fb867a837700d40dd879d074906ee0088291006a01547ff81bb01a20b9c04881131b9a006c26d88491bf50a4623282910022059402e8055022a00441ec429180aa045402b87b9006a3724003862b05ce3a120bdcb4502f6428a140c007046b4adc02b862b00aa111a01ac035046a070478840bd8b2e0a042cd4035846a02f402a878f13ae00d41c683b310160a4411383aa84c31b5c13086d4871b015405e89d7046a00d44c1843912d20e344f388d10b92089a21cc9d700aa4de408a403588c243b401a85d4846b02f40068025046a279c4fa8111071a25a42e28b6e846b1b04006802500aa045497182e7046a0e0c57b962c846b4b8c69d8235073d0fae006802100aa045469e8c0e874300342fb80550ef10e7e006802500aa0454a398bb6817b015408a80bd00ba0e841cf83d9801a30ac01295b8873f160405e839f255a0e84003828b2c2e17cc0d6439f8b021e3c1cf878507660f56405903e873f16041cf903e87a70ab402b439f8516015408a880b073e015a05ec0bd0743004402b878500aa0a2c08a839f85ce2ef205ec055071a045400380bd05ce11843608771001a16242ca439196e6015a05ec38d017a1e341c7c2e700410e361738c14817b02f4189c5af09f902f61738349000e015408a802101ce258c4b78353001a1b040e58113062602f21a9c7bf077e1bc42fb87cc8693332c003433588e611ac234880885b3358c2e59334855f015c3dc840b27150a9678e8056852355c460942799f3e015a13bc27704ea4e3a04ec09d001909de02a811504ee260c4cd827312d109de008800700aa04546a9897f12ca265c139c3bb119105660088159000d09563a4858103ee01a4010821f0b0207dc03480fd004104ce171874881fb012412a84bb01fa202c0994255802207dc8f58caf055e202c2d48227071e093e02a8ed68267015408a800d077e172c05291eb0266089c13986f11a15087e0088007132a) (q (ReplayFast.packedGroup 6 0xecc0088348802b024401b89d70066008402a81150722004400a8085006e00d44ca8055022a003436e8bc8806f0054048803300421e3c02d83b3006e0134084809d001a00944fa8ba700d22812026c037006a024402a8115006600842028d16806f00cc3c7805b07660044003828b0ab601340b7804d00aa04540198021080a00dc19f878d063e1e3c02d83b30022001c2ad801500720234056876d0d1605f2056c05d0eee2d14405800c811b00cc010878d051600542c285a11081013602a8115006600842028037067e1e3418f81ef0f1e016c1d98011000e156c14580150d8a01345d386a309522e442c2404d8f1e016c1d98015009a1b1402a8115006600842028037067e1e3418f81ef0022001c2ad8bf312de0d4c006902b0b4202342549238813b02444b48015010b202cb1d406d80aa116a02dc0330042015408a892d01221f9400a82ed1cf604ac006805b042500e602a81150f1e1efc3dc80d2806f00d4048899b006600543c780370766004400390e5132e15347508999174e01b44cf40378066008401a809113361e3491580551029005602a8115006e015c0198091004257a402a8115006e015c3dc8091006a00cc010801524562d6200ac03701fa00e43bb800d00b6001c02a8115006600dc02b80911b2e005201bc091006600d402a8011000e00dc0f0880b001a51fc2fb8c6b19b2266c04289d6806f00dc01a8055022a00cc4cf89db25fe28b44c34037806a01540198011000e1a1401b800d215a1ddc1d08104806f1a1401b4039813a017401c80fc813b017407e80f5001a202c0488033006a078201cc037006600d402a800d215a00e40824037802202440198165006d02460198021006a015408a809d00ba02443c58129015a01ba094c09d00661b1c0e092cb070502b604e80910d0a0104003803500aa00cc010811523d6076c006880b045e093c11386ef0f7e1a1402e82fd0aaa215c8fd4091813a024402089f9000e17cc0be836d23d1024604e805d006a02b404885cf01fa004400386c1078640ac532800d0e5e00e409840fd8066008401a805504f2045207ac02500722752048c035015a00cc72380550042045404884051ec102ee7a4918c812302b404e89d5004a00347af8090815b027401981c128320e0a04ec03500aa045404e917b132a02b44ed80bb1ac61b140068db728fe004436e8c948177027405689db006a265401980bb0022001c07a800d0eee04c47af83c10e5e191c0ee91d281eb02ec04e80ad18fe276a05dc033004200d404e899512fa0d0402a811522f6172c0c340ad8b0200cc0108055022a1a140348f6d00ad02762c08033004202743428069015a358c40b8d5a815b015408a8033004202742c0868500d2015c3dc84050b9600d468f8af0813b00cc0108055022a10142e580ad03ee210404e40ad815a172c0198035159a1b049b290c9098602ec0038085001a358c0bc8b63066601242bb8d890c321f4c0948a7a810b015408a87bf0776021205dc0111faa205a056c035132e267c36080f512ee02ec10280ac817700d436080f512ee00cc0108055022a02ec00640f5806a265c6b194191b6e00344ae80111e4e001a056c22711a102162fb8c94807300cc0108055022a101401a80251332290c4c04033807215840568041000e17cc01980350f1e03d46578133072e02141d940f58072009400681c10065036e400958b0c89034e0038011076502b60198dc1248a00e4012800d0d8202467ea80070be61b0401a92b90be6155401a87490ac2015408a8e990ac2132c0564039806600d402a8115007202444cc89d513f20eec6e09245292902460198091066a024401c817c812300e4019805500ae02449e782e3013b00d402a9254812300cc6e081750b960c6401a8091044e1b041e193652a6e12a41d7809d12c6274c4718f370b8a44ca04ec05700aa16d2048c5cb1b1e130c16a83370b35016e02a80908073027402d803913a9016e02d8032807300e42a680330d0a027406980db0022259c07a880b1856005a07ad07b0139036e1bb80f90b9e295c61182570f51034e04e837700661a1402a811500ae0b643c189d500820054003409d806600d401c868500aa04548f58049013a015c3c18f970b9612ec05284930e361534670896329ea25f204ec685006600d4099808581fa087a01cc0390d0a1e3c3c183b3013a00cc01a808513a5027601989e500b7172c90f40398d0a279401c805a810b04cc07e405b8066172c01a8055022a487c1718255010201ba01cc685006600d402a81151ac60b8c12a899713a60a944bf403380b60214650803306f2016c0428041006a00940068039256e0b7c0be880b0f121e9c12786a913ce1bbc2a6907b045e3f5a01cc08500aa045401c89db04ea05f41e94039804a003402d80850082001c2f9803913ce153404e907b101639ec62a409d80aa04544eb8025001a017401a806f1306202c169822f049e089c4594039804a003402d80850082001c02a8115170e01743c7828b220e4ac41d9880b045e27b433390428067016c02a8115010a01040198057256e39ec958403380b602140208033007241ec40580da80730274012800d1016015408a8041170e001c2f9822f289e100c7b08038813b27544b3817f1301021602d808513ea0a2cb0b803301a6027481f40d380b6) (ReplayFast.packedGroup 6 0x17401980150f1e00d41d98011000e502c3e285d5007e27ec6ee913b001900d6019801500aa00d400693d500b70b9c14a40358fca132c30480410f8600a400a8033006a0c340d789fb077a260201ac01500660dfc2ea83c2806700d402e8033002a015408a805b00ae01b440895cf00de1e1c72b802080db016c02b803500ba00cc02a8115001a00944cc806d29aa3bb40888609218631844968bc913f600842f8866880db01540068035004a266402d806d109608c2036c035001a009402d80570066005402a8d5f0f0e0ae4010405b806a00cc00a8055022a433402d802100da0034012899913020d0455e86c101763ca2036c05b006600548668035009a3ca202dc015101e395c019404f809e3822026c42d082d00d60198029002a015408a86c126be00d4408880f001a015c02684bd0b9636dc9b28373219200842548787233e28dc4bb88431ce9013601980150d8200a49af803510220034407805700da00840238055022a01344cd8bc90be23afc46a9065140e0ef40c1404d80660054014803510220034407805700da00841b983c30b42015408a805b0f0a467c68c854d13420134688800680db04440364035802a00cc3608f4d15ae00d41c08d96806f105c006403580660054360935f1e9a2b342d09135067a2b5c01080551bd64d540f78035006e001c0e284a3014e1bbc08a878f00ee0ecc116879b001900de4cd922b05062dea01ac01500661b0456b8deb1e9a4d540f78021226a0cf402a81150022015c6cb8076806700cc02a803700fe00d401580dd0bbe12e203fc033006e00549ea800d0222004402b803900aa2a44026c055030a05242758d8e806f00cc0088057007200dc96a8033008200542e580350356408c1c580a4806b00cc0088057002a4f540208055006900de019801100ae00549ea800d008201543128111005600d657b8db706e6131a019c037006600d402680150b42132c8818f89011900de0198035133201344fc801500fe02040068811251200dc046847b01150236019803500aa3e5a045c98123d6089c4fc900700410206014801500aa0454304803f1f1217046c28cc680ff015408a92f9006e00346158bc8806f00dc00a404d93f205ec0144037902208ba01ac0150f1e01fc1d9822d000e00342fb80350052015408a80371aa6013203fc01500fe00d48eb92c3000e18ac84f407f806a003400385f700aa045401b9181009b2f244cd4037800e17dc20e8028806b001c01480150b9600d402b862b006e0dcc5688af7001a17dc026854d192219844b6819d01f231b463481370a76012412083d72496193a026c03500ae1e0c003803918f500de02a8021000e00d402b862b08b500d62e58581002a00e48be803f1a4e008409380690be208b44cf8a19198a0032019c0290a9a00940068033002a20442b0805d000e15542e0822908f6008401b804d006a01fc00a838b0ac201742aa8029009216dc2f98eb10ad602c432e819d22bd01fe010856100ba00e47728ff71d610136012800d0ac2005401985c1102208a402e80070aaa11ec01c80211dce17cc7c489551dc900de012800d0ac2005401985c1102208a4003855508f60084954878b1f122402019c0070be600a480a80568053005402a811500662794012800d27aa001c0148057244a00dc65589ea806f015408a8037132e00cc4f28025001a00a402b801527aa001c408805d2b9e01bc3c289e71dbe46e201bc01500662794012800d00f63c2400a803313ca0094006802900ae4f54003922500aa1e0c70d4029802a00cc4f28025001a00a489d87c480530054014803f006627940128037063200349ea8e651022017401c85c108460a72014c02912ca00dc01989e5004a003400a93d513ce022c7fb402980662794012800d002a20447c4938d00662794012800d002a3e249ea80370632399402e80390b8200a414e403780662794012800d002a204422680211e4210bc56c8ccf185e14fc01b8f89086e0aa45fc807f032e06c411e8ee0806f005401989e5004a00340108ad1085e11347908811035a17548e7847a806b005431283fb002a00e4312829f082e35fc13a4033802a00cc4f385cb006a00fc4f6940b0022001c1168039001a02046e740358066279c00a803900ae00d41bf8af7006e01344f5871b010a1fb2043c5cb002a0dfc81e80d1201a06aa042c6250c561084003404d8066279c00a8057006a172c63c84aa806f00cc4f3801500ae00d41bf808515ed00d601989e7002a265c01a8811006e2bdc02680858f063c22026c00d00aa0454363919e806f015408a80150066279c226833d010e3c8201ac055022a265c01989e70b9600545678f4d15ea00841c4878712fe467c0068f232b0a3c22019c01500660dcc2c0803523ae204401b847b2bca015a01bc015102244d201ac033006a013402b805b0f0a00da02dc057002a0dcc2c0888b174e1b1460d820d0b42011c5d982d708ce067c003404d802a1b048cc4037801a00cc02a8115233e0ac201ac0370b0200540198035101e081a01ac00d006a27aa01bc9eb001a00542e08035a302015a019c28b002a00e402a811500421e3401a917d006500d6010878d00aa04541458039062625940738ccd000e0044019ccd500ad005601b809113ae00544b185af00660084073878d0a06015408a878f125a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b344ca836312ba265c19e80f905e205bcab2817b05de08240f786b117de05d44d088df1d3d042e766815904120cf44ca836312ba03e40b7956502ea05e40cc853b021505d67668159067a03e40b781752ac905ee19e81591d9a26541b1895d01f205bcab28997067605ec0be817598da05d20bec1591b1e0bbc4cb833d1d9a26541b1895d01f20bc40b795650d6212a425f88df087a528c39f89a11a4a3a7a0bdc33d02b23b344ca836312ba03e40b79565058605e6634817580ba0e520b7c20d0676363c26192370586167a0b6c5ef000d059601b87c100d1058607c90fa801b00347f2415b801a10020acc00d12510556006823e822f003408b4149801a20fa07dc00d01f504de00683ac826b0034563402d801a00b2099c00d242504c600695b682570034a4e4129801a56aa093c00d2809048e0069466822b00341254111801a4cba082c00d270103f6006934881eb00349a240e7801a4922070c00d26e10376006949a81a700349cf40cf801a4cda063c00d261d02ee00693aa816b003494b40b1801a4bb2056c00d255d029e0068b56814b003442d409d801a3912048c00d1315023600688d2811700344ef4087801a2062042c00d14410206006839280ff00344dc406d801a204a035c00d144d01a600689ee80bf00342eb405b801a282202bc00d0bb1015600689fc808300344d1403f801a25c201cc00d0d9100de0068a1a80670034a3e402b8b9a033475e4029801a478c4dc844113bd009602e860a804300347f0401f801a206a008c01f1d12004495d401f80420384177802101c20ba40068021000e1ec451389bb134a0d148ab801f0e5e28743558028803f008401286e501c2007c2469314803f003401080070f6200ac4f08a2722ae038400f91f5137600943ad867b0d52297a00fc02b0042038401286e704e21b948ab85370c8a192c21d801e8057008407080250dce09c48ab80330c8a00aa019c00d0042001c3d8915701c20bbc4dd82e9134a289c1d483a3143900ae0068021000e1ec451380e105d2269417789bb068a1d6c0de402580420384177800d0042455c00387b1018e038401583a90c4a10a43818fd3004a289c019827102da3a5ca1a867302ce27c42bf8c2b18ed00ce0068a270c8a4a140358a0a8057008400387b1006600aa01ad21d250900ce0068a270d6e27c2015c00d0042001c3d88a2713c2117c014c75b2739007e006801e804b008417a80e0804300442049315006a0034008802b00421eb4695402189f217b40088409006600845058011081200940ca802913fd009657680250c95008627c8011081200d40108aed0c7e243413882ef28de1bb401784c9076d00d60088409006705440a584f903e64434a37806709d2004a015c011262a1022010c0110812008401591af098a1834147402b8022102498a802113fe004420484f915da00941e3802b121a00a4505402b84e251bc28e94348053003451382e905de26940aa89ba804b2bb40a49070804300449938408802b269c3b98cfa801b1e3c00a800d004204d41d940218082008402a802b08b500360068025000d003601a8037140a00a403f83390019009601a8037140a00cc0128055022a0044526805712da23ac4c382e702c100de0198025006e021c01a8037002a00cc01285cb18f200340158029000e17dc01f9271007100fe01980251cbe005401980250b9631e40068035006e17dc015802921fa00e6648896c806f00540198123004900ae012801500660dfc02a8625006e172c57b91e72816015c315800726a200aa01bc625006a00540888275006e0054088803f1cf500d6019806d006a021401a8783007100d602d8029006a0874342807f001a1ad400a8033004a0dfc3c783b3101e017c57a8021041e5414503405b80521a14036807f001a016c2c085b3022201a471388a1000d01a6034807f804a00cc00a881100f70fbc7f187de80db0054019802500f600341bf8af702221f1434292b700ae00e601c8b3480b70054019802506fe016c02b806d001a01fc8c08edb0f5501b602d80570d0a01b203fc68500b6015c019807f0e361e0c02a800d230225a40458085237901fe0128465006500d600a8033004a0dfc01a80811db62c843d5807f011a033c55784cf0092091c4228258811b009401988eb12b5022e01280870065020601a805b00ae00540408035090a016e01480150066009400880072816354c76d4035804a0054019837f006a022c02d8011000e203c2ad8af51305016e01a87650d0a00e402b805b1669022e01988eb0049020600393d500d3460400640358d0a00cc0128035010201a41c74081806a1a1401980250052015c02d806d001a01fc04380070bee324203fc025006623ac4c1406d802a00cc012837f0072015408a91d71022010457a80210832558a02dc015006600941bf805b27aa204457a8e7a80b7189402b8015006600941bf8055001a04442e58af70056056c225404185ce00ca01fd3d5001900d6014828b22e5009601a8033002a015401f800d004a01b4407805700fe4b8c360804100b501fe00a8035007e0034012806d101e015c23794d513ea344400382130f2101b60068025006a0054019837f0052319c89a83e113e900fe00a803306fe227201ac01500660dfc01a8025001a204403d83ef251202d433a8a8a806b) (ReplayFast.packedGroup 6 0x254116808b18060f9409087e1238a0f9c252868101260a1c00e81570e721a9c29a85310a3d055e04b823d2451048686e81010c32185c3eb931503823ed4251930b048224241db8cb502ae064c40440958122040437780550516025419280fb023b145c28c86810392024a04ac6f30dea023404585f30d7615344688d4b0e2e0684332408980060ecc08086ef05f609d4133806b022607040448681061e01a43f085f1012a130c24880c78a22090204accd900b5022624984a3001b017402a828b1799000e0428003008200341f282e705f9003600182e90081000e158800d011202143f286ef00060f94133843500d602b4063830d010e025407a82c2812b0c343eb8223041e0bec17782f5262a07ac26186a900d2153404a867727424d34102859f02da165c1b58121023a0ec46dd8474812b4c543408491045e08841e38094818f17c402a862b0625000e17d82b10112015402e87e50dde000c08280c70be2180403587e10fb60bc408b80870a2e128404940c78112017400682b10fca000c07a81050eca0e6417d80550dde0c5c13380c700d20bc408b84c31f16124c340849103da0a5c3f082310b2e167c07c8056862f18ac04480550627315403442f391ba00fa158c00d0fca0ac407a82b7a48a0412158c00d0dde099c0358089010a071c81b429f841a476a0e3c2e10d8619f433d87e508060a7c04181c705620f9420c807f041a525a158c0ad1d2e384a14fc6c30cf61f9414f848b26b62eb492280ad00fe10641f2429f8fca1b0ca9b41bb820a048c694400d81121bbc14f800d03760adc3f28087061906ee377808905e60a7c0068085006e0ac418983df0fc2088c107806703ce54cc0dd82050d020ed49d0816c862702240428055006e0034174804100d60c4c177807e86271ed404689490e5a381420f86590a5a1bda006c3e501120a7c042800d00aa00dc3f280fd062615642ab8c5f129218d431b86670f6a106c258802d10ca098c28343138cce0174189429f810a00dc33387e501fa015402e829e861b47043ee820f23890bce17982df06190c4e3da876c861b0244042803700fe07e45f7803701221ad403442f3810a00343da82f3011201743f280fd060b0b9c037408981120ada179ca6b00fd0bae697807e8427128c33d4089811202143da86ef04260f7c3f0821f086a18ac3f282ef020a1fb2109c6ef010a022417582f3006e10d43da82130c561f841f783f10a2e129433d86810d8607b400e87e5022e1fb2109c3e50fc2145c252857f0522084c3be82fd8e5601fa179c2eb0112021437782fd0fc20fbc28b84a50afe0bcc01f8f2500d242bc02d42f3810a042417942fd9eee0212179c5091d6608d2175c08505d600fc10f862b05db17c4648806885d7087c31587e5051e00dc63082e3820a03d41d38c6c85c31b0c6fb428f9eee087a044c2e1007e099c03587e5010a0b24044804101160f941dd82e3043e18ac14742e38fca1bbc04387da85c3099c03587e50dde0b84020808723b90b86133806b01161f9404390dd1f6e0f9216fc2ef07c90abe11182ae85b333841f242d796060f92164c08721b90b0e0a48c6107650a2e14580548583346402d42b980b605247fb42b784ce01aa158c14918bd0abe10780668413015c2cb42058412081400942a99f0600fa152c359007d0a7e3da8ab6853b338404542958b9a167c28484c300f10a4e589805a852308e4a1b8006834f3dc46aa94eb046906860d381a1106d0a3e20587b50fe61b3c1cd428b8b6e01a2141c8f100d10a063de92de84f710f439c847308b109e63de832084ef01540a482c884eb0b9c12c427380b6336403442678de2021212cc259132d0986085879484b301042e1825702162d2212ac99f04ae01040858255095a265a12bc041027e2e6c4cb40e98be601cc336866f04ae332c43e80e90f25095e6168d93091109567ab8040827f04fc067424f947e01fc1a3809083cb189c0f241d38986074a0eec0fd03b90006378800083831ce40e041afa4d606ba0d6c80d0359092e030910c848f176c30e401b8bb6006a0abc5db02ad09062ed84fe847f176c27d423d8bb61402003c5ed000d08e62f38006846b17a400342318bbe001a117c4f3000d08a63068006844f184400342238c2a001a110c5e3000d051e0a380068297052c003415182a2001a10fc60f000d084e2768006841f184c00342098c7e001a103c4f7000d081631d8006840713e400341f789e2001a0f9c7770f86004470341eb803a130c8c141e58be60cba0f0c7bb04c10776067916c83b704445cc41d982222f7a0e2c78b03c9070604182f2837701942ee402380460c120d7c5d3251d009e92880368017009c005415382a6017203bc78700ed06b61f79272835700bc97d419f858245d20ccc6c3154d05be1ba816e832b557403541918e0a2f620c3d57300810616a978068830754b402a417fa97202120bed36d076505ee9fa83e482f33ab404841758472004206cc0d90121042e08583570ee62e6c4e9416f81f205ba085c9970216266c9158a3b132a0d8c4ae8ecd02b22e6c3ad8175134e17ac13d956482eb3b340ac8b650e22174c7e0410b932a0d8c4ae8ecd00e6056419e80f9132e05bcab286b102f607bc08587110d2a12a40ba410b9d9a05640bd8209132e042c6c78179134e3ae4404417982b2)) (q (ReplayFast.packedGroup 6 0x640ac814d006e375c0a2414d8032056440681550d86127466f4145820200bc1f287bf028200640ac852903061554406813f01d61e2c19280fb0a2e2a8c28c82f71afa056a0a0c1c904020564017806b00d2006400b8155028200dc0a28d8502b5051611e81e70852040403580690bee336402d8645114a20246fd81b101ee21240a28067050e451c277815702990a1e28784a107c6053211ec2710e6e1b9a0a0c15903920804214802f0032055471886c30282000c39780c9251a19143a3414182820722100c1c9005e01ac02083e5078a17d408041f39b7e1a4434782011051079e16e83db04da48b20e4c10502fa00bc00880eb0082005c0ac81c903ce18dc31a81f302d61aca0f9c02f008201ac008808d03e6181c302823c83e700bc020806b019e004404687c70df61bf40f9858e84f7408413a8731078e004c0d880f702a2066a13ac6e504df080c98a41e780d215340358011011a07cc330860503ce08f656d858e83cf00440b1c16b1c0a058c3f641c980d607cc0358109089a072431b8635103a1c8c20f846c83930044084844d030b05ac70287ed0e422072073c731039100be073815501d60d1412c89a7005e1b0c7e0402f83ce039c075834504b205647de8253005d039e11e81e701ce033ca9a930281cf03ac1a28019002e05540ac818501ca056c12c89a704ca267c14789a7015a039a132c5cd05c21b0c6c48332830b0614075834504b2269c039899b05961d6c91587ec83cf079c0c1423d8d6e061200bc0eb1126005c0204231802609bc735421b80d601a40a480210a9a34120b4c7bb156d051e5b9805a81cf1cac4c940198032039c0a380eb00320d1412c8fbc828f061400c86ef19e1039e380802f819e2e6c0c24019846203ac0208343007e0064377815502b20cf411e806d005e06c40d980131fa60b6c03580cf00221f2407383b9078e11da017c23d046201b403580cf002204140be80eb00820064377815502b20cf401782db002609940d58479028e10641f283dd23923f4c289815b18c24294312821a828f40dc3f880850c4a18ac7e98147046900be008847f08fa00bc14d8403078e1fc41ff86250c5605a411a42658dde0f1c43883e4847b1c04118823d080605f40ad87b5086a04143f7423d846205f4380815b02b203ac0208343007e2bf40d9843507e60414226833d08f21f4c0dbc7b50e561fb40db83e484630564108806b02b204fc08c8100845f06c466980f70536570c0cd40198dde03ac0ac801904b20d14108814181d609641a2806b02b204fc0a0421195fa0fcc07d4019842201a4108817d0dde056419e80191fa61c04067806b00da350c2f885f7040e037400393ed0e51006610880eb00820d0c082817d02b20cf40ad84350032077c035806d1b0a00dc63081550d861bbc0be90a5020a056419e8625297a11b410dc403035608e20efc7b50a9a00fc0828afd03661fbc38586ef03be0b1c3a940198dde0062108c6ef01d60d140c286b70a9a07f43808fbd0e9907f60678b9a83d734644cd41e799de06120efc403083211d48e483e48393081c37241b98ac608e40fb8516833f052c11a415783be1a02038c6370c6a1f9c3f58755050a0a8c03881b88277052c231412d83ee08e2075c18501d601fa06ec14b000d028e17d835b01b1026602d835d12d1020e89286c326b619ea03cc20d2119005e1a1803e801b123c5be400380d2099c03580030766005c00686ef045a022c04280370e26199c08087bb11a20594048819f0132072403c80831e4a28d46c44083806e1ab40428c85058e08b4051808103d6022c01f81a9008201fc08084a9179e0f9404181e71b121f842bf91c507d2459476c91f902ad020e7da80dd2ade086c096808302ae4712051cfe303d204ec2bc4079845a022c38986ad011a128c18184b3014607f40208079039507f6251807f045a022c5e7931507c907ae0e682e48393217c0e4409980b605240fe8098839308b40458085006e1c4c46880230121067e116808b010a00dc38988d10122049c6c784a300471a0417781e71b121f8418a857e802f021400680370e261bcc37a826700d6199c00183b302021eec04686ef00aa17cc00e80690d5a16dc00b8023011605762a68d9304c904ae02a85b70a9a1ab42f98713011a0c446424023806e1ab408080550aaa017404287131582010406d807f024e3214257856b1b7e008a06dc80d199e10bc06d819f10d5005e0808055007e04ac01f854d020201542f98017011504ae56081259f060102061c1011aa6016a04ccd5900b50226636908318d1007602a805d02550036044800307660404377826700d6007404a800d0d02363c0e4809303da018414b87e10be2091c13988fb04f63e34120400d813219dc6c7849302023ed40064099812a040433e8d8f0392128c25081ed00c2091c4a640958d86449433d848b1b1d007600183b304ce01ac0448041010a1bbc03f801d0d8635c4170867b042212744068159012a357437786c31ae20264020867b093a203404583e50776101433e81d105c21bcc37a808d024a15846c484a5129a05742d2884d05fe3eac0614125894e2eb409240958d8619ec33e81d105c202543f08d89175a14640e0806726163a5a04ac3b9238a129402e8300803b0224048807f00060ecc133806b0082021408086ef00d2) (q (ReplayFast.packedGroup 6 0x9201dc07301be00ec4df81351f4a22b4011805d018a076c9228304807704d401180ed29f6148c2dc810b06c208ac0a1803a81db017407641438e160b9c12d897881bf0ba401180de824337b44d040ed9736279206fc05d258a0982066d1c1061a088c57e40c5826a3e948f785030fd9030e2aa85fd2be102be1a589bc81572dac4c340a98f4600da04bcf1d0081025641e8659081a03b201dc05d22520c843ca86a90f7a0d5c7ce8996804702ac06f808b0396025438080970152008c04a80df015e072c055808b012e02a41f28701008201fc6ae81930b9a030c30b818f007646d490340c3815e02ac04581cb0082037c04a809707ca01fc0c985cd1aba02a438085630286361c06281730076237ca2340af8156072c04580df012a025c05780a987ca1c04020872f04821b9c19a81cf00fe35740c980a90b9a050c02582691b11025e3808035015e4c54251821304d600e404b812119ba158c27791c4815f00dc0618068806b08f43978241152e45e419a8034812b02ac0348003010a025401b86ad17f502560e580ab0082022c06683e501be000c034854d015e025419a807f032609941184193880a3eac01f409580d2153411880950d86064a057c1cb0156022c066800301be01a42a681e3066a357411880df066a072c71886c3015e1914470886d0e72011c04080131876482c812906c83c71c346c480690a9a08c436181e3032702d40c941e39b1e17ac0f1419387ca005c03f8d5d16ea3caa066c0ab00d2033401b86ad03250336055808b019a01a42a6800304621b0c6de8cde819b033406fc0df010e1f8a06fc0ab05920f941d9808b01be0894315840b086a1fca112c0ab0766072c020808b043e069c2e68087007e1f7c1aa822481bf02ac1d9808b05920f9420580850f6a0a4a055c0ab0396037c12c810b07a2274a011cd8f0946084c011803884831cbc37380c9049e39743619099121209440c5cfb51b1d02ae0e580df04b21dcc08580ab021f292c9ce40ab8156043c0e580df04b2042c14d833504ea27041dd8b15013a099471940ab8e1a362408781cb01be09643b9810b015627041dd82370ce61e542d08333013902be3868d8915fa38c436181af0c8a341c90e8801101248c4057818b0efd078e02f8fc4821f072c06f82590216043c0f1872f0481078e87a8d8903c5043e0e580df021e096412582758396042c06f83d104b1092e82d89ea821f037c0e5810b021e037c066d0dd0fa62bf438580cc848309640f18121047f00e49d741e38e021f848e284a503c5048638081011b12185c136824b1ffa3944251823e821f096417793150946115c66f8120819b04041779315094607047e2857f04820334639805e81bf09d44e982750396265408583d0816702cc06f810e853728ec58a42758396042c09a808721ba0a6c20582748537264c1e889c083c3023400180850e26078214bc4071d4506860d086650cc617e42c781f2852b197c32d8d930a960682148c2ef002d0a3e07a828e82971fb43888442800f052c003857f0af2033402f40218042042c143428f82920ab2144c5790666129433991c6850f2c542b98798834f069c2bd42858202090429b85392c71001e0038f71046909d60068134834f0a440d38578849f0324397874684630ca40484225844a0f92110c59918de165a0e5cfe303960ba40688afd154a1f842528504840f093c520808a8403337c17084a51b124bc20f1c77303c507ce31686b2839310341954193810a000c01b8bfb00d105ce0338d890af605cc3f041899eee0eca0bad10f00d1059e6348fdb031231b2006c0731a12087c0ba800d0a2e0f7c1f982bd0fe21fbc5898625047208d428781f71b3615e42bf9397052a0722006c073001a1fc415e8d09043e059cab380dd0406326a0b3c0730fe21d6c3f9808f9736565a006cd09043e1f840398625047208d42898193001a2bf40a58167057a15fc9dc848d1aaa514c33981af0efa023a0e4d037140d064e10f856282eb087c3f28073010e1f7c3ed83b9032618943f88175057a042c1448cf9046e3b8a0c9c7db0fbe0a6c11c82351546570a0bec2070471056e092803e82b342ec2cb415783ee1baa0a6c1e91f8d051600382390326348a0a0c71104ea10d2075c4191715039e10186e4818339440ab402f925a0f9200cc0e703ee45440038239032608c200bc14502fa05040178019002e03ac0ac80c100aa0534056815b0fc2145c0c1808501ca07dc3728007064e08e20c1c72b07c9056e0a2817d005e050400c814d015a0f9467580ea829b050401780c100aa01a42a6814502fa041400b81590be2087c3158c61010a039402d8021212103060a2817d005e03040a08069003205541fe814d0446083c170806682af09b47ec83c7044250d20a6c0c1028a050400c815502b205340a0814502fa00bc08280eb02b211340ad8435036d05362b080ad0fc2145c1f881f70f2e4542060c145020a05f40a0802f00d200640ac8037029a0f941ef81c900ba060c05687c3005e01040468017021203ac0aa821d0be2079c38d86ad0a9a0a140f985b702ae24c46df80c1027a226c24b840f09b907ce38d910e83cf1c6c35686cb00061b6a0e4c02f006e00640ac80f10fc20a3c0ad41578b6e1c6c35689310ad61dac62a863703e5053601780371eda03aa0a2c141005e) (ReplayFast.packedGroup 6 0x83c538806704da030201dc00507be559c13780dc80634d9c26180bc801b07646bd942308320032011c023000900b61b280d880470df4086401da46a0012007c2b32aa9002e03d8005800a008c028828a8013199c00e4005807a022c3e180230076002c00280090e0202dc177800f04fa040402a825907ca017401680a706aa036401f803101f20bc409b886722a100c601e8134805b17cc6c982f9077631d414b80b900ea00b42408d8e801f0174080825900aa030c36585f30aaa0234007809f0279003e02e808b00aa0f9406182f9006e17cc0468031001e1ff433284530eae1aa409840318be6364c04582f90776023463a8297017e1ff432c81a1123220b4022806909322d02007c03701160b3438f8164801300ec0808023007a015400285f301160234005825900ba021401883e507760be4004825f012a364c63a82970d6602e4007879300eb0754180400f820202143dd80030cda139436c40098076002c12c803d011600c41f28085000604040118055000a023402e800f012a01d433782630011025608085f30116023412c80a706aa036401f85eb006e1c4c03486ad02b901d62f98d930776023463a829701722092018c2ef0009003e061810080131eec36b80310db1001601e803b0202008c02a808b011a002c12c807f002e17cc03a8009000a0f941dd840518ea387c5f4800f052e11546c986710cb20b4442a80ed0c4e15ba002c07500121c0401d800b04b2008c01e805500fe022c00b823d000a31d405f80b9012a0b4422a8403025a02dc32288090e22059204ac03d011600ec080802300aa17cc6c982f90d96002c12c83cd0f8602542c080b7006e07143388855016603bc0ff8322800b01d4004800b002e00f4002807e801302dc0934005807a022c01d8101004601542f98d9305f2002c12c83cb0d960f3404687c30192001400480950b0202dc06f80370a96161c332844f2181032601e803b0202008c02a85f30016096449880b3807a022c01d8101004601542f98d9305f202dc01b9315038a120401640958be6364c17c8555011a016c0a488f91996336475080ed052a02542a58ddb0556071418f858f027a1d3c0fa888d0d7d01d601d800b04b20404011803d00aa01fc04580170be60f34046807507ca0eec2028c751c3e02e40078d6b052e11546c980910ce2196416888231062215407687fd008a189c077904502be049c0f7923900d212a424c84d680eb00f404280030076002c12c81010046015403f808b002e17cc046805d01661d8c3c680f318ea02e417c8d9301920b4422a840d063619c403a84e50ea2075412e81c280eb1eec03a827f0db103262aa85f3079a023406480df228201a2079c02300ba00ec080800b04b200f40458055002e0be404581010be6364c1e5807f01661e34093876300060f3404680c9262a070498580df0a96199432d84510c4a37143a940df800a163c1fa885303921acc0d480ef03f60c72064c085000617cc1e6808d01be0da406484970f76163c35987190da9037e2f9893081930214001808d0ea200b42d282cd0e32152c3a940b3810a17cc04680b318ea02fc05c80df0cda19bc3c982f91b2603242c081e500b5037e2aa9043010902ce2f9808d079605a4336866f01e6160417c8d93016624c406f40f3879a023402d82f90aaa14ac2a58ea081bf1e4c064c8530d6603bc7b540b7801600ec01187010e5e03249d08cdf019902ce0d480b30d0e1d443c9867102861514331405180464b1401ec0230016042c328400b8016008c01e828a80170b9c01e808b00fe0ba41f2840501be00dc00582071ade0242005c03d0076002c080802300aa17cc2aa805d03d2310c7b1400b807a037c01b81270076040417483e50f7e008c02a85f30aaa022c02e8003010a199c2b382f90ad61c4c0f0812b1a6e1b5c02880b709ca098c00540df8076037c38080c481bf00f401d8101004601542f980df01e5050e31481f2826b00ec0118055025b016c08087f500d103ce01e8069007a00ec080802304ed03a602e8c4113f100f601e8023258900f61738023007a0ba43e887ce818b1cbc06482bb0dce094484c848f022500f601e8da7018900f601e80c501e6037e174803b02021554011805d0ace124c0898c73050a1c2c28884710fc100f6074803b020203142aa802300ba0ba445680df13ba26ac4eb803d13b5037e07480c50046017406f40e980760404062855501e6008c02e868505d222b409688b713ba26ac28189d718ee03a46ff412d818a008c02e879520ba148c15f836102860aea079c03b020217cc01d802302023114079408780ba021a06fc523136a0e544d640c58046315a043d2c50f2900ee06280fd02ee04d40968ce901be031407e8177011604d416c803b010e05ca096c0c501be03f40bb808b007604d4312862b19c20f9409681890446067a0c4d1c50076021c78c412d841e04b2062c17701be022c01d808720ee1b0c06241778076021c38887010fb62b2c0bb86e70dca0a34551806682e733e4111820f238a3c6206fc03b010e008c02e913d20ee042cadf40cd8e021b9c372890927423d8a01dc087026a00ec0458085086a037c07e80cd006d03b685f858d0bfe1522066c18919c203341f240df826a00ec21a8085011634640dd805b248a031604888d100d100ee01d8a4b0046)))) (q (q (ReplayFast.packedGroup 6 0x7600e8007000a013404980b4803b001c03980090122000e07a83b300f6000c0548084800f00747f5801d010e001c03f80ad076600b43808023007a0f940898fbb01cd008e0038055003a02b401183b2805b001c00e80ad0766021c03f808503060ba400ec005003a08b400e802d010e01fc1d980830e0201bc315803b005d020e01683b3003a021c047807e807700ec3db808300090076016801d000a0c9400480fb0422047200ec02d00aa0ecc0598023003902ce01683b3010a002404880030153120c034408785ce021c049c005064a001c07d85170a3200241788092810f021c00383b3010a1ed4001843500120bbc16280ba810f001c1d9800900f6016c00e82ef0176054c054401d800e002401e806f00ba02ea004c01d000a001c04383b3020208b4192821101f6145c1ef85110a320f9466f82f70f7e00dc0048084810f001c0438007016601543e180bf006e1b0c034813107fa00f205fc01d000e052405980550506016a059c01d000e02cc1608084815b001c00283ef01f5021e04282c1003b007405680fd010e049a056c01d000a013415b401d800a001c05683ef01f60ecc173801d05d20f9401b80b98e360baa056c007000a02b4080880d027e013403a8037010a199c3dd822d156e0152056c007076602b4088924501f902b603d80ad000e491401b83b3086a000c0ba40ad800e0ecc03d8041002e02b405c803700d2001c0f3808481731b0c003800500d202dc0848387000e01fc1d980850f6a10d400281df038e388a05bc055007e015c0ac80e301a902b6003807f076601ec047c435010a0014226808f043e06da047c0071bda021203dc007000a1f0c03d808f05de02b402e80bb01fa02dc06681310e621a6c1eb886a816f023c177800700f602b402e80bb00aa1c0401f80b7022e074c101946f040a082205bc007024902b600383b3000a039405b806f05e200fc0f6862b00c20fc41769566811f001c03d83b3020a023c02e80550176008c01e408f800e01fc08283b300de18ac0178007076601bc31587b7000a1c04041c3df029501ee00383b30166015403d80c30be201a480a808280f7001c082807f00f6001c1d980371fa200f47b683e480f702cc00383b3000a1c0436182e12c6e01ec1578205037101ee02a802387fa01a2005c7b9029d001e03d8005000e00b40d683ef22e22034080800b048e01840b882b5067a08cc016807b000a001c4069171035a0404005824702e2008c17383ef00c20ad404781130916015c110859b0c8e153a047c005000e013403d802d061600e433f400b800a001c016880d001501ee0028007005a06b48b8810106f601ec1238005000e00b48b883ef23c901ee0028307158100b60038259000a04fc04780a3037a0014003880d00ea096404780a3045a04fc01680db00f500b6002800704b2023c051802d045a53ec05f408f800e023c002822d2589023e0028007010e005c047402d800e00141168259009a00b404380a30465023e09f8794810f0014667880d085e200c29f8087011e453c3a0943102c20b6c6ca81b51a7d023e002880d06de10bc66788031a2637ec43d818d035611e445886eb0a22145a043c00506de333c026820d032d01d66818d9f0c8a07c2016c017000e0964002804d053500561be81b3019604e2003c00723fa3fac00a8007800e3fac01680458f7a0092016c02d000e0074006c8f7011d001e00392c504f2001c006805d008a00b4041808f248a579435b807481070014380803d0106030c15782231ffa4e8406e8bac801b005c0438007800a00b4022821f001a0dc40b3806f000e02b43de80b90ee607ac4d040b980e64642056c04500de087c0168005000e069c2d085cd001a02e4056832d261102b60cc80c1023e01e2006c04500de00b40068007843e02b41448afd0b9a001a037c21f000a02cc2b18517094a07dc1844045808a01bc02e92c50f7a2d32037c7b7019201bc2138ce681930114002870100de020c047d2c5019101be00b8087008b01cc074808f008a0364039806f01be03b60518b4a81d3036402280730e0202dc48486e70e22332206cc04500e6005c06c808f01bf1ef49ce40d9808a00b400280e52bba094a05cc0b3000a292c8928199040201e43be848b0e1a468c08d4045816601cc022808f8ee60482022c62b01661edc0478b64805b011417380b909960174016804501b202e42658005008e030406440dd8dca43dca2f853f162e05b206cc0b90996017406c802d805a1e5206cc005008a1c0404180b909960326525832081870bbc00287010ac6145c1f88d8f05e23662041c5d301fe1cc404140b99fd6032402282ef0186001405c8045008e030410f8073057a385c3128d8f046a128c15340c3818603260168094818718ac3db80b9008a01cc21387ec81830dbc3618b79053d02e602280050e0202cc7f580b7121202e40ab821f0c3d02e638080b31fd6011405b89090dce1c4467640b78e02062a022c0b71d5e02e402240bf81d226ba05ccfeb017102f651d8286817302dc7578094816f027c00e81e91496044c04e832105423ed2059c701000a0804078409f802e025604e828680f7132c3ca407580e605bc96b4051813a4c0a006c00d043e17340d34013840a004a01dc21f007501162658650802705f411a8151002500f601d80050446) (q (ReplayFast.packedGroup 6 0x2c1d486250625006e00480110202000403585f700d2153400583a9006a18947e993150946196c2d08e4c80230004004810100d602a400980010012009c09380b10036004417780ee80370404000806b0bee10bc054801b10d607340788216804f00040048101008201ac05485f70022009c016805b19b253540a4805b00aa155403585f7011a0cc4afa8ca50df61bf4029887903ae126a013c06b0152009a016c00902020004008805502b60004035800b0012040405481190155009e133803a80230004004810100d617dc005827300020024080806b01520044009cddd010900460008041001202a4008823f262a128c214810100d617dc034854d013a37443778fb50cf60744121824517960ee4705847480234c5425185cd1c9a3f4c055400b8012040400080e900d500260008041000a002408282df00d603cc03580f5020a491404883b3011a1584171803f013a01a4016854d0d76010c167852700163644027400b8fd21c84050400980020ecc020808d00d602a40058055001202ec008814905de01fc01380e2802302a400080090176002c02a80050022004c02b8030802700040358601076602a403483fd00761bbc1339021040a09ea008c0a900020024007c2ef01750026000806b00160154300800507660104226800900b60524a6a807500fe0ae400880e50cbd002600286c30002002c02a806d07660104922807f001202dc000806b076634bc1f2806907fa003c133889e801f0e1c0738013040a09ec57c81aa801700041d9806b001e016c6a28001001601a41d9800f00b634640428149015202ec38882ef00fe022403c805f18a60bd4041408987ba47245408fd3094a38da007c001000a01a40058091015202ec2a6806d076601ac177800f011e0274049803b04ce3444044409380d21aec03585f70112099c36d408f80d602a42e6808f00761bbc133902105ea4c5410a82d4811f17342f88fc526cd003e00083b305de01a42a6806b0e2210d404482f5262a17dc31584c3246e3c5c2778661250a0674007400b800200141d9806b0016016c6a28001000a002c0a483b300b601d403f80eb07ca1b0c0348711086a0bd470a91c900f2017c6298083886a01ac2f885f70af63f140a092311fa501e600083b301d60f94629843500d617c42fb81411fa606cc09d407580d640242e9400b80d215341d9806b248a01fc005809d001234bc1f28d1100e31b0c04480c301350026361871107f2491c98a81ef0011002e36183b30b9a10ac00584c326ce0f92031c0850097361403440058152000407e804b017600dc1d98041011a01ac177807f047e0154013808f000a0364359404b800200dc03486ad0a9a08741d9871b01fa1134041807100f50006001804b013e012c03182570002025405e400180c60cd4000404b80ea005c05e800100ea005c0318257050e16840258e310f7a068c0bc40758002018c12b842f066a01d4051820d00f22f8c9018415017d01d60008063066a02f2031c06300b202a4649899680c701d40318093012b0d74054809905962592049c075002e0004051820d067a018c51d806d00b201cc05493030d52174c0cc91251b1e525c388924b1cba122c65a864b03560d7c11c4075817a018e0398063015a01d4076801681134c5410188fa80eb018c05480de80c700040319245002d018e04a8001248a1b0c02c80a90f2a4e742d0842b09861adc4d6800b262a05ea013c093019600442c7400181520004013804d01ba3132013c0010152009c4cf81871899009e000802706ba25b404e855e804f00040448026800302a4000806300ea01340518a54815708f42148645101237ec0d880f7262a066c8ff88df228d018e000806302aa02a40558155011302a452a40638002018c12b80a30055018e0008073015a03b417780010152295406040018002005c07f402b94964622000c0010056006e2178101070e03e4177886b02c252b492b864524b647fc24581b10336157446f8dd500360bdc0978063047608ba000c0010007000c01e4001800200ae51d80a91541000602c802b149602a498185c302fe00044f5402b949602a498180f90b424b1452b808900563f4c0e940ff8152043a07dc365054a0102079cee900a903c63778ca481df01041f2805505e601aa074c5f701a5007600e8054813723ec98a40878816021c04d40cf844e019a064cd031e3e4c2c0c080c88137033c0358ce108160ab42978fab229a029404d854681cf082c399842504e222a2002c00502d50396002818481c700140b14003800607f2070c00304350376001819481b7001414c40598006016206cc0050e59033e0028412819b00140ed40cb800a0932064c0030265030e00190a08183000c0ee40bf800604a205ac0030b4d02ce0018102815b000c07040a98006033a049c00515b5023e0028e04810f00145894083800a1fb203dc0050fdd01b6001806c80ef000c4dd406b800601aa03ac0031349007e001801e80df000c4b9404d8006287201ec00313e100ee00287c6805f000c4c6402d800a0f143038c94804710440df401d80060014802806a80230014296400980ee0f92003c20318e500160088003800e000c05682e70209000e003807300120244002801d045a000a00ec00700e601040028055003a03f409380b10202203403a80db0551) (ReplayFast.packedGroup 5 0x14013402f806200bc022403592fe0d3c4d64031805e00c43de809d016900c6000802f002200c4016c2e7005900c6017800314760a02017c00100220cf4036802f000a01f436182bb19c607a45598013003a0fb428d848b00ce21140d782dd21d211da017c011001a0014015c02b0ede292c028400d801a0002016c02f069e01da015c07706a201ba013c001002200a447b8a40804702bc4f1401f92da0d444da401380021b0c06b4011802245fc01e40118ede004c008801e804301f400040118ede037c00088f70021007e000939d0f2a1aa43de85a1099628cc21581e901a9007600086c3240a035a00cc0c50001005e0008ff31fa5002e00b800b0002179424380cf0afd005600085a1002a027200bc06504520062009c02b009a1aac686803c802302749b4400f8e220332005cfed00010026000837b03d23ffc0688fd3029900161738000800700042e681a48003002414880030002010400480a70122005c002808b06aa00fc1f285eb000601040008009014e024400b800501160d5401f816f051e0eca004c00300120ecc0808001011601048ca806a8013002400187e50002022c020806b000a1a14054807f024606fa004c0a9000600243f2800b01ea003a005c0030fca03d400286c3165e1c4416f800100060a72004c0030002022c020806b000a1a140548009004601fa004c0030012024416f80030002025c0454009a48a0012001c0010216000c2b9800a8007000c0048013004e004435b89f313ca37c4080400980120004085801f00260f3c002802d004200d400e8031262900d6013800102161a0a018c1c1094623ec0638236805b009c0028001003e004c039802d00221aa43de86b71c6226b44e0886d080a02040239055241500b64f9839d1379009e000810b000a007c00986850152004435b802313590086000810b000a01c43de9188803f007c000810b06cd007e0028011248a1ef2009c00100221adc4e9400580260954002806b0002022c8ca8100803b000400dc01f0191004e07e800100b2001401b871b0026048c03d401380b200140358001022a03f4054801d063200dc38d806b0002022c020801306aa02947a940138002022c020808705bd0046000810b001702a49ce400980020082002c001021603fa000c001000a002400880e1020100260048017000a000405483b3001603d402d8075001d002e00080050012005c020806b248a024407d82ef001603cc1f2401180120cd400b400b800a002400b800101520b8c0b7800e800b00040358005020217dc004801705de034a004c0090202000403580a9002600240088101000201ac2fb801b00aa))) (q (ReplayFast.packedGroup 4 0xac004805d00020b5c0454009801a00ac01b8063001200ac0068001011600bc08085f701c200b400d83e48013003400280010012003c01940098dde00447da8026800300ac0068001010a012c01b4001801a00bc08080e10056002401781010062017400780390046009c08c800104924542018c00d006e001403f8009012207e49ca8003007e009c1a684a300d200e40218218801300bc006806900120044080800d005601542db805d1ba200ac2fd86ef0d02124c440402f801a00dc1d9800f07ca001405c402d8e7a00ae035800d801e0032000c191000100a652c8000804f044c000402587ee0002011ca8f0001007e15d80008027431c000401183d20002007c2e9000100360008011001a003c008800d0046000400688f70022001400983210d6e26b41a589d28027004c00680110b7a54fc1a589ac802700349a78010801b00040068011005a00440068005006a1dbc5cd400d80220014013805d001a004c00f84cb189900360068005004e009400081e90d52292c523867d01aa2acc1f6851b03822114033946b05ba10cc6694025804a009e0008005002201f447b802a80470014520400d80020044017800d05ce2902006c001002200bc006800f85ce00a2006c001005e00440028023001a009c0f486c301aa003c0d74027805e) (q (ReplayFast.packedGroup 3 0x16080800f001a001c002807f03060eca003c007001a0212005c007005600341334007801e0034003810101c20004006802b00220244005808b05a6001c1f2833500fe081c75b400b801a001c08080e1001a000400380690a9a0044024872f02020cd40058fd3002a005c312928d0862004a00bcd050055002e0008019000f0034002807f07660f94675800d000a01fc1d983e50016051c0008011004e00a400382030ce6009403080b30289002e000800b1fa6089c00b4011801e0004006802b003e007404583e5077e004406d80210001004600086ef003d00263428001805600340048055005e04042fd800f001a) (ReplayFast.packedGroup 2 0xc00280070056000400680690d760244010800e8007001400680e1001a002c034801300ba1b6c0038001001a002400287190e2e008404880110b0201a4001803f0a9a324440f862d020d004e003802b196e004601585f70009003e02e920f00a9))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477936 : (runProg 6 (evenMask 217) (s2477936,get4 s2477936 0) p2477936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h56 h64 h100 h105 h112 h113 h114 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3538 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2477936 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3258 u123 123) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z916,Z4122,Z916,Z916⟩,Z1533,(R u48 Z2341 48)⟩,⟨⟨(R u71 Z312 71),Z3651,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1065 6),Z1640,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z521,Z3958,Z521,Z521⟩,(R (R Z1291 u25 25) u154 154),(R Z1904 u69 69),(R u114 Z2784 114)⟩,⟨⟨(R u7 Z700 7),Z4037,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2170,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z954,Z4159,Z954,Z954⟩,Z1553,(R Z2379 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3902,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R u114 Z1725 114),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z563,Z3980,Z563,Z563⟩,(R (R Z1345 u25 25) u155 155),Z1958,(R u56 Z2814 56)⟩,⟨⟨(R u48 Z749 48),Z4058,(R u48 Z749 48),(R u48 Z749 48)⟩,(R (R Z1454 u25 25) u157 157),Z2223,Z3097⟩⟩,⟨⟨⟨Z141,Z3384,Z141,Z141⟩,Z987,Z1581,Z2422⟩,⟨⟨Z440,Z3918,Z440,Z440⟩,(R u71 Z1155 71),Z1784,(R u114 Z2675 114)⟩,⟨⟨Z599,Z3996,Z599,Z599⟩,Z1377,Z2005,(R Z2855 u120 120)⟩,⟨⟨(R u1 Z804 1),(R Z4078 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,Z2239,Z3129⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1019,Z1617,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z478,Z3942,Z478,Z478⟩,(R Z1213 u120 120),Z1860,Z2736⟩,⟨⟨(R u6 Z648 6),Z4018,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1393,Z2117,(R u57 Z2919 57)⟩,⟨⟨(R u114 Z878 114),Z4100,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1512,Z2306,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3263 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z4129,Z929,Z929⟩,Z1537,Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3756,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1086 70),(R u1 Z1656 1),Z2606⟩,⟨⟨Z527,Z3962,Z527,Z527⟩,(R u89 Z1296 89),(R u6 Z1918 6),Z2788⟩,⟨⟨(R u71 Z717 71),Z4043,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1419,(R Z2193 u171 171),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z967,Z4166,Z967,Z967⟩,Z1564,(R u48 Z2384 48)⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3906,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u7 Z1127 7),Z1746,Z2647⟩,⟨⟨Z569,Z3984,Z569,Z569⟩,(R u89 Z1349 89),(R u7 Z1971 7),Z2820⟩,⟨⟨(R u48 Z758 48),Z4063,(R u48 Z758 48),(R u48 Z758 48)⟩,(R u89 Z1459 89),Z2227,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3390,(R Z190 u100 100),(R Z190 u100 100)⟩,Z995,Z1585,(R Z2429 u112 112)⟩,⟨⟨Z457,Z3922,Z457,Z457⟩,Z1168,(R Z1795 u100 100),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z613,Z4004,Z613,Z613⟩,Z1381,(R u56 Z2023 56),(R u56 Z2862 56)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z4084,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1491,Z2243,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3517,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1034,Z1623,(R u57 Z2502 57)⟩,⟨⟨Z490,Z3946,Z490,Z490⟩,(R u121 (R u89 Z1249 89) 121),Z1879,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),Z4022,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R Z2139 u170 170),(R u57 Z2924 57)⟩,⟨⟨(R u114 Z886 114),(R Z4104 u100 100),(R u114 Z886 114),(R u114 Z886 114)⟩,Z1517,(R (R Z2325 u105 105) u125 125),Z3228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z4135,Z939,Z939⟩,Z1541,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3823,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1095 70),(R (R Z1687 u105 105) u113 113),(R Z2616 u179 179)⟩,⟨⟨(R Z551 u140 140),Z3970,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u89 Z1301 89),(R u70 Z1940 70),Z2806⟩,⟨⟨(R u71 Z726 71),Z4048,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,Z2201,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z977 u148 148),Z1569,(R u48 Z2388 48)⟩,⟨⟨Z421,Z3910,Z421,Z421⟩,(R u71 Z1139 71),Z1751,Z2655⟩,⟨⟨Z575,Z3988,Z575,Z575⟩,Z1354,(R u71 Z1991 71),Z2844⟩,⟨⟨Z771,Z4067,Z771,Z771⟩,(R u89 Z1466 89),Z2231,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3422,(R u6 Z262 6),(R u6 Z262 6)⟩,Z999,Z1601,(R Z2433 u112 112)⟩,⟨⟨Z466,Z3930,Z466,Z466⟩,(R u56 Z1178 56),Z1804,Z2707⟩,⟨⟨Z622,Z4010,Z622,Z622⟩,Z1385,(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z845,Z4089,Z845,Z845⟩,Z1496,Z2265,(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3602,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1045,Z1631,(R Z2511 u50 50)⟩,⟨⟨Z503,Z3950,Z503,Z503⟩,(R u121 (R u89 Z1257 89) 121),Z1886,(R u56 Z2755 56)⟩,⟨⟨(R u70 Z674 70),Z4029,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1407,Z2154,(R u57 Z2949 57)⟩,⟨⟨Z900,(R Z4111 u100 100),Z900,Z900⟩,Z1522,Z2329,(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3315 u112 112) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z4153,Z948,Z948⟩,Z1547,Z2374⟩,⟨⟨Z368,Z3872,Z368,Z368⟩,(R u70 Z1102 70),Z1704,Z2626⟩,⟨⟨Z556,Z3976,Z556,Z556⟩,Z1322,(R u70 Z1949 70),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z732 71),Z4052,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R (R Z2219 u105 105) u123 123),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z981,Z1575,Z2394⟩,⟨⟨Z431,Z3914,Z431,Z431⟩,(R u71 Z1148 71),Z1763,(R u56 Z2665 56)⟩,⟨⟨Z579,(R Z3992 u100 100),Z579,Z579⟩,Z1365,(R u71 Z2000 71),Z2849⟩,⟨⟨(R Z790 u112 112),Z4074,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1481,(R u48 Z2235 48),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3443,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1003,(R (R Z1611 u64 64) u160 160),(R u48 Z2448 48)⟩,⟨⟨Z472,Z3936,Z472,Z472⟩,Z1191,(R Z1823 u164 164),(R Z2725 u181 181)⟩,⟨⟨(R Z631 u69 69),Z4014,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1389,(R u57 Z2074 57),(R u57 Z2914 57)⟩,⟨⟨(R Z868 u50 50),Z4093,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1508,(R (R Z2275 u100 100) u112 112),Z3204⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3641,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1055 u69 69),Z1636,(R u114 Z2586 114)⟩,⟨⟨Z510,Z3954,Z510,Z510⟩,(R u89 Z1263 89),Z1895,Z2762⟩,⟨⟨Z682,Z4033,Z682,Z682⟩,Z1411,(R (R Z2164 u105 105) u122 122),(R u57 Z2956 57)⟩,⟨⟨Z907,Z4117,Z907,Z907⟩,Z1528,(R u48 Z2333 48),Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3259 u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z4123,Z921,Z921⟩,Z1534,(R u48 Z2342 48)⟩,⟨⟨(R u71 Z313 71),Z3661,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1069 6),(R u1 Z1644 1),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z522,Z3959,Z522,Z522⟩,(R (R Z1292 u25 25) u154 154),Z1905,(R u114 Z2785 114)⟩,⟨⟨(R u7 Z704 7),Z4038,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,Z2188,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z957,Z4160,Z957,Z957⟩,Z1561,(R Z2381 u112 112)⟩,⟨⟨(R (R Z391 u25 25) u137 137),Z3903,(R (R Z391 u25 25) u137 137),(R (R Z391 u25 25) u137 137)⟩,(R u7 Z1118 7),(R u114 Z1727 114),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z564,Z3981,Z564,Z564⟩,(R (R Z1346 u25 25) u155 155),(R u7 Z1965 7),(R u56 Z2815 56)⟩,⟨⟨Z751,Z4060,Z751,Z751⟩,(R u89 Z1455 89),(R u48 Z2224 48),Z3098⟩⟩,⟨⟨⟨Z161,Z3385,Z161,Z161⟩,Z990,Z1582,Z2424⟩,⟨⟨Z443,Z3919,Z443,Z443⟩,(R u71 Z1156 71),Z1786,(R u114 Z2677 114)⟩,⟨⟨(R Z602 u5 5),Z3997,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,(R u48 Z2016 48),(R Z2856 u120 120)⟩,⟨⟨(R (R Z814 u25 25) u145 145),Z4079,(R (R Z814 u25 25) u145 145),(R (R Z814 u25 25) u145 145)⟩,Z1487,(R u48 Z2240 48),Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1022,Z1618,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z480,Z3943,Z480,Z480⟩,(R Z1214 u120 120),Z1866,Z2742⟩,⟨⟨(R u6 Z653 6),Z4019,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,Z2126,(R u57 Z2920 57)⟩,⟨⟨(R u114 Z880 114),Z4101,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1513,Z2311,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3291,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z4130,Z931,Z931⟩,Z1538,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3773,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1089 70),(R u65 Z1670 65),Z2610⟩,⟨⟨Z532,Z3967,Z532,Z532⟩,(R u89 Z1297 89),(R u6 Z1921 6),(R u114 Z2796 114)⟩,⟨⟨(R u71 Z720 71),Z4045,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1420,(R Z2194 u171 171),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u148 148),Z4167,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1565,(R u48 Z2385 48)⟩,⟨⟨(R u65 Z405 65),Z3907,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1129 7),Z1747,(R u56 Z2652 56)⟩,⟨⟨Z571,Z3985,Z571,Z571⟩,(R u89 Z1350 89),(R u7 Z1976 7),Z2821⟩,⟨⟨Z760,Z4064,Z760,Z760⟩,(R u89 Z1460 89),(R u48 Z2228 48),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,Z996,Z1586,(R Z2430 u112 112)⟩,⟨⟨Z459,Z3927,Z459,Z459⟩,(R u56 Z1170 56),(R Z1796 u100 100),Z2700⟩,⟨⟨Z616,Z4005,Z616,Z616⟩,Z1382,(R u56 (R u48 Z2025 48) 56),(R u56 Z2865 56)⟩,⟨⟨(R u65 Z830 65),Z4085,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,Z2252,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3519,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1037,Z1626,(R u57 Z2503 57)⟩,⟨⟨Z493,Z3947,Z493,Z493⟩,(R u121 (R u89 Z1251 89) 121),Z1880,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4023,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R Z2140 u170 170),(R u57 Z2926 57)⟩,⟨⟨(R u114 Z889 114),(R Z4107 u100 100),(R u114 Z889 114),(R u114 Z889 114)⟩,Z1518,(R Z2326 u125 125),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3311 u112 112) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z4137,Z942,Z942⟩,Z1544,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3854,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1097 70),Z1693,(R Z2618 u179 179)⟩,⟨⟨(R Z552 u140 140),Z3973,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u89 Z1303 89),(R u70 Z1941 70),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z727 71),Z4049,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1424,Z2203,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z978,Z1570,(R u48 Z2389 48)⟩,⟨⟨Z424,Z3911,Z424,Z424⟩,(R u71 Z1142 71),Z1752,Z2656⟩,⟨⟨Z576,Z3989,Z576,Z576⟩,Z1356,(R u71 Z1993 71),Z2845⟩,⟨⟨Z777,Z4068,Z777,Z777⟩,Z1468,Z2232,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3424,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1000,Z1604,(R u48 Z2436 48)⟩,⟨⟨Z468,Z3933,Z468,Z468⟩,(R u56 Z1181 56),Z1805,Z2716⟩,⟨⟨Z625,Z4011,Z625,Z625⟩,Z1386,(R u57 Z2067 57),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z847,(R Z4090 u100 100),Z847,Z847⟩,Z1499,(R (R Z2270 u100 100) u112 112),Z3198⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1048,Z1633,(R u114 Z2579 114)⟩,⟨⟨Z504,Z3951,Z504,Z504⟩,(R u121 (R u89 Z1258 89) 121),Z1889,(R u56 Z2756 56)⟩,⟨⟨(R u70 Z676 70),Z4030,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1408,Z2156,(R u57 Z2950 57)⟩,⟨⟨Z902,(R Z4112 u100 100),Z902,Z902⟩,Z1523,(R u48 Z2330 48),(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3316 u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z4155,Z950,Z950⟩,Z1549,(R Z2376 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3897,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1103 70),(R Z1716 u50 50),Z2627⟩,⟨⟨Z557,Z3977,Z557,Z557⟩,Z1340,(R u70 Z1950 70),(R u56 Z2811 56)⟩,⟨⟨Z735,Z4053,Z735,Z735⟩,(R (R Z1450 u25 25) u157 157),(R (R Z2220 u105 105) u123 123),(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z983,Z1576,Z2419⟩,⟨⟨Z433,(R Z3915 u100 100),Z433,Z433⟩,(R u71 Z1150 71),Z1769,(R u56 Z2666 56)⟩,⟨⟨Z580,Z3993,Z580,Z580⟩,(R Z1373 u123 123),(R u71 Z2002 71),Z2850⟩,⟨⟨(R Z791 u112 112),Z4075,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1482,(R u48 Z2236 48),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3446,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1004,(R (R Z1612 u64 64) u160 160),(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z474,Z3937,Z474,Z474⟩,Z1194,(R Z1824 u164 164),(R Z2726 u181 181)⟩,⟨⟨(R Z632 u69 69),Z4015,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1390,(R u57 Z2076 57),(R u57 Z2915 57)⟩,⟨⟨Z872,Z4096,Z872,Z872⟩,Z1509,Z2276,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3642,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1056 u69 69),Z1637,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z513,(R Z3955 u100 100),Z513,Z513⟩,Z1269,(R Z1900 u69 69),(R u56 Z2767 56)⟩,⟨⟨Z686,Z4034,Z686,Z686⟩,Z1412,(R (R Z2166 u105 105) u122 122),(R u57 Z3000 57)⟩,⟨⟨Z909,Z4118,Z909,Z909⟩,Z1529,Z2335,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3260 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4126,Z926,Z926⟩,Z1535,(R u48 Z2343 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3663,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),(R u1 Z1650 1),Z2594⟩,⟨⟨Z524,Z3960,Z524,Z524⟩,(R (R Z1293 u25 25) u154 154),(R u6 Z1914 6),(R u114 Z2786 114)⟩,⟨⟨(R u7 Z706 7),Z4039,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R Z2191 u171 171),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z965,Z4161,Z965,Z965⟩,Z1562,Z2382⟩,⟨⟨(R u65 Z396 65),Z3904,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),(R u114 Z1736 114),(R Z2645 u123 123)⟩,⟨⟨Z566,Z3982,Z566,Z566⟩,(R Z1347 u155 155),(R u7 Z1967 7),Z2817⟩,⟨⟨(R u48 Z752 48),Z4061,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1456,Z2225,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z162,Z3386,Z162,Z162⟩,Z992,Z1583,Z2425⟩,⟨⟨Z451,Z3920,Z451,Z451⟩,Z1158,Z1789,Z2682⟩,⟨⟨Z609,Z3998,Z609,Z609⟩,Z1379,(R u56 (R u48 Z2019 48) 56),(R Z2857 u120 120)⟩,⟨⟨(R u65 Z821 65),Z4080,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R u48 Z2241 48),Z3178⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3498,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1027 u5 5),Z1620,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z481,Z3944,Z481,Z481⟩,(R Z1215 u120 120),Z1869,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),(R Z4020 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,Z2135,(R u57 Z2921 57)⟩,⟨⟨Z882,(R Z4102 u100 100),Z882,Z882⟩,Z1514,Z2317,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4131,Z933,Z933⟩,Z1539,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3794,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1091 70),(R u65 Z1673 65),Z2613⟩,⟨⟨Z535,Z3968,Z535,Z535⟩,(R u89 Z1298 89),(R u6 Z1924 6),(R u114 Z2797 114)⟩,⟨⟨(R u71 Z721 71),Z4046,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R Z2195 u171 171),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z975 u148 148),Z1566,(R u48 Z2386 48)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3908,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u7 Z1130 7),Z1748,(R u56 Z2653 56)⟩,⟨⟨Z573,Z3986,Z573,Z573⟩,(R u89 Z1351 89),(R u7 Z1977 7),Z2823⟩,⟨⟨Z766,(R Z4065 u100 100),Z766,Z766⟩,Z1462,(R u48 Z2229 48),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,Z997,Z1587,(R Z2431 u112 112)⟩,⟨⟨Z460,Z3928,Z460,Z460⟩,(R u56 Z1172 56),(R Z1797 u100 100),Z2703⟩,⟨⟨Z618,Z4006,Z618,Z618⟩,Z1383,(R u56 (R u48 Z2028 48) 56),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4087,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1493,Z2253,(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3524,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1039,Z1628,(R u57 Z2505 57)⟩,⟨⟨Z495,Z3948,Z495,Z495⟩,(R u121 (R u89 Z1252 89) 121),Z1883,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4026,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,(R Z2141 u170 170),(R (R u57 (R Z2929 u25 25) 57) u185 185)⟩,⟨⟨Z892,(R Z4108 u100 100),Z892,Z892⟩,Z1519,(R (R Z2327 u105 105) u125 125),(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3313 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4138,Z945,Z945⟩,Z1545,Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3866,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1099 70),Z1695,(R Z2619 u179 179)⟩,⟨⟨(R Z553 u140 140),Z3974,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1312,(R u70 Z1944 70),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z729 71),Z4050,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,Z2214,(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z979,Z1572,(R u48 Z2390 48)⟩,⟨⟨Z425,Z3912,Z425,Z425⟩,(R u71 Z1144 71),Z1754,Z2657⟩,⟨⟨Z577,Z3990,Z577,Z577⟩,(R u89 Z1360 89),(R u71 Z1997 71),Z2846⟩,⟨⟨(R Z787 u112 112),Z4071,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u89 Z1471 89),Z2233,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3425,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1001,(R (R Z1609 u64 64) u160 160),(R u48 Z2439 48)⟩,⟨⟨Z469,Z3934,Z469,Z469⟩,Z1184,(R Z1820 u164 164),(R Z2721 u181 181)⟩,⟨⟨(R Z627 u69 69),Z4012,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,(R u57 Z2070 57),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z850,Z4091,Z850,Z850⟩,Z1500,(R (R Z2271 u100 100) u112 112),Z3199⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3632,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1051 u69 69),Z1634,(R u114 Z2580 114)⟩,⟨⟨Z506,Z3952,Z506,Z506⟩,(R u121 (R u89 Z1260 89) 121),Z1890,(R u56 Z2757 56)⟩,⟨⟨(R u70 Z677 70),Z4031,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1409,Z2158,(R u57 Z2952 57)⟩,⟨⟨Z903,Z4113,Z903,Z903⟩,Z1525,(R u48 Z2331 48),(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4156,Z951,Z951⟩,Z1550,(R Z2377 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3898,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1105,(R Z1718 u50 50),Z2639⟩,⟨⟨Z560,Z3978,Z560,Z560⟩,(R (R Z1343 u25 25) u155 155),(R u70 Z1951 70),(R u56 Z2812 56)⟩,⟨⟨Z739,Z4054,Z739,Z739⟩,(R (R Z1451 u25 25) u157 157),(R Z2221 u123 123),Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z984,Z1578,Z2420⟩,⟨⟨Z434,(R Z3916 u100 100),Z434,Z434⟩,(R u71 Z1152 71),Z1772,Z2667⟩,⟨⟨Z590,Z3994,Z590,Z590⟩,Z1375,(R u71 Z2003 71),(R Z2853 u120 120)⟩,⟨⟨Z792,Z4076,Z792,Z792⟩,Z1483,Z2237,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3469,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1011,(R (R Z1613 u64 64) u160 160),(R (R u48 Z2457 48) u176 176)⟩,⟨⟨Z475,Z3938,Z475,Z475⟩,Z1200,(R Z1825 u164 164),Z2729⟩,⟨⟨Z633,Z4016,Z633,Z633⟩,Z1391,(R u57 Z2078 57),(R u57 Z2916 57)⟩,⟨⟨Z873,Z4097,Z873,Z873⟩,Z1510,Z2278,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1057,Z1638,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z516,(R Z3956 u100 100),Z516,Z516⟩,Z1286,(R Z1901 u69 69),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z691 7),Z4035,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,(R (R Z2167 u105 105) u122 122),(R u57 Z3001 57)⟩,⟨⟨Z911,Z4120,Z911,Z911⟩,Z1530,Z2336,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3262 u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z4127,Z928,Z928⟩,Z1536,(R u48 Z2345 48)⟩,⟨⟨Z315,Z3670,Z315,Z315⟩,(R u6 Z1077 6),(R u1 Z1653 1),Z2604⟩,⟨⟨Z526,Z3961,Z526,Z526⟩,(R (R Z1294 u25 25) u154 154),(R u6 Z1915 6),Z2787⟩,⟨⟨(R u71 Z714 71),Z4042,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R Z2192 u171 171),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z966,Z4165,Z966,Z966⟩,Z1563,(R u48 Z2383 48)⟩,⟨⟨(R u65 Z399 65),Z3905,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R Z1741 u100 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z568,Z3983,Z568,Z568⟩,(R (R Z1348 u25 25) u155 155),(R u7 Z1968 7),Z2819⟩,⟨⟨(R u48 Z755 48),Z4062,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1457,Z2226,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3388,(R Z189 u100 100),(R Z189 u100 100)⟩,Z993,Z1584,Z2427⟩,⟨⟨Z454,Z3921,Z454,Z454⟩,Z1163,(R Z1794 u100 100),(R u114 Z2688 114)⟩,⟨⟨Z610,Z4003,Z610,Z610⟩,Z1380,(R u48 Z2022 48),(R u56 Z2860 56)⟩,⟨⟨(R u65 Z824 65),Z4081,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R u48 Z2242 48),(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1032,Z1622,(R u57 Z2499 57)⟩,⟨⟨Z484,Z3945,Z484,Z484⟩,(R u121 (R u89 Z1246 89) 121),(R Z1874 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4021,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R Z2138 u170 170),(R u57 Z2923 57)⟩,⟨⟨(R u114 Z884 114),(R Z4103 u100 100),(R u114 Z884 114),(R u114 Z884 114)⟩,Z1516,(R (R Z2323 u105 105) u125 125),Z3227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z4134,Z937,Z937⟩,Z1540,Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3816,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1093 70),(R u65 Z1679 65),(R Z2615 u179 179)⟩,⟨⟨(R Z550 u140 140),Z3969,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u89 Z1300 89),(R u70 Z1938 70),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z723 71),Z4047,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1422,(R Z2196 u171 171),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3352,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z976 u148 148),Z1567,(R u48 Z2387 48)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3909,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R Z1132 u151 151),Z1749,(R u56 Z2654 56)⟩,⟨⟨Z574,Z3987,Z574,Z574⟩,Z1353,(R u7 Z1978 7),Z2843⟩,⟨⟨Z768,Z4066,Z768,Z768⟩,(R u89 Z1465 89),(R u48 Z2230 48),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,Z998,Z1590,(R Z2432 u112 112)⟩,⟨⟨Z463,Z3929,Z463,Z463⟩,(R u56 Z1176 56),Z1800,Z2704⟩,⟨⟨Z619,Z4009,Z619,Z619⟩,Z1384,(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4088,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1494,Z2259,(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3550,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1043,Z1629,(R u57 Z2506 57)⟩,⟨⟨Z496,Z3949,Z496,Z496⟩,(R u121 (R u89 Z1255 89) 121),Z1884,Z2753⟩,⟨⟨(R u70 Z673 70),Z4027,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1406,(R Z2143 u170 170),(R u57 Z2947 57)⟩,⟨⟨Z898,(R Z4110 u100 100),Z898,Z898⟩,Z1520,(R (R Z2328 u105 105) u125 125),(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3314 u112 112) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z4139,Z947,Z947⟩,Z1546,Z2372⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3868,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1100 70),Z1698,(R Z2620 u179 179)⟩,⟨⟨Z554,Z3975,Z554,Z554⟩,(R Z1321 u122 122),(R u70 Z1947 70),(R u56 Z2809 56)⟩,⟨⟨(R u71 Z730 71),(R Z4051 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1427,(R (R Z2217 u105 105) u123 123),(R Z3076 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z980,Z1573,(R u48 Z2392 48)⟩,⟨⟨Z428,Z3913,Z428,Z428⟩,(R u71 Z1146 71),Z1760,(R u56 Z2664 56)⟩,⟨⟨Z578,(R Z3991 u100 100),Z578,Z578⟩,(R u89 Z1362 89),(R u71 Z1999 71),Z2847⟩,⟨⟨(R Z789 u112 112),Z4072,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1478 u125 125),(R u48 Z2234 48),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3427,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1002,(R (R Z1610 u64 64) u160 160),(R u48 Z2442 48)⟩,⟨⟨Z471,Z3935,Z471,Z471⟩,Z1190,(R Z1821 u164 164),(R Z2722 u181 181)⟩,⟨⟨(R Z628 u69 69),Z4013,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1388,(R u57 Z2072 57),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z856,Z4092,Z856,Z856⟩,Z1506,(R (R Z2274 u100 100) u112 112),Z3200⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3635,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1053 u69 69),Z1635,(R u114 Z2583 114)⟩,⟨⟨Z507,Z3953,Z507,Z507⟩,(R u121 (R u89 Z1261 89) 121),Z1892,Z2761⟩,⟨⟨(R u70 Z679 70),Z4032,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1410,Z2161,(R u57 Z2953 57)⟩,⟨⟨Z905,Z4114,Z905,Z905⟩,Z1526,(R u48 Z2332 48),(R Z3237 u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4157,Z952,Z952⟩,Z1552,(R Z2378 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3900,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1110,Z1724,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z562,Z3979,Z562,Z562⟩,(R (R Z1344 u25 25) u155 155),Z1952,(R u56 Z2813 56)⟩,⟨⟨(R u48 Z746 48),Z4057,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1453 u25 25) u157 157),(R (R Z2222 u105 105) u123 123),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z986,Z1579,Z2421⟩,⟨⟨Z437,Z3917,Z437,Z437⟩,(R u71 Z1153 71),Z1783,(R Z2671 u50 50)⟩,⟨⟨Z596,Z3995,Z596,Z596⟩,Z1376,(R u71 Z2004 71),(R Z2854 u120 120)⟩,⟨⟨(R u1 Z795 1),Z4077,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1485,Z2238,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3470,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1013,Z1614,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z477,Z3940,Z477,Z477⟩,(R Z1212 u120 120),Z1852,Z2730⟩,⟨⟨(R u6 Z644 6),Z4017,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R u57 Z2080 57),(R u57 Z2917 57)⟩,⟨⟨(R u114 Z875 114),Z4099,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1511,Z2304,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1063 6),Z1639,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z519,Z3957,Z519,Z519⟩,(R (R Z1290 u25 25) u154 154),(R Z1902 u69 69),(R Z2778 u50 50)⟩,⟨⟨(R u7 Z695 7),(R Z4036 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1414,(R (R Z2168 u105 105) u122 122),(R u57 Z3002 57)⟩,⟨⟨Z913,Z4121,Z913,Z913⟩,Z1532,(R u48 Z2340 48),Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477936 ok2477936)
