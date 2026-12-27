import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139104127639725) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 119858042454056) (lf 26940786663433) (lf 26940786663433)) (lf 105015844126878) (lf 136904298930391)) (node (node (lf 99516339626131) (lf 141303419117745) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 123159664394326) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 6376054863)) (node (node (lf 102815008776339) (lf 1157563659344281792) (lf 102815008776339) (lf 102815008776339)) (lf 837768498751226002) (lf 5436448837) (lf 59930162274341)) (node (node (lf 1008894837821505688) (lf 3211583) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399648923) (lf 14698602707) (lf 15638257833))) (node (node (node (lf 147339658756124) (lf 7584211051) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222821) (lf 126455917625396) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728441) (lf 1794139)) (node (node (lf 1252047977422446610) (lf 1728691) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11879702695) (lf 128657893703776) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 53332690051153)) (node (node (lf 6241624093) (lf 3178765) (lf 6241624093) (lf 6241624093)) (lf 103916265447589) (lf 7449747535) (lf 1044961022799544484)) (node (node (lf 12013838499) (lf 3293515) (lf 12013838499) (lf 12013838499)) (lf 33539064504365) (lf 414379549934518292) (lf 59930565173323))) (node (node (node (lf 3422724115) (lf 132507192090799) (lf 3422724115) (lf 3422724115)) (node (lf 10994736881380318609451) (lf 2064508) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5570601027) (lf 122060489179290)) (node (node (lf 3246879176145877778440) (lf 1153058409375531192) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 62126769446957) (lf 136355548954736) (lf 62126769446957) (lf 62126769446957)) (lf 15638143185) (lf 1153045214564909216)) (node (node (lf 6375858207) (lf 3277079) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 16040845519) (lf 128108608413863)) (node (node (lf 10773348923201055662114) (lf 3309923) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557187741) (lf 423386749323493398) (lf 1071986469458690218))) (node (node (node (lf 7748434236364146507923) (lf 508967238012370992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 68725987057693)) (node (node (lf 7969822190145161576596) (lf 901182) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1080961229026328744) (lf 120410282221763) (lf 15772459235)) (node (node (lf 53328528777241) (lf 3162411) (lf 53328528777241) (lf 53328528777241)) (lf 1116998273120764072) (lf 1080987069898670284) (lf 66528037642343)) (node (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (lf 9298023808194401697948) (lf 1777753) (lf 62129722662957)))) (node (node (node (node (lf 1335443) (lf 139104396091597) (lf 1335443) (lf 1335443)) (node (lf 3837174995301750325284) (lf 128654135607336) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533920) (lf 136903762043033)) (node (node (lf 117108525703317) (lf 9445818464107209818288) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 131955757547606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 837756402579759250) (lf 3162371) (lf 837756402579759250) (lf 837756402579759250)) (lf 29140480991253) (lf 7315497029) (lf 486444291670442020)) (node (node (lf 1335331) (lf 3178821) (lf 1335331) (lf 1335331)) (lf 102816351084699) (lf 14698569875) (lf 16712016101))) (node (node (node (lf 13691617436) (lf 62129856897071) (lf 13691617436) (lf 13691617436)) (node (lf 101716705222793) (lf 138550545711156) (lf 101716705222793) (lf 101716705222793)) (lf 106115288670369) (lf 51133398278171)) (node (node (lf 118208171532435) (lf 16577781975) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 126459138850916) (lf 12819226795) (lf 12819226795)) (lf 15637995717) (lf 436900847076114464)) (node (node (lf 10805813397) (lf 3293453) (lf 10805813397) (lf 10805813397)) (lf 846777897163571364) (lf 6375989319) (lf 61029942616135)) (node (node (lf 15235080355) (lf 3342673) (lf 15235080355) (lf 15235080355)) (lf 68723570860061) (lf 118761551708356) (lf 495455339820105770))) (node (node (node (lf 3422773267) (lf 131407411994799) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (lf 6644359235) (lf 53332555817037)) (node (node (lf 101715094462613) (lf 8389492796) (lf 101715094462613) (lf 101715094462613)) (lf 11216124835161333678124) (lf 1044953874094915720) (lf 1859683)) (node (node (lf 14966595743) (lf 3277083) (lf 14966595743) (lf 14966595743)) (lf 11511308769138242289688) (lf 62128917192781) (lf 131407143297191)) (node (node (lf 99517413499043) (lf 3342701) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021045) (lf 122610110881943) (lf 1941613))) (node (node (node (lf 29139004465171) (lf 132507192107185) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703013) (lf 136352327729216) (lf 3288703013) (lf 3288703013)) (lf 55531042086981) (lf 105181121531399715726917660)) (node (node (lf 1269787) (lf 7382745150) (lf 1269787) (lf 1269787)) (lf 1466419) (lf 129206509461699) (lf 15504007363)) (node (node (lf 10625756950164884652056) (lf 3326251) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1531963) (lf 5704933443) (lf 62129454227497)) (node (node (lf 1324083581899038754) (lf 125354526933016) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1564735) (lf 66526963769431) (lf 68726792429613)))) (node (node (node (node (lf 1122313) (lf 9298240007368016167116) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 1474612) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389105) (lf 16711885013)) (node (node (lf 954848893111279762) (lf 811059) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (lf 13893165251) (lf 122610245099727)) (node (node (lf 2214830107) (lf 3227907) (lf 2214830107) (lf 2214830107)) (lf 270246767524986900) (lf 15906480331) (lf 130307497681061)) (node (node (lf 6644080675) (lf 3342661) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 51132995624981) (lf 136905372803241))) (node (node (node (lf 148439304618014) (lf 61030076833839) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118005452542083208) (lf 1753174) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545776) (lf 414381199000682522)) (node (node (lf 117658348617879) (lf 141303956299993) (lf 117658348617879) (lf 117658348617879)) (node (lf 16040583343) (lf 138553766936676) (lf 16040583343) (lf 16040583343)) (lf 14027382921) (lf 141302345490649)) (node (node (lf 1302559) (lf 3244303) (lf 1302559) (lf 1302559)) (lf 846777897163456660) (lf 14027448519) (lf 468430992672604198)) (node (node (lf 29139809902627) (lf 3195229) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311917) (lf 117112082825364) (lf 131407546245323))) (node (node (node (lf 10403094675) (lf 1080995317645164718) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 128655343566906) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 68725718605909)) (node (node (lf 88520954912905) (lf 17181941996) (lf 88520954912905) (lf 88520954912905)) (lf 106114751783081) (lf 58829979623499) (lf 6778806307)) (node (node (lf 12819095703) (lf 3195173) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 132505178595533) (lf 8781695141208057757862)) (node (node (lf 125905692598437) (lf 3252619) (lf 125905692598437) (lf 125905692598437)) (lf 106115557138589) (lf 135804653068439) (lf 62129722712109))) (node (node (node (lf 46731190542357) (lf 141303419363537) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 123159530176596) (lf 7315234853) (lf 7315234853)) (lf 14295802051) (lf 6510338139)) (node (node (lf 10404224882845128286226) (lf 141304224686305) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959840803) (lf 1053955576194228418) (lf 8634112179769926238370)) (node (node (lf 106113677910169) (lf 3162419) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115755) (lf 5839151123) (lf 136904835916005)) (node (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (lf 4228341807) (lf 53332287332377) (lf 132507057873125)))) (node (node (node (node (lf 11275534473) (lf 9298226494919463764140) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222823) (lf 117659824472116) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744817) (lf 15101272217)) (node (node (lf 1237015) (lf 2023635) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 136354072559706) (lf 4228243495) (lf 4228243495)) (lf 15503843527) (lf 1008928926708908190)) (node (node (lf 4093911069) (lf 3178761) (lf 4093911069) (lf 4093911069)) (lf 101716973740181) (lf 1062963875027697860) (lf 128108474179749)) (node (node (lf 6644129827) (lf 3342663) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 414379549934633028) (lf 1925227))) (node (node (node (lf 13825851550) (lf 7449927727) (lf 13825851550) (lf 13825851550)) (node (lf 58827831894059) (lf 1884262) (lf 58827831894059) (lf 58827831894059)) (lf 9445602263833815416992) (lf 122610245001371)) (node (node (lf 18143619768329) (lf 1153058410315186392) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688745) (lf 138553901154406) (lf 62125695688745) (lf 62125695688745)) (lf 14564335813) (lf 141302345490593)) (node (node (lf 4228112411) (lf 3178773) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 14966972619) (lf 135805726957799)) (node (node (lf 55528357437477) (lf 3277151) (lf 55528357437477) (lf 55528357437477)) (lf 95507501207548606221221916) (lf 52232641372183) (lf 131407411962059))) (node (node (node (lf 12013723795) (lf 62129856946225) (lf 12013723795) (lf 12013723795)) (node (lf 1053937981860438178) (lf 116561118134336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161600707) (lf 53332555767885)) (node (node (lf 119309428007061) (lf 16980476092) (lf 119309428007061) (lf 119309428007061)) (lf 132503030833321) (lf 12175328519692063703115) (lf 7181459523)) (node (node (lf 1318945) (lf 3211559) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 15101206733) (lf 1908841)) (node (node (lf 1026915284316102818) (lf 98966247473176) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139100905971885) (lf 9076798002144061571222) (lf 68726792478797))) (node (node (node (lf 10182981046451145187346) (lf 141303419347153) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12684992683) (lf 131955623329876) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 6376087639)) (node (node (lf 120407194837147) (lf 141303956250817) (lf 120407194837147) (lf 120407194837147)) (lf 12148170915) (lf 5436448843) (lf 59930162520133)) (node (node (lf 123705863938201) (lf 3178813) (lf 123705863938201) (lf 123705863938201)) (lf 270248416591036442) (lf 14430150867) (lf 16175145191)) (node (node (lf 126455515512999) (lf 102265856147496) (lf 126455515512999) (lf 126455515512999)) (lf 106115691405471) (lf 14564384981) (lf 139104127639781))))) (node (node (node (node (node (lf 548883) (lf 139104396091621) (lf 548883) (lf 548883)) (node (lf 57727649128487) (lf 123156577386536) (lf 57727649128487) (lf 57727649128487)) (lf 1581121) (lf 123709622509721)) (node (node (lf 117108525670547) (lf 9445818464107210014928) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 125358687682646) (lf 12684992677) (lf 12684992677)) (lf 1026937276964839618) (lf 6376054815)) (node (node (lf 120407194820755) (lf 1157563659344150720) (lf 120407194820755) (lf 120407194820755)) (lf 1482805) (lf 6241787981) (lf 486445941139456068)) (node (node (lf 1008911880453079196) (lf 3277119) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 103916399583387) (lf 14430134467) (lf 136905372803301))) (node (node (node (lf 1417373) (lf 62129856929871) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 128654940913716) (lf 97318121808009) (lf 97318121808009)) (lf 106115557105825) (lf 52233044189259)) (node (node (lf 87421443301523) (lf 135255098540210) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (lf 1035945575865442498) (lf 53332690051105)) (node (node (lf 10805813403) (lf 3195149) (lf 10805813403) (lf 10805813403)) (lf 103916265447573) (lf 5302214727) (lf 1062975421309026468)) (node (node (lf 15235063971) (lf 3342667) (lf 15235063971) (lf 15235063971)) (lf 33539064504349) (lf 119311307530389) (lf 59930565173291))) (node (node (node (lf 5570207763) (lf 132507192058063) (lf 5570207763) (lf 5570207763)) (node (lf 96218878664867) (lf 105565599039546) (lf 96218878664867) (lf 96218878664867)) (lf 6644342851) (lf 120410617757850)) (node (node (lf 3246879176145877762056) (lf 2072701) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 62126769446953) (lf 138554572243056) (lf 62126769446953) (lf 62126769446953)) (lf 1044953874766020804) (lf 1153045214564843680)) (node (node (lf 10805829787) (lf 3162395) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 8781650092566125297862) (lf 131407143526599)) (node (node (lf 95119098552483) (lf 3178861) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472891) (lf 423386199232135190) (lf 1071986469458493610))) (node (node (node (lf 1220629) (lf 508966138500743216) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 126456722931776) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 68725718556749)) (node (node (lf 7969822186296669536392) (lf 770110) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1080969475564880044) (lf 129206375243971) (lf 15369789635)) (node (node (lf 53330676293661) (lf 3195179) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120764056) (lf 1728595) (lf 62129454243881)) (node (node (lf 56627600613411) (lf 117657945423896) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808194401632412) (lf 53332287348821) (lf 68727060930637)))) (node (node (node (node (lf 1597587) (lf 139104396091565) (lf 1597587) (lf 1597587)) (node (lf 3837174991453258285064) (lf 131952670539816) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064398032928) (lf 15101272277)) (node (node (lf 117110136316053) (lf 9445818464106941382832) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (lf 1468220762757849154) (lf 123710025195679)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638464533) (lf 7315628109) (lf 486445941139210276)) (node (node (lf 2617548835) (lf 3195205) (lf 2617548835) (lf 2617548835)) (lf 7010609527555859234970) (lf 8043744303020015894674) (lf 136904835899561))) (node (node (node (lf 385055) (lf 7584211023) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 1523770) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197695649) (lf 423388948615282762)) (node (node (lf 86871620378770) (lf 136356019618006) (lf 86871620378770) (lf 86871620378770)) (node (lf 16040452267) (lf 128658162139236) (lf 16040452267) (lf 16040452267)) (lf 13356277897) (lf 436900846807679008)) (node (node (lf 12684894365) (lf 3326221) (lf 12684894365) (lf 12684894365)) (lf 846777897163571348) (lf 7449731143) (lf 61029808365639)) (node (node (lf 15235113123) (lf 3162451) (lf 15235113123) (lf 15235113123)) (lf 35738221977645) (lf 972894631594852500) (lf 495455339819909162))) (node (node (node (lf 5570256915) (lf 1080995317913796814) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 123157785346106) (lf 129204227498147) (lf 129204227498147)) (lf 6644392003) (lf 68725987057755)) (node (node (lf 119307280507029) (lf 8389361724) (lf 119307280507029) (lf 119307280507029)) (lf 11216124835161333661736) (lf 1044953874766020744) (lf 6913040483)) (node (node (lf 10671579287) (lf 3178785) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 1513262256791076940) (lf 135805189808295)) (node (node (lf 125905692565667) (lf 3162479) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021037) (lf 135804250415255) (lf 62129722712165))) (node (node (node (lf 46731190509587) (lf 141303419363561) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 138551351017536) (lf 4094042157) (lf 4094042157)) (lf 1459212463857246274) (lf 105181121517887267174711324)) (node (node (lf 50031738724379) (lf 141304224751857) (lf 50031738724379) (lf 50031738724379)) (lf 3959857203) (lf 129207314800843) (lf 15504007331)) (node (node (lf 10625756967207516225564) (lf 3178801) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 34638710399019) (lf 5704933395) (lf 66527500738601)) (node (node (lf 1324114368627269666) (lf 126454038577176) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 4362592315) (lf 53332287348761) (lf 110016382146554406048989228)))) (node (node (node (node (lf 17716936713) (lf 9298240007368016167084) (lf 17716936713) (lf 17716936713)) (node (lf 101716168335525) (lf 102266661453876) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389089) (lf 14564368537)) (node (node (lf 954862087250813074) (lf 679987) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (lf 14430036163) (lf 122610245099679)) (node (node (lf 1946378261) (lf 3260675) (lf 1946378261) (lf 1946378261)) (lf 252230719546621972) (lf 14027432133) (lf 125909316706469)) (node (node (lf 2886000675) (lf 3162439) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 46734814781461) (lf 16175145129))) (node (node (node (lf 1433759) (lf 7449960527) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 1785946) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545760) (lf 423388398255423514)) (node (node (lf 117658348609682) (lf 141303956299961) (lf 117658348609682) (lf 117658348609682)) (node (lf 8781505959783715651750) (lf 128658296356966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15638143175) (lf 123710025179297)) (node (node (lf 2214846487) (lf 3260687) (lf 2214846487) (lf 2214846487)) (lf 1515577) (lf 14966989007) (lf 495453140528185382)) (node (node (lf 55528088969251) (lf 3277149) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311901) (lf 118761551593620) (lf 131407546245291))) (node (node (node (lf 12013707411) (lf 1076488969238724782) (lf 12013707411) (lf 12013707411)) (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (lf 14161584323) (lf 51133398294557)) (node (node (lf 101715631349909) (lf 140754468831420) (lf 101715631349909) (lf 101715631349909)) (lf 132503030849705) (lf 58829979607107) (lf 7181492323)) (node (node (lf 14966579351) (lf 3227941) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 15101206735) (lf 9076843046387410583718)) (node (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472885) (lf 135804116066455) (lf 68726792478821))) (node (node (node (lf 46732801155093) (lf 141303419363505) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 15369543875) (lf 6510338135)) (node (node (lf 10404368998033204142098) (lf 141304224686273) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840787) (lf 1053962173398221003) (lf 1876069)) (node (node (lf 123705863954585) (lf 3195187) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115739) (lf 6107586627) (lf 15638257893)) (node (node (lf 127005338427555) (lf 138548666662936) (lf 127005338427555) (lf 127005338427555)) (lf 4228341791) (lf 66526426865689) (lf 139104396091627)))) (node (node (node (node (lf 368669) (lf 9298240007367613317292) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 119858847760436) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744801) (lf 136904298930329)) (node (node (lf 47830433718291) (lf 2023603) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 138553095848026) (lf 7449468967) (lf 7449468967)) (lf 15503909063) (lf 1008928926440472734)) (node (node (lf 6241394717) (lf 3211529) (lf 6241394717) (lf 6241394717)) (lf 103915996995749) (lf 1695823) (lf 130307497435301)) (node (node (lf 3615787041520735256611) (lf 3162443) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026797) (lf 414379549934632980) (lf 61030211084387))) (node (node (node (lf 1204243) (lf 110620845065368920025317422) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 1917034) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 120410684874907)) (node (node (lf 2066179465188917542920) (lf 1153058410315186360) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 62126769446959) (lf 131957099724906) (lf 62126769446959) (lf 62126769446959)) (lf 15638077637) (lf 141302345375905)) (node (node (lf 6375596059) (lf 3195157) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 16040714443) (lf 131407277777095)) (node (node (lf 55528894308389) (lf 3318163) (lf 55528894308389) (lf 55528894308389)) (lf 95509714830349899919622172) (lf 423386749323591750) (lf 131407411765419))) (node (node (node (lf 14161207443) (lf 508967238281003088) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064430763) (lf 117660629778496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235342531) (lf 68725987057749)) (node (node (lf 101715631349897) (lf 140754468831420) (lf 101715631349897) (lf 101715631349897)) (lf 132504104607917) (lf 113813212455107) (lf 7181459491)) (node (node (lf 35736342749209) (lf 3227943) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 16174948557) (lf 62129454243941)) (node (node (lf 1026919682362613922) (lf 1245208) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139100905971869) (lf 9076770979996205891734) (lf 68726792478765))) (node (node (node (lf 86321931657363) (lf 141303419347121) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 136353669906516) (lf 15906218155) (lf 15906218155)) (lf 14295867589) (lf 52232909938719)) (node (node (lf 102814874558611) (lf 141303956119745) (lf 102814874558611) (lf 102814874558611)) (lf 12148170899) (lf 5167996997) (lf 59930162520101)) (node (node (lf 123708011454621) (lf 3277117) (lf 123708011454621) (lf 123708011454621)) (lf 279255615845777434) (lf 14698586323) (lf 132506789404841)) (node (node (lf 126455515504802) (lf 105564391079976) (lf 126455515504802) (lf 126455515504802)) (lf 105565935583406) (lf 136903762043093) (lf 130307900350669))))) (node (node (node (node (node (lf 548899) (lf 132507057823949) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 125355600674856) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260897) (lf 16711885015)) (node (node (lf 117110136283283) (lf 9445818464107210014896) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 126458199326806) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 105784551419033653416149022)) (node (node (lf 120409073901723) (lf 1157563658807279808) (lf 120409073901723) (lf 120409073901723)) (lf 33538661834789) (lf 7315529805) (lf 486445941139456036)) (node (node (lf 1008911880453079192) (lf 3309887) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 105015911276699) (lf 14430134419) (lf 16175145189))) (node (node (node (lf 1679517) (lf 7584211047) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 131953475846196) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728433) (lf 52233044189211)) (node (node (lf 118207768879251) (lf 16712130791) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (lf 14027382981) (lf 436900847076180048)) (node (node (lf 10537361557) (lf 3244301) (lf 10537361557) (lf 10537361557)) (lf 101716973625493) (lf 6375989323) (lf 1062977070777794724)) (node (node (lf 11476983971) (lf 3178833) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 117112149942421) (lf 61030076801099))) (node (node (node (lf 1812127763) (lf 132507192058031) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 116560715481146) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 999919527894007962)) (node (node (lf 88520954929301) (lf 68726792364093) (lf 88520954929301) (lf 88520954929301)) (node (lf 11215908654132681343016) (lf 138555109113976) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 972891882010476680) (lf 9445746397715736690848)) (node (node (lf 10805829783) (lf 3195163) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 1712209) (lf 135805726941383)) (node (node (lf 99517145063587) (lf 3195245) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 122610110881991) (lf 1062978719843958954))) (node (node (node (lf 29138736029715) (lf 141303419363565) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009387) (lf 128655746220096) (lf 4094009387) (lf 4094009387)) (lf 55530505150531) (lf 68725718556701)) (node (node (lf 7969822190145161576584) (lf 7382745150) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1080969475564880040) (lf 129207314784459) (lf 15369789603)) (node (node (lf 53330676293657) (lf 3244331) (lf 53330676293657) (lf 53330676293657)) (lf 1116994424494424216) (lf 5839167571) (lf 66527500754985)) (node (node (lf 56628003282983) (lf 119856968712216) (lf 56628003282983) (lf 56628003282983)) (lf 9298010295745849426076) (lf 66526426882133) (lf 68727060930605)))) (node (node (node (node (lf 1597603) (lf 139104127590605) (lf 1597603) (lf 1597603)) (node (lf 3837174995301750325256) (lf 136350717116456) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292766964886405152) (lf 136904298930389)) (node (node (lf 117110136348821) (lf 9445818463007429755056) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 138552827412566) (lf 3288719399) (lf 3288719399)) (lf 1468229558850871362) (lf 123710025162959)) (node (node (lf 981886983818403986) (lf 3195139) (lf 981886983818403986) (lf 981886983818403986)) (lf 33538661720085) (lf 14027432139) (lf 130307766132963)) (node (node (lf 2885984291) (lf 3227973) (lf 2885984291) (lf 2885984291)) (lf 855787295844221098) (lf 1744981) (lf 15638241449))) (node (node (node (lf 647199) (lf 7584210991) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 1572928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197630113) (lf 423388948615282714)) (node (node (lf 963857191877664914) (lf 2039929) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819226791) (lf 131956697071716) (lf 12819226791) (lf 12819226791)) (lf 14564335815) (lf 436899747296051232)) (node (node (lf 12684861589) (lf 3162383) (lf 12684861589) (lf 12684861589)) (lf 828761849185206420) (lf 7449862223) (lf 495453140528414790)) (node (node (lf 8338730055520019054755) (lf 3277139) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738221977629) (lf 118761551708308) (lf 486447590205374506))) (node (node (node (lf 3025491222364862709779) (lf 1080995317913796782) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (lf 3615931174303144902723) (lf 53332555816989)) (node (node (lf 119307817394327) (lf 68726725247036) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783085) (lf 1044953874766004360) (lf 7181475939)) (node (node (lf 12819095707) (lf 3211553) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 1513271052884099148) (lf 9076870068535266394310)) (node (node (lf 125906229436579) (lf 3285391) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 122609976631447) (lf 68727060930667))) (node (node (node (lf 46732801122323) (lf 132507192074449) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 117661971955796) (lf 7315267629) (lf 7315267629)) (lf 1459221259950268482) (lf 1826911)) (node (node (lf 50031738740763) (lf 141304224751841) (lf 50031738740763) (lf 50031738740763)) (lf 3557187619) (lf 129207314768067) (lf 15772442819)) (node (node (lf 106113677910173) (lf 3211569) (lf 106113677910173) (lf 106113677910173)) (lf 34638710399003) (lf 6107619411) (lf 66528037642281)) (node (node (lf 96218610196643) (lf 128653061865496) (lf 96218610196643) (lf 96218610196643)) (lf 4362592303) (lf 66526426882073) (lf 110016824881924623630434348)))) (node (node (node (node (lf 17717067785) (lf 8855504637150434525356) (lf 17717067785) (lf 17717067785)) (node (lf 92919941079177) (lf 105565196386356) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744825) (lf 136903762026649)) (node (node (lf 954862087519248530) (lf 6577340466) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (lf 15503777987) (lf 1008928926708973774)) (node (node (lf 6241361947) (lf 3326211) (lf 6241361947) (lf 6241361947)) (lf 270245118056103956) (lf 15906513101) (lf 130307766132933)) (node (node (lf 3422871587) (lf 3211591) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 51133264076869) (lf 16712016041))) (node (node (node (lf 1695903) (lf 7449960495) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 1835104) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595480224) (lf 122610245066955)) (node (node (lf 1253401) (lf 141303956185273) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (lf 14564253833) (lf 141302345490641)) (node (node (lf 4228128799) (lf 3293455) (lf 4228128799) (lf 4228128799)) (lf 35737953542185) (lf 16040730831) (lf 495452590436827174)) (node (node (lf 55528894275619) (lf 3342685) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810925) (lf 1761367) (lf 130307900334251))) (node (node (node (lf 14161191059) (lf 1974385) (lf 14161191059) (lf 14161191059)) (node (lf 129205167022243) (lf 136351925076026) (lf 129205167022243) (lf 129205167022243)) (lf 15235326147) (lf 68725718605901)) (node (node (lf 119307817394325) (lf 17181941948) (lf 119307817394325) (lf 119307817394325)) (lf 132504104607919) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 14966841503) (lf 3309861) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 16174948559) (lf 9076870068535266164902)) (node (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472877) (lf 9076798002144061571270) (lf 59930565189709))) (node (node (node (lf 46732801187861) (lf 141303419347177) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 126458065109076) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 6510338127)) (node (node (lf 87421711769747) (lf 141304224555201) (lf 87421711769747) (lf 87421711769747)) (lf 11289668610479358230546) (lf 1053962173398212802) (lf 59930430972003)) (node (node (lf 123708011454623) (lf 3227961) (lf 123708011454623) (lf 123708011454623)) (lf 279256166205636650) (lf 6107586579) (lf 128108608659625)) (node (node (lf 95668787273890) (lf 98967321215016) (lf 95668787273890) (lf 95668787273890)) (lf 11732417495893935505438) (lf 66526963769369) (lf 132507057873101)))) (node (node (node (node (lf 630813) (lf 1957999) (lf 630813) (lf 630813)) (node (lf 101716168335497) (lf 123157382692916) (lf 101716168335497) (lf 101716168335497)) (lf 106115557171377) (lf 16711884953)) (node (node (lf 47830836387863) (lf 1859795) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 1004422578034032798)) (node (node (lf 4093878293) (lf 3227913) (lf 4093878293) (lf 4093878293)) (lf 103915996995733) (lf 5436465223) (lf 1062977070778040516)) (node (node (lf 11208532131) (lf 3195211) (lf 11208532131) (lf 11208532131)) (lf 35738222026781) (lf 396363501956268052) (lf 61030211084363))) (node (node (node (lf 1543675923) (lf 132507192090855) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 1966192) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 122060489244874)) (node (node (lf 3246879176145877778452) (lf 1153058410315055288) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 35737416605737) (lf 136355146301546) (lf 35737416605737) (lf 35737416605737)) (lf 15638143173) (lf 1153045214564909264)) (node (node (lf 4228112407) (lf 3227925) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 14966972615) (lf 131407277777063)) (node (node (lf 55528894341157) (lf 3342687) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 423386749323591702) (lf 129207851638955))) (node (node (node (lf 12013756563) (lf 508967238281003056) (lf 12013756563) (lf 12013756563)) (node (lf 1053944578930204834) (lf 119859653066816) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14161633475) (lf 53332555767837)) (node (node (lf 6789122479188201341064) (lf 7449862207) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132504104607913) (lf 120410416455883) (lf 106993846205060452603936802)) (node (node (lf 53328528793625) (lf 3309863) (lf 53328528793625) (lf 53328528793625)) (lf 136901614182553) (lf 132506252353741) (lf 66527500755045)) (node (node (lf 1026919682631049378) (lf 102264782405656) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 7084401006900703232156) (lf 9076798002144061472918) (lf 68727060930661))) (node (node (node (lf 99516071190675) (lf 141303419314385) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 138552693194836) (lf 11879686309) (lf 11879686309)) (lf 15369609413) (lf 6376087631)) (node (node (lf 120407060603027) (lf 141303419248833) (lf 120407060603027) (lf 120407060603027)) (lf 12550824099) (lf 6241755211) (lf 55531981545509)) (node (node (lf 123708011454617) (lf 3309885) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559963) (lf 14295916739) (lf 16712016103)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (lf 105565935583390) (lf 119311441764505) (lf 130307900350637))))) (node (node (node (node (node (lf 141841429446674) (lf 132507057823917) (lf 141841429446674) (lf 141841429446674)) (node (lf 2066251531580122365960) (lf 126455112319016) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533936) (lf 14564384921)) (node (node (lf 99516339658901) (lf 8892402629997261095088) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 128657222615126) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 120409073868947) (lf 1157561459784024256) (lf 120409073868947) (lf 120409073868947)) (lf 33538661834773) (lf 6241755205) (lf 468429893160960036)) (node (node (lf 1008911880453062808) (lf 3350935) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 105015911211163) (lf 14698569923) (lf 132506789388457))) (node (node (node (lf 1679533) (lf 62129856897103) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 136351522422836) (lf 101716168319113) (lf 101716168319113)) (lf 141300197728417) (lf 51133398278219)) (node (node (lf 118208171548823) (lf 16712130775) (lf 118208171548823) (lf 118208171548823)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (lf 14564253893) (lf 436900847076180000)) (node (node (lf 12684861595) (lf 3260685) (lf 12684861595) (lf 12684861595)) (lf 103915996881045) (lf 7449731147) (lf 1892455)) (node (node (lf 12013854883) (lf 3211601) (lf 12013854883) (lf 12013854883)) (lf 68723570860077) (lf 119311307415701) (lf 495455339820105802))) (node (node (node (lf 3422740499) (lf 131407411994831) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 117660227125306) (lf 129204361732267) (lf 129204361732267)) (lf 5570617411) (lf 53332555817045)) (node (node (lf 84122774184073) (lf 8389492828) (lf 84122774184073) (lf 84122774184073)) (lf 11216124826914795126824) (lf 1044949476048404616) (lf 1153045214162190496)) (node (node (lf 12819112095) (lf 3244315) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 62128917192783) (lf 135805726941351)) (node (node (lf 125905424130211) (lf 3309933) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665309) (lf 135804653084887) (lf 1071985919098699946))) (node (node (node (lf 46730922074131) (lf 132507192107217) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234859) (lf 131954281152576) (lf 7315234859) (lf 7315234859)) (lf 55531042021443) (lf 105180088500219139439820828)) (node (node (lf 7969822190145161560200) (lf 7382745150) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1080969475564863656) (lf 120410416439491) (lf 15772475619)) (node (node (lf 10625612834976808796184) (lf 3309867) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1116998273120665752) (lf 6107603027) (lf 66528037642341)) (node (node (lf 56628003266595) (lf 123155503644696) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808193998979228) (lf 48934106603545) (lf 68726792429645)))) (node (node (node (node (lf 13020446866) (lf 139104127590573) (lf 13020446866) (lf 13020446866)) (node (lf 3837174995301750308872) (lf 138549740404776) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691421881) (lf 123709622493337)) (node (node (lf 810733705035423890) (lf 811091) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (lf 1468229559387799623) (lf 123710025162911)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (lf 270246767524986916) (lf 13758980293) (lf 128108474425541)) (node (node (lf 3422855203) (lf 3260741) (lf 3422855203) (lf 3422855203)) (lf 855787295844221082) (lf 51132995625029) (lf 16712081641))) (node (node (node (lf 647215) (lf 7449960551) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 1736788) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7121298999747529801888) (lf 423388948615217178)) (node (node (lf 117657945956498) (lf 141303956300009) (lf 117657945956498) (lf 117657945956498)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (lf 15638077639) (lf 123710025179345)) (node (node (lf 846764701413228692) (lf 3211535) (lf 846764701413228692) (lf 846764701413228692)) (lf 846776247694688404) (lf 14027448523) (lf 495453140528414758)) (node (node (lf 1351717) (lf 3178845) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 972894631594852500) (lf 495454789460115498))) (node (node (node (lf 10134659219) (lf 1080995317913600174) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 51133398294605)) (node (node (lf 101715094462601) (lf 141304224653501) (lf 101715094462601) (lf 101715094462601)) (lf 132503030849709) (lf 1663051) (lf 6778806339)) (node (node (lf 14966579355) (lf 3277089) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 14027448525) (lf 9076870068535266394278)) (node (node (lf 99517413531813) (lf 3309935) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138605) (lf 122609976533143) (lf 62129722712141))) (node (node (node (lf 29139004497941) (lf 132507192074417) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 119860995244116) (lf 4094009381) (lf 4094009381)) (lf 13758931139) (lf 53332690034775)) (node (node (lf 50031738707987) (lf 141304224751809) (lf 50031738707987) (lf 50031738707987)) (lf 3557187603) (lf 981897982156300482) (lf 15772442787)) (node (node (lf 123705863954589) (lf 3309873) (lf 123705863954589) (lf 123705863954589)) (lf 33539064487963) (lf 5839151171) (lf 132506789404901)) (node (node (lf 127004935774371) (lf 131951596797976) (lf 127004935774371) (lf 127004935774371)) (lf 4362592287) (lf 66526963769429) (lf 110016824868412175078228012)))) (node (node (node (node (lf 11342651529) (lf 9298240007368015970476) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 16711950553)) (node (node (lf 954862087519273109) (lf 2023651) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449468971) (lf 131956025983066) (lf 7449468971) (lf 7449468971)) (lf 14430101703) (lf 1008928926708973726)) (node (node (lf 2214830101) (lf 3350935) (lf 2214830101) (lf 2214830101)) (lf 270246767524872212) (lf 15906480325) (lf 130307766132901)) (node (node (lf 6644097059) (lf 3227975) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 51132995510293) (lf 9150666052579048063144))) (node (node (node (lf 1695919) (lf 7449927759) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 1867876) (lf 1400875) (lf 1400875)) (lf 9445602264933327044768) (lf 122610245066907)) (node (node (lf 18143619768341) (lf 141303956054201) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416622121) (lf 136354877866086) (lf 35737416622121) (lf 35737416622121)) (lf 15637995657) (lf 123710025113761)) (node (node (lf 6375612447) (lf 3326223) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 13893198023) (lf 128108608643271)) (node (node (lf 29140078370853) (lf 3211615) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 52232641470535) (lf 130307900137643))) (node (node (node (lf 10403111059) (lf 62129856946257) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 138550948364346) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 68725718605853)) (node (node (lf 101715094446217) (lf 140754468831420) (lf 101715094446217) (lf 101715094446217)) (lf 106114751766697) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 8191210140627843104918) (lf 3162407) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 132506252353743) (lf 9076870067985174806694)) (node (node (lf 810742502202319010) (lf 92369177608216) (lf 810742502202319010) (lf 810742502202319010)) (lf 139101174472861) (lf 8191327264458147414166) (lf 59930565189677))) (node (node (node (lf 10182836931263069331474) (lf 132507057856721) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11611234469) (lf 128657088397396) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 6510338079)) (node (node (lf 102815008792731) (lf 141303956250849) (lf 102815008792731) (lf 102815008792731)) (lf 12550840499) (lf 1679437) (lf 57731139264549)) (node (node (lf 106113677893785) (lf 3277113) (lf 106113677893785) (lf 106113677893785)) (lf 279256166205636634) (lf 102157552558725185994768402) (lf 136905372803303)) (node (node (lf 126455112851618) (lf 1376296) (lf 126455112851618) (lf 126455112851618)) (lf 106115691405487) (lf 123709622509781) (lf 132507057873069)))) (node (node (node (node (lf 630829) (lf 62129856929895) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 125356405981236) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171361) (lf 9150593986187843240088)) (node (node (lf 1252017190694215698) (lf 1859763) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 1843297)) (node (node (lf 6241361941) (lf 3326217) (lf 6241361941) (lf 6241361941)) (lf 99517816152213) (lf 6376005711) (lf 1062977070778040484)) (node (node (lf 11476967587) (lf 3244363) (lf 11476967587) (lf 11476967587)) (lf 68723839311931) (lf 414377900465750036) (lf 61030211084331))) (node (node (node (lf 1812111379) (lf 132507192090831) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 2031736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033730115) (lf 122060489244826)) (node (node (lf 3246879172297385738248) (lf 1121531562716496056) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 62125695672361) (lf 138554169589866) (lf 62125695672361) (lf 62125695672361)) (lf 15637979273) (lf 1013431976446263456)) (node (node (lf 6375596055) (lf 3277077) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 16040714439) (lf 135805324288167)) (node (node (lf 10773132750418941878306) (lf 3228003) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557187757) (lf 396364601467912214) (lf 1071986469458690250))) (node (node (node (lf 14161240211) (lf 508967238280806448) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064422562) (lf 123158187999296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8338874188302428700867) (lf 68725987057741)) (node (node (lf 7969714099905612644488) (lf 901214) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864788446912544936) (lf 129206509478091) (lf 15504023779)) (node (node (lf 53330676293663) (lf 3326247) (lf 53330676293663) (lf 53330676293663)) (lf 864792845361676440) (lf 16175079633) (lf 57731273498665)) (node (node (lf 1026919682631073957) (lf 105563317338136) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808194401697964) (lf 9076798001593970114710) (lf 62129722662989))) (node (node (node (lf 117108257235091) (lf 141303419314353) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 119861129461846) (lf 12685025453) (lf 12685025453)) (lf 15369674949) (lf 6376087583)) (node (node (lf 120409073885339) (lf 1157563659344281824) (lf 120409073885339) (lf 120409073885339)) (lf 12550824083) (lf 7315497035) (lf 59930430971973)) (node (node (lf 864779649745649816) (lf 3162431) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399648939) (lf 14295916691) (lf 136904835915945)) (node (node (lf 26940786663461) (lf 117659019165736) (lf 26940786663461) (lf 26940786663461)) (lf 105565935485086) (lf 15101272279) (lf 139104127639757))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33a62f98c8899cf0fac4714ce58012002c3784ce388b611542634ce182ca1a9a66fc397119533760dd831699b712142624cd98586217266bc81d110d33562b2859899a7068c4514cd18b120422667c3531175333633986a4999715942cd4cc982ba1aaa490c02109aa266c4904cc7904233161f588e09987208446f4cc1902a236265fc3eb174932f637888a29977208465b4cb9903a32de33988de996b159432d859a996720743974cb18ade2422657c4d30c6532b6336863c9957196c4634ca991e2236a653c7c911b132962b4856b15f5328e36687d508d21c0a650c7d31191327e46f881d0e992c7e36687cb0ece1c0a486c9d51219243e4878467163d2c360b18969961a00c248bc96909aa245c4d14c9d8f5e1ea427f84d4993701bc1884c9980e62f3264bc82f0e5d325619c82eb07320c3a649c7810e9932464908020991f19b43614c8d87d22382645c565191301cc2cd4c8785de2422485c3e9071924264858908990b0fa41cb843499070ebc4654c8180e60c425e4c581179131fe018883b126a26ec4e74c7d89a6134457d48e587d623924cdc9d313350f86228850f09050f7e1f0802307bd202e479880a982315746084c7b80b202aa5c7c3d7171d31e628a85130e3931de0f9875298eb21140f9874e98e731cc40688d098e72f144684c7182f61b02621c4a1188531be454800d093e1d34636c753108a07d2635c8451115319e468880d101e319a634c6df0e41202e468880b1012319e0148c6587ae2352631c14502a210d2630c53b0a5e222a62fc35702fa039262ec6190d89316e1e9832a98b312643a64c578d1a1af262ac74d18a719b46284b47908a2d1a628c81d11bd313e16e8430989b11cc3904c4b911a0a944414c49838a311e0f68230988b1264621c8430e9931063e4871c987f005c0724c3d8cde1a9a61dc47f0b6530e61aa88bc986f187445f4c3587d62f7a619c61d118130c601883f5126627344c14c2f83a61e1c38f4b0f961e26c2616c60b0b5930ae0e987870dc21fc438f4bf98a3e2fe25cfc34b173d30a617b83bd0651309e1a582dd085d26f64de89378062245c49b4c25874a0dda611c6731801308644f87c097e316045f84c1f9126167260ec1070729306e402802898330f4c46a4c178f2a22fa60ac803182711fc38e4c11900a22325f7c80917dd303e4128c0d8d961cb2605c6cb0e61302636588250eb61cba603c83911c1301624d874c980719c4600c82511bd2ffe156803897fb1ddc45c4bfb8cea1aac5fcc52111bd2fde41b88de97eb0d3c45e4bf38bfe17625f8c6870bb12fbe405802897db229c5aa4beb8f1e22e239ac82f0e692fa623d85a89287274c4a14be782aa0ffa5f2c8e30a5a23825f1c03101e624bc4a2c9d512892f861f48bdf8ce6238a5eec4ed0c852f6e1f488e297b320ac46f4bd785ba10da5eac3c9071d2f4e33c88e297a320b44704bcf890200a25e6c5650b392f2e1cf88ca97931a442758644978f11d42d44bc5901e00a25e1c4930bb52f063bf8bbf86b222ea5dec837177719d446f4bb98cda237a5dbc8a70c022ed647d88b8976717ec45e4bb1907223a25d7cb550bf614f42ed4bad869e22ea5d5c60511712ea63ca8b8a974f1e545c44ba58ce2238a5d1cb990e992e8633688e2973f0b7421c4b9d8af618fa5cdc74f173320744704b9787320dd25cac8ef17271e5445d4b918c022d7a5c7c3d500512e3647788bc9717229c30288be97130d4c45f4b878da620bc3964b85904a23825c1c473001d2e0632588ca96ff183445c495b93a2256a5bec5bb0a56237a5bdc49b16c12de63c2847f09992dde3b888b896eb1fe44694b738c2222e25b8c81d11d12dbe1a78b6d91f222ea5b5c49b0ea52da6498899793a2265a5b3c6d311292d96242872c96c7158c2ce4b618af217e42ed4b5f91ee22e25aec8a909361df43028753113a176a5adc2eb074a0c3a5acc6cb0e092d5e1e7802896ab15e42fd85d896a710fc27d84d508da26264cd89d313112d46390871f0a2e201c0144b4f8a7e2d025a6c2550f8d2d2e36687cb0f512d260f7877f0ea52d1e4218038968b22944514b438d9a1f4c3d34b41856200e259fc6cd0f5d2cf6288827b00512cee0f081ac9673093c1ca4b37903e2a7a59ac5110c852cce28888d0966322841c0863e965f1b944514b2d93ce01cc50e4ae395c6001a595c0630b352ca60318312964f0e3c0aa863e964b041c31f4b2387f20e3a590c4670e052c7e486800695f3001c0de8af8963b0f345784b1b85fa2c6617f800e962f1f043e38287162b14440144b138c0e176a588c2ad03592c3e4ea894c961b24bc585c0211613243c4914b07903e1cba582c90b00da2426484800696071bb427687c496031bb457fc6ef001d2bf603a8afb800e2be6010890913a6248257bc7670e092bd6018854b15e724b44e989a495e320043ff802895df0bdc1de838e95db1f74575c3af11912ba624d85d495cf1244572c4e708bd2b8e018890d13aa24ba570c92f00612b7e22a84510f7d2b760f7875295b707141964ad9811616ba56bc1d30e412b5619c8a2c95a728b4568c34313ed2b3e53a876114f12b3623f85a895972b2c5578ab70eb62b02565cacb15521d845564acb8eba1d9c55a4ac995922b2c53685e914e12b2e2f785e515012b2653d8a8b0bc62a92563c1250051) (ReplayFast.packedGroup 6 0x17a42fa89e29cc7022c0704e5b80120bec72d4e61954a2a2c2f589f09cbf1efc4e9881a939b067c4e64e5d83762d6a72dc0851a870cb4195828303b127164e288c698e7184469d4c6f85d60cd40dd830e981f13b422f4b498c2227563c488be93a71efc13d87c693a305941a0840c939b09dc0eb49c59496192c52449c183722d624dfc6e918dd26ee2f18cb4936323d463949ad8b06350a4d5c75b181d261e4528b488043261c0104007930e001a4afc98712bd247e4c3891e806326ec01849a193762682493c9cd124d24564e6891492272734489498f939a263a36ec9d10db924464e8891092eb27444ba495393a2254a49ec9d1127924764e8891c85eb275417a499d93aa27124bfc9d5136125ce4ea899c92c727544b1495193aa254249dc9d5127524ce4e989329257274c495497193a625fa4b0c9d312c1255e4e989568dbb26fc36e493593821b722bbc9ad0aed24ce4d5857685eb25cc17a492b92e20bd2018c9350061249e4998030804324ac0104925924a008248ac9270041001e48a80069227244c00349119222001a72cc1d308fe1c8444e86e30dca003c04285b0969b1bbc5a64d0380ba340a6b9c6cb1ae538863708e208e6b1b4c39a4c3386ba30ca6c2c7731b092efe3c58bbe9b930d746e44bd585ee2f52680c75f1a0131d63758c7498ef1bac63b4c7191ea31c25a4c6eb1691395e3c48b8a9bab09dc6ea43fd914e0ff272ac34f185136c61a58db096f722a45bd4d5f8a1e357a729c78b117d39460b283370811393e01383e69c9b20844704e4b89d618f2724c4eb0f89391e2a784c49c8b1a4431e4e4387862352720c67311cd38fe25087569c7b1504299888a9c77221429a888c9c7313ac37388470f7d38de24d85ff098538d610a84c69c67005c0734e31977218f2717c1d10051310e4548c429c5b19e446f4c0591523012715c7b70c8538a645488a29c4f05d401c4e0983a21c7a5e0c123086524be4528bc0924738344198031125e27544918e090fb61f640104e258ff6388e23e87249c431fec3df850f0e39387e0a7838e9c3b15b45364e1b8fea1fdc0144e1984d609a41874e1795e2234a70ac24d0719384e08f88ca925b24b40184e1189be1efa707c27b04b138363308e0b876e232a704c8c9118e0edc1da865f0041381e33b88e29c0b01bc1db83109c07047c1884e01807237fe58d8df7071d24a601089bb125137f633c856d0b7537ee44787029bf322841c74df78202003a6fac7cd119137ce3258a6e9be3221428a888a9bdf052421b4ded914e182445e4deb8ce2330a6f4c65f118d379e0bd84349bcb1b2c539490d921a001a6f1c2c516130084584896c984330841c6498d93a226326f0c2530719377e0318310931727544c54ddd8786234a619c7951865376e3e58a769baf207446e8dd69bb3014409280949baf170424287509bab067c0ee4dd3802e03726e8ca7514f2308c5384dcf834e06941c64dcd913e1b8437282590719372e628874e9b93005c30e80e49b8f192c4634dc58ab21afa6e1cbf10bb216140854dc18ce236fe41788de95e7153457980309b7b34b45374dbb84aa0e326dcc8990bad36de4538c169b6b229c45f4db388e61c726d8c1d3185134f617f8d3c9b5f19b42ea4dad892617526d5c581114536a60a181230301369e11b8b4a9b4b11842a284c49b4721740d782b5045536863c888ba9b3f1f7442e4d9d8ada29ba6cdc8fd0abe222a6ccc47d0e39306e1ca838d024e2c5a409c8071835204640880271025340e02f8d029b2f0b14018892d12d5264e4e989929b2b1c1438586cf08d5364e3b48cd89b2323846c7c3eb1459363601280231029362e2bd88d5173a362631e82871b0f049c59980289b0b1b7c5aac4990ea50ff60a8815516a90fee1fe803307f5360e33088cb02321a9a6c0c68311c535fe15582589afb191c6bdc6711a0d35e628e85ba9aef009401383dc9aeb178c66a4d738eba1cc26b8c32d065204b40484d6f94a20e7c5324d6d838e1c7a6b5c7830e4935a61758a2a9acf15e42fd85ac9acb05442ef4d638c7e190422e84f09ac31b2c3668ab2925b274c4964d5f88a213c26aec12d17dd272e4e989ca813f00c404f8933139a25026adc2eb061d35663e988c69aaf0b0c4314d558eb61c0a6a9c8f917e935463de86449a9f1b2c3af8cfe9a6f17e469b4d4d8bfe1b126a5c0850655321664288e09a930fa421a4d478f7a0e526a2c05d0211350e454800b093e02ac2ef4d4186ae10ba69fcc8d085d34f602b838e97fb22945fe4ceb914a33aa69dc77d117d34e60f7874e9a6f15e469ac8a915d134ce17b8d318dc2228a697c7710e9d34b633888de9a5719e46614d298ee61c72693c2fb114534963c28c129a4715e42ea4d218dbe074c3ba87209a3f1f2c68c4d1d801200342c54d1b8f0a223268cc6cd0e0924c649880309a2f1dbc38e4d158f9a231a1c4c8a109da2c0c1c486449a270e944654bb3914e2eca688c7dd118d343e42887be9a1b0bdc1c74d0b903e1b4c3964d0580c63412684c085065d101620286a69a0f17d4670436186c2022c1b34d0588c216ba681cce5114534060dd8b5899ff06ec3834cfd97b60e3a67dc78f19f3229c5d54cf798a21efa67acc510f8d33ce3e4870296d32da40184cf189361df430284ca99df17c46704ced80e60c4a675c77d1171)) (q (ReplayFast.packedGroup 6 0x22543828707061e0c4c02187d50fae11041d1893319213cf62fc8f3d0eb21dac3b28aa91a6e2dec7a081530dd21bac34c800f1d86029400c4f3d8bf20cf4175857911c6330c1f58f3d0d9a06ec6824f3d955a202c5304d058e0e34141894f35808a3cd479e866d1eae2a9c5018a8f154a2874794867d0cfe2a8469b8f4d153d3d5e79e8f558ce228ca7a6c7651e993d4e36c8f518ae622527a7c1670d593d3617586d3112a15d42b98f490e5e20c44988911047606c40cd4f4983ca078c5714f3d808a3cf47a48ab911be20944178ac3157e3d2e37087f11a493d263b98f489e7b3cf439388e311be1e941f5882f10163ca45324f3d99ce3cf27a4c6df11be20746024f419a6e2dec602854102a61a6279ecf3d11be20747a086df18093d1e390871d1e8b0a140eb4f439006220a7a0ca6310161e9279fc2c3080d3cf63b987850f493cee7888a689e730e840db830e841b083c106818b03d53cd602285fb1e43229c78fc78911713c061cb88da8f4b238c46f83eb1e3e330c4178ab4808b3c040228a411e422b2476487a514da29fc50c8a811dd7159c323859b0c5a238c03980ed1dd51e967648f2115921e947948a33146a237c40e8a2f0c8e3a4c40188831e67151435247a59e66287450d87a51e52288a799c2eb1e6a15b479988950b76237c3958f29153e2a843b78cc315453cd65378565112a16ec46f872b1e522a4c54a876f19862a5a799c56d11c63cd41f983f107d61c9c6df8f291e5e3ccc55e4f3591c60fcc1f883eb1e521dcc79a4f3794ee330c53c4f358ada2adc7978f338c8e33a476a4f2194623ca47648f210bc233ac79785e31e632a846df8a9e9e5f29d4796cdbf14ed3c865198f291d923c84795cdbf14753ca63fc88d09e433b2451c856d0b76121462880ee86db191c2cd40459e0201145208a111d920db47908ce714bd3c9e3c1871e9e433bc45508dbf1e422a7a792c2c3066a101a77fc35b11810db6764836d1dfe28ca789c93d128d3bfe61a8eff1e263c863b888a516e53c4e78986d314c6330c4058ab49dff3bfc4714f1f982a209455d8ef114cd30565318ef1156503be36f8771114a1d32022c58d1e021bcc76480ef15362a9c5148ac5151a283c2b682eb008a2252077c0ef143a286c50c8f071de2288c4058deb14491e966968821105e28943b78a208dbb266424640ef9d9203bc1b6c8e311be0fac52d8ef1150e330c4178a891e3e2a12077cec91e4a03bc36488e307d627ec7788a090da6330c5038a0b0ede3052077cec91e4a1bcc47183eb1e4228cc47183eb07e20fcc46f888f0b1a011452f8ef115421b6436d87a5106618cc49880ef1221011647183eb07e20fcc46f888f0bd216ec2de84490e5614ac1b689310362011436e4f2585d62254791c56d14653c8646f8a691e22330c4178ac1156e3c7e401876f1e3b1b7c6094f019e0228da78dc2b910c1011648887a500893c663828ae10faa2c2a78bc3f31e2b0fc44b44f1385d615b444a4f119de22af2787c6cd11293c065188f0114653c366758a629e17229451c4f01946a3c045084f0991be330c4178a250eee2882783cc3514293c160778afa9e07330c5054f019e022f7a779c6151de53c06175856d1e0222521b6c13d07e2237c2958927125a24fc4a78f030c5a1a9c075836c9e070bac326864919220e8418a8d5b007a0cec03c4f0194821b3477fcd8f1de228ea1b6c36d02ce0cec6ad4045808a18ca77ec3f111be14ac5b4848c9df72e3c4694ef994022a640dd833d1dc1001e236800713213bde17588949deb3b244714ef386b622f2769ced301e13bc646888d51ddf0f5c5784eed8dae1232775c3f107d63b52774c3f1013d3b9e599845f1dcb145c4684ee382ce24544a74ee185d622541898d5b0d9e1b4403a806d074224246488edf8cb23b762348598933f24444cf4edb94de19bc5364ed993ce3b544f24ed79296059a76ac5670c8e1a943538bf9124e253c0b381110c593b4e4a28ae09da315b42de4ecf8d4e2fec32c89689d9b3b341a1833913e93b364fd833d14293b2e4fb833d142131be1cc8c6e9d933b1c547867915013b1e338867314fd3b1612387c29d8714cc29e84ca9d83003c22d85da9d7f27ec3b48a669d7b095460d415d954a2b044f886a70d4a05840ae8ebb8a92151c4b44eb9897212f44434eb7811a0f44195434793ee0d1c4ed4eb594761f4c51b4eb382920602758c81300523abe24087229d5b0aac15781ac9d5707cc3ab4ea984aa386c3e04ea79c361efa752c4710b613a8e01b85391d431f1c4e982569d3f1de43a64e9d8a7a14e422f4e9b82a602c274cc53d0945325e3698c969d2f28ac74acd8f11c53a4e51e8e91998628ea747c81f0f4d3a360a781089d1735843e987029d131b343814e719ce22aec3e98aac8e771a542a086990066054c428873b0bb53a1e2a088511d0b00cc34d4e838dde1a5e17c88a28d2b1a5c01a86949d0321ac43a87be9cff15f437688a2815b054c0564e7d88f61312732c471098939867328e609cf7054c0594e798dd21d3259bcb37154139de3b4876d155d39d617c88a303460ca2739c32b06620be40ec4e718f9a1f745554e6f953a17d44f44e6b946e39745084e659cca2a042f689e6938b271473588c69cdb0bec2bf88a29cd723241d28a1d0c96286a734c2e10502399e13a87c09ccb) (ReplayFast.packedGroup 6 0xe647284f1f8c3a3c7a2c9cfa30b263e947658a0c9f4b164c7d18f9f867a28fa767c6070936176a2c9cfa31f4a164c51f8fc31f3d0a6e2f78fbd02ce3b3a103c2eb0bde0c4c039806d1dd63e4447088e30cee19d414d8f95125a2b8448c894b12d632444a28f4302ce03cc356837b0a92064c00982c9040d0a6e14882970536081c1bd80f3128e3f2648e80129f8f03a431f4fc585220a6c1044fb1852e25a249ac8950b3a110c49a4f958bde3ec2489c5ef11c619d433b88e11f2206c41758913036e06c40dd82eb0cb23d0c7b2892915c2225441a8839052e24d42218375061a1672489cfc1122615a42cc8f9388862252489c9131222252449880f31f893b866338aae8b270bac5068c670bde28147c983131dc2223c2c987090f9223427c9cc67140a3e540da8f931f6d3f1614b837a9f7f03a41bb4fb78bde3e4446f88e10cee19d41f88fb1925a24c45708c911e86118c7e089109f4b3e8c7d88fbf0cda19cc7d28a691b223edc7e1c5ef05d606ec3b58f6d1dc13f062b5806d0b35118e2b484630b313e967d18fb11f7e19dc33a83eb11c20bac1f583990c423e927dfc2eb11c60fcc1f883eb14d217bc7c88eeb1d9e3ef40b380731f4e0c427dec94b129a24b47a18fbb97f21a927d8c2eb0c4227ec1f5839911c2238c33b86751f4b3e44188837706ea01b45f14fa393ee3e9419a8a2d1f4627da77ec4491df93e8e19d88d11f3e06ec7d14fa9804226442364fa38f9231947d187050d9a2bc451d4fa593ee3e947d88fa89f7318146754fb183763ee47d888d09f7306ec74a866d0ce63ede4688fb70ff2200c6c48581151220845434fb79d7e2a0a7dac82514c53ece5308f090f0620945334fb198ca319c4058af11f5f2ab44108aaa9f5b29944108a669f4b3e947d44fab8d9a2a1a7d4cd5b1f4f0e5c46a4fa593ee06ec7cf8d909bdb0d6c6f64fa38ed21d7c40589ef156a3e8630e8cea9f3f319c51b4f9d8c0a133215cc85d10b60ae475d4f9b8f0622ea7ccc6ef04961f027c9c80b141620847c94f978aca16f27cac3a105d606f41318a0506ea319c1f589fa9f273bc45044f9185d60e8c7bac0750621362e0228f751b1629027c7c14908693e363d484ff0f5d3d16390871d033a3d127c5c94512c608fc1bc803f01e53e264b18ae09e071b7c3f88f029f0f1b843fe87229f0b11fc2d84f838dbe3c0e3b7871e9b17362c7814f7f8fbe152442d4f778d9a1f543d44f5d83761b2c68088391eb93c6636688351e313c0e7bb866d0ce629b475fc5811b11044617583eb073204426c5c57b1e06362c19e833514d23c446c4880b0cda3dfa6c5c8d11d7e19b46c54ebf9e0623541cb836911c60fac75f8f8118ce3bc44058aab19862ab27c0c1bb1ab53dfe6618ac09d7f235446882870f9215ec1ee8d89024e04b432185b10a7211846af87f90fe6298475f8f7d83761c2a7b7c3d7171e2ccc28b86431ede16c2781c57b1b1219b447183eb13f63bc44058f0314113dd60228f7514813dee561882515713dd67ba8a2e97c70a5c5f1411186220ddc2038e51081200fc08882b700f224f44984d8991aa23446c4863e9ef3339c52c4f7799ce29644058a7919863bc453b4f7586d23dc27b9c5391abd3dc646a88d1050e15ec6c58f67025a00a459986431edf01447464f678af63c5630885ac808b011450840ed8ace1664316862b11c6237c07684fb0a4e3c5277cc83d0e9901160228a349db320d44704a1b8ee21e0c3d2ca9f104a2a8a27cc4610b39011617587a5008a27dc76c8a1b0ce219dc33a8a6f15363be42f78a911ece2b84498892d129625ac27c88951e723d0c49985990b36110c03a806d1616244428081910d5a32540b34f438cba19645854f39867a3bae1758f3889f3247453785ef067a0bac44785690ad624440d88c950626356c03a80730b220e840b38b0b0d5a151427c854900262a5c1648785040e3ca47a18193152a20743d74a1b93ee28bc2f788df1dd63be45488a9b103a3ca454a8cc3105e2a5c50d8a929df30cf42f788ad05d606ec3b58ef91edb0c4c7b5c88f0b261c1a7b4c19d03e93b667aa8ed89ecf0fc447088351e522a527b2c1b1036e329276cca33147e238c1f583f107e6229c5178f631e7617843048ed89ec7191c7b0c56712653d7e45386051e3d3d5e2b4856b12113cee45e8a2d1e6b0d6c4ed4f0994c21dc45314a1b8dbe1dbc60249338be232223d2ca351e6a01143d28a1f1452286c338893314463bc4657cce7142924ce33889f51266289c3b586cd0b1a238c46f83f307e220cc498898d195e00140d987050e0e1f542354caf9e12224c1798373195e2442784cf53112a15d62ba8910926719c47848f588f4b3cd402289331eae1e9479d8ab115222aac3388ef119ce298279dc1bb067a0bac2bc85f91e753d763838ae10a122c2a79dc31300c616b23d2cf550f4a3cec5628f5d15713cee6738f3b19ce30547aec5fb19d51e965208ce71e761c9c7ac878f0f493d5e4998a0f140228243388ef119ce27ea499c93313ed34161f988e292673cd40228a4105d615e44998f570ce22a4454c86cd037617ec4538f59117a1d641998d049eb734dc5494f598bf6229c45c4f579266339c66188df105e17e47ab8ceb19f62ad27abca691e9b202c5604f3d8592083a499c2eb0b1a16d419e8f3d0ce22a4436681bb0ed6))) (q (q (ReplayFast.packedGroup 6 0x1e41894c8997c61db482a4be3947a23cc6c749b985d6415a034c671008a28cc520857b0cda2e7431e80e913ee0cf479c86750cee1634175811100d223841bb837b072e0e8c14b88d9124e253c8238a3d126b23cc40187f314c229940dd876b1e3101a633a867707e223748218927129e28b44b184cf05d623cc51e90470746356c18883790362018c034823f0b62243428786d90f4e2e3c653415d82ba28d22c9c7731809118e175831106ee0dd4036813b17c50a6e82190550a062c2a103c3f107e63ba42318931124e00144cb89b90d0a15942df8eed11290576022829b040e238c1f983f107d605745008a0d13fa159c32385ef19123b520aec8e307d60fc41f988df0b260cec0ae8a7d14f629bc52c85f511e63ce453c882b1936410c5858ebb0c921a920aecf6302ba2a6432e86591269164e2c98a2e9227238c1f883f311be20ac493894f07d60bac8278ed707460c422c9c593147d081e33886770cea280454d8a6f153217bc4898f392092081c1f883eb2086249c52e8f43129e23cc0b38a971d761ab214dc0451b163d3c4fb88e307d60fc41f988df05360cec7b28a7d14f6296479c88f314f23cdc3b6882b19362b8458584f70a16141c5c78feb1efa29ca7f5c7f911b13d9619d88e307d60fc41f988df0cba196449a8ac514d223cc560882b1fd524d603985f10676238c1f883f311be0bac79c8313037606c4826892917ee20cc7b2893485370a6c51750578746380a827c1671d761aaa14dc65d147e238c1f583f107e63ce414d4f4f93ee1a8433986750cee19b41758f4f0676413c53e8a7b14da3ce42c081110c7e29640748c9b11e629e43b6905511c20dec5c2881d104220b411b8a7514ee2b84373896316161f0411f85070ff206c40cc870714e5415646e904310b6414e2858b0aa09f0cec33a86770c42244c562904f11c2394453488f3158220b47f5cfeb15c1413e19d867520863fae7758f429e9f28bc3108f4e9d9f22a47674f4f947e19d479c8f432086081a6c5c0451b1628fc4fb8a2f1fd6164a6c5c9f71b163d3c5174ffb847e0dea7a7c621147e244e33a8677209a0fc44894d8b945e188451f85ef20923d3c103c33d1b16081a7a7c33d0cea19dc1f883eb1b1e2904479892d1ff628f44a585491e9d3fae47183eb07e20fcc19d815d14fa29ec52c85f51e7223cc53c8c9b1fd5057619d88e307d60fc41f9904f158a29a44798eeb0be202d40ae505183620c4a827c5f11f76413264dc2eb0746326a489c07306760bac4898312a09b01cc19d82eb1e720c4c0d88fdea0970784399459391c60fac1f883f31e72412414d4207867a164c1035049867a3e42823cebb1e9d41161d388c904ce0dd278dc82d1e35410e1f983f115c141063f489c0a0770fac81d4045808a284281fc8e307e20fcc46588c70d4a3eec1d3850512d140f63098acca0770e7c81cc165081140de3658a369be7196c6f94045808a28d281ac3770c4a238a5d9c47f18d101165d9903300893b5e7dd86a7125a045c76b5033a04e28ca818c5790b5d40262f09009146d40be7f68a2ea05b29d44128a78a057059c814c92d1295409e3258d12818304f409a80c0a04b1b2c3af8706a04304e47fe4bb3976628d2809c2eb074a344c464850b1dd63fcc08a83769fe7199c48a89b29f63142c33389b51dd600825d9cff3008a404c81089fd1f62238c199867313fe3b2c5d98a0c9f63238c33a86771c1a0e9468988c90cbe0bac6ad837511c209c47d85021945e407c199833d067640844715023835a00cc0fc50218ce628fc80788bd114e28c280fc8e32033383480c501da032238a80dc54d0d55406633a86771a26197c7758b0b15c2238417583a5052e0dd2809c9f71fe601148019013145e0cec1998d8f13b618547798ded1182229451c867311be209480bc78f1479405601e85710b79404e0228f9f200540460db8314a01f17ec30a89e2a01b1e8c11f500b88fe1c92804c47f0b5d401e2bd85aca00b1e1438f50038c42344c32f8e0d07e20fcc17583a51ab63bac7fe81b1161624a41bc8ae112ce19d411f892311bd3fee1f583f107e63fea800ceeb16153fee7758b0b15c219d47fd4fff88f216a27fec2eb1dd60c4448a803f129203ca2bbc001000a15da7fdc94d15c22fe40b386aa9ff324b468986630cca3bac6484ff39fe601125bec68116f93fde29585ba9feb1a045fb4ded9bda28c27f9cfed14693fc619e82eb074a344c4648f391ab63e44188850b036201b42c88c91124a244444a894312c21b640798fef847e0de27f6c65b1a253eee33a8fba88c724b42318ae0808b01145084f6f91a223542bd8f6f1b113fae75d86a49fd322943ab4fe78d9a288a7f2ca25104a28827f1ca2310422892035c5ef125a2b847a18fc30b3616642348467192201ac4864fe18ef230127efc5ef125a2b847a18fdf1f86166a7efc07100ce118e648846312193f764b98ae09fb7126c2ef490f9fb2225438382f1121d3f6636886cf12193f5e36881ea9fab19cc7cb4045808a28d27e9c6df0dc23f4654f882f15413f3e66585070b393f365518821154101160228a409f973d0c4998fc38ad215ac4864fbd8c0a17627dbc6e10e3d3e965618b8515713e8e0d282569dd30fcc7744d8b922632522c9ceeb1f2206c44898fb707e60fc446e829a808b362c2c980449ca3) (ReplayFast.packedGroup 6 0x2ab417583112066018c53c860b1875065e5708963128a3ce419e82eb0aca3e442f28463112a2c2c7e782eb061a01b410580f3032e3fea14dc0730b39081e33c868105d63e442f2829b1f82081a848c60b0af62b32574c5ff15d13f5e47183eb07e20fcc17588df103a424c5358a691d9a299c3b68cc3104a20ac5328a63208624c454a891d12b6298479c81bb1f020e8c78b90910fbe004c3828fd70415424e47a8a40a12306ec3ef83130e0a01947ec508f8e5a223c2dd508d914a1ddc45f508ba106421c64890898cbe1f8c46350878cc242161d488caa1070e9c840c7e5119141fe13888c8a0fb1e143708c12a0f71f6c464507982ca102a83bc7e110b941d636b81e30e5d2a5637387f90ee62a543e0507393162c2c0dc8d94a0e30114508506f9dda16c278ec7731e3941b648e8924a0d71a9409b86aca0d31184833c5670b3141960748378a0c711fc830c5790bf216a282fc5fd0b5940a6367898d08d540368148168833306648064045808a28d282ec61d13a940064948967074a0bac80050098fc6216a022c9f720120114817505b8f121c7a819c33b1901408632d8a2ea03f40ac353500f97b23c5a800cb5b20424172022d009008a363c80f833514593e2e2bc857b1d913d3e2b785ba80d3298c6df8a64808b01a480480451f1619c451988f920023d3c51e8d130cea19dc32f866111c20e944168ae111921f945854f4f8ce6403c2bd8f4f1a25406615f87e510b93d3e33086751e9e410a800c33b2032344c33a865f2002410a7c5d009206601a40228f8b20b541761bc81b1047d3d3e32f85ad00c63d3c585505b9e6a23e451e88df104a41666398a389f1701a4804804511f2188446f88e3147a330c415833b16b606c477583a505d60c441f883f31c1a3e2c821500993ee01a40229009148136d63048db4a0af0d6c69dc8a51a7541362b285baa0231df4602500991de23ac8269009209e404282ac995091534ee30e8d3aa09b28f474a866d0ce64134827c3eb1e49413652d88a71b22209452d8a630b02411e3028ae8a03b339c53550018676326c8004f2587323c92808c36914ba19c474b5009952e32fc533500386be31ca7b2c5310ac13d6e746864298e722946394f4f85d60e848084f3780c63c52774c61115993b5e6b38eed1739329e29b84f08223044431e406980d228fa644c7f10e392f8e486904280d328d476589f700d22f8c3388a331c1a400c80e4be391c6400c8194a95939a1c7a489c76f0dbe200c38f464987d63942034c0691469164e37788a2889311242464069947e01a452041678dbe164a0aeceed0c8501a603489f68223053c321406982ba01a447188df008a0cf43248913152a20ac79c8be30d2a15e40888c8907460fac1f883f32086249c4a781671465322619e82eb1f020c44031900897c70cf479c82eb0af604442f085ad00c60c4c0dd8acd146d2a560228069194d24d635585030d4d244e653833d0bea326c79c88df11c621543b68cc31056209448389350af6326c1f883f305d6410c75d8b0b0d4a141c28588631efa244c2fc85ad159a018c554831316f6081404c80be9227326c8218b0b07e20fcc75d86a50a0e142c7be84f705d62e3c5f18a9500c6244a54ac3130362081454a80be97c72a1c7f58a82952b026c486856f112a11242dd49138af63b5c2d8464980d2238c0ae804512262a545f1833d1e72237c412882b1986207447183eb07e20fcc82189270222253c2f486491a6e28e2324ca87150a29fc3738167021e19340758af10c5e133c3df41679d762c2c0b386490d512a560228ca7067a17d464d8f3911be238c42a876d198620ac483893587e20fcc75d90430d4a2c2c324850709ee142c54a8f7d171e3fac5484913867a237c47182eb06d215ec31e8b9d122602d42fa8f391936322477685b1126a1db44158ed788c20fc41f98ebb20861a94585850b08fe3df451b493591c60fac05a8eed0b62143c22885f5067a326c79c83f107e6237c17585f91dae11fc49a851b0a562fec27885c1016e0c441898397037623643f98aac926b00c44e78ee9126a2ab40dd8f5d1e3220ea49ac33d11e624d453088d9072e3e02774c76b1dd22ab2776c12500a2023a774c7650ed61d64479893514c23c745314ed794b623cc544411191be20ac47183eb07e20fcc0884ca797c6238a489c33d11c60fac1f883f311be0bac1b48be310563ce464485e10223244c49389b9129e413a034ca3f148201a419f86730ce219b40ae82eb06d2044450089ff0bf23222088c069067e19d433b86710cda05742c680451e72329c4708ed71d92044452e88f3152e20947ad4ed7867e326c33682eb06d232245ce80e906f60ddc1cb839911b20a5c336857b0c7a2e7433986750cee17e4570893512c62a244108a87047e13b457881891dab03f40074ca79e7219c40228a33067e326c33682eb06d2322446e83eb0ce619d42fc8a5b208623cc5858a8909ee15243b68b8f194e216a6c5ca2d11e628f2034c15d00d229042f0867113ee0cf433682eb06d228cc644c57b0b5216b45ce863d00c60494028810908a2143c1888035072e13c449dcaf111b101a60ae8a4100d219c40228a3313ee0cf44dc8f390cda2e7407486a10cea19dc2c682eb02223224470837706f60e5c14b88d915c224ec4b18935147a208411f80010362)) (q (ReplayFast.packedGroup 6 0x1322583c6d3160d3e0638b87190a313a8644f8ea096f311ec83040eda1320e9479d907116f23e047cf80ed0c3242ba076c0ed155e0cec72e40ed8bc21a7c79c8fb101da42b48554f9f86d2230c1ef88fd214a3e7c1d282eb20664002855c6190c162782852c3a511921f2479c869f0abe1e14441881d1f62237a7f8c67d17ed2de684c8b79147e0fc41f98d130ca23fc27c0d099074a429451b8f81147d42966c7909920e23cec47e855f074a23243e486c702fa00648524b79a0e242ac5bc50af93e227a47c0c33d1f0142b61d2833b0c1642b2855c60b145d429e41e874e96f3363c79d907111fa42641d283e916f242ac51b90a71f0142ae8559098a15b3e0453950ab867639aa854caa91b7e2aaa5bccf3b20e22de451750a786660cf4219817d13e12de62af88fd16f200640be86c698af155c62b50a591fa157c3c284cb0d8e2234441853f02ea428e16a8038a1333cec84c8a40a13711842d450999016363a827c779110541262408d16a06b200c468501d8cfa237a809c55f0d8d403e2b3862c9ffb157c35e4ff985b622225bcc55f16f13afe3438ebe9f9323c446a4f3b832e27da775c3751dc30634131823e9bdb1d9c5024191832207025f8c5e51f2d065e0cb90711dd63cec51e8bf10c2e3f2419a833306763fe468990830cc619945858ded0d061a047704ded9bda28b27fcc3a511c23fe43ee88c89ff3276c51788251e1640747d988be9f933fe434f8ffd20252fc630b8bf09e2301cc05f4bf19e7628f480790351cba19b41d28d1311923f2432887cd0d02363c47d8f1111f61b040ba8a33146228dc51d88a717e216043708c7b1145403e79d900f206b0cec4ed866d1b1e23ec788500f9e76403c51e4ded93b623ec6f6500f874a1a7c68988c921061f8c4dc900ea03b23ec779500f9fe619f478b4f3b8c2e238c51e83a511921f748078ce718023c2c19d83331e7622fc47d8f08a01f0e9446487e31a26420c4dc900e9faf09fc1704eeb832e3f5c77550018c1629ea7fec67f0cfa344c84186550cae2c2c7704ff9874a0bac1bb88d717ca04ec7fc4fd7947a3f5c51f4fef8fba216a7ebc3a505d60cf468988c921060c3c46b89b90fc61f340d88fd706ee40d409d8ffc9faf26e417583a5192240044b086251fdd1e7e1ba879f11c13ec668983a51192142c19e89b907e60fc478b867d1fe23ec27cfc61913e103b61f883f31e7241247f8865101d93bae0cb8a3d11c63e7c46f882b1dd60e9468988c913721f8c78b4fc99a26420c33286631e2d3e9e32a86571e2d065e0cb89f69e2305f4360490f866e3202103c56513f9065e0cb9071040e243c7888ac3209e29aa788c61711da0da43368f109edf0fac5c24f6b970a2a4a788c6c111a223540958f0d850e0f72487c90f14813b86570904317a1243e30b88fb121d353e3b48d4e937b26f4342490f8cda243a5bbc8a516ed31c641788e0840f065c8388c71203a185c1038ce711da237c4128f0c98e3065c8388a3d18e229026a7c1bb1a3d31c647d861719d63bc45e2c8df198620945594b7591f626c663289b0832f065c4fb4b0591ea3bc24d9c68f0d1a00e24c7c0630b39235e1f88bd0852f20345e2420b8af216b20cbcfd720e2065c7e4820b158629ac1f5909884173f2414b820a8887339c534420b9f92081c67388df198620744128a6514c62a547d38a60840f339c53341979fae0bac838836916ea19b41058197158a081c5458443155e3afc54c8f1114f6159c7788f0f1579110e84d8a8a840f19b433c8a991ede3b8453d81bb08861864103444383761b040be820793e20cec676419794820cf4175876d20e2065c2218c67146e06ec60a83131ed6081c44a4443867a3e9c221866d18e229ca221c66d11ae426c5364197867a0bac3b6866d0d3e353c2b28895032e06ec60a82078d9e1b445824197867a0bac2b288951f22179433c8443067a3ce43b682071c9a19e43408683067a3ce43b6820711c220b40cb44438aca01cc645859d0886141c2368669131e26ca6a7c33d18ce31c47d38a7298e3182c487c6bd0ab22e3c46a48d78c1631c2105c66d15822b0c46b8a89067a100c1758f391a9e29e484d8aad03761dac18980731ed601b4487891b12da004c107820b051a0b2284dc5ff18e331c44d84d4fa12a418469b8aad08c2353c55a48d7867a0bac1b4867921362a5c7b78c6714f22ab40dd876b1f020e5c46b88950f921b3c3688f7d08d22c125bacfd7147a29048388b75147d428634386c09ff7152c77ec02113512c161758eeb1f220c4c5828c90982b11a43ef8f7c96eb0bac19e876d11c6237c661881d104a20ac60a8a2f1dfa2dd451b81bb06263dac036890f20852dd67fd816715662dd41eb89b09dfb238c1f985650bca225477e85ba9e2342548308f11155e39dc23086cd213f1f2c3814c158806182c60a909f21423e9e7d38f80a1433bc4555509f88fe2b3436f877318d23d1c44c819d0e9d42762d9880d101e0224014509b8aca15b453c8f6f152d424e32785989faf41c47eb9093052e3f2619e833514d10a5e14b8d8f213228b20cbc9311f92065a84cc3991e7d425e5318d3714b542562ff857915993fee5438a9515093f3e6378a90852f0bac34f8ac114ce0cf41f583991f9e0c441bb837517ca2384204811702760a5c8064fcf95820cf453383991f02) (ReplayFast.packedGroup 6 0x22c2d652458e0e224418952438996436c2665241806225740f4523f8ff611dc3df853f08bd48f61cf8a2aa4770b74442523987920bdc1c652378f961e9a91ac00b012148ce12a87c4a4570cb4194812d245548c617b8329245f0f141e38028a45b0be4372832d06521c7c390812d0a2e48ae1438028a4530be4913c2fb1705489633988df0b7614ac2464b118dde1ec41428b1118352f461478bd0a4471dfc5c45221918e232c3f183a9192143fe84785bb0b8220dc447856f0ae243fa90fc35306aa006290ec019098d3cd61a78f3521b2284290dc2b1080200d442752178af2485a90cc6e50e45485e2fd85a8a42b1624909c587001d15d62b98574a4230bdc876520f9152126c5bd8fe11cf248360529098a417157c3bc88a9093617fc71b920d2416483c24183e10a2e484490980390d1e1afc0a285dca427210c3468542a42321143aa82a1110d483e3bc849b0bfe482c454857916f634dc0a9868d007231d4007804f0b5948363bc849b0bfe157c90584cb11521b7c0b38c430ea6211401c868f0bba029c054801903de003a905c8a90b0639e42ea88451365482633885ef1a5a1664234900f11c63eec3528139053a2bca769c6330c5604e408a8ed2a40f235446883cd17dd481657883db11a9480e2af860b0d7948063bd91ff83e21d3a8fec8f923fa10cc0b68028a3fb23e416d8430a3f70e941da83f512e232428fcc6e30dca003a8fbcd3716f6054c05551f5919647ce3518408a3e323845f2813505222b828f7c2fb0dce226c17c800f05ee3a84288845108ae1d343ab81f51a421dec40d51ed8abe23f436351eb804227243f551e9810a023408550f58af643d45ce51e78bc64792056c05b015933362a48659199947960b1865d0d4d439e26690e70991478e02a8092a3c304b404751df865a01546b851dd858225a27e5c43d1e9d246e0398165237a46ac0618fcb123600528edc613011d476630980dea3af143c27751d584fe0b8a8e9c1270211474613b8256a003147c80051cf86560cbc1a981d8a39b22a43ab51cb8d060fbc47351c7875e233257cc46908ce2be28dfc29922bd06ce36591bf036647148e341b396b227040d951c9813a1a0c2de51c79e922b84104826d161547160f28fc50e5d470e41c872e991f16f464780bca383438c46a51bf837206ce0d98afaa37b06d41768312a377185c67551b98f2223028dbc79116bd46d63738849223d46ce33c8ce6a3631fa48d7c3b1119146b63088bfca3570eac0de8316a35319fc47151a7876e01bc18b51a59d92237a8d1c433085e21fc47f51a187d231c28cfc4850a8a131a8cec5571105466e0b280bca33320743e0519787de25a28cac56d0cde16f28c9c65b19a9464647788baa31f18f48c6c5410f7d04d609a813711c5462e1778894a3130504618518782ea1afa8c2c78d0e49460614c9180a30706540c5830ea3030a34203517f8d5a147c2a6517da2760cba647c159191d45ee1e4832ea2f319444654bfd91d62ff28bbc5670ca2166a8bac8f717f945ce1d5830f22e309a420350318bfa40c28b7c65b190545b64a981c0a2d714a4396516984a61f1a8b3c2b107fd45961d784069eeb0eb47ba51638efe22fa8b0c8e317ca26f28afc90d2065457647c878f1181456e47d91598c2e23028abcfc315c145564108b4aa2a707d43a75151906624b28a7c7e71efa453628388c6a29700fc0785149876a42028a3c6e10e4545162a686aca28715ec2d8497b877624544bd4c4f91e6313a8a0c663118d103e196840f065d44fe21f84d48827104c360513d922a25ec1dc513b872e232289cc3bd071944de15282e09c0f0fcc7035135867e3202899c82b0d02239a898c5e5199544be2058119080d44b6280850319a944ae89484090236045c665512982420474665512790562eea892c17d0c321b02891c8f511a944861d288c8a23f094c3e0511d8cda3a5a88bd117118d446e2cb8312a23320f47f05117912a1be42cc511586261c042d051138ed606ec382511182aa053c1c84bf591f62fd2887c6cf0da22422886c35d1179442e412885ca21323dc883c78f2205441647d91038c2e22e2645c5e3191544063be874ea1ff1cc404e8f48a1fb01d487dc46908ce2bea87cc65b119543de4238ea0a1eb14e432150f38ce63a5a105c5f7041534660de8d18a1e31ff43fd8028a1df0d54876c08b065543ae0128023103143a63c784cca1cf116429884a2a1cb121c2448ae2a1c70f641ed80289ee33dc446a90e191a20f2c1e6851700510a6e2b285e70535437e07f8642a1bb157c26550db889e128a86cc5e71915435e13d8392a1ab226c1c7839504f20f9a869c38f04f20e52868c1430d7d433e14981930479433668683930552383a865c1d30e3d4326161876d10c1431e364889d2137426c38150c58ed23a22839c54b20e6269a861c891061d43060a4817ea17f13ec23550bd825a00a257cc1b515f13be63738ef8a1770ed485cc7e9119142de36882ed112942c6365875b104a42c439650b5824209bc0108bf90d4226a42a550b1904a237c29488e1216205043ad86cb0fba216c4968937134a26643818529087a140424586730a9542ce5859032a1630a6460450af874a0c42856c34d185142ae0a580aaa14b1ba484cc6eb001d40ce294900182822b827d8c06505de0c427cfc78d002e)))) (q (q (q (ReplayFast.packedGroup 6 0x1af29e8c76d10b54646452877d23214f3e44e857d0afe11fc00793cd838e1c829e5ca89104a2a129e4c1c506514a3646a88d11012438a7d3c8d7251a3e9c9e3c82b20393e9e1f990831f4e24b4910528d91ae420c4718be50cfe24b4570928d24414f161288038a7873b2467353c1914207241ec832e9d5f4f041ec83db1d5d4f069dc93bf852e236243ec87d0d814ef61c9814d02154eee336853d11be1d5c4178a84a7732284046832ea76f0f041df8028a76b253c0b453b38ee631629d8c8d9275f0f341e58028a75b235446883cd052d3abe44e8029052e3aba9d5c89d169a1f0458e82870a22206a9d4c32906c20cba9d3c8f1240d4e962bc8a30a74727fc1a18a5aa74323845f28c7ea4cf09cc933517184de45c29cfc24907194e7641f884100712c0658087bf0f8a0aac41f8038a7374e6c502876515514e6e3ae876b140d4e66558876b141d4e5e139913ca72b159444a53938eba06f45ac8273061d4e463bc884309321d429c7c6cb0eba1c0a9c6c8a10afa15fc9c5c32d2713071400752638d9a498a9c3c28303b94e1619b8fb0a7070a1419753818a2e16c29bfc1d321961c8428b922aa6fb173c74d537b91322b329bcc58501554dde47b8cfaa6eb0a1c1428330a6e7021c1a68e72a6e319cc2b285e90cb632dc70686a719d23eec4718135053a40aa9b7c65b1ab14db63be84c70986187400c536b95e21f029b4c5d50bbe181c05553678b0e00a4270863ca6cb0f341e5837d005213943205363809e02aa70fc1551c3d4d8644d889f0ea639e49afc2af03e94d763e287bf0556095a9adc0af02ad41de1609076a6b31efc3e186ef26af0aa412b5205a40a23429aac8ef1de14d4e1428028a2c722948b151b986b223e48dc53518a6e115c27744e9801a13a412c534f89ca00a407c863ea69b22943bf874ea6971e045b5534985fa003a9a3c5ff0d81482669686470ace2094904530f82964c3a9a2c6c110f21afa9a1c76f0e9d4d063b9874ea67f03fc1c9533d8eba288299dc4970ba94bf63c992fca673005c30f514b8c6218ac09d914aa66f1e4c44653358152003a799cf3311154cce1148018a6630d74719532f8146003a996d0b114494cae13a82dea6531adc0bd8e1b1111012602480f0a64f3314509532583de08c2991c6010ba94c862f192a8a63f14f45ff531d905e288a2e1c68311c604f42e14b1189da139407f810700522c44007531b91c6237c315829d0a4e31fa98cc55f0c2e1af298bc5e30cde1a9298aca4d037627e2735ce6b13ed4c4e19a89f6a623294c3ee8a4ca61f015c0844d558d9635526f9cdf314e21944547530d895612c428c530b8a5e14342b0530987c218f28cdc073066e466a983c12d07cd4c1625193038992132c2898482a603118426452ff802e08d297ec01704654bee1578038a47f37cc46351fb875e47ea076c30301d9065e0fe8196a18b1f2c8624ec1880643ca022c30300893a2e376923e9a331e64745484d8fae34623aac8971d811d463aa87509097212c01b884ca3f70edc8fd40ed83fa03b260fc5f3183d3cee1818f3aa47f136c91f52378d9a48da824c805209130563b48c1493831d7c4e04ea38a823a8a760c89d1d8141063af9040a40321149004eab8dd63aaa919c6ef246542fe21f90be8333099c0cc4fa3854e3e8a8e8c19f23a142ae02b90aaa5f3118426152f7899214c42664c5998b200e297aca7d1faa2a32979c1d70e454bc648388d4a5df018c19552ed8cb635d2975cb99110d4ba600481cd1ae14b9e03185a0961b0bf4451415f82be2c32972d0871e2d4b8e338864b0d494b86187831705de01e296fc009011d4b760058108a5b7181c26652d98f062dba96bc38f25ab19b45ed52d381160d4419652d183a60d2c19452cf9ace013c5f652cd834e07d2965c771114a22fa964c8f91dfd4b1e2f49194a58b067c0ec52c3879223625b2cb6509894b0630985aca57f09543e052bd81160cba95dc00901294ae61a88613011638ca95bc409081a0a3c16352b5801206746b84dfb9bf61662959c6d103161c1268fc7671a3d4ac641c88e105324a7285cc3a721714abe7c58c50a55b002c04752ab8efa1d32954c67320994a9e136827308194a9628585050d594a8e13582c6a54319dc94fc3ef11c54a76365872e9fab178c7ea529b8fa61b3465092998e0a0e5c0d78328a52f1f846485295846a08cc0ce81dca5271fcc468529182361022947c10717394a3632b865516154a2e4719289827a16f2943c3b3250b199446551dd85764772941c77111754a061f48b98a4ff161c451527da3e21022840c3b1210149ee0398316a4f31f94464826b10b93fde2968ff6964b16245925277839a0cba603c3ed180d49d62ff86bea4e70e7c464527181220cba937c51f0a5a216a936c4ed0c7949ae4a58168a4d31db466c4c81865a013c6b84c1f867e32040398c1e86db159c1b6526784da101a42cc7c910b223641cb8406a4cb041c1c952638fa61c12930c7e7118d497e06c8096a4bb19544634e13876e384c18b479d8c561e7446f4efd9dfa153292dc651118d49661cb8316a4af1a642ec52558cb63452929c455090549460838642a49f373c0fa524d80b60164451505185da4142925c57d1ffd31062308c41118d1d5644b8754a4930394073804f0165406e0108b0b13522b8409a901aa48f) (ReplayFast.packedGroup 6 0x17526cfd48914e5334e1f48ba10c81086e01b82fd043651cc87a838719a61b9438c87870ede367a669c21b0f1e334a9f1c7071a32288c99dc1bb1411334e96a8cd2a1db10542088888a0f30d348764cd3843651cc87a837d11b203fc1c3857b00120fa423087590c7a1374275853b0a5e12f43bc879319a61af447e94ad27c5334e01482fd08c24cec46c82fd07d216b483c82db1156334c14450799206222415a827d20f252ac76694af29632afc6388ab8a95f2384a528d1914ca414c5115079811648c4199907918e2526c471507994ca2a8483c89eca67700dc1f4933b112e07e40d694ad835e529aa55cabd18e22adaa54d4a511c1529e6b088e10e0e5296555882f155151ce10d878525aa00341f0928128e54dc69b88ab899ff281c67f8aa8a8f30b7c4818888a6e32a7c55b8a7514422a14172c40526e1086e17e8037043651e487a857b070e526417286e50e3252763c58d9e85cb0fa45d082e4a24b0d4c9e450c786a60ca2172c2fd043651e42bd949921ea0df446c80ff070e00dc01a800907d218f426e853709d600a469184bd097e1e542d682e503460724451808f115e0ffc892949d178a431aa4ec417293a528e5468673154d5276a4d90b1291f523c541549b953e19cc5424417951219cc55142e5806e00d414482e50822105c72a9249011d52663758b44a8f3086c3c49478a9272a7c5428cbb1565520e55a8dbf157551e610d800d09060f8428984a90efa4b54a3750c7956a2aec473c82f11cd35866b08aab0da62aa26cfc1f903592cde55f8dbf1571086e10d847f04361b9417e83e908c2367c34885390d1248cca4b8773166e158ca454d9f84361b941f4846128f2431c25e84a909761dcca3784eb2906158c6cf8b37966e52465618a8d157e32ec5534b37959251f4a4888e117be2cdaa3dca7b28f62a92a48ca7928f62a8aa41c2fd291551be919884b0a85431e38c86e505fa00dc2c088a30c7e22a41c381ad0f1a07e210dd49321ea526431c852f097a086c6cfc6bd0d7e106ca37421ba92615ec87a838706fa526431c84dd01fe00a425e949b09d6236417e83e908c21d64a41879703860a2415a821b1b3e06b4a3894911ce22f14863948f290152465448bdf1545520e3c0948329222b0c5628abf156228a450787cb2939528654586731549524673886eb07d21d6447194a1035a06bca489480a9431bac39f549f9576282c5568ac1144a52763669112a93700dc01a8d370f2e0ffc0e182d705115266a49857b2919520e37581c92905524e96a9492a92f236446883c3120d52568588a9ea92711841f0800d090612f4a4685810ac62274919851305fa1d64a3c864128e60e1c425873d035a06bca4986bd0d7e106c4805493a9262b0c5628abf1a3e2ac2a49cac907d251f473888e329231c2ca47c6731539523696a863ca91722ac45154898cb62a72a43c329065e0d4404854858d9a1c1aa41c1ad0e7f1cfc451548195162a0c5448b1f150d51fea3f948113c217ac53854818bc6179c4f3547f950229b42f889e2a8fb2a04536947b8cb61662a3cd47909ba4ec2a3cc64106fa23623a0c741035951de57588c714b251d632d8a5ea8e718f42bd84830a2612a42a1547195862afc58f8ab09b3f2adc55e8aaf15822b1440f8d9ea8df137417e800d001251b431f838706fa03fc46c8901115e1e243ca88a303464f8aa36c57b09061e249d88900a8d70f3401454698d16051c35f54679152176aa32c5031fe5518e07f85810c7e51863498038a8bf00a42728ea6a8bb0bdc3e087f51c364cfe917933ea8b70ab41ff54598296015c05954579572194454954558eba4a72936c58724d9514e0e9834b066120c60f288310e5d514628986c6a89f0b743bd8232a2f70bdc8bd544d8af643d4a25cd5f0c8551266ef85b0a88f11bc263850d08bd51160148b571b71510e0e2932498bb157c62e544193b617b4518543f8ada19bc2f485baa87b182c566543b85e62252a1cc8a3286f0be4a1ac2fb001d50ce44f832ca8271b7c0f79412a8634e942fe9246a85f073c198542d814e00e2a15c08b20613c1636f87750e9d03ae0758f049e7f0d0c79f53fb89364feaa14c2ad03e9509e1f084c6a41f1de490753b38dbe4ecaa12c1050071508e4a180f0a8430e946fa533b8bf24ceaa0fc6b10b515076168822aa83706ac7075419893e003aa0bc3af0811505697d8752a8271dd43a94b418a8205545a054119092211c01c540f9116220c14082dea81b254c492540b894200e2a04c76d140d501e7e38376a80b00642655403846608c413e82e2a80300a424085a8a7ff35c4048802303b14ff613e82e0a7f71e043a853f98c1e16b29fbc1cd06593e06196832b1a863e045ab53f5892e17729a7c68b269d4fce42093f185a6221a9f7c1a7034208ba9f6c6430c7a053c34d53eb85420b829f4c7c30f7e06ac12b5151906a45429f3c5e50aca16fa6dcc087065510162f486730cb6232c2028bde8bbb36e42ee53e58ca218c29f1c037006a00a408584eb27c60b944088288a7c721fc43a828896af0f445ab5165a2ca18fa9f0c57b173a459631e80ff09ca00a2829c3af22ca10245758c8304da47c408d9052a7bf22743e389d31f454f762c4800ea7b7187461c53d991f233ea691c8a70bf6348a9ebc3cb1c294f564ed93d3868a28b2860c6c72182)) (q (ReplayFast.packedGroup 6 0x120c1f08025004e18f432187bf0f863a3402b88970dde095c2ed803705aa530434d43618f260d82acbc11109ca00cc6b48b9d02a61a2c030959728f135a607c81032b390d8612d8779095212fc25e8d692b4a207408883e10f7216b41b08bb90c7e0494028930f0286177407288ab286a023aad2cd6904b61de425d84bd2b4a11ecacfd59f0b595696019848307c2009c31e868b28f135a612d939d04b61de425e821b2b5a11ec2d6959b09d6569437787bd1ad200e40fb8029059e0acaad6c3e1223a18f2ad5ca55198a29a2ad4ca5b196e297aacfc4612b321a2cacf95a7a0e229344fc94f1204a293aad2c7c1278a568ead08247007156860418028ab3f0234042959dab2e00a2acdc63d2b16190aaccc63f158e0144acbcf99001d529ea6d832e9ad3009424185ad0107020c007487f9ad2284212dc4610eb221fc44e88a10af6162424183e1004a009c3bc87932af6202c12d911d0c81096e0848033001e096c0fc81ad035e3584a5387072aed56563398dbeab27339c5315591950e2a84ab78bdeab1f0d34072487fab0e55d425e958d0906009c1f08643004a3a34004825d0ef2339402e8793043607dca45814f0d2200e4468886b10fd5636a2690072b17053ca6d558982fa47b2ac3c4612b0b1d64abd558388c255eaac0caa513e217c453d557f95aa2842abec4bd09761af2abcd579146d55ee51b8a412af328ec75a8e88aaef29341f58a60aaeb55ac984557394ae0fac5355571905e3312ab7ca5107d62992ab6c1bb145155ae31e9359006a357a43fc87f056555a653b90f91541549ea9388cb1ab235baab3d567104a20845595567956a20bc55d5565869e0caaab1c6890a85076e17b81daaac30aa41518288aa631f34533438788aa11442c387c529862b7c1c3864502aa54c2aafc8a90ba9557654386731541547e0aa951eaab722a4aaccb1b11453eae7d58a82aaaf041c0075555a15617720edc2fd03b53a8e17b8ea2aaa7530c12687c10f8a13ac42855518be6276aaa7d233001d553615483f90071552e0a88038aa9328ecaa3c82f1471551651d87cd1479550e0aa8038aa832f2c52c543591463a0ca1a4c6791de319aa9fca7d0aca2a32a9cd53914ed54f65128d151445103e2078b57012254ee1a68328aa7331c453a545396ae514aa9bc1ad001d54d65228f3b142d54ce2f985e513c554c62a08038aa5f291c65b8a4a9c93092c01c86ef1c91541e8389507148d54b6741800eaa570e941cf8a14aa5301840075527949a2f2c530552596ae0caaa91d4a9118d548636487571ac1547e01a814d1abe1912a46c5650bca1662751d22f065d086e96a8ea3291a086ca8ed26d2a372c9400754eb8f1e1df44284ea3a5aa5234751870f2986086c93694d1001e16247258038a9a3053400785890c7d4d662bd94eb0c7d3a8e10d948d1d4653442bd84bd0b5a536c96a8b9c9eb72abc7ad8ac4a4a71c1c51b4ea387c252fca8d8039242a18f4751854124a6009c9ac551b85623b149ac551991b2545e1e583cd2a2b11f4014548d843652341f48ba1164a484ca89cb2529e618f2a88c0390a7249462c49250aa1f359c45385fb009e176aa10ca55157a2b145609421144d342617d8d088f3f31c452782eb074a1e7c890550d9196196c53b8df514f1542e50895099e7628aaa7cc5df0baa1824855548da9f2100401b8d5f04364854a464413882a104aa83cbdf14955416527882514a5540e5ab832eaa03295c79d8a28a9ff291c79d8a18a9fb39444f954fb81020182a7cc0351abe52faa7bc2eb07320ddaa7aca6518e2298aa79c451001d53c698a8a12a9df29445238a4b1976294a98ed31d1441239e55f88e7157153b652990af144953aea6d94e9897a16b2a73cabf105e2ae2a72c3510655538e344803895ab2b5451f54e1915e228aa6fd2150c795376093930ea9b70144a5c547b959229ec5628a8b0aca51eaa6cc057215652e407354d7a922105c858949aa13f2ac455f909f158539c673888c8a9a7176c34d4daf9b5e238a7adcab721622b02669c025004e0f8a10dc21b19a6534401c8f5b29a553560e48288a9a7086c669857b1abe5232a68c155029a2e72a67c2c314c153360bd8028a95339c4a548ab09eb71bbca614cd38436334c7ad86e50e3252f401c810502aa19046af82550f821dcc3c28850a97b0bf415694b1849e06b27adccd3043611841f084a925aa3d6aa54cabf0f962b0a7add23305fa0fa4320863d020a0e1c44e889900722ffc15881ad1d5606bc7ad5469a95252c4a5e9469140d52f68588c71157551a655a90c515653d6e3ac94a699a700340048cd3113a1c3c24183e1004a3d6c31e4cd3843612ec25484bd19a61c643b98785297a357ca61803928d20554a61803902a20fa42ee94c8a9970fa4a64c8e311c2105c412949aa98f2954522913513b9530e15882a90f8152f61f494bd1742530aa62ca0d14aa065c51354c38c8203e401c8bff055206b4450863c99a7003424183e1297e0094004810919a5530647e8888a97b52f4a5fc155029a1902a5ec00900722ffc08482a90c8622840d654bba96e41c45268a4f2162294aa5cc125021152de8388a56984b0bac61254b5940e293c5318f25144152ce07180e502520252a57c6d30e5d086e10d94ad806a00dc20054ab971e2362a44ca470aca2912a39c4bd0952) (ReplayFast.packedGroup 6 0x10d40b68149005218fc7cc93dc8213391425d84bd230e464caf28108aa0b3144ad24109abf6096c387863f2c1a0424455805d1145464e72284bb097a461c12d87190e1e22842c493dd2c1613ac34481090c81391612d847f08c2582451f91930b0254142758e44aa0b096c23e846108fe1e34b048a3f232658048e987190e1e5834336960f20e2541446f560fa86e0ca41978367010e01f40148039048e54dab06c47d2c02160425484bd0e321c3c31f94730bba226c02b95f8ac174f14a9b51939592464ab04c901223a55f28c6c4eb2319581e52595ff8ce6291a7dacfb514cd474e12d877323a550d613f83e4a3a750d412d84bd095212ec23f878d08fa57fc5ab9187298a21fca9a960329fe22ac2f28565272a474c45096050c7e19b42dd8a390e56237ab02c1271a89474e38791d31145580e34394dca3a71c64387858923a657e427586890c8150d612d877307be334c480825b0e321c3c23084bd095211fca1a95f72c025374a1b86910cda160445195f90ba200e4af6863900c204b41f188df04f24662a6ec5810c7e53742ee56018b0200d4ae686930c7d50d612d84bb097a0f7c387957d0d8e1a1c09588ab07c609e43e28635286957fe1cb847f0f1a11f45ab953520e2540487c8a4aabfb57ec34595cd0c7d57ee27586890c7957e6a9b93c5001d54de3e092fb2a6d461e3459186abef2b248c98a55156e2b047b78a68a32753248c983eb14ae292c5228405148d464e52c8a6b14be464c52d55f586ea04e407955f390c209b442d49f1abe62a2c53d85e713e157cea998a6d0bda2782af4c37906ee0a5411f55c9875e290a5e0c1271781563609184348213042409184bd09761afaa77caa1160e2a7aa63c8a11d5a4852988c0812a0543460bb80dea16b2a0432d8a6c84b7096c85a90d1113a15ec2c488d111b2120c25d83e1072e009425e84bf29de00d401995f126221efc483885107a610842138781012a039c43f9071298e284aac3d40d037d55d62ce811f0b314c4685a90d10b1215ec25d83e10906009425e94ef2be2160412d88d111b2158c48383d326221e046b0887f1129533ea678a04a9df43442bd8483004e00941f08589113a53bc3df87c52bce4d72a77d0d10af60f842c48483004a0424320866d04b63a4a9acc0391d56003a868d0b504b64d6401a81111abe139446c8b8f097a12ec46889070d16434431f5359a16a096ca7795752b0e4d64582866d2b1a571e46f88e31b1e5412ac6d0b52b0e53bcaba935911a21ac4803959b09ca1a24af45587a9de55d485a83e10c7a19b45828e96aaeb53bc85a825b2aea12f4254958708f62344a558906ab0f0f84aee863caaeb53bc71c95c726b212f425495c90d3553be85a957529de1a243438d5f0c86566cac684832b0e009408488ab1a055636ac686b111a1561e2418025004e12f425f87811a8a0424987800911a2236447a86b907ba037cab5c3671a8553beaba866d04b6520cab590b504b6120c1f084a9004a12f43c08643261e519c988c8d111b2241c1e994eea16b096c2309587262222742bd8589090612ec1f08025004e13dc25e87bf0f8a4d74af390b52be31a2cae255ef8cb62a7aaf5c34b065942d640e85810eb2237c51b841714821f74688885b0e1642d446455e782124f142a08640a6234c44af3868b0c7e12f425d90d0abcf096caf395eb2bc956ce53995b314f957b63df82ab0f8957aeac393112bce1a24ae384bd08f657a601c86e7109256943e082472b4216b2af3c63d26b20f82aeac33f13b54c4612d93110f025754af2c66d2bc7237caf0ca39104a28f2aefcc510f81577624183e1004a009c3218111261e3a34004935d112e176c743869b2bb71f0c01b8256abb307b40d655d7951a29f45148c9913e5575612d958726221e04984847b097a5662ae9ca350bd228c2ae8cac3151a2ae46118aa6ab9f070c0d651d9a3b2038c1ab8182ab9b00cc4288d68ab3318f427585ad26b25664ae5c03310a156763ee9120a623561c12d8797097a571c23d84610eb24c4437385ad286a021404687392b394c46a80907126222934a78870aab931b9c71c88a92abe1a4c01c94110f821d5c1238fa2ab8f1b9c71c848307c2009c3e28111278a4d72ae2c6410d7e050c084556b897a55aaae1c1cf0651570648086c3028605faadfca392b7b2904addca372b7342c451e55b7a162299aadad121143956ce53c90b114e9569e3369483978a520aa4aca9d292a2a8aab5d56b289a562c2d655a38a76357aa77d07129dd538e34594e2a9a719041b0c66d1d25096e12d83611d021e4ca694e81913a15ec94983e11d01534e12d84a9097a0d8494988d910d623c4a69847b21c6567e8388a2aa9a7120c1f08025004e18f432181110f7e4fa47468057112e00dca69436184b60d8444e857b0b02120c1f080270f7e1f14740935d107e4f14acf868b2af9567e40e94c191be21be518867314690d861b0825b08c2530408884e507c21e4c25e87792b3e21bc3dd95b12b4e568c2d655b182ea47b2ad1c08d010a2d5c01494d5001d567e12d94c102221de425e84e50f26567c1f054cd874a0de2a60c25b273a096c25d84a9097a0d84a60847b26b216b4acd84eb2b4a568c3e088972b5e1a6c47e91ed1ff25332ad7c5db2b5b013c00755a38b5a566c27595a32b4b1bbc9e287c0a983))) (q (q (ReplayFast.packedGroup 6 0x15ec1f0858900ba1184aa79584967312f43b98b38a8db37d468a87cd024221743d487ab04d61b6449053bbac2a29e23a0d3bb11422274320854307061d029ddc8a1113a1cf42a081ad070619029b8c3af1be94c46450889d29d53e0633685bd27762a1a59cc57b00ba11f49d8870f115e017410d878516721624007858108c24dc47c0923326213e0645084cf0c7658641c783951d7a0e5c11b9567294e1b4c3d74b398b12003c3c2847d1142017410d8f810d121a2c31b8b3900713e0625d88a100ba086c35f86bd28da109c0bd8f80ac332284ad1863b2bf309541ca48af897a22baaf3c4811d453e069cf8028915f086c02e88af0af616b4042808d05ee11ec91780291f020e32aeec66d1b7d10362c0840d0c79036619780d90651576e32d8a76ab07196c68850c5a36a00e2457d0c500ba086c457875924a2003c96192332b0556be5508cb7150d566631b8394aa5b04143458640a9d752c40f68038a96352c401c54d791324d64a638038a4e30bdc1de90ad24e1431602e821b115e494486254698f7e57b442850c58e320bdc23e922f1d460e346868ac71f03092400748af85ee143c1f0922f0e320e346868ea3020e2b1c12494f280bb017445788d111da3e043ca959e9f0322bcb12805d11b20f6c871850f1a8a0f6446888ed11d622d423087951f025384acd961928653e063ca889d0b023e047498e85146922be02e877d115d3a3683895f92c0229344fc8d4f14253a1620b8673150627fc8628a86915f01743c788ae9a0700dc7424bf58c7a190c0888e871d1a1a6c00495db1a0522be02e8795115e58945fa94ba99a742c45264bf5897a334c2bd85ad2c46334c23d805d097a15ec2d6808d0052021425488af2b322fd44538e832b5d2fd60078e871f3122be02e878f00ba1e54a858cd308f6017430690070436023401488af069e2d5c47d8bf50862226c13e8328915f0174669860d200e0214046857b248e12ec86088af2a5a588a7c0c77d0f1e57b468787bf26ba1f142c494eb006a579a669ccd300ba1e543c7950a99a70174b12877d0f2a1e3c25f84bd0906009425483e11f02334c44b889d0c7a190caee8d031d19334e2308027004a0f84669834f1a8a51a419583292b3607640cf85810f8a28dca6b9482a8d30e5ca3495c5a952548e4648a40a8d30d3c68795ed0f8a22642c0858923a2587c6b84cd3804e0094669961d03b2067c3e28a4128d2548c6c7952e9f030174b12877d0f2a1e3c25e8483004e00941f084bb04363e0466995c52c3a068c0ec4f818f2a12f41a788fb17ea55f444c889b2b36190c7c080091d1957161f08483004e009466982e72c3a07640cf819d00121f14af895c510961a241598038ac4b1e2402e4f25947a27dc7928a2cac4715ecacd944d1abe588601a94da9a1f57b42e88d0eac3f0d3c61c84272492464c072561d9a8a584c19785892b35586e5548a0714c631bc51056198346350ab0bd5ef14e942d685a8a8cac2b2b0c32d8aa2abdf57bc55c5613865e0ca41aa80909a8b228432181111a89584652b8ab915863dbc535560f9802294ab06c8cb2a56284c6418a428b8f54acae48a12881b171c451425b8b021a1c31e405d84b60174468840d11b1580eb008a2b1e7628544fa83eb1e7d52d66738fb511bd2c3e7a48730881b0e5c46184610c4212f4254847f0ee61e3423e878521c62e3c4839603298a1a7ca9a9601081a2094a8294b4881b5804766960913f2291ca448a1314861794a468c992aea0b0c8e590c9081a44b40b48b0f0cd1582679d95f7998a285202ec25b0f0a0172ab8ca9f149655c452f55698c1e491aa9dc11b0819529eab48abea30f238cab7882f2a0901768c3805d294e096aa6ec7cd10b9529e3b9878d2ace54eca6e95f71772529cacf55f78b0212ec25484bd0d0e1afc2ee817b2b1f4c3c31f54ddaa761e34480958f2b3e54ec3b995a7294f160425484bd0e3251cc44d863f29ba529aac7c6872af954ee3c68a3f08fa1c64afb950b16ae563c05980b100b254eaac7c47d08fe1dcc3c6950b16ae559c38c94c12a1612fc25e960902fa563ab04d50b2ace12ec25e875913e20d1c46f866d2afa1afc0ac842b147a28e451d8a3113b60cc468585b900c602f2afbc77308fe118448095f72b4e55f2b00ca531e762892afcca511e76288aae6c057001d461e12d8785230d563644c8110aa5f295c525865b1489541652783eb14c5461e02e825b08fe461a8c9c153232551f63398a30a327052c3205187806a357c23084bd09761dcc8c9918702224c4652085630b022b24a3e91d3aace468e65b8a34a32712ec01a8d5f08c2044448085811c9257da02ec25b0f0a01728c7d5a9198a54ba02ec25b0ee60172868cf3b14213926345864102861b0a722c0890b592f06014810981124fe202ed1d304b61c64387821b0f1a11f4722810911fe464c724805d0ba313ac8c7405d8436096c387871923a61e34722810911fe11f48c98e49095212f402e866d0d36174444d85db18f60294a82800e8ba31a6c45185d12bf200e4af6863900c22f04014931100f604a41b291a29783091c166c2cd0511017612d878d097e12f4387821b0c7e5834a2c94db1156228c02e8d4517824344a9683649c9322842c493dd2c1600dc275918d1c921efc3e295e70c820b84ac65193806a00ccae688511cd2) (ReplayFast.packedGroup 6 0x2b9c0075641807a1c8ab1fc3bf1b9e085ab1ec6bd084e1afab1dc54f09ba1462b1cc6c309821b02b0ac9cd2c2a075aa22c34d288958de4508394a23f210488f4de1a9863782b1ac4eb107e1efa1bfc3f706fd58ce1da907aac630ed4465562f83aa3a8ab16c8390e5958ae0d882ed03c6066ab14c4e70071589e686839305520962b12cff90051587e0e6800eac3b3b34a7a88e1263a58746389053157158768298abeac330a0c1f3561585060e42b05c34f1a85577e2c38039020a1912a39c8a728e5576e91782f72c2557164539322ab2f13b400755319196231ca9e9513075e54c2a89ca2319062992387cea305ee09dc38754a7a76e0e42a4ec8ef11a151be98e88dea8c31a44a3054638a82213a9cfc68b0071494e17b88a2a30f408451a4fe9abb62a8268cc2f7077a0d3c5804b1996323a245114b199d123df45044b01871a0a7c218437f85aa10d201ec03d08a2161c1bf863c88872954a50844290fb21f435f48afa30e237a39fca17037627f21bfc03d08a2115402e837f06c11c3e917838c8ba311bc01442cd877e0914166437f807a114422a805d0ef2086e33681abaa92237a02ec58702221744af68038807b0dfc01e805d115e06ac1cb821b0c7a18fca8994a71662357c1c1949907960a0c3c780372b8a1c3ca4e421b80ba00f41bf81ab115e3dcc321838128de5264336873f290506ae457837f007a017410d81ab2a26529c17e939e83573dcc088866d0f1e51bc17e8dcf071a093c0d580390a7a15047f4948295ff36fc50448af807a017458088af164a18f431f91651662041414184eb001e1bbcb0548af9602017410d9619115e0f341e580290a1e494a457cb0104360174b0c925315fe086c02e9619007a22bc28786391a8e0f849db84bd0b5a2c6409690d511452c0602e821b1b76546c10d805d1b76577c9294aff8f120dfa39fc78f06ff346401e805d04362bfcb0c837f2b2e58521bfc21b00ba346457f96192b2e346401e85d10e7e0dfc10d805d15fe5864afc437f8f262c0410d805d1a322bfcb0c9463007a12ec1bf5619a46618e4ab1437f86fe565e9298d47913e18e46a3437faafa143c1f093af2afa18e4336837f072a093412987bb00520f04096800f2b2e5442580cd1900ba086c5808dbb85fa36ea580caff1a32017410d9619113e0e341c78e1f0f7a041c580561995fe346402e821b0cda577c67b5615aafa143ca75d57d0c72558c58c8395049a094c014812d001e53aca8855f9a8d2577e31c8b19071d518e3c28d1928c600f438785d115fe1cfc02e821b28d218e41c7956311363a12a31c78528c55616096806086ff0dfcaef557d8c8655b61c187c4a8c71c3c57f8d190e7e00f402e821b097a12ec23e93af0ba251a431c94632ac70bf4afc54638ba23a1444d8395049a094c01483c128c604ac09689010d8e54de007869b29d7054c0304aff9a3200f402e821b0c7a18fc8b284eb049a2bfca49cb1b07192bfe1268105164a2cc41418aff2a6d3466a7587931a321cfca4988af0eb219b42308d6111be42a498e870703765246503882f1411346639f805d29220bf4a49803d043611843ac94a704920e341e58a371482346451d54eb80ba00f410d873f29265244ad382fd08c2529c124838d072e0f2c7ad94a9119251c2a49c78500ba00f4a48873f0f1a524aa53c63d0c7e143c07f8028a9271c3c38c847d2b4e0bf431e863f1abe03fc01b802903f2085aa48c03d00ba544ca37cf7324a74944007473f80ba086c39f8e39236a494c17e8255267700e40828394a6230f2c46c52538e7e1dcc02e86e7007a086c25e951b0cda3a1444d873919ee1f0428783e10c72093401485ad025a0e3a742c00f1d030bfc451473f8ef200f402e821b1d025134083800f0dd60bf4a2680ff08f600a4124838d05061cfc10b4e818ee600f402e88af08c21d6424183e1004e1e0492881110c7a077c0078e8119ff0bf467f4e818d12525cabd4cff8dd652c457dc1f30071085e12481ac807b01742bd858915f60f84aa78afb007a1e543c7877d0b02118410b88d111da559c51a8e8511bd2ce66a789f6842f16042bd803d15f61e3c59c94910b121df400794a9115e120c013879503be12a41f084bb00ba086c10b81052b4e190210bd13b042d2ce62c48afb0af600f43be878f001e212c2418027115e1e540ef802509520f8425d88a100ba086ca969563042e00e41f3824f11f60e5431b957c95f71e2401e4741a9262ad210bc8a1113a0e3c6e7863728de52c201ec5890b0215ec2b1805d115e086c23087591672120c25d83e10952009401384f7097a12fc3a094a711a223641e182171d021e4c9d3886b1ac2077c564800f031233fc08286410cda28dc5178a3914621c1c38195750b3a16ec2de8271007a121c57d4cff8af6162404a81830b0215ec5648cff1f03287450c931d196d33fe2bd85811ac2228444c8563113a33fc98885430c6e0e540d28f810132037c51b8a2f24a628c464c81bb13ad4c466b088a1113a52c40f08a3724a6325c99d421780ba15ec59c83e10b12553c3a08b390f2e0174a53857b09520f8425d8589115e086c0079497109654b4ab193110072375411282170565535eab68a0e8e8315ec59c8483004e12a41f084bb00ba22bc3bc878103be529c46c94972a5a162444e800f29ae1a243a054a79672)) (q (ReplayFast.packedGroup 6 0x32a2b34ca6311be23840a083ed2cd24e9ca4d566d828659ae091817eacd319b431085b52cca19d454f88f12ccf157c2ff86bcaccb26f44b4806b05da3dd248bc70d1016245ab20cb870a52325c4268ca318e2050414c90b32c3b00c47c8898507e9245e417870d081a1d6446f866d122e15ec6c4863f10ea00f42d491430c263bb248bcc9718e20a6441788df170e14a47668d610c4228dc48b89f5142a285c819907507d6328c4b189731f86225417ac2f5000613543d387af0fae433a48bc299028214a4426891713fa24b40188ca31922257403a91bd03d1245e42682990a5203b488981bb2c391c362068759122e100c3868ab915622afc50794e71452237ca2a81e52c822e1a386c40d0eb21c3451d564b91be1cb44709033087a262c235564198e214a40a080ed18613d7647e855f0bfe1a1c35e4c8d906e3d72386c70d191a281c5108aa927c706ec9314c8d9ac220bc46f8c8d0cda28dc65087d327c60e5c3d488a12c81587681987070faa258c4b9843d219e135459f53e3ac962d0a48bc40d0eb21884b0e8d61146e06ac6c78a3b147229049f192b124c623743e98c97170e3564650843d0a0e09bc0c58b430f5214a448b823cac07124c00755ab956a325c55d5147949e20bc5284df9810a450a38ad6651fd5103620687851bf2451c38a8ab7158220943c68a552b562c14b3490708e2b1e3438a840d228e1fe437087230f0a37e4b0196672cd30f4c7f55667960a567ab01c7f911b20e5cb01966585061fe437081cd21c613949ae5661948a57de6628a58a4e357dc5095147a4e21e146fc840d2cc21f2414b83db11aa598c47a95671d2628f43368a39147628d43698cbb146216048a3863cacc7559cb2f5661aace23641e9965e9e7f28f44fb8f3f145949c63c28df90f1a49c2b2fcd91145549c6ab392711455597601a868b1ac5451e26787a69bf310348a38297079a03fc3c287f92ace237ca98866d07d237e431f565b915e3314ab896558ce6296a56cc6650cc632422ebc5810d0e17fc2eb479f8c262b62206d655081a1e1438a87590f1a28ac3cf8a412bc2238446f89f7147a28e41f8901920ea596c46488c710b649bc1d485031e2d596e51c8a3d0dc21f243f1950d0e4607540e6935d001e139401d8029021e249485989112cb31b54396479f94821e7c5154ad98af62b623cfd567290654c451d8a3d147255143698df524de1e7ab2bc26b2165595620687850f1a542ab29c5df09661762693d2151a4e003ab22c57b2c8702342d8519986ea238411b9198ab830e941758374a4e323844fb80ed14213e362bd95688f3f0e9c1d4836b1f1a3c5a38ac71500791c365158a1114761e7c07689f6881b451c20690f10ffa1fec3c2870d01fe49c467ed3b70e2e19b467e87b709da0e4c9a4d265269149c607f89012bc619b48b286410e2e22842c087b10f6e04ac60d9639299533f632188a119f91c5e8b286411142112e3db8392881f209451c440d88961e148a387170e2a1c343c695c105ee103c40b80250a2249442069270881f0ef417b8027004609eca539265081e0fe41fb857b03f2085cb2155c185ee1f24b228817004a144428a840d06c2559c32095c10c7a1604b2991a32169591617b83c504f658ec1c6440d8af616a4451840d115554c6ab388e088971e148a387150e1a1d64a98878d0895569e3368bc4a94f0efca36c27b0719112e42587c92c76529c40b84f70a22112cad3863c8897290431088a10b02559c46f9653119228c41cb81210d020e3411b844b144a51b4511444b876a28ec3d587a908962482a53c027077e0a0413d9265071a529c45082fd020a5912b23c8ff087154c63c291470e2a1c343c687c90eb2559cb238817004a144428a925123b6237c336863d0c821604ae088df082e528c42d953128ee1a8450e55c192021af430c95c0ac8f0a0413d8287109658ecab38391071a041417e9646aca7231c520565189e249428a3c03d228e5944370872325862344b29950d2caa3fac1e6802909ca4944aa7565585063faab29c6e10f0e21ac4e687c0aca3594c10d9650aca71e348a3803d0e464b0c3c2956710962734b2981cb033a2344a4b88d911ea0f3417380290ab2146426e8c8d2849594e39192c303ae0a0c46c55f987f2550e1fb8038a84b0bf41ca82b32849499617f9264aa1b161cb2954eba45e0e3a8a3d50d0dc21e148a3918d29d6530caa154eba31a51a427686390c6a1394ab194eb2bf1451ea8686e10f0a451c2c385892a9e13ac31d921504aa558c3e094c310a1451e01e87852a1a451c3708b252caa072c8b25655807a003cb29c4ed08be1efc29f9468ac9348cc12a81ad09d61f041578850aa1b1e14b24950caca32c948fc550d8f0a569ca86803d0e46073490a81cd164a075431f863d01fe00a4270800eac9f124c22f550d8f1a5432b26c5870c7e18f407f84e10051592e267863caa1b1e14a869649a3f2569c592550d8f0a569ca865641846e0e32a86c7852c7600f4a8681050e462734b0a82fd072958eeab38c8caa1b590401e87852c92075c17e8009139a0e341ca81272c3200a48ed839703ae06744e6884b2c7600e41598425084654328edc57b0b62476c2d4550d94825434b1c8a34ac7700f4b1d5649939a559c425827d0506072cb23cc8d071a228417f964583ee0accb21c03915cf) (ReplayFast.packedGroup 6 0xf40d988550eb25a2c77d89fd140617bc50186cb11be2fdc41c96650cb219748c5901b20e209844fc8029079a236277dd68b0fe600f43ac8efaa8f314743964efb945e06cca3c88df10723bea0d9c7f303653bee5fb86cb0fe62154b3a85ef2cca196432e918b203627040dc8273204a165cb3488f31df559a676683171429599635386a5026a24b44d2854d08d2141438154798d961fcc461879910aa59940d9918b142151ae79c93d728d5462e87188d8817b103451b89f7017a28ba842d14d2082421c5fb8f1711c509b61d48f16817b1b2c67982f5017a1fd40d9c4e50ab6146205ec759017606cc05e826d0d96237c41c883711c659f417a8a4111c60fa48a69041231659ec50e891914963c5c495c665210909b636588df107220dc471967d14d6297c8a6918b2cf502f60d980bb081a0bd442a87591eba02f453e8a71236245345fb88e307de2b8449689a52cfd02f6201890310aa237c05e881d004e1fd4272855b28f2222414f87c2836702ec17a855f2cd206cc199834304da1a2c3448a2d11fa157c46f88e3103a0fa4b3c817b214610da136c55f2cd2237c40e892b145906ce17a840d0abe59a405d875904da1a1c3458689036659cc51756799c36589248ccb5705ee2464577567790820b541fb9329086959ce7ae86cb11be2fdc471881d07d259f452d803911fa0b549948435151a462c5ab8a188367215451780bd88061b2c3cc88e3017a41040d9426d881a0bd42af9669017609b4b398a5918a224aab39c7591eba1b2c2af966911be2fdc471881d125629acb39967d14b559ce47183e917ee1d642af96690b6a462c74b8a152cdf48bc17b8f39871e24661c680ff118909b651784030eb21b2c2af96690f3221541369041036659e2136c7590abe59a442a80bd88063d74365879917ee238c05e81b38402599451440bda29a465a05dc2f518ba02ec51c89f7017a0d0c79c40bd945e1d647ae86cb2d161fcc42a966f0036007c4e081b904da409410784672ce659d433a86770bde06cc496856b1232004c033859b0d46225402380bcace7270436588c30f32599493396772ce62872b37d68b2cdd59d64058a5eace70fac9618a4a817702ec51c4fc59f8a23841478299041159a63fa803d2cd102ee4fb80bb18ba290451790412cdf1d64b378a34981f1bb4607566f9eba1b2c33986750cee59ccb4289309ff319d433b8ae116163c6633083b3119502ee62e86cb05ea33cc78c8303017629027aec1e510724a72100c3e92ae60bdc917838d1b760e3c12681d9158e0cba09fc50b0e0502ee2af9669145e45343ac92b120821a7c33686212d1e23845f2881d2cea5a3409a892b01760d0c51640bb8cda24ac09f80bb0402296a495c55f11fa24ac3fb8ff8925700a40bd9638918b093401442019eba28b205dd0410eb21b2c943840b08122c2c648839f132a59bc7ab88951256010401d800309161cc40ff82010e0a02ec3e488c50b361784b488a4713c62c0c014817910f95a462c08a2b22ca2c0e1268f991606003ab34c7f52d114a461d99291119545363f3914d271d3c663ac86cb0f322154b488a2914fa535c19e8f192cca444c8e28707106e29ac28484671eba59a43418a8cad231d6451786210d3e4104b478be50d9649649589675231628647ae8ecd2d21462e3659259208206ec9428707161632444928467132a59bc7ab918b12215a467ae8a2d20a62842b47c6cb24b24ac446e81410e5a14a4b46d67513795a2e4789292ad13139428c56878a12231a942c3b725095a164cb966ea4c3197c93056838af65a0630585a899e71d642308cf3007959fe585854d0cc2058c35452c584ee4b12b3ecbf10bca4e542b2813d008e16ec01890e5130a0bc41fa567b8bde32ac32d8d83207e4e5c4655197a50e465a17ac2f5147559e693389c0acef0d0c33b867511ba0fb483a9673126227040dc826d04e624744e8c20f13a2004ab3ac6830bca2b8458596718cca59c2b39c67700d559c689488caacdf00140f1848b0e61496623487e70e050bd617a8a388e1b149489f42f58e1a10343ac8c5d05ea27da7bbc82f28aa2e1c638852907da0504018893112ba265c0f48ddd032a225217acd6105e93ce64058a2c990f04847f942f5905e0c0c310945511be2e1c63881410a52078c0f2882f206624c46438963132e33146ee82f51129321e0a0852903ca00c44988985132e0fd46ee8c8711290bd617a801f047a3dda6eec5290b6e111e223848a990f0bcc1b88f49088a2cfa17ac97312c60bd262ec40d146d245e47e87ed82fa3172386c40d1ac221543ac870d1186245c5558ab31446282488981bb067a1f2401e870724b2142453b84672cca299447987ed1e72377452847ed867a1fb44e189c7125201d48288c87062559960dd833d0e0e119c8898509238a3c6441b966907de5992b34c33d125a270c3f6801b27260bbc0d95665a4ce1fb44e189c7125a24a409a83ad08113c660dd833d0e0e119c8e290750e5a1cbc46f88e10a5205048198f491f86462a48bc40d0e1a35843ac8917140e2884554911303760cf43e487d70faa00f492c8a7510162884503833d155206ecb0d8f19149d49668a188d900c6496278cca632cd220ccb3288e307de3c6403a83ad062d599641988350c422374b378f192cca1794895566f826a19dc2048a9f072e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ad454f949b150a27ac89388df244a47244168b689a4f0f4c46c87c906961604b5c81af038a5ac4aff86c918b6226c69380bb08c21c2ab5cc3d306520cc417c95fead630f4c46c965b8f925ad2affc3d311b21ffc57888011c560204acb959a9c5703fc7158d689f1b0d2c1e9801711b22bc40438177025e039c6e9860728b1087eb4e80131f1a087c48392052ace481446a83c92b2222bcb2d95ff2ae1087eb4e840d043e182c8039683011a5ac46b08cf2843f5a7420680130f2e1d6410f95672d720f24b2f56b9aace358446c87c91b1a1c140d7965f05ee521c00481072199087e206875900261e5cb4e96b1004a462c3e496b9043e06bc0e28b592a0a4854471866d24da5aee76a863e843f3a5c336926d286e49b4012918b07b60ca4197821f0102049400786410dde1edc0d656b9804a462c1ed802305ee03fca358d690e2e0aa4a7156b789ba138425156b5835e1c12b58caf1007a5ac446c56b38c320d4404381791c655ac690290e3119e5aae2ac96889f1b5a7420680130f2e3e34b4e8013120e4814ab38581177236227bbd567156a299c55d8f7711bd3e362c086870c7e5aac7c696830952175e85585d6ad571604343863f04b60f84b5585810bfe1a1c6d6863f04b602ec27290e3231620045788ac701fa4e2419756af9eee36fab56c1cf00515aaeab388e12cbe0fa491c92c301fe2cf2b54d4a318015a9e53985f313d150760f6941cad4b0084334c9b50cd15a8e47088950532065492056a1802628f2b4fc25503595a76009840d2b7d5a6e6008ac2ad332ab45308f6f14995a5e094812b065536b644d8dad286d5a564ee89df1ede27bab49c5590d795a4654490b115195a3e0218078ad1b15ac03b568b91e6236c21c817717dd5a163099246a8773d5ca1d8908acff1fd479e567d83b2068c0cf8ebc90eb235443a88d8842f0bf410b567b85fa0e4a7c7c1551f1d59e6154838ea6530b544209328aceb0a149154cd18c7a33443205673848a0e32b34c565145d3db67b68894accb0024048564b8696073c11540138f26004a672cce51d0159164b090ceaa83433c64e54f781d253daa78c3990672101aa74c11b256d32be6578a12a9ab4edc79c54b98612167267ec7f719f952de1e281cf05ee0ca299fd0bb19214b96377963500722104ad2528f91fa2e7a8cbc35702fa10e2842c6ed09da274a80dd54114893cf627292329df70fa41ca4ebd9ad213943e24d6985ee4cfc0144cfd878a0b6412681cf051133264cb848a9793041c17f8b2517920e5434982530071317637782fd1d791aa609a86a8935348cc6dd84e5276d21de829879f87da465a100c021161626a410042f5906e1224396420195c215346644013947e004c62e41b38496535205dc6ed09da593a009c2f50176323400987f3252600f446c918b228623c409680290796567a009c2f50176323442a81b300261f243fb887510ee386c3cf891920e2080455c8a21149e2bac67e8a628403103448c90710f921d643658d6919fa33cc1004d699426444c4fc4cfd81fe33f248cc57b2c8a0234a74479f8c161b1c0949006802728e43ac840d10aa0bd405d8c8d036600f46b482010026283c501879f20e227e446f88e3103a0fa4842479f8f3e275c2fa8d83229a4ac45fb901b04c2591401440138eb2103442a82f5017632340d9803d1ad224648388855191a080420188df11c620741f48f3d210a53c450994b7067a3d748a690411df6383405a892900262492842cc8d276e3ce46dd889f05fe565c3df4f3d943a292c0dd833d276e3ce41748b29228524663ac803d04021e7c3ac8f5d1482238c1f48919146a3bee820914d17ee42144ee85f51b06406a100c201141e280c4fd8efb13ae1e7c76688df13ea20dc41c9053229a0fbc8d88e0d12d108061008ecd11be20dc41c928f14be285453581bb1c1a453c85d901b125224942fa801392de24740098f3ca51f238c1f78ae1125a2694520914d20822c2cb3f83b3143a232c0dd811f062d08063cf8bf711c60fa4100966f229a41049478a5f25ca290a947cce71496277477dcd070bea237c330865f106e20e48d8901a9ad300f4b4141b385ea02ec64681b3147132363fa84e51607156c2d5c47b0a3106ce17a80bb0cda06cc3fb8b9d158e1b2c6799142836700f417a80bb0cda06cc2d58a030ce627fc2fc89858af616a22d5c03d0d960bd405d866d03661d643108f5d0b56100c5818c8d11ba41d43968a41208245342948141006224c44c2899707ea37749728895137a0bcc8724c8d91c235a483894b71426292c8208e0d0cee32326b4c8e1103a35a2581c66d276e2c0c40e88e107d23ce41c48b1a8b571d647ae803d05ea02ec33681b310aa16ac5358a5f2082453433a867715c224b458589a51c1a19842a68a1511961e7c08c89df0bea1ab22d5c03d05ea02ec33681b30b563bec1f58a2a9df70d0c470881d1ad241c4a5b9053142535a63368b9d24da37e48a18d69297116ae3ac8f5d0d960bd405d866d036616342d583e911ba050439685291262265c6ee889505d23ce49178a4120824534b258ff9204a06ec50e45ab85ea02ec33688e1103a16aa581c66d0b574a3c58193e0836715ec3058b9d240621f4afd926d10ea21ac47e8123028600f40bf95a5017b16ac03fc07f001d02ee51c80bb081a0bd405e8a370fe6) (ReplayFast.packedGroup 6 0x288c8ed8a171bf6328c91b885d1356520c6389127227e2f444b990328baf01ac10f969d081a004c3cb81fd0eb2188401e85d71ac2559c48c8ab514422acc3e58b1f10b62bdc46f83d50a02147c0da8563246e225489f843f05de267a48cd56719362cec75f891922863bb4ad38b9c92332464ab38bc50f9648dc42d84cf0a8a1464a554bc59812559c4f68aa114ee0cfc1498073237a559c5e29531224e1a8433b82992be63f7a48cc9071e02246275fd567193241848c04c9baace5a0c59d88d9072e246447a88d0923332644d58c0912320cfc8c18fb11936307c2338bc5237e54c264cd5671eee29e42018ebe9677289451187cb0e0a06bc1ea889d1142161c2c48b4b1812003c11b8b3a852726ac6048c9913ce27b42f787cb163e2d2c6df8c711f824acc233829322bd3afe4f78abb067e590446f4c9b94b25abc53b4c99867e01cc67491bd1f862f144ca8ddc97eb17d42f98a709233277cb5789ec8baf00f4035821f2d3a10340098919144227ac19f85d7150a17b464c8c9b004a009c2728bf4993752ac75f4c99ad565a0c53a8c990aca4ec452782eb1dee1bf467645d780265a740358919043e28844f5833f156a00f48308a7500e646f42eb8a9f1936525c5274c9b867e0bac70388d71936449c89a8ced04de3e5275fca9f14c6241c32488db275e293a2ebcebf0bad246601e969d081a004cb2d8919004a009c27296ab17eb5a242a79469112e2274a4b8bf492331d6420680130f2e07f4b4e821f00d600f4b2d94ab12325aacafe4919abfa1b2cb4188d9072e4ebcb4a8919104a302493895f71486291ca4491cb05ea5a8aafbc2eb2bed246648c8a24acb700f4035969d00261604b2d94ab09ca5a246878643095e130444b90ab0bb50e8e51289ef154629e4529833f0be601cc17588951eda0c442b4856b036a06f41d1891115f2249432c85a09d7f23d475f565b80265a7403585d72bfb241c46845d7807a160405d96ab0d0e17fcafe863f2cd61afc25785d6abef44d4afb52f1a616158429a87bea4fb3efc00751db943a17d44ec4fbf849a49926d1c2a7034a07ea66dc1530d3532b66008ac096cb336c4d5406b80d628e21ead2371986133c656406b87aa5a8420680130f2e01ac1ab80170eb230240f08b650f9628ea1ead6a1081a004c3cb969d00d60d5c00b875907aa130425e8c0903c22d943e488d92d122e3a5b2c8251b462d621eac40d00261e5cb4e806b16ca3efc1e18b8f07aa0f5c77784e5007a1464257854f28d2225c44e8bf50c864c3c2ed4fbfad4210340098797002e3efc3e4955ca303105c46f50a18b0202ec693c0a5001d2d961ab801711ea05f430c963921421a2c924406b947e28e40098b65120e49f41cb8759081a1e5c0fe821f1a4e35847bb9567002e5a74b2d87c9050e36341ee80291666145c92892f116b2476c0da81bd00d6297c532955d0c0e5af2035c75906725574a2a885b0c0e46044d596af150e14745508a77239601aab2dc01316ca5ad2978ca230f965ac2960c6130b512d963ac8013081a1e5c0fe8d271ac23ddcab386210d3e2d9455987cb25812d9620680130c3249f43ac879703fa349c6b08f772ace005cb4e965b0f9629945b28cc50ab24ebc528527d80265a7493e92f0ad7b32ec52d56b1943a288caae86071976286293ec759002610343cb81fd1a4e35847bb95670c421a7c7df87c924fa2acc960cb1f10b6237c280851f0a961e9c4d2899b227d49f63e4840d00261d643cb81fd1a4e3584b2d8f769a4f349c51f4fbf91b25a72693c21f2d3a18847df83971a4e49f45788b1d025a5ac42bd92c0a4fb004c93e96b5920e2344b4e527d9a4e3efc1cb821f2d3a188430c96b50f922bc458e95ff2cb649f2b5acd271f7e0e5c10f969d0c4200f4b5593af2d065ac68cc927d94c6288453a9505149e0ce4175831100ea3314471846397ca118a8ccc8252cbd349e7df821f2d3a004c3ac8ab5144a1b2c6799199120e23445788b1d025a450c69351998c3224644678af1163a05e452986c11f8f19b4a5a491994ce0e5cb5593af14a624641f582eb296a0ddc44e866d1f8d3efeb4e80131f7e4bc2693ca67144a349c1cc8a529f7f087cb4e8013233224ec0bc88d90f9249f4b2d8a6314425414527833907320bac18880631f7e04bab2dc40d002618643cb80172ab957fe0449006aabb20943ac885b0a8a2d9293ec02301fe579438b4b658eb21b2c4128cf316c9466646187590c422ad45338a250d960ce449d810f11b21f24382938f037a466452983eb07320bac66294b517ca0ddc231866d01d22e7453c519982f2008c087869f0c4203fc38b812f0d0e018c0448a8914f2179423496a519953e3653183391441349e55a8a67144a29e452986cb06720fac1758f6d112a06d47e1927d29e124661f5839905d6466210fd69d081a004c3cb8759043e0f4c1a5912312323584ab38d2711b21f246c68f8d2cb630a41948d45099e1e9caae8e929f1b0d2c7c68c2906520cc417d8d4505f20244a7990609f1b1f246b087592d69349e6b083d322460d2c00b88d91b1a596c856832906620bec6a282f90116003c98583e10a22115c40a84c505ae592c06a81fb055a10ba48cd69d043e0f4c891840d00261e5c1a587591f1a23643e48af11232349c56495ff035e0ca445096b8abff1c145ac888f0d9e)) (q (ReplayFast.packedGroup 6 0x18fc6308da91abe10e438e812710255b0630d96c0ad8f186c1aa88c0ad875b0cb62ca2b145a28e47b78a3cad873bfcb5556c186ba2302669ccd313b55aa61cc82eb121d5a8eaf691d10f895a861ae88baaae355c45504f079b1e532261ad6a1186a3c1c52f8cd314393c1e32d8f06986b279c4ef8c3513c55a86b548a70ad3b0d5482e5699825e051c0c255b986ba41725b6cb6d14813bfe30b8ffc99f323ec30d8efe96db2db4adc88fb19f21ee430b88c1069e0d64a8555b9ab722aa467c9698ab7328e467c95b8a97724643ee8a3c99f32db467c8ffd91ee3ff267cc61716d9334e1f5969c96db2db467c8a39148252eca4a8cd32d4228baa4ad495154d52ee1a78359297533e651c8b6d19f252acadd8b6d946a29045b68a2f14565a8632d8bcb14595a7619b905299f31ee45c54b6d8f7223e4b5a8b6d06b20d6c51a8cf92d3a290432d96a096db5ad4b518b6d153a29c45258a9f143a2a0436596bf8aca3bda5b6cb6d2d471ee447c88a711752db63dc88f911825ad45b688990c7e18f4b5190b50c3a36a4b5f8a40ad4723e446096a30c3a0b746d48c61087210dc093814d07ca2ffc141822c96db1ee45b656bf8cb65a7416e8be1086d5ad647c87b916de0d3c44c88c10c7e18f4b6096bf2d695b06b5e85d72d7f2d5c27285110ab61374441888d054a214ab5ec051024a0242b5ac5d701aa536c0a68432ad630d7445f56af85d2224c595832a9e0f5abc7838a18a9fb29acab994fcad5f58345468c8b13e55aae51a8a2b1b1e2f7c51856a994da30d452c56a391821874b508a71143a2a0486c89e6ad435a748389489142624cc4ee569da0e22912b4acdd901b9594e50f87cb144558e650f89f51b2628528edc1270256358c320852f0d851ee600987890026476c3dc965311da2354468828718ca0f74095963898cb23546328b8f166614547248cd0aca7004c3ca87b92b3d563e8388a4e8f73004c3ca87b91471390647688d511a2438c28885151c92303a3dcc01323b65a0c3dc8a3d2d125a5472088a70b02594c302863d0baa115c29b84f1004a563ab4ac8ed0c2e2354b4990e2ad1323bc60c566b850a4dd4b3583288f73004c8ed96830f7248149aa88ed2d1239065158a351ede296c7da8d8f1c815a26529841729695a0e475928cacd7014c048565b8f2a3ceab20cf1711c1476e8ed8a38abfb0cec4ed55f7a1a2284aae5c2ad03f5569e4128ac2ab372094556555d806a572aa95ca57154e27cc5358a292ae6394234bc6e50d2d51ce2bd860d0b514ba6b4b8432a3b7004c3c491daa0d70be497447b98b02004c45386050baa124c24b8dad2ca651cc74188a30c7a41ac0fb95ad0f721ef4b0583fb05660b9ca92c27d04fe0cba8edd1db148152aeb548ac293772a2453c89bb1545476e8ed95ba99a7334c529536f955a2aac54e8cbb150549c65568a9d18462a0a8edc78f002546fe0ce800e840f081c4ff5181905e29da8afc5e514f143d629d84f0a0d7594c83580a9007141ae05d800e9fbf28d45178a111266276a09fc507027d3dde87887b101f21902796c1790d7d3c0602b863e9d1f1b4c7474ebf89d6274a1f1cb1704f20f8a75dc14702a203926fdc63f0d7e4c3c0bc90aa85270a4c1624d51869607141984cf38696549264dcab51552585c6884c9985ae10ba607c02519a12f8e3709634978b386cb1a4b3b867a397258eca7d0bca2a324cfcfe9157d25f6a93952f1b3e3fa43e9927314b24dbc52f495782f61b0a48fc357086d2466a9588c880bb1bb4276805c8f2f22740838d5124c9175e44d832a881b161c60743d594b62f2c523428d90524a74146885c877720a442b906b15c10e8e2bd88d511a20f2487185170a22566c8a14013881a004c51b4293934225ba10fc8931ee901ae365806a80df2c7446a406b96b22be43814013947e28e43ac840d00261e5c10f806b0bae1f240fe86210746559c4be8957133e0a4c2c6857b077624641ea801d13da4e3c4d5833f02c201bc2fa843d018611ac00a891f13210a4eab386cb03fa0eec48c885b052619743508f2c933f1d64ab3897d0d96326475f857b289a12f477685ac92af1d64009840d2d3a087c03587970bae0e8cab3897d0f9207f434f899f1233246400e8b5910ba216c4d58c09036a0a3428e854b134a255c0f4499f8d963ddc64c88f50c16401cb418e432c4525f63658b3a8cd33bb4a2643a38eb2103400987972d3a087c2eb87c903fa2bc4087899f07460eee412891916b2217442d8c09037a0a3475d867711bd0e8e3348013081a1e5c0fe969d043e01ac2eb87c915e2043c4cf86cb0eb227bc55185f50e0a06d4679938f074615ec8a190611dda04b420b8a89173a43d43218fcb05ea1a6c3db911114a63bdca64857117c50e8e3e489ef0e0a06f419f8af1021e230c53c83a308d22be41b48b1d12523ec446a897d120e100c1dd4669802610343cb81fd2d3a087c03585d70f922bc4087899f0eb21a7c3348919904a2d649c7885b135606f428089188cd31a7c36588c30eb218844f78cf316b24e3cb4181bd14f217cc2348af9004219a47e0499f8d961d645128fe5133e2874382885d1efe302413492b32b0d267e3ac869f133e285c3059683097e55724cfc6cb0e0a4e3c42e885b135611a413489198a3a3fea149d56703fa246464c8293145d2466ab38a25143a) (ReplayFast.packedGroup 6 0xa2b66ca2f11f25a241a78b6d02aa0524219839714825afe87c8a349bf72db43368a131bf6300451256afa23a2db2a7ed5e516d92e4e1a98b92a8eb225466f96aea06f2db4656c66d1d29312e9399475118d110eb71866d184629ec55b8a5508861a2c344803900265ba462586cb0da62abc55e8cad1e9b23f416a87f110822212625d6bf1515110e6118a5514f62adc7a6844318475b8c3368c230d161a246259037149e00e436586d3149a2944a7e960eacb723b479450378d1240dc47d86171f8e3ceca5ac3590f2a230281bc66d2b2619b4344868b296a1b4c81b95110fe2339c5325511986a00e2a7ec7f11869312eb7896e318461a24345866d189600e4a7e8fc72c1d53f618194fd11da234446a828707ba04ac47690132c1d53f6b078a4314ae30d43e48aeaa2b30d7c46050138c2e404a625d6e318461a243368c4b29fa596c47d91591e7553f66258fc7ade61e3c7bcc6170abe46e400c924298973de4b5f96e4986b23dc3c7855f1895308eb71866d184630d45278fc72dea564a7e3cc35149e5b5455c4c358cda0c0c36586d3186a3f1c5268a5111be209452987832d993f1e61a8fc70cda544461a96d11f8f0c0c6fdc78f20e237be47c835905ba38f434d81551bdd30d65158fc7186a40d46fd8d60986b0c0c83896ef060630d4a7e56f598ce4d546b04c2398465bc653a8a852d7e293a611d6e30cda5ba4b788c232a2330045444c23ade2308cb7a96f10cda5be49aa8a3d2a22237ab7cd4ab1fda5bde6008aa2adeb5bc43368c0114f15bc6b788a2aade70d6c30e915cade3202c5178a351fda2902b77c61d002e1e54761869b02a605246e456ed866e276ab75c6e10fe2530ab74d11d2dc553f6a7e8aa6a06b23ac81a56a191d61e44b50406b9f8201aab73c5150ac15b966738a5aadc72db451f56e185ae074478356df80ea19742cd4f4d9e9a528460056db80ea166ab6cc7e1037a2d627a6caa51fda3d345624923906a248a910d0832441476600b91d8ad931a7c022537387a24dca9e7c78d279d4f962b393e4aa232154a88564b91e24a324d8c8f51361246e19b891aa44b17a49124e2b9c5600a28ecc61323b157c6a9695f0851b1d6c1464b0187ee2c02b13c2f72c4d58fe17e963ea9b3052ca6c53ab84aa4eaa588c7b716214c6647c9318a6e7008c9b9562b8eba4ac2666c5e31999433617b90cc832f0c0c0cb41e78dae079a994c6b926513dde3458f769a330fdc68c4ae7a42a2b9a7aec75f1eb91c3e013870ea9a30554a6854f9914e53e2a58c2fd296120c63698830a33717c48cd5361801a4d8298bc647262d42be17590ae9b5b22846d656058c1e57faab8c2d72c95544639395668177161c05d550f8dae58aaa66c57f2a1d531e17594cca8635444592512585f24492574c8a915d14d0636f9340a7ef16d4a18534b8af6190a828c8a926953aa619e90508e1b1bbc75444fb89f61c32991c89d298d475e17c93f689d300dc274513f89f644fa824c6df209117361c09604815b17340564fb788a2475a783c35725fd394603a865d226120a63fc8fb683cf20a40f3872e97630fb45d84be38fe22f8a630c03f2bd12db63dc8b6d18c23c1c9918e512ae24a4c2c088a70c0a22fc31e921f26160f8426655718f722db46308f07264639442c088a7264618142ec88bf0c7a4c2cab883e11f3a033cb41d0ab0c7d55c645386e10ff2416c6d5805903420c02991c8ed1b1222648814e5196da3c1c9aa8c611ca14a4e37087f90e2a1c7a8edc51110293c1e7838b6d11de3184b31515b997629da720ca5f14ca296c3398dbf14c5319672088d511a20a1c6328d7723b60f72783cc6116da3c1c63396629e0f2db43dc8d89113222ec46888d5050e161c2c08c611b1a205459985170a2a334401a84a31e0e35dc1aa835324393c1e1ad8359243939467838a2a98c32db46308dfb91d64a4a630cb6d10165a0c4758c6111aa23446bb8bef0256049c36185571ac531865b6968311d631845158c3320e131865b688eb0f7240d447588d11b1223545f788091132161c09388bb090619046b18c610a6e14bc99984c69757284451a8e5113b52db63dc8b6d22b6229c2c08bab0c022edc45c88f71bf6598c3708dad114537ee8ad8581114e2eac30085d916da1ee445c88f7176e4c8cb3186e11146016418081a10e4212946fd4babad922eac1a783592b3d2eae5d5890514821ee45b6915b114e5b245d588b72ae249b4b6c5571945e28acb6d95712dbb196c5e556db9b1e53d25d5d15b114e1ee45d556d98b02176437087f111461c7c02c81a1001d5b268ad8e5716d95b0e91681d3046a08c416881faad6b196cb06515b8f725b0cb64834f22b65ad2b6bc5110e395ad651896b52da132c62b88cb0a45b073491656b5ad865ad4b644c239496308c52956d5ac2e344ab69c9e72b2a27b2b64d6c316da5b24b698a2b0f7223ec868915986b24562b69c7b92daa5b4c51856d599f21b843f88be30e3a185c2af90db2d965012b69ca39145e21fc2b28b6714755b26b648a30abc3578454f56c9ad925b4651a95e1abc232da998c61d26615b3e5389181196d5b26b618b6d0f725b34b648a38ad9b1b843f8871d2b3e5b2e47c91b905ba12e444656c9ad92292c523959514a15b263dc8b6d2d865b2430e92c8ad9341c447c8bbf05ba0d6444b88990c7a))) (q (q (ReplayFast.packedGroup 6 0x110c4d48e55077a07340ea83890f064b6447c88971a320e1cb13970d020e201438e8477001d0e1e0ea81cd17c65ac43f88387001e5afc01c4dd1a42a190a4d4ca1b071222b4221927f0f061b845f196b10fe2447c38f8dd1139a5c2c23993b724ca00e400783f9135137463c196ca8713474c6e88a39115a110c50d8f3d276e532c79c82ff114236ec37083892af93cf679e945c8713286c456844329920fa41c489a92956558a1c4ca1b0dc24f5ca6483e9115a110ca2e93b71e720bfc65587c90712003aabed6f7001e19b427683890c8a52ae07f90f0a8bb4854b7753dd86b6417279ec7fb1e794f5e50d8c6729550e2627683891d0e1efa863c1d3218d286e50d8a30870f11dc1c3966e9437286c93fca3923cf28d4aca8a3aa31b5b3c53a49bb93762b0a6a3d495178b559c65b4a1b915a110c50d918d178a0bdc377825527ae517441f8039020a0e4cb3f922e978b286c456844305ee2f1444b927f0f2e340c456844314360bdc5e2889724fe50c43cb81551a8e49423cbc107113a1e5cb8a8644978b286c8c691e7115a110c17b93d72afa2f140058589020e50c493e967d2e224f74a688d0cae2348c42729250aafb22b42218a1b231a4f5c17b835319fa2f142c494312d7e431c91887f509ca55f2b5fc1070b120bdcb3e96bf064e387cb8856bf820e16240308e9b164959f603e80a300c12f164568443143646349eb82f724fe003c44c8bc4a7af2104129945c978b13b450d918d115a110c088803907fe2f14012966ea4ff49fc007518da3ce22b42218a1b05ee463444b889d0dda1bbc7158905001e041c5c993db24fa4f5c9ee87971a1a340c70f83fea7bb041c17b922f064613940308e9b0c894f5e44e923109ca5794322527da58a076414192649c570f2493e92c30ffe38aa8c6d1e7115a110c50d82f7231a002412a93d7120a4f740d6967d03f20ab41578c1aacfb22b422182f7218e0d4c1e283c71ae22c5c743861d2d7e45929eec8ad0886286c8f3918d27ae525412a81c5039259f46b4851119722d329ebc25500120bdc1e49239224a0e4c07f8af12c26554cb3e518d915a110c50d82f727ae5c5c8c68329065e0d54b5e83931a1a093412983ff27ba53428c6d22f078a13949ee800f0b12041c59a8645231a51a2b8bc8ad08860bdcb8b81d9258a0a14141955307195c5e456844305ee073c9ee800f0b12041c59a9711231a1a6ca348e1f2e2b13949174b35966a206ab88c58922c94f76276858727ba206c28b926d02223a7434d53dd8b0e13b468753d785ee0f2490293d7065222cc451927f27b94f5e17b971103b20a14aa993d6ae23073c96187ff242a38aab83c0252e0d5c2638f87210a2e576cb83c023102d5c0e37082f7039a5a7a8f3c8ad0886286c17b91e72e061e0cb8497072e22227437186e523f2041cb8990d3100e07541e294d12ac250c2b89c2f7164a041c74d962706460182b88d70f2e2200340e68b51004a0f1c07f8d691a1a093c1ff803509e252fab88d70f2e165c32b87c02303aa2d42b86d22f005203fcb135707ae12286c8f397030f0622b4221922d2e1a5c2c371970708fa156c0e9921d1d32546ab86c2f7245e48c419581d52d7a589ab85c8051b315c26b8188ad0886286cb7e88050f06366444b969cae0f48c4b82c80508fa35aab81d1e72e05456e538915b14f15c0e51a97018ce63a4aa8cd5451955479e456844314360bdc37091e70f065ac43f8911f0e3e073423e966f245e0e1c1ff8e1f2a35479e50d88ad08860bdc8f3951911325bbca65966eadfb0d54ac256ef8dc21fec2728d0eac931e2c1a9937eab0b0bdc9179231065607540438028aa33485469851e78dc20bdc0e682552c921ff43fd8d689fa71fe49614fb38e4600f438f4a1b9462479c50d8a2114c622b42218fb32a325bbc55c4fb3996e2a7a50dd1e7115a110c8d18fb3103a209450d882f1fa62a8c55087f117c61c7c88f87bf0f8200e413b81052daa517c2c482ff2dc6387c0a995849f6722b422191e72346546451796fd14d61bcc4178fb314ca1b8462056fd945e5bf4b7fd16f14215bf6456844323ce468c5209519a06a559c3fc86e10f12546438e56fba1a60962b2cc4872cb15ac63c18c88a4e303fc1ca51e7adf649c48f38a5b2df6297c7da8cb6abc319740b0c1610d4d479e51896fb2bc228d451796b10ce620948f38bb0ad635bec51e532d9442287c9968a28abbf187483bc7952d61333627695de9763178c2b2875b0b7612246668bb1239624b483b8c90a4e349c455456fb915a110cb7896f991d6481ab7ac2ff1c3e434c9838060ade3284452096e5145d5bbeb0b8c82adcb5b9451a56e991c6237c1f4881d18b95b968b78a2ca4ff1bb493f4c378f1e30dab71c1050c7d5b562768255001d5a4630b87891181583eb6a8a392d1256f2afbd69115053f1e81b88fb1f8e185ca5a95f69f8f40dc5b686891f8d40de5b69037149e284cb6a866d2c1d5b565b686890f1e5b4647b86170abe230490f9242ad9b185c4ea56bf913230e2adbd5b714c1110e2218a3e9883196c62092ec9c7b074c9168dfb846a08c415081fa99131b84644444388865abc51c8dfb146238f4b6852e989721c7271ed68914821e3c51796cd16da340c200869b0a8214cc29e88f9069e2dbc6f78e3d1106226c16d96f3243a5afc28b839725d2) (ReplayFast.packedGroup 6 0x2c949384ae7812e0e0c03496690f122b9c0fc90d500721a24592940295cf4c24034409787061e245738033016252ac2c482ff020e018404b945ea95747e401980372956003c0f681c7296152ae23994252bca5932573c069070659a43c4930921aa00e43448b2523f22b9ca5581c72e0e524c3908dcf08fa085c01454ab9ada2b9aa49d70723a52b9e5c18ae6a1ab59a43c486170d16041459280af02ae05bc86a88b90d765974a96847d2d6e130a984d1d500721a24a4951d58d164df21c1c0692cd21e2430b91d5261252ac01b94b324e2002c17f810728be434c1ca83e7004a13c41c15271a3f25c7c17e824f071a0e5493880ff23a61c7aa59c0370dc2094ca5982af2e3a5c7c60ec2ff18395c76b8e8dbaae3f2e0c7a354b384a61b8460d82ff29655c7617e9271296152ce12986e118ba1f1ca798f46a957185c3c49669261207e4a5580391e3e1a2444c8b25280657ec01c54ab83f21e2430b88ed261200e43448b252806524e27594aaa80747e4a5994932e3a11cc23e871b2806003ab8ec7211e8e2734b8e54938e3a1c7c23989cd292552cea5987210e3a5c1cb0c54b388e611f458d800f24e21c7ca01c217102d49c64e692712c314c26345937d02e64c228eac78900d2185c00b96c106ba475401992490d722c9405994b2a3ab500c0fd81c71b9e475411a4383849e0e0c6e8447791ee1b0c31e842908ed5c7617e838c86fb48bc1be85110c815c6e17b8d0d071a03fc08392c52c255c6644d889704a6306aaedc2852bb55c5e0828b252a5a597431f96d5113a1f02b8ac28503b958deb7796370c7d5c4644c863eae0b00cc01b82ab25f60e541c6822f01fe5862b7bc2a311155bbe592824f048a593400756af949a293c52990b114ad59e6476806eacd323b49d64b15a84a2c5438e55f7acd228c2adbd5f71509553e4f589ef216227a2a55d26d164a553ca558640aa8756dc53154fd826a1022a12c721050a1c72984c105261254b29becccd020a2c94ab1800e999b00cc01a8ccca6131afc286965c870f23b446a88d11c860f349d7851516661b0c35e952d0c3605fa0d4d6bd065d01a61c381a916da19b403493d92bc5497e039831499eb0094011881a83530e1c0d4866d19ea01a49ec94829e031084a2f41a9870e181467a8069114e1604b3e85d50bb20d6cb7980a7092e124c78080391096003c1fb824f05fa0e344538581117a228c21281a9284946068c08a74a1430bfc083803900c2517c096925e99eb0e1c0349309214219b445385810b26003ca3086ed09da094c67a53098c0a229c2c085d50926164ca8d50a18d261a44aa18bc89b430d6447c8da099cb07ec119406980d25aba10dc7911b6d01a6672878f070e18144538581117e01a417b921f06aa228c10d9653092e124ca7e8f9d8b020bdc4518593001e041c3cb869326fa00e4030832328bd086e1aa82f70c0a229c2c086970dc659f400786910d26041c01c945f245e0c84b82406999ca0e1c30288a70f1e22fc034835f214259e410d8605114e1e3c45f8581261217642ea80cf092e124c7ce855b09e218f2b3cd6f90f1e1814453858128ba1a4434996792d96003c37196cf88e63d1ab65c6e5161959e62c082ff020e029401c806100f6204ca2f961924a2357c6b5545facf20e4aa2ec5d90baa029424991f9161a003a850c3870c0a229c672878f117e01a41af858128be164c850866d28ba5b2c007545d8dda13b4a30884122d142862c0930921421762797c88d11060a9416f4b37ae2a1f0a034d45d070e229c67287910c0a2e246db8cfb11d659f451a866d166e3cbcb7f8068a8bb0e1c4538ce50f2218142c08db70b265174336869317865b2e5ed8bc89787003c0558bc2ad7f320c508545da8ba546ab41c8cb1192267c3e98d9eacff0b4c119459385fa164aa7ec21b2cf9030e03980c2a8bf229cb588d3108e62c6a9edc4cb0992144c2b051e786aa36d2672cce529f93c8633695c69b6f0d746da4c9b99362ae2672c3870c0a339448291e7070e36dc79095e5114e16042ec9683146e229c9ed95d09e4333944828387114e3cd26dbcce5120a3c841c34ce5a3ce0e1c453858128be339430291e7070e229c6db83612cf9246e2f8891aacfb1604b4185d8aca7132422a93029b6f479ca2f83870b0236dc51b8361114e1754249800f2ca657441e48e74aca70d54ae8ca1114762ce451e4db79b6e0e1aaddd6531449532e51b8a3b0f9628f2a2fd45f0c0a0e1a04bc12d012d517e1c388a723ce517c37186e5001e0d84a65557d942228b451a919b13b5532e2c08f010bb1517e1c38605070e479c2c088a711460bf417f8361114e160400785d508ae18f2a2ec5810baa176422b90ab0c89479e8f386ed0dde003caf28b24a7af0a0c0ef52d9850a077a8f3c387114e16048f38b0d114e160474251e7abca49b28e9c28707cd437e3028f358f2a22e2037c06f11a136de1ae86091b6d2f862c082fd05fe003c276805d21be2bc250dc7f9276111de44c88ba888711dc38e4387946228e48f38a2f146a0e1c50d880b115a110c520867311f21e3c5f088bb0cb63cd25f0c89b112e196c2f18cb7103a3ccc16d945f004a2f84a6a4d47ab6652542f19617199526a6acd8cb6870f0e1c4d48d47143622b42218be391de390a4d4c38714364d54ae88389ab7628e21c3ca1b115a)) (q (ReplayFast.packedGroup 6 0x191424e9556a6c30e140ed8229114a1ddcb718b4e870b08a47df838503b60fa4114877d045200dc01a88a51732316296cc4eb25b14d6e17e949904514b664238b4ca0b709241c94fa5893a117a1c2d05b04521df41c24c2384522cc4b71803919fe4b648da438583b6308c17e838507d208a44528b4f07f2041448288b926b64d2498c874f094e06740d28c69072652a489d8fa4a6b708a44528b4f020a0fe417e8255072652fc272922f2de1308e6118e818efa08a2611c1db045222945a792152dc52d3e6b48bff169e1d3a1c2d05b04521df40ed8229070a308c9a488a50e9e2ffc0828e80a6930ac44274e818452076c1c282fd184607bc0d2839307922b9c622d5d1146d308e17e936504aa23641c980ff15e10e16452841f2426229445183850c7d107e2c48e8083b708a40ed8777164a107c2c090a51886500c611441f83b62c941148777114a4294622841ea647210c62c441f964a08a43bb88a5264623e461182fd18ea00e4082838f11760d6c20f935aa6475be459282290eee229461182fd18ea3f1c01c883d020a434c1c78395033e4c8c99dc0251ac54c8e1f38d7106aa4c26057818702ad35c661b8d7098472c941148777114a003c2c3863d0c7e04146118d6883b708a40ed8b25261216049b0863ea61b12649b64ae5893a2b92984d0a504512cc617b8b4483bf23bc49741db966208a44528b2517c6416c0ed933b2692003c0ef877d16aa373c1cb96831481456e8ad8a6c83bf4d245928229114a1dc45aa91bf1b9e1c8423e93b683b72cc45f18b25045222940ed88a10b0e4ddc007930910221df498c8fc70e92213c1529323055658dc1c6863b077a4edc1df930d03be0d6411953098452076c2c388a5164a4ddc0078b3117c622843b893191f8e4f74242884f05560e341cb8a3d28fe4c246fa8a40a6134c2453b537783b62c94114937d23aa484a0edcb31164a08a431e863f020a4ddc01c81db163651aea4c800ea6132a849548a8683b75bbc5f188a52c9a115c1df931926120e343b881db10220b329bbcb31164a49b48b283bf1b76003a598c22926ee2cc2a01c2fd29314dde2c08b250c7e42949b0c8a511460bf4a0c94f8966308a47df82291662229401b80350efa31644238f78a69300dc01a85872c5218f299dcb25108e49b462e800e966308a459290a5166147e69be90c496632cc45928905045222948fc877d11764c6424a8b1b001e228c7e3884f264658dcb7780ff071a0c84b0c53198ea61d34157884ea61322943bf81f10ea547e6592822926fa49b400791d598ba43564248038a0b73efc1145037892a4d827feca79104229da7e3c74f03e6069499d4b3184522cc47dfc6e90dd6546a598c229114a2cc47bcca3d1e7b28d477fca311d7b32ec51d4b3196622284a3587ff09ca2364ab686409663228c8b28b3110022362718ca731506523c8264d698ea64bec3a64d198ee21b7cb0f9708881b003c24a84730819308e22b800e96db14ec29b874c966f3faca8b871c95cf19046b1850f2dad1e5e47b87912d811c5e0139164845301a404b937700d2025c3438b6d070e56fc2c086870c02229ca2e967c812f01a44568097184640dc7e388fb069e5a44b07409780d2025c11496f30f1e3de43449318845301a404b88fb0c2e52d411482f71caa0ef41a78d1927fa5a4421c832b258a05f4b5e8392845301a404b88fb0c2e08a41fc83f700721a242a986bc8453025c5f182292b7d1adeaa789f2845301a404b88fb0c2e52d43c48cf91172006444d82290d121a2c92185590d6e4edc21a838d053e00e2114c61711f61e2445c889b112e52d4b4993b72e220e3407f89cd0052529c82d409780d2185c04b88f70f1e157c38b82292da21a247fe471795ce1a2c0a386c484531c5c0348617012e1e3c47b88b9113623049d3855f166e3bfc344868b24861e5c3c782290072222c44682ab21d6474c1c64b3791ee3bfc344868b2a22204c07f901302560e3a38bc069012e1e3c47b855f0e2e3bfc3458ae7a2ce5bdc1ff471780d2185c04b878f11ee23042af91d51dfe1a2492187170f2f456406d90128e2f1e3c11480391082222a04bc0970e2e58ec03496791ad21e5c573922f1036008c7df95da95cf1394a96925122ce0ffc5a682a9001e1bb43e3479785ee2b9c37786ed001e041c3cb86890d1600e48b382a9166e517a6b4c6e11e7a2b9c3fe8d6904a61edca9683fe95cf530caa98ae71d7a0ffc2c496d52a591c5e38b80971c625c6c1e495be9c631c5c04b80690c2e1e24b3490d523f2225c98493490ab211f42668e3100314d2617b922f28da205a984c71f0e3a07340ea847d2e1938c6ab391f91132225c3c496fd004a11f458a8e30a4e31b4c3d451f98f120bdc034969d2d9a47e40048589020e434cb8951f980d259a417b91f9114648540e69708a1ab3cf4b374fa59586393455f4ae7a986554c1ff868b22c91c5e04b806905ee185c5d388972c921e541a988c111da56fa04bc09707d254c403487172cf256fa38bc09707d201a4b348fa52a621b8438b82b10552530c3e387c921e213b407f913b15cd1c5e79e871695cf4d24a2f471787fe00d4345810510a22b9c3e487fd22761c5a573c68b2e2d0e0e3b18cd8812f025cadf806911da0e1c0378360812f01a430b87892cd20e0c04b801922b22b9c01b92430d6a) (ReplayFast.packedGroup 6 0x2db422b8d688d674ffc6a145c99f5a23822e2c8490f8d0e061aa8d3a85ff2a1c4cf8cca83b708a40ed82ff0dd21bac3738381020a055459a438184520e043bb82ff0dd622740ed88a50d66171447c8da116de22ec45c90a50e2e1a442e490a08e2f1a6c68181f52721171635983812df208a43bb82ff0dce1bac374889f113a076c45290a5020e2c3401b88451a06517c5ee85c50ea22ffc38b45c58b9e17140308323117d2f76727965097931b7c44e88a509361814b2985db117e033c00c46b3845233341c0c2290efa0e0411482ff0dce1bac374889f03b622945e486910d66003c2e2940b020e22e478088be97932f2411482ff0dd61ba40ed8d032862003a5e4c2290efa0bfc0ed8689070223ec34382290dd61ba444e88a519f222ec45c8bad01624284007438184521df41c0441f966649421c0c22903b60e045e4853d083d2f2611482ff0dce1bac374889f03b61acc01b800f020e2c361ff8d188d671acc5ff93490ea11ace35980390ea2003c38bc2a718391acea3182ab183a003a1c0c229114a076c17f84770d121b9c37586e9113e185c45c88bf11da003c01c810724a2517c7b984f1099a487c72742ff83b619b411488a505fe1ddc1be838102aa1acc450871724291ace0ed83810d1608a417f8777049e1a4c6f78155020a00cc45286b3107a558c8a946b38452093c17f83810066076c3458693020a05543bb8def0d6622945868b358066358a359c777114a00340fa84950ea5173663a8038883f126c34d42ff83b60e040828155083e558c90a81db07020554082841f2ac608a445285cd1a620bfc20645cd83b60e041278155020a107cab18be30cda173400782ff29aa434c2728b3519ed173620f84ed02220e0220fc1db07020554114841f006600d442788a505fa173220fcd7104510e06114877d03b608a4452837d00722d3c1c38381114256621c0c229280608a445281db06fa2d3c01c8387183a1abc6b4824f001e2f2422b88fb070210d435988b8870308a445286430702228a127c1db0cda08a4452824f0eee0df420f82fd18ea00e40aa871798a23f1a31bca312bee16ea20fc229049e485459896f903b6107c0828dcf001e18dc22b81108c6f08a40ed824f114a1ddc62a441f914a1ddc1be8b4f083e003c01c83871839107e452877706fa002c01c8bc9108a1abc47b847711150df629e85410e99093e0ed8229114a0df420f82fd293218dc127803302aa558c42785cd8efa3f1a20fc229114a107c9098229114a1c5c20f837d0b9a04140078bdd1ae31df46b845cd8452076c452841f11463a04452800f179235a4476845711aa1734321471786fa076c11488a50e2e228431b8fbf049e00cc0aa83952ac606944279100849f229401c824f072a1df45a74fbfa42a1c5e114940304521df438b4bc98d3650646b447178e2e0df40ed8229114a35c47df869b1ad22d3c5e494189f7f35c41148b3103b604146e7800f1d0b13b40884dcf82a60554b7a4d718e2e0df40ed8229114a4c646b880331a060e1c5a78c1d283135c6114837d03b600e40828155092a358e58d8d19adf60e5238bc22906fa076c452868b169e4e7c38b884904a61f1c60e95968e2f0d840ed46af854a0a843a744778d5e1ad445c4387854e0aac3a7437d845222940ed85410a7a4aaa0edc2291f7e076c11488a506fa0e1c3bb88f71086155c5b6888b0d861af4320861b08ee59b21c3c22903b60e1c3be88fb0e2e08a21c3c2290efa35c400680090452076c1be8d63006e00d41c388a516aa07bc0ce83ff1b9e3a1468c94930e3d3a1645286170932154c45f93030d7e036c00c4d7184520df490a81db1ac60e1c4528d710ee2204401e8ae52ab135c60ed822906fa485401b88a516aa2db43228107001e12743a6853503ea229430b84cb043a22fa6b1d2d909d6537a1bec1db04520df4666c8f70eee1c5a611c24d0fee1f021bec1db04520df45d1c8fb23751c5e452910286fb08a43be871705fa0df411488a51746308c67f8033020a213c1c981a50e9d308e17e819d033e1d3c9a4838c974708a445281db0e2e0df498c8617117e00241c38ba3184648bc1e38321243e156467f95f11abe1332611c8a505fa308c9eb8cff0066213c7e383e911c257447d74c2385fa07bc9a6884f054a3ab49a482272e092e8e0ed8617001a00241c382291a32524c38f871d2c32129409586be8e2f08a43be837d0452229498c8b25070b1254007437d84521df411481db06fa1c5c1c2928104aa0bf44528717169e04141c981470e9a1d3c9d5819d18d2185c5cdc4a50d7d1c5e9be91d4870b4d6c1bec2290efa076c1c38229114a485438b916506fa2d3c59291f9001e1ff427680391092397a1bec229114a48546668e8483b708a47df8229070a1ddc452936118ea076c01a932283b7308c11488a5070a1ddc9b08c7505fa076c1f48b4f07f204145cd8ba31ac635c491783c506fa156c16f936d26771d244434d7185fa00241c9819f2676584a6b1c00906a607146b84ba38eee22945d14b9ba6c2076c1c296f905fa08a44528777169e0fe40828c2307d2358c1c981a517354db64528b9a9ac7358c727c0251c9d308e9b0838504521ddc0ed83e9114a20f412a92d90e9e1f040f787f11846160443788e2a6cb461c520536184520e143bb88a5242a4d844218b6d0e9a)))) (q (q (q (ReplayFast.packedGroup 6 0x190c73d5745a8a611f46905739952e2a8c8ca8a88aaf72a4454e919515054bd65628a7d151a2a9c54d919f8c8e19bc8cf4e7b9a822a345539195153535066f988ca8de3005c1ab80cb21f2181c309861901321bc46a08331072e0f4c73d50f98f1a5b0a73dd5b3292a43e497a4d4186ae026430c80cb0c26181c3788e7b1a825ce273dc89f2866316c0e997428de303340658357002e0b743c992fd1e0e06740e9942f16ae0f446a0855b19c6003c378973d1c364e744434d41838a074c30386130196186404c957b001e350423797452e8535060e2957b001e181c0658357002e0f4c62d88a1016605446a082251cf6511aba2c0170f26156c73d84c6aaf7074c30386130196186430e809906ae005c17d8c5b2e861e4c2ad8e7b2af55d0eadb95b31faa5252abdc1c503a6131c23083e108de145c00782fb00b6316cabd82dd110e08cc15781faaaf72b2cadb95b3292a3d6cabd948d1a1e5cfe6f9864715355ce63039459039e032c0668b57025e00a2a17cce5267300dc01982d104662ffc217533186ae005c71984cb099205dc28991d996ae50bc0144e7b86ae005c73d80a5092e124c053800f1893312401c4e7b86ae005c73d82331e0e0674750c1fb006e00ccba14e7b890a02641ab82dd05a24ce4212842d1aa24cc471991d90c32228417d82f71cf6003c22b84910c7a21447648ea11d254ce604c91a506ae005c66791d905f60be46fd80b3063605440b88432a3b30b741ab8c5b26da3d6cadb93e72b6641e421192b8a34b0d5c00b85d723b208cc2128423186638cc30388ab06ae175c00b91d90466108c71986070c32037495c82d105ba226c19681c519e6225c9bf8899234a00e40519739001d469624c94270ea220742a0863d234947661ab889b065a07142eb83bd19e6316c44b8899002e08448ec93311c661864b9f81f10e8e1d2ca23800f2e7a100401c84370a9e23fc26385171d7147661ab889b065a08440e285d719e6005c0be8171084e30ccba280e30c0e22ac00b8357113633cc19681c5042205f40b885d7084e5d14071860707a2476444b937f18660f3c1de8fa303e21d1c3a58039162e37c499c854f2e8f0d842a15745802e0334ba281f10e9600e42a784caae8b07ec01b82af1be24f6c2e9974389465d0600580b2ae7f0d5c00b933101ba38cc2e588aaae7b028cb9dc1711ba55ce624a9446ae6f0cfc17780650625356693181b5109a1b346ac8ca1027e0c141db8895124a15d47f94d298dbe34a28cfc5e51aea50fc3528461233d5cd61a78eb6a6f718449bd573385be0a7c151838cae6323b4468572fa79e2b329a9c2f7065648c4046935295f32be42ce572d91aa219446c572b914a4d02b94ca2b22422842b93c1a71136228444f8b550e9e21243d8811100715c9636f8e28ae4708f43d657218d2222a424d93189ccf296c2f28a588fef1fdc7338884ae3f075438f571da25a216c284850b29195c6e3ba90caae2f1f643ed8924a2831f8c8a0571182d2102ab86c1cd1f655c2636f9438923f05c448f4f139e2601dab82c807110d5bee36f876f0e992fd65fa89e10bde279ab7bca53149a295ca978d109c972264725522181e606341bc4ad9a1062b6491056f5834a07d2b78cf072ddf06740fd56d781e60de2b6ac6eb1a855b060e69214ad6f09dc12c569383a60d44194566f85821f4442e565d90ba216c89691dcaca31f4415f885cac9b06bc031917aaa231bac0f78b549cef37b45609511155937b673b8ded141958ee005963aa80f0e7ca0353438dbe4d0a99cc3e12616509c99c84c2ac77124c9b45637802e38f2b14ca9f0ec22a8ab0fca9f156a2ae492a8ab29c5f38bc5a85427a616509a1cdd1dd16160e6c203561b87362c2ab0cc7710dbe35a2b07c6e70efe319205bc65b1b06332c8268bf10d4a1a9c28e80b6abe349cc52243e5886210dc9db8b57050e04ac1f240b7826602dc81555db876225a2ae8cd4f14c1454e3c09152ab6b2a8454e8a1d1a9e280a786c8d51e1a2342accc87b053e1f02acbc43501a610c2ab6c1f12aa7005c117552d8ef2004aa8dc8131a4954463b58a0aa9f30d9421754d59562303455c54c386c608b29e6c78d279952feaea8a10a5831dcc36f9424987f0d5c61f51438af64b048a15219839a48624c4d0bf131244faa38d4a9118e51c29c1d18b21c64e0aa59c5070a021a92a55c49508bd524e5128767143d51b65618ab91562207c8ff5435944628946fa8a28a86310842139248a7c3308c9f04f8783aa3e1a8a1c57b0c7e3bb48a1540b99622252988c80126214ffe496908aa7570b640e7823499af151466b539f8dca072c38f537d852e00a446c82830e3d4dde16c8235050a221a9b6c35126fd4d862199435086d3c366c68f0ca6b72ac45149113141d4c8e081863ea5b30b5c217821305114aaeada8a4aa427144446c51ff8f96216a8fcc08522052b963748ae5007135060b88d40a3ab07c47825165892a130a180c0530601454e0f88750a21b058c204510385ee3a8c1e282770725440622b8e78a1431ba44514fc79f8e4922823d0db27b53f1e0c181290b593efe3088ba69ee318548864f3586a652da780d61b149d37be7b88984874715ec1d188d51ee247842d84dcf8c223cd26b8c78916e5358e17d8b4498cb21248ff4c55914a411a60ec8ed11712f764768c648e2f) (ReplayFast.packedGroup 6 0x17423dcd73f0d4e37cc53e45d19eb656cca4a85ef0b3a159c54d8a93152242c454b441b814630fc0b8801706ae038c03e8c5f0d361bc4b01801706ae028c61f81710de2317c071807d2572106c2e846f1838a507401c45d1802e0d5c05180e308ab01f4007441b8d3600342c1875528ce176c4538699002637eca2396ac8803028c61f8171002e0d5c071807d01164ae462f83d3234a003c20d8455080200a40e782d71e0e1e043ca85d100261a6222ac49309221a6a20dc01706ae028c071807d01164ae48d2800f07a630fc0b88c5f08aa1254248803905a2116c20d92fd055a313a22dc06926ce004c0e78dfa8837028c00b835701c601f404592b9234a003c61f849307a6317c22d841b1d92385c749445b814630fc00b835701c601f404592b9234a003c0b8849100720b4422d8459092612541e9959711de22ac378831f11451bc600b83570146038c03e808b25724694007849318be30fc0b8849100720b44764845b08ae08ac15782a70f8e3a4a22ac01706ae028c071807d01164ae48d2800f07a6317c2ee84010052073cab89487215a227c16b8f070f021ee43c981fb055e0a9c9b5974e880311bc26484c50f26153c065d6e711b1028e1ab801701961bc475087950026028c9fb80a5014e4ae422a83d3234a003c2498583109636b49b48c5b0652225c06281cf044a00a4217846f0802422c262484b81961bc475087950026028c9fb92b908aa02948d2800f09260f4c05380170ba200e434c82d111ea465a2e8c0370a6607ec26295710ba111566a0884b0803028c05380a50de23a843ca801301964ae40858357002e427c20082d1055a08acab881c50052003c23784e30926115422f44018072100424b83bd05ee0e4c12682550052003c2378e46a13f029c05283570b06003c0e2941d215a1002425cd4101963a843ca86f101461e349fb80a7014a004c3c9875906ae005c40892ed001e464c0e28461097612a41f0941d007235847ad884b0a861a34a388df3213d4bb606592b901461bc475087950026005c00684930b06115484584c508de2d5c01481cf2ae255840fd52b986ae021c91fc1771c65422e25d845f0a1a14bc27944558146160c24980a70de23a843ca80130196005c44b889f08aa58ec262853317fe55c434c85592889350675087950de2028c3c693f7014e029400987930eb2032c1ab80172116464c2498583098a151491f85590a9e143401c845f05a21bb4a5492b9085e0e5c6a0946d157d4ae644f86c90eb20314a19832b035e0e5c3828d41156148fe0658357247e38cc0bb91d8a47f0d5c04380c50199464ea1b800f038a507401c8497098a153c5ab8328a117028c05380a50de20d5c00b908b018a05dc8c9803923b211bc00781c52839464e01b9193001a11bc0fd95710051464ea1b938aa117028c9fb8ea10f1a11843ca86f1014e004c3c980cb06ae005c7198063010e033423795ad03120714a0e80392b663d6c8c988ff292a10cc2f783bd0b3a5bdc44785670ad22a6c54b943b2115464e3468dc49b4b369453e8a73257229e2051c3570146022c73dd38d2d09028e3788ea10f2a004c3c9878d019602641ab801701464924059815902fa031417d8ac918b64c14ba48da595924c14ba1957b2e72369454687dd247d36969f39195090a2a6c6f992ed1b4a1ab2051cea10f2a1e4c37880cb06ae005c01a80a302e238cc043942f095212bc251845702a203340a980990d7e464c28c8e7b15e25d3e7648e92a85f054406680630f2a1e4c3c68099285e56b423784c50ab2145428691932e9e0f4c46c574f95925d3aa17c151019a054c3ca878d0f2602648d28dc5159250bc262930b23265d3e982973f2e9329b48ca8a6eae7f4cc4b9f859aae872a648ca8a8aa85f054404c83e12326469473d53318ace159453f530595462a9c54e92b99be634428d2c1c505f20f4ca434e7b959223fc21983971cf53a8637880cb06ae005c7508035014e05c4b6192b9234a003498251a581960d5c75081711c66021c05386f1002e5b0c01a924302a237ec0e783270052309c28a88d92b7d3a8637880cb01320d5c00b91a51c664cc487c817d02ee3a8401c84970a6202cc266800905f6316c6fd81fb039e08cc01482dd08f65d0a750c0cb26621bc41ab801705a23c1c11981c51d420294b0151a58de2032c1ab8017011601f404380c5188e56b48d284c9092602ca623c00d038a48b462380390166125c98151a5ab5a11bc5ab802905ae50ba378c0cb06ae005c3c094432ea61bc401c84992662132c264808b00fa56b429a84732ca6301405946f18f020d5c00b94430196028c0a88171001e38cc24a80870996132428980cd96ae326401440cb86ae005c2f086190c26181c37887812886032c01a974f072e0f4cba88b568197005c1ab86f10f025d4c06591a5019a181c30986190c3a00e424c974916ae5d5419882110ea6227c679575596ae1e04ba9803909325d14059800b05f6316c2418439098e155447f57498de21e0400b97492e995d4e0f882d104655d4604c80a3001e429424a94470b0e39eaba7c0cb0de21e048d28357002e510c0668331267200e40518151001e4294217849504221d4aba6c4992e97153c263574981961bc4ba2878106ae005ca2186070c261864237800f05f6016c02b8c5b06560f842f083970132)) (q (ReplayFast.packedGroup 6 0x3641ab80170f02510cba980a3001e1bc4b9d806901aa018c3dc82a90052005c06c8781098e14542a286130c323484a13841906ae187437494ab113239e43a9881d08360c9c1089646883701a430984190c320aa406c8357002e1e04a2186071e0e30a415a935d2952217c4dd44198f720aa401480d906ae005c3c094432ea6165c351807d001e125423784c6855303643c085b881b31ee403486070c26186430e80a306ae005c20d842708b612f426084b301b24764014807d01aa55c48d295cb019903661e9835701b2316c6a882fb001e484c5b840d980260f4c1ab807d01aa469400780d905a210bc15882a91d923a4c376936a81b301f48d2800f01aa004c1e9835703f6036434a84db18520ca4115810d113e22840ab84191dcd136e0098ec9006a21440138225085e0fe47498af109c64fa206cc07d234a003c06a83d306ae00e426d8b7101b20894425842e96e3227c450845e90970fa401c86951d922dc42a1445b88361ee403486070c2618741ab801708b60b5c16880290d4601f48d2800f0b2e11bc67184c708b2522c18f8dfa8d470f4c0518357002e316c6e98d5105f605c4425445b8836109c3dc80690c0e184c30c8357002e08cc78381c50d46316c2e8889f05f6003c15782a71a064dac22d974e8d473c1c0e28357002e08cc20d83d300d2035499c81fa8b2f0f4c28a88d8884f0f4c1ab82dd2d15106e034861d0c0e184c30c85e101460d5c00b841b00c643e46e981590d460bec61e859705ba4bf4213832a8b2f106c0318357014601a42f0861d0c32184c303801721f2374c0ac8c3d085a06bc5658c9b15722ac453e8aa70d961c1ca5185970d4d326e00b83570836018c87c80690c32028c6e981590c26181c2f095b32b6e525432d88c7193626a435387dd082d1a8e05183570836018c6e98159002e43e403486130c3a181c30c85e10d4630f63c98013260a339453e8a8d1536191c61e4ce59be63b243534cb58fba371a351c0a306ae106c0318dd302e21ee48ec8017085a0714351823305a2212e00786f188de1bc401c46a381460d5c20d80631ba605c43dc91d9002e003c23786a317fe1bc6248974a8d47003c034861d0c320d5c20d8063085a084421387b923b2005c30986070862174447f82af1a0610042ad888708b2115c3e4863d25ea37cc46344278836018c216821101460d5c6e987b923b2005c87c84270ba20abc6f895be885b028c1ab8dd30662108c783441b86ae005c87c80a3002e0d5c20d815901ba01f403486130c0e18642f0842d090a1a8cad995b7292a15942cd865b14811a8e3dc835705ba1e4c97e84011e0e00348df442d883601a430386130c3218742f083570de2078421682dd25f910b6ad995b7292a15942cd86a32099106e03486070c26186430e85e106ae005c20d848521f210b416e92fd03c21bc63788a8b150a35cc54146f18de229ec5628cb515491bc63788a731ae629d2378c5650de2166c718875d2c2d1bc62cd8e311816585a216d5b32b6e52542b2859b209a196ca51441b8f721bc420d803700d2181c30986190c3a17841ab801721f210b23dcc0a306ae021c0bb8dd28de30d5c00b90f9002e00cc03486070c26186430e85e1085b10b42e8842d056a0b7456595b32b6e52542b28d470b3a11842cd84c72776196c2a295a710c117461ab80172de208ca20dc0690c0e184c30c861d0bc20d5c00b841b00fa00e487c91d905a21744216c793002610b22e8c69b04664bec2e8855b110e145c26345d1885a509c5928c0e883701a430e841b0ba2004c01c80a3002e0d5c06e82d126720c9c78345d180d2181c30986190bc217443c687930859174600b83570de201a430386130c32178420096c3085910061ab801727561004014441b802e0d5c37880690c0e184c30c85e101aa43e48ec841b085a1e4c200442da60a1ee4b9f8eda88371864303869b0c26187400b80130802509ca6f4401802e156c26382ff88de003a034c0a306ae005c0718c5f257230fc031808b00fa05640b88401083610b4378884b05fe35042e88069002633926a0c42d014630fc0b8801706ae1e04ba980388ba31744672d24309924f6c28993ab00510bfe051801706ae038c03e841b187e05c421686f1109610040ac808b00c6317c007845908ae18f417f85d18f2a174217fc0a3187e005c1ab80e300fa317c95c808b0802106c21681710de2212c007849508b2115c31e803905a2018c9218dfb04665b0c0e792fb054e00a428a855b0f863b24adb94952b66351c2f18dbf05fd212eb0185dc885b106c05193f519ca106c200801706ae028c071807d0116018c95c8c5f085a01a40098ac91096350416b80290a9e1374266846108fa18f45b195b29a833394051801718be0d5c071808b00d2004c03e92b904663c1c0ce800f03a6073c90a84912ca6511c0144ce5a572005c3c084990996153c01485b9839e0b5c783442d806e028c61f817106ae005c2dc8795186650c4216912519c916e620080a3187e056400b835701c601f4045806318be174442596c30b71212e1ab801705ba15541198f0709960674248800e8b732b242dc45d195921e343c985b99b4a4c142e887b92e7e29b453785b9287d1746564973f14f5106e20080a3002e0d5c071808b00c6317c20d8ec30a7a14cc3c687930f021e5400984c508c2) (ReplayFast.packedGroup 6 0x1e242af88f72da25a4401b834f243e503c29f84ca9b4b4e942d649c991f6185ca5a445b8afa11e42d8442d8ed6498a03bc34b296d01062b39179118e1664139811d0a12324448a8021127e26444e4804100ee0c1c216845b112901060018041222e11b2216c5990a123f0421689089b3b000c01f93e5201e366629284d69807300c51c4ce38c1a401a18cc8c317d60c6466681850eee22945b78ce31b3236941aa83530e4e19b47c586710ce634dc84b8a7f1796291c17b8b3129321b9c374800f1b3a0f14b894da59b322fac1aa83190eee22945b78da5145a276c51881651bf717ac3534df391c6237c74b8a3b07d2207417b86e718ba37c673f8e6d001d36965f588c319c60d5424d94cd23ed367693e8d0897d736745f5439d873a586a5f5cccd10de2faa54dc67115352fae3bb88a516de333418c908d17d617846ce838116d53676302908c97d70e046668a350eee22945b78a2d199a0c6463985b51b4a276a359cd43009e1aca18ccbfd235a29046ce8beb0c9628cc5fe8d9d211a15ec2d685a9010a0c64238946a97d71ddc5f54d9d8c222ff66ce8ce30c0a2ff2671cd9d1b32338c3bb88a516de28b43bb91e713b633342cb8165145e02a42f886a699c71ddc4528b6f03b6338c6cc9021148136766ce838113b536766ce81db2df233342cb8777114a2dbc7648d99145a36960b280b528fe1a9a6cecccd0eee22945b796aa9b33333451a4d67950215945384d478cf241326a0ca2d247a290269ec393071a05348b34d2387d20e341274c9b99364cc45364c6d903a597a127cd8f145506163bb88a5030a07347c1824f2df6219445c8617114a093cb7d8777030a48b436f800d039a3e0c4328cfb11721fc440e880508020d543908b6f146a348c63696bd11be19b43208ec69a47169c636cea32cbd093e2428c6d11ee093a636c6df0eee06140e68721114a129c45c424f830a07347c1880510061ddc916835506661b7c5a882f9114a31d45b788b710ca4d0c0d28167049e02342d68ea307173e2c74b424f8dbe22949d98a3518da093c07b8ec917b60e2a636d47f1a8228b4520903b13b506160c288a50eee31b264dd3311b3931b623984951a4231b25b5c9e31502338452d44ad94d6194452c41858eee22940c288b90c2e22943bb86df001e0becb24818518da22ec45c8b6b2e1e2dbcb858029094e126425696b118d20c8464d8039281e03d440e8d23187a054469e918e9a471624b138d4699371abc6354c6d8dbe31b20c2c6df0eee5c3c64d87770dbe229400782fb2c920614636cc6d2df5061647b87770dbe229400782fb114616245b5805f00aa2dbc6918381030a04bc1e38d479d923a5a691c6df114a003c73682fb114616245b5805f00aa592401981f51a45350652392a91489348e47b88a52d3a51fc47585971d921b7c3bb874f10ca3e0c38e84a717d64234190812f02b21a9a672d70f1937204c6cc802896d71ddc36f88a5001e310c5b58c9b093635a2671ca2d14822f2c515438b878e0e2a64dc6df05f6592401981f496d71ddc36f88a516d530f617d80f529f52fae45288b911ee28d25b8c7911711212e85795c906211ee68699307071d0b8e74b866d1dae02a67aa8a34811f17ec453884b11da1e5445f8db70152023c23f9216811f485c3ca8db7114e17ec5c4884b0f72023c4538b61092e2fb447682e30d32053c1fe847b08e223bc5b88be1a75e2c6c1c74b719e422fb2171c66d08f623bc2fd8579200e05743498eed1ee6571c5f093af1e72517c1ff408f8f2a36dc45385fb171211c442588ef0f7215e45b88d230956023c0118d67259e4784ad6936300660b8c9f788d911461bbc6c6408f96e24b3c2fd8579011e16b25b8c5fb0af2054c4ddd3630b59192651a8a1113b628b43248a2a923f00f44c2485f85fa416a428d5c3005105760ae90069097229c6e747b98f2223ac7ac40a9a3ee2dec69b804f0152401c34c8ec30a8208749fd46f18fbe4a5a351c1af062d193647c8bea82c319340b045b9887a122a0ffcb5910ba4acc13481ff2b0d165e6f98a9b154e191c53e44db8d1a4fd2259c895216e0c5c1778909075a324222dd10f0db21faa216d0b705da1fac36d8894884f1214980441ba1de022c871841988f616ca200cb6d09e10e1649b89990aca3e5c2dd809f0006123217fd6e12a290aa624a8473098d036601482971b31028e00b83572ea601a416e944f1e0e07bc01c81710146008c142827705064b6421c8ebb02a223f4309860701ba025400583e929a23bd2051c01700d20b741ab944f1e0e07bc05181710052077406c91bf092a11cc26382a9123e10e40a8812d01b90aa643c8d2881b30d5c03d973c81470094013855b03ba11f4409933b098d01a61ab801701461ee406c87812ea6510c154802900d20b74a278f0701aa00e40b880dd00fa100424a91be81ab156cba688430a2e221a034c0690c261ee415480290146036400b83570f025d4c30c80d505f601f4b9e80392e8a374c2a784992e9a509c28b82ff04660e141de8fa308321f0cba34419802e03643dc82a900521e041ab975301aa01f4b9e80392e9a118421681af2e8a01a430c861d0832184c303881d108e51ecad7936f1a3e28f21c2c35701aa01f417d832a85ff108c19540d58f720aa401480d906ae005c3c0944305fe0e143dc82a90052))) (q (q (ReplayFast.packedGroup 6 0x10e40a383e49ddf3bbc17c889b11420214373800f08e21254a55935f8f621d328f7c51129553bbe373878126be4d9c44d8c651dde4e048f75367a70233ca9afc8a10afe15f49c495eaa3df0d2c9ba945319e6206c41e91ee9ddf0d2c7778c5b1aa2228417d8ea5001d4cee097814d085d4cc641e86e70fea221c92bc50d0f7d494607c8642a44f1fd42ae8882a423375411751f9a76e0fe421a51e982fa186461f51e194f6194454c51258abe1b0a863c8f5171e10ca853c4991d3d411e2818d569f9f1b9c8534ef5a2a600e2773ca730ece29e272dd553298538f604680289c57298c3b289fa9bf3186400b91e0988f124c6234df386a2005c3c681d326da48b471e922718d11e863d0862a9a13237c14e88e297af0d5c5eb4b5d8bd21a9a500c78d18251c467168a308e1f0d3c47d88c08c0319e46958df28b17180460e41a394ba3f3c500407d869e2e3202bc3c905ee4bd447688ef11d6068c004870f0e4e1c442c5807d0afe021402b832b239e487c45a88b7004e16bc8fc8101208e22c601b83fe80fb1c442c583e925ea18240d188ef11da01f417b83c916ba5af402a804f28be22c477a83ff1c3e3ef2458c8a71de91c4638787270346002497a88eb11de23b403e82f70792431c00c8df91a12517c68687110ff21b8472d8d3129c222c47154e5b80aa0cac45a88b71c570ffc38e8035208d342668481a29bf30bdc0d18009114e161469887111a1303ec14b92c28e230bdc1e483931a12589a387c60903464bd447788ed00fa0bdc38788a70b0a228c6fc87110dbe298c4f58a75153e2a4c0b285f10c8e19c43534df98e1e0bdc0d1800900fa0f2402b8b5d2d7a02041c98d092c4e2bc49614d0984f64b0a5aec1a300120bdc1e491cf004e4e0a02bc58b03461614453860925ea23bc47682f7079234242fd808f07fa4b141ff8393006e015c92b470f8e1e2d725f6ce4d150d2d7603e92f511de182453f88ed15023b24388947f14da191c5b5470f8e1e1c460d192f505ee0f242bf8085065622dc2d6470f87920bdc03e86090e220cacb5e870f1a191c4697a81a30c121c4400588b314722cbc1f4970900be2f52388c6090b161c3e1f48b2e8c13068c005800903b615ec59292511bf238ac7b9458b8346002417b83c917aa014438791ce83474bd447588ef00fa0bdc1e492c30c12162c0d1832b01225af46c6839328be34343da8255001e0fa40ed83ff1c3e054438888b11146160c5ae47118e222d765188b2f97a628ca388c8a70b0617620d1d2f50b1618240ed92c311d623bc03e82f707920d4c90f88b5116e22cc0d1832f2c265af401280231b1a0e4ca2f8ee70f6609540fa88a30e9e003c2c1845321cd068e17b83c9050a4b140ec9239072634f4998800d034605340128d8d07fe1f1c01b84ee8b174bd417b83c90b160cac45b87108b174b0c40787f907920bdc30481db25ea23ac477807d2d7a0e4ca2f8d0d2c4e0fa4006906b034a22cc1ff8b2f02a2162c5ae95308e2301f41e482f7218e006496192f5065645ec45a88b3039a1c6c388800f114611642644609a5864bd41e48609052e2034046935322f622dc38d85b28c13182496192f511d60bdc1e48bed0c22396c0148815011a09548e74e5ba5ea01f428b8515130a449400c8e5b116a133279ac08d15e12fb697a8609258623ac47788ed05ee0f2491c8393029a2fb4195935323d2145c67bc61113092fb617b8393029a487c45a88b7116634f41ff945b006e5b9c3aa889d0af21d3c92147558b5216b428b8ac68c134b0c97a88eb11de23b403e82f70792009c011880104f63cd49a9923907264cc400c88b5116e22cc08290ab0af626141ff88a3006e4294823836117d901f61e488d505ee0f241aa832b00fa0ca490881db010e4cc40cf800f04ee00a447688ef0c123b243aa803304b22bc427186ed19ed1d5617b810b28be0ffc686460985ee0d54195807d010e48440ed88a70c12003c17b858311461d5437680a70216589a998c2f707924cc272dc2f707920ca41958e5b258a0234998d3bd2471449617b83c906a64494ae1832b26a6021404687ff219a042c019814d04b248e2983c6110b514c162fd849b0efa34dc980cec327b54bee45a88b709994bd61e488d49bb7376c53952ed8ed64f8a96cc663259f1f64463497b86260c3c08e827312f54ae6a598598a387224417682ef12223d248e18930a1bb182c86e52a9903e0e0a94bc7750dbe1d4a93ec63109fe231a91ec56d0cf23b4c2dd844509ad484e19c9052a3ef09d4117501f9f76407a8f0c55f0f26132a8d6c2dd0f26366a8d2c6110c99464e30b9192a32f4dec5a451938f1e437287cc08902f2037a877c5591cf942be33c8c00a15b008c126936a9f8f15bc36c889497d70d4c5f54c33920a3ee2440c615002e41dc619835d11323f1c01a80332486220497e96ef0469427e2ff849b0bb9425e454849b2606594c2298e790ea62ba415789b2a11b2fbc046820a988f181c00b8351014e0294623800ea117029c05285cd001d416e45485cf02a635a281dc0710b353d6e9fe842e9eab126c67890110a6a4c6279cc8a50dbe03bc790d35f0ea53b9e44f922f1d462b1c1c9945f0f6a506a76dc01909993b5e7678fe1014e2d1a750c89b112e0d2c9bf4e6d97be291a723c89b29d538c69218ec30d79385e45388a50c2e) (ReplayFast.packedGroup 6 0xa8c17054df8f120362a68c5a91abe1902a66c53d02a600e2436cfb70a761f02435c1272ac50526436886b0d8e052435e473d801a00248df873d0e3d530e8d58313237a0c5c17783ad21f512ce19a81bb0ebe1b2c680870723560c4c2848467112612caa5bc5852e4951e63ad882728f2216a914cbd3151122c601a88b088cb24342328b0a9f3b0bdc1c94ec5913a38fe3e0853b0f892ebe4238e3e8e871d0c45382f7006e094ca2f838d056242ac5d7832f0656522c2c988a31f3a076491486ed0bf6009c76281db09dd522e44e85830b023ef63e087c70a2213ba7cec03705ee164c45185db03b248a43768f9d004e13bc7624baf85ee517c45380512d7a15e473f8593001d1d0e3a188a705ee516c9628255065e161445186ed001e56b4028838f175e00e40aa8fbc975f00d41ff4743914e0bdc72a83bd069e4b14195838d1b960e4c1fb80392d7a42ac2bc8bae8b0b16143a14cfb99f651faa43c3af24f551ee4508415069e10841ad8eed071d0c8e44e83230b5951c61618769041151b608c902a83ff1d6cb6c87e103fd51ae184859ea8b70e4c1c6814d07fd3d865198a111ec2276aa29cd1d2931437e45390de9fff1834a0085ad1ffe020aa18d3b7071d50be1e1838ca83719dc9ff5413ad362ae29fac2552cf54fa641c83f111c1255e47e89569ea31b547a853e588fe4f328fbc1c323ee573a9dec145025d4e3624a847109854e2e4f785ed15114e2601c81f3278a21241594ead8dd607cc756874ea6d31ba424f9357aabe1a34981d46720b6557a640c77319013e960a286be9903013c2f080ad15992f3e38f871d03aa2f3a5d9c08d0b5902b62bf857d001e07345d9404f8bc227c47d288a9009e22742c18585001e28fc0568773039a504c0b3871f003220743e484cb0a8a219c9af885b0eda275c2f989fc815b17844f88fa517ea013c2c28583115202b42ee84db0cda4d5a056c5e113e23e945fa804f147e22a444e85830b0a003c981877926be1e0400c87590b0202b464081a5033a1cf40558fdb006a05141b38dc526b2120c27784c50f8e1514a54885b26ce17cc7fe5367904227b2640c04f015a17844f88fa5147e22a444e85830b0a003c98187790f021d642c088a1239a3204055535f93de17cc53c4c81903a00640078bf50bc200d4019814502a2052c4278dc52ac6120c27784c50a8a32049ac8a37147a216c3ee89f30be629f2640c36719025a8c3e4885b14794c0e981875303de00629acc8f518314d5e3478c5126b1013e4f888a91f4a17842ed955f02a6013c0554bf597ea5602027c9f1115217847d285db2abe054c005804f26ae0becaaf866d1152228c3738e92a6af4cec3bc8b4723be4c0c3a88019043a0854a19533b8dbe1dcc8ef5229850a07628efc37d1ad143de3ba92289fb722848ef4fa5893627c2777c85d14790406a0c84a100720ef41fc81011a193a86373851126a24d7a548ca9d0ce22a4273ac89b0651372e1fc838c9acb55349ab418180d20602112c225087130f644f86e90dd6115462d4181830230624d6c8a91fb506063c088f511e63bbc1e983e50696060444c889b1152175c750832900c65af414281c5135a190c31f851123b6340c29c8e9b005213b401c8c3d001d26b64f88c9b145e166c22cca330423191c51a418191e60f4c1f2834b0302084422c8e751aca227c17d943728324c6401a837d135935961e9834b1cea23cc62d88a30dd256b41b08fda88b30d2c44e88a10b0a4dfc62d8d8d012108461e9834b0dce2bc4108808108b20ca445181c50e87160c007445995e2084404086e711ea0d2c45082f9063e5064b5c874d01523142229c1551ac908463738c6515e20f4c1a583310656354417b82fb001e5064229875302da084499d418191ea0f4c1a587430dce2bc4632818106620cac6a882f705f6003c229816d025e053407c842f1d9208446e541818e861b9c6328af111ea0d2c09280810252060445082f905ee0c7c00780af2d721a54764845317b6055a229c6e700721c5c87b41818e862bc404086e7030223d41f28eef0c3e23cc1e9834b0652228c0e2800f08a611643a68753108e08542b084cc8e87060447983d307ca0d2c3a18fa524531b7c9bf4fa5a45234823a1cd8d2cd620520c0c5170a221d0c0c0889f11423e94a1b41818e861ffca8885150a2e009447a83e51dde187c1e9834b18b60ca4b5e90cd0302088c266474387ca3bbc3ff85150a22145c013802511ea187c47983d3069613342618495286e316c19496bd0122071410a822300aa4d9c86688a30c8609743a18ec917b60aca9b3c03902225d3a777c8a50efe2eb21f2c34b07ca214428b851126d23bbc1e9936706512eb64778bac9ddf0f94428851726d234841a58eef03de071437581ad270620443d9938911321e043a753898b521e0411884b50ea14e0e3bd82dd04594da6042857f0b613bbe1f288510a2e14447775367838a3bbe00786e90afa52aa428c34b1d6e2d5c42843e585f20bec007847105f60be444f800f114247bc9b387811dde348440882dd11360bec17c889f001e22841a58b57092a52ac3a6871710ca0f929b3c7811dde226c17d82f9113e003c450834b101611c46909369102a0a149b353699142227c8f75367902a0b5c11681f1092a52ac3a68b6d109d060601a94ad085e10c447a818087cb)) (q (ReplayFast.packedGroup 6 0x2fae2bd8ce328e63bb4a254be38b5e018c77687b910fe212e4258a1097bb4294375889f22c60d640818adb0cda055468c8e9695cf18541ae91628e2f08a438b835d1a75261eb1d8c048e2f08a445287171b4202444c387170452076c666897d2a551c5e4c381db01221c5c5ee8a4117c621fc573965f00e63eb419b884a97bb2f744f74be394b229147fe8cc497bb4d9c4ee8cc513bd2b9e50a8fe3264d24be3438ae88e2f0d6449788fb0e2d24be497822895b71624991498784520e8c30b822917d60d4c38bcba91ef1031e44f82f91e45024604b80c7045222940ed80910e2e23b430d8b77117a30e41ad8f0c8e2f024404b80c7045222940ed90570702577c1278717097e580238bc097018e08a43be858118aa2f24b9044bf9c9a5642048c091018e076c127809705ce28f21d1c8a524450b9e7268a3a812302442c480c704525274477892f11aa362400c8b8f1666145c28a811119e224bc98691bb0d35024606382290efa025c0638229114a429417381db0122319ca4e8d8d1a8a228c2c3800f11de23545c78515125e30649eb8ead074600e4724959e874700d41be8c0e8123031c11490a505ce22940ed80910ee20e8c14b8d4526fa236438f88a32d8235da1d1c0c7045202443b890a505ce22940ed83a3097e003438b837d16aa2f7431e8641034e46fc2c08125024e093c19795068e2f031c1738091045212fc38b8771114a42940ed89870c7a2b9c45080f900723ab40e68648930f031c0ed911c8e2f08a4304c8ed237512fe3b890a5114a003c90a8643022218f409391df06fa235424f84be8747025c06382290ee222947b183a3242a190c088863d024e0df446a84bf91da1a6a1d1c771114a071ca8881ef130e4f349a684ab109e1abc1174091812e031c11490a505ce076c0488f0d11da0e8c6c688d9024e190432185810b0e340c0079463240e3a321d1c0c703b6025c0488f0d11da08a485282e71d1a025c06382290efe076c6a288a51b56228c25f92152a2207bc427934c81230b9c04b80c7045222940ed8adb012235141d187170c112b6e0128d8d23150e8e17380c7045222940ed8d4507461826007858721410e8e17380c703b635140488019045252649e080290746235446c832b0a2e145497d43a385ce0e8a25fc0331a0633421d1c0c70452076c6a288a50dd636ac1d188cf146246ec06381db049e2f7c51a43a3818e08a40ed8d45114a1bac6d597312d550b9e04b80c7045222940ed84bf11b2527430483a3004a13846bb8091001e50dc173871786a62b6a173c097018e08a4452860907461374270800f0dd612fcb9888d903b652746bb94371b56526431d8635004a0fec9848039070e07cc63682e68c13031c74044bf812e031c11488a50a220e8c3bf8771102a363414388d511da22d4b358097018e076c74643a38746440484c8400883f127c73c43a38a76213c87a8033214a1c5a0c1c12d05060c9c1ee40c7818e33dcb118f66818f28ec06380971479031e30883a311da2f8c304857b012e16a4803944d01fe04147768183083e031c6e48c44820f12fc07240c78c120e8c476857b0b5251340838105200e3bb45f180ff0306107c6f780c71a9e28da063d0070c1215ec2d4944d1dda031c06483a311da04145f180ff0306492404789f69bdf287cb0d89f5011e02cc6e4441f89020a5c9d843a383b637bc46a8615275e107c1d156478726517c12c54fb855a07e2a0cd54314d54d462c288a1113a54c44708255103a522c4588c1aa51b1f9488542e7856606b413e82e6a4f703dc1ca520783de4d327b0ca9d15421f2c551473b8baa176c0a9873b0d3214e43df4bc38b06003400588a70c0a124c2ea85db02a62f0a2c5cf611ec6023c04b8229114e53ec3c58db70b162ea430292070dc21fe4414871d044e5a8c23e93512601481e04b96629ec3023c7b1878b1b6e481c7b08a2ea40f229c3c5858b14693d8602b808f045228cc3238f60a06b07bc8284f638dbe126c07789870b0a58ea524ca49148a27747b18a129e470beca0c8f20975729ac52c96b514bd025e3c7809696e73c8c51848ebada628c204bd03511d6481c94688d5072e2eac04b88bb11720ccc5b991070c3a41c45098a45262a49ec4ee4f15806a00cc4294b7391d6025c5b94d5d94062f7c4ff4097ac8e2fbc47588d5025635741eb92070fe6025a5d5d64717de23ac46a812b1aba0f5c90387f31756025e45288a7049e3c5404b90132cf53c5644c8f14975723ac883964717de23ac46a83d7240e093cb50928d145a2eac5154fe79fce287ab3dc8a71d9223a451d882f1e15594e54286791525591e47588d0ac7718143be849b18aa1504981561b9a9e28424d0c525047a259c4d080310cfe13eab0bc7852e15584e23c8722ac0741c44fc55cf8c321afaac4c6192b11572636b8895032a1cc2790cf210e99538617c94e0ab8719cc50c537998ba1612980d30127b617542ee803526f156be302878919e2126c0b3853527b536e63c4969d112e226c40794df07b636e2ad3cd1d0d2d565e476973111aa0f6c14b5191869e4642ac0c6e503ad345e36f8d16aaf70b7c44355718102003a407c80f2e3d554e68e96caaa9b150434d54fb91de2efaa79c89711365922a75c8a70b0a494aa70c2f705f653cc9ae4db986aa36e2793c6e10fe23c9a170c4330872) (ReplayFast.packedGroup 6 0x2264248845e9c9741ac92985852991312e62587f90fe2392c3c48e8d120a36ac45d4e8d9b565b32725cc4b00a61fc43c4834f117623ec72b8d629ba35b344824dab869e5b12632d45714e9312e44d805321e21fec3f88c652456226cb4b94f3114e312c5ab82a311f6358e76495e2854710e415184329897229c1278c4b18cf229c5f94c65914e014c3f8834f049e2fcc625d199149e594cac94bf3a4522a5a5bbcb772a5d2e6e1f4843296ef49cc6258a58817711cc05d40539e1a2d0451587f100a628f451a912711ae381c9ff492f8f9228d44978a4096ab458c38b8b76925f408446346b9a98a1a5e6338fa08b13319462c42fb94221fe45208b4114561f24890425b8b8e232207ecc010cea235ca0d4053a122014a030c099187d014e07e805300c21fe43f8869f16821884878810f0f921a5c17d825b151a2a2c5428a470ec2209446f926f2282420cb2042fb94f6291453e858914e9096e3e487f10ff243c40878b4100a6018407e825b0d2e1a7c51f85e50aca2df435c8a4f1572235c8a0908305f51ae62f2856516fa1d844128b8518025c7442d814105322bd234bcac314f22ad45298a891fea23241d388c727d2198c17dc2fb1921096e3f8825b14790bee78b8d81125903f607e90f084b70bec34b40fd8b02096c34380fd0c7e13b476a469780c228e217dc0610ff21fc4029869f16821884878810f0f920bec53d8a4514fa1626567882510b6231c841946485f7014c3e487f10ff22d04878810f05f51036916957106550bee17d8a41147e20943b08eef11be2f448a090830e6642cc47042fb94aa295c3b0882511be3bbc5e888c922821cccb2b88e084a31d8488540fd80a601843fe8b4121e21fec3fc87f10f921b842c0825b0d0e57ec9a787b70c7e00e4563812702464d1c480825111360bec2068589039a03f42a292748b1306b4a8194fb27d653e2206c1c72bb10bee9a38901288a180c35f854501fa0d5c71942518b021a1c31f869717e642ac30185d50d7e151425894d906ae03f6a62960121a227e4527882527a101863fc87f116821b8403080fd09d61edc3d8825105f50f7e2c0892e85f700e40f987c92682226c0d681cd038e5ca4a80425181fa1ec403087fd21e21b840b7868b269e22649a0819d0ee631a43a684a5094e1afa07ec0610ffa2d0437080fd04a21f1c7d182fb006a1a2472593b285f700e4ac6934084a3211c7bb803881fb09442e24061a12210343fe85892bf643c407e80530c861ec43f88b410ff61b843b980fd0b1218fc34580390d0e19b417d889b07be020403080b1288a3a5a1efc3df0ea207c47a394c52a6a53fc23085650bca2fc404c898f00c10f7e2428a31145e024c51f42fb807216244518d6923aa0bec24294c52a6a53fc049c5650bca16ea029c7fd168243c43fc86e1012600242c480fd0c7e3ffc11488a51ac6228c8dd805311f61ae41ef812e81271ff43708093001e161c93684ed29c63ffc11488a50ee20e1c2e24093968243c43fd8b5501260be40e6922b06aa0d3c1fd8b9b045202346714b9b839a0be437088a5168a1dc47568dab1ece02bc62c816f02ad2d563fe8b4121e21fec3708ac701f2338c11488a50ee25c9c451863b1d1a211c9ef8b54812743c43708093113215ec11487711ece190427587b11a5e03bc6e88617033a00e4634816f17353d9e34586890c6a3a3601c93c50b89024e3fe90f10c8657ec9a787b10072374411496050126338a6e8c1f32e55024e774809296833a3487880ff168219b47914b41968237427b1c13520552d06ab18b4116993c8e27687b716362f6c1ca4f0d8ff22902746d0f101fe54749fa87f9072e1f24a914e818aca17945be4e6d91b21c94351c3970d45392623991649c1f05f4ae74c598072211c62c44db8bfe136a6f7c8931b9317bc2cd4d898936181c1b0955e8b1f223c463858f0e0535de0ea80d885470a8c9fe40b78bd2342405b4d4b823204845ae4cf7833a07da668c03328b533361148985188a11ec9d74c67a0ae241262ac02b005a20ea622c6150122401c044893a981f22949414beb8efa3b3c4c380a5814a429239bd0a50e6e0294a334be387a210ba5eec155169d24660478918964b18448dc4ae782c61aaa56dc27f25fd24662fd88a71eb222fc38bc3591209040e38b8611020521ce44f8d4b21491d265a387508cd3276c50883371459040e38b8ae70efe229404883a322c622e41ac81030e9221cc4828ce30cd251ca439c84510862f723a4c1030efe229445c809122c60d6448c890510e221cc10e8749099521ce3bf87170206229445c809122c60d6448c890510e24e344398b470ea62c942bd88a315b6003c2d484ab27dd2c963bf87170206229445c809122c60d644828871271a2d1c2bd866d02aa053c74b94031669246608187170efe229445c83a315ce338ca3988f71dda568ca6941038e2e458c1ac809107461dfc45288b90af62c945f1803917ba261c3a7874d03de086424a800f0206246434594d09233003c45c8091148224145f584a5110e1f2487591d31c1e499412792ab123239b25f5c00f0af616bc02988a297c712643a8821d0996154c2aa890497bb2f7401c4b258e2e1dfc45288b922c60d6419983a315ce15ec048803703e2454c9fd934d113e42945f58a41120a340c1698b2507f62f8c15984ab2421)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aa2a43c2b12a9551e63ee9272a8c70be4a29544b8ca22f2a90bc07313d5468eafe8a10a0b33cec50a4ba9946e28ec5d488f9269a23e451c90590ebe27dc30894b4a0b341648aecb2513ed4166308915d069e4f8c5084ba9946e28ec3668db51d6a2ea482c91a300320d7c18c878f0c22485c381846121ce16a290bc70308c2485a8d1d46320b328ec3c7861118e622fc4608a39114e468a5d4ca3728962ea44fb875f20b12ea6a258759147618446398ba9118228e48d1ca3111ee20bc8d1544b9b6a28dca2594639d6a0d4c508945795d628b2a25c35f13ee1d7c18c8a389b6b3ad451d878f2de628b4a2b88f7146a512c61b8db51462565478554578c2a2304a25c35515d62842999c671035531263c7855f0c2e223446093331c6119ee2b6867b013a16f2020c6510081311e2498497002e178462380e301ca11540b98c48a84714fc429514587de53f26a5c0250aba43025aed62b177a2d7433b92ff125a19844d2914496bb360c1b7cefd0d5504ce337864b119609cc2f4856d0b7a352c5ae88950c5a04cc0238c9106de508a99bc8fd05ba4cdaa0dc7db1b7e31c48598b86a66f157c99b4e0b8cae382aa01c8fd02fa19b45ed8bd6a7ff155401c4fdd9fba135a9fecb4717fe1d429fdc8851c76214a8cec8fd168e46745a3803905aa22122edc8a915ba176a9c1c1c5270502964548add28ce175405380a523bd2b76454889d15ba1612845c49f094222a484553ef968e221a945c68325154fae16d8028a7af1de42aa8882a2d71a94353850502bd2fde5fb883722d505ae09a816aa7671dd4009539f9f9e1fdc7d1529f8cfe4a7a9bec17d11fa2f5a9b4c3af22f1446e37e911aa1fb44c42cc8fc121f9458e45286051f72126c47d930100320d648b1461b8c3630728bac60d22e94d9e3368d368ee31dc4308847f0992133424c8b90976b18345da5351849e3934528534f9d06003a9a6c61119d535c60ce81d6930f1df42c08986988b186c61c4bd98d022f625afc49b0b021a1caaf47838f062d7a5c8c47f2dce15846098725004e56025b8d37b1ae10b8e371800e843717ec453821b16e236843c88b9105c52b6e30a88be87bb1854aff835d012231144c2900715e2060c1ee803d15b54d1e33895c69edb06d47b690b6a64f04fc76e452d8a5a0a444965097a86e0cba6cec605114e2e9c00c8fb919e21df424d84c92602425c35a85792b8900b62b3862d0c563674078802d09ad3abe75781cd0109427e34780a7213d4c8e332903aa61b198cb43948ca6134a1c96c8c910f3e454447052ffa29a58ac4b452fb8fc20eac0de90c315ed36061f78d80a55720b4941c3ed11c149d633b81350d4d01060209176a4db0bbc03683129edb223c4498f6c88cb3f643828703036a1192932ca37249b1d9c51e522388e216a2908c6e90dd656b2903d0f1179d474e8e98028a3ff17e456651e387ca432a8e9d39f00fd46fe30785ad249601fa8ccc0851145118e7c8846283ff007c0ff4881ade622025bbc8c316ed25f6461897ca2cb1b2ca3c4cfb8b1a33ea885c8ad01d9233632d88cc9fff1d9c8ff4c4b810a3ffa59ac337290d05762bd815c854b0a94acc4ae59bee2cd22f8c5f12bc11d6e3ad96d88b0f0be462545838b064da22bfc58715c90436b2d8090812b4d5404840858afa0252007c085001d03ee07d800e81eb03d4007407b80f6003a02fc05f001d016602c800e80ab015400740958afe003a028c051001d016e02d800e807700ec007400b80160252085c00b021502be00580ae8013002408650df8012042a055c009015502ce00480b2a14b27844f2917913e53dae32889fc9dd3125c30385dc9b6f43c476247198e3213125f1c34b17c514062b3864f0a02166261dc0891875319e044860f1875020602987f101023d9a5dbc82514ff1c44519486ba4b629fa12dca9b282502063fc808107061fc412d83591cad096e48290de81030e0c3c5808121e21fe43f887c9176e319c45085851482096c12a886b26a1319e1c1878b0ff21fc45db8db7114e2f0c669961101020e0c453878b1b6e2f0c66987f1176e319a669cb1b1a61319e508824f214a334c5154b8387064f3c77441238256048c9fa43838fe2014c04083831706319c3c494c9114e181472b88b9082a567c2108dbb0b0a442a633c78911f6185c5db88b918ce3dac87acbd3170a2a125c1c0530fe22e0c30b86051ac52e0e87a878907d20e0c04087f12216542c44d90f10ff61b849db8dbb071e3d1c07d8b82a2171e2437089d51172108447d959f1b7634c4b678b1aa1eb1e2487a83e90706020402990f10fe21b8444c910b176e181472b8585117210846dd959ea21722649ee91e30f1234747a38473001e017c88086171ac544063c489d5117210ac210812ea1eb0e0c3c4937b0c2211fc77493dd0af2006487350a59f6a23821c1c7f10f9228f451c8a2d104a0e0c4fb486b87d221ac69150a184a60aca251c00d0945426607b9562a04349340574fa18112185406f4c4b839a06b2040c0810dc2312c3fd922f00a61fc424894eb1ecf28cc786d5e31d1b19e451848b78d7e22dc3614e5597e6392e5c28a3889230bdc3708255039a36eca5e945a81031b8462582f72c921fecb7e922f0ffa43c43f89735069e3954b4b906b06561c6c1518081158e23ec0078393071e1edc1f48d651c96) (ReplayFast.packedGroup 6 0x12fcaa990f11e8e3ce423984a719a603ec45c92cb28f64402248d07116aa46ea0d3c789070612fa077c0ef034e04343c48a1106be3cec51581db092212fc04088a51ba2303a25fc6e1097d124608680ef034e0d7c2488617259622ca077c0ef2a223b1c077810d034e00642a1886d116729049548a3c90db229c3c486df1ea9150e2a18e8d1465150e0778e92892324147af974e81df1e2408681a700321b842a188a50e8603bc48295af117222ec436849114562cc4aa98f39092a129c34b805f0e3a1c84878832128be0e3c097814718b121b637080532e1a385a248cec91d2903be3c485430e862294370849110da073438f8ead21e231640b788b318da03ba459c7890dc207343908a2b114a5b342528cad116d21b63c484910a861d0c3708e171e72126c518824f165d1a5e37083252ae243c438f44918f12069c00c86170d72150c45286e1166248bc2488f39092a017c34b46b98ab211f426646978e8648bca2f838f03ea0fa45cc93408a871b841c187890e3e1c740ea81cd0a8611f4014847311625b1491780fb1a19150e1148fb728d1069e0868789019e1b840d38381070608a438f871d08fa11ccb7e8b112d46474401b8fb6834f043406786e10f1221b44528697034e154c1be8b6d0932211c2a141a790da043445988a5019e1b843c481a71a5e3d14a8586e103b6554c7db916903e9069e4368789021a033c4598697034e125445286e10c3a2074424803902e61ae40ed8cd31a3a01547a3932f0956037a0d3c8a50dc23ce43a980ef2c32069c39e8f7728a522ce06786e10f12229c7af890517d6126c84f8847282921b608680cf0dc21e241c18229097f21b438f410d8f1212fc08688b32b261b8441487f910db273438e886d0f8922ce3c488ed16ea242a086c4bf021a534a25fc78900ae12fc9498090897f015c3c48e31097e225c5d6880faa22597a25fc789101e537c1ed84bf00ae1c84239943706520d3c127832f2ae238c46dc80192b2e235445995a72b5e54c225fcbf32d12565c3c480571c6236e400c84bf114e1814249930097e7015c3c4880f1c620734a6f83db286e55c4ab281cd00ae565c25f88a70b0a228a25fc24f097e2fca718c6e110521fe4b51871d1f6e11f4239803723a22c4270bc229242a2d123a1d037286d0c8e2bc88a70e860c8c92941cb839600a26d5c6e72ab5352e3fd90f116ae33aeab89564986b01fc2d64b5591f641c2588c7c10f8a14ec277490b92165cc48dd80db162208a45b895be9623036c51e91bb081e28cc30b95a31171274e3a981a51e410ab61c68d3d28b60ab43a7490b81b6242c30b96c716aa15648dd88b913a656fc44d950b2cf24ebc40a827b1a4654c24e9c0db0706033c50896692a11242e5aa85590c2e230406d91bb1172456444b889b114e47044e98b71070608a440b8dab1caa09ec143890a93a71f24408881b00460a1413d8287065e30d41c68d3d28b60e4ca5e89d300660144588810a986b28acb08927328312d5630b86bd0c2e33acaf280db8f1e23dc2af8e1701b6009c28b8f2e81b7385c6a58b550c2e1e3c47b88c10abe404c35e80db02e605e476191930072113c61a88130905385e47b855f0c2e1e3c4608b5521d2036c3634d4b96aa185c3c788f71182157c88388991a9616bc06b90e89a9723dc88388990f1e3d648ba8b550c2e23042af8d4b2326035c9fc4dbd806e00cc34e4d4ba1b600dc29f940e96ab157c47b878f0c2e00648c984cd089e352c5aa848322ea3d647184b5591ee1e3c30b87831c2e4562067c0cf0b1a2d54a888dbd14663b1e51681db198a28aa6dec58d0f12415c9ee8cf90452229c5478ec729051ae6b048a2a819f290435c8dbd145e28ec8cb835d212228f43c48cf92a2227dc5198a2d293228e436f80ce9b7b552c53846b9aa221a7caa586b91b792d56a888a4116aa5664ad1c8a70e21566651e861d20ee4f749544b55aa2218743c486df2596033e06787108d731874456822903b60e045aa86b89dd3563451a40cf914a126c7aa9319019e0df47745593946a0244519958daa2234b2aa5d37b16e2552c9ee890486a70d4c729554b96e2465c482834f06b20064298409d813a026c5715535914a4d043088acd08fe02140ce8c68aa57003c1955523913e1bac374800f2da92bee44e85850e9a1d3c2508afaaa23544451e54178dd21bac007415b87de056ca0b5511904228eaa83c399080d297652e864b14d553fe51e8a3b1a1628e2a7ec83d0f8153e62338706a9e755c4a944b27964e517c31f86430a7200e2593c105164d52c601b81ed296153ae4109236a0ff0ed483f90c2a5e70f4c80ec2a30651398e1a68e6298c30fb476c47b9a53e24b48a8901c88b73bb43dc432d88b60cb25c8c07900023182298c47f0f12184426684c90a622e425f5c77d180a22745f5445b88b650da171c6e505c5292624d8a4898ef009c40692f294931b7c45487730ea63c840d281a729c6292457485df215602ac0a89071072a28aa524d4e30dbe22a43b987531e42069c0d28c7706fa4ceca308bdd26061a3c0a785f920e20e545248a4aa9c722a47678607014e4cecaaf54d98dd6228aa69d07103b628aa403c7210e4a1b943718813100e0f0407d9646a9a3194451752a9945a27dc51c8a3b2a8a4aa239bc89d0e6d52d613d8390a93b195c49254998f9a)) (q (ReplayFast.packedGroup 6 0x68e1d282eb066a189430688810622018c3c88625034623ec45b877706062efc86848b78c4a068c47d83350eee183445b88bd06b23cea45bc77711862294adf48818c4a068c47d83350eee18344618333117a2294adf88fb16e1068e3bb83350c4a18340d183a50606299c8908df50fba1f245328a6124961b8444083331e761e2c729871f113219a40e38c3491030c0c5ad81af0e3e1e2c82c4777834628b431283350c1a0e94175830323725bcc3bb831100c639ac30687830f2322642d647778606468c4fb4625946a189419a81a3074a230c1758e0d2242232c3e4850b0eee1bcc3c881af04e235ac793892912aa01140fe8b25038229740c6906528991e463bb83a5066a356c19991968eef28dc1d28b8114660e94312833505d615ec3bb8f3706291dde19a81a30376457451646258c4a567451e46fb805603ca312ca371186552c19ac3a505d60c0c19a8229114a189437d8a2f0eee3fb454e86df22421f247d981af062a4f7459647778df61894ace879111f21becace87910de60cd411483a511861ddc37396828f23230c9dd8d128eef0cd4114959d0eee1bcc37d88a5074a230c1b491212d061f2441e939f0f811dde3bb8a3c8df7189419a8ba30451189619a822903460e9446182eb06060da45d58a590c4a5674533877711ee185c46083330622397403989fb0df6277a312c229114a1c9c1d28a611e121b7c89087c90e3e06bc6ad83332d990cd65198a2f074a45e20d1c2eb15d60fac64187c92b82309411b83350c4a1bcc75a88b711ca068c53a82290d962fcc53741a385d6320c57587c907d6570411b83350c4a1bcc75a88b718de309408a850b208a0c0c1b481a30c421e447f9869f2c051e461f58aeb0c4a1bcc75a81a305d615eca0387c92b8208dc19a88e5074a1e444408611117e16b41998dde91031e442bd83a505d6225c45387c1273a1a2c30885ad00c622044da41a385d6320c57587c907d6570411b83350c4a1bcc75a88e5184a100c1d281a3121e225c44c87c10f8a20fc7db85a90b62185403189b5adda0c420d1c6f305d60c0c1b481a3181e3c02487c33506d21e4410d93c311ee2dfa45bc403074a0bac2c68fed121e45e445b822911cb1b9ca7e48b7874a230c0d18a8f0f2e4292312c33510aa320c1f58c25022a2bac28587c905d64114461862516b624a40d789c70fd61e6475a8f83116e16341148c7118c922de575833510aa0bac1f590451906142c61281150c4a24a44e387eb16b657043d18955031a07040fe8021136a320c1f58c25022a2bac28582eb008a225434f86290ccd18969898c8315d61f2419a8625066e0ccc17583a506d21e444ed8797145e28dc51a8adb0c2a409c44c8a3317d616b2312c3371186163498989db0f2e4d9219acc8307d6309408a8aeb0a1657041759045074a0cd401f8929124a32444aa8967127a250c51e8aed0c4a356c19b807928961644079802b03322252312c18d0382320c08a830306d207f4b0093711dc200ac41680f30c4a239219ac311062a0cd40c68a3d12522bb445b4c0f8d962fce314889497d7018c18a81af1f661c9437096228df71dfc3cb8cf92975064637d8190975b11047c94b998cae232a5bad14b0b3d2db623892ad0b5d2d5673f800e95232a4438e4307860e37ba591c10516452d163bd801296631bb427694ab2a192cbe3098e62962334dc5bd815301552a6e6939528952f1c74a12881695271dcc0094a918dc6115253fc08d052d148e24585230a5218aa411c6d105e30bc444a45478a8e208c7ff48b792aa070235dc915124a2524488843f229518d690a812d24a213b4a94461d820a1a2c5ce44bf801a1bbc58844918fb2506a141c2832179061e12d81a7092224140c3861d1f7212fcaf1461d830e1244764861d0efa578a30ec18709223b24af1818709223b2412d8e971d26229476486e724a6518c62886e70e861d343a7849500be07d4a2f8253078e2c5a0c3c25b092224140d3822903b622943be83810e863ee41fd8ec7103a54443738e170e9e2d1481081a503e64f7c3e08c5909ca18ec31a881b02ae008c0c34491947a12440d383811b3a006412d877d23761d0c45286170c3a2074a8886e70e9e22dc0ed8e1707f62d1481081f327be31641f0863b0c6a133435d8156916f069c5208a2f146622ce92d886d8fba28da30ec491034e0e046ce825b0a873b1c53f4491834e56fa12dc1a704b623ec5d18c192b7d096e0d384910efa08a4b4494950b2e12fc12d8a3d1a22300455444bfa92a2a444598671153642c45494491869e2e2c24888a50452358a248c1a72d1256fc1a78b8b1ef2069c3a186e7069e22fc30e85e12d122e2ca60881d0e9e4ad4b058e1700c6165c5178ccb1461069e3c480ef034e12441a78e57097e21b42a1870f8c2e1c3a436c0ef09220d3c72b84bf034e22da25fc789092203bc1a7922d1cae08a45d18f39090a28c451a9321145d12460778491021a069c067801901de12fc43688b797465d3a25fc0ef097e23ec0d395110152237a459ca970ce22a8a2a1cec9290512fe7af8f66834f03bc25f81a7092308a40ed84911455069e07781a7097f1b843c4834f245a12fc1c1871f0e3a075423e847329c22d5c6758028897f1e241a7922d0e864b2c79c8495094e352c69441a7834e03bc82b88a50dc21e248b184911456) (ReplayFast.packedGroup 6 0x3ce37080531526304a076c2d7005103ae305889917d101e65f4802880cb03fc593404b8e3e071c0e88c4a808b0424409404388c216ca015c60b23d900060008947074a00ac46583032d923b340228079121d00061d281a30056232c0fe800115aa26e2000d121074a232c285806504e20bac48a862512920002015c1990096010c03283a52242232c138850b01e603b4ae0818d005607f40dd91eb0f46019489083a51196142c1388c9105d60c0c075889520e23d5c4b2402ba2420e94465850b00ca09c449282eb0c4a1ddc015889481db019489083a51196142c1388043009603cc48a8977127e068c05a840305d603b43128349062222542c8968e81e7068c0cc8ac1074a230c175830306d2043c330811513722a941bb833311fa05f41f493608097100c1d282eb11960fc40258661022a26e41bb83e90df5012e89083a51196142c032827105d624544a48197008a07f43128001912a0cec0158001031a0dd41bc83f301e500ae032912104e20e94465850b1252259c4928953122a252417581c1194257a402580f3005604e452e419780ca44841d288cb0a1609c464883f100860bac181869f11fa05f403c862504ce22547658bd707d25704612818d0c523d5c7f9404380ca06640d183a505d6010c56089ef032e4484465833b067e44d47028fb104e2142c48a89250f223fca021c975128e01140fe804306760e9446188cb0b2e163402281fd2242142c032827105d62794547833f1c0a3ec448a89250f2328044a4895319422cb2021c9750346251c02283a5119644843e48065035e18845a280430de61c942308a990f2201140fe9121074a232c285806504e20bac53889e114de383419f8fb12e2e24544a98949165b07047039220808718844a383a512ea232c89080651d6a1e640218d9f0e0229bc54cc65b183e279a537c3a513c20cfc7d88a00808725d48908eb50f3218844a3804503fa0e94465850b00ca09c4175858d2baa0c444dc89151252189449f8967112a2e440218a01a2420e94465850b00ca09c40cc82eb067e381448a89291fe647ac4a48967036a57a470380f292eb068c4ba8a3e936b1f2499b49758d3e0e9446580792baa243e4dc826785d601941d288cb2242142c312889504e21a7c188859106763fca03cc065224209c41d288cb0a1606641758b3b22160cf46128311137247ac133859100f10cee032912104e20e94465850b0eee527218ad5150e4901e63148ff280cb0bac1d283151ab6066489088cb0a16047c03286f3067601e448a91eb129224fc4a3833f112a1e8c1ba8379027200fc48780f2928f068c51f4267a242068c175889501da1e8cae0407985d60e9418a88cb023e44846ad81a304ce41141bc8139007e01e4328925f01e6251c4ba8a0107d626d2500c2eb074a232c82280790cb60fa41f88d5b192a1bee1818a011d9501e617583a5062a44841338379007e411409c83e91196047c1f88d5b06061bec64a833f1d9601e449c894301e62e04500ca35145a4df4aea46fb83461bec53d49b581da0d2237dc3f122421f2403281a30fb641f455e433b80ca0bac1d283151196047c89087c907e2356c0d1859100861bec3ed8267208a0de409c862901e6251c49e8079067e0cec55e8a7b153228343708b4518251bee02185910ac6047c2858063122a24fc03c833f1f0a29ea032c2eb074a0c54465811f1ab6068c032859100861bec03c833f147d1bee1d288cb2242142c1758939127e250c48a8267208a0de41f9862901e5019617583a5062a232c08f91210a16356c0d188950df60cfc0328aaf221e4cfa37dc2eb22423ad43cc83a5062a1bec51b490fa2f201e237dc3a51196047c890850b05d642ec85b89151252252449f8967172257a432886fa87e328f40ccc1a3074a230c175830306d2215489088cb1bea45243e4850b0fba06642c683f10cae26d46ad8315122a24a449f896717220cfc19d9421155e243c50649b587e20e9442a8df52292232c890850b0cae24a44b389b50c5225541758895032e06421f8c1990b1a0e9446591210a1645241818a0107e207f419e90711372259634f8ff287e328041f891210fba0e9446591491bea2592500c3690606230c0d1885522421f243ee819928422abca62890f8dc228020ccc1a3165a215453d8ad912c2250c942890f074a232c89082eb032e29bc0cc8314965b243c42a91210fba45241d28df511960fc40cb896594de0454a6389b5031a45b44b24a6fa2421f741d288cb0a1645246fa82eb122a24a4312894912aa259c44a81c1136a012c0c695f48df74a141d288cb22420bac2c8806d112a03cc09c86fa87e30e9446591210a1645246fa82eb1ab60c5419f811f122a24a44a4893f12ce2e440ccc59100da225437d83f107e60664b6b46fbab82309437d8198921f0e940d188551196448428591491bea0bac31091790cae478448a8929124a24fc4b381970eee356c18a833f17211dde1d288cb0cae448428582eb0eee243a52ecee12b8126d61d282eb06ee531c14a8ee0921f189444a46db94f21f7453940eb874a448446586572e2e142c1d282eb01d61ddc44a40eb8db61f6c07548c18d962a0a45bc65114e522063c3923a8f231e1c80540eb9ea61e8c07547778c5215d40c694c681d703ac1bc462584e250340c8437d86fa2f7219ac3591ca5))) (q (q (ReplayFast.packedGroup 6 0x191c6e440538bde28ba009c40300a6016c51a80130c26181c5178107146221bc05b8a410516202c51e401397ba016c0298069069a100c1409079002602ec51982e1101622b451a952d145e17bc05a8a4126ca32ac4658fbb0f920cac031859b0b4257dc2308509063648b4548431b84e6215451b8eb5032e28e47ae8b5d026a51b2170c34d115a28f414588ff20390a2e1a68c5b0652021c0d793bf146e347c49d8a3a8177016c51a805320f228bc2f7834d0c8e159c2cd82e11482018c62d40138502100c0bb80bb1482004c51e8d8b17de236a009c053069a02ec5208c5b00c6016c51a828120f228bc2f7801306da28ca009cbdd00a60a041a680bb14820ca40d78c5b01a205c40bb8013051628e49df8a371356109c812428b802601a41a68c3d1aee06bc1454013835e01a41a688ad00262a4c61e828b946e4b1468f8a3b15e24dac71c90d4817705c40ac805b146a014c1409079145e17bc1a680b5115a461c353866d10de0a2c51e82e11466160405d8d3500250b8697791768177014c83c805b146a28bc92a8a3b230e0d346888a37245a02ea145c5ef0d4e1ab428f8545115a21540208a332a5a19dc65588cb254a09cc2a689a5134e24b4585828b023a00e42d0849725f10a065ab810701161062083c3d31482016c1cb93651195016e029817d0c32016c083831d20f1041e02d8bdd020e23f451e876d00a618645c88a4102fa100c5178281063628cc6e28b5705c228c434086831c1e15142a98f1b124e24b44c18ad914560fd459188e11c9a00e440e8a3b07ee3174a8e42e182fa18646e28b5717222d7c17095be863728bc08388fd147a014c30c8b911482194418d84b79a2228da18ecdc516ad0c6e02d80530c322e445208cdf05c318640be834d065207546e29444850328bc08388fd147a014c30c8b91148202d4140831b05c228ca18dc10711fa28f430c8b5f180228e205dc32b01761152170c2e11479016e08388fd147a014c30c8b91148202d4336805b145e0a043438a3305c319441708a3706362d5c46f847d104a2a6451c431b869a0ca419581d5039a51142c2845508fa1b8c249845f09c6551446342e18ca23442140ca2f146257dc5478c011d0234249458384820f18640be810723da28f202dc17d27ee022c59781532e824fe4059805a820f2154083834d0c3205f4034828116ae1564363428197560a8c17084332ac2055401c85330d8d041e029861902fa01a41a686c50fda15645ab901c80a70d24517943708760bdc51582e90e76014c51a91870bde2f5cafb86071b5a421c336903e80a705f430c91ed02fa01a417b8a2b0e762f745f5834d147a014c08387430ee628dc3ee8281103a0c6c77782b51a7d0c6e3ee913a8543498c51d4281947a01a43a18773146e1f74a1b849505f2226c450889f069a1d5c0fa82a728520a843e0842f14762d5c36688210f4e11bc26794aa820f230cadf8053147a50dc44f88ad08e61c740098fa71465014e30c817d118650dc450889f00d20d340298b57079e0c6c18e846f0a220a04073845f2b7e12dc3904053947a230ca1b82f700d222b408382812b7e3e9c519805309c200946a24281a86e228444f87430ee6206c23791ee820f0d34034817d0c32230ca1b82f905ee226c450889f050210bc1f494ad2852234c239844f2b7e1d5c3a19487020d234e51e88c31c96125496094ab0eae1ec4408473b869228bc034834d14820f4c39d8a3502fa23d4b2588d2869350dc450861306911cee5ee8a4100d22fac17b8a2b286e226c17488a1113e16347038b0f0e4e1d0c24a87730ef228dc9b98a3d224e235c49b89990e7622542b395f71466181c6d68d8909da518457895ec8e771a7c21d888f0d9a489451d8a3115e2181c39d803d16612c3e703869f286e10ec17488ad14724fa45de893713322c3c3658bf3146e1e1400980a92bc52c3e44a85650ad6122c5874bf385ee1b2c3698a3706ea28ea5f5c7590eca1d0c51c4bdd80d227da5ebc65b0b32445c84388c7119614241398fa891a7234c5d5c43905020b821a4c08b0691014e239889f15261c740298a96972305f4034834d11ea47b4979440da86e10325c0c16d01062dfe07a812e96e31cf43a94b5b89361e0456e8ae8968b1e0424d860701492cee3be905722c52cb640e8166964f1c84392889f0dca1b8c4099571065d2c5e1a587910f0e074c5ab88051c4516be23f82e30b5d0f8e58b825507c5020647b86e101025ac444185571f6e1efa56ac461191102f644e86e50dc602f254cc7730dbe22a424d8c050ea6130c634819d0a6a16149814a8f945e17945184a6fa42a3b54a944a5dab862872500c255049a37dc07b84e3005127963c9923a937305c49978c3e884b10944bbc233046a07bc9c3463790de18da4bac6631db9005683680148203161445481010bbd25962c289478936538a49fcc851191243e44e8585033a1c7a3d1c5b1090211e487190968e2b0b7438a47918f1a074c194889f0eef3134a1b471586ae4bf237dc0fb005118a62cb95688c4b1e1c6084597a5a6071404245918ce2520a1f8c773269a54d44328f1c874b2d1c0b343798d1e4d8a1bbc7f111c90dd64148e311fa61c521a4c4710b5d0cee5e882c484cf1b84b8f41d1a86e21420ccd07503c6302c295848a832f1b9c88c4115a2fe1a9a084c34b1851) (ReplayFast.packedGroup 6 0x337e482934c99b71b9c6dd8f21010a1254aac4cd390562b825cac06506b22e5240bd4250e3a13346698c79102d334e38e84cd09921fec7b24ccb85ee44e206fc173265e037a65cd2df0b6132a62968c9099433f8469b8b7b0ef2210c82d4c9ba11a32a24c5c98b15c1321633686411d9131be0aa931e986b11fc8738acc938f18541aa8c348fdf24a44e387ee98cb1f2c530441b8c220d2420d4c4d8af2417a625c6e1240d312617c94d8987b003c2d64c258dce309261ac08b248e475c0424c25908e1f1a60fc8ef06bd30667228af0981f4cbca944bf3855a095413d881497d75584b394bdd81160d4473d4b038dd252aa404c8091605165e4508596865b022c1a881d306592cbe2408b2e97af0194306878297ab008cb82827d16a12ede3c2900a975702240974b9d82a631ea5cdca9d13d239bc6704b918c2616ca5bbc76116ee209493788de96ef330c3b08b77170a050457088251d1e49c446488c70242099427e8b0a96ef20945e894dc96bf20945e8885c96831b8c372845496634f3c7c24b2f900a1c92116c1c305ae08b2592c1c502112c8e4f585ed150918d64f485ed15051876917945e822318d40828033022251845ce41118222003408280330c3a2c8c68c461d8c3a044443788df03563a4c40e8ae59136227c24a8e9e8c6b04442bd8e8487cf3ad44634111820a2e741f38b1b0af605540a9863502210f9e2bd8b1b006a5b8c0aa811109e200940828ae5289a387c2d885a9164a0e5c1f3810517aa290475a88c8964b184c96f43e7820a00d42bd8b2507ce2c6c5af8395112e2e7408881530c6a13c45728511033e3eca31ac105071e434c27295630c6a00a21f3c3e7168201721f3c4790dc600345988b25020a00cc68c82f7165e0f9c5ce4b2fa84a4ecc59743e7801a00cc2bd8259022216c488884e1275e04b49db83e696630414019857b00ca5b2c5988b9d022205545ae85b116be1384276802904b204b48884b5fad96334c5724b5d8af611e4669944c96630194082857b166211e458d8cd32a3e434a598c57b00ca5b2c0828b2521a6227c17b94250f162cbeb0a8723050e52d2592c105164705545ce4a6fabaa0c3a485c7db0fb23242460cecb147d229eaa581a6914b0eb488647979bca29d2394c8c115091c3e8c58f35200d09de93f8a308103595452f40659e1602045208097147a20940328a2b04ee02546c843dd945602546c78097142219241ee8f2484ef02045208097114e28c45198679114a578a032cf0b114e28c40408a41012e28f43878277079a226c44c80648e1f02045208097147a229c785870f176e025c4528899112e02445788d0e8e1f02045208097147a3c2c4538bb701221394988802884ef42bc51940819132020448582770e1e3edc983470f8e5228d4453879701021c3c51e8ba91462225c5378cb91d4d29be48580810e1e28f43cb8ba914de28ac5918253007209541268729146a09dc519864b113603dc4658397071e359451683af142202348e74b239136225c3e287c71c364a0493d939c94df1ca43cb80810e1e28f45d488a710de339c5168b251136225c838973518a23a9a13bc729146a229c5188cb9165e1e5c040870f147a2ea439488a710de226c44b87c10f7e13942768a6f00523e6413b8279049a28ac591832f20e22c9474b4b239456003c0d18a1094df02043878a3d0f2e2ea444b8b2f0f7e13b43e0890b0e52229c5378b23145529be44d889727c2095466d808314dd2cbe485879701021c3c51e8ba90e52229c43788991c364fb45918a2b01fe3c8a591c729114e21bc3878a3d0102226c6738a2d164a5cd4838490b81021c3c51e87971752226444b883f121658d475f84eb0c8618443aa490b81021c3c51e8797175220fc3948a35112e28cc325890b0f7e1f24463490b8e5228d4519864b114e2dcc43784cf0c551e5e9bd80808e5302049bd87290e1e28f447b80810c1a22645d48e1b0b5a04a480947298e1e28f447b88a7114a1e5c624470f8102230c785885526f656f2040c8a714623c2c4528229146602042f3d0af1479020645388a5045228c45198679145e326c785870f1422020451b85e71fea242c51a8fed11c63424394828a921728bc1148a3311ee1e5c92d87c918911e5e3cb96f301b5179e3c785e30bce28d44ed88f70f2e5bcc48540818f1e22941148a2f146619444538a31146619e478588a51c5a36fc40e8a3b2d6202042308d7514691c3e3c788a7114a08a45188a330cf228bc328889b112e1c3c5168ce714562cbc5918a372c2e5924b7e80db13b633bc51a4b2f8bc6179c51a89db11ee5b1a591cf0b0e1e28b445388a5045228bc5198c9b161f28c4394cff50cf238b46df8d09253e24dc4d1904d0d9619e43288729090e496426b862a8e1f1e3c45388a5045228c45198679145e194464d8f0b11f25bcc387834f19f62c3c51b86cb28e92c3e47c878f069e226c44b96172e1e2d5c01488e32aca04a45cd4a93877a372a548cb77118d26fe30c921c930738f461648d3812628c2456d37924a516263c086e70b111fb637486eb26691cee1a58790884f05f430391ec88331d9455a436d8c0e3b5c24d89bf241a519a1a6c037295a3d6a18ed15f15110c6e6848d83203d0a062f2828085c32a348988a7c85174a2c6184281a2524e5a083d685017715ec519405b8ace)) (q (ReplayFast.packedGroup 6 0xff425f8ba12cf912fe34c89bb0bb10e262bc845b0b590d6632f92ce81b73424618404b945a0d6406d804b07110d6602583590c1a230cadf83df80ca46da025c35907be12fc3c58b830dc2012a25fc35917ae28f49b88a3a87bf0d645eb8f3b145612dc1ef8a38896f183403294730af62d7492596cb2aad0f7e1ac8bd70c1a3cec515830300ca230c9258b1b147a27dc41287632932336451d87c90dc2466412a84bf0f82393c69e4383a53e3fc4496435980b228ba17dca2300e627b20fcc6790d9643fc7ae82f5239218ac2438fdc83ef0b0494641a584a63bea0c3c00b1a4d0166461858d00b2019430b81a513aa1e0c0d3864d030e07dc519822907be150c36f8065103a544478282fb04263eca0fbc8c300b2185c0d2864d00ca1e0c2c68187142207d69b48a2c834b016403291091186163402c8617030e2844461858d00b2185c0c381a503ea171c51580652a1241dc4ed82eb00e619a418841f59186163402c8617030e069447d89c92a1246ec99641a580b216340d281db146622cc51e418780ca2e9c0c341a580ca44220c2c1f703f253ec1578c5c82275af49fa40f78ce2238c6848bbd0c5a04e461840af88c24b9a02fc03f022603c202cca350b1a06941148a330ce2016474a8a2b00b206140d281f50b1a08a4519917900be01941ac8c371421017e2c681a5045228cc51a9179072e017c32d83e700b219c4b728a1111c65ba417b83e91a460e3c12696bd239d016602f858d034a08a425b8695146a06140fa878f146619c432d806516de23e4b79907128fe28ac46f88e3103a0fa479982db05aa231c8bc87c9072e220c02c855b0aaa10a48fe803880b3231c1f387c91b76220c2ad8555005200e407b8157071e02bc02c405f946a06140d281f50f1e16341148a331186019402f864d16de23e45df8c1d070628aa20ec07300810e0e2f086710cb6237c471881d07d23ccc16d82d5083a37341c187c91b8d0e0e974888280bf28d40c281a503ea1e3c2c68229146619c4b728a1100be3a5c46f88e303560bdc40e83e92d620e0c370826718363ae412982de80bf16341148a330ce201944ea80651d2e238c0d596e905ee0fa4b588f271a6211cc190805f071d12de2f18a35030a069425b81f50c0a01946a9858d045228cc338865b13b633bc51645e3946a06140d281f527b2381225bc1f50f1e5bcc8f38e04896b28446418a2c86b30ebc51641f58b1a069c1c441a5918612d40d293d9167506963be818511861634032886f034a3a4c0c386e72b3e076c1ac8499092a237cb74881d0e9e3ef412981f486b31b9c64f41a5896e1df40c28a350b1a196c0328bfd20e228ac0ed8359090a126424a85e30f923ad48da8fcf107a07d437381a51f79178e990886a896f12d43be81851186163403281a70dbe19345fe93d910de237c40e874d0e9e129c7a244b58efa061451a858d096a069c36f8c410dbe1df40328f5f0936059c79c875310ca1cf225ac77d030a28d42c684b51792261c8088a33103a34b225ac77d146a163443784b51d2e076c51b8a3d196a28ca25ac58d0cb601945188e970bc6076c5198d47090a0d6677c83e6830b12dcb728b89146a163458781db146619c425b8303030a1e54032835917263a4c3738589117622fc1fc88df2dd220743a68495096a2c6c6fb8425071d2e260c288c3171256fc5c9ca350b1a2c3c0ed8a330ce21e5432d91b905ba23e42f08c511e652e26b7284b6961f28ac51a8fed096f06142c68a35161e08a425b8bfd142112de32d84b714792c3e0328185146a28cc5878da1147a32d451b4b0f80ca1e544618a11199e24145198065030a1e542c68bfd171217843028a2d1472159c5878a36830b28d42c6865b00ca56e45c98da12dca31140c28a330ce233bc4ed4185845206145084c4580ca36845164b9380ca230c51a8c45120a2e4c702d6ff145931163ca8a3511861934302886f2bc61b7c62047918f22348423e8b56988331045184c1d80ca23e47cd4609948223b403286090c2e30743c487951c0a311451b8a1113ee5cc451c87c91a01381652080650c2e30743ca87890c12025c702807d160a28e4a658a11146e34044fb4e0591da019430b88bd183a1e5404b835f00ae48144074c338bc638b4684928b1fee0e1259dcb3b18653356234864f19a937be94f8d0915c137968a88c909bbf5ba48cc4af397f22bca678d10f0e0d11de03293051a6e33c43be84769ba331240074dc988d61c1a60bc359114f01943088c1687bf0f7c114464d8f123724032864d066a229a6e4c065220936e615396f49b2336745c5921f2b5d363e7eb843288a31b8c228871c85f30be493b4bbf91f201945df907095fb01b457e4d89960a4d54405949705ee3bc43fc8af10ffe3adc0468851082a45ec96292389aef3134044893b16f22e3a6bac0891a6935ae69b88a909361a4c8ef418187a6060446c4d658dc21fe438e8481171e3faa6b1cfe51c591a8e2d98063113a1c8c35188d89a9711fc05e8d249a8b1b94a8d4143867a050a69fc89d0b5934d61ab923e9a5f07ec6d188410f8134762528750829712642aa84ca828706ec18940e58286052c0724043875e0c5c861806300861c1a687c23104fa08ca67dc75d150533e61d892a711910f8e37783e2986f0d5461b4ceb979619d433b865f0cc225a2670c0652349) (ReplayFast.packedGroup 6 0x96c02e8fde80af28bc51a805d13b63a5c02b81db14221164645411181522904437811100ae464474b41119482012c02e80ef98e6307c9a640a9811e2154437804b00ca01640548a2f0efa31cc9a6834f08421054acf8cdb1d25023e51a886f011e012c51e809714820c6402c8a2f20e228ac0888a3316e60fc451e80971482192c02c8a2f011e04c43938ba90f324c6a047c0ef011e28bc02c8a4111de3ee40478a2f00b2290407781df232228420efca31011e28bc02c860900ba276c0778a41012a116486c408f81de023c51e805d009601945d1877d22c631cc9a68a3514620d3c21084151422542466d8ebc81df023c077815d8c1201645178a3d00ba012c00c80650efa11dc6398a3106be1d0c3008a330af6338ca0b88a281df03bc04780a9148228b404780650efa05743738c59006e21243578387169e35a4808938926d61f1c3e084951a063a8490a96ba82bb28f402589f7146e1da4a8894cb19b103be047804b01de012c0548a4100ba00643b881038c223abc56640a980b228bc4618cde811f012c02e809714820164517831919c2400a025c05d13b60194025808f146a02a44378a310bd6057451e80971b422904516805902ca28bc353864b146615ec879811103be0fc408141df8efe0194b0786e71df25564227857e82bb023c51a80a9146221bc025877f00ca21540ae8a4103be086c453861121e60cd43738589006a087424a8b1b1bbd08769ed821d0ea50cd604780a91e79086e0478a350096057452081df145a02a4518821b1422015c760421b945e012c0ae8a4103be28b40548a31011e28d402e89db191611640ed96a91455057642a8059145e230c0478065114e1c5c6e740a9815228f404b8a4100b228bc2fd972f012e290402c8a2f0096065c5d440a9811e012c3bf8855123228bc02c8a410152077c51640a9811e012c3bf8855123228bc02c8a410b1601740548d9d142102a6047804b0efe215448c8303080628bc0478a3500961dfc02e89db0c0a126c56e955f0cda192467781db08b1023e025877f00ca182402c8a2f176a18341d18a11145a45d451e808f15da28da047c60900b228bc306972e80970194054808f146a182430683df118656fc19a835300962842047c0a9182e02a402e8065011e3efc3088a1102ba086c520415d94621a7c51c809702ba179c519415d812e1844437805d0af602440ae900709d63bb431f869b0222571a047c0a9011e02a42fd8a4100ba01947df821b1421069e43795e2815301744ed8a2f0452016451986090ace28d422c80a912662842054ca2f045228cc02c8609015228d45208097019f015c9a340a9945e01645ca8a4080bb0d5450881a7145a415c03280a906aa28440d38a2d019e23e402e88b50c2a2e345a495be86ab017405489c707021e3c20d95be834f033c02e88b50152229c067805d116a02a40328b4900ba28dc0d38a4115da405a02ec0a90c2a019402e88be834f033c45a89f7146e025c51e88ed146a02a430a8d3b147234043e48c03123e28ca067c0a90c2a01947798f71187222e451689f714221e3c78f8a3d146e164c5768a4100de02a430a806518723dc44fb8ef3145a22e43c78a3d058622f419980ce815328bc02c8a41012e28f43048a35015208a4086cc03146502a60548d3a817b11a423384b30eb62bf2054c33306aa0d744fb8a2f00b2290404b860906b602f40548a33147a02d451682c3019e28444fb8a2f00b2290404b810d146e164c2b38a3d0c1228d40328c032dd21c9c373877d1e4230cc24d8a30819f28b45088a2b049e541a05eca2f00b20d74304835529a501761ad8a2d06aa284403286151172017452080bd019e0f720d1c8130f15033e47b8a3d15da28dc0d184b7145502f602e8a410c2a0d741ad8a2d06aa284425a8a3d15da28dc05e80cf187643c202ec0650c360174268835514220d744fb80650c2a22e404b8a370b2628f430d80a9034e21ec40e882514721b9c3a78db90f8121ee032861b0c2a22e404b835514220d744fb8a370b2602a40d38a3311b21c441cb835d13ee0d5450881bb0666313403183168b2728f46a78a3a834f233c1aa80650c2a0d6c1ae8c190ffe22744508085034e2fccacf44d18c2a134423f909c89a3185425a835d01790f76032861511720d6c2bd95ff0b5a16a402e8a41120a0f7492588130902474a1eec35d06aa36d4268959e80bb18542bd85ad06aa01940488c1900ba01fc2c983dc834f025c4618609146a019445c88ef145a339c51581a7199a28ca0d3cc03147902f60d38c1308fe02f225ac097148201645178615146601949648adb11720d5447b8a350c9612d2435cd830d4a231c465903f0a0a4e5a3cac6e724a51e2e3098d4a8f07251402f47778ace2d9a3b1c3b32a751a663f190468a43215c29095db11911a560e9877726fd19a65a094328c2f16c40318e6c8bc71e1423f860b0abe5cbc76d4543867e232465b8e13076a20d4419882106b20802268c1110112386c64692e5273a00a4842807e897f1344327862a886710bc43d843288b71d74933917116b10ff657f8a068437012c02c8065043622744508a2f23323e2c74a8a2b07135ba40d5421b80b228bc025821b10de3a545158303118616b42d4847116362f6c22d421b80960c0c46180650f2a22e4482821b17862c6c1c483e91162)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea43d586d909fa1494490434f8a2a495a076c8f5171e431c218817b01d90d361a58790866b34dc5bd837904150cb60428bc701510c8e46b892d15b10c6e3658bf725fd0c060e986691be50bf61a8878d2c6d09762818c8684b3047489e422f92d60b1a113c663291a14248e342239fee49bc6bc885a843b2df4986896882ab0d5c03d80dc81e70bf4b4f40efa06a035e24d85850bbd034653e8c8314b102b63b986df182603440ef80d721e20c8c3b986df1826035c3f880ad08fe52ac3d880f281af03440ef847f1a421dcc36f80ad159a184ca1e91ff02aa2cc477680d701062c5407740d7843a1b7c0568acd0c2611fc0688d21258205545988eed03be52ac95680f301ae35fc29d93490721087610e83e901a211fc69081df0ee61b7c0aa8b31015a2b343098eed287a47fc90d80f301062c5464288e281e703443b9847f18d2125407982150ea10876068847f1a42077c59883010ee61b7c0568acd0c2611fc0688d2118264b045988eed03be50f43e48223162a03649a5821c844703443b986df182611fc0aa8b3103be02b45668611287a31a4b8380d7010604a446a80f3120e089c111842e82ab03440ef847f1a421dcc36f80ad287a4b0460987c91006204c06b822f1136055412c825d071e087610e8a4084bb0494598421d84ba087212cc1550ee61b7c609822f015a50f444d80d11026035c23f8d2103be47fc63492c122862cc43368d03010604a412c849511c6348c21982dd086a084c432875082ab1dcc36f8c13045e226c409904901a2077c23f8d21015a2b3430992c118d22cc4041849529560c6c9fe84f302aa450a18dd4ad09d20c6a117c7730dbe304c068881303be08bc24a832381062cc2117c0d10ee611fc63486df18265bec94b88671c69035e0968b3081a31dcc36f80ad159a184c30885e1287a47fc23f8c69035e304c3e480d1100641243f8822f039a067c0d080d7063716c418cceed05060e4a12dc66d22863b2206bd0712c0e035a117c7730dbe304c0688813015a11fcb218f4684532d1c9a1415d870e0962068c7730dbe02b48ff8acd0c22304c068829708fe16c404688c10ff22034309801901e650f463481af02ba284448393ad10fe2ca20aec08d06ca020c0d089cd02520a0c7768393069a13c4077cc851d2503463b986df015a11fc06880ef2c86481a079c0ad287a11fc3b986df18260aa4a55852f2dcd03be3b9847f18d2073405686df18265c1c2d88b152956003a068c7730dbe02b45668613003211fc9608c69182635c47a389cd001a06840689707197103463b986df015a2b34308943d08fe304c07980d10ea212647de40d1908e228cb738745098d02b623f80d10b6622649e7847f25821dcc63480ad1ae24d0430592ae81af29545098a5714a2291c4ee85431495034644c93cf08fe4b043b98c69015a35c49a086df1826168c068847f1026219c0448eda81a3168c44c93cf08fe1dcc63480ad139a22840d786df1826034484e80ef1dda23040ae839510fe2ca450840d18b464f3c3b9847f18d202b44e6857b1142226436f8c130f92034440b801901ae41740ae822881a3168c3b980ad279e1b7c609822f0c9a465c068835f01ae034c0648fa121e108be23f92c1279e22643b98c69015a35c49a0913700c6361404288a10dbe304c460815d01a21fec878938905060224094909906ca21fca80842f109503462d18899279e11fc960877318d202b46b893411b0a15e42bd80850dbe304c4279707152e36f496f86b901a23712114ca41043b23241cb838d138905762d193cf08fe4b043b98c69015a35c49a08d85010a1b7c6098b4f05620574266801901123514878884e82bb0534031881d118227343e4854518f2219c2b08283072621fc1fd91232a025314a7693d102ba27e210dc34b0d29077e37293e483b7071c3ba932482bb3cec4fa4111907a221a086c1531f49040e04285a90b5a11ecad040a9810a30f204bc017045e55b40f7803900fe037a04ad2751f7630c2048d2750635023e36f91e3065a4f5203ec2dd107a4cc44288ae503a1019616e8431173e48ec0a38b4680bb192c6e387a102650166a1b8df080af1b2c605962d2481012e32a927c807b015c0478a41012e28f43048a35021a015c51c808f148201f451b8059009627dc02e8065012a0244308898508f61c3c508835f1a0222fc3e4803c811f01f402b8a3900ca230cade910900fa016402b8a39118656f45d48a37009627dc02e89db00ca28d4308878f234a22fc516835f2082301c0b2808f14560c8c17b8a3110de39fc0548dfa819f36044b440a980ca192c519857b269e16b2047cceb19cd01f602c80570096017403e801900ca1e245a4861108fe193461a84c906be15e424985af287101f602c805d009600644618609012e040c2984059945e01645208097147a015c1148a33147201f48578a3080fb181402b8a2f00b2290404b8609146a08a4519807d0806033c02e8057145e0164304822908b228cc2b38fde80fb28bc02c8a4100ae08a430484591466159c02e8065145a01f47ef4057811e015c025805d0efa2e2c1af80a9012e0c6452040a980ba023c025877d00ae2e2c1af815d1b21023e02b805d0efa4f648b1405780ae182402c8a2f22ea2e8c0ae4057811e02a4520811110aa21bc518804b145e57dc02b809508b2) (ReplayFast.packedGroup 6 0x4ea114cbff0451077628f912d0a0226f20e1c85d0a0a2182059ca5b11da178454595d30bda02b42af89df1bf2005c5ee84cd08f6025c0148179158a1afc0a994cd01660b4c0ee8b3a812f37e424c80170abe4e3416c8097050a070c443807f01be2d1a5c1c1f10e912dde52d939514b10cee3398b8285970cec16541ff803607fa0ccc75f0331012644980488f6b19843da40658ef6019205bc673016d2dae448911a91f723ec5b547338bf21cca047c775011d1dfe30a877e8b773abc2dd4adb8f9a2dda063c89b018d1a764548ada8c43188434e40098c420022519c62121bd042e310810a89df188427744f58c4213d2321c643146518f631e8a328c7f18fc5194b93aaae28ca5c6ced51465139e2738a328c7318e451940f981f228ca07fc0ff146504160828a328c7718ec51944e189c228ca349c69314651a2e3458a328d131a2451946878d0e28ca275c4eb14651a463488a3289bb137451944ed89da28ca272c4e514652e2e90a8a328b0316045194b898dd222a4006849f1e4100b6328802c970720945d84199800a06625b9c351188d2db6303945c80cb0d2c03244259736212a210c4210849201e64488069377230cb4148b5a86e26ea399c3490e6501f63c9807c84db0e9c136457d9ad63d021b6cb4506d90b8617088b4866f15f45b6415b866e056a19cc33925f52dbe2f9932296c34d6c45a4b5d9e7e04ea03cc60b00f12d563c38e2e897f159c25f4b4f8eba2d625a4c0ad186926fe6e58cd0898726fc261473d8dd61cf206ac77901a90bfe3c682fe81471e0405140cd8696033259dc7812ad92ca601391029647184c6ba414b8ef2052a549c2f715252c7601994b0962b210c9eb4afb91322bea589c6df2a452c3e3b98e4895ff227ca704ae79086429a56dc6e7175d2b3e3058dc4959b1e34b704acb86964762154c77305512b2630590ee958b183c87c4ac18dca4f322e2c6e70b890c061a8830086ab09541aa46358c6a212a547cb23109d1ff6547813a832309c40c842678ffa099a2c3c6e50b0d2af63759034883f22a420f4ab7a4ca04ea557d35f1179229e77388a6954b1b7cb8d487ba92621ea54bd62911dd2a2e73388ec94f73e344274a69963a22d252ad399116928fe737884a944f2b3c4534a0d9d9623da500c4731f3d19063208a328c8b191451949f188fe184c9e785a893ab1d8439749c99a4e2c4a4e3d187118d271604687a28a631b9c29849bb805255c4a818cf303b100f601e957e918300f44604987807a39da4c2c03d294125e601e956a926700f472d404f807a013a491c03d1901248601e8bf4923f00f46f64919807a527a483c03d13e1241601e93a8920700f4a624901807a520247fc03d292d23ee01e8e6086cf00f41b348f9807a240247bc03d141923be01e8aa491db00f453448cd807a241a30fc03d0c3d22fe01e8abc86c700f41b14365807a0d9245ec03d158122ee01e88fe917300f448148b5807a2b12459c03d151522ae01e8ac8914f00f453d487b807a289a433c03d1155213e01e8ab6909700f45574827807a2b2a40bc5a908c24e3a3f7c1c52bb118c69508d09125904ee01e8a3e809318ac318813b00911ed60b186a68f5711546e947a38bf216b23d0c793002e18649214791807a4f5451f478f9d6a1a523c5cd610f522824555911314451e262ac84c68eff1f041aa87be8efb17cc2cc859b00e243ea3b8c55b1c5d1da63098c348e9b363c21b4733a86e36b42498b9d16c10c7e18f8b548e2f557c5ce94668e2744bc2058be5253e4032151c19f2d6d089611282a2847b3e2411e470fac8a1cd2380c967219d1bee4fd95d114c91ad652c864714bd0e4e44f83928a83358c50c45358a8214d435f40f38dde03ca357d22f26a51a566e388c9143a0ebc52f41b183622432335ce1100510e4e37687b501f60e4a326cff11bdd192617185ba8c4b3784a2d461b85b20a2208ec1bb2226050c187811d0de116ee2d887a309021c6c8c5451d8d4a16ec28e916a8a870ebc19c8c831192198432f87db20a62c2c95083ed0a85185637792be870343941778380887b1d7436583392726116c0de82ef11ba1c1c486843d181918462a686a515ce19aa050d19b1e8602841d593848c1b33e4304c92d0c12360c49a8c908c133fe49528de88c0b0fac8f98ce68c030e7c8fa88e28bf70b8c38995e68bd71db410745e7911e1bf42ce45af892e00e22d1c08b29c9164ea59846a8b171b8cb09457f84e23dd464887ef0d9606d47ab88948af70bbc48845438a2a19d4570453b8cee315446f453191521d3228ac92311bd13ce39787330daa122a15ccc910f9e0ae2274c2991861137e684809487770ed43f288cc8773209c1dd41198a92402208ac27312f226941dc801d02320452268c3bd05ee0cbc195834b03b112de3ed83a7119112d62c282551d8912ce85c92fe88ef04d42054459827a05045f84433aaea01d438094c288374c241d8907a87e347447c143df8bca44c48d5859d0a0e119c648891105de3dd2081c0852446040a054c085244602a21eec8850d6a221a1d1c55f0f0a222a1c0c57111290a4e3ad87611a9e1f2c58f87a710ba45941468293227d0de616e862486bf157c3c2888286bb1d9441886d317ee31c48c48dbe86b74a2c8a88ae111be238414a835286ab094c1268a010072137c27486fa86a7)) (q (ReplayFast.packedGroup 6 0x343c014808927ce28ba0efc8c1007a0ccc09d8137044a04342ac80ed0aa6005c30c8c5f02fa0a9c01c80a703be0a0c25181fa83bf230400b803d0c32317c09d810d0aa60ccc0be8137044a156407682a70072029c073806303be1e040f784c9137211842388a2f0ffa57dc2ce41df9182005c01e861918be04ec0868553066605f409b82250ab203b41538039014e039c03181fb2b7e077c7cf8a2f0ffa57dc27c42a7802e00cc0f881ed249256fc2498d26821b52fc09b82251182005c01e861918be05f4199810d054e00cc16881f103da492421b8a391a4e23d4ade849389262802153c0170c32317c0be8e0f02a626cc92442838c3205f400b8b4503de12544dc9248821b186400b817d18be0a0c51c8b45021a4922141c619002e05f4073822b05ae0a0cade878d0d72132c11884cd0052071c227807a850723d4363422b846610dc3c688f52b79089630c83331182005c01e817d01ce317c0a89249168a28e4153822b09961314707878d0d1a26ccade8bff05a223d4a2882248457230401e83330ab2154c01c82d117fe0896119822b0f1a0a0cade88f504490a9e46080170c320ccc01e817d18be05449248b451472124c24b85cf1a4e00e45ff82d1283a08cc0e384af2b7a23d43624137a97e230401e87d9122e37e4637871480d71b2ca5f8a310c0e230400b8a110bde1d6c7e08c01026e1ab42a2851f0a920a9c03a830b00d6008438388571332119c2458c0c854f16842308b64826f17bca5f833302b204dc07380630b3615a47dd81e71355037607f864280ab28bc46094bf0d3e00f4199854526160a9c01a81710ac2009400b84c102a6053c06e92bb0016015498b8642898328bca5f85e90b6a1304a2c8512854f0a9c2998a2f0a8a1a7c9858741118252fc2f48017098328bc19993170ce61aac0ac96950c810a9e51785450d3e4c2c3a088c1297e00f419985b50ac200e434d8027002e0b4415392950982038c6ec8513a62e1902153c69f007a230401c82d1297e005c2b085130b6a1a6cb73930b147a0ccc3c68233055e0a9c3e18a3b11821e3438e889d0c7a19bc66147418bd216d434f809910de3e5a391c56d0bd238b4684928b244a3fdc5b443198b1a20844708cc30cda050469b948f0d9a1f2c38194eb169649bc85f82951315097618180ad0ed20c6412e884f20e21d0445e94830e46528c56d8416917b1f24a4188ff2c0d213e12e80ad13622e74ab38e2d0f9b02eca1e4723956a1f3455c425d8ed20c6400c8403015a11fc2c687230d3e182c4d88b490eb2213c45e8ab5150a281c55c95671192594442d8e2d04ba231a45ec6d3105e1cb424284c50a8a216c5058f3b06b9213e55d8a871566520ca988f3b0d022d7c8c447238e461d065438bc515411c8e3a0882f0e45207e181833d14191c8e18190710da636fca9892710f4e050414a852518610c6618180ad08fe22fc42788bd103e0c642d885b30176182c5d34319815a213c45f847f17ea26c4a1e889d010a4b7cb8387230ed22734012802303ae068418c8902966334b451a47698ed211fc3c68ad7015a418c9e7943d19711da660b93cf20c61da43248b31297e04ea598cc1703be2cc43718083052e23641cb878d08fe1c940d793cf0c92018c0569063287a0c5c7c04c17815a418c3b493cf194e50f45988eed182e559ca41866d2946526c20b863f15b638b45434cb984b6520a60bc8bf182e22f2653c78d1cb11da63c680ad002e1da22c3d5f9071d090e0078bb30b0e090ca004341890e2422101c02f0da614a42928b870e6a1ebc8678193073e0fac0f483410406101a64fcb930c7d0bc6178943a991b34243dc4c8b801a1ba424f858508bd14fe265853f248532160ba8b4686f323f41bc4c8191fa1a2c0ba912498f3155c34486c2859f0e3c450863e84eb09d4167945a86ff0dfc01c4c738abe346a608c78711fa0b740ba8c1123f1115e22b8ca698cb19b431f4183830616c262cc32b065e074c1b34c1f88c234a21c3cb1b007217341c38c1e8f3722543cd88de82ab05dc0aa488d971618f2252c7750dbe21140f882d30ea2221c252871c8ee31e1c44693fb110a0ac41558391071a03fc44f8770988f16049d688cd2bba311a221cb9311b21b8c22193ae988f1e1c622863f1726114431e4c458dca35b2620c237199508f614a823c987b1b7c3ba8e08985f1e1c6174c3b87da2bca61cc79f18e130be0e98c2f0bf61c9261bcb932a5130d6195832918675af41514b718dbe1dcc454896502ce126c5b84c1f97260e5260ec5812e49306e5be8630982f26146614c138a9a1a92605c67110d52ff6b3282f897eb26146df4bf3899e18f25f4c8e1106a2fa2151cf9d28be0a8a5f4d2a117ca2b825ddc033054626fa59fc83317751d7e57089730d9a2cfc64e8005088a2e1c39a875f24812f6e3bc836c97af22a42c088a30dd23124ae6863e97931a4c3488038978f197481d45df8bfa22a42ef8eed093e37425e1c63d2b16190a5dfcf731abe588431f4bb58c262fa25d8c6eb2ab52ebe68c8ba99a0618fa5d3cd2d11dd2e8e5338c6514c92e765448a870f9a2a325cdca870f962a0a5cacddb14f1178e75a927283cf122c4ca8999121a079c49b425f8556097a0d1c5e318ce068a59dc3b116152b4638e87230f1a27323ecd4bf26fa230202ec56d00ba1f646e3450195a2) (ReplayFast.packedGroup 6 0x13949db807b005110beaf6923300722e2c345863c81db13ac91980ec884700bc3424421a36a1b9c30a87bf09d613b427295f900724edc6ff433f905a334a115c6e7108e08aa173c2e70f7d076e0be861903b5077e051803503bd0c2e3df8c2305cf139401442e591be335c35242d18e061c2c368826f2b0d0b163288c78846b005c3c99295050a08d2153c68d09421a74aaf81ef0b090a0e01c93c50b8908c641682c482ef05dc03d4153968a005c0be861923d2492475d81530f021b0435f84210ab2326440d407b81fe4fd40978b8b00f6079e276864283b7005c7198c3f03b656b424a8a00830f03e431f4171802e1e3496d41558dbe310a09bcfeb0c7a13945c7410d81fe18fa076cb8b01cf13ac072c6890c790366a0080890415032e33b867511ba2184af98bd11b2d031607f8baa812319c4325809080c3139431e4055903a4daa005c13b297e230401e8333002e002c0308a390f02031402a842312ed031609d94bf01da23040308a39168a21bc51895d30f02002c09b8a3d146a284419f803d08062b3436f80ad145e029c9b288df0d4e3944416882b1ec5029e1eb80d880c3002c09d8137147a52fc0768a35007a20940308a371a5a5304a5f88c1002e00f41998607014e04340968d34814f029c0b88ebb01ca1a4c0ab40618e4e28d409d86f30d9656fc5c783c310fe01ac5178b7900c101ae41287610e5a225460085690aca15ac294867703cd002e09d8137147a52fc07688c1002e00f4005817102ee039c5a2860714721d84412810d146e56fc36580c500d61184396848501961312035c137027652fc46080e7168a28f401e800b02e205dc51c8825021a56fc51b806b030e28ba035c13b297e23040738b45147203b451a8137147a00f4005817102ee20940868a370d961d842da8a110bde01ac383938f0cba0c2c0da86f11eae1672062c137027652fc46080e7168a03b451a8a3d007a002c0b88177147220940868a370c0e005c24b8155098a4c2c29985dd018a40c45179209044b160431e4155826e04eca5f88c101ce2d1451e803d001605c40bb8a39104a0434adf8a3708c205540c3cd77163e28ea0aac03d027652fc005817701da28d407388c1168a28e409b8a3d02e2209408681550052098428d8a370d961d842da8a2f090601ac7a1843b20aa1cb20aac497006e28dca5f86071182005c2a78e7d098a28bc1f092090b022f2431e410d8ec252fc30388c1002e00f4199878d05fe3e7c97b848500720b44825823281cf04eca5f80ed10de28c4ae9803d001605dc0b88159026e28f451a88c1002e0ccc65d86a70d5628ec2a28c0114721e04ba98039093224ec265861326c9002e09d8137147a52fc076805514722094a60810d027652fc4608017007a0ccc3038c3f01ce002c83092bb030d002e199813b297e230400b860701ce00f461f813700aa0554adf810d147a08940148c9907d2002c6bb82e68017002c241422588f611bc95d8d2682ab0154086813b297e230400b803d06661e3417f933902aa181c61f92f72859055609d8137147a28e4a5f80ed00c321bc6004055827652fc07688c1168a21bc51895d3007a015424286370b82184c0304055827652fc4608b450f0204dc0768017066601543099249006a4f6a02ac13b297e03b44608b452ba604dc51a8a310f02005c1998a2f2bee01541128fd4821b04ec09b94bf01da28d44608017007a0ccc5918a2f0bde04340aa8781168a28c4afb863700aa3f542428225898e0264230898f1ba5055609d94bf01da28d401e88c1164604dc51e8a37002e0ccc51c8c03104a26ac24294c10c0e16040738dd90c860f8498584c4821b04eca5f803d118204dc51e801706661e3499c8225021a28e42e88761104a0ad4430854502aa28c43038c3f0996029c2d74155827652fc0768a35007a23045918a2f142256541728a3b1fd62902086c13b297e00f44608b23026e28f40768a35002e0ccc5a286df03b628c402a82a900f60554086932f197600e451d9411045713ac3df4225827652fc0768a35118204dc51e801706661f2411282b504a228e40ed813b297e03b451a803d11822c8c09b8017168a28c402a82a900f60554a2c812e844b0ccc460803d297e005c3c69339147a10e42e888bb168a1fe477f4137827652fc07688c1026e27c45088333007a0894401892e844b27c456682250f261c5400b82dd046a0674440888711e615542ad8a4126ca028c01495cb02ee10bc1e08d13145504de01e88c1027652fc11283330f261c5400b82dd046a06745088a37252a4e1c6ea9715026d089638a879305ba0abc2e88843014504de09b8715002e0b743c98235033a06bc9bb8555014628e4ae5813b14822d3c75a8c2103f7000451541df8f260b7401b855527de174209bc715002e0b743c98235033a21542018d8b189e10e44f295cb02e22d1a086c0ed146a04ec46083331c66374c3038099258e28c2076c13b021a154c09b82251182005c01e861918be05f419981df01da2d140538a3900720b4411540ed83be04ec09b88c1007a0ccc112810d0ab203b430c801702fa039c62f8a3103f60a0cadf878d140208c40e395ac8507005c30c8c5f02fa49240a9945901ce1e0490887510ea6207444c8e2d0c7d07ee46080170c320ccc01e817d146204ec086855918be02640738485095e))) (q (q (ReplayFast.packedGroup 6 0x184c5da85ad275e022434646118e2a05fc30893af079a11ec5da85b11dda4b7c5d746118d1a03fc1c740c58012574c46f8a3b104220cc51680090b1a230c31889a5135e184427b8935275e05640b2868d018a276a38ac06f119a1fcc38a88d88eaf002451a47158ba24eba12dc17f0cda18fc07f868d275e11ec12d46ed9152557c2ec849f1762349a351d1db11fd17a637684e30f7d174627286430927124c082939c8b471dec1edc1ef0ea1092650c8679195d040e2d4847108f6040c77685d0825b03fc14b407fa1ea48a2004c3db0c1e0024478855f0d8e05e45f788d080130f6c0968009189a4184238807f01122de401485790c1e1d5c57886ef04961f143e08e3f09de1a1c69b863f2aba536a004c3db025a3134830847100fe02245bc85790c1e09241a480090bd109260148b1b275e092442f838d0d0e22c4278863c825b0f6c307817f0016168c3518715025a21fc12787d927f2018c044893b072e0c42096c7570176021409693a48eaf2ed460c93b08e2b05fc50845a38c1e05fc005943d08fe319c14b85a28d470f6c30786a311820d22351c6a3137202ea351c3db0c1e4fe45da85a901124ebc2b0847111b209ec58d807f28b6217c01b8d5f12ed0f6e30583db11e2157c86086c702563f221edc60b02fe0f6c10580631dda17a4081887f0016597c74b866d1a6e3f947da8311073228aa2f4d06320c211c45bc85790ba2093c74993672a6117469d78b1b0ac2435c46c45a38d4628421edc17f07b6168c30585bb049e2f4c51845bb820616b46d28085025b19e4b7441039dda16ec09683cb25be040a2ddc93b27ea008c08143db8b46182c0bf80bb0b5216b42388eed0c8618fc275866d0d1600e474b83db1636517a2d1c60b02fe26e405d85a90a9f16b4776898e8a1f02ec2a743db81764ebc2878b3321c241bc321419d847a2d2a0bfc19d21c61a140bf43d9813648f2109c3eb14a505fe0ce90e3079205fc9028213119a2de440488f309c9084e0bf819d0792093c1ed83d9042601e45e993a48427438c1e480bb09ca2f0c109417f833a0f2412790e3072e17a40bf8b79146a3a5c5ef80812072278a29cc8a918910d2605d898b0b5905fe0ce90e307b60f6423d860b00f2156419680bb21820034467851909ea14e401a817f159d084e05d85b10ba23b920cec7150692022c19781af0b46084c2dd8613240a4fdcb4288d9127616cc69f80a91b4a226405d87c90fe611840ce88cd130e1c2c0bc8aad025e42bc71694591552207456284ab0ead1d06127892e8e2b084c49d808d11b21fcc90288cd0c161c542d6464991421d04042433587d248e4127421384260d2495e808b0ffe19242d192c527ee5a1405d8d23109d084e19a87a30425129e71688df0ce22a02109c3350ffe2724324868d2e5a21d438a85ad0b6211c42539437065e0cac1b381c504261d444338cbc8e2b22840428715277127263ff88cd11a9263e3218f730c7d1ffe30587ff015216b42d993c108f6592c6604979aace2cc219ac08d066a1a3646a868d11b10cd6046897916f200a42fc9061015211c4a1b898f10be326c19a966290bf092442f89bf1465263e8308b79005217e42bc86871316217c31e90ab09b6357a316c56d109e19e41f4862d01d2343247dca810ce223ea324c8d50c9223324bcc979131d26e645e8a30931f023434d8a35049e0f5c5f788d88d371a6c96149798c1625e44c5964b1181262e05d8bc3177e16a24bcd3a70c1602a4046897900f202ec45e93a492f30034a1b80270492217c4df945b146600dc05d84f112ef0d8431e492f974a28d2481c32f03920cbc0e7897891e7093c42748c19182299452d8d2b14cd23064608a871512331c52348c18cf22f4c673956f1a56294a072c4e701c922f633c8e92910329fc2dd484f974a2f4c54048459b4e48e240ac32d00511ffe757943c8f4715e43d147d9a74a2f4c05d4741865e1c5619581c506cd1a9e73f934f065d1a7685593bd18f519264018eaf231616ec32488d9004a009c1938eb08d372354346cbef11991a16045847b172119765338d1f14c118de270800e8bd31e445ee85df8a022b4c47645dd82824a22287c0bb0ba23bb4321863f0a1e507a2e8c0bb0b5a16c4358850f0c79173e5308ba30e05158640a80290b5a04b446c437391260dcc3164553893617fc45488450ef2157c20f91531d562bec26589c90031105e013802512762bc437383c3029d0f5e5d280bb0aa615845c783c307ae238c4708bdf0cda18f431f850f09ca4c3c2d485b12ace177c20b45618ac2238a2d7c47116050e463218b3d072115ae46c80bb12761ffc07f80dd0a7213b4afc8be08ac32e94336867311b202ec31f863d0ac224ec40084eb09da1ec407c8125171a1d5401c85b10f46129c25e94c903e61d422b0d5311a6e105e5f684168aa702ec4668ba10a9f234446a82870c7a361c31f453389d618f2091c5570e1a2d3409185390d85147e006870d169a009427745138dbe1dcc24d8f2089ab1eb43d4883309a91326a1b93c9001d130644f86ef0dda54aa257c8a127920212251c4e50f8912863bf8aee892f0ef411591b52bf200e40828d0c892703fc21d870d172510ee27686ed0f7d10e63758d3885071394a34414f845613949ae86430c7a053c141443789d657e20e3c1c703de03ca03dc17d085e) (ReplayFast.packedGroup 6 0x126c15589870df604ec5d18b952b763b343c487a3155628243f087df058606eca38820f03c2004439b881d2192151426284610e0e491436886cf15f91cde55588a90ea254848e687070e6e0beca6147a390421f2c3e78e4d2556533c1f7886117f22bd23c4c98715762ab450587d70d9a06ec7b6926d0e0e43ec03a94c28df7261c48c86fb117e212cb0d88f68df73b3429b86fb14ca2aac5118a0916320ce488981bb182a119c44886d115fa0c4a37dc8212c72217437d82c1299e176e7b6817e8557126c2ff8b5b157a1e0434789b30b06176c8a98b1b2b9a0aac8b383948193532c00482510192559c51e8a3b1c9a07661f49239046e49c451c40c987920bdc9618d8d03b245ec19480810192427c26d8ecf19fe16120ecd2c31b1a0f2417b82a3050a2eec01491db0ab2145c1128e3714661e040ec44658d9a2bda128c69f0012094411184650a1f2e6c544446584a2230c004869f044656ec01e8b9517461194287813b0bca2aac7d787d10f9e472c74092ab12d22b8449691291eea01d44a889a5062e0bb42a590c90381143e09d85650bca1f843ef8433019f3a0495580ce88cb04ec2b285e515762ab43eb87d5216e43f42198c912d4a19e4646422386d2088c09d42bba16e21340bf422384462a1c5448a831f5628643b3850e844728f41118a5914ca298450a85651e1e19743b382ed037a05fa111ca3d146e1d9c23285370bca159442e885b23960aec89682228eaf1d9c68f8f0f031e05fa29bc53714ed11967fe8fe3007a0f7e3b383390aca20b44158f6d1b020cfc498892d07be01d4036846484a304ec12892c28b93296c8578a62879738b454442518f920f2c4138d6106d200242e48a6514ce29845318b770cba09440c7826902fd172651e8a312ace36343e488270d3e17241f483ef07da48e413d802909ee28bc2f2856510b6088e1118af48b93559c413869f2a72179442d885d239644cc89682bb15e90f2e96183cb1f5a29945338a610b920fa442243cb8f920f2c51e8a3b146e27dc4108d9288df26943d143cb9b1a0f2417b8009079602048bd89030546071401491db146222f45c9851717162c0a1e5c78105ee0d44a7280170652510c151828508aa2b1c24a846f0f110ac62c0822510921a1c31f853309da0f2c126810500722e4c58d838d056256921cdc8a90dce0bdc1e492530736161412a8d3c873b1b9c3ab839d0d161a2485682e700720f3407f825328be1f1c2768b1a90931a1c2c082250c7e139407f8028873b212442387ff07392026378965c8fff1a2c01c47d98dc21fe421d82e717161f165c6863e8f633fec43047578dce0e748568616873b21244238039020a190427287b127610e6e92988ad0b0a22c412a948a822f159c3ab839d0736102432981170b351e8e37887408eaf159c23490928e83152c8ee886285cf2bc417346178c2e139427693af00520154395c0ff27e91c5612a8dfe8c2f2d3444646118dc21fe407688d9085e13949d7457b8ca640ea112c6870449153e2a590c88a6f376c5398a170d9a143e57b81bd071706d40bf42cf852e233c07f82ce833b04b4961417f99863934410926f02820672062ca7714f234ac5364081acca5af486640559716327a004c17f001200f402a80c5142a143c52182eb071611fc0569063289202041cb8feb115d143e00480c514be01549d688cd100614dc5318d250dc2418c532959514b5031606280550a1e200c0bf803d08fe34943c2889d0c2d060e176857a818b05fc0048a1d018a284c65f80c500aa143c40180bb11b211fc0c18bb6818b002402a850f02fe200c50e8537018a19c469286e128dd031600480550a1e05fc4018537144202ec38a8a231a4a031444f91a10c21143e29b817f001201544668f29275a1da4ab3854f1e76292c46f8d2d0cda143a2a7ca2514423dbc5094537815a01521d6c53709dd09260da870680df0eb4378405580de00241c5806f001209244768a2b11de0fac5d2854f049223b40378a2b07d62e8483084710bf216b41a48b790c7e536c0288ac701f23314377824b00a9153e12488ed00de28ac004898519cd0926004806f0e8209221f9c67114690926124806f2239096e0cb8a208493092483084710bf216b4037834916f218fca6d8051158e03e4377824b18da4daa124c17f001201bcae9825b0492213c2539577146a0a742a78a4314b60bac1f9943f0ada3fdc44a89310d9618c64cb84488a9f0a7446e8ce7253e291ca1f856d1fee42dc001854f0e45096e037825a891b13b42d7425b801205fc74b866d14ba0204b03863f07d653da037c00906d201bc7c5813b017602140c485790ac64e94ae98b7d1a12238c46f928b1bfa3b445708931000624344cb8047091a1cac44a40c58e2a17e40bf863104b501be09d80c50eae19c403785f9001205fc5d288df07d220743d186310b751e8e5bc81ab1d2632845bd920f0dd242ac5f0406f818a00240378a348d1b0a7446e856d1bfa17745be8931132e000c91287270e565294269d0b70701000e00184451da501be004817f2ba6213c253829d11ba0da45088a37146215b46fe85dd216e2df401889cf09a61e6403788cd10aa153c41d44d39e5628ec2b687230006134a2a7c6cb0701134e2698ed2818b00240bf87150c6203142fc825b8a9e4182062c0090e2a096c06287568c63)) (q (ReplayFast.packedGroup 6 0x3a4c51d89f729fe20c472690c9058614a41f781c315e903265168a3d033e07f406480030b6a1a7c0048a2f14721d847498a3b29fe2c1c726852925560fbc4de92410ace00140ce419f800617fc00e87731532160c23e8b1b275e067a064c0030b6a00741e480c905ee067c5169567147a28e43b08b85278e28ec69183ef07da1b4c685823712621ebc2228cc8833f1dcc24d86df11520aac4e982ac82af3d244ea41278dc21fe43c68b36823b44b47fd407f94da46cc52240038276000c1fd824f003a047437087f92cbe3a5c40e866d0f7e1f04093807f0ee620a4710845123a200dc27741278dc21fe43e087bf11b21394275827921c600a43ec8ad10256049cad2819f0c7e055c4148899204212ec25e8f2c84271b843fc87c104262b42001c11d054e007430880030b92299a001c11d003a18441b48009145e28f40018a30854f00743fc8d29042711f450d40038ace19e460080931d02360447192ab00050476516880f003a002408e821313720322109d567145e28e451e87611462472c74985652cb21a040ced2ab14762844498818316cd032617b83c9033a4b0c1c7945f0192433208ec9b9003a047451e81e1a75a28ec7268cc307d219b4167411d91b2545c69440c9901a2f9c458800d09e2190205ed29f1fe24aac920401d8276032405e801d023a00f43c88ad32d662d145788fb5022d047600e80c9017a28f400587910a0204745a28af11472209408bd2c32cbd007600e8a2c803f160434385d4803b007405e8009147a093c74b965f0cda28dc5c28a39103a2f94955869f04a22ba42c0929f067e28bc51589f7022e0b0c2f98712803b032405e8213054e28f434f81e1146e002495593c7253e24b44d2893112b6103c51c8a2f0d9630242b3801f003a22520f0ca37019202f4155839b093628f4153800904264aac9e3929f125a2694570894506d216d434f81e1103a237c508848f145d078637391cd03c236e43e0936b0f8e1f2408784cf0e821cbc2b384690c9e2dd2153c5ff0eb2209c4c3849b0dce0a9c56e93028427212440082b083bb126c29841bf88164a8c204401f925a134c00f846e817b02f409d411d8f225acc28040bd817a0474b2f401d891600742a7411d946e28b405e80c9037e4f2c004902d0f323604ae386790d02103c2b28a53156a208c41c86cb15c222544b982f321ca2434233844d023a4e3a0dfc0bd146249346c0872701921e6400481bf0cf22f4c6738d0904262914415833f12e60f620dfc0091b0228f4415882d125a06fc181803d145e17942b2843307bd06fe6c080c9147a0cfc4a8882d10561b9c393881d0d3e13142f281dd068a0e140df810f05ce00f20dfc92d134a1bc40df42e795e20b9c013918a83bb28f42628d810d3e1794416882b125a269419f8951049e3a5c8958859037f1d0423481dd0e161c0c36881be89d3070c3d844d395c224b458586f108d235521ced1cb1c5a4aac5ec8ae112e624c43658565216e22541c0818308ce1134381811d89fe136205ec13b06d2032400480bd14b2299c5308a5b15161d9c08e8e2d073a298c365945505ea0b062b288e1251613a208ec00914b2299c2b283691f6a20ac416839d05162f4a05ec0c90f32230c51e8617023a0b0405e8a83143e00f4716839d104e2aa42f296592396159474092ab15c224c40c188951eea1b5cb2e890d24da3f04285857e817b0b0408e8617147a03242698a19007a1d9c46f88e125563db41f7848f150a1ca4a2a8bf7248206ec05e9024891f0ce43b38727073a159c9e38ae1126e24c44cc848f0b6e22447ec8f7524da01b458586fd0c9e167a2dbc567112a060c233844d0e0e188ca3544d38d3e38b41ce91cb0aca17943b38e81255600c4496893112ba2694404801d2aea152c233885b21921be444a848b03063024510448b832a07a2160c61701921c44160411d8c2e28f40648009114e29cc536848b142e38b48e5839d0f2e29d4269872c80df24b408e9241256601bc8c144d391be4aac2db84d28917002453686170916032230bca3d06d20324412882b105a185c262873715062aa42b2839d0cf2024c94f8bd3000724dc00186dc8e6f20b441588250e6e2a147f28a7b0bca15946c083df125a10ce21986f08e6f20b4415882506d21e641ce929f067e25cc51883d9a53e17945e9867919aa2fc41ec83848e5f27f439f94708c2f28dc51e84c501920b0434f92c30f922bc4087882d10564a7c49687670ace11bc234864f0e1659342cf44c5801228ba245ce2d05830f2496182c112761ecc07f8f9c85830f2417b92c31276200407f861728be387c3448038851b160457442518936454c4d98b5a837f218c6ab82c1037d083e2338ae28193203c12885b50d3e0024064820f1ac2209cab3828d17462e54add803d091628ec3e588df11c21e8c9558aa907de07f43978bf7137a24c4920856716ce00140c1448b904e559c6b08aad156a1e24ad588e11eda301c0fe8bf707de4902146c00904a203241078369147a04ec37d81fd2ace209c6b085b50a6e13145558ab314462bdca2a81b5051a1c0c4d5916508ce122c0f4895f13311316ab388271ac213145308aa910b6237c5c28b5f2002258c3d4966f219e1cba262d567098a298c50a82930ace0aea262c69f2ace238495583ef10b62c7c5fc846915e9083e2ff83690d3e) (ReplayFast.packedGroup 6 0x185458d93af071e2f9c02a41b7819e011c0db8e970006033c0238a350fe619b43398a310b0201848c541b78fe64b0a0d0c6592571011e023813a833b191c338864d253e251406bc56701ad011e0018009008e045e19c8a2e808f045c0018009145e011c9998a34808f159c06780471006000c68b84610422166208bc003022e0ce42624117947628b4001819d146a045c01e81ab0cee19d402384c504ee033c4018a111472087c4178c072cbe24c4623891d13ee1d9483a8f95075606dc15e89d0822f067402380cf100628e44178116833b131406780471006000c489876f0dbe345c0d7846103b206741098581183a22a40aa81a11abe18f4336869317920df474b8b4723aa110cb0a4213945a00f4950886f11be34245188a1110663f5414d926d013d067606788030ede2a940ce800310de4b0c74b419d818e3072023c0470275057e109884d0d9a3db47ab889505de43ec2ce83092909028636687d70141035e2cd805f201d011e02380d7019e215400180091a12057c52c8a5f14ca1ad425f85ef0d4a49d4579415f808e000c06b88df00124a7c673815f153a29cc55586470bde159c419833b0b35057e0238003253e035c06788550012057c53b8aa10ace191c904931a82bf342446f80cf10aa1ee441989a5098a12fc0ec86470bde304a023c04701ae06aa023ca2d146e13140ec80d7008d02860dc8704808f28ec02385810b6a033c46f8d091d2e4a8441983c9124e2b84508894106da02846774047819e21540048a3b0bde1b3446f8d09254228c441995f71faa225476f8047013e059457986aa81af035c33881d881af00240ec86750cee035c6b0815f14b229945308a63105e1d7439694af29ea0a648198c310ebe0dc411d8fc31129057e06b81d90cee19d4004815f007a067451b8263147228443ae839a84c74c74aa38ab30eba098a0ceca7714e629d48c0819d142e51543ae836911c20fb442680310e021d7a0afc0d703b219dc33a954911c228ec1f68a39066a28dc11b875e81af28b451b83df0b0219b4067800301ae057c2628bdb0709084e6518212870b0e14abe415f819e0f24b2f40d787be16040ec86770cea19b4067800911ba035c01e8a2f1476237433b8675106a45445f4896b0d9a17bc42a815f0ed606fc0b2836d97b6276a06bca3b019e160406b85df0f221dec1b640d7906a2b848a88009145e207436685ef0b0214e445480cf10aa057c3ac841f286e2f5c06b43df800621ba0afc9a519460f7c2a6815e87bf1f5c8b887048793160429c92c307922fbc07f90cc819f033c09d43d998121b2c33b867511c201ac14c82eb1861087e10f96de87371b2c2f7872d1eda238460390331f8610f4b6f8edf2165098e41c88370cee23747b688a508b63e52067c0cf00062334794826314590e1604c89ac8677403c3c18dee84c728f42628a3703b217bc131803d07f62842131c0cf00062334902415f82be3d0c356419388922c82067c13b0326000c0679567119a4eb4b2f41d9800628d20c9c0cf1ac2209c00195670012076452c8a6514ce29845d18a630b9e0f64a418b4b246e19745af89d506d2064c13189a083b3033cab38cc5147a4d4400180cf2ace209c51e833b0b6a0e1466281d91a5a28ec2f78cc32cde4a84955912715c224dc4b98f431332088c5548d0b1bba16e42cc422387362c7a0ecc0cf2ace002453b8ddb2a7207641114385aace33144138aa1153a3d84a77966f08150cee0048003019e28f441395672ba60e141ef840f150e2aac559867323ca0cea207d567198a358441388df2cde32eca47949b0a1e2754205d2b302fd0f7e6628aa1153a359c7b0966f0ead0f6652f8fad14ca299c5308a430a8e2d2c70388d711c20dc411d8ae11f863c3a067c0cf101d0e6e89f94ea819f000c46693ad019d0ce62f78a34847b288c6f58a1c819f000c47f80cf000600243e48d8d07360da437d8223047a2d14490423d86d228dc01e823d06722994533865d0ece06f42ed433987b20ce43b383df07f71d9c19c92ab2542449c7b68ae11f2a3f0cb6f43df8bb62a821ecc1fd15462d1448d89ee847b21ec7f38a251446285450e8fe30e0a1ea48938e4d254259bc0c6823c844729e44538536819f000c46693ad070a000c466800907be4b0c46d93af09ee4dbcae983d9079a088c7b0850f0aca39441fd8abb0672033a1fdc6730fae306c64843df80121f246c6839b04450f667d695a8879b3f8c52e88de844728c4b8082228737000c1e4869a870b000c004915a85cf53e48e142cf85d60e647758c94856301cc9c28af9062d0aae651884d1f223292153c2ef21f652e438341c38376159c3668f0f05da0bbc4268707038643ea13cc5e5003d084e4268c908387159c32996da833f286498e8e2c833b4604b304127903a0d7a00ed33d143d000e001801d024d04ae53b86cd14e5049e2af88f111aa23445f7812b223a1b0a064c1050d1618fa00fccfb147100769d380038276007400180c9024e5b1437087f90bfe059c3b9849b11522a6442388290b06007c23e84ef2d45049e00e8003024e0324b3141278bfe059c3b9849b0dbe22a43a9935726321614487803509b602ac14b81790a69032600e80c90ff20a9c96182132aba459c09386111fd61b849d783cd08fa31dc5199562819303240cf869f147a28b4ab38a390ec2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160437388a9114650dc06384ed093e322c25e87168217271449d4009947a042c0048003146e28ec149ce4d10420fa46208b4a847f15e4a0b8e2883bb280c5048cc329d62c7c89386711311042e51e8059001228dc04cca3b16722842004c21f00120fcc08140098206087c04c879906d200245174099820628f410f800306d2100c9e388e31a120264ae989db1462040633d8c308133000c6c4833a80b328f410f810103ba016404c81fd021628d433a8677104e28bc51588d71262256c51b8a39104a1b2c94e848b00d5077604c810b2bc50406001809906960f4c10f805905ee30a40c08c5b038a5af4577945f07d20fe49b1810311c619c4336867915462a040808b85153d026610f805903ba3a4c51a8a37142219b43388a2f147a08fc04c886e847f3a4c33880030806559c6b0823f052628e2167c7cb109a176a11fc00308062aac1ec8ab28133160400589210f02126c4d68099215619142679427002208fca758f1113d108fe4f682fb017d077602c821f12420b3c51a81dd147a28ac46b94c11c0e449c4128931132e21bc5178a1113b628c4afb829b1f9648920eec21f00b20b3c19b87990b0207743368a2f01de28f411f80e90c7d08fe10f800b10fe28d41ba88270cea19dc001840311ae28440188967047e28dc1ec8a38847f2374412846306f62aa41d08f6d047d0dd60018403149a294c5098a4f104a0f62077c581157a1b9c45480ef0b1242ac99a84ed0c890cde43f8a350ce2077419b8a3c83bb578c46f881d03b90b3e3cc8059043e0da4517800902050af629980d78c7e041401c4009924228d4323867124ea002406b88df128a0cfa0eec78103b9060600183d305ee30a46198c5a82170604001410380060f0c081893b0e562e2a081c0030786236449d80dd09da13ac3db8b1b2bf250ba02cc21f00b21784ae9837502160af40818348857b087c774410b843e0164ae98375021a0df410f82bc80b3042c1678059069217e41c5c21f1ef10166167821f00b20df4437821f00b20df451e80bb000628d4af188df1a12238c89387810dce105c40e8b8f12760e141c5889b13b628c41cd818903de0f6c6eb84851e9e02721cdc0bb171a020c31f83939d3654a21c5c78108722e042c44385817612321bec0bb0b6a17e40868da52bc63bb463242cf86fa0b3a02cc00307a60d2c2608375095e060449d8867011a3a0c752805886fb000c1ba821f094e213c46e81812bc50dd6001835596f2214444d8732859f042c10f887f147a0cdc1678ee8866f129c427882511ba28d451b8a310ada1c8c3678894859f087c08682bd87e6578a086c7810dce15f2085c21f00060f0c086834b1b1201dc0848b2505ee12bc62d86a305462eec0078eb70302042cab38bb90c79043610f8003021a0af405d88ff1b1a0cdc58d8a3d059e28ea19bc471255a16c215ec21f06d20af4253884f079a3f343468a30857b087c00183c306d217e42bc8b790ac20984011833716360d54413859115422a8c15e8a1c86ab2dec69b90ab25ad040e2bc85f90b6a040c6d2410d80060f0c1aa80bb0ad6043449d4355843e002c00183c30676129c427881d053a0fa446e8c5d11b2021449d87c9021e0e4c1aa882710ce15044518a390f4a0ba4412959b0d964e3c5fb939313de52cc100435580060f0c46c8c5d12760e4c0428371285e0e3c1aa85af01f50dc644d8b1b092a324a19dc5f90b750cd67ec8702857b20846968a9d1ec20e2c68f42bba6ce3a4a134cb45155d076e1ab81da843f000c4d88335146e087c51e82690ac628bc2b3833b147509a615e826910fe3c3c51d4269857a28f43b3836904d20aec51d42698ece288c7f195bb1a3e21741348756851b1a1c146436d951219e453c83cb17a6024c5f8829d0a5604f463f433b998653ac3368bf28673285c2b28a1885771f2c15d4335960a000a184c5671c390b3e6618e4d0cda0fa431e94a723b508ee9088d3e843f000c4d8821f0af217dc2d4846100062c1411d8a3c857b4d64001426384c608ee11d8a3a84c7261c5568e891575087e10f8003160a26e211dcb1f146d087e00188f51c862c1405d88d11362235414391db171e2f0c9c041b781e218ca0d0cafd0bce0c4a0cec2f706ce30d2067d0ab2b5a2ca4b1340478c8e0026338856724ea4c6c0d085990c5634247f8843f1fb9000e09d8a2d008e06dc067879910aa000c0048117145e4a7c2b38a350ce2191c98d8cbf033907665178a37146a482451c41b7819e011c3f981b703b2087c0018a2b20e21e1c6228b8b0dc21c74239961716aa2e34656863e843f1e141ba41d9819e011c3f981d9008e033c3f993b0836f06dc09d4213892618fa108c21f0d961d745fb8f6d047624c41098f9483b313942e89233171506de0018009022e011c3cc8003036e0764108824f145a28d4b2f92a117ca28e441c8ae11456258c1678a1084230844516423b8d961d745de8f6d22ae2252108c047019e07640048003036e00f451a92a1145e084451c83ed14222ef44988ae1146e087c3ae86cb1eda3f0c7ca8895042706f4a7c818284231fcc47088e3103a19b421d861500a9076600181b7019e011c3f9879910aa1c9c41e86e70f8208dc0ec824f145a21fcb2f821125424e841488a2b29e22842108ca4b172e28720ecc047019e1fcc41e86e70f7e139421d8493236a) (ReplayFast.packedGroup 6 0x28e0b081bd014505de945821c814705c450880a302c228dc05a800b10aa01040bf810ba1760296518930d1d0221dc51640a382c2028c0de87fc814705dc0058161016a2154051860302163ad40529121149a01040ff40a582c205dc00580a30216180c45480b510aa07843bd80a5211601040e1410b80062afc5a2810a83871a1c2c085d88217000c558860314aa283c08581c314ae07fe34385810dd9028e0b88eb502ee058405a885501462aac5418565261a23241da83b700823a045858c9106b60f9a051c17102ee3ad40b081e11bf21264051945683c33ad446483af2b12299497689fa82ef05840bb85e5143206f684f877917b62d1c57d417782c205dc50c8339000628a45118a1f1d024a2cac48a1523624c220c0c63d09da01520b0d20b02c105de0018a291d6a496c146412d825a32420b0c161027502661e0809882c328bc51b8a1102ee002c483817113b601cc0c09285145a57dc0b04181920e45dc0bfc8fd107a1b9c3bc855f1b36489c3fb82d5005205ec4ab8c790ffd05de5088a2f120e05c475a800b11920ed41db83e70cc6324451b89db025b01cc8de8f570b3a2dac0964171800629020b0c3af0561057e8d881379b023a04984412d912a2dbc17682ef21f5042e3668f6d05563bda081c0131241002638e95810e49000e001800881df28dc065c75d14710316445915327fd029e6318f8f1359000e4058002813357e421a4009801204ea035c60b0999016637380ef0f02126c454869323bd00260358059147a087c04c90711456087c05380c50206002204cc0a7019603140358009043e000c04c8e930cda19cc51885810c0e18fc31e8dd9261634d417f81708207078447f40a780120314081806b043e567c37080a6819703140358009017640f2062ca3d02c20314004815f01310316065810b00d6002404c85910ce2005c3c68b45018a467c6618a8681970024370806b014f000c566878d014d01ae51e8009043e01ac0658921025a04dc7748a3502fe3a4c51791270cee3de40bb9567145654c446b89f7208624b43b689db147228ec83a96511f862f1c15c417f80060f4c97a818105ee10541c780ff052e23fa0bbc581115214e42894137800604b41e98feb001104b610f81371d2221bc10f806b20e204dc748866d02ee00242c0812d145505de09b8161843e058451a413780d6087c8388137020628aa09bc0090ff201ac10f9071026e057e33888df103a2a546014137843e23fc52540cb8012032c00183d311022362065c009043e000c065815f015a09747c0410b8216032c10f8978821702b400440cb8012087c00187f90dc2057c065847f15a21f0440e8e87094e02ec09b40cb8012000c3b98d6480d70024001806b07a61cea035c21f00d63de410f806b0012069c37087f900061dd461e80a7814e3faa035c177142201ac3b08a3880d7042c04c815f1d2619b40bb800b0b221604004806b035e04b443f8a2f19da276a035c21f021602640af89211d2619b40bb800b0b22559c0fe80090006100c0bf887f145e54c406585490d421e340de871f0e4a1b24230806b242e16820dec00308061f2414b885d021e0a3c70c8de282ff1604096c003078618fc09688d882ef0264085958d001600243ba810b142200240bf81af183a0ba42c0830f06260e5c03188d9052e1a740bb419388ae03720bfc58118d2263c855817786c226b20b0c6711d21057e831800882170264004815f142205840d7800b021621fc601810282170024085830e82c300243c6882882bf1fe43ba8829188a06bca5b82e9142229bc085c3971fd503a65968d2c8133087c51a409586d63932004ca3d146e002400180130ece0254004821f001628d404c8e930ce203a451785ef142228ec5158f9102bd03a61c585fd0691026610f809500161d9c51a8099145628445178f9111ae381c8938f6d1f2a0e840de8d5a8133087c04a8009146a567c001821f1aee574c04c80bb10de578c20b8b8f164624ea04cd12710fe19c46848c01145628c4703856d1bfa24c43188894812b28f451b80950012000c0748013013103a6004800300261d9c04a83690012087c00580e9021605845178a3b059e28420b0c0030786087c05d83d711b20fa46c683910c2616a43aa84711636529a085c0e9047a16443388d2d174a330c5a295d30d1a2a1a074c76715423f347b08a1d109a2d2c232818d02fd02561b48009043e28d404a80e90215025610f800308064f1c3388ba51a1230c409e92c7146235dc08b8a2f0c8e0252085caf111fd03a600183c302ed01660098002809b16045e482bc801328dc51e8009009a087c7498a35224e19c451d8a2b1c9a088c4b99042809b28f451b821f00b2261c004959f145628d44ed88d71c0e449c4968931132e013451780e910de234c51895f70be2300491286f1032503a68938e0711ae24c44cb8ae113b617d44fb89870b6a03a433880c7147220945c28c0903323dfc0ff8fc3178e3c5a074c5f511c6578c06385670c8e016c41183730b32019c5d68910809b087c51a8059001228ac8938e0711ae2b8449689db0bea000c4c3959f07a62354085886f1462058405d88d912761f24400808d1ce616c42158461025e1c0c19a80e9111e224480a809b009905860b0856d232a1bc4411809b013a3f2c19a410b80060f4c2bc810a818f)) (q (ReplayFast.packedGroup 6 0xb5e00e80bd0006007402f869f017628442c689871586580450581bb1ab242ec8a78abb04761f2446382351fe508ee21091b528221a2c15e405f80be28da059c5f90165084615895d2816715f411d8b7a80bf000c0b8805f1422007416b8a3d0ef602cc45c86950f1e1f2441e88830a8a0ac40dbd5d325c628d2059c01d0422000400e877b2176382c1738aeb118e296c0598655036e15b47168bd30bba3792173c7d3036f1dec85d8e0b0e4e157c305938d036e2bac52d80b304a106de3938eb50fce24a448a89cf12923a3446f8d091d2e28c4b748c55107615b401d8527036d0b5e0b8805f147a078400e82b105ba1dec25395d3109e237451a82cf9b8e192c3e482e483c328f40f0801c84a315b433c8e2d16fa4a2c6848c7e84231dec305855f271a2af41088250857315b433c879d26350ac66508b7b0bf208ea02fca371422007402f81710562261c3b582b9017a2bac4fd428fa53e0a3a15ccdc714050ac6393858d118e192c57581eb140627ec05e8a0a854f23f4b3b89b283d7231c32b8655217624944c6892912de257457581ea826724944c68d9480bf284400e858d026605c402f82998ed627da02fc7e70fd21c9c0008e0b161632444a18299075e414c94f83ed15c219f446f852713ee06ec66e830f00be224c31942998fd21f9c7058925131a24a44b7895d03d627ea147d15125061ee2099ca110e4e00742c68403026605c44fb82698fd2382c3f38209925225bc492898d12ba07aa099c00314aa261c3b586f51d6a1f9c0cb80bd13fe04cc50141eb83763f14164820903d600143688dc880d71de42af806a846b047c0908316812f182c2af80bb0ef6005c04b84cd08f62f0210fc3e91bcd08465bd9335168d07860158c852359054e68887dd119204849e38fa7196a19540a9913d19224aac94f892c82a71d9c15f907310c504560908705027e09bc7f940bd8ef2182cac495b100322d1c0a590a31b3501ee2af904e80df2b8419f8bf91fdd007609d8003003a0454ad98003003a0454413806f00f62ac46cf8a9d143e2ab455485ef07764a148a08003155a2ac44638b0b077226544d49275170a449c4b480a3853213ca03dc01d022a01bc05e800b000601ec41380a30bde525208aca2f146e002c05e801d00de01ec08a8921115617bc5a282a6817b002c001801d00de2a9c2f7811500f7000c5148a1d2b062892037ca2f146e007403d869f03c2000c413932d007a01bc05e8aed283102f685d8a67156a45343658bf710ed01be0018827265a00f47b68f7b15862ae40a98cc511be515447082cf0d96301c5fb83ef073a26f403780bd03fa087a0f0c01d00f628440b8924d000600f405181e115da344454584ad051907862f28a6715124da4146407b803a01ec0d041df91be05044c081c387ea00bc5e884e88343000cadf41538006209c7bd8ac315722384a6a88df0eb64ac40a085292c3a134a03dc00b00f628da08ec5651d02047478d817680f7284400e81a100f60a340b886511a2209a40e18a0a80f7000c0d085e5142200745348907063a1f743b38d11038619442ca89ff00021c2c38189010f020d5c52381af0d923c1c0a9822b05ae01ea0d0ca11022b00740b88ab70145007600e813a821708d40ef40a3a176078444881a0803b002c5178a370146045c0518115003a042c10890bb051e06840f0875d153e45bc531421180062ae45538a6b180e4a84108410b8146045400e817128ee3ad40cb810a822b028c00e8115022e2154001840302e242ec942828f034207843ae8a9f2bde32ac93092751f76445477e80731dc61ab2147c003250a42ec448889305da0bbc14790fb0eba57bc2cc41158006028c00e8115124222ac2f78b45154e0a9e0e18a02822b028c00e811502e2000485d81a1054e065c155d18707cd068644786d103410a9e0019395112a42d45238567118e0f9c3e4825b907a10820d0c6cf12ea068208ac0a3003a224c17682ef02e242ec94290fb230e166200ec0031452287450f8cab0cb617bc93a8eb50fd2232c7dd801d0766101497f825b143100760018a290cb617bc7dd88cb143e1fa475a927510aa02dc50c8197003a288495892ff125a421c08a423585ba0d5c11a40a3814604ea14bcb87192e31c414c90e4851f3db444a90bb250a0a9a109c10f1c16386c34385810425028e0518a2e84bb42dcb1590bb229a000433c8e0b17a6324497f8ed3121211142e1409f8ade15c404f4249876e380c465409f804232444c8890908d6092202bc75d2c562fdc85d8895216e4a2c17790e525fe16fc02b809f03760cf48d3423d81fe386c24940a3814628da096c5810d0e17fc2af96670d7e18fc47e966c8197159444a82ef05da0e0404f93e68147028c0658a11025a05c411e80a31eda42ec94281c314724534b15892912ba07a46b984851bf227da11ec03d103e500c48b41e19eda078210fc0030d96283ca6b82e6825b2844051800b019605c47b690bb250a070c09685f313d6275c3658bf7229a58ac494887712ba277c0f48cb3235907fe2ff855f2cce1b1c99489b2825b42ec9428f6d03c2223c44886cb12ea445c09689ea83c342ec942925919223d5c153889482c323f499b82dd235a1f2470d881d273a05b449f40a3827628bc0b081bd0ffa028a0e1c76b03763db485d9285229e49b464890fb19e1) (ReplayFast.packedGroup 6 0x2d0a02bcd610ada3ad400090b7112a42ec1f38e0b05de1954086404380be05c404b8a110342017c85d939b0002007409e8a3900ae010c4fc89fb04260ebc8a2831a808717dc0dd80431459015e8a686cb17ee4ac442a90bb0b1a07ac0dd81e30bc2183c709831b00ae296c0ad89e280af1b2c04f805683d742ec4ff89fb1b02320c97f892d045e1d8a0f1c1bb204a010c2308a5b03ca02ec2d4419991fa4e7444188850aae428a09ec133273600040f186cb17ee06644fc89ff03ca04f20ccd39b03c61b2c5fb820903764094230914d217616340f58e0b06363244492867f132626344718199217e04e42ba8632841306ec812846103ca07ae05d968083cb1b2c2b6889505de09720f1c40310aa00042c68a07149e04f413481ea83bb0e0c64881b587662e6209ec8fd01760324901802b0d124ca401c410182022f4a099c8fd03fd030644982f32516439449b8ae11bfa268c48684d90899025e0b8805f0d3e00742c680c1012d04366488c7d12c25c8a060ceb51ac24e6c8898d591411025e75a805f1442288c4fa931d28aa237c3c581e503c64e3c4e088c9168623841b589a080bf017c508801d012e05c40ee813301822a7400091490461030600e8a1100be025c0b880c103ba04cc68887dd11920edc8a4876715da07f42c6810d2ba608249308929124a2c2c648896f131a0b2c6ca886310ba06d4350833f11c604f45188cb10b7908263ee811528ca2a044478fef10c62f64945882d1b2d04ce2c681331556082466141339a2204cc32f86612292449c01089a3044628ea0eeca370006025c0ee86e70d3e03040fe817100be2154508801d0b1a2bb43b387dd1a2245244648115076e321ca3284f70a0e3fbc431870b103a20b441582cb035e397c4b584ed09d624b48878131007633fcb9441dd803a1634508805f02e21a7c51b81338ece356451d40c182e2025c02f88551422007479d9149018207740998a9d046329347069127153a0e1458d82091a12238cb7483e917260e3c1cb88cb1192197c3e489690262020a104c66d1a6e523a099c1dd0182284402f8171123e452442a8f3b012e1f7418288c9076e24944c68305003a02ec393858d070a36540998dab2629077600180c11422017c0b8891f2292215400e858d295256d41f38e0d0cbe24944c681dd06322aaa0eec1dd03763652060c00302e2007404b80bb00be2154508858d0d3e0304373820909da039431e86430d16504401c87bf0f8e33d412992dc8413000c373869f2292215479d8209149a032458d941101061f2457588c71192298464384f70461082600186e70d3e247c8a488551e761f7468882091192321c27b8503229e216c4fc881d04762c6c118ce5f103613acafc94a68183000c48f914910aa00742c694a91ce20f9c1db8c8728ca141c42d8b191f5d025e02f8a11003a163406081711c16452404b81e1153a2c2c32586711a5a371c19f88570d51025e65a809683c31f8c92e40c1803a1634508805f0d3e05c451b80978ece452470593c715da1f74688865512522c2c492896f134e26342a58d951fde218c0dd823080bf28dc02f8a3c810708ac862405f80060784060805f142200740b88097117202ec2c682d7000228ac11986e7107a0dc404187c91c36232406e80ff072e112a041c385107a1b9c05d8b1506161dfc30a863f010654da119d5d321763ad41f388c915d60edc52d8a5f14ca0b9c93086cd1d121c2417f8c90812f0c3c00e80bb01922d1c3bd80970c16157c1638689007207c4169915318d60d8c11984ab283d0c3e00e80970c16157c1278ba1058f02ec35f966d0c7d0a460018a6b14ae55cc1758399198a339ca789145052214b44b59173058d07860f08a36854b1f2408541e18006030402f8a11003a16340f08987158658045058a6703760ebc57588cb0f923ad43f487e7046a46d402190c3061e3f147f98925009a178438381831ff23f2c54441e18006030400e805f14221c9c2c681e1117205c414f82b102650a7e3e48eb50dce20f43bc825b8f821fdc442829f05bd078634f8a11003a16340b881e1053208264638aeb217623244fd914f190d07863e48eb502171b9c41e87c10ef2157c03d8887054a4caa060ca370412017c5088171147a007416b81e121760c5c93095d30002096c46483b703fa042c00a886f13b6238c68480c123f50c5e0f08a3484b7096c51542d78ef6328469b849b16f61fb45c18bc8851713b43e34209841228da12dc7c904b63ad2104c00300be2844393801d0b1a0b5c1048987158658045058aa303764f8c85d83051c1a3f1455d8c91124a272c4c6853b125a19d446f881d08421f246ca420984120ac400e420985ae41c402f8a110e4e00742c6828b041204ca182d261229e280a099d5d31192231c09090bb02661dac4ff8a0305ce4984648899305fe1c2444786cf24490bfe0da86f7060a502a099d5d31192231c09090bb05fe27fc0dd914f02650bfe46488c721760b9c7be87031406223c9308bdf196e4a2c14e91fa85cf04842838c87124a19cc4c68fcb0b250826ae990bb08061c9c00e858d0f923ad43f3883d0842292cb0389f91b061dac104428b80060b5cae9907100be284439394d7151a528c46f8d0911c60a2c5b0888f0d9a4a2c5be8c7e8517000c40e8a5708061f242108abf0faa20cc4bd88930515))) (q (q (ReplayFast.packedGroup 6 0x13944208056808f160413b838b05aa2f22004ca3510aa0dec379800900a607a4183907102e217bc0238a2a860f0eec53841e9946a05c4004805320e228bc2f7840306f61bcc42a865b195602dc4658397061a07a451089f510d628641ae866d0ce2288c2c0838a83d3196c465839704e617bc3798e0d03d228e432d88cb060e100c1ce877714750bee03982fb07730d744eb430d8bde196c4658cab04e63eec93a907113f2563c509876506ba38348f58509254a16642d0888f00e60c348e2902a80a7014c09d42778b0208f41c593f50d222f2469795f9108242820f4c8550f3247ac28285090d4a166433685630ace0e2a029ca3510aa0dec004827707721bcc02983bb02e2011e1bd86f310aa196c655927511963eec1398047144228549438c07261224b48f589390a124a942cc85a102ca5a32023c65b11960e5c1398fbb24ea0da48b79285060e298c05b8a5b008e544ca7a86d3105e37040f4404790aa1e6402391eb047a1604282850927ea1a942d0866d00c601cc32289df09da2c6c54d43bb942e082453a8a5901a251dc7068bbd075e150c60392a10cbe24b48f5893919f209c40b292e0877328d40fe839b076a5ad414843b584120004522427784ee28d2182c65121b2010213bc009076a22ac13b8a2f06d20b74201837b0f0e0ee418280b700860e7450c43b9915621543cc87f1008e05c411e865b11960b941cb866d27ea2e2c1c543b584ee002451783b514690ede11e95630f821efc185843b04a613ac1e08e00876b0dec3c381710bde0da416e8403008632ac32d85810f92232c17283970cda0e2c508839d8cb6232c2f78fbb24ea0c1c51c8a3b0da620bc63881e996ce07a4618856913360a5464e438b847a191427684eb1636161a13bc27714690e0605b8a1884ef00245088a2b205e05c2004c009027507a67068359071500261da82770b1a0dec3798855073a002454f8a1d03d22a0452f8a03180e360400d87650da620bc5c39075070100267a58e41060a4a841db885508fe1e1400443b79442150c5594009977a301c49689c3001256542a18a1880131bcc511951315d6197c3e487eb04c200221dac37b08fe1e14644827720e2100c51c83ab94760d744fb43a18ce2192c26f8ba484ef0e741bd878708fe322413b430583d60c146df8234873b418c1bd439b942a28741118a130b8e1814b064391896e0d64585438bac6632421c1cc230cd500ae305855f005656c4ac4920302f60064310853d1c3639941c1437d8dce02ec06480e7282200e4afc971906f90e0e47e860b2406157c01595b12b123a640bd939d00322b24b12437d84a61714276955886f7007409d40038006504a1bac0032d5d034600180d086e7000c67a437180060f8a170c00305c10dbe00186b686d7000ca0c4363800612b21b0c0032a7d0d6e0018d4086af000c9b24349800650d219ec0032c3d0cee00195b6866f000cb834335800656ca18cc00329290c5e0018a68861f000c4cf43058006528a17fc00327750ba600194e685cf000ca9742d7800657ba167c00311cd09a600195d684bb000cab94241800643aa11dc00311f108d60018abe8467000c45d4231800622e2117c00314d5088e0018a288427000c4f94209800629f20f5c003157107a60018aa683cf000c54641e5800620620dfc003103506ee0018810834b000c50741618006295a0a1c0031562371c54e401b99062bac285800124263fd46c08c0715c224b44b9897f133a252c3f5801b254e09c433381692e6e17b491e413991be231c31187a6826b02ec04bc23d012e03de21b8642812f078c11e93b7071e079c58d40438ce20b3a00eca3700be068402f8a39003a010c001875d0d96025c5148a1d142a04349508f190635025e0b88855012e38341db8a5f1196056c0dd8234812f1d74365810d0636025c52f83ef2425025e3ae86cb021a0c6c9508a2c803b05c404b8a110eba0004365810d008600742c6914d17ee58ac51a8e0d063624944948021122a324433b8135127a256c4cb89671346238c6df8241027206942da80f7028605842bb81e9088e35ca0b0c5730c96135c31741439126050c0b0968e81ef0074021875d00be1b2c0868001229a2fdcb158a351c1a0c6c33b813511c606942bc85b507d224944cb895b0806225417480f7037e07f42458d730b724e3c75a81e510fd06fe174801d0af2238c1f4887f037e079611e943103c71fd42e841bf9d6a444c1fe40f78c9603da0d2c8552ba60dba0b0c1bb2a1e4094b9b8441121104f611e838f28be57e45e484eb0c89015e5e486448087017c0d081710086007402b80970eba21540fe869f0b1a04f405d815b142a00046ac8a4314ca032411e863f0c8619b434484ed11c600e458d81a482b71d74958914d0d9604340ad813507de4a4458481be82b71d743658bf725620c6c01883b312de53a4465413d8eba1b2c958914d021a0774516410d8fd223241378704813f027c1d48b98813f42e43ae86cb17ee453497f8f172351015e0b8805702c2010a02bc1711d6a007402b85790bee205c04bc05f1471015e0b88eb500be358434f801d0b1a015c3ae88c716b204fc464826f190e1d745fb819f03ca3564543405780860b740b8805f003a16345108ab3150a025c33c8d0900ad025e75a869f1ab242ec1f388c90eb2321c6cd84fd103a) (ReplayFast.packedGroup 6 0x7ac0f38209046a1b4c9ca40e5948e451c71640cb80120dec0d18007005e032c1118a170b8e45e2065c37b001200bc2ff8057945607ec3c2855f03d608bc12e839929e2102415a81590d7e19b46df82350fe24e741ee402f8bfe157c47e91ed0d7a05ec4d9881305aa31ca003c13b06f6001c004802f00ae0dec04481050d161dbc36f80c90c8222645c5845d2c2e10043f881c70215015e02b80ca81bb07c4b3f40cb8ede1b7c065889915ce03a2065c55f168e1dbc36f80e500320aa4b0b81e917aa00a407f80dd019618fa072cb4701ca00e425291530fe2204c402819281cb4e4434480e503de015202bc05702e61a2c2af95ce81d322642e68b8a813709fc13a4057968e02243b786df0abe1864587809b00ae2264b0b8bd503d200a479680dd01971a2427840578dbe2b9c02b409b8c32157c3b78df9002e1264266803903e21294169871b1265022664088fd0ede2d1c04d817b0111026e47e876f168e01cc044c813110622142ae93ea80e723f41e08c7906fd015e3b786df04520e1a017c00700120dec3798855005e088c509828d00ae28542e380ad008b0fac50c8223142e4c342f288c92522011493391ea80af2864509837b00e6288cac489d90bda02b4022c223096e286450b8339261a3a04b38928b043a3c5c76c402f800e1c9c004837b10aa00bc02b81fb045e079c0b0825d05220e646738cc51b020baca788409056e14b48f893a1129601141098fc71ab63ec40d840458d3e02d402281691eea0822022d0490176183c02285ad1f0646fc04481ca80af00241468006805f05c413b828d06f601cc3798001076a4a145289489148e4b64b1985e5004205dc4c8802f106a238446f82950cda245c02b89dc80e71dbc1bb87f11e9a0fc2003c0070275006e5f987a6800f2844078836901a200241bd8007003601cc04d81eb1566298c53a8a85075e4c3446487db1d021e7c909409b813608bc10481e7046a3fd4369939505da0bbc6038d81052e439401887650e6a2574245409b8d3e1bcc42a80cb01d20ebc9428aeb1906301c8a2850b013620bcb198dbf09225c5c4858c39125224543b2895b12c225bc4a7820302d24ada04dca8723d6026c7408cf9016a4032074ca5b1516299498686d3105e3fd49ca82ed05de4a14b1982c119220d0439a40cb8d3e215452c8a6d14ee0ebc5758c832c663fd46038d810a1600c47f9896f023e046c18892b705da0bbc3b2829680e728e40398170813727b48f58271166901ce00480d101e2001c00d8a2f0b6a0da434f9285035628b41d78aeb180e45148b089bd1476237429285290da658cc485870f0f5d006e00380f100120dec37087f1047a03b488f8039003607ac531921301920fa4ab18b8a803700241bd80f1000e01cc06881710de61e643f8801b0dc2447c42a87850196026a00dc69f10aa296400d8a6c81371fc407680390d16026a065c799016a4a1451683af15d6320c60391451462142c8f58e8120fe032a04dc23d0136484c1f4956317160af204dca5b13be2b5414d40938abe1e82039c23d0d0e160431f400781e20344004837b0de60ae400381eb156629d406b8a850aca4c342f28e81250a58cc9458c91004208748a8899111c20a54ac489eb00af0a6c5a9846d0db21eba003c0d101e20da4201837b00120ae402b838101d21bccac489070126084c0f38361034a0ba411a80730eca1b4c170889504d23aa417796590a0e001a049c37b001203c415c80572b12006406880e9120e1e142af836908060e0447e86f305f6081c3b28ea906ba2a1c4f68565261a0a6c2308c8f098e026c242800701265964336812712ae204a103c38107fa52444ff820714121a0c34088e10b3a1b4c6188b53052a1eba1c0c9fd06ba29da15cc6e10fe208f407695f9076e558c9ce8b8b019106662e388c903f6285c5108a151426286419c9671180e0fac9338176825323f43c2855f008605d434586c281e3014c0b840e98012035e47e86872ccd0346004809983460dea03aca85192e2a1a02dc81302524d1202bc2dd06f223f49db8771102605ec63c809880871fc40cc4009827628d4021800906f6215406880570ce2035c111822f041217bc02d864724ea01d4036900f197e3eec07889451bdd035e39380e90c96574c93a82e51b8e320c15c8a1881a305c4004805701ae010c118837b0ede1b7c1c0839d28ee1f241cd80d10cb63fa42a18a5881a3320c06883bb816e296a1cdc83d04b50e062c08a4881af0024021805702e20dec3b786df0702035c1cd839d942e28542028a18873728bc32d96310149035e4548c430b0248045e480d6870358341cd865b07690c36485925d19210c1e3288567083a166a021ca35008605c213bc0ad06f5010e20180090e4e0dec42a805700860b9407488aa80870dec0048043060e07a402b876f0dbe09dc201830d0702285a186c403061a0eec8c3927507390eee53b80b7150d0e76a3e851484ef22a46218b892bf20e1c019869304ed0c3645589210b022f6a183c0432b3d0b96325867111be342493a8fbb18fe145443541e986ee273478140438012015c1bd81e905ba100c3b786df0086014c517865b195602dc3e484a505ca19b451882779886160406b41e99156248455e896480af0dec056800880a707ec5084009801204ea023c581047a011c1e093b70616)) (q (ReplayFast.packedGroup 6 0xfb408e40ed800200f400e80ad018704ec0008a2d02ea05c450880c30d3e28e41d78001007a20943b081f7170a03b446f88cb07da198c3328925161642cc575895320021cb48648191218503b61d78001007a1d840fb88cb01da1f8c5754169800228b208eccf904e224b459a926a81db0ebc8a292ab104a1d840ee80ed1fe60b0c3b140ed83ba3fcc124889105da27545fb9240818705c40038001142228f48a495e3146a383433b815701574aac516405f877e3852029c085237d005637087fb09ca03b4217400b8cda006a000c13b02e2002c508817500020054029805f01561a7c0569149146227dc3fe8a2f0eda4a1408e4015942205a405580530002017c0ba81fd0d3e100c0568907229228bc0e59141250a253400a816b0186276a0b4c05300be076c0004141ace205da055c00b0002014c201805f015605f40a08169038200644fa876d1f4e07845098183115217fc3b981670a261ae42c1941104aa4edc58d89be82d305040be805302d2017a0e0c05300be00044548b5b09361a3c99d416993b605a40568a2e8363366401640ab80a6017c0038a25028205f405589ee82fb014c02f86df115200040be8603213e1dcc0b3849b0a6a35a20c1c0071fc654f41a490190cae44f20a0c053051a0002055c169015a29e2000c00102e101166e381408003002c0008053080628d402f80ad03250006005800120e2014c0228a1d1426017c36f88a9015a1dcc0b3849b142e20743a9865b11c20abc46583e9072e493a022c18300a6017c36f800120e222a40038233015a1dcc0b3849b103a1d4c47088df055e0fa433683650a2636e4966874d1b5202ac4d68581072a0112055c1450155060e029805f015a059c4a3881d0b022dc446f87c90ce2050692d8a708003002c508814100a6000402f4157a24e2b848448b0a8003001c0008053080628d44ed85f5074202b402c9519145d05065a2805281474f1c0f0896880a705c40058a111472014c1b4817501461a7c20181b1038205d40eb8053003a028c5c2882506d21bcc34f84030f9a060c41288df02821d840e19285049229b444882ef1fea59640ab41c3904a237c0a091490386072c5858a6d0fc63fd45af8c30838720940ef4183a2921d844fe89ff250a4504b2c8182838305d4029801d0386028a0c1c929124a25540c193950dae2bf40e0831283872e1441288df03fa45243b083690d3e100c3e68a2f039625b40e182cb0d021794b3884e883af28e4051805303ae0da40ba869f080606c6705914903c206c20ebca3902ea028c029801d0b6a0da434f8403104a2e1446f9095145e072c0e141698ace05a20d8cc9112e206c20e5d14922824a1458541c3828226044db842307e906c63b08825170a237c33f81c2834b03240738038833f182cb9741998922006a08cc6831a0903c62f0972f155d028e0b88a11146a100c07883691c1a05d48a48a3901462e12030c58100c1028e8938761104a300408c8cb70cee2c2c61889950145064e51780b7146105d60038a3c82e71204272834f0a31001e005800681b7421c703831a81a3192c538405d90260c52022c2e7148a27742b38ce8801319bc02e4007808a0da40688009000e05c451781750ca25afc483830902e619e45be928b01b62f4a0bac0b510aa05663fe811f808228ba022c0d100120114393800710aa047c483887f061205cc33c825102b21e6c92d8170823f001c00480d1016a21540b887fd0082047c50b4173861222cc0f38a1913c629b40b4c65119d105661da8a1680130dec022876f0012056434781bd02c3157c2ff849b16b650120acc3a506f5047e000830714890116022813a82371b4c46387a70c4636fa072c509076247aa04cc1dd15c2142427f894516e901160228a1080db1d944eb404586f600240038045034605c40fa8a2e808b0114003800906f602641118a21023601b204cc00911fa0114003837b0abe1e140d1809903d600bc0f383170cf203943f8933706be069440e8765211e121426184612b1209a2072c37b005e079c33c81a3062e08242b381eb05d208d407281a50eca2d9c6fe8489090e470c22c88e881cb23f41bc933705ba4edc409817b086a0fa4167409980120dec0d18045000e215407280cb0132046e00480cb07f20dec60881750f0a23f41b480e922f2496c1cb87c9086a0d7c16d8f151b7637fc0eb84730e4903a60d188fd080629b41c086790fe231441af40e583462154017806d013329d40728a8480db00bc3c28043034623f42018369145e01b492d87c9024e38b4543835d13fd01b647e8379266e0b748d693b71026207410f88e0808b04ec04c822314560114117839904ba07ac003800906f6068c104840700da102204cc045000e00242e381fb06f6068c8bc8a16808b0114003800901d2088c5108a130132285c08d8a19019705d447e855f0195046e328930d17a63fd413688ca81d30114004800701d200040b840e982ea23f442a8161013229142af80cb148e03962f2830481971a3c6a64045808a04ea036c56705d60c440368ef71ea21b5c48691f080af231c46583a927d21242022c00906f61bcc42a81a30196039402b8223142628542e3804480af0394065800906f6068c0038057120e06640f3825d17a5015e30c805706f50396065800906f6068c3c280070086067c07282eb0002) (ReplayFast.packedGroup 6 0xd8a011cdc7153d00760b8809f008600745278fa71569007604f80430046007437980c10282294c3b08b8503c207dc1f681dc8183290c7d38a66813f28e4011824f003a28ac0d38a2d10aa1bcc3cc83eb013e49cc0608bca8087010c51c41a994ea17cc4f540438086008c1278b851479010e51c8023049e069c02188670046007463680010fe21b8421d943711462e2c0e690048087008c1278043034f31c451d40438086008c127801d0dc21fc4061c6870b0216d434f965f1d2e2f9440e883908761f043df89bd09ca13ac0988039278a091c3e2802880af249c9da8cf88087008c02180c300ae1d940d389fd13f627e4b6e8a02834f008c12780c3003a31c40008c2b1475015e011801d008608c4061965f103a2a443e4824f18e21e1402b8a35145e196c4658d6f0dc2096a02bc0010046030c00e86f31856015a0bac78504b5015e54881750282297c5328a590cb6015a0baca4314a2291460392870921010e02187cd003905061f581408087008c02180c3949e298ca828601153d010e00e802302ea463c4178f4b2b21008e0b88a2b008600ec51580230086030c00e87cd146228bc08c8e81064628f2094ca3d14722b6c51d41278002074c8c240c38086008c0d34043803a008c02180c3024e23f43888a2f103a496c3e4835e824f068c00e40c38806030a021c0231456010c51888fd003a068c094855f145e24ac9868e810352207409383a30f92204c16a88c702f6255c16287fe8353238478b84b71475010e00080231472219c00e8a2b0f0a004c0e186e10fe21c7c8108d25039a2e2c021419b8a3218dc2d840d7a31a29b2011c02301ae28e43b08a3c81fb106450540d78002008c00e8b170049010e00086e10fe2099c64496170e3e11cc57f81a9039a55c45c69528804b27dc3b28a38804728ac011802500773e9c51e40258002008c0ba801d162e00942138019145e496c01d87c911fa1e142ff855f18e60d7c26582d5284500ee3c280cb0085009600084030206060a011c00102ea28ac00e858100461a1c01295e3147228f451793e9104a2b6c5c2908322822b644958a3b16163c5c37090010a362fdc93788610daa1b5c3e482b5121251a427684e500762d5c17c81b3158e18fa012c0d7004700042c08175145600740cd95e30cda28bc0eb80fd0dc2072c01183d103b6077c3e4935d09da50dc96880190049077e6558a3483b7000417c96bd0c7d009600080250dc24bc4011858126ba13b427594372ae22e3445195032a52172c2e9871927b503f651a833d01fa28f20e5c00121e2076c23e92190395076e00085810052099c7c3863f095212f4aaa41d7802600020e5c0270dc243c4272935c83874fa451a90870385066e51c800102ea0074515810300262c5c00c87850b024fa40e081a9021e066c51a81c39c0e2ef457083911475066e00080230f0a2c5c2c086e10fe2322438f96a308c211cc57f81af039a33dc275803b2ae22e34a94933513ee00e49ce9187146a28bcb7582d5056649d47dd8599046e2b8444788930ad23f0c7a4819a83831e1423e855b1912131c2428b87147506a6000881316ae00a40ea82672e1e1c9444f81a9131d064600085790bee2ecca008027079e075447e881305b6162c14494371b46540c12182e313662d4462b8e2710f9060e51a803d800e00f20bad063003905065c28bcb013e49cc63880c1a4ce142c8f5409f87d64a4200ec01d02e1018644a88230eba1b2c17a82f325164c9c9f48297041e030200eca371472018400e86cb0eba04345fb8a2b1462046497f892b145d018651c8061013e28aa061c0072ba6129c42788dd028228d2030ca390002030c05d869f003a219c8a68a2b00c23ad474181698002182c05440c3945628e43ae80c28283192c43540db950222ac5388d670281007651b817101b628ac127801d145e05a451640db946e28e406d90b1229a060c51e869f229a027c0ba80608307001c365875d021a036c201801d06ea29140ba88c71192199489e417d800e45e412c917682eb04cc75a40db946e28e4365875d021a036c5154169873e2f2c94886632172339c66291451952101a076c7c91d6a4e7444440618eba1b2c08688c711924e3c1d48c8708ce32442c782f0803b05c400e80ed02ea01840b4817c80c30004b2f881d1d2e19b49cd85790bee2ecc2d484612af201844c180a91b5a0dc40e4890482eb0074076818302d205d20c1c001273617dc2bc85b50d0e36942d484612af2018431f8983015236b4a6d81c904961bbc811417d949e27e45268a43229a58ac82081dc82eb100c1ba8a4f13f223f41ae81ff14a1007600e817082d700040e781c5102903b60b8801d14564e6c061401d83fa03b400e839f0806093c5e5929124e6101c20492670a162c2c8f840ed81da28b20b4ca37013e28e2076c3550001030e0618a3681b7036c51a40c3a17228d406d8a38814b001c54e8a3f007b192c605401d86ea293c526885502b5001e1818001827628440b8801d01da001c000803d22920294517401d800200f400e80c302ce1dcc45486df09361d4c157817d02ea03b40b483af119605ac146804d26e23fa20bec001049e05a401e905282d705a41d78001007a232c32b9149228a047695580a2800f05a41d78001007a001c53c8a89044e101464188c90cca3a04829914510ee)))) (q (q (q (ReplayFast.packedGroup 6 0x34201dc66d268900ce21d80f92b4a2e3200ec0330076093c00e835b16b90076000803b003a031c0c38aa481eb2d1402c40c7807600cc05fca2d146e28f4a3c8a2a814f1f7417f409d84a22a22021d38b0fba18d201dc03b008501fe5fe80008087000402180330026042c00e828d01e9010e00080430f9200cc00e858d015a0f9405d83730376231c00980c700fe232434f860b02d201e461681210b520624130806308c25194a2089871192231c5158a31147a2f644ed89f7146e218c46b81150e161b3c102809d017d010e0008033003a075c0538119009e053c02185670ca20f9c60f85988087010c522414f8002046405381d7003a053c36f8773069a34a438f874308fa11cc0ea81cd00522e2cab88b8d2a5206b474d80b1006a357c32241ad9152144a0a7c0330216007414682aa812b0f9c7388a2b1b3e0bfc7f4809522a904660538033003a04644dc80010b6a22a42fc8733047e369208cc001014e00740568eb503ae00cc05d811900fe182c5d981690b5201e40a7846104c5053e000834b0f0207bc1164119800217e458880a8822300f45258fa71545029e053803b806600ec51540a783ae0074053803301ea0a34085ca2b1462046451e8bd9064628ba07ac001003a013c0198a2b230e28d45178a3d24ea3eec19140e1839e22d205cc001171607147ed40a7800200743738033015a02ec1c29437114622a403d807f0c16260c054824b03921f043a381ac80ff28f443688c7119204845158a312106235c08c8157146901ee05d86e7004e053a021cfa714f100ce03d8187000200743bc81110e86072c03d80a7021600cc027836701ea010c68b922d08c252dc184807f01c1010e75a80b90086549a07ac00100f600740e58033009e04441b38019014e042c2af8779051a03d436f961702be0aa49168e9700522e2c5c68c6480670074053807b0222042c0e58779037a00cc0ed815f80021b7cb8740f59d6a057a019c001014e186400e81bd00f6044408581cb0abe1de40ed86df2c2e345c7c18b0f0052073401981e481c3166480d4033800205e422a86bf00660b7c4438b47265e03d40708321025d00ce01b80330c4107965c58b8d131d076e0ed807f2a4d076e75a87fd02bf23246b7815f118d061e3e48186838700042af861906020d4400b93ab099a145c0f2411182221f2403d818786b62322088c001039601ec053801d154a044475a80df119235bca93818706c61944af84187800201ec00e81cb009e029c146815e81bf00042af87790c320d4400b8df92886052c24a81c308aa037a088c001039601ec053855f003a1de442a87270f32065c0ed804f1d2e19b4088825100fe0f52088c11105b220f4373822b0f821efc0e18fa309ca3f3c0148899030d076e00087790abe044416c93f306a2005ca21825711c9072e000807b014e157c00e8779015a182c9c694370396076c0f4824103d600641b3806b08f659d40f241eb800207ac1428287257907ae0008685005107a6000801d014e01ec0e581db015a3ad42af87790c164e34a1b824f03e200641b3806b21ba2c4c23d81e9110e1d1445185a5227619220f4c0010abe1de4305938d286e07a4000877903d6260a0f8c55f0ef24bac000808b0abe1de4305938d286e54949fc81eb85be05a444c8c7483cf00042af87790c164e34a1b80bb176605a4ab485a900f207241b382c708f62414915868b04fe4fba0edc1db03ce042a0f4c27f04fa24120f3c001107a1b9c2af87790c164e343fa8e1b176622647e78ae709de4f7a0edc0010c1602ec5d98e1b0215072e00e80a700f6597c40e80eb8002157c3bc860b271a50dc0b486eb03de168c21c889901d616a44c184ab23ed070e5a393f1007105ae000855f0ef2182c9c694370c5202ec16385ad176605a4345941702d601e40f78b47035a0b6413d83dc8327157c3bc860b271a20f40b480010dce50dc0f78439038a226407581ad0496260a0afc8c90242057c93983a714b6296408c8565043a342441a823906a5057e5218a45148e057c526407f86c6194403f416f8c16157c90190c10d8e05bc310407b800200740538013017a157c03d834d00320aa40c987c9118e53440dcc0010ef21b7cb879617005205ec47e8c8118f22d1c01c82d50745064e00087790dbe5c3cb0b802916ae10340bd919d1f0607341928b7e80f7000400e80a7002602f403d816108063ad41f388c902420e5c0bf801903260e9c0d981311902194432a8a771922454438841b38ef22d1c8ce8d9b04820b5416d80290072145cba64193800e29145238a5113f22934986842d037244f20bfc001235a3214947407b91fa02f441e817f00f61f240b3d4d1118d05863bc80cb02c2154c4d940bd800202f41f293368173000452889f9149a1dac94d40a7814e5aac05c80a7003a065c4be8c6d02cd02e605396ab003a029c88e8d36814f100c05c80a702ab064c51a40a7800202e400e87791152126c0cb82ab0dbe059c1a681552c2e1d4c6b48f2116ae1cf43e4886510d201142c080a68173000400e80ad0562004cae98a2b1462276c20188550e4e28d451b886f2172530493090871a120804585883317f614ac4ac896d14761704164807d017227dc3b5820c834f29e418e80408283418c5a440c1800211fc0458b90813f01044f0400993da00244f14043a4e6) (ReplayFast.packedGroup 6 0x40e0068103002e0f9a081c007273600341b48017146e3ad46b08a2f027e23240868665227a28e451d80f997ee30e207ac9fd0ed629ca071c1d70462004c071809103b21de402287c91d6a1b9c1cd40e787660c6a048c0b503d2574c42784a7053a237451a8a311b8e28dc32580910ada46c428e40e383ae08c400980b701c20a7c4e340e1a736045c05f80e11d6a077a070c00d012b037404a40df83d627fa06ac3bb14bd02fe52c89fd14e629c453a92a1180e410493080e1063502de08380008027004c0b84093851e0c32009c0930026000400682f70c52215405a80e7023d024e009885500022f7405a80b70067045c0204013802605c200fca730256045200bc00105ee08f406e8b8b0c860694272861c8027000400682f7017e18a41a880170f26035430c855f2d664eac266802907c2037c112809300265164071806300023ad43c980170c32157c266846101aa003417b862901ea00cc07c8bcd003d03e600080d5001a0bdc314803303fe09e207ac0d51ac21e4c00b86190abe13342308df9090a1c0c55494a50e59039e000800d05ee18a40ff87fc81bf00043c98351002e4eacb59802901aa212411e801301250376000823d01b90256000800d047a0bdc5c5809501bd03867fc87b481670004006823d01ba0004006823d05ee2e2c05980df9f3a517c6868be707fe19140a887bb0f7a13b43db80cd061502fe0008bdd05560004006823d017e037612a93f50dde48bc3fa84a2817f0004006823d03ae2f741a882f717160254a2f8d0d17ce0ffc0a3864502a213b43d540b780022f7451740b380020034917855b001a08f43fa84e51106314c3224095800200341cb922f03c626ea047c0010b020ef417b813c806729d43ae8a72803b000494c88c8801b0074006803315a501ee5338343141500ce00e800d00661e42028c36b068a0dba019c001060200340b88033017d00d63b0940880271a2426e864080070c6419d83350ce602dc001400d801a00740eb8346801b100c01981fd006a1a7c009800d02e228bc5158a3d023228dc3ee8d110ece23243328663074e235c6f18b0b10ba218c4d3882b0a950036000801d006a05c40198a3d0026023c51b87dd06660004464839702d2354400684c8802700d4019801d00f6025400081d30666004c3c6873b02e241ac7ed8a2f04362d5c37186e1286611f42ac80512ace018c09385110c8645dc46f85e10cda58f204ac033034101ee01a8033033e068201ac001006a0d3404a8033080605c451a8a3700f628bc32d80b71a222a2203dc171012a574c01a80330806060c7bc800107ca0e1403d81d0812b000401a8033080605c40598103022203d404a40b380021e0424d8add0bf215f4a0b85ac806b00cc00e8333146a068400081d30f1a1cec10d8b57113a1b84a19847d2ace049c2888d2d178500ce00e8035006602cc569879101ab00043bd96b301be386c0e140b3806a00cc00e8ad30f222d14b554035800200740c38035006602cc8d6881d168e1c4464040b3800200cc07c8035003a0ccc0098a350166187c06e883d01a9037651a8171145e196c1f340d580020b743bd933116ae035406e84951df21d4410a8e7481bb000416e877b26622d5c373806101f2037474f8fcf0962085444383312ae2386a06ec00116ae038473a40d580020b743bd933116ae1b9c07c944f01ba4eac0a58fa3007200a40b68b9f01aa12543e0848310f2133206ac4cb10f22392066d4f3000102ce000806105ba1dec1f2807d01662d5c42881d110e6019444d849515ca11c44388753098e097c10a861b1c7a0cc2059c001010a156c23d8887103a34b40cd4035800200740c3803302c200d2034c8430aa2221a01ac001003a01a40b8803301f20ccc03085850ef622a424d8197016600d444f8c05188635a440e8453177226b40a28c27072e26ea01ac001003a28bc24d817101f20ccc030858505ba1dec45480e7006a04c40a89335028a1fb45f19051019a48d4a2382152bd500d600082dd006a2b9c9c89363286633cc10a80d481cf16144d6819709363ad4073813124b61a4a098cb471de9039e0cb8eb524b61a42061cb471cf1018600081ef270500ee01e8a708067000400e81cb15a61e44127803300760bf43fe8a2b147228c451b95f7145e1b2c030403b83ea0002019c001003a1e44569833303ee180c019878703a619a48658b5102f200ec4714033803a07dc569879102e207ec10086030d3e16d49e98855145a28ac51c8a37145e010493985e30b021a1cb158cc522c21f24061881d0262039c31f889700664c3c6e142018f222b4c0ffc0011bf21e4c5b941fb8002180c31485972856226ca1b844f1b5d07de0b881f706b60d5c46541f7800200740fac79117ba2b4a0f8ca590be6277a0f5c9fb140610144fe41e9a7ee00020e5c171000200740e5818683cb094454241db8d121ffa0e5c2dd039623f400e8333136a157c3c988c9072e222c940843080d301a400041cb800200740c3800114562c5c51a90871c0e28e451b8bbd096506b63c28db28313155441f8886830f004c1a3417780020d2c87b4161837a058200ec01d02e1014e000808b05f2014a0a7c0010eea34840e98c4b08f202340a740a3a53e028a0a7d43722f904661a68000821715940bb40f980021dbc36f821a81a30b9453840c78ca2)) (q (ReplayFast.packedGroup 6 0x344416186630cca46c49348d57255620ac29080d38f3e11da05bc07b019e0244071869f03ae29644fe8a73118e23248d88699190d01ee067809101c6012c34f81d7002602d45338a79141601ec544831d118e4c34464866507623a0408589150f3e360415b80b6819f033c06080d301b217942b288c91d0244a48a0928b023a04da06cc04b1461034e04880e3145d033e012800d0396051c148886d0181009600980d303ae036406089f7004a033c8408fb52031054e53a8adb14ed034e048800d0116183c06980530b6612040ff40d38122183c045802501a600340e585b308c223241cb82c1035e1c2c51b40d9854a0364048800d039609d4025801306760cd40eb80132282034c2f288c922521594aa18e812516047695595da81fb063c11a40d9801a072c01280d30096075c0098a67156a2a24464839707620ecc1568d8106362ab2069c15301821f94067c04b03ae004caf18a2f14621794b3886830aca02ac10e40c1802628f205bc94f2e21012e00680130122030402580d903ae231c464839729a2180c0e586870b02033c112863f04761b0428880ff04f200a4069819b039d012e02580b7018100d601a80fc809700340eb8013012203043e480cf01b253444658a2f04e6012c0eb8a2d0766045e94f811c80970304379804a819f08ec2c086870c06072c112863f01921b0435e80ff0a1a14bc0ff8279005200e4069819b048a08bc14440c183d203040b380cf0122004c00687c9299646d44d9909f15d212d401c40c18122180c00686870b021bb406740918122045a05bc7c916e1029e0538d9e8123030404880b681071f2404194ca85d7072c05d88a2804b0bac0124117822e075c0098a2d146a28f4517835724ea4204955928702ad0bae15280ce82a70304067c0130341001e00381528003033c0004293852600020cec19d00010b4600382d08103020400042e9895e0002151c2a300010b9e617800085c7125c00042e18c5a000216dc6a700010b56250800085a7130400042cf8a720002165c4c900010b2662c8000858f1fbc00042c59be20002160d2bd00010ad618f8000856730ac00042af8bf60002156d69300010aa61968000854b0c04000407d80fa0002054c0a900010a7e9a78000853b1344000406580ca000214dc79500010a5e56b8000852b34cc0004291a1ee0002143cb2500010a16a0b800085033124000427f9996000213ec2f9000109ee003828084f356140004277881a000213ac62900010426084800084e32c9c000426d95260002133c267000109a6171800084c71a5c000425f9896000212ed5710001003e007800084b32ecc0004257979e0002027c04f0001093e7ce800084970f940004249954a0002123c9230001090e428800080ef01dc00042419c8e000211fcacb000108e63598000846f1abc0004235800e561a117d525000108b6594800084534db40004227ae060002111c0072279087e2eb800084374a6c000421599fa0002109d28f0001083eb138000841b55a400042099d460002103c90500010816835800084074dd40004201800e4e5a0ffd22f000107ee918800083ef3adc00041f59a8600020f5cdb10001077e686800083bb348400041d9985200020eacc270001023604680008117022c0004087810e00020e9caef000107461948000839f0cbc00041cd865600020e5c2f7000107261e28000838b0f1c00041c3877a00020dec3270001067e1928000833707540004187839200020c1c1cd000105d60e7800082db074c0004159838a00020a8c34b0001051e1a88000828b219c04d4013802605c209ec00105ee1b840c297031be103660008603011650ac2bc80d9090258ba04dc09b0001046654281190aca4a2a08cca8514ea2acc2b28b7d0835026e06e8b8b1a65015e00087f10dc2447c133957a807f001c3288567001a0da492d9179250e4a7c139803e806727f43b28a748027015c00980c110aa02d40ac801300ae00cc06086f310aa06f4517804b800e075c05a800d06d2159c328925b22f209cc516929f250e026401fcbe5261247ac025850909fe167c8a5803f1e250266943929f24b645e413985670ca200341b483ed14723fc404c40578002003400980330232157c30c869f0602075c5698785018202d417b8a2f0ffa04dc943805711c2026c471405787da0fbc5188e8100ae042a09bc1d71459026e336881d1e5a204c44382b50136101c1cb9732823300042af86190f0a1a1c2c08f2d16da225c672411194061d9454f40338026030400681d70222215405a8033145d0446000823106020bdc08887f10dc2037411e81ad02ea2e2c22a8c0f2739044600082f70222227437186e516822e4ca94932f1a4e2ea4586411180021e14b0b970f245e00a407f808705f2589a009c01302e1039e53a929f01cd038e00080bb2ad1004e0718013022204dc0eb813d29a2046209ec1d7273604c44638a3703ae232c1398a2d253e0ecc18d8a38826f000408880e30c32022c09b801303ae038c00687790002022c30c82f70d0a55a469f922f1d46226496282ac826f00340b48da50cf20e22098c65106c619544fe8a7314ea047e8208c0703b90446071801303ae02dc08181bd0222046646382a507cd044634f800d002e3ad44648111053228da088ceb5003e28dc0eb8a2d2362041e51d81371461) (ReplayFast.packedGroup 6 0x4e42a800d0f32004400180190056004c01680b700960d9c02f808b8fea08da042d29f0635017e305855f015218549ce81490a7d012e05a80030022003402588cb11f60e5c170404b8c96195c5408a9d14063604820831a805b072c05d81e3047a07fc016824e802700ac0068003039615e400985f704b2386c0c2820b01521bbc0798255223e06f4a2d4013801a004c01580030096192c32a8a5f153e2a7408f8a028097000c0088367001a072c46388cb0f920e5c1698de128b600b696282068057000c00680d90386072c01688671cfe019c9ce80390056231c3e48615010a003c16d81f5053a4b1402f87c30a5e43b2015c8670096192c51a88fd0055019e0e1826d07f21c52025c00d039639fc0e18011017608f406e838b053e0e4a024c03d140500b62fc85b5001a369404680a90e1a0954136939c80473ad41f3804b116d00862b38651001a0da406988cb0b320ecc1d89177118e14240108915134625248a5843f0361000e01181fd000600b475a8d61009221540a9805106d639c44638af707660ec43318235031e163c44a4049805a358475a8003004607f40088791118e232451b8115011604842c78975021a1c1407e8894805b0684001802302121e640fe800d10aa022c04a8011120e00341b480b5061219448bb9179016e027c94383b10b32231c03385090d7647ac0108915000a572488b89a3129200b42948048821306842da87990006008c0fe801110aa04243c8808b0ca2159c8bc88c704e6045402080d322ee419c94380670a1247ac3be8925222e1be42338195132e148c3988a38822b022c00881f10be627a40ad89ea811700444f08a5914e6022c53a404989ae0122084c00d0006008c04ac0170129000e0118403145e000c03acd611d6a00341b488c907ce199433180768007003406c8011004601d44838a2f02a2100c06980b901c6069400140d38ca2034c46340e3801a00440a881c3017208f41c592d503a501d603a8eb5004628bc92d807503423ad401188c70b0200345178151038600440e5865b146a23f41098687044a3204580817b0c7e00e4b5e84dd047d01de111810d04ca2aa455594a524e101d60118a2f00ee496c03a40d987ee094c13f4077804628bc20180110f9201d406985f300ee553a069c5670ca200341b488cb0b3209cc067c50902f901de99b892080eb003404781a08097195c32a8705021a08d40c7818d112a15b431387ad150d008e011804b03fa01dc6b0858d118e23240908a37027e043438282350316063c44a80cf0d3e04542b68074819f231c6b08a350cbe28dc03dc8c7119204842c6810d05a21c144928235131a0014235407783421e6403b802303fa004442a8025016a1e4403d80b680ef034c00681c302a20a1c05182cb021206bc17481cb03ee01dc121804b01b201e406740d99ac200340e584e10c7a19b400e90a881a700340e581c302a20a1c05182cb0046219c73f40cf9b8e050c5ac8a9e80a32ab45548adb1555008e0d085790096008c6b080510182231c84d864b0bee28d2060cd611556529409c40519ac216d4025858d03fa231c51b88c902421c14086813f046a24542bb818f1129008e0288855009607f4008800d00261e4446386550cae23240118aa914c23fc494f8c072bb5008e46386570caa192c2bc82d108c216a42fb8a5f02b6008a028c04b001a04240d780511ac21c1451b404b809621540d040a380ee0a72025c04b1479022e1a2815a80973ad4008804b0116028c3c8408b802201443c8404b80963ad43cc81fd0116028c05b807b016902de0088a8f03c902d6008800d06d2277c5308a5b14c63fc495885ed0201028e75a800d042a0a1c084829d10ce0ad2048cda903a9022e75a8051147207f4516807b82b628da029c5f5007901462bc800d042a072c0e18151050e090c14e82d3059611d4271964e80973ad43e481fd002200340128ab5155a012c028815b14cd012e05d81cb03860544143824300ee0a7416982cb0506378415e84751d39009605d800d0022072c00b821503c608f40ff824300520e3c0469698802702ec0e581e3047a07fca2f804c802305c400980b5001a072c025802500f600443ac80b70146014c36f8229034e231c3b68f6a80a700440098ab6802301ec0518167014601ec025809103ae004c00681cb011609d43078ad3041a16cc464808508c20e5c1608053035e4b14385824f071a2ab4a678a0528b205342f58a3300222b12055c00713f9028e06087e500f602dc05580d90cf2237c517882d250e028a05bc07b00960244009800d011626e451886792dd202149fc40ab81821f8c03d804b03ae00341b4836314b6296413d88ca80f7033c03d80c1010f1db44fb407b801a02440eb8013019e2b4c05588c701c623241cb808701821a7c05b9141024201ec08e83b1161627dc93482c31056034c19f411d86d227ec1118261203200a400a8fac810f03fc0438179025d02de0908a5913fa1a641d88ff28157075c04880e3018228bc3f280d90bca59c4055810a80f7030403d804b0122038c00981d70db61f743f28a6115064a1c95585e5021501ee05b807b019e04dc2f2856511923a0489491412516047409b85e503ae15949459141119244a474080910d3e00341b489fb04460afc80c8863105a2bd209bc04b03ae2a0c52d93a313fe))) (q (q (ReplayFast.packedGroup 6 0x3ad40fe80050d3e007c0458a2c801701dc00e80070f3201f4005809080fb0034001807d0dce001c0e58b8b012e232446383970302387ca088357034a094ca2f86390f8d025e006800300fa2e2c00e800703961f2404191b5012a232c1cb8e1f030102560d280a680fb1b9c0e5815903de5a7a03bc01d0022000c003804f001a0da42018a2f02a2034c05c80591ce20f9c09080758cc6088c135826f05422aac7d794dd1559016600680d905c61f2446381a506ad012e0fe800700b20f9ca688003000e0f9c00e804b1ce101660088003000e013c3cc8059004228ba02cc00300220162025c28d0009001e0258007003a26e400e80070576000a025c007002200340e5804b00fa001c00e8003000206ec03a80bb001a182c0b482590dd601e40c382cd2c7e07640ed841280eb4dbc0068a3b052628f2025c00703fa01d2021c4e10b5d000605d800d002222a416782eb16f62de437481ff0001001e2c6804b0086007451e8a37000e27da021c04b001a072c00180130f32007402180770123231c32b88c9147a28b41d8811680ef1b9c0e581c302a20a1c121824b01460ba416282a90596169c27185e90e8a117a021c01d00061c9c008804310da0272025c00d0396000c00986e7003a02ec025807711920e5c048837d00f708cc03d4091801a00440e58367040e4b1469e86250f8e139411b407b8dce003400881cb01b20b8c15e83730cda387caa68eb311c639a46a440778176000c00681cb00261b9c008807701920694a0880b104a60b1c145800f186d01de001800d00ee07f400e804b145a28dc46483b1118e048403d9261146901ee2c6892505a240a403d407784960b8a025c6e705d602ec3e4808305c646d4082802d857a190c5f384e50481007600e802d1d6a01dc46483e70242012c32a83630ca20ec453b8051851e3242025c095005a3ad403b83e71192024434f801f0cc604840068369003a0144045804a812b000c1468091805a01dc1554051805a000c03b83e71d6a23240fe80050d3e007c146805101173ad446480858762041a002c1211d6a0c3c6cf92630d9a09bc09f8c91046a266c002818d09a9012e4fd8a610096299203bc00d039600b400e801100ee01f61b38a37043628ea03bc1fd005a01d675a8a3b146e231c74486cd0a0e01ea028c01d145900b642a80030e4e00443cc802d009e01440108251032e29b2028c02d001a007404a402d801a000c00e8011004a00b400c803b009320f430581690296147a01dc2310dce0034008877907360d9c045402d803a009400681cb0006004c42a8a37032628b451a81b7109e4a7c9308c3a804b0034012802c803b000c008800d06d2100c00e804f00763ad41f388c90242012402880d30caa29cc53b804b13f90146008801d0076012400c800300a2018664081b280a3007401d82aa80930044001804f1d6a23241f38121001a070c20183690ef60544517806101a6198c1118261041e5af40828b93043e2d1c3748e7902ba1d3c24e8bff04fd00ee0088003003a013c42a8727001a1e64028803b002e00841288a6c80770144008804900321e64001801d0806003401d861f047a01a60e9814b2bf101460cb800280931e640088003003a013c517802101c5007600180bd000600740158eb508060044006836900a2574c46483e702420124001802b0022006400681c3039601a4afc83f700df1de49c8814b0aaa12647b484c70b4e073a034c00d000600ac0e9827f258a36e4032c1050ef24e443a48cff092a2e4a028c2b1000501266e3865500920294550804b8142088a015c00d038600440e5877b04860b74125806900ca57e447e8091071d007600681c30006072c373883d01b2308c03e801d1c3602340e7829d026a3da49c8851e803b308c16a86152bf20a74046838280271b9c454857905020b12005c0110db6008455787dd013d000e006836900263ad46b0800300a239c44638121021a1c0c09f8b0b044632444cd9567290654c400e84fb07de0fb45a1806f1575000e00180131d6a002c060802b118e232432a86570762324400ec085051e2aca005c0030806004c6b08eb5001a0da446483e70caa195c03b4003801601d4001801d0096040c0098eb5118e0c3c6cf80971946035a005c0131d6a00740258075118e35842c0800b027e025c008812c812f000c75a88c900560ec44638d61061e02fc07c82d680eb000c009801d080601d402fc00d06d20e0453a404b802224840968906803b00340098d611d6a000c00881cb0176012c00583670039002e6b08eb515522aaca52800b1b7d00ae0158a608097004c2018a370057358475a800d06d2231c464810d027e0484111401383421e640018011002600ac483804b0612008402f89e114e629d44fe8a6d0806453409881f880bf0044483800d06d200844f08a730f2e29d453682f525620402025c00d002e012c00680dd1716025a015c0130f32000c015805f0262231c4658273016e008452c80e714e502de00180110262232c463827303e20ecc04f8085016b00440d4409f80225a9a02fc00d047a017c42481c9049a093a02fc02b0097004c00180e0805700340e180030f32004c201808f00760a9c47e802b01b200440e588c70196157c2ff939d007203b4362812309b610a411c403b80222484010803a805700340478133018d) (ReplayFast.packedGroup 6 0x340e5809504bd006e00a8003001a100c0f580350346418c08895d3007a01d2003c003001a1e6400b86510082419c8bc925b000e142437f827323d500560778003800605c2009c0890019000e0098003002a00443c84015801a00440f583468027004c00e807b0036009c00a401b80f600b400e80130022000c00d82470de6215401881b5009b01340458a76806300c452c4027836a009c55d804d851e0c3448591ae805b0074009840300f6013400ac05103c200341b480151bea345441081210059014602f8a78802b00440068369157627b453b81e122f2005492d404d80f6006c0018403003a0044123885500a628ba00ec01d0036000c00980ad000600340e58c1d145a28ec6308a311b0228bc9438e8100a1007600d800d0006072c60e840300260044123836900f6007451e8a2f228228c4b388a3b1bea2084016d2790445007600d80030372006c001807b001a072c60e840302a9005600382008027000c00d80130f321c9c006801d002a00b4026836d06ee1dbc159883d1b72322468e8056809b00341b481e1004e296452d917904f6496a013c1b5004d00b6001801b003a005451681b51e9628f4013d081022d00560098011048e0034026808f005a0d9c10280271716025c00a81ff005203fc0054097947a0244955908101b6449c950860902c6055a048c0d514b100b60e58249038e1fec8788b8b03fe03fc14a945f0059023e00686df0022072c175808f06ce009c0488095838a023416440918dbe43c412f80290e7205ca047c14f0f920922026c6df0ede0acc3f8801704620e6a00ec00300360034008824706d2100c025801d147a078403d804d145d01ee00d80ad000500760068003003e0b8c3fd90f1003a03fc07b404b839605dc36f83770ede1fc441e8db919120b8c3df87511c422b7c1d64013801a00440e594b700265c940e38205044e09540f9836704da00e40e18db727ea049413e401b803604a400d8003001a072c02588671a623c34011404da2f2496c139817c8047072c5c5822704aa06140f6802303d607fca2d404b8f32006c00186f3009a01ec025808f145a28e45c28099145d023e0088a6714f22abc943808b8ca245e492d80e520cd01ee026801b002200341b48403009628bc8bc925b00be4504100800713b5017e0088aaf00a5013600d8003001a1604af1866d147a013400e83e91c95013637084e50ff60a0c91986451d162e4a01fc0112aa1008e37087fb094500760ff81cb03be0e3407f88c48037007400d8023007e0044a99858d145a046451d8c61250e1b4c6388bf707de014201fc01b0022008ca99801d000600340e58867013645e402691768047006c00e8003004600fa028c92d15c2242c46388c90cc62cea01fc855007e16040d5866d145a4a1c51d8c6114721b4c4178198809b0e5c03182c8807f000c379865122f2496c1398031250e00fc2f990670a1201448f5403f802227ac02f89ec8063163400881f100a5008e2c688550de6004400681cb004645e41cb82c900c65af48bb838f0be607c41f4803e80471fc4370911f0099006e5178003011e008c00e801b034600c202fc82f00f500c60088e41094e017c03b8fd0803702ec001808f004600740d195d31c82024400d8ab3153e526c59f8c6106b24a840b28d8319f225a200dc0912ba600341b48c0701162a047988aa11fa236047fa866d0da6325cb2c801b006224dc3ed896713465502048c01111d627aa047c04b145d009e013819b03f5022e6038bbd02ca4a84306408382da1e1c1738b2f102601f6046820880f7301c248811a80ef192c6bd405f93d627b46e089e68047007400880030566006437087f1001a0d9c7a58a750f0a07040d6826703fe09dc014401d803a28e4001800d03d6100c1b483aa803b008c006840310aa000c00e8053011e0512029c00d06d219442b391790082231c8338b6f008f14241004023800600340f584030046011c02f805300ea00f40d18a3480eb02ec43382eb055e09a42d840538806000c00681eb008e017c025d0630005011e0018023001a07ac1b48047009629d4029807514e203a415c40758806003401e814480a7000c0068403011e014c0178a7080973d2c0014047804600340f5801113c2011c4f381910095011e37087f1001a07ac201803d008e012e433813c8047004400681eb0032100c2f0801d00be1e140a04021802200341b489eb077227b200ec0111e9624840178906800f159c2f9857a8007000c0b84005801a04d401240038022001c001801d1ce20e5c002800d033a00340018007003a100c0108a7314ee0a4c53c4021803a000c1f38e71024200341b480748017072ca2f81db0c7d000e002801d0022000c003804f0f32002c0108a73015629e2005c0050022000c003801d001a072c005836700462324463839700962e2c08981cc809700340e5804b06ae0694129945f0c721712025c00d002218fc15e863d2d7a46d42728203037d008e00e800700061b9c00681cb0f92020c8da822b020a008c46583971c3e4fd45c5818080471f240538095085e2e2c27281ff27e9002e005800d000a000c00e81c301b2007c0d2807a803f070c5c5825527ea36ec31d8c252bf1002e001800d1152160414d4005800e07f4025800b07ce0014011865102550016003801d001639c41f380770096)) (q (ReplayFast.packedGroup 6 0x14008800b003200340e58c1d002603fc30f8068800f00040058009001a012c0134005802e00060058003001200440028eb50002013c07a800f195623241f38007024219441468a2d05320ec45418aab18c2042a007c00b0006000407a80110012001475a8987003232ac1f3865100c2001e00a80028003002c0018987002200640048759001a072c00383670002182c2af806b271a11ec0ff81fb039a02342d2800f030e01e2000c0010016001400183e70c96005654e876b140500060058007000a3ad40018987001200340e5800103ce23241cb8207258a28dc691876b1ab9001e0058003123e261c0088019001200340e58403038602f41088021000e0054082801b006e01ba00dc009001a57e467f92c504fd00560018987001a070c00480110032072c0e9945f00de57e2003c0bb001a02a4003829d0b6208b42388b92800f02ec006800900061d64142808d0b4e003c5818495288e139c01495f903a609fc0828245007100160058003123e261c0048011032e001402780f5002a001c06f80910ed6367ca478424802b002c001800501ea0044004804f130e003448f8403000e008400f801a800b002c00189870012065c48f80110032003400280492ba60084201803a8017005400b800d02da002412481dd0a2e0824008800b03fe11cc00e833701010076006816d001209240ee85170412072c14880030eb2071c1314017815a002200ac00b156e000a005c00d0016002412487c9118e05b440282090106461c517925b005d002e005801d002a005c75a83e7119219441b186570762024c53b4017802a0074004800b032e1e6442a80090e4e00440278251145a28bc4f18d7d000e28d200ac0171d6a007400588c9072e005451780851459005600480030eb200344548581157a126c00a810501862e4a00bc01d00061d640068017046202ca00ec00d0012002c0e184030022013c0bf801d10aa0086004872705ca28d200ec1510016038c00681c30022072c0ec81cd2d7a0a8a00dc0590011002e010801b07ce002c008801d145a01dc4ed40218036192c005800900061d64008800d0562007451a860b0abe05a4075938d0dd605640f7884309ea085c0b788650b5601f4014401d8012064c51a401b8016009475a800b017600240018759001a072c0b5823111920e5c00a8105168e006c2d681cd039e16c425c82211115006e05d8009001a0a1404682eb003605d40ac802900862e4a00dc009001a04145a380030eb2072c0e880650e96086406240158396517c0ef8be70c7d002e015800982e200540018009003a00d4513816d005a002c2b386510252000c3ac800d1c4a2cac104400b8012007400a8003006a006c0108023001a05b400187590022072c01881ff04125af4a2f81df0016076c458889d0c82357c3904031801a000c3ac847d052e2b04093889d0dc62e4c2888642804700540018759001a099c424802310ce0a52016c003006a005400880b50ec203c2010c0150006007401a816d0012289c008800d03962a5c490865b119632ac1cb87c9039e02bc093401d8036002400a86f30006215400e80331c5600843288027005a232c1d9804c805b000c0198011016a17cc036402780061d64008800d0dc2099c3f89617035a07fc014836704ed008600d801d0012004400a800d006200fc01380210339009e00680030066005400881cb1242232c46383970f92009c01680030eb2004400681cb00c65af42d082a308c209c201fc00d00061d640e586e104ce1fc411e80dd002e026cb0b81ad223e2e2c118824100520b7c12d80cd1c76521a018c00d000600cc00a81cb0cb6044400b802f0042073c13e82a301fe2e4c40980268043157c008801900061d6400681ff0392008440286b90306009c79786b100a900be008800d025a241c00b80030eb2072c03196bd005e002c151856309f209c2017c1bd00410076017801502da00340e58021039e018c00e80310ace00fc2cd4031801228ba00ec015001a072c0b68021039e007401782b30012000c3ac8651230238b453685ff00621b946228b1d1366016a018c01502da000c3ac802104e211cc2af800d0396073c159825d2b5a204c02e84db05b22fac4299704805f0054004801d001a0acc0b680030eb200440e58021039e09c403196bd08c20024008812d120e28bc5b1898e8043000c3ac800d0392071402e401d80220024490801502da000c3ac800d039628bc00e88cb072e073c0578270803b00248c3401b802200240018015001a07ac01a801d006200bc48380330ca2159c00d840306d2166c010807120ce232c01ec047118d00c600681c300223204018881300fe009c5c58b93001500c60bd8072803b0054004801b000600340f58033006a100c00883690222248432d88cb118e09cc3e48027003a033c833401d801a070c0e5801d005b09f40e78b930336083a00ec00d038600440e596bd003a0a8c0ec40278dc606b200ec0030eb200340e58063033e168423088068037000c00a800d03d600d40e187590dc2036413381850fe2585c11381ad005209dc03380fb0072074c208818880130054001801b003a00243b480348013006c00e801500061d64008800d010638ac831847f03460444013802d0c9619c46838008805b02ec2d84027811a09a44098256803b005400187590022) (q (ReplayFast.packedGroup 2 0x21c51e800f000e000400486df2c2e00340ff8005001600440ce400f80061d64000800902be1b7cb0b8029021e100c007801302c20014184801100120004123800d06d228bc3288599007a45e2009c01110aa00140048001048e1c9c02280c70f9203448348d16801f000c3ac80010012057c36f96170052) (ReplayFast.packedGroup 0 0x4ec0b8800b0006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h27 h58 h59 h61 h63 h64 h91 h100 h110 h122 h125 h127 h188 h191
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2788,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z957,Z4039,Z957,Z957⟩,(R (R Z1586 u91 91) u127 127),Z2255⟩,⟨⟨Z453,Z2905,Z453,Z453⟩,⟨(R u70 Z1099 70),Z4124,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,(R u63 Z2399 63)⟩,⟨⟨Z618,(R Z3312 u127 127),Z618,Z618⟩,(R Z1263 u91 91),(R u6 Z1918 6),Z2560⟩,⟨⟨(R Z787 u72 72),Z3608,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1460,(R u121 Z2102 121),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u63 Z2808 63),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z988,Z4057,Z988,Z988⟩,Z1626,Z2276⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u121 Z2944 121),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1142 71),Z4142,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,Z2437⟩,⟨⟨(R u6 Z653 6),Z3372,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1306,(R u7 Z1968 7),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z826 65),Z3668,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1486,(R (R Z2143 u58 58) u170 170),Z2706⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2836,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1028 u5 5),(R (R Z4075 u27 27) u91 91),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1649 1),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R Z552 u140 140),(R Z3104 u122 122),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1178,Z4162,Z1178,Z1178⟩,(R u100 Z1842 100),(R Z2484 u110 110)⟩,⟨⟨(R u7 Z706 7),Z3427,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u71 Z2004 71),Z2630⟩,⟨⟨(R Z868 u2 2),Z3773,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1510,(R (R Z2195 u59 59) u171 171),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z417,(R (R Z2884 u64 64) u184 184),Z417,Z417⟩,⟨Z1057,Z4095,Z1057,Z1057⟩,Z1693,Z2345⟩,⟨⟨Z576,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z576,Z576⟩,(R Z1212 u72 72),Z1883,(R u121 Z2519 121)⟩,⟨⟨Z752,Z3517,Z752,Z752⟩,(R Z1423 u91 91),(R Z2061 u72 72),Z2652⟩,⟨⟨Z898,Z4021,Z898,Z898⟩,Z1530,Z2223,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z973 u148 148),Z4043,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2259⟩,⟨⟨Z460,Z2909,Z460,Z460⟩,⟨Z1105,Z4128,Z1105,Z1105⟩,Z1763,Z2410⟩,⟨⟨(R Z627 u69 69),Z3317,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1277,(R u6 Z1924 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z792,Z3632,Z792,Z792⟩,Z1471,(R u121 Z2109 121),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2813,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z994,Z4061,Z994,Z994⟩,Z1630,Z2283⟩,⟨⟨Z513,(R u121 Z3039 121),Z513,Z513⟩,⟨(R u71 Z1150 71),Z4147,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1828 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3378,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1317 u122 122),(R u7 Z1976 7),Z2600⟩,⟨⟨(R u65 Z834 65),Z3696,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1491,(R (R Z2164 u110 110) u122 122),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2845,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z4081,Z1035,Z1035⟩,(R u1 Z1656 1),Z2331⟩,⟨⟨Z556,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z556,Z556⟩,(R Z1187 u8 8),(R u100 Z1849 100),Z2488⟩,⟨⟨(R u71 Z721 71),Z3446,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1400 u27 27),Z2025,Z2639⟩,⟨⟨Z876,Z3817,Z876,Z876⟩,Z1514,Z2203,Z2753⟩⟩,⟨⟨⟨Z427,Z2889,Z427,Z427⟩,⟨(R u6 Z1069 6),Z4099,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1710,Z2353⟩,⟨⟨Z580,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z580,Z580⟩,Z1216,Z1890,(R u121 Z2528 121)⟩,⟨⟨(R Z761 u8 8),Z3525,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1428,(R u57 Z2072 57),Z2660⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4025,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1534,Z2229,Z2771⟩⟩⟩,⟨⟨⟨⟨Z141,Z2800,Z141,Z141⟩,⟨Z978,(R (R Z4048 u27 27) u91 91),Z978,Z978⟩,Z1618,(R u100 Z2263 100)⟩,⟨⟨(R Z469 u66 66),(R u57 Z2927 57),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1120 7),Z4133,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1773 100),Z2419⟩,⟨⟨(R u6 Z635 6),Z3321,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1941 70),Z2574⟩,⟨⟨(R u1 Z802 1),Z3641,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),Z2124,Z2691⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2819,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1001,(R (R Z4067 u27 27) u91 91),Z1001,Z1001⟩,Z1635,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3084,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u71 Z1156 71),Z4151,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1832 100),Z2467⟩,⟨⟨Z686,Z3385,Z686,Z686⟩,(R Z1321 u122 122),(R u71 Z1991 71),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z847,Z3743,Z847,Z847⟩,Z1496,(R (R Z2168 u110 110) u122 122),Z2729⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z2857 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z4085,Z1043,Z1043⟩,(R u65 Z1673 65),Z2335⟩,⟨⟨Z564,(R (R (R Z3205 u110 110) u122 122) u125 125),Z564,Z564⟩,Z1194,Z1860,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z729 71),Z3489,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,Z2040,Z2643⟩,⟨⟨Z884,Z3854,Z884,Z884⟩,Z1519,Z2215,Z2757⟩⟩,⟨⟨⟨Z434,Z2893,Z434,Z434⟩,⟨(R u6 Z1076 6),Z4115,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1721 100),(R u63 Z2385 63)⟩,⟨⟨(R Z601 u5 5),Z3304,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1234 57),(R Z1901 u69 69),Z2537⟩,⟨⟨Z771,Z3553,Z771,Z771⟩,Z1439,(R u57 Z2080 57),Z2675⟩,⟨⟨Z931,Z4029,Z931,Z931⟩,(R u63 Z1549 63),Z2236,Z2780⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2804,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z982,Z4053,Z982,Z982⟩,Z1622,(R u100 Z2267 100)⟩,⟨⟨Z474,(R u121 Z2937 121),Z474,Z474⟩,⟨(R u7 Z1127 7),Z4137,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1778 100),(R Z2432 u127 127)⟩,⟨⟨(R u6 Z647 6),Z3351,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1298,(R Z1952 u110 110),Z2583⟩,⟨⟨(R u1 Z811 1),Z3651,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,(R (R Z2138 u58 58) u170 170),Z2700⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u63 Z2824 63),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1019,(R (R Z4071 u27 27) u91 91),Z1019,Z1019⟩,Z1639,Z2317⟩,⟨⟨Z532,(R Z3099 u122 122),Z532,Z532⟩,⟨Z1170,Z4156,Z1170,Z1170⟩,(R u100 Z1836 100),Z2471⟩,⟨⟨(R u7 Z700 7),Z3412,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R u71 Z1999 71),Z2625⟩,⟨⟨Z858,Z3754,Z858,Z858⟩,Z1502,Z2188,Z2738⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2863,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1053 u69 69),Z4091,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1681 65),Z2340⟩,⟨⟨Z569,(R (R (R Z3209 u110 110) u122 122) u125 125),Z569,Z569⟩,Z1202,(R Z1876 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z739,Z3500,Z739,Z739⟩,Z1419,(R u100 Z2048 100),Z2647⟩,⟨⟨(R Z894 u66 66),Z4016,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1525,Z2219,Z2761⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2899,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1091 70),Z4119,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,(R u63 Z2394 63)⟩,⟨⟨Z610,Z3308,Z610,Z610⟩,(R u121 Z1251 121),(R u6 Z1909 6),Z2547⟩,⟨⟨Z778,Z3598,Z778,Z778⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2093 121),(R u100 Z2679 100)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4034,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1563,(R u100 Z2251 100),Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2790,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,Z4040,Z958,Z958⟩,Z1587,Z2256⟩,⟨⟨Z454,Z2906,Z454,Z454⟩,⟨(R u70 Z1100 70),Z4125,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1744 u66 66),(R u63 Z2401 63)⟩,⟨⟨Z619,(R Z3313 u127 127),Z619,Z619⟩,Z1269,(R u6 Z1920 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z789 u72 72),Z3610,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1462,(R u121 Z2104 121),Z2684⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2809,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z4058,Z989,Z989⟩,Z1627,Z2278⟩,⟨⟨Z501,(R (R (R u121 Z2945 121) u122 122) u125 125),Z501,Z501⟩,⟨(R u71 Z1144 71),Z4143,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u67 67),Z2439⟩,⟨⟨(R u70 Z661 70),Z3373,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1307,(R u7 Z1971 7),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z828 65),Z3670,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1487,Z2147,Z2707⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2838,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1031,Z4077,Z1031,Z1031⟩,(R u1 Z1650 1),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R Z553 u140 140),Z3158,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1181,Z4163,Z1181,Z1181⟩,(R u100 Z1846 100),(R Z2485 u110 110)⟩,⟨⟨(R u71 Z714 71),Z3441,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,Z2005,Z2632⟩,⟨⟨Z872,Z3810,Z872,Z872⟩,Z1511,(R (R Z2196 u59 59) u171 171),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z421,(R (R Z2885 u64 64) u184 184),Z421,Z421⟩,⟨(R u6 Z1063 6),Z4096,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,Z2346⟩,⟨⟨Z577,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z577,Z577⟩,(R Z1213 u72 72),Z1884,(R u121 Z2522 121)⟩,⟨⟨Z755,Z3519,Z755,Z755⟩,(R Z1424 u91 91),Z2064,Z2654⟩,⟨⟨Z902,Z4022,Z902,Z902⟩,Z1531,Z2224,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z975 u148 148),Z4044,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R u100 Z2260 100)⟩,⟨⟨Z463,Z2910,Z463,Z463⟩,⟨Z1110,Z4129,Z1110,Z1110⟩,(R (R Z1768 u3 3) u36 36),Z2412⟩,⟨⟨(R Z628 u69 69),Z3318,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1283,(R u6 Z1925 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z3633,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1475,Z2112,Z2688⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u63 Z2814 63),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,(R (R Z4063 u27 27) u91 91),Z998,Z998⟩,Z1632,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z3050 u91 91) u127 127),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1152 71),Z4148,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1829 100),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u70 Z673 70),Z3380,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1318 u122 122),(R u7 Z1977 7),Z2606⟩,⟨⟨(R u65 Z837 65),Z3697,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1492,(R Z2165 u110 110),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z2853 u127 127),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z4082,Z1037,Z1037⟩,(R u1 Z1659 1),Z2332⟩,⟨⟨Z557,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z557,Z557⟩,(R Z1189 u8 8),(R u100 Z1850 100),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z723 71),Z3469,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,(R (R Z2033 u8 8) u36 36),Z2640⟩,⟨⟨Z878,Z3818,Z878,Z878⟩,Z1516,Z2206,Z2754⟩⟩,⟨⟨⟨Z428,Z2890,Z428,Z428⟩,⟨(R u6 Z1071 6),Z4100,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1715 u2 2) u36 36),Z2354⟩,⟨⟨Z590,Z3301,Z590,Z590⟩,(R u57 Z1223 57),Z1892,(R u121 Z2529 121)⟩,⟨⟨(R Z763 u8 8),Z3545,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1430,(R u57 Z2074 57),Z2662⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4026,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u63 Z1538 63),Z2230,Z2776⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2801,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z979,Z4049,Z979,Z979⟩,Z1619,(R u100 Z2264 100)⟩,⟨⟨(R Z471 u66 66),(R u57 Z2928 57),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1122 7),Z4134,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1774 100),Z2421⟩,⟨⟨(R u6 Z638 6),Z3323,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1944 70),Z2577⟩,⟨⟨(R u1 Z804 1),Z3642,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),Z2126,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u63 Z2820 63),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,(R (R Z4068 u27 27) u91 91),Z1002,Z1002⟩,Z1636,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3085,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1158,Z4153,Z1158,Z1158⟩,(R u100 Z1833 100),Z2468⟩,⟨⟨(R u7 Z691 7),Z3386,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1375,(R u71 Z1993 71),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z849,Z3746,Z849,Z849⟩,Z1497,(R (R Z2169 u110 110) u122 122),Z2730⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z2858 u127 127),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1045,Z4086,Z1045,Z1045⟩,(R u65 Z1675 65),Z2336⟩,⟨⟨Z565,(R (R Z3206 u122 122) u125 125),Z565,Z565⟩,Z1196,Z1869,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z730 71),Z3491,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,(R u100 Z2042 100),Z2644⟩,⟨⟨Z886,Z3866,Z886,Z886⟩,Z1520,Z2216,Z2758⟩⟩,⟨⟨⟨Z437,Z2894,Z437,Z437⟩,⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1722 100),(R u63 Z2388 63)⟩,⟨⟨(R Z602 u5 5),Z3305,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1235 57),(R Z1902 u69 69),Z2541⟩,⟨⟨Z772,Z3555,Z772,Z772⟩,Z1440,(R u57 Z2081 57),(R u100 Z2676 100)⟩,⟨⟨Z937,Z4030,Z937,Z937⟩,(R u63 Z1550 63),Z2239,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2805,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z4054,Z984,Z984⟩,Z1623,Z2268⟩,⟨⟨Z478,(R u121 Z2938 121),Z478,Z478⟩,⟨(R u7 Z1129 7),Z4138,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1780 100),(R Z2433 u127 127)⟩,⟨⟨(R u6 Z648 6),Z3352,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1300,Z1958,Z2586⟩,⟨⟨(R Z814 u145 145),Z3661,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1483,(R (R Z2140 u58 58) u170 170),Z2701⟩⟩,⟨⟨⟨Z368,Z2829,Z368,Z368⟩,⟨Z1022,(R (R Z4072 u27 27) u91 91),Z1022,Z1022⟩,Z1640,Z2320⟩,⟨⟨(R Z548 u140 140),(R Z3100 u122 122),(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1172,Z4158,Z1172,Z1172⟩,(R u100 Z1837 100),Z2481⟩,⟨⟨(R u7 Z701 7),Z3413,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R u71 Z2000 71),Z2626⟩,⟨⟨Z860,Z3756,Z860,Z860⟩,Z1505,(R (R Z2191 u59 59) u171 171),Z2742⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z2880 u64 64) u184 184),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1054 u69 69),Z4092,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1682 65),Z2341⟩,⟨⟨Z570,(R (R Z3210 u110 110) u122 122),Z570,Z570⟩,Z1204,Z1879,(R u57 Z2506 57)⟩,⟨⟨Z745,Z3501,Z745,Z745⟩,Z1420,(R u100 Z2049 100),Z2648⟩,⟨⟨(R Z895 u66 66),(R (R Z4017 u27 27) u91 91),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1526,Z2220,Z2762⟩⟩,⟨⟨⟨Z448,Z2900,Z448,Z448⟩,⟨(R u70 Z1093 70),Z4120,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1730 100),Z2395⟩,⟨⟨Z612,Z3309,Z612,Z612⟩,(R u121 Z1252 121),(R u6 Z1912 6),Z2548⟩,⟨⟨Z781,Z3602,Z781,Z781⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2096 121),Z2680⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4035,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R (R Z1582 u91 91) u127 127),Z2252,Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2791,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z963,Z4041,Z963,Z963⟩,Z1590,(R u100 Z2257 100)⟩,⟨⟨Z457,Z2907,Z457,Z457⟩,⟨(R u70 Z1102 70),Z4126,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2404⟩,⟨⟨Z622,(R Z3314 u127 127),Z622,Z622⟩,Z1274,(R u6 Z1921 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z790 u72 72),Z3611,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1466,(R u121 Z2106 121),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u63 Z2811 63),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z4059,Z990,Z990⟩,Z1628,Z2280⟩,⟨⟨Z504,(R u121 Z3027 121),Z504,Z504⟩,⟨(R u71 Z1146 71),Z4144,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1826 100),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3375,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1309,(R u7 Z1973 7),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3689,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,Z2152,Z2712⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2839,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z4079,Z1032,Z1032⟩,(R u1 Z1653 1),(R Z2328 u125 125)⟩,⟨⟨Z554,Z3178,Z554,Z554⟩,⟨(R Z1184 u8 8),Z4165,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u100 Z1847 100),Z2486⟩,⟨⟨(R u71 Z717 71),Z3443,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,Z2011,Z2637⟩,⟨⟨Z873,Z3811,Z873,Z873⟩,Z1512,Z2201,(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z424,Z2887,Z424,Z424⟩,⟨(R u6 Z1065 6),Z4097,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1699,Z2348⟩,⟨⟨Z578,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z578,Z578⟩,(R Z1214 u72 72),Z1886,(R u121 Z2523 121)⟩,⟨⟨Z758,Z3521,Z758,Z758⟩,(R Z1425 u91 91),(R u57 Z2067 57),Z2656⟩,⟨⟨Z905,Z4023,Z905,Z905⟩,Z1532,Z2226,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2796,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z976 u148 148),Z4045,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2261⟩,⟨⟨Z466,Z2911,Z466,Z466⟩,⟨(R u7 Z1116 7),Z4130,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1769 u3 3) u36 36),Z2413⟩,⟨⟨(R Z631 u69 69),Z3319,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1286,(R u70 Z1935 70),Z2568⟩,⟨⟨(R u1 Z798 1),Z3635,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1476 u125 125),Z2117,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u63 Z2815 63),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,(R (R Z4064 u27 27) u91 91),Z999,Z999⟩,Z1633,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z522 u67 67),Z3052,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1153 71),Z4149,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1830 100),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3382,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1319 u122 122),(R u7 Z1978 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z840,Z3703,Z840,Z840⟩,Z1493,(R (R Z2166 u110 110) u122 122),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z391 u137 137),(R Z2854 u127 127),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1039,Z4083,Z1039,Z1039⟩,(R Z1661 u161 161),Z2333⟩,⟨⟨Z560,(R (R (R Z3184 u58 58) u64 64) u190 190),Z560,Z560⟩,Z1191,(R u100 Z1851 100),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z726 71),Z3470,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,(R (R Z2034 u8 8) u36 36),Z2641⟩,⟨⟨Z880,Z3823,Z880,Z880⟩,Z1517,Z2209,Z2755⟩⟩,⟨⟨⟨Z431,Z2891,Z431,Z431⟩,⟨(R u6 Z1073 6),Z4113,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1716 u2 2) u36 36),Z2382⟩,⟨⟨Z596,Z3302,Z596,Z596⟩,(R u57 Z1225 57),Z1895,(R u121 Z2531 121)⟩,⟨⟨Z768,Z3546,Z768,Z768⟩,Z1431,(R u57 Z2076 57),Z2665⟩,⟨⟨Z925,Z4027,Z925,Z925⟩,(R u63 Z1543 63),Z2233,Z2777⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2802,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z980,Z4050,Z980,Z980⟩,Z1620,Z2265⟩,⟨⟨(R Z472 u66 66),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1124 7),Z4135,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1775 100),(R Z2429 u127 127)⟩,⟨⟨(R u6 Z642 6),Z3327,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1947 70),Z2579⟩,⟨⟨(R u1 Z806 1),Z3644,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),Z2128,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u63 Z2821 63),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,(R (R Z4069 u27 27) u91 91),Z1003,Z1003⟩,Z1637,Z2313⟩,⟨⟨Z527,Z3096,Z527,Z527⟩,⟨Z1163,Z4154,Z1163,Z1163⟩,(R u100 Z1834 100),Z2469⟩,⟨⟨(R u7 Z694 7),Z3388,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1386,(R u71 Z1994 71),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z854,Z3749,Z854,Z854⟩,Z1499,Z2170,Z2733⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2859,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1048,Z4087,Z1048,Z1048⟩,(R u65 Z1676 65),Z2337⟩,⟨⟨Z566,(R (R (R Z3207 u110 110) u122 122) u125 125),Z566,Z566⟩,Z1198,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z732 71),Z3495,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,(R u100 Z2043 100),Z2645⟩,⟨⟨Z889,Z3868,Z889,Z889⟩,Z1522,Z2217,Z2759⟩⟩,⟨⟨⟨Z440,Z2896,Z440,Z440⟩,⟨(R u70 Z1086 70),Z4117,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,(R u63 Z2390 63)⟩,⟨⟨Z607,Z3306,Z607,Z607⟩,(R Z1237 u27 27),(R Z1904 u69 69),Z2542⟩,⟨⟨Z775,Z3583,Z775,Z775⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2083 57),Z2677⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4032,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1555 u27 27),Z2242,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2806,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z985,Z4055,Z985,Z985⟩,Z1624,(R u100 Z2269 100)⟩,⟨⟨Z481,(R u121 Z2942 121),Z481,Z481⟩,⟨(R u7 Z1130 7),Z4140,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,(R Z2434 u127 127)⟩,⟨⟨(R u6 Z650 6),Z3353,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1301,(R u7 Z1965 7),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3663,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1484,(R (R Z2141 u58 58) u170 170),Z2703⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2833,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),(R (R Z4073 u27 27) u91 91),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R Z550 u140 140),(R Z3101 u122 122),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1174,Z4159,Z1174,Z1174⟩,(R u100 Z1839 100),(R Z2482 u110 110)⟩,⟨⟨(R u7 Z703 7),Z3415,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R u71 Z2002 71),Z2627⟩,⟨⟨Z863,Z3757,Z863,Z863⟩,Z1508,(R (R Z2193 u59 59) u171 171),Z2745⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z2881 u64 64) u184 184),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1055 u69 69),Z4093,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1684 65),Z2342⟩,⟨⟨Z574,(R u63 Z3231 63),Z574,Z574⟩,Z1207,Z1880,Z2511⟩,⟨⟨Z746,Z3505,Z746,Z746⟩,Z1421,Z2051,Z2649⟩,⟨⟨(R Z896 u66 66),Z4018,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1528,Z2221,Z2764⟩⟩,⟨⟨⟨Z450,Z2902,Z450,Z450⟩,⟨(R u70 Z1095 70),Z4121,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1731 100),(R u63 Z2396 63)⟩,⟨⟨Z613,Z3310,Z613,Z613⟩,(R u121 Z1260 121),(R u6 Z1914 6),Z2551⟩,⟨⟨Z784,Z3603,Z784,Z784⟩,Z1457,(R u121 Z2098 121),(R u100 Z2681 100)⟩,⟨⟨Z951,Z4037,Z951,Z951⟩,(R (R Z1583 u91 91) u127 127),Z2253,Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2792,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z972 u148 148),Z4042,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1609 u64 64) u160 160),(R u100 Z2258 100)⟩,⟨⟨Z459,Z2908,Z459,Z459⟩,⟨(R u70 Z1103 70),Z4127,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,Z2409⟩,⟨⟨Z625,(R Z3315 u127 127),Z625,Z625⟩,Z1275,(R u6 Z1923 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z791 u72 72),Z3613,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1468,(R u121 Z2107 121),Z2686⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2812,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,Z4060,Z991,Z991⟩,Z1629,Z2281⟩,⟨⟨Z507,(R u121 Z3028 121),Z507,Z507⟩,⟨(R u71 Z1148 71),Z4145,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1827 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3376,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1312,(R u7 Z1974 7),Z2594⟩,⟨⟨(R u65 Z832 65),Z3690,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1490,Z2158,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2844,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1034,Z4080,Z1034,Z1034⟩,(R u1 Z1655 1),Z2330⟩,⟨⟨Z555,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z555,Z555⟩,(R Z1186 u8 8),(R u100 Z1848 100),(R Z2487 u110 110)⟩,⟨⟨(R u71 Z720 71),Z3445,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,Z2019,Z2638⟩,⟨⟨Z875,Z3816,Z875,Z875⟩,Z1513,Z2202,(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z425,Z2888,Z425,Z425⟩,⟨(R u6 Z1067 6),Z4098,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1701,Z2351⟩,⟨⟨Z579,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z579,Z579⟩,(R Z1215 u72 72),Z1889,(R u121 Z2525 121)⟩,⟨⟨(R Z760 u8 8),Z3524,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1426 u91 91),(R u57 Z2070 57),Z2658⟩,⟨⟨Z911,Z4024,Z911,Z911⟩,Z1533,Z2227,Z2770⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2797,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z977 u148 148),Z4046,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1614,Z2262⟩,⟨⟨(R Z468 u66 66),(R u57 Z2926 57),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1118 7),Z4132,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1771 u3 3) u36 36),Z2415⟩,⟨⟨Z633,Z3320,Z633,Z633⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1938 70),Z2570⟩,⟨⟨(R u1 Z800 1),Z3637,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1477 u125 125),Z2122,(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u63 Z2817 63),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,(R (R Z4066 u27 27) u91 91),Z1000,Z1000⟩,Z1634,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3083,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R u71 Z1155 71),Z4150,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1831 100),Z2466⟩,⟨⟨(R Z682 u110 110),Z3384,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1320 u122 122),(R u71 Z1988 71),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z845,Z3742,Z845,Z845⟩,Z1494,(R Z2167 u122 122),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z2856 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z4084,Z1041,Z1041⟩,(R u65 Z1670 65),Z2334⟩,⟨⟨Z561,Z3199,Z561,Z561⟩,Z1193,Z1852,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z727 71),Z3472,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,(R u100 Z2038 100),Z2642⟩,⟨⟨Z882,Z3824,Z882,Z882⟩,Z1518,Z2214,Z2756⟩⟩,⟨⟨⟨Z433,Z2892,Z433,Z433⟩,⟨(R u6 Z1074 6),Z4114,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1720 100),Z2383⟩,⟨⟨Z599,Z3303,Z599,Z599⟩,(R u57 Z1226 57),(R Z1900 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z769,Z3550,Z769,Z769⟩,Z1434,(R u57 Z2078 57),Z2674⟩,⟨⟨Z928,Z4028,Z928,Z928⟩,(R u63 Z1544 63),Z2235,Z2778⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2803,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z981,Z4052,Z981,Z981⟩,Z1621,(R u100 Z2266 100)⟩,⟨⟨(R Z473 u66 66),(R u121 Z2936 121),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1126 7),Z4136,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1777 100),(R Z2431 u127 127)⟩,⟨⟨(R u6 Z644 6),Z3328,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1950 70),Z2580⟩,⟨⟨(R u1 Z808 1),Z3645,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,Z2135,Z2695⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u63 Z2823 63),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,(R (R Z4070 u27 27) u91 91),Z1004,Z1004⟩,Z1638,Z2315⟩,⟨⟨Z528,Z3097,Z528,Z528⟩,⟨Z1168,Z4155,Z1168,Z1168⟩,(R u100 Z1835 100),Z2470⟩,⟨⟨(R u7 Z695 7),Z3390,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u71 Z1997 71),Z2623⟩,⟨⟨Z856,Z3752,Z856,Z856⟩,Z1500,Z2181,Z2736⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2862,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z4088,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2339⟩,⟨⟨Z567,(R (R Z3208 u110 110) u125 125),Z567,Z567⟩,Z1200,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z735,Z3498,Z735,Z735⟩,Z1418,Z2045,Z2646⟩,⟨⟨(R Z892 u66 66),Z4015,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1523,Z2218,Z2760⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2897,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1089 70),Z4118,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,(R u63 Z2392 63)⟩,⟨⟨Z609,Z3307,Z609,Z609⟩,(R u121 Z1249 121),Z1905,Z2545⟩,⟨⟨Z777,Z3585,Z777,Z777⟩,(R (R Z1451 u61 61) u157 157),Z2086,Z2678⟩,⟨⟨(R (R Z948 u67 67) u91 91),(R (R Z4033 u27 27) u91 91),(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1562,Z2250,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2807,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z4056,Z986,Z986⟩,Z1625,Z2272⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u121 Z2943 121),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1139 71),Z4141,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,Z2435⟩,⟨⟨(R u6 Z651 6),Z3359,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1303,(R u7 Z1967 7),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3665,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1485,(R (R Z2142 u58 58) u170 170),Z2704⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2835,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),(R (R Z4074 u27 27) u91 91),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1647 1),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R Z551 u140 140),(R Z3102 u122 122),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1176,Z4160,Z1176,Z1176⟩,(R u100 Z1841 100),(R Z2483 u110 110)⟩,⟨⟨(R u7 Z704 7),Z3417,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u71 Z2003 71),Z2629⟩,⟨⟨(R Z866 u2 2),Z3769,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1509,(R (R Z2194 u59 59) u171 171),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z2883 u64 64) u184 184),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1056 u69 69),Z4094,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1687,Z2343⟩,⟨⟨Z575,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z575,Z575⟩,(R Z1210 u72 72),Z1881,(R u121 Z2516 121)⟩,⟨⟨Z749,Z3506,Z749,Z749⟩,(R Z1422 u91 91),(R u100 Z2054 100),Z2651⟩,⟨⟨(R Z897 u66 66),Z4019,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1529,Z2222,Z2765⟩⟩,⟨⟨⟨Z451,Z2903,Z451,Z451⟩,⟨(R u70 Z1097 70),Z4123,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1733 100),(R u63 Z2398 63)⟩,⟨⟨Z616,(R Z3311 u127 127),Z616,Z616⟩,(R u121 Z1261 121),(R u6 Z1915 6),Z2553⟩,⟨⟨(R Z786 u72 72),Z3606,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1459,(R u121 Z2100 121),Z2682⟩,⟨⟨Z952,Z4038,Z952,Z952⟩,(R (R Z1585 u91 91) u127 127),(R u100 Z2254 100),Z2787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
