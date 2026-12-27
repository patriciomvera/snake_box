import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2314781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1157564758855778496) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 125357748158536) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 1153045214564909264)) (node (node (lf 2080579607) (lf 3424553) (lf 2080579607) (lf 2080579607)) (lf 1369121227842879528) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 2214846491) (lf 3359063) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 123159329734856) (lf 1071986469458690218)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 864796144299262110) (lf 68725987057755) (lf 141303956300009))) (node (node (node (lf 630813) (lf 3383707) (lf 630813) (lf 630813)) (node (lf 1053944578930204834) (lf 123159932829786) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5302181955) (lf 106993846205060452603936802)) (node (node (lf 119309428007063) (lf 3522869) (lf 119309428007063) (lf 119309428007063)) (lf 169328817668116) (lf 7315497035) (lf 9076870067985174806694)) (node (node (lf 14966579355) (lf 3375457) (lf 14966579355) (lf 14966579355)) (lf 4094124061) (lf 1531270608053633044) (lf 130307900350637)) (node (node (lf 2751782947) (lf 119856968712216) (lf 2751782947) (lf 2751782947)) (lf 106115691421881) (lf 1826911) (lf 68726792364093))) (node (node (node (lf 1543675923) (lf 3490067) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 128658162139236) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077023300) (lf 55531981545509)) (node (node (lf 10404368998033204142098) (lf 3375425) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362543129) (lf 5436465223) (lf 136904835915945)) (node (node (lf 106113677910169) (lf 3424615) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021021) (lf 1540282755110715414) (lf 69826438291535)) (node (node (lf 1384489) (lf 126455112319016) (lf 1384489) (lf 1384489)) (lf 9445602264933327044768) (lf 8523603999) (lf 210015244632126))) (node (node (node (lf 5704425491) (lf 3178785) (lf 5704425491) (lf 5704425491)) (node (lf 7449468967) (lf 2080894) (lf 7449468967) (lf 7449468967)) (lf 128107668971721) (lf 1062977070778040484)) (node (node (lf 4093878299) (lf 3490121) (lf 4093878299) (lf 4093878299)) (lf 136902151184537) (lf 14966972615) (lf 61030076801099)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 69823350956063) (lf 52233044189211) (lf 811091)) (node (node (lf 128104984289445) (lf 138550948364346) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 53332690051105) (lf 1153061708849987774)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 136352864600136) (lf 102816082665643) (lf 102816082665643)) (lf 125908377215173) (lf 9445746397715736690848)) (node (node (lf 253975) (lf 3195179) (lf 253975) (lf 253975)) (lf 106114751783081) (lf 129206375243971) (lf 131407277777095)) (node (node (lf 2080595991) (lf 3490135) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 5704933395) (lf 1941613)) (node (node (lf 6778331173) (lf 3359103) (lf 6778331173) (lf 6778331173)) (lf 1144019321196232862) (lf 51133398294557) (lf 136905775456441))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 1785946) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 15369789603)) (node (node (lf 119309428007061) (lf 3473719) (lf 119309428007061) (lf 119309428007061)) (lf 4228325399) (lf 6241755205) (lf 57731273498665)) (node (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362575917) (lf 118761551593620) (lf 139104127590573)) (node (node (lf 6912548903) (lf 128653061865496) (lf 6912548903) (lf 6912548903)) (lf 141300197744825) (lf 53332690034719) (lf 1711436585126035516))) (node (node (node (lf 5570224147) (lf 3227925) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 139653278580836) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 13134568226422340206628)) (node (node (lf 102814874558611) (lf 3522881) (lf 102814874558611) (lf 102814874558611)) (lf 8120639513) (lf 6375989323) (lf 128108474212521)) (node (node (lf 123705863938201) (lf 3391851) (lf 123705863938201) (lf 123705863938201)) (lf 1135012671898730668) (lf 136903762026697) (lf 140203773485287)) (node (node (lf 89464347826477860678582308) (lf 138549740404776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 123710025195679) (lf 141304358953199))) (node (node (node (lf 10182981046451145187346) (lf 3293473) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819243183) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 6241394717) (lf 3260747) (lf 6241394717) (lf 6241394717)) (lf 136352328261784) (lf 1712209) (lf 13355929156955920744490)) (node (node (lf 11208532131) (lf 3375481) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 12765570287955625000986) (lf 1859763)) (node (node (lf 128104984289417) (lf 119859653066816) (lf 128104984289417) (lf 128104984289417)) (lf 55530505150531) (lf 1585320401457348640) (lf 141304359002337)))) (node (node (node (node (lf 40134926082057) (lf 3293443) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 123159530176596) (lf 129205167038635) (lf 129205167038635)) (lf 1026937276696404162) (lf 7181475939)) (node (node (lf 1253401) (lf 3244337) (lf 1253401) (lf 1253401)) (lf 105564995961000) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 6375596055) (lf 3440987) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 6107586627) (lf 68726792478797)) (node (node (lf 125905424130211) (lf 3473791) (lf 125905424130211) (lf 125905424130211)) (lf 35738356260897) (lf 68725987057749) (lf 141303956054201))) (node (node (node (lf 647199) (lf 3293453) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 125359358771296) (lf 7315267629) (lf 7315267629)) (lf 113263121064130) (lf 15772442819)) (node (node (lf 7969822186296669536392) (lf 3391803) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 170428060712982) (lf 13758980293) (lf 66527500738633)) (node (node (lf 53330676293663) (lf 3375461) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311901) (lf 118761551593620) (lf 1135037413930401964)) (node (node (lf 96218610196643) (lf 139648178307096) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728441) (lf 69825498701903) (lf 140754468831420))) (node (node (node (lf 10403094675) (lf 3424537) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 138553901154406) (lf 3288719403) (lf 3288719403)) (lf 119311039013063) (lf 130307766132963)) (node (node (lf 120407194820755) (lf 3227973) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 7449862223) (lf 1049465172316979368)) (node (node (lf 1008894837821505688) (lf 3162479) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1564735) (lf 123709622395033) (lf 140203773485231)) (node (node (lf 97318121824421) (lf 116560715481146) (lf 97318121824421) (lf 97318121824421)) (lf 6644359235) (lf 140202699612319) (lf 141304358887615))) (node (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 8560262142083443753096) (lf 61029808365639)) (node (node (lf 10805813403) (lf 3260753) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 1513254010252525640) (lf 130307900334283)) (node (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (lf 96114251527134608856825886) (lf 122610245001371) (lf 17114783975)) (node (node (lf 8560118005452542083208) (lf 128655746220096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 123710025179345) (lf 141304358772929)))) (node (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022243) (lf 1736788) (lf 129205167022243) (lf 129205167022243)) (lf 4899528771) (lf 6913024067)) (node (node (lf 10330428896601853558792) (lf 3391797) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 102266595197074) (lf 1679437) (lf 9076870068535266394278)) (node (node (lf 12819112095) (lf 3342685) (lf 12819112095) (lf 12819112095)) (lf 4362575931) (lf 46734814781461) (lf 13429720636300764741676)) (node (node (lf 125355601207458) (lf 102264782405656) (lf 125355601207458) (lf 125355601207458)) (lf 11806208975238779568176) (lf 68725718556749) (lf 1153058410315055288))) (node (node (node (lf 1695903) (lf 3244303) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 136354475212896) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 59930430972003)) (node (node (lf 50031738724379) (lf 3277117) (lf 50031738724379) (lf 50031738724379)) (lf 466985) (lf 15906480325) (lf 136904835916005)) (node (node (lf 10625756950164884652056) (lf 3506533) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557187757) (lf 188022797254726) (lf 61030076833871)) (node (node (lf 95668787273890) (lf 116559507521576) (lf 95668787273890) (lf 95668787273890)) (lf 7121298999747529801888) (lf 6376087583) (lf 140754468831420))) (node (node (node (lf 12013756563) (lf 3195163) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 138554169589866) (lf 3154468903) (lf 3154468903)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3227975) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023577) (lf 16040730831) (lf 61030211084387)) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (lf 4362592303) (lf 1008925627771322520) (lf 1144045712696983726)) (node (node (lf 128104984289447) (lf 126456320278586) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 1144037465621381278) (lf 140204310257855))) (node (node (node (lf 116558702772373) (lf 3211559) (lf 116558702772373) (lf 116558702772373)) (lf 8781505959783715651750) (lf 58829979623499) (lf 13208364209916567371846)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (lf 1414164371814563866) (lf 123709085556937) (lf 131407411962027)) (node (node (lf 15235113123) (lf 3219847) (lf 15235113123) (lf 15235113123)) (lf 140200686117039) (lf 14698496154) (lf 206716307046456)) (node (node (lf 58826892337187) (lf 139650862661696) (lf 58826892337187) (lf 58826892337187)) (lf 112713432342723) (lf 123710025113761) (lf 141303956119745))))) (node (node (node (node (node (lf 548883) (lf 1157563659344150720) (lf 548883) (lf 548883)) (node (lf 10994520702001000833058) (lf 126457259802696) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 1013431976446263456)) (node (node (lf 204823) (lf 3457321) (lf 204823) (lf 204823)) (lf 1369129474381430828) (lf 120410416455883) (lf 131407277777123)) (node (node (lf 2214846487) (lf 3408215) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 696403) (lf 1071986469458493610)) (node (node (lf 6778298403) (lf 3473789) (lf 6778298403) (lf 6778298403)) (lf 1144019871287689390) (lf 53332555816989) (lf 141303956299993))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 1053944579064422562) (lf 125358956118106) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6912794691) (lf 15504023779)) (node (node (lf 101715631349909) (lf 3359031) (lf 101715631349909) (lf 101715631349909)) (lf 169328549068820) (lf 5436448837) (lf 1908841)) (node (node (lf 12819095703) (lf 3408225) (lf 12819095703) (lf 12819095703)) (lf 8389107771) (lf 1531274456545656852) (lf 139104127639757)) (node (node (lf 56627600613411) (lf 123155503644696) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421857) (lf 6510338139) (lf 208915598770268))) (node (node (node (lf 1812111379) (lf 3522835) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 1867876) (lf 12685025453) (lf 12685025453)) (lf 12101532526851584983048) (lf 59930430971941)) (node (node (lf 10404369013426501156891) (lf 3408193) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120705081) (lf 6376005711) (lf 128108608430249)) (node (node (lf 123705863954585) (lf 3457383) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472877) (lf 123709622493385) (lf 69826438291503)) (node (node (lf 26940786663461) (lf 128654135607336) (lf 26940786663461) (lf 26940786663461)) (lf 9445602263833815416992) (lf 105785658228184424664121374) (lf 210015244501054))) (node (node (node (lf 1946361877) (lf 3211553) (lf 1946361877) (lf 1946361877)) (node (lf 7449600047) (lf 138555109113976) (lf 7449600047) (lf 7449600047)) (lf 128107132035209) (lf 1044961022799544484)) (node (node (lf 6241361947) (lf 3162443) (lf 6241361947) (lf 6241361947)) (lf 136901614182553) (lf 16040714439) (lf 61030076801067)) (node (node (lf 6644097059) (lf 3506547) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 51133398278171) (lf 24831082578)) (node (node (lf 101716168319113) (lf 139650460008506) (lf 101716168319113) (lf 101716168319113)) (lf 46734143692867) (lf 53332555735073) (lf 1153061708313116862)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 138551887888456) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 1153045214162190496)) (node (node (lf 10201784466) (lf 3260715) (lf 10201784466) (lf 10201784466)) (lf 106114751766697) (lf 129207314784459) (lf 131407277777063)) (node (node (lf 4228112411) (lf 3539287) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 745555) (lf 68726792478821)) (node (node (lf 6778363941) (lf 3383707) (lf 6778363941) (lf 6778363941)) (lf 1581121) (lf 68725718605901) (lf 136905775325369))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 136354072559706) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 15772475619)) (node (node (lf 6789122479188201341064) (lf 3506487) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228177943) (lf 7315497029) (lf 66527500755017)) (node (node (lf 1318945) (lf 3260771) (lf 1318945) (lf 1318945)) (lf 4362575901) (lf 14497259668) (lf 1135037413930598604)) (node (node (lf 6912532515) (lf 1245208) (lf 6912532515) (lf 6912532515)) (lf 141300197744817) (lf 6510338127) (lf 1711436585126035516))) (node (node (node (lf 5570256915) (lf 3277077) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 128658296356966) (lf 15906349229) (lf 15906349229)) (lf 119310502125765) (lf 13134550210374361710628)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (lf 4362543145) (lf 7449731147) (lf 136904835670185)) (node (node (lf 123708011454621) (lf 3457387) (lf 123708011454621) (lf 123708011454621)) (lf 1135012671898730652) (lf 119311307448473) (lf 131407411994831)) (node (node (lf 89464347826474012186542088) (lf 139649252048936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5570601027) (lf 140202833862863) (lf 141304358953183))) (node (node (node (lf 86321931657363) (lf 3326241) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 8560226109437932765320) (lf 57731273482311)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (lf 136351858360472) (lf 53331750412365) (lf 13355938164155175485482)) (node (node (lf 11476967587) (lf 3408249) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 12765570287955624935450) (lf 16510632114)) (node (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 12986944728738600452128) (lf 141304359002305)))) (node (node (node (node (lf 145138219417609) (lf 3326211) (lf 145138219417609) (lf 145138219417609)) (node (lf 102816082649251) (lf 125358553464916) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276964839618) (lf 6778806339)) (node (node (lf 18143619768341) (lf 3260721) (lf 18143619768341) (lf 18143619768341)) (lf 105564995944616) (lf 129207314768067) (lf 135805726941383)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 6107586579) (lf 68726792478765)) (node (node (lf 125905692565667) (lf 3506559) (lf 125905692565667) (lf 125905692565667)) (lf 35738356228129) (lf 53332555767837) (lf 136904835801273))) (node (node (node (lf 647215) (lf 3326221) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 126458870415456) (lf 4094009381) (lf 4094009381)) (lf 126457260597442) (lf 15772442787)) (node (node (lf 7969822190145161576584) (lf 3440955) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149973103722518) (lf 15906480331) (lf 66527500738601)) (node (node (lf 53330676293661) (lf 3391845) (lf 53330676293661) (lf 53330676293661)) (lf 8389107757) (lf 6376022039) (lf 1135037413527748780)) (node (node (lf 127004935774371) (lf 102265856147496) (lf 127004935774371) (lf 127004935774371)) (lf 106115557105825) (lf 69825498701855) (lf 17181941948))) (node (node (node (lf 12013707411) (lf 3490073) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (lf 114912455614601) (lf 128108474425541)) (node (node (lf 120409073901723) (lf 3342661) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 14027448523) (lf 1117020816129196200)) (node (node (lf 1008911880453079196) (lf 3285391) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362592315) (lf 136904298930329) (lf 140203773452495)) (node (node (lf 101716168335525) (lf 119859250413626) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 1144037465621479630) (lf 141304358756543))) (node (node (node (lf 85772108734610) (lf 3227941) (lf 85772108734610) (lf 85772108734610)) (lf 12819226791) (lf 1663051) (lf 61029808365607)) (node (node (lf 10537361557) (lf 3342673) (lf 10537361557) (lf 10537361557)) (lf 1414164371881812010) (lf 1513262256791076940) (lf 130307900334251)) (node (node (lf 12013854883) (lf 3506553) (lf 12013854883) (lf 12013854883)) (lf 106115691405487) (lf 14899962058) (lf 139654621749478)) (node (node (lf 8560118009301034123400) (lf 1572928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 141302345490649) (lf 141304224751841)))) (node (node (node (node (lf 11275534473) (lf 3482023) (lf 11275534473) (lf 11275534473)) (node (lf 837765199746654370) (lf 136353669906516) (lf 837765199746654370) (lf 837765199746654370)) (lf 5302198343) (lf 6913024035)) (node (node (lf 10330428900450345598984) (lf 3424565) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825508373) (lf 5436448843) (lf 8781695141208057757862)) (node (node (lf 14966595743) (lf 3162463) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 51132995510293) (lf 13429788191944845393964)) (node (node (lf 125355869642914) (lf 105563317338136) (lf 125355869642914) (lf 125355869642914)) (lf 11806208975238779568160) (lf 68725718556701) (lf 1121531562716496056))) (node (node (node (lf 1695919) (lf 3260687) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 138553498501216) (lf 11611234469) (lf 11611234469)) (lf 44535120453701) (lf 57731139264549)) (node (node (lf 50031738740763) (lf 3309885) (lf 50031738740763) (lf 50031738740763)) (lf 466969) (lf 1062963875027697860) (lf 128108608659657)) (node (node (lf 10625756967207516225564) (lf 3539301) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115557187741) (lf 188022797254678) (lf 61030076833839)) (node (node (lf 126455112851618) (lf 119858042454056) (lf 126455112851618) (lf 126455112851618)) (lf 9445602264933595545776) (lf 69825364451407) (lf 2089087))) (node (node (node (lf 801725406134829203) (lf 3244315) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4228243499) (lf 139653681234026) (lf 4228243499) (lf 4228243499)) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 1286173) (lf 3342663) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 13893198023) (lf 61030211084331)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 4362592287) (lf 1117015867454554264) (lf 1076488969238724782)) (node (node (lf 101716168335497) (lf 128655343566906) (lf 101716168335497) (lf 101716168335497)) (lf 15235342531) (lf 1144036915530023070) (lf 140203773386943))) (node (node (node (lf 1237015) (lf 3227943) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 58829979639883) (lf 13208364209916567371814)) (node (node (lf 12684861589) (lf 3473749) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 114912791199944) (lf 131407411765419)) (node (node (lf 8338730055520019054755) (lf 3375485) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117023) (lf 122060489179290) (lf 25233924152)) (node (node (lf 58827831877675) (lf 116561655005256) (lf 58827831877675) (lf 58827831877675)) (lf 117111478853827) (lf 141302345490593) (lf 1157564759124410592))))) (node (node (node (node (node (lf 141841429446674) (lf 3162371) (lf 141841429446674) (lf 141841429446674)) (node (lf 10994736874783114616866) (lf 128656283091016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 1153045214564909216)) (node (node (lf 2080563219) (lf 3522857) (lf 2080563219) (lf 2080563219)) (lf 97318524526761) (lf 129206509478091) (lf 128108608643239)) (node (node (lf 4228128799) (lf 3424599) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 6107603027) (lf 1062978719843958954)) (node (node (lf 3020234789) (lf 3506557) (lf 3020234789) (lf 3020234789)) (lf 1144019871287689374) (lf 51133398294605) (lf 141303956299961))) (node (node (node (lf 147339658756124) (lf 3211529) (lf 147339658756124) (lf 147339658756124)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (lf 6912860231) (lf 15772459235)) (node (node (lf 119307817394325) (lf 3408183) (lf 119307817394325) (lf 119307817394325)) (lf 169328817504276) (lf 6241787981) (lf 66527500755045)) (node (node (lf 14966579351) (lf 3440993) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 119311307415701) (lf 139104127639725)) (node (node (lf 3154452519) (lf 125354526933016) (lf 3154452519) (lf 3154452519)) (lf 141300197744829) (lf 53332690034767) (lf 208915598770236))) (node (node (node (lf 5570207763) (lf 3178773) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 136354743648356) (lf 15906250925) (lf 15906250925)) (lf 12101532530700077023240) (lf 57731139018789)) (node (node (lf 102815008792731) (lf 3440961) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 7449747535) (lf 136904835899593)) (node (node (lf 123708011454623) (lf 3506535) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472861) (lf 136904298930389) (lf 13503516619794991923246)) (node (node (lf 57727649128485) (lf 1376296) (lf 57727649128485) (lf 57727649128485)) (lf 1597507) (lf 123710025195727) (lf 1720444884026638398))) (node (node (node (lf 5704458261) (lf 3244321) (lf 5704458261) (lf 5704458261)) (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (lf 128107668906121) (lf 1062975421309026468)) (node (node (lf 2214830101) (lf 3195211) (lf 2214830101) (lf 2214830101)) (lf 105565532782744) (lf 16040845519) (lf 13355938164705535475786)) (node (node (lf 6644129827) (lf 3539315) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 52232909905947) (lf 2023651)) (node (node (lf 128105521160357) (lf 109964048269376) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715075) (lf 1585320401457348688) (lf 1148553160883421374)))) (node (node (node (node (lf 13020446866) (lf 3227907) (lf 13020446866) (lf 13020446866)) (node (lf 102815948431523) (lf 139651399532616) (lf 102815948431523) (lf 102815948431523)) (lf 954875284611965122) (lf 1859683)) (node (node (lf 10604445847) (lf 3309867) (lf 10604445847) (lf 10604445847)) (lf 97318457409704) (lf 120410416439491) (lf 135805324288199)) (node (node (lf 6375596059) (lf 3359067) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 680003) (lf 59930565189709)) (node (node (lf 10773348923201055662114) (lf 3408255) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356260921) (lf 68725718605853) (lf 141303956185305))) (node (node (node (lf 13691617436) (lf 3244301) (lf 13691617436) (lf 13691617436)) (node (lf 3288703013) (lf 138553095848026) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 15504007363)) (node (node (lf 7969714099905612644488) (lf 3522871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 170428463513638) (lf 7315628109) (lf 66527500754985)) (node (node (lf 35736342749209) (lf 3309923) (lf 35736342749209) (lf 35736342749209)) (lf 8389140541) (lf 118761551593620) (lf 1135037413930598572)) (node (node (lf 6912598055) (lf 136349643374616) (lf 6912598055) (lf 6912598055)) (lf 141300197744801) (lf 8523620447) (lf 141304224653501))) (node (node (node (lf 10109185061857406386195) (lf 3375385) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 8707709976289488486564) (lf 1884262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 13134568224772871192612)) (node (node (lf 120409073885339) (lf 3178821) (lf 120409073885339) (lf 120409073885339)) (lf 4362543129) (lf 6375989319) (lf 1117020816129425608)) (node (node (lf 123708011454617) (lf 3309933) (lf 123708011454617) (lf 123708011454617)) (lf 1135011022429847708) (lf 136903762026649) (lf 131407411994799)) (node (node (lf 89464347826477860678582280) (lf 105565599039546) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6644342851) (lf 140202833862815) (lf 141304358953151))) (node (node (node (lf 117108257235091) (lf 3391779) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 8560262138234951729288) (lf 61029942616135)) (node (node (lf 6241361941) (lf 3178833) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 53331750412361) (lf 131407546245323)) (node (node (lf 12013838499) (lf 3424633) (lf 12013838499) (lf 12013838499)) (lf 8523341871) (lf 12765561280206010400794) (lf 17114800375)) (node (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 1585320401457250336) (lf 141304358969569)))) (node (node (node (node (lf 145140366901257) (lf 3350935) (lf 145140366901257) (lf 145140366901257)) (node (lf 129204361715875) (lf 126458065109076) (lf 129204361715875) (lf 129204361715875)) (lf 1026937276964864197) (lf 6778806307)) (node (node (lf 31338296188951) (lf 3309873) (lf 31338296188951) (lf 31338296188951)) (lf 12550824099) (lf 981897982156300482) (lf 131407143297191)) (node (node (lf 86441664369572614550798358) (lf 3178845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855786745484361882) (lf 1744981) (lf 68726792429645)) (node (node (lf 125905692598437) (lf 3539327) (lf 125905692598437) (lf 125905692598437)) (lf 35738222010401) (lf 68725987057741) (lf 1153058410315186392))) (node (node (node (lf 148439304618014) (lf 3162383) (lf 148439304618014) (lf 148439304618014)) (node (lf 7315234853) (lf 128657893703776) (lf 7315234853) (lf 7315234853)) (lf 126457663258823) (lf 8634112179769926238370)) (node (node (lf 7969822190145161560200) (lf 3522875) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 14027432133) (lf 57731139051561)) (node (node (lf 53330676293657) (lf 3424613) (lf 53330676293657) (lf 53330676293657)) (lf 8389107741) (lf 5570617367) (lf 1957999)) (node (node (lf 127005338443943) (lf 105564391079976) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728433) (lf 6376087631) (lf 140754468831420))) (node (node (node (lf 10403111059) (lf 3522841) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 1917034) (lf 4228259887) (lf 4228259887)) (lf 128107668906183) (lf 130307497681093)) (node (node (lf 120409073868947) (lf 3162439) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 14027448519) (lf 1117020815994978472)) (node (node (lf 1008911880453079192) (lf 3309935) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738356244511) (lf 136903761928345) (lf 140203773452463)) (node (node (lf 92919941079177) (lf 123157785346106) (lf 92919941079177) (lf 92919941079177)) (lf 13624713411) (lf 1008928926708908190) (lf 140204310388959))) (node (node (node (lf 116558434312338) (lf 3309861) (lf 116558434312338) (lf 116558434312338)) (lf 16040452263) (lf 50033081294923) (lf 56631493189671)) (node (node (lf 12684861595) (lf 3375445) (lf 12684861595) (lf 12684861595)) (lf 1414164371881811994) (lf 114912858317001) (lf 130307900137643)) (node (node (lf 15235080355) (lf 3539321) (lf 15235080355) (lf 15235080355)) (lf 106115691405471) (lf 14899962010) (lf 2039929)) (node (node (lf 8560118009301034107016) (lf 136352327729216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918762827842) (lf 123710025179297) (lf 141304224751809)))) (node (node (node (node (lf 13423018121) (lf 3514795) (lf 13423018121) (lf 13423018121)) (node (lf 1053937981860438178) (lf 138552693194836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 7181459523)) (node (node (lf 10330428900450345582600) (lf 3473717) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4093943829) (lf 5167996997) (lf 9076843046387410583718)) (node (node (lf 10671579287) (lf 3318163) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 1531274456545771588) (lf 139104127639781)) (node (node (lf 125355869667493) (lf 109961363914776) (lf 125355869667493) (lf 125355869667493)) (lf 11806208975238511067168) (lf 105180088500219139439820828) (lf 1153058409375531192))) (node (node (node (lf 13825851550) (lf 3293455) (lf 13825851550) (lf 13825851550)) (node (lf 12684992683) (lf 139653010145376) (lf 12684992683) (lf 12684992683)) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 50031738707987) (lf 3244351) (lf 50031738707987) (lf 50031738707987)) (lf 991289) (lf 1695823) (lf 128108608659625)) (node (node (lf 106113677910173) (lf 3359079) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 188021991850006) (lf 69826438324303)) (node (node (lf 126455515512999) (lf 123156577386536) (lf 126455515512999) (lf 126455515512999)) (lf 9445602264933595545760) (lf 69825364451359) (lf 69826438225983))) (node (node (node (lf 1220629) (lf 3277083) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 2031736) (lf 7449468971) (lf 7449468971)) (lf 119310502109321) (lf 130307497435301)) (node (node (lf 2214830107) (lf 3408201) (lf 2214830107) (lf 2214830107)) (lf 106115288604825) (lf 14966972619) (lf 59930565173323)) (node (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 8523358271) (lf 1117015867454455960) (lf 1144045712696787118)) (node (node (lf 128105521160359) (lf 1523770) (lf 128105521160359) (lf 128105521160359)) (lf 15235375299) (lf 1843297) (lf 1153061708850118878))) (node (node (node (lf 1677910035) (lf 3309863) (lf 1677910035) (lf 1677910035)) (lf 35737416622121) (lf 58829979607107) (lf 13208337187768711561254)) (node (node (lf 846764701413228692) (lf 3490133) (lf 846764701413228692) (lf 846764701413228692)) (lf 105016045559963) (lf 123159329751244) (lf 129207851638955)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 53332555817045) (lf 206716307046456)) (node (node (lf 58827026554915) (lf 119860189937736) (lf 58827026554915) (lf 58827026554915)) (lf 125907571876035) (lf 141302345441441) (lf 1157564759124410560))))) (node (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318609451) (lf 1638472) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907840344261) (lf 1153045214564843680)) (node (node (lf 188435) (lf 3162411) (lf 188435) (lf 188435)) (lf 106114751783085) (lf 120410282221763) (lf 135805726957799)) (node (node (lf 6375612447) (lf 3473751) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 5704933443) (lf 1071985919098699946)) (node (node (lf 55528357437477) (lf 3539325) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287591070) (lf 68725718605909) (lf 136905775456473))) (node (node (node (lf 1417373) (lf 3227913) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 128657491050586) (lf 3288703019) (lf 3288703019)) (lf 12027736546106405347394) (lf 15369789635)) (node (node (lf 119307280490633) (lf 3424567) (lf 119307280490633) (lf 119307280490633)) (lf 1387141674337337364) (lf 7315529805) (lf 57731273498697)) (node (node (lf 14966841503) (lf 3490145) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 14497259716) (lf 139104127590605)) (node (node (lf 56628003282983) (lf 126454038577176) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 69825498701915) (lf 208915598639164))) (node (node (node (lf 1812127763) (lf 3195157) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 138553766936676) (lf 12684992677) (lf 12684992677)) (lf 12101532530700077006856) (lf 13134568226422340206660)) (node (node (lf 120407194837147) (lf 3506497) (lf 120407194837147) (lf 120407194837147)) (lf 8120639529) (lf 5302214727) (lf 136904835899561)) (node (node (lf 106113677893785) (lf 3539303) (lf 106113677893785) (lf 106113677893785)) (lf 864795044787617948) (lf 123709622493337) (lf 13503584176538449985582)) (node (node (lf 89462576903014139050622984) (lf 136350717116456) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4765294659) (lf 140202833862875) (lf 1720444884026638398))) (node (node (node (lf 5704491029) (lf 3277089) (lf 5704491029) (lf 5704491029)) (node (lf 11879702695) (lf 139654889193596) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769540) (lf 1062977070777794724)) (node (node (lf 4093911069) (lf 3244363) (lf 4093911069) (lf 4093911069)) (lf 136352328261800) (lf 8781650092566125297862) (lf 13355938164705535475754)) (node (node (lf 10699552938607316860963) (lf 3252619) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 8523341883) (lf 12765570287955625001034) (lf 2023603)) (node (node (lf 128105521225897) (lf 116561118134336) (lf 128105521225897) (lf 128105521225897)) (lf 46734412128323) (lf 12986944728738600452128) (lf 141304359002361)))) (node (node (node (node (lf 1122313) (lf 3260675) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 119860995244116) (lf 129204227498147) (lf 129204227498147)) (lf 1026932878649893058) (lf 6913040483)) (node (node (lf 10604437650) (lf 3178801) (lf 10604437650) (lf 10604437650)) (lf 105564995961004) (lf 129206509461699) (lf 135805324288167)) (node (node (lf 4228112407) (lf 3391835) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 679955) (lf 59930565189677)) (node (node (lf 95119098552483) (lf 3441023) (lf 95119098552483) (lf 95119098552483)) (lf 35738356260913) (lf 53332555767885) (lf 141303956185273))) (node (node (node (lf 385055) (lf 3260685) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 139652607492186) (lf 4094042157) (lf 4094042157)) (lf 127007486173379) (lf 15504007331)) (node (node (lf 7969822190145161576596) (lf 3359035) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 170428463513622) (lf 14027432139) (lf 57731273269289)) (node (node (lf 53328528793625) (lf 3342691) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311917) (lf 14295793812) (lf 1067481769849749676)) (node (node (lf 10847144907794660253730) (lf 138548666662936) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115557171361) (lf 6510338079) (lf 17181941996))) (node (node (node (lf 10134659219) (lf 3408153) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 136354877866086) (lf 1433647) (lf 1433647)) (lf 110514274869385) (lf 13134568226422339960868)) (node (node (lf 102815008776339) (lf 3195205) (lf 102815008776339) (lf 102815008776339)) (lf 8120705081) (lf 7449731143) (lf 1117020816129425576)) (node (node (lf 864779649745649816) (lf 3342701) (lf 864779649745649816) (lf 864779649745649816)) (lf 1135012671898615964) (lf 136904298930377) (lf 140203773485263)) (node (node (lf 89464347826477860678565896) (lf 109963645616186) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5033746499) (lf 140202699612367) (lf 141304358887647))) (node (node (node (lf 117108525670547) (lf 3522851) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 8560262142083443769480) (lf 57731273252903)) (node (node (lf 6241624093) (lf 3211601) (lf 6241624093) (lf 6241624093)) (lf 34638710399003) (lf 53331750395977) (lf 131407546245291)) (node (node (lf 15235063971) (lf 3449251) (lf 15235063971) (lf 15235063971)) (lf 8523341855) (lf 12765570287405265141786) (lf 16712130791)) (node (node (lf 8560081976655523119240) (lf 126456722931776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 1585320401323032608) (lf 141304358969537)))) (node (node (node (node (lf 145140367032329) (lf 3416479) (lf 145140367032329) (lf 145140367032329)) (node (lf 129205167055019) (lf 128657088397396) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 7181492323)) (node (node (lf 10330428900450345598996) (lf 3375413) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550824083) (lf 1053955576194228418) (lf 9076870068535266394310)) (node (node (lf 10805829787) (lf 3277149) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 51132995624981) (lf 68726792429613)) (node (node (lf 94569275629730) (lf 92369177608216) (lf 94569275629730) (lf 94569275629730)) (lf 96716463925156082222497824) (lf 68725987057693) (lf 1153058410315186360))) (node (node (node (lf 1433759) (lf 3211535) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 1835104) (lf 7315365933) (lf 7315365933)) (lf 126457663250626) (lf 1876069)) (node (node (lf 1269787) (lf 3178813) (lf 1269787) (lf 1269787)) (lf 532537) (lf 15906513101) (lf 66527500509225)) (node (node (lf 10625612834976808796184) (lf 3457381) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 95509714830349899919622172) (lf 6375923735) (lf 69826438324327)) (node (node (lf 127005338427555) (lf 109962437656616) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728417) (lf 8523604059) (lf 16980476092))) (node (node (node (lf 12013723795) (lf 3162395) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (lf 119311039013061) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3211591) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023593) (lf 14966989007) (lf 1925227)) (node (node (lf 1008911880453062808) (lf 3342703) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 69823350956091) (lf 1117015867454554312) (lf 1144045712696983758)) (node (node (lf 128104447402149) (lf 125356808634426) (lf 128104447402149) (lf 128104447402149)) (lf 15235326147) (lf 1144037465621479582) (lf 140204310388927))) (node (node (node (lf 116558702747794) (lf 3162407) (lf 116558702747794) (lf 116558702747794)) (lf 16040583343) (lf 50032947060803) (lf 61029808136231)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (lf 1414163272302936090) (lf 123709085573321) (lf 131407411962059)) (node (node (lf 12013887651) (lf 3187075) (lf 12013887651) (lf 12013887651)) (lf 140200686117051) (lf 122060489179290) (lf 25233924200)) (node (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (lf 11953940561512800755778) (lf 141302345490641) (lf 141304224555201)))) (node (node (node (node (lf 13423149193) (lf 3547567) (lf 13423149193) (lf 13423149193)) (node (lf 1053944579064430763) (lf 139652204838996) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6912811079) (lf 7181459491)) (node (node (lf 119307280507017) (lf 3506485) (lf 119307280507017) (lf 119307280507017)) (lf 169328817668132) (lf 6241755211) (lf 9076870068535266164902)) (node (node (lf 12819095707) (lf 3342687) (lf 12819095707) (lf 12819095707)) (lf 4094124077) (lf 1531274456545771540) (lf 130307900350669)) (node (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (lf 11806208974138999439392) (lf 105181121531399715726917660) (lf 2072701))) (node (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 126459138850916) (lf 15906218155) (lf 15906218155)) (lf 57729796874309) (lf 59930162520101)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543145) (lf 5436465227) (lf 136904835915977)) (node (node (lf 123705863954589) (lf 3408231) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021037) (lf 188022797156374) (lf 69826438324271)) (node (node (lf 126455515504802) (lf 125355600674856) (lf 126455515504802) (lf 126455515504802)) (lf 9445602264933595480224) (lf 8523604047) (lf 210015244632158))) (node (node (node (lf 1677893651) (lf 3408159) (lf 1677893651) (lf 1677893651)) (node (lf 4228243495) (lf 2064508) (lf 4228243495) (lf 4228243495)) (lf 128106595131529) (lf 1062977070778040516)) (node (node (lf 1946378261) (lf 3457353) (lf 1946378261) (lf 1946378261)) (lf 136902151184553) (lf 16040714443) (lf 59930565173291)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 69823350956079) (lf 1794139) (lf 1144045712428351662)) (node (node (lf 97318121808009) (lf 136351925076026) (lf 97318121808009) (lf 97318121808009)) (lf 1017924579749298371) (lf 53332690051153) (lf 1153061708850118846))) (node (node (node (lf 2080579607) (lf 3408169) (lf 2080579607) (lf 2080579607)) (lf 35737416605737) (lf 12175256455500821782594) (lf 13208364209916567142438)) (node (node (lf 1302559) (lf 3539285) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 123159329751240) (lf 1071986469458690250)) (node (node (lf 2751766563) (lf 3416479) (lf 2751766563) (lf 2751766563)) (lf 140200551866527) (lf 53332555817037) (lf 206716307046456)) (node (node (lf 58827831894059) (lf 123158724870216) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289283) (lf 141302345375905) (lf 1157564759124213952))))))
set_option maxRecDepth 524288 in
private def p2314781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x319a636c82111e931a663482a098d7140c28e4c69975e225a410c8211202319e041853a97cb1ac45f28b0098cb0af43be4c638a06147a097c12f0bd931864b5877c98bf2f943244c5d95b2192253ac76314ea1df262dc5db0c0d31663bd896918af20844c48bb896970d5c5a548c996920a9a40fc81f1191315624b857898a71cdc33c4c518b5a1efa4adc82112b61d8a558c50515f61484558895a989f06a433d4a7794ee24d2626c6a50eed312e161877c98931a8c3bb4c478e6e19ea622c6b3058e1df2621c2ad03860e62620c3e50832110a61fc50d100d30f60418c3b86a60aba61cc5910f4530de38587a4986b141c2848a949867184438683f30c8d228e451898b109930c63b6876a985f1f9c3d74c2d86ba30ae1568b13114d10f629e843d013120264bc8808953b2a7401a4c29810614f25e5c7371795309e03182a096cf01945b34c2586320e6a611c2cf06320a7a610c6c30d2d307e4148024983b16843034c1b857a1dea60cc2d50ef5305e19682cf182b302c3d34c138a063046032851e95331ac41f88646900f201c54c4c0f883e14e2606c9731682147a605c981103320644b6877a98130cb43d34c0780ca0a82602c3f10c8e24dc28e4c03806a1d1441e891d12a911f60fd82010ad2159c05c80bd08fa11e454a48e392ee238a1a5c3d50962104a1a4c34b004e0d225a2c3451689300625b84b50cbd2ffe0db869897f72fec5fec7270f5d2fee5af87ae97f3052c3024bf78fba1f841bd8af697db2fb45214bf38f5e1c9c3948bf297eb188c3314bf3805a2fc61a287b297df0b44008809c97db281c35a89c497d72fac50186b513812fae35386a9136d2fa6216869697cf1d4c01e4be595b21dda5f1c96b0eed2f860d881f097bf263c5eecb770eed237e4ac88de9037110c46f881b17b725c43bb4bd98e12197a5ebc5a30bd12f5620b86a097a710242984bd1833e0ab25e7c367172d2f3659b896a903b23f43bc881d12e52f2e1ae87c097932cdc2914bc79042240429c4bc5856a1e5a5e1c7a317832cbc4bd4bbf904226245cb4bbd8b5a2ee25ddc32d16512ee61ae87c2976f16b45cb8bb5962a14e25d9c96f12092ec655f8538975f262c4804bad960624c25c2c41f0cf1246e312876a8987130c5c2483f92ee246a40ac035102a20fa5d5c32305e92ea606a857a91ef23dc4bf8922974f1d043df4ba581aa0c52442c81f110922064b7888097472cbc4984ba1973a1e9a5cfc4090cbd2e7653b889a973729dc47c4b998c1e19f25cbc5ad0f852e563a987dc97272cbc4904b9184e600f25c7c81912492e365588988971716042f44b899132230a5c3c5b10bda2e1626287be970722dc19b489992fe22625c0c6ab0ef924ce4bf893296ff25cc429c92910a52c4e58987c096fb1cdc3404b7b880a149a5bcc8a31183262c4604b77903225b242bc97710ad2dd64b6896f11892dce3e184d10f812dc618b87b296df00d4060883710b325e442c4b6d892615e25b5c539099e1efa5b4c82113121f0a5b3c5030a412d9618e87a69107206c4414b638ec6225c4c5895a96c312442bd4b5f8e5200b25aec6c116b70b7c3cb4b598f4e2d5e4b58b5592fe25f240bc581102e25f43d34b538ff21e525a8cb2f112d2d3e5468896969b205c49f4b4b8b4e1f0a592c2ad164a228a450c81f11412d2644c8817168f25ac3bd4b45868600b25a1c5211683207447e4b3f8fea1e6259ec521126f24dc4ac88fa967723f459cc929113d2cde4bf88f6966b2b1c44e4b338f822cc64b48b2f93162622596c67916572c0c4b44b298b021e9a593c989164b20844b4877a90f7259c43d4b2385e622be41088ae96431fac3d74b1f8d721e52470c81d11c12c7638e87b0963715243ca4b19884a14e42688678962f1f1c58ac905162725bc4c748d992ce2362588c6170ec52c3e28585b5084a14e2586c82112d21df2585c77d15af2b5c44c4b0990ba222e4a9888a960f0c8c14f4b05912e2c0e4c5893c96030fc43254aff8c1e192257ec76d0fda154c3cc4afb8a0a1d8a57cc6630cc212e42064af789c62baa57ac75509c600f2579c2190e0d2bc60d986c10d392bbe3b7876a95db184438586e495d709dc01e4ae9896608fc0164ae784260c52572c4b30af12b8e29d808313452b8625987ae95bf0c042ba4add84120c4256dc6290ed52b664998ad792fe25aa56ac089010e2b4a454c8a9128725644a14ad3835606b453dca7b00092b460be8664959f015c3b54acd861e2b2e0938574959303542ba4ac7903624da562c083055d2b0e1f8851c958306a41564abf9562240255ec41f13fd2aee18787670fbd2ae62e88ab78b9e00f255ac81711320a82559c7710c561daa558c82111e92abe332865f0d8e065a549c00503162a4a556c34115152aae1a08aa9867e00b2553c295154b0a5c0064aa38e021c1c1258aa1896600b254fc27302f52a7641b880b804a202c4154a9b900e018454cc80500092a5e31884930e092a560028a93804a20144bb882895230ab4547c969151b262c4514a8b8e4a1c8c0164a8989222a1e2e78572950b0d9c3e04a83865a1e92540c3f113fd29fe2148a7d891a0f7a53dc035101225e441b4a79906e00d253bc819130129d64ad898b12d129ce1eb83d50dfd29c616189f294df27cc536c2c30ef529ae52e8a430d4a2932534c0f30059) (q (ReplayFast.packedGroup 6 0x1d8a436c9630ec5217e4af8762908725843b14621925e1882420c92b0c4120f6496862082cf21b40b3483b90de059a08ac85f02290136421804c906721040264035907a00d2417c83b006900964198024905b20b40124813905e0092002c813000920464088004901f203c002480d901a0012579c63315e5379e3088afa99131ad464446898c5a1a225d6c60f175930163538c049bcb1dec51c4c9d80b23272641c2d5190535063078d409b7318946dc4b7d8c2e2df26c5c2e31b152d6e3638b5a9aff0b8c6bf4c9b8d52326a5fcc7f717f12bc63178af09b0708ec6c14d8d8fea363268ec4b11a39378e363879a9bc3183c30c861b100b00140c6880512ee21c26efc239051d377609a82cd0735376e015834e9bb300640594dd7892215ca588c33d0f6525764bf895d1621375624886fe9ba71244315874b0dfd374603580fc9b9f1244273495985762b124a5c959129537364be877a9b97302c61b4dc986da1f026e3c01901692d763b78b5c9b8b2c9c6284dc3853e226e4b7889a9b83142c5da4dbf8b6e283a6dec297061d25264bf89489b7703c41de4da98ee21f7a41bc76d0fbd20ae6d6873d006a20dc4bc882b1b521c4c38880249b731c7c37f84b10cbd25f64be896a9b6f04841874db581da1e9a41ac835006936ce11f821c9b63107c6ad4ca3883e328a6d7c235053d36b62cb8dab866a1e9a6d4c7a50f460cd419985950049369e1318261055936961b78da38b661f0a6d0c063066a0a826cfc0ed054120c6012891d106136762db850b0a71366e2c08a0e9b331db43cb4d9781060aec1588c7d0a7d36563d38b551205364e3078a12901320240024d91804a0fd441688d192ce23426c7c3170619233e4bc88ce9b1b0cf43d84d8b8d9636262aa879c9b0b1cd43de8d849b0f014407980769b0b14fc20b869a9b0705ac0cd4d8182e605c41864d7f803215540594d7d8b021e8a6bdc083133d35e60cf81ec92fb25fc4be87a49aef1a740cf82b09aeb17ec1dc4d738356186c33d4d7189f2180a6b7c4b30e6135b639b87be99cb169c6724d6b84320c326b4c6cb0f35359e18b83ba9acb05c40df4d63822e03c40a84d61828a034c0944d5b9ab619e26afc6c70f2d35762858a0e9ab71d8429e4d59880e197a6abc315061a03d4551472d846a202a395c72b00561cb246ac97711a93556324864f0c260fd26a9c36705e9354601480270e5d353e3d989018aea15cc125838581ea2b840164383870a00dc1c148c1858204d4633839b118224026a6c6ab083e1ddc63a853e9a03260449285971a021e9a6a5c36f162717043e14941962625026a4c2710439351e3bd8ad7053d35162d585ed098214e26a1c02900560d1a6a0c6a50ef22cac33e4d3f93b60c744f84c058c1e301269ec2bf1a770d4c1564d3992ba1d8a69bc43b0bc934d60c886609a6706a468986789a630df43ef4d2f84e606e2696c9d1139e274c695c505158534a6121834695f70fc457d8647158e258268fc1891a3e326a693c0091a4b002c6734d238c1e18445254d2181ea15e25c7c763171e319a41ac9771069347e59a829e9a3b0f5424b4d1b945615244fe4bad8cf22eb43234d198ec62e3c29c4d178fca1f741bb8802905300943a2882912a325dc4a84c979202262c64b49378a3a24dc3254d15961a14e2689c8a9055934463f3876d0fb9343e38587a29a1b240c6144d0b91ea020c4c589010a7934263f7838091f325bc47c4d078e921f7249ac96f12693416484892913261efa428c96f10a133e667c89909a071fbc3cc4d0181ce17a267fc6170e6e313a67ec98119f7229c15748ad919622b267cc9430cf133de37e831499eb016406b4cf38e6a1c02678c2dd077133be20f8ced8a7219e4586c943120d24f6586893c99d72cc43df4ce9858626264c487c299cf0a643b54ce597be1efa671cc8d0f7d24163d1898112de241429c4b5796ae1de2670c16d0cc9337e3bb8b39979a147247ec8fd16720a8266ec3570f81336e04182c118ce0d7463e82ae99b32a3447a4cd7862e1ec266ac6110c91334e35e865e99a30aac33f4ccf855e2b541564839907200d2666c41f0a792cb659687769997263c4b7890518cd33263b887dc93132c344c44cc793162404662c50b0b46319a5c9cb930bd1330e1b387c31983323c15749279252249a65fc493152e0c2c2bd46898806197c34483de997b142c6334cbb826a319c65accb50bd132e619187a6996f1f5437f4cb5975e2482659c1a9056132b65dc832d195932c63d38189130e228414f4caf8ebe1bfa656cbc10f4d32ae3d18ca997821efa653c32d0bd21e9c652cb551245328e30b8678993f017464f4ca186a21cd43ef4391872217a264fc3e10a59327663c876a9937062457f4c998df20c5264bc9690eed32563848646992701941514c918c1e313a5a6c1a90ec619ec5a6895c991f263c453c96f114d32364c78c8b92de2502644c189053e2cd45804c8793262d0428e4c8586ce1f1a641c065181a1df2640c62b0dfd31fe07285e898fb242449488aa814302a4050805a98f71d8c156895d12fe229263cc007001218d263bc763171f240c4bf895c957f140c20f83f10a722afc28e48219832140c410896892db0b6409a877b0bd22e3c4b64bb19762318a638c50300ca31c263acbaf12d131ce35b877c98e331b46314c6f8a06) (ReplayFast.packedGroup 6 0x2ebc4c989210f861efc2f481050996098c742ce49017d3a0e72885389d03203442d4e7f93a227544e985050afa240c491898d0a7214ec2f285e90f861efc260810304c6205441788f310ba399c2b4891111f234b428e843907e613c2733c103008e037405f4e51921e183c30a8e66978b38f45e28a1f142626e450e8b5113ce283c2858e51121e39f63088e79142d39ee2638e6709021ad41f784a10c9d39e63d787b31ce70d145454bc59c7a2f145188a49144639b62be850b1ca22cdc486890f0a3a318c2b48567079a019403080bb093a39cc29c8e6d1cef131c73ac3f7119a2354403861b084d39ce4378baf132624843e1836906ae3932736c539087617944908e5f965e38025e2ce3d1cbe141473689bd139615f47288b37121e147430783f10c8227044db8e210ede1afc5e24e719c0239be487898c9cdb06242828e3d11fe28f451d8e511cc724cc44c890f0c1e28cc3b78e69056a1e5c35186bf13fe0fc47314e6996e20a7a47fc5050afa39a448189230a7214ec2f285e902060ae426081890a0a39b430986151cca23d447f88cb114215a42b3829f017202f424d8e529ccb1854309860f0a3a318c1f880611cc939b60c4850510be21b43b18911168222842b4856718c625dc14f80b90936019418f8e6b826e204c4334e698afa141459b8899121a243c28e8c6312ee15a42b3860f0c26185430883f107e6019c03280610176399c29c8baf124217942f484bf026e120447488669ccf131c732c427000a236a72fce3d145e28844dd82b91cbd398e3278e618e121eba72fc50303123884728c98d1c01388659b8899121e0a8c14f86130c2a019c030831f100e307c672c58f19230fcc28e4b4d99ca1f8c39a8c911436271c5228a2b0a0a1f843b88a4f0c1e1aa45a64c9199ca1f8c39a8e511c4226cc4eb82d30d661dec3f089710ee2250c64889d89c43388450989b9141e0b4c285877b0fc225ac3b8890f0c1e2852710ce210a0a397c4de8a3105a61f843bd877112d639745194e5f8a0a15f472f89bf05a61f843bd877112d625a44b98a3f166e24344878baf124e186c30b861918c614742b38b0f0bca01842518481101a239a72fce5b0fc21dc415e877b138225ac72ec60f121d396e16986b303121dec66f896b07e60fac59b8899121e318c14f861500ce01847294e21944626ec71086b317c539466728e511ca939664ea85a313a539467288e5792d6306a72aca110b46283a728c7e31c4214144878e510b4628c2728c60f0c22168c725ca330e9228d2710ca230a061f8448787710c1e2892672ce3d1c52339450d8a39138e291451589df0afa14145a88e21131e26344c988f910be24344938e5118c533967148e3d1caa27544e889b313ae274c359857d0a0a1ddc672896b12d225cc59b890d175e2cbc4938c630ad2159c29d87c30bca019c0308e4a9cab38a471e8e429c5338f45328a49147a272c4f18e29143e28bc0c4850b0eee15f4169896b19be2cdc44c890d121e0fcc1f5851f053e15a430a804301be394e18f8a949ca3184c30a85690bd2010c06f8065100e02ec727c861026d3936282857d0bca17a4261882f10ce04dc06e80e50ad2147c47c891096a30d5c4bb8b510f85392e08480bf097e098c724c85914f1391e285853a970f17a45c3858f1539391616782d31369390e700898f1c832ddc60d4977863225da71ece3d1c7f16b42db8a209c7b28f42d18a2e9c77082c3814e39947216045154e3789ae13842374e358432355a719c9db13e20d4c17a4e31810614fa717c2c9058e265a716c3d50af138ae51e8581145d38a652486b31395389e08d81509c4b09c413a817a9c4706dc3504e2193be38045324e1f8076137438389650435387627084dd07bd386e092808c9c3338044cc4e1789ae13fa70ac4e1086d311e30b8c469c2728d42c08a269c0f38047034e0d9c1a384652d870b1491383e09080d69c1b296c7028a489c17348c704c70b0c8d381e5dc89cc9c0b18443234e0394aa1c2c5214e0186ce1f0a6ffc4e50ebe175e01b85d88ba7175c01c85d29bfb18c43b54dfb8c5a1a5a6fcc2bf0582265a6fbc6250806124c29786ff12ca15e438f8a689beb28c42c08a229be709b401e4df1810626826f7c6311bdb18cc006492d925a37ae19187a49bd30a3412282390e01377e1ea83ff17f534e634c86a108aa1b5268fc02901ad14d629a82b097f71bfc4b2873292c705ac4b14af183122c1a4c5c4930916103c293492d925a1e8a4bfc54912f31afc3cd49778596062414f496f89260f7a4b3c6c50f35259637f823f0e0d258e11d819692c30d4c15f81a912bf0ab44a9cb79073124be53986250816125437f492d93aa16044e9492b830e2bfa494c6a91a3d24763fb8bfa92271dbc57848bf84ca377a012c8bf0049001645f800490d722fc4354035923a00d2408c91d102121a648e88689083254c420482f92a620ba409c9531025203e4a9880e91e3254c47848e992a623a2449c953112520364b3880c90e7259c439484992ce2122413c967104d23964bc88e4911325e4444484792f2211a443c977110d21de4bb887690bf25bc42f490f92fe34e20b3c97f02cd24364bf890e916325fc45848cb9316243241dc8cb10750136465804c916b232c45a485591962152419c92910652426494891290df24a4484476392ca))) (q (q (ReplayFast.packedGroup 6 0x2ecc42f88b1103e0a7c15085390a760bd46ee817f00820f4405c8bc49d3721140344e999d363a6435c876f0f2a15347514ea789c610c2751c50b1d4614e4752c86f13263802751c50b082e3a5c39a87bf1d43263c5d98c6713553a6674c8e9f8c2e293274ec4090f3a11b4170801a9d33142c68c890f082e26343df87351d2e3a6474dca551cf227ca74cc73714993a5e31186b90ede1a5a721ca611c7a3a5c72189c69d2f38f474ace01131e2ddc73e8a5c9d27100c1ef4e8f945639de1698e558ef623c672f89688dc3188c32f42ef9c7a174c17688f105de291c4df8a491446142c3708a451c02263c4ca889b114e2ecc42f881f1caa27b41ab82cb1cb70c64621cc43053d395673c8a410c2e28fc3b78e5118ce2692370c50b146226fc28a8e7d12d625a44b98899121a243c5d78b2f124e14e429d87c30f7e133c1e8810f06d20d5c41c89ed1cb639e40bf8a41101a1b8472a42ef8ba60bb447885151c7a0bbc73b8a2d1476298c4e48a670a1639f40c48b511d2539de71e8e771d1e28bc4dd8a2b03122d4416986b31cfa27a44b589691cf224cc44c8b2f144e192414f87c30f7e1cf4386870f06423a461b5836915393a3e285895b12d23a3c5328e7d13953a3e2858e709cef3a3c71e86111cee3a444dd8a271cf22d444f44e7794ca272c73b897715ae29b2748c6111d22271c4e18e791c8a26d43bd8357177e25a2748c7610a2a06245a88e9113ea0b4c3bd8e9392d625a44b98899121a2ebc59789270a7214ec72d87c29d23184474982d30ef62cc47484e939cf2295a748cb51031218443b085151cf21f0c52b82d30ef625ac4b48973113224345d789270a72396c29d4e8f9c7a28f44de8a2114722d4428582d313d61dec73c896b146a3a0e308890e85df38f41774e65812617a2177c51505de28bc4dd8a2d16a206244f48e79144e1844700898f1136229c42f850d0a1e0d9c15c82ad055e0a7c15181a101060c845e2c069101e212a5a6c76f17890bbe28582ef1699394e63389b09c9702f454a42ef938a142c0c482ef1ca6392c5338b97131e217c30886150c26183c285898f131a24d45d9890d1cc9394e28585151ca6256c436889710de3a0c29d4e538afe160c0c4850b0c1e184c30a8e4b14ce29445cb8b510ede263c4fb8e5111362ecc4d7853b05a201f4729829e9c9729840c48b97131e226c7254e518a9a398a177c50b0a2a39444ad886d112e21bc484853b1d060624285856905de0ae414f4e838312142c2c1857f0572319c043829f054601a418f8e7b909220b272dc10f06d21efc267882f106a212c4338e7b0ad217a405c8e5a9cf7160c2bf8c1f063e0a9414f804105a201a2728ce5106ce299a73bca5b1cf227e272dc2ef026e0b4414f4e55808e15ba728c61106ce296c73c835313f12f1635f8794969b28f451d89bd16a227ac73c8a3511ff184473848f1969a0d445e288ff13aa27444d989d713a627842be85050b4623c44ef82d30d661dec66f896b12d20fc41f58b37175e147c0308d2d921a3a0c2b348f19a2238a44e889d30a0a243c6888e2913a627542d189d10a0a15f448189230a7214ec2f285e9098227444e9850513aa15f44ad886d11ea2424696851d0ad210e41f98e6710ba23c42784e298c1e18444ec874913b523fe47f8e551cee39447148a210a06396a714c5050b4638a273bca310b46288a728c5031cee168c72848ff9cf623fc5098a45137e28c45118e8d85a6140c2be877b12d625a44b98b37121e2ebc745c9270a72332621d85e491ff23fc4dc8a0f1436142c169877b12d6243c3078e7f1992285247fc5031c52140c47f8e5b937628ac0c482d30ef638844b548ff8a0623fc4e38e5b12b63a264b48c1a9cb723fc2be860f1d1233242818a4f1cb62702714c9bd14720b4c3bd896b121e183c7148cc9146539ee73d8a429ceb0fdc00288d288770f44260851f0a3a018421d84a31ce939ee73d8a189cff183c3088a150e92285a73dc5031cf639464dd8a2d03123444728860f0c2228943a48a269cf70d4473d857d0a061db447f89c91a223a24487886d1a3222944918b410bca130473f4e898c1e18444e08749138539fe281851f0a3a01941f883eb132e26dc2aa87990f2a0ad435f8ccf138139ee2818e77947626f468881891c5239463b188a11c970ae47344e298c1e18447254bc59c7a39dc5e28e290f86263c4c688f917662ddc73d8e7f1d12142c29c853b1ca226e473e8a1a9ca324342be851f0ace147402083cf07e23942744ca451cfa26fa73fc9bb145639f6169877a9cf726f451c82d31bc939de71e89d513a2278c4eb89d30afa1f0c73f8505131e2cdc4868bb31a5a31ac631856708720fac0308e82978b38f45e28a1f142626e45078a1d0f862d44285898f13ce39f442f4e658ad2159c05e880d11ce39ec29c4bc59c7a2f12731c2e10f312f162818bc5145e288451189bb0f8606244c682b91c412f162818bc5146229242be87c3131e26344c988f91766217c48689270a3a318c29c83d10ace179424e843b00c239da5e2cbc50f8628f447f89ca978b140c4c7898d11f22ecc42f890d0a722f142be8567098e39925e2ca3b137a06247314b4d969a2f14743c76d0fc12f1671e8bc513aa27444f189d713a615f42828e7f166e2434696851d18c615a42b3843907d6019c0308e8310de) (ReplayFast.packedGroup 6 0x203442e883901823c4a78acbf314893c4e12e82f89e2320d453c8c1f1dc20fcc2914f0f8ef625ac44c8eb312d22cbc59b87bf0f8216cc2d883691cb720d441c8a79183e3b841f38f0d101900ce71080330b5a396a786c50900c230321f3c50707ce1472784cb771165396e2af8e5b1e093bd64308863106a3b8472fc4c30bc9396e4c78b771cb61dec4fa4e5b931e226c6f28eb3132a207c4c688b106ae0c64724839905ea0bcc14f82a104fa057403080c11117216c42e880d11162dbe77d82048067157c4e389b506ae0c64019877b0f821f0c4b585b30b6222644588eb305420bd4179806116dd38864e282b9138a396c78485ad1dea271472f8e010e12263c4c68935113638841514e5f8f620c5c14f8e5f112d3c262d689c51cb63c244c78e009e170fc43274f0991360a7c783c31913e53c163e1835713e5396e72d8bce9613030458482049cb7062477a8995103e263c72d89f29e031b143ca4e2180ca3c0432487611c413c0e1708d889e0318dc3548bed1356293477fc55516993bf673585e89cb7226c4538e5a9df7141c30e885e971301946ee8b890541224e319820f0e0100ce4ca881f131a22c44c7889b06320d5c2af829f1c92224c0194ef98a0614ea724c31902620e6a449c31f031608a44df82f317e60d5c4da4033931e226c7598995103e26344588357063239241cc82f5054200cc02180c110ba224c1404eb3864239de03382a09c93265440f898d1162263c44d835706320bd417982a10732010c06082511c91353e1778eb31a9e299c2d68e769def0a8406f82f48dcf1b9c25086ea9cef272473b8a629ddb189439086649a9f0bb46a789cb143e299416987b30f5e240418b824b1de629245f9871d1dda0d1a6a7c9c51a9e3bbe1698a5c9a9f27143d78eef1dee16846a74ef7938a1ecc18b87c306ae27cc52e8ef31deb2fcc5214ef383121acc585cb0b053d3bc60c4864e9ddf1ecc18b855f131e3aa444d881913ea0a7c5f9818914893ba61a28b4515c212e42bc8ee90a5d3ace177855f1dde299c2d689c90572380450e898f114e3aa44fb83671d660abc528876f1ca2020c4d74ea9932a207c4c688b1131e226c1ab83191d513bbe7778a1896df09745b749018f6624043d74eef85da3b9e3d987af0496353c773871d0e4e00b4776c0f501f615e42978eeb89ba3472773c7b30f5e092c6a78ee701f600b457085791dd301447074ee7849614ac29785490972103c01683d51a413b9647684f0981b30343bd4ee3916a2652770c5930b1e202a76fc2d31bc9146615187610a32192a61ac17f030a30d25a7cb4f12ed3b7659a82a29db7163c7474ac38a0a15f45614ed980ca265a76bcec9121e3b56289880c9da70d5c16b89888e371c6c012894e9cb70d5c72d4ed183123b32767c6b714013b3649988990c96327c1514ecb8e6e2a12764c61d1d8f14444874ec5834e068c53d4ec386320a82675cceb0ef13a962bf8e8f89de17920e2cc23038a0e62746c6630cbe09240cb4e8b931e39b65bb8e438eee29726f2c31f11af061414f42ef9c7a0bbc31b8e4311ae28745168a3b1cda299a664ce0111e3140c4c7899311f22ecc745885e91af18dc71e88d711e2299451e89cb143e3a3451748f19c7a235c7478cc9137a28e416988f11bc93a3e74789ba999318dc700850b131e264c47c8bb316ee217c49385391d4a1dec1698cc913713a966648a1a978f2f1c4b44cc98afa332246bc8d714c13936459891108fa0bca46bce3d1c9a3a6471e8ea50a16235c51a8ea31466188c3b787971c02263c4538bb30a72105c34e819f056a3b061b382ac9d4b283c4dd8a270a063a8c512876f0f2e0ad475289a100ca38044c788f91136148415183e102fa2fd2752c2b505da0b844f48e0706ce0c64621c98f132a226c453881f1885235e74c8e3d0a16235c7518eb313853a6638e87ae91af38f476084391d4a18dc74c876f0c46142c29c853b082e3a5c34e873504ea1efc4c7885f07a206e413a862302b205a4043866110121c7446b875d097a109a74cc50b1c023a645da4ec19d4a142c31b8539082e3a64311876f1d2e1a7413a8ebf83723ae6005816915f13a6650a857d1d723802726ca29146e142c3628e991c9a3aec29c4e4d920621bc59b89930f860d5c7268a191d7b01942be851e9d77107c5034eb9931e264c47c885f124e3322726c86f175e264c49087c306d60da47268a189d331ae45264e4385de390c74c8a5e9d6f2e5c6ee8eb5903e2652759ce0106ce0ae4758c1a91d613a6674c8a609d63323c1564e999d3228da757c6c5140d3ab6170879c9d3338f474c4e9d85722b0274cc5151d3226ec74e89e906ae0b2c18c8b97131e26344ca889b1162207c754c2a105ea37741cd80dd0086040406080691092216a74ece79144e38044c788a71766322c75487611d3a289435c876f0f2e394415a8df11d570d9c1574e9d93761cdc7558e9d03522df274ec775082e107c4fe8d1b1d393aae35186c50cf2107c4fe4ea99d4614ec512876f1ca237c274cc5150a163a6475489b506ae0c645cb898f131a265444d8bb310be22c440f853905e60bd46ee83d102ca02e405e8807108a01a415b82a09d5339e44e18ea313821dbc72889971997332c7004ea38c2e1cdc487898d0f7d3a6628585151d320d5c1658319172e263c4c689951136)) (q (ReplayFast.packedGroup 6 0x3d2e2d38a289e931c743db4d9f8642367a7a3c4ad10153d1638e8664984f0c846134f4383ee1c0276fc2d31dbd3cf619287a504560bca78ec0471aa539961b5836914f132ce276841b08892efe26184cf0889190e2a58f2c88ef1ab40d48a910ef10f3618e8135073500ce0198643177e272c15c89cb064638ac65c897b115e32cc51782f5017202f41e68985124e232c4c088a7113628f414f8de5054205fc71e84771cca0aba23bc069108a212c40388130a1611dc2b34cb393960ae44e583cd143e38ac65c898116ee2ecc453889b145e0c8c1508af100ba29243bd8a651c7a32cc65e89b0879b0f3451e4bbf8c8600cc78e82b9177d366e2c88d9a977f190c0198bbf1e3b26f44dd8f1b86ce3c6a5dfc64300660c8c5df8a2106ce3c7444b88a1115e2cbc4c382f50f86158465c4f1d86ce3c74191829f1bca2bc40be817f14623cf4510832305da24b465c8709095a16344168e3d0f86142c4c7898d10be22c430682f50cc202f435c880d0c3228ca78eca2114723c7479ec97b165e38f43e14f1d864632e43bd896b12d222c459782f50ac21f0a5dfc64300660d9c78e8bbf1e36145404d4e4f906a03947274f1d86460d9c78d8a0f0b2232e44bd88af165e0bcc3e087c316e609742d98f1c9e3716042d38cb91def2f043e140478212011c0604e2d981632e2321c64314c132ce4e5854d0a5a102400f835313f23944170876f0162294c03d8cb29693044c2d58a78922f183c354864a8c87190c51b4915864632e43d284ad1646167407180ed05ea0a8444d88b28b3b1674409891690832d24150404b895a0c8c2ce89151232245c42b80251bca08ac389889711420bdc4ba80c10ef20004001804b0d5a21044ad46439e36157c019832306ce3cf44dc8ef7056a16b43e1898f131a226c5bb8b55116232e46d687a505ea0bcc2ca80b703ee08ac416884910e6190c4e38e2d1e830aec4cb4e2d8a9a1e6429585270eca1d9c3b78e2d00ba01b42ba8579001a3d04152464385aa1ddc1158f4300d20a940ae86429e87000402182a50c87190c0c64ef786463bdc2d687c3131e263444d8b5511620a7c1508cb905ea0bcc114815d008616544168831102621cc446885d031a030461b802f04093cf615c8f3c9e8313740be85d902f600dc0de4f3d9dee3cf204dc09b1def0c8c77b4f3d9e7a2efe5df897a9e7b157c04dc32319721e942ca8b231e7a1f0c4c7898d1326214444d88b1124e0a8417a880b1026010c79188ef109600c4084810100d217b404d801109e13bde6d6898112f6226c4578ef69e7f36b45ce8da09e7b16c42d9832319721e942ca8b23101620c453c894d1e7a1f044c7898d113622c479182f49e7b0c8c39f825d05e61c64459889b15e139ee73d80689d1f16547474f3b8082143c29d4f3390163ccc53c4f398c4a199279bc737149d3cd627685ec9e6716c472f84c30b2a39ac2f64f318dbe0812797c4090ccd3cb620485269e570a7c6f28f2982fe2a52793c50f008e14ea792c4030a4d3c8e6f282a11026010c42e80c09dbf2d2476f4f218b62130c09b85ec9e3700cc78d8a3d13960f3615c8591197226045bb889b11f20c8c3bd829f1d6637941508af114ca05f40bf80611492140c635885f07c20f343068663100e1b1460f83ed14193c6e01983671e3628da78fc857183d3c76191882f106a217478e8cb90f4a16642cd8c1f164737941158b23112d3c764c0897b113622bc78c82f49e37164465c897b165e1f0c2d885b30f820c8c45782f304ba0bd44c0889b11f2157c78b882f14f221740608067054a147c0ae8c349e333acc150806101813c5e28480610a3d3c564a1884296d716fc5b54f13899e14e25dac5bf176a2e9a787c2d3064625ac4b48b55113222c465c87a51dbe0a7c75982a1095a05fc0308517183e20b4406895b10ae221c30e80c1040a0bda72fc5b11cbd0f9e41a83e714f13ba63d787b31dd22402780c76f0d410f9e60f83e710113bbe30a86131011396e2d68ef8806700cc51b485985960c641ab8897113e22644578b2f1682230c17a82f30f821f0c1cd8399021a097426880dd04fe20d453c8861183e216409c80c100ca143c63184a90a4100ce0198a5e986b141c284880897df227c4298b41113a237c563806500220fc461a8bef0bc6111a710c3e10cc5353e312866085df05c410d40339a9e00cc1774b89904e068c00a81ca806700cc530483d86322e22277c5551e010be647e8c62838f256c4988648806727140198e211ddd00ce710855f00660e2c4e2883d14ba0d9c3bd896b11320a8c03280611bca3acc4b9892712d22cbc4b8888311621f043e185b30b623c3c72d883514f2208c430888f183e21647708137018217bc17c84ef02c2005414181c69e1f095c12e8261038e0be40e480c10d6e216c4138014804300842784ef5816e15d261ac3f10d6a14743b08b00970f095c13081c8907b0e2c2af818902fe061478a877b12d625a44b98b3711322cbc4938eb31e1e3c4c3de836b06d22e1c77a813700ca396c2618ba70e7a17942c78c351062243c29083cd1079396e3bd896b166e396a789c77b12d22cbc3e185b10b661f044b588991d6622c459b817f1e2622c459b818502fe06242c78ee1186a20c453c890f0e7e1d0c12e883d079a0bcc14e85209e273c3478985070a3a0f344874f13901e) (ReplayFast.packedGroup 6 0x184086825d107200d4406888d16dd25361918cb90f4a16642cd8b231062202c4a68efb0e322bc444b88af165e0bcc17a87c116e6043412e8a789df71b6c44d8efb0542018479546db9166263c36d49158572286419185dd122a260444d8edf8542017429549158b6e245276bc855121539f619185dd06ce1f0c4c7898d16aa22c465c87a51e7a0bcc17a82b901c612b4418894d105a226c1918af1160e0a8438c817f00861b7c4068ed71df61672025c1c51ebe3eb419185dd14ba0b4c7798e7d1dbe25ac4b48b55113222c45978cb90f4a367c2568831129a1c6402586db85e61b6c3e0404b92d62d5465c83230f4a12b444c82d31b3e22c4779836b06d23a442dd8f0f00953eb60e2832314ba0b4c7798e7d1dbe25ac4b48b5511322cbc65c87a50f861efc6cf84ad1d2220c439e894d0e3139a645a8986838b07144e24c07968221b25a5c14d0c0921661668c06868b140c4dc41c5838a3d7c1a28b4b14be17744f983191cd2154c2a289ab14323c642db88589cd31fcc2d082ed1cd13e562db8a289cd318143d787b301f23226125834696972d2c52f4bf9889a0f4c2074b1f8ede2c7a5a5c7f91cf229545a585530a8a153c4d58a19140e0b445f987b314860c5c3088c8896971fe473c8a5505722fe452181890c221fe41768e69112e3e544ad4345868a2d2a7d5c3d909b610c226bc6050c16135c27d4fa999162ecc7c84b4b969627ca1a2c1c5068a3d7a7cec61f10193e6659d85209f271fe448ecbf112390d1652f87f91cf229541768f95068a23fc5214ea18a8a1e621a2c2ed0ff23e541a28a551d4629343b786b90f2e0b847508e00838b07144e247b580ba14820e2c1c50f6a3e72769cac71085072e0c481ca96bf1c9c5af4bf98b422fe448e4e95881613ea0e2cf5f0f6a3e6452e8f9b13e60d5c76987c3131e265444d81c48f6b3e4c3da8e949f4f141403080bd10653e9641a8fa3904600523daca5d0f6a297a54dc1cf0396094c14147b585a60bb42db8f9514523ba45f98a19148606243598ef31cfa0c5c4b587b51266226448787090c26185477883f315352c7601288f29537379475982a31536307a1a2cb1d068a24727d0c31707793e7e00286209f2b140c2858a191dd228a27c9cf5f1f2a3e4c7cecf9d1f3629744f98a0706ae0c6435b877912d625a444c88b1165e379461182a105ea0bcc5b987c102fe043402180df04ba00d44178a791012223442e82051d9203027ceca5d13e6281c35b8ed29f2b3d7c7ca8f931f313e6e16982cb13e93e662ee8a5d13e60b4c1ab83191f363e643bc896b12d225d444c88b1165e207c15082f505e62dcc3e0839b01ca043412e81389f3329744f983571f313e6e52e82d313e60c647798a431f361de44b5889905423c6402e8a1917a7150c5e94f9b94ba3e6673e8a5d05a625ac4ba8899038b207c0e24f978a863cb27cacf950f86263c4ca889b16ee207c52f87f714ba0b4c3bc82d3038b29740e289f29f2b0d5c4f98f938fee297a7c8c41f1f1f19e43b08538864f165c19387a69f1b24946808e8f183d3e2e5d988f91df2024c6314f89846a1e927c3c7130f49068e30d81a30cf53e162938f8387aa3e06258840e9eff3d442974f7d8a922f4a7bdc80b16913de6413882c9ee710646214f5f806629827aac05d0a5d073612a81cc82733d5409c4033806628da798c1651e613cfe44d82a09c9315544b3409b96aa2292019c9c50066026c1b385ad0f8626345aa8e489e47198433286c508192e765ce8cb89e330b446034ea9973a0a82724ccb919f3164450c4ca58e82107467c8ba69887143429c409b8b5a00cc04d8f1b14512d4665c8ca50bc9221e2c08cb881373d7c0198323013638044c7889b13561534295805d05720a8204dc55f0a2a00cc19182d11e7e38044c7898d11362d544588b070542379465c809b0f4a05fc02f859506d60da47918c1f05ee221c798890f0a1a3caa41ec2cd107900ce01989c488fb142c48740339ebe00cc754847d14bd2d2e16583570632310c3e1488b8a0614e223ec7f51116286451489f31696169c282857d06ae0c644c68b51121e22c44868a430c1a0bcc23e856703ee2954239871d0e09222e2af8f73131e26344ca88b1103e222a4bcc55512f10f461e884269117226c50c89f306ae0c641658e4907320a8414f82f505e6379413e804302fe222c78c4f7393e63dae1ab8b969d533aa47b58a5e92ff1dbc4bf4f6b8a2a3d7c01987f51ee63dac4c7898d132a226c40f88b1145227cc1ab831905960e6c1cc82a1053e0bd41798de5026609f4021817f00d2211444388071d9208127b5c0331ed63d7a5a5ca29169627ca7bbc3570f853dce0198f5f0fea3dac4ca881f1ec627ca26ac4d509f93dae7b98f4b0f853aa652f8f6b00663d7c3fa855f0a2a2e5c75489f29eeb383c2bc4f6b80663dac7af4f7386ae3dba7b8c5491e593dbe3fa89f29ed70d5c7b54f6d89b6125a7b5c9f30fea297a7accf590ae53da642480689ccb20247324e2d8b2238b27b3c66512c61c127b2ca570c2229127b1c3571ec30c646ee41c5863207127afcf4d1ebe2972754c2cb1d513d7e4e2898f16ee39f27aec6330ed52f560cf8bd49eb73d442bc4f59824215e27abc1371eab20bc4334f538bda12942f44bbf8d6e00445df4f5181e601440394f4f81e614ba7a6cbcf146d)))) (q (q (ReplayFast.packedGroup 6 0x44863b28700a23f085c18682770e01402e5818baf1f1e14e429f87410ec21434287900a9f1f2c0c5d78f8ea23b0cec06680fca237006c2354ed584ee0e2401c875c9d0b144476a456f8ade159c08580e31d0944662828a74a22f06d434c51159d1e17942f484ed01ce2a72889c37b0fc144463f5875506f21f7a887c7ef16b9443660587a70bc317845ba510b8f822dcc083825714f14426012894f0e31441e31f829ea00340042ba48f780ce440c47b8c6291d31204474885ca20b0adc15651038266164c2f4510181f601ca6c8c79303d5310e1e38c4287972d5448787a31b5a0f2c2ca85911b2143fe25c840ea1fb16dc3df50fb8a9601ca87cc4b1092943de121828ea1eb03d406b50f38c2e217a878c98f05862062877c23b043543b607b83be96170af458550eb8c561dc435050e98b820d843e250e78b5a1792872c7e90f5d438e19687aa95270fcc1f58a928303183c0c3818121c2438a495c53d099a14ea0c0caff12560602871cec514f20724118880aa1c3069c5c3867aa13b14ec84e8096a1bf1fdc73c4187830e06060c08a94a1bb062415150db83060a8a86cc083012d435e2a78b4c979b2f3429050d58a06434e0328b3c973b2e7458350298c561d348144f998e921f7a59ec3f1167a3e62868c54f0f29433e20f90cd8a16168c29c50cb84fe061c0e450c986a21f82863c319125143162df8ba6a1871fec1de50bd8a1642f2860c7370f8142fe1f286130c9542f62db853a8987130c27950bb9046004a85cc5450fda1e6285bc5b70f8542d628585a30a7542ce2c88c6aa1631fd43cb50af8ae642b627286fea1571d3c2e787e4820f041408387c2a1530514301425384be094a853c15b053d094e12983989e8b18947a250a598fa14f2851c509121d428626084f2a13f010454a509d8256307284dc5870f4d426628285870a3d425e453898f177941f603d907c91af0ca446b509586fa0c32849c329053e08b61168398809b018402650918b2232e2847c7e7069d3de67bc8012a11b133433c508b84ee0e1a844c21706fa0c52843c32d06ba0adc4c789951136229c40f829f055a070c8424ef78b0e16dc77b8c08a10b0cb41cc5083856e0d6c04482aea10306147944e77865639da5bac77b16ea0e6a83fc5bf083614e283ec12b0159309615b8353184941ee360879aa0f3185c4365073865a01942c890729e6b16ac79a443d80ca140c7f282a1112e227c5d78853087941de3cc87950d8e0b9283ace610c8d41ce150889b13023022838c505182616dc6364bef80ca2fba837c90317662d54486898f0f4e0c5c82b4fdd83523f72836c1a920d7107c6cb4f9983121ad47cc50699d521e92833c1b90d41419639e8834a0c70dbc15781110f85418638a8ef120bf12a43d1505d808602fa03fc36f00fe0aba82dc77b20b331d429e464590da1d8c4878b41114225ac29082a30c8a1df282bc5a70f8615a41a880b7061d22e619b8813117141563078d189f5f154c7d74e2d857a38b223fc3c908fd414e45682b0a09314148245051874e1812827c2e115f94136044853aa09717442b9504980ca3f02823c95b12d141161bb9043867a0c32820c26b0519368e1b58da2a07f0e740738398a07b1fa43ee503b894612946355039a06e0e6c07480e518c540de07780eb18c540d61448278a067171c3f050318fee1eca817c3231b9940b60c58329053d40ae1b68da70f8140a610b8700a04f0d74156502596aa40943d14c5d8d663172812cb37121e18f428e4c5d85a606243088c5ca047155c05850218d66062462ecc5d0ef1407e0938121062140763098615100d2fbe0c48bef05453e661f88b0105461d847cc48fd91fa148a80dc2e30f31406676b8098a02f181c3c6860298d3140c0328c6918cd405670a846889ab11b426a8470a02723dc2f4501180760e02807c6bf086140361bb87ef0fc1402e33e80811d8940261f983eb1529401e4ad897aa00b054c08b8ffd0ae9400e30b8ceca00313742bc4fff823e0e027fec11b02a533560c58cd49ff71c8438f802c9ff306a430c82b11fef021c4064ff5961a19f27f9c423084a29ea7f8cee71fdf1ecc7f6c7af067e0d0425c802c9fd731dc29e4fe98a0a3af27f3c0cd0af13f96281806511fa14827f1c3d3086d3f862d58e309fbf020c4d84fdd927e19ea7edc2af156b2ad44524fd993f20d4c4f14fd78ece0c3c18a823d069d3f56187823d0629096608b860282c309640b082029fa7183459a864699fb0d7467e8a829fa30abc7dc835b10693f3e2958f51131615e27e6c7af0f66092c7e4802d096e180430583af1f97046c0a74fc981f614aa769ced30c8d3f1e07d802c9527060c5494fc586661c5c3d24fc38c2a243a7ddc80b1f753f06191858716770a8459d851e9f7f18b47dec62f00193eee266811314f13ee6157825f05613ede28684190a793ed602f82a09f67196432d84ba9f631acc3bc4faf829a02d22ddc5bb174d3bce1698ef2966b0f842934917966a245a7d6c5bb0f7d3c3e28285689df7012c4e24e7d80ca30646f2cad705412dbe0ae8229040924560af818c838b140c29d8c750ef5012e0e28f5f122a012a591c0e30b3925363fc8e50922b39f41b389150aa615144d58a1905a2253248ac91505722536191894d130225ec44d88af165e2c1c1508de505e60bd43e08b7302fe) (q (ReplayFast.packedGroup 6 0xabc6048a8321260a8485380ed095a427a943c76f0d7e42c2942c1910cc5338e39b8ce3188d3a9e34c8ea70d394a0e00d8468a503085401e527f91660bca93ec6a10d321aec218527b8eaa1f7a93cc33b067200b293bc6bb17d149d655587b6a4e71ecc3d7927186822d7a937c479153949b63e08b731805458e11b9162845b08cc116526b857e06848135269931a499e4588d52a4cb083418652638fbe1f84138926189ca00f292fc06d2349497652386b31391496e51c857d1455496628190470ef5495e352818b15fe495611b829ea4a7183c3528646a2b718448ad5251848e066a927c5d10079493625c852ea4972984924c35d13e5320e3bb8973124e25a4597896b16aa16b4281859118a236b42f48c831cbe1f0c08382631ead43862c88d0e9b6f1afc23584670aaa006a5c1ca8b0e012c0e0168885890e15ca1c7c1271b6d08be15c81a90d52183c0c4864b126224ec5818a8d110a22848c5867d055a0ac487081c9053e0a8c267810f045e0e3c07588351705491e3b387690d3a37ec922c2750371490e0048007082600ac0cd52418a5614bc2a1840ea47f1c1437f8271043548e637f92390e0548f61a9923b8586333a91cc633246f09bc10d52358fea39e283dc76f20f5340e3b68d02a46706a4357867c961b2c3429f523189b60f6424a522f8016123c10e522d891648ae01680c70ae948a63b786c10d31489e0c88e24a44b0a5400652238eaa1f928f9c11d23e5488607b814ea43f049c90d521d8d761a6290dc11f0ae948661088700a0bb0064899487790ee21c22adc0190ab504362b68567021a417290bc61114e948561bd83790079454e4c088f918d5439e2c885ad157e140c4c7898d132623e45d98b55124e31ac63185390f461e9c87383f301d6109438b9152a4270b8c6e3521189f61802907c1b303e147fe1f891fea41b243c4c687c6a06b05a481a819c975b1cdc5d6520b8926122c06680d5005a2a7c0065209a2ce481e5e08f7689972cbc46587c30f7e159c13184cb180538263088e08a40b124c218520387e2480620f91ff8d4e2eb2602c503180947f62d185e4a3f70adc61d51f98a0647de80387a2a3eb275c0c489b2a3e7015406b51a1858246828f8c6a7140d47be35489c49b37366c5088587144147b6109830ca3d7134c25784fca3d30d2c2b95013826a404c60851e781f60d3a8f2c5031a321d8c2128423115a333a8f1c37b06fe27dc18c89e0a3c31d3c3ee51df8ea21f7a8eec2770eb5025e15b808300ca04d456288a3012d4276281808300ca0aec56288ab10a621bc84e4ab5956a2b128edcb6312ed476638486ff1c0545963f687dca28f00640fa4fc184ea00f221dc7610875012e0e0804a9df71a9c8a346b585a21ad273ec5051f81382e16a8e7c9a5b1eec77d4cd5858245923acc6d71c151a7e3878cd48d371a7c34d47578eae00ec3ac4bef8a1634b2025c7bb00951ad635a8bee80671eec01951d78d5633ba67ec2b719f94086169902098d30aec6344ddf87ae377a863c2cb218d235e16588d69c3f139470f4c538c2e314a4bcc76f12f1388e3178e22a24b18cc89250b98eda42e2875c74921d5450e3b68a609e6308ac7984e938c4e3a4a177c26d05dd195632a9142a1df05ac8774be997d200f28eac75315ea2e4434e51d38b222d665ac877ea3a3287472d8a66a39f26043d351cd8d46197a8e5c32d23930adc14f51c7852a1daa8e2c7f50f5d470e68e8572a3831e4c05651bf8a7e2c545cb51bd800e01ca8ddc32320d146e603282bb054146de15d8c92a36b16c45d351b38ee21daa8d8c173037146be0dc91ad82e61daa8d5c53518cd414e8298946a3531ae43b7879aa34f1db43f78e50a28f183c8a351a58a9614aa8d1c2190e0146861a983cca33f10947f0428187360e7c12a8280a33b0ddc3ef519b8d9611c28ccc981114e0ac28cbc295061946563a187c104be462a76ec2b91db9464e7288072a323002403949058b5a140c2c88904a31f2264153518d895a129c2f7518b8c1e19ea839c2cd20e53ec616b8fb092830d7430786a90352250433d51898f0e149a8c3c1f503e605a40cd51858b4e2ee28c1c0e9073546060418db0a2ff142c2db8c0ea2fb03b42ce4ddf8806377a8bdc7c322f3043c29d517786a21f028bac59b0f4d45ce2cc83ed0a3945c635c8796a04b40941fb516f858201941968ab522c93c4e885839a923f205448f85c289a313447894b6b975e2cbc5b5516d86be1d0c3e0516b931e263447c8b55226a14725ecc3e117b145a65cd9098a2cf0c743d2516586ba2b1204ec4930ae5005e00b809c87b70f6c21b516384620e628b0c7e90f65457e3bb8ad90c95457606a8312a2b71c2c32451598e2a1e8a8abc0a900f136d644c8b55066a36d4153515580da15725abcb570f45454e58e84f0a2a3161c3d1514f92862644628514d8a0633ba8a5c3d70825452606a8578a28f16441f88647158e260c3d1514587ae103a8a1c3d721fd4506487913f914a2b1289ec50b1cde42da89dcd81037144e61968dcca26f0b74059513587c22f643d1469f8eca1a7a899c0b3016a013c047513189e217b2897c1b303dd44b62378fe308e144ae37f84e307bd44a635e87329f331dc47cc4f8194e63e02893c9e319fe276a892c2190e09448e2d687bf0a72133c2134a9f8c661bb41248a9f1aad) (ReplayFast.packedGroup 6 0x3d844d3532993ba27cc51b883d13554c960038381011e06f499287670aea1f746c383a901624c8a993c50314314c96003817b043e009c06b8574a6472974990c777263f25ac59b931d94322d9c4d5531b852200ec01c8a8707114c665a287b6a62f140c4e85311852200ec01c800b000e104c1a5802901ae4c441c453158c8e1e8c968d2d114254c4e3db83a50f5d4c462e78576a61f263c3e1530d807600e41c35309a5924c22985ca41147e280420f8c52a613192c3ac818913854c1e3bb930594ae29147048a62a607295c5228a4f14c643045d18758a5ff2994533877715b2383279bd2c925fe4c0c8af8f3714ad4c0e5208737147d4b765328a67143e4b7451e53018eee293a97fc7c1131e24d45bb864b0eee29121d6c7c3131e24d45bb877714ae1d645224291852a00ec148900106124bc41d686290cb64bf636392e8a5f7297c5d6ce0314c2293452a8a431d762eb297cca4714a208bc4e452f794ce16b451d52f58b5a28ca979ca610b5a28da978c62f15dd400e5308a4d14aa3aec39b900299c729845268ce314a94bbe1a88a610f86263c5d992ed8a723aee75d8a4ca5d306f40bd52c99a46290430b8a3e85230a4414a8039075a18a432d92c920021024205830905fa03343b5817b005a1a3c962824d05161b4a964c3ad0cb618a4148829525921374969862925d14bae74587c2a5d30a543b585790d1e0c240bd52c9875a18a414892c90d764b2a970d2e114bd4b9e51e90b3143d4b8650c8a5d146e4b762c88cdea5970a5496952c98cb618a414882950016103496584b1224a15dc3ab83090d1605ea1d6c2910016400497084830ae2134c207845b25ba180430183ad25914b76148900105fa4b8424887b706a20f843518a5f1c06298451b85ad25b94b9652f8e0318b94b8e2d68a3898bb29544e28a4318ba2972970d00105fa1edc14883e1224a15cc52f83510b421a8c70192dca5bf2f7c3e152dd94c2295452186110f862e8c32352db8f6e1ebc19e8800a5b341cc4d252d78b2228da96ac5ad14614b4e3b9876aa5a3164451852cf94aa290c52e839d8c22457a148c2950b9e4b3c1ce876d15b6173c967839d0eda0ddc14a800720020c2417e80cd0ae61dac241816f228a1b2c14852cfa59a120c93a52cd8aee0bf43db439d852a0e74314865b259a4004204840b06120bf406691b30da605ec01681d904994b361ce865b0c52173c14a803b259a21dc96786c9037a05ec1848574a59f002c20684b10ae54b3632d86290b9e0ddc14a803b06a21a8c3e888032596116c22c86bb0d92101c30181bd025605ec106802d02924b344fb8a6314a227241678476a59b2974722877912e625d4429881f252e279c4cd806521b14b2e32d8629052a002c20684b1096a15dc273830908661a440bd439d873a0bf4800439d8b9e0e7443b86cf0d9a47a42e782952002101418480cd0ae600b426f818f0fba09343b281d902f52f6e7e98a5f1c062f6a7e9c8a512d61ddc4ac89ac97b72d545caca830f46279c2c889ea90ef1dc45ca439d8b9e1a8c2b987cd06ee200c2e7829500160d44241849109a60d2c20790010a8614ac184876b0c0629a40b7812b049a09ec52e8a5f1c0618345ed8ac71fa627b443b82cf07394b262418295000e15d418482fd019a1edc3fe87810d8a1b2c3b5816f05214b1e06680fb06254b16139838680ab047402a808ea587184476948e1883e140c22088e110d94b06014802b069924f6352893d23154afe1b1836514f14af614a832313c52e0616a8b80a57712d430551ab920622948d552b9a00234742bc48418a5e017442052b78f661ebc38e8b5f01ea03ec80085791a3a14ba95ac0190aa202d2959c7490fc94ac602e80b4a52b188c0d99294a55f188c34b86a10d7a06e2956c6230d7a4aae0c88af897b32f6422052a9826604d47bc52a78d421a6c31186d4a54b188c35e86989c9702e472552a3869611aa93bc62324ed4a8651b858114514a7e1918deb1cd339a417a529d803a07aa94dc5f30a4d4a662e5903c9cfb01944e68e7d13ed4a5e196839aa52b1af434e529389f6182a575c4e5024e2baa0e7c22d04fe073a948c87310594a3e249923ea45b03e40a74817863a0f3440b88c2a143110c8508446a21707cc0f88241051d427e016840b0a4d2dfe316800c85b70b6c008877f16fe0262842c241051941962a3852aa0b31d5401e5023803e408a2fec01f016202ac2fe85569fa302c405580f102a617f43ee4f358b9248b25c9c17302da07ba1cac5031a310e4e39f90648723140c82c8776871b16b42c883930f4e0e343bd896912e62cbc4938391172d0e362d6838d072a2e4c5cb43938b2216b44c0897b130a2ddc59789270ef62e5c1c985e88adb161c2b64291807600e401680d909220a44395824c918f15d42b980cd091600b243bc32d056e231444d82a100ba0a7c463892711862d545bb88a7103e2a0c6048235095a03b44168c1f10921d8c28b804500d221dc5368a4490ef284c29585450a92020c5188a011fa204d479a41c3865a094c1cc829f2126070c0d7887703193d1e1ae86730c32427a118c32d118a26044c7908507362a0c6048231221603a47a3528d914e217c30c8ccea5170b24161899a9f97182c7e58600a5132d7c32b80fb0a61427e19682b70f82263c4c689951136229c5aa881f055a))) (q (q (ReplayFast.packedGroup 6 0x34725edc76b0aea15cc02c8f36874b0a441a886a317b6487c1d292b901aa0bf43db8f370ae633a41b9837726be4ccc1f086a30bb2003427284e107f60f5c9bbd06725f54d7e2d0935e99d30e9414892b901aa3cdc2b985a105fa1edc90f835107c24ddc84592c5001a0f4c1eb8ce90b421a8c9b891d8a6ef0df49b4535f87c24c1a79bc3d500190e965ed921f1e6e1edc95c87af26220e94295845b1f064d7c2b953758d824bea9b9ca5914a226bc39b8959191e1f1a7d4cfa9131d4c1e97f87c3131e24d45bb9306a6db11349815363a3762772982ce03205d4c0e1e984309e6f4ae41a88f36a59b05f47018a5513ba290c4f9930322b53cde05b89dd14be380c94f4bdb86964cec5ed93051e6e4b343d787d326c61fd41c3536397b60d2c79b930526c60cf43db5363a59a1ebc3e9933b10024cce2e2803c9e6f4c141a5933b075a0a441a883e10d464db479b91e90b424d8c01e83d70b8a139483393331df5419e360876f20cd4d8e2d083e10d464d8c2084f37a6da0d2c99d835107c21a8c2b98f3700794c165ed834b05220d4413b827306e60df42bc857301aa0bf400687b726094dc615e82b713e94c161eb83ad07c24c129b7c5a125d54c162d086a325d633a67808ce8a3b34cfc8ec87c3131e2ddc3bc9304a6d71e043b54bdb97b64daa9b6c34b26764da29b5c34b26760e241a59369950e00f29b3c41f07293cde2d085c525fe1f0c4c7898d16ee2d543bb8a1b148a295c53190e114712f6e5ed93131e6d0e8e1d1860a9e6f0d2c2b98bdb1e6e0e0a9a7d0f50f6d4bae9758a609e6f1f4c3d74bdb806e0d2c14885791a3e15cc2d0835107c21a8c5ed934f1e6e4d8e35f93338d964d0a79bc0371a3e117c22d85a104d209cc01d8f7506a20f8435185d926ba4ccc3678f3702fa07aa999c0371a3e1b0c1f08a5f06a21a8c53087c3131e263449a8b5526654d761d4935ca6230144988534f869615e42b9838317b700dc68f845f08b609cc13b83510d460de43e985c70fb22f6c35f8a5f006e0f847019327269d22d645a8762a69f4b2402a8c9d0f32035c98882b501e202b43b18ed3115a2b144d24bdb87c21a8c5ed92c914ba1ddc4b58933269d2f6e02a80371a3e117c22d83ad0d461a84316914b001a00a40288153015a2f6a9afc7d307054d761d3860a9df74b2477d87c3131e263449a934f96aa297c7019314a673380c3d2530394ee459a77dca49143e28345338a531c223bec51e51d99c1a299a68fc411082a002468f4f7588b212d420a43ad889a0f4c20842918522487c01e8f7523b24d7c1d651d98c52196c9ae43ad9eea0a4490f803d06fa4ae417e87b71a3a15cc2d0829506e60d441f083ad25e233a696486a314be380c53087c3131e263449a8b550c8e4ce2327c32d13d90eb67ba92b905fa1edc1488d1d0ae6487c01e837d06e60d4432786a307c24c0c2d083ad14ce33a44fb43ad87c24c0c2d083ad13f2384415e91388c9f3dd4148921f007a18bc9ae837d25720bf43db8d1d0ae616841b9827706a20f840be86a314c2297c3e191d9131e263449a8b550c9e4ce654189ec9eeb0a447ba921f007a09bc13b8b9100164d3c314865b08121c040bd93631a3a1d9c95c8573267202dc07a85a10f6e10c471193670d8e1534836ca4d138a281c83689aaa6cf1a8c1a8936594be277452e87771e122eaa9b1c0070a564c4495c53618f4a0c8c4eb534fa69e4d7e3199346a69f00dc7ba800b000e4ae406b931100524cd42074f758522002c7ba934f0c52196c9a9935d007a034c09385771a3a122c10c840d0e021aec3af535d852a09cc9adc21302f54d4e1be935186fe00f29a7cf750522002c1a883e10d460d2c20891250ae6049c01e8b9106fa4d3c9a886cb26a64d662d09343a59229849a187c3131e24d432393579c06297a9a8c127007a0df49a99350a6ab4a2c3bc53538f6e0bf42bc5351a24a16841a886a326064b7c530534f8426168414a86a30d7e18bc0bd817d25d6292452d839d14c94d0e4df8a3f1482430499ecc8d19fd4c8e52690c114a93dd600580072646194c209834b00523dd42b9532385224cf422f845b07c21a8c9a186bb0d921b149918d1d268e00f40939347269b486c01e534ba5e61f0a9a4c9df13a2382c4cc534784ee09bc380532386a24ce42b985a1024e00f42bc80f126464d143e1898f16ee31944e3804b13bd4d164e58a6505a6272c529847714c94c8e093837905ce44cc99153438016104c1a5802926713cde964930322be3cda9a0d15f14854c0e9818a649e6f3cdc524533f92622b1c59789710f861de4532533d8016103401484b126734ce499dc127023e15da99cc00701ae15e2988c0f301ad0a4601c829100764c441c453378d8e4c6e7af89dca6234c44148803b0072001c2e78a890ae6400424184db09be035c01380f301ea03c410f931b266b116c29553339c0637ac4d98ef113ad4c6e00583e1081e18a432d852b235a4c6c3b6878d0fb94c6e35186d326361d9c0b987dd07020eac1d4932583d6206e0078a5d149a281c20f881aa6371dac0bd87cd03ba07641e18380a35b1dc48d686a0a6230a4401d803900160f8435193110c52196c98d84830922137c26e8f23081a116c22f86bb0d924c941c44bcd979a1dda998d32914314cbe05880b301ee01da996c6170cf54cae51989d913de) (ReplayFast.packedGroup 6 0xf2a1bd43725671dc49595435a8361b54367844d044650d498d94378c56374c7cc85d10f9e43ac6f98700a86b506c36a86cf08b650cc202852b280a1d2498d54338c56374c209834b00561c147ac9281247d50a69ab9428a86337ac4ed5361a6ae1ddc4b5893316aa297c3239360a85f1d540da86a0a85b1f94a108572a8574d5c1f0834b0ae6171ca14ca5d19be1ddc4b5893314be4b447028a549c131ff43038117029d2e8e5d18e08a84f0a241dd542586ce2772a11c19f19c54f9e9fe93e6a843137c68e541fa5e633aa999c5c9266550769f392b90a561744988541b94ba4c1615e89dd260a297aa0cc35d1399505e3819261043550564f18a6728270c8c17b54118c664a04380540f818e0344a06d4030059502e016940980de0032a03c57327f615e2a02c57514d20144a01c893001923f651c8a1b0b2223f2a00ca51181e282a9ffc8071f194ff695c852b27f7048498853f98ee632729fbc9df148a295c531870b1c022e8c70251d9a3b21de49f9896b126638229face2f0ef14fce1b389e09c130d9c7044a8f951e2b129f8c45b08b21802765c9e114a23b2c52c4e0993ae38244ed53ef8ae64f9c1a553ed93ae0d5c4f653eb9f0615ca9f4c9db06ae27c29d0c9e114c627244fb82c706a64e829f3c573074a00e468e53e58f963272342c22104f21a143b553e386a627b29f0ca4d0e6e29529efc5c509cd2ea65d4800ca7bb06a44e253db89ce00f29cfd2c9273d4f66343876aa7af0df455b53d584221c129e9c5ad14694f46525847713854f3e14a8198a79b1da431993a2a7972d5452f93c9981227ca9e3c959135d373e2e7874f1b9d4f1606a8deea5c34c9c9704cdf94ba4c9c66f506b93aa26cc4f189cf13b226640d485ad20d54f0e093803ca7830b1c23b4bf38fea2fca9dfc9cb1e3226c29dec96b16aa4ebc52f53bb8a06287247ec9df064623f29dcc617180d23f650d89c7135a019416888fc871300e41c453b7810626621d4c3a7075218229dac17b00194ece4e88d2d143d4ec63bb896b16aa4ebe65c89dca75b1fac5f9481d903a31aa66fccdf14314eae84e89aea7530c8c4e853a7a69629829d2c74f00794e8e02d800ca7432944531847713914e7e4c08935273b191c52153358c1a1a84964429197c64d5c148438980760e22930c03b0bb124de2818936870718241d3879885232d543d18a5e84470a441118383266a194c9a392610806487c9cad397262600329aec3050ed5498611193350ca64d1c1c18291272a049c989926126830ff40065261a72a049c1c18223266a194c9a3938f24c14cd69ae921f07064e5499a931304460a449a0939b87f600329a0cf8315d64d0299ad3950b424d7490f838305da088c148835107c200ec13b837306fa09bc9a39029266a4d043b480d509163e0c189845b08b2497c295806f005a176419f8fcb0ffa1b2c97c8a610f864e664e2908713e54e5e564800ca72b0a441118383270f2b24853535d8706088c148834b267645242b9933524c349849a0c703061215e299ac27714e600321c1c2230706194c9a38291266a049c70f803ca66b088c1c18653268e486c8a5cdd7007938ee9c78e3b0819429e04e800c87070e0c90f83890446487c1c18f81951200f21d2c5730aea3e0c988933487070a4411190a7243e0f8401d827704de09a49a383a514e63e04306862b0916003422d845f08b2497c295931100de15d401685a1229617641c186cb033209341d18fcb0fe64e1a1d1c7f907454cfe4ef8a6513ea3ddc91ccf3f131d26264c48a60870709a413983510d460e0c9ae86cf03d605f452e933f131e1f0c91c533f926a2ddc32587790592269291cca49057a4cfc325514ba4be09a413783510d460de43e987af270e05f40cc86cb2682291432589331fa5429e1a5933b074a00f42b98e1f09ca452c01592389c7700ac91f43a584ee38ec91c422385220e9411190a726d3100c9a2d2b925df035400650a785220e9432d8223268a4df485386b90d8a4e3c9b493850b424c9c97750a78522088c1a886a3214e4dbc9c2cac91e6e15ca9a2c03b04de09a468e91490af2003417e80cd08024e12989c03d09ba4522973d2e714cd429e1be8ab906fa4df45648f3726d133a685381c2844733a49898222a5d731945324d33a5be4d12111c223074a0d4435192eb0d721b1c3628d32a72729645288cff139133e667c87a69a67298452a8a4d138a3aec30b8737057234ca9c8d35f14c14bae111937d071200ec68e83510ae6168435192ea813f027c0f5512793b2449c4d95051875241429c7c4b107aa10329c6c9e114ce012c4e4538b8eee2f6e4ef8d2d14c9088e67483a50cb60a441f086a306f2088c9c5840908164ae45ed87710eda1f640df85731e6e032c01686d3051609341d0932497b74df46748379074a194c1488bdaa7170de4329835107c21a8c9c5876d0fb21f342b985751a3a12c41ea84d3016e103422d860114ba297c3bb896b166e22c451b90b3175627429c5d37d17b72adc5ed5389980e31aa674cce907054e1e0378349270b0934016538394ca295c5048a4f2182107c6468c5299d333a43ec83a50ca6173c68e82910ed615e402c8298a7034c5c6338998a6ff0bd418e89f2a6fb00e468e933aa6f70c6417a53798c2e49629afcd2d13b940467af89e299d315d42b9811f2022)) (q (ReplayFast.packedGroup 6 0x32de2e880392385027e12c865304461a8ca35840b013e171c2ba8cb71512498c6f9c03d019650fc0164cb78b8e15cc05b92390fe24d923eac32d139902866e7937e813f0964a3584090816196c3298223267e2a2499287670ee232dc36980a10faa00f43a8943f28b60a24380802d0a5637cc065809e8fab088c12c86530cb651ac204933f264a1d9c65b87710da60284544808f286e15d43ea9242a86f4c4406b852b01ea03c4a3d855c81432a244019263007a1d44a1f945b0e021f8c177852b117e15c404fc55d0142027c02d5325a8d64cfc54482590812196c329822307c21a8c3b59443100651843e7936d28221c04a1b86d3001a014c01e8df30a5609942ae82dd264951865449460a8871f84a2187dea67f0964a3584090816145411186a3257202dc988852b28ea1d9c3b886d30aba024452e877712d62d5452f82bd26ca0b7499f85730f9636ec01680d7044a0a2c01f83bb062e37343d388c1095a51e26ddc0f51b754cfe35183e10da6196c1118d1d00764cfc01680d70516001c0df9324a8f303b473d533f8cb6194c07a80f1267e07641dc5475a62202dc329876b285a33d402c85cf004e03d4078855d26da51d402a94790da651ee16e80ab03d20ee2a3cc6bd0d0a4104a3bc7cf077d51d63519365a6ca51ce6e789dca8e3173c82c546f85ce02aa1b2c2f505ee0d8c1b2820114f551b606b802901e2103422d84590c0551aea3585c704b215cc2ba938f2622116c22f84590d924fc430187f101e2053c8f982e7016151ae1f094698d464b82a1cc77712d62cdca1c8a5ea1db03ec87651e9a822519c8f4802ca8cf032c006546594c628744d7850300ca2f32a31c14701595186a1987e4a8871d4455c5439943242cc51b54338ea200f265bccb70ae5505e9c79405a8b200f299fcd1d0076009c065821f02f63cda934c3bb077e0b746b152399a3a50842e787e29b9f0d4c4f946f7a08e1dda342c03d1c46003212cc6f70d0a00e47ac8d1d09163e0c3db8b4508b611643d78dcf1002172412c85749b9f1bdc3428f5906963e0c22d852b00ba00e468e848b0f6e0c5c22f8b4517f203fc11186a30ba250dc2ba9405022e04740688f510e6a00340598159056a23044ef8a45149e27d430782a1113a225c4a18a8d0cf619e48fd8cdb835a26260438ff2918337943bc46858dee1a8c34288c11b9e336c3db87af074a437c18b85f30b421714295805d280e03ec2458f83005a117c1218247047a49a4367933f170626244ef8a651e0a4dc491c49899bde497c9458989284a298299fc7351f8207ac15a9443267d49a637b8cdb0d0a23041d287af0be614aca03848b0b8a515c01e4cdb8d0a23046e786f70d46104c208834b0052116c22f85730af2501c8f985a10f5e437c2fd80ad24d2299450d89f5135a140c66d5269a4d225a49aa5269965e2ebc9c08f05143e31bc4d848c18d0a1bdc35192690d9a116c22f88c10f6e101429587af074a0c5c98c805d262203ec400834720021f3c11e94111706505c4ef800d13ea4dc492f8353054222647e954179bde497c945877f12d6226494582a0809f013c00648c188260d2c01485730af2501c8f985a1282e02dc2e7803d0ea21c0c3db8b2103ee0c5c0a980ad2866277c51c8a1b13ea26b42818353118150ce3bb8969175e25ac45882f727014fe61a989e6a4d31a141118dd3286650e436a83a5089a50dc2ec46858dee4fbc34286cd08b64ff4209834b005215e406b93f924d2035a9f2cc69135949a69f287ae8d0b1bdc9f785a10d0a1edc95c8317016e29844ee92691c011a1637b93ef0446173c68e8579280e1a143db852b1642116c6a1840e8d0b4db43b88413082200f4014802b0d8644443aa8cf50526388c342545f8b2228caa2ec77712d22cbc97987bea8ab035c94084e50aed1bde37b94550b924fac2ba845b08b20962a2ac6f71b9e1a8ca2a945194ba1684a28545ba8b2122ca0887010416502aa2cc6ff04e21c12a2bc62b0e9a5044380820b281614aaa2ac573074a0d2a6e7c5c727d615cc2ba845b08b20d2c301811707491bde35186f70b42373c52e9451a8a21ddaa29cf7713b951464b48b2f14c2513e70089dca89738044ec544399d62982a1ac20b289a0032a0bc413069600a401585791eb2383c0038dff282d506e381803b043547a6a1f803c9b9f1a8ca0d943528721b3422d86f7089a11646e7822308be47a452e84050ba214ac02e9443005a512c5f1544d836205eaa25c223113200f43a88285041609e40eb824d062e512615e82a0a88701bc931c03d0ea2490ea08800ca3d317441f08413069600a40158579016e383c01e80070ea248fc381860d0eca07dc177926304ca200c52e877712d62cdc92181eb05ba47a49d8ca1d16ce26ba8f4c77712d622c449993b125a2191c4ee87a105ed1bdea0d943528721bdc36691e9080a116ca215447831e05eaa22c0370ebe503aa21c573092214ac1d29405288300dc3af543f8ea2082c380543d8c1e2932a1dc28b02ee063c0b9824d076207aa89bd18b14991bdea0d85750ae650d4a1c86cd08b647a4202845f044614ac1d2940514d2014408b811d0e6a1bec37b800d031e44dc3b387c902f6067c0ee81d901660f0452e928b148624f649e8a4ca26f047408b87e11ea244dc40154398d86374c3158f8327d61bfc2bc874d0242) (ReplayFast.packedGroup 6 0x27e12c8e3b013e297216bc6a32219027e04f82d70d464b7216bc2d704b238ee35e809f27210b5e12c809f05ae3b2c32986a31c76102c52e8a6113ba1ebc3db8b45100242a415e87730ef21dac4b4937f165e15d499fc5a11e093b2e3649390991b4e4c6468ecaa603020c75552e7939e0d5c4f252e3a5c64c043bb8a571412286c39b861722994b8e4b58969166e2cbc3df92e30e6e294450a90b314654b8e52c8a352166285a6f4c7c327d21cdc8c042d785ae027c6f48258a5bb44345305127950a50643e04de9a24e1a8c9c886bd1bd1449e52e86bb0d9229849f086a30eee25c44b48943165e2a1489352bd93c227542c889d0a3a7330496e518193b20d5c4f74de994c237a4886d3e10eee25a459788fca15f4b8c5324de993be0d9c9c14cc18a06287a3fec96927c22cbc6288a3685af027c12c865b0ca61a8c8e982d70d761af46e99417081613ec3fe8cc1221a1dac85786870bb250446f48574a21b1af46e986bb0ece430c380803d04da10c495350c38e9a00f2857c6a31ba613ec3fe876b0d0e50446f48575007a515ca1b945b0bea03f40164de9a8ce00b4a1b803c99830964329809f05ae1af46e986bb282e102c98d85150d46157c2ee85c90aea503c06887350d0e00343b5938b271a2f6c4b58969057a2d5444c8b2f11fa278c99f8d9f19711ff69c5938d17b625a45978cc10ffa16849734cc19c8a3d7c4ea89e3139a4b9c196835d221923f654289dc85af027c8e982590cb6194c11186a305ae1b4c71d840b11fa37a466087fb1f521dcc3b590af28a215d2857c0f119e93ea686181e7077d33061c688fd1bd233042ba87730ed642bc3b9876b0b420e3414c9411007a1cd41359437005a052ca3583b900ba0ad48c089df1412293c5328fa91509460667588c1257a299a660c5dd071a14542af93110a561dcc2a3876b003a016467a829901b605cca08803d0e6a09ac0f582b52302277c53289ad06ce2a140418cc0a3031ddc4b5897112d22d544a18b2f175e4cfc5429180a67f299c95e94549bd30e3401b90a9288a1d7c3fd87730aea1c043b5811b02ee086c14583be9a6701c429548fd9bd223f452e92f31a6523f671984fb0ffa1dcc3b588fd215f014c01e852b0bea51aa47ec299007a05dc0b9941104d6093447e802d1c1301c483247fd8ffa38242a386009bd300e4a2285750b422974699c2bd267d0b5e12c865305ae0e3624890ae85af088c12c8653013e474c36482d7071a1fec2038d330bb237a2a1bc20b264b0a1c1264de984b21b2422f845b013e194c111857500aa4c443b9876b19ea36eca3182ea9a6700e401b94450ebe37a41df811b0ae90e3616b825908121b2422c845b013e0f84351838d1c664c942d0803d27664e2c5ed824f12d22cbc5d7944f0a060af492c8d33179a3be429c8f3b021e50da992c2590812027c329857528da1dcc02c876a85af096420486c9013e0f84351932505ad51ee9408cb6a64b027c12c86c90ffa1a8c9f885a1264a4e2a856c491215951e62d689d4a8eb0d5c4ee546ba8b215c407e802d04160a141264e098ffa15d430380f11c11474e04f82590ca61a8c8e986bb0d7a4c6c6e994170a2a4e2c9c68bdb12d60af45aa946a869b090c1a6546b862e1e9c2ee855f28aa518607688c0a82f4e3c7ac9416a3a7027c12c86530d46474c71d840b28a25182a32c2bd118151862b98575092251149bf92d2a8ab1e943d384ad0b3a512e11a8b0aa877367c2ce4e3ba71e103471d86ff0e0a5164014800728aa00e43af51d38692027c12c83e10d46116c22c84090d92474c1c6938b17b64ecc4b482bd165e2ebc3b9850324b22f349b28e3326fe15d42d08d331df23cec29c810f007a093ca1b944b0ce21efaa1bca530c363fca9bfc0f519e94d96329876aa67f1dfc992c969165e4b9e7038a60a4ff37fc2b951d3862e1a8c20486c927663d7c5ed938d1366275416991d2a15338cc2e494450ae938ce24885c50ae532de3808fc127690e362e490a885af29743bb896b166e4b9c3bb896b166e20644b48b2f071a4d2c16b835713652e365c690b2871b1dfc4b58969166e2cbc9a5881906ae27844ea838d13a120664f389f7216627aa04fc2590ca6027c9d687af0f6e206465b926301ea33d43b587cb0ae6347425e877121ea00fc05b831724fe2974537896b116238cc4ee83658a1a0d9293fca4d14ba295430b904714dd498e2ba85790b9e347240cc259013e1edc18b87af275a194c93187cf0e0207dc4ee8a5d1b9e0af440c927ea4c7096404f93ad0d4615d405b8a5d151f0af43bf896b116227746e78953a6f627ca47ec01d05d207aa40dcc67134d08164d58ebb185107665088b671345047617b82f504b6081204fc223013e174412c8cb7256600dc32d8653209615d425880c7022e0344a07802d001a1bec08e87670f9205ec97481dd03b20f041a4824c823b027c2e8857501a20034063904b096200b41118259196e503c37d8735023a045c05b92b30072196c32983e10d461dac3f088fd08121b4c27d881b0fe2180c1a48547049a09ec4a989e114c627dc4d7935525160d4c5474953a4c6277c4fa89ad06460d4c9b889531589498e3bb896b12e225a44588943175e02848c0c9cf13b246044cc481b9006206ca1d48fd87c21a8c9c7807708b6117c22c86c9015a180ca32932111f9))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c06a9089262532de0f0809f04462b242b98575118e124410892cb0422034c5648adf048e37b465b52cba44a0c326e9c1b104f1260e5248a5b0eb2299a4beca51261228fa0f0c1e125961b344c1809f1ba6088c351897d1dd615e47ac80cd27ca1edc04f822303c24b2c6e9898312fa3bac2bc80cd0d9a1a8c7ac93e5067e00b4202833d06060c5c22f845b0eae1b3c1f092db000e01dc2d086a30b8a00f40d8805504f2079c997814f263d4f962d0829507c2297c7069339062e0c341068213005a00f4202939f8b8a50a2706c98112f624d45978e0d208b4f843df497d852a1a8ca4b820d061a0c5c19f833914ba4dc44be4983813e498c06680d31ba60a5400392cb03c2088c1f086a30d9e1b3422d845f130616842e785c7007a084c1868317273e0cfc822802d02a6101403b931f80aa4dc4056931f27ca286a98fd31f0ef14e7e14a926301a6260c2e7803d04260c3418b81b1019a0f84a158405005a063c14281eb056a25f4974ca5714c61d64522497da6ae297c4be877893070a541f09497041a0c3418b833f13054b8e9cf9338a3a716842e292e323a54b2e04f8dd303c24ba432992caa92f15cc2ba84b1019a00b298ec2950d460834811830d033e0ce452e8ce3057a1de44b8896916ee250c597931d27c21f04a44932d29170d744f8531d94a6296c533948b26594ba604f86531ba60a5432d81e104460f84351926301a6033497485730b9e171c9ad803d1b0206c4369845b08be10242038d8714ba00b43bb833912d6054c1738b37016a4c72974d263019a194c14a81590cb618dc35184b11a3a00b401d84bd044a083481192e9061a067c0e083170672297415e877912e225a44a18a8d05622c2c156818d021e21c441a835904c627bc99689f09ba74d1404f468b9dd61a3a0f0c09f044607846e990290d160a5410c9495807a516e0698314a85b0cfc3db468b8d16027ca1686c31f061a3aa16c1e10d16027c31582230daa116c9cb93d90ece1a1c347870109620d2c2b88211005a14ac07d830ea7b30034990c2970ed51a2e0f0862b013e088c34582951c6a1a1c48d53078b9200f2345c1e1013e40a46e982230d161a3c2588571259e1d9c1878315047a00b407d803d024a4e8a967caa512351a3e8a4800c8d174e5c04f43ad86662a720f0c68f013e088c1f086a3075a4ae406980d50d16003499086c327d616840f092db0bb24d5c97f8a5f097a4c1c1b7836d14aa290c50392cf146e20d43088647031624d47c64c8389c2139435041e1836618bc14a85c5007a320c10981e127b14c8614a92b9019a1b54202802d041a0c3419f92e48d171dc4a1685cf26da00f43aa8684875b1a3c04f83e10d46104c208834b075a00ac36191491eb215cc0ce868b001a4c849dac29519054c862e292db2851320e317935b036e00f2345c7710b9e1a2c3b494948d170034317935b0d161a12347c09f0ca6196c64192b908160354066802d244a1dac347800d204708340bd4c838d761af404f86530cb60f84206938f005245242bc8f590ae601dca4a92250ed61a3c64187b706064ed2641d225011e1a8ca2d85c514c22974990902305ce0e2c52f8a19190628daa4ad2252365524e3df898f11f24c72a48ca49045e272aa47c32d13e5075e0eb8278a91b40a401e548b94c21ef411889f2a9130d744f75487805a0ce4932548584320c52a41d2f1001952065dc89f093074b249ab8a430c8e2b1c4c1947fa672297aa3ec591142d51c65aa9338a7b34f6413c47598eb229dc61b536fa4964dbaa36c0d30b9215daa2fd1492889516e3b5868f001a4d6e9ad803ca8a3034c01e538393ea0d749c15445a24a00324d9c6ff28b21d7a48bc9d7136608bc4ec409f922e027ca2f94450d824c6a2ebc03b0bad5116a2f809f288a514448b945b1f06103c014802b28d61e1ca0dc5730af23d646ff8e0f0bb2001ca0d8c9ca8d7501c295545f813e51142a2852b28a2516c7c194069d9b2b1476688a4a8b7245c04f86cb2721511604f945108221b2ca225457931e51565268c8b14aa3aec6295451813e1b1ca22c91727214b06a0392b91a3a32be01c9310926f51641c68cae922f027c111876d126e245c35c86bf1f06103c208802919ea501c3b5852b0d06511249bcc2f013d245e111809f0eda1a8c49b92c128a2116c36589171a061fbc8d382b50fc216845268a43138a26ac30781890352365c76691aaa8a31db47c1840f27d600a42bc85d10b9e501c707803d0a5632743a894458f1a1f7a48bc09f2582245aa1bca3f138225dc4f749178d960f844ee8a4d148627144f98189122e25da960c09f126e4b043b687ef04461f842d091a70d8a1b1c83652c1813e1db449b86c704461b14960878d0a9a1f84a0bc5a120d94e2e1a989eea58314ac4ee8a5f00ba0c8c52689c513e60b2c1508897151a34f249bc223013e40cc3b683e10d46505c2098411005200ac36589370fde1f843ef92c10ba241041dd83bf05c2054249bd38b1432454c5238a511392183c0c48936a2a7454c12c5417813e1db4329865b0d8a3c8c9c7802927d333d43b55207a40e28529c5d03325bb286496bd2d714bd481ea2f8a5099eb15e47ac8cf4a0671db43f69032a21b1744a3850a9a40e2d9269ec1a91a7905060a082ea9c7725ac5aa8e3a9d970c8c3ea4e3b94be09664ee8b6513e5) (q (ReplayFast.packedGroup 6 0x476610486d10ede1dac18093cf049a3a2e13582671e01359e2d083e10d461fe493d8e8b0d820b7c1448d6713053a2e74591d8a63f381477889c2a5c30c3413283baa3b30f5c93d93570ff2168400586a3033247643b786bf0ed60c0497087930bea0ef2970c4150ff20f8495d8799029a0ad452190d50c224c9c76950d5940a270c50b90d51351476693d83e10d461b444c183f9062e476293dc65b0802499693c91d9a4ca00b2745c7f9001215141ff852b1d16082401651d39b76383a68fcd1f0af1464e87691929d1749e48c9876706191a1e3df87372901079604f83d50ae6027c1ea800903ca1a1c2bc8f59269d37a652e8bdf20891a1e0f2809f07ae0f5411186a31eb2194c34385cf0b8e00f474588031f5237a436683fb285537a61f08de89f531dc493d4e8b87aa3d642e7803d0b8e002c00485791c1e009c11080f121ea1a8c3dc8e8b28560fec36a4de988064b823dcc7b9051251da69fd3e313ad1a1e04f83d50af207941eb8653280e3d6411186871bd20f842d08a5f26ae1a8c5308a5d0eee25ac4b4893316aa2cbc3d287c31a7e38149f64de98012383c07890f50b420f843518fa90daa116c22f8de914c13ea635191d30ff63ea28e9c5a10b8a00f414483b9056a29848ec93f68d0f002c00483d50af2383c013822101e23d6487a83e107fa100c34386bd272137a652e944f00aa263ca318b7727e91a1e2d086a30eae1b4c8e9803d0f7229843438a5c8f730a241dc81dd04f11a1e5ef8de90f7d0eb68a68a1a83cb027c1ea8579019a07940048aa900ee4e7c1eb8f590b420f4c005822307c21a8c34385cf0b8e00f43dc87710eaa4444a1786a11ffa1b540cc826d04ce116c22f83f9263e0eb401647b98d9a1b3c1fc802d067e0a143dc87cf03ad1a1e0f292db03ca088c04f83d707aa4dbc2bc80cd273e0fe43db833d06060c0418b83e11552002403b8f590b8a00f435185a10d9a1b540da87af0ed617cc2fd868704f207a498f49b9831226e2554c7b707fe2aa28ebd1d7270629928ebc2bd0ef225a45d7897d27ca28345298cc123ad25f64be8a04a7cb1de44b48b2f19d61f0c39b9488a6df027c1ea8579019a4dbc0f2539f88024dbe55487b683cb027c1ea83d70ca63d641e986a303ca173c2e3803d1d1650ac1fd86cd25ff1b5497dc771285d4a7604182b0a3db0c043b54e8b87c2100ca3443ad862e09320f2c09f07aa0f5c32985791eb2168435191ed03ca298474592e283cb1a8c1f080cd253a4bec9cf803d07ae088c0f28301060649e41fc86d50ed606d4144868704f1079635183e1019a4a7497d939f007a093c50c822303ca00b424c92ff14ba297c9ab877712d625a459b8b55165e1e94281903716d6352c1d641e583ca0824992d265279e0c3297dc0cd253a0ffc2d08a5f26ae4bec18b927925fb1e946baca611aea25ea97dc0cd07fe00b494e83fb0daa088c35181e526dd35d659792e283cb0a2c97d85c5007a49940f28d7507754bee3fd9268a53b0f84351865b080610040168a6114ba16846328969165e4b8c94e92f986724992971d24b0f854a7601e85c5287149961049324a3db027c1ea83d70ca638362d086a319ef29745ee898f208a298265bc35d13e931c65dc89ec9863279c552cc6f133525f650b8a4b0d17140c60741d78412075c12646539eb20e34a02441385c2078650c92dd18e226aa0b7c2891ba5027e0f0809f05da0f843518aa519ee0c5c0b785730aea4e14a4b8adf1a3a0c0c978833f048e00ec20993eb26ae1b2c97192f88827194c97e416f99ee2a940f0809f0b423bac8a485791eb20334180816f0f5e1f9c3c0878d0f1e4d9400692f1067e00b43cf82ed07c21a8c0478413082201dc22f86cb01622934a4893e12925104e2028cb682df027c67b8aa51dd615e41818301019a3d640f082230d164bc4706876d0b9e00f49b28c3102de05d49649357062e0bb41f086a323da104c208802b0d960d3c3f7897d106d47b69649357062e0f8435191ed0d961014016824304f225f697c87352672260449a8c8b0c8e25f462789bea3db103c368802b069e469c14482df2539383604f81e119ee2a94775857906020c5c34592f1060616841f086a31c1a260e4c193e10f7e26345aa947e9c1b168435186530cb61ae4a11817a99ef2a940f0809f04461edc67b9385292e0a549324cf79dd645247ac8cf70b9e003414a91ed007933de7758579019a3d642d083e10d461a2c14a8d81061a08341098179005a00f427084e50b8a3c0467b935725f6101452f8e0d1f934b743d14cf78d461b1465bca6127c2515c3df4aa5813e32dc5528ac90ae615d44638adf01a6091c248800d0c6651ea552ccb7013e088ca4d8aa506820cfc01684b10d1d2a9665b8223013e526c3478fc90446027ca4d84b10ae233dc1a58f8324f2116c2958aa501f63f5c3b54fc98446027ca4d81e10ca61b149f2938f154a12c42b8891b24f21e1c7e48fd6996f027c1118d6b272e088c04f8d6b28521a3a0f0c1e1013e088c65b949b293a526467b868ea93b088c04f81e1196e526c34781e10446027c65b9429293744942b8930899ef1da42b88cf69ad70a546b55499a7ca12c4965d3e50ae24c2455283150422085c01680fb001a4b2c9895485936650a62b88aa5061d4f962bc83030e094c2614a9484a597049402d4ded8ba2) (ReplayFast.packedGroup 6 0x45dc969ca5f23af2a0c4f95177930225ec5bb8b2f25d64f843e08c65196f32dc5324fb39f66282a8aec49722913ece4fd859113fd3e6e9898ac89bd34c7c54343ad883e282a111c09f04460eb43128665283a37a47a48341005a122ca2f4de9848e3d221d6ca6114ba088c96d8de9075a088c04f87af0fee1b2430693e10d46500456485a12536475a6f4c3ad04461a8c96d87af0fee45746f443ada7c2088c04f86a30cca45dc5278a570c2e3e6c3648191032a28243d792db0f6e0d040168fb3001a2b2494d85a107593e6e8bb8a57149e088c35192db138e1ebc3fb8f9b13e945de111809f0cca45dc0c881950f5e4b6c3db8341005a3ecc006829725a53ece9ba84870bee3eca8bbc223013e19949f087570d461b4c4b193d1032605a43d792db0f6e1fdc1a08e45052600b43bc84f912d212ec597848322ee3ce29e8c665032e091c3db53c386ea4b2e1b9803ca2bb168472293e529164f427cdcf9b215b06a467f88a9204d2da65978b6925ea43049e94f39852a0c5413c9450972b0a5c8ae4223844618945ca90ad1e724d1c9e14f39a15a26cc249857109164c249659484972b027c1118f390c4a2b245ca8193118d2e5604f8b94a83b124c1ef86ff09c626ca895d125043205ec248870104ea1d7a5cacb95092244ac0064b95974626ca111c22314c10ece3bb8969165e2e52111c6a30766088c6f4cac928010ece3518de907654dd62ba8573019a121c01643b3876650749ba8191159222162ba80cd005a2214006541d8766027c0ca8664a14711cc2b9441d940e293452a800d0c2e311c62983c52146107456943b38d460ecca008ac91bd316846f454018c524fd6313800c87671a8c1d9936b8b422b721d9c6a326b2027c1d980d30cca258c930829506294d669f0935914b90ece9ba86a3013e1b4c9fa8197052a001c4b1830d062a03d4934802d21f6297418b819702d2258c369875726d600f413c83b507664d94a0050fb8a5e43ec293540194be1a8c3bb896b16aa4b743d3536b813e4daa9fac96327c21d5c1208247032629749ac830d052e4e0e0dd8279007a29fe53f800ca6eb027c332536f86723604811536b89ea120c25d53658c0e1184302535986a22f7c3e0526192c649840cb5343a77650027c3c3331f0d223e19987a6850720d44478282a63f12340065315891a00f296cc32f0e263732966cb6b153949ee1188a58a4d3091c1a75261848e0c428ecc61114853dd601e80d30af53bee19689f49a3f1e1c3c0860499ef0d9c7ec4ce3803e51ba646d2f320d92e8e249800c972b4bcc8224b0d8c1e2e1256ec9c5149a06a46714983938a297c52189dd135606241688b9c927349e4188465b9946107c586445f877e1e3c1dc43f9847a09e2111c5a119ed07962e785d11f5200f20ecc33f15b9027e04f800907aa0f5c0f2822303b215ca111c7b70f5e15e47ac936b060243d20ecc09f07aa0f5c32981e50012088c1f086a307f2196c81992630b9e1744a038e0f21ea00f401380f113062e5422d845f07f61b2c35f8ba300aa02b496493571486191c49c8b4103b24ec25d1c76d0fde0efc82087de972b498c70780290ba2173c3b686a3082a50742a6878d0f2600743ef8fa923a63f0413586d114be4b340f5498380121db4005829926c9206696e82588cb70fe42d0809f07aa0f5c32981e504460f84351865b10324cdc5ca86cb0d7e29849a1898319192e561f086a327221b045308a5f1df6260e5d190449033196c40c83d500120f845ca8f751a3e1b2c35f86a30af2260c9ac4d1f806e347a6b3d2c927e92e5640c83d5001600241fe8401007613ec36386a30d722e542d087570af2383c01382210526508c13c4b958af2260e3fc8e0f23a603c43c9860a903316841f086a326661ee498a865b88060fec32d47b989ca1d7232dc3e10d464dd49c843f99ace027c1ea8579019a3d642d083d70ca6079411183e10d460fe47fe89830b9e00f43dc865b26ae4dba0eccb95130224d447c931f1032076496c8a128cb71db432d83fd0d8e10049b2801f005a0c04185824d04d620dc3c6878f226607823dcc76d07ae0f4c1f086a308060fec1ff93570ed600b4180830b23b20a14360824d259205f452f8a430c8e24ec45091cb13e50fe66b3809f07aa15e40668f590b420f5c32981e504460f8435189830b9e1fbc41b803d1f521cd4135927b25921ee41fc86cb143249a418b8a5f0a062934676841f14021d6450243f9a4f6002c0cc86d107f249923dcc7ef106e09c41fd83ff234e1b4493c8d630f71260e6b3809f07aa3d641eb865303ca260c9309382a72751f451a53838b420f84351803d09ca4c5698a86cb0d8e4dd29bbd38313014c561eb83d30016419c53083e10d4641144c7898d126a322c5aa939326ee4d5c9649314a6ef1a8c1fe94549307027c1ea8579019a3d642d083d70ca607941e9800b04460f84351840307f6260c01e84e526ed501650c93f798d226aa9b7ca55264e4b0c5214d67813e0f547ac85c5007a0f5c329822303ca40cc2bc80cd0b420f843518d6726de1b2c36386c126ae4b245309045131e4fd649a8c8b0c8e4c2a9b7d0330b424dba9f1d2e314c14e7e9ab898f270724d498f8a42a6b3492c9ac536f94c24d3e971939914bd260e1eb83d307c21a8c20183fb07fe00b48ec86c1050a1d5c0eb83171305))) (q (q (ReplayFast.packedGroup 6 0x22ec400838b066d167e11186cd11de021423087091516036c2ee860f0f3e1a8c2af89ab05aa1de44b58933166e325457f925327a2062c50c83f3152600942cf8f1688c3021411186cd0d46027c23092c9149a2f2c61ad3e113560b54a0f4bcba7a213d69f08a191356295416a8c1912e233ac4a18c4688c3027c47782230d9a1184014802b091651bca0e84f513661d9496d941a88c31a8c11186cd11de027c98c84610eee25ac4b488b1165e52c43db4321935628dc50c89dd18320b54032896b0c8a14644608b370a0e14240c1818b06422034549882d0b1e148a230c8010f5d02160428a5c876709b46b24085949a088c36786cd11de2f2c61a86a307660b74042833d168a39cc245809f097611843d79407076e371a042cc350d46517461a8a370c1e1a8c3a087431e22152c3bb8a19264e25ac4b48933166e2ebc6728e5b0f6e1c245458c5f24a6036c0c58a931016021453c4f118e861d0461a8a370c1e0b7400c84390d461edc3848a8b01b6051c05a805d00e228643bb8c5f12d625a44b9818b12662cdc59789271e22494c2d983f327a530d616e80190fee05342a893650b9244ca5e5ca5d186a1a8c52689f314aa0b3c5e54c35986a297299fc247048607aa61ad4af11de088c36686a3149a27cc30782cf0ef225ac4b4893311622cbc64a933f10021ebc5458aad01f614bc61a54b389162aaa99fc55129621eb45458aad0292277499f8604a96327cc18b946f155627741ab94b0a95f23bca5788010f6530d64f98c3506322772a57c8ef0f3e1a8c52689f30c1e0b3c3bc896b12d224cc59b88b1165e3c4c3db87090c92494c0c594af13ba0d5c18c94b19e0a0bd42d08ef4a95f052406d85dd0abe033407e805d00e228641f9891918c53c4e54587b6986b29344f98a1913ba183c167877706ae25ac4b489750a32243c597881f030630d4789947699e70d5c18c8cf2a95b519c2ba54ab8906121c21b546f89f2507216cca4d13e626ac52a82d9179523be4778a6092cb259446348ef8446290c477822314ba1b3421c86a314be293451b92f30c1e1ddc4b5897112d225cc5bb8b5520be250c59789271a0251bca15919527a523be1118a4311de293248cc0250b3f24642cf48ef8446297436686a329561ddc30788eea9572974351877712d6183ca54d327121d529e15e82aea94b08640bd54a389f21802a50c04500d1325e64b868aa93f0cb442048ef92d624cc64a93d08bdf307c405883511de04c42f75023852a408aa4ec2950625526e3078189057233fc28c893ea93309bc18754938aea4fac7bf5491915a0acaa42c20906194a0e2fa814d2505463e8c7896aa8ff49e41b983be8a3324cc44c8519121d2f265c08065179225aaa1ccc79264120964129438a8fb140c42f547b816e4deaa3bc319059e0e62a37c71718be08cc3d2546995aa19f2a31c41f1c61517e93c825e94ef1a7c53b8fc4a8af0c8c4ed54559f8a307a947c00b0c624a3aa1cc013088d17ae2f2880b098223bc2f54e358c660a5471a542fa24a35ac2459278825f009440588f3025d50ae3a084250cf104be53c84f1025d17ae53c84f1026217aa8c1c8a51a793b962f485e5020e20d447684f107e6129c3234b87974e3a443e145ed906a3b942f6425f861e0c34066918284ab2e1c3e0825504be07222f7c4f10bdd25be318896e834f069c3a1918aa85312b43235423805a052c9b25183842200b2198c975103e25ac5aa833123061e9a82fcb5512661c5482f92529b931d0c6e4541d891612ea9f2c4ab0f4545d619a9174a2b316548ac53d3804a202c4798a7909e2041c2f653d18a86149a64ac6a307c2325404f50378b3640dc3d34bcb8ef225a45978bcaa707045c7ddc0f1029d311e62984cd188e1de44b5896912662264597869f18664304089825f1f7629e403390db186a243a91fc52f2147152c7a8441d8312456a16bc94921462bb2111ca6114ba383420e82d70e3a1894332817d04461a8c9c18191032a48fc245931913e60b3c3bc896b1132308c4ee538384464d7a74fc94914aa3a7c37242d794ba088c16b4bdf8b9215d2111c41d04462d7c066871d0d4629745ef936b208926464a58990a6d716842ba441d94c2107452e53598c3219e298fc2c713892b4644c8b551bd62c1c3848ad0883b4c7c351841d0c4a1ddc1b38a5f12d62d545bb83231bd636c63848cf2883b10744ee4cd1883e33446d8531f883a0b5a98ecf7f0ae94c4e4b58b551bd6297a222c81511e61112679c8b3131e0bcc3e081f719e53fe619182f289e7186c7fc41cd834e0732222c443088a128c27952eb893200b2706c657013d1076111841d1ff61c8438f8e0ca5972e54912517786ba27da706ca5d019a1a8c7069279118e15e437a84911272407c9654e0d8e120af43bc896b16aa38345338a8313f1383615e877912d22cbc97187fb8b42231a20ec2230cae10748bb86a30ca21b243fd4b33867208fc18647fb8eae29849ac87fb0e6212cc9b585728ff700ac19c8245047e2e541868939052a034c9c1441d9c1a088c20e8731096615ca20eca5d22ee0ce4111823f172a091401386d30cae1074297852700e60b742a380a50ff60f0a20ec223047e45dc32c865114c2286419c8b950d464f843bb8b3306a24c749f0896b12e22ccc4a1836f08394b4e4c68b5525a545de11187090d46) (ReplayFast.packedGroup 6 0x1ddc4b48a4d264e0d8c52a4c9393ce324c4cd54f189be125aa77c9dd149a53b64f98d3d138953ae5af87b70cca2a3e123834692a700a424b4141810a05042ba80b712a64eb43518a8ea8530b0c4f8541f93aa2734a0f8998a7df1ddc4b592c92951254e4a992c90d9a050404286a327de24042ba87eb016e3f2415e942913ba0c6492c89e6a8530af44ee877912d622c4a1454e99aa21edaa69d32712b5254e0a089530d9e1c743128e0d0cca258c382848b1ddb3d242ba824701ea00b24a9c141010a254c7068eed275a3d24a5fc34701ea15d2a26c7e91201254e0a080851892254c36681410d4615d42b980b70dda027c3db8317057a1de44b588b11f924e84a14d44d05e92c2654b800c84a30e641cd825102022c224a9c141010a254c624c7eb1cf12f76254942892a70504624896b11622f7415e93a1289a15d405b8952a89b4e849fc83531a7e4d344f753a193ae27644e8934d8c1e496277ac70905b12f762ba83a5013a15cc063848b1516503a0eec8b11de9050652f81dd1c1a05045ee94470d464e849a65447807200dc3ad53a183ba183470686a31cca1ddc889d4a912d52f7652f81dd1c1a1a8ca2380850fca0d4435189dd17ba22cc77acef51755428e3f89112828302148518751028207743128dd71c1a00f4a6b91370cca08ec0c98a9729c9428e042814103ba428c3698dd7297e534ca2693a10e3e1c843f89422a97f383401b94bf0e4244daa69c0850282077485186d31bae1a8ca2687091ff615d407882bd26ca1de43f88e72a89b189437f848b092648fe8f485749bab1d3c6ea50a3a146297a89bcf350ae5428e042814103ba3834776809d1c6615cc2ba848b1e6a00b4065913728661a8c85187e4a26f18943b3803d001a0644940944ca1471ddc4b58b5529821f5e38484779bd627721b1c61712b505063518477226e05043eb875b006e0d8a3ebc6a3214611de3bb896b16aa534c52f436383ba38347324141a26e1cd40a08a5103ba53a436489c90d461ddc4b88943034625a454680850e9e1d4401e80ff13c20b1c0d48477056219fc1b18988828348fc0ee94e90d9244dc04287510e9e189470686a329d61f243eb877712d600f4a6b8665210a2d5415e94ed028153ae0ee9137010a1d443a786251c1a00f4a6b866521de2a5ca7554ed95a24af2a75d4eb0ed548fe0ee8e0d247e53a20a0c25902821e9aa75c16d29c953a60ee91371c1a02143a787510da610d44b78625007a535c332819129cb0034a71c0d10ae9535e7fd86ed018e15da776c1951dd944de89b8a5e9693186430d88091fe62d2429c5137a26e1a8c3bb896b16aa534e96e93aea97f1894a5f523f9e5a48fc2ba5137810a077470686a3226e1f94a23c765269b1ddc4b582bd15a2277289bc1dd1c1a530a851c1dd1c1a534a0eed4d729c6077485186a30eee02149a6876529c607743a8803d0ece25c44a187350d9e1a8c521809d0aea15cc06880c709161bec006802d288e067c89b41dd810a0774a7287e2a9cf3254a6154e5a4360e92a71c039074953862488bfaa69b02140ee87e10fba09dc9a694df89be15caa6ed13329b7046409180b2a9b30224a5341dd83ba535e351877712d62934a54933f8c1e290a851c75b006e0e920eec1dd0e56027c366904b8aea3f2629790a30a4d077636681dd0a8615d41d281170c0611649e841dd810a1b3c3668fc91006535c0ee8a4c88cb0a2c1dc41dd8d46077439a8751007a02742ba904b01a2031c24586ed0df60034016809f031e0a2c12683b108ca067c3bb89711286462e8c58a4288cb4cfc232852683bb1f943b28767074a02742ba8f59022e0344063848b001a00b4a07820f288e0a2c12581dd0771535e90a8802a9970dec01e4fc9810a3f243f894cb26ae1a8c52f8e730eed53565aa89dd22ce27ca7e4d4d529964d5c96486a30eee25ac4b48b551f925176a2e8a1ca9ab532c395809f29a700e473254d18fca533e01d8039070153366098a1ca9972a2404254c98c2e531e69e88a924655316293852f00e215720a0c317007a0efc0a083ba923f044448f54c38aea14bc08f9310a98318949a394bf8e0243bc332496589222592a5ec50f0b5e2b4a7a1c31d16aa22c48b382f30e123d0aa5dc571097552bea578a00a9732b4c33e54b78012125a9c9d39314b152d64f68a31283e2692a58c9f71476507c4d754af947e1a2c509546f8a1e2022a2ec50312b5507e09a90d8a83b27dc4f0941b86320b3c42053d38b8e052c3034f1186fa38d40064e7392d62d546f5896b16aa2a0c4e643a5874a39962ba93110a5d194e31884930ca5359638087690629311e1bd85d10fc530d62e8921a810b02145304bcb80e2469257fc0611525167e5888ee88447501c29740858446290c0428a5c85b3183c16c4321955a1eca16ccaff1526191a042ca4d010a0c8416c859e91df14ac23085268b3f1a8c61a42d98d46088c36688ef010a0c8416c44f585860d6c66742d98c1e0b6427a87f70a8614ac9e88b11258111867a892b88643167c477808508c21c24545860f0d4626ac60c896b12e225a462f893312862cbc5d78183192a494c190852f1ea203ec9798575200215e4621942b0bb21bd480f89dd121e4d2c2878e6486431c244d58c5f031630644b5889905aa2a2c06d879f14320c841f98a9305da2ab44188fb50f66)) (q (ReplayFast.packedGroup 6 0x278c1ae90c09d5b27cc00790f30646189450a8a5329ce460469682b7134e3ab4118855305c601ec44d91c9054205f402e8661015e05247fd50f39432140c530835721830adc11888a710be3d1c88241dda7f207744ec9317139a278c4ed835d056e43ca0eed3f9149a29849258a55218207744c653f990324fe45824fbb8c0e3eec2bb53f9801e1fb43b687950a9e40cc3ee82772a1a0e0431294d70cbe19849c793f8aa3f0b8c3ce54e786ae539a879d0f30461206640c8a5eaa3723e44538c6b07c6333a40cca4d13ba2864582800f1032189451b859104b2260447c90b307c2198c0be89f304b2260444d83232391206640c85031302217ca8bc61714a954569c79507a8b24fe68778704a67b0c8c4f5933d147922a64d1899b136216444544f639422279c50f899f1d6b0d5c7b18eb5172d38860be8e20a437486c3f251fb85c639221e6d3f913ce267c16083cca307486c1c043cd9422279c4cf83cd22df2de461e4b05960a297a756c2b723f52c1652189dd160a29326d8c7f90aa63ab25d6c32305763f92582c60f160a2eb43fc800f1b6245bc3ce82e12a0d45be30785532a0d36c63078b05175a1fe4007854f0f3a0ad416f93270ec6228457889c4975b290c4ee8a4d0c1e45bc50c8b05001e54543f69517264e460c53089f31b9e281c2a982e3063a0fc4353879b175a1d946d85515a2de2c1400795170aa654528b7ca4d22de2c14007951b230611c62b98575069601542a780191afe17fc238551ba2de2c142a7800f2a2b1e74a7ec2e3169d539e18e9266987b0b0461e516f960a153c50c94e71432003c8b7876d0f29539e3f6916ea9bb0d2c23383d909b610da8b7ca6113e645bc4d55491882e13a4233547d8a06434e16890d2a6cb107ca48533d86ae499a863c2b70576266a591cf3d16460bd2582ca5f267a1db486387ef0fba1cd49b282b505be27745218a4d138a183c57886a9160a313a9b2c00f267a431c6ccc7ef1b31431e52f8a37149a4cfc50c8591218d4cf65268a5f13ba53f4530532990be08c28fdc231114e47ea933c2cd00ca476e79f8230916b22d46a9515385c61e6a863c25928fa260278ac60f1e2922a62d690a882831abc4df400f8282003c4548ee70f1a14ac2ba852701e6027c54592c09153003c0a088a91fbb1f9c4804f1587e24e22602cc0514993b363f38d110f5e1bb42bb4b4f938a27745268a4313e62d3ca7649478f3202ac2ac48a9828222a40a0800f128e1fcc3d987af049632cc6a183470e5e03d407c85770c0e12449b284fa99671ecc5a28ae10ae5310650c924b2651251e0a089470d96293450c8a430c1e30924a3c947149930969798ad19d760e524a3c6a3267a0504007923513ba460c521400f949a297c0a0800f0d8a251c3638ad102821a8c4ee8a07299229543f78c2495a3050400789471c1a1b1c31289dd138a5414a7682b915a22292612c76d1d0e1f741a8873503ba24fc65149478282003c454c6c72721129e30b84599e2a2e12007ca430282003c36584a708b24c6c2a4860f0d4627744e2818911521fbc8d38d031d0e26ac15a83511d9922a64f982d7218d11669e88459202e15d408b83a4801f003c52f42d78e12543a007c141094e454c7ee8a43140e28dc3518141115227cc15b89dd1b9e0c8c307855f001e1cd4586893f128e2d5444c88b1121e0b5c40f8dad1f8a47249bd8ff90a1e060c128400f8d46050445489f3056e27746e7860f0eda1f743f2878f0f1a476c45288c311ba256461289ab025653740078c411966333a8edc93329cd22a63b687ef234e3a1c3ee89ab06a21cd44ac88a91619454e52f89dd094e05047ee9152a2cb16bc29f515394c24bcc1918e010aea263405b92669fbb54241d28f831eb1129e25391531486050436586a30c1e1db47ee91daa2a7297c52184a702821a8ca8d876d143254548a9873522c9546e25381410eda1a8c3f7951b0fb954765aa87a8a3b7183c4ee9327138a476c4f9551b8e6a54563079327140e3c54586550393ba271496e89f303120b2c5ce44a782824e4436584a6a3ff28641f88a068987290c50c8a071d7647fa253c1412a06297c2ee86a30986129a470c3f11da5130e3518a191486281c30783f12a0e23840a684e9202d129e5308a19264e290c503860f07e2243c769951511c2263438b84a70b362c742614c059432290c6028a06aa3309cc0df55178c1e541aa20c0392881545612c8981264e217aa66d4cd135d540ea818a60aa270a1c13c54c993ba29544e28a071d7653244f9550d8eda5432a88c72b2a1f027c293550d9d0e1f74a6791dcaa17152429355098a8a149aa48c1a929214cf653093e114aa271499e88fc895f180426984af09f5541e9938ebb135630a4a548902a307183c8c14fdd8fde1f7439a89c529523f728a9ca0725ba0fc48a95183938a52a48c189f2aa0b1db43f78e8729ee1f72a81ca430f76286496b8a0725e62afaa7eca430f76286451b92f329f936c6769885f1b6152466148083058a52444855501927e48caa7fc16900192ede20f8bb6a9fb439c70054fb86ce274239bca170e6e287aa7cc4830ae553de3a8874f299509061208247077d311ea238c46a9eb020c16282b0a9cb0274a7254f386a620f20a0c14114b92bfe0338afe9fb7021c0308fdaa3f316448fc4e69863a459c1a98e6886c7) (ReplayFast.packedGroup 6 0x291c96894af064636527b1cc7d12b133b652392d1087a269212cc25913b927ee38e8d4f115343bc380425996a23d7c30b860f04b23104a8a8a430d8e535c52a42599ebe1d844fd860f0b4222a4a8a8cf7146e183c3b0825914ce2edc50548a994be22a412c933c93f727444f38a11143e3d7c7b183572a2a2edc4fd4b518b9e17446768b509deb2fcc91a92c899db1db43f78617007a0de43ef875114a92d462e885cf16a21f9c3b686170c1a00f499f8a550e3a1d449a387de96a328642d089dd14be183c51b82598ec2164412c8b51130223e45d9843b0a7130964fb89af157b0c6463443ad949a53dc77a89dd1432140c1d68ced157a2fcc8e2870910862b1c6128a432a2a326c4e24abd8b423d7ca8a8abc99db140c571c90f12064ec21d6c9dd0b9e174450c85a115c60b843f7876d075a2fcc8588d030d4615547ed43ad946e140c17087ef0eda4d9c90a8d991a061f7c35185550e6a0eb467653678a060b843f7876d064616444ad8d1912f63aec3d48e49007a380c5f8c37923bd2b8e3f785d10b9e16845718bf11c4e00f48e2923517e61fbc3b683790fbe09ac1df8b45096615e464e90f495c7140c5718b8f135d2b8e281890f12062b8c281895b11ea164460989aa957b2af49b35537982626c277acef513b954d652191f11fb53bd6a7b8a190b423bd4a99c50320ea2982a8ac55500321b2c71b85d9024a046c6bf50759cde3c1277ad4f7143254542d0953313e63bd43b68a5f0fce13bca9889c5140e3aeca634fdb9486281c1f8868b20ea240a77aca5f0fce0c6451b8a431b9e2d3c15b8fdb11ee362c8f88a070d16240c4998ef50f5d54cea7b85a12a6627ca5b8cb7118d154ce18c9404aa630b8c6af4bc5856e47241508183178941d64999074a6cf4d9c5055515aa2a277216ccf1705b1545650c93272a2a28daa97c00900160a62a96c4b709f92af62819515157a3462a95c50d084634624a5c94b1085050e2a881430c0954a660f882d100e21cc03082a1054a0b2c0c6552780ce164c28f4b498ec22d22933c32d24cd20ae39f882a99a31aac668534b8f764d2a6eac0d11ba940d681a819a9f9b1fcc7e64a9f852a2a7a586c6a716194f3631893cc8adb14142b6491d8fee24729bbc7490eda1fb43ee85c70c56172c3ef812717223c0401e826f0e0e4d1c259923083031aa40c0531197da4dda7e8d3111fa12fde3138bf6a7cf4f9c2934df38f764b8a4afc2b712bd37566ea8df2a06b360c81a4fcd8a8a3f325dac42517694a0e2fc9282a15b0b2c85652e186e64b829b7c29526dd4ff69fe8526a35b18bc8d642db8d6e0b6a905c6f524152a7e10c8a9ea32b1a948ca48f78b2623da0d3c6a9034d4d6e14a935aa55b002c95652478016491a8fec57d23f947563b891d4809b142402653d38fe24f4a788c7511e21428e2e690a29bdb37b456453d7824e4f5a90ec62324395496352877ca44f18a491352238ee2488a67bc2ed19ed548e1c590c6aa43171ca26551f89c210c2917c03b245d11fe24e847ea2231dc4888537f86024dfa87cc3d521f154562c890071971451e16e914682630d540988b74aa1b019c2c98c629a9f1c746a754f783ba2972a6ec5af026217a2a5fc35f0e861f12973c5ad1ad93b8e021811c91fb401c12c43cd879a28721d0c065181907760ee88fd074120f697389ff13ca20f44ce48fd8fe624021d0c1dd11fa48d4a5f83a11dc62932a6bc6250e3a197ca8a86609adf0c648e443a18742077447e800f1ade33249c84d6fa97e077447e92351add332617185550f361d94664871d0cbe19842038eec9dc728dc4ee932713e6281c1ab8bb699bb0d5c66e8ee326f523f652683a114c24f8447e4cc98aaa15cc8f594dc91fb295447e8617199152fe1d08a60a7634c9c4d592f318cd484e4f38c3d133d481e7b087b701ea0d1a7b0c4b30e5d3b3626d846e9adf27744f9835726613326a54898c99671ecc3d7824b196652fa35aca431356281c35a89c4874307743f38d111d0e09dc1d092350702047c7664c3f9ec22de44ac43a183ba003c3b687e70f2e3a1ca8683a10f652fde32f8d6f07bd1abe50386af13892eb62878c3e960b27742818b0514664bd440d8b15179d2c162818a3725e643cc751862514a910f665c8b9b182507760ee8b0517ee10f452f4737a76212a448c443da40e1cdc4ee800f1b6228641918cc9064618946d887f9175a26c41f082bb0106197c21e8ffb141a052c2a786048e6f2774903800f1b621cdc530800f1b620c8c664ccc913551cde39b8a1ea40f003c3fc876d20661f743cb83a729ee477426c860699930d9c55ac06505762ad239bca1529f6285c39b899f0646256415d88a5114e2264458895d131e3ed45838ff90a1a1f1c0ae81ff0b7e170453d4bf794be2c1431b8bf7199218940078a61143228dc879c5030b2216b48b5944e9fcb15549094cc9999243cc4ec4cc99fca28549038cc914653f9650c850314c24f84542898d16aa25749c98cb897ef0774582800f0eda1fbc74387dd0f2a1e5c5ad8bf706f20b842ac94f705c2006c3ad84d908d60f847f293f9864627727f2c2e1056a28647f289aa9993294c2d68cc8975b287c5d689b0a1e7275498b89e313b616b475141dd83ba297a756c5532a3d206603288f911362d9c71082a683bb4fe440c8b0503ba3ab44ec9317139a)))) (q (q (ReplayFast.packedGroup 6 0x4bb26c4d3e10f8932b60448ef89763140c5d8495f95ca1cca4abc029004e1cc23a3c6250e3e122c49b44438d8a3622130c665013e1982088c1111499095e85593290079044651b89f30eea0eb422181111db628642818cad0f76297c2c8832d04ae41cc2d585af102a255c3a38617200e1e9a12bc25704c609844af5073865a164428191cf176614e4338885e995b28648398a610b5a164465650738eea0eb4221811114be3b6e39a87ab14c24f84312871d1db61bfc380938f042208645574111822227ca76dc71d0c4a1b146adc65f080e49d2088c111146d2c067ea821c8223110c50c8111131e26043ba83ad16021eac96b8b499812297a580cc5114c1044608889f290a3108c9ac41119db62c0450c84430eea0eb43d5811114be28dc47c86a31916229c44d832d0b2242cc78b83e1138a420c8e481a902fa05fc882866306b218347f9868082231db447c885123f628dc52f92d71d76281c85983e31766140c29c85ab0a7a044447c8f1719160adc569951b16921a02580ca191ab61dd41d684430f562c0450c8a5f146e23e42c88f17138a322c0d188a70352420c33f910506b23fca7bcc0cd06292c065808edb9ab62862568c2b715a23b926adcbb3114e140c53092f329ed2c0650c84430eea0eb43d58b00999317441bf87e096031db46458bb311f2140c42891fb146e297c96b8ebb140e42cc78b8d5b0cfe14e41f181110b562b4a428c89b10a233241968b0110b2268a664c9af00ca0b34a584b01a0e626aa3d5c7e724e5110e52189f31432432422189c514c229343d5898f11ef492c9a547ab8d5206243078935114e322c325942b07d6480a221d0c9143228dc97988f7149a183c5308503038254cc4628925131e4b9c52a87ab1d7647c4503853907e23b6c481890712662cdc46f864716022d9c22182351ef11eae86492f3149a2984a5f8a370f5610e492587c50e8233244d581351bba3d4c194812e99931b2ca8a8cc8aa67140c4538bb329ef14e4212842324070d7415b8ccea193290c3d58775075a1f9c3d783210e1227cc51b8a1925921f9c52687b3062e480c86489c529db0b2c49452038fce54d450385a124061cd468850c98eda362c4d59405012e168486447ab8f5619b63368a5e8f571eac52f53bf807a4d9e1bf93288f571eac521533d95124a369a99329211300f4788cf11052e035484447ab94321dd43d583aca2a700dc2e88f75272d43862aa8d658d96454a3d5ca3713e64c9c96b832d251a260487087ab14aa1c245449353265200f43a882171e2203546b25329806e17440698ac9261200347bac4931ee94a3619688f9113642cc946851e9e231d4410b8f110c62124c383466d946e298450c8a430cda2932946caff23912d261ac8b48a4130a5c1c78fd523ce016a8efc89b1789336e15b88a71766420c88282af19b614e2873c7c30f7e0d4439a8e349dcb0d7415b93288cdb16448738c51172e16b455f8503176a183c82a885f12b619b41b6892512623b928e9caff053d46060698574a26b164459b8b55226a42ca860c1f503e2099c0df48a3826a0b0461e88a321b142a68ef803c9e3b185480e880d183e216c18d8f1ca0bb186c30c860f063a16443d38981130a23e45d989272166318c3458ef90bca010481d8e749e8f4a344c74ef5934a36566338c7d18790eb612c8a5c87472a345d79083220a14e40d58ff284b353dc12c83a3075a2772612c7f31d310eb62e485a1075a293477a860f1432309499f8a5f0646281c345890311322e1c00f89c51e3226ac21ec14d05c210f25c3c6c7170d309652186c51b62297c1919404960b0b7c365879c887b154c89943ad875a1fcc3d78a4d0c2e4cfc38e8a54875b171c2e285c90bba16842af83ad087a00f452989ef14a2093c8c090a924121f0c2cc859b131a2d544588f3d1ff220c44468f30887b157c2d085dd0b8e0eb430685c50c1e185c21e8a611e0a34b4582898f0d8e2ecc612868b14153096782898d16aa37ac384865f271e26cc52a4b05a7da28043e18819962a1a2a21ec60f0abe16842ee85c7075a0d243b0860d0b92153c5308f051a5a263c4c686cb11362d5421e85fb267e20644fb831910b226bc171905c90330c8c6f587090cbe198420383fd02fa06540c882a5005a003402e80cb01f910f644d86cb0a9e1e746c582b519ee10f46128323103243044cd443d948e0c8c21e4ad19e8e409a1d1ca4d13ba53dc12c85a1160a1fcc3d787b304962b445f99235168a3d8425c84b7143254d42e2854f0c160e8c1d7879d0d964a0c2bc84370012474a568c7f30f5e1ecc1258317068e03e407d8a1915a24c9c6ca50f3a2861e526cac763115a3654a764fdb85ca1e726cacfe528092c16a7b8259160a297a5c3cdb128092d46041899c960b171c2d08b0514321fe45a88d95170e2b446c586c51a5a29225c3cb870d962b426cac7f90b4236c45c382df0f3a153c5684ced9d7634625c3c3231a5a33045b193be96a34c9c4ad890f12f6263465c91751f8a16645c38a609647006c8964b058bba157ca9983ac887b27b442c89a4875b279c50f8a1d063242a41ab92091eee12b44c68b5511622c8a12cd4f7075a293412c8ef513ba2d443078f5f143218342d0843d2a2a36543638a5f146e43cc530443d9ebe33b4363843d147a2c1451d443d94be164421e89aa9b2b) (q (ReplayFast.packedGroup 6 0x4f2e1818578a1ab43545204d679ace263c6c44141828228fa9b9c31717831f0c5e087a4a6871d9c3b282171aad4cfe0668c10a3af09240cd51638106266a895c037007609c47e08315061a07bc066926898d3287455a89ae970f002c7464885943e31a44d8478593ee0d749b947479592084c104888481d31dd4074825882df0a1ca3f40e9822205bc2e285c901d216843a3803d14320dcc28187851356319c4818b3711322d9c03282bb121e0a8c3208a428f0b1fe46d882e1029a154c89986d103d20f023a3c11101d205bc2e485a126660dcc3c287f90e8e41b4470c2df284d1e166d882e1029a154c89986c7003d1d1e18b8b87003e10f483644c38aa6406c368879481d303a40b785a114c22864971898f0a06217c246d33f14990e8e3f9832081d305bc2d081110c6e12bc1d18a6114be4b8c9e588e1131e265425687a11136229c40f89f306ba421c88282b72392056c1cd9163031a03a494843a3891a1d9c3b28111095e05bc2e485c50b421d1c33684fb271e15c4aa98351070e09bc127934727261c247fd8317258e03e42618a53143e33044fc83a3156a26c21d1c7650aa6182c3c28781015e198c047817d007e0e8c501c8972391130e971898f131a2ecc5aa87a52685123608884af02de1684261848d14c2297c9e588e10f425012470d1d72089130e088816f0b42154c24695492a6512be3f99272891b246c7ae866d052e2e8a0b7c11128da12bc50c912b14c2123456488e10aea15cc06980cd155e280c3b381110ff20b7c00e8a6114321d5c26186a302de49e401692e105164c540fa818f001905be01584832a7200f41b9821302dd2abe3fc814d0aa61812470c11128da12bc50c912b14c22384501d42b09852386088848d095e51b450c912b14c21fe416f87970d46130e28192c926ae130c51f88e11405130e9f09357098512be088848d0ff22abc3b285750ae603349c78aa10f0e12ba550d54f1542197a901c2e1029a154c0574aaf891a2abc1ba83731592471c2b9931500192abe5648111091a1fe45ad912b0eae471c9fa8ac9238e1dac2ba8573270a06ec06980cd06162abc016800d2a264c52557c02b09662aba895c1112256286424687f915920274006920306a20dd41b9803d09222bcc26c8607029a427684e89aaa4072b2404e800d043218cc14a942f1aae1c2439a84c3149944ae088848d0ff218943a3809d081a2a7c24884fb0c0e1804aa8814b0f0e553c0164a9f813a2b24a2292030aed1236088946d23021234aac8a9f26ae4b2453093e124964c8c4c689490ae611cca584a9f8ece1d9456485731c66231c853803d153e447c123912aaab30444a369181091a1d943b395590ae629849c78a5f2796492c80b93230e121e844c7866513e6226c0be91c8a7974f2c9259322aab355641c393472ab71c8446355598e8e2b2412f809d001a4c240668ffb24d23c8a246c11128da1234aac935714c2492c80b55599eba4e1aaabd4bf13e5475e4c68b5523ad4f2e9e5898caaab4f849cc87c0a02f4f8496987c0891b471c9c28575019a15cc56491810222023c0068627091a121c9ba84fb2a9e1b1c80b8d87003e053c2a980b10f1e1802aa9c62526123f5418a86f5155d554604e8ac9238e0032aa7c6630492197a5efc0d317bd104e15b8412a59f3d74967554daa96034c56493090019552e01b80391ee955261718de2a8db1fcc3d987af16220d0455584b715c2181c300946d0aa6053aaa3c2df2721551601480270e65550e13a8706a2af0a5c06a803d00b64e4c07d9156aa8300648a381f31b0605a4a9fd251061954f68db89aeaa7703349c9549987fa3a328e3c629238d4e4ea4c8312a5a31e9c3d293930e164b427aec2951eb954e60cd90c0aa6b009446983f688db11bc23684b509f920f641e89ceaa6750ac56e551b8cf229324a0c9411389526e4f789b5293627c2a7bc7b709762aaaa5fc2b7055d52c63728a5480f303ec03c4d899b1252246c48d6d291550ae3578a4ca6b329344e290ad14a94ca62438aaaa5db197c3db840115554b9e0ca8660833b091c0ce514d8d961e52864c26b03e53046125834e980b092c4af46b589721052338c6b5146d0c8619087ae8cdb189449b92030af1104e75487a68777301c60841118ce204443ba83ad0cda43243b687ef06ee1f8462387df0b9e1d6c13591cf14321fbc3b683770fc21684526841326ae1fbc3b683770fbe1cd49648d991a060eec1e086a3067605448a685551f6630128e7c7ef16214326338866d219204443ba83ad21571fd4588466d8eea0eb499e8671022248d43364eaf8b5a4112676c37506e600f42488578997f0b842ac4671943229340888bf30ce232fc3b687ef0eea0eb41bb87e10b42140c52a861703c239246764cbf949a28640888bf30ce228dc530863727c216b43df8cbf0b2223c265fc5ad0a063a8c52c467182221dd41d686710eda1fbc1bb8f1119922416855803c8ce328645268a61146e473c08886250eea0eb475783510ce250bc90193088ce3044431291cf1d5e0d443ba83ad0e8e49e412f82970ce21c2465f800c8ce316b42c891f9120a19c46554eaf8b22140c9a58bb71d5e45aa901c0cd1ff539261708e48a39f04445f98a5e997f124c65f8dff0dfd432651b8a1914c24d5c9f085ad0f7e26345aa90739872297a76dca190a06) (ReplayFast.packedGroup 6 0x1e42e381dd086e1db43f687dd20660dfc80684c326a6137c26c8fba886f044403c85c703ba40cc3b687ed0fba4d4c26f857b01aa0c1c21b425986fa00f20b7c41f20a903a601588c680f31dd412c811100f21fe4074854f02de0dd41b9803d0b8a10a627b860083770aec4d5416f822201e43fc80e90a9e2c1485584710ff61cac21485c50b9200f40dd876702de11a404f878925c249e425d860b29564a0a234c7f90a9e2c146d88b2282df13e42fc927902de54ec01641bb88e2044421485c900f21fe4074854f160a42ac2e2803d0ff61cac3ca8799013e0b8400d8469052a0a5c9e78075001a06ec932814b223911a62e2846907b61daa234d28308d213e493c947f04ca0c32214c07902221fe4074854f215611c43fd872b0eae2b24a519279110a1d943b38575061a034c0668d83005a4dbc97c800d085200f2442c079022203a42a787f9294649e458290ab159211c43fd872b0f2a1e64a1182e10116358430084f7007a1d1c99247fb80f2044450c8d57110a16842e2803d042e2e943fd808f0ece0c3418a83171b0e480c9fb47fb80f204443fc80e90a9e2c146ab88850b8a00f410b8a3f174a16843fd8a190f320ad4170801b14fe1da414a800d092615e4383830104d6117c0958a9f082e4a0c1f089ab0a0631b45b34a9f9356020c03285030a823b5c86c4a7fa8be37f427c84b9202928fe5d2942f1611221608880e900f2153c3fc8ac9294649e463447fb8ff2153c5828db10f2a006c3b3945f09f238cc8964471822201e43fc80e90a9e2c143628db10f2a006c3b384710b8a172489684f90bf249e41df830d04ca00f2238c54f0ff21b143ca87670eca2c14a5192790aea465c18680cd07fa258c0168b331e4510dea00876a837713e40d8c487097501e608881bb06a201e40d884710fe61ecc3d78aab05fa2b920d8c11101d206ec0d8843700f20e8c50c8a5f14c2140c9a787fb110a27cc541832d1302226c453885f239228fc30781891381221638493470c1a3b944f947fb8b4246041c341b183760d4407481110bba157c53f866d291e2a7a03cc1bb06a20444257807914be2984aaa862506a22a9413b826f268e1c1c38487211ff6124c0668d81062e1fec5e04079822212bc07486c5037610dc4428bdf070e023413781b1052e03545ca807900b522162af81110bba06ec1a884af01d210dc336862517d609dc13793470e0e1c247fd8493019a15d42d08d81062e2f044424d81a5964e4a5f5c11103762a965ef83868e6f1e944c088a7220a27ca336ca6713ee26bc5f5895906560ca44528b370e6e533221bc54f00320b8ca6d8387007610da238ca6126ae405a0ddc66d1432298428181bb2592492c7379322837706ec08880e914fe28645308a9f062e140c23882171b0216846b58b9525c600344c7898d152e2ecc5aa870918ce2a944d74d8183762b2454f831718d12a7e50c89ab24962ad20ddc471006e00ec0748111037610dc52f8a6124964d3c2d08a9f2aa928fe4f68ad1147d2a7e5648a9f18d335ac8534a9f9592027456f800d1ef218cc7128e34886f153c36580191d5a0b8c89685ff226506ee238803b0cda0444074854f0fe61ecc3d783211b160c5c19f8aab0e121d5c7b0829309f212e49e582790376002c21b84670d462a7c52989f9149253b44e54a9fa6b2279ca4d89ec88e3044407484710a9e2a7c3ab8bdf007a171427b8ac90852003414a8c69061e4e0c3014c69a45a180a5f5c9f706ba31a2214c4f708524c549ef4a9f822203a42388a7f1aae00f42e2849115922a7c0068d6b26124cfc8924a9f8222171404e44718cda03a40888a9f08e206f452f8a61249655546ab803d0b8a2b245f582951ad608643198f7902f52fae2e290a688e304443658ead266611c254fd33328d929fe2a787f30f660d0455584f91f9519b608880e90a9e1b142578beb0cda006c7ed8a7f007644b42fb8ac9288929fe3368111095e03a43628a7f037a2f7c01e85c515924fd253fca9f022119b65f58111095e03a43628a7f006e023433681b1052e03543c2c05b00f24e4a0d8d401006e00ec3c2800d036206449ad47858bba157c1fe865f2a9e1c249ba87310b4212643c289f914ce34d619688848f0b4b8c3c2898f131a2ecc5aa87a50f4603bc55289e7065e1672552ca83154919b610b8d350cda2e94006466d892619b269ac295244e38d253fc0e9022212bc3628a9f17be00f42e28ac9280229fc69a819112ae509c3318d81080e408c0164d359a6a29faa13c957182129fe9a08a7e953f355c01e85c5153d355e2e4954c97d7044425780e90d8a2fac5ef94270076355ca228009052e03549c98fd5062a0d3c014849727955116a009445052a084c18683151ef2033460886609aaf00ec31282171aae09d4a589445174b0a5c5d254b1a96235aaa22d3411d19355e10b86251aae0a5ca2254b1852a3de49ad5445842e189471a87071e6e3a32a13c6c5095e2f7c0de803d0b8a2b249fa8a9f89222a7a9fad401284e51148cb83fd080e19749fa800ca32f198c7468963232d511632f866107fa258c553830ca84f509c331865f12ae49a2a13c3fd080e2a9c0068f790cc24fd681187309ef3258c7bc926897d71b14088854f00323ab41718beb006e44cc2fd8ac9011e4cba5f5d10b037e06446c090f703e905065f581411401))) (q (q (ReplayFast.packedGroup 6 0x2e942fb8471033200342ec83d90ff22a7c1df85f50f292a7e03c876f23da15e2327c4e109ca1a5a0ccc079164601e43b7819926422a7c327803701a600345b6875d180a17c48334c0580ee2a7c03c876f0b4209d420b8a611be6263c5d98737a64e14e2327c07900ee1dbc990876b001a17643f987b315564dfc2438578833301e45918079153e01dc0cc86b90c9e1cdc6ad803c8e6f40a43a682170e0e15c42498c051b01193e03b807903321afc35c86c10d46168452f8d752672193c9ab8a8313ce27e439b8df29e034bf452f4b0184da09c4780419983322a7c03b85d9160201dc6adc0d31ab63c8e0068e8b89263d626adc125024e4822580c199153e01dc03c876f04ea175c54f8077007a034c09385f10ce32a9c336cb01062917c61ec8f58833301e454f80770ede157c2ee85c908e229fc98385f11a6a06645d2800d07a63a34331865f02fa1c24338866d1927154caa446718b42324c2a985f30ce21e5a649cde32a9219c615a8c928be31d3410b8707174a2e8a0ccc0790ede2a7c03b85c914fe11c401e8d35174a00341e983d90bee19c40cc872b00ee168403c876f1aea297c99c83170af20934066802d0be212ea2fbc26b04ce1a622f8c5f10bee1e5269ac26d04e21a62338c0770e564d5c03c85c90ede2a7c01e8a7f08e217742d0855f036a48a41358271174a00341e9842b07b219c42bc80cd0602356c3cb8ead056a00743368d3503dd356e2ee85a100f21dbc2af85f30bee1e6c25d82b505c600b4336824d1a6b05f4649cc931a6a27e2649cdf3131e263444d8b551506324a338c2712a7e19c254fc07700f21dbc01d8c8309c2139434b86c1235d01de03c8a9f00ed28fe4ac89a4940b25644d84737a6ae26349cf8b5507e22a0c4f2444994324c9c21bca43135627148698a0681d30fc4609899c80ef01e407480771bae51b43b784370d721cac04f8c2d0bf110de03c80e90ede28fa0ced537143d03a603b807901d210dc00584490ff22d7450286b90d7e10c457293b5033a1cda572c2950016001c01b83750eba2b92502c76f04ea1e542a78430889310dc14a800b01d201e422486bf0862281439b93b5006e034c3ae831302e23c0239bc29502d205ac39b8f00940b10dc03c8077140a2f7c9da4a05862e01e422486bf00ee51b407486b926ae1a8c0be8a5f140a1e92224c437052a03a403c876f0892356c9da803701a61d7418981710d31356e14a816902d61a6439bcd610619112603c876f00ee10dc00580e904ea10c42a7879b28da11249ab83170ede0a546ad819d276a00dc3ae8aa50d320d440cf873714bd356e14a81b324521d741358e251ac2078c895444980ee153ca3694270cc2197c934844901f2180a502c981126a2864521915b1409355e8c0803c886f01dca36807901d22b2400684370d821ae40cc872b1aae356c2ba80d3061600f49ba8573049a0f647454d5795be356a21bc0790ede2b2421b466d94ce27dc1ae866c8ce309ac89581ed05c60072074c079164601e433886b900ee51b40748d571592430c006849317f5355eaa593968ce301dca3680790ede03a44638d5714fe2b24338800d0e42124c01e874d17f5355e03b921f1aad376e0148dda9e1706244e2497985c225e276bc2951cdf4bc403c4d5b95de01e257bc20d062529fe2388b9115ee1a6203bca7f00ee356c03c4d6184ee1d726adc76f0ed60c1c2ba44378ae615d4069843708e131b62168db6985b10bc53e4beb8fea2d7203bc07700f229fc5f58c2d0ae531a652f8a4326ae0c5c96891ff262130b601d876f09be221424184db0d8249e489d8f0097d701dc56480790ae615d40698c2d007a2fac553948297d71d1c855876f26ea0f6419c827517d60c3435c93cf0e564be2616c0771592027446383391ad60032591c29525e101de03c8a9f00ed2c26a918c2c80ef01dc03c876f161217e2502cf0b14092c2601d8039262a15ca4a3ca1f141a272c4d890d3149101de03c8ac91f7e01da338d54d291901de03c876f161201dc35f8275085617e213ac69d0d2e09d43ae407780ee10c4200c3d90ae501de03b84010ffe01e43b78b2326ea1dac2ba8027200a034c02a8d87007a2fac00f92470ce247044a34beb8ede1b040da869c964701e43b785f896132b2403c954d013a00348618e3480ef01dc53fca9f00f101de03c876f00ee1afc53f4aa58d3206dc0b8949480ef2a94200807695cb1dbc780868502e2516a03bc01f159201e43b789010aea29fc3c680cd00aa1e3c03b80b10ce319c450c4aa580f22a7c03c86c10ede29fe3b585730aea29fc5534a9f95923efa53fc3d901a611c634e8fc10d2d11a621889130019100603c86b90c461dbc51f80790d721dbc23487ff0f2e2b2420084ef05ca2b2403c86b90c461dbc2ba80d3007a06d48e385730d3a10de1ec800c880301e435c876f163e188c2ac9531086e002c746876b080211c221bc623086210dc57c446980f21ae4311876f08d228fe2b9888589be136c34b47fb8d32138c34e4757a32e49c432f446980f211a435c862309f117e6553876a89f315d40668b5f1ab511a603c86b90ede11a2238c40d2606491a234c623159215d40668b5f0cc2197c9769303086f53fc34e41dd8c464ab4564800d26ea1ca4976407980f204442e381dd20661fb421b854f085310a49a944378222) (ReplayFast.packedGroup 6 0x1db4829d3d70fba1d3c9a94df987b61db4a21876d11c2414c00783db0fb637e458d8b4ea0a71e543cb854d05c937e66fc854d20a61e526fccee714be0b943cb86d11c1a14bca60805d0e1237e44e6899b136a0b148dd4df99bf20cb4834513b9f061c0c7bccf830caa1c1a1edc76d1ef20f6a5bcc54d20350f6e3b683db0eb6493c3ee48c3855e2de494b43db91860f6a892ca31134a228c4eb4953934e28cc45189d887bb14bca03807307ba254a63cc655013d230ea8485c723850f6e01b876d07b61f7c1be8b911186153429592c10a4d230e134837d06a223843b68c790ed6230c2a487950f32357e36582e49187230c470913b201931e61a8837d04d2230c773914c91873b9c470876d224a31e458d8a5f13ba403400e86c71abe07bc15a832302fa2c1c44c88c313e628dc6ee89aa87b71db41ed854d22ba464e7f88526a2bb15343ca901b20a613bca8850538da2383429343db84e209ac01b8fc104ee1db4829912d07b6152458d95110f290f6e1ed803704ee3f04135827120a610d400e876d0ed644b43f088e114be505c89d8295001a45743958a432326027c29383df0f2615c40f592510621464e8969357259200743cb81ef056a05f40cd802700e614bc1f0864d127622844f9832d053d457636384032a9e2fda89dd12d003a44ec8abc6c717260a62895d10106210f6e01b82771f8209ac1389053225a1db43f083db21da00dc13b8fc104d609c4829912d28021cac470876d0fc21da41ed801d229a0c3413582772256440404f852ea29b500489dd35713ba297c47089f3056e39a48dd80b700ba429a1edc3db0036500439594170a92543c236512d8f663fc4880852ea0a71db45d29053224b1dac88bc05300b2429a876c5492299429e931852ea0a72384773876d18f22c6c00e90530d8e357c0f789dd14be0ad40be8b07113227cc4d58a3711864682829c76d18f22c6c470900da9922932470c7ef11c2403480ac5cf10ed40363f788e116c24016780803c8133017404c4b6186f23ea2470d1a70fde1db45b0860d11c2173c806800f1b321e5416f8549149a27144d58f23140d23868028b61202a3c048d387ef0eda00f41bc8bf111c21f8463c85a120da2c6e3628b1aa00b1fbc3b68f7920a62d8485390151e02469c3f7876d007a0de447087e10fbe006c2d0826b07b641b42a4846d23264012853c7ef239e3ba2829cdef16c140562a285c72066414485c4b619e021fbc3b68b61007a3de62e794df0fb92d863b687ef1e022d847bc876b052a3b9c00391a706f240cc3f087df11c216841359015202f43b40394f7997e200f42e791e096c31db43b58f7900b240043b687ef1e023de43b5805916c20a5c7738053234e00f42ba85a10b8e238480ad0050f2a152483650058a5e38347e5c72b013d2d865f8803d0b9e2d827bccde91ef13eee791841f0ec230a27bccf01234e3de416f90b9007a238616f87ef0eda0de447082890fc20f0407c8e269ef31db478091a70fde00f41bc800d0fc2168483683fb2a153c8e20f81a9058a020c82992329e031fbc2e8837b1d0d3b5e3a691169c471d2ca704d87886211c2206caf91d1a065c015840c9b031fcc3ca4cb38fe632ca6bac88507b211c255bc9d1262e273c4eb89db07e24b0a54fc74d0e0d066603b81990f0b034c2e885748333066403b80790ede1fbc1bb900d1f522ada0ccc07700f21e142e78a9f033132fe005803d08621d54711419980ee1e140478079197e1afc360801f0b9e16840cc803d06fa3ea43f3878d0f1e4cbc0f04cbf80ee1e142e780790ede2a9465f8a9f80120a5c06a803d27260df47888fa90fce2a7a552c62f052a00f49a98755154932fe03b87850b9e01e465f87e7007a0df47d44cbf833201dc3c28d75011e173c2d080790ede00f43aa837d001a37ec3ef862d07b21a640da801f0af207840668d8718d23ff465f4d7580ee1e142e780790ede00f4602c755001a10ac6fd478580ee01e46ad8ac90f0a1b0435c86bf007a21dc3c6878f011e007c6024d5b86fa488a3c2ced70f0932fe3c880aa98d303346c381530159301699784488f0b01dc03c876f16fe003412c8a7f244600f212cc753085e1a5a0ccc07700f21fb42e3903310ee096203bc07900ee0664316862f0c561e1406981270ce12a7e6ed915c8f0b01e43c281990c5e18b403b85d727291e1654f807903321da403b85c50ff22d7460286bf003e10f40468fbf01aa1e1401e4c05833201dc2e28a9f0ff201e4317862d0ede36c43cb8795011a455c0064a9f80f206646028fbf01aa18ac317876900ee175c54f4991914e52fa375c9910dd5301603b85c500f206643b48fbf01aa00f49c9807700f20664311862b0b420c5c60293571e0130163f98aab15cb2b848a44a9f870e19b2338c0370ce117c665f8796833301dc54f812701a6066498480790ede1dac14b8f22833301dc54f8127033201e42f8803700721d743b7800b052a2b948078aa48be301e40cc8077153e049c855811b0b9200dc2f886c10d721afc634901f08be08e410e45f180ee2a7c03c8037024e034c3368aa700721dbc2f88274953f01e45918079153e1b0403b876f180a17642eb8c838372320a602c19900f22a7c35c86bf0d82007c21e8448928f33044a34b6d8ae2121c49c4a9f80f22c8c03c876f00ee193c53f803d1a6a)) (q (ReplayFast.packedGroup 6 0x14aa12bc1e504ae1524a8592c10a55095e0f2854900c62c8c12b8ac92736149a12bc25700c62c8c3b681e50a921afc2e785d1007a301406a92b90a4d11a62b984970aea00a48f941e580c623840f2862b0e92095c3d585cf0ba211a401e930316023a5c7bc87008f571d24315876d25663dec04e843121d61a5c8d6827320cd11a60f2825700c62acc3b685cf0ba232fc297940700a62e8a12bc06315661db47ae8f11052e095c0068ab91ee9079603188e10eda079431186b90ed61eac5bf8403193e3dec2ba93031b0e016434e803708d246c264fc5cf0ba2361a5bfc66302da14bc53bc05305311eae3b680630c461dac35c8b230f560a5c00684030cbe3a3464f852f12ae01ca0f2ca7727d6079453b905316fe3e0c03188e10eda173c2e8946b0f2200f43aa8cc896ff29dc9f581e514ee414c0318b231f06173c2e8930322922dfa829c78f013e3fc43954b7f8eda2dfc2384905a21a241253bca770a4d35960da869a94ef29dca8481e511c215343c88ee716f1332680a87dd0fbe17441c082731aca29fa53bccc914ee149a6fcc133073529de0318d5b03ca1db43c88a769993079466485269a634e4c55c4cc98ba2173c031876d0f222a1e82c89059a6200f20f2c0630eda24140f286230d72100c3b592b900b200340b987fb26061a720f2c905217223843b68cc90a9a07946fc87971dce3f2a0f2c9051f06018c6648b23270a2a1c98181e499931db43cc879b0fce3f2a0f2c06316463e0c3b6914915721d541be800d03ca1e346fd490580c61db466489050c461ae4aa7865f0f2e1f9c29787310966501a806c3d91bf5241648288c3199242e4470876d298637e43f04fe388621a5a7bdc75329a13d6e3168430920b149c4618cc921721db403185cf0ba232fc2d088e11eb6002401e84311ef63b9c7d4935706a22e4c297805d120a27344cd8fe1857646ea7bdc0630eaa23843f3878d26ae1a6c0cf8f7b120b241452f4f7b939a27dc4cd8deb057642a27adc2991e530034316876a9993230c66485271c3617442e7806311c21db4794829701aa00f402d93930eaa0df403787df1faa423a794c063164617443b68ab906fa3ea4006878d0c5a35d47ad852e9acb1a6c316951e9993230c98e4a77a02a332401e4759865a1d62461c54d0a4d213e8f78a4c87b73f8c23642d78596265a031c3db0fce018c52f4251865a104a031c0631ee21db41288063238e09fc52683db0fda018c47089f30eda0b5c64f82b7146e281c75d8a55135604d404188c306b20d6c6b287110e26213c45288ab16aa21bc6d68f7b1c61213e04182b103563ca4427890321b2017c53b4f2996aa25746d68ea9975a307a53bc08314ed359604182b7026a230c1ad832d150641a44c0805f114e2ecc53bcfb714ed327e2a6954894ef020c7f08ad305610b5e1ed87ed11c20b5c4f9496180ba41f23accea921c50b5e15b832d146e281c75d8a55138a185c919893f16aa22644ae87a71b5a235c14f850f0a1a1654794406391c227cc031825107b61f9c3f6876d05ae15249ab87591aca293415b8a43138a0cb44944759a8721cac2a4852707f6027c3cd82b526ae4b2452689ab146e003409a8083065a05644618a8320d20d641ad898100be229c5d9885f1fe60ac42868fe115a5018e470806313e5095e2e7874f092225942bd863125dd018e1ed87e700c6095c128876d05af3d7413fc27f1e2200f42e7874f092225949e2857a84ff00e48a942578a9a4d5c1968a4d1486295415b91f10eb2327c834406384a20f6c3f6876d00c63c444d58a37026a0b0404188c306a2095a031ca4d07b61f9c9ab9523065a4b244d58a07148629548f88a770eb230dc83483ef1302018c6e1885f183e060c5d6425191c227cc4ee905305ae003c3b6854d0f360b8c1ed87ed11c21f9c52f8a37169e3dc415a855f065a29348068dcf138a53bc36b8961114a229c13f88991162231414f82a1065a4a5c7fc8bab026605740218250a19300f47e090c885af0f6c3f388e10eda173c2e887cf20a6297c16b89f2a1db082c142827885af153416b8d651ee22d3a16bc54d21da0b5c312876b0a5601b403882991ff6504216bc9dd0b420b5a8a6c06d0a590b5e2a680910a2a293475d8b4f14860b8c30790552a561e6c28782d7056e0c746f590691cd2260406f91dea1db153480682e32a924f9c3cd50a993022d545d991ab1c61414e47083db0fda37e63f38b789b230d4c5c94b7994be27cc482c9ab146e2774207d16f23410f6e207876d07b6332478889050eda414c1ed440f8eda0f6c470840f1d0e1f743a89182881f1db41ed85cf0ba242a42e388e10eda37e45bc85d102aa3b9c1a490ed003a0f6c3ed8381081e09bc13486250ed61c0438391571ff615c402980fc881f0d4477388e10b8e1db46fc90ed081e2e4e4f089f7147630fc4d7440f91c227cc1ed87db11c217441c08e1b0eda37e4a678b9104de09a400e8b930b8e3644207870913ba4d1c54b87030ed200342b8805b00ba26ac4518a36881f00746fc83db0eda103c3cb81eb0d4605f40cd8249287e027c306852f00ba4494324893b1142548c151440f803a37e41ed82b50f2607bc0cd824900562a5c207852f00ba4d8a6c8c98b0e063de42934b938c6650443b58f79172605b46c885269bf30f6c3b68df919923c4448283db1bf2) (ReplayFast.packedGroup 6 0x37de3f58ee8873f018c0eb93d714d64b242e3839f0f9637dc535852f0a4e01742ae80a5015246bc52e8a5f057a24144208fa113e546be3d983171ef729aca328a5c91c30af46f2439f80c6075c9eb8a6b11c21da455c8f7b07c20f5c31a8213061a0c5c1cf8a5f25d21ddca38896a873f018c0eb93d711c21da455c8f7b07ae18d4109830d062e05d48a284990caa29ac2e385cf0b4214547f68b210f9e297479c877704f625a44ba8baf103e4dc44f98b0b073e230402e8f3b01ca14ac2ae809100d2212c409818b14853dee0eb88e115721da403193d714d6171c70b852f0a4e01742ae80a900e2029c7bd872b14ba1ddc4b5889914be0af41518905108205f44f9831724ca52ec1874f7b94ba1da453586cd0eee0af44b5889905420a8c18b817d0f6e0c34384817921823172470c06303ae4f5c53592c91ef61f3c4708df787c23fbc8d048e180c6075c9eb8f7b0b9e1d6c53585c7086a23849ab8a5d0eee25ac5aa8a5f150637dc4f94f7b80c6075c53592c90fbe3dec1f091af23434d5c8d08a5ca35f1f7c7bd92b9019a3bac8a483e100c6075c535876b244a2aa43848a5d23574b248d0c77722a725ac810c93327393dee2e885cf007a018c47085c71006075c2e784351bef34946fb46839b9a1a0a6fbc76b28724892692c3df0ae2121c49c8209298a00b2470c1d70b9e10d42e380630ed614bc29394390aba48940388ab907be15c424381d900591a463b88f7a8d07291c81089c883af1a4434181d711c24acc04e87490c561dc454494c30862383434b48e18d062acc3a487710b9e17444708df708621a1470680530a5d1a4634181d70d224faca6192b28d23173c2e886830c562ae40eb80630d2233263b892ff08e11a0e8a987711a4a1a0c6648573232f188c4428d1d0cbe255c55051539a4a188c3418cc903ae1dc49d6857322a6221468e516fa5161dea8abc7710fca3dec8ab862d14fd455e3b887e507023dec13984310d3545563b8921a9a4b018c66481d70ee215cc2398f8322aa530c3f287351a4a2fb40eb8cc90d0615cc7c185751cca03447df9156a2bb0a2c1dc81d30499455e3b8852f0a4e1dac7a880a9014e0a640b6817303e145562b98f830aea1dc448087eb0a5e39949038051007200ac24b800b0c5a339a341c6831c1a1dc4311876b1992075c2b9857500b2530c3f29155136e00328aac00b02da53c42598664a2a715d473280c729d5445e2b9803b006e3474732510d8ee21d54911908f8fba0de44014683999215cc7c1847300c61a8c0eb87710d06349439a8f79a9861f92692d3571c8625ac4a48a5523b21b92341ccc90ae63e0c2ba81d70ee2240429787eb074a530c028920700721f9401586831a4a125a664cf7911c233227adc7710eaa06d434c8c9f9eb61a6a470c7710b9e174465f862311c2100c64f4cc99ef2018c2e78cc90c5a10c455c8755211e1a6c9ab90e3836a3172847c0630b8e075c9fe855d0b9e332431684311ef21dc42e88cbf0eaa0034888869b00da067c0da90a7003e01540658ffd01560ad452e89dd17da1dfc4b48a8d1b9e0ab283ecd3b13d541666f589d4a0a74ef46324f798ee2173c2e88cbf0b8e075c0318cc90c5a188c63c93e7001a45542974f7596aa22c47548a83253e2732754c9e126f627da664c7710b9e174465f81d70ed626dc88b800c936f002414c4691aa3e0f4c1ec822283af075c31587491e222ae44b293512565079631683df0af21a44185827883af1dc40eb81e50c46471c3b8876b052e356c2ba8de928a107960eb93eb03ca075c56492251f7a46ca0f2c1d71ab618b46168d5683af2ae43b881d70c461dac14b806303ca1af42e385d10b9e32fc70b875506fa3ea400684030a5e149c02e855d015201c40528ba310060a1c0cb8665136e2972143c339050e0ee24dbc5a1136e15c42438ae9127126de3518c65057a25ac44c8969175e2ddc1ef8579082e1a441858279050e00b424c89b7146e297ca2489c50a720a8c0bf8333175a3e324dbca0b13fe26dc29c82a302fe06146808ea897472d7c3db932929ed075e2e781e500c61b540eb936d18f24bec55c41d78ba2173c01e80630ee217442e78cbf0b8e075c00680d5214e2c068aa852683af018c2e3837d1f52079436a81b50eaa385c2d086a30ee218b497d841707b215e406681d7222214bc3b594f700ba0c2c13c82850e5e126452e82bd13e6290c3bb896b113225a45d789331082436c1958a550d3e307c5d6853883af1cac40184bb24f20a240eb802c83cb1dc40f28b7f16024faa5bfc6230806471c9ec4b0183ca1dc42e785d11dd62a9498184710c5a1a3a12cc7710c5a09620f2c1e51ab61dc42ba85731592034c98a8b01110a18bc6f44b018ee22a9400641e58ee2173c2e88aa511c2079257aca57148a1c2c5314a878d621acc4db4905865a2302470c5d10b9e1dc4311954f0cc611c40cb8ab915ea095e0da92a483cb07941bb87710b9e174455282568f5749e4186425780c6171c2e887710a5e149c2ae80a9014a01b455c800d0c5a35d43b585f70af24dfc1dc41e58a4e018c2e3855d03ca1dc42e785d1154a171c031852f00da241470b87710f9e00f4006862d1aea1a64a7b81b50e1231720f2c7710b9e17442e38803150d018e3b681e50a92018c35f82570c561d2455986970d3210ac0b9800d00a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf450385a10e72131402a81d70b9e10d44b785c700c6110413387771bee297c4ee896b16aa1d442e88deb0e125044369473983ae2932369c00d160214ba27fc9ef28362762220c06314ba11040eb8a4d140e1684262c3e10091110603185c7140e11042ae8526888301540eb85cf0ba211041338a4d0446122ca1986ab0eee10d44b7852f283a01b40388e73005a1c24a01444180aa110495b87af0f662a2c07a80fb0af2120e7c1852e8883015413385c70b42075c03184410916120c2ae85270a56262c3128f491c1a03ec17e448380aa075c2d087cf04ce11042458493149a120c1f08049140d120e297806d00e22a2ca064441940e501c29783e1149a0126355877712d22ebc4b8894311be107c6a68f73181e11047c7804901121d8426294b884cf3c4455c42258d4e185c20f83230f52260449a8bb31916217c651867d0a1a143c39c8ad522ca099a02ac06300aa29720bbc5471695015602a8177044a51342ee81d70a2a157c2418a5514be293427f86358d56281a27fc9dd0eee25ac5aa8899275e0af41918b0b205e367c11a87110b39120e3f885730aea0ddc06a87e32472137c3ad85270a5e09ac2a39016844b018c1128a5c861327cc61e89aa844b05dc02a944d044a17740eb85150abe295450389dd14be2934355877712d638ec44c94d50e221c4c4f982cf28750a1e1ad8ad2844b2954503817700aa15d42b980d3050e513406680d50bba075c28a855f0612089415e8a4d0d561de44b58b55113227cc5418c09065a1c441cfd17d28910c269ba834f005a120c148c34d00190a1e0bb8055289a297a02ac06300aa2972133c6a722b62c340c1873b0e7229ea10fca6b052107ee15e877b12d62d545a4417593ee3aa47848a6c814b18a40c9866081431aac5004055814a05dc2ba80b70ae6075c02a8ba3014205d468e84bd13ba26dc52a8a5f146e0e7c13385950b5e07ec0ff8597153905d60eb81770ae615d4052805517460284007806302ea3994a2380c715421d947bc417593ba29ac9ab93130eed02861bb8ac9019a034c98a800d052a00f4241948680ab05dc0ba80550aea02dc050417580aa27cc0318803014a05dc2b98575159203340699315001a0a5401e84df0906345c3f1802d0eca0d4418491a11f06064c15e817b033e1dec4b48a8d2209015603180a502ee15d42b981d702ea003c1438ce12582508468e852b007201541c087e480ab157425887650ece015417e8027019603c410f8f3713e60af4671819102f6067c4ee877b06a62a4217ecb5f005a1edc1238660850f3e0c774417582ee240403180a50aea15cc0eb8ac9019a034c98a9225050e13fc3e682fd0ed61edc32a870916be14bc29386cd0c6a3d440ba80a9014e442c62e44ff861a2aac241803c850f0c0c57487b6814b05dc2b9803b1a3a00dc73281770ae600ec68e806309fe0de42ba81d7159203343a38d25280214bc2938aa11ea21b4c05480a505120a1c1dc937515be00349138dd29a4b05dc27f85730076347403181d7174629ac3bb8a5f12d62d542ba8ac906f200dc29785271ea202a4052828726ea00341a6831726712e8e3f5890089ff13fc0bb8573007634748d044ff807613fc0bb85731a3a00dc2ba81d700c614bc732805d01e601443a38d2517462d7ca00800d0cca197c0c886d29a4b0df49648a6b0eee25c44a18a4d1a4a1cd475d86789a4b1f943b38d8f1ef533862978527280e1574038806d28022a82626cc4d18232b649294b2ba14e033407d8d30869b0a5401e821326a60c32133d3af1c8226020bbc0630b8e075c2d0826702ee29741a692b9016e27744dbca4d140e295452f8a37073e1aac6a686170eee07ec10080872a562ddc9ff40a1857a27743bd896b1162028452f439f949a281c52f86ab0eee3c24a09434d80c6171c0bb8a5d04ce14bc293855d014a02a4038839f0f961f648d083bd069a0f021cfc267073e14bca0385cf136e002c31484970ed612cc67049b7873e14bc03185c70a4e15740368267001a189c4db876a82ef018c52e80630b8e0e7c13393ad27fa15746088403256e1f2c3e787d30ba2173c595800d007a2b6c0b98177057a27cc13c827b13ba1dec1a98975103e51da595c0630b8e0e7c13393ad27fa157460892b908164adc3e587cf0fa617442e781d700b2032c01e876b16be00b430687b7047a090c13c819f149a281c75d89f30d5619f45958a6c982314bc038806d280253aa133c39f0ba2173c0318fa114ba099c7068eeb0806102c95c9149019a00b40068295032600f410993530c524dbc3308c110619099e0318fa103ae171c7e087d90f961d9c3b2839f0a5e149c2ae80a9014a173c21a91a1077a0f0418b8ab91a4a0a241328267285605ec8e0c17d1615468615e8a5f293e27ca7e0c39f1f422ae48e3852f00c6171c293855d00da029c03880a903ae173c21a85d106fa0034a008d2507be121c5508803005a1b4c3ef8195050a3f040f54d258a5e149c2ae806d001a50046924fa1873e171c70b8063256e1f2c8e38fa11dd6100c3474fa18a5e149c2ae807100da2e8c006439f873e17440eb80631f420f8495c91a11bee32743e591af8f5e1ecc6a88c88a34329ac96491a0993b327487a94e91c1d3e861cf806303ae29ac7d0935714ba1ddc98989dc9f430e7c0318df71dd329744ee941b13e5) (q (ReplayFast.packedGroup 6 0x15410484090fae4c12104c055140210243eb92c10412018c2ba8ba30a5615cc88b91a508ba116c68e92070072009c06b80070d2229ac3bb896905d206fc546910b29dd1a4650082090ae634743eb8ba30d21290635d86232a9d280602a82092095238e16e8dd891c30df4a4248cd8e8e42523ebc2090fae015420488cc8faf018c3eb8a5c919b15d456480cd21f51f5e1048575019a15cc564805500c643ec1f093851a3a508426d91ad14d61f5c9ab91aa8faf018c2b98055159215d406690fb28424e1468e84db235a29ac14a868307c20a4455582bd0f6e1de438491528413018c1048a5c898f04d416090d8843f188c8d94209843e015420484c70412131626287cda7f2297a104c21f00aa10242978f2d0a963d442bc8ab9098e1f34367806306fa1f5c10482972726084e18b84c4841310241e38265042608242978f2d0a9643ec880800d01ee0ee45fb86c905d51f5e031880300aa10242978f2d0a963d441be83c704e21f7c55d80fb1fad1f363b886bb232d09fe35d8bf5243a05a413f44c780aa087c20493ad0a5e0174796854b146e26ac4f98c1905aa04d44b9885321b10f1e5d287d684ff1aec311921d24ee06d4746421f80c629742e885cf007a09fc138875500aa1f3c3e687db0e6a10e403185150abe0f1c5d2821e878f018c13f875514d64b2402a87cf0f9a0f1c1f08be326ae40821e3c27f0eaa01543e787cd0e6a10e403185150abe238410fca6b2592087c3bb936112d625c42548943149a19e41e383f5119a238c50084c708fd28064a48b5526ae1b94a188a5e91c309fc13880550fb61f5e293852f0a963d4489547cd8f5e1ecc220824b0e5d1cb63b88fbf17fd177e3b885de84ff17442e7827f00791b3e1ec8e14894712a425185e48bbf1b0c0da8c050c5e1a6227eca590c22291a1a6c42b07bd09fe13f8055069a497c27e83e1080a4b0495c852b00b2032c22d844b08ba00b42ef93048d0718348d992c88bbf018c6fb916f25160ba44b5896912662a3429486830bbe18348d98d228d071c243db87af062e090c123823d0fa63bcc13c81f5033e4a744cb45df8c8e29ac871869a8a5334fc51f44fd8012173c2979407092e12cc9828df707bb350c3db434d84fe174402a8063069a0f841fd92c1257200342958e0f21ea112c6a891ad0f6e4b245359360869b173c02a829109fa09fc03185270a5e43ec2a5940701f635441ee849707b21edc0059357069a29ac3bb896b07960a643b587cb0fb214a414490168a535354a0e43cb8d9e446a1a6c77119cd0a46014840521f509fe2e885cf007a0df4031829114d614a41a687cb079649e413f80d515750f2e02a8029080a43ec29780d500ba2aec3bb831711c10d3629482910bbe50e413fc0550b9e174493c834d001a0fec0318a6b259209fc9ab837d087214bc87d805d01ee03343bb8579127225ac23981f704ca24cc4a483b9056a1ba45258a3514822964929889910820a8c11983ca8bbf0a4402a8405005250e487d452980c60a4413f935706fa015440187df0ece14a45958fd68a5329ac06a80cd21f60f848d5429184fe0df42e885cf00aa018c3b88da910061cb4294849724f20a42294c8030056101481a93b5001a0a5c06a8ba5272609b413283170762177c15e93570a5218343414529857a09b469a8d390d4614a439cc05d11811cb61fd842b0c5a1a841ef826d16d909fe13f805516421edc18b8aab0682101487d852f24be01749458de522dd177e36181ec84ff1cac6a885d10b9e015413f8441092e2aac148d1490521110620284b31f9215e213fc00907f643ea0ebc3790ea21f8a068cffb287d015602a806314b901562ef8055088209fc04e857503ae1cb40078739226e034439080a500191ce602a8a89286609fc22085730e5a15d42ef81d7289a0154544848b013a297c52686350eee25ac5aa86250fae47a22efc44104fe01545448573091613ec2ba85df022e180c2a394928bbf11042ef872da67a01522efd3eb1cc90c9e31a8a4c84ff09fc39681d708820c9c39c8a5f140e1cd400785df13b91d6e5868a308bbf18d43bb897111be25a45d7894312d62d5451b93af1d762e145868f911bd6183452185df17b10c9e13f87cd0eb61cb40eb8441064e0154526803d06f61f943b28a5f0c6a1ddc4b58b5512ca27724dbcbad121d25966f587090dfe02742ba848b281d1f3654480548eb7281c0eb844104fe01543ad8a4d0c6a1ddc4b8894312d62d543e68735001e25944ee8deb0e1202742b985750916031c068802d001a02945868a4292cb09fc3968a5e8f9b0c9c02a93a50eb709fc396806310060c9c22091830fc51cb60eb8441001e01542ba85730eb6122c06394e5005a2a2c3db80a5062e3e0c262c2bd108109fe2208055118e13141bb83391ad609fa262c0550882231c23b832700c6200c02a84c50e9e4efa262c0550882231c23b80631a2e1f8c3b2837f12ca00f223bc72528590c9e262844100aa11dc5d187390c6a1ddc4b58b551e22093c52f8a3713ba4ebc2d785ab064e0c8c6f5859514f21cb458544c5940e1ce422080551e2200dc2628e6488ef018c0eb87390c6a1ddc4b58b5508820154788800f0ea200dc3ad88030fba1f8c3b293470e1211dc52f475b9cca4fac2058eed1a9d1106031844114b91b4e30c952a88831ce431a85d10b9e) (ReplayFast.packedGroup 6 0x1dc4959862b14fd05d60ba8a6283db1dc46fd4151803207ba068ce450ef5018e16691ba80ab03442e380550aea150c03180510a55018e10480d10b8e15d402a8f97289a2a2404e8151007a487c95980d10b8e51341048a8926ce01540318f9714ba29ac2b9848b013a490402e82bd0ef225ac44c87cd2891054601b875104260034319820a81a303440f68209229607b4a71815081a3018c06883e100aa102413381ed074a08240a88a5d14d610143a884550eca293422687090bbe290a226cdd50ae90e9602a8405081208243b892b30c561d24544921f0899099e0f68151000e0154068840907c208240318575174653946f6925f074a01640288ab30a561174133445b8d662712226cb9114fe2fe435041ed81a2015420482090b9e05442e8803d1e221134031845b03da29ac52e85a10ea2001c5bc837914861ddc5bc896b149a24cc2af860f192a0af41f085df0c1e457c11a817d0eee25c44a1896b13ba25cc4938899049e10e428a8189138a0a24262819f08de19ec33e84ad1b3e1674267812f1355131620283fb21da07bca0586f083db173c2e8803d0ea207b222dc05524be0542226c2090b9e05442e8803d0ea23c4400380d100aa018c624925f03da11342048a6b07c20af49aa84ff12d61c2444c87b7013e0c5c133845d1dbd099e53582e904ce113651c89df135a27d41a98c3e84cf1e7c15e84ff0e121edc18b925121821a4448b41ed80aa1dc43158ab300a614ac225845b0d2d054610482671bae018c02a80d104ce113420283fb041207b40a89367001a48ac0138a5d0d0a01cc262468584120154068815126ce099c22680630d091316202922b001e102453583e10eee25ac4b8893316aa250c52684c50e6a462c0cf93dd0d9e1bc622e852a8d9f063c0f781f105160ba2342c00f081229ac1f0854b07b6006452e8c6512d624cc5268a430c1e3c2c32544c58c66224c384925313ae25945234151898a07b4031805501a21024133844d14d610141fd83e104124a340068633007a4a043a8845504161c045518767005a05443848245049205ec52e84ff286a2e4417583b8898b01540688405179600b4031840903da099c2268a6b07f60f84104928d001a18cc01e8a5d287e319415e870912d624cc526925313ae40bc52341ed80c60154068840904ce113420283fb041224042ba8ba3098a034c063800d001e00b454586330f6e503c18b8243048e1f243b581730d0a0ba40f68b4e8d231ddc4b5896911322a3414f85290312265c61e89b48d0b102453591a500ba4dc44608a5c898b099c5d1857501a2113402a840508120f841048063098a03345e580f50f6e1c245358a5d09ff1ddc4b5896912662a34294925309b7269c4f78c3d13b11316016847701ad113602a840507f610241048771256618ac3a48a89243e29fc5fc868484cf018c10480d107c2015420483fb089a13141338a6b0ba2173c55c8751001a50443848a5d0eee25ac4998a4d24a6275c52382bd205d13160318055041203441fd844d081229ac2e885cf07c2312413384c50d9e0ba426d852b08ba13fc8648b4e89ff0f842048a6b09b614ac3cf83fb0de22a2c92144db80ba440434884db0f6e1c2427f46f187f610241f0852508ba29ac1748a5d007a1ddc4b48a8d12d6226415e8155001a085431994110e0e1c242b880fd062e0a7c0be8be1122e14a42ef94368d9f018c06884c50412099c624805508120fec2268a6b07c2027c22d87090a56017434884db09ff13fc2efcc110eed136e4a989ee898b015410483fb0ba2173c5e58a8b0f5e1f3c921444d8ba2173c3b887490d0a2ae4006844d0e5911be3bb896b12d22d5454693af135e0b5494e4455a11e1f92109c0371e22035a068c0d120960152105c029004e2fec39984932485034655c85df0fae14bca0386cf23d60824245849308aa17442e7805500c61d4410587650f961f64109846f00de0344016446f8a5e0174293854b21f6440400680f728221c241e5801b05d611ac1de86a314ba0af4a0e902f120a27321e5c6c92509084e10587d90f961d9410487510bbe1f5c29794070d9e47ac245849300ba0154293854b08aa17442e785a100c629ac1e588a309b601bc1448e27005a0efc125943e841708243a887d70a5e501c249805d00aa149c2a5806308aa17442e7820b0c4a1dac029800d28221c242628a00841708243a885df0fae14bca0386cf23d6122c249805d00aa149c2a5806308aa17442e785a114d60f2c451806f00a6389c016876b04161bc452e8a4d050a11bc1bc827904264572451c5270a9614bc7a890fb114600322efcab90fae17442ef4a0193be298c7f089ac9147009c4af94108bbf08243a4862b0ee2015403185270a5e2acc13f940700a6124c00685df02e634e23ebc5d10b9e422410444558ba2173c104805500c6149c297854b04ce501c249845518921f5c31294eb01f63d223ebc05d1892168453584db89b613fe51c89df13ea228c4d644db89fe11be3bb897310a625a45d78a8d12d6226415e94b5283e506c86d899b1c6210944ac8c67084651bc95f44558ee22acc3a48053001a00f434284550e59082602a80630412171c2a185751f2e51342b9872b0fae347404f803909ee136c300860308de1fc4078814f00324b923ebc20927a20152348d12513d908260318a5d1402))) (q (q (ReplayFast.packedGroup 6 0x25652e8c1b03d20084315805718921d4478885a112d625a45aa8baf1116105c875826d0e021c2483990591475015e02a8057012a16840108f11075a293450c8a3713e627746e78a5f20ba0b0c8f2409580423c4402a8057075a02543518a6b04f3353c0be8f49062e06c615e8d46812b07a402b89f3036201542d0824f00423c441d6877712d22ebc04a8a8d149a373c21284232475082e5198425084648f20d8c0550b420084788820b0759025698b89cd13b214e429d82c3010e02247f9861b24b1015e52e80210c561dc402b877b0eee1a8c76b8e4480af008402a8f110b4225a45468baf13e6277439b841721d6067c6e782c30559008602a8057004201e43f78b60804329740d8805500ae0e2c12785a104f210e40f48363146e295496e8a4d073a240c491896b1df2222c2f485e50ef610940818095102a3d5c4798020873b140c4ae436380ae01540d893ad065329ac9f742878fd62c4213cc1b100aa168450c8a07149a1aac64b41b194ba07a41438c1b00ae44443aa87710ba2173c2d0805512d625a45aa8baf1116105c0d8832908e21834311827926ae0d8a194d1110d764d5c1948363a5ae1e8a194c4fd04f10a1e0f48057222201542d08c1b12e6249c4b48baf12d62cdc51b8a5f0b2205d485940938206024c7ab427f879a274213cd25d0eee51744b442139436285c5098dcb1439015e02a805700f2066413c827f0d462954521861113ba27cc993821284ff015c13c8055033201e450c932714aa27cc52189dd0c2209fc35f8a5514861844109c7550b42084a13fca0707e24e2476992d70e1230ba13cc05500f21d543b685cf0d72188c74b8699036a06dc74693030ed6301402c926284cf140c4538bb310be0ab4445860d17a9084e1a982b71a321d8c20b88ad17a21a6a0fdc6c11eb507b628782c3050e333a0f4c0551431079e83e89d480af297402b81e594aa27cc5268a6d01af25ac30b8055295102c63bb8969175e2a344b8894312d62cdc49992c9049e286451b932714aa27cc5218a4d2a1a339458c869f183e420c41a405794ba07943aa877101ae01542e885cf0b42079c35d921d0c46067c0da81b708e20af417380d1180a25a45468baf04fe1dac227844b00a6015c15680b127020d4c61841e7a64e29544f98a4314da184482341e581ae079c0f28a5c83cf1dc42e885cf0d762a946028297043d07961be87550ee2035c02a85d10b9e16840f286a3154a30145d2826d0d36105c4f9873718ea29b20f2c0550eaa035c21c824f0b421ddc4b5896912e624cc59b8899175e249c50c8a37264e29544f98a430e6e3394a9382cf0d3e105c2f581d9036227120ecc18921ba146c1ce41b18d86359206bc0550362035c1d6832706c505d65038d370e6d03a65038a991485035e2e787710ba21d540d8805501d2200c3ef835104e64dc40ec8623254a1a6435086a308620f640048579280e023c05b80d701e2338c0ba8a5d1fa628dc8298b551eea1e8467c41d9a6ae27740ec868303ca28e453191f9143507968179259143907663b88cbf0ed20a646648009086103a62e787710ba21d540d881d901d21f4c13991af0d7a188c3d992a70ed64dfc21883d90af107663aa85cf0ee2174465f8f5b03b2188c34b93031d1907662e78f5b0ba2015400f855705ce0764899844883b3054c07c94e881d3173c3b885d1197e06c40748e0d0c4653ac3b580290532002402c8c5481d3173c3b885d1197e1d540d880550daa06d40ec80e9036a1dac7df862d0f6e350c24b857901960d1c14283f881d31b540da87550b421c246a88ffd01d209e411f822081d31b54351855703ce07a489980e913be27d450d8abd135903a63bb82bd12d625a44998b37151a2ebc4f985292702295470283192426230428d80e883b31da4350843107b200242bc8cf521ea53a20d8c5a100aa06c43aa81d88363168402a81b10ee2076650c8a5d13e629b44b589690a062ebc526895d12f906c602a85a103da06c406a829727260c5c52e832704cd06c61be87df03da07940ec81ed06fa1f7c4018e1700aa1684306876928022974535877712d625a44998baf295e28640fd8aab0f5a084ca7b81b10ae22b9c006421387ae10420fdc7b70e122a6450341d9900607ec2bc92630ed60df40ec8055049e168414a800d090e2aac01692750e5e036c3318a5d13e605f415e877b12d625a44b98899151a2ebc4938213053e0a8c194805d01fa2864841812b0a063d4c6a28a9c83f7173c21a880300aa15c4066876b052a0c0400687b707be2d7c35a41ed83ca0df42e781ed00122e94218826d0d3507b62e785d1197e07947ad801f06fa1f7c40180550aae00347df81ed1aea4c0c2bc808f18d21d5c22441e580aa079452e89f325ba07ea0f2c1e50ee21f2c93986cc83cb17442e781e5197e0a5456d86cc83cb1a8c70b80550b42079404f9275097606c42b8800d052e4e4c18b8a5d04cf1ddc4b48baf13e60b3c50c826700f63be2133c73900b5084e5198a110d1627fa0f2c37d0fbe1eb40f280d51b7907961be87df0f5a0154006826716be084c366802b03b2091447084150ae20792133c6a306fa01542d08d51019a19442bc831107b209b43508a5d0eee25a45d78eda84271a8c02a85a116be00b43668f6109723efc1ef841714ba082e3bb8969175e1cda104c0370076) (ReplayFast.packedGroup 6 0x15414e81ed0e6a1eec2af89f3016206b43bb8969175e2a344b8894313b2273404b8851018648ea0f6c0550eee25c44a187490e6a274450a8a131cfe19e421282671892279a0adc29d008e005401081e902b6003c0f6862513f507b60238c4913e6157c3dd8055053a011c62481ec835b06b452640b18eee25a454680b11465056e02381e900420ca414e809d06a231244f9862b0ee20b0c3bd8969151a056c34c819f2209056e161877b12d22ebc546862b0ee2157c51b89dd1a760abc0cf80870d42105c218888b0d86056c0d289c48653011c62489f30abe1eec02a829d008e008462492b3001e1f943b28015143227ec0f6ca6b0eee25a45468a4d016227740d6c2c30eee25a45d78097151a030c1568267035a19dc0f6888a81870d4c06140b193d6035c05882c3035a0ab214ec047004200548c08f80808f011c52e429394aa4d5c521861123f1011e02381e9146e295415e85910a061dec606896b16aa1e8c78680670e221c4c92c882d0c3a3e72023c04714bd07764168c1f101a07640438fb8808f015402381dd275a0a1c19483ac83bb29740ee8a5484b30af492c4227a2261dea0eeca71008e054e526937903d1025e2128152808f00843b880470fd61f8443b9214808f025c02a855f143229744ee89f314aa373c161877b24b225ac4b489750c3a187c59b88b1151a207c1579039010e203442d804726f5076641a8807010e24aa0a9c5ab1115025e0108771002a0154149835106fe076493987d124ee07741738153143228dc4f980971355054e00f85572266054c07b8ac9011e17f20eec6bd03b9076602a801505260d441bf829d143210e41138a3714ba27cc52a8a43138a4d441618fb1097a25ac4ba8b37103e40e43598fb112d624cc6198973124e25a454688990d3e44140ec81a50bdd089e3b8801500420154361803d04b210b41a5822717510a7602a829306a228644f98a3714ba29549938a43140e0af430883f10d622f945368cdf179a06240c5829d12e2163c5ba88df0bc64aa4223434b8c5e06cc3fd431b94ba116c52142938ee200843f28753004200546ab420994ba290c3588a0683f728445408a30802b008402a801500f21d543b6922304e60d8c01d81fb0412403c87541fb8076015400a80790eaa008491182730eda00dc0cc8363012a34449ab837908d215d405b81fb0d7e29fc3068271052628641788e6914bd0bc68fc89f685274c5c4f092bd23ed09c613889d483f700dc01d875524461db43ee8d1106f207ec8ab801f0f1e3f445bc4271947628d44f58a310e1639a2113c34b23d6089c2ad846681af27541a989ea802b297402a801501ae093e50c8a5f146e38b44ee40d783d23c4406b8213949a2954105c39d1cad073e2d7904c81af0054010910c809b28744e889e7063a0b0c536821312d618ac7a14015809a00549d689f2802b005402a81cf075a0134535877713e6312406b41cf804201344f9837d0fd60cf43f08767119901361c5801500aa0084026800f075a073c10581e481af295406b8a4c841700dc01d87510c4a1c746dc943f251e48fa0e7c1e9002a015402683ad0a06093c3dd855f14d61ddc4b48a8d175e02c452689dd058634ec0f681cf0a7107b62d58353247a000c0ad40c385864e82058c5030eee25a45d78a8d12e2250c51989d51462082c307853907222c6448f404d94ba0df41c58015004202c41498271174a50040268a4d0c6a1ab40f689c4809b02c41be802107160a4c1388ba528021cd40f48f1105da0054127855f0eee25ac4b88975166e250c1788a4d10a228dc52a85af0b56185c9968ca32a1a20bc33c8a0710ba14dc0f680c3009a3b144e242f1802a07a4281877712d22ebc5468971128602c4010838b05261cd4127853b0a7229348418d7313110a4e939837d00761f943b28767159223341a087ad067e1d1ca4b8b030cca00340b48f3903220a4a058c01514d63c441c580550161099e161877f12e225a44a18a8d10a248f2113d1eb254507b636484f8839f108c21281ed15aa14ea00ad11113e61dc43aa8021244609cc6ad836303d228dc1338a5d0b5616bc1a8824f0abe005401f815b8b5616bc161877b12d625a44ba8b3711622a3440f9039105e20d442e80c113ba0ab40e7815b183d073e18d8399044e0bc20adc77b12d6226459b80230b1e0f9c0ad8c22802b00ec3b8875504e60d44334824f006e3efc00686a114fe056465f84170d4610e41c8877712ea207c4b48a8d12e2220c4b58b370586021c0419039006a29e441c887d104e005415681af039e3b841f343638c5a1004350426783d2008491182730eaa1dc402a803b04ce002404a836314b90e963088d1886c71d543b882c30ef625ac4b48baf1116105c87593352951099e281922304e61d543b8803700763efc3508a7f082e1a8c29c886f12e6390a04ac62324f9015e35c862308e1008655c83a500aa16840108f1100ae01e404a8f990fde1f9c0f489dd13e6015403c876d06c61d4496b89c51b9e2d9415f826713010e96010805700aa01e404a8f990fce297a1b1c62b0d823b5a04ac05500f218ac3b687510ba2173c139826f14fe43ac38386bf2409015e0f480211e22015404a83ad00ae31242d08a370716093c52f8c1b012716444b5896912e62ddc59b8baf124e3404631888b1df217942f484c10125)) (q (ReplayFast.packedGroup 6 0x3a9a27ac54d1fbd09f60e78087101a20e41ac81a504fa432c81f882c898b366c5168a3b0afa287225dc2bd0d62446223fd01d0c3a1c62237cfc30e3211a630f890e88cf0cb48ed445d8ede1b043cb445b8aaa15345038ac314311156442849685df0bbcaa1444d824a0fe2223c1f303e20a2c0cd444188560ff42354415805a2d7c6ac44118c5a0d321efc76907bd100650e8a2d0afa2f5a1fcc5d5001e17621f3c1471b8d0f367368980810b003c04243ad8a060eb428f43c7945242d451b43ad9b3615f4516439d85aa017c15143999266456c0c1869f16aa18446878c3717ba0cd4487882d1d0a1672198c7af096e182a14ec4d909ca182213cca2f0a1609e213fc7f30f5d09e62ee8a2f1c7a160465d4241835e21e443e8809006a14342d584210a71084e3b786230d721fec04a420b859a0d7466a81e9914e08c20f2c1730ece1da43fd86990e9a1bb40adcf590079054e3e787d10251041607d8b5e802b005452e4055833e1a6a00ac055002a297c0828e89123a28dc0078a6114aa16845978baf1ada1efc6d2873d0e7e205441c88db0e6e534c0a9861d084d054e5d7932729a614ec7b9861f1fed041600a805514be247451b800f14c229541c585a1057a04143518b27123a003ca2790450f860cf496d862306a22d7c0668311061e1d9c14a8d351b65041615e800f19d61de44b5896911322cbca278e011b4a4b6c1c98b5f116e036c06692b90a5e210402e833704660a8a081c10502060aba02aca5d14be015400a81010fee167a02ac0550203290c52a861104b2286202ac015148601543588a07057a003c53085a1164e003ca2787c325b60d44220872f047e2ccc1e383fb154d015652a800f14c21684308800f0abe1ddc4b5896912662524597944f1c021efc6a592db0e7a1cfc3848a790c92381444488e508fe1ba40ae8229040501361b794d8802b16840078a6114ba27cc1618c58801f040402a800f00f200543f685c705e206649bb8cb320661db47ff81530d7201320a9c055002a171c0078079020240cc0cc87ed05e20e049bb8cb30eda1f7439a935704f211cc99d4101801e00542e387ed00aa01e480a82f1200901368cb857a801f297400780150b8e375c0078101009a00542e381d70272015450c8a4d007a428c1bd8145226e054c12081fb057a4d34521404d801e040414e80150b8e04e49468055143227cc526804d13b9054e122824b077d04e63b88d068203003c00a85c71bae015400a87e90fe2003c946810113ba297c50c8a4d13e601366e782c30ef625ac4b4833116aa22c45468baf16ca3cf42cc804c8203003c00a87f10fd24a342e392b30e9218ac1a889dd14be056c4f940478202037409c400f94ba295400a85c703ca084c0a98047202a003ca7c8055149a4c9c30b94a9114a240c4b582bd002a1df453586ad0c6a271427b93d3005a0a2c0ca91471356020c158866f0a7907960a98047202a0792023ca5504fe011c0a981e904150d8e8dc8998841701541058c470079082e4f3820b13dd09fe0f48015008e1dc44f990a3007907a60f48055071609fa0f4c29d00aa054c10980150b8e1dc43f0835114da25ac4ee8b55116252a418e81e922cd084e1098a5486534a2ca9242138426054c00a85c7065227cc1bb94df0fc5084e023805502a6084c536896b264e257452642b38e221c4c41642138f0a084a0a9ca55002a1fc44f9829d02a60b0c00a805513ba0c743f8877b1b9a25ac45889dd2952373c0f4c6df05e5054e52a80150fe227cc161815314aa0af4023832900723e6c6f4862f02b20a740f485030ea600542e387710fca0d4425e87f10bba1eec2af877b12d625a459b8b55151a2ebc4f982b306620224043836324ee281c8b992d9105a307c406883f0b863dca1b1c79f26ae2a0a159d05b17aa0aca194c0470f0a00f2109d0150079011e52e8047002a171c02a82f104250a7614e8a5e85e31dc43aa87dc853b548400a4047808e297213fca4d14aa29bc4b582718c2e52a2023c055008e084e1098a1883f71d94130404d8a06496430c861b03ba00c427a404780aa00543f487f10076171c3b88d5b0eaa488c1a8827306c602549ab80471436295c4ef8a6313ea291428191670c22401a023c04d0a064d5c52f8ecb267237344c094290586217c30889ec80431a8c34d401580aa011c0cc8015004201e40fd92b30eda1d243ee87ef186a0e020e1c1c3220907ee02a804700f21db414e81fb0d72465c010857283f7011c0108055053a0e740fd83291e0206642ba80b726ae09c417889e684e34d5c3b6827121c20e62138c27104fe0eb47348d90875b275c4f08e2923f10e76023805500f20ca401091548733297ca818a4285e327ac4f889ed0c220bc2149c61123ed07ee14e805525ba286414981fa87230f6421842938526297a194c329008e015403c8015004221dc01e43298652011c02a8199002a3422194c0470eda015403c801500422f9c3f2429d80423f74023427994864c9c52a861112961b920fdca35146207ec28186112711099e4e88d7b214a484a127c8b126f507b69c5932a81af035c1574047808e29720d6cb371132474c28e404780aa0a74023824e82b729b47a1896a816305c40dc4047808e02c40108dd6818705f46b740b1808e008414e815b0e92003c13c80471892011c0ad874914d6) (ReplayFast.packedGroup 6 0xb344da4d099a5a26620a7c6051a12053a6e0c9a1133a2bec4d24dbd93ee26bc51d8a1d29e627826dcc9e7133639f44f44da98e9e50ca6ccccd91581364631492aa9b1f269c5128ebd146511ee23d926e9adf3e6409c812715aa0fe26b2c5451f9a1e626aec41f1fea303a6acc9bb0b6e272a6abc35318f527f63b0850b13fa26ec4d08f231449351e2858a2e9a7f53ec50f4d3d8a1605ba5c4d5270e3506b61f9818911ae39dc15181ad00c221fc5c4427d9d4a09f248fc57d123d34e6742882c9a63288c4fe89bb134251f45074d278afa4e22692c8a7261d044608885790aea137424b862d1a4d0d8e1b189d080ab105c02a4d1f8fbe049c3ee4d178b6e289268ac5b71445343e3b687ef2339342601492109a0f532c3f04d058806199267cc61b121d31f604182c518ce31f47554cf78fe63ab2673c76d0fce13ba671c12707f1332e0058af88f97172c665440d8c463a343b7879705ca3bfc3e5840d085e4c0a670c7e719bf3a1c3ef944719af13941fc4cd18fea2d6a666c3d30f9509a61de83c304d20a32665c5cd007918be005862f1d4d332687c84df0e01331e5bf8e8c970f1fec34e8ea726062e1a5c4c6a9105a2e2480445f18d7217c458f4b159356020c58a4cc19be233f44f443e990120fa44054cbf8e021c1c259849499770b8459f4cb3926e12c417e8f8299570d442e34b1794c214ec9f08b1697df281c6958a4291d327cc51483eb14c1047e189830d023e0e1a25fd4dd0bca02fc25f88e887d7461448f85d1131e263447883eb010e2ecc1f88bee85b321bc85a41ad966e0b64631870919ae06b216cc933166e0b62653ca4d20f22952651c5a71955325e2a2909f0a563c94a044c899d762e62643d0191df1320e52989f9139634f44f14c75a2d24542634c21929390da63a183690f81316630c8ec698ab442c01b90c8988f10241e54c3f990600f261ac375061930ce3a590c2985f1a643fd875c9823184452a4c0d92d22ebc9d848219362208450f4c0594ca26b451589df17ff16dc2858cca97f315742984bf7981635f2063c0c70af12f8e2c38c1697c305342a888e297b328a44d58a3714be2f562d181350b02329a5e8c7f116c12efe7c185731eb20fe41c684b91c452ea62d38da516964452299cb2f151a38042998eaa974b162c3d44b15a16e2c5485e4ba38306000486d829f01d639ea5cdc9f9001e27a25c1c6b10eed1b7636e85669703003c5c087010dfe48dc01592309703003c38f8721246248dc3834b758b6e37025b6c7670f312d2e3df82630f852d263608d2c96571b1c6cc4b199112202405e811c96071b245cf4b018a16116257bc76d21461fb45f88ae7807a172c8f04adf8f761fb48794adb940e26ac6c589c4939f14543f987b3062e437c8dc88a1139e153c5a68adb00f227bc4f4860f0a0a1d8a4e7d0df0fe61ecc18b83212372227c5a08897151a019456f89cf187a279256fc51507e24c9c2904adb8fe61ecc18b8859112e2a343f9854f169a0b3419090df15be1b2c3ca879d287a2b6a56fc09105ca1e643b6866f15892b6e3f983210ede2b6c03c85eb21be1db433787af0e3a243c452895929fa26aa56dc78b0fe60c8486f8fcd0a561ecc3d780711911275e4f68ef513ad2b56a6787df09ca1f82561c50b19752af625c85269573149c29584b914d12a9600c919a954738dc2364a998e221e8a548c4a30a392a265d38741099a19fa540d06309e6431441c41cd8e3a18947b341a392d22a340d482c712e2250c356867b05620ab408786190cfe068c5d7888319a2020c0438ff3100e3e8c0e64a6d8ee2285e35e86230d3928060c18e85121d27ee122828e932320ac3e087bf06da16c441a49899cbe25f67ab85e892cb331c4b443558efa093e30b9046825b333463a8b80822b02ec09683550b720204127811492a7345433f494ba17a16dc682491f8a0a321c8c2491783520ae40418fbb11c331f415848db86ba0adc23348cda5764a4a451d16104964392449c7350d3521466d88f50907f009c1088b82907b1d943909218902b143430e890e8fb33a3c6808f8d1e662efc41a47d78a8e3c923eaca1f0b22299a3e9c9e50a2a17744ce87d3001e1f9c4fe8a0b1f663fa45cd8c088fa728344f285150bba267441e807713fa14142be85a720251f3e84283b88f971dbc3118e97248a1a722fecdb1029a347a2b6c9b10bfa27e223fc7f90a9e2c12237cb55166e141484d87a30a3a08dc07584ab183e0094469894f0ada1f2c237847f121d1f2e00190248adb2cdc282851d07c611be59b851d09563c5c23788068993000c021856d1e1e132424047c989722d123c7ce0d2a111e1609280b28eaf453c5c247478a8a14aa39cccc5134907fe0ff82f28d9f26bc36789f68e5b40347de88851fc51bc67158a668d9f299c97b86b58d6a2ee2366cbbd0d6b263c4538cd48d2316b45cb8b1511151a165cd8b648cfb16dc44546799982003c2f54677931a449a337cfd919ee5062328ce1114cd17f66ca89e28bdf0d744f445eb8a0635722f1ccf70559177e8dd87d520d117567ea91e7061d17465dc835d1322263a2e7c5e9146d171e55585c3954e0c3a29bc9dd1356513c4c7889b0a6e27ca2d5c5ab13d516be92595568b570d74a5f459f852a2bda2adc98f1916546a29bc2cd1d85146e2a6914c89ff15146c044f982d2)))) (q (q (ReplayFast.packedGroup 6 0xa1435186cb013e003ca848a3705334b2453093e1140e1d5c526428580c60a141718299007e003c14282e313560b7c9ab86cf01060d144f9428580c601cc142803f001e0d2c2a4879d0ffe149c295840525720fec53480511ea200341458019031f063c0fa434b801e00fc51b935714c24f842d68eaf140e263c5d9834b0a9a149c1f08a43240229321a5c9ab1d7638c21a2ccfd05810a1603185450f3a018ca8492b9007e003c3fc87470a8a4d5c7a88a5f050a15cc2d08a61051f492ca478bc0850b3e0c68e84d300323b32135c2b713e506ee01f8a5e833725ec59792f3289d01ce03183450ede1b042a48111003a01cc16f819b033e00fc52f800f14c206ec2a28a370a8a26ac007929d114a229c5aa898f1b4a2954979882b0f7d066e317844680e7018c08883450a921514360876f007e0d2c317801d04d607bc6c192510336009c1428ea70d3a00241e980730a5d0a167df8b9516f109ae142828f007609ac64f85f6850b22fc0078285048630bc3b4811f16f10d2e1a280630222067c007803f0a8a1b3c8638365069627e44f8899b13d616b404190a9056220ac453898f1a950d2e2a2803f001e0eec45288a716aa263c196834b0f4a2ee41ae927b0e164b521ddc2b1204e13d21b2c00f007e15141b28a67069613d48cc43659612266c4f5808318a2323c158434b93f21944541434580c61b043b7879520f60b7c01f8111001e1ffc14cc74705271184a8441118a9a0356171907a80c7018c171807901aa154c83d4063822200fc9ab800f00ee297c50c89ab00ca27cc03189dc8223003c03b803f068a1fe4149829909fa04444d742998532515a1a2cb5d00f10a661498a430c224ea41918999257a4c5c1dd4111a5ee0442149d3570532296c51e8a490cf2299c3ea829285334bcca27898d16aa4ce427e89af02234eec5c740d5801e01dc530800f079501662e88a60807f00fc03c876f001e01dc06a80590fe6154c58f879905c246ba02cc00f007e01dc4ee803f00b2003c1b28a6080b3035401f807907ae37643fa876f001e01dc311834b0ed60a6402c8579068a04421ebc00f007e01dc98d43cb93ba0d965218a5525e64c9c47f42c1801e298206ac2c101aa1fcc01f800f00ee31021a2c4b307b9035606a8009007e01e43b787af068a1ae43118bfd16be11541b24345858200fc0078077235d0b0601f80790ede003c03b8bf3238a1fd43848d510f66240418b8b4515c212e425b85791eb233d405b876b16ba0d145ae894717da2adc3068b5d05810d1663690d70bb10b065f688b5068a0d9c6a988b3126a229c51f81890c91035601f80791f7e03543b7800f00ee4fa401f807901aa0b047df8365807e01e435c876f0af23d642b980f50c9e1ecc3f983f886971ae43b7800b1b2206441a581b312260f2c914844f0eba17dc0f742c181aa0b046a88d210f6d0b0606a803f00f21dbc007807719ea3ca406a800f007e01dc67a8e6e81ab003c01f80790ede0d9406a82c10f6e01dc8e28d4286cb003c01f807900ee1b049c842c1807e01e43b7800f09660354360803f001e0a4603b939081ab03548068fbd08a9035626f875d29e200dc7df8d74807f003c06a8ee70fe600fc293852f0a9a1e342a48783280e11cc16087b70e120a445af806f263a16842eb87b90e5a29849f090451d3e2632148c0d5007e14bca0382c10f6e12cc293854d1ea20a446f442c1807e149c2a680d50a5e3b9c3c687f50f5a05cc33394071ea237a46a18291a00252da0b9c0fb151d00fe1eb80d51dce1fcc3fa800f25824ae429580b70a9a1e343c885490f06007401f829102e603d41a38247048607d41604173801e4ae41488403003a02dc3db865516be19743b580cb001a05cc0f882c194c241ac9f08cdc807f035477392c10a561e0c2a492b91f063d642b98c9d01aa4b0429585491f0615cc77387f31eb20fe427084e50fea003c25e85a1257215343c1878d016e0f5c3278dfb0caa3ef43db803f062e0b0452d8a3513b63ad44d442c1801e19bc2ad89e30ada26c41b282c1010633ec459455b9be626344588d5313b90f5e06a8f6f1dcd0a46201840b0c463a9c17e876b02e6519a06ad0ab13e6295457287f3001e29846f68a430c220a44477878d0a921e0c06a92f31bd214bc95c8f8301a615cc2eb83f90f7213846f28a4d27c23aec82291f10ab50a462a6852b00da37b45218611001e298457287f325e60f5c5919045149a4f844c7898d126a322c4a48b0d140e0a4455587b70e12326c37289c508e654542b943d7801e298457287f325e6153429392b901a614ac038806d07c237b452190ab001a4e141e283d707fe2aa42eb83f915561c246d984bd1be6492c08f898f056e1d9c49a88a71c0a333c351864f149937b66f6854d1593149c2958071159137b657287f3001e26ac35aca6125e61ad206ac00701a937a6039910129d137965918dfb00192b262058b5f24e9035600780d5052e2b2480085d70bb2487c3364ae58332464c3d9854d15562b948964dd985c61172178ce8710ee0bc49a84ca1a1c2130a139c9f3138a295415b895d035242b430b88a5127e2984560867b0fce32820dec2730379375e3ca8e990da137563fc8a369b37366c8b48c089ba728646e5ca29135641244ee460189b218020a7c14f1b8f046430242d79b8e0b5c4cd4dc785a2) (q (ReplayFast.packedGroup 6 0x24842f1893516aa2cbc0178031083a41847e28dad10523142059d1a91486061c9798a3714c219a40488e8f0bd2174409580b28bc706244928923124224d45d98b55165e42fc32590611f8a36b45a587610c2a076460f40b5946e297c2c08a290a4e2efc7e540b3a352290c0c4818725e602d4059805d00f614ec3b08edd0c9517662a68b3487d700bc1f545d192062ecc4998b55124a263c680841d1f8a31445a58c1f1e6625441f5c0310e8905d602c80d50fea297c3fc8a37143242cc0ba8a4307e225e4503417580b21fd43fc92dd1432061c9798a3714be1dbc72486b90c4644d4481892302e903560c38a610ede27cc06a8a430d72118450c856d14520fac2a98d8114be492c77b43eb94c228a42db8a1913e628dc2be83ea8adb1ae402c818714c21dbc03b935f05c6378c8fd85530ffe535c01f44f58b6e3bdc85b8a5f0fe628dc2be88f088c31ae44f9818714c21dbc2a6811109ea28dc6c0846114bd13d68d482b509ea067c84b902689eb188c35c876f1e5a2e1a06ac0d50597061c02c8a1909d2297c3f992f3146e27cc08889c5059606245308091249613d418b832b0ab628a48c2913d0ba2263c3098615010e226c4038e9b0545156e2a6803f0a5601c478944f58312472462b889689d327cc230c54d030e115653084198a560f5e02e88da81ab27cc02c818714c2145406a83e107e2281c2aa83d714be1ffc2068a2900ee4d7c1718aa5003217fc95888da881b0d7477b43d78a2a01640c38a610ede1fcc8708a3725e64d7c03b8a290afa23a206ac5030a2a27cc02c818714c21dbc28e852101da018406a8a5f0fe628dc9798ce50afa28a403b89dd26be0d5c7bb90e10d22263c4c68a0708322ecc42f88b11e3a396a06ac51500b2061c530879f0b0e1ffc514855300ee03549af4059830e298422a89f3249610345218461056a0b8c4e2818907ae297c77f8a0717da01642a984b713ba298492589f303120f5c52f8977113a225c5638a8d175e42fc2d7926b0bc6420c043880d034a20e420d85bf20fe1cdc2859193145112de572827f064228a43848a5504fb142c274405994c2492c4f989c503120f5c52f8a3725e64d7c5728a290a1644f485b80590c2618544c78993132a22045d98927103e41fc13e446188aa103452189f3030e29843b7846109ea286450383f1096e297c6ec87990aa628dc48f8a2915ca4d7a25bc455081a290c3b78461143213d450383f113e6061c53084b70aa628dc5c68bbc896f11542068a43030e492c4f98a610f3a1b0415b89c503120f5a22ac18714c21dbc048838b05c239442278a19264e290c22a84f5140e0fc425b8db10d82271400f82b91f5e017459e44b794be286451b92dd2166116e2d688f5166e23e45978b6b124634046a58b4b12f91156170876f167e154c51b92871ca24c9c50c844f1486281c1f88e790387295401f86111a4e28a20c3c76f001e28a428581c3030e297c77f8a07096e0b848d3904f0be22cfc50c8a3714860fc42d1857d08b623d45d788cb0ace11cc29c84172712115460844b78386061c52f8e61096d13f60c4895b140512de0e18dd91dfe10345f68a43138a003c514850b096e2954274c611038f06240e344b78ede18ac3a48f9926ee04e46b78d1f06fa30fc1fc84dd15e511563b7862b0e922fc487587070d2e05c48334187801e28a43cf81c30a16061c2a99377163e29549ab8a430c22413c197c9f3200e2a0a0c3ca37065e27cc8d381c305c2113c521800f145216042d1879f0a161dbc048834b1206248c85a8737039e17a42f2808709d237643cc879712f2271422a845b0d46281c47d88f91ee63a945638d01030e04dc325901d10c10cbe0e1838b065e10363b78b1f2a621ae431184ef0a9a103475c8b86865f28dc0078a290b02290c19782b505c612dc4e2432f8386003c3b7846114320cbc27ac5550d7e1e72230c54d0f310cbe5148a370b021e7c28a8bef0d0a0cba227c76f22e1070e00787ef0fce1fb44f981c3089e0bb45148a5f146e16041978c09130226145d989270b02168c28590b50a7201ec20b8111138a0afc2f485e5025613a4230801f1b6e102452184b7865a32c2230c0ad00ba094222ac41707c234dc6db8a06865f28a452f8a370b02168c2858a190696240c49190b50e6e073c88185e90bca01ec0438417025613a41978c6b07c205d46bf8db6865f23d447c88cb1302159c2b4909b09360cba227c1c305da003c51487e714be1fb451b85810b461fbc4f9850b0aaa15345038a190696240c49190b502ea073c8818ea5010e31ac47a88f9119626042b4909b065f02fc1978f1e869728645148a5f146e160459b846f0759070e0078a290fce297c3f68a370b02168c3f789f313ba070c2aa854d14322d944c0898511f22ecc493817518d5070e3f38a5f0fde27cc4ee800f14521fb451b85810ede19a46048981130e226c453881f0696290c8d49549056a27145ce8dcf02fe070a1a5c00f14521f9c52f87ef13e61fb451b858113ba30244c0889b11f2142c4bb89c5022228646958c6b069618f447e43dd97420a7a1ebc231065a370a1e5c12714fd0d2e0078a29140e35f44c088f906961db4365879b001e17743cf83bb85c60b7c1b2cbd913e50d2e2aa854913563fa450c434580c61b42142c5270a564ae42028a6880c701cc031803f0e56) (ReplayFast.packedGroup 6 0x1b1c00f8283081628dc2c090cf26be240c5d982cba4f224344c7905685070b8414142ab8d46281c526841f0eca1164487873527c224fc0d392330d8e271214bd1a714c20b84461854d008e281c02c8a4d0fea39e47f8879d14aa4f8451486a30a16129a141c14d087a1e142fe4251850626020e8c00f145105fe12889f282df15340bf81d11a6605ba141cbb3219d07460bf91a714c20b8402c8a4d1486183c0238a070d4e15346d8879b146e1d943ab82990e6a149c0d3cf83034d05fe8d38a6100b22934521860f008e281c353854d0fea39e48c993e1160228a20b7d1a714c201645268a430c1e011c50386a70a9a05fc3c0841f02de28dc0a681d1145216dc285913d121e240c49f8541055632220e8c3452a1238cc466416fa34e298402c8a4d1486183c0238a070d4e15340e885ad0eae05bc39a850b1452149c140c09f1bbe43fa0bfd1a714c2011c02c894d146e07440bf828114521dac6f78c790a350a064a68a37234e29845218047140e016452685a71a79074652f834526ae4f8451481c78b02328a0bfc059008e15348d3894d02fd069e6ef90ff0dfd05fe51b8a61149a290c3078a070d4e4bcc14c875702de1cd42858a2902fe3d7414b8159001905fe4c58cf482b3377c2934047808e05fc514805900f22f2c1708f711486293430785150aaa10e404881a716aa226448781bf138a2b6c23f86cb21c21fd451b876714be36b4286850f1f8a071c0ac91591059072e2ca87a282b300640488849101a01a40ac82a5088e4304a8c87cd03a255020e3c17d0306451c406828b25d620b20dfc60f05721aa476841a7931a011c170805902fe28a403c8f711486003c5308439149a02440d389c508fe006436590e100c628dc979934b18a2513c1a8873521ce4d0c0df8446834f263449f88a510fe06a415c86a90396069c54490631f4905fe02382e10716155421c8059149a02446818a6102fe2b6c221879d0572290c351860f0312142c3b1890f038e228492a81c882ff011c1708555012201645268d0314c2157c1c587f50ff2297c51b85a70b020a0c5218e490d8a3dc43b28a1902fe4c9c89a808911e2248c5da85e908b60a041d64283808e1fd452f87f9146e16041708555012201645268d0314c20e2c30782cb138a0ae4354818907ba0ccc19a81c912662d5444c890f0a3241845d18d3883931aa40d4887f114a24fc4c681c920c6069c544828285970164526860f0c6e011c3fa8a5f0ff228dc2c082e10aaa340c53085a70d9643843b3850b227a243c42f8e7106a2263448889dd2a820ed482b41cb83520ae435481ca85032d2c727422f8a0a28620bfca371432396c03bc34b1205011e0238d8b13e615541178a2900ee18dcaa48f710eda2864530924b09e901de0bf8059149a290c3078077045e28a402381c113e60cb415b8c0908260f744c0898700ba062c0c1885f103e3f94742812b11220a02117c07713e6155402c800f08aa01e20bfc0471b1601dc4f9855500b20434530817f1452106403c417f80ee011c6c5810d14c201645268a430c1e27cc2858ee4821b003c3f692a0808f01dc4f98059149a2714117800f1452011c521860f065a142c27e404793e60b2c1ac835b00ee08bc0078a29138a0afc02382ed0aaa016452686370d8a2b7c51b832d0b02104c60483dd00ba26044bd818502fe3df444d88cb1432141473b806110be1864a94880d10b620e423a810c859701dc11789c500b229340d489f3057e1e7c2aa832d220a22945aa889923920a840c4805d14861b147be8adf25ba3022117c9c500b229340d489f3057e01dc530924b03d307a488241ad806e047a0bac5690ace037c1e48a94808f01640238a610aaa05d451b8adf0d8a2d3a0bac05929de22945aa804714c2003c514807713e6277418e8b28808f01dc4f989dd063a016404894ef008e323c7b5404793ba27cc1ab89c5149a53bc15f81a91856229445387410e8622c446282f5008e0e6a05aca61149a492c75892e280ef297c4f9855508720164526809100ee28649938079145202d46c58adb056e06a406a8a6121e61db467386a314862d3c13984b705da1b5c51b822f0afa0fcc0d6889d113e2b1c4418b411936432c5c440d5a04e2294487895d0c1e295474c8a42816b016403b932713e629343f387f314c24bcc5da924b25c60adc7a340b38a1628a203bcf71148627cc2aa843900b2293404880771b162b6c8c98b4f0d5228a4285832114aa09cc856914280ef27cc15b8059149a3dc4521860f0aaa1f9c3f98a6124964bcc89e8a290a56149c2ad805d080a0c5c55582a113ba225c299907480b301640c380b511f62b1c06a80770a9a04444e2817514be1ffc1c582e112f202cc8d48bed0c56290c20e8a5482eb01dc28a80590fea11841658a4280ef061c06a92f3146e02d459b892311ea2cbc47c805914c2024450c932702ea297c3fa89f31eee277403b9185145105d65d78e5b13022cbc6808591172e2d2c5b58c090bd2043c7ab40d5816a23e402c87f90fe6297c06a8a1913e626040c38a6115060cb4384909b145201dc2b689dd1c0618ac67940d580b21fcc52f87f909d102d602c80d507160b843fa87f902ea15340598fbf00da14aa059c54d2352290c088897f17da281c00f818714c2297c4e2876f0f364bcc51b86690bb202d405989251246))) (q (q (ReplayFast.packedGroup 6 0xe2c3cf80770fd629849798e01009901de1c58e790f3e27140238a5d058e1adc3bf8973124e25a45d78a8d165e25ac44c85150bba01dc53092f31ebe013203bca55058e1adc3bf8969175e2a344b585dd001e28a41e3850b219a3b2404480870dee106c30f8611101a2024521883924e6069403b89dc81ab369c41c40b5808e17742ab80b514c2011c06a8bcf131e2ddc08440d581aa177405a92f314c214540238a5d07160af4084896b12d225cc44c8b2f151a2ebc493804d809a039a139c1472239039e0238a5d01222d2c1289449054608cc0738337116e22ec41a88691e41039e07380ef0bd109465a58f3b04a203b463f425180d22114424883510ca3c8206ac5dd016a4bcc5308a07008e29741c58091021225ac4b4897316ee226459789271a02352c5a58e8f1e660af41998daf1b9902d602c8a07008e17741c58091001e28a428585a3016a297c2c0810912d625a44b98b7701aa2d544868baf124e35f43d38569078e17a411b8e6710ae3e32084cc1b14b903562c085a30a1625ac4b4897316ee2d545d789271a021e9c0e78ea50bd20c9473540b58ee2003c0238a5d0fd6312452a82bd0ef628a428585dd12d625a44878815151a2ebc306861f0c2243341e38a43082e106c04386bd24e61a7440489dd033e01de95f82ac80b3281c75d804714ba293435585dd0eee25a45d790cf1452003c53092f30d56303c7b9853f0ec232943bb8971128651a2023c09100b229340238a07016a286403c8a290a0a01dc2a98a37083e43342be85a312062ecc55f8b37124a290c63580d505c20d2c2f287f5087e04245958e99200504264e28a4d0d5e0e2c50c8a0700f228a42be841f219a240c59b8c6b07da0f8c5d98925120e250c48685a317621414787856719f2037c0218807101a2184473825104e61204085810901761b5c32d89dd162e1cd46874251806213b409b85e681ab02d450c8047140e01dc2a98a3700b201e4514857d149a107c8668903166e31ac1f683e30b462afc5218bb3131e24944868bb113e60354530876d04a254c435789c5143228dc514857d083e43344818b3718d60fb41f185a317662494483894317621794a6e84ed04e724342828f0f0ace33e4021880d1d8a239c41c867f0e761202128c7e7069503562d1857d0a0a3c3c2b391031ada3c1402184be80ef09cc530807700b202d403c8a291432011c5038a4d01aa1fd412840d584e6298403b80b51432016403c8a290a0a293414b879d056a0b8c17089c513e606a406a429780b202d403c8a2904e6298403b8a190a0a011c5038a4d0d4645fc2db90031766263c73c93e284e701dc05a8a1900b201e45148505008e29343b687e70f2a1e6480d86a305c2375c139407780ee016405a80791452011c5038a4d052e240c20f917f219a298456f8a36852f2cdc02c80b500f228a450c8a5f0b0e0a06282828080ef02d450c8047140e0164526841f052e1a8c03c8a2914be161c2828f1514861b1c4e28077209e1fb457e89f3056a0cb417c8067057e229449f89f3138a29340d491050cfe0d4439a8836857f0cb42c385051e2a2cdc44c890f18b245cc46b861b2a5101de05a8047140e01645268079145228dc03b90ce85570afc2c38505065a30246cd83dd1302019c03088f910be45cc30c9080852f016405a80791452286452f8047140e29345308587083e16dc33e8bb108de240a140c46f0a3d094692585b7103242da05ac04700b229342a688c3014a27cc15b80b51452003c6998a612496094404f8e0d14860d143078c95151624d41188a5e84a3153402c8a4d014a27cc05a8a2902de003c9258a61056e094452f87ff03d21e740d482e3138909462a680b5145234cc00788c3008e0164295803f151601b46f78cb282df003c530852b00ba236c52f87f3232502d605289f3056e0164526854d02de094451b8adf14c2142c2db92e3016a263c4e288a719ee2b4452f425182de02944f9854d008e281c02c8a4d219e240c5d98b55131e461453090f30fce2eec52f416f814a27cc2a68047140e0164526816f14c21db414082e320362bf43f38a3714be0cb42c082510f4d0a060b78a610d4602944f988c3008e281c02c8a4d138a1b4432b8297146e0a0452a82ab115621bc86742ab949a06a42af82b7140e44141ad8359083e142c2d18d5d12a613cc39a8839097a24ba14bc7ed052d0a064e28a4d0502281a14bc8c308160a5a140c41f0a160a0214bc76d0a9a1e6402381fb014614aa140c61712ba54020fdc6050c16172c27d416f814a01644f9835d0f760adc526850b0b6e42dc05a898d138a1b1c72e8a42814b230c02c8a4d0a9a011c50382e1234e2984052879b129a1a8c51b816f0d8e38344e28a290572169c0d4841f0a16433c4a98d5d12162ecc3a188ad131e2a02052c29714be469c53088c300b229340238a070ece0a046d88a3702de102c0528a290a1616048678f1b12062ecc16589dc814b230c2a682e1050205bc201840b234e36c49798a37008e281c02c8a4d083e2984699802d014a09241228ffb14aa4f848228617131e1d5c64586af1af22df2052c1fb014a091c0ca823b001a2e549af4281852e230c1f08047140e016452682ab1452027c706870914861cac140873524010aae3b3829714be469c53088c300b229342a68047140e142c155860f1486) (ReplayFast.packedGroup 6 0x52409f82cb808e156215fc4dd21f10a5e09f805b0e3a0d920dad1bb13a505267b881490fde04fc02d871d008e06d2139cacf011506d65ec89e513de266c48b89b4829304fc3b68ffb1636007c0a48e870fbe16843a78cd7089a046c83680710a9a02b20a4c76d163605240da8bf106f600f43a794170fb9088e40d853b181e2d420dac149027e1c745bc876d0c4a4d4c3a787dd09ba4d7438341498eda15343ca86570a4d04fe3b68ffb0e3e1fb457b813f2172151458d82e5029207ea09fc7ed0eda3fec38f813f0292154c27781fa827f084c0f2835115ee1fb43b68ffb0e3e41dc0da85f5027e1f743a88380836b1eec33c876d0fda2b542a784fb036a30744ee8d951355085652f8a3713ba26ac4f98dcf102e28a2109c76d0fda07941bf837d15cd07963f6876d1d0e1f7c3a887ca836b27bc4cd89b526ca27920d2ca1d141e27444cf89e7102e28420cdc6030f22181a0adc4c51c7a17ac0ad944f22d634fa0add34b098a2f0a078ca61016b011c05a40cb94c202d658a8a28813b4e3404e89e3143e26c44e582d100ca46ea04ecf5f2766342495e8c3900ca260447c889b0a4638848db40959dfe25e43ff408f9dae02d202dc00f0e3a016c084870914be29844ee819b1bd501be1b3929e80b71c74084807500b601bc7cb870914be297452689dd0c6a1ddc4b58b551bd501be03a800f00b61c740848ffb0e1201bc52f8a5d149a277499393911bd60b3c16a898113e626ac5d98b7710be052c3bb866b0c6a14f42a8807b11c501be03a800f00b61c740848ffb01b61c2452f8a611432297452689dd18161e943d183250b32307c3bd8969165e0da40738e91162620d202dc71d00ea1c840848ffb0e3e189402d806f013a124437a86ed019600f40db800b000e003c38480950ece05ec04781910cb22f6c9d9869b057a140c20b84310426416c2d0857514d203c4041815b0aa2180c22980ac82b74edc69689b0819702743908f34813b016c312809d1c66056a04ec215153d01be02d8ffb0c4a38cc03780c7034901be3908e331ff638247cb805b0016189479a86f50dda00f40db806f263a547c04a869b0ece19640bd406f8c4a383432e81e502f5016e39081091ff6189404e8f971c1238cc0da800d019601bc2bc85750a5e3cd47068d871c361d9c02d41b58926100c111409d80ea1c840848ffb0c4a06d4006809d09264ccc2d0857905de1d3405b80f501e209cc4b78e0d0d3509ce1e981090e4218942498a9f246e003c38e87092a5e09cc14b868d1bf90a5e13281f71d1a0af43bd896b12d222c45978baf282a39547038cf1270109ce15f8a62836b1c847198ffb019615d403a800f0af21bb438e81090e3e1c2431281b50d4644a41398bdb001e1684065877912d625a45aa8b2f175e4e349d985030f4a319c18b82970292374214bce19104109ce0078109057a2f6a0dac0cb0aea172401e800f0b4209cc3b382130d3606d47468bdb27660af41f085030ef607144b5807b166e1ed402d4213882e0a5c531821314390a5e14b8213057f299415f89de852f274450f8d3f052d0afe1b3829786462f02139c03d001e11c412b841717b64ecc109c2bd03b3140c5e3877a80eb1c840848ffb0e3a189403a80070012032c2ba8e33192e172403c876f0d72361c3b590d700a61fe42fd834901f901d6390862500ea003404e84932666325c03c876f0d7234d454f407580ea1c8438f862514d21d1c03c876f0d7207943b541a5807a4a0454f40758e423fec2bc85751c663cd437685a1007a069403c8e0900ea1d1a0d2c00b036e084a03acffb01ee01747198109001e1c7c38e870900ea3dc42a284fb0c161fe45308137a89e19bc863898f0bbe229c9e34109801e2984aad8ffb019a15e438e85a114be1c2424986f5154e0c54189835126e5039e2818b6a81cb140c59c877a816b00f43a58be8812f17742d181d125e5024e359921680ef4a54957404d809a152c9938a1908720e2c04880b512d625a44b98b37175e249c0e78077001e28a42d1857d23fa433463185e92076130427880e5026e21ac4794077809a152c50c80b512d22ebc0738087264e073c049807b12e6249c5468b2f12d6226459b8077087217741c5809114c24bcc700888b012e549c084857d0b1e28a40d282dd003209441398d45084204ac09b80ab10c2218c02e81d9119e148486d83f684e73d5c2f6425186da369c3e241a593ba0cf49938a19008e27140d2805d04e61edc3848f1316be31720d2c2a30a42310c8404109911631ac2f485e5188604dc260886111aa109a04bc5dd25e602d44b4804d0a9628645d7888b264e073c0498973124e2a344b58b3708720e2c0488097084617749798a612a4e333c1b688351eae23b47a9913081cf177472d82c1078d02d602380b514b901de026854b008e29742ee8077001e0d2c4b580b480ef1774026854b14be28640238a5d071629849798077016b1dec049c047057a297203bc96901262cbc5a5404d808e29742ee838b0122281c2ab8515016a271435b82c70efe25ac4b8896912e62ddc5aa889911be2cbc5d78927009a297c03b800f14c24bcc6288d4b16961f641288185054501de2ee809114520f1c2d18ea50b0235f40448d010f4e17a411b8e6a809b27140238a5d058e1adc3bf8973124e25a45d78a8d165e25ac44c85150bba)) (q (ReplayFast.packedGroup 6 0x2aac29880a30661066e0cd85cf0bce4ddc2ab83510f76151433c854f0aa61fb400782ab0c1a15b44ee845d16ba431c8a0456d8aa626aa22ec56d1a610aae0cd85e70a8a153c2a987ed05561174224456d8576020c86a8ac52282229445586110c3a2cdc44c8a13137e304c61391b71f4e161484042ab8336179c9bb87bb0a8a19e42a9876d056a1e4c4d58a551486020c308856c8337179c9bb85cf0aae0d442a2854f0aa61fb400786b90c46066c2de94cf0bea16e415545bd8c461ae43b6837916ba16f20cdc5e70c461ae43f6844f0b9e155c2a7876d123a533c53f83cb0232066c2facc0109f517c630783f10bdb2d0c43645e78f76151433c854f0aa608142ab83511216178e45685df92b202722ecca4d040a183c63b45d1928a21bc10245cf8aae0dfc1be803d0fda1db43e587dd09b20d442a98545213a28620dbce870b421eec33c822310de329a02bcb870b7a00ec01b81b71b0e015c2e5c3d31d1916f675f8b868adb1d8c7f588ad082e35da2abc7ed0ada155c52645b9943216e451485870f3e281c7018a4307e231ac47c89810f9a1ea22dcca19089e0ad46e5456d83ca29542a78553135615143dd867912ba281c20f8d0c8ab706a46ab45598fda155e7d487cb1d0d15062a786cb15bd14f64c0898f1b4a20aa299c50b0b72020429d4523813e542228dc47d12d514662c68daa89fb142c53a44f596c646e2278c77b166243f2277c5a31b2d13b66478bce8503161c14044e98b0e0a044b544a58b8245ea1c0cba70e824232011c023095a12941c08ef11049135e35e808489930af483143618b7a0d843e144c38fe6435a260c7f31ac912fe2a28b52897b15348c844b78a922d320b4c169032d129e3fc90d688df1fb43b68d6488c3168c65a90ce88b71fcc2a285270f661f243d744598aaa32ea229c76d0fda130a223d50704c1110e2a6879a84871b1c33041738a9a34cc171803f0ab6149c295946b151605cc1a3809f0486353c0fa80191f0510fe33a82b0884703ec5454421965e3692018c5050ad2159c26480bf00621202209c6b117062b6470243f785ba4ad2072c77b12d62d542cc93e501c90fa682f919515390f761b08b12820f16cc08385e885032cdc14043c780c20a8a1d6c87d035d0e0677786490c8e060c1f441ff901a202441c92bf03fd0d8e2a383498a563c940364345812e142c5c743378fce20da0f4c2b703d107b60f689d8863b16b48df42f9801e24da13cc6cd04f10a361a2808484cb033c33841b58e92320206ccc25007d032691a803e801b032400640cf819e0032035c06b001901b6036800c80a7014c006405180a20032004c00901b1022e004808a800f001c06c414b8ef21ab44e240cb8b7232b205ac05b1ff61c7c38e8709013606d413282d714be011c05a847f029102d650c80b50ff2052205ac28d01960d442f580b505be052c1de831724f21e944c0889b06ce0d8a146c5eb14a628bc2c3828c85af1c2438e805b013606d413286c70e3e2b7c3f68af703ca084c2a78553218e0d44a6784fb05563b2c3d289811136229c1b18dcb24250aae9d58a1c851b28344d8819d083e342a132c32505be2cac04e84c514be1e8c50c8e3d13023e2c1324269859a027210dd53d143906d6023809b1ee21b1c02d87211ff61c7c38e870904360c742a28c970a562ae456f805d01f631a48638a5f14c206d428580b48437016c38e8365146e1c7402d809b05be2cac52f8e3d0e1228a46be89811766086c6a38e5284373dc409fca4d22fe281a05ac0b50b6e330205ad2e3131e2ecc111409d808e26aa04dc71d00b604fc384809d0436297c7b8809b00b6027405a421b813a0aac38e805b1ff61c7c10d831d149a297c02389c51356286451482b900ca366484c409b94a628bc4e58a1f0b0e0ae43d1809b1581086e38e8a5f027e027402d870914c2086c3e1898f131a229c5aa826914663a744de42699afa28a210dc05b1c79027609f809d008e086c6464265930a249c2e7421b80b604fc16b8047055609a41a8809d0ff23fec0a582650e421c7c312828d20da168430384fb09a6136438390ef1996086a146c03b006e13ec62d42658e421c7c31292791ad60efc746828d208209949c7870684d3011c04e82ab027e1c847fd871f272249e4646814b0ff209a43c982f882b7363c50a409d85ae0d44155813f00b61c7438486250d8a0cdc04e8db102b5027615583510d8a0cdc16b813f00b61c743848625013a153c0ad43378e3e189493c8d6b06920cdc3b5409d8d8a0b5c1a882ab027e016c38e809d069234fc8a193f31a5a34244e9834b8b0e41c20adc15b20210d263b38ffb0e3e189493c8d6b061e3a340649340813b1b1438e87090c4a259c3ca83b10ff23d7c04e8d6b12360cdea4c8aa6813b02744ea415b82b6297a16bcf710e3e3fec155831d027e0b5a18ec7f90a8a0be60a584d685af011c64642ab8e3a04fc9258a5f13e629845268047138a0b5c0d481e8852f45dc533414994be298402389ab249627cc9338a18827f1db414b831d052e1c7402d813f02921c241558d032a0a0b8417c42ab8d8a011c3b6907714be293416b84c514320cdc3e989c513e60aac5144337934627ac0328758864b011c1b2431d8f361e543f782ef808e0b9214bc2ef029204fc38e8555052e541417cc5a103c10a5e2aa829685df) (ReplayFast.packedGroup 6 0x345463789a480ab29842e880548427084c51b405580aa0a445304407813a28641a58a28852328a452f809d0696286204dc6c50136189433082910cbd0ff62db85ee8523258c20383fd0b490156530829114321b142ad85e700aa28dc2fb88f9042517de4c78f4b0f7d179e3128d4f0e3a258c32f8cc90e09177e63583e10bca524444545d98bd638f44e28c7d1355156e36287f31f26156a2e8c19926bd173e20192ce8b9b14ac293807115162aa22dec06d0a5516e641e8c968b4b1c0438284df092916262db89e88aff38943af455b808e156a2b6d19300f1156e2a78fda8ab31fe45ad40818fe6116ca848fef235d01f6040807d14f5155e01d803707f2356a29ec76f1a220f2c19b453194420b044d144f789c23442221c2e1088504d652a805514c21cd409a8a5f001e28a40a78a370b02027402383650b46142c68787cd198a2e3c48186d92a3913ae0a7845d946e160404e85a3158504d619b8351029e003c1a24055826a4f843b7809d00aa297c01f8a29010616dc285853b121622b422e8a1909fe28dc36689f321620ad4755855688bb015452f803f145216dc3dd850b013a020c29d890b115a4f843b7813508ba28dc26187f3140e1e5c27582b5138a00440328c8689d72d742d7445d80aa297c01f8a290b6e142c04e80830a76240c59b821280ab015450c809d00ca295422e81991452141463a90990db2301a22ec09d057601943cf89dd0f9a4d8c22e836711361b6a0e1c8f5175e42f202ac09d0f7604d49f0876f038627cc25f8a3725e6015452a446f883a271202ac7350a7a0aec04188a717660ac402a853e8387082c04e4135813a11bc9f081350ede00fc51484eb038613dc4f986c1138a14c451b85a718fa155e85589dc8a830d441a244f789d6070c09a803f08de28a49f086c10ede02744e284f70a630aac4ee85b718f913de237809d0d9a28da155c5450fe61e647f787b305563592275c135007e02ca0e1ca5508de28649f086b914861afc3608135007e1a8c308809d14522714503890f15f600441f888dd0e1e1c340e193892142162458e446f826a1cd4530833706a2053c230c03f068b02745148a371ec63312160c50b0576450209ac3450582295409a86c1138a0d1452f86b914861cac351846113ba06642918a37083a24d429e4461969204d21a2ca5514be04d435c91d908c20274514814f068a28da230c1350d721b043518a4314c202744e28a29083a24c45468baf0bbe1ef465e422593d216044fb4135813a11bc50393e114c2053c51b8a5f001e28a42c08a4d044a27cc09a8460844b29342378a0727c229840a78a3714be003c514858114aa1cd468789dd09d627143639357044a290a275ca4d14aa185c5038f23013911be35f86c527c2297c9ab8a61001e053c5148a370b0202743d189811766331222ec3232371114e35c86e0885310a49c985750af2137401e442981a62b321d3c3331f120a7a1aac6ad06a90e4e41a83931f5905be4f9819902de003c4f986b501390e5e5f6829882df15140b74215872e003c1cb814f0f3e011c15a8214872f27744f9809d056a29841ab8231114e4c021bec5a30b5a2e6a000c06900023b8a198c5b71be5087e553821e85af1604447429d8b4a15fc27585e4842728a47f4809c83df06540f741e581f60c420dbc23f0621053e023814e83370c6445088ad103e0a8461d8961072d061e2c6882c829f053c0db8af70fda1db40cd81870f322c7c3ee8e8723ba0e9c14e41b78336061c3f68adf0d8e1b1458f9416829f061c0cd8adf0d8a1fb458f81b70426079416b8625299e4d1c3e5814e836f1fb40cd8187163e29344f9818703362b7c36389c5030e066c56f86c5140e06dc0c3819b15be1b1c36286a30fda2c7c3b6800f06fa277419889fd0e6a17445c2437d883e531c0dbc7ed0336061c58f95171499061e0c3819b0fda06dc3aa87530ab21f2c6e3803c836f1fb40db8e870fda1db40cd879915be0df40c384530da20b7c300814e836f1fb43b6819b0f322b7c1be81870b9a1f2c3ed875108a61b4416f84290fda0df422981b703362b7c1be845325921a8c521846f26ae2cd47694429801e17ac295852724424aec0fd437d8fda1db40cd87990a820df417743a9862e0c8c18689dc86fb1fb40cd8b050eda061c1d487cb0ea21d549648a43001e2b7c3cc904f0d460ad41be879f239e11bc29889dd12b6286444b8eb308521c24872442990862b1c4368ed30c922bfc0c48a931376265c05e807d10650df60c383a90f961d543a8837c8753061c0cd87ed0eda10a4a828799169a1f841d484f723b910a60cd87ed0aae10a43f6876d03361e6415a8541169a117452145578fda3a1a298c00f0bd611bc2858a2c88bb003c4ee8dcf08ba26d44f489ef0352142c3078c7a88bb28a44e28a4d0a16183c2ad4187948611743f6876d030e003c2988ca101661762298c45d03362b7c0c386d088bb1fb43b681870662150422e83372532347c01e8379169d11762a0819b0fda1db43cc845d15ee0bba22ec54103362b7c3f6876d0f320ad4351818714864b249ab89c506620624324893b11421f3414f437d8a82066c56f86a31486003c51493572592142c4ad89311e161922198c7df0fba0df43e54187830e066c56f86c11389061e0e0819b0fda1db43ee87990f962f440c382e48557))))) (q (q (q (ReplayFast.packedGroup 6 0x5f452184d70cc23cbc3118058818300bc0ce88b111322d541918a5d1356012c6f587a7008a0b547058da11f6a08d42568813105a167408e885d10e6306461b818d12d2057459782f71b46030208ecb551bd60c8c3d384ad005e08d4458889905aa368440988310b3a442442e888d1832060c08e896901822cbc6d1410b805e2d5419187a71bd612b4207890f046a177444c82a10a2e1674022c02f16aa37ac11a83230f4e12b40eb8186805f226419182a5053e22c45aa8deb0f4e12b4076802f0c6e0114115881322122174425847505aa243c36f82f305ee042c0218379018111d65aa83230f4e37ac2568899054a00bc31b80ed04564424022812d033a22c4532890f06ce1b7c7fc422b91320c8c14f82bd16aa06744588f3d025a0d9c532404591320c8c1528b550f4e03b46f5829f1162145c022847504563cf417b810b0ac6030442d8849094d11d6022851701da12b4409884b094d00be44c8323054a2d543d380ed053e00bc28b804508ea129e15d806888eb2d5419187a71bd612b409688b1108a212c42b88131f8a08ac79e8a4905ee0dac2b180c0805f226419182a516aa1e9c0768deb095a0a7c0ce890f005e0b5402f8a45203a5152017cb551bd6380c36b889906460a9414f819d005e0af45224379a13601a2017cb5506461e9c0768deb095a22c47e28fc3102620c442e884b111a000408e8587005d0ace3128260805f2d548ba83230f4e37ac458851700c2243c060810b1ff22eac0178f3083af2d5419187a70b1a37ac25688b10bde075a096cb550646003c0968a2921362862096c89916aa0854096817514e20c8c3d38d9f1bd612b45838235004a253c41685dd0a2a16744f982b3094e1c620ebc40f121d05d60ce8a5c825b06740968a5c828b1fc43b887490ca904b610a87f1001e2434458889916aa0c8c29982bd160e0a8402e812d0f9605d409c81d70eca28a45268c590a16243c0af860f148605143a787e306a219447fc8bab0e1208a45d28e4a828b28a4285817d007a05141bc87a90e1208d43328b1921f21c140fb82f305ee4afc72585b508ea159a1bcc5870c0e181450c85431d2a14ba0ebc7f10caa428c9d241758a662952096c53314aa0de444c8323042a0af41508b070fe2003c7cc81d70b4204b402e890d16aa2cdc514850b121e057c8328a190b0e3c5c28e87a9095608d40ba412d91320c8c150805d042a003c4d58a4d14525014041850b171e04b43078a0717a6290a299c2bd11322c1c0078a2905672d541918deb0f4e163415984ad11620c8c29985ef121d14ce30f87130a6519563ef87dd06f21f2a328c35106f23fe43e581f722421f7231fc4090a5d14ce4588ec90dbe14ca2f7c5631d0a0574a094215801e0852299ce4b05ed129e44c8323059e308c8838a00842b2d5410a419d833a2d54121814f0429103e11a92910c7d00ce121803316aa0c8c2078a2f2136287a207c24316aa1e7c0a78650821b0434121c00f033b00cc530410d96aa32e41218323006604340ce814f14421db43ba88990f3e13142cb85950a9a346c4d0840f05763ed44f487ef16b626ec7958917102a289451386b90c463e64a8283cb8c9e0f2a121c323006604340ce876d029e22643cf84a7098a16042a4854d134627fc28582bb121e2c1c306817d0a6628cc30b89171c2626f405a82428a67142c487889905762c1c0af817d0c1a0c8c7da8083021a152431b88b10cd21ae45fa84031d4e067c15888ab10de24ac2998fb703fe3e7a253cb55197106765aa8b370f3e28bc2f785450aa6287c2c3819c842b28dc4438a28821b00cc5aa832314c21e9c0868655094e0bb410a87988cab00cc1768a61001e340c15a82e11ba600cc53088990646340c15a8ede8c970b7c6f144a7a28600ce01984a70a8a2264191864b1dbd191e15c8f4081c70aec6614033916222645aa83231bd61e9c25680331f8a30dc51b809d1652165c4188813111a21746a9836705763fe45838fb516de00be01780c08067038c4f98a370caa2d5419187bb1bd61c24253889905da2ca452180330d8e28a4323852f0816100c32c86250b4a19846ff85d7115119662538b5506460bb459480330d8e28a444c8deb0e12191c29788b11aa602dc95c4655894e1dbc51b865506ce2d2422184ed147d19561918b551bd61c2444c86b90c4619840be829f0c970aec04e44a7894e2d543cf92dd1971129e50c865b0c9601e444c84a70ff20c8c32a876f0f2d1956360809d1e322712253c323056a0b7c1708b07054219540be8065134a1ae43118bf5094e196232dc0e313e5196657c800b1999195619182a1160e2bc476c89b88c97192c5144651898a32e2325ca1916aa0c8c84d40e391320c8c07182699432216404e40e396aa2a0c60484ad11620d5c5d580e31e7a0c8c44c8ff904d220b4424883110ea307c02187bb05da145403482cd160e057432581c12721192e31f89b684d309a4150464780ba0a940be82610cce1894960463f8c7e2452255c4ab09521ea231ec3fb232214b231ad2ef062518069c28eeb0af117fe1b994590916517a2d2c6250b4a09822fecf5907f215ca2fdc6bb010917de30a895a8bdf1bc43d38a66818f03ec06384932745179e036852c8ba3091c7e345a583220654a56802c8b134bbc2bc94b30851156e2c48c3087fb1efc1fe87c08523) (q (ReplayFast.packedGroup 6 0x1dbc7b8801f050604b45128d17134e27f404190bd18fa252c5d989dd0e6a263c87385b8825b1e74351804b0eda298404ccf951ee21db4530876f013a281c75d8083058a0044805852b109a026203ac9c50a8a1fe43ce86a308b62c143638074818315143fc8b050f3a1b1c503841f0096290c514809d0c1e142c0418fea80eb1db4530876f140e29340258a290a1616dc3b28a430c1e33bc39a81a72a1101be45281bf1485012e3b780790eda1d9c3b2804b0e8e54242a2806f25724b0406980750e122ae41258249047e0c34060878f1e4a214402892c502f50306a8483e114c2018c0de902325de4e141fd93330b4205041b98d6680eb1dbc03c804b2a1201bc95c87470a462144037876f00f2012c3a3950902de4b02037c76f00f2012c3a3805d2a121db4530876500de04b406082f900ea3e0c4ee847f13e60adc67983191e7d0306037804b0ede38cc03c85452a1214cc3b6876709721ccc12580c10ebe1bb413b825f28d50306025876f0a6601bc03c950909721ccc122824b0e121db4096874700ba151453087670eca069c6ef847f01823d442ba84290b4204da096c06f00961dbc71980792a121d1c299876d14c21d9c3b28d2d13ba2f7c01e8217258e01d425c802d0496063c12f920b04ee2fea03ac76f1c6601e45ef803d042e1d1c299876d0ece1d9432982f9268e447c2ff8701091617542e8857f00a101be025876f1c6601e4a8487470eda29843b3876500ea1e3c205810b0566258c2e887010ebe447c9af404b832a1dbc03c804b0a922dec037876d14c206740dd852b025a01740b98f510aea168429b41bb833a0654025876d14c228dc3ff89f31b161b344d5419d832a1db47af816f13b904b60968476832b1dbc03c804b00de3dc43b680c9032a3d7c2d289dc832b1db453080c90ede01e40258f7100de28dc2d685490d96149c29585a5280e2774a27849106ce263c4c683db114e067400c93c6821b0b144e240b786fa27aa037c1bb0eda29843b7803f00f2012c7b88a370b5a41144c68b55131e226c49a872b26ae018c2a4828500564b243b3931b051e1e9493c85270a5610a41f0809f07f601747a8805105c208343ce83a9075609340be82a30c9a0ae44df404b8ede01e4025838d007e0e240ca8709049608fc1228a5f026a1db4530876700de0c4c4ee8a85021a2632037c76d14c202dc11d806f13b908ee3b6876f14c21d9c186835116d225ec54189f3008e3d446b1852b0f061e2c1e141958712012c3b780790eda1d9c3b282610476091c0ca865f0f0e4cdc296831311863d420cac38900961d941308195048e08ec3b68a610ece0e5c189935e872f1dbc03c804b08060e243b28261032a064c3b692ef26350e261c6804b0ede01e43b68a610eca0e2413083972572102c201802d28ce03340c8935e8713012c1c6876f00f200fc38483bd2572102c55c802d0f061e2c2a680cd071234742fe43898eda29844ee8367016e0e246dd929f0d9d0ef6384804b071a1dbc03c803f0eda1d9c3b2852f0a4e01743c187870f161534331931d1ea2175c2bc9001007a12cc24b812702361744005866d077a27743378b93218e46ea1cbc7652312197a1c6c76f00f2012c02d8765072e0e342fe848b0ca60acc226802d0eda065c98d88c7019a338c98443978096016c159876d0ece065411d8193048e2a5c31a931a863b263c6458bb328c62c344d2404b8eda1dbc51b804b00c60e5a025c04b0ede1db451b8a6100f215c42a689ab0d9a020c4f985a513ba0d9c75d831c8b4b1dbc03c876d0eca1694015848b0af2231c17c85fd1bfe138425c8af30a5e29f402845a58eda1dbc3b3876528be0dcc1ba803d29c2124493f457180961dbc03c876d0eca149c0d38f8324fd012e3b780790eca00fc02587830a4e3e0c17c85790e4a2ae2096c3410ece04b223bc477005911363b385a5032a06442268571005a50249d145db89ca176a2f3ca871d9e26fa0ecc9df03b22742047c6c30c56023a2e5ce3f289d15b601d83890f9d14f65a58d011311128672a89dc88c7118c30442378a8e1fa445191610a4e34cc7f6834681c316046be87a70ace15a411b84a101c24422299c0790a8a1fcc2b645178c52189c2f344f78d46197c53544898432084406780c5091200b20e1cf17010e070a0f9c3b503e607d40d9925089df360c8eb8700895b1b043158749094e1dbc34c819f0d2e105c0a7800f013a12b451d84ef145912b600784ad145113ae1a892b2895b443c27589f28957053c51b44a78ede1a5c27b853c88eb1664648440f80022d1a1cfc01905ba05345f09133024a05da1bcc00d0059093e127877a85ef151c83282e380e2427a169c96b2a490a962d3904485370fec293422b8b96491a0ebc00105a631820c7c05b12be084418941878c4a016c2fd8b9e82eb150c5bd412d819a10a208ec7f30f2d042e3308191032a325a060c6cb05c634cc00c806d031e00b2025c3211dcd01162498aa6805f107c04182bb151a2ebc1588c291f6e518c8cf94bc800304b4530817516aa0c8c0178899009601140008a37018245d4085829b289103065aa8deb06461e9c256802f046a22641cf4001809601143cf819d05da04b49c88b551bd60c8c3d384ad005e08d40608091116222642ee90911b5a4b7440988311096223408e8c370002512208eca290e12) (ReplayFast.packedGroup 6 0xe468e852f032a009c8c840d5818e003c5ef80d501e2034c07f936b0212056c701811a82b70a5c4fb8a6721e21f0a08dc10926e22c9c08d913913f1046e9b887bf29021dec6e6896b065a2d5441589ea821329940598a6315ea32dc77d8bc081e3034c2ba80c706ea012c00580d302363d6430084870a5e149c0ca92791272009c11c919101520ee2063ce8b009502be70187a2814f02bc05681db05cd012e069857500962a9c0938125018e3d62025caa701a64604093831504ca05e4053804b0ed5029e55380392302049c7ac84970052034c18a826502d605e40b881f725720e3c007852f0a4e1dac0538735237a152c218877302121a6a053c00f01a64ae4293852f00ba3d6423983170b4203548de80a90a96029c078810903e103c6052815b0bce33ac078415b94ca295c7b286eb0f7d042618b80d50d4600541e6933881e3299452489cb0312232206ac0d3007203540788aa7031e0c543b285751eb20494063849704ca12cc0b58260818f034c1878fd509164c24063802c81e303c4084865281e3100c313800b02b6035406980f1032a15d2078d54f09ae03c20cac00b006e08747ac852f203e121c55580fb24f20d3a0adc0d3006e012c8e3815b0aea3d6409381730a5e063c2438493005a087407d901e831f471c967826482e7100c96792b882b7012c069815b08062a9c967937d1fa9056e02591c701a603547ea87692a9e1b1c078d2610cca092c0db40d581a62b2a060c7130e22307a059ca39215e168c0078a2a814b0af415c89c6810325a454682c7034613cc06a40318ede1db4530804b006238f405980a5018203c45288a3b13ee28b414b8bbd0a162edc4c78993141623e45d989270aaa02042628a1d23a2100463185df00f604ac02e8789015d03c63b6804b006238f40528a6101e227ac5dc898f114e2884285876f15a228ca078c0310eda02cc052804b1c7a29843b780f113d227bc112808102e6279a040c0a5010103c607880c10a9a1db422a40f18eda29845de898d16aa00c4059804b098a3022060c0310eda029405986cf009638f4530876f135603c4060820b13d5030613c8581018227ba078ca2104f227a2052c0b3014a297a070c5150a9215344ce818f1345029604e80a501e21db402580311c7a298404182bb0a1614ec4a589031216243c4568673056103062858ea3198a056c481860f16aa243407040a581e2142c3b6804b006238f4530876f0ece28cc2c08f1b13ba02948378c66814b1dbc06080a5134d063e2c0818f12062ecc5aa8925131e1e9c16b8ba8831f16040ad850b1ee641fc85a81cf031e26344c98b55124e36b416b8ea51df9063e0438b97169605ec154883911362124406815f053e0a8c19a806882f7249429e41738386142c5da86d302b6186c30788f1101a352c5a5883882b7142c89e890f10be0dbc4818923131a331429e40c180961db409640b38eda012c0188e3d14c21dbc0608df3131e23e45d980b30bd6217c023855b02b60d7430d8cda81670304040c76d009600c471e8a610ede37cc4c780b310be2ecc040835d2912183c60789ed1ee227920b7cac11bc105061958df88183012c01883450fea1db4530836716222772037cd93142900c6025876d14c21dbc03785eb018200c486f891d028211fc50c809d01224b24436876310de228414891b70312356463741418ede0304018891d21be4b2409a804b00de17ac3b68a61206209fc85583170e1227741b38763241a22842d08d171b7e345455791f123723702082c1c120d900c60238105028200c40d4804b0eda298415c8f951356020c4708c6e806301bc50c804b00de1db45308031080e28b2018c0c100de012c3b68a61006211fc20389c88063281c3b68a610b6e050402580c100de17ac3b78765083e1a2c82a83950da6240c30b861b113200c45238a59139202d436386611b6205f410d4031966e24342db8587000242648b981c300ce001440788eb10ba00c20a0c76d009601bc530876f080e2942096c40714c104160378a1881e3012c51440c18eda2984924808180961db407840758b6e4832037c54500961db4530876f00de01d404089f306ba0adc295805d08ce29445238a2d0c1e44f204ccabd0059020603a85450a561fcc3d787b30846020203ac54500ea14ac3f987b3020a1eba03ac06f00961db4530876f0eca01d4363810b0e1202d409a92d307f901d63b7806f0eda012c2a28a6114be01d47b8876f28561db40258a610132271203ad48913de27045129087216d01be3b7807505be01bc5268f71138a027448b8a0680df01d416f89c500ea1dbc2a282b505c226ac0418a4d035201bc15840758ede1db4530804b1f2a01d42a287f90f3a1a8c060847f15b90306096807508b615143fc879d0d461db4025876f14c23e54822898f1916263428a85dd0da2297c98580c10732292a096c075026a15143fc879d0eda012c530876f1ee21b1c00f8283026e04b44e24137944a269c041894a825b15143fc812c80eb01d40e085450ff21e7422d804b0eda1dbc3b281370da205d40b7817317f61dbc02581c10da21fe42a2814082e706a45308f9503821b4435187f90e6a51043df85db131e229c645867b0cfe05cc4d5814d08c610f20b9c083058a10fa0b7c76f1499050629382bf27e104de03a81c10eda012c3fc854514c2))) (q (q (ReplayFast.packedGroup 6 0x188c5cf8441069a134ca9641878d76188c796854b003610245208bf5173e05a47468963001605b40c3895703dd061e35d86231e5a15247cb8409173e061c1b9869b085a32fa1b9c74b0ed654b4349846a83f3277c4f189e113b626640fc89d486d30da471c8b9d13bd034602e8bdb05462b5c06843698ef637344b5831716aa0c34496435b8c52311a1a7c1910d7a483a1a5c5270a561014a054343802a194c55392ef062a400410b803c808b0c840228aa70b1105ee5bb810702f50cae7d487ca85fb25ac4868b550b0235f436e851a844b18ac3b88224831f25fc0c784b6808b01143d6865285a32dfc6168aa6859b3c94295852700da01c4205862905f9080610081fe8587000ca9a42bb92ea207c4b48a8d06b6040c1cd427f935a277c50d8a2b05764122134c2c312d622641508975103e25a45469093294e377441680411ed10976161835d164e17845dc41fd96be01c429641f998320b544b589731b9a37145aa8db5124e0ccc39f873d036e04ba0f0c4790b0a159a083c973124e25a45978106836f165454c41a38a1e2b4a0cec9f3029e29840b28545083105ce2a280312a1205cc79291c725dd05960198a18829322141c8412d80820aba06fca7f1a6a0c42019c165006205243fc81b702ca05243fc814f14c214540198b5d00f2101a019c165006604b428a814f14c234b44ee819901bd05263cf8165029e14540a44033806628a40d18165029e29840188559192606720d1c033025a145402b81a2836f154c73141a3945204b40b2814f14c216dc023906c806704b428a80790066015e31186b90062015a02dc623069d00ce28a819902ca00c42ac89dd025a016c0a78a61026a19dc28a8032833b0d2c206899a825b04b40ce89dd02ca053c53080471356539c4f9419d82ca04b44ee847f138a027428a8033114a05940a78a6105a24c02096c515033205940a785150259060627786ff13f607d204dc00f145214144d389970c8e06044d281a90da6243c3b1885f12b634649c48903122223d420f8223039e159c78b95270136127473a9081135220ec0fe81f908f50606369860f20aa062448788430ec6256c9c4842510fe240c49f8ac7114223d41f981cf078e549c0c04165808e14540ed879f03c10476445843b23f9037e5148505086d016e03c86230332016a021c04301be02fa06cc135195202ba04dc00f0135016e02d819d271e114a03ac0f702ad001613f89dd023a297c195814f14c201d431b80d91452281c0d1809d059a0c641ab8a1904d20d0c2828065112e227c59d8b2f115e2d049bd82f30a4202ec05e856102ca0f8c3e38809000a09743718a790e82188203ac11d04fe27740a78a6106ae297c0238a43013a01d40db89cf143101d60a78a4314c204d401f8a5514521844285807486872864134850516c509fe52f832b0fe600c41d18ae5095e0aac5148a4314aa02745038a1907e218440328ab0823b297c19583430fe62b9401882ab0bd612bc01882ab074628643f98ae5145209fc3848369140e011c3f9803106e61a8c5f6811d05be27ca1b4c7f3095e0da21b9cafb1bce4b244f889a916ba434c4e14369962227b21a1ca5f065627744f98343029e0324514804714c224745ff89a4869f00c42ac86b9097e015a1a1c0470fe600c46b28a19008e26ac50380c91452141431b90df0fe60fc41a18b5d259201942f64343a8fa2712195c04714be0be60a78a6105f20cac85594248657130c2a7814f0062360436587f30f320ad417c90df149a1a8c5308a55138a33fc0d48d1285f31fcc018854f0f32357c6c042e7819e0c3a172c3f30b0a31aa163cf3b20390b162768eaa857f00c42a48d68856700c43c784be84db00c43fc90d0816309b40584215935628dc662821512050aa659180310c461ae46634297911229e2148c06100ce2a52141c00f0ffd099640883ac84c30bc471e413f92d625a462c8a8d199d02164ff875b1465016691a8a5d04ca0a0c02c833d0eee25a45d78045027e28a2022cf13019a3f9c022842880b348d486f82650506016452e877712d22cbc2e540598506016400e923504ca437c0428f491e261edc06d870914ba27743bb896b126625a45978899140e28dc4d58a4d1486368c8da82d506d2313492b883507de307a042ce79062e312491a90df010a09841488f5f17b647d4585429186860ed41d89186850731245304059a1be016451b4279857a2322132d2350d460984104423b80e208ea130c6250e3a197c2058b451e91026607d824b0131097e00c912e849b463c3bc423b85ba0f9a11cd00107f107260c482b9053e24a444c8717039108961128138843b00c45ad8b61043a06e48d892f0844b0f2c7cc421d8062188c35c8b8684370f7c553420b807600dc1fc41f18c4613e433041efa37a14ba0edc097146d070e2d085771c7906fe04188a71766335485e89e8837b236441c41bb8062337a0adc15b090106de01884c0834700c42a287f309fe1ecc944827e833b016c2234195807600dc6c3418f8fea0b920c2cd33151505e639c8a2282e3268c04185aa82d7373c1a2415b91ca29e208dc9ab17aa28a2084c24503dd03c60d9862e81ab04d452e40c7830a0ccc585404b81de167200ac0c701a6012c3cf803f002a15d2025c0c70096002c06980d50c02149a06ad18101aa15347ac80c70096) (ReplayFast.packedGroup 6 0x71c514876b1bfa0794306807b274617541c58d0f14c20c1c070c54501060382183c54503b60c14514407b8a8a076c01880451c6a02340e38a290ed6183403d83058a1631dc29d43038ba604a2160c031075e0edc3cc41e58062011471a876b0c5637f4028808d042200340168303042e033c01e86fd0de6071c29587b70a5e15142a484b50866139c2e98d0f0649071e10b8211002a231c01e84dd20021a3c1858dfc811b011471a8031011a071c6fe80510629071e04680450ed22a9c38383d50a4e15348c88f5103c90236018852b0a5e15242e7913a808b00c40228307011a1dac3068dfd25de28a40c3c35101bb142c2f18762811b00c47ae404580623d74018804506a202341558344811b00c40e38dfd060a18c4046804514520d4452f81870e0e1c1439a83690e1200e408c812706fe298406e83fd131a2d5429383fb07fe13ec1b9834e830f00c40e38dfd060a18c4046804514520d441ea848f26a6149c06eca6114be0bb42a2854d03b61f0c0c3898f069e229c38481710e02160439a82d701b9071e046804506a200c455385f9038e1bf4189837906ea0b021bcc31700620aac17d8aab14c212c41ad934b0a5e431c4c7805d1e7d0dd60a78324838f01140e382fb029e023419242fb8fce0c820e3c1c7006217e4553808d261a0b041ba803d02464f34a048a8b1e260bec381437584de4e4c55687028583023401885f90c1a01141a88a5f05820d6c51481db0a62061c2c093c88583067452f41c7806217e4315808d06d20dfca20408d811a0ddc530923514be4f0c0228a29006237f4318848f060a1c1c382873515d6136438481c7146e15143fc8382811b01141ba8031154e17e430682c127460d6c04642c194520d4403682c113550dce2a2860286d336a4845404599da00c47ae804514be003c9868575033a00541fc435b8a9a16f206ec5a70a1643f44c989090ace15a4493894b0bd2179406e8e6709363c7a053c633014d0d3e6be87a5065a27aa1a6cdb3284e0c421a5c98f11f2084e1098a1885d718c4379800d06250a6e0b28a5e852b149c25e852e84ff492c1a24279859e40b213bd105033e43aa133c6332345050e0a18ff2839746340e542218ec219045e641f98f6e0c5c42041ef8c4e34120f4c5b307d61efa0f1c3772565077e3f591110ee221dc68341d9975a21c20e7c1cf16ae37342cb823303b9074e41a90bb0889069614d834a813345848728543013214aa0b6c32d19d207a20a1c50f121d04ee10b8211091200f4242922f06f10396081813a81ab1dc43f88bd121462f9c32a40ad8f96200a055c089055e044c0e240a98ef625a45b580e51539029e14a94a480a7029431186bb00a647541bf837b06a2029c4d589dd1e0e2ad450c40a78d76188c02991d506fe03541bd811902461dc41a891fb26e2029c055877100320dfc31180a9069e29dc3b540a78ee247ec35d862323aa0dec00783cb0fa200640a180a50f7619e406a837f0ea609dc1a894db08da029c34a815113f61982055c7bb014a19e43b891fb26e2006400786bb015602b42a880a717ea0f842258a6d033e2c9450d925b055a336463540a782fa074c50b8417034a029c3bd8a2b1436496c0598a5713ea222c18c8bb31c99029e4b48baf014e286c059888a814f25ac44c8bc7184602da029c771254a1aec311869704ae49dc091811906f602940b680190ee247ec21581b30d76188c3b580530156029c0e9844b17e905b61bf837b0ee21a5c20b83cb06a205b481e9330834b39640ec416d86f60dfc3dd8679001e0d440b6814f04ce06944d791e3156906968638ecb04fe103c9a4416da18e06940b681d58066297a0b6d0c71b7213146de8c1704fd03563b886bb0c461d2404792a50d2e0dfc0d98b80814b1aec3118b9f014a0d6c06a8ffb02da502431f416d8d76188c5cf80d508120d3437681e281ab02941ad84090d76188c796854b0a923e5c5fa817d14822e7c384863f00ba3d440ef816d28122a9c10f8aa1082a070c53081d5061e0c5c06a827914c503563d2897b165e1efc06a82bd1b99075635d86231e5a152420480a514822e7c31f835b02da502420a81df15421a3c7cb821f14c2152c7a881c30e120d443e1898f131a229c5bb8b55278e1e8c60d8e3882db077c35d86231e5a152c20480a5148218fc7a8835b17ea10ac1a6919103de078c0b681d51a92137c1888a6d1ac1077e0ef8351014a10241ad86bb0c462e7c520863f14ee3cb42a58f510a923e5c5fa817d0e1210e43b587711daa078ca048aa1082a15e40e181f9030e24b417541e3814a1aec2048bf5085607bc0ea869a83bf02941ad863f14ee1aec3118f2d0a9610240528b9f148218fc7a8835b0a923e5c5fa817d0e1210e43b5877103be2a8420a8579038608820efc0a50d76188c5cf84090c7e0d6c79685491f2e2fd44ab816d281203dc3d981ef1002078c0ef83b8844307e41758221180a0af41b442eb935e299c04180e2830f26044bd88a7165e1f0c502416d81f618fa068c5a1209638f2052c6bb0c463cb42a5801b08122fd45cf81ef030e2d7c297940902da46cc35d86231e5a15245cf818716be102429780a50e3a1c9c2a5801b03de3e5c5fa817d05d6200493980d085d70baca04816d12c603dc2e88f51062615b453080a5092e17f40e184a1180907be7cb84090d76)) (q (ReplayFast.packedGroup 6 0x431c3dd8df3131e229c5d98153033e4a9450b8c2f1d4e1a2420b820b021236749ba8a28806f01440148111218e1b040048085029e15145308135011a0ff44c788a7006e188c052810b003a255c84f80c5021100de0428029011a28a42a28051022200dc30687690a563d440c385d4806f02140a78a61001200a409a808d07fa26345aa805114be380c3d28317131e229c2a28111218e1b04018852b0a4e3d4401b922101460f4c6fd813708e100de01b8c2f018b067c0a940a38d8200c4051803b01bd028e553814f070e0c3a046c029001205cc039408580a20a0c03dc02902220d94028c0290222431c3608009006200fc155813500a21f9c53083fd131e229c0a9819f00ea188c05292a5142e1fec00e930318aa1e4429340758fce29840048135007e0ff44c788a702e22ecc51481790a16331442f861113510146004803f005200c41558111218e49cc028807500f60bc401487bb0d82002401f8a2900620aac0e0866905da02740418cc5060a242c306868310aa22b42538aa7055e3ee41588cd7078a058c07f81af10f221ec40488bd00be131c1b8407b801200fc09a8a6107fa263c0df809c80eb168413040519452002451a8a31134618440418531060a0d442d08e871c7900a650c803314be00a43f387b3062e00cc0028050805328640198a5f215627cc50c8033000a2984004813503320d741a587c0801300a40048004805300a452f80098066002450c405183b6011ca02402980520c82027c0b11a5e0c42022c76905d500a600487f50fce06645308e3f069637ca004c0311eba00241ad802900a217e42958549003a4bbc02780cf1b52151471e8a29008a2a9c37c830d0c561834967873524a201d419087910f1a4304646407594c2297c06e835d01c1002601480311bfa18c418580090e0a0f547a78029006237f4185863100121c141ea8294801300a4004852f0a4e03cc25e40098e1200a40188dfd06023d74027804507fe0fec20183d323ae01d4545802d048a01ec295805d232202340428443129a117c08b80c500110216027812b14be1cd43ff800f14521d241a78981191602142c0817e811b00c46fe9191009e1cd40228b6d0f2a394480d80a30da21d2c3a684fb007a182c00a81db011901ee0188dfd00520c047ae804f0e6a01142a2854d03b6358c03d83bf011a0054062ccd7270d023652f803114520024090834f0fc225ec09e8a6080f700743c8878d03ea491c8364075809e1bb401480271fce01d406285451b521ccc91a827e805300c40278045011a00a4377831104962ab403d83ff08061cca03dc52f0a4e03ec25e402980620114027808d1bfa00a40aa852f07fe01ec016415580620114027808d0052011c8c8413d965e1efa095c031129a02d60ce8004805300c4022804f011a37f43188f5d0e6a00a409580fb00e203dc18883430f6e09cc10b86fb14be04f41fd840307a6149405a814f14c204dc01e81290b4226cc27d860b0ff21efc863898f114e054c0cf869d0d824e620a9d02722c60ac209bc4e509b2180a05ac0b503b61cd453085d3025200f43a587bf026e0c74503413d80620114027808d1bfa086c29384e30a8a152421a803d0e920c0a095c031008a013c046812b07aa14ba095c031008a013c0468dfd0c623d7438281c705fe14ac2a2854d02560bec6d480fd027a0d92095c031008a013c04686310a5615342a28f5d0e0a071c5148dfd05fe1cd45308e3d0f6e03f452f812b02a604f43df898f0302264a0a9ca5f14c215342a2873502aa0e2c070c0e1129502d601881b51b52054c5b6879507761b42046caa7193217e203dc769154e0f549ea4075804e2ae2027c08d009e0bfc5538031008a38d40e3807b00ea29cc29385450f6e0c9203ac08d009e0c2c55387690062011471a81c7042e02d401e815907a601d415583371516174c297815701ee09cc0944075809e2a9c0ac83d3011a085c05a803d00f60c2c17f87690062011471a81c7042214bc29385450a92153421a8273232201d409480290ba62aec25687330f1a08aa0acc08d0dea013c55387691d260f7c1fd8159034d06064538927171605c20acc04f154e023437a8e9304220f7c1ff802d07f6085c05a803d00f60c2c3b48031008a38d40e382ab066e0c842e9815704e6007409480f70a561e443c68181248e32320abc54d0b9902d604686f500f6013c1858aa70062011471a81c7145202d415583370e46070c2e98a6102ae0f7c27383fb0a01055e20b8b751be502d6046870900f6013c55387690062011471a81c714be377c70e87e514c23e54147407b811a013c1858aa70ed200c40228e35038e085c91a8d0f00f6174c0ab854d04e605642929191005203dc094803d091e1bfc10d842f016a2fea0acc52f009e2a9c91a8dde82af48d40ac407ba46a15140ac404f8062011471a808d038e085c1088dfd0ed6246c31586fd03ca0c3c03d85270a5606948a284b5009e10cc0ab8ddb1a1e0b0418385d30ff24aea0abc031008a38d43b5862b1bfa0d6c046821100f60694219852b009e502448d8527228a12d40f286fd038e085c1558337246a174c0ab830789ce04a401e407b808a38d40188dfd06b60794187808d0ed618ac1d9891b042e15142a4801d00f60cdc190923521ee360c3c881eb191901ee2a28a5f03b600c40228e35011a) (ReplayFast.packedGroup 6 0x16044c14033800a00a402a843900b600cc3fa8a5f0fde298401bc1db001227747008001131900ce02a8439000a00a402d80090066277403188a5006e00042d08e3d03be297a031c0550872001401480310d72113c15a800916b6188c5c3819f13ba3b0410e8a60806f00a400489dd114a229c000898f14be48d49d68135190a2982019c0310052001435c8b5b00aa10e43118b87033e113c15a805b001227740078a6106ce3b040ed8d24800b00cc01b800500f2015421c802900620acc4a685451f9d00de00281db001e00a40648a5f14c200244ee8243131a513a019c005006601e402a8439005200c4159828d097d00ce002800f0052032452f8a61001227740ed904504862632002c0050bba00a4018806314c200cc91a8036806700cc52f4063801227741b380a3000900ce0028a29149a015400489dd00c6433a002c033000a28da019cdd5005100160a78a61000a00cc5148055087200a400489dd00620004481850b0b6e01bc50a8e51044501be514814f14c200244ee80050002240c8bf8054806728a4014803314be1fd40378a431d3200cc002851514521414526821327722952037c0550a0a293404e80650be10156503807500aa02d403f86bf0d9600a4018829b08b2053c042806f00521fbc0078a2916e2268c2be809a80ff00a43f7809f010a01fa04fcf03005101fe3dd867900521fbc0a7807f14be1ecc18b9404813700a43f78b710136027c4d240b5805201540a787bb00ea00c4724867900fe4eb452f4085829e076a03fc00913ba00cc0ed899f00c6319a02ac07514c201fc02a800913ba00a4362826d006239246688a5f0066076c4cf8d7b01c501fe03a807f010a297c03a8164810b298403a80290012277401880c9098611645f585d880ff00a4018829b08b20be424680790bd62b8a037c0790bd6267c0378b8e80eb00a400489dd006201d403f89ff029e00143fc894d0a8a29843cc899d06ce0ad4000913e80ff00a4004807f096e25fc3f7954680ff3dc425580290a9201fc00482df071627745308a37000a29344e283230392290a03fc029006237543cc407580ea281c01480310886469c2ee80090d964c6a03ac5dd005200244ee803100fe281c04280c9246a1fd425b80a306a20d9c03a40a38bba0d12042c00913ba177452f8085001e0854514409f8c1e269a042c00913ba29844d58083021a0b1203fc02905be0afc503407599c22982031c001120500a64f9800913ba02d4014807514c100a6014800913ba0c64031809c80eb003c0b5406386ae3ada028c50b03a100fe0ed85e8805302d451b401b85720ac403f8fb9002b068453d400980ea027c52f8009003600a401f81db02ca005456e8047138a41b452686a91ee2290a014c02913e5005601489f3002a286485581d4802b01d40148009006202142a6809f13e600fc5308051002a018c8e393690a5e028c98e409f805242ac4f9408580ea00a400d8009006227cc16f864b1a061e6c15f8a370d460a6203ac031000a067401987f900ea286416f8ea080eb01d400480950a8a0214149852a810b00c4002819d012a12fc3518009013e380c042409f9452006c04a8075029e29847b889c50b6e041204ac165000901d60028033033a00c44a68a18807f006c00487ef06ee06ea014c38b016a00a431b8009007e018c03a407b852e080a03ac01b001200c451b809d008e046c3668a5f006e298201fc009026a00fc0148075029e25045304075803600a44278009026a00fc6918a3703b6271404e8add189e020c0078a2905b2251201fc01b149900a60148a61001e28a40a7803f08ba297a01fc00f029e002400d8031006f15046704029801200a4002835d08c2297a014c35d0052263c4ca889b114e207c15b9087220a472c849816d03562b440ec818c8053006c0049322803700dc00d8709007e00a435c8031014a114c201862303e22e1c0ca81b8807f00fc00d87090012380c52f80051b1a01d43d8403f8012006c01f8e0314be1c243d780051b1a01d60238074807f006c3848037005200c431180a50d72114c3308403048e07c40cb401b803600a401b82a88037002400d803f006e00a403d8047031d01ee514802b97da023200dc07b006e00a4004809f0a921afc062800f050a0254591802b004e006c26a863d26890316014809f096e01ec52f81db001204d451480c50fde298406c87bf1c2637d44c7850b0c22217a062c07b0649027e004803717da027c0078084813f00dc03d8a5f03b6002409a8a610f7e263c49a809e81473d4411c409f97da29542378a42810b0234514407b8052151401b807b014a016c17791a880f701ec5148009006e0214351808d938a295413e8a42810b00a42a2803700621e6c25f82ee80f700a401882ab029e0024a84817316464e149a2872b0b8a18b41e9809f04e901ce0ed8cbc806f1b040148009006200dc1c584bf17d60b7c887907b14c201cc311919700a22bbc16885fc80a3002452f81db026a0142039c029006e00c436082df221e29840048beb14be12fc0ed813520f60e2c039805181c228a201bc00900a201cc01486c1006200dc3ca854500f5014602880290d8200c401b87950a8a076c25b80f1022200248cb808d010a2982046c623005200c43ca85450012155c1788b7f0796193c1fc845302420d32042c623003a)))) (q (q (ReplayFast.packedGroup 6 0xd440aa401d800e439438487e922c2065400e800f15161c74556872300aa03ec07c877903f625a42a38a8d09b614a462683e10a5d00760038237000e1fa40ca877b12d22a3400e9273041100760039161062e439445181950e5e12e442040078056298403f801d0a8e06547cb80070076151c83281590a4e0174038802d07f63c4c123806d062e34a446086a300aa097c002403b82b2061493a4007803a151c0ca800702d62c9c109400780fe00742a3819520ca05642938071155607841fd87b7049208fc553806d0ef6041408f800712d200ec59793b51a3a04946c4407f8056298400e854701e601fc5648f491a861c7431287d70a8e065483281d900da083c3808735164e449a09ecf85019d03ce00e854700fe29840ca82cd15921a8c105816a80ff0654051877912d22cbc530801d0a8e0cc42938f83019e009e2d08df2803b00ac8b78969151a01fc00e8543041214ac7a8802701f60cfc8de81a4804f3c4c6348027034901fe00e85430446149c2958f5104190076015801d032a01f610e877a803b06543bd8969165e2a3400e807d1e92189438e813d0472381c89385a10e6a04ec38080f5047a0d1a03ec1950ef625a45468b2f00fa04f411c8e070b4204ec0678f51090501f600e81950ef625a45468b2f0f663c4c03e82391c0e168409d80f3019d01f60cd80cd1f064a6c09d401d832a1dec4b4801d027a085200ec07d003a01fc0ca87b30f6e07cc5af8729049a3d440668ab90a5e17cc20186570cba033c24b803b13f607d40ab8218849b04ec106929a80fb028c9aa8969151a01f4104813d955607cc5708fed1efe04f203ec7b713e6028c9aa8969151a01f44ce8a0d01060d74a53407d81464d544b48a8d049a1c2403e424d9352296c041948b294d01f6925935512d22a34597896b126628fc5028e050c221f045b983e518be1cfc2d789ab030601f2122ca3d06ae2752121d47514c108ee85b8a60847327e411c89b082d705ac2954239987a278a115c4c71351083609e8eeb0275001e106859f020a001a0b5c16d02d6149a111d16f043b25a4597833114c1086e75d90cc84331dfc4b48215951a0822109c9f30b6e514a108c0a304171dfc4b48b2f0661082618489dc808f06d43a48046840702543d941ad8b7e06b2089c11322f107ce0f98f51027a04ec258929a83e714ac29785f30962033a0dfc1bf08164c620f8c65f0cca1a8c0be824c83cb0b3c4ba881f028209a20f0c72f03b300b429580fb0f6d07561fd8410839304f45748310838f1edc7898723019a066c26e81272786171a079cf131e9203cc241412b8f5e1ecc12580cf070a04ea086c12b019d038e2a580e30d8600640a6810d17c1070e2c9858f117106fe3118cd282e3151c295817105c5029e0c881b3014d06f6312814d033a4f0c0de833908c906f60a681bb024249e4035802c8377516401e8137019d00a6814862b04ce1bfc095812702424f0c01e92790051069e315874b034d04962d080ce8223044437f41239eae4632088c121005904368998125024603840168111021a11920dcc36d06de3cca0d6c41b0a7d06a60a3806b819a31a407e806b024e04f20d3c12b0dfd0686066813a833b04ac09a80ce8337033409e41998a1643f45a584a5224613440de4197814a065c7cb8195005629843fe877a832f07440cc850b032d06660528a4c832f00ac0ca824f14a9065615e802a831f04e409d418781a604dc09d417f8c3a05fa0c0c3d91ed905fe30f829082f3185c20f8fea82e706a4a7a407b84b601ea0b8c6230d7a4b9a0b6c0cf27f604f20b5ceeb1a3a32bc09d416584d60a820acc54b16f5055e4e286b7140d05563f4815480131dc406f800882ab1dc419587e0801f1d243b887e92532003c7cc4153816206e4380870700161c8c26e8148829f142c17e40338ec200ca08ec5a3023901de12b8076800f157c00341498abe125209fc55f0ba504f62bc8a28827715d45144139a5de28a2066c0cd1451034e0698a28826f172451441358b8a28a2095c4911451049e2498a288243122c514411d8afa047208dc2b70335008e2548022822f0af481541118a960e7a086c3b103e5042ea24802a81d303a401541098a0a0782082cc35035903c6167890481c7152c11d40e18a8635c206fc62b1dad03763158a9e81b3086409d40cf8ae628a2064c57b14510016002831a8167001405940c5800a2fe205ac00509ed02b60028f648147001410440a1800a317204fc00525b502760028a38813700144fa4095800a2002042c00514ad01fe00282e880f300145044075800a1572037c0051359018e002877280b700145274057800a1b5202ac00514d5011e0a48696806f1a9437b40338c2618540ee400f801e18ac09c81270f962e4413790eb153e0f6465f4031800a00c401980a1148900ce0028031148a275c3be85b5027d00c6002860f12b625a41949141135900ae0028a5c80532a9c1734009800a3e6405692b2800b00ac04a8029006603240028a61001200c44ee403380560a6a002c0050052443c01580550872015c01982e1089100ce014802b00aa10e41658d0280630d9c1a2402b800a00a4018802b0d82443c5f584bf14c200dc52f402b806600a4004935f14c2003c5148047246a2c84384803300aa10e4015404780124d7c530814f146e003c514804714be) (q (ReplayFast.packedGroup 6 0xce2828b37121a147c0218f0e804f00ac4f990f1004e23dc530402d80062862013c195005600ec019802700de00b44fc877b12d625a444c8a8d00f21aec3648c8280f3278c0618d4e805b2c9c037866f0076009c8938e070e6a168411d86250e3a1c0437f87b7024208f401680f5027501be013803b00fa01ba013c02714c100ee530802b148627cc01d8055000628643bb896b0a06011e72e8a4c807701e401d80470cd21b5c1ee826b04861dec9368969151a40aa03cc02b13e6011c0018a1914864c9c135877b12d625a4597807921fa43a40208055149a183c596916d00fd01e6521877b12d22ebc2688b2f07ba01e4526860f04b101e636b86690082300c1af823a808f000c080802a806700cc01540418c56010403c8137026a20fc023803d0682033410b93930e0e049c553403394c200cc4f940798e9a1d2c03c8137007901063158079107e010203cc74d0e9600f406980c902421bb493a40718b8202240e2404795160442020c0cf0242049c555802d031e03346344033a49600cc001826b0ef625a459780410e3a18943e087350dfe011c9c791cc80df189438e819d0f6e06ec0908aaa808f189438e86ff271e3d247a283172381010636b879f140e286452183f101461dec4ba881f12d22ebc5468b2f12d62cdc499932720fe40e440e80470c1e01043e040479486028c5038be501d22f74116871a808302ac6d38c028077263c5bb8a6e806700ac5308195004f1dec4b4800314aa286499380e712d22cbc4f983dd151a25ac2d7811708d2021c40a8a7a800700ac00189f2800f18943a48701036a1dc40238fab0d7a02c4875400380f2000c01d86250e3a009c00381d104d614544ee83190ef625ac4b48975113222c4546881f05420a7c0be8f4503de102c0208a4d28e600ca020c1d10e9206d4380814903ee137427582f28077001c013826b0a2a01e40e8947313ba29542858040800f09ac001805b00f2000c013800704d61dec4b5897310a600ea028c4090a9607f201dc0a508120744796852f0a960174115803b0a16257201dc4c7134d001e503826b004e001c03c877b12d22ebc0e890cf1499001e013826b000601440138003000e00ec5af405b8c4a1c743db83171556102c297805d03e1014610f840303f100ee10f84031e4a016c29740278076001c4fc805113d609ac3bd8969165e009c2d38e0680a3001c001809524e500ee003800314c2025493989dd06ae001c1358b27274d000e0158003148500ce0199093025a05ba019c319113222c462c890f18460a849bd82f30a26159405c856302ba25b4407884b2941000e4f9803300a2001c135800303a2145402a877912d625d444c88b1103e28dc01d806f121d00ee307861313b207b49c583190122050401d40519486000c028807080f3001c51b40718066000c334800704d6074403889f30cd207443bd8975103e25a45d78a8d03b62774723831902623bcc2fb8d3b010e094c12040718ef625d440f8969151a25ac4f589d508fa035c0f38fc306323bcc309808704a60992020c3190ef625ac4b489730576079444c88b108d23b245468927053a0a84a5f804103fd01be288851312d622644ba881f13ba51cc78381411bba2f1202bd0eb0e9206cc02b8696806700cc01540698306457a019c00704d61dec4b48baf000601a4019896b14860744285853900de0154526860f0ded01be52184170aae01bc7418a5480df1dc40e8806f0e9218ac8758c2102a501be55992b3154e07542479352806700ac4f98a43000e000c13580a3146e00cc3bc8969175e086c0e84033800e000c13580a300d228dc03887710ef225cc4938969175e2a344b588991266074428590b502263f0c03c806f0c5617e41e28279121e021c1ac803310120a7453c40798266160c5eb40718ef225d440f8973124e25a45d78a8d12d6050449981d10a1643347e1841704ee01be0e8850b140e29547b98ea50d3e420c0ee4069800e076a001c00314c100ee9bd80bd1789000e001809b00d2277418c8357000e027401d80b31eee3adc4c7806f1136152c04d89dd063214ac02e81648007001c1358069007610e43bd896b12d22cbc5d78099216e43f49f6807104c6000c4e6836b219a142c268890f1072183c46c83d08007098c3de890d1eee0d84866850b09a23f0c001807903310266003826b0ef625ac0348969165e22c404c40ad824e075204cce070b4202dca3c813b06ae51ea034ca6100d200ec003809d01360264366806e80ff3f0c0a1400380060f3c2b740798c1e050a034c007007601fc03c8068813305645558202810b133c601406984d61dec4b48baf165e25ac44c803b087214545a587bf0d0e520463886110e7a352c487881514f220e4287884711b2202421390db030638c403480eb053d01fe04a832080f3080c555840501a101c612289ea80db0334106852f0a4e016e0388074807700ac530826b0422009e003826b0ef625a4597809514c2009c0954031819a2d7a00ec6ef042e4f6a003c0070132001c3f490e522c207440ca801d0136142c01d800f15161c74556872300b603e44ee81fb06a6151c018403b8136458418b823703a2021428580790fd201bc041803b24e6277461e83531b2a045445288ab0b6a22c443782f505e63edc05e82008077020c0e880850a1602b40bc914100b6) (ReplayFast.packedGroup 6 0x2e6401183e9106a1114762802110460b5400940238b824b7c0878d4c803b1434287801c80430cd4a308b58803b009460f88d3100e0fd403440198b320fb45e440158c1e0e0426483e8801f1dec4b48baf165e1294054400d89d21dea005c0832179000e015800300164eb4005800d0006074400a800f0e122c82007c0050119003600581d1032a290c0078055149a183c00c800b032a003c02a80030fd62c843d9877d062e2d144b584b90019006688c8a18802b002c6248002801f002c52181950006074406a81df001e28dc04b8a550a1618444878d19060a25ac20b80830efa26ac35180a300320134551400f8ee2000c0ef91110fd61d24112862b050e347c361803d09c2015c70f400d91323d54150400b94c20054007800b001a00840ca8a3714321dec4b5896912e622645978a8d124e045c0118a371b4a0244001838b013e00745af8e5f01b63d5c01f4023979e277200eca37032a000c1c5879f05da0cf404f8b5f028e033407e805d02160184151401580160034321800f001a0054010801d013e01b45af40158006009c7a48b45081604840e6400f8042005451b8a19004629542be85050b4e06543bd8e5512d6041c2348ec9001d008e0108a37002a28642be86d70076306a00ac0150042003451b931f0082000c005804d0b4e008c052805108122b7428b80b4804700840068a37008229544e285a7140e055c6398ceb25be25ac4b4873f0e7a0dbc7648baf107200cc285846910190056001800b004228dc02685a7001a009c0ca877b1caa25a44ee8b2f00620a92005c02113560b240378021001a28dc4d582c90082000c60c8969165e008c9a5833d06a201643db801516be1c9c2d080cd033641143df830f0b8e060431187350ece002c03b804f0d4101664d5896518310106013805b26bd00c600681970042000c0df872916be1c9c55c806d1e4a32ac85b40278c4a1c740018b03037e016200ac003067a04ec01887b6801b0074521801514aa1844001833d001a0654113802701421c243db402794aa008451b8a4300060b743db8709004e0f8425c84130e5e281c1458249003207d40f586c3033e4f8449e4027800601342934015948600840068041002a009a020c6d70042065451b84f10ef6142c4b58969008e2cbc546842116d619a408b8c02804f2a2c04f401580060cf40d4400d802a00347178021004d00560068e2f008229544d58005138a290c0108c45146e25a45978da5175e2a349a5836d012e33ac7188c670e7a14d4286850f002901060068005004231944b48baf008201cc4d5400d801a00840ca806f981a1dea030c23303850116086813b01a600f2020c003067a0102006c00d003b00840ca8026801b00740108195001a1dec4b48baf151a2cbc4d581db01060ac471890450f7e067c20b86c311250036001833d001a01060e381a11e25003601081950ef625cc4938969175e2cbc4b8894312d622644998003067a007421c90fd216e1cd413183510f7a1edc789870901b6003402a8041146e290c30792530702495c4d584a3025d0106285881a801b000c19e87b71c6a3c4c022802d20860c3c06c81d5001900b63b38aa708563082011cf4d13b900760118021032a1dec4b48b2f003a009e0ed84a0803b008403a800300b218ac19e802721fa42dc09f873506a220fc3db8ab90a4e14ac7898abd21fe0c447c180f70a020f4c04581290039009e001833d038e04f2011c021032a1dec4b48b2f12d624cc5218a5526960d441b389dd00060cf4051809f0e12354470283e1018a3d448c885c28043000c48e802d004601540108195004d00b686f80028047008c0ca8021000628645219327005a437c52a402d812618444e2864500ba01944d5814d07ed008e530802d0042008a019c0872179008e0ca80a30efa25a45d78a8d165e25c446f896b11322cdc4998a1914864c9c50383f120fe31ac2908b6701da018401180330b6e032c25d8eef04a229e2019c5dd0f3e010448c89dd03160c7c14f402d8042065405180278efa25ac5218a55264e3a0a010c02d0042009c00190df00aa4b240ca84fc80430084016c91d0005008601380030fee2c4486f819514c2290c52a89dd0c220d9c2db850b074a256c63d920d082e25a40cf873500421df2013c0030fee2c4486f87af123a1ecc1258f61168a05b49264003800600aa007cb3700663c5c7404003804e09ac001806f03a2003c016400393e628dc001802704d601bc0e887e924e61ecc18b802d13ba51cc03c8e9914a901e652685050c2e0d544ae895b1aae1d8c27a89c512d6225c0cf89ab0efa0a7c351832702fa05442a8801904f6046a029c5a9020617a2001c02703a209ac016806f0006003e3bd896b12e6249c4b48baf0c6e2cdc282811d121d000e51b802702aa0d443f4806f24e61ecc18b877115aa074400789dd0c4609ac3dd800321ca1ca45af80f90cf2286403c896b0efa1a8c1e586050c0e17d4228845700a61a740b4866280f32264458890f053e0a8417982f502be08a405d8061121a22c452a8ec902fe07fc2da810880df00ac013800303a208bc0e88a1904d627cc521877b12d6243c3bd896b11322cdc17282791f86184c021c291054618ec110403b8b4e14144b5896912e6041c59b890d165e132c493803b0a3a159c5a585bb0792056a01dc58f1521))) (q (q (ReplayFast.packedGroup 6 0x10450c8281008a09c452a404585ba05340de8ffb067601aa020c0910ef625a45468b2f12e2237c00481c1149a00dc2ee85471e5a0c9c5038dc90992431475d81d2807b20c44168875007900de01b8a36807b06341ce880c806f00f40e8803700b100f65308037146e0af43bd8969175e2a345978a4d1356076c8da80831b4a319c36981a3056100ee19987a5046a06c201cca4d13ba271435681d6800725a4597800303b605ea01bc027146e00dc0e88195001229343bd800d12d228645d7804d1e5a433c5034037804e28dc1c5809114c200dc0ca80090c8629340ed8a07009a2cd40244037943206542c88c1506661dec4b48b2f12e6249c72f810712d62d5461c8dad001218dc526801d1b92048c88440338c2e1aac27e402f8b46053a016cf870a3200bc01640318ef62ddc118401b835a0b6c02f801a805f045c2648392805b030460f858b0f4500a63bd8969175e2cbc252896b16aa45d444c8dc9074e02a200ec96b12d22d545978dad1f0e06dc00e40258c56061c0ce8c33007a4f0c9a18024803b007460f4025842e037409385f8803b36944c8400380064b7200ac0030e6100260048a428027033c02281270242085c00940118666512c3d24009800a29340018a5f0d4a0014004877912d600540e880250a2a007451b86d703a21a943bc896b16aa14643078933002200044b48a8d12e2250c018882d106222340238e85030606ac6b982ad02ce098c103401d96aa380c6be8399146900560048025005200b4352860f0ef225ac4998b550022005451e8dad0062307c352877912d225ac44c860f0a2a243c00e8bad005e2e8a018c7150b2a2d5a00ac6a50ef225c44a18969165e25ac307893316aa00445468021002900b6014800514a6009428a8005001228cc97a877b12d625a44b98b7712662d5444c8b2f124e34048ac8fc5169620b460f88d1005a1d842868bad03062e8c14f80310d6204bc1fa8e5f0f421932018c77b12d622645bb8d0116aa3f148ac8c1f175a060c14f850b0ec220c44aa8969165e2d2c4b989271266007402b915b03d21e8488a402d975e2cbc25292cc8053000c0028a510006299c352877912e2250c4b48b2f0c1e0e04546896b1cba14342878d4b15a614d46a04009800a29341698009000a0744285804680130014012802714c2293428a800880272a9c3d5400980aa1774010877912d6417c5aa8fc50011004638b87a504661922004c60f0026007401b4005948600440e88027000a002451b8bf703a218e40194009800a009c00881d10ef225ac4b4897316aa24340008a8d175e249c7e2851913ba28dc2c08d7d181202bc384871513e606d460f81e308e6215c2d0856b00a600b2002c003000a009c008877103a2009401486a3014600c4285803b028a18ac3a480df011e002434b87cb0072046421580e102922fea01dca550c220354197403180061dc40e887091c0606d40a2862b0e92037c047888500121a5c3e58119085603840a440298bba074428a877912d62d5444c839914aa05144f9832d1506441c23e4005800a00a401380110ee207443bc896b12d224cc5aa890d00022ebc7e28519138a277451b841d20c216046be8a55183e3024384862b0e92215c4f981b52052099c0f184730b4230fc2b580ff005b3c9c05f4029800a17740138011004a14543bc896b16aa22641cc8029150629540a289f28053380c0a289c513e606248e5401194c200440148003146e297c4f9832d04ba305a014c00314be00444f9832d008200a4051877912d62d5400087a5267227743848187034e5232014c003004a010400889f314be00a4056817507ae4902014c00314be00444f9832d26ae3732008ca43002201040148027146e0e2c0ed877b1b8a25ac4b4897316ee2d545978baf124e34047e291590f862d2c60f8421037220d42678e308053000c01380250bba145460d896b12d224cc5aa894900022cbc5468fc513ba00a43d187a5205613240258499093e12a401880a3009e26ac5628351030e00ec52a862b00a230cc0168b330e6500ee3088aed0c9a1ba439e818300f500c60018b551f8a177400089dd00521e8c3d2804b09320c5c4998669073200c452a926d0c1a01441a895450e66061c6b581c9047e30cc09c81270e0d00460088a4280531c240288e028023000c1c580410cd2009428a803b000a297c9c889c5146e1de40c4896b12e225a44b9893316aa220c5978927083a3f1402d8dad04aa295460f8831105a254444a88d103d22a6c41a85b10f7e1cd401487091aaa0044799405ba2b241844de40578d621dec4b58b550f4a1e8c0778fc512d22ebc54688991266012c60f85ad1ee6015c32482c70545015e0c18bad039d00ee00180250082177428a800514be4e444e28779031225ac4998b5511320e647e2906114aa014438487a300761672028c029205230cc09b80448083290c53080410ef5013e01282dd01c5010e4f9924b046101064b4896b0082142c74140418cd200fe5d78b2f0a1616dc87e8b6b094a2d2c601403b81da03bc15340338a361dea018c0ef0c922f74119859c804b00ac50c819514861dec4b5889916aa2cdc0138fc5004a0962013c00314bd00963b086150c2611d40214023866a166c0338b3a80271a943bb8971128625a45979195070225ac5aa8fc511be107c01b850d0a1e) (ReplayFast.packedGroup 5 0xc0e88be31431000e0158a61000209ac0018026800b00044f940038ef62ddc02180018056000c00080d50025000e013819514c2003c00580150006004c0028001014a1dec4b58969151a2ebc9af8025135627145038a550106205400d401594c20054007c00300260014334800b014a055c3bc896b12d22d545978a8d001d00565308001029a000c00980050c464e4400580a50a8e007c1b1818722660bdc0c9936f276a04d4828400ba64e1dec50c802312d625a40388b5511322cbc54683a7205602a2001ca61000600543bd8969175e002c4d540158026001435e81c10c46000433489ab0ef6103c4b5896913ba2d5444c8949165e2a345d780830992256408b8da100760ac40cf8d850f7e16fc41c803514f221ec446880b035e05840b186e7004a2952001ca61002619a43bd896b12d22d545978a8d0006003e016803e8007004c002877b12d22cbc546840f13ba045c4b58b55166e00040228a551f0e000c50c9327206e003a001c6230a8e0d8c293817103660644811840b00290006013800103a2004c0018195000a18dc3bd896b16aa14644b98927146e281c0ed82d71afa3a940179108800700040e88013032a0014052877b12d60a0450c4001832a004c0008a3714c219a43bd8969175e2a3459789ab03b640ac264801d1c6202143df4001802629841c58091000228dc3bd896b12e6249c4b48a8d165e2d540028003014a005a000ca370ef629841c5809112d6004c00280010006277400e804d14aa029c1a4401782ae28dc4e28dad018e36948158f330b2a072c72f8f568027009c5268013263e052c4e28969151a005c0b989aa802f2934009931f029600e44b5801714324c9c14081d10052298200bca4d263e052c4b48baf12d600244e28037002e2c3c28593c1121e044c040401783a20d8c03191c6802706540e08a4d006e17741c58041002628643bd896b050207445308b5522ea26ac4b48a8d165e25c44a18899001218dc6e484c90076005c3558019007a2a7200bc77b12d622648db8969165e2a342648dc916aa45d4032897310a625c44a18017174e1d0426680470ec21424283868103562012023c77b12d62d548ba8065166e0e84290890f0b320b0c6f0403d8e820e046b987610c3200f42cc83a0802f20bc41c8867104e039400b401380821dec4b48baf001200dc0098a6103a2142c7cb8204802701044d5877b12d22ebc4b8894312d60004004800b13ba293401b8f97064e281c75d8c5314aa06749e180130b42518a020c77b12d600044ee8037029a0b740208a6103a21fc41bb82810782286414487cb02ed01063bd896b000227740048a4d006e)) (q (ReplayFast.packedGroup 2 0x162c2c6870916aa22644878a8d175e001c8e583a702be295430e81dc80171eec002800104d6492c01840038056009c002800b004e0014196800104d60024001832708122102001c003149a0014196800104d6002431b81d118962d64078802112d616042c5805d16aa28dc5e98a830022281c01991088017) (ReplayFast.packedGroup 1 0xac0138003000209ac50c800b14c200340e8400380160004135800900060294002832d14c20744285877b182e37344b589690576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314781 : (runProg 6 (evenMask 217) (s2314781,get4 s2314781 0) p2314781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h90 h91 h105 h107 h110 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u26 := (R (R (R Z4059 u56 56) u90 90) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1220 26) 27) 57)
  have good : Claims4 f s2314781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3315 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1022,Z4106,Z1022,Z1022⟩,Z1725,(R Z2482 u110 110)⟩,⟨⟨(R u43 Z481 43),Z3510,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1186 u8 8) u56 56),(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3716,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,(R (R Z2063 u72 72) u120 120),(R Z2748 u125 125)⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,(R Z1581 u91 91),Z2332,Z3083⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3341,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1055 u69 69),Z4132,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u43 Z1757 43),Z2511⟩,⟨⟨Z563,Z3570,Z563,Z563⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R u6 Z1915 6),Z2646⟩,⟨⟨(R u71 Z727 71),Z3758,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u26 Z1487 26),(R (R Z2141 u44 44) u58 58),Z2786⟩,⟨⟨(R u27 Z900 27),Z4023,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1614,Z2382,Z3178⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3408,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4148,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1820 u44 44),Z2551⟩,⟨⟨(R Z602 u5 5),Z3614,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1381 27),(R u7 Z1965 7),Z2682⟩,⟨⟨Z771,Z3787,Z771,Z771⟩,Z1517,(R (R u43 Z2196 43) u59 59),Z2823⟩,⟨⟨Z951,Z4042,Z951,Z951⟩,Z1638,(R u43 Z2401 43),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3469,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1129 7),(R (R Z4164 u56 56) u120 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1842,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3658,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1420,(R u71 Z2002 71),Z2712⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1544,Z2280,(R u57 Z2926 57)⟩,⟨⟨Z990,Z4088,Z990,Z990⟩,Z1693,Z2439,(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z4110,Z1032,Z1032⟩,Z1733,Z2486⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3519,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1194,Z1884,Z2626⟩,⟨⟨(R u7 Z697 7),Z3722,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,(R u57 Z2074 57),Z2753⟩,⟨⟨(R u26 Z860 26),Z3880,(R u26 Z860 26),(R u26 Z860 26)⟩,(R Z1586 u91 91),Z2336,Z3087⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),(R (R Z4136 u56 56) u120 120),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,(R u121 Z2523 121)⟩,⟨⟨Z569,Z3577,Z569,Z569⟩,(R u27 Z1328 27),(R u6 Z1923 6),Z2651⟩,⟨⟨Z735,Z3763,Z735,Z735⟩,(R u26 Z1492 26),(R (R Z2165 u105 105) u110 110),Z2797⟩,⟨⟨(R u27 Z907 27),Z4027,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1620,Z2386,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3415,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4152,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,(R Z2563 u58 58)⟩,⟨⟨Z612,Z3619,Z612,Z612⟩,(R u27 Z1385 27),(R u7 Z1973 7),Z2689⟩,⟨⟨Z778,Z3803,Z778,Z778⟩,(R Z1529 u90 90),Z2263,Z2843⟩,⟨⟨Z973,Z4046,Z973,Z973⟩,(R u1 Z1647 1),Z2412,Z3242⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3473,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1144 71),Z1847,Z2594⟩,⟨⟨(R u6 Z648 6),Z3666,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1424 u90 90) u91 91),Z2011,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3858,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,(R Z2299 u61 61),(R u121 Z2943 121)⟩,⟨⟨Z996,Z4093,Z996,Z996⟩,Z1699,(R (R Z2458 u44 44) u64 64),Z3293⟩⟩⟩,⟨⟨⟨⟨Z161,Z3325,Z161,Z161⟩,⟨Z1039,Z4115,Z1039,Z1039⟩,(R Z1743 u66 66),(R u57 Z2493 57)⟩,⟨⟨Z527,Z3547,Z527,Z527⟩,(R (R Z1214 u72 72) u120 120),Z1892,Z2630⟩,⟨⟨(R u7 Z704 7),Z3737,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R u57 Z2081 57),Z2761⟩,⟨⟨Z875,Z3884,Z875,Z875⟩,Z1590,Z2341,Z3097⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3378,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z4140,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1794 u67 67) u107 107),(R u121 Z2531 121)⟩,⟨⟨Z577,Z3591,Z577,Z577⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u70 Z1938 70),Z2661⟩,⟨⟨Z749,Z3775,Z749,Z749⟩,Z1497,(R (R Z2169 u110 110) u122 122),(R Z2803 u120 120)⟩,⟨⟨Z925,Z4031,Z925,Z925⟩,Z1626,Z2390,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3434,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4156,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1830,Z2568⟩,⟨⟨Z619,Z3635,Z619,Z619⟩,(R u26 Z1389 26),(R u7 Z1978 7),(R Z2696 u120 120)⟩,⟨⟨(R Z787 u72 72),Z3818,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1534,Z2267,Z2847⟩,⟨⟨Z978,Z4079,Z978,Z978⟩,(R u1 Z1656 1),Z2424,Z3246⟩⟩,⟨⟨⟨Z460,Z3488,Z460,Z460⟩,(R u71 Z1152 71),Z1851,Z2606⟩,⟨⟨(R u70 Z661 70),Z3692,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1449 u25 25),(R (R Z2034 u8 8) u56 56),Z2732⟩,⟨⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1558,Z2317,(R u121 Z3036 121)⟩,⟨⟨Z1001,Z4097,Z1001,Z1001⟩,Z1707,Z2466,Z3300⟩⟩⟩,⟨⟨⟨⟨Z187,Z3333,Z187,Z187⟩,⟨Z1048,(R (R Z4119 u56 56) u120 120),Z1048,Z1048⟩,(R u43 Z1748 43),(R u57 Z2502 57)⟩,⟨⟨(R Z551 u44 44),Z3564,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1263 u90 90) u91 91),Z1905,Z2642⟩,⟨⟨(R u71 Z720 71),Z3749,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1482 26),Z2126,(R Z2776 u56 56)⟩,⟨⟨(R (R Z895 u66 66) u90 90),Z4018,(R (R Z895 u66 66) u90 90),(R (R Z895 u66 66) u90 90)⟩,(R Z1609 u64 64),Z2346,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3385,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4144,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1799,Z2542⟩,⟨⟨Z590,Z3602,Z590,Z590⟩,(R u27 (R u26 Z1377 26) 27),(R u70 Z1950 70),Z2675⟩,⟨⟨(R Z761 u8 8),Z3782,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1509,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2818⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4037,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1634,(R u43 Z2395 43),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3443,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z4160,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1837,Z2580⟩,⟨⟨(R Z628 u69 69),Z3645,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1394,(R u71 Z1994 71),Z2701⟩,⟨⟨Z792,Z3830,Z792,Z792⟩,(R u27 Z1539 27),(R Z2271 u107 107),(R Z2854 u120 120)⟩,⟨⟨Z984,Z4084,Z984,Z984⟩,(R u65 Z1679 65),(R Z2433 u107 107),Z3256⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3500,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,Z1158,Z1860,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1454 u25 25) u61 61),Z2048,Z2739⟩,⟨⟨(R u65 Z837 65),Z3868,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1569,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z1011,Z4101,Z1011,Z1011⟩,Z1720,Z2470,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3316 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1025 u5 5),Z4107,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,(R Z2483 u110 110)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3512,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R (R Z1187 u8 8) u56 56),Z1880,Z2621⟩,⟨⟨(R u7 Z691 7),Z3718,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R u57 (R u43 Z2067 43) 57),(R Z2750 u125 125)⟩,⟨⟨(R u26 Z854 26),Z3877,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1582 u91 91),Z2333,Z3084⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1056 u69 69),Z4133,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u43 Z1760 43),(R u121 Z2516 121)⟩,⟨⟨Z565,Z3572,Z565,Z565⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R u6 Z1918 6),Z2647⟩,⟨⟨(R u71 Z729 71),Z3759,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1488 26),(R (R Z2143 u44 44) u58 58),Z2787⟩,⟨⟨Z902,Z4024,Z902,Z902⟩,Z1616,(R u43 Z2383 43),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3410,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),(R (R Z4149 u56 56) u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1823 u44 44),Z2554⟩,⟨⟨(R Z604 u5 5),Z3615,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1382 27),(R u7 Z1967 7),Z2683⟩,⟨⟨Z772,Z3789,Z772,Z772⟩,Z1522,Z2260,Z2824⟩,⟨⟨Z952,Z4043,Z952,Z952⟩,Z1639,Z2406,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3470,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1130 7),Z4165,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1844,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3661,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1421,(R u71 Z2003 71),Z2713⟩,⟨⟨(R u1 Z808 1),Z3840,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1545 27),Z2283,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z991,Z4089,Z991,Z991⟩,Z1695,Z2450,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,Z4111,Z1034,Z1034⟩,Z1736,(R Z2487 u110 110)⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3522,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,Z1200,Z1886,Z2627⟩,⟨⟨(R u7 Z700 7),Z3724,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,(R u57 (R u43 Z2076 43) 57),Z2758⟩,⟨⟨(R u26 Z863 26),Z3881,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1587,Z2337,Z3088⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z4137,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,(R u121 Z2525 121)⟩,⟨⟨Z574,Z3578,Z574,Z574⟩,(R u27 Z1339 27),(R u6 Z1924 6),Z2655⟩,⟨⟨Z739,Z3771,Z739,Z739⟩,(R u26 Z1493 26),(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z2800 u120 120)⟩,⟨⟨(R u27 Z913 27),(R (R Z4028 u56 56) u120 120),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1622,(R u43 Z2387 43),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3417,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4153,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1827,(R Z2565 u58 58)⟩,⟨⟨Z613,Z3620,Z613,Z613⟩,(R u26 Z1386 26),(R u7 Z1974 7),Z2693⟩,⟨⟨Z781,Z3806,Z781,Z781⟩,(R Z1530 u90 90),Z2264,Z2844⟩,⟨⟨Z975,Z4047,Z975,Z975⟩,(R u1 Z1649 1),Z2416,Z3243⟩⟩,⟨⟨⟨Z448,Z3475,Z448,Z448⟩,(R u71 Z1146 71),Z1848,Z2597⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1425 u90 90) u91 91),Z2013,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3859,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,(R Z2300 u61 61),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z998,Z4094,Z998,Z998⟩,Z1701,(R Z2459 u64 64),Z3294⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3327,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1041,Z4116,Z1041,Z1041⟩,(R Z1744 u66 66),(R u57 Z2496 57)⟩,⟨⟨Z528,Z3548,Z528,Z528⟩,(R (R Z1215 u72 72) u120 120),Z1895,Z2637⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R u57 Z2083 57),Z2762⟩,⟨⟨Z878,Z3885,Z878,Z878⟩,Z1593,Z2342,Z3098⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3380,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),Z4141,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1796 u67 67) u107 107),(R u121 Z2532 121)⟩,⟨⟨Z578,Z3593,Z578,Z578⟩,(R (R u27 Z1347 27) u59 59),(R u70 Z1941 70),Z2662⟩,⟨⟨Z755,Z3776,Z755,Z755⟩,(R u26 Z1499 26),(R u43 Z2183 43),(R Z2805 u120 120)⟩,⟨⟨Z928,Z4034,Z928,Z928⟩,Z1627,Z2392,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3437,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4157,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1832,Z2570⟩,⟨⟨Z622,Z3641,Z622,Z622⟩,(R u26 Z1390 26),(R u71 Z1988 71),(R Z2698 u120 120)⟩,⟨⟨(R Z789 u72 72),Z3823,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u27 Z1535 27),Z2268,Z2849⟩,⟨⟨Z979,Z4081,Z979,Z979⟩,(R u65 Z1670 65),(R Z2429 u107 107),Z3247⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3491,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u71 Z1153 71),Z1852,Z2607⟩,⟨⟨(R u70 Z664 70),Z3696,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2035 u8 8) u56 56),Z2733⟩,⟨⟨(R u65 Z832 65),Z3863,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1562,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z1002,(R (R Z4098 u56 56) u120 120),Z1002,Z1002⟩,Z1710,Z2467,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3335,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1051 u69 69),Z4120,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u43 Z1751 43),(R u57 Z2503 57)⟩,⟨⟨(R Z552 u44 44),Z3566,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u26 Z1283 26),(R u6 Z1909 6),Z2643⟩,⟨⟨(R u71 Z721 71),Z3750,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,Z2135,(R Z2777 u56 56)⟩,⟨⟨(R (R Z896 u66 66) u90 90),Z4019,(R (R Z896 u66 66) u90 90),(R (R Z896 u66 66) u90 90)⟩,(R Z1610 u64 64),Z2348,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3386,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4145,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1800,Z2545⟩,⟨⟨Z596,Z3603,Z596,Z596⟩,(R u27 (R u26 Z1378 26) 27),(R Z1952 u110 110),Z2676⟩,⟨⟨(R Z763 u8 8),Z3783,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1510,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2819⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4039,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1635,Z2396,Z3211⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3445,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1124 7),Z4161,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1839,Z2583⟩,⟨⟨Z633,Z3651,Z633,Z633⟩,Z1395,(R u71 Z1997 71),Z2704⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1540 27),(R Z2272 u107 107),(R Z2855 u120 120)⟩,⟨⟨Z985,Z4085,Z985,Z985⟩,(R u65 Z1682 65),(R Z2434 u107 107),Z3257⟩⟩,⟨⟨⟨Z474,Z3501,Z474,Z474⟩,Z1163,Z1866,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3712,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R (R Z2060 u72 72) u120 120),Z2742⟩,⟨⟨Z840,Z3873,Z840,Z840⟩,Z1570,(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1013,Z4102,Z1013,Z1013⟩,Z1721,Z2471,(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3317,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1027 u5 5),Z4108,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,(R Z2484 u110 110)⟩,⟨⟨(R u43 Z487 43),Z3515,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1190,Z1881,Z2624⟩,⟨⟨(R u7 Z694 7),Z3719,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,(R u57 Z2070 57),(R Z2751 u125 125)⟩,⟨⟨(R u26 Z856 26),Z3878,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1583 u91 91),Z2334,Z3085⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3352,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1057,Z4134,Z1057,Z1057⟩,(R u43 Z1763 43),(R u121 Z2519 121)⟩,⟨⟨Z566,Z3574,Z566,Z566⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R u6 Z1920 6),Z2649⟩,⟨⟨(R u71 Z730 71),Z3760,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,Z2158,Z2788⟩,⟨⟨(R u27 Z903 27),Z4025,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1617,Z2384,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3412,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4150,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1824 u44 44),Z2557⟩,⟨⟨Z609,Z3616,Z609,Z609⟩,(R u27 Z1383 27),(R u7 Z1968 7),Z2687⟩,⟨⟨Z775,Z3791,Z775,Z775⟩,Z1523,Z2261,(R Z2829 u56 56)⟩,⟨⟨Z964,(R (R Z4044 u56 56) u120 120),Z964,Z964⟩,Z1640,Z2410,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3471,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u71 Z1139 71),Z4166,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1845,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3663,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1422 u90 90) u91 91),(R u71 Z2004 71),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3841,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1546 27),Z2289,(R u121 Z2936 121)⟩,⟨⟨Z992,Z4090,Z992,Z992⟩,Z1696,(R (R Z2456 u44 44) u64 64),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3321,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1035,Z4112,Z1035,Z1035⟩,(R Z1741 u66 66),Z2488⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3524,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R (R Z1212 u72 72) u120 120),Z1889,Z2628⟩,⟨⟨(R u7 Z701 7),Z3733,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),(R u57 (R u43 Z2078 43) 57),Z2759⟩,⟨⟨(R Z868 u2 2),Z3882,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1588,Z2339,Z3095⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3375,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1069 6),Z4138,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,(R u121 Z2528 121)⟩,⟨⟨Z575,Z3579,Z575,Z575⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u6 Z1925 6),Z2656⟩,⟨⟨Z745,Z3773,Z745,Z745⟩,(R u26 Z1494 26),(R (R Z2167 u105 105) u122 122),(R Z2801 u120 120)⟩,⟨⟨(R u27 Z916 27),Z4029,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1623,(R u43 Z2388 43),Z3199⟩⟩,⟨⟨⟨(R Z391 u25 25),Z3432,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨Z1105,(R (R Z4154 u56 56) u120 120),Z1105,Z1105⟩,Z1828,(R Z2566 u58 58)⟩,⟨⟨Z616,Z3632,Z616,Z616⟩,(R u26 Z1387 26),(R u7 Z1976 7),(R Z2694 u120 120)⟩,⟨⟨Z784,Z3816,Z784,Z784⟩,(R Z1532 u90 90),Z2265,Z2845⟩,⟨⟨Z976,Z4077,Z976,Z976⟩,(R u1 Z1650 1),Z2418,Z3244⟩⟩,⟨⟨⟨Z451,Z3479,Z451,Z451⟩,(R u71 Z1148 71),Z1849,Z2600⟩,⟨⟨(R u6 Z651 6),Z3689,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,Z2016,Z2729⟩,⟨⟨(R u65 Z826 65),Z3860,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1552 27),(R Z2301 u61 61),(R u121 Z3026 121)⟩,⟨⟨Z999,Z4095,Z999,Z999⟩,Z1704,(R (R Z2460 u44 44) u64 64),Z3296⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3328,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1043,Z4117,Z1043,Z1043⟩,(R Z1745 u66 66),(R u57 Z2497 57)⟩,⟨⟨Z533,Z3550,Z533,Z533⟩,(R u121 Z1260 121),(R Z1900 u69 69),Z2639⟩,⟨⟨Z709,Z3742,Z709,Z709⟩,(R Z1480 u125 125),Z2117,Z2770⟩,⟨⟨Z884,Z3886,Z884,Z884⟩,Z1599,Z2343,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3382,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1076 6),Z4142,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1797 u67 67) u107 107),Z2537⟩,⟨⟨Z579,Z3596,Z579,Z579⟩,Z1375,(R u70 Z1944 70),Z2663⟩,⟨⟨Z758,Z3778,Z758,Z758⟩,(R u26 Z1500 26),(R u43 Z2185 43),Z2806⟩,⟨⟨Z931,Z4035,Z931,Z931⟩,Z1628,(R u43 Z2393 43),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3439,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),(R (R Z4158 u56 56) u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1833,Z2573⟩,⟨⟨Z625,Z3642,Z625,Z625⟩,(R u26 Z1391 26),(R u71 Z1991 71),(R Z2699 u120 120)⟩,⟨⟨(R Z790 u72 72),Z3824,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1537,Z2269,Z2850⟩,⟨⟨Z980,Z4082,Z980,Z980⟩,(R u65 Z1673 65),(R Z2430 u107 107),Z3254⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z3495,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R u71 Z1155 71),Z1854,Z2610⟩,⟨⟨(R u70 Z667 70),Z3707,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1451 u25 25) u61 61),Z2038,Z2736⟩,⟨⟨(R u65 Z834 65),Z3864,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1563,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3052⟩,⟨⟨Z1003,Z4099,Z1003,Z1003⟩,(R Z1715 u2 2),Z2468,Z3303⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3337,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1053 u69 69),Z4121,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,(R u57 Z2505 57)⟩,⟨⟨(R Z553 u44 44),Z3568,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u26 Z1286 26),(R u6 Z1912 6),Z2644⟩,⟨⟨(R u71 Z723 71),Z3756,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1485,(R (R Z2138 u44 44) u58 58),Z2784⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z4020,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,(R Z1612 u64 64),Z2351,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3388,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1091 70),Z4146,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1803,Z2547⟩,⟨⟨Z599,Z3609,Z599,Z599⟩,(R u27 (R u26 Z1379 26) 27),Z1958,Z2677⟩,⟨⟨Z768,Z3784,Z768,Z768⟩,Z1511,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2820⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4040,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1636,Z2398,Z3231⟩⟩,⟨⟨⟨Z421,Z3446,Z421,Z421⟩,⟨(R u7 Z1126 7),(R (R Z4162 u56 56) u120 120),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1840,Z2586⟩,⟨⟨(R u6 Z635 6),Z3653,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1418,(R u71 Z1999 71),Z2706⟩,⟨⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1541 27),(R Z2274 u107 107),(R Z2856 u120 120)⟩,⟨⟨Z986,(R (R Z4086 u56 56) u120 120),Z986,Z986⟩,(R u65 Z1685 65),Z2435,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u43 Z478 43),Z3505,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1168,Z1869,(R Z2618 u59 59)⟩,⟨⟨(R Z682 u110 110),Z3713,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1457,(R (R Z2061 u72 72) u120 120),Z2745⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,Z1575,Z2330,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z1017,Z4104,Z1017,Z1017⟩,Z1722,Z2480,(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1028 u5 5),(R (R Z4109 u56 56) u120 120),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1731,(R Z2485 u110 110)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3517,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1191,Z1883,Z2625⟩,⟨⟨(R u7 Z695 7),Z3721,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,(R u57 Z2072 57),(R Z2752 u125 125)⟩,⟨⟨Z858,Z3879,Z858,Z858⟩,(R Z1585 u91 91),Z2335,Z3086⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3353,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4135,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1769 u3 3),(R u121 Z2522 121)⟩,⟨⟨Z568,Z3575,Z568,Z568⟩,(R (R u26 Z1295 26) u58 58),(R u6 Z1921 6),Z2650⟩,⟨⟨(R u71 Z732 71),Z3762,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2796⟩,⟨⟨Z905,Z4026,Z905,Z905⟩,Z1619,Z2385,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3413,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4151,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1825 u44 44),(R Z2562 u58 58)⟩,⟨⟨Z610,Z3618,Z610,Z610⟩,(R u27 Z1384 27),(R u7 Z1971 7),Z2688⟩,⟨⟨Z777,Z3792,Z777,Z777⟩,(R Z1528 u90 90),Z2262,(R Z2830 u56 56)⟩,⟨⟨Z972,Z4045,Z972,Z972⟩,(R u1 Z1644 1),Z2411,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3472,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1142 71),Z4167,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1846,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3665,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1423 u90 90) u91 91),Z2005,(R Z2722 u61 61)⟩,⟨⟨(R Z814 u25 25),Z3854,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u27 Z1547 27),(R Z2297 u61 61),(R u121 Z2938 121)⟩,⟨⟨Z995,Z4091,Z995,Z995⟩,Z1698,(R Z2457 u44 44),Z3291⟩⟩⟩,⟨⟨⟨⟨Z141,Z3323,Z141,Z141⟩,⟨Z1037,Z4114,Z1037,Z1037⟩,(R Z1742 u66 66),(R u57 Z2490 57)⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3545,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R (R Z1213 u72 72) u120 120),Z1890,Z2629⟩,⟨⟨(R u7 Z703 7),Z3735,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),(R u57 (R u43 Z2080 43) 57),Z2760⟩,⟨⟨Z872,Z3883,Z872,Z872⟩,Z1589,Z2340,Z3096⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3376,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4139,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1784,(R u121 Z2529 121)⟩,⟨⟨Z576,Z3589,Z576,Z576⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u70 Z1935 70),Z2657⟩,⟨⟨Z746,Z3774,Z746,Z746⟩,Z1496,(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2802 u120 120)⟩,⟨⟨(R Z921 u3 3),Z4030,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1625,(R u43 Z2389 43),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3433,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4155,Z1110,Z1110⟩,Z1829,(R Z2567 u58 58)⟩,⟨⟨Z618,Z3633,Z618,Z618⟩,(R u26 Z1388 26),(R u7 Z1977 7),(R Z2695 u120 120)⟩,⟨⟨(R Z786 u72 72),Z3817,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1533 u90 90),Z2266,Z2846⟩,⟨⟨Z977,Z4078,Z977,Z977⟩,(R u1 Z1653 1),Z2422,Z3245⟩⟩,⟨⟨⟨Z454,Z3486,Z454,Z454⟩,(R u71 Z1150 71),Z1850,Z2604⟩,⟨⟨(R u6 Z653 6),Z3690,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1431,Z2022,Z2730⟩,⟨⟨(R u65 Z828 65),Z3861,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1553 27),(R Z2302 u61 61),(R u121 Z3027 121)⟩,⟨⟨Z1000,Z4096,Z1000,Z1000⟩,Z1705,(R (R Z2461 u44 44) u64 64),Z3297⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3331,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1045,Z4118,Z1045,Z1045⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨(R Z550 u44 44),Z3563,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1261 121),(R Z1901 u69 69),Z2641⟩,⟨⟨(R u71 Z714 71),Z3746,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2124,Z2771⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z4015,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1608,Z2345,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3384,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),(R (R Z4143 u56 56) u120 120),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1798 u67 67) u107 107),Z2541⟩,⟨⟨Z580,Z3598,Z580,Z580⟩,(R u27 (R u26 Z1376 26) 27),(R u70 Z1947 70),Z2667⟩,⟨⟨(R Z760 u8 8),Z3780,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1505,(R u43 Z2188 43),Z2817⟩,⟨⟨Z937,Z4036,Z937,Z937⟩,Z1629,(R u43 Z2394 43),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3441,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z4159,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1836,Z2579⟩,⟨⟨(R Z627 u69 69),Z3644,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1393,(R u71 Z1993 71),Z2700⟩,⟨⟨(R Z791 u72 72),Z3825,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1538,(R Z2270 u107 107),(R Z2853 u120 120)⟩,⟨⟨Z981,Z4083,Z981,Z981⟩,(R u65 Z1676 65),(R Z2431 u107 107),Z3255⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3498,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u71 Z1156 71),Z1857,Z2613⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1453 u25 25) u61 61),Z2042,Z2738⟩,⟨⟨(R u65 Z835 65),Z3866,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1564,(R (R Z2326 u110 110) u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1004,Z4100,Z1004,Z1004⟩,(R Z1716 u2 2),Z2469,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3339,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1054 u69 69),Z4122,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u43 Z1754 43),(R u57 Z2506 57)⟩,⟨⟨Z562,Z3569,Z562,Z562⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R u6 Z1914 6),Z2645⟩,⟨⟨(R u71 Z726 71),Z3757,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u26 Z1486 26),(R (R Z2140 u44 44) u58 58),Z2785⟩,⟨⟨Z898,Z4021,Z898,Z898⟩,(R Z1613 u64 64),Z2353,Z3158⟩⟩,⟨⟨⟨Z368,Z3390,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4147,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1811,Z2548⟩,⟨⟨(R Z601 u5 5),Z3613,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1380 27),(R u7 Z1962 7),Z2681⟩,⟨⟨Z769,Z3786,Z769,Z769⟩,Z1516,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2821⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4041,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1637,(R u43 Z2399 43),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3462,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1127 7),(R (R Z4163 u56 56) u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1841,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3656,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1419,(R u71 Z2000 71),Z2707⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1543,Z2276,(R Z2857 u120 120)⟩,⟨⟨Z989,Z4087,Z989,Z989⟩,(R Z1687 u105 105),Z2437,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u27 Z480 27),Z3509,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1174,(R Z1874 u5 5),(R Z2619 u59 59)⟩,⟨⟨Z686,Z3715,Z686,Z686⟩,Z1459,(R (R Z2062 u72 72) u120 120),(R Z2747 u125 125)⟩,⟨⟨(R u26 Z847 26),Z3875,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1576,Z2331,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z1019,Z4105,Z1019,Z1019⟩,Z1724,Z2481,(R Z3314 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314781 ok2314781)
