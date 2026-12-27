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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 141304359002305) (lf 548883) (lf 548883)) (node (lf 8560081976655523119240) (lf 138552693194836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 1585320401457348640)) (node (node (lf 253975) (lf 3309863) (lf 253975) (lf 253975)) (lf 16040583343) (lf 119310502109321) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3277149) (lf 10537361557) (lf 10537361557)) (lf 16711622809) (lf 16040714443) (lf 13355929156955920744490)) (node (node (lf 12013838499) (lf 109961363914776) (lf 12013838499) (lf 12013838499)) (lf 4228341791) (lf 52233044189259) (lf 2023603))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (node (lf 129204361715875) (lf 126459138850916) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 1859683)) (node (node (lf 119307280507017) (lf 3440955) (lf 119307280507017) (lf 119307280507017)) (lf 483379) (lf 12175328519692063703115) (lf 128108608413863)) (node (node (lf 6375858207) (lf 3424615) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 123159329751240) (lf 59930565189709)) (node (node (lf 11611185315) (lf 123156577386536) (lf 11611185315) (lf 11611185315)) (lf 1144019871287591070) (lf 53332555816989) (lf 136905775456473))) (node (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 2064508) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 15504007331)) (node (node (lf 50029725442067) (lf 3293509) (lf 50029725442067) (lf 50029725442067)) (lf 103366442500260) (lf 6241755211) (lf 66527500755017)) (node (node (lf 35736342732825) (lf 3391859) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860077) (lf 1531274456545656852) (lf 1135037413930598572)) (node (node (lf 96218610196643) (lf 1523770) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 69825498701915) (lf 208915598639164))) (node (node (node (lf 117108257235091) (lf 3375385) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 44535120453701) (lf 128108474425509)) (node (node (lf 981871590655615122) (lf 3375445) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 5436465227) (lf 136904835670185)) (node (node (lf 864779649745649816) (lf 3391869) (lf 864779649745649816) (lf 864779649745649816)) (lf 12953559197) (lf 136904298930389) (lf 131407411994831)) (node (node (lf 101716168335525) (lf 119860189937736) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 140202833862875) (lf 141304358953183)))) (node (node (node (node (lf 1597587) (lf 141304224751841) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 126458467762266) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 141302345490649)) (node (node (lf 10604437650) (lf 3260715) (lf 10604437650) (lf 10604437650)) (lf 35737416605737) (lf 128107668906121) (lf 13208364209916567371814)) (node (node (lf 12684861589) (lf 3375457) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 15235080355) (lf 125354526933016) (lf 15235080355) (lf 15235080355)) (lf 8523341871) (lf 12765570287955625000986) (lf 16712130791))) (node (node (node (lf 1679533) (lf 3326211) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 138553766936676) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 119307817394325) (lf 3309885) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 129206375243971) (lf 131407143297191)) (node (node (lf 14966595743) (lf 3359083) (lf 14966595743) (lf 14966595743)) (lf 105015911276699) (lf 5704933395) (lf 68726792429645)) (node (node (lf 125905692598437) (lf 1376296) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260897) (lf 68725718605901) (lf 141303956185273))) (node (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 139654889193596) (lf 12684992683) (lf 12684992683)) (lf 6912794691) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3408201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366442385556) (lf 7315529805) (lf 66527500738601)) (node (node (lf 10625612834976808796184) (lf 3539315) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 11658630518499585654812) (lf 118761551593620) (lf 1135037413527748780)) (node (node (lf 95668787273890) (lf 109964048269376) (lf 95668787273890) (lf 95668787273890)) (lf 106115691323553) (lf 6510338079) (lf 17181941996))) (node (node (node (lf 10537345173) (lf 3162395) (lf 10537345173) (lf 10537345173)) (lf 4228243495) (lf 12101532530700077023240) (lf 130307766132933)) (node (node (lf 2214830107) (lf 3490133) (lf 2214830107) (lf 2214830107)) (lf 3825541145) (lf 5302214727) (lf 9150634525732254580904)) (node (node (lf 1008911880453062808) (lf 3506557) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 16980091053) (lf 136903762026649) (lf 140203773452495)) (node (node (lf 128104984289447) (lf 128656283091016) (lf 128104984289447) (lf 128104984289447)) (lf 9445602263833815416992) (lf 140202699612367) (lf 141304358756543)))) (node (node (node (node (lf 40134926082057) (lf 1157564759124410592) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994520702001000833058) (lf 139652607492186) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 141302345441441)) (node (node (lf 31338296188951) (lf 3309873) (lf 31338296188951) (lf 31338296188951)) (lf 106114751783085) (lf 8560262138234951729288) (lf 131407277777123)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (lf 94902964506261946789871642) (lf 1513254010252525640) (lf 129207851638955)) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 14899962058) (lf 25233924200))) (node (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 136354877866086) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 119309428072601) (lf 3440961) (lf 119309428072601) (lf 119309428072601)) (lf 12550824099) (lf 129207314800843) (lf 8781695141208057757862)) (node (node (lf 12819095703) (lf 3195245) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 6107586627) (lf 139104127639781)) (node (node (lf 1368103) (lf 105565599039546) (lf 1368103) (lf 1368103)) (lf 35738221944865) (lf 53332555767837) (lf 1153058410315186360))) (node (node (node (lf 801725406134829203) (lf 3260687) (lf 801725406134829203) (lf 801725406134829203)) (lf 15906250925) (lf 127007083520195) (lf 59930430971973)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (lf 4228276263) (lf 14027432139) (lf 128108608659657)) (node (node (lf 123705863954589) (lf 3424633) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 5570617367) (lf 61030076833839)) (node (node (lf 1384489) (lf 125357211287616) (lf 1384489) (lf 1384489)) (lf 106115557171361) (lf 8523604059) (lf 2089087))) (node (node (node (lf 954848893111279762) (lf 3490077) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702695) (lf 128106595147973) (lf 1062977070778040516)) (node (node (lf 2214830101) (lf 3424599) (lf 2214830101) (lf 2214830101)) (lf 66524816023593) (lf 7449731143) (lf 61030211084387)) (node (node (lf 3422855203) (lf 3408255) (lf 3422855203) (lf 3422855203)) (lf 4362592315) (lf 136903761928345) (lf 1076488969238724782)) (node (node (lf 97318121808009) (lf 139651399532616) (lf 97318121808009) (lf 97318121808009)) (lf 5570601027) (lf 1144037465621479582) (lf 140203773386943)))) (node (node (node (node (lf 110512261243017) (lf 1157563659344150720) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 1835104) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 1153045214564909216)) (node (node (lf 10330428900450345598984) (lf 3473719) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105564995961004) (lf 58829979623499) (lf 131407277777095)) (node (node (lf 4228112411) (lf 3457381) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 123709085556937) (lf 1062978719843958954)) (node (node (lf 1315106069726666786) (lf 105564391079976) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 140200551866527) (lf 122060489179290) (lf 206716307046456))) (node (node (node (lf 1204243) (lf 3178761) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 136355146301546) (lf 3288703013) (lf 3288703013)) (lf 1026937276964839618) (lf 15369789635)) (node (node (lf 7969822186296669536392) (lf 3490115) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685041813) (lf 1053962173398221003) (lf 1908841)) (node (node (lf 1318945) (lf 3309935) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 51132995510293) (lf 139104127639725)) (node (node (lf 6912548903) (lf 123157785346106) (lf 6912548903) (lf 6912548903)) (lf 11806208975238511067168) (lf 68725718556701) (lf 2072701))) (node (node (node (lf 46731190542357) (lf 3195157) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 126457260597442) (lf 13134568224772871192612)) (node (node (lf 120407194820755) (lf 3178833) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103820822) (lf 15906513101) (lf 128108608430249)) (node (node (lf 106113677893785) (lf 3539321) (lf 106113677893785) (lf 106113677893785)) (lf 16980091067) (lf 188021991850006) (lf 69826438291503)) (node (node (lf 89464347826474012186542088) (lf 136352327729216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728417) (lf 8523604047) (lf 210015244501054))) (node (node (node (lf 2080579607) (lf 3326241) (lf 2080579607) (lf 2080579607)) (lf 12819226795) (lf 119310502125705) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3359067) (lf 6241361941) (lf 6241361941)) (lf 12953526425) (lf 14966989007) (lf 61030076801067)) (node (node (lf 3422904355) (lf 3539327) (lf 3422904355) (lf 3422904355)) (lf 8523358271) (lf 1117012018828214424) (lf 811059)) (node (node (lf 128105521225897) (lf 126458065109076) (lf 128105521225897) (lf 128105521225897)) (lf 97322144410151951708749891) (lf 53332690051153) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548899) (lf 141304358969569) (lf 548899) (lf 548899)) (node (lf 8560118005452542083208) (lf 139652204838996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235342531) (lf 1585320401457250336)) (node (node (lf 87421443301523) (lf 3408169) (lf 87421443301523) (lf 87421443301523)) (lf 8781505959783715651750) (lf 128106595131529) (lf 56631493189671)) (node (node (lf 12684861595) (lf 3162463) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 14966972615) (lf 131407546245323)) (node (node (lf 15235063971) (lf 116558433779736) (lf 15235063971) (lf 15235063971)) (lf 8523341883) (lf 51133398278219) (lf 1859763))) (node (node (node (lf 147339658756124) (lf 3227907) (lf 147339658756124) (lf 147339658756124)) (node (lf 129205167055019) (lf 128658162139236) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 119309428007063) (lf 3522875) (lf 119309428007063) (lf 119309428007063)) (lf 417827) (lf 113813212455107) (lf 131407143526599)) (node (node (lf 10805829787) (lf 3457383) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 696403) (lf 59930565189677)) (node (node (lf 125905692565667) (lf 125355600674856) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 51133398294605) (lf 136905775456441))) (node (node (node (lf 3422740499) (lf 3244301) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 2080894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5302198343) (lf 15772442819)) (node (node (lf 50031738724379) (lf 3342661) (lf 50031738724379) (lf 50031738724379)) (lf 103366442500244) (lf 7315497035) (lf 66527500754985)) (node (node (lf 53328528777241) (lf 3424627) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860061) (lf 119311307415701) (lf 1067481769849749676)) (node (node (lf 127004935774371) (lf 136351925076026) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744829) (lf 53332690034719) (lf 1711436585126035516))) (node (node (node (lf 10537312403) (lf 3424537) (lf 10537312403) (lf 10537312403)) (lf 7449485359) (lf 57729796874309) (lf 130307497681093)) (node (node (lf 981886983818403986) (lf 3391829) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362543145) (lf 5436465223) (lf 1117020816129425608)) (node (node (lf 1008894837821505688) (lf 3416479) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 16980123837) (lf 123709622493337) (lf 131407411994799)) (node (node (lf 92919941079177) (lf 123158724870216) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545760) (lf 123710025195679) (lf 141304358953151)))) (node (node (node (node (lf 1597603) (lf 141304224751809) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 1785946) (lf 58827026571307) (lf 58827026571307)) (lf 46734143692867) (lf 123710025179297)) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (lf 1369121227842879528) (lf 8560262142083443769540) (lf 13208337187768711561254)) (node (node (lf 846764701413228692) (lf 3408225) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116998273120665752) (lf 1712209) (lf 131407411962059)) (node (node (lf 12013887651) (lf 126454038577176) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 12765561280206010400794) (lf 17114783975))) (node (node (node (lf 13691617436) (lf 3350935) (lf 13691617436) (lf 13691617436)) (node (lf 1053944579064430763) (lf 139653278580836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 7181492323)) (node (node (lf 101715094446217) (lf 3350935) (lf 101715094446217) (lf 101715094446217)) (lf 1532083) (lf 129207314784459) (lf 135805189808295)) (node (node (lf 10671579287) (lf 3391851) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 745555) (lf 68726792429613)) (node (node (lf 15369314469) (lf 136350717116456) (lf 15369314469) (lf 15369314469)) (lf 35738356228129) (lf 68725718605853) (lf 141303956054201))) (node (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (lf 15906218155) (lf 6912860231) (lf 57731139264549)) (node (node (lf 87421711769747) (lf 3457353) (lf 87421711769747) (lf 87421711769747)) (lf 3825623063) (lf 6241755205) (lf 57731139051561)) (node (node (lf 10625756950164884652056) (lf 3252619) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 11658900734477227884572) (lf 14295793812) (lf 1957999)) (node (node (lf 126455112851618) (lf 116561118134336) (lf 126455112851618) (lf 126455112851618)) (lf 141300197744817) (lf 69825498701903) (lf 140754468831420))) (node (node (node (lf 117108525703317) (lf 3195163) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 12101532530700077006856) (lf 130307766132901)) (node (node (lf 1946378261) (lf 3539285) (lf 1946378261) (lf 1946378261)) (lf 8120639529) (lf 6375989323) (lf 1117020816129196200)) (node (node (lf 1335331) (lf 3539325) (lf 1335331) (lf 1335331)) (lf 16980091037) (lf 136904298930377) (lf 140203773452463)) (node (node (lf 101716168335497) (lf 1638472) (lf 101716168335497) (lf 101716168335497)) (lf 1597507) (lf 140202699612319) (lf 140204310388959)))) (node (node (node (node (lf 145138219417609) (lf 1157564759124410560) (lf 145138219417609) (lf 145138219417609)) (node (lf 10994736874783114616866) (lf 125359358771296) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 141302345375905)) (node (node (lf 31338296188949) (lf 3359031) (lf 31338296188949) (lf 31338296188949)) (lf 106114751783081) (lf 8560262142083443769480) (lf 128108608643271)) (node (node (lf 4228128799) (lf 3375461) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 1513262256791076940) (lf 1071986469458690250)) (node (node (lf 55528088969251) (lf 138548666662936) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117039) (lf 14899962010) (lf 206716307046456))) (node (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 138553901154406) (lf 3020251173) (lf 3020251173)) (lf 954875284611965122) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 3522881) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824083) (lf 129207314768067) (lf 9076843046387410583718)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 6107586579) (lf 130307900350669)) (node (node (lf 2751782947) (lf 109963645616186) (lf 2751782947) (lf 2751782947)) (lf 11806208975238779568176) (lf 68725987057741) (lf 1153058410315055288))) (node (node (node (lf 1220629) (lf 3293455) (lf 1220629) (lf 1220629)) (lf 12684992677) (lf 127007486189767) (lf 13134568226422340206660)) (node (node (lf 120407060603027) (lf 3244363) (lf 120407060603027) (lf 120407060603027)) (lf 4228276247) (lf 13758980293) (lf 128108608659625)) (node (node (lf 106113677910169) (lf 3449251) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 6375923735) (lf 69826438324303)) (node (node (lf 57727112241161) (lf 126456722931776) (lf 57727112241161) (lf 57727112241161)) (lf 141300197728441) (lf 6376087583) (lf 69826438225983))) (node (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 110514274869385) (lf 1062977070778040484)) (node (node (lf 4093911069) (lf 3473751) (lf 4093911069) (lf 4093911069)) (lf 66524816023577) (lf 7449862223) (lf 61030211084331)) (node (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 1117015867454554312) (lf 1144045712696787118)) (node (node (lf 128104984289445) (lf 119860995244116) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 1144037465621381278) (lf 1153061708850118878)))) (node (node (node (node (lf 11275534473) (lf 3162371) (lf 11275534473) (lf 11275534473)) (node (lf 129204227498147) (lf 136354475212896) (lf 129204227498147) (lf 129204227498147)) (lf 11953868503918762827842) (lf 1153045214564843680)) (node (node (lf 10330428900450345582600) (lf 3506487) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105564995961000) (lf 58829979607107) (lf 131407277777063)) (node (node (lf 6375596059) (lf 3506533) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 1008921229322191048) (lf 1071985919098699946)) (node (node (lf 95119098552483) (lf 109962437656616) (lf 95119098552483) (lf 95119098552483)) (lf 864796144299262110) (lf 53332555817045) (lf 141303956300009))) (node (node (node (lf 1543675923) (lf 3211529) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 138554169589866) (lf 4094042157) (lf 4094042157)) (lf 1026937276964864197) (lf 15369789603)) (node (node (lf 7969822190145161576584) (lf 3178821) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12013838485) (lf 1679437) (lf 66527500755045)) (node (node (lf 35736342749209) (lf 3342703) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 1531274456545771588) (lf 139104127590605)) (node (node (lf 6912532515) (lf 125356808634426) (lf 6912532515) (lf 6912532515)) (lf 11806208974138999439392) (lf 105180088500219139439820828) (lf 68726792364093))) (node (node (node (lf 1243008891927830546) (lf 3227925) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 1433647) (lf 126457663258823) (lf 13134568226422339960868)) (node (node (lf 120409073901723) (lf 3211601) (lf 120409073901723) (lf 120409073901723)) (lf 1396146674166186006) (lf 15906480325) (lf 136904835899593)) (node (node (lf 123705863938201) (lf 3187075) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 188022797156374) (lf 13503516619794991923246)) (node (node (lf 89464347826477860678582280) (lf 138551351017536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197695649) (lf 8523603999) (lf 1720444884026638398))) (node (node (node (lf 204823) (lf 3178789) (lf 204823) (lf 204823)) (lf 16040452267) (lf 119311039013061) (lf 1892455)) (node (node (lf 6241624093) (lf 3391835) (lf 6241624093) (lf 6241624093)) (lf 16711688377) (lf 16040730831) (lf 13355938164705535475786)) (node (node (lf 6644129827) (lf 92369177608216) (lf 6644129827) (lf 6644129827)) (lf 69823350956079) (lf 1117015867454455960) (lf 679987)) (node (node (lf 128104984289417) (lf 128657088397396) (lf 128104984289417) (lf 128104984289417)) (lf 13356277955) (lf 53332690051105) (lf 1148553160883421374))))) (node (node (node (node (node (lf 141841429446674) (lf 141304358969537) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034123400) (lf 123159932829786) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235375299) (lf 1585320401323032608)) (node (node (lf 10201784466) (lf 3457321) (lf 10201784466) (lf 10201784466)) (lf 35737416622125) (lf 128107668971721) (lf 61029808136231)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 16040714439) (lf 131407546245291)) (node (node (lf 11476983971) (lf 119856968712216) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 51133398278171) (lf 16510632114))) (node (node (node (lf 1417373) (lf 3260675) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 1867876) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 88520954912905) (lf 3178813) (lf 88520954912905) (lf 88520954912905)) (lf 417811) (lf 120410416455883) (lf 135805726941383)) (node (node (lf 10805829783) (lf 3506535) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 6107603027) (lf 68726792478797)) (node (node (lf 15369281699) (lf 126455112319016) (lf 15369281699) (lf 15369281699)) (lf 1581121) (lf 68725718605909) (lf 136905775325369))) (node (node (node (lf 5570224147) (lf 3260685) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 138555109113976) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 15772442787)) (node (node (lf 50031738740763) (lf 3162439) (lf 50031738740763) (lf 50031738740763)) (lf 101167016476820) (lf 5436448837) (lf 57731273269289)) (node (node (lf 53330676293661) (lf 3473779) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 14497259716) (lf 1135037413930401964)) (node (node (lf 127005338443943) (lf 138550948364346) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 6510338127) (lf 1711436585126035516))) (node (node (node (lf 117108525670547) (lf 3490073) (lf 117108525670547) (lf 117108525670547)) (lf 4228243499) (lf 12101532530700077023300) (lf 130307497681061)) (node (node (lf 981886983952621714) (lf 3424597) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362543129) (lf 6376005711) (lf 1117020816129425576)) (node (node (lf 1008911880453079196) (lf 3441021) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472877) (lf 136903762026697) (lf 140203773485263)) (node (node (lf 128104447402149) (lf 125357748158536) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 140202833862863) (lf 141304358887647)))) (node (node (node (node (lf 13020446866) (lf 141304224555201) (lf 13020446866) (lf 13020446866)) (node (lf 58827831894059) (lf 136354072559706) (lf 58827831894059) (lf 58827831894059)) (lf 55530236715075) (lf 141302345490641)) (node (node (lf 18143619768341) (lf 3440941) (lf 18143619768341) (lf 18143619768341)) (lf 1369129474381430828) (lf 7969930299079227113608) (lf 13208364209916567142438)) (node (node (lf 1302559) (lf 3440993) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 53331750412361) (lf 131407411962027)) (node (node (lf 15235113123) (lf 128653061865496) (lf 15235113123) (lf 15235113123)) (lf 106115691405487) (lf 12765570287405265141786) (lf 139654621749478))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 128658296356966) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840344261) (lf 6913024067)) (node (node (lf 119307280490633) (lf 3375425) (lf 119307280490633) (lf 119307280490633)) (lf 1466531) (lf 120410416439491) (lf 9076870068535266394310)) (node (node (lf 12819095707) (lf 3457387) (lf 12819095707) (lf 12819095707)) (lf 102816351084699) (lf 680003) (lf 13429720636300764741676)) (node (node (lf 15369347237) (lf 138549740404776) (lf 15369347237) (lf 15369347237)) (lf 35738356162593) (lf 53332555767885) (lf 136904835801273))) (node (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 12027736546106405347394) (lf 59930162520133)) (node (node (lf 102815008792731) (lf 3490121) (lf 102815008792731) (lf 102815008792731)) (lf 4228325399) (lf 7315497029) (lf 66527500509225)) (node (node (lf 10625756967207516225564) (lf 3375481) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953559227) (lf 118761551593620) (lf 69826438324327)) (node (node (lf 126455515512999) (lf 119859653066816) (lf 126455515512999) (lf 126455515512999)) (lf 141300197744801) (lf 69825498701855) (lf 17181941948))) (node (node (node (lf 14295441557) (lf 3244315) (lf 14295441557) (lf 14295441557)) (lf 7449600047) (lf 114912455614661) (lf 128108474179749)) (node (node (lf 4093878299) (lf 3359063) (lf 4093878299) (lf 4093878299)) (lf 8120639513) (lf 7449731147) (lf 1117020815994978472)) (node (node (lf 2617548835) (lf 3359103) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401632412) (lf 123709622395033) (lf 1144045712696983758)) (node (node (lf 128105521160359) (lf 136352864600136) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 1144037465621479630) (lf 140204310388927)))) (node (node (node (node (lf 145140366901257) (lf 1157564759124213952) (lf 145140366901257) (lf 145140366901257)) (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 1153045214564909264)) (node (node (lf 10330428900450345598996) (lf 3408183) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106114751766697) (lf 8560262142083443753096) (lf 128108608643239)) (node (node (lf 6375612447) (lf 3391845) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 114912858317001) (lf 1071986469458690218)) (node (node (lf 55528357437477) (lf 139648178307096) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117023) (lf 122060489179290) (lf 25233924152))) (node (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 139653412798566) (lf 4094009387) (lf 4094009387)) (lf 1026932878649893058) (lf 15504023779)) (node (node (lf 7969714099905612644488) (lf 3547567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416606373) (lf 981897982156300482) (lf 9076870068535266164902)) (node (node (lf 14966841503) (lf 3211631) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 1744981) (lf 130307900350637)) (node (node (lf 56627600613411) (lf 116560715481146) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238779568160) (lf 68725987057693) (lf 1121531562716496056))) (node (node (node (lf 15944596496403) (lf 3326223) (lf 15944596496403) (lf 15944596496403)) (lf 15906218149) (lf 127007486173379) (lf 13134568226422340206628)) (node (node (lf 120409073885339) (lf 3260747) (lf 120409073885339) (lf 120409073885339)) (lf 3422871575) (lf 15906480331) (lf 136904835915977)) (node (node (lf 123705863954585) (lf 3473785) (lf 123705863954585) (lf 123705863954585)) (lf 12685107373) (lf 188022797254726) (lf 69826438324271)) (node (node (lf 89464347826477860678582308) (lf 128655746220096) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557105825) (lf 69825364451407) (lf 210015244632158))) (node (node (node (lf 1677910035) (lf 3211553) (lf 1677910035) (lf 1677910035)) (lf 16040468655) (lf 114912455614601) (lf 1044961022799544484)) (node (node (lf 6241394717) (lf 3490135) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 14027448523) (lf 59930565173323)) (node (node (lf 3422871587) (lf 3473791) (lf 3422871587) (lf 3422871587)) (lf 4362592303) (lf 1008925627771322520) (lf 1144045712428351662)) (node (node (lf 128105521160357) (lf 123159530176596) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 1144036915530023070) (lf 1153061708850118846)))) (node (node (node (node (lf 13423018121) (lf 3187075) (lf 13423018121) (lf 13423018121)) (node (lf 129205167038635) (lf 138553498501216) (lf 129205167038635) (lf 129205167038635)) (lf 11953940561512800755778) (lf 9445746397715736690848)) (node (node (lf 119307280507029) (lf 3522871) (lf 119307280507029) (lf 119307280507029)) (lf 105564995944616) (lf 12175256455500821782594) (lf 135805324288199)) (node (node (lf 4228112407) (lf 3359079) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 114912791199944) (lf 1941613)) (node (node (lf 11342749859) (lf 116559507521576) (lf 11342749859) (lf 11342749859)) (lf 1144019871287689390) (lf 53332555817037) (lf 141303956299993))) (node (node (node (lf 1812111379) (lf 3227913) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 139653681234026) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 15772475619)) (node (node (lf 7969822190145161560200) (lf 3195205) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685090965) (lf 5436448843) (lf 57731273498697)) (node (node (lf 53328528793625) (lf 3482023) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 1531274456545771540) (lf 139104127590573)) (node (node (lf 6912598055) (lf 126456320278586) (lf 6912598055) (lf 6912598055)) (lf 106115691421881) (lf 1826911) (lf 208915598770268))) (node (node (node (lf 1243039678521843730) (lf 3277077) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 3288719403) (lf 126457663250626) (lf 130307766132963)) (node (node (lf 120409073868947) (lf 3244369) (lf 120409073868947) (lf 120409073868947)) (lf 1396149973103722518) (lf 1062963875027697860) (lf 136904835899561)) (node (node (lf 123708011454621) (lf 3219847) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 1540282755110715414) (lf 13503584176538449985582)) (node (node (lf 89464347826477860678565896) (lf 139650862661696) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197630113) (lf 105785658228184424664121374) (lf 1720444884026638398))) (node (node (node (lf 2080563219) (lf 3227941) (lf 2080563219) (lf 2080563219)) (lf 12819226791) (lf 128107132035269) (lf 61029942616135)) (node (node (lf 85837127663781805736280084) (lf 3440987) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416524441) (lf 13893198023) (lf 13355938164705535475754)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 1794139) (lf 203416228479026)) (node (node (lf 6789194545579406164104) (lf 1736788) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 1585320401457348688) (lf 141304359002361))))) (node (node (node (node (node (lf 1335443) (lf 141304358772929) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 125358956118106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1017924579749298371) (lf 123710025179345)) (node (node (lf 10604445847) (lf 3195179) (lf 10604445847) (lf 10604445847)) (lf 35737416622121) (lf 128107132035209) (lf 13208364209916567371846)) (node (node (lf 12684894365) (lf 3342687) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 16040845519) (lf 130307900334283)) (node (node (lf 12013854883) (lf 123155503644696) (lf 12013854883) (lf 12013854883)) (lf 69823216705567) (lf 12765570287955625001034) (lf 17114800375))) (node (node (node (lf 1679517) (lf 3293443) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 136354743648356) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 101715631349909) (lf 3277117) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 120410282221763) (lf 135805726941351)) (node (node (lf 12819112095) (lf 3539303) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 5704933443) (lf 68726792478765)) (node (node (lf 11611218085) (lf 128654135607336) (lf 11611218085) (lf 11611218085)) (lf 35738356260921) (lf 51133398294557) (lf 141303956185305))) (node (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (lf 6912811079) (lf 8634112179769926238370)) (node (node (lf 10404224882845128286226) (lf 3342663) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366039732372) (lf 6241787981) (lf 66527500738633)) (node (node (lf 53330676293657) (lf 3506547) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 14497259668) (lf 9298226494919463764140)) (node (node (lf 127005338427555) (lf 139650460008506) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744825) (lf 8523620447) (lf 141304224653501))) (node (node (node (lf 14295408787) (lf 3522841) (lf 14295408787) (lf 14295408787)) (lf 7449468971) (lf 12101532526851584983048) (lf 125909316706469)) (node (node (lf 1286173) (lf 3473749) (lf 1286173) (lf 1286173)) (lf 8120705081) (lf 7449747535) (lf 1049465172316979368)) (node (node (lf 1008911880453079192) (lf 3473789) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139101174472861) (lf 119311307448473) (lf 140203773485231)) (node (node (lf 101716705222823) (lf 126457259802696) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933327044768) (lf 140202833862815) (lf 141304358887615)))) (node (node (node (node (lf 1122313) (lf 141303956119745) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 138553095848026) (lf 58827831861283) (lf 58827831861283)) (lf 46734412128323) (lf 141302345490593)) (node (node (lf 18143619768329) (lf 3178801) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 8560226109437932765320) (lf 13208364209366475784230)) (node (node (lf 2214846491) (lf 3490145) (lf 2214846491) (lf 2214846491)) (lf 33539064487963) (lf 53331750395977) (lf 131407411765419)) (node (node (lf 8338730055520019054755) (lf 1245208) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405471) (lf 122610245001371) (lf 2039929))) (node (node (node (lf 148439304618014) (lf 3449251) (lf 148439304618014) (lf 148439304618014)) (node (lf 1417261) (lf 1884262) (lf 1417261) (lf 1417261)) (lf 125908377215173) (lf 6913024035)) (node (node (lf 119309428007061) (lf 3408193) (lf 119309428007061) (lf 119309428007061)) (lf 1466515) (lf 129206509461699) (lf 9076870068535266394278)) (node (node (lf 14966579355) (lf 3178861) (lf 14966579355) (lf 14966579355)) (lf 7010609527555859234970) (lf 679955) (lf 13429788191944845393964)) (node (node (lf 1026915284316102818) (lf 139649252048936) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738222010401) (lf 68725987057749) (lf 1153058410315186392))) (node (node (node (lf 12013756563) (lf 3244303) (lf 12013756563) (lf 12013756563)) (lf 12685025453) (lf 113812943986883) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (lf 3825524759) (lf 7315628109) (lf 136904835916005)) (node (node (lf 106113677910173) (lf 3408249) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 6376022039) (lf 61030076833871)) (node (node (lf 126455515504802) (lf 123158187999296) (lf 126455515504802) (lf 126455515504802)) (lf 106115557171377) (lf 6376087631) (lf 16980476092))) (node (node (node (lf 14295474325) (lf 3277083) (lf 14295474325) (lf 14295474325)) (lf 11879702699) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 6241361947) (lf 3408215) (lf 6241361947) (lf 6241361947)) (lf 35737953443865) (lf 6375989319) (lf 1925227)) (node (node (lf 2885984291) (lf 3383707) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 136904298930329) (lf 1144045712696983726)) (node (node (lf 128104447402121) (lf 138551887888456) (lf 128104447402121) (lf 128104447402121)) (lf 5033730115) (lf 1008928926708908190) (lf 140204310257855)))) (node (node (node (node (lf 145140367032329) (lf 1157564758855778496) (lf 145140367032329) (lf 145140367032329)) (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 1013431976446263456)) (node (node (lf 10330428896601853558792) (lf 3424567) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 97318457409704) (lf 1663051) (lf 135805726957799)) (node (node (lf 2080595991) (lf 3424613) (lf 2080595991) (lf 2080595991)) (lf 11584834534455803985946) (lf 123709085573321) (lf 1071986469458493610)) (node (node (lf 1315075283132653602) (lf 102265856147496) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 140200551866543) (lf 14698496154) (lf 206716307046456))) (node (node (node (lf 13825851550) (lf 3383707) (lf 13825851550) (lf 13825851550)) (node (lf 7315234859) (lf 1917034) (lf 7315234859) (lf 7315234859)) (lf 1026937276696404162) (lf 15772459235)) (node (node (lf 7969822190145161576596) (lf 3391811) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416606357) (lf 1053955576194228418) (lf 9076870067985174806694)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 51132995625029) (lf 139104127639757)) (node (node (lf 56628003282983) (lf 119859250413626) (lf 56628003282983) (lf 56628003282983)) (lf 11806208975238779502624) (lf 68725718556749) (lf 1153058409375531192))) (node (node (node (lf 46730922074131) (lf 3178773) (lf 46730922074131) (lf 46730922074131)) (lf 15906349229) (lf 113263121064130) (lf 13134550210374361710628)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973103820838) (lf 14027432133) (lf 136904835915945)) (node (node (lf 123708011454623) (lf 3506553) (lf 123708011454623) (lf 123708011454623)) (lf 12685107357) (lf 188022797254678) (lf 69826438291535)) (node (node (lf 89464347790445215167578120) (lf 1572928) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728433) (lf 69825364451359) (lf 210015244632126))) (node (node (node (lf 2080579607) (lf 3277089) (lf 2080579607) (lf 2080579607)) (lf 11745452199) (lf 128107668906183) (lf 1062975421309026468)) (node (node (lf 4093878293) (lf 3539287) (lf 4093878293) (lf 4093878293)) (lf 12953526441) (lf 14027448519) (lf 59930565173291)) (node (node (lf 6644097059) (lf 3506559) (lf 6644097059) (lf 6644097059)) (lf 4362592287) (lf 1117015867454554264) (lf 811091)) (node (node (lf 128104447385737) (lf 125358553464916) (lf 128104447385737) (lf 128104447385737)) (lf 6644392003) (lf 1843297) (lf 1153061708849987774)))) (node (node (node (node (lf 13423149193) (lf 3195139) (lf 13423149193) (lf 13423149193)) (node (lf 102816082649251) (lf 139653010145376) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 1153045214162190496)) (node (node (lf 119307817394327) (lf 3391803) (lf 119307817394327) (lf 119307817394327)) (lf 1466419) (lf 12175328513094859710530) (lf 135805324288167)) (node (node (lf 6375596055) (lf 3408231) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 123159329751244) (lf 68726792478821)) (node (node (lf 125905424130211) (lf 119858042454056) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689374) (lf 68725987057755) (lf 141303956299961))) (node (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 2031736) (lf 4094009381) (lf 4094009381)) (lf 4899528771) (lf 15504007363)) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (lf 12684927125) (lf 5167996997) (lf 57731273498665)) (node (node (lf 53330676293663) (lf 3359091) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 1531270608053633044) (lf 1135037413930598604)) (node (node (lf 10847144907794660253730) (lf 128655343566906) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691421873) (lf 6510338139) (lf 208915598770236))) (node (node (node (lf 10268876947) (lf 3326229) (lf 10268876947) (lf 10268876947)) (lf 3288719399) (lf 1646665) (lf 128108474425541)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149972701069334) (lf 1695823) (lf 128108474212521)) (node (node (lf 123708011454617) (lf 3375485) (lf 123708011454617) (lf 123708011454617)) (lf 12953559213) (lf 123709622493385) (lf 140203773485287)) (node (node (lf 97318121824421) (lf 116561655005256) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 123710025195727) (lf 141304358953199))) (node (node (node (lf 188435) (lf 3309861) (lf 188435) (lf 188435)) (lf 16040452263) (lf 128107668906181) (lf 57731273252903)) (node (node (lf 10805813403) (lf 3490139) (lf 10805813403) (lf 10805813403)) (lf 16711622825) (lf 14966972619) (lf 13355938164705535279146)) (node (node (lf 11476967587) (lf 105563317338136) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 52233044189267) (lf 2023651)) (node (node (lf 8560118009301034123428) (lf 136353669906516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235326147) (lf 12986944728738600452128) (lf 141304359002337))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x312e1798794989323d4488889a988f02bc0518050927f2fcc16b894112c6225241bc837127e1df2622c0070012191a621cbf3188323bc4b18940985f148c22384170aaa2a8429d4c1f88060ffc2474b55983e148c617894c92a30bcc0a387950c022d544a84c3f86761f025bfcb7f185130f65be894c9877148c6164c3986b20e6a61bc5e10c3530d6291853a9867244c617c837185d30c61698556985f23b4616c07b0aad2ebe3638baf15c530ae17f87b09853148c29e4c27929e1e5a612cbaf0ca9298e3be8a630f2d308e35c848e98431e544a6883712da2e1a60fc2ed0f29307625b8590916712dc2cc4835906a22ca60dc74d0d0d30662e387d4982f148c2d7853d182b2d843e14c13906e24fc5f94c1185420b62607c1b90d1129965328916981b1aec3c84c0b85ce1e5a604c6b90f21301e3a68688980b1b241758796882b10543294c03881a10fc2334c018a5a206a5ffc07b06e20b625d8c14717612ff62d787bc97f71c7c3df4bf98c4a1c8420c865297ef224c4b7886097eb1e1c3c24bf385421df25f8c7fd0f912fbe16b8aed112d207e4ae881e908321040174bed887a15625f5c07b0ab12fa611f823907752f9e03d82da97cb1d345ca4be38db21ab241fc83f00452f862de861a97bf2f643e04a6794ce2542588c6c7082e194a40ecb110ca5206e40e881a97bb111c2aa4bdb92ae2c5429e4bd992ca20be41789510f292f5e20b8bd58ca6246429d4bd3805e1d6c42989051271126624d84991509233e4ad88ce97a30ff42698438979f20dc4b68a7286cb0d9c1b24bcd89b2135c3384bcb838e1aca5e3cbc717931cec3e44bc7964e1f225decbbd14492f0e3e4873b0e7a2f0a5e2c6350ce92f0e0158bc186ce1f325dfc01101352ef64f586cb13512eee5dd89e70d9626925ddc6bd0d7e266a5dcc30302be02ea5dbc36305852ed622986ac97671da401b4bb186e20ed25d7cabb0f212eb614a82069757253c52a4ba9929e1e425d3c1c104052e964b98ba396861e42465c93d119520c623388cb106225543c84ba18e3a19c25cfc62103621ada5cec5bf0c012e6e21e86b697330e0c5ae4b9784c60ee2474cb0f129d20ce47487931066255a5cac3790fad2e4e18087b297230c043d84b8f906e23b42aa4b8d8f7a2e2e581895e9713171c5c3c3790fb12e162e38b5d17072bbc2aa4b8192a623c25bfcaa10aa92df64b788ec96f72b944894b79888e1a1a5bbc6370f092dd603380dd00a12d462728b509207256c481485585560d34160482b805e20ac42a4b738a5616fc2c44b7181ba1662471c8e312c6242a5b7c7570fa92db61ac87ce96d7037419c4b6986c61f325b3cb0312252d965888ae296c710bc3384b6194ca23925afc6230d152d762e387d896b71da43f94b59960624225abc27d006d2d56417890c952f2a5c4b64b538b96180c5a8c4e70fa92d3e17d87b2969b1b043cb491592c624525a5c95710cb24444324aed95da1f5a5a4c74d0d1d2d1e2158544968b224c456c96f11592d0e417895090d3256c4344b4192a2254c4584b3f8dc22c3259ec13507412cee3ec84f30fad2ce6155833290d725744354b37960a1f6259ac55509e21f52599c83712da1f62598c35906652cbe15f8676965b10c40154b2b867e1f02442c83111092ca62128544964f1cf40154b258dae2c8e18287b096431f0458fc94f163b258c4b0482d8b3e20b44b087c09637203c3d74b1985f61ec258bc39114e90d961b2802a962b20cc4744b1390161eca588c53f1233246449e88e6961f258c4714b0d85fe1ed2585c2f7161306ac0ff4b078fae2c164a68b0392de25b2580cae512992bfe55d879695fb167c3e04afb92da20dc4a6879495f320043e44af78d9e1eba466c83311992bd62b287ae95e7112c2aa84f30d0d2bc63ee8aef91e22bb64a9897295d718ac3be4ae98a56173c225855495cf20dc4a68796911321bc49b888895cb25bc48e4ae3882e195a570c6230ca92b7e3c388030ade1eca56ec4310a862b6e1638ad986c20d7c0154ad78a4a1df256ac6750ce6136c2194ad38a0a2b22568c2250e352b3e0e186d70d652b363c487849597189438f86fa925325bc4944ac9850200da563c4d5049600aa562c4d50b2d2b0e2ab807b130d2b0626a87c8957f085419a4abd8c761e1255dc91512c6253a55cc08100fe2ad255bc899124724f44914ab5837606f4535ca6b00092ace029853c956304d42c94aaf81ba164a556c38f06652aae4188918955301ec16c4aa7882e14ea552c1b905ad2a8e22389870ae2278a550ca9711d92a7e2f58a9d8bd200da54dc78b153318f43c24a97906e238254ac35d14f52a4e1ae8a9186b600aa547c2b1151b0acc0064a8b8e2a1c6c12b8a8989aa00aa426c27d031d2106426882180462084420481b90360012543c64309661c62542c0050046206c4ad883e95070b5c540c94d14ff25bc4494a7d9096256c46c4a7b8e721cdc0154a79896229de2f4859094eb0aac1a6833294e70e0c3eb4a71882e278a537c44f14db12b42034a6b805e207c4ae884c94d321340174a678f7a2996417896494c724fc4b7894c94c30ffc1fe871294bf0b9c4eb4a5d83861aca52dc19d05892966036854894af275c52ac2e70f29294e0d5867494a3293c17582e703562662527c2e10581293651f8a250d7628ba525c1010055) (q (ReplayFast.packedGroup 6 0x335c6c8c71f0ca5363e5c389b09b1b18943294d8b946e1c7c5124d8987061f626c3c5070eea361601885f29b0719142f8c2ad0f0917b62f880330bd9360632187849aff18fc3564d7d855a1e140c182c09af70b0c16482ad035d35e617182e512f535de31b84290966152c38989110b2e1ccc5254d7584ee00da6b9c07b130935c63218645001935be14b8251048a1c526afc3fd084a258a4a9c007055e254a670c6af0d6e11dc3764bc7804e037a5d8c62303722b3e47a868b12df154416d49638e2624443a4495d85c20c045d8898e92a7019c4a5c2c50586094c0d749498daa1ed24a3c37105c60eca4a2c6370852250e2598406926f1594498c6db0f692446389824b0e3524160ca8ae091ff20345e348fb8f122b3a455c26f1abd008e4558022800b22ac0024879915621e242fc8ab10bd00be482802e904f24144134845926e2112414c9371051209649b882491ab24dc46a48239296208a43ec94b10f9216e4a5885a907b252c41e48f992ba24c2468c95d11a1221e4ae888690b3257442c485392a6214a47ac96319c10fe64b183f89173258c47d489f92c6227a45ac96f11f1228e45a88a290cf22d443348499222212207ec91101f922de48888fe911b244447a477d92921df2438c9470ef9214e4a1877c90a325143be43f9916e0fe2424c8b907f1090e446824281fb21c407e402f90a600ba422c851005d008e42480229087210c0114829908a008a002c8290009209e4138004904b20940024823904600126b6c6b90d8626a40d586c113d610bc33a8d6b8c7218ec6b4c00d1acf019c2a54ad18c8a2b42449c2ed11252dee3118b7a97af1af45eb4c5f809e317a580c623160134f631b8d3c969318ac5a44d2186123482591c6dd1645345e1848d1696630aac5984bcb8c822f2a567c641159d359617d88549a070bdc6814cd589a63352476c6dd0f69224e03d8795129a25bc44988ed17db0b7416c81b10ef62fb435a4d63833a069c1144d618ef20a8c0cb86549abf091414c4d5d8c6e1ccc3394d5b803202ea6acc4b10b212bae1a987cc9283258c4a08aea9aaf12c43894d55896218f43b08712927b12c4284492d927a24b26a9cd3b0f2935465ec8bfa9a9f0e243eb4d4d803202f2592c7891649352e57d8c189a931c242cb4d478a562e0a6a2c5d113e524ae4b1892a9a8703fc1f14d418f0e1fd269fc42d0cf134f6399871309a619c269dc961129d34e609783329a6f0874198484b909600ba69ac24b045131962238c649a6709b413582d69a630e2c697c5cd0fb1211e0118905108d34b62cf89f29a571e1c3d84d29963a23ba693c62313ed207e40f80049183241446048bf929622fa692c33b0661348e3bd8c2c917b257445e4d218dc215c43db4d1f8dc21ec268ec74b0fa6156c21e86b09a3700640594d19830e06141984d17803215c405d4d158b3e1ef2689c07b130525864b189610f7d344630783de9a1f06ec31786889a1b146430b4d0b8e9a1f5253eca7d005d34261128330994b16f46524d0785560cc2682c6e10f69340e0d588549a030cec1f04cff824603fc0b14cfd8dba1ec267dc33b0f7d33e629589f292b710b4338474186720cc40818a8a8e7f1cfc0148740918b256c4624cf785420e0c18a4cf5804e00943a14cf38f9a0e7e2c9859104ae040c560802a873b0e7c018839c915b0b940a38c2d076a22b44764cf18d82111c3c88c3d0ab532fe4b2890d0b6a32fc3e04cef871633b62ed87d895db1a34490caed124133ae2e2860309c61552580c6bb0f262c043454ce9858a0b04084807099cf26fc19f89d497af188c5eb4ce585c60a84671c37105ad2f562928bd499c325043be446188c217f266fc41713c133760cf867299b70e5c3fa4cd98a4a2a9a56bc41715ae194c555894499af188c3128a2c9883040c2cb4bf397e63104616484b92b6212a66ac3fd096d2dee3438b7b0ca5334e3be8c410aa933463fd87f30722206262dc8ed12de316a667c7fd0f0e1fca666c71f0f79332e4778bea999320141cd48e592a62392663c75f0fe5245e4a98916998b23d448889770fa9218e4a98862996f32dc4ba4cc3900a1eca660c7110b3132fe0798600997b18ac3a68c0e9977019c161489d916a227265cc6370ce132de4918686996b0dbc1f24cb3835607f2658c04f01bd32be3a58714995b0c0c1ef4cab888e32a62aa868715cf248c479491d95ce2472653cb050fa932965d287d49947314c3ea48f18f7a25944a988f10aa932865a18798993f070c3574c9d963e1e4a64dc2ab16ed326636786ae992f1e4464ac8e90a75324e157878498730d8c61c4c918c6a06ac3698674991f102429d4c8d86e61f5a645c07b05ca30b41bc8c4905b132263128654990f0b6455c82d6909f213c0174a6794ce1e42642c07b1907111c2ac4c8192e6254c4788c2c92db2b9c4b64c7f8a5616fc6164c7d96b21802487c911121d31ee17083df14a131e62958c2c98ef051c6168c7592121802639c7eb0e2531c63898783066531be5ec87bc92132df44844c6d8eea1c4a635cb8b0f8131a63de8c6797161f52632c62b0d0d318e03382c687530ea43004c6180da0c2a62fcc450f093176204848c8e1b1c3419c4c5b929a1e4262cc71d0ca5315e0a3860098ab25cc44bc953112d314e4b98c5192a62482627c977162a14ea626c63d0e25) (ReplayFast.packedGroup 6 0x3ce636a84569e6f0e4440287f69e6b1a2c03c81b49e6710642088a849e6316bc3e04f2f906e257a654c62b19513cb63b08da49e5713fc2cb4f29825a0e6a0b4c16902c2182c09387f69e4f04a40b24f258e6a1ccc0154f23837218b416d8f2180fe208a78fc3011e3b01b41614747804e00943a3486786760b1a1d6c55915ce1a2a0edc1b900f6111c362801117d623cc47b888510ce22740ed8099075a0b7278dc449089629aa78cc36906d600aa785cf0b05b13c5e6798f158f9a1f241ad835d09b600aa789c5591e2323d44774f0f87f61172786c5c51b613c2e47a88949e13247c3444f0793ba0dc44e34f058666092419c4f038246185a69acb39066e09e469a4f01835619ca772c6211dca194a77fc2d91dda0ddc4254efb8f921f3412b8efb0056136430a861f07a23bf609481609df704242a34ef9897e106a765cecb0ca53bde0d58ef58e6a1ccc16082c5021200aa779c2f910a93bc631f8eef8c820032776c2d904d20b6a21fc52d087e1562775c66b0cda13726d2c7831b493ba636487929dcf057c05e4ee5881215122eac5d50fa932263648c889dc714942c44ee1889a156276fc5230aae30f43ca46f3914225cc3794edd80a6151a379c3130de61f5a76dc95f116a161a76cc8a312d53b5e58a88709dab148c4ce4ed389ea1472768c5d114153b3e23883fb08693b365348e55106d2bde3c48af69783100427e845691ff2f0447f4ecb95562142593c73b164d3b26088814c9d8f395447a41d983ba076412f828c9d8b008c46f4ec38abe39a2760c6870eee155275fc5b51d7b0d0c3e04ebb921a32fc70e883e9d730d043df4eb78e4e1efa75ac5451d670ff4758c4d308693abe410813f050e29a2756c44708c93aae41e88429d53149429d4ea7887e3a72752c14501f21802743c627117e106a735ce87029505ee0bd8e6a9d4715c44984ea18ce619dc36d84329d3f16bc4fe4cb78eae111465b8b6e9d3b14b42aa4e9b8a5623d274cc5230aa925262b889489d2f0dcc5ae4e9586e61f62749cd970b2d3a462b28e689d1f202c4eb4e8b9d161642061c5a101853a3632287848187030c2c44b9b83622e6a745c12f0b2d3a260a48e87908a21da742c603098e1802741cb9914313a0639887ce9cff082438a4e7d86821efc11b83129cf71cac4824e098542382273cc06502150c5e18983170552032273bc5671cd12a0e36181b915061e4a73ac33f028e0ed2696c5af1a59371642580f11b8939ce08b80410191240631186bf0cad16ee2dd8829120138762d98e1c9ce300ec29785569cdf18dc33b4e6d8e9a28c2735c6f7042539a621785449ccf14bc02085569ccb10a42a24e6390d220fa37cc6f90425398649188509cbf1ecc72ec6db0ae92cd62ec8b349cb717645c18b6e96a3172c5a8440f9096103c53443678f921f341b3839e9cb31e2435b4e5780e63042207c83f081e207a72ac6290c4e207a729c5c71c7139463a68a168a4f149c294881e990332045ae4e4f8c6e19ca726c84b14d2213c411883f1c4a103a725c185044d38fe2b88e3e9c9300842884e4784c609ac0ea4e4587e623d2207c527081e14ea5a8cb510bf9390e20b865a9c831f641b989d69113032444482129c7f1b6c3d74e3d8ae237b271dc64504361c5271cc5230aad38de09f83b49c6b18dc39a86769c630044235436786ce0d9456084db0b2e38c42a5439f8f9a0e7c3e44e2f94f61f2a679c7cd0f92095c6798e2f0e621cec01581030212165c2a58e3389fe33524bcc979062938be3e687c904ae33cc717810900562b042cb8e318092365a717c2570a8e152c2b284db086a00ac1fe8c409c5b17046c44e2b903638a646c851097b72f6c3ca4e278eaa1f5a4bcc8a312f138962d885ad1041388e293852910352a9e292859b154d1cbe3978023126538863c98bcf979e253270fc74d14e514c629888f4836b06dc0da8a6a994f329c3c9459d8b3a387628785fc9c3725cc5a18e198f2228fa6eccdd90f21385e46288ba9c2b170450c4e13919e20fa5c7cb8f129938461c18dbc9c1f1cc43e44e0d888e27aa705c3070f6d38261c182d89c0f32046c44e058c561d3447a89710fa9380e28284569c0330b44c74dff8c5628ba6fec6350d9e1e243564dfb8f2a37666ec894c9bf318d43384df7870e0e144204df58c4a23d26f6c7891bd937ce61689949be30e0c5ae89730542214a6f2c5691bc937be42d88429bdb1b543d74deb8c4618944de875f137d001620e8005118537a6311862513f21d7c4fd4de7854223d26f2c3070f65378e3c387f69b87370c0634de18222010407480c69bbf188c3148dcc9bbb1f243e68ddb86ce29ea6eccb031b11375e6c48dd591ea25c26e9cac1080e374626d87c89b9f052441488769b9b13a42268005118d372e38e87c89b9316b420c853a9b8f27d42df89f29b8b21cc0a44dc390d629a26dfcdbf1b83171c2e88a049b7f287c2df8a109b7b0a8416b4dbb842e1c5a6dcc4f90a06124a6dbc2250e8136d62ab807b131936ce0378361058536c603d855a9b5f0bb4175897a9b5b04a40b14dab84f609fc0c74da9838e1ada6d3c03509fe369638d8911044d368e28184ff080d368609980869b3f36244be4d9d89f214826cdc50308b9301e3158c069b1f36246c74d959b2a366651e871f1455365e09780de9b2b28f46c68a2a9b27))) (q (ReplayFast.packedGroup 6 0x43de03690f585fa0b1252ec45714b943ce0d590f185ee0b02877c78b0f0908ee11f823b03a943b60c381c8a1d7061c3c250e992de30b2493cf79124d439e5778db0a1cb1b3c3c487b4a1c71e1c4028de4a0d3188c83448a782fe06ba1a5c8a7069543862b38546a1bf014c16450dd844a1c5286dc33b1a75436603682c69a7734ec3c84c1186e2304286bc2fd0ace01b46a650d586e239d2145c3b50776098414550d387221fd2868c80116d101de03b8098a19f0d143df416d8c5205b432a50cd8eb21f5c13490c4a197102432950c983223092478c9150ca518162e385230b5e23c211ec23d04820eea264c4cf09921812863c23b051543163118688a1871c7c3128bfb0caa430619d8191058142fe0be81aea17b0bc4774492186f2188c35f81b912421a2285dc07b12e62e0471c50b98f42151285bc5c1170d42d62d78b2a9f4f2e047d350b38b8e2aa46248db0a16303d41da50af8a5617445ee4d5f8852357a856c00701bd42ae3ec811d0aad42a61a385b90f81429e2db84130a75429617382dca1471b3c3d850a19e9e107284fc82b120e177259acb7d16062cd284ec1a5058d426e1bd87590fad42664b9897111ca2c745d0853aa12f2d847d450958b4a31ba849c33f0f7d424603882c6a11f0d141d9508d86f22aa2845c4b30b2104f609e8600a113100c22e5087847a0eca842c7ff0f99420e3c88abb0cad420606e8336a0ff1c7c32a507d8e521ef283dc6090be541e6030857a993b32743de50779d8a1442049c0930c0141d62d287bca0e7248c4ba8c18a0e316f4837c523195541b61ff8438a0d703742cb50698b5e105c32990679556259c3de506587fe10d2831c3ff2015418647a88951551417e2958dd51f9141760298bda974310245d087bc8d6b1dfc35a505b817602f40238088a0b301b42a3505789263c3c24a50558e66109c829c7130a0a101a828c6d30e91413e1ac8d069fc71e2c7f1496f8ef625ba758ca611d6141364e38cbd137d412e0048070a093089438c5041858a0b040849040a08f0aac160904586aa0d5c0155043855a18ec16282c10ce619d408484db2083095c015484d8c8a1c0c12a884d0e8140fe111833105021c5281ec3370b1e1c6281dc6d716193cd65728b7d1d8215542ad87570eee14b42978f349d832b945be8ec0a0730bfc180801aa06f15d481ac01b091d40ce14083a300661dca818c63b0ced40be1558f1ca05b03fc0704dc39172161c77187d909da046401e80eb04da21144278a6910de208c72a80c7054e23d22c6c58d0b0e04640778dc2a05729ec1b587cca053152c33782c6a04f071435744158e521052812ce1d0bfa180428680f31081408e22886b2a0430e543fb501f90021dac1c987f4a03b2014592501b97b21f042fdc5fb168140663eb8b3b022a098c5345017855e18f43c082ad001a0aac6d284d507fa100435b81c919221d2280ac5290546208a809c02312661cb2808c06700de0382795cf2b0b25235624f88d510dd403e0a285b10c01403616b82d9037201ec4c54e9d87da3a72805c4db086940262e887d4a00f159c05a500589a612d2190c2490641400e12782989e930bcc7a450018206037a7ffc62b10a53ff64b982e7105d3fee218854a9ff3091c1134ff7820a0f92659c2f719653fd631e878b0d6d3fce16182c705fe06ba7f8c5c70bf93fbe3ff87c89fd315642778556920b2b844828fe89fdb20346ee4feb832a3fa60c98a849fcf01ec04a4fe58ad637b2474c8e90a7d3d4e31e87631ea53f8e3af87f49fc3111c7efc52b0b7e15527eec0790ba638e27edc5d70fb13f662ec8b6e9faf20441f14fd18a563f427eac74d0fad3f4e285848e9fa317442ab4fcf9072004a7e6c56110061eca7e5c37d10813f262e887d89f8f14ac2df85569f8b14143fc4fc38b5e30d27e0c80b0f613efe2c88fbd8a0e1c4a7ddc7650bd21fea08ac113022a1f627dcc2730531097e134825f076514a6152852911e93ede271851289cb181427285109f6b102c5424fb38e3a354a7d8c0111132226c4658865111a38c404c8e390a1604e45f04bed912e2e045f64faf92e601ec44b82dc9f5b0d641634fab8b4a1f027d4c5250b4a14f27d3c97317113e961cb8330847308e41d94fa389de1a1a7d0c28107413e7e111839706712d063ca8b4107693e762ec84430aa9049609280bc9f371b5c3da4f998822208a7cbcb1f14a93e566e586529e1306e47844f9383921ada7c8c75310953e3e27e86b69f1b0e2c16c811f0fb13e2e26587bc9f1300f40634f878f2a3e1661e85589f0717043ec858906de02fc19948a79052229a773c56f1dcd3e061628f7f877a0b1a7bec4ed1ef70fbc24e4f79913a0b6a7bbc3c50c313dd61838ade9ee702042ab4f719052229c1a44f6f8bd616427b6c83712993dae1a683309ed309d414b4f67870e34ba7b2c3b901e60eca7b1c4c5098e30d27b0cf5f076a03d40788c289ebf03ec07b8c2886430c841134f5d85260a0a7adc7810722201c7acc5e10fed3d5e40687cc9eab0e2469987d69ea7088c38a4f5186f20b5a7a7cb1d0f7a2c3c47a864d0a753d3609880b29e9702e4092c12501113d260a383b511622d0c6254f47901e2d3a7a2c6270c52206a7a1c203040e09c414c4f4186121eca79fc61b0f4e185a79ec0bd017204940b248e391c6180279dc0350735) (q (ReplayFast.packedGroup 6 0xac4003859306560c7c06a87cf10261e6c36d86e10f0a060c8fc525186ba00aa23dc47b09ae10ca927c1b917cd49361208840a2bf41148af524b84fa0e82924c12b009a0222923c6251d95491651985a5141121c6223852308ca23344385243817a23b400f491d8d762474862524183560bdc164523f836e1d443444fad85563eb2874c8ef112a43a291ecf2b19aa165a91dc7cd0f921cc4593810302123cac2cb8cd50a9548e620f848f09a2101a91bc02b15b20ea28a1c19d228548d61548836a4671d7c3fd5231a3f61e12917c7830589485e31a81c3242d48b631a86ad0d6e1b4c0e4522b8c6a1b4c0cfc19f15a948a60d382c8a44f1adc35886350dd9489631a86d30d5d488e5e8848ea443017c02851d98c6a476290fca190b3e282a76cced90629487643480c6a437058c1f35219852607f28d9c7692365485e36986b2a42b36b41f24ac98a0e04d456441dd84720a240ee521390fa210a908c4b323093ede0838160905b0cfc73a882d115d11ae2338fb708d5483e1028203049a0a62906c02b08621512905c63f0019482658e8d1496970bd400887991696025a903c24d052d48162b18546a40706941625201963e2caa8ffc76b006d3bae16282c312963bac56c51fd835a410433b4611817202cc07f81650c221fca8b9c5e322e547ee1578f91855a00327c2c52319a531f638b8713031a089a1d7c7551f210eae2918f850f210ea603482c2874f171c2d783ab0f820e9c3ca894d12ae2c0c48783a916b90e9e2e383a7075e31f45ae43ab8b5e171c4b2895f12d22d0c581890f0f2a2d741d586008b1716942c551f9806a00cc01580e109620a6c39f8258a3ef14942cd8bdaa3eb164c2c880d5095600aa8f9cb91172615c437351f186b634da8f7c2ed05ce25fa77ec61f1dfa18528f6c249045547ae3c486d51f8147a60cf867499471d346518c06a3cf06741604e038d5e380c35951e5844200da8f1c6b70d5e1b4422b51e18ed61fd28efc337025a03828eec59f1f05476e1988337073203821a8c351069e00aa8ecc6d11769475e54987cea3ab1f343e4835d164d474e1608c61058d47462e88caaa39f1f5c59d8bd2a39b27e44d2898b21ae279a843c241210d08e611f82389ea30b8c15181b31ea1472e4b891c9913e33da8e3c219066147163fa87f704f6470e2838036a3830cac8be51bf85c20b12870c06121c146f68de89a30d8628828dec6bb0d9226928ddca290d9226b28dcca1b0b3628328dbc2411ee146d62918f6d0f2946ce22986b0a363283c7e48a48a35f188c35d8652a35b0674006507f8c4a41fa8d5c255058d46a62f58036a34f136c2a551a583563c0433a84db2081468e52191a186f2275a8cfc1b91429467657d8fc8a337095c12a82c8a0ef01a417c8d7a9d4b17f47529076a33316bc66651978daa123c24585710035465653d8714a32700ac8c8c4a70b2130de2d285af133e30dc4d0518f872e0cc413d87fa9a7304d469c518d888a1434234518b8f021e0c3598d7f231309fc0e451878a8e152c2af8434a30b1c64389827b044d45fe389917f0e2d460e1b8918185ce321a8bfc64522fb09e4113502ba0561f228bdc80b1bb945e612a802a9f371e247cd4cc38f0e330a8bbc1b90d8a1a2a573cae70ab545d627e8401096945ce25591718056033c2c9516f8f121b5c357516d833e36aa8b5c2b1001945a63b587faa24f04ac8935167820a05828b2c13522c1458e36886aea2c304b42c9515f81aa0cda8aec21d0e29456e0408f86904f065c413887e9f1300642bb411b8b16161c08d8f88a2b318945315157872a0e4c01b46e988fe1ba28aac1350c35454e4b288e5186945462d785c7185e148c4b9897112ee23945c08b1d121e30d461485550f7a1f047f8841901ee112c3959076a29f0c246a6514d92e229ca8a5c38305420b7a8a4c51d0c29451e3de8b8b170d45166468b8b2125450e0e18202a263105c898514198ce33320bcc179042544fe2ed87d9023a15725bdc74d16f544f625984ab01aa0374015884d001944ee849913997163a5289bcb03116a1f643ea858704da13b45e94d918c4a364289ac4b308ad44ce22391318d7a2dea5ebc52317ad44be2df85fca25b148c895cf2f0f7944a6200845ca24f013406f50d585ca4352892c6bd13d534b635f89a888eb34b44fa85a5140911ce239847509b9448e2e481b4a243164488fc4f509a2147a88ecbd10b21446e2918cd30efa112c224889d190d44663b287f2a22f1d9c3fa508d85021dc2834c45d20c7124424984d70871415600c8206a0930064102501584fe00da5d8c6bf1761373635e90689b27190c6e6476f85ca423235ac6ef1b251ac635a86b08edb1db401a876e9bbf1de480a41db85c6076a6e6c4a320a9357e1ff8d5e87eb0fd46e643f787ee377a6d3c5071b4d306e3158c1a9cf71afc73d49498f1225226d4c6411b513fd632290489f9b1e1c7e64ef98ebe3fd2725c3ef1df108de3c38a4282f708dc0bd466384ee392a190c66320c5062e0c583209ff305fc7fc4bb5976a00da88ac75f0e29444e5908798a22328047298a48a21f25943e0510d8b8a1552885c2a105b544261508940a20f001c0d28ce8a20b014c2a0510385621e12880c80b0f9143fe2e0859f0bf943f666a8590a1f7156c5778b5c8d031a0460c4c6f8b5e31ba87cc5cb16dd) (ReplayFast.packedGroup 6 0x340148abd009206bc16352dd8fd20e7295fc3c50c3d366692b8d990fb225cc4b88917252f2c745208d8b25593a4e6c587be9b9b29948494d999456280c4f88a49146a36646e68a1e9b2b36545244bc7886e10ec0048bc6966f11f426b843a957b009c014836c8dd311c41fd8436845708ac8b28037257e2af496f86e8957b18ec33692da8dd34afc1158e9322ca00dc91e831f01aa0ac413982790dd249fc94486e7085600ac0d082588dd34afc749923d063e1f3c1158cd50b2216f48b28037072e0e341b784090d722af494b8b37205e416417e86e8966f4b7459b8a48a5bb47bc96892bd129a2ccc6ca4abda57e08ac7499165006e48f406a82b104f24b742158abd00554b7695f822b22ca00dc32092db033a1bb259bcb3725a14afe1159165006e09e45ab92dd0c7619b495f52e18cb6289296ed2dd25bf191496152dd80623a4c0058007247a037c3f3802723f34acc21a4e938456002c74991f90c7619b496792db006e036c09a859519aa12ac11284330e2a1b443ba52db856209f496cc21f031d4b3e1cb92cd873200da8fcce930456002c1b784090d722f4421b8ff50b2204d401b8b57072e47e496686e1259e4b5e2de92d5a4ae290c96587d912e6245c32992d39b162902966c135006e0e5c96792cca5a347bc3c952cf8f9e0c7c2cb52cd9fea16f41b786b9252e49ac52151f9843e16f415886b90daa19040c7819124f228ac51e91f9148d4b0692b92c12597268c5108a231faa4b266298cbca583195c4898b03255f28bc7ea8a369d27002c00392af0cbe10e45e880271d261642957c22b255e19b49608cd5258600dc09a92c3258f458401b52c5a5021f62961c28104f21c52960c591026a00dc5ab8279257f0ab40c752af801610e45e88027255d39b692b9297210639b294bd297148d39b67368a2aa57b244c5558b0312aa1f643c98a46a55f4abc95ac135025a1652957c00701be165a3f3c10101bd08ae01987e7006a08ac1d14831833a063a115d2af0fce00d401980070bd229e42c88f2b094a13f428080df004a040408180ff045620c4959c47f0a8d20c60058409086a18ec336854721d620c43c387a70fe520c635c86eb25661e040c387f307360f2c1e3800f83fa003c51f8a2f13d6111c41852b38f0a063c3f181ed03d20fa41cd50eb8f1643ac35b52af8fce00d4019800b255e18ec33692b3094a12c427f84330da21b7c95a48e991d21e4295dc62b0d114ad60e682ad25694ae629189fca56f27ec31589f8a56b001c0c7822b004a037c2c9519fa33e2682959c7e7006a00cc53b83a2a563148c4da52af8fce00d4019800b000e10e45e8802701be4aa41d152ad8ca61ef492fd25f13ed4aae3e783c30f914aa62f48594a54f495c48b8c510cae4a82952c9730fb14a8e01a803307414a865118a2113ca4a7e2238c1aa53b1e4494dca39144e3644522529985f23c7294bca39144e28c45228fd516ce1ad2947ca4714921e4455d8d949cdb495c9479295210639b451c529594461d3451052938b5e14ea939ca471492280c9398a1ea5231e44518528f8fae25cc48b8b430cae1e44513528da10628a2929c03500660b1c0388ef307411f9e15880350fce3cac195927f24a618ec33686dd24e14a2e5bd8a40a5130bfc8f3528785fe0b025bdcd8b148628bc51b8a251c1a2dea942ca490b8e2872941c5c714294a0652185c7143149fe3208acc9953290c5178a371c1a1d346544ca3948628bc6518a36a4fb38342aa527b80f6263a706ce0d145d49c60e6818ea4af335c511862b14411f9e3f382b10066494c31d866d24ae3cac217843106560c7c06a8785031e00ac34f924b04b20a543755257a4a619b431d87e70562495c27f92610c7649c293cce1b0fb149c615887850b2e1a7c195818ea4af494c31d87e724ae1b449385275a4ea290293bca1f1f86280a93ac9fd147e2864939c5af192d49c61589260a4af19b431d87e70562002c219925709a63fd42ca876d06561a6c0c7526d831e1b7c0e652538fce002c795926d094a163c27a843508fe49c430a8617079a494a938c7e71e560c7c93684b10f9e0dbc20486b91482362c5218a190b8e49a2937c5c7143549b6795831f0f9e1f9c2048ff50b2229041b785bd0d72362c934526b974a1f6255ec64103422af2934ca43146e289431287d916ce194a933c7cf0f920d4c40b52658b5e2862931c5c7142549863c68784a4bf16bc509525d85820b1c17e8070a3f318948414abd831e1a7c3c247e7856217a492e87e70f0e2af42f4925d0fce1e1c1c882b1000e3cac195831f01aa16443c284a50306419437091f8a4bb496c25291d6a4b7165418f87cea4b31b8c3c592558c821e123f3c2b124aa18ec33687e71e5610bc218832b063e035487786eb031e00ac0f482588fcf4954336863b0bd20ac401a87e716b6496436f81cd031e0cac2c95259801610cc26985908fcf19b431d85e907220ac401a87e71032495c23f847d0da21b7c2168617039a063c18e82190056041416352578cda18ec158800b0866134c26b85950a120cac22c86a1031d495692a831f1e5549562f4925516b61b94371911d0bd20ac4795842b065603542c8802b0a02066c3f982590efe07a40c74b5b8f162d6a92ac5e90b220e4440c85e90066002c25284f517a210d42af85470c2e01b48b35253894a)))) (q (q (ReplayFast.packedGroup 6 0x1c5419387848fdb47d42c9821d06521c543f68b76a3870e74530865f25860f0c115930f026a4b7c8e1930b884600328e1d30f026a0f0c1ce8a610cbe4b0c97c91c2959341141634a61a61645941e1930f14c24b7c1ce822b15924c26210800c95933acc564930894c30f0c1ce822b050209e49618a6126121e0c06e84ab208a0cda988caaf00194c3e115839d07864c365579304a6170f0c1ce822b17a24ad4835859114c2470e8e193098e2e0cac2cb4a618502298400643c3873a0f0c32f92c304564c2409a8da7006d4c261ce83c30cbe4b0c8b093079ab200da76bd2f91dae10ca982d08b00190f0e1e1916507460e748b283c320db29e401b4eb18b22164c75992e725650f0e115839d20da0a041e18a611d62003423f80670a8d4bde48b8b430cae1e4c8bfc2ed131141b65e892b5078600dc2c88da70a0e41b4014917e9daf00a48c243c3850236ec8bf439d84560f0c1ce8ed7085248f4929c0dd00193b5e11583c30cda0e7497b92691dae4c0c96f8693006e165c18f80d50652494a981caaf0d261642980d26907414bde01a827904e633548358597001a0c7c06a842725ed4b7e01b84ff20d53b5e1cb8a9f072e49a4557869325bd0e761ce83c30cda08ac76b8429086249e60068f8195b2318e1578c629daf3b5c1ce9269078619b432f822b0d720e8c01a8cd524f21b3c36d8f811cda16f495c8ca8a5ff290c3ec897312e2314458e8a191d3e4bee51d8a33197a26b274fce9f0f8149e676b9269074600d466a839d078619b493c8f818f02165c9738f80a4f308ac1e18ed724f24bea97ec2c925ce165a93cc5bd06de1ae493c52fb8cbe39b2050c0a103f941364de904d132d3dde1e38f76a5f3134c1fe84329daf0e741e1822b072649a4336865f1dae1e043f785910b26134c9738ada9daf49a454e8e6c8fd33b5c61a439d8fd20e7297bc25900554bd64a68b030fb2290a979c06300a13cee5238a3913da28c47ea8447186f314c60d47e98786197c11587e9085248f479d87ef0f0a013c00647e9a4d20f0c336865f06de3cec3f485e90fe217843f787c919aa2d5c28d92bf0d6e4bcc36e86db0f0a165c14f804f017e4b9c6cb810301fe0b241708301148227f445192b1136226cc4de899703b625f2451c9d7067e0c5445088a3112e25ac595900d186d4bce79d87ef0786197c3f892690bd22d5c95f86b719aa1fa43e485bd04561e142cb804f017e4b9c6cb81030cbe1e1414f866d06de1ae40068423059228fc37582e105fa1e64520894f129a227c5be92ef25e34ac4616897ca5df0c5496ec33f13ad49a60198cd52569496e31591b49e77164c2c8812d1e763352736c7850b2616440278692878708ac1b786b91cda45941e1923d01ba0c7c3e786930b2249a41c6839124b64aac20486b90be60034283850308420ffc945cf932515496e2de925aa4d339b41e1822b247a0374349831f01aa0cac8b2926907423e849258273001a0fec210842507fe00ac12c92dd1cb2069c37352dd834e1bb2934c39725bd496e204929c8d270ff400643c39cda459434987cf247a1f2497383c30a8e11fc75992dd0b211a4e8b2836f0d260e8c92d85bd25a6102435c9268a5db1b5c94552bda57a165294ed28f0fb225cc48b8b4325394bae033800ca57f11c47bf52bda5ce151a94dd2e72479496e01a90fc9eff0fec22b46939cda08ac91e812d1efe17a43f885e10fde2d5c01b812d25ce1ae41c9869300120fec21083ff01be1adc08186e30a8e1eb452082c91b9b06446c58a37138228944eb8dcd20fd1a4e006804f0d26151c62f87ad0dae252a349c04f1926151c62f869308fe15ec9138435157a47e617e82c28a3711f426b851a9eff39b491e812d25ce164426983fd23f139b65e892b51cda4a6c7bf925b0f921fa495e880b07414af67368bd11efe4a6c95e83530f9d4af692d87c90fd24ad440b92ab8bbe00da7bfd29b17a24ad4374822b06de102435c92eb255644742de92bd006e0ffc2ef85071f263dfc6cc4f938dae1e247c952bd8b7a102435c92bf086d4aae9758bd1256a0dbc20486b90b224aac01b529b9cda2f44115836f050209f41cb85970b22037418f8329001a1f3c1ff86e908121ae494d92a70daa1b8496b52a78b7a49e294dc5bd0d7249e472c86b914861b9c3ec928712e606449534d95a57a36543ec897316861e4c94d52e98f361e12736ce6d25d14bae5e892b525bd4ba65e892b507462f4496fca77006d4aae2de85df251e1f644b9897116862c743c889ff144e28e45229199143539b673692ab17a2164473692df07394b9680087cea4f349e452152df8fd21f22736c03117a208ac2cb8bc70b2216f41b784090d724b7c9728e6d257f1b547bfc6e125a939b60188bc7090611fc139827d006a2cdc1b784090d7217cc95f8f7f0dca39b40c881fc9eff00c45e386d925ce09f414086e91efe1adc3c0894aa57f0f1c95f52e780921f9a7bfcb3717a21e0c31f906d001a00a402481af1efe3baa972cbd10b2e16441ce92df80622f1c241847f04fa0a041b786b907261fa42f087ef25be1b5452080310812362c95c8c5f25ca495c9248c5f0f661e1406f87e705c20a7c07f80b50efa3b2c44e8aa913114b961ff800ca5bf102435c92df25c7495c94bca3f0f22253c48a9296a5bf00c45e386e90d6e1b643c1863f20da) (q (ReplayFast.packedGroup 6 0x1f3c57c82090676059405a93571386286c4ff89d91322148c1b888aca6af1e444a68b7d129e227c9ab92f0a6eb0dc44e5535785420c62238d1cb045635549d293a90dda3ac423893a70be5472e1ce9367239617842ef8cd50b2e4e149e6843926ae009c9ba80dea79b4de430487c8a6af10e421b802708fe120c36c8cb101be449c00387c9101a183c05a92598616252a8e5c39d26ce472c371847f26f210e45e880270b2e037c9ba80df26ae1f228e5c39d26ce16f492c87cf247a0cec05f8a431382472c6c4535586c6205a92cc39d26ce08ac2f4878b19aa165c9c293550f9e151c3e4810308fe15ec3f28cb1006e10d437692590f0a0714014822d05fa0a0c0f9922ea6ab4afc3c58439086e00dc01380290db2407c3b58cb1053a36a49aa53cb8bc64e6a9e4c5af14294f0617b82c49e07037c8f285070b290e761ce93c10bc64d8c2c9847f08fa3c0a9e0c39d0e161ae49e093c7947e16f49de5389a78a12ac9c98715042e4e229e2c71304f61c629e1c63d0ec64e4c38a82172712151a9e0c5911d622f42385c5e126c616442c9847f08fa2f4430b81231d610e7635c870b0b7a0e749dfca3f277b4ee43c853bb9d2a27029dcc94d16064e56521938f9b1227028e2cd891379443e21c8bd1004e00a42cb8e8b1b2e001c6c39394844f1c5c01a8226927b4ec401b439d8d720e749c793a90dc611fc385847108fa24f41158483221e10ac2f591c4a70307040c752f7806e1d9c946d393001947162a3806700de00ac01b87672701443e2f5840908722f4401380290b2e4e148938d97196200dc0038767230a1c5c310877f238a206451f82f705860b1405c833b0322420c94692f724be443a385c39d271e4ea438586e3223a10ac23f9382a76f066c0c75007a00e02e41818164a76b00c43ba9390a707164425885471d624e0c9d9c0310ee94ec63b382170e294ebe01b80d900194eb63118a2ea7574314517470b873a164c2c8938f27521b8c23f911d0856120c11585471d624e0c5258049024604ac3a5870f0e1600340cd93210f021f7c0c781b103da07a405d83e7147e47bc512891d145d4ea636c8d550c7a3acc9b187130b2e1d8c0978036a74f4e9c919c78b24654e3e1ce86ed0dca11fc9d2842b0c7a151c990806700de1a5c9c753a78c7a35547f185eb0fca3be46ba8714a74b18f46aa843917a200a438c8e8b23ca46129cdc5950c2e048c06f4695a5a61a529adc76b038a1ada947c7fb273a16426c8d2d308122f442c885e10d2b28fc9938791129e2454520925f1b1a28da1cec22b0d2a0e7420486b927364d6c2de8d91251d4c569a687d5262a25ca9d1c1a705814bd6409861b024605826c8ca410d724dcc97a879096cf2d9c6c8537185260f8297ac94f26e24bd29d0c38313814e6e1ce8439086e2f4401386d90b22165c9ba8d969ebb06c4651439d873a4d6c9cc85e10bd211fc22b8a9f086a1b8c3b581c500521e2c3fa8da9103208b47ae439da5a6102435c843717a21b642c892570bc228fc1ce8791129e2454520865324bd1a56376847f0d2a4e6c9cfd37926b54e762808cd4a737102435c843917a2009c01485910b2e4e1474585bd1b2e32c400381af251e4dcc8df8d94a557178c95543d1858a0b1c55e83d307a2187a6eccdd913811a56376847f04561a549ccd35b247a151c2f592e68d2b1b943c586ed08e210e45e88027005216442cb93851d16178454f8cb10ed636a43c287f5045a06bc34a881905060f5c163539786f226c29cac7172386089a9c9c64523ca1c529c8c0cf01b24e3e9c0802aa71b06e448e538b93ba30644e7538980564e1e032800ca70b16449bb8596a707164c5258049270338ec006537fa5ce0b1a9beca3317ba27ba9bdca1726be2d729bcd23d0a8e4dde09792e6a6eb1e3462f4ca185c232829b9c9c3144e28e4522871f1b122d9c6c64d959b2a1e4c9b6894f26e324546c8536f9b5e1e4a9b6c383138936461c18d909e9702f44a98f4a95032714522899305420e0c3c88daf15022aa29b5c47f08fa185270fc9c51466387c51d4d919b2226ea9b4c2a1070633dc5398f8d1cfa2cec1a18d33108136466c889bea6cf16449ad8bd0a6cb26ec1b989d0a6c73acc2c853618e9a32329afc9bf06e627529aecad9253233fc1f2535b8b223ac49acc03319a94d5e3f08c5ea6ab08b414186950f094d4e1b889d0a6a34c6c3e08ccd19cd4d3e51789eb18ca28da9a6ca2f0e9a28da9a5c2fb05854d262ef850896e32dc4006534784f209cc12c53458d2e1e129a1c39715394d062e38a16927b17a43b2893c9ae303746b84ac985562b2299fc21900194cf6961821d0e2a1c642588774a4eb4ae493a5327947e4ae4993533b826a00da590cb210f214ce63c5923095070bac5414bc390162f0a99bd1fb24c14cd62918a00a61f00cc987533380f625f2998cad924814cbe14087f2a65b0f141e3861ca657063c006532990022f0a419c83318694c9e64b89fca64b1d9401b532399260032990cc93263f360c006531d80a2003298dc9bb1656274298ccad905854c5e96987bd12ca4c5648b93138ca628925d4c6210d6e495a1ceca3f17524b4c1ce530f806a0e8a8e1c0350be529861508eca87870a848da439d963a1ef4520422b84560e741e18a610cbe4b0c8e1842922ca1fb698892df00190c9e3f687f10fde) (ReplayFast.packedGroup 6 0xf6c56e8a818f020ab473643db95b24af47698c1d09ea1a4c30b82ad07b60b021e8d40d0d723ceca0684330976009c97c8e310cda1ae451f8a4307a21e444a7894d163a227c5818a7f271e16f42ca80bf25ce32c416382c5237e0cec54043d18d72290c1e885bd1bb10f46336940d0866135c01392f91c62165497393e31962001c1e88eeb05f215e2718d40d0cda1ae47188f3b8da63cea769c6151da64af2718d369086228fc9c58a432822102497a850b0a3a13d495e85631c621e429b4d2f90866290c01384d7157a28fca08940f0b2a32c49b4540f9486204ca0794118b7a1e445828d8ea81f185430d85950af202a40588cb10589503651f86d10dbe290c9a686b90f2225544a6892328172c0c539904ca2cf459c30c4e3192aa232c4f589a91c62263aa00c9c5137216bc4da5273a71249ca9fdc9bd06e6274a99bcd55266d3cee5218f3b27e74d343c8894d278f2c0ca044f0382663c0a9c5d281271549be9378a46a717290c70d8d8e9e77270c1c18f3a9e0704ac2ca4a8185f22a0474f8f02a713148c5015369947e294494093f2a66f00cc66a8e8aa44f4e2c6468c1913713556007839d0cda197c9b493370da21b4c6aa93c70862502c9fd92270f0a4e2434b85f3272650342c952278da63554368878127861c5401b827708ae489a9e1c763006d4e266aa940b0f0a1a5c9c9940d0b2600dc9e194012712182c085802aa81b4f540159401006d4fee1ce865f0cda003c9b493370da6355411586d1278e10c4a05940f10225034018939127f5503e2f185932722503634b9320a81747ec8e9540994e62702a03c5e30b2a048c30d540581fe32c27ebcfd703f20f92a01c06b24094bd640992f50ac618527dfc4b11f7d500610b93ff852209629fec04f263d4fee6b783e50252164a7dec4b11f794fd62e389b8a79b0dcc4e053b5a76a4b9a97ac8130b26186c07f92f4a6d30e7432f93f526d21b446aa93c708622b629e3d2f91d164f329b4c00f073a197c35c93fb1dae10c49e385910b2612c49da93f924c13c0e9b489b89daf4be42198ed70e261c649e28027000e3c0c0198774a7f74fd49f6839ca7f3040c65853f78cbe1e129fac00f073a19b432f86b9157a4cdc368843323f61e1434b8715049200ac0378103058a164c17085bd147e4fce3cc894d1606363c5215337801e0e7432f9336a7e3361c2c853ed885a2b629f0c4b10bbe164254bca971f8502864e589db1f86273a007c39d0cbe003c3e487cf27c202849f7810319621e143f093ec841f14b410753ef8b26165c2f48cd4a7c30e7400787cf0f92197c9f787e527c21c4a9f7c00f0f9e4fb62c893e189a63c629e9ca1516f2278a97bcc2d13154bbe4c78e0d17d535d6150831084cb0c6418a82650425311e47489fc801f08ac00785eb073a028491986ef006200cc336865f0c921ae47b7859309a6033c09180d9272200ac006874b0e1e08bc62387810fbe063c93881b103da07a436f83e704b210cc28e833b0c360b140368a3f1482295c8f7894f12aa286458e89231aea26cc4de84470d1935d675f8d530f8231ce2679012988f003c1ce80a10cbe4c82050c5eb006643f2007c39d0cbe08ac35c93e10862003c2f08593014229e497b81fb806e034c9d8802a814317842c880bf26ae201c5208a3f0f22253c44f89c105423db4977400f873a4f8421784310cda197c11593ed14f2003c3c0878b18e61bac62381fb006e1d9c9d8938905261c5401585471aea034c05041fb84560e7432f866d27c210bc9f6800f0f0231cc3c586eb188e29e404481fb0b261fac94641fba5ce037c2a3810301fe07ec2bd4c4794f2206497b80370ece4ec49c487150ff2198c2a388ab0b1e02862bd8c4701420142007d3e127da29e41ce842f0cda197c11584090d721e149e8881927a61f9495f93930e2a4e9c375800d009600dc6ba854704de15ec181800ea7a729e49e953d18fee4f443fa53ed873a4f84217866d247a4b9c2a393ed0f021e2c37590f50af5350e0818d42a7db197c3c2804f1f2107ee18180b303f60f7a9f5c7e507c94fa67b689c0a7cf248c8bb53e5888e45da107c31506320dfc1c0820f14d54f8e06f802701fe10cc23f847d0c2d4f869f085e1073a19b420486b90b22164c26992f925ce11fc23e936b0c2e201c07f81610056037c658808b045e00e452082c7067628fc3c889fd129e2c743e085b70b724ae44748def00b54f8620493df8d7249d29eec4470c564f6e1508cd2a7b327e45ee89de9fef04247fb53d780c62b6a49ed39327aa24f401553d581a6003205ac15901694f4e9e787faa7a31d9c54f53cf8ece00da639cc730b214f3697c93a9a78a00da9d2c3e107ca0c0c67f535799aa4e742f487f8a427290474f8a18a397484c0cb4f6d86e2275a645c8e901f2325a57ccf6d0f2111c601b8da900190e761ce84711d1600cc66a84ab0e173c643e74471873a472c238870b0f9e1f2475886090a8e4e142558f188e17472c238870b073a1ae421c843717a2009c23f84830b22165c9c291270b7a1f247f6860f016a22b645689c3148e27fc4ec89910a460a8464548ad915a253496848ad96062df49788e41140630ec4ca4471a3960e7435c84710dc611fc24188ad0f9e10ac78c4047808e0032456c43917a2009c2c88597270a449c2de910f017e17a401b87670e2e))) (q (q (ReplayFast.packedGroup 6 0x9c0078b6d0456089c83586b915da301c6c892e3001a0aac1a6833120d605fc62352e38db20a74409936b0bbe0034970c2ab0c8200dc0e3821f268a0a0a603c00f0456089c60352d98d6a29945fd52a7a54e02840078b6d0456089c83584090d7200347fa92e2a54f003c1158227014210e4013906b0d721b9476b800d033a311c2c88ea1a3464a9a576c0db0bc61652540d0b3038200da050c00f0456089c8358b6d0556197c33680a10d9e1b7436d8ea11aca009c9b0833b15da2fd477e8a4114864d34540919f18322e2c74f4bf585562fd2603d06b1df92bb66b2906b05563d6477e8597064a2a040d8932a95031ae4521934d15022bb48d187d695db25cc6288c07145d2a064ea89e9145a111c57640a18cda197c007822b044e41ac5b682ab15021b44219802709ae311c87792d908120aac113865f0da210cc835866d004e311c87786b9148616442de8a3f0f22253c4a68b0f16062e1c05052d98cda204c32f800f20d61854a0385df0f0a1a7c00690b3a5b200da848c0db006d311e155834d1de64242540c00f16da19b4115822720d60aac20486b915021bac2198d03004e135c8598c471dfa290c94089ec9dfb3fd40064c4790263bf487a80532572311a909c713278a1dd2859c00f0456089c8358b6d15021bac33682ab0866009c92e833b0d7242cc51f8791129e443e58e9212a16708ac1138ed78bc21642623cc47147d2a0633682ab085a4114564833116724cfc52542278556134c5e890450cda0cc459c8ac901ba292c10c8692801f003c11387c90f4e1f3c78c84d32736089c540800f0f9e0dac78c84d326be1f243d484370dc24ba49c29413245d089e540800f1dae089c36a8eb3086a009c9af86d72736150c3d6927f129533ee4b98971122e2c74970819119f60b026c2c0351b091a4615090b2844f443c0078ed715021a4498b8eb3086a009c014939b0f4216442cb8e8b1b0e365c2f98007044e317a9cdd3850a8d4e0e3c087a3282e094c161531788fe3b5c2a3940d1dae10ac23f854700de00ac033910f15021a449c1800d1b0e38ea887c00f1dae15842a38a81221e4b067599384a21f3b5c215800f0ac2151c115806f0056443c17d8ad9101e3d1c1f08781049a0b02887c00f1dae15842a3806700de416423e8efd0f364c7ca064ed7801e2a0421b86d50dc210e40138bd10d221ae476b92c10efe16442cb910f18be365a960c409004e2f4496082fb14864d7ca0a833b18da4b4c70f934d0f7e25944af8c5128154b060148027157a4f8c0c881af02fe1c6492b8a431c3e4b0498b8eeb8706500276bc00f150210dc36a86e108fe10e4014802717a22cdc348822b1dd62af476b93e3030606ba775c6e108fe0bec4078f4726d61e049c285971dd6001c6cb4ed797a210e40148027157a0a749f181af02fe05f4003871927964e6c3b685df050600da540ca812536003c36d86cf0cbe1a4435c8ed7148627049a68a7312e650665178c51146e383460d4aed86f22bb2948d29112e1505e3c087a3058950369c2923d19aa4ed601992e695035034218800f0cda2a0417d8ad923f60b02859c2e921652a06a06800f0d9e197c3488a8118da19b491e8e8b270a505c9fc85470f5a0b22636d3c51f7e31b2540c00f0d22197c33686cf0db6503421893b519aa00cc27f8a81282f197c91e878525ce1e842a353b58962147499087810f421e6c3d1854720b20b0403793b506da3bf42c982491b0e1c52a06c00f0cda197c75080270db64be4336940d0db64be49af866d05f64e1416254118ade3d1aa06c027157a4f8e9af9385058d1a46007822b0f0e50349f186cf0daa3acc21a8437004e4d7c9c287850a8e1a44a0b540d97e2003a9f1c22b001e4f8ca06941908fe5044a0dc2fb198550663c38eb3086a4d8c01385970bd617a49c28d97006e151c62f8767282f1e9c3fa5411801e4f8ca0694111d6610d43738027157a0bfc9af9415a70a0b0a8e4d1c913ad504e0c1894aa82311fc3c3939f0a8e503e6c192eaa81b003c3c3865f24614f8e007878727c610e421b8bd108fe50344028b4ea81b2af4013935f00522fd49c282c703063fca9f1c00f0f0e197c33686db1d424be401393c9a6be1e129c5c9fd24cb49945205369a79228ca9b0c2c705820c04038535f8b2e3a2c6584f598f0e200c7ac535599ca267299bd1fb058d4af67c08f9115b54a4658e839ca3932cac4b2889719c944e689c8b2a99cb06e467243d194820e764e08b2b13ad003e00783d10f921f3c9aa839d001e0f443e487cf2522203495e833b0d724be451f89c114861e444a68b0313ae3a542de8595017e1e448e4894ea5eb1ae49f952bd88623c6294dc4310e154a462168f189c3f4bec6298e1e9e7701ec7044ed3942a26e49b089ce9cdb158c82c49ed9cda4a443c88a3913da27fc3a6862b20dd39b64a7894d161e2c0c3ea8e310e9a28cc4fc8fc3142938c651d8a171f8627ea6aac7d926be1d349fd43d1a66e355400783d107390f3e16283cf058d328653993970fad0f6e97e82e10f2625345818d8f0b7a1654540937e87a30f6c1e84c1d95b243c21edce310cda197c35c83db147e10c45218ad9194216f42f9938f09fe3072650ca8108624a6c56d43dba81a38c4336865f0d7228fc521843115b20f6c2de85df271e335460ec97319424bf21edc4311f02) (ReplayFast.packedGroup 6 0x36463c48d0185561e124f6c5bd08121ae44078d9113da1b5c18282931a024a9a4f6c9ed1b293f5e198826f07c136566c8800b00120aac1a68c470662091c0d74d918cda109c1a893ff005527b64078561084a27b410a802a9a87350c6cb4bc7978e165a4f6c351169e1e0419840b5801e0ff405a85908d2b40049bf40b5801e0ff40048695016a165c74592e4816b1a5400783ff07fa08ac35c8e8b274e02d42f485e1006e27b440c8d111b2a1b8c2108d909b2b10246ca4d118f1647824f6c3fd1d1617a401b85e1001600242cb8d97004a08b407f90010d7227b46888d9108421bb26cac42924e927b6a0a829327d50f6e9a989ba816b003c1fe85970d2a0ffc9d393851d1608ac1ed80b5081216f452092d30d72290c51f8791129e253448a8b1d16061efc3ec8ce71b1a4d9205ac0091b2e03fc80085bd08121ae44f686ed08fe120c05a8a4293db1ae44f688111fad27b62de85df006e0a4c1ef82e1148636549b943db801600241fe85971b2e009411680ff1d1640042de83ff08121ae43368423085227b4369936f14863a2c1ed8a3ea6df165c9c28a43003e0b2417c8579016b28fc9c7924912e602d45a1936e93db16f435c876d0dd627b401b941514864e9451f541585260f7c0f68282a7bf16bc89c53a5974a35566aa87d48d2b2db434a4a918f9e1094548535ba82a27a234ac00f07fa0ffc9d38e8b07f61ae434a85e90bc200dc6888d9108421b8c750c6ed1c371e2c9ad4d11881210a49ef4695801e0ff41ff93a70b2e3a2c2de86b928461a545218e1b284925b682283308d2b1ae420480d512da3a8434a803707fe08ac6888323064a0d4420f86ed0f0a071414986970505344635c840901aa25b47508695006e08aca15802b083e1bb414993a505ee3442a15c2151a0d3a8606a896d084a16f452092d31d420cec1a894298f7e290ca15895e9d430354212802b12da1084376822b0d7250a4750542b96065092a14c295274a177c01b93ff03ea344668883e0a74b20449d2496d8b7a002435c866d0852109c15590450582311c1708a43147e25b4a125427869e4ffaa12d1a30fb14ffe10a93fea847003c1fe83ff274e16f435c8a3f17472e8c4b9935d148550861bc89d8a83f2e1c4e8541d970e505e4e58c3b12fd50564fd8a2d2827148c5ee46e9842a1ba412c53a985ce0bac4cc53a79d163efc9d452a7a74e4d343ea8971163a4a9aa03d38b0f7934261588d08a7c7501c2c780a1151a0ce410e82230056042400693e325bd502e909858f151a0ccaa03c597064a1c62050c2b101414f8e0998050a797070414153a7945628f496c8a488d2b177c34a535da69a1f52939ca39148a4b6451349ed8b7a177c4f69272a69f16442c984d301aa00aa9a4c37913a94d1601b80db06714cfe1ad87cea657003498bc2b30f094c565468b76a5c741ac00652e18a06141c35b52cb8562190485981c7006d4a7610c818ea40728d44d789f113ba076c4ca51c78d9e1b5421b46e983ca0a0a32fcf53006d11ee1bc89d288732554491934e816300ac1a791c68143089419c400f8142003c15580b1087211ec23f85430f5a1e8475982c50f0a41ac0c1800c88f7003c05080b10556151c033865f0142151c033800d0162102400780a116da10e4115854708f64d8c2de8eb30dd23fd4901529793a20de49655203a4ae1ae452192d326291ba62a3806705561e1c3c2800d16da0aac35c8ff5031a0cc452092d3067628947728aab12ce3a4a32fd27f001910e6155865f0cda10c43c287a3208d02c600780a1016211fc2a184391d6641ac374800d055615ec376819d21e92a06155834d25311ba605080b108fe003c2a1843926c63acc745906b0bbe1ba454086ec8dd3028400780b108fe150c37184398cda089e2188ac8816302842a3806f044e4164115800f16da10e4374806701624d8c6d685bd1d66165c204800d0dda0aac35c8641033a070c7fa90ef031e20441928fd723464a72374c06f0556197c33684310da643bc8239045005631844088331167209149ae4439801e02841158438844f08ac00780a10872151c11380670dd23acc37693631d16177c540c00d055619040ce81c321651ba62a3847b80ce01bc058c2ab016110e62a3822700ce01bc15586e3016310ac058422780ce01bc155843101634114015933f06610286115800f044e0aac5b6906b014211fc23d84370866197c33680270052311c21c86cf0da615cc2bc829d15da43bc409800d055602c430d85df25c102c605480b1240510e600782ab014211fc21b865f087215cc3d087848873028423f84370cda003c115822720d60aac21c87ad0ade33a221cc22b001e089c050847f086e19b432f847b0871116616380af058110e622c906b05561bac77e800d15da3b5c3b6934915010286007822b044e41ac5b684090d72028421c8437004e1ba436a800d1fea4a5c19d925725a628943298aab12ce4a9e7498a40a52f0aac198817f26c138c62d789fa980f2c7474946e9814210e40148027086e003c115822720d62db41558409254e1b6460386e9102200347fa8e8b1c620d34198821f052e0f841f282f902c538c696986b925c628fc94b87910c4a253c5878e30a5c7289c51489f71346274450982f118dd1ba605092a7001e2db4374822b0d724e9c6c84c07814210dc95384390052)) (q (ReplayFast.packedGroup 6 0x253458189551246433458e8b0f0fa61a1c277944aa8ab1d646a7508f89561372144c289211d514e26687bca0fb16cc83e54518046208446f8a690a220454301544f8abe151262cc6b9081231640074e3790420d2c71b8a68914f091c453544d9c720b4c8da4fcba1523f2aa25c5db14d22084a24c5b91ebe1f02a23c4190e52194a8a0c4eb1ef5384e3ea897112562c744b98917228241fc35a8bfb1596132c11f80fb09d2384c7bd54458f2625345818be4a887245458e90c2a883048c9b9c0ff02c147f649593731595448e01491fc9da70bc4179897a8cbb19745214ba58816448a32ec6690cba3b4c39886370cee2e949f9c7310f9e094c3988637034a3c6425591849bff253c4958a371bfe1bea769ced3147d4bd6170943f1b5d3b4e5d292f49cdf178c2c94ba58cba39bc59380d50e621ae451f8ba51da64d724bac92d12e93b4e2de8592981335542e38ed28cbb290c32e8a3e94b3159c52c4bcf835618dc77b86768cbb19749f986df13822f3c6044ef58cd63bd2a1fc06905912f3e4a68b03179e4e3c3e982a113522a0c517543d8c5a1a1aa1bc2eb13514fce32e86690d721bac9f989c1148206ac71a86370cee1e44399871d129e253458e8b0321264e3c4eb85bd286e4cc2657c71d195d50ee037854a9e47034c2c944679056237c2334caf914225cc18987d7041232ba234c84f0c5e3c8a233c46708d21314289543982822102a1bca4b0b2550d617589968cd319a400754338e663c9406a82ab208a352419b543186f2276aa17c225001950b658e87bf14811976737865d05564982a15c799129a2c0c9578a42a847092c19854219c261272a0cc74509aa1642a0ac81107d1502ea108a46a7c727bc9ccc9df0b5e278a96fd2df155d4bf697e8a76a6770e3c1c6803696672c0c59992831faa4d02840c2b32101414e82283329cdf4e6431b8e6f1f7a414c961933aa0a73ef490984b30b1e12ac05093e3281539be00793991cde18dc5579053034647d2829c00f20a54fde25984070e26141490953eb9fea08940c784b10e2a09fc3ba5053a7d612c4829800ca7d73664909539994864fac9fb9398a7ff2e343eb53eba7d64fde2de935d12e62d0c6048a3ea7d7003c33b81a5155e06b48c853a5894e00329cccaaf26dd4df62c9859101aa129c01551918b260354015919100194dce24b8590a6df18ec31c800c94df29bc0065353801e19da68cc34f1a324a7299ac61b090a186291bc2f9246d4bfe99a937c9907148c641488f8a8a152c036857a851b212c447828ca5fb12b400652fb895a00da976cb39066e09e411452e9868a1c9c6a952e585f6252a96ac62514494a2e01b80db0b31480e931941ea3c34b4c533504d8f421e6c30c4f6987063c1a7aecf1908b1387e9c492029b9b411415593609b3312cc0064d95837226726a1c24f050525b656482ab048e25b267dc62316f12f1e0e093b695cf26a451781b919452afe1a8833493db31942238ae68a3726cc4cd89e719ca27221adc0a507bd08ae2f485eb1a2200da05ac35b157d003e007800907fa0ffc05a851b04561642451c0df25ce40040128ff28dd315a482c451b8f9e1f242cb8e8b25d20c8c800422b801e0ff41ff93a7016a002c004822b08121ae437489ed27de17a42f593851b2e400401b80250a36228c21086e1035e4b4c6ca82c696cf1e1c40283e51ed21fd2451d3ef1b2e009c2f585e90f0e1ae421d93990ad21e9c3d6801d0fea34446a1901504ea1b9c5208dcd03f9146e2f485eb27de00246cb80ff004e400405f8f590a360ff43c3866d08521b3c36e93f714820a7c7ae92fd05c21ea418089fd13823db445149ed8dd216f400783fd07fe4e9c05a800b001208ac20486b9251600c44f68bc7209a33ec37086d514864b545b38e1e99f7102435c843b004e4d7c67d86d7148629046cc8b6796ce4d7267dc029004e1ae40d78cfb157a4d8267dca4314824b4c17d8cfb271d41361fe86b90cda1b3c36e84271eba290c70f938f12e63144826838325ba4bfa7aec2fb15b24bf25e3c9ed25160ff400484091eba2cdc5e386e10daa1ae42cb92e523c12f1e0188bc6a5af495c96b4f5da5160ff400580090846109c01a851d0dba1ae436792ed0b7a1db42cb8d97004a08b414e8f5d05054bb62cb92e5901e365c6a180ff0f5a187a945c5bd08121ae495591c3251627b61fe8009085210844f652ad834e30728e1c5070ee527b620486b90b2e3a2c9c2939f1b2e40043d6802525da35ea374c00f07fe02d45fa89ed001e0ff474583ff274e02d437491c3255938c67188a16a55b16f420486b9006e141c945d28b0dc21b74976528b87fe0fec0058f931486102435c935d12e625c448b8c51163a4bec94592d324ae4ab2945c6b908465062374c00f07fa165c06a8e8b0b7a0ffc9d380b507f6002c11584090d7210a421086e9006e141c945524785560d3417d8fd69b2b0a7c51b92b9248e28924f6c00f07fa3a2c2ef803707fe4e9c11580b51eb2165c06a85bd08121ae44f68d950dc21b7436b92d324ae290c9ae897325af245c6288653254136561fe8e8b0bbe00dc7ac859701aa0ffc20486b91b2a36448f052a7a84a290a8f0d1a325ad365600586cf084e1db40e5802b042a0a0c1278d068dd30ffc20486b908521084212802b1b2a1b5c147876d0dd20cec9534d958dce) (ReplayFast.packedGroup 6 0x93c244c77108fb00c4758424f9032066c37282cb0d723ac41ca87fb0f021e444a78b1d1d260cec2c9812305ee0f7c0f982c083371b8c0cd855f0b263ac4091861708fa513a0cdc2cb0dca1b8ca6c881929da066c51741ed852a0f7a0cdc6b903da1d2c3b380372116164c7b780d9019e12ac381870f001a00ac007819b052a09641e9824f03621e444aa8923218a2892127c24f091215120f6c7fb0efe1e04758908b0b263a2c09180d9019e12ac006802b2722086c9db829504ae07b41ef54eda2ae2062a70c395006d536616594e1100e536496986b929d72904a74c79129cf253c58e94e59382538e84989d6a9c35384a6c92d324ae1ae43c8894f129a2c74a038c13938a304c50054e1a9b21cfc00794df80665292a6ec7fb29b700d4019839aa9b329e416554d78c5653566728ab722ed534e2a2854b00d615ea9b4c9f926d251baa68c5930c36533e0918036a99b18ac567509f823e427a9bfc66126fe164aa65c5930a96532609692e6a98f18dc96194c58e2a3fe433b5215869a2a0490a46b5922a2c7449586b4a89712c4a2554c38a5e172455a4e7f867e2c7444f909306261c7473f4acf929a29fc4aa8923129e0bac0dc82a1159d530615088f50a5a14bc55c8ab50b9233c2a48c52d0a5e524290cc4cb047e03ec7b885bb0a6e48627bec0811e351ad666686b517f61c7c83f84cb067603ec11f8331107e082446786fd1efa1c02a5fcab50d1552f600484b6a9771a2c16a8836a97338c451d54b793a2284ca558988a96b276c50e94ab132552ce97d84b6a9630a8418a54af93a2424c4dd4c138a46304a9a8d3512802497c718871f2126272c8cc89cea95b275450b898d2957051c7f354a98bc2057430d54a7872e36dc0064eb19d6252962c992e70a954e9e32184b3274d330606e8cc121014ace959802aa93b1e04161546d85fa527405c53e393de4f8ca3654a38f0201a48fc54a185fa02f4a4ec1f7059152361ca85eb0ff151362f59160a88b273c59589b885970b2c521534195d60d9a928c7cd0f920d6478c84db09aa19769c2854a859719741658a24952b2a543e64f5785ce0ddc6434d49843a4202127c253049e07f2456ca7b0f9d0b2e51f82cb0cba1b9435c88ad06c60bdc7ab925124ae4d343e7871d19ea35243c888550582253c4a6935f12562c0c24b86fb26824e3a928c2cb115a0d8c32e86e505ee1ae43e7871d24a2064462c52518f22253c48a90c995c228ba62cc36305820b241568c589a931c748644c5986c61f3c39b8a7b0e7230240318d992709302606a8d4922bd22b616586b9115a205c81587cd06b21e444a68b0318124dea456c2cb0cba1b8c35c88ad0abe39b42a3944f00de523492b8c591556255496848ad8596197437186e50d725134a22865d0d721b9437182cb289a1e444a68b03129e2454a4680270e161c7492888ad0322067457093fb0fb216f484593d50b2522b635c88ad0b7a422c8fd908b004e1c2c1b582c1058e07b40318101001a16543228709031d49460138025055649448af91f504f24aaaa26c6b9293a5234a26549f894a129c22e548d94f6003ca4687cea93b15b417e806902b63532a46d02b1e321f1c28c908ea8f31f3c8fc806914f551961b7904ea88b28bc4eb898f146e0bcca225451834e00aaa26ca2f13ae28dc173944485970b2c521544b922247d290ccb1d0f7e42a447a8345108605c443e81968597197451282cb0cba28fc371845f0d7229045178a192502188c3c8894f12aa25344ab8b43163a3e2c4918b03121e32fca3c9465219a5142165c65d144a28bc1658a4089df070490c42cb8cba28fc37186b905961e44311948c859728fc35c84ef0f22253c4a68b0316fa1f644fe8623257238e4a2682cb11e913be51f86b90f2227f451f86b9129e25544a68b0f163a3e2c4918b03219a512c4a68b03129e2c7431187d728f213baa25c6230eae51e4a25549b85da263aa4cc225031d525e0828107058552564be897f1656264aa49c5190c2952460dd881aa91f316ca09548d929e245462c944ea46b159c82c4e239c4648d440d548b835e060c0bf946aa53b0ac494e548985620cdaa43c2790665521600784dca907014c6145481913a0b72a3fc215066151f60038070a8f70bdc0d381fca62f311498b4e138b8e278a145c0f5051530de4f4874d0faa384c61b54798e56309411f87bea8ef2ae43455475888e36c21a8c35104d1517e20a8777214d3ae641d945e91b70d540d382ab058120ee3958eb8802720ec46d801308d5437e0c890dea423002c3219210a8e70ab40ce925ca8e3190c2598910a8df26f459589d2a8db26cc59589c89feb12ac7fa546ba2be12ac38c515f8556457c01554699e321f326dbc645056236daa33cff51a1212ac1a84fcb86f63f2aa32c75708961a1a532ce7b0e562992a23c729288e29965328bfca8c7225467252b3a87601bc9595461a87600aa3f3c5932116359c2a593910fcd494613491f124a1517e75f8df6a8bb212c714ce290c053af62dc8ebc9c8f4114155826986660cc406a945683ab391c3eb826104d20752867c72b219d250e3218942a8b7172c2e68a69104216d41a387c0836f06dc3ac90c4a8b3133c32953358056057499a5457843a00aa858c959106a253c58e834721621f027c5cb1d122a1ca47c591ae89df188c4a78915288e))))) (q (q (q (ReplayFast.packedGroup 6 0x4542657cecb10a632ba7a5c06d060215a47a550e78b8e439c5cc548197d601ec174948111ed545648f9176a1bf105c5b2829f106e244c4708ae321be14fa5b2c41705860b04029819116c94dee0be800c9c2727249cc8e1322712e162238b84a2a345446c45227a6f61d34913550f96f247f448f4c379c2630daa7fc383136952864f4874d13e152364fd874d14054ebe2528590a7571d9c3b294e0a25b53eca464ed980f60ba416d4dff912e2aa2371d08b29fd066e0cd8a3e8cc316bc89643d185420cfc84983711db1066e0cd82cb07a2222437193290d724ebca7d8dff073e164c3ef86610f9e2c9c33592f513824eac3cc4661a5ce02fc9fc89c11eda19826ffc2cb03360f4444486e30cd24ebca7d94a50e964ca435c86df0b26164405f92e7092e15cc0d5950f0f064fe4a02867729421c748f78dff0f31543e9f4950eaa1b140425b53af83360b2c1e888890dc64ca4334839f0b261644a8695170efe1e043f195150f8e040c1b48f190cee0a748c984a5034a072c1168283275d54563e78b270cd65452a8cc54b28762c9c597cb2f0f9d545e2c980bf26521ae43fd836f22ca4b9c33093f919621f3c33592f50f32253453f94b1938228bc9bfc9d719ca26a28dfca2d13aa33944d346618d721e14330937f237e52c2a86c2cb0b22125c0cd859307a22224371839f0cd206aca8687fb0efe1e0433b8b270f8e545608082c6aa1b1b7c33486b905964ca405f888f0ae606ac924836f22ca4b9ca878783053e0ab415793f90cee0034a36871d07d647bc3cc894d14fe2704a89894d14fe54346ff551395522632a87d0f5058e47bca58c33b0f32253c44f94b113813ac602f800c8dc70f44371819b05961ae48688791129e25344ab892b14fe21947589506a6cf0b9c4ea4eb18b224d9c92b8eb10a9648d4019805323de52b4a85950f0f9e0cec50c89d71eda54467a4898eaa1f125c38e84d50df612dc1f5950d945e275c3a79182aa1726e44d894ab12f954264da92b10a79541e3c8894f24ae3dbaa81ccf50f9d53be0198009095a037c2cc43d183360f4437287310c6e19a49f98676a98f3a042c994bd84a6040c01554598206164a444c7ff073d09761d983b504ba043c44453fd90023772418c4cb28b10f4616583d103351c1e4dd89bd136a188c8da43d18b26422c53c859109561c2c53d87070e12033c069800d006e0704418419ba7fa066c4e086b9298d066e0cd93fd0cd20f44a7d94ef0efe1e04a5e54ef833619a49fe83d129f61b7ca77878503560ab415786772a0a116ca8155058a0a1404203800ca9f700cc0188770a9df066c4e086210cd21ae4a52879125bb093c4a743d19482066c33483d10efe1e044e081ab0cee164438e84d520820b8417b92dd1aa552f60d586770b2213542c994ef297a1a52a77c1ab0cee16442c984a525ce1d1412b82c687a30b2c3f987fb22c2066c36f83d10596201ca7794fb0cd24ff43c2845b03560ab415786772a07003420384a70e8a00946588592a9f7066c9fe91610c721e0c2c884b7157a4dfaa77c2cb07a2201ca6d5021900e40829fec2cb27fa1d9c1e8819b0c6e35643348037090a4b1c33b824703462a1ca7f53fd87a2066c9fe86690062531439a92c6a7fb0b2c0cd8d5927fa1e04a77866b1e4a164c9738103058d53be31b8713095612cca64c93d0b254ff60cd863721161e149fe85929aaf1d946ab52c7a2e616421e8d5030d7253240cd86690d720f443c8894f163a29049c5839d0f8253bc19d82f729f50f461e89503258e1dc40189504a58f066c1e886690d7214049638791129e2c74520938b073a53bc3c1866126de166402493c0aa0b066c33494a4aa07066c1e882cb0ece1d9431b8669006e121433b8ff9150e0694a7f5501848e2a1aa7fc00d29fb03642c944859e4a1c0c067859487a329040cd86b907a21b7c24294c99382531e9d58790890b0b2c0cd8a790c6e19a424291570ff61e042c88593211612aca63803125ce24f43358adaa98f531479280cf006d121635c8791129e2c740cd82cb0cd220643fc87f3298e1e0438e866b0f7e0cec2c994c9058d0f4624282cb03361ae43758791129e2c749c583d10d721e444a78b1d27161f0419d866929de1dfca7d87f3078e1feaa7dc7830cc20b02a77c7bd0e3a06ac33b54c58c6e53125e7c2f7179d537e38e870f93fa2ff450c44858596066c33484851032532c3fc4485a58e066c16586690d720e94a6f91570ff61dfc3c894a50dbe19a435c84851432164c2c880cf01b21c3c01584d5094e19dca66c1a500191c3e4a78b1d045e1c3c0d685b30b6a19dc38e87bf1ee24eae5178a37299a26a2242ce690b26121423b93aaa9bf066c334888ea757033c7928945211e4e42963c19b0cd2537a387c7bd0e3a12260d68676833753bca7d819b09121ae43c882cb258e1dfca7d819b0ece00dc3c0895512461d2c37286b9144a422c2c9859101b2033c255870f001a00ac9db81b12755066e165819b0ff2458475854fb80663ac2a7cc4b112c54b1e165819b0fee1fcc14092c729ef14042c851838542460a1b6ca8b04920db2a7ac127026202eaa79d2dd138153c617b819d059120c61568830a6330bdc98c419b833653be35c94ed8f22253c5178f6f29b3188c5124f6f9382093e95c8de683371b8c0cd873f001e513c520819b29b2) (q (ReplayFast.packedGroup 6 0x25740cd8abd1262448481c8e0aaa3f22549bf4e0b89261254787850529b92af64ae87871c1615c43d5913f157a18dc8459322957b44fc0cd91610b262af43c182af1962009c01287450b221a4c3385161a9f6448e8b087fa9ceb1e140c0867296f74dd44e5898305ca2dea705c7871bc61fcc140916107352dee4fa89cb130639d45a2cb4517fd25765208a2512ba28ba53ec80f0ade382a4aec62312ba2dec407819b2246547c3db830714f9547e311856f14f9448e4ae8b7b101e066c2b58caf85f61eda5bdca25138228bc311953913fa25740cd953d1006448c95c951f1486275c7b689eb0ade0c2419f82a1082e1af43da8b7b0efe32baa9ed53912ba066c891856f2a7554e6517953912ba066ca9e951f0b22164c5e892490ad6006468b8613092954f6a9c895d0ad6066ca9dc3010f6d54e6a9c8a2e97ff0a841728bfeaa7354e431182ff28c554e64ae856b03361ed43c09537957a164aa93cbd10916100427e845ca2a710f4285848a9e1701ec1748f0aa2a3111ca93495d92ba0bec0cd915112ba34ae4028d2a92bb290450c915313fa27042d7839d12d620d44eb833f12b9454e5128a1922a21e1c0cd87b52a6e15c48a95537938227f42d7839d12d620d44c790d513ad45465178a411382454452154bd854223d444a876e957b54d416182c5157a52f24bcc593017e16bc50189cb26ea0a845c4833f12f154d6024810100e154cea4e80a925ce04b41f1551d86121ed2559c29f0ef62acc16154599402280c4e58e618b8e44e2289c6c51345066e0cd85131cc233cc3d385470b261514080800f14f65032730c513033639849fbc7fd073d2f5e5eb8a2ea4871ff466787c90e061652730c19b0a26398492188090f9a1f24a2c8b26a487144c0cd8e610f371b6c33486b917921e6c921873127ed2f263e68bc91e313e167068f849cc3066c28986b9138228bc512951d0c461b8473089eaaa5720241cf4e618542290c4fe824f257223bc7309413269a4a04404902aaa3b1ae4a95951caa5b202c5b4550f84aa466ca8782c0aa57066c289917b1382547c51245138a2628baa87c04b00e139867308b78a9af105c4f55131944a27f44f58e0d22612f5e4fe8a2517ae27aa9d9c27d039d448e3118a7c986f00cc9d945138336144c61b866922461e1ca875383938228dc4d489eb1c1a535c4eb5123986e144c334943b0336448c35c86dd174a4e0a89fc63b0be1448e3348f2522464fda61bc513033644fc3708c370f0e4d8ca87c54529961e9c3fb54ef8f0e54b261bc19b227e1b8428986b929de1cfc0078ba524ae15f45128a371482290c9a6950f186d53be0cd86e126c6066c370943b29de359c00690b91b0553be4a194ef08b544fe289819b0dce159489f952b2a631cfca97c00f0a8954b66f187f329b64232a95c7871b06387c007842b08421d2412b82552a4b318c006513f8a261ae489f951ca7074a04573513f8dce066c89f800f085610843a4825704aa318c00682ad1b061e8c820513f83361b9c70fc5650a892e962b085448a27290470f819b0f0e144ca92913f03361b7436d86b9270620145d2538383361e1c36e86b90fe61d2c9c155259c3e066c3c385130db619a431b952510061fcc3b2845b2a53250c990552783725202a92ce1f0336144c36e91c9938226a49c593ab23912e964e08a3713fa4ae44d489eb2716383450c862b073a25944728b8118a2214c7e18bdd15e61a2c1548ba49c3f387c0cd85130dba1ae4a8eca4325934d3451b89a925925022a8dc6db0f361e842c894c58c2a524e27a84d10a394e0e4e08a370c563c22921d2b9250232a270fc19b0a261b7436d866922464fdc79293832116490ca498e1f23f60bec77a549383361b6c891866927ee3c9492186dd2925441e1569106a927270495c89a91c1a263c0dc83832901490e180856f00d2056c92153838a26524c5215123833618dc36e86db003e19a43c087a30f42422c8918ef50cee06948c284b109564e0c0158031001a525c03180d320b6021c028549383361b6c99a53f78c6e19dc9fb81a526454e0e3ba94c4a66b270495c89eb14320e0c5c248b3882e27c2289ca412a36144c99a88b314494cd60cd8787227f3d6440187f329ee4232459c51303361ae445986e113fa27ac20b8b7a9167270428992572a36066c37394630ad6203c17d8f4729261e0499a8ad9004a4e0c160824d07c20fa4987815f02ae01c497380091165144e512951b0336188ca8e86e105fe144c56f8a7d93824ae4706898f17d621c612788ee8a27066ca8e86e10c46546c2fb86b91382290c4fe92b913d6383420b8e5b049e0a84477891f12e23b2c4388cfb227e1ca4289875914f9298620b8a60aa4712ac2c8551d8336546c373951d1382547e3119462aa3b15ac40782fb1e8e524c3bf8781266a2b64160824704aa093438a871907c20fa414084b102ae00daa8dca41138228940cd951b0dc2547496989fd13d64e2c5eb551b8336546c521951d24ae1ae4a8f9462aa4327f460b8a18aa3f1e1c92b88050fe61d2c784c9a9049e3c22a8ed51b033654743708a43144a4eac8a9c9fd13d64e2c20b9153073954764e08a252a36066c3118a432756518e4d4824f28c6275a9d5c787100a378c9d587f2aa3745444e05517944a1f444fe926513d64a046175151944a1f444fe8a192502) (ReplayFast.packedGroup 6 0x1de43bb83bd0b7a55947098a250f36552c51e8d5512e6400c8df4e13877a361c31187770c4216f44fe93df1ed2518c4e789dd13b62e147ff86db1c25518e31587790c423da4a318a1f142e287474a8e7f12e15596ab287fd20562f2492b5565877a16f44fe89d71432518e52080058c5e18b4311833f0b5e1f044b2896911ca2e044878fc31852504c71c85fd00763d8c00253df945228ac4e893df14253e5651789c1077a27f47ca90b58b7a42d2801c2ff077a36143cd81ab2086073c0ff900305320b0412887831e0142d6521948128493e561de85bd0f0e42d43fe8f949a3f0bfc68f4f959792518c17f87b10d721b847ca5563985a31245ff50b5877a16f43c390b4987f2c3c58e88f5187e2aca9f1ce2b1e3542d652090b50a460a8441b8cd312be111c9f150b5a8c62cfc2b8852305422fcc41b898712fe257c85a511b8542446aaafc15f060e557aab0c3050dc21edaaafc56f20b505ee423888b02f555765779412aab7034c0854237846e1ebaaacc07b1301555e3988e4f1ff21c52aaacbc322f6495aaa9c8f511de54f288bc393222d55465c58d88aa9f15c400c86e11b7217cc09981291a2d3e5651289eb082e504c7ca88eeaa9b0c2467e4f95922a3e52aa4c4d90a3d214649688509b8714946e149058d7e2412803c019200d55163e892c483f703640fd4efb90123bea83bc36120ed2136158884c99f71af467d53d7855e4f5a2c5c5250b1523fe40688feaa871d7c3c388030fe6178431e85e50fea04d45ab8e59006e09e438d92c309aa45d2107c77b041d18469738610a73f4e7c2a24acf8d862b3a604cc09005554ce3e89424a00f159c80343278c6e0c9a6abc2f92a6507ee6ab81fa9df7158477d4e5b8896396a7ebc38d1fad4bb615592ec9a330ac468c5379a6f21512875c64121d52d2e3668b4aa27b1c2489e5077804a41da426c2251099549e35d90cc9a6b0aac69a5247871a491a0dbc6bf036d25b6014896ca7af009c9eb50b3856242ca915c00b245548fe315923ea317002c8c5512f8b3644baa54c8072951529e3b394a6a043179c810547b852a51ea9a1c13526854a261569288a2c718d48b1516d8c7645b28b4c78b22d150161e68b689ed30c347b453f98bc222228a0c4bf22814aee28184569ef712fc7bd501f8f16407a191c32327f1489e0919404a05b048c816500587fa401282ac30320a9393e3988e4e9c57172409f86009093223442485550b8a12825bdc751037a4aea242cb7b14010ef6242952b090a55148bd9543077a55245174ceb8c6e1cc433892270ce50ef6aa284850336552ca93819b090a5514aa5845f2a860ef48bd8a19138228bc4fe92b913ae263c9408a250c46051c74a897312ee23945c08853121e37242aa82a70552180c67584491c55552e31b873127e619caaa4ca1913824ae44eb89eb06e62e12aa2d545145d551e92b88f4aa8b0ef4521934d2a89549e2b88591223e549aaa2c9c1146e502431594809fa710f47e95543877a290aaa0c9732a7f2e04a9e4d3f8f8e34fc78c553da572263c9408c2caa73101432354ef89aa1d0aa40c24f12e14b265de924394864b2451743bd890a1ff46678de305020ef48bd839b025a490a1dec48503361e1c3fe87b11bc653bc1de87cca7cf21a40645373956e32f2702c3d7040d36564f586c51351257682181ab040e080c14981ce890b25740cd848505f638144078a7d16321edc3bf87810ad6365456c859125f213543384d95858654d42c949df936a27e4501898329fe277c4ce8d9500f6111c8a5948111321ddc9f34e0594824dcc0cd895d090a27f417d8d2b138238145174c018a5e3002821c1a52085547e4e085231c0a285494192f715de2e62a84c68305bd38162918a1925023ffc1508e050c6e28da9b9c19b090a0bec6958a42a52306ac8d2914f8cea108c8fd4fff8a4616bc2e39099271d39862b8914e957b2ffc6728993135a15bc1808abd161912162428a4092f315bc7ff44859382275c0cd895d12f212149488e61148628bc1c186372a124dcc6468973112e4dfaa84c77928c54dce3a58e7f2a3d398631b82ff1cc246942b58781167d2af63bf8abca5234ae48e4ca2f14864d34646914512e61c741508853237e188478047198c364dcc2ca44858336200c3c387af0ad63d643f9828129de0e6c31b84850ce219cc97c87189fff0c243db4e618c6e4a424bcca41145e27044bc8a18957b1e048d2497992ba2af44bc95090b5e1e0c31b86390c763ffc73087c1001a0c0419d916180be0b0a55ec9c113fa1e1c55e895d23922864a8487830c6e45842c9938325ce06ac87a55098336275c2d78b2b12ca239444b8fc3081219d40d5937ea3932af40cd87870aea2c348e49382a8b318ac51b51bf912e214c31591bea6ab069456a52918356422c56a5227a5f23a969e287199ff21c6255ec95d0336117c55e9227252226e4a0089c70b8e26c49588d8f12e625c44bb88e517022c744879509186a15543e08ff1098a112c1a28ea4a5232af4521938b07064a449624e618b5e39847ff87c11656148c67389dd0c56171c5f94fff85423ffa913c9b513ea272c501837316ba25cc44b92270ae20c043da877f0f0246949aa522796f626d27ffc96512be2c0c91393891ffe28f24bcc9f512f25162730c98712fe26542d78e609c170c047514abd8f0e))) (q (ReplayFast.packedGroup 6 0xaf43ee87db25a628644fe8a410b5e1ef44af8b031486171ca1247db857a1f743c7812905560d646608c450fb63ef2a45c5c7221d1f6e15e87dd1982191c3c7812906b20aac17f92870586069c976937d2a6a16f46c2954f1ac6290c827934d06de1f6c4b98b81262327f493ec52324f933063c7812906b20af41558cc101ba42043c292ed1a6a091c3e5879f058133063c7812906b20af43ee82ab19823ef67de80d526c206bc12a8b6ca21f4d343ed4fbd85564bb419b8029004a229c6e64cc18f1e04a41ac82ab250e069ca3192ed16da136c26a80db0b224c440064c1781ba330499a859896ff148c5bf42bd8f1e04a48e482bc958b0bfc370920e857b1f743c7812905562b143bf86430c8a302450c8815001a27f406e8c1723e6290470085af1f7a0af46608b391b0a34e41d042bd81ba0aac82282bd095601446d085989f7b148c917904700a612ac614859911c216f45818b7d284a37ca700c8a7035e094c8404c179a3e290ca8b8a2e98130d646048d4900192b163ee878f02520aac56282251c023ef49f5818f182e073413e827f0e81305e4fe871d0f1e04a4155928705fe0cec1628053182d3ef63c781290fba2b14112819d0342522c8af84d515a2361c8fa4e01844a001c1558359209e4a2419b80d514f64d8499e948a958b1e3c09482ab1c0254a456282c1058e0c04a9a83371672088c8b283a0958b41141aa84ab221e003406e8ac50b323ef490955298f1e04a41559529035e229c12a8253267a0cc2a94c78f02520aac0d3910f001a037456291f51f7a17cc9098d39266b12ac8224ac5958a1d22887c4b3221e1d2426d908b1d164c466d185f2a21f12cc6364e0185560d648158e0105821e7c3c24e01855638040d78255267a47c2700c1a718132db439b8c0897eb17ac98847dd8fba1e3c09493352a522fd431c863b221e27f49b7956526de48bc029805f155e16f45208a190a4616bc61488e116fa3802887d10f13f95596180951f005241ac55784ff096d443e5fa863b0f1e04a43ee9529266a4dbc0d6878f02520aac06e8aaf25da16f419d82bf00a201cc71c910f11dd2fd63c7812917ea1f72aaac0272aa9305e50c8c17148155560128744aa531e1c64d551f85562abc06e8da125da0af40285463a08a00ac06a92eca33f54d49764faf987e25c23eec7dd0f1e04a499a8a43055620548cf951f28c6273c1bc8d791f5d547e17f94a70efe397aa31d19f0b8e5504a994e5f9cbe1ec28cfc3011482290c4fe8a190a464d3460c85af12e228bc51b862b187d1f763c78129055618dca5393352a2a391c1b7951d0fba0b847d7946313f93ebe50f919f130e3ebcaa25463a8c6275c52185230b8e31dc4c747dda08a0aac82382c3035a54d48af802b00c61f742cb551d86025202a8ac6370e6612ac63654a78dba0bfc8d254818556411482382c3035a01a401554638b5e290299ad335287a518a980d3010cf1518e1ac8b6d164e1cec39e80d522be2cc469a821f15620e82a1ec73116d950be33b800f0ce5475e338842d23ad4fce7828228a7bf1124a1e53538bd60e643fb53358ffa47520a1c1430c014a468d19544a51700dc7cac3991f29472653c91bfa59e3e547cfc0371e133c2415980dd1f3d42d601885eb1f0a4c42801c5710dc254727cac0310bd6036c55780a1001a3e16259928a9e131d9c11194a70c8612cc38d4df18fb21f541b788838e9636da41cc0db0b251f76259942e851b15ac36d87b683af0ef42f185df0bc216f401b8a2f04b654b417d8a43054227f452081d729b23e120ebc80f074a117c2b595610f6e1ae429182a1144a26a431181b911ea20dc7848883112a23bc48f89130eae452c616868b1cf6020403f884b051a3c6c41c8193002a075a28dc9c10fba2af428d8a2e957b20245e4451b9be20ef47ca89fd0b7a178472089731702225c31587770bbe504c801851b216a2af44ed50b59ed216f4720897112e62e0444b90b513ad146e36d86dd0a3542d644f8b1d0ef21ddc31085bd21260cfc38e8315274e484c33980bf095606b40d2802b001a018c157805100e61574341914aa00727a44ea8a3b0db647226f8c3bd0b7a3e546f889fc9fff1b747804f95877a17845214e138ad624c23eeca2f077a17842de8e13101240ac92b8a43269a3da4a4087dc9c270ef42f089fd0b7a384c3bc86230c5627445148a2b227244ec1b98e950b6e16e44b88b1d113e39f48094e13877a178485a4df18a46375e1508dd6974316bc5878b1d17423f0a6aac1ab20862fda67ec73127e64d4caa54129825228fa5fbc207040609c40e74aa3828e0b945ff8bf71fcd1e6e0a3814500b504a6517879b15465554520879b154633f431586230c4235544da89b9025226ea6aaccfd0c561884a6c89fd077a361c17d85bd0252287c50b8d8912e62e04a0989e30db6547c69e8e0b15b21e0416081ad246d04a61de8129266a290a094cd871b0a0bec36d90431ffe28f49488d6f1b4e34f42f98ad9026a04a41ef4cfd8c56188c31083bd0bd20bec6958787144a1b6c334845b2a5228da551ca2f13822a8c50c8a4313fa148c6f84aa3aa5a0ef42de89c105f634aca0d89fd100a1e1c5518cfd0db6093c4d489eb1c1a5452551c5231aaa0a845f98aa319a5355652085af0a4628946178bf313d615c44c7479b945e27047ca862b0c46) (q (ReplayFast.packedGroup 6 0x178cabe4b6b85662daa289cbbb0a26279296bc9e514424f944d1519fa5ae25cc887508f85562ce419880d501ba229c9b045138a26288281ec7d917161efa6e6c7810efe088c3a0484d84aa373221bcaaf043e08548c8435d84c20d7428d843703af075c4e0443784c2146c17d880f077a178c2ef85bd086e007488395692a42277c42685231951213631b8433109a40f413992c307d20574792503d8c6e0f8c1f0815d04ea09bc7928714909b0e8c3ba8d6f07c110ce31b8ad906be12ac399918486bb0984219880f06ba491c955460f860a4dc221bca7d060e057c2b7905b0dba007a219c26106ba177c22d85e30b7a10cc21b8a43109a00dc4fe92d31482443c8cf852312e625c4155833b122e2e04a438c2d26b6035406e858f131e4d8418081910c1e1dfc81e800d033a5484a218a24a07b495c20384090cb22892307c3010ade2e4c3da860f0dce07dc82d484d886e290c219826110121f2438e934d109934962b78f410dce1eba21bc26106ba178c2ef85bd24fa00dc4fe8223148650944b9852305562e04616898f060210dc3bf8d25208a457c8238255207934961558029095651ac38d871d1f4234948cf443786ba16f4219826124fa27f45218523284a25cc5c08c2d131e0c042b782ab0bc6360421b8b930c1a183c3da905b0dce07dc94390470676423c38e919ea5ff5364517527d90122a52219c35d0b7a10cc3bf878124fa529cab2527d88661e04130835d0bc6545493e858f1c8e0e848229486a33f50944b9897117022c743df92fe88670d742de919f003a10ccab49564a33f09841ae85bd0ade10ccabd95649dfb20248ea443396ee3a3493e82b31b310d76130835d0866164c77e9535069a0beca4e4efd901e057c2b786188867098477e835d101e10cc898c6e7163110ce130835d1dfa44c42198305055635941a681a7058606748cf5131901e29f42b78f410dcd3bf6130835d101e562c3bf85930b22035497c8a890f425312544d583151219c25acd1032b1110ce130843306ba203c557908b001a0ac45ac838f071a00dc258859515a20c7c27d861b02be0f14666d53505852d66557908b001a089432282b128ce1d0438e874b109b44c4517443384c20d7440786372a2a422c219884d0962147430d86152b0a05743d09583005521368458aaf1dfa33342ca435d84c20d7441c95392a362134969925714864d348d192af12e224ac2c8849716b121363c0877f155e16449f091f5260a00dc426903f04a64faaa8dcaaf04c254e4ac6800b0efe0694a8d8ad4ab1b0984a9c958d0019563e0d68dccab1b1dfc981937d2a36560aac0d5151c8d54e6130835d2b162904ac68a432b023a4c19d82ab155e164c2c880d526c21e140c19538ab1b3a34986558ba2062abcac4c00d0c723402ac3c115076956168458aaf22060032ac1c67504aa19c2ac0c95f160655fe4eb8b95a69a2e52737c0db1cdd4c567469314aafb55f406d8aaf01420032abec03100663e12abdc30911d90d7640487cd0f922bac1ae8a9309b22b0430d861515da15bc0b0557987221fdaabbc6b915cd55d601380250e9155ce13f871aa91b52344fc5571839e08129b4d36914652b8e5198a290c462b8a881c63b2205521ea438336a66b4cd438b556f8f821efca5c871f24bd2b8e35e8ae29d1b0ac4746451f8926124426b851eaadb225ca58556b85b238249cb55698dba0bfc6aa5567880a165aab2d52115cd418e24883ff20c5553e52189d7144a4d345179529924226a29a4c7cf09ba2a4a5acc6fb146d180e3018b591a15443e887847b221e342c9a455219b2a28baa8bc4a71525522e37087aea7c731aca12443b89b610ea54aca950f9149f631b8c6d199a165a7ddc8a706612d9e6b188a696cb188c35e8b6484c309843c781291aca0d3417d8b67100a0e44695924707c207cc9034b6796ce09844fe8a1905f61e3c09482ab069a0b0c02983a5061a3eec2d78c2911ca259451287bd0e524a044b285af0f821ef465f91b69f770984a968a409cbf20145754bc390162baa5b3c26105f61e3c09482ab069a0b0c6b281ad1a062f0c3c3880528360e445b380a91cbd2f0e4fe826117861e3c0948d65035a0bec155834d05863eec5208053143216bc61488e11f7b2c0c52185c726b93eee1a682ab2a2a09a4525838f071a00dc25885969f330c1c2ba4ea39f7600da666c0d51e491f761838ea28fb7239442987c58a760af615282a31f3109864fe8261057a1f743c781290fb63ef49699257144a28bc4eb8a1914824e2c51b89a9199a1afc0dc896512d21984628890f054a0a8c91f93e30d150eeea908a4084c327f41dd826125110eee17f82bd0fba1e3c09487db1f7a4b4c1558261250e0b0c0d3946325da009c06d92492a6a059468b938b17ad098650c878f02520af43ee92570fb61e1c7de92d3067649942918a2f13ae29045eb87c5167e15c44b2896912d619844c78b81121e20d415282a305ca01ec0a38e2b0ab20eec1da82611e3540de15288229f7b0d643fe87cc8fb70af43ee87db143227f452192d3269a171c3ea8971163a33065fe8a408fb7290c3ee87db0f1e04a41ac92891432171c15e89fd144a002c003925705562db438e8cf526c206440d0817f22be53bc82784db09b20dbc95a83a1291600d44b9845d122e2e0493e86550d72122c2b890368fb7) (ReplayFast.packedGroup 6 0x183e97e958921c63fdc1828fcd006e041e18288050f0e0e4c30782930fee0f9c0838dac9fef1e1cac490e3100a00dc1c9800d1eb21fd413a87ada2ee2c6437386690a9615147fb87ad243545de2108e1e924f111c0dc82e900f6249c8bb5589900a17ac1ca8de2ab0b0abc56650278ec6409aa14c45715d94cf640487ae9cb31c642008aec9c031c7433892d2953b1d8c38d43bb9b7a27020b2c7ed02ca0d7606d85eb0b2505960b287ed03961e2440283911e6e344454e41658fda072c3c4835d02ca17a41dd86d70d9e1b548e38e590566037401b8e01290e0e5c7848d1106761ff43d49428a38f002c01b84570ed636a21ddc7ed02ca17a41ae81cb0f12349472c80090566037401b94870ed60e5c7848d1106762dac3fe827728d61ac431a845707762526180894887774b4c06e82b3010e014402983baa2bf52e45bf4d258c820ac401b92cf0ed6349276ac3971a2139660e5800d0c7e3642674c76b001a11446bf416586ba1fb40e593e5155e3b5436b86cf0daa007cac2800b056200dc8e3876916b64cf466787a70f521cfc0448165017633a20b2d49702c933a60e587ed0ed20ac43208ce902fa05fc0d08e5922be13dc27e84dcab0b072c3678aaf24162abc0e587ed27ca00dc0e5800d223a475a9f2c39722d13b569f28ed4a8530b1402992d307753b563f681cb0f12482c0068c1715a645a401b4c178ed21154356435d8fda072c40185e11eb22d6c1ae47ed83963b5460b863f0c8218f43f680db026a53123f6c1cb2852305c320863f1daa36143f65429a852072c60b86350c82203c5928ef11c023592a14c1cb182e50a477880dd0c7a19043c18ed51b0a5612a14ced50bbe072c60b87831de2037401b94871daa072c60b86350c7a16f419d958925a650a2ac4c80915262b04835558587424fcaac0c27716d5531601894c49f333e643d84c6b98d61f52ab2d5650fa955fe0e492e0aafb140c28386acaacb25ccaa7cb812a734ae42aa5429a8522902a8fc27704f63962a8dc00d2a2b12cc74554c5951e4fce9f98338a94309d413886aea8d709dc13d86aea8cf2894824d07f2091508e41c8036a7d70c1c4a4533d89624cf29f2c2b126c349fc0e5535b92ca23949a2d4d70a754cf63b08ad0a66b2b340e5530184320cda93ec455080d2b4e5768b5715a61aba4bac6fb12ea1f5a426c5910b26036c4268aeca3af1154536518b90162c92847c2b124fd412672189e89feb1acc356827f0ee53bf620085909dab305c5ac81ca9a9311448c54d258d5e071c0c29344982f36440e54b59955e3bc25a4c9f71456498c74c4aed8d66405435648fb88ae23ec0064adf8c6a36424bcc4510846250a426c40100191c6628084fd0d59146e35785050d6513ee5478784877b164c06a8b2723ad072e0e582610bc20ef47ac880309f615ac14ec29d259d13ee13081cb0bc20ef428d878710061fcc7ac83991e6e3494967850109f61c623b6c30115bd146e13081cb0bc20ef47ac878710061fcc96785010b320374194897886bb0e5c01b428d8dc20c2482441d7a942279a0e5c26106ba072c28d880f05f60a340eb41cb84c2072c407835d0ad655841558d65069a0bec9239207051a0fa416188a702be54d419b4613806e177c14ec5170c29072e30981cb0eda553c0e5876d06ba098477e829d2aaa213482287452b1e092c840484d84c20d7430981cb0eda0a7438e8efd1486290436d836f0ad612ec28c842d09aa39bc24583a1087a00d422e859107d616f4426429d8db60aac14e877f0c764dbc7058e1301ba547c1aa81ad290e4c02426d2af12e625c444b8b8118a22c7481e87bd01f64d6c42681b9169228da426ced5134e15745a482d512811db6130927d0eda2d6457690450e9200946a4884c95db12ac576906b1f420e845688279001a190c38d4b5985564cf43228643001a037460b85df0bc600dc7d08279266a521a3b6c6372a2a4cf439a915f04461c2457683a08397184c0e5908f06760d64822835514821db4749895f1606220eabf8a428edb2904255906b0eda1c7452191a326c21efc2de895f26fa2c0c00688830fad1db6255906b1fea4e9c00641cb8c2609841ae856b0db63bf4ac0876d16b21dfc14e93710a3210b424a801b0396290a9b8c2ab208a508c3a2429d8ce619c40d281ad085a518a0e5d34d16b21dfc36d82612a3a0c040138029085a410c14e8a890ce2072c2c8871d0b7a4aac3ea828312e208244958a2f260a28da9adc9f913a6269429183451ea215747908842a60b18ac37e4b59855609847058e1316b2001c06e8f052a3d25e69b787848c270aac130835d0ad61b8459f82ff0efe1edca53880913fa184c1b78979260a2904521898f255e148c4b9897117022c746168e930b7a0cec2c9953529394c1699e9305050209cc13e827903fe1c6c0d384ab0e914cf6961933d0742178c8fa461384c20d749ad861314861b842b582ff0f6e20241558b3f0efe529c39f91a3255e25c458e8e9306764a1c59c9289034e03740069463083e14645ddc4a709b9184e130856b167e1dfc17f935b1c8e2eec01484ab23ea4f8490985970b7a184c38e9535293a0ceca145361a34640f29adc56b0dc20bfc3db880914814c1673783a092f315ac00c830929ea0e8401a86138ad61b8400c89790612415c309905a99bb33749858a6e9777)))) (q (q (ReplayFast.packedGroup 6 0x1e2c31f8c169b331e2c6cc4a8d8c6a440cac1878526fa2a32656c18727ca1e2c2c98591155e036c97d8cad1b331c6432092fc995b1e2c692800c95bf054c6564a77a3fa253a47dca39144e1c7c522443f820e223a191c1c524490ad608385e10bd61e2c2a585450af602bc0548061153e003431f8e590f0a52842cb832307bd061e08385e1111d041e3c381070aca10fc36a82b50c7a1d7c54d86ad0d5e11440c3800d0096151a15ac107056a159470f940d0a8d0ad60838565087e423c15a8aaf2612151215ac2b5087e423c3c381070aca1b542f485eb006e33a406e923d0a8908ae2c884b70b26009c8934107887e041c115863d0ebe0ad453b85e90bd623ec01b8f7f2a3e37f487e871494ef1d7c31e878724664b6484584571df21ab4875827d1f2523ee11582b5087e2a6c3c385e90bd6471c2a593850096366215ac43f15361e1c7468f09056644940068a9f1f0908ae21f81070f0e08ac53b86350d9e1e1456f82b50852336c96c85931efe50a402786b3006223ec8764cdb8bd217aca1442b5856a19d256fcadf087d29de53b9363045629dc78b90b51d6610fc08387870bd217ac9cd87ab006e1dac66d50b594ee4d8c1158a771e2e10fc8478eb30bd217ac7bf906b21693c5e3d4800f1e2e1cfa85ac78724162bb253bca770a893fde0e286b094ef29dc5d2822b020e15a43d58cf31689336e89887f30fea17ac1cd827d247e2b4a53bca770a8a10fc9f2822b0f0e1eac85a4a77845615142f585e9087e1e1c3d591ff19b600da426c2ab15920d541238336845710fc3c3884d045618d436784290f0a48f4027800d030e146c7bf86b2845721347e681070f0e4f442b4822b1d461ec46798ff684572134759843f27a2423c9818a771efe08aa9e8c7870f661ed43fe8ff6845710fc8478eb30f0e41ac54f876b072e003411587a71afd4d4e2008d7ea5b31da4a6e4d2d8c7e115a426cd2d109a3f3496c87fd24a14b660838b44a353003431f8784909b10fc56f884d087e17a42f592d92351315e62b898ea5b31e1c36b87b10fca00dc0e2916f247f1ac431f92ba909b34b400e884d087e46a68478d9112a6482a85ad1311e1f4d4c01b484d887e4f9408387870dae483c0e18aaf001a18fc60b884c9dcb254c7784d2d8ad215125bacd2d145d1eb6787851e887f1eb43fe8a4116ea10fa5fac5692af52dd63c391a922060aac37487850c722fd49b7808716e910fe08389d7087e46a43d687fd0f0e42d43748565055635a43c28d7925a6495c517898f144a28dc4d4807b03721afc7728895123e0b6c16e923f0d160a941bb82a31e353b9648a8ee4887f041c21f89d6a24b17a43b284b1289616643219252887f1ba421f50b59d1a35c685a8f09006e17a43b284b1289635c42cc50b5806642d221fd1a90f5a041c3c3801d25b210fc7848e8d039e0aac17f8785241e1e9c5b58544887f28bc3d6880325b246a415582ff131e28644f58e0d144a28dc03d9125288623bc48f85590ab610fc78694c316bd4b66517898f13d628944d48623114546a637491a8a1d3259458e8b8121d236c290dc9b9130e2ffc4b0c33f12c222528d4c1070f5a200c751c7fd168b29045a289d69ad3159459f4b45931e28644e08945968a43523d6c7ad0f0e25149a98f091d461eb44a2878726861fcc3b292ce928b1eb43c393d10f5a1e1c6c18cf3128a15943d7819b0fe215142a38d5f25d5251608394db0f5a1e1c6c1845b1ad218dc4a293229ad31eb46b49363299535a63c38d83020e17ac3f8839b04f235a48bbceb321fa1c5a6b4c9431ad143f675983210e351eb63c3921b0f5938fe17f88da8f5b1e1c3d6877123521fca451c9270ef6076a3d6c8a30f5931165098989154626ea5b5c321001d228e5d285e121f91eb6018878716d61fd41cb8b570f5a15a42a3940d0a891eb613983970f0e1eb43c288a30aca1ecc15b85469147041c96c8f368f5b0e5c13987ad0f0e4dbc4518565273e1eba451c10711463cda3d6c1070f0e563462287ad1e6e0074ab44b6b8f0e2dac2b48e3f1e833c5c2a24e3f8ad21ebc7a091771c7e54c28bbc6e70cd215125b5c78724a22dac2b287ad2a621eba5b5cb6b0062405413a87870f0a041c8bb92d9a4a200743c395690e7e0bfc61581fd001e0aec2a5517785563cda5b5c28104f62dac92887870fee041c8bb93ef00620a0480a827504f62dac928936f0e7e041c3c387f70f0645dc29088a306620ce42c78c2b290a4112451d36f003a1e0c01882ff03fa060c00688a32acd45de844801b26de1cfc8bb85652a5e147a8bbc5212a421e0c79b8a4126de0cc419c873f144a0cec822858f09ba102496c8a3696d71e1c5b591772b1b1e14a45c04b009e4e0a9f7c56529154e0e9f7854aa2ef1e1c62287ad003a55a43c38c450f5a041c79bd383145d041e40281071e6e44c62f48b5a9e6f2014083860f1cbf562401b4af580a6025a307c3931a21041e4028787020e17a479b819b1631041e0838e5f2b1220143c38037222e183a3d6c6db15e9183e58c806722ed041e40287872436183cac6958921c620143c38037020e1eb4006863b226215945a747ad900a1e1c8719589006e0e4c3fa82752b1a041c3d64e5f900a397c1b3558d8ac217847ac8f771f99486e2f494f70fe5183e3c385f10f0e324c30751778a9619a47fbc73f001d) (q (ReplayFast.packedGroup 6 0x255c58e88cb12462df443289d7145e1b042638d530f82263c39285bb01f2355a263c3471aee16ec26584c71d5935de31587bd0e4a263c41f844717d652443454b6b809e01ac4448e6d1482164c06a80db01ba16442fb85350afa4df49a7802b0a9612ec252805323de448c4a78957163a21945b58d530f82263c39385bb1aaf03d47f34b6b867602d4006406b820e01ac51f47e3949a478221fc93b0eb90e7e31d81a30ce502c635d86c113c901ae6ab804f0b261644083806b016210fca068eb309a6151c924857b15b24cc494c82f9003e489c05940b187222abc06a80db25f600341588037094a02c2035cd57009e1644083806b10320e7c21f935724d20e6a1cfc04b00d6041c40c8d57009e16442c98aaf01aa036c97d800d056200dc28084a519a21fe4015877f06de0c7c195888f1d6619a40d18a51031e49c40d8847d0f2a253453f927b05b901ae0838d57009e164c2c8804b073e066c5b5806b281a4e7466a854700661f8c1cd87fa8fc715ec269877f0f021f8c0698693034a3d723f1cb2700561f3c1298672873f013c1cf81071aae164c2c88aaf01aa036c97d916b1aee365c3f1831f0f0a1f3c190888e9b2f0cc454984a5006d35de1928ac70f9d355e0278591006a335421f4c0786763a4a55fc801073d254e03682c880d7152c2a293850af601ac03083ffa6de2a220c3cc0d157646ba05ac2b1006e087c9678330809f02d408385e100960ffc0c3940d0cd210c491e85470af6013c3bf87810fc2254c56c8d5692a73cdc23ec2fd2349013e05a83ff030e503491e8431085219a423e8abf009e1e143338adb0096178405a83ff08fa041c0c38669085248f455f940d0a8e254c2bd4abf9b2e0034aaa863b1ce9254e02787850cce43d479b447d820e178405a888f247a10c4214923b0fc244fc385800d01a62c9a1ffc0b50bd20ffc0c386691c6610a4218923d20d60354015800d03464b3c31d93710ce50ffe05a85e11b3a041c91d87e122060ffc719842925c50ffe2a585450af601ac0308e1f001902d605a85eb0096041c0c38409247a0ffc1b387e124a10ffe526925708f90d9e62f90012a06365a15ac80106cd02d6083804b149a495c2f080b50fc20ad444740b5820e012c9a18a4d016a1e0c54f818708120ffc323821f06620cec4a98a4124e61e44548cc07129d254e0259343016a2a7c0c383ff0c8e087c82740b5820e012c9a18a4d24ae02d43f28187056b102478a847c816b041c0258a4d24ae1fd405a8409056a11f69698181147d0ad63fa80b5247a0354719906b0812041c0258a4d0f0a45ac548871d147e0ace92b81818f22253c48a9312816b17ac2f48037020e02d42f08819009617a422d81810f0a4c5c8b54181880e163c2538abf042a534c01540b5809617a422d85e1020e1e142a58545262e15ec8b5806b153e101c2c784a7016a00aa025c2b503020acc025923321161d7c31e878b14f2532c22b86690d59012e0c08a9b0ebe1e2c2f485eb12a635dc22b84710cd2012c2a542b583020acc15a9363299648ca15ac5e90bd6060431e8a9f0566041c7c2878b1d422bb20c0c78b056a060423e90ed11124afe2c892bb8c6a1c6466a86712aaa2a22876c47d0c6a060415a878b020e1644447871919a911f60c082b505661e2c08390ed0b2622242c880bf092e3acca6587f722d21fec403874b0ed24b4c8ff94a5299e253c06c847d177a386223ec47d094e147430b8563224648fe52289c307a22762891d1ef0f2942d63c587fb25b242d431f8ad2a16b1e2c3fd839b25b209f422b86b094bb1e2c891447d9de22974006418188fa19a43c586350f0a1ae415a82b3020e16442c9804f299652943fd80cf03020034253802b216a222481081ad0cee1c74a758a3ea44b0e74a4a8bff13b5060600581812a1a135433b51278f161dac8b491258fe60e4c40c447d820e1ae415a82b30b22164c24b8eb321da222423e9125100e449c3a591ff129e38628ffd2d3163a24ac5208e9319ce2b2ca5751278f16532c3fd51258f1644c43fb812d006d43b608382b51e4f16445b5ceb3111d0ad65b58953056934b63c5876b038a1abc69686b092a71e2c31a81870852336a15acb6b020e17843c585e90bd6471c15990ed0c7e115c54f876b001a3c9c3588b57038a1fd440c82b5281a151c2bd82f912a53c9e08385e105664de42bd85e921da18fc22b8b6b0f1617ac8e3876b001a407c3588061036207149c1801f2492034c79380b305c228fc4e08bbd0f32253453f8f6d077543b65b585eb0bd20acc3c58cdb15da39641fd865c96d717a42f58b6b006d41e626a87ce96d71e2c2f485eb238e1784159810721da18fc31a8b6b273e003483c854aa1db1e2c2f485eb238e178415981070f0a3e1470d86ed216a522c00650b58852223a7c2d2bb07f6100432e42b3856618f43af8f09153e512c9669232909b019c4264cad8c7e475c01b42b38f1632b47c2863522061e2c3c282b327ca164c97e90909f0b32b49b18f849f1f4bec3c5800d238e070c3b48f8e9f0b3e146568aaf22d63bbc8774f85995a4f9431f91d7284532b63c58cad1e2f18d46804e1f964e1f3ca8b9348995b17a465681070dda061c95f8b6b1c362a7a656c78b195a3c5c70f93629e2f18d421491032655387e656878b0bd217ac7198d251efe2bb431f92e2982f) (ReplayFast.packedGroup 6 0x13e02281c1085641142108409055601ac22f81070a6a164c55f8b6d0b2248d4981934f19fe1c7412a84b70a0213f414791d3149e43ac02981d1149a1e644a78957122a219402791af296d0c9e1cb947e83830c9c39f810700d617c40228a59055616442c98d67223e036c0e0802906aa10dc97d800d2a1a12dc10c81a119a213f482382590efe1ad40f3c1e7276d10de21b8fa48383164c06d8591223e152c0228d6714b20aac0838a4b094a527c35a9191259e00dc05a81c1033a10dc1a6818f10321dfc3fb4327820e01ac2f88a4d008a296455f83270a9517c61558b5921dd068e01a8045085e4dbc537958303460864158926c87ff0114217878b0da22a32159d2d3056501ae083806b147d06060a382e51fcd01ae0228181085e39a42a585672876359c2f8806b270a10141ff86b90dbe1e446d7894d14fe1b944df8a2d131a269c150924e8dcb1e4451789c1135218ac567406b830217ac0228e690ace10bca1d81631ace0aac0358391069a0cc454f936f04de1e143f083e480d706040228e690ace10bc2a5805323de01ac89145f98c6a43ba2f8c045085e359c9b79518880b1e2c36892ba8303041c0c08a3e856b1c2c67a874319620a3a0c0c5eb0bd200dc02281810fd617ac2f4876b056a10842158e330b2e317c00682ad0f0a060c34a904501690ad6083804503021f94928876b149a1e444a785eb287629640b182750fe21d2c2be854b00a60ad49c28497223e39d48ff86b505ee0f9a15ac2ab242a17e2138c78b1aed087e7788d70830317ac2f48037043e17ac2f48045020e48d413882af1ace019c49e8409085648f42a380d308de11fc015828f25a60ad45268180856b4b4c35881b116ae07146888daf10321e544e08adb129e25340c8891514fe19644c482a117cd0a3e3858f19235509c610f82b5020e4b4c02285eb04e21084a06923d001a151c80082ad08de0b1c49e82c321d606440ce82e1149a30943ca89c114422b3c4d14271856a1cfc0838045246a087c2f585450a9650ec9c28163223e09c45a283931cea1ad417b8293051e1f841f3428f87260a3c149800d27960ab40c68784851f041c20284a70f0a00ac15c82bb056e0a3c9a383df0dc909c602281070f1635dc778878519c20ab415c82bb04e209dc0068ce904b2129c95942b5843e17ac022925126f21f8415a8421247a11fc237800d17960d9a15ac107008a49443f085f1043e0ad4750854a8be31ae45268ce91de217c2750d23523de014c723c79912ae2194723950a9ceb10046cd4e479432263c55189d69c3f132c26285fc9aef1b640e28ce90c821aba51dca3b0c4a28a26b8c451080d24f631090ef24ad1b9640c87f48d6b1b9481a421f8bd617a401b85eb0bd20e5c155821f208a02d4198821528c5087e08380450556087c1cb857d0856359c2879257149a1e444a78a3714821ad451245f9949a1e444ab8865129e495c8f794b5296e1ad4a56450f9de243ba1e9c3d307b2416a10fcb6d072e0114083873f19ea48d415590d1209e2cc49288215043e03743f0802b001a1e1431f91a7149a0c9e02991ef0f3201ae4ab88651432263ca5589d6809f28548e694ab13a5012e1c987670ff101160228107147d0116027806b008a422c2c9804b0a1e0c9c0cd85f9064e013c03585910956422c53c8593294a35c43b3893c9ae341b4027493d8c6e24f4792866f01a63e4434a4327809e01ac2c884ab23ea391c39a83268bf34b1c06c8735073e0032287c04f008a29e403585910956147484585930096041c526850f006204347ca92c701b2048ca68822f001a185c403816b043619142b1879112aa25344918a7f1b060ab40d087df031e49c451791ef0e2a06c40e8871d144a188c61290c516be065c278887b109609b41dd450f80d6143c8e4804e8a1f4d8ca5244e7835a38d2263c39510310116025804508cb365c5174045820e013c273804b1ae2131c4f586ef1aee0114204888e808b19243c889551196253c58e8a19138238340228ebf08ca17e428787c10f7a0d048094d778f222554465894d16fa248c4a78a19138238345128b5f0c460a84a6081b9037623d48c68f0d18023f3a6b8c107009e01ac273804b03362904aa58f2689cf01ac02791f509ce0e441a78d091ae1139e027806b23ea35dc27381071032013c70f87652515387e027806b23ea35dc0838cd10ff21dfc1cc944b006d35de39c933e89cf35dc035804f0ece0e4c3fd877f1e1200c401a908b0b22164ca5284ab09ce24f26bbc107009e1d9c03580311e12012c0cd8d77103228bc3f987f90efe4b0c38e8e1f1b2e53a270fc04b009e00c40358f09033629046bbd4a526c610c4a638e4e80d7041c51f806b13d5139e26d900b1e4a19bc03792bc80d716f42f08107098e01ac44744c7809628ba1e2c9d314660f444de406b881201163608791129a2df44aa89231196111c6788ea717ba1194760804501021ddc27394be809f01ac02784c7100e16442c9804b225a35dc97394a509a64d5c9ce8cd515b21fcc27a949d078a186a6cbc6c113d535de403859107223d6c3fc85010ee210dc7b544c7820e28fc035804b098e39b44f589c1145e1b043c8894d14fe355e4eb8bff131d131e4f584c7146d2dae1bb8ab4898f012c027806b111239b452085f70a6a15f45b5822f23de448c4a78955129a))) (q (q (ReplayFast.packedGroup 6 0x243c4a68b7d129e2c3c50c8a410b5e0f147e1408d8222023474440b18162279c3638a20890b12144da46b5a3761e44609894c8c2b27fc4fd89f71aa228022f8c4611d311016778800d0d6e101c13b858f067102ae2f485bd008a02ac0e58165080a17c435a92b9146e28944e086250c291b8e90d8a1c8d6b07ec5de45f1815610140228165039616f44fe92b9146e28944e086250be218564a48bf3131d17c64f5841705421fa476592650e3a2fc2273c62517e5131e29188971702214c16b8e990c422e6a202c04503961dac3c381650bd617a43678635098e37f45698cdb1efe344472c86710ffa2b34aaa935e83f71b5c69640ab947e02ac202804504b616f40fd86b913fa28bc6cb86c3135206ac517852314ae25345be85571d3230b4040807f131e3c6c17e801902d62fda0fdca3701561924202804504b616f44fe8a192572275c51787910c5625544a6895712462df44878af30aae3a645ee900f08921e444ab890f129a2df4616808100fe29a442c88bd00b623a470f841c816b14bc3bd82e716d6321a055ca37080a29340228791129a2df42de89fd1d3210f44a781fb163a495c50c8a25233229047b78a2524ae17ac2f4839705560d645988b6d016a0c9c3e680dd0e3a518c3f0800d184a107c0c88397055617a4022835916623eb498b82c10f9e035403880af015655242464405947e1014273850f89fa1ae43c585eb0bd216f40228a371382143c51284c713d634b436689a88a1f1dac36386250d9227ac4d483ff087a21c474c44fd808a27f2273c045080a1e444a68b7d14fe253c3b5878b0b7a27f44eb89c11d3210f47b6824f05ce0a845cf82d6898f18d43688aed08a248c2202c76b0f160e5c15587f510322cc406e850e87ff1b647fb43c593d61184a9c42b393d62c445124217942a27d4a0989e283f71e444a68b7d2621079e3c8894d16fa54e2091c031006a1e2c919863d15a5041e0698e7881bf0f9405383e080d746f43c9404f80320802022c06b0bc201142c9855f009e01242a3404f809e01ac2f085910956041c0228ec31112164c05f908b14f2157c736944f0812037c7ca800d22ca048c6c192330c321f7c526880727221c741e2923f25a2253c48a91af1449037e01b80310ece037c0068645056501ae027821703ce01aca7e930680d70114035842f0856079c027821707fe1014083876703f61dfc0e04405880a1d221ffc0070dc60ffa0f3c04500d6085c0f3842b0842013c6ac84c709ce13f47ca800d22e21914156821b034249c460e90f7168913f6035821709ce4c1c02744e7809e0114210842b098e356421780311e121d9c0069393055a1d2412a86950b25131e0228107157e1c2c78c923514f6003403782ad058e0b0c0ce830a842f0114035842b009e17a42f58217055e019c01b876721c23684028858f01a600ac6dd840584ae095463143ff80ce01149fe870b1e3243840b3955b14f5085e2f585e9006e013c022806b084210ac1ff85eb0bd210bc0838767001a4e4c3228d83055a1d24128825704aa0acc3f087ef208248d410b82c702c60f9463043ffa05600343f08d82856b131c3f941fb83f6164a0f3c045085610bc027878b246618f43af8a7922ca079a0f5c6c91351079e5ab8ad31d9e1ada0e0d1250ff501ae0e0804f008a041c53c908b0b22164c255911f246a50ec6b3854b0056014c06f9091299600349198645055a068410d819b08ba38d4938818f183a123c0d881eb20821f9c3a583ff00d628bc8f7891c81bf00c478480de83830704027804503ce48d4a1d8d670a964e1425984ab223e39d401584e70bd617a40278045020e1ad401b8217801a085c32282ad178d0ace013802512c61d24259928c843f1b7c8f441e7809e01143c581e71ace4c7a0f3c0090966087a0e0c5eb0bd23e7c027406b9436270c4ec8aa31321013e022804f0bc2157c2c9859100d6335401985170c2a185c40380ff1cda0582035c04f289e0112027c107147e041c02281c1085e01ac02782b50856079c2048a4d05650ad60838045085e10ac0f391270e7e003ca06878b0b224a3c9ce8cd524d20e6c3f98d9915b20f1c14dc2af0585079ea0685930b224d6415a41c1809e01ac14d81e728760114202819b03821dfc54485908383164c0e094a4880b1e2c2028635227e35c499141e783ce041c526829b009e011452c806b0b22164c6b394a52996152c88f8033038253ec3fc878110321e444a78b1d14823a4c19d84fd22521ad227ec2f709fa0b040ce93a489fb4ab452541e78f160a6c027804514b201ac08385910b26359ca65854b0a8a447c67f8ef10fee1fec3c288190e960ab415b82b9274a00341ef8a4b08a20a540f3894f148228dc8fe8a248537011452c804f00d6041c2c98abf294a152c029829b03821dfca8c91ef149a391a14dc591092e152c02980452996359c55f8a590f163bc43fd95190f0a1d2c15c91ef0f9e1c7414d879487ff31144e8429b929e255c4958865296e52b431286fa83cf159c3c8801b18450706a7d812d0ff5068e1818d5a809f01ac0278045085e0ffc55782ab0b22164c2a580db038200a41aa8327034652ca0e0ca4b09aa46440d29030809f041c51f806b0382013c39f80450856411421082ab020e1644981934f086e12dc2808219034233441988259208e1dfc1c881e70535) (ReplayFast.packedGroup 6 0x1e045208a1917421fba3f5c045000a00541de861503361f9c4fe8a2f006200d43f5901504ea27042f587910f2a1b0c1708b0913511fae51781c10efe1e0452087eb0fdf253c3c887950d860b848d289a88fd7148c5d089b92212285a1ffc3ff13a51f9e1de8615008a1f9652694ec8e0f0b9c80d46e5a5ce164a30ac4fd002a3c241de86150dca28bc36189a90e0e340c4eb4707800a00541de8f09072e2abc27e86150dca4dbc51786c313521ae41d288190ff20aac0d5916d260619d2372c0151e1213f43728a370f22253c58e8b0f061a290493287c10f7a3d7c39291b68dcb005427e8005072e0e9440c87f70ff21e0413d833106761e444a78b1d148249943e04615949a286451b8791129e2c745209199144917a616a868a886f17247b943bd802a001489340b5940226d44e5833f05ce29541508615129e18f473f4015816a005499489d6802b005402283bd025202d4526879113ae27049fe85ea877b001405a89d7072e20041a987f70f0210da05ac3a5002a011400283bd033604a405a85e90d6b270452b85eb946e28bc315804525b917a601880350ece18dc3988d3d27624844a6440b589fa005402283bd0252148c12d87d10afa29343c8894d14fe2df42198a2f13820b9c1508ce3019202d42aa40c98b8a0dc48c180010191143e58785231376188c6e482e70e0e14a41518ddf1e36104442444c780320bf410244338a461e444a68b7d14fe25544918a151372284c28786230aaa0eac579909e881f2934a8341bf945e365c36181bf13510ef61cb83bd04f6413a1dec397000a1fec3c08359086d0c46173879912aa25344918a7f27be460a138d11f244506fe36f83bc816b112422580b51572155a00ad01f13ae1e2c3b5800522d209f49f2847109fa28642198a3f0b8a17241b7825b0afa005401c80c98b8a172429182e70f2a253c4a68959161e227c53f88351ec22114425886f0192270415081dd17fe06fc41f41dd867a0ecc1188310837f211442e85ad00b62f6a00ac0350f161dac13e80ab06de19ec12d80311de2003435b8ad302d6471c21e86b908be09c41d5879112b220d44a68a7f12aa22144a78b0f0a460b9c03f807b1ec200bc534884f110220f400a84c71b7a06fc0ee8e25081d131e4dd89971b92077441044718c7e3bf435b443389fa00148b4827d0ed64f943c58045006a10cc00480ab08e228fa262c62519a511c63b5878b05ce1e544a7894d16fa3a6421e8ef917523dba219c52322d209f43b5878b006200d477886b715a610f435c8555111a255c70c42918c7a3c8c8ca40ab8c6a478a002c005153d024629182e712a229545ed894f129a255c5a18b0f163a2df44878cbf1f861f0473885fd00b613141a28dee800b0a4402285bd01223c2400281cb01563f8c40287fd09fa27044eb804503961e1c0f3876724ca26a47b68b2b05420b8c2638964852302440028045039602ac7f187fd1481079e31e86d7204d02ae02281cb0c7a1e1c3b385eb0bd209f413c8ad31df21c6c36a9134800b13f40488f09008a02ac094800527fa0e4c3b385bd14320e9412d8a410b5e02343c887950d72293417082ed0c6e410c5d08d3d086623bc4858e991c7217f4300808109c604e474483df01ce0a44015408d8b5e253c4a6895716862c3c5be890f197e30a474c8e390bfa1804271808c815728fc048863d0f161d9c05587910d7251ac38d84b3246102ae27e8523012218f4002878b27fa1d9c2f585e90b7a253c4a68b1d16fa3a6471c843d00e63be413b87150e361c74259858f08e2330461682af2442261a002c0450156079c2de80911e12001409443ff9f2e4da212ec9cb140226d419f937505ce295415090b1129e25344ac8b1d113e29fc5be88351cfa0c4c18a8dbd02e6399c12e4005945e27f450c89d713823db4520800505ce446a0f3c0911e1202ac0f386b92a9629320f3c4fd0156275c0f380450b7a096c0488f0902521e444a68b7d07fe29fc5178f6d0896112417382a1190d143e50a844b0892460a0f3c0450b7a024478481e702510ffe95889b1137a15542ab82e700fe020478d862f054646d206ed3a90f2902ae51f80910c7a1e2c05587950f221ae481393a8815702440228f090b7a253453f8b7d13ae2704a9c843d1df206c47b682e70775024602280ab0122072c402860e812328fc06e804501560e9412d85bd07fe117c27e850f143228dc9c58a41145e18ac35a8a4d0d8626a437288ef1216253c71c8e990c0217f43ca844b022202444158e8911be3922372cb0f163a30a43e080530676490235ac5230f22253c4aa894d12ae2d0c587892316fa243c65f8c2915e638e404686008a1f02ac02280dd2652293492b8791129e3dbc202c80115d50ffe06e80450b7a27f44f58a2f0d82523a06eca3f09fa037428784050156407c3b5878b0bd617a42de8045129e253458e8b7d1d3210f41ff86e515da188431a86b525a61f92372d01f0da24b4c37287e5a4ca1ef2372ca3b0d69143e27e80dd0156407c02285bd0dca1016287879081bb28fc05583930f1617ac2f484050f221ae469287e519d2037453a47e58d7234b45de87e1855617e2202c4fd008a02ac80f876b0f160e4c2de894d16fa3a6421e8da90dca101467495810d6110162de894d16fa3a6421e86d10e7e003c6d482ab14ea037420246e592ae)) (q (ReplayFast.packedGroup 6 0x164c05f89d725a60f4215ac86d1481097612e8091008a072c00a800516b600da12ec25d012201140b28015199109760488787008a072c00a800517661fea091c2a10245070600293f7012104a651292b9146e189442886fa8247285c50981230a4618943f440c985560b0a048ca3f000a02446ac8045012204a406482b503822904002801504ba066c4fe8a2f143218dc1ff86c31b2e26a478081ab05ee3c9433a904327ae4c2a1ffc7911742253a12ed4e12465070604882b50c6e011406481290dde00142be825d080a066c1ff81c114322e844a78a56838328744ed81c11389101604880c9000a1e2c3af88190fe50ad615a804502521f920e0c2e70a461e544a7894d12b22c3c44f8a7f16fa20d4308843705420dc46718f6105b206f40dd8a6900fe21ac0e08e4c84bb27d4500825d136a272c9ba833f0e0d0ad60648091002a00143c592330ebe0ad401b431194aa0a8473f894e83bb06140e440c9812203240028d588193024409480c90c6e33f2064c09127fa0244219875f149a011409483110e961bbc3e8857d13ae1e440ee84050a4625345be8437019110162918791129a2df421b8a7f12aa248c4ab894f137a26c44dd861127be43142028ab5054a4602188c0450f222554491875f0e9626d44fc89f71bd21a1c225831127fa272a219c12901220054002843309fa143c0cd86850c6e555a342c09127fa275c2be87d1008a04a404893fd149a077400a839b021a1bbc4e080c9819228ba0eec791129a29fc0ee8a148a1f0244002908b0c7a1e2c990443381224ff44eb857d0fa201140948091000a4ff4919819b0ff61dfc00a8037021a27f4aab8a4d0f22253453f8a2f03ba1bbc4e080c985ce1e444a68b7d0c22253c53f8957080a36f418881bd0d0a032474c440586e20dd4534884f11a2143a0eec9b9139e1fbc21982a105ce06f416b41298122001400a883920d9024651f81dd000a02440cd8129008a10122e4d05502fa073a202c9fd1382148c5208a2f081e499450c8a370c560a84438912b0fd21c742029436812301140028129012207744fe8aaf002a290450c85af072201141a682ab14ea0cc406a87e3188e06940d6822883bb172427e80050f16011409481dd24ca4ae450c8a3713820a84436887105d61a3c4d4487185421e548da894f129a18c43198b1d14fe2df43e087bd1d7e10dc1a087250b8921b651b92d3144a1894330468f8da64afa0eec00501221e2c094801519a21da41a682ab03ba00da2e4c12914811716421883f104621c403f8eec8123024451f41bf8c82252a048c045025206fc0484405881206ac33c41dd81b60e64199409193fa28644eb8a37145e2904932862b14ae0b9c04891b5129e25544a685c50b920a941518b0f163a248c53f8e9f21521ef41a28e4d0e4a210c0de83750ea20d2a0dfc045025206fc4fe8a1913ae290493289c106e20b9c19f901b012106fe0948819000a1e2c5ad80151e1d04a602281dd037e4ca4202840f025119f61238228837f06fc51f45e983560bf416041bf946e07740df8a2f14be18ac02287951ede253a0dfca5f03ba28bc31584fd14321e544a68a7f16fa17a436186c113d626a433e81bf0d1e0dbc0de886d05b91a3e00a8a2f0d821b0c35c8795129a2df43088523086e253c53f8955124627ac4d4884f037e0dbc1a581b10cfe156403d898f00320bf4907434b8d1e0b5c2248dde837f293435c8015000a0d2c3b881be8cfb1b0436185230cfa1564436c07b0d7227ac4d48a4d131e006417e8d54837f29343fd877f037d17a63ca895512462dec2918795129a2df421b8955124618ac92d82a505463c6c2f485588c23112c308434b90da1fec2808aaf0b2a4dbc1a5486d8efe1b7c55785930697337406a8b2683bb00143c581dd10021fdc5ad915683bb0d2c022857d13fa286451f89c113ae28dc7b692b905420b9c3ca91b5129e25344ac86310c662c3c44f8a7f106a2ffc16c8f6100fe208c40d886d10ae39cc0ee805b108616b45ed48719096206c03f8fe88c23171474c434b8f163c5c02280150c220dbc1cc887113fa0c343dc8881143228fc4eb8a37144a26a496682e70c4a42f436484df129e256448a8b0f106a2fe47b0834b0e4608e4612434b9c6e0d2c14383b29113482c53748818f16005400280450db200dc60b8453109220f45b84871808a27f451f8a37257228944f58625082e1b1c5d788e90322014c7d648498c82070c28d41eb947e07ac51246118f1600143fd8769000a0054a11422b947e07ee51286c713d5048e4fa8a71142500560028045002a072c3b5878722d209f4238803503f6048c79c8ef883f700d4022801503961dac002916904fa1e1c018816508e202ac66792d3072608ac2c980bf03f61b5456986b10c4210f4308884913fa21641e8c3d1148121664ed82a10cc1212695889c526a225944a48b8117d625f2308c849137107ee01880350ed645a43c387f3199e0e4c0fd90b5003e1ea43088b449093287450b89cf14261c7c1e8483d97a2447c1388f8909151fbe4dc8371139d1fae5268a2514ee1e4200ac015147d1f9e5228a390c56148c2d78a2711f646643308965054a0a8c5c087db086e213c78d910c8c2b00646aa43bd963a2cac88489d4838339cc0ee4015808a001400a83bd0c2a27f43f3819b145e1fac3b386370382) (ReplayFast.packedGroup 6 0x15f43c8894f129a24544958b03271e36243ea8cef24ce1d4c3aa871d14d219546c6888711a23dec380816f04660842094ca3d1bb228e2022ca03116628aa00ac5bd000a290c51f89d705ce3082002c215008a00540e580051006178412e81652a8654ac7ac87871e5204a436781c08253011400285e1002a072c10a8f5902ca200c12e839b2a8654ac4e087870fe61d2c96982a10252125c95a4215802a00142f08803008a072c898825d1cbd070695d8598802b005451f404b85ca264200ac015000a17846ac801504a6070400285e1009600dc81083950efe1e04a918310838300541298215000a178415a91bf008a27f44eb8a2f03822702188c0050bc24b1c0ab804b056a011456c83e507c60a54126824504a20f3c17c9271150e011ca9a813685ab06b433942b58f16331a129c015000a17846ac825284eb2b448fa859928e2494a129c045000a1ffc4038015237e094c4e08a4113fa28bc4eb81c19eda0a841738795129e25348588b1d113e29fc5be8b2b1cfa16dc0e04253802a001440387ff237e1784919875f0c7a0dbc4e08a410622275a074c6d31e01036608780e91cd5005651f8a37000a178413a8253056a0054898819b275e011451789c1257218ac12782a1112a23bc4a782d505c22b6406c42d5800a1e5c52686c31b2e26a428b94a900560a540d49055131e01ec16d867f0ab1036601980050bc203643f986e5293909d612982b5002a44c435a40d98a023b5c0024015946e094c13a8015056a036402280050bc2066c16a87810efe0d2c8968036869726c44e589d30542148c31591b512820b849d4894f234a30344e842d58ee21fca13ac0d9000a00543c589d7204200da06cc25304ea01141d280d884eb085402282b504a600142f0878b0fee0dbc52a894f13822c7444f824f067e0a841e8909284a728dc12982b5000a178413a89d7072253dc3fc4253802a085402282b504a600141ae85f70fa215f401b84df13fa29544a78955129a248c53f8b7d163a4ae451789410c560b9c1a58ddf089210147c3890701020b4c415875105a90d2e854834b1aa61ef41a285b710850d2e392872710850b562918ddf0696112416a8f8684a70d7412942b5946e001440382b513ad11c64cc82f512fd0ad610a82b505ce001402289c1067e201c3ca8d53129e227c4e08f6f1eda0a841e8c6f706250ad651b8005100e275c17382b507a209d2202c4712a710f460028a2f0c5601142fb821509be27f48da8795129e14a458e90a9053e148c019830d002a1f442be92df25fa0f442db840526de06942428d530e3a50ba242c795129a2df44a78b0f053e148c19d8345058e210c41f80531bbe240c29f84491d3a11c68ad85dc880b16dc58e8915145e1ee49698a4d144a3a4c8d78ae10822241490c43d18f7210143f142b5946e001413a8807056a4ea400a803325be4bf432082b10ed200142f0878b0ff621240e1819d0db2063c7c7832b25510ad600a827500664b7c97e864102d6085427e85230ed200142f0878b0ff60dbc26f88070bee1f442be8795129e25345878b1d14fe2df44eb82b52162020403d807f07a247644f590a725d2210c41f88231206177475344058f2a253c58e8bdb0f82014c19d909c87a31ee49698e93144a1ef41a285b71086216c411805b082214fa193c14b07710ad67c38b9b05b909d600a835d006d094e8988036802b28fc51b8045000a178400a821504a609740cd8a2f01b20e4c3fc89c10e9609d413f85eb0fd61e443618b0b1351094e51f8015000a17841cb87f904f61fdc3c08331069a005400285e1072e1fe413d87f70f020cc419d874b042a2abc12e8a3713ae0b9c6a983550fd61c749be94cd04a5085610a8a4084bb1e2c3b587f2842b4fe400240b58c6a48c200aca3f002a01140028807016a03665178a3714ae253c3158f6e816b011400287ff002a27f405a87df0bc2562c5268791129e253458e92570a46290406c8c07231d036614f8836816b02d41cb80050bc21fec3c087ff155e036413b8331042a094c12b941884a71dfca174215800a17849bd821526f903661cb80050bc21fec3c08aaf01b208549be94cc842b094c19341c18a4646d4316862f0b8a00b47ab40b5816a00143ff80150bc22abc9698a4d0f22253c58e8a2524ae0e5c00285e10ff61e04612819101b209dc198833b17f628da06cc397000a17843fd87810efe00c401a90b3001a4df419382151a8502d600287ff1481005602280050ffe201c01a85e10f164f943b5916906de09f423880ab25a600544ff8a39138629144ec8a270a460a8484986251e5d005605a852325a6290400a80918542270200ad4f31d26354c4b2936705ce214c31289d0800b01140488165002a00140e580d924661e1c3af87f3100a51341cd40d9808a02440e587870382036436792bb000a1642091c6d7185503660e0809104ba56240228165000a0f440488005008a0704890911d080a048c12e958902ca072c15a859301b2112e0068433855a49fa15ac74b0daa4b4c3c384510c7e101c24584970ae247fc3c28485112a22bc14f82b50dc610cc9128967125a290486a898d15962622219c9bb138a37ac3304405812201140e5825d000a297215ac9cf13aa26c44e8862510b1048e0e08091008a4e2c0b289fd1382048c15082b487ff100422b43d1a802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35340348047087a1a3a22ecb7d0fc9011e098809f00a61b8435c807308ba011c20f848d0a16146426c84d11e0612441b187ce88bb04c404f81330dc21b7c35c80730792343422e848d0a16447c7818491943212443c8894f129a2c3c5be84f71f8e27ca27bc5230d4e14f2248c9ff141a3f1c484912e88bb0f240398bd11e0651cc19d86f687930674156836324b90efe332804d060600641df803302a6257486b83c9001641a21e4c04d06060efc0a98d4d00d2014c86b8665003225740199057025604c4023869517ee124415d81a7057e10f484484010056146426c8f0306663a943e79257079234ac6df89fd0a462dfc9ed940087931f8c30843bf8cca0134039830300321b946a681c108ba1c1c0af8159167e0efc01b8db90a0a13dc0448495000e2fdc0e781a7040a00ac1ee83c908561fe437143bf809a1174332830300320a4c82a8205033a0efa34ac047083e2b6401582950d291996026830300321b6442c8665006e114c22e86e580be0222332c6d9060600648a1804d010604c40a9800d1a9a114403484930922135c04fcad903da00aa026c30300321b9436c9143009a00cc428866515b1013600c83030dca1b6442c8771013a070404f856d0ae200dc229804d15b221b416481df0d661e0c98c486d95b202241578bb72829013637286d90032013441e4859838a0a4c102466581060034778866490a3027437286d903820c0c00c9143013e0b243428037010604c40068ef107be11440ef86b2907b114c3f5c515091d013604e86e50fce1b6418180192286159c2b6841f001a0abc0268bb705862f4419d80730b2e1bda3f3c7e726611dc62b3809d0ada01cc18180050ee20b2419d83630ded1f9e2168c908ee3159c2b6877106760d8c00280730def290437b896517021f965058fc714311dc637286d9013a070418180192286027c342877103be1f941ef4771a36600dc041800d1de2408a372c6e50ee21f9c1c8924916711f9e18185710ace00643838a4d29da28fa308ca33145229145008a1d141e30342cd85bf0c211f961ca829b01111f8e23a87e3147d1dc6372800500320c0c38385670ada15c4039833b06c6293470c894f129a2c745be86f7143a3f1c50746f788ea1f02372c0190606027438385670ada15c403986e505920cec1b186f68e0f1b7c4ae46f7949a27f450c8a3f0f22253c4a68b1d16fa3cc488846e580e615c42b6856703561b8e52689fd147e148c3c8894d16fa4a042ab46a788ea166c5074695aae21a1601a8031052608145ab83de88bb0c0c00c8d4d092612440ac84d707cf2b64914802a877f073c01a803108b907061818019293a070410283d71a420f9c3c68019060652740e0820507aa02cc14987810efe469498c82c5033a0efc1eb8d2121ae0f9c34a8037011200243428d9b1f891a56039877f0106003491c843d149a1a3e51f83ab13f90f9e181949d0032070410283d51a9a15b405990d705261e04162819d06764c645db877f234a1e2c52183e7006e020c332800c87cf114c13886b10e96141c2c88dbf148211d463541c186061e04162819d293a0d3498c8bb70efe469400c81df038239846a6856d0d1e1e2c0e286ab2472003433f83a310220f9a347c3030f020b140ce868e83830c0c3c082c5033a52740af815307820f6469081c1039e00d413f878d000a17bc3fc41c186061e0498c82c5033a057c0a9949d07b21a541b09007176e1dfc8d28d2106be0d34331833b0f16071435386ab148600dc545883d0a2a4b4c28485bd0bda070435ad3a120791a5600c809f0d2a071435580370a2a124a34ac1cf006a147c22ec45d00120222347c303293a0d7c1a6866306c21e045db877f1cc2435c6a6856d0f1a073c002825b04fe2a2c3478a4108ea1f8a347c9ff14621f9c50d4685860619fca4e8781176e1dfc8d2801905260f5c1ea80371a42435c6a68515149a15b4247840924e919fe04181531a35199622892388cc318d436886708c23253c4a68957161e2df44878c351fbe17f42048fd28bd71f2426c861e8bc300fc07b8a848bbb20543d8450f85f636ca1e8ca110a560f4227ec5251421121640487c8880b0aac161904700de45e21e8c5f7142236fc2cf8c76879f166c63b435d9d1600da1a5d501242108561bc8b071815005651f81c1002a29041a58215129a1e443ca86b905c20bb4175898f1352410c0d5835d17ee28bc00c8d96842b23fc50c8005148628dc2de8b0316fa342c3ea87d91a621d4c3aa882b109e231ca9c8215079e18c422643cf96fa4ae410a85571d4e18cc790434b802a07041a58a4086bb0d8c6488d03248238cc9c241138226044416c434b86c60d2c3e7877f0c72199489f952486970d8ca8c87cf086210a4719923d0cde2c9c7c0800d1d1603541568694838328fc52085bd000a0d2c0e08a4d17450d2e00a8311901a2da2129c80d2681070600a81c1144a094c36486c7135227ac5128a370c4a001452185bd1b0a4ae46eb89c106a60aac17b8d3910aa17cc5b381a7033a4204a31888909b62db2129ca370c4a001452185bd0f22253458187d9042b2df495c855705a620da0e0c015144a070436389eb04661b244d48005148616f46c28afb042908ce1769235131d08569c787d906de0bdc42a8b67209d070651b8005148616f40e0421184221c020e0c625000a) (q (ReplayFast.packedGroup 6 0x4cc0cd428d94064e2429f4281838228ac9c484c5147909c64ff8a2724de28e429184c48383553c95240e380562c9c4ad40df91de54e2054c9ff237230a2023c04d0ace038c19780df0056011c054801906061b6442c856d05020abc02f867f006e1f9c68d81c10a2a114c41e827109b60a3410283cb06760d341e083d90cc60f5438b85090b7a1fd45208a431d260f765c5938e87ab0f2c1a6833b003202a436c830310b20a0402f867f006e1f9c071874b0ed21d845218a411d260f4e9e3895e87970c0c140805f05350a361ea82c285030cbc06f802b01520c0c00c86d922860a34140845100190a3620f800c850302a418180190db2450c006804d003202a436c85670ada324413881a38c7e35c2071c32f01be00ac054830300321b648a1885907a60a3402f800d08a2107c24740df81521b641ee40a9865e01342b3856d0ae2011c18180190346037c36f847f08ee038c1f3802b00be02a4a3d83c92766027a071c3630606038c5db94f1055e003483c848c81c70d8c181805f01520f2400680e305260f7c1408279071a100c321919481c7017c1e4800d0152020c1b18303039e113c27785ed08b2215416081fd01c61e0c09b83cb1ba5116627780330eea00a40f983df071e100c53d84a918f9113e02f83c9001a02a40148363060600dc07084a3091a11640f9844f07bd12363c18406889f0d8c18181f305760fa440083a328f24bb206fc1a306c60cbc02685670ae20c0c00c80df052a0a4c015828d00be02a41e4800d07a6307c227848d24c213be400839507c5123615d8bf6851b0d8c023830300322edc68d94f1055e054c27740df83460d8c197804d0ace15b42b88047060600641029055036206ac0ce8505176e346ca4e80df0f060abc0a9848d001a09fc13b8d85232a0a345268dbf1945141682a819d0606006410281a306c601340548685039d0f4e1b184d90f9d068e0d180530606011c02685710ada159c00c87071a3604e42a983d3032229342828a33145229145008a1d0c221e44311800512ae420c942890f0a721802282c0190606068c0298707009a15c4526856d008e346c09c85670a0a00144fe8a3f14321e442d78957121e4a04300450580320c0c0d180530e0e01342b88a4d0ada011c2b38d1b0272286451f879112ae243c28245538d72020c50c8a3f0f22255c48785050a3f2804507859b1739141623a86010b7e282a277c44f001912463118c24889f107c01b844f0fd51236026856d01be00d413f827d03361fea22eca190f222534581840f93822e6452143d3808e0c0c68d82c907aa4152197c047060601a40ac8d1a83470c0c00c8707009a159c2b68571149a27f451f87910a46253c587938b0a79037e18180190b920812026c0470606006405c8bb90346014c036813901be0f4c026840f065e0984041851e881f0f4c02381a302a6006418186d910b200da197c51f0dbe1b8422e404d808e006418180b900be01340d1815307a6103c06f813900da014c5dc800d0802164419786e10a090cbe02381a300320c0c05c805f1772124403680df009a0f4c0a9840f001a11442008591205a00dc149843d0272014c82b8bf7040a257428581a7057e0aec5ab901504ee00ac19784d90e2e117492b8d2b1b7e28644fe8523145e457c30193db138d0f4e246804d09220f4c2778295275e00aa277c48d008e00645dc8303017201b4130808300be1244102905502fa00340d581a7089e418c91c802a891b124400c86d908a6124c28a802b07bb069c14a905487a700d402381a302a60c0c00c848d0dc234841e983dd251255c2246c0df008e068c09c8019060602e40368053177214144ae845d9432293424684ef08b9141635c845d14321234277c791129e25342828b0f16fa13dc4f985531fbd12364ff8a0d237213dc2df88e2809b011c00c8303017201b402984ef1b72140c27c86b90db21b84041848d08120132282c94f12ae2c3c48784f70c0211d450044ef808e068c0a980191772066a207c19d09de00da06fc0470346054c00c83030172017c036849117720d8c1e4800d01be0b2c332802b034e0a5482a86d90a0a066a165c44f033717bc00285f281bf006418180470172017c0368491079200345dc819b08a2037c146c00504c2464c16581a717ed037e0238019060602e402f806d09220f2400681a302a6113c01b829308a20d8c06f8b57079a0e34659828d1c5e100e2078a3e81bf011c0d18019060602e402f806d09220f240068153089e00dc149840308a20d8c06f880110161e3434a86a785761e1234ac0190606011c05c805f00da12441e4800d1772068c0a9844f006e0a4c1b180df100236fc2288403080241540fe86b9036209fc13b871b1945066e00c8303008e02e402f806d09220f2400683631772199401581a728f63bcc14a90550db2073c13b819b04b200640e780352a92317402990550d721b844fe93270a4623a48dc4665883e123428a95490f9d141601a84f9039e1234a3d841f00551246181806902b235321dfcb37080e134427a84b8809b27f451f88e90a4a282a023d2350cca0efc37080830d72013403983030032011c82d813902be117650c845d13fe27cc62d8fc688bb286422e8a0d237216fc63a8fc688bb1e4422e894c810700141654047877e1b8435c804d00e60c0c00c808302a6) (ReplayFast.packedGroup 6 0xac14a8207003a11446b88c0b8e061ab25d6c4db084200ac00e8bac97e31e0431e90270052135480b84071ae21aa400e820297cf18f45f38c090f02409c5f891a7180d30268d39318980f0bdc8cd93310e912fc65f382f70c7a1cc453d8ddb0e6e2edc164949d29e21014157800d1ff2152c21083fb21fa1acc3b081df202a053c085812d07bd2f9e17b8bf117ce301c9fe8a7b1bb61cdc164810b080a07cc1ef812d07452fc636982f723361d8c0e28bf10c7a376c39b949d0d6e3b3c2a54be78db21b5c5f382f7006e1d846038a7b1bb650145db80ff29e22ce4157800d095e3692603c6d305ee466c5f8d1a70e912f9e17b8157029e054c1f384db0af615325e5c7bd14912f1e0138f1929452586022927689a31344389455392c2154a5dcc0cf0b2d2ea650185a514212e8e4ff85a5141929be677852b0ba23f247e88adb14de29a2307c8070c1d09161228296973f28bc9c689a897370aac9c24b8b95b640922a7cb0314fe36242a78e088b1b0a8c152882309361632577cfc915de3f4255bccbd156e11a2293c9dd000a27321f6c81f0a4e0fb429f4b7b8cc61c6a5b8c2fd00321b7c0d5847d208635545e282af26152dae363879096c3001413c92c30e361ccc8ba4b598ba2351a588c5911d1641ea56dc7d504da1f62567c6dd1a552ae63c390211006445c426c0370bca446241ec52523a108de3e88803046d1eb6a6d87f50a0e1fda3cfc2fb16250f3e1ac82ab153e202440587fd1572001c00483cf0cf61e7c5b0883d00ce0b0c7f990390f521eac0148549109a10d406b87ad006a0e8241eca9f1d1e2abc3fe8809154e2b6a3cfcab9000e0d6441e8e810f3d20f655c80d1164e2db23cfc2ab06b20cdc976824b16d90f3e54f8ab910162c443cf83cf13a618d4ac2479f95722a7c155835916b10f3e1ac82ab154e2a7c404880b0ffa2ae45578dbf079e1e7c161953516720dbc41e479f954e2a7c40487fd15722c44004879f016a2b3a1e7ca1f14220f3c4ee4b11953e20243fe8aaf1b7e2ae455382ab06b23a3c5b0836f1622287c50883cf932a14ac5ac83cf14052abe55c8009000e2a7c3fe87ed155e41ac6b38c091c652d8655c800705560d64598804912da3fca588cdbf16c220f62f98b11140a20f44c34b119622261445189f296c30aac5acc06705861eac2a34b378a5631da588cfc912ee243c4fe859b18ad2c2e0a3898e95732a7c3fe8809154e2ae4747816515b736fc2f98a1915b6280c50883cf13292b6e4fe88a3131d2b3e4c58a3513f2228c50a4ab996da2a7c1ac8ab9164e1cec03784051f5a1eac337854c95732ae45b68acf15b62db4585874309b61512585ca7b161301bc2a34b0780de29ea56dca9f101622ac55382ab06b21eac3d385650582101400e817f114e1cdc114827704092b3e54f8ab916da1ff4405880905560d648278337025a2b3c1618405202213542c88d8507412b3e15583370f562afe2a2854709b6292a55ccb6d153e1ff44058809154e0aac1ac8029004a092c39e8e3f080a413c19b8aa300361ea43d5879f01b615141d0878520ca00d477887ac954f0d643e682ab06b20c041618069205e059402f8aa3058205fc123880b0ffa2a9c018822914f62db2553c2ab01c2521c1d08b3895470aac1ac91df209d2a7e1ac87cc94c326244c18a6112f92a362db87250f7911a617581b91c210dfe175894d14fe06e46de837f07020a845be8ae908d22b3a543cb51150b3a243004a7983564f0253bcfd10ba23312249ce130db6124c3d748a380f63e9c72941db91461ddc0ed460d8a4a313c85b44938f5218342494a71901e32ba537c07f05a63b1a52ec77f0e6a457252cc52d0c6223d2527c43d1b6128e650185af149128c63328ea9141d289e15089c492b7370c3ea49518f1218d46fe8933a3121aca496c7810efe0bdc8d2491d8f0201bc81440938a4a166c3ca80930a79242653e815f209918464ca861113b9241e3c09052920b014c03689038a7a280a37ac80f0ad655822c5c4290a9500fe17b88da80032c7458785251f561ef429d824101ee1334414802310ba230c499858b00b6000401f90a08b172c3c292853b099a22e420b872d00b600fc01e88f50dea162a47fc001007a162c77188fb89d6127a1b2c4db06c9238e3348ba4917b04cc05d48b3a0e62de2457c5610a8d21b643689929113273c4c38bff137121b64ed8a49250a21b45c348818b8e21b45c44871971231545ff486d92e6225c5c088519a461dba41ecc2d170225cc7e447eb8a4627d23f3c5c716ba1f8e5778e988ee32d8459547078ba23a6237bd389000a17ca372c337066204b47d046e39406344c4f98fd115de1f5a34acf071ed24e5a342cdbd26660b7233fcfa90a7e19964f7841714511846ab189c68c070de44e645f38a4633e22f7c52b1ae517264ed85a51395154e7b48dbc8a2b2e0c3ec40cb855e032c9794483a006382c03683010a9a1ed42418f4a8a13259447e8d890b3e14ac2c485870f7a1f0426180ed236d14165498a8f06650ac6158930089df4e8c01544c58ac24cf2222c441088a29aa0a1c5a10285123e7b2884288ff46e44ff447788ea283c50e859b1401116631988f4889f1e2436b87b088073c7c0368f1907b310ac2a643d58ae215a44f58aa713f90f2e38c84b687830ecc1da828728710cbe33195728607))) (q (ReplayFast.packedGroup 6 0xc45b341ed80a64e146df93b90d360a42065c00d0f0a0a7c15580a5087a1004138935f03f61e446df93b8814b1ab4a828ff4813b094c042804700d22c9c21d805f0792003417b81c106c60274160878504aa1a74a778406813b02140238b69101a094c35c8069164e10ec400918b00be0f2400682ab013a00cc01a8cad1b7e4efa04ec2bb04a60d8c8c5808505ee07045b48801101a01a4593805f079202740f480cb006e0a4c1ef80a503f9032e1b1808504a6462c17b81c116d220044068069164e017c1e4809d03d20aac3c0829f0d7200c40a9877303da1adc065843d1b7e4ef413841e9838a07a456f8036813b017c0068069008e0bdc1b783cd013a21541609033261e1e042b982810d6e07bca7a8b5685030a7c21e840126be36fc140409d808e0bdc0fb809d0ae602ea04ec2f7013a04c482d429188fe2dfc4ff41c18f0618fc3208eb1176d02a6357851b0ee502160428b688127189451b40859002462c129880d06c60bdc04280931b7e0b0c1558c1d0382053c4a68b0316fa1f641c192f08127014c049408581520214406880123160d8c3dc825305ee0a4416495350b26316400a42918da609540ce81e501971ee4065859129de12cc384870305220032065cd85002a18f43c292e1055e546c01b40a99002462c04286d9003a1b4c406836304a60bdc3c0869f293a1a74160947b00a654d40ce80930b2e164c26a8bd129de361427f8da10056250c0544085901a20048c5836304a60bdc0428781293a24b416080532a6a09540ce80930b2e164c26a94ef1b0a13fc6d0802b096602a601b80cb0019024e0498a1b132202a45068aa118fd053ea4d87948127024c09bc1371299024ea9f890d1b7e024c470813796fa54f2049c9fd1416263c0498a188253502452140df8faa290a042c80d1002462c1b1825305ee037c31e8a7b204e021416482c329e20aac157800d03c6053c085812d019e0f7c6df8c1d03be070435986af087a1d2cab2408584a6462c06f863d204e29ec400880d05ee0404031810502520ab415582bb001a021462c85ed1b7e30740e081e3026e0dbcaa087d8850745fc3ca41e38c7a00dc72c8f2c82532a6406fc0df101a20048c5836304a60bdc09481e3045b18d48d241e399221e0c15591fb03c6108c7bf8ff483c71e0c38c957d0b2236fc60e81c12a824e3a0e0c99516aa280a094ccf52a1e1d0a06fc4db09aa037c094878324fa47ea094c02901be00d439b884904521cec26c84d509b6009c4068253231615dc400836305ee1c745db82c12a6a34d461085ef03e2125206fc25323161cec39b84d909aa136c014880d0aee20041b182f70e3a037c24a848b087a11448fd8bb7058254d40ce81e303e204a469a87850b2e08b43518dbf183a0a0c1b781c109dd04a601b8d63066e3a2c6df954f12e64e5206fd18b05ee00748a18859045200dc2f78783053e0aac7fa8e8b087a36fc2f98c1d01be07ec47a92d5025117be1b18bb7058254d40c883370f0a4e143108c1d03f63094512425385ee094c16f84db09aa13646b385ef06c60b0478e819d001a18fc6b88407003a11543558859006e224c447878914df202c58c4893901a055c8aa83e28bdf094c16f84db1ace324426a82f70e3a17bc19d834d14de070c0ce8641058a43dc0c7873f0e0a45bc2a28a9b270a224c36c820308f21ac2537c5ef069a0cec12982df09b6324426a800d0c7e35c4604806d057e0074537871d0e7e2a6c9c2889294df0bdc3c486d71c0a2c62449cc1d0e8f07ec3c8942d129d17be12982df09b6135417b82c30582019c0ce800d0c7e101c2f786ab8d3a1e122f7c2530c7e2b3412982df09b6324417b8f1d09aa18fc6b88407003a216422a80370e7e2a6c21e87850d563a2c2f78a47132a284403d852b05da3e1a2f7ca3f03f61e444a68b0316fa1d1c2f79009141517be3e98d1d0bde15523a3c94d16062cec4a68b7d1606253c5128a6f14151a6e0fd879089df224c4ca42df85ee36cc56c84ee84a70bdc15682af04a600345f882df0d3610a426d874707ce01b415d8bac8d370b7c1298bf119221cfa16fc25317e21e0415782ad0f06003417b8fc10d36324467a82df0e860f9c12a806d160d0b7e3c184d51ae20b7a583c743052a081c0ff801d038a11446b886ad0e321dcc00284b88d370bdc21484db19ea1d0c1f3825500da2eb2129c2ab05ee1ae436b86d304a6136c34d8b0719ea0f9ca06806d21a22da44068dbf277a3072583cb0717cd1a6e36c86d309b610d439f90511abe2f9c34d806d003a51ea129c6d70db20abc1568253005213542a5806d0576007416f86a1091a0032350c6d30e7e0bdc350869903fa0a4c80b42df96d2203444742538da61b5c36c82af05560ab417b8ad905be1cfc67a8743001a0f9c14a806d003a51ec350869b091a307c61084b904a6223a610c033261e0f7c1f0880d02c5307e3c08783000a200425c8da30fe50b7e56c86d70db21ae415782ad0f020bdc5f3806f00da00ac00e829528f606c40e286a1001a250c24684af006e0b7c1ca9233204236b41ef42df85560a7c447815707be0dbc60e8791129a2c0c53f8c1f132a01ec16f4c1f9f9235cc8a589b6983b291c4c88a0d138617442958e069827253c4a68b1d16061ef48d84bf197ce0aec156878100de29ec03680670c7a0bdc0068bad17e2) (q (ReplayFast.packedGroup 6 0x81c3e3862c8d5342141b58b271fdd1a9e68985588d4b0abc03182c68d47018c00645e58e7a0b52270c5e509c11a86180856f21c91a7e3fe869d9bc61fd4a7d86998a0e066a349c80b164518b605682c88bdf1dfc3c094a68bdb203c58c457785560abc349918487530c041d444818dba3554476867509020072298c1050a2b0f8c1f48273052d13be2df956281c71b6c07144e18bce00da02ec00b0c82380a01dc099013600ec02e44b58d9e3e6457b44af931e01ec57744958b4a282a246c5d10b4a451a245c2ab066d11fe150893e88771c5438d84d509690f9e2b4830100da02e21e6c30716250eae2cd8a1082d31b5c36e87a705fe40ac51292570ac2072c2f9856f0f421e9c35c83cf07560f347f790d10f9a1c7467a8f1914c205a426c8f3f0b7a27f420b8c330ca50f364fe92570be6437c1b18a0b24ae17cc521934d13ae20f44e094bd13150eae2f983ab13c10f265218557269a2bc21d5c981079e26cc1508bf311ea174444a89f117fe43444e443a393d633645124385866e0cc409683a086b738ac2fe80c709c2235219ac88d1f8d0aee2e08c688537158490685471cca4e1a149ca3513ba26bc67289c68523425c83a4163a92e058a140c5251f5214ec853805900ae3ed213cc225291109c63ac83850fad08b62cf8edb1a2907fe316853083fb19cc33881ad165907eeabf803683ef265481e899283db09540d741e78da608b20f1c63d0ebe2dec77c41c58c7a1e2436b81c52512078c0f68d9103cd07b631e84d522ea302a0f3c12b038a4a240f182f70dae1e243da8b19101e201431e801504a6079c26d81ed055e00340f9cd710ae907b6399802908ee4a2438e8ff300a607b44f98a01136a280c4fa87bd0b8255420f6c4771416149429e88e111ca2c0c4b28bcb0f7a27147168a1c83cf04ac0e2928903c61e2436b8b19101e201400a825305ee301c0f382c11dee09543a441e780a611dc3c481e70e3a0abc6d280710e9600943a48c91081227f42a088e111ca2c0c4b294091795078e3c486d7163220140f3863d04a61fb4ac28785001a54540f141c5825618f400a82530e3a0d8456c834d09aa07143c486d716320d3419d880f100a07b20f7c5c113e907b623b85f31b7e07b44c98a49143a4db464041ed8be61efc4b28b810aaa10f4356874b18d637ca095c63d002a094c38e8047010a3c9404e833b15b20d3426a812b0f121b5c58c8a7d100a07b42f98dbf03de1d2c356843d1486145435a936c83df11dc5208dbf0f7e31ac4b288e512c107b631e81c5a6be2b32095c09d002a0214792871d025505663bb88e882570cec0238747147d04967d485a51829027617b809d00be049400682ad23cd0496095809d00a6094c0238015010a3c9421d863d0802049415d81c515321e2438d81591d164e141118cac83d304cc82d41598be629040ac89fc838b18f43528784824b04ac22a8401013a00540428f25008e094c17b871d03ca04943a5875f0ec61a643548037040607fc0a980ad052a2c343a484d91d1607142de86171b7d07165208a430faa25cc4b88b43163a1ef434d8ba2824b0bdc0f2812b013a18f40e286af0582100422a800b0c7a005417b82ab0e3624446d281250d420a4c1ad41c58256100400581c521e20aac6d24159947e07ec3c888e9129e2c3c7d481ee8257027402f8253008e00540428f25087618f417b812b0ec205640f286b703860034257848d058104ae04e805f00a6094c0238015010a3c9421d863d05ee1c74095815903ca1ab435b86b90dae07140e1800d03d200dc4a1836f072a27f42f981ed147e1e444748c130b4a07be66f8a0683db2914500866511d107963c082c082b309540ce8749001a1354203412b813a017c1298047002a0214792843b0c7a0bdc381812b0f02101c8d682c0825718f417b812b05821234990412b8c7a1a9a065c38f0661027631e82f70592527404e815301960704072c7612785032e04e815302be0bdc00a808507ce1354792919b29e2094c023871d019600d43b08503202e4c1c7f98a3f08ee29040fd8a66819753c417b949d006e056414981e707c220440cd9232813b0bdc00a808507ce13541648f25233652741298047087618f438e80e5052607cc0ef81f10d5e1acc28d80b30e961d7c382843d006e01cc781813102560cd40658ee7148611dc6df809d0faa2e349b640cb9482032c52194ff147e07ec1d540e585ee0a6c07241c18d5a079435b41598c7a049454e803681cb0bdc1ef94f1008e03941614125a2fa09e41c7803681cb00341b7863d05564d7c246917d0e361d2c34c875f013a29f407280cb141e174452440cb9486032c3eb40e59482290c3ea80cba7fe25cc5d18b430d35027652184771b7e1f549ff89fd12e623945184085804e00941b0806924821d2200ac2f706c602140e080150e6e29ec39c8159178e01a491b82c929e20aac157800d013a200408580cb07be470409683a301ca12cc54e40cb852607cc0f881e3025602ca04ec3e907c60a4c0f981f11e9a078a00ac2f7010a0704023918b06c6094c5b48801101a0054164924105865274a788cf508760abc06581f70ae60494a36401596d2203440082f7010a0704023918b06c6094c034805f07920274593843b001a1ee4065878105820954a778407087a07b469a81ef002a16420f7caa301c2) (ReplayFast.packedGroup 6 0x25945c08fc700e60f9a365c7c106760c0481743e782fa0f9c4a4801e8d6f10f42048461232e27aa25eca0b148228642cf85bf0a56022c4fe852111de242c7e39539086e403c30085fd00e601fc21e81390a1612f461a8409078a345c8cb44bd91c2239445a89650b0e16247d584bd018e0d14731452193fa282c5208a190b3e2c3c00084f688f3001450587fd1482200c50c859f0b7e20144eb89c108f215c42b489fd165625944b488e51702243c1e28c3488f31ff4520880513ae270419f80051416200c50c8a410b3e16fc4a483cb0602007c87287c112ca25a47a588e51702243c1e28c3513f90f5e09a8ad283e7166c20b86cb17a9077e2a28547247a10ac52540a9942a394450f4067815201c4052873f00ce1ae4370800f000a2e9450c81bfa4ae290c9a689eb116628ba033c2ff014a02a403881df037e4a2403387b70ad215940f94067837e4a2400280a500e2077c054881500ce2c346b486e903e7007439f8bf7034e07cc6b3854b2876003401584a717763674290937d276a16520f9c98f1432150c75982c30b220aac2de89c100f612941c18e0d21f5019e94487810f3a527416f8067165200320efc1bf00e215844578ba50f6a1e04a06923d00924e8c9449463084a00320dfc0a50e7e01c40df8ba5001e22bca06923d01b6012473682ff057e236c822934f085610942ef801d001a2e9c01b41bf837e029400280a914320cec96987bf1f7a257a0dfc0a5148102a603880a5000a1e2436b817d079615942b0801d18560bfc8a192d30e7e205442c80a9040e06fc19d834d148629043df895f16064a049c741bf837e0abc65d41bf8312069c002800d0e1e06fc2a583fb0b22470c0e041bf80de150c01591d70a422eea054c00507ae062405481df0582318c16491fb0e1e2e6a0c4c78319763bc20bec56906123e6a038c0710612072c0be856f1f3501c60e586d70f1200141e582ff0d6e3bc43b980712afa3fd42ba847908a2450c00640718d6e01c40f9859880e3072c36b8789000a0624387802700e206fa0f9c6b703961b5c3c49535037e1c3c0e586b72a6a06fc3b98ef1079644740f941bfa3f606fc006477385fe072c1e587890dae30ac304856b003a450c00685910e1f001425381888d6f0bfc0e583cb0f121b5c61580050fda029415786b70c12203ca9b46b7800a290c05292d3000a1fb4a9f840192ca25cc9c7870f250905f600287ed148600143b940a5814a072c3c4817d08022024225c56f1725100600280a50fda27040528401000a1adc521440182fa02940e58401089e0c243164401800a05f422580a503961e243f684a50ee61b3c31a830117921794872883d016a100422a8b108ee7270435bca250c2328dc94092b90c4a375a252c0051485112e0528949039505f605281cb02fa54b4ac28005014a1fb4310820f841e275a1e5c7892075083e52189c1131e4ae4a5e417d814a072c778817d0f1200143f693c9014a072c0be820f1de202940e586cf0f12165c7458591020655f43e688090335083e0be820f19ea31043e74367804e33d4385420f82fa02940e58789000a1fb49af91a902fa001405287ed26be4d820dfc2ff14b505f600280a503961e240be8189094e112a0bec20f0f921ea405281cb0d9e1b5c36a87cf000a121488087890fda1c2c1b584a7094a01c400691fb037e0b140be84570d6e1d2c52195411941083e05281cb0f12001426a81890d9e1d0c67a82570f9a1ea4a87418983124d4c77783ca831314043b9950d00623bc472c40a5841e152c0c487cf014a01bc59340a5841e15142b28569003a2abc67987a703121f3c2a5938509aa1d0c12a87ab04a2081c5de879d000a359c8208d7d014a490a0c4c20f0a8a15a42b2801d155e152c9c28cf30f3a1eac3d380050f8e0afc33c8d670e160ae42538785001a062493f82032591083e5578cf3281a151c3d5820f08623c64a0687cf0cde0b22107caaf19e650342a3879d0aca48f47598e8b0b220d9c557940d0a8e1594759859119e62024745819b0a06141c405800509be16f491e85690f3a1e9c05f8b552afa35fc1908eef0f9e00e419d820f147a285c4df88711319083e002869516ae271c3088995041e0b9403d8bed11412d5ea998971113e33dc4e04b55955e3a3c67940a5801a18fc002854b014a10045cd4b2da2ca4fca227c309089d09766f18b5b04ba4b320e6c27d039923564078a18833f1b740cf416182c2049c30c41618c3223540b047658eca4f3a583c59b07450eae1d58a02833f18ec0cf4af19fc60ad409a8aa38f5a066a550c5611df61eca4f0c37108fd07be0f789f2933f1dec3bb852b13c2267c4c2892714112a66a7f8a0289cf14ac273460d8b361832533c59b0fd129864d3929f133528c63fa81350fe5286e1ca83e489fb13f450149f185fe0b0a4c8c5d1141125864da92b717e524fe2e8956292671e1c40290d291ab009c8a44893885219da317c15f0ada187a0bac62f11ea05d434548498ba23a5241ec9330d5915de15685768e8f0bf4a1f46b58e963232359c07b05d230b46248e088d5718d417f81ab01d2081c12881ab1e851796005863b26a9038e36d8e0b0efe1e042f280e306d60ea2316c635035603a459387c7287d0a6636e8c2a84ff10f41809043101638343c4863521ca37f435985e504fe0a644a880e90356)))) (q (q (ReplayFast.packedGroup 6 0x282c4fe8a41009a27ac517808b1486169422385d10e0e2dfc00088ee87ab468c2e8955d1f910f16183815f2abe22f448443a3800a282a184ceb306110aee2cf82ba8613357c8058712809b013450580890309073e2d987bc80bf0d3442a9247240e0fa2026c05f060e15c46618a4307461744295877f0afa0e940448a2f0116013436d80e31d2229f452089fd08ea073c50c8ba107ce020448589711cb613dc3008adb1b89013602f83070ae2330c52185d1011228bc0268a250c460c221d1c05f060e15c46618a43009a022451789311e8e289450c86230b820c261e289c105560d3483b857d0612229c8b083a2878b0a841c1905e87470d3424580cb01c10c2677982c5138201b46eb852513f9073e50c89fd1ca602f629088ee80bf017c3708019061202246aa83c51416017c00c80bd13ae02245178a250c460e8c801877f0f021e1c52191a320be1744150914727c6270438e8d8b067640fc94481cf15890f1602f8d21017a1ee40448005039639b440a43a380be348405e87b901120e8c40a83c5141639b40e543c5817a15c42d2905913f90e8e0028803243d03662cf8a1880bf26a40448a2f07aa289435f80bd13ae017c1ba837706de0e8c0028a0b01b21e1c0dc830d06020aac1e289fd0a4a100c7d5833b1f760b02201c62306de001450587d112ca257c6288853116a43145af874b09e21fec415884f0b7a24ec2c6875c87ab0e8c3c38e0a80bf02f41d1800514161e1c06c89a913ae15c40448a2f0602382c155876d0f6a289450c86b90b3e0f54822904705860ea402f43d58556001401384bb07aa0cec16182c100bf017c45391da87ab188c0dc82e30f8225944b5891718a220d473d8c0f16be0ed41d984f1028a3aba1e2c57109050e8e04489d701b202f452183a30db6382ca8e8e910efe10b44fe81cb0ce2282c38e848c8747468c52189a9011228bc0dc89d705c6289435f89210eb206141d18a0a876f00c41c243a38c463f2482f897305460a9444b8c5105ba3df45af40d981b2290c1d1876d14310e8e04494b1112a2c7406c8a43000a282c05e827f93ae2704127c33f15f9036605e89d713820cfc044808b2962036462a8e96830b48d40e540d99382275c1b989a9145e52c415082e303722fbc44a88970eae1d6444f88b1062a03641da40bd9482275c2b88089145e038c55380bd144a27043fe88090c46290c9408e9512e625c444b81850806093a0c2c089145e1e04801937e817b022451780e3144a188c55389c10ae23484a58889520b2093a05cc52b141502260be80b914320614521808911c22df44fe8e5325724a04587890b160623941d1808b129227ac7ce80bd148220549c58cbf16ba2b6c1d28601023a3a2205ec18501724a0404488e116060e8c521880b154e363a05cc08911ca25944738aab11c22c0c1d18185148619ec04585f7101e15bc40489d714821ba44fe92b9166a0c0435083cb129228944d48bbd01721fb41558a0b218617442d28fc906fa44da05cc8e512ca275c51290cf215223ac41a88e1160627041ce8373067e3a542db85db107e20844258875050e052c1db408992920c0413f856f0d423e6c00f8f4b12920c0413f856f1f36007c3508a2513d627f495c84170a7e014c05e80b902aa022400382af129509fe1d18185143205f44fe844b0f4e0f54512827f148220541e28fc284ff05f44fe894907460614521880b154e275c4e0837304fe1f9a1eac3a3089628640be92b913fa0614940894913d6290c045841707aa30d429f8a0b0b624e2c3f6880b1382275c74a8973170239c402d88571e8a375a225c17d257227f44a489eb06020e8c8728f9b144a007c20b8c350a7e4e2c029880b1e7a00941b58d7a82fb0c044a4856902fa439400f8f4a878b0e8c405880f271627f40c29281143229043c487dd0d9e18d45d088ef12160f121d1c30107461c3c51289d7030a290c3c484bd0d9627f44f58417089629043d9856f14321834505902b0149112e1d1870f144a1e2425e89fd0d9627ac20b89d7030a290c225856f14322a5c5c4444b8f122e4a1d1c18514861e2404583a5060e379423c89fd257228941d186cb13d6105ca088a4113fa28649c58fc307cf171c4708b0f11ca2c0c59a890b197e33bc56d8a8487470c1c3c48b130ade28648f58de5257227f423c8aeb144a27ac20b89c1054237740f9ca37014a18945338a0a830b1e240028a0b0a560f9c1d18a411c7a27ac0f9830721c62f0c7ba84b5162627f44e08a19144a105c2df859b07aa23845be88b50b0e125c2aa82a1087a1fa40c2809283e70f9c1d18a411b960f9c2278e3d003e1c3c51289eb13520014505844b146e18943b68f4b143207cc4fe444b8f1218f43af8fe32a860ad45788a31072e07ec0cd84ff15a106163c4863d0ebe445c77c871b0d5a06147c943a387ce1e242258a190746275c87183e7060e11e451280051416167c2df87b90a561e24045852111de242c7e39539086e18042fe807f0a16113c3d987b127d626a435b83d50d7227ac47388e51d4e16745558cbf1fd6052432b8f4510e50e8e1f383a30e1f1e243678b9087470c041f380050f1212f44fe83a30d9715c436a87b6897b15a43d943a3941628642cf87b90a6a0e8c3b884bc88f31e2485143e7800a20143fe880313ae11e41868a0b148228642cf84bd0d96) (q (ReplayFast.packedGroup 6 0x41e028830105f6034e34a80ab948601962578a0a80a33c94a19805100ca02ac130943b00de041c33785470f021e9416240ab80ca50cc00287350c6e1e243678c9301a602ac17d8b1921ca410c00684b3162102aea1980650f12041c31b8c930d9e00143988051102a1c3c3d7857512f202aa095ca39143d0196032808308960014398805128661c7431b878d147e041c09581a5208619d417084090f2a253c4a68b0f163a2c0c93b87bd1dd65512095c63719260144a198005001a12cc8458d811b0e36146d241078c6e0cbc64980aa80cb112c51f800514860144a198f250e3a18dc03289b9020e354c637833b136a0cbc48e9320820f50d417682e712fa04ac4d840658e623c94032871d0e6201443ca894f163a1ef44a68a7f1aa60cec792863705420e0c6fd82d70b7a06c4845938b28762474334842f1c05034e258876116f6146a031d02707a9014639894331e4a11d40288063065e3b0c38e8a41147e28bc4e08d970f22253c58e90930f7e275c19d815d123a041c055d13f0019018e23a87311e4a018c51f806585d626a417382ed13ae02144c7406388ea0014028873128663c94073871d1482290c4fe8a3f145e27045ec87bf0f7a0d042db883f0f2a25345818271082637dc676884a80a318dc028806309621c243818065006e071c00580ab0f0206940c7406580c61cd48b9406380a218dc03193e106b9018e1108a9c80a31cd4a198f250c6e018c761940327c20cbc00680d300ca165c2c9854b22e619a4a148da10f020142197c4b308521972031c4750e6a50cc792863700c6003484584b3255616f42cb832f0ec6040c07f844f128619a4358444fa8661cd431b84b3153a45f40028f25087a0fec648844f148e270c4ff87e31b11113e13784b528d61e0463d844e896b19ac97a844f891a27f2031c7351e4a034c2c98475000a16f439894330e661c7431b84b50cd612f40318a45148e270c9eb913b13b1018e06982af00c61a94028833b089d12f617082af1de912d606985930bc600142de8c930f02018c028808702b648dc23e810b0d2a0cec25a93a9089d12d6522903d148d113e2f185bd1aa6113a246c523171e1e5223ac7350c6e11d4003829b2b0a072a23ac7350c6e11d4006908b09664aac14d81cb0f121b3ca358a9c88eb3c9423a81cb090701bc4574475855a18dc566444f80e6021c76f92051401112e3988a408827148c59a440f8a4632543ca440382be15b430b43d5806e1d845da43c98eee1ef429b865284e717dc2df83a3250106d63649158829318f448881e281d7485c916404d809a159c95c89fd08be0e9404580eb129e25344ab8b0f16fa243c21b81b5000a282c2df859b225e3f7c61486011ec6138c28880f1029221e446f41b5809a03ac4a68b03129e24540da85f714864a046c4827313810d6e744945c860f3a6461a86010bfa3a740a484e310e62314226427386a600f451f804705f20aac77989a9176e064403488ad16da28dc38e8b2719122892075c04d007a03ac51f41b5809a159c01e8a3f0bee022c0da80050a42253c07541b58bee01342b38a4113fa00f451f83a514864a0404680eb81d61e520bac273240d03ae01e8a3f017b0bac02389a8811b25340468b0315b5013601e8a3f0bee0e944f58573009a26a436682eb0f32253c4a6895716862c745818b7d121e03ac5208175000a02f20bac5f70116282c3f285bf0b3a167c68a8081197e1f0430081178482373a05eca43250202f2075c9a9007a28fc17586cd0f3225345818a8121a2103a026c03d0bee01342b9408981e603ec300404d8bee02249408a43009a00f4075894d160602f66c48a811381022602689eb007a17dc1d2808b000a282c29585bf011229042cf80eb129e25344ab8b43017a2c7445c8b7d121e34543e085890fca18041208de110d23aea075ca3f0f2208ac062c63504a603a205ec59f0b7e14ac4a7894d12ae2d0c58e8b7d121e32fc3e084370b3a18041a08dce8113200400a87c8809b27ac706803d147e28bc36085f70f2225345be8fe11416001452192810d822f74753855b0eee32dc3c88955124651da01ec08b011228bc02689eb0dd227f40e58a0b0a4a02f42b78a19088e3f7c2cd85bf11de2e046178b0f121a289461a835b060e14842fe880b08c600f45678e0f195100f64d48a2f1b2a0e944fe89eb0396282c2cd84471fbe23bc5878c350826102c5c0890d11e6248c45c85bf16fe1494771858702ea03ac01e881b104621cc46983d5036a127c08c8117018a1bbc4f689c107921d2c49943d5805a14340a485fe86b71ba44fe804d13d602f42b78a190112072c505859b145e111c7ef88ef161e30d4209840b0b7e30bc5128b8112e6243445c8b7f0116275c1ad8a430f0e0f54aa68d95135227f450c8a0b0b36111c7ef88ef161e30d4209840b0b7e2e0448688f312462dfc2fe8e2b0a1a06d645c85251dc6161c0ba803d104606d4469884f0d1a1d4424f43d58ffa14821adc5bf0b3614947718587201e342c720803d06b502f62018a43017a022437481cb141627f402689eb145e112c40583d4889754ec04486e90396282c2018a43017a27f4292804d13d628bc35c90af0ba232a45c089731bba4a9a201c0bd0f0e1ff45c940bd88061db4374804d13d6022451781cb1416022c50c80bd1fc1100e04486e90396) (ReplayFast.packedGroup 6 0x15bc323836f03b6270412e95430f0e048c093832f077e121438e87d10dee15ac1cd8bbd054201ec225862513d2269c20b82e91f622aa2225d0611d960ba420b899a877f1f4437b89fb130626744fb862505423c2a197c25d0ad6200c3c381272a86158400289fd10b2290214cd1fb077e186a093c25d03b6191c2b588030f0e11e4367863505f6536c56983d7024e0cbc5e6851c84bb076c323836f0ac215ac2b788030f0e0974225889511de0a643e886f7105a266c4bd8c85134920b64e082a1201a0ba41cd444b945e09740ed89c10c8e0dbc3e885610dee15ac2b788030f0e21c415088f50c5620b44c688f700f6227416c844b05d22c8c4d348718fa2158437b856b0ade4bbc323825d0ac21f4437b81db0ade2ae44e0836f0ad6200c3c388f7113a0e6c225cbff0532112a12ec1db13821f442b086f70ad615bc12e89e51442262422382a117d623bc47b9547113a2ffc55c89d084bb076c4e087d10ac21bdc2b5856f145e4bbc3118c4283b709743e885610dee15ac2b781db10d3249444692ee83b7191c1cb88030f0e13843f9874b072209742b5856f13ae28bc4c789eb03b633ec3e1c9a905322892323c5610ad6200c3c38005089e1f0c12e87f51bc61d2ca7d85bd09c209ec4fe82ab06720cc40818009000e1e143108647053254844f5906f145d20b64f48c8513191f0e4e088030f8620b45174859941616944f58a37144a21640918bbc90b3105c38f8c35123236323e1c56b13d60014505856113fa113c51b88030cf618ac3e18a250d7a216452092d30b4a2f5a42cc5731bc61d2c83847c3889e28dc2b589eb0ade263c0028a0b0ac227f43e886f710b21f0c55e8a4090b327ac2238cca8f8716945878b1d12820a9c140c28106821c9c3e1484d83722782416cd1109c2378a12ec80304ba3b5427040798a56174c03c8556861f0df4697426b8b6a444a088c68b04d61a1a044c37d2b0d003e0078ba4808716fc2cf894f129a255c58e8b7d121e1f0412088b90a56155c044860111ea16240888043107e0c3c90e48018a56298a3f6d25326391f9e06d8a748fc71e5458290088f8f31545cc40018b4a000222cc2a308b11eae2d28001129d1ea62ed90aa85d70a8417581b488db15142368f7e82af055c50d47a796de1d5c7d1414d822a05322ebc5d706fa1f623b9c8091fc91dc62b08b1a8ecf19cc0d681a505351d8e4078fe48ea32a943bc8c0e8e1f18e497547098b7e31d47f047078a8e4b045d24365901215842a287cd06ca1f22381c8e10a790f362b883cc8d073a94a1742db8ef21a0c16d46cb960634c2364c4f304c6212a016c5250b12161c47f80c7005a127a02cc5b900b22f6a207c795129e2c742db9453081d1afe8548a8d107e3f2c1d787d68d6f3e2ca9388408d4b0df4676465d86f61f5a2e6c5cd022a180209ec5cd0279000658780011f51195e79281fc8c5f201c317460d84a63c022ffc5630a8e399403045ef9f9a066a2cec00514160e6c17f8fcd14321636139852b17e515ce3fe8d4087830bbc1e045098b8e142229bc7d127c513de29a84f68a37171c87d450f800a31b21e8c88107a105263af8148833f002c0cf450d8d862ada285c0d7298903863af8c4c81a345ec052400d81a2003206bc0d700190186030800c80930124006403980720032004c00901c1001e00380e089fb250451b44bd8f26125636189a8892725cc241cb8102090e6e01e898e855f014c7d441efa86229220a8c4ff2009041697b855717ba556200dc7351e4a1ccc31b81050fa21e1c24182ab055a0abc40181ef15721db4227801b06de0a6c37b84bd02a20e6c3b38b610fe616f43058493092a112a25ec78710061eb43e886f709fa08dc36d84bc89fb1f4437b878710061eb42b584bd8a3a112c5f084959382558c4c742af89060ab4157800d1e4a1254037858a892b00f439884830556125408244b59af225fc1748998895f290450c89c1131e275c7b6882d141512563c38b45100a506c72e8b18890704143c38b7689031e1c401844f07320e5c426444f90061e1c6f187f50ece1382225c9d312fe26648a889c8820f324c6c0800c820b041c08287332a3a0144110432f8c2e1eac30d4221a34602aa083c637020a0aaca5387332a3a411439880510e6a3c9438e850f05f63594a4b82c302ea292c407833306de11dc15594a71b7e041c51a8bcb135e26540dc82e921d1041e1108a40820b3c94399810500de041c17d8ad9059219bc2a54107820a3c9439884830dd22d12082c1070e62014438e8637020a0cbc36e844a86bb16944fe432f865e205414c844f0f610cbe0f7844f0f6a384c1ae8a4083df0bfc0d584810ade23b2082c73114821ccc56c82fb020e1cc402887351e4a1c7431b832f0dba19ac1648053020a1454407847703dd0cbe17d87b1101e0cbc52141ef8f7a259447281ef09fa240a0f7c4770f7a257c581896511ca4e3c0f78fa914150d762b789df092a0d72227c2fb089729041ae849513f90f5692289f886bb1ef40e3d56d12c9041e3c080510e6a3c9439987310e3a18dc0838ef5208219bca1d8781292e17bc2f981c715b248dc0ba880f1b7e11dc1ae87bd065e25945c08df286bb29244e289ad0d66264a197c4771b7e17cc110938f21322a620bac3e902ea0f8a110d54508ee2e320e3c69502bb290c032c03d00c9))) (q (q (ReplayFast.packedGroup 6 0x29bc1e78aa282c700ec9a687890736030452080a5141601ec2e8852b0aae23dc44e816313fa131450c888113ae3f041708e090865058e0608a41014a282c2e8852b073601ec2ab88f7113a4d343c4803b02c6286440487b105c238241e789c082c70304520839b269a1e2401d88a314de275a060c0c10fa228dc01e934d0f121d2c2278635193206c40b189d7234607240b280aa83930e6c17287d1234627041dd82a10aa60cfc44b86f282c71d2c9a687890076113c31a8c99036203041cd803d0bda0bec50c87b5208607cc8fd91a5135207241748031294209f40b183df06760d3474f89c112ca0a841c1889705ad113e1cd807b018227f451287b925a64d343c4803b07ba05945058fd11a5241d21eeca370c4a00f43e889c1041e17b430842b7963a3eaa0f9d34d0e9637f401e84510ae903069a68789007603044eb877105f607cc5c0839b0fa24a049a6878900761d2c03d8db10fca10f43568d7f1bfa1e0c320806725d6252a0f9c03b269a1e2406089d705f61f443b8928112e64e3c1a682ab03b7062456640c18fa21ee41d2934d0f1200ec06087af102a1ed445782b7027702e456640c1873615840f940b98c7e1904975403b873603049a6803b0f12029450580b902760f744eb86d71352076c50c85c10d6610ce5e189c087bb02e409d803b014a0304505934d0dae1e241cd89a907ba076e0ed89c1081b174435943dd81820e6c0f9c8811431076e2b088090f663c543e681db154102e601d80a5017104ee09d803b079e024209dca37018227f49a686cf144a1b5436b803b014a1ae4312839b141626a44f588f515ae004420b88c90e461c840f987e908d6169c76240c180761d2c52185730f0e1ff45188ccf024e066c01a87fd18721f3204bc6db144900ee01d84a5146e0e6c24089eb090a1b5c4d48011007629043678a250e7e1ae406089c102ca003c50c908f11020ba403d89d70276246c43280970327014c15592e4827741fc0c88d64818328dc1cd848113d6121436b89a9002200ec00287530d9e2894520862525a61cfc35c830d0182003c50c92812276275c17d813b20fe10540c9819507ba189475f8eb9218620fc3ec829f1802375209dc91312362aac581890f12ce2d7470e8eb8818318944fe92b9082e20746c68ecb12362aac1538b15119a259c8538c030f7e20ec2f0403b946e290424286cf25aa00ec060839b0e96282c0938a19126616344e040c18076121436792d30dae1e2424086b9144a189452187550ea60e6c4f589a91416030409d8aab12ce1ef42d280fc8277363420b80fd9e8e15844fe40c1944a4b4c50c859f1a2a1704219844f12d2245c0ca890f082a04f40a1884080ab15847a3403b9482275c24286cf0a4e049c51286b909021b5c51b862525a60e6c4f589a91416290c17780110eaa1d4c01d896512be25a448b8b0320fe363420a85d7058a064c0ca840d109e20fc41183470b560504060805501f900ee0938a4307361ef486790750b5616a44148821107e217453482c5027625cc431803a8a4f121436792d30a4d162e4e6859f13b5149e1cd8a411416275c50c81471a2a167c4b4890f04e61802242c39b090227ac9a68a43024e286452080051416167c517848513ae051c3844485945e12044f5934d148600145058a370c561ae43a5893313820a8424289a90dba4b4c5128ad70b3a27f2242c74b269a290c49989c1054228bc51b862b13d6249c1cd44818daa1b6c9a68a4125a6290c0028127141628642cf839b0f7a25945c08c7e889f4b4c51b8a4120ce41fa225c6cf1bf110ce486896512e61f043de8241027a17045c543bf8f724e2a162c5d710960ebc2ea41bf977a06fa13dc27b05890cbe2df85c70a4d0a762e785d3109d0a662e8953284f7162c8fd420184020976593806f06d6152c3378429266d0806100929b165e08de31d870e84034a6c2a541a98f06224c8fd416183520802093c03d024e0cbc13d8127046e1b6c4018af704ba1204227801b0c6e536c96184e102c10976401812704f62bdc51789d704f6049c11b86dd135209ec09382370db627ac14c827b024e08dc36e86db0d72200c57b8787000a0a744e0825d133e1d2c4348b78853b111ca6a82999006049c13d8af728b228ba13dc12710061e1c14c827b1e8e1db414e876b0ed213840b087f6853b200c3c381270f660bfc11b86e704f709ec4018787077d09ee401812708660a6414e84e104f61fc42f3876d05560cc48228fb70a32187a219c127065f1e1c7a3429d8532049c4018787053a4eac3d98ded0fee4cb428b908c853b049c4018433053a200c3c38127065d10ce4018de2853310cc4018787024e1ecc17f82370eda3d1c12e89c1144a00143739543053216f422589cd12fe139c4ea444b9006049c3c3825d08663d1c3b68005053216f44e080b92ac60e6a219c8030f0e09741dfc1271e8e0cbe11b87b305fe1b5451282e1065d0e5e2959060865f00144e08f6d065e26644e689d3037214ac311847e865f282c4d48a2f0a56188c42642998ff2536c0b0425d8fea1fcc1cb84e083b72a4c2a680a70bd5049e4018787000a1f442b0856f0ad61bdc323836f03b6270412e95430246049c219832f13ca26244d18011054201ec17482d920c2226c3108865111a02645f58c2d027210f42de883d05322b32197c8030ac2) (ReplayFast.packedGroup 6 0x8bc3ca80c3044a253c14b838d04de413c29042259b7e0be404583a50be61e544a7894d161e2c74581822506c6030c1558ef3176e01a418387cf164e1f644539464860f287c1d5890481871e544ab890f129a2df44a788b9161e17cc6df82af135e287c50883ab1406271c061843706fe0c1a157cdfb138108963c78811148637ec3ec836f07c20cec1a68224845f159c036860307b248da0bbc0bd008e057c2b681770a2e0abc01484bb0a32100c2de846b052e39b417c83a50f2a25341178b03061a0d3452083df0c3a0dbc3ec8ba88c3b1e544a78b1d161e1f043de872313f9145e406861c855f15b456c870f02ee057c05e82f90f2a08bca408a430f2a25344a78b0f0be627f45058b0319de2df42e88fd10d6a01cc51482af016d08be4a68b03129e2c3c521822f00e602dc029851715323f244f945179606145c4db8fa91389145e7688d88845f2df453f8e091fa226da0bbc15f0eda15b411780bd1a1a05dc01b85170c2d05de56c810d02ee0aac0db41778f2a25344a789c114fe2c0c44f857d05f20a845218e091eaa0e0c708817714e508be3b680bd02be15b46868a4305f22b643b5825b0f2a253453f8b03129e227c2be89c105423824708838314e63e340bbc073167602dc422802f0a9e01a4437888b106e00ac0bb822f0df20c6e189831b01da39ca3b6c2f90bbe178c01b815f0b7a02f45218795129a2c0c6c4876d069a27023b6c9c10ed70e343b1cd0704de0f7a391cf5f236d1c3e30192988c3b0d8c02382f902be1c3a243c4870c3910ce8fd856708651c863d587908e1f1f2c1f4c3e904a21452301d1fb086701b430141e386024394367878917221a8431a847d0d56324421981ab0c5a0aac05692f909b6466c323881503c61d12384c59f1a2a1f042c385890482130c07690128903072c2b0880909011b5e15190368d6b2df471c807f1606104c3ec8adb05a63b32348d3d5263908964da89c51f5626da066c39906620ccc0668d0901ae190c1128a7b0e261f2c3ef8784844b089410e80d7019a12a4015413d827a059465046478cea0fec56a427d8b3e09f230fcd6913d5005e75580168c27152c21884291e324cda308c6df03560b043c1914e8c0f10842a246059c9e1cc43388ea509a61c2a301c4210a910b5631b82d489cb139430045eb85ee21522f3c5e70b5616a442345e78f821ef41a38729108d17862af8b468bab2d1c01545cf9226257c32a87bf03220cec9434577952a33ca222c44516bd02ce05980b70ada007a2a9c637285d149e50584f79f5627f225fc807222e12fa274c8070f161d7c1c944bf900e0e4c810932488db181c23643938fea1fcc1c984e0889b16944fb43d7aafa0f5a200cc8f0ce10fc61f88e4487ef16ac88943dd87e6161c74c84bf07ee13a420e8e1708990ade19f9112854f102488241b781b62ab20c9ce8b03361642041c6d10105058e3148109854e20da06fc109177212cc98e409b81e603dc04d405f80be034c52180df0f121b544a48a2513ae290411091a302ca270410783dd1aae0a843108895112e39fc4b986b482870de47e4413d8faa0adc3eb40df80be072c2e7405f81a6290c06f880f0ec6072c2f9805f13823b44521803d01c5037e17d80d31486037c35c86d5039654b44fe8a1908ee370452089a9144a0e6c5058a2f14ca14943119447187e242c48f8971027a050c0db90f91081037e069952d01be058c3c481cb13fa17cc0c9839a82c7034ca9682fb01be1ed42b88163039627f44c785f3032736fc50c8a43185a23bc5c08b0f12e613dc9c78df10325058e06f858d0c7a2b3206fca4302c6034ca96840102ca270406f92850a4e453206fca4302c6037c4b88a410a4f2c7496994068803290c06992d302c636fc23b8c691481034e52186db0156149c01e80d3080211bc6df954126b911be2b58a70880302ac17d80d30be61b6c82185271486058c3b18dbf12a21f5421e8b8281a71b6c05582fb2086034c293803d1486072c0b286350ec643944e08951087a11bc7008a41080218144ce898329fe1a42200c9a1130e0a841c1840105d237fa293c0ab0c6e1b6c17d90430aa6006c3398671035a10b4211857715b2149c01545538db60bec821858d21ca2544228846f0aa61982055c03d148602ac0b185cf02ca270453985d392e6225c6ab45cf807a088215bc5d10c0502ae36d85cf0d2a00f415b858d0c6e4cd405545cf856e18dc6c842b78c6e006c36d86730ce206b40d285cf085a00ac21192a3056e41140068b38856f034c15b45cf8396401490942b79382072c52089d7067e52c44fe8a0b056e22522d3cc35081217f48a98e988b3b17cc6df80e393521acc4c740d38db60f3c069954b0149034ea9683cf01c6034a2c6cd4923f515ce21493148aa71ccc7928ad90a4f1a8c9a5406180c2151a14dca5d0535017e2b58b4f0f020bec6b29247069a017c453934b0916032c0af95350c264042262c2ab020e08945458278890b36ac3ba44819e82072a0e3c71d0e7e1d2401282550496095c16381c706621b941c2833725b624440188049227a00220e3c9c11482275c0e3909288d700d401885f4889f0bfc47644338c6a3c020e4d2eb058500ee01d8163148607cc4eb874b039229040028a0b024e0eee50c859f073609f62df8b3683e70bec69541c98f0e049c3fe8ccf1462)) (q (ReplayFast.packedGroup 6 0x203c3a58c370faa09a44b9889718a21a2434681e5131e057c243955e83cb01ec17482da83bf1e2451741518a8a05449b541cd830a07443c3800f101e158452187891d22007c1e281c7141226444c5899f00f63f443598a77170227043a589731be20a6a0e3c7b70d72003c3c38a431da23a443c38a430f120e6c4f58e0d00f60ba40088f350a8e218457a41859352158440787b70d720d94ab086dd0f0e290c3c489eb145e003c505852b0ba21dfc512862319561d2c1848ba4820301ec17482dc801f1e240e587870f021dfc0c288af174a15840e3923d281a036c007871d157e095c12a824b066204044718e6514e20124925818e82032e942048a4300ce073494e92532606108495585bd0a260e348cf400f8f12072c0c28ba5038e48f42b088af001e29c40ef81011cca48341cf804883bf071c01d8789039606145d2840909024b4c5128a2f2266077c4f541c7830a071c3c481cb0ac22e943c08b0905fe079426d94512081079617f87890396158458493e1115e12043c387810efe003c9d3850f14e24bac255819d2512411c242836c838f09bc0c2878927c2072c2b08ba5115e12043c387810efe2c240e393a70a1e4bac255802b0342121471d41c78f0e1e243c0877f09b600ac12b825503ca0bec0e3426f830a1e240e5877f08ea238c3b341858f121e1c521827504de0614165ca1913ae22044c7426f8f12072c13a8565168e1e0416f8789039609d47488a19030a263c165830713821e1c521826f12e6225c79d832f85d226a2183c78903960344748830684df1e1c52185c70f021dfcaa2938f18320dbc6b2874b114e1d020efc789039615940ef80290a8a151c91e8421281a01248228219034209ba181c32f139d0b2e13a8a190f0e290c3c481cb0aca077c0148781030a263c44089d705f62b64a4e82c10342151421092ea84eb1e240e587810efe0b2c181835106b6095c125825505820b1c3d182fb2b0610a413a435b86a20b2c3bf81ad285d0d4618182cb0f12072c1a8835b0b2e48f426a946086b71e240e5877f157e1e843d2904306b650ec2a58a890092064c6d1859086b71e04218866f20810d463c481cb0efe50bc0d283510cd248f421493d503f90d463bf90b90ce10c0e165878903961e043bf80510aa60d449d38fbf032612ac015806f034a1a449ea83030b250d461658051035a154a1a5cc5319f50b4e4e4888113010b2e3c3878914320b2c03381be85970b2c3c487871432290c0e582d30ad2263c440807b13ae0c1c4e083831c1a146a183c78903961e1c3bf8307005212ac2cb91f50a1e064c6c3850309b62b442a58a6d00910c1e3c387890f021dfc1a8838d071e00dca7c84b127e10b4e165878903961e1c3bf854506123acc9f842cb8f12072c3bf80a50aee1e742a28eb30a1e165c39c8abe84eb4baca06826f8f0e1e043bf838525b6341a134c5070be909361cd89a9141614ac2064245873613bc50c422f825e1a62112d1c51469018e36c863d00c506de17b861083072e7c51240c3a3f608ba05ec1831d6218e40d740838106434405e80830186022c0db8224845f3ac416142258f2a253c002852083db09bc12241b7808e0be40af856d100e06dc56c85190c5d06de28a817507d20f8c9a384e10c3103261a680c882ef125451740c380da159c38783d915b1020e91a80c302ee02f402382f901160e9422f8a43045e1e544a7894d12ae2c3c5818a7f121e020c0db94b919de08947aa8a59049a27d450085c71a9616d42d98753075e07b2126cb0314fe3d546778b7d236a104c29186330c5620ac42788c706b6208a112cb7d16061dec59a824d13ea089450e424d8ef6171c6188b5c844b0a94151877b19de022c2dc92c507120b4c4258a690ab2215c02d83ec836f1e544ab890f129a253c58e8b43074a089412682a1060e0cec1a687c11389020e3ca8957121e253c58e8b43129a0e9422f808306762b641a684ab036e08943e08a27049906de3ca894f113e500415083831bf60c542de80bf0b29020e3ca8957121e25345818b43074a020c4fa82250b8e2e643ec940106de0aac0db8df104d20ccc98692530596107c4a141ed9d1238a2041c45f060e020c02982c305920aac15691fb069601440f640838f1e1e544a68413160633bc4a78b0f0a462df422f853f0812132c1af829f054250040db827506fe020ca198cb884eb096c1c48adb006e1f5c2de84b10e9609d21bfc2a50546213c53486d707da10445a4435f8f2a25342098b0319de253c2918b7d14fe3d548da83f1109620ac53488bb118e107472a862306b701fc77043078f2a253c5878ab3049b1e544a68a7f1606253c58e8b0f1f1a3d541268a1d0826103c3e087bd28924932126c795129a2c0c53f8f551f1a255c4878b51109622ec4a78b0f236a3fc42918c350b8e0fcc7b186b50839089658189f514021b2c2e38224845f011c1178363115a3a0483b422f946e02f40bb879512ae243c4a68b031486022c1d2845f257208bc96283890716286494089fd082616b42d8835a845f02f40bb80c31486011c3ca894d1606253c17c878f045e014c5db829f055623d49c786250c56498c94180830b1908be5ed89fc844b2b6c65f8a86818705dc05e804708be08bc1af80c30ace1c3a061c2f901160e940618225049a2152117c177017a011c04583a508be) (ReplayFast.packedGroup 6 0x15843d982ff049905a61e78a4081c729041e78a410902275c0688a0b003e01547a385ed0be6049c52189c1007a17440b480e28903290423ac56b003e1e7c09387731012007c2b5933d0dc21ae452183cf205627045178a3726fe4dcc4d4447391de2e045878973186a14f4208895a883310642d18c3488d70ebc41f44538f8e382221dc01f0aca341213bc0050c7a1d7c35786ad08a6114421d81dd84ee077221fc00b08aa1e2c916441f855a42721f8c01f05560d34680823726950f5e84591fa859f3c4c48f82cf16bd0f1e17c8952847b4ff47f6917b24ce0aac6ee873114f61cdc6d9806f05be0f1c7d688a7209d00561b180150f9d08be423889083c70d1411e8d52833f4eac40281f305f6506c05685650dce3f8c1ca83f10bdd02b64028127003e2c5cabc822f1265006e00f86dd033e0bfc0d5844f07ae007405681e321ea48bc16491fb1ffe19d412b842700361d121ebc1ab0dba0bfc3558bf6856b0f5c15a440d8d9e07ca1ebc3d71fc5100e415843e87e70aac7b5419b806a00c40cd43f189fe140c0a440658ef62b945be806487db2f3c21882de87d31b2441f43e784e628621f1c98113c625144e443d9803e1a721d4c01f024e1a7c3fe83a9211a28c21eac0510d050f4631b8656878b0ab492a43ad85fa48a21d5d2eb0a8d0ea600f819b006e4cbc6f143a196ea28921cfc06d05fa06ac13d438b803e2fd41828937003a0e2cab4427d931e09f4505438f931609f4504416184a205821c5c1ab07960bfc648854304f50dfe0378237091200aa1b2c6371d4a19da03ec07d10350d7e2b3854c86b710a433791fb15b90d4631c863b1d610c1e00f8692860306742f5428381f616ea137cc0d050509a64f2813580f62d2a007c03101b6003c005813505562cb210bcbd901bd06368de8c9c826b545400740df9b161ef2007c0db001e164a050c2cb1485003e0078a8f026a04cc0508e8a801f2a3c06d8839026a0ce4285818d01be003c3c240df951e20e409a80db247a34e42de854b000a0cec06f8e6f01b61f9c598806d10da362c3df896512be2d0c5819123148e502c3ec40df81b600cc10b826f151e09a419c877f0b263a2c09980a1096e142c26a817f285d028606d83331e0a12ac05080df005509be1379433274d09be005821701b600c415593f284d3440c98a850a848f10a498a923c842f036c55841ef8e4e1c9441f41e5834a3bca0aec145027e4f9c41f40b7929a2df44aa892300cb52ec2ac401f8f121e1c521800f003e36fc032826903ca05745198a1d13b6283c0f78b890a562e144b9897713de23945c0890f0ae209bc23b8a012222147c61485a700e604e402987a3016d05761378787001e007c6df806504d2290c0ae89cf170e25c445c8b1d12e62e04502852b0f1207943c0877f08ee085c8a394450f8216242c385710e3a0cec05f849706020ea41999487066e527416083a1048e05fc75894f50056107c239840682bb0794045801f0f0e0194134800f1b7e290c0ae89cd0b1614ac13789cb07ce3ea40298301293a0cec29b415d82ba09be37481e482bb1e1c5218b8912e22c744b988e503ca007c032800f1b7e11dc89c91470f820cec1a2834702ba27cc18094832939057600f878700ca09a40078971163a11dc3e0833b138217cc45c8dbf0f0216242c380bf09860ccca4383a1021a057473180c682bb007c007806508ee17cc4b98b8112e21e1c5218789054a01fc47a8e5302ba27e20f2c01f0f0e09a4032886d131e007c3c38269001e290c03d826f03ca0f447e38b8105d325cc28441e580f607944e7429b93a22204509426f940a0f444e6415d8a561e1c007801f1b7e290c0ae88ef12e21a042ae415d8a561e1c007801f1b7e290c3c08b1d11721f042c4833b017e3e0c199897306de225c5c0815c84d309a4032801f0a5629041378a1904eb31fc1cd426f803e1e1c0078dbf14861e044778b81117225cc9c78a19069a4772032d52d0f0e290c00783cf0d2a01920aed5090ab9054669389f8803f057400f880f16d1007e3c3800f14863b443c487871486003c14d815102ba09bc00f8275101e17cc0828b8112e60bec3ec938f06de35941a69247240e0f8213ac27502b90a6e14d878702a20574137800f0be6290c3c487810efe529c174899113ce0f545108417186a23845be803d02090ba63bf8781294e0a6c3c3815102ba09bc17d800f0be6290c3c489eb1da2111ca0988ef122a2c3c18389c11aca0d340c882e915c50c1ea6c93da85d31dfc3c094a7001e27c45b280531f52281a14dc15113f909d62b783c484df1bd402f4269801e282a0aec78714864684007878702b9073636281cc83cb0de457741df85c61d420e6c447037201ec1748beb075a23dc3bc8f7882a305443c38a43001e3b44a1289731702225c4eb86e910a2263a0c2d03f0709054617d87890f0e290c0078ed102a2158440787b70d72061437a8ae6830b06140a8836525a6158440787b70d721e1c007878914863b449ae897318a22c0c92b87810dce29042e792a0830b054401d8561101e1edc3c3800f14861e2474886dd003e0f140e381851351071e504898b00f629da0c2c561101e071a0a8c18503a2158440787b706ca003c3c387890efe073437385e103be07944b18789001e0744373880f0ac205420f2c1b914863b440e886e70d72))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4431a8b63045a2c9c217943a845b1b4431a842f045a50ec32b422d8da210bc5e281a50c6a2d8caaa854b151235c497540c985ee0322110c6350c1a0e7c8f7420f9a221382101d1fb020d071631e878b0569064e3d683a882eb12cc31e908b1b4e064a09eced308e104667648b4a8193340c0d5892d1e02469433a871d09b60a7c8fd9331084610a482583fd07f6014ca9a801d12ba080c2cb80151afe06c4aaa874b0ebe071408c813d153227fc4c180c9140504664c98a45138a0464524413d94860a445068985136e04661c180c985da2fba060c351245d02b64ab890f129a2c0c2e64097824e2e5452140718ac2007c5d282471cca440c929405f803627f2028c71907fd006e01e80ad144a025c02f801b01920144505853502ca270431e80ad00e2049c52180c11b16188408c813d122e535c329413d92ca538a028c0ad144a02b400d80c90c7a362c83a896511ca0142038c097024e290c00d80c90c7a0304056805f0a6a2ef40388a0b02ea2892064c5350396025c09380c9027a0bec11040c9815a14d40e580c9141504f604b8127148602b402f87b90a6a072c50585250b4a006c3108c3f12e21e0c7d5833b0586014ca9a867f11c220dc15089c116720dbc7e440ad8a6a006c31a81cb1416149404b8127148618dc060805f0ba2124c804401b80be025c0938a430a6a007c00d82fb2822203c09e84790396282c2f980ad12ca2e042e88104815b14d400d82fb012e203c09e84790396282c7d58535012e006c17d880f027a11e40e585f31416049c02f801f2822290c2e88483015904f6512801f012e006c2f686b900be504417d8535024e290c09e8a0b0be616940ba803b0dde4d6c2d28fab0676263c4f5841721be174429d862308e623847ee913682eb169429a85f313d6105c6279008827b006c04b8127148614d409e80c1023104f640781cb164a059400f8f4728220bec09e802502ea182c1eb9334827b2b641b084ab2791046629a8165012e203c0e58b25003e17b435c941105f6017c0938a431b16046448b90490322009419d83d30f7d009616482c1004a47ea08cc53502ca270404b8127148625cc53940c992ca2394512805180be14942d293448037025c093801b0a6a290c01e8a25131e275c8d1822105ca059403d89c1041e38241508625112a225c51b8e7f12e61d2c09e401b80be025c0938a430a6a1ee400d80c90d421b3c2f28951087a263c4eb91a304424ae40b2805117d627040608a3717020a8419f86f32289032601e8097024e14d40e58220815b16942928097024e290c47e896512e604643de405f8f7214d404b81270ad6007c59f805e812f08b406487b907ce02b44e080051416149429a8a2f007a263c5a28bf303e6506c31180970ae902b60648005143202b401e81d6845b00f40648535045a07cca0d86d50ae908b601e80c9000a28640ebc27d13ad043e17789a881930f9c29a810f1432032450581cb0d9e05944e0863503ae290a028c1cb0c6a059402841d78b5e362429190988193043c50c85af0a4a03240eb86cf0c6a42620ebca190b5e290c0648971163a1ef42e085251172161c26187c1048216240768977121e25cc628810f0c92075c1f780231186107423090ff145e1c242318c1a83af03244b988e51432149494940c99432290c2e081d71f52014c5219425271e0bec06441d79486170429285af11c2239445a89650f7a1f0408cc2410b1203b42c384c30fb21f5456d811909da2102087c3d5021e120450584951432290c2e08525074a16bc0eb897312e2239458e88b90f7a037c3e085870b12130c37780ed0482404c66c89e7108e188c4548dd70691075e50c8a430b8214942d787d90faa36241b7874b1382075c47088e5116a25942c385890f7a102c06f41d7948628642e08d8913821f543a587d906de14942d781d7045a23f44b285870b121ef4205c7c1092e02fc38e833b18e108b650c85af148617043ea81d70dde34c456d8525090a279451090a721f214ec534840b11a223e424f8587045a22dc396896904821f02242cd310b822b6c2928cd913ce188c87c848483af075c66c9294892b28642408a0b07aa19ec52185c10a4a16bc24a84890dde2c1c4708d31226d12564b988e5160d122601d8c6701bd120629a848102ca121e4e08e831485043e50c8a430a6a0f540878a0b02ca1a542439544821f121c52185af0a4a1704a0f848919b2238458788e5116a242c4b285890c021ef43e0810f04822e2a244d0b71391121e2d78971163a12242438a0a891314d40b2839c890f16bc5218971163a037c37787c10f7a090445c897311ca14942e085870b12130c076901319b227aa242c7db109d120601e848487ab0f543dc853500bd0f561ea85351486286400f9003090205944e083e70b5e148c2438d9f13120a847a78970890f42ec6c44481803e400c50c8a430a6a282c2e08481090a1f641b78487148617049c7448794ea0d3415595352695121629a95408903007c37087b9102a30aa1eac01f0f720f5440a8d1e87ab1b8450c8a430a6a16bc18283e7049a072c2f983d52132340c9c743d58b5e188431b8faf26b9093630893ed1921014602883d525f2112a012d04b004a14c2071c12701c605a44e08a41101240ac12689fd073602945058525127e290a126c809205602940938a43003e) (q (ReplayFast.packedGroup 6 0x51c1f38600827700f4087803d20561ff4091c00f1382290c03886950ba65512087c071001e2d1207ec0fd00e2043c2f98a0b001e270412289d6821f00f407e8005148601c40718273001e2704aa08e4081fb03f40028a43001e05f407182731382174c72040fd81fa003c0be80e31382043c81587fd1486174c5cc410f801e05f40388b4481fb05f407e8a0b0a5601c400789c100f609144bf40fd801e282c0718071003e3f1c5c0897301fa048c01d90091d46290a07eca0b01c63f1c47b889d001e270425a8c1113ad038e50c807180e2038c2b0800f003e35a42278707001e27040938a430ac2007c07183cb13ae35a4505837309a1038e07e89a9007a038a07ec9d7021e0e6a071c00f1382038c4eb833f024e290c34a8d57112a225c58e889f116225cc849839d128e0ed43528fc9099e03d418b40d7801e007c3fe8192812f06cc535407180be038a007c07113ae003c071801b003e03f201ccb8128e9003e03889d7079e025c01c8d65001e06ac06b80671415003e17d801f02761ed400783e70072025cabb413b9482006c04b800f007204ec4fe8a190aca06fa09dca4100360fc44fe413382fe19f204bc00f007220141c883d880e301c40b280970036038c0b4409793fa01c60998071001e00e400f803b0276071c04b834b0c3d071e0388649007204ec0338169943200f413e8168827700e401d813300e204ec0939529148504ee007807116ea00e401d813319ae28641f389a907362b9c607807b000a282c19a89248267003c517407180e2290c0028a0b024e0f3c1dd8a4080e305a41bc81db12e62e0409981c70072362c74883a506f2076c4b98b810266071c01c8d8b0dd2003c00e9569096a00eca90807107ce04ea0e3c0391b16006c1bc87d1001e05942f98d4527b200e4007948d02ca007c70586e282670de40ed8971163a25cc628801b001e00e409982cb038e05944f989fb13f24adc3de87bf20be343c4ba85ab068a0a9424c41c780720e941bc81db026625cc628800f003e071c94b8d692541071e1bc81db059604cc4b982d100e301c42b08c51112e0de40078039003e1ba42278e91038e077c53042d1874a0de40ed8039059604cc4b98c51001e1ba47488a3709c20b4c6328a2e859700e401d41db801e00e4957413392e22c7400d83790fa2003c01c87bd0f7e03ec1a2813302ca52344f989fb256e25d42d4849b20be075e36b8842826725c458e87bf067625cc35c87b90fa20e9400f82ab1e3e04cc2b0856507ce177400782e105fe04ee5c0889706f20414428877b12f62a944c541338d72007c3da800f05fe2894748952081af00e42448a40801f035c155800f0ac204ec2a3400f81ae0aac007834d05f6076a007c0d70dd20aac50c81331416003c566908f017218fc04387ec826715f406b83cf14821ba40eb413198fe25fa096c3e718f1035e4fe801b02d100e61e78a41003600e44fe40618e0a1b9201cc039003e3a34096813101ae1d945218049262a01842a585470ac2159421a802909260b2a098c01f026504b600f8039025a04c4099c2ab1b0104c6547870d09f500e6155801f025a36dc6c083ab003e04b46db8d81063e00e4a07931c807315841f3801f025a36dc098831d14161e1431e85651b02018418f862100722ddc0398087026604343fd8a75148614ac2ab832515de23cc15182d106f20e2423d892313a2272435e8444864b14ac7888556863f007c0968db71b020124098821d16ee0c947f9431d8446087400791f5006e13fc79592e3065a3602098c12d1b6e007c09882ab1b02012419c4131803e151c2a585650ae645da096c01f02620ca4195812d1b020c740248b77063e13b42a3854b0aca45da18fc01f02620ca418e8d8100920c7c9a5431d803e3a32098c01f05563604098834d281e4d2a098c01f055636047468d011936503c98e813109d613b4277821d063a3fca277c48b0e2e469c82244ed8eca3e82275c71109164114269854a80c315a403044e1942e285431593d2880b411420244899432290c2cf85c1091113467068b591f9113262cd8a188983017c520449f8a96184c218866f0e15125632290dc890b32fc742883e839f13240e743b196761afc809431786e640641d8886b104208c418b423786e62bec2fd8e94844f08dc333822682bb10c46b5404185420dc44a7894d12b2227c53f883518220c4c18a83b5076608c4020815c86371ddc32788e88523210c799885b0521084e109831a869301b48fc42db85b615620dec391246503ce5be8a7f15520b743bc877b05460a9403281bd086e3c6a010c241114a23644978349004203dc07984850e59124e1a682ab058e0b0c17b81ae890b150420b84e489071c9c11f8d52890316cc3928c9c88f30ebc539447385420c4a238cb0314fe119e7aa91ce88c7411421884618cee0afc2a5441d888e102e4258fcf08cd0ffe30383aa87fb2c0c68543d7aa6a3eb21eac6fd0dfe18c426084eb28410f4e26c84d0816f02dc3cb43a98e5220821c9c78b100e183c8108bb3072509ae17b824c81371e544ab8865013609aa1bbcb290755004e410801286a3188c3d386b685df06ac0608b7085cb0ddc53442d989c220620b6c16d05460b5a164c2fd0dbe185215ac0f71ee1048604082d902423b7a148c53f1916016a123c795129a2cd42078840845b) (ReplayFast.packedGroup 6 0x10bc6b58a5287370b7417741098212388a1c7c0db059e0bba1c5c2c3058e06ac0b2434b83723b6219cc639085219c219ac2dd26390cbe16e82f4865b0b0c160832baa6a0ca6245948702650c96018813301950c8e0e3937705e90c7e7198cd5276a0bba18ec3590556436216bc06714490a764d486cd13d5083e3ff820e831f47b40c741eb8f2a253c58e835d0739006e3c581eb0035083e3c5820f0fed01f6295887b10fa212c14e85571d3a01f2038c2d7037608e4038430b8b36019a01ec6c100790c1e36f8678860b0d1441042e380fe207a09dc2e705c604ea02ac77700a90bfe01c94b680cb1de4032408d8b8e0232110c6d304410a3e014828e848b1da412240eb864603aa003c57d000d00262be800885f715f425c42f58b2e282a177c59314150b769298a0a85b34f5450542d5895a282a169c58f1415033e0678a0a81ab035450540db81b6282a168c4a714150b3e2f18a0a8597177c50542bb8962282a159c4b314150ab62558a0a80ab1de402a402d8b4a00b201dc6bd0075060e0c1802482ff03440bf427d8f7255ba13bc4f908d909d6159802484df157c2ea426185ea2efa126c6bb0921091601a843e84571e2c13b40cb81960eda10fc2fd0c59027e17b809e83f718dc3024157900e055a0fbc6351dc907ce31d821e83d718f481341df8c7a2a720edc2fd05dd073652f802483971cd416a40e98c6a03a20e3c591141506fe2cc8a0a836709bc3ca82ed1315003e00781ea833f003c92c4193801e08aa0bfc00f0d1d05f6007888e82eb003c8e94169801e499a0b2c00f0615054600788128277003c4d54127801e2762091c00f102d04460078810821f003c40c4105801e15ea07ec00f0af1038e007878c81af003c37540d3801e1bb2068c00f149902de0ce9380816b3c6c55a837505b9010e4a780432411017e224805f27bd02ae50a8a330b3e51ba028c0510d5902965e08ef880e323d40ff8aa50a66209a033c6c7082e325a02fc1110eb9015631386290b8900ee311852b1002111c01d404b9bce309a01ec447016d00ee47a82ce8073003c8f7804b13b1001600280250f2a253c58e8526804b003c51f401f881223c200dc00f1fc60b64919400f80e2006c012803b001e290c80e840d033d003e038801b0072282c007802502fa00f400f805513820e0c3ec89731702029401e800f13820e0c3ec8973170200e413a8a0a807700ec0078039141600f44e0839b146e139c512403b815600ec01c8a0b004a007c03880d30d9e29040f98a43016a035c15d4039807200141cd801b004a01c400f8a43007a0bec01d80e30faa25cc5c0805f07161b3c8218a4f1079017e01e80050036017c22f8a4300e2034400f805500761f544b8892b146e038c520802505f6019c5de8a25288647f456582ad0336125c74581fa81c7009400d807105f618d40338ee481af009400d871d1b1610a422540398036003c012801f00e2015431e8acd078a05d48fd4025945e017c012839b00721294505852b039900e600f8071003601541f3803881a754b403840ab803e01c400d8055143100e6007803912e64e3a01cc05f003e01c400d805507ce00e41cd402587360094038801b021e290c00f805500be003c4e0844721ce286201ec01f00e2006c02a83e6804b003c4e0803d14860e0c012403d803e01c4402803d0c461f0a01ec05f088e007c038801b00aa0f9c00793db1381009600f80710036015450c8b8500bd006e01e807105f6007c4fe801b1482202c537836301560c1c012866b220102ae512801f00e227f400d8a4114de0344505852500be1ae41b182fb21be1894038917b146d0296096898680bf27ac069807100be201409380a5003e035c37086d521a247cc520801b07ce02aa06bc1f300e1034e038805f0db607ca02fc0a51486017c069800f13820e0c03886db08de007c3ee83050d26290400d8d1315de282c126826080bf029406b80e31482029402f40e394860294038800f1382007c0688773079a462c2ce40d780e2007c26083cd08ea4bfc0e585f3001e270415095528157072c2f9800f1382260c0a88bf2814b01c400f80a5015601544f140ab80e2159417d8071003e23543d940a58dd202944f5856500e2506c00789c11486263c03d832f08a502960388305087627aa038c03d027603f40388a4101ae048a038c00f1382038c07e8105027602ac052801d2ad2362c03883e307ce495c22389d70f720a841b8833f128a334c0fb810f8a560e8a082c9d3128a262a055c0fd01c6043c52080ab000a04141c789d2820b01c407180fd027602940878a41001e270405580051416167c1f3899f020a0ef4477410f827603f406b80ab801e04ec05280fd2a42490a052c0ab014a1b6c07e801f05fe35a468f86110356072c69f81648157029409d80fd021e3a4406b80aa821f12d4038800f021e0014257410f9d2202aa052c0fd145e04ec0528a0b02d2006c520803b0a4a03f492b800f1382007c150885312e6043c68f87fd14e6290a087c0a5141605a4292813b01fa495c00789c105421df444e94b0814b04ec052810e82d315f409d80fd00e2003c00f81691ad2260c2f98dc712c105a64d4800f13823db425a800f13820a8409d80fd154a2264491925700760e84607416580e2290423b80710036003c4e089cb165625a448780e31306))) (q (ReplayFast.packedGroup 6 0xca4915841f058201a40b24045804a2894049800d03261e444a68b03144a0d643e7871d129e245415586530caa01140c8829905823eb4057813106ce0d643e7800d01fa029c30b84d90a3a13d40e340fda09651f41cd40af815e03f20ffca150fde2ba40ff8c86828b05142d08b9c84630acc2214219a9de05a20d7c1af139d078606a8b26831f152c75982f482bb3ad40e3413f95f60a62098c5bd2a6501760f08794801b275c0e6800d0676009478c815d00ba04c4736835927d20d7c0c9879912b220d41da83b31432051409f89c1144a0e8c295835f03261e644a68b7d14fe253c44f84bb05422be40c78312835f287c1b989b8831f08c402a4131888a0172091d3cd148502e67e48a4280bb00341ac833b004a073402e83a3017204c49f481228263273c3ca8c3d0261048ea888a1881e728944e08a37131e0a843128396817300340ae8359004a073405c847a80bb0174815812300ba00341ac869501e6290c12e8fc8830327740c0899481e73c641ac82ad064603ca02ec00d06b21a5419d8025039a01743ca894d160629fc4448b5d13ba3d244ca405d801a02e402e418197fe271a05cc36b06d209ba02ec00d06b21a540ae8025039a01740c9942a80bb003478c815d03260d6434a8025039a1e644a68a7f00ba03cc10c832308960afc15c80b90c120b4417792eb0d0a4b9c0d88031031d03ce2a583751ba101760c98474801b0174006843300da0b1c0c88349093e159c01281cd0f9e153438e84090301018663f897c806b11dc158400d835e421401a88ad00de1f3c38e8e8100ba00940e6800d0a96102421091fb058e2a6c0c880d1089e01843cc898907b628844a6807b01e506be01a88ad00de40ac02e828f02450606007807d944a018657f865a806b017491a8035040201743e7854b085610840308742806b1f3c01a90850e3a014c10083a3004a073403e8165001e1e644a7895710ca0bfc0c09257184a0644160829f1d35060601a83a300ba1e2c0c082ab23f6110c26a82fb09fe1404a6e4181817243bc01a407d806a421402e802504020e8c22f81cd0a6a074403e86d9035e47ec2218c1709aa0bea03ec053056229fc38e925701a21e644a7895712b2219441a82ff184a11b41d1805324ae034438e891514322df409881810ca629fc494824b06de4b3c0b684df0472065c43f88c11c961c0437d826700f9092e5be89290e3a014c8278b390412092c05f8a4b0976286409881810e020c742c1845905a906060c0898c863b22d45b942d58b42472c5858be885632534891413ba33a290a01ac03500ba01b409d4061a3f6018201ac05d006a04ee09d828f8abe151a01ac13b00ba157c01a821914860b5412ec973112e11b210cc323063e151201ac1cd004a2db412e805d0abe0ffc037803504dd07d689181e1929a2c0c065c299148500d600591fb0052068410c82b101960e140038035096e4b2c0e380d10b7a290c3cc8b05221d067e05f8b7282cf0e640044061858e068403040a9943e273c054821480c30b1c0d3819e80bb0a3c030816700c242140be828f1d021f3c38e8193004a073403090850f32253c48a894d16fa0e8c204805d089e05248d78a2e829327947f08a2080bb3a043e7900b07f63acc02e814882cf4214456806f08a501861478e810f9e40ac0918e6d115a01bc0138025039a059c2a5918706420fec23d8d0101c60aac2028ac9033e07840fa80610d6101c64e08f6d054201c2147c31d08c21f3c1009085004a073423d806d02fa064c3cc894d14fe0c8426d900b0e86002c1fd828f075a1e04069883d296111ee0c98799129a11de53f846c863b0aac23087cf0e3a08040c99085004a07343cc8955124611dc1a4831d00ba064492b8c2525ad11de0c9879912ae21944a7891505561c74229805305fe24f4865817c88eb1e644a68b0314860b564eb85d1277507a616a81e888df2534581829888c304ec4eb8025039a1f3c12e83671cda290c0c98799129a2c0c53f95330b7a0a640e38ac709aa1184236cd5713811186a9985d90bb60aac1c2803504b612dc42783eb131e1b5c3b74453820a151a227ca13030e28521afc06d06bd057678c873b086205742304167801647ec456806f058e0b0c0ce816480a303843af8050819b3604a0782c6801b0d641558b6d019a22b439c8737080a059c037816502162b240ce800d157e152c2108104835f02e4877405d8f1601b4155831d06920a3c85f80d300ba06ba1afc42b06bd112e3e68ac106b20c8a1d6c369075904ee09187cc824f04ec9d48126888b39b491a812302fa1f2426d9468879f17641e743758a8e152c30484d3038d0b961ba82e4888710840d143ab8f9e22b439b80d5075613fc159933b0a090aee15d81c682c301bc07486d3192210c4214802b25d6070c0b0443f8e021bf43a9849c87db47ec8f392ea83931e0c3228643039106a60d581a907d910ee1a683bd1ea64cec01b80db167110d615986430e2510be3208c9e879b0ab490943378f06190c16e8336825f0ef4156918505ea071c09783cc881b0aec99d43f1a78a00dc16781c6877b18f43b083bc87c72c0c2098cef14d10f66329865b0c5208fc8e543cf8886156a1e6c03723ca077a1e5d33b07c10ef615d87128777035417743b7857607a616581c6817702ec0f486188757035417a43a18dbe) (q (ReplayFast.packedGroup 6 0x69e11e800a825b04b44c7414598f2261a00ac07f07ce00544c789c105da37ea00ac00b05ee01fc0a282ab034e2edca9a8a7506de049c70a800b24d6005406841b3826e1e520d8c2bb05de036c01b41a780160d8c155885506562eda093c00b06a6049a0a2c00b028a069c4b98b43002a06ca0d3c07f0239067e4a68b030239051603f800b06a60bdc11e803f0bd60c041558bb704320ca419292eb1b66005400480d1269a32940e3412787560eec456411d9d062702089c3e7055d03ce51b8a2f0a1a26a2063c5d113fa1f8c8ce848d1dbe09b4278811d17a502460078a25146e26a4312865315763ba2038d49b00e101fe188800a80e3290c4e0838301e5019e27e8a2e809f170c0898600808b192c18d400d85560594196400b804a002c1d180450a4a013c006873100b61aa403381fb0d721e444a7894d117229fc5be80710b36325c2048365092e16fc2c34071939e26e417382a103fd019e027943d0019016e31b878b0ebe0384074871503ba3be48b18bc0801b01c400583a3001a149402786a9018e016c4ea89b10606274c31582a117e64f748da897f13920b24093405b818e019c00583a3001a016c02786a914aa255c487894f129a2df4173807f146e253c29280911281031e033800d00b6013c00583a306b20aac52891f70f2a014c4a78fad1172067c194407193ae002c02786a9001a019c038805b07462eac33d8525161e14ec2048c9101ba049c4a6895716fa243c03fc525161e14f429d88b907ce17c40f040718fc2002a033c00b009e1aa450c400d80b6002c02786a907461f4400689fb13ea272c173879512b220d44ab890f129a2df44a788b916861bdc22c85bf086e3f7c7e3814516e617f42c3807f09c6126c24c881f104a29a417290870472082c437828504860cf4063405b8016013c35483a309920112027ca25034e013c00681b113fa275c00583a314320b9c52a8957121e253c5878959106a25345be8a7f12aa248c033867b0c4601c402d406785ce1494587853b0a7a22e403381e18a4a27041f382a11ce20f748da41a7944a275c022800b034e0e8c29281b1040e29544a78955129a255c5878923121e14f40298fad0322078402dc0d10a4a14ec29e841900ce083c3268a2f16fa14942df8c7f225e05145798e7100b5083e1268a2e840f013c50c41e180160aac54d41b1808a002c02784c90745069e512804f00160e8c0068a1913ae27f451b81cd14aa14942cd862523ee253c4ab8067161e116429488f5121e106429d81e10822237441284e510ba1e6a027ca2500160e8c00687ff205627f4292820713823fbc51b81cd27d2069c31282eb08fe22544a789a903621e5c35c80d10326083c124874304a20954027846c849300a47dc84c708d9069e0d38a36840f1ffc54f420589e6100a0f0c77b0f89069e3128de680b7144402d885f11bd04fe03d90a4801700944eb8ffd001604ee9488a4282430b848d28126820727ec31289f6815f17446fd405d93ae048c09d4045801a27f2005c121008a002c01c81db024d002e0128121008a002c02e80af0f2a253453f81fb0da21b7c14940af95f6017434a8121001632846c7874b0b7a02e431b87310e2a1c4c3e782ad049200ac08182ee80bb002c090805d0495002e0058a43001a029e4fe8a37257227043ca82a1129e25345818a7f1eaa029a005ca43024204fc1558359015e2db419994871a6a1cec59e92a3001612dc0df41978772431c1da41219486048401241879156081410381a70cc50486090818713ae078464689c0830f28944eb8121032e0a3c0688791129a2c0c00689fd0f22253c4a686ef0d4a363c2e885d90a46270451781630eb2188c53488f511a20aa478d881f08220fe413a8186851f04840f081970cf61bbc35281cd1382048c3ca91cf129a0a8453f8f5482430484012427589861282133c4cd099e30d212ec2ad09b904860cb8121039a468c8ce412186b20aac5b688ad0e72035409094871a720b2c01b4197804a065c51b8a250c4a07344e0800d078627f20cbcb6d004a290c4eb91a30e3a003451b89fd144a4ae43128197001e26a43c8926b184a0bc44a7894d12b2176c0ca8915161e2c0c41a8bf90fae3d842354197801a27f431281d1039a1e548da808105460a944a7894d12b224545818b35106a1f5c3aa83af14d221ec40f84110cb208e40cb4045804a290c02289d6843f0b3c01b40818bb6020476f4121838e0ab41598a9300560e6c06a8278808b0114006821f1382048c090873119d618dc35c8791129a2c0c646874b0e261c2c05c82ac8243087c091800d008a1bbc3dc81cd0241087e8d18045001a0734a1e821e849718dc39883b70f9e0fc41568a92843f1bbc3dc812193d627f4512841703261e544ac8835129a2df453f8b03129e2c3c48a92b91f3a3d8441981210ef2188c07e87d6824328940c989eb175e09d441882390e5d03f60908d3317a5011651b8045004a00344fe89d70246290c95c80fd0fae07864b981319686295a07ec0250eaa07343ca894f129a29fc053c3e313820734150956b08b229641714045804a01148ea800d01fa029c52140fd86b21ae414e84650bca087c0d580e907ae34d2053c045014e4d343c8894d16060d64957836f16724024057c1e116d9029e3c8804508de0034155835916da1cf459380d525da) (ReplayFast.packedGroup 6 0x19b493c4173868220fc23c901282130a3c64e40ef805218dc79282ad230902be17289a680eb0bdc0d5827b00de3c940d44021804251544254041829202bc03a8a35138e28ac4ee86230d760cfc3c982b7129e25544a68915163a248c5be883121262fec10580410dee280c0b185b915e608e441f893500be388a020c075145602bc51a86bb0f26271c4ee8041129a29fc7368180808328ac51a86bb0f26253c48a8623056e20c419f8a1f0402010203ac0af00ea28843ca9365137627444a7894d12b2081458e8b03106a03bc98d40f58f260adc4a7894d12b2081458e8b03106a03be8498fd5210e31ca03ac0af00ea26f44e993fb067e1e545a08d53129a25641028239160620d480c83b2812b0cfc3c982b70506253c4a68205046e2c74581883b21263f2439485ba80eb02bc31186bb0f26253c4aa894d122a2c744918b030416549c03a809506220d4475e8205139502564d892b1136a42a4352824680eb02bc35d8793129a2c0c311895512461e9ca93894f122a2c74105895710ca3e2c44f89c1040e0bfc084871f062229a41a888870686444c07c80ef01ea06bc736820512fe025403a81790ef61544132831902e62d7a0bccb7d113e188c47a816302f23c6c6ba86870fa61552102c373216106be4e781af216102be0578273047a094412486230d7606ee1508793129e25342a788f4822b0a8403d8797129e25544a688f5124629fc5be852f0a5a2aa48858eed070206ec55a8f1b0d0e36c43a78204815f289452180af022a26f44fc808105420e0c3ca91b5129a18942384115815e188c35d8793129e25544a68915161e2c7444f89231606082ca9387a706b24ac408a89b4815f083c1af80af13790d7e10782071381083e1078e6d06be26f4178898a86bf188c35d8793129e25544a68915163a227c4918b0304161e9c4e0835986221adc1a183590f81084e2af83fe841f083c17b89c10f2a25345818213044b4a0c11242138f2a25345818a73129e2c7441d89551246038c35d874d04260bfc50b429f9f560ad47d44283867e1e4c15b894f129a256485885b7163a2c0c41a883b1d2a323404483e90765042635d8793129e24543118b1d0416253464e87bf235e0d0c1418411107e0f24084420f9382290c8de806b129e253453f8b0312aa248c1078a2108d2268a107cb1d10760a7c50a8225041e3afc7b382a106c90a7e58e883b05fe11a44d042138dde1e4c4a7894d14fe2c0c44f8b1d053e2884509827121f23d9c1508e111c120e0c53481bb1cfa21ac4438212853f1bbc3c9894d14fe2c0c4a78b1d0a6a20ec1af833b068607243c2829f06c62854112820f1ece0d962e58f5510810d8e3c9894f163a20ec4a68a7f160625544918f8d06a10d7e3c9894f163a20ec4a68a7f16062554491889f22261efc267835f1d7e0bfc42382251272172c1508f550eb629ca1afc5bb06b303bc67b4353a8b6212c24242018f26444c4a78955129a167c2d589231606285450f820114250d3e1a78d36867b18dc39982ad076e0fc2196d48706350c961f5839a864325345be831f802a263a08ad449024d01de08a8076805b23ec016431d9a2a41d44fa431b871e0edc01b43118bb60e1c3ec430996e63f1c6f08b9c860710c415683d309b90bfe58e8ebf1ece0d4217dc59f13e90bc63ca894d14fe3cea175c0ab107d0b964f48b4b13190b5631e838f076e039401b933b1b9a0b52171c59f16e50b5611181df056613ea055c3af1a9e212a005c00b01550b3e00595748257002c09542c580160c22042c00b01090afe00585c88577002c33242b9801628ea158c00b1c010abe00595548533002ca5c429380160db2147c00b27150a2e00592d282a3002c0a8411180160442087c00b021d0a16005899284eb002c5004273801628ca12ac00b143909460058a48849b002c4f7424b80161d22124c00b1451090e005873e847b002c4e242398e560ea2117c00b145234545094219881a0bd2107c7290b6632720cbc6bb0f2625345818955124643344a78f8b0c46245458e820b12b220d4017811506fa42c41178196805f1aec31187a7219a0d44017834711220a2c889420b8e561efc11f8654840f1aec3c9894d16062554491894f04020d0c1fb4201963a20ec35d86230f4e1adc1c18fda8037002c3c586d900c60e6400d41ff871e07ee1de865e83c30dec71341b385661c6a0d3cb7d160614ac2e89009166a1ea456d8bd2833f175c1d7865d058905a61c18f8d08cd056607d8655106208fc2dd414980162902093c795129a2df458187a9048d04760e382b30735025e20986be802b01ec7e8400b804a002c868801480ff052450940159486005404b807f0016020c093829d0f222534581811d00160be4a40873b02d1049e04b800b06c600540d58747164e1f3a04bc07f131e0bb40d98201002b01fc0058015012e289404189eb033e2daa04bc0150016289404b8a370c4a020c7798a8113d606445d789fc812f289400a800b01060be411e82ab1de6064c4f589fd176e064420b805302b22eba00ac097002a36bc03f8112812f00546d78127146e263c00789a9144a01fc6028a19129a2c0c6988b7d14fe55141c48273194e36c4616875312de14b42978096824f01fc0d38e15024d069e00a800f034e1e444a68b031be21f641b7800b055629d48f895350925)))) (q (q (ReplayFast.packedGroup 6 0x2c74a72805100e200140c98793129e2c744a681a9122a0e9404b83411b162c3c64e80fb012207440c98d8b144a27f44f5945f02d101c61d2800503261e4c05c82051cda014403840b9948601446c580050326327429a8793129e245458e83a5012e06a451b80b91449034e29a86251b1a056420485f702f9033e4e486c713a102e61a08793129a2c0c4a7891501f618940ac88311ece11e441f40979b16037c3df80fb137e26ec312883101710146002800b00a2064c3c9894f163a227c067875f073a18f404b94e480a30554005863d000a064c3c9894f163a06040698187019e1e2c27480510e3a0c720c3c005001618f4067875f09d20b140be4181800a002c0aa86ef0cf6061c29580c709d227ac0c082d713f9061e00580050326055431e8253019e1e2c3af84e901c21c540da8bc11c36070454d818b078d06062d282fa82d3105c1ec41558746033e0028193014f1e4c01ac94d0dde002c33d89c1006a290a02ec43523f61c4c156871500ba00ac149821b00920b1a02ec435019e4e4c16c403594fe2c0c1508168800b002c0028035045a01740f583a280bb002c01a822d000a01740538a42812b1c741588673085a108c0d681a505b200aa02ec00500ba002c01a86d10396001434a80950f2a16344a7894d163a29fc0aa871d29c9055600580350da218d43308673085a108c0d2802b0d460b6498e8e57138104567048a42812b0014005803501d21c740aa4035800a02541d1803503d5044ea738792812f1c744e087bb0e2a3db41048472812b001404a8d8b006a1e544a7894d163a2c0c1ce8a431d26045404b8ce6812b1e540c08113001e02520c0c00502ab539c3ca411393821c7401a800502a2002c4a7894d163a29fc1ce83bf02aa044c0c041558db218f42b6801905fa061c05d871502aa039201ac005246a00d204ac9c1000a290c51289d702460252025c1a714850016025800b041a08b4368826b010608ac1d18795129e25345878b1d16fa058c1d1852b0c6a1e2c38e82b10ce610240d28005107a1eec21e853b0d4d012e005820d01060e8c025800f072606d601e87928097002c10680830726002c0da8d8b009506d636c878b0c7a1d7c5f1842f08a2080a0b1c35d0f7902464d48a2513fa4ae451b8091036a058c1548f32849f25345be820f863e290a106c0831382081e0898a42825f18f4014812e818f031c5214205968607f652182e9143106fe1ae8c9c832b219c6a94115857e169450188491369025e6a980fb0f2a253c4a68b0312562c7404b90930682272c1888523048e2b6c3aa820d07a9025e58189b1136a26ec35290cf012d01d60ca8f7080cf1e54030cb1f0639012e1d18795129e253458e8b7d045e34543de80610542285c0a2857f1be901064c38bfd1305002e0a4804b001601d40208067074502ce03983a28097012c2328041074601d4039c08b00fd012e005807500820e8c02580679382275c4fe81fd131d00064a7800113f9012e02581db001628bc4e093e9037e26a2005c04100ea012c00583a30fa228bc4e089fd131e169429282a100ce1ae436189a903560bdc0648621245e20dc029870280cf01ec3cb8115129a29fc5be82da80170104005808302be0be40258075074628bc4e089fd13d614945a682a1129e25340338b0f16fa12fc7d4878100a6320c53c80730165012e068807500820e8c5128a2f138227f4311804a80eb002c03a820708ca0812103c20700ea002c06882058f26253453f8e6d08d901d60058041040a28bc6b68797129e253453f8074840f3b0c00540759cda0e8c4e08207054201d42958066840f28bc4e0898f13520a841a54205808208141d18a25145e27044f582a10075081604180d100821f445128a2f1382263c311811483532a443c940d793820adc4eb400b80820e8c0058795007b25345be812c8017052401e81a90082002c25e894f163a286413f83a2807b022c02083a30106119401e807e81871494200403d810611943c9894f163a06a406b82f9007a01041d18a192086345457e871d06760ce4061420193d6080450c403d808206a4035894f163a0e8c1038083007906a602083a3035211943c9894f163a0814103c0d9073908160d48205073e286402083a308ca1e4c4a78b1d15fa0cec920805323ee27f2102c1a9008200f41d1407f8e4227f201ec4650f2625345be807f13d628bc311803c840325345be8fe0835301041d18047246a076c06889c10f26253c58e839d0b4a06a20fec5a52402312a005c04107462f6400541bf85422a0a0d4c9cb049e27d207acb1d161e169429284590501018603089b881371e5c4a78b1d137e26e44be89b3132e120457e8d150022026c8db403d8a5600f2025c525009502e64dd820b1ee101060a48a43145e02e434a89d7008219244e080f508ca1b0c4d482c902270bc44c740efa882186a05cc149148627040778795129a2c0c1c180b881e710c401486370e6609bc0d440ef8226270402081fd037e03bc9a680f3067608042328e20840310b47d981ae81df009c07741bf938201040fe8ad901e643cc99881bf23f507f63ca894d14fe28bc23489a881e701044e081fd036e03ca0fec465269a10e43c941bf85660c8a077c63701de0ab40df8f25242506fe01982cb215a06fa0d7c1ab060d06a60fe86770356035a0bcc4310852) (q (ReplayFast.packedGroup 6 0x10ea01dd113193a0904002830d0e52105c038400b81be09f492f939901f638c4312820b082a3dc2002c04f009a0014a4d81490016023401d800505c206ac06080b30356011c35c8465125a294c339864715aa021426d824515b200ac5768295072a2b7a01dc047011a002c1d18193013608f412482750576093429282a1013e00ec13984e905160ae4765409f8a4a0c2c12a409b808e022c0468193001601fc1d1406180c21e42046c005011a0e7ca4d408d800a526c1d2808b008e39b40a481930f22255c487894d16fa253c58e89c113d6002c1d18a1907ce167c75f8d1515fa14ac5ce84371c3a045a044ca2f01a208043c840519a764304612400b8016013e0e680048017002c026d4370009004e5218a1913fa02340a4400b800a526c027804d001617dc0e8808b008e057c0288013029101460238635006a1b4c0748c910356191c3c080b9010a136c0759033013d004e4e0869b129e2c3c4aa88cb163a24540c989eb144a27f420b945f10763af4009404d800a526c04580050016013c02680510bee07445218a2f08ca1e444aa894d16062df44e088cb04e227ac09492b90eae1ea420e405183560b8404186df036e026c883808901920cec56c8639245e10b40248053035e1c7426a812505e9013602789c113fa01340a4404f80160014736949a809b03443c889551246253c58e8b0f129a512452180d116062c741888a2f009e2892005c00505c20444028804d0c6a09ac01a82210da603a464881ab15aa002c3c080b9010a136c1fd802b15b203ac14a903307c10136026819308b9013652183a5000a020c04d804d018a0224046814e818b08cc0024051800a526c521804708ca1e444a68b032a8a08941c1805081870b9c06740a589ae05f204dc2ed0509025e165821e81130bb44c14051800a4fd44d9926b059a33c2027c83b06a101361768986806b0bdc0f3400b8da60322002c14917b2025c0058035074601340288635000a1c7407480a5053a030c4e089d706e20a843c9833f056e42c44a7894d12b22c7444f8a7f106a39f418983151b7a161412f817b106d00d6005800500a2013c3ca894f163a00d44fe85a50f7a013438e80e9053a035a01ac795129e2c7402694e5009e1e544ac8835129a2c0c4a7889f163a013401a839d1486030c4e087bb13fa3af44eb83730766022418b83b4809f013402880050016013c04d80c5053a11d2062c0e919220e7c15784db0852007401591fb02c2095c1c540a780da107c2ff409b800a0134377809b0016014402e829d022501763698c9103560f44214806f00b9026e002805100161c74074829d0f262534027867b0095013e5ec804f012f0134a72404f809a0144002800b0e3a290c4e080e9053a1e4c4a78b1d073a1eec04b800b00a2013c02680050e3a03a414e8793129e2c741ce87bb1382290c4a68b031c82256441a8e6d131e0c442ec80c3146e275c4d4872702460f0204bca19046e275a027c04d00a21a54521804f0e3a3c94037854b085219bc02ed1fb0329013e0058051009a18d400280e9025e0ef414e80970f2610a44a68b030fae363c22b874b0b7a1c540ee86b10cda0174177404d809e0134028800500161e544a78b1d014e0e8c274816307461c744e080e9053a026a053c795129e2c7401a89c1014e1c743df83410f7a03ec0268795129a2c0c53f80c481733c941b086350da6027406440a7800a014400580e9053a1e4c4a68a7f1606253c58e804d01721efc3de80fb014e27041a080c5948628dc4fe8129022a4e3c2db8753023e0baa05cc00500a2002c074829d0f26253453f8b030cf6290c4e0938f14e60a8467781bb0bb234cc3788bd2814f0014028800b01d20a74053405b8a46049a027c04d001601440028795129e013c1d180670e3a03a44e0829d00b6026e03f89eb146e03d44fe404f809a1e544a78b1d29be01340028051001603a414e8109148601343ca894d1606253c58e80510c9200d450c80c313823a7c7b38ebf02e500d601a8794809b002c0268393009d023e4f589a9026a263a027c051009a39b40058005018a0a743cb894d16fa083c0268e6d13820e8c103404d800a014400580c5053a0e943c9894f12ae2c7443280b9009a1c7464e8d150f7e16ac2d489a11372278c1a0882910ee013c2a5835b0a8d013605c800500a2002c062829d0f26255c432894f163a0e9406c804d193a34543df85ab0b5226844dc89e306760d044148877009e107c0bc854a809f014c036898702320982026c15501720014028800b018a0a743c98957121e253453f8955110a253c58e83a50c6a19240528a190b3e2bf419d8241018601340b581a5078e026c1a182a11086013c43e81990b7e023a026c00500a2286406c817901c21524026810481871c9451b408f8482211c44886010186373c776808f03b226a2070c00b00a20014062829d0f2602e44a68b7d00da04b2052c0e10ebe1c540ee80a482ab02e400280510016031414e8793074a081206cc0b9000a014400580c5053a1e4c1d28339040a014400586352671030e81289ea81730014028800b018a0a743c9894d16060e8c243409786fe152a048c71d018501c63c9894f161e444c15a854080a300140288d8b00e2064c0894071800a064c03883a300a2362c005839301b23272038c0511b1600140c98793129e) (ReplayFast.packedGroup 6 0x1563c582ab0c7a1d7c24a81068033006402a800f000a009c35c829d00ce18d4036800b1cda0aac06e894f163a1c743de87bf067601a479280fb129a2c0c09083a31486275c4fe91a3146e0d143eb875500b501b63388673085a06b4822802b00d30354034815b0215015602a8649004e39b4005801901ba253c4ac8835129a2c0c58e93a90746290c4eb89fd234601b42079087215233bc1d84055804e39b4005801901ba253c5878959106a25345be8a7f16062c749d483a30116290c4eb89fd1352468c95c8a2500da103c3d4908721523d4402a8529052101b600c80271cda0e8c2fb800b0116290c4eb89fd13524ea43c88c9d081e34ec4a7894d12b216e41a28b1d1606104c41a805b10523f2c352828700e10066033800505560bf40f3806d0326006400583a302a2009c2b68e6d039a1e544a78b1d00fa1ef405d813913fa16e43df8959106a25345818a4313ae468c1a283b90fae098c02d407d8e3a07fc145406d80da019c00282ab05fa079c0e880271cda0e8c33d800b1486275c4fe91a3039a28943c8808124d642c42078d3b129e25342ec8345122a2c745818a7f10860f6435f87d7057a03f2036c00500ce0aac17e81e700fe04341d18a43004e39b44fe85f70016022c4eb91a3039a4ae4512879121621cac11c894d12b2091c43a8b03106a052c5cb87d680cf019c036807300da027404d406d804e0014036856300fa029c2a68431208901f6013856300da027403380830016001415593a900d615344a78409163a1efc19d90d9032201f204ec09d004e39b40338072813b0e8c00282ab00ce020c0058a4313ae28bc3c88d3b129e25544a6833b068a0d1c4918b030bd21a941a88a2480cf019c068409b8746002c06e894f12b220d44a68b03163a4ea452189d713fa26a451791a3257242a4352909b0512091a046cb1d05161bbc51289d7135228bc0c1872b0e52179c5d88623037224e434584f108921d7436b826304da123a044c6a5010b2894517872b0d6d020e0138e6d13fa020c1d1808b0e41020e0138e6d13fa17dc005808b14861e444eb8379129a256417390b124d62c0c41a840f01021f5c843883f10521b24038c877064d019e23281db02ed009e0058005055601c4013808300ce18d404280270106019c038800b01161c740748000810b018418e86b912ca048441740678106009c0058085039a019a042c027010601c433d800b021e0a2c37780850d7207340e280c6810b009c039808380160e8c5218085004f002c01393a9011239dc14e8793129a2c0c0418071000a0aac2fc80ca8113020c00580272752003c3c9894f163a022468a8a18811300140058071004e003c04182ab0e3a0a2c50c863d1ea6167c590833b21b2229c88a8384810701b40388005010618d42a58089086219bc564408980da0aac2a3854b08c610a478e841f01460cd2041c00b004e001491a829d074601b403882ab031e036c03f8d3b067643642a588a71d660e140cd81c6804f01c400282ab05fa079c91a834903260cec822802716420a2c50c859f00fe0ab406d82f480ff1c740fd828a80e3002c0458071011201fc000c00101b901fe03f8071010501fe038807f01130e8c0058a4300e202164fe8a19074e275a038c00b00e24ea43ca894d010a255c4878b7d129e22e458e8a19000a0c342cf8d1516e60c243e085bf0a5603b443782410b0e130c414408596060e8c09d407180da0014155839f00e247e491a90f7033a1c74145904501120294156825d084a0cba041c005055617a40ed833b08ca0a3c590407f81a201ca03ac645066d009e0058005055648d41a4833b004d01c600282ab246a0d2405890da809f2754026c6250f7a03ec002830d1b1a20c41058023108e3dc446b888b06f22e1c10a914102da1d5410840478286272a022c5b71a7603ec1ec83c92092104429c8045047e075c57c403793ee040c0ac40279a76030c6a9400b800a0aac1a682f9001652040f285e90586009c758803707462c5c1c8800907e6054c0f683de806f052417c800505560d3400582c300a617a4540803701060a743c8894f00772c3c7d489fc806f0be400282ab069a002c16181e51d6200ec0af838f03d24cec3b1803680770be400282ab069a002c16181e51d62520416885e900520b0405e8427080e290c08885151fae020c0a99207053a1e4401b83e1129a11546c9836f1665002e0a4800b001e0014540808b00fe2894005800501062a044fe869b129e27ac5878915001e517c20b8b1d074a0014186803b0b72011c6c58e93209201d41ec4047961e2454a2f83a5000a0c344d49437008e28bc21d871d1a7601d47214047882e24540dc862312022c0429484411fd500eea1b803a801705240028a81008e022c00583a3032601fa010cb0f163a0a7a005c04703260014540808b00fe011c0c98005150227f41d2830d0d36253c48a8b1d0016362c06f8e930b7216dc7b8823f28cd002e02380051502002c34d894d16fa2c0c4aa88cb0bee064c4fe81d1011601344f5852314862cd43d48a2f088e5154205400b808e064c0028a81074a0c3434d894f1686245458e800b004207f40264021800a0c341d28a81008e064c34d894f122a2c7400586ef12ae243c4a68b03161e290c4fe8a190b5e2ff40568b210b5e2d44002830d004228ba026c34d013a))) (q (q (ReplayFast.packedGroup 6 0x16f469c86991b5a49ac6b78cb4803f002c00282ab0c7a000400f838f063603940438223016e06cc9758334803f002c000800500d200e40e88067055618f45218791129e253448a8b1d160629fc3df833b13ae480c00f845f02fa0414162815d1a72039200fc7bf068a1ef407d8001003e41f441889870ef21dba00fc53510860f64743801e80d3094c21d40678c7a340438e807f08763d4c06d805183620bd459e82ad120d00be6c58d3b0f22253c58e80df01f624542db8345108621f441f895710ca253453f8b03125600041bc8b3b005e26245118077015500be000804d1ac2544a001c0fb1b160a64095925f20fe189411f8831107e472c467800302de10fa016cd8b00024b444a78915129a2c0c58e8039005a480c64e8d8d0c4a132c00f402d9712285a009c005069a0aac0098053058e152c4538eb307e6071c1c68096802700043c8894f122a004c069898904d2268a009c001131a01ec057400b80260e8c0058001000a0aac0178d8b24ae36bc0d4806b031a0cec4a785a5122a27f4016817503221954512402d805e0e94016402f80260e8c3778023000a002c00082ab0f22253c4a68915163a29fc01780510f7e0cec0328191114e0cc4864836f1312268c51089d1037204fa032c2ab02e901460058013005e000409e8791129e256441a894d14fe255449183a30fa20232017c00b00021e444a68b7d000a004c1d182ab069a2c5c1c880211a120d3c249829700de4bac0048157025900b66c5800b000200140098daf00d6253c58e87bf12aa22141d1818d0b5616a4186802f1ee2268c51081b90475004e0058005061a004c6c59257144a50dc0d4818d00d603ec4a78955129a245458e892b12462c0c105865310623dc441f88cf14864d349ae802d22822b2c51b402d805a067c516402f8f2e253c48a8b1d24ae362c0058005061a063469d820b106203ec7b84023804627f2009c0130002002c6d7824f00d5004e000800b005e27f4009813d13ae290c5178791129e2c3c58e9449129a2c0c84d8a25219e016a009c02f0f220e9400980050067008418d402f948628bc00580010f222534581800500a2275c352894f16862c744ab890f12b220d409e80330636088c12d8fd9109628947c590cf005e20fc1a38bde805f17dc29a8959106a255c432894d16062554491894f163a00044c7800505563e2c86785bb005e039c0a090b101f20dbc130833113d60d54137405185560d340718d01019a229c03a403393ae00044c78a191486051c18781e316a600cc84d8a2e8067073c1a9402d8bae0d42005c00b00660144000802d00720e8c92b81d10f2e253c4a68915163a017e6c580df00861132016c03307461bbc02f80238a4a1694002830d0f2200545908c97129e0d1c1a28b0f163a22e47d487bd099a008c41488d710de046c1f7802c80bf002c4fe4051800a0004155834d05ee333458b40338066002c0e880010f22253c4aa894d122a2c3c58e8923160629fc5be898f23de27f4291944900a216dc03d817f1fd2275c02f8d3b068a210c41f887d1dfe1b5c6b084491441017e0448a4280a327f43c8894f163a2c3ca248523129a2c0c4aa8923000a0c343de8b211486099c8db86a5166a0212019c00b074a27f402892571b16001418687911a76253c48a8b1d1256037c2dc85b7006501460028021001627f41d28791002a0c6c00940158f22253c58e85a5002a1ef2019cf71041608d45108a2b14464a549824021871a088c1f940158a4a1694002830d0f222c8464b894f04821334010400b8066005400581d1144a0004891894f122a00e44a68b1d275a0e8c64e80438b5616a432a820b239605c429588368067005400581d10066495c29a800100724b4464e894f129a245458e8b030f7e03ec0218831041619548e58171106e01442fb852b02b1010e51080431455014600092d1129e245458e8039193a495c05485b3003e262414d8a2a803f32743df80fb0a6a000410583d90caa007c42191cb020a22fc001845f083500ce00a800b000247bc3c98d3b129a0cec5be820f000a000415580e31b023a3405082dd0659005600282ab069a0bdc18085eb1b66009c1f68033002a0e8c58b839100120fcc0188132802b000417b8005069a0aac005830105be009c1f6803300be1e444a68b7d24ae01444c480151455017e92b800505560b440e385bd0f2201444a68a2114560ff45114033800a0aac16f834d05ee0c0401383ed084a17ac0c88db30016190c6c084a9080e038c1d18b17001200cc22d85e10f22253c48a8b1d1a2a08bc5708a14803f1e4c4a7801f0a89010e4e88be51445002e6c586ef0002002c3e883a3131e28bc512872b0e52188c3c8852b129e25544a6804311ea2c744918a7f16fa2864574807900ce275c17985e71272017c03d82a3054a02d40324067874614ac000800505560bdc01f8db304de4bba013c03f0925002e000800b0033290c19087908017362c38e81d1000200145178a251486002c8f7819713ad002e155834d05ee0c0416f803f092607241f683cd207e06c42128da28003052400080270032002c4fe81cd2129000601380690d720064033800b0116001415580710c6a11f40004071804e01a400c80670cf6002c002800f03260a2c0e686ef0036031a013ce6d004d01b62e8941e80d300640138e6d00e5) (ReplayFast.packedGroup 6 0x253c19d871d161e0b1c15381ae8017001c0018465074205da004c007000600146818176800f0344001c00b0006001415585f90292001400583a30012001c00092d1129e2c7427b833b00060aac1c580530075002600180050012089c6b540098042001c002800b00060004968894f163a008c00483a1074625345be852b25dd008e19d87bf0e3a118a004c0050006002c000816500520e8c155838b02ea01bc0d280090652059c024400987460aac19883330452012401880088043001c0018001000a0aac0108023071601bc07983d11e4a00ac0d6821d005209640fc8064804741141ab80f28043002c1d18001007a1e42003c003000e008400583a3074a008a003c003000a340c005839107e607b458b834d07460104403815707ca03fc003800925d625b47fd802a8083000400180051a06002c6d78b17017e0e8c3c9894f11720b8c50c400b8292002c001802f94be008600280011a0636ba005ca430016000419087928017290c005802f0006010c3c9895710ca2534581894f163a2c3c010804d2a6617dc01b86a50bb228dc0f08793234627f48588040806f000458180050556272c4ea897f0826512404080ab03de21cc3df814d067600dc7f34021800208b4a9985bd004200d61f395328017290c017800500060aac01a834d074a010c005804b0bee00043c9895710ca25345be8b0312aa22144a78b1d161e000c0028a37135227f495c898f151a33bc209944918761164055883f0b7a21cc241814d03aa3f9c427805300ae107c19288228097000409b8792801700bc0028003055600d41d280430f26255c432894d16fa2c0c116804b0bee000451b89a913d6023c4c7807b19de002a025c001020a3b74047404380061e4c0178043008a0004127404580020014022804b02ca00a4026833d208a00ac06a802c809b000409b404b855603a43998f25208a035464d948700a10116002863500020aac680804502ca00a4025835700de0e2a025c6351e4a0f4401586970605011602e871d01d1010e01780010f2625345be820f000a000c21d87331e4a010c06a8218805f1e4c4a68b03000600140228a4326ba16f407185d1005d011600180050556038c5bb4023804627f2021d0450556010a010c2ef038e524c010404396720cc406a94568083212c53481ef193a354c2db8304806f014c1c5402f9a02440c31c839a805300a40d6904680471e4c4a78b1d161e001418685a50a4a3eac3908c9d1d52016400bc4cd236d000e001814880230004002838f22ce151a005c011079e026405580f110e60532001c0010016000c1d180170046362c0308393007206fa011c01700060e8c3778022802f0014001800b00020aac00b802f03a205940fb90ee805f2894002800b0006004c6c58001002e00e464e83a325a225344a78b1d122a024c0214017800a000c00580131b160e8c000839107260fcc10480151b5e1e4c64e894f129a167c4958b7d142e284c0a286250b021c0200ac34d05560bdc0c490ee80271e2c1d182ab0c7a01543af8107059e36dc2628399000d000e00080130f22253c58e80171d260cec0018005002a0032016c2ab290e025c177402182a203ba00bc0130dde008c00180010016004c3c8894d16fa29fc4a78b1d002e05940108d3b0676001400082ab005a16f4a0b80410636088ca4382d303bd00b6002800105de06c40e395351ea60ab48cd824a8043000c00b8001002604f4005800505561c7403f8f5301b6012c889833b1a7209e408e4017800a000c00580130f2225345be894f163a0d3401080190636280c08880688007004c3c8894f163a24544a681d1009a037c001805f0b4a040a001c0130f22253c58e804d1d26037c00a8a251b1607444958915000617dc01b8a430f22253c58e891501be362c022845f0b6e3a4c07d80010072253453f8b03125600b40278017005d01360008791129a2df410780050016007c31e801300021e444a78b1d002a25345be8a7f0556013469d833b023a16f469c941701ca010418d8223290e0b4c38d404194862144020404d800a002c00f80150002004c01c82ab0e3a01fc7a9804b22260cec69c811c80970c6c147401f8c7a0aac0ce81c32931005600580130f22253c48a894d16fa2c74002830d074a27f400a80191d26037c07d85b71ee208fc00f8a24805b1e444a78b1d1d2608fc48a801fa0fe28da00cc0050002008421d871d0f7a16bc0d8831b0fd616f456140138026000400c4013803e000400282ab005a36bc3c9894f002605945129443146d004e00f8001005a36bc0d48d8b193a002c12180130096290a009c0050026157c1098b090c8209bc0d094271a32215404b8f76809706a46c58a25074a1e4c4a68b7d14fe2c0c4a7892b163a245464e804d01f60004002830d142e16cc2e38f711b6a1ddc105402d8016007c121800503a2012c0a88a2514860004891894d14fe2c0c4a7892b163a24546c58039035254cc02785bd005a071c17794410c3618642af949280970aac1a682f706020b7c013818906ee0fb42a182d109ba101c22181c704ee029200fc01f0dde002c33d87910096253200fc005001618f40008067003e36bc3c9894f163a1efc19d806b05aa04440348a4280d7001400082ab02ca05d445386e5030a1c6c156840480d318f400280010556008421d81b1059e)) (q (ReplayFast.packedGroup 5 0x1e544a78b0f163a00341d18004801b169404887bc800b00040048011027a001c005879512ae21944a68b7d1606253c58e8b0f0026003c31a80030d7200145218413008a2e8429187a9006e28dc00686bf06763ada008c00b000e001415585f9000200246d783a5002600141868795129e2c3c58e8017000200246d78005069a004c0088033002a290c2078001001236bc6a983a5000a0c340098795129e2c7458794491ee208d40008007001600246d78795129a2c0c009852316fa1ea4209894f163a2c3ca24863500061ae45d0895710ca29fc49583a5053a117c33d898f135228dc03d8c3b08b202ac7c38873029a3f9c04c805703a60fd408087d30dfd0056002800300120a74003800b0c6a1ae4155871d012a0ca43394013801e27f2008c009000236bc3ca894d16fa54f4007c00b0012001c001822d0539002e004800f000500260038005055600242fc80090746000c0c9801113fa1694009800b14be085a009c0070f160014155801b00c60d3469c81bc8023000c0c98009000e1e2c00283a30002004c00a8d8b2246253c58e8d1514320f141094009800e000400280111a0606ac0748c912246102426d894f129a41145648b0f1606014c00c953500123ea4023828c803300140d5800701d2324426d8ac9000208b400e8160802300646c5801113fa007c52f8d53042e1e5407d894d1606290c51b89d7068a078402d401f80220064005c2f700150046000801f03ea007c0a8800303260004891894d1606290ca9980350b7a157c008401f8006064c00386b9000a0aac1a6803f06020bdc2f582df1b66009c0c4826f25d6044422884432472128c0f883ca8033000c000802113fa053c4a7894d161e2c745818b7d0032290c00f90750b4a3aa4328806c803f25345be8b030002001c002801f283a16f408e4019800a0c341d28019002f3ea42d28fab0f7a3aa407b80168033006400340218006064c000802103ea0014003801f05560b7c013842b25d612a40d14021800a0aac003801f0006064c000823105ba4bac98e8da10239002e002834d00020aac42a832b05850026155948716722cf417740078292000c0bb80090746001c00080050556340c0d5802113fa14942d2813112ca3eac01c833b0015008600184650742001a005d05d058d00260a480070006002c004817713fa06ac01085250b4a008c09889731105008e00186b9000200146ae91ef20ba2b22010c00b000e000c0bb8465004200140d580010046411456495350059008e00280030d7210b452981f3035e18e416e84d505e90086003800302ee06ac00589fd08ca00141558a190b5e00bc3ca8bdf18de) (ReplayFast.packedGroup 0 0x940a4800700061ae40008009001618d40098011027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1269 90)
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
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3294,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,Z4121,Z1000,Z1000⟩,(R u65 Z1679 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3505,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u71 Z1156 71),Z1840,Z2606⟩,⟨⟨(R u70 Z664 70),Z3746,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1417 90),(R u71 Z2000 71),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z826 65),Z4020,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1546 27),Z2278,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3320,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1043,Z4147,Z1043,Z1043⟩,Z1721,Z2488⟩,⟨⟨Z562,Z3593,Z562,Z562⟩,(R u57 (R u27 Z1229 27) 57),(R Z1876 u5 5),Z2630⟩,⟨⟨(R u7 Z706 7),Z3787,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1459,(R (R Z2062 u72 72) u120 120),Z2759⟩,⟨⟨(R u90 Z876 90),Z4040,(R u90 Z876 90),(R u90 Z876 90)⟩,(R Z1585 u91 91),Z2333,Z3086⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3373,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),(R (R Z4163 u56 56) u120 120),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨Z587,Z3639,Z587,Z587⟩,(R (R u90 Z1317 90) u122 122),(R u6 Z1914 6),Z2655⟩,⟨⟨Z751,Z3835,Z751,Z751⟩,Z1490,(R (R Z2143 u44 44) u58 58),(R Z2801 u120 120)⟩,⟨⟨Z925,(R (R Z4086 u56 56) u120 120),Z925,Z925⟩,Z1616,Z2385,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z451,Z3432,Z451,Z451⟩,(R u7 Z1118 7),Z1800,Z2571⟩,⟨⟨(R Z628 u69 69),Z3707,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u7 Z1962 7),Z2693⟩,⟨⟨(R Z786 u72 72),Z3874,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u90 Z1519 90),Z2261,Z2844⟩,⟨⟨Z979,Z4104,Z979,Z979⟩,Z1635,Z2411,Z3243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4134,Z1004,Z1004⟩,Z1693,Z2467⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3522,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,Z1174,Z1845,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3758,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,Z2005,Z2736⟩,⟨⟨(R u65 Z834 65),Z4025,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1552 27),(R Z2299 u61 61),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3327,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4151,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨Z566,Z3603,Z566,Z566⟩,(R u57 Z1235 57),Z1884,Z2639⟩,⟨⟨(R u71 Z721 71),Z3801,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1466,(R u57 Z2074 57),Z2770⟩,⟨⟨Z884,(R (R Z4044 u56 56) u120 120),Z884,Z884⟩,Z1590,Z2337,Z3096⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4167,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u43 Z1760 43),Z2541⟩,⟨⟨(R Z602 u5 5),Z3653,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u90 Z1321 90) u122 122),(R u6 Z1921 6),Z2662⟩,⟨⟨(R Z760 u8 8),Z3841,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1502 u26 26),(R (R Z2167 u105 105) u122 122),(R Z2805 u120 120)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4090,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1621,(R u43 Z2389 43),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u90 Z459 90),Z3441,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u7 Z1127 7),(R Z1824 u44 44),Z2579⟩,⟨⟨(R u6 Z635 6),Z3713,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1383 27),(R u7 Z1971 7),Z2697⟩,⟨⟨(R Z791 u72 72),Z3878,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u90 Z1525 90),Z2265,Z2849⟩,⟨⟨Z984,Z4108,Z984,Z984⟩,Z1639,Z2422,Z3247⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3311 u120 120),Z161,Z161⟩,⟨(R Z1025 u5 5),Z4139,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2480⟩,⟨⟨Z533,Z3550,Z533,Z533⟩,Z1191,Z1849,Z2621⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1449,(R (R Z2034 u8 8) u56 56),Z2745⟩,⟨⟨Z845,Z4029,Z845,Z845⟩,Z1564,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3335,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4155,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨Z572,Z3616,Z572,Z572⟩,(R u121 Z1260 121),Z1892,Z2643⟩,⟨⟨(R u71 Z729 71),Z3811,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R u57 Z2081 57),Z2784⟩,⟨⟨Z898,Z4077,Z898,Z898⟩,Z1601,Z2342,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3386,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1099 70),Z1775,Z2553⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,(R u27 Z1333 27),(R u70 Z1935 70),Z2676⟩,⟨⟨Z769,Z3860,Z769,Z769⟩,Z1510,(R u43 Z2185 43),Z2819⟩,⟨⟨Z951,Z4095,Z951,Z951⟩,Z1625,(R u43 Z2394 43),Z3211⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3456,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1142 71),Z1828,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3719,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1393,(R u7 Z1977 7),Z2701⟩,⟨⟨(R u1 Z800 1),Z3882,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1535 27),Z2269,(R Z2855 u120 120)⟩,⟨⟨Z989,Z4112,Z989,Z989⟩,(R u1 Z1649 1),(R Z2431 u107 107),Z3257⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z3316 u120 120),Z187,Z187⟩,⟨Z1035,(R (R Z4143 u56 56) u120 120),Z1035,Z1035⟩,Z1710,(R Z2484 u110 110)⟩,⟨⟨(R Z552 u44 44),Z3577,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1213 u72 72) u120 120),Z1860,Z2626⟩,⟨⟨(R u7 Z700 7),Z3780,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),Z2048,(R Z2751 u125 125)⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z4035,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,Z1576,(R (R Z2328 u105 105) u125 125),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z368,Z3351,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4159,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1744 u66 66),(R u121 Z2522 121)⟩,⟨⟨Z577,Z3629,Z577,Z577⟩,(R u90 Z1301 90),(R Z1902 u69 69),Z2647⟩,⟨⟨Z739,Z3824,Z739,Z739⟩,(R Z1480 u125 125),Z2135,Z2788⟩,⟨⟨(R u27 Z907 27),Z4082,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1612 u64 64),Z2348,Z3158⟩⟩,⟨⟨⟨Z434,Z3413,Z434,Z434⟩,Z1105,(R (R Z1796 u67 67) u107 107),(R Z2566 u58 58)⟩,⟨⟨Z619,Z3689,Z619,Z619⟩,(R (R u27 Z1345 27) u59 59),(R u70 Z1947 70),Z2683⟩,⟨⟨Z777,Z3864,Z777,Z777⟩,(R u90 Z1514 90),(R (R (R u43 Z2194 43) u44 44) u59 59),Z2824⟩,⟨⟨Z975,Z4099,Z975,Z975⟩,Z1629,(R u43 Z2399 43),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u43 Z481 43),Z3475,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u71 Z1150 71),Z1834,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3733,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u90 Z1413 90),(R u71 Z1993 71),Z2713⟩,⟨⟨(R u1 Z809 1),Z3886,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1541 27),(R Z2273 u107 107),(R u57 Z2927 57)⟩,⟨⟨Z995,Z4117,Z995,Z995⟩,Z1661,Z2437,(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3296,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1001,Z4122,Z1001,Z1001⟩,(R u65 Z1682 65),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z501,Z3509,Z501,Z501⟩,Z1158,Z1841,Z2610⟩,⟨⟨(R u70 Z667 70),Z3750,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,(R u71 Z2002 71),Z2729⟩,⟨⟨(R u65 Z828 65),Z4021,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1547 27),Z2281,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3321,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1045,Z4148,Z1045,Z1045⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨Z563,Z3596,Z563,Z563⟩,(R u57 (R u27 Z1231 27) 57),Z1879,Z2632⟩,⟨⟨(R u71 Z714 71),Z3789,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,(R u57 (R u43 Z2067 43) 57),Z2760⟩,⟨⟨Z878,Z4041,Z878,Z878⟩,(R Z1586 u91 91),Z2334,Z3087⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3375,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,(R (R Z4164 u56 56) u120 120),Z1079,Z1079⟩,(R u43 Z1751 43),(R u121 Z2531 121)⟩,⟨⟨Z590,Z3641,Z590,Z590⟩,(R (R u90 Z1318 90) u122 122),(R u6 Z1915 6),Z2656⟩,⟨⟨Z752,Z3837,Z752,Z752⟩,Z1491,Z2158,(R Z2802 u120 120)⟩,⟨⟨Z928,Z4087,Z928,Z928⟩,Z1617,Z2386,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u90 Z453 90),Z3434,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u7 Z1120 7),Z1811,Z2573⟩,⟨⟨(R Z631 u69 69),Z3708,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1380 27),(R u7 Z1965 7),(R Z2694 u120 120)⟩,⟨⟨(R Z787 u72 72),Z3875,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u90 Z1520 90),Z2262,Z2845⟩,⟨⟨Z980,Z4105,Z980,Z980⟩,Z1636,Z2412,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3303,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1008,(R (R Z4136 u56 56) u120 120),Z1008,Z1008⟩,Z1695,Z2468⟩,⟨⟨Z527,Z3524,Z527,Z527⟩,(R (R Z1186 u8 8) u56 56),Z1846,(R Z2618 u59 59)⟩,⟨⟨(R Z682 u110 110),Z3759,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1426 u91 91),Z2011,Z2738⟩,⟨⟨(R u65 Z835 65),Z4026,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1553 27),(R Z2301 u61 61),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3328,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1054 u69 69),Z4152,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,(R u57 Z2499 57)⟩,⟨⟨Z567,Z3613,Z567,Z567⟩,(R u121 (R u90 Z1249 90) 121),Z1886,Z2640⟩,⟨⟨(R u71 Z723 71),Z3803,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,(R u57 (R u43 Z2076 43) 57),Z2771⟩,⟨⟨(R u90 Z886 90),Z4045,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1593,Z2339,Z3097⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1093 70),(R u43 Z1763 43),Z2545⟩,⟨⟨Z607,Z3656,Z607,Z607⟩,(R u27 Z1325 27),(R u6 Z1923 6),Z2663⟩,⟨⟨(R Z761 u8 8),Z3854,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1506 u26 26),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2806⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4091,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1622,Z2390,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z460,Z3443,Z460,Z460⟩,(R u7 Z1129 7),(R Z1825 u44 44),Z2580⟩,⟨⟨(R u6 Z638 6),Z3715,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1384 27),(R u7 Z1973 7),(R Z2698 u120 120)⟩,⟨⟨Z792,Z3879,Z792,Z792⟩,(R u90 Z1526 90),Z2266,Z2850⟩,⟨⟨Z985,(R (R Z4109 u56 56) u120 120),Z985,Z985⟩,Z1640,Z2424,Z3254⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z3312 u120 120),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z1027 u5 5),Z4140,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2481⟩,⟨⟨Z539,Z3572,Z539,Z539⟩,Z1194,Z1850,Z2623⟩,⟨⟨(R u7 Z694 7),Z3775,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),(R (R Z2035 u8 8) u56 56),(R Z2747 u125 125)⟩,⟨⟨Z849,Z4030,Z849,Z849⟩,Z1569,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3337,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4156,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1741 u66 66),(R u57 Z2506 57)⟩,⟨⟨Z574,Z3619,Z574,Z574⟩,(R u121 Z1261 121),Z1895,Z2644⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R u57 Z2083 57),Z2785⟩,⟨⟨(R u27 Z900 27),Z4078,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1609 u64 64),Z2343,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z421,Z3388,Z421,Z421⟩,(R u70 Z1100 70),Z1778,(R Z2562 u58 58)⟩,⟨⟨Z613,Z3665,Z613,Z613⟩,(R u27 Z1334 27),(R u70 Z1938 70),Z2677⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,Z1511,(R u43 Z2188 43),Z2820⟩,⟨⟨Z961,Z4096,Z961,Z961⟩,Z1626,(R u43 Z2395 43),Z3231⟩⟩,⟨⟨⟨Z474,Z3469,Z474,Z474⟩,(R u71 Z1144 71),Z1829,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3721,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1394,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u1 Z804 1),Z3883,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1538,(R Z2270 u107 107),(R Z2856 u120 120)⟩,⟨⟨Z990,Z4114,Z990,Z990⟩,(R u1 Z1650 1),(R Z2433 u107 107),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3317,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1037,Z4144,Z1037,Z1037⟩,(R Z1715 u2 2),(R Z2485 u110 110)⟩,⟨⟨(R Z553 u44 44),Z3578,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1214 u72 72) u120 120),Z1869,Z2627⟩,⟨⟨(R u7 Z701 7),Z3782,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),(R Z2059 u72 72),(R Z2752 u125 125)⟩,⟨⟨Z872,Z4036,Z872,Z872⟩,(R Z1581 u91 91),Z2330,Z3083⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3352,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4160,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1745 u66 66),(R u121 Z2523 121)⟩,⟨⟨Z578,Z3632,Z578,Z578⟩,(R u90 Z1303 90),Z1905,Z2649⟩,⟨⟨Z745,Z3825,Z745,Z745⟩,Z1481,(R (R Z2138 u44 44) u58 58),Z2796⟩,⟨⟨(R u27 Z913 27),Z4083,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1613 u64 64),Z2351,Z3178⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3415,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,Z1110,(R (R Z1797 u67 67) u107 107),(R Z2567 u58 58)⟩,⟨⟨Z622,Z3690,Z622,Z622⟩,(R (R u27 Z1346 27) u59 59),(R u70 Z1950 70),Z2687⟩,⟨⟨Z778,Z3866,Z778,Z778⟩,Z1516,(R (R (R u43 Z2195 43) u44 44) u59 59),(R Z2829 u56 56)⟩,⟨⟨Z976,Z4100,Z976,Z976⟩,Z1632,(R u43 Z2401 43),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u43 (R u27 Z484 27) 43),Z3488,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u71 Z1152 71),Z1836,Z2594⟩,⟨⟨(R u6 Z653 6),Z3735,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u90 Z1414 90),(R u71 Z1994 71),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z811 1),Z4015,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1543,(R Z2274 u107 107),(R u57 Z2928 57)⟩,⟨⟨Z996,Z4118,Z996,Z996⟩,(R u65 Z1670 65),Z2439,(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3297,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1002,Z4132,Z1002,Z1002⟩,(R u65 Z1685 65),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3512,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,Z1165,Z1842,Z2613⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,(R u71 Z2003 71),Z2730⟩,⟨⟨(R u65 Z830 65),Z4023,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2283,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3323,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,(R (R Z4149 u56 56) u120 120),Z1048,Z1048⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨Z564,Z3598,Z564,Z564⟩,(R u57 (R u27 Z1232 27) 57),Z1880,Z2637⟩,⟨⟨(R u71 Z717 71),Z3791,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R u57 Z2070 57),Z2761⟩,⟨⟨(R u90 Z880 90),Z4042,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1587,Z2335,Z3088⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3376,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4165,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,(R u121 Z2532 121)⟩,⟨⟨Z596,Z3642,Z596,Z596⟩,(R (R u90 Z1319 90) u122 122),(R u6 Z1918 6),Z2657⟩,⟨⟨Z755,Z3839,Z755,Z755⟩,Z1496,(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z2803 u120 120)⟩,⟨⟨Z931,Z4088,Z931,Z931⟩,Z1619,(R u43 Z2387 43),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z454,Z3437,Z454,Z454⟩,(R u7 Z1124 7),(R Z1820 u44 44),Z2574⟩,⟨⟨(R Z632 u69 69),Z3710,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1381 27),(R u7 Z1967 7),(R Z2695 u120 120)⟩,⟨⟨(R Z789 u72 72),Z3876,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1522,Z2263,Z2846⟩,⟨⟨Z981,Z4106,Z981,Z981⟩,Z1637,Z2416,Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3306,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1019,Z4137,Z1019,Z1019⟩,Z1696,Z2469⟩,⟨⟨Z528,Z3530,Z528,Z528⟩,(R (R Z1187 u8 8) u56 56),Z1847,(R Z2619 u59 59)⟩,⟨⟨Z686,Z3760,Z686,Z686⟩,Z1428,Z2016,Z2739⟩,⟨⟨(R u65 Z837 65),Z4027,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1562,(R Z2302 u61 61),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3331,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z4153,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1731,(R u57 Z2502 57)⟩,⟨⟨Z568,Z3614,Z568,Z568⟩,(R u121 (R u90 Z1251 90) 121),Z1889,Z2641⟩,⟨⟨(R u71 Z726 71),Z3806,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1471,(R u57 (R u43 Z2078 43) 57),(R Z2776 u56 56)⟩,⟨⟨(R u90 Z889 90),Z4046,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1595,Z2340,Z3098⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1095 70),(R Z1769 u3 3),Z2547⟩,⟨⟨Z609,Z3658,Z609,Z609⟩,(R u27 Z1328 27),(R u6 Z1924 6),Z2667⟩,⟨⟨(R Z763 u8 8),Z3858,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u90 Z1508 90),(R (R Z2169 u110 110) u122 122),Z2817⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4093,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1623,Z2392,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u90 Z463 90),Z3445,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u7 Z1130 7),Z1826,Z2583⟩,⟨⟨(R u6 Z641 6),Z3716,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1385 27),(R u7 Z1974 7),(R Z2699 u120 120)⟩,⟨⟨(R u1 Z795 1),Z3880,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1531,Z2267,(R Z2853 u120 120)⟩,⟨⟨Z986,Z4110,Z986,Z986⟩,(R u1 Z1644 1),(R Z2429 u107 107),Z3255⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z3314 u120 120),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1032,Z4141,Z1032,Z1032⟩,Z1705,(R Z2482 u110 110)⟩,⟨⟨(R Z550 u44 44),Z3574,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1200,Z1851,Z2624⟩,⟨⟨(R u7 Z695 7),Z3776,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),Z2038,(R Z2748 u125 125)⟩,⟨⟨Z858,Z4031,Z858,Z858⟩,Z1570,(R (R Z2326 u110 110) u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3339,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4157,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1742 u66 66),(R u121 Z2516 121)⟩,⟨⟨Z575,Z3620,Z575,Z575⟩,(R u90 Z1297 90),(R Z1900 u69 69),Z2645⟩,⟨⟨(R u71 Z732 71),Z3820,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2117,Z2786⟩,⟨⟨Z902,Z4079,Z902,Z902⟩,(R Z1610 u64 64),Z2345,(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z422,Z3390,Z422,Z422⟩,(R u70 Z1102 70),Z1784,(R Z2563 u58 58)⟩,⟨⟨Z616,Z3666,Z616,Z616⟩,(R u27 Z1336 27),(R u70 Z1941 70),Z2681⟩,⟨⟨Z772,Z3862,Z772,Z772⟩,(R u90 Z1512 90),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2821⟩,⟨⟨Z973,Z4097,Z973,Z973⟩,Z1627,Z2396,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u43 Z478 43),Z3470,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u71 Z1146 71),Z1832,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3722,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,(R u71 Z1988 71),Z2706⟩,⟨⟨(R u1 Z806 1),Z3884,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1539 27),(R Z2271 u107 107),(R Z2857 u120 120)⟩,⟨⟨Z992,Z4115,Z992,Z992⟩,(R u1 Z1653 1),(R Z2434 u107 107),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3318,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1039,Z4145,Z1039,Z1039⟩,(R Z1716 u2 2),Z2486⟩,⟨⟨Z557,Z3579,Z557,Z557⟩,(R (R Z1215 u72 72) u120 120),(R Z1874 u5 5),Z2628⟩,⟨⟨(R u7 Z703 7),Z3784,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,(R (R Z2060 u72 72) u120 120),Z2753⟩,⟨⟨(R u90 Z873 90),Z4037,(R u90 Z873 90),(R u90 Z873 90)⟩,(R Z1582 u91 91),Z2331,Z3084⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3353,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4161,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨Z579,Z3633,Z579,Z579⟩,(R u90 Z1307 90),(R u6 Z1909 6),Z2650⟩,⟨⟨Z746,Z3830,Z746,Z746⟩,Z1483,(R (R Z2140 u44 44) u58 58),Z2797⟩,⟨⟨(R u27 Z916 27),Z4084,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1614,Z2382,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3417,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R u7 Z1113 7),(R (R Z1798 u67 67) u107 107),Z2568⟩,⟨⟨Z625,Z3691,Z625,Z625⟩,(R (R u27 Z1347 27) u59 59),(R Z1952 u110 110),Z2688⟩,⟨⟨Z781,Z3868,Z781,Z781⟩,Z1517,(R (R u43 Z2196 43) u59 59),(R Z2830 u56 56)⟩,⟨⟨Z977,Z4101,Z977,Z977⟩,Z1633,Z2406,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u43 Z487 43),Z3491,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u71 Z1153 71),Z1837,Z2600⟩,⟨⟨Z656,Z3737,Z656,Z656⟩,(R u90 Z1415 90),(R u71 Z1997 71),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z998,(R (R Z4119 u56 56) u120 120),Z998,Z998⟩,(R u65 Z1673 65),(R (R Z2456 u44 44) u64 64),Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3300,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z4133,Z1003,Z1003⟩,(R Z1687 u105 105),Z2466⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3519,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,Z1168,Z1844,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3757,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,(R u71 Z2004 71),Z2732⟩,⟨⟨(R u65 Z832 65),Z4024,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1550,(R Z2297 u61 61),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3325,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4150,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨Z565,Z3602,Z565,Z565⟩,(R u57 Z1234 57),Z1883,Z2638⟩,⟨⟨(R u71 Z720 71),Z3792,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,(R u57 Z2072 57),Z2762⟩,⟨⟨(R u90 Z882 90),Z4043,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1588,Z2336,Z3095⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4166,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u43 Z1754 43),Z2537⟩,⟨⟨(R Z601 u5 5),Z3651,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u90 Z1320 90) u122 122),(R u6 Z1920 6),Z2661⟩,⟨⟨Z758,Z3840,Z758,Z758⟩,Z1497,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2804⟩,⟨⟨Z937,Z4089,Z937,Z937⟩,Z1620,(R u43 Z2388 43),Z3199⟩⟩,⟨⟨⟨(R u90 Z457 90),Z3439,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u7 Z1126 7),(R Z1823 u44 44),Z2577⟩,⟨⟨Z633,Z3712,Z633,Z633⟩,(R u27 Z1382 27),(R u7 Z1968 7),(R Z2696 u120 120)⟩,⟨⟨(R Z790 u72 72),Z3877,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1523,Z2264,Z2847⟩,⟨⟨Z982,Z4107,Z982,Z982⟩,Z1638,Z2418,Z3246⟩⟩⟩,⟨⟨⟨⟨Z141,Z3309,Z141,Z141⟩,⟨Z1022,Z4138,Z1022,Z1022⟩,Z1698,Z2471⟩,⟨⟨Z532,Z3545,Z532,Z532⟩,Z1190,Z1848,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3762,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1434,Z2022,Z2742⟩,⟨⟨Z840,(R (R Z4028 u56 56) u120 120),Z840,Z840⟩,Z1563,Z2317,Z3052⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3333,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1057,(R (R Z4154 u56 56) u120 120),Z1057,Z1057⟩,Z1733,(R u57 Z2503 57)⟩,⟨⟨Z569,Z3615,Z569,Z569⟩,(R u121 (R u90 Z1252 90) 121),Z1890,Z2642⟩,⟨⟨(R u71 Z727 71),Z3810,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1475,(R u57 (R u43 Z2080 43) 57),(R Z2777 u56 56)⟩,⟨⟨(R Z894 u66 66),Z4047,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1599,Z2341,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3385,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1097 70),Z1773,Z2551⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,(R u27 Z1330 27),(R u6 Z1925 6),Z2675⟩,⟨⟨Z768,Z3859,Z768,Z768⟩,Z1509,(R u43 Z2183 43),Z2818⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4094,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1624,(R u43 Z2393 43),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u90 Z466 90),Z3446,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u71 Z1139 71),Z1827,Z2586⟩,⟨⟨(R u6 Z642 6),Z3718,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1392,(R u7 Z1976 7),Z2700⟩,⟨⟨(R u1 Z798 1),Z3881,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2268,(R Z2854 u120 120)⟩,⟨⟨Z987,Z4111,Z987,Z987⟩,(R u1 Z1647 1),(R Z2430 u107 107),Z3256⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z3315 u120 120),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1034,Z4142,Z1034,Z1034⟩,Z1707,(R Z2483 u110 110)⟩,⟨⟨(R Z551 u44 44),Z3575,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1212 u72 72) u120 120),Z1852,Z2625⟩,⟨⟨(R u7 Z697 7),Z3778,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1452 u61 61),Z2042,(R Z2750 u125 125)⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z4034,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1575,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3341,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1067 6),(R (R Z4158 u56 56) u120 120),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1743 u66 66),(R u121 Z2519 121)⟩,⟨⟨Z576,Z3623,Z576,Z576⟩,(R u90 Z1298 90),(R Z1901 u69 69),Z2646⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,(R Z1479 u125 125),Z2122,Z2787⟩,⟨⟨Z905,Z4081,Z905,Z905⟩,(R Z1611 u64 64),Z2346,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z425,Z3412,Z425,Z425⟩,(R u70 Z1103 70),(R (R Z1794 u67 67) u107 107),(R Z2565 u58 58)⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,(R (R u27 Z1344 27) u59 59),(R u70 Z1944 70),Z2682⟩,⟨⟨Z775,Z3863,Z775,Z775⟩,(R u90 Z1513 90),(R (R (R u43 Z2193 43) u44 44) u59 59),Z2823⟩,⟨⟨Z974,(R (R Z4098 u56 56) u120 120),Z974,Z974⟩,Z1628,Z2398,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u27 Z480 27),Z3472,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1148 71),Z1833,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3724,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1412 90),(R u71 Z1991 71),Z2707⟩,⟨⟨(R u1 Z808 1),Z3885,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1540 27),(R Z2272 u107 107),(R u57 Z2926 57)⟩,⟨⟨Z993,Z4116,Z993,Z993⟩,(R u1 Z1659 1),Z2435,(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3319,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1041,Z4146,Z1041,Z1041⟩,Z1720,(R Z2487 u110 110)⟩,⟨⟨Z560,Z3591,Z560,Z560⟩,Z1216,(R Z1875 u5 5),Z2629⟩,⟨⟨(R u7 Z704 7),Z3786,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R (R Z2061 u72 72) u120 120),Z2758⟩,⟨⟨Z875,Z4039,Z875,Z875⟩,(R Z1583 u91 91),Z2332,Z3085⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),(R (R Z4162 u56 56) u120 120),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u43 Z1748 43),(R u121 Z2528 121)⟩,⟨⟨Z580,Z3635,Z580,Z580⟩,(R u90 Z1312 90),(R u6 Z1912 6),Z2651⟩,⟨⟨Z749,Z3833,Z749,Z749⟩,Z1485,(R (R Z2141 u44 44) u58 58),(R Z2800 u120 120)⟩,⟨⟨(R Z921 u3 3),Z4085,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1615,(R u43 Z2383 43),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u90 Z450 90),Z3420,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u7 Z1116 7),Z1799,Z2570⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1348 27) u59 59),Z1958,Z2689⟩,⟨⟨Z784,Z3873,Z784,Z784⟩,(R u90 Z1518 90),Z2260,Z2843⟩,⟨⟨Z978,Z4102,Z978,Z978⟩,Z1634,Z2410,Z3242⟩⟩,⟨⟨⟨(R u43 (R u27 Z490 27) 43),Z3495,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u71 Z1155 71),Z1839,Z2604⟩,⟨⟨(R u70 Z661 70),Z3739,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1416 90),(R u71 Z1999 71),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z824 65),Z4019,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1545 27),Z2277,(R u121 Z2936 121)⟩,⟨⟨Z999,Z4120,Z999,Z999⟩,(R u65 Z1676 65),(R Z2457 u44 44),Z3293⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
